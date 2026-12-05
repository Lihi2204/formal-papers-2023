module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anouar Bahrouni, Hlel Missaoui, Hichem
   Ounaies, "On the fractional Musielak-Sobolev spaces in R d : Embedding results &
   applications", arXiv:2302.09073, https://arxiv.org/abs/2302.09073, DOI:
   https://doi.org/10.1016/j.jmaa.2024.128284. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_09073.Preliminaries

import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Standard-Axiom Counterexamples: Complementary Exponents, Monotonicity, `(A1)`, and Subcriticality

Megatheorem-free counterexamples (depending strictly on `[propext, Classical.choice, Quot.sound]`)
witnessing the Section 2--3 repairs documented in `README.md#formalization-notes` under all
standing and local hypotheses of Bahrouni--Missaoui--Ounaies (`arXiv:2302.09073v1`):

1. `rem1_and_lemAux1_2_counterexample`: reversed complementary Simonenko inequalities in
   `Remark \ref{rem1}` (`main.tex:467-468`) and `Lemma \ref{Aux1}(2)` (`main.tex:853`).
2. `lem1_5_counterexample`: omitted complementary tildes on `(g^-, g^+)` in `Lemma \ref{lem1}(5)`
   (`main.tex:502-505`).
3. `lem55_counterexample`: failure of `Lemma \ref{lem55}` (`main.tex:521-523`) for `g^- = 3 / 2 < 2`
   without radial density monotonicity `MonotoneOn (a x y) (Ioi 0)`.
4. `thm2_and_thm1_without_twoPointA1_counterexample`: failure of both bounded-domain
   `Theorem \ref{thm2}(1)` and whole-space `Theorem \ref{thm1}(1)` (`main.tex:316-318, 575-579`)
   when two-point `(A1)` continuity is omitted.
5. `lem2_2_without_subcritical_upper_counterexample`: failure of polynomial upper scaling for
   `\widehat{G}_x^*` (`Lemma \ref{lem2}(2)`, `main.tex:554-558`) when `s * g^+ < d` is omitted.
-/

namespace Papers.arxiv_2302_09073

open Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real

noncomputable section
public section

/-- Shared constructor for `AssumesG14` on `Set.univ` eliminating repeated numeric field proofs. -/
theorem mkAssumesG14_univ {d : ℕ} {s gMinus gPlus : ℝ}
    {a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hd2 : 2 ≤ d) (hs0 : 0 < s) (hs1 : s < 1) (hg_lo : 1 < gMinus) (hg_le : gMinus ≤ gPlus)
    (hs_lo : s * gMinus < (d : ℝ)) (hg_crit : gPlus < fracSobolevConjugateExp d s gMinus)
    (ha_meas : ∀ t > 0, Measurable fun
      p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ a p.1 p.2 t)
    (ha_on : ∀ x y : EuclideanSpace ℝ (Fin d), IsNFunctionDensity (a x y) ∧
      StrictMonoOn (fun t ↦ t * a x y t) (Ioi 0) ∧
      HasSimonenkoBounds (a x y) (twoPointNFunctionOfDensity a x y) gMinus gPlus) :
    AssumesG14 d s Set.univ a gMinus gPlus :=
  ⟨hd2, hs0, hs1, hg_lo, hg_le, hs_lo, hg_crit, ha_meas, fun x _ y _ ↦ ha_on x y⟩

/-- Spatially constant pure-power `AssumesG14` builder for `a(x, y, t) = t ^ (p - 2)`. -/
theorem assumesG14_const_rpow {d : ℕ} {s p gMinus gPlus : ℝ}
    (hd2 : 2 ≤ d) (hs0 : 0 < s) (hs1 : s < 1) (hg_lo : 1 < gMinus) (hp_lo : gMinus ≤ p)
    (hp_hi : p ≤ gPlus) (hs_lo : s * gMinus < (d : ℝ))
    (hg_crit : gPlus < fracSobolevConjugateExp d s gMinus) :
    AssumesG14 d s Set.univ (fun _ _ t ↦ t ^ (p - 2)) gMinus gPlus := by
  have hp1 : 1 < p := hg_lo.trans_le hp_lo
  refine mkAssumesG14_univ hd2 hs0 hs1 hg_lo (hp_lo.trans hp_hi) hs_lo hg_crit
    (fun _ _ ↦ measurable_const) fun x y ↦ ?_
  refine ⟨isNFunctionDensity_rpow_sub_two hp1, ?_, hasSimonenkoBounds_iff.2 fun t ht ↦ ?_⟩
  · intro s₁ hs₁ s₂ hs₂ hlt
    dsimp only
    have heq : ∀ z > (0 : ℝ), z * z ^ (p - 2) = z ^ (p - 1) := fun z hz ↦ by
      nth_rw 1 [← Real.rpow_one z]
      rw [← Real.rpow_add hz]; ring_nf
    rw [heq s₁ hs₁, heq s₂ hs₂]
    exact Real.rpow_lt_rpow hs₁.out.le hlt (sub_pos.2 hp1)
  · have hsp := (hasSimonenkoBounds_iff.1 (hasSimonenkoBounds_rpow_sub_two hp1)) t ht
    have hnn := (isNFunctionDensity_rpow_sub_two hp1).isNFunction.nonneg t
    change gMinus * nFunctionOfDensity (fun τ ↦ τ ^ (p - 2)) t ≤ t ^ (p - 2) * t ^ 2 ∧
      t ^ (p - 2) * t ^ 2 ≤ gPlus * nFunctionOfDensity (fun τ ↦ τ ^ (p - 2)) t
    exact ⟨(mul_le_mul_of_nonneg_right hp_lo hnn).trans hsp.1,
      hsp.2.trans (mul_le_mul_of_nonneg_right hp_hi hnn)⟩

/-- Ball volume formula in `ℝ³`. -/
theorem volume_ball_three_ce (c : EuclideanSpace ℝ (Fin 3)) {r : ℝ} (hr : 0 < r) :
    volume (Metric.ball c r) =
      ENNReal.ofReal (r ^ 3 * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1)) := by
  have h1 := Measure.addHaar_ball_of_pos (volume : Measure (EuclideanSpace ℝ (Fin 3))) c hr
  have hlt : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1) < ⊤ := measure_ball_lt_top
  rw [finrank_euclideanSpace_fin, ← ENNReal.ofReal_toReal hlt.ne,
    ← ENNReal.ofReal_mul (pow_nonneg hr.le 3)] at h1
  simpa [Measure.real_def] using h1

/-- Exterior Riesz radial integral in `ℝ³` for `α < -3`. -/
theorem setLIntegral_compl_closedBall_rpow_ce {α : ℝ} (hα : α < -3)
    (x : EuclideanSpace ℝ (Fin 3)) {R : ℝ} (hR : 0 < R) :
    ∫⁻ y in (Metric.closedBall x R)ᶜ, ENNReal.ofReal (‖x - y‖ ^ α) ∂volume =
      ENNReal.ofReal (3 * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1) *
        (-1 / (α + 3)) * R ^ (α + 3)) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin 3)) :=
    ⟨⟨0, EuclideanSpace.single 0 1, fun h0 ↦ by
      have := congrArg (fun z : EuclideanSpace ℝ (Fin 3) ↦ z 0) h0
      simp at this⟩⟩
  have hlt : α < -(Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) : ℝ) := by
    rw [finrank_euclideanSpace_fin]; exact_mod_cast hα
  have hint : IntegrableOn (fun z : EuclideanSpace ℝ (Fin 3) ↦ ‖z‖ ^ α)
      (Metric.closedBall 0 R)ᶜ volume :=
    (TauCeti.integrableOn_norm_rpow_compl_closedBall_iff (E := EuclideanSpace ℝ (Fin 3))
      (mu := volume) hR).2 hlt
  have hpres := measurePreserving_add_right (volume : Measure (EuclideanSpace ℝ (Fin 3))) x
  have hemb := (MeasurableEquiv.addRight x).measurableEmbedding
  have hpre : (fun z : EuclideanSpace ℝ (Fin 3) ↦ z + x) ⁻¹' (Metric.closedBall x R)ᶜ =
      (Metric.closedBall 0 R)ᶜ := by
    ext z; simp [Metric.mem_closedBall, dist_eq_norm]
  have hshift : ∫⁻ y in (Metric.closedBall x R)ᶜ, ENNReal.ofReal (‖x - y‖ ^ α) ∂volume =
      ∫⁻ z in (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R)ᶜ,
        ENNReal.ofReal (‖z‖ ^ α) ∂volume := by
    rw [← hpres.setLIntegral_comp_preimage_emb hemb _ (Metric.closedBall x R)ᶜ, hpre]
    refine setLIntegral_congr_fun isClosed_closedBall.measurableSet.compl fun z _ ↦ ?_
    simp [norm_neg]
  rw [hshift, ← ofReal_integral_eq_lintegral_ofReal hint
    (ae_of_all _ fun z ↦ Real.rpow_nonneg (norm_nonneg z) _)]
  congr 1
  rw [← integral_indicator isClosed_closedBall.measurableSet.compl]
  have h_ind : (fun z : EuclideanSpace ℝ (Fin 3) ↦
      (Metric.closedBall 0 R)ᶜ.indicator (fun w ↦ ‖w‖ ^ α) z) =
      fun z ↦ (Set.Ioi R).indicator (fun t : ℝ ↦ t ^ α) ‖z‖ := by
    ext z
    by_cases hz : z ∈ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R)ᶜ
    · have hz' : ‖z‖ ∈ Set.Ioi R := by
        simpa [Metric.mem_closedBall, dist_zero_right, not_le] using hz
      simp [hz, hz']
    · have hz' : ‖z‖ ∉ Set.Ioi R := by
        simpa [Metric.mem_closedBall, dist_zero_right, not_le] using hz
      simp [hz, hz']
  rw [h_ind, integral_fun_norm_addHaar, finrank_euclideanSpace_fin]
  simp only [nsmul_eq_mul, smul_eq_mul, Nat.cast_ofNat]
  have h_mul : ∫ t in Ioi (0 : ℝ), t ^ (2 : ℕ) * (Set.Ioi R).indicator (fun u ↦ u ^ α) t =
      ∫ t in Ioi R, t ^ (α + 2) := by
    have heq : (fun t : ℝ ↦ t ^ (2 : ℕ) * (Set.Ioi R).indicator (fun u ↦ u ^ α) t) =
        (Set.Ioi R).indicator (fun t : ℝ ↦ t ^ (2 : ℕ) * t ^ α) := by
      ext t; by_cases ht : t ∈ Set.Ioi R <;> simp [ht]
    rw [heq, setIntegral_indicator measurableSet_Ioi, Ioi_inter_Ioi, max_eq_right hR.le]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    have ht0 : 0 < t := hR.trans ht
    rw [← Real.rpow_natCast t 2, ← Real.rpow_add ht0]
    ring_nf
  rw [h_mul, integral_Ioi_rpow_of_lt (by linarith : α + 2 < -1) hR]
  rw [show α + 2 + 1 = α + 3 by ring]
  ring

/-- Lipschitz regularity of the radial tent function `x ↦ H * max 0 (1 - k * ‖x - c‖)`. -/
theorem lipschitz_radial_tent_ce {d : ℕ} (c : EuclideanSpace ℝ (Fin d))
    {H k : ℝ} (hH : 0 < H) (hk : 0 < k) :
    LipschitzWith ⟨k * H, by positivity⟩ (fun x ↦ H * max 0 (1 - k * ‖x - c‖)) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Real.dist_eq, dist_eq_norm]
  change |H * max 0 (1 - k * ‖x - c‖) - H * max 0 (1 - k * ‖y - c‖)| ≤ k * H * ‖x - y‖
  have h0 : |max 0 (1 - k * ‖x - c‖) - max 0 (1 - k * ‖y - c‖)| ≤ k * ‖x - y‖ := by
    have h1 : |max 0 (1 - k * ‖x - c‖) - max 0 (1 - k * ‖y - c‖)| ≤
        |(1 - k * ‖x - c‖) - (1 - k * ‖y - c‖)| := by
      rcases le_total 0 (1 - k * ‖x - c‖) with hx | hx <;>
        rcases le_total 0 (1 - k * ‖y - c‖) with hy | hy
      · simp only [max_eq_right hx, max_eq_right hy, le_rfl]
      · simp only [max_eq_right hx, max_eq_left hy, sub_zero, abs_of_nonneg hx]
        exact le_trans (by linarith) (le_abs_self _)
      · simp only [max_eq_left hx, max_eq_right hy, zero_sub, abs_neg, abs_of_nonneg hy]
        exact le_trans (by linarith) (neg_le_abs _)
      · simp only [max_eq_left hx, max_eq_left hy, sub_self, abs_zero, abs_nonneg]
    refine h1.trans ?_
    rw [show (1 - k * ‖x - c‖) - (1 - k * ‖y - c‖) = k * (‖y - c‖ - ‖x - c‖) by ring,
      abs_mul, abs_of_pos hk]
    exact mul_le_mul_of_nonneg_left ((abs_norm_sub_norm_le (y - c) (x - c)).trans_eq
      (by rw [show (y - c) - (x - c) = -(x - y) by abel, norm_neg])) hk.le
  rw [← mul_sub, abs_mul, abs_of_pos hH]
  calc H * |max 0 (1 - k * ‖x - c‖) - max 0 (1 - k * ‖y - c‖)|
      ≤ H * (k * ‖x - y‖) := mul_le_mul_of_nonneg_left h0 hH.le
    _ = k * H * ‖x - y‖ := by ring

/-! ### 1. Counterexample to un-repaired `Remark \ref{rem1}` and `Lemma \ref{Aux1}(2)` -/

/-- Counterexample to un-repaired `Remark \ref{rem1}` (`main.tex:467-468`) and
`Lemma \ref{Aux1}(2)` (`main.tex:853`): for the double-phase kernel `a(x,y,t) = 1 + t` in `ℝ³`
with `s = 3 / 4`, `g^- = 2 < g^+ = 3`, `\widetilde{g}^- = 2 > 3 / 2 = \widetilde{g}^+`, so the
un-swapped complementary Simonenko inequality is impossible. -/
theorem rem1_and_lemAux1_2_counterexample :
    ∃ (a : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ → ℝ),
      AssumesG14 3 (3 / 4) Set.univ a 2 3 ∧
      AssumesBf Set.univ (twoPointNFunctionOfDensity a) (5 / 6) (5 / 6) ∧
      TwoPointA1 3 Set.univ (twoPointNFunctionOfDensity a) 1 ∧
      AssumesG5 (3 / 4) Set.univ (diagTrace (twoPointNFunctionOfDensity a)) ∧
      ¬ ((2 : ℝ) / (2 - 1) ≤
          deriv (genComplement (diagTrace (twoPointNFunctionOfDensity a)) 0) 1 * 1 /
            genComplement (diagTrace (twoPointNFunctionOfDensity a)) 0 1 ∧
        deriv (genComplement (diagTrace (twoPointNFunctionOfDensity a)) 0) 1 * 1 /
          genComplement (diagTrace (twoPointNFunctionOfDensity a)) 0 1 ≤ (3 : ℝ) / (3 - 1)) := by
  let a : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ → ℝ :=
    fun _ _ t ↦ t ^ (2 - 2 : ℝ) + t ^ (3 - 2 : ℝ)
  obtain ⟨h14, hbf, ha1, _, hg5, _⟩ := assumesG14_nonvacuous
  refine ⟨a, h14, hbf, ha1, hg5, ?_⟩
  rintro ⟨hlo, hhi⟩
  linarith [hlo.trans hhi]

/-! ### 2. Counterexample to un-repaired `Lemma \ref{lem1}(5)` -/

/-- Counterexample to un-repaired `Lemma \ref{lem1}(5)` (`main.tex:502-505`): for `d = 3`,
`s = 3 / 4`, `g^- = 2`, `g^+ = 3`, and `G(x,y,t) = |t|^3 / 3` (`\widetilde{\widehat{G}}_x(t) =
(2 / 3) |t|^{3 / 2}`), all standing assumptions hold, yet on a ball `B` of measure `3 / 2` the
function `u = 4 • 1_B ∈ L^{\widetilde{\widehat{G}}_x}(ℝ³)` has Luxemburg norm `‖u‖ = 4` and
modular `J_{\widetilde{\widehat{G}}_x}(u) = 8 < 16 = min {‖u‖^{g^-}, ‖u‖^{g^+}}`. -/
theorem lem1_5_counterexample :
    ∃ (a : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ → ℝ)
      (_ : AssumesG14 3 (3 / 4) Set.univ a 2 3),
      AssumesBf Set.univ (twoPointNFunctionOfDensity a) (1 / 3) (1 / 3) ∧
      TwoPointA1 3 Set.univ (twoPointNFunctionOfDensity a) 1 ∧
      AssumesG5 (3 / 4) Set.univ (diagTrace (twoPointNFunctionOfDensity a)) ∧
      ∃ (_ : Fact (IsGenNFunction (diagTrace (twoPointNFunctionOfDensity a))))
        (u : MusielakOrliczSpace ℝ
          (genComplement (diagTrace (twoPointNFunctionOfDensity a)))
          (volume.restrict (Set.univ : Set (EuclideanSpace ℝ (Fin 3))))),
        ¬ (simonenkoLower 2 3 ‖u‖ ≤
            musielakIntegral (genComplement (diagTrace (twoPointNFunctionOfDensity a))) u
              (volume.restrict Set.univ) ∧
          musielakIntegral (genComplement (diagTrace (twoPointNFunctionOfDensity a))) u
              (volume.restrict Set.univ) ≤
            simonenkoUpper 2 3 ‖u‖) := by
  let a : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ → ℝ :=
    fun _ _ t ↦ t ^ ((3 : ℝ) - 2)
  have hG_eq : ∀ x y : EuclideanSpace ℝ (Fin 3), ∀ t : ℝ,
      twoPointNFunctionOfDensity a x y t = |t| ^ (3 : ℝ) / 3 := fun _ _ t ↦
    nFunctionOfDensity_rpow_sub_two (by norm_num : (1 : ℝ) < 3) t
  have h14 : AssumesG14 3 (3 / 4) Set.univ a 2 3 :=
    assumesG14_const_rpow (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) le_rfl (by norm_num) (by norm_num [fracSobolevConjugateExp_def])
  have hbf : AssumesBf Set.univ (twoPointNFunctionOfDensity a) (1 / 3) (1 / 3) := by
    refine assumesBf_iff.2 ⟨by norm_num, le_rfl, fun x _ y _ ↦ ?_⟩
    rw [hG_eq]; norm_num
  have ha1 : TwoPointA1 3 Set.univ (twoPointNFunctionOfDensity a) 1 := by
    have hfun : twoPointNFunctionOfDensity a = fun _ _ t ↦ |t| ^ (3 : ℝ) / 3 := by
      ext x y t; exact hG_eq x y t
    rw [hfun]; exact twoPointA1_const 3 Set.univ _
  have hg5 : AssumesG5 (3 / 4) Set.univ (diagTrace (twoPointNFunctionOfDensity a)) :=
    assumesG5_of_lt_dim isOpen_univ h14 (by norm_num)
  let _hdiag_fact : Fact (IsGenNFunction (diagTrace (twoPointNFunctionOfDensity a))) :=
    ⟨h14.isGenNFunction_univ.diagTrace⟩
  let Φ₃ : ℝ → ℝ := fun t ↦ |t| ^ (3 : ℝ) / 3
  have hΦ₃_pow : ∀ τ : ℝ, 0 ≤ τ → Φ₃ τ = τ ^ 3 / 3 := fun τ hτ ↦ by
    dsimp [Φ₃]; rw [abs_of_nonneg hτ, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hcomp_1 : nComplement Φ₃ 1 = 2 / 3 := by
    rw [nComplement_def]
    refine le_antisymm (csSup_le ⟨0, 0, le_rfl, by simp [Φ₃]⟩ ?_) ?_
    · rintro _ ⟨τ, hτ, rfl⟩
      rw [abs_one, mul_one, hΦ₃_pow τ hτ]
      nlinarith [mul_nonneg (sq_nonneg (τ - 1)) (by linarith : 0 ≤ τ + 2)]
    · refine le_csSup ⟨2 / 3, ?_⟩ ⟨1, zero_le_one, ?_⟩
      · rintro _ ⟨τ, hτ, rfl⟩
        rw [abs_one, mul_one, hΦ₃_pow τ hτ]
        nlinarith [mul_nonneg (sq_nonneg (τ - 1)) (by linarith : 0 ≤ τ + 2)]
      · rw [abs_one, hΦ₃_pow 1 zero_le_one]; norm_num
  have hcomp_4 : nComplement Φ₃ 4 = 16 / 3 := by
    rw [nComplement_def]
    refine le_antisymm (csSup_le ⟨0, 0, le_rfl, by simp [Φ₃]⟩ ?_) ?_
    · rintro _ ⟨τ, hτ, rfl⟩
      rw [show |(4 : ℝ)| = 4 by norm_num, hΦ₃_pow τ hτ]
      nlinarith [mul_nonneg (sq_nonneg (τ - 2)) (by linarith : 0 ≤ τ + 4)]
    · refine le_csSup ⟨16 / 3, ?_⟩ ⟨2, zero_le_two, ?_⟩
      · rintro _ ⟨τ, hτ, rfl⟩
        rw [show |(4 : ℝ)| = 4 by norm_num, hΦ₃_pow τ hτ]
        nlinarith [mul_nonneg (sq_nonneg (τ - 2)) (by linarith : 0 ≤ τ + 4)]
      · rw [show |(4 : ℝ)| = 4 by norm_num, hΦ₃_pow 2 zero_le_two]; norm_num
  have hgc_eq : ∀ x : EuclideanSpace ℝ (Fin 3),
      genComplement (diagTrace (twoPointNFunctionOfDensity a)) x = nComplement Φ₃ := fun x ↦ by
    ext t; rw [genComplement_apply, show diagTrace (twoPointNFunctionOfDensity a) x = Φ₃ from
      funext fun τ ↦ hG_eq x x τ]
  let V₁ : ℝ := volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1)
  have hV₁_pos : 0 < V₁ :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 zero_lt_one).ne'
      (measure_ball_lt_top : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1) < ⊤).ne
  let R : ℝ := ((3 / 2) / V₁) ^ ((1 : ℝ) / 3)
  have hR_pos : 0 < R := Real.rpow_pos_of_pos (by positivity) _
  have hR3 : R ^ 3 = (3 / 2) / V₁ := by
    dsimp [R]; rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul (by positivity)]; norm_num
  let B : Set (EuclideanSpace ℝ (Fin 3)) := Metric.ball 0 R
  let μ : Measure (EuclideanSpace ℝ (Fin 3)) := volume.restrict Set.univ
  have hvol_B : μ B = ENNReal.ofReal (3 / 2) := by
    dsimp [μ, B]
    rw [Measure.restrict_univ, volume_ball_three_ce 0 hR_pos, hR3, div_mul_cancel₀ _ hV₁_pos.ne']
  have hB_fin : μ B ≠ ∞ := by rw [hvol_B]; exact ENNReal.ofReal_ne_top
  let u₁ : MusielakOrliczSpace ℝ
      (genComplement (diagTrace (twoPointNFunctionOfDensity a))) μ :=
    MusielakOrliczSpace.indicatorConstOfBdd measurableSet_ball hB_fin (1 : ℝ)
      ⟨2 / 3, fun x _ ↦ by rw [hgc_eq x, norm_one, hcomp_1]⟩
  have hu₁_coe := MusielakOrliczSpace.coeFn_indicatorConstOfBdd
    (Φ := genComplement (diagTrace (twoPointNFunctionOfDensity a)))
    measurableSet_ball hB_fin (1 : ℝ) ⟨2 / 3, fun x _ ↦ by rw [hgc_eq x, norm_one, hcomp_1]⟩
  have hJ_u₁ : musielakIntegral (genComplement (diagTrace (twoPointNFunctionOfDensity a))) u₁ μ =
      1 := by
    rw [musielakIntegral_congr_ae hu₁_coe, musielakIntegral_def]
    have hpt : (fun x ↦ genComplement (diagTrace (twoPointNFunctionOfDensity a)) x
        ‖B.indicator (fun _ ↦ (1 : ℝ)) x‖) = B.indicator (fun _ ↦ (2 / 3 : ℝ)) := by
      ext x
      by_cases hx : x ∈ B
      · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, hgc_eq x, norm_one, hcomp_1]
      · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, hgc_eq x, norm_zero,
          (isNFunction_rpow_div (by norm_num : (1 : ℝ) < 3)).nComplement.map_zero]
    rw [hpt, integral_indicator measurableSet_ball, setIntegral_const, Measure.real_def, hvol_B,
      ENNReal.toReal_ofReal (by norm_num), smul_eq_mul]
    norm_num
  have hu₁_norm_le1 : ‖u₁‖ ≤ 1 := by
    rw [MusielakOrliczSpace.norm_def, musielakLuxemburgNorm_def]
    have hle : eMusielakLuxemburgNorm (genComplement (diagTrace (twoPointNFunctionOfDensity a)))
        u₁ μ ≤ (1 : ℝ≥0) := by
      refine (eMusielakLuxemburgNorm_le_coe_iff
        h14.isGenNFunction_univ.diagTrace.genComplement
        (MusielakOrliczSpace.aestronglyMeasurable u₁) zero_lt_one).2 ?_
      have hi := integrable_of_memGenMusielakOrlicz
        h14.isGenNFunction_univ.diagTrace.genComplement
        (rem1_complement_repaired isOpen_univ h14)
        (MusielakOrliczSpace.memGenMusielakOrlicz u₁)
      simp only [NNReal.coe_one, div_one]
      rw [← genMusielakModular_def,
        ← ofReal_musielakIntegral_eq_genMusielakModular
          h14.isGenNFunction_univ.diagTrace.genComplement hi, hJ_u₁, ENNReal.ofReal_one]
    exact (ENNReal.toReal_mono ENNReal.coe_ne_top hle).trans_eq (by simp)
  have hu₁_norm_ge1 : 1 ≤ ‖u₁‖ := by
    have hup := (lem1_5_repaired h14 u₁).2
    rw [hJ_u₁, show (3 : ℝ) / (3 - 1) = 3 / 2 by norm_num,
      show (2 : ℝ) / (2 - 1) = 2 by norm_num,
      simonenkoUpper_of_le_one (by norm_num) (by norm_num) (norm_nonneg u₁) hu₁_norm_le1] at hup
    by_contra hlt; push Not at hlt
    linarith [Real.rpow_lt_one (norm_nonneg u₁) hlt (by norm_num : (0 : ℝ) < 3 / 2)]
  have hu₁_norm : ‖u₁‖ = 1 := le_antisymm hu₁_norm_le1 hu₁_norm_ge1
  let u := (4 : ℝ) • u₁
  have hu_norm : ‖u‖ = 4 := by
    change ‖(4 : ℝ) • u₁‖ = 4
    rw [norm_smul, Real.norm_of_nonneg (by norm_num), hu₁_norm, mul_one]
  have hJ_u : musielakIntegral (genComplement (diagTrace (twoPointNFunctionOfDensity a))) u μ =
      8 := by
    have hu_coe : ⇑u =ᵐ[μ] B.indicator (fun _ ↦ (4 : ℝ)) := by
      filter_upwards [MusielakOrliczSpace.coeFn_smul (4 : ℝ) u₁, hu₁_coe] with x hx1 hx2
      rw [hx1, Pi.smul_apply, hx2, smul_eq_mul]
      change 4 * B.indicator (fun _ ↦ (1 : ℝ)) x = B.indicator (fun _ ↦ (4 : ℝ)) x
      by_cases hx : x ∈ B
      · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx]; ring
      · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx]; ring
    rw [musielakIntegral_congr_ae hu_coe, musielakIntegral_def]
    have hpt : (fun x ↦ genComplement (diagTrace (twoPointNFunctionOfDensity a)) x
        ‖B.indicator (fun _ ↦ (4 : ℝ)) x‖) = B.indicator (fun _ ↦ (16 / 3 : ℝ)) := by
      ext x
      by_cases hx : x ∈ B
      · rw [indicator_of_mem hx, indicator_of_mem hx, hgc_eq x,
          show ‖(4 : ℝ)‖ = 4 by norm_num, hcomp_4]
      · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, hgc_eq x, norm_zero,
          (isNFunction_rpow_div (by norm_num : (1 : ℝ) < 3)).nComplement.map_zero]
    rw [hpt, integral_indicator measurableSet_ball, setIntegral_const, Measure.real_def, hvol_B,
      ENNReal.toReal_ofReal (by norm_num), smul_eq_mul]
    norm_num
  refine ⟨a, h14, hbf, ha1, hg5, _hdiag_fact, u, ?_⟩
  rintro ⟨hlo, _⟩
  rw [hu_norm, hJ_u, simonenkoLower_of_one_le (by norm_num : (2 : ℝ) ≤ 3) (by norm_num)] at hlo
  norm_num at hlo

/-! ### 3. Counterexample to un-repaired `Lemma \ref{lem55}` (`g^- < 2`) -/

/-- Counterexample to un-repaired `Lemma \ref{lem55}` (`main.tex:521-523`): for `d = 3`,
`s = 1 / 2`, `g^- = g^+ = 3 / 2 < 2`, and `a(x,y,t) = t^{-1/2}` (`G(x,y,t) = (2/3) |t|^{3/2}`),
all standing hypotheses hold, yet at `τ = 9 ≠ 0` and `σ = 1 ≠ 0` one has
`(g(9) - g(1))(9 - 1) = 16 < 64 / 3 = 4 G((9 - 1) / 2)`. -/
theorem lem55_counterexample :
    ∃ (a : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ → ℝ),
      AssumesG14 3 (1 / 2) Set.univ a (3 / 2) (3 / 2) ∧
      AssumesBf Set.univ (twoPointNFunctionOfDensity a) (2 / 3) (2 / 3) ∧
      TwoPointA1 3 Set.univ (twoPointNFunctionOfDensity a) 1 ∧
      AssumesG5 (1 / 2) Set.univ (diagTrace (twoPointNFunctionOfDensity a)) ∧
      ∃ (x y : EuclideanSpace ℝ (Fin 3)) (τ σ : ℝ), τ ≠ 0 ∧ σ ≠ 0 ∧
        ¬ (4 * twoPointNFunctionOfDensity a x y ((τ - σ) / 2) ≤
            (twoPointFlux a x y τ - twoPointFlux a x y σ) * (τ - σ)) := by
  let a : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ → ℝ :=
    fun _ _ t ↦ t ^ ((3 / 2 : ℝ) - 2)
  have hG_eq : ∀ x y : EuclideanSpace ℝ (Fin 3), ∀ t : ℝ,
      twoPointNFunctionOfDensity a x y t = |t| ^ (3 / 2 : ℝ) / (3 / 2) := fun _ _ t ↦
    nFunctionOfDensity_rpow_sub_two (by norm_num : (1 : ℝ) < 3 / 2) t
  have h14 : AssumesG14 3 (1 / 2) Set.univ a (3 / 2) (3 / 2) :=
    assumesG14_const_rpow (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      le_rfl le_rfl (by norm_num) (by norm_num [fracSobolevConjugateExp_def])
  have hbf : AssumesBf Set.univ (twoPointNFunctionOfDensity a) (2 / 3) (2 / 3) := by
    refine assumesBf_iff.2 ⟨by norm_num, le_rfl, fun x _ y _ ↦ ?_⟩
    rw [hG_eq]; norm_num
  have ha1 : TwoPointA1 3 Set.univ (twoPointNFunctionOfDensity a) 1 := by
    have hfun : twoPointNFunctionOfDensity a = fun _ _ t ↦ |t| ^ (3 / 2 : ℝ) / (3 / 2) := by
      ext x y t; exact hG_eq x y t
    rw [hfun]; exact twoPointA1_const 3 Set.univ _
  have hg5 : AssumesG5 (1 / 2) Set.univ (diagTrace (twoPointNFunctionOfDensity a)) :=
    assumesG5_of_lt_dim isOpen_univ h14 (by norm_num)
  refine ⟨a, h14, hbf, ha1, hg5, 0, 0, 9, 1, by norm_num, by norm_num, ?_⟩
  rw [hG_eq, twoPointFlux_of_pos a 0 0 (by norm_num : (0 : ℝ) < 9),
    twoPointFlux_of_pos a 0 0 (by norm_num : (0 : ℝ) < 1)]
  dsimp only [a]
  have h9 : (9 : ℝ) ^ ((3 / 2 : ℝ) - 2) = 1 / 3 := by
    rw [show (9 : ℝ) = (3 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
    norm_num
  have h4 : |(9 - 1 : ℝ) / 2| ^ (3 / 2 : ℝ) = 8 := by
    rw [show |(9 - 1 : ℝ) / 2| = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
    norm_num
  rw [h9, h4]
  norm_num

/-! ### 4. Counterexample to `Theorem \ref{thm2}(1)` and `Theorem \ref{thm1}(1)` without `(A1)` -/

/-- Counterexample to both bounded-domain `Theorem \ref{thm2}(1)` (`main.tex:575-579`) and
whole-space `Theorem \ref{thm1}(1)` (`main.tex:316-318`) when `TwoPointA1` is omitted: in `ℝ³`
with `s = 3 / 4`, `g^- = 2`, `g^+ = 3 < 4 = g^-_*` (`s * g^+ = 9 / 4 < 3`), the diagonal-jump
density `a(x,x,t) = t`, `a(x,y,t) = 1` (`x ≠ y`) satisfies `AssumesG14`, `AssumesBf`, `s * g^+ < d`,
`AssumesG5`, and `MonotoneOn`, yet neither `W^{3/4, G}(B_1(0))` nor `W^{3/4, G}(ℝ³)` embeds
continuously into `L^{\widehat{G}_x^*}`. -/
theorem thm2_and_thm1_without_twoPointA1_counterexample :
    ∃ (a : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ → ℝ),
      let G := twoPointNFunctionOfDensity a
      let Ω : Set (EuclideanSpace ℝ (Fin 3)) := Metric.ball 0 1
      Bornology.IsBounded Ω ∧
      Ω.IsLipschitzDomain (EuclideanSpace ℝ (Fin 2)) ∧
      AssumesG14 3 (3 / 4) Set.univ a 2 3 ∧
      ((3 / 4 : ℝ) * 3 < 3) ∧
      AssumesBf Set.univ G (1 / 3) (1 / 2) ∧
      AssumesG5 (3 / 4) Set.univ (diagTrace G) ∧
      (∀ x y, MonotoneOn (a x y) (Ioi 0)) ∧
      ∃ (_ : Fact (IsGenNFunction (uncurryTwoPoint G))),
        (¬ ∃ C : ℝ, 0 < C ∧ ∀ u : FractionalMusielakSobolev 3 (3 / 4) G Ω,
          MemGenMusielakOrlicz (fun x ↦ fracSobolevConjugate 3 (3 / 4) (diagTrace G x)) u
            (volume.restrict Ω) ∧
          musielakLuxemburgNorm (fun x ↦ fracSobolevConjugate 3 (3 / 4) (diagTrace G x)) u
            (volume.restrict Ω) ≤ C * ‖u‖) ∧
        (¬ ∃ C : ℝ, 0 < C ∧ ∀ u : FractionalMusielakSobolev 3 (3 / 4) G Set.univ,
          MemGenMusielakOrlicz (fun x ↦ fracSobolevConjugate 3 (3 / 4) (diagTrace G x)) u
            volume ∧
          musielakLuxemburgNorm (fun x ↦ fracSobolevConjugate 3 (3 / 4) (diagTrace G x)) u
            volume ≤ C * ‖u‖) := by
  let a : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ → ℝ :=
    fun x y t ↦ if x = y then t ^ ((3 : ℝ) - 2) else t ^ ((2 : ℝ) - 2)
  let G := twoPointNFunctionOfDensity a
  let Ω : Set (EuclideanSpace ℝ (Fin 3)) := Metric.ball 0 1
  have ha_diag : ∀ x, a x x = fun t ↦ t ^ ((3 : ℝ) - 2) :=
    fun x ↦ funext fun t ↦ by simp only [a, ↓reduceIte]
  have ha_off : ∀ {x y : EuclideanSpace ℝ (Fin 3)}, x ≠ y → a x y = fun t ↦ t ^ ((2 : ℝ) - 2) :=
    fun {x y} hxy ↦ funext fun t ↦ by
      dsimp [a]; split_ifs with h
      · exact absurd h hxy
      · rfl
  have hG_diag : ∀ x t, G x x t = |t| ^ (3 : ℝ) / 3 := fun x t ↦ by
    change twoPointNFunctionOfDensity a x x t = |t| ^ (3 : ℝ) / 3
    rw [twoPointNFunctionOfDensity_def, ha_diag x]
    exact nFunctionOfDensity_rpow_sub_two (by norm_num : (1 : ℝ) < 3) t
  have hG_off : ∀ {x y : EuclideanSpace ℝ (Fin 3)}, x ≠ y → ∀ t, G x y t = |t| ^ (2 : ℝ) / 2 :=
    fun {x y} hxy t ↦ by
      change twoPointNFunctionOfDensity a x y t = |t| ^ (2 : ℝ) / 2
      rw [twoPointNFunctionOfDensity_def, ha_off hxy]
      exact nFunctionOfDensity_rpow_sub_two (by norm_num : (1 : ℝ) < 2) t
  have hdiag_trace : diagTrace G = fun _ t ↦ |t| ^ (3 : ℝ) / 3 := by
    ext x t; exact hG_diag x t
  have h14 : AssumesG14 3 (3 / 4) Set.univ a 2 3 :=
    mkAssumesG14_univ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num [fracSobolevConjugateExp_def])
      (fun _ _ ↦ by
        simpa only [a] using
          Measurable.ite isClosed_diagonal.measurableSet measurable_const measurable_const)
      fun x y ↦ by
        by_cases hxy : x = y
        · subst hxy
          have hG_eq : G x x = nFunctionOfDensity (fun t ↦ t ^ ((3 : ℝ) - 2)) :=
            funext fun t ↦ by
              change twoPointNFunctionOfDensity a x x t = _
              rw [twoPointNFunctionOfDensity_def, ha_diag x]
          change IsNFunctionDensity (a x x) ∧ StrictMonoOn (fun t ↦ t * a x x t) (Ioi 0) ∧
            HasSimonenkoBounds (a x x) (G x x) 2 3
          rw [ha_diag x, hG_eq]
          refine ⟨isNFunctionDensity_rpow_sub_two (by norm_num), ?_,
            hasSimonenkoBounds_iff.2 fun t ht ↦ ?_⟩
          · intro s₁ hs₁ s₂ _ hlt
            dsimp only; rw [show (3 : ℝ) - 2 = 1 by ring, Real.rpow_one, Real.rpow_one]
            nlinarith [hs₁.out]
          · have hs3 := (hasSimonenkoBounds_iff.1
              (hasSimonenkoBounds_rpow_sub_two (by norm_num : (1 : ℝ) < 3))) t ht
            have hnn :=
              (isNFunctionDensity_rpow_sub_two (by norm_num : (1 : ℝ) < 3)).isNFunction.nonneg t
            exact ⟨by linarith [hs3.1], hs3.2⟩
        · have hG_eq : G x y = nFunctionOfDensity (fun t ↦ t ^ ((2 : ℝ) - 2)) :=
            funext fun t ↦ by
              change twoPointNFunctionOfDensity a x y t = _
              rw [twoPointNFunctionOfDensity_def, ha_off hxy]
          change IsNFunctionDensity (a x y) ∧ StrictMonoOn (fun t ↦ t * a x y t) (Ioi 0) ∧
            HasSimonenkoBounds (a x y) (G x y) 2 3
          rw [ha_off hxy, hG_eq]
          refine ⟨isNFunctionDensity_rpow_sub_two (by norm_num), ?_,
            hasSimonenkoBounds_iff.2 fun t ht ↦ ?_⟩
          · intro s₁ _ s₂ _ hlt
            dsimp only; rw [show (2 : ℝ) - 2 = 0 by ring, Real.rpow_zero, Real.rpow_zero]
            linarith
          · have hs2 := (hasSimonenkoBounds_iff.1
              (hasSimonenkoBounds_rpow_sub_two (by norm_num : (1 : ℝ) < 2))) t ht
            have hnn :=
              (isNFunctionDensity_rpow_sub_two (by norm_num : (1 : ℝ) < 2)).isNFunction.nonneg t
            exact ⟨hs2.1, by linarith [hs2.2]⟩
  have hbf : AssumesBf Set.univ G (1 / 3) (1 / 2) := by
    refine assumesBf_iff.2 ⟨by norm_num, by norm_num, fun x _ y _ ↦ ?_⟩
    by_cases hxy : x = y
    · subst hxy; rw [hG_diag]; norm_num
    · rw [hG_off hxy]; norm_num
  have hb_univ : UniformUnitBoundsOn Set.univ (uncurryTwoPoint G) (1 / 3) (1 / 2) := by
    obtain ⟨h1, h2, h3⟩ := assumesBf_iff.1 hbf
    exact uniformUnitBoundsOn_iff.2 ⟨h1, h2, fun p _ ↦ h3 p.1 (mem_univ _) p.2 (mem_univ _)⟩
  have hg5 : AssumesG5 (3 / 4) Set.univ (diagTrace G) :=
    assumesG5_of_lt_dim isOpen_univ h14 (by norm_num)
  have hmono : ∀ x y, MonotoneOn (a x y) (Ioi 0) := fun x y ↦ by
    by_cases hxy : x = y
    · subst hxy; rw [ha_diag x]
      intro _ _ _ _ hle
      dsimp only; rw [show (3 : ℝ) - 2 = 1 by ring, Real.rpow_one, Real.rpow_one]; exact hle
    · rw [ha_off hxy]
      intro _ _ _ _ _
      dsimp only; rw [show (2 : ℝ) - 2 = 0 by ring, Real.rpow_zero, Real.rpow_zero]
  let _hG_fact : Fact (IsGenNFunction (uncurryTwoPoint G)) := ⟨h14.isGenNFunction_univ⟩
  let V₁ : ℝ := volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1)
  have hV₁_pos : 0 < V₁ :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 zero_lt_one).ne'
      (measure_ball_lt_top : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1) < ⊤).ne
  let M₀ : ℝ := (V₁ / 3 + 1) + (56 * V₁ ^ 2 + 1)
  have hrefute : ∀ S : Set (EuclideanSpace ℝ (Fin 3)), Ω ⊆ S →
      ¬ ∃ C : ℝ, 0 < C ∧ ∀ u : FractionalMusielakSobolev 3 (3 / 4) G S,
        MemGenMusielakOrlicz (fun x ↦ fracSobolevConjugate 3 (3 / 4) (diagTrace G x)) u
          (volume.restrict S) ∧
        musielakLuxemburgNorm (fun x ↦ fracSobolevConjugate 3 (3 / 4) (diagTrace G x)) u
          (volume.restrict S) ≤ C * ‖u‖ := by
    intro S hΩS ⟨C, hC_pos, hC⟩
    let Φ₃ : ℝ → ℝ := fun t ↦ |t| ^ (3 : ℝ) / 3
    have hΦ₃ : IsNFunction Φ₃ := isNFunction_rpow_div (by norm_num : (1 : ℝ) < 3)
    have hΦ₃_eq : nFunctionOfDensity (fun t ↦ t ^ ((3 : ℝ) - 2)) = Φ₃ :=
      funext (nFunctionOfDensity_rpow_sub_two (by norm_num : (1 : ℝ) < 3))
    have hsc₃ : HasScalingBounds Φ₃ 3 3 := by
      rw [← hΦ₃_eq]
      exact (isNFunctionDensity_rpow_sub_two (by norm_num : (1 : ℝ) < 3)).hasScalingBounds
        (by norm_num) le_rfl (hasSimonenkoBounds_rpow_sub_two (by norm_num : (1 : ℝ) < 3))
    have hdt₃ : FracDonaldsonTrudinger 3 (3 / 4) Φ₃ := by
      have := hg5 0 (mem_univ 0)
      rwa [hdiag_trace] at this
    let K₀ : ℝ := max 1 (fracSobolevConjugateInv 3 (3 / 4) Φ₃ 1)
    have hK₀_pos : 0 < K₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hexp12 : fracSobolevConjugateExp 3 (3 / 4) 3 = 12 := by
      rw [fracSobolevConjugateExp_def]; norm_num
    have hstar_lb : ∀ t : ℝ, K₀ ≤ |t| →
        (|t| / K₀) ^ (12 : ℝ) ≤ fracSobolevConjugate 3 (3 / 4) Φ₃ t := fun t ht ↦ by
      rw [← hexp12]
      exact hsc₃.rpow_le_fracSobolevConjugate_of_inv_one_le (by norm_num) (by norm_num) hΦ₃
        (by norm_num) le_rfl (by norm_num) hdt₃
        (K₀ := fracSobolevConjugateInv 3 (3 / 4) Φ₃ 1) le_rfl ht
    let M : ℝ := max 1 (C * M₀ + 1)
    have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    let A : ℝ := 2 * M * K₀
    have hA_pos : 0 < A := by positivity
    let B₀ : ℝ := V₁ / (64 * A ^ 12)
    have hB₀_pos : 0 < B₀ := by positivity
    obtain ⟨k, hk_gt⟩ := exists_nat_gt (max 2 (max (A ^ 2) (B₀⁻¹ + 1)))
    have hk2 : 2 ≤ k := by exact_mod_cast ((le_max_left (2 : ℝ) _).trans hk_gt.le)
    have hk_real : (2 : ℝ) ≤ k := by exact_mod_cast hk2
    have hk_pos : (0 : ℝ) < k := by linarith
    have hk_A : A ^ 2 < k :=
      (le_max_left (A ^ 2) (B₀⁻¹ + 1)).trans_lt ((le_max_right (2 : ℝ) _).trans_lt hk_gt)
    have hk_B : B₀⁻¹ + 1 < k :=
      (le_max_right (A ^ 2) (B₀⁻¹ + 1)).trans_lt ((le_max_right (2 : ℝ) _).trans_lt hk_gt)
    let R : ℝ := 1 / (2 * (k : ℝ))
    have hR_pos : 0 < R := by positivity
    let H : ℝ := (k : ℝ) ^ ((3 : ℝ) / 4)
    have hH_pos : 0 < H := Real.rpow_pos_of_pos hk_pos _
    let f : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦ H * max 0 (1 - 2 * (k : ℝ) * ‖x‖)
    have hf_lip : LipschitzWith ⟨2 * (k : ℝ) * H, by positivity⟩ f := by
      simpa [f, sub_zero] using lipschitz_radial_tent_ce (0 : EuclideanSpace ℝ (Fin 3))
        hH_pos (by positivity : (0 : ℝ) < 2 * k)
    have hf_zero_of_ge : ∀ x, R ≤ ‖x‖ → f x = 0 := fun x hx ↦ by
      have h1 : 1 - 2 * (k : ℝ) * ‖x‖ ≤ 0 := by
        have := mul_le_mul_of_nonneg_left hx (by positivity : (0 : ℝ) ≤ 2 * k)
        have hmul : 2 * (k : ℝ) * R = 1 := by dsimp [R]; field_simp
        linarith
      simp [f, max_eq_left h1]
    have hf_supp : HasCompactSupport f :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 R) fun x hx ↦ by
        by_contra hnc
        have hlt : R < ‖x‖ := by simpa [Metric.mem_closedBall, dist_zero_right, not_le] using hnc
        exact hx (hf_zero_of_ge x hlt.le)
    have hf_mem : MemFractionalMusielakSobolev 3 (3 / 4) G S f :=
      memFractionalMusielakSobolev_of_lipschitzWith_of_hasCompactSupport (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) h14.isGenNFunction_univ
        h14.hasUniformScalingBounds_univ hb_univ S hf_lip hf_supp
    let u : FractionalMusielakSobolev 3 (3 / 4) G S := hf_mem.toFractionalMusielakSobolev f
    have hae_u : ⇑u =ᵐ[volume.restrict S] f :=
      FractionalMusielakSobolev.coeFn_toFractionalMusielakSobolev hf_mem
    have hf_le_H : ∀ x, |f x| ≤ H := fun x ↦ by
      have h0 : 0 ≤ f x := mul_nonneg hH_pos.le (le_max_left _ _)
      have h1 : max 0 (1 - 2 * (k : ℝ) * ‖x‖) ≤ 1 :=
        max_le zero_le_one
          (by linarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * k) (norm_nonneg x)])
      rw [abs_of_nonneg h0]
      exact (mul_le_mul_of_nonneg_left h1 hH_pos.le).trans_eq (mul_one H)
    have hH3_le : H ^ (3 : ℝ) ≤ (k : ℝ) ^ 3 := by
      dsimp [H]
      rw [← Real.rpow_mul hk_pos.le, ← Real.rpow_natCast (k : ℝ) 3]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    have hH2 : H ^ 2 = (k : ℝ) ^ ((3 : ℝ) / 2) := by
      dsimp [H]; rw [← Real.rpow_natCast H 2, ← Real.rpow_mul hk_pos.le]; norm_num
    have hdiag_mod : genMusielakModular (diagTrace G) f (volume.restrict S) ≤
        ENNReal.ofReal (V₁ / 3) := by
      let B : Set (EuclideanSpace ℝ (Fin 3)) := Metric.ball 0 (2 * R)
      have h1 : genMusielakModular (diagTrace G) f (volume.restrict S) ≤
          ∫⁻ _ in B, ENNReal.ofReal ((k : ℝ) ^ 3 / 3) ∂volume := by
        rw [genMusielakModular_def]
        calc ∫⁻ x in S, ENNReal.ofReal (diagTrace G x ‖f x‖) ∂volume
            ≤ ∫⁻ x, ENNReal.ofReal (diagTrace G x ‖f x‖) ∂volume :=
              lintegral_mono' Measure.restrict_le_self le_rfl
          _ ≤ ∫⁻ _ in B, ENNReal.ofReal ((k : ℝ) ^ 3 / 3) ∂volume := by
              rw [← lintegral_indicator measurableSet_ball]
              refine lintegral_mono fun x ↦ ?_
              by_cases hxB : x ∈ B
              · rw [Set.indicator_of_mem hxB, hdiag_trace]
                dsimp only
                rw [Real.norm_eq_abs, abs_abs]
                refine ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right ?_ (by norm_num))
                exact (Real.rpow_le_rpow (abs_nonneg _) (hf_le_H x) (by norm_num)).trans hH3_le
              · have hge : R ≤ ‖x‖ := by
                  have : 2 * R ≤ ‖x‖ := by
                    simpa [B, Metric.mem_ball, dist_zero_right, not_lt] using hxB
                  linarith
                rw [Set.indicator_of_notMem hxB, hf_zero_of_ge x hge, hdiag_trace]
                simp
      refine h1.trans ?_
      rw [setLIntegral_const, volume_ball_three_ce 0 (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have h2R : (2 * R) ^ 3 = (k : ℝ)⁻¹ ^ 3 := by dsimp [R]; field_simp
      rw [h2R]; field_simp; exact le_rfl
    have hdiag_norm : ‖u.toMusielakOrlicz‖ ≤ V₁ / 3 + 1 := by
      rw [MusielakOrliczSpace.norm_def, musielakLuxemburgNorm_def,
        eMusielakLuxemburgNorm_congr_ae hae_u]
      have hle := (eMusielakLuxemburgNorm_le_genMusielakModular_add_one
        h14.isGenNFunction_univ.diagTrace f (volume.restrict S)).trans
        (add_le_add hdiag_mod le_rfl)
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add (by positivity) zero_le_one] at hle
      exact ENNReal.toReal_le_of_le_ofReal (by positivity) hle
    have hgagl_mod : fracGagliardoModular 3 (3 / 4) G S f ≤ ENNReal.ofReal (56 * V₁ ^ 2) := by
      let B : Set (EuclideanSpace ℝ (Fin 3)) := Metric.ball 0 (2 * R)
      let F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ≥0∞ := fun x y ↦
        ENNReal.ofReal ((f x - f y) ^ 2 / 2) / edist x y ^ (9 / 2 : ℝ)
      have hF_meas : Measurable (Function.uncurry F) := by
        have hm1 : Measurable fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
            ENNReal.ofReal ((f p.1 - f p.2) ^ 2 / 2) :=
          ENNReal.measurable_ofReal.comp
            ((((hf_lip.continuous.comp continuous_fst).sub
              (hf_lip.continuous.comp continuous_snd)).pow 2).div_const 2).measurable
        exact hm1.div ((continuous_fst.edist continuous_snd).measurable.pow_const _)
      have hF_symm : ∀ x y, F x y = F y x := fun x y ↦ by
        simp only [F, edist_comm, sub_sq]; ring_nf
      have hmod_le : fracGagliardoModular 3 (3 / 4) G S f ≤
          ∫⁻ p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3),
            (B.indicator (fun _ ↦ (1 : ℝ≥0∞)) p.1 + B.indicator (fun _ ↦ (1 : ℝ≥0∞)) p.2) *
              F p.1 p.2 ∂(volume.prod volume) := by
        rw [fracGagliardoModular_def, genMusielakModular_def]
        calc ∫⁻ p, ENNReal.ofReal (uncurryTwoPoint G p ‖fracDiffQuot (3 / 4) f p‖)
                ∂(fracGagliardoMeasure 3 S)
            ≤ ∫⁻ p, ENNReal.ofReal (uncurryTwoPoint G p ‖fracDiffQuot (3 / 4) f p‖)
                ∂(fracGagliardoMeasure 3 Set.univ) :=
              lintegral_mono' (fracGagliardoMeasure_mono (subset_univ S)) le_rfl
          _ = ∫⁻ p in Set.univ ×ˢ Set.univ,
                ENNReal.ofReal (uncurryTwoPoint G p ‖fracDiffQuot (3 / 4) f p‖) /
                  edist p.1 p.2 ^ (3 : ℝ) ∂(volume.prod volume) :=
              lintegral_fracGagliardoMeasure_eq_setLIntegral (by norm_num) Set.univ _
          _ ≤ ∫⁻ p, (B.indicator (fun _ ↦ (1 : ℝ≥0∞)) p.1 + B.indicator (fun _ ↦ (1 : ℝ≥0∞)) p.2) *
                F p.1 p.2 ∂(volume.prod volume) := by
              rw [Set.univ_prod_univ, setLIntegral_univ]
              refine lintegral_mono fun ⟨x, y⟩ ↦ ?_
              rcases eq_or_ne x y with rfl | hxy
              · rw [fracDiffQuot_diag, norm_zero,
                  (h14.isGenNFunction_univ.isNFunction (x, x)).map_zero,
                  ENNReal.ofReal_zero, ENNReal.zero_div]
                exact zero_le
              · have hpos_d : 0 < ‖x - y‖ := norm_pos_iff.2 (sub_ne_zero.2 hxy)
                have hpt : ENNReal.ofReal (uncurryTwoPoint G (x, y)
                    ‖fracDiffQuot (3 / 4) f (x, y)‖) / edist x y ^ (3 : ℝ) = F x y := by
                  rw [uncurryTwoPoint_apply, hG_off hxy, Real.norm_eq_abs, abs_abs,
                    fracDiffQuot_def]
                  have hsq : |((f x - f y) / ‖x - y‖ ^ (3 / 4 : ℝ))| ^ (2 : ℝ) / 2 =
                      (f x - f y) ^ 2 / 2 / ‖x - y‖ ^ (3 / 2 : ℝ) := by
                    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq_abs,
                      div_pow, ← Real.rpow_natCast (‖x - y‖ ^ _) 2, Nat.cast_ofNat,
                      ← Real.rpow_mul hpos_d.le, show (3 / 4 : ℝ) * 2 = 3 / 2 by norm_num]
                    ring
                  rw [hsq]
                  dsimp only [F]
                  rw [eDist_eq_eNorm_sub, ← ofReal_norm, ENNReal.ofReal_rpow_of_pos hpos_d,
                    ENNReal.ofReal_rpow_of_pos hpos_d,
                    ← ENNReal.ofReal_div_of_pos (Real.rpow_pos_of_pos hpos_d 3),
                    ← ENNReal.ofReal_div_of_pos (Real.rpow_pos_of_pos hpos_d (9 / 2))]
                  congr 1
                  rw [div_div, mul_comm (‖x - y‖ ^ (3 / 2 : ℝ)) _, ← Real.rpow_add hpos_d]
                  norm_num
                rw [hpt]
                by_cases hxB : x ∈ B
                · simp only [Set.indicator_of_mem hxB]
                  exact le_mul_of_one_le_left' (le_add_right le_rfl)
                · by_cases hyB : y ∈ B
                  · simp only [Set.indicator_of_mem hyB]
                    exact le_mul_of_one_le_left' (le_add_left le_rfl)
                  · have hxR : R ≤ ‖x‖ := by
                      have : 2 * R ≤ ‖x‖ := by
                        simpa [B, Metric.mem_ball, dist_zero_right, not_lt] using hxB
                      linarith
                    have hyR : R ≤ ‖y‖ := by
                      have : 2 * R ≤ ‖y‖ := by
                        simpa [B, Metric.mem_ball, dist_zero_right, not_lt] using hyB
                      linarith
                    simp [F, hf_zero_of_ge x hxR, hf_zero_of_ge y hyR]
      have hinner : ∀ x : EuclideanSpace ℝ (Fin 3),
          ∫⁻ y, F x y ∂volume ≤ ENNReal.ofReal (28 * V₁ * (k : ℝ) ^ 3) := fun x ↦ by
        have hsplit : ∫⁻ y, F x y ∂volume ≤
            ∫⁻ y in Metric.closedBall x R, F x y ∂volume +
              ∫⁻ y in (Metric.closedBall x R)ᶜ, F x y ∂volume := by
          calc ∫⁻ y, F x y ∂volume
              = ∫⁻ y in Metric.closedBall x R ∪ (Metric.closedBall x R)ᶜ, F x y ∂volume := by
                rw [union_compl_self, setLIntegral_univ]
            _ ≤ _ := lintegral_union_le _ _ _
        have hnear : ∫⁻ y in Metric.closedBall x R, F x y ∂volume ≤
            ENNReal.ofReal (12 * V₁ * (k : ℝ) ^ 3) := by
          have hm : Measurable fun y : EuclideanSpace ℝ (Fin 3) ↦ ‖x - y‖ₑ ^ (-5 / 2 : ℝ) :=
            (measurable_const.sub measurable_id).eNorm.pow_const _
          have hle_pt : ∀ y, F x y ≤ ENNReal.ofReal (2 * (k : ℝ) ^ 2 * H ^ 2) *
              ‖x - y‖ₑ ^ (-5 / 2 : ℝ) := fun y ↦ by
            rcases eq_or_ne x y with rfl | hxy
            · simp [F]
            · have hpos_d : 0 < ‖x - y‖ := norm_pos_iff.2 (sub_ne_zero.2 hxy)
              have hlip_bd : (f x - f y) ^ 2 / 2 ≤ 2 * (k : ℝ) ^ 2 * H ^ 2 * ‖x - y‖ ^ 2 := by
                have hd := hf_lip.dist_le_mul x y
                change |f x - f y| ≤ 2 * (k : ℝ) * H * ‖x - y‖ at hd
                have hsq : (f x - f y) ^ 2 ≤ (2 * (k : ℝ) * H * ‖x - y‖) ^ 2 := by
                  rw [← sq_abs (f x - f y)]
                  exact sq_le_sq' (by linarith [abs_nonneg (f x - f y), hd]) hd
                linarith
              calc F x y ≤ ENNReal.ofReal (2 * (k : ℝ) ^ 2 * H ^ 2 * ‖x - y‖ ^ 2) /
                      edist x y ^ (9 / 2 : ℝ) :=
                    ENNReal.div_le_div_right (ENNReal.ofReal_le_ofReal hlip_bd) _
                _ = ENNReal.ofReal (2 * (k : ℝ) ^ 2 * H ^ 2) * ‖x - y‖ₑ ^ (-5 / 2 : ℝ) := by
                    rw [ENNReal.ofReal_mul (by positivity), mul_div_assoc]
                    congr 1
                    rw [eDist_eq_eNorm_sub, ← ofReal_norm, ENNReal.ofReal_rpow_of_pos hpos_d,
                      ENNReal.ofReal_rpow_of_pos hpos_d,
                      ← ENNReal.ofReal_div_of_pos (Real.rpow_pos_of_pos hpos_d (9 / 2)),
                      ← Real.rpow_natCast ‖x - y‖ 2, ← Real.rpow_sub hpos_d]
                    norm_num
          refine (setLIntegral_mono_ae' isClosed_closedBall.measurableSet
            (ae_of_all _ fun y _ ↦ hle_pt y)).trans ?_
          have hs_fin : -(Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) : ℝ) < (-5 / 2 : ℝ) := by
            rw [finrank_euclideanSpace_fin]; norm_num
          rw [lintegral_const_mul _ hm,
            TauCeti.setLIntegral_closedBall_enorm_sub_rpow hs_fin hR_pos.le x,
            finrank_euclideanSpace_fin, ← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          simp only [Nat.cast_ofNat]
          rw [show (3 : ℝ) + -5 / 2 = 1 / 2 by norm_num, hH2]
          have hR_le : R ^ (1 / 2 : ℝ) ≤ (k : ℝ) ^ (-1 / 2 : ℝ) := by
            have h1 : R ≤ 1 / (k : ℝ) := by
              dsimp [R]; exact div_le_div_of_nonneg_left zero_le_one hk_pos (by linarith)
            rw [one_div] at h1
            exact (Real.rpow_le_rpow hR_pos.le h1 (by norm_num)).trans_eq
              (by rw [← Real.rpow_neg_one (k : ℝ), ← Real.rpow_mul hk_pos.le]; norm_num)
          have hprod : (k : ℝ) ^ 2 * (k : ℝ) ^ ((3 : ℝ) / 2) * (k : ℝ) ^ (-1 / 2 : ℝ) =
              (k : ℝ) ^ 3 := by
            rw [← Real.rpow_natCast (k : ℝ) 2, ← Real.rpow_natCast (k : ℝ) 3,
              ← Real.rpow_add hk_pos, ← Real.rpow_add hk_pos]
            norm_num
          change 2 * (k : ℝ) ^ 2 * (k : ℝ) ^ ((3 : ℝ) / 2) *
              (3 * V₁ * (R ^ (1 / 2 : ℝ) / (1 / 2))) ≤ 12 * V₁ * (k : ℝ) ^ 3
          calc 2 * (k : ℝ) ^ 2 * (k : ℝ) ^ ((3 : ℝ) / 2) *
                  (3 * V₁ * (R ^ (1 / 2 : ℝ) / (1 / 2)))
              = 12 * V₁ * ((k : ℝ) ^ 2 * (k : ℝ) ^ ((3 : ℝ) / 2) * R ^ (1 / 2 : ℝ)) := by ring
            _ ≤ 12 * V₁ *
                  ((k : ℝ) ^ 2 * (k : ℝ) ^ ((3 : ℝ) / 2) * (k : ℝ) ^ (-1 / 2 : ℝ)) := by gcongr
            _ = 12 * V₁ * (k : ℝ) ^ 3 := by rw [hprod]
        have hfar : ∫⁻ y in (Metric.closedBall x R)ᶜ, F x y ∂volume ≤
            ENNReal.ofReal (16 * V₁ * (k : ℝ) ^ 3) := by
          have hle_pt : ∀ y ∈ (Metric.closedBall x R)ᶜ, F x y ≤ ENNReal.ofReal (2 * H ^ 2) *
              ENNReal.ofReal (‖x - y‖ ^ (-9 / 2 : ℝ)) := fun y hy ↦ by
            have hpos_d : 0 < ‖x - y‖ := by
              have h1 : R < ‖y - x‖ := by
                simpa [Metric.mem_closedBall, dist_eq_norm, not_le] using hy
              rw [norm_sub_rev] at h1; exact hR_pos.trans h1
            have hsq_bd : (f x - f y) ^ 2 / 2 ≤ 2 * H ^ 2 := by
              have h1 : |f x - f y| ≤ 2 * H :=
                (abs_sub (f x) (f y)).trans (by linarith [hf_le_H x, hf_le_H y])
              have h2 : (f x - f y) ^ 2 ≤ (2 * H) ^ 2 := by
                rw [← sq_abs]; exact sq_le_sq' (by linarith [abs_nonneg (f x - f y)]) h1
              linarith
            calc F x y ≤ ENNReal.ofReal (2 * H ^ 2) / edist x y ^ (9 / 2 : ℝ) :=
                  ENNReal.div_le_div_right (ENNReal.ofReal_le_ofReal hsq_bd) _
              _ = ENNReal.ofReal (2 * H ^ 2) * ENNReal.ofReal (‖x - y‖ ^ (-9 / 2 : ℝ)) := by
                  rw [eDist_eq_eNorm_sub, ← ofReal_norm, ENNReal.ofReal_rpow_of_pos hpos_d,
                    ENNReal.div_eq_inv_mul, mul_comm,
                    ← ENNReal.ofReal_inv_of_pos (Real.rpow_pos_of_pos hpos_d (9 / 2)),
                    ← Real.rpow_neg hpos_d.le]
                  norm_num
          have hm_far : Measurable fun y : EuclideanSpace ℝ (Fin 3) ↦
              ENNReal.ofReal (‖x - y‖ ^ (-9 / 2 : ℝ)) :=
            ENNReal.measurable_ofReal.comp
              ((continuous_norm.measurable.comp (measurable_const.sub measurable_id)).pow_const _)
          refine (setLIntegral_mono_ae' isClosed_closedBall.measurableSet.compl
            (ae_of_all _ hle_pt)).trans ?_
          rw [lintegral_const_mul _ hm_far,
            setLIntegral_compl_closedBall_rpow_ce (by norm_num : (-9 / 2 : ℝ) < -3) x hR_pos,
            ← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [hH2, show (-9 / 2 : ℝ) + 3 = -3 / 2 by norm_num,
            show (-1 : ℝ) / (-3 / 2) = 2 / 3 by norm_num]
          have hR_le : R ^ (-3 / 2 : ℝ) ≤ 4 * (k : ℝ) ^ (3 / 2 : ℝ) := by
            have hR_eq : R ^ (-3 / 2 : ℝ) = (2 * (k : ℝ)) ^ (3 / 2 : ℝ) := by
              dsimp [R]
              rw [one_div, ← Real.rpow_neg_one (2 * (k : ℝ)), ← Real.rpow_mul (by positivity)]
              norm_num
            rw [hR_eq, Real.mul_rpow zero_le_two hk_pos.le,
              show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num]
            exact mul_le_mul_of_nonneg_right
              (Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num)) (by positivity)
          have hkk : (k : ℝ) ^ ((3 : ℝ) / 2) * (k : ℝ) ^ (3 / 2 : ℝ) = (k : ℝ) ^ 3 := by
            rw [← Real.rpow_add hk_pos, ← Real.rpow_natCast (k : ℝ) 3]; norm_num
          calc 2 * (k : ℝ) ^ ((3 : ℝ) / 2) * (3 * V₁ * (2 / 3) * R ^ (-3 / 2 : ℝ))
              ≤ 2 * (k : ℝ) ^ ((3 : ℝ) / 2) *
                  (3 * V₁ * (2 / 3) * (4 * (k : ℝ) ^ (3 / 2 : ℝ))) := by gcongr
            _ = 16 * V₁ * ((k : ℝ) ^ ((3 : ℝ) / 2) * (k : ℝ) ^ (3 / 2 : ℝ)) := by ring
            _ = 16 * V₁ * (k : ℝ) ^ 3 := by rw [hkk]
        calc ∫⁻ y, F x y ∂volume
            ≤ ENNReal.ofReal (12 * V₁ * (k : ℝ) ^ 3) + ENNReal.ofReal (16 * V₁ * (k : ℝ) ^ 3) :=
              hsplit.trans (add_le_add hnear hfar)
          _ = ENNReal.ofReal (28 * V₁ * (k : ℝ) ^ 3) := by
              rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
              congr 1; ring
      have hg1_meas : Measurable fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
          B.indicator (fun _ ↦ (1 : ℝ≥0∞)) p.1 * F p.1 p.2 :=
        ((measurable_const.indicator measurableSet_ball).comp measurable_fst).mul hF_meas
      have hg2_meas : Measurable fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
          B.indicator (fun _ ↦ (1 : ℝ≥0∞)) p.2 * F p.1 p.2 :=
        ((measurable_const.indicator measurableSet_ball).comp measurable_snd).mul hF_meas
      have hprod1 : ∫⁻ p, B.indicator (fun _ ↦ (1 : ℝ≥0∞)) p.1 * F p.1 p.2 ∂(volume.prod volume) ≤
          ENNReal.ofReal (28 * V₁ * (k : ℝ) ^ 3) * volume B := by
        rw [lintegral_prod _ hg1_meas.aemeasurable]
        have heq_x : ∀ x, ∫⁻ y, B.indicator (fun _ ↦ (1 : ℝ≥0∞)) x * F x y ∂volume =
            B.indicator (fun z ↦ ∫⁻ y, F z y ∂volume) x := fun x ↦ by
          by_cases hx : x ∈ B <;> simp [hx]
        simp_rw [heq_x]; rw [lintegral_indicator measurableSet_ball]
        exact (lintegral_mono hinner).trans_eq (setLIntegral_const B _)
      have hprod2 : ∫⁻ p, B.indicator (fun _ ↦ (1 : ℝ≥0∞)) p.2 * F p.1 p.2 ∂(volume.prod volume) ≤
          ENNReal.ofReal (28 * V₁ * (k : ℝ) ^ 3) * volume B := by
        rw [lintegral_prod_symm _ hg2_meas.aemeasurable]
        have heq_y : ∀ y, ∫⁻ x, B.indicator (fun _ ↦ (1 : ℝ≥0∞)) y * F x y ∂volume =
            B.indicator (fun z ↦ ∫⁻ x, F z x ∂volume) y := fun y ↦ by
          by_cases hy : y ∈ B
          · simp only [Set.indicator_of_mem hy, one_mul]
            exact lintegral_congr fun x ↦ hF_symm x y
          · simp [hy]
        simp_rw [heq_y]; rw [lintegral_indicator measurableSet_ball]
        exact (lintegral_mono hinner).trans_eq (setLIntegral_const B _)
      calc fracGagliardoModular 3 (3 / 4) G S f
          ≤ ∫⁻ p, (B.indicator (fun _ ↦ (1 : ℝ≥0∞)) p.1 * F p.1 p.2 +
              B.indicator (fun _ ↦ (1 : ℝ≥0∞)) p.2 * F p.1 p.2) ∂(volume.prod volume) :=
            hmod_le.trans (lintegral_mono fun _ ↦ by rw [add_mul])
        _ = _ := lintegral_add_left hg1_meas _
        _ ≤ ENNReal.ofReal (28 * V₁ * (k : ℝ) ^ 3) * volume B +
              ENNReal.ofReal (28 * V₁ * (k : ℝ) ^ 3) * volume B := add_le_add hprod1 hprod2
        _ = ENNReal.ofReal (56 * V₁ * (k : ℝ) ^ 3) * volume B := by
            rw [← two_mul, ← mul_assoc]; congr 1
            rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
            congr 1; ring
        _ ≤ ENNReal.ofReal (56 * V₁ ^ 2) := by
            dsimp only [B]
            rw [volume_ball_three_ce 0 (by positivity), ← ENNReal.ofReal_mul (by positivity)]
            refine ENNReal.ofReal_le_ofReal ?_
            have h2R : (2 * R) ^ 3 = (k : ℝ)⁻¹ ^ 3 := by dsimp [R]; field_simp
            rw [h2R]; field_simp; exact le_rfl
    have hgagl_norm : ‖u.diffQuotOrlicz‖ ≤ 56 * V₁ ^ 2 + 1 := by
      rw [MusielakOrliczSpace.norm_def, musielakLuxemburgNorm_def,
        eMusielakLuxemburgNorm_congr_ae ((FractionalMusielakSobolev.coeFn_diffQuotOrlicz u).trans
          (fracDiffQuot_congr_ae (3 / 4) hae_u))]
      have hgagl_mod' : genMusielakModular (uncurryTwoPoint G) (fracDiffQuot (3 / 4) f)
          (fracGagliardoMeasure 3 S) ≤ ENNReal.ofReal (56 * V₁ ^ 2) := by
        rwa [← fracGagliardoModular_def]
      have hle := (eMusielakLuxemburgNorm_le_genMusielakModular_add_one
        h14.isGenNFunction_univ (fracDiffQuot (3 / 4) f) (fracGagliardoMeasure 3 S)).trans
        (add_le_add hgagl_mod' le_rfl)
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add (by positivity) zero_le_one] at hle
      exact ENNReal.toReal_le_of_le_ofReal (by positivity) hle
    have hu_norm_le : ‖u‖ ≤ M₀ := by
      rw [FractionalMusielakSobolev.norm_def]; exact add_le_add hdiag_norm hgagl_norm
    obtain ⟨hmem_star, hnorm_star⟩ := hC u
    have hnorm_lt_M : musielakLuxemburgNorm
        (fun x ↦ fracSobolevConjugate 3 (3 / 4) (diagTrace G x)) u (volume.restrict S) ≤ M :=
      hnorm_star.trans (le_trans (mul_le_mul_of_nonneg_left hu_norm_le hC_pos.le)
        (le_trans (by linarith : C * M₀ ≤ C * M₀ + 1) (le_max_right _ _)))
    let Mnn : ℝ≥0 := ⟨M, hM_pos.le⟩
    have he_le_M : eMusielakLuxemburgNorm
        (fun x ↦ fracSobolevConjugate 3 (3 / 4) (diagTrace G x)) u (volume.restrict S) ≤
        (Mnn : ℝ≥0∞) := by
      have htop := hmem_star.eMusielakLuxemburgNorm_lt_top.ne
      rw [← ENNReal.ofReal_toReal htop, ← musielakLuxemburgNorm_def]
      exact (ENNReal.ofReal_le_ofReal hnorm_lt_M).trans_eq (ENNReal.ofReal_coe_nnreal (p := Mnn))
    have hΦstar_gen : IsGenNFunction fun x : EuclideanSpace ℝ (Fin 3) ↦
        fracSobolevConjugate 3 (3 / 4) (diagTrace G x) := by
      rw [hdiag_trace]
      exact hΦ₃.isGenNFunction_const.fracSobolevConjugate (by norm_num) (by norm_num) fun _ ↦ hdt₃
    have he_le_f : eMusielakLuxemburgNorm
        (fun x ↦ fracSobolevConjugate 3 (3 / 4) (diagTrace G x)) f (volume.restrict S) ≤
        (Mnn : ℝ≥0∞) :=
      (eMusielakLuxemburgNorm_congr_ae hae_u.symm).trans_le he_le_M
    have hint_le_one : ∫⁻ x in S, ENNReal.ofReal (fracSobolevConjugate 3 (3 / 4) Φ₃ (‖f x‖ / M))
        ∂volume ≤ 1 := by
      have h1 := (eMusielakLuxemburgNorm_le_coe_iff hΦstar_gen
        hf_lip.continuous.aestronglyMeasurable hM_pos).1 he_le_f
      dsimp only [Mnn] at h1
      rwa [hdiag_trace] at h1
    let B' : Set (EuclideanSpace ℝ (Fin 3)) := Metric.ball 0 (R / 2)
    have hB'_sub : B' ⊆ S := fun x hx ↦ hΩS <| by
      have h1 : ‖x‖ < R / 2 := by simpa [B', Metric.mem_ball, dist_zero_right] using hx
      have hR_le : R / 2 ≤ 1 / 8 := by
        dsimp [R]; rw [div_div]
        exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith)
      simpa [Ω, Metric.mem_ball, dist_zero_right] using h1.trans_le (hR_le.trans (by norm_num))
    have hHk_lb : ∀ x ∈ B', H / 2 ≤ f x := fun x hx ↦ by
      have h1 : ‖x‖ < R / 2 := by simpa [B', Metric.mem_ball, dist_zero_right] using hx
      have h2 : 2 * (k : ℝ) * ‖x‖ < 1 / 2 := by
        have hm : 2 * (k : ℝ) * (R / 2) = 1 / 2 := by dsimp [R]; field_simp
        nlinarith
      have h3 : 1 / 2 ≤ max 0 (1 - 2 * (k : ℝ) * ‖x‖) :=
        (by linarith : (1 : ℝ) / 2 ≤ 1 - 2 * (k : ℝ) * ‖x‖).trans (le_max_right _ _)
      calc H / 2 = H * (1 / 2) := by ring
        _ ≤ H * max 0 (1 - 2 * (k : ℝ) * ‖x‖) := mul_le_mul_of_nonneg_left h3 hH_pos.le
    have hk_half : A < (k : ℝ) ^ ((1 : ℝ) / 2) := by
      have h1 : A ^ 2 < ((k : ℝ) ^ ((1 : ℝ) / 2)) ^ 2 := by
        rw [← Real.rpow_natCast ((k : ℝ) ^ _) 2, ← Real.rpow_mul hk_pos.le]
        simpa using hk_A
      nlinarith [Real.rpow_pos_of_pos hk_pos (1 / 2 : ℝ), hA_pos]
    have hH_ge_A : A ≤ H :=
      hk_half.le.trans (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num))
    have hK₀_le_f : ∀ x ∈ B', K₀ ≤ ‖f x‖ / M := fun x hx ↦ by
      have hfx : H / 2 ≤ f x := hHk_lb x hx
      rw [Real.norm_of_nonneg (le_trans (by positivity) hfx)]
      calc K₀ = A / (2 * M) := by dsimp [A]; field_simp
        _ ≤ H / (2 * M) := div_le_div_of_nonneg_right hH_ge_A (by positivity)
        _ = (H / 2) / M := by ring
        _ ≤ f x / M := div_le_div_of_nonneg_right hfx hM_pos.le
    have hpt_star : ∀ x ∈ B', ENNReal.ofReal ((k : ℝ) ^ 9 / A ^ 12) ≤
        ENNReal.ofReal (fracSobolevConjugate 3 (3 / 4) Φ₃ (‖f x‖ / M)) := fun x hx ↦ by
      refine ENNReal.ofReal_le_ofReal ?_
      have h1 : (‖f x‖ / M / K₀) ^ (12 : ℝ) ≤ fracSobolevConjugate 3 (3 / 4) Φ₃ (‖f x‖ / M) := by
        simpa only [abs_of_nonneg (div_nonneg (norm_nonneg _) hM_pos.le)] using
          hstar_lb (‖f x‖ / M)
            (by rw [abs_of_nonneg (div_nonneg (norm_nonneg _) hM_pos.le)]; exact hK₀_le_f x hx)
      refine le_trans ?_ h1
      have hfx : H / 2 ≤ f x := hHk_lb x hx
      have hdiv : H / A ≤ ‖f x‖ / M / K₀ := by
        rw [Real.norm_of_nonneg (le_trans (by positivity) hfx)]
        calc H / A = (H / 2) / M / K₀ := by dsimp [A]; field_simp
          _ ≤ f x / M / K₀ := div_le_div_of_nonneg_right
              (div_le_div_of_nonneg_right hfx hM_pos.le) hK₀_pos.le
      have hpow9 : (H / A) ^ (12 : ℝ) = (k : ℝ) ^ 9 / A ^ 12 := by
        rw [Real.div_rpow hH_pos.le hA_pos.le,
          show A ^ (12 : ℝ) = A ^ (12 : ℕ) by
            rw [show (12 : ℝ) = ((12 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]]
        dsimp [H]
        rw [← Real.rpow_mul hk_pos.le, show (3 : ℝ) / 4 * 12 = ((9 : ℕ) : ℝ) by norm_num,
          Real.rpow_natCast]
      rw [← hpow9]
      exact Real.rpow_le_rpow (by positivity) hdiv (by norm_num)
    have hcontra : ENNReal.ofReal (B₀ * (k : ℝ) ^ 6) ≤ 1 := by
      calc ENNReal.ofReal (B₀ * (k : ℝ) ^ 6)
          = ENNReal.ofReal ((k : ℝ) ^ 9 / A ^ 12) * volume B' := by
            dsimp only [B', B₀]
            rw [volume_ball_three_ce 0 (by positivity), ← ENNReal.ofReal_mul (by positivity)]
            congr 1
            have hR2 : (R / 2) ^ 3 = 1 / (64 * (k : ℝ) ^ 3) := by dsimp [R]; field_simp; ring
            rw [hR2]; field_simp; ring
        _ = ∫⁻ _ in B', ENNReal.ofReal ((k : ℝ) ^ 9 / A ^ 12) ∂volume :=
            (setLIntegral_const B' _).symm
        _ ≤ ∫⁻ x in B', ENNReal.ofReal (fracSobolevConjugate 3 (3 / 4) Φ₃ (‖f x‖ / M)) ∂volume :=
            setLIntegral_mono_ae' measurableSet_ball (ae_of_all _ hpt_star)
        _ ≤ ∫⁻ x in S, ENNReal.ofReal (fracSobolevConjugate 3 (3 / 4) Φ₃ (‖f x‖ / M)) ∂volume :=
            lintegral_mono' (Measure.restrict_mono hB'_sub le_rfl) le_rfl
        _ ≤ 1 := hint_le_one
    have hk6 : (k : ℝ) ≤ (k : ℝ) ^ 6 := by
      simpa only [pow_one] using pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ k) (by norm_num : 1 ≤ 6)
    have hgt1 : 1 < B₀ * (k : ℝ) ^ 6 := by
      calc (1 : ℝ) = B₀ * B₀⁻¹ := by field_simp
        _ < B₀ * (k : ℝ) := mul_lt_mul_of_pos_left (by linarith) hB₀_pos
        _ ≤ B₀ * (k : ℝ) ^ 6 := mul_le_mul_of_nonneg_left hk6 hB₀_pos.le
    exact not_lt_of_ge (ENNReal.ofReal_le_one.1 hcontra) hgt1
  refine ⟨a, isBounded_ball, Metric.isLipschitzDomain_ball_euclideanSpace 0 1, h14, by norm_num,
    hbf, hg5, hmono, _hG_fact, hrefute Ω Subset.rfl, fun ⟨C, hC_pos, hC⟩ ↦
      hrefute Set.univ (subset_univ Ω) ⟨C, hC_pos, fun u ↦ ?_⟩⟩
  obtain ⟨hm, hn⟩ := hC u
  refine ⟨⟨hm.1.restrict, ?_⟩, ?_⟩
  · simpa only [eMusielakLuxemburgNorm_def, setLIntegral_univ] using hm.2
  · have heq : musielakLuxemburgNorm
        (fun x ↦ fracSobolevConjugate 3 (3 / 4) (diagTrace G x)) (⇑u)
        (volume.restrict Set.univ) =
        musielakLuxemburgNorm (fun x ↦ fracSobolevConjugate 3 (3 / 4) (diagTrace G x)) (⇑u)
          volume := by
      simp only [musielakLuxemburgNorm_def, eMusielakLuxemburgNorm_def, setLIntegral_univ]
    rwa [heq]

/-! ### 5. Counterexample to `Lemma \ref{lem2}(2)` without `s * g^+ < d` -/

/-- Counterexample to `Lemma \ref{lem2}(2)` without the subcritical upper bound `s * g^+ < d`
(`main.tex:554-558` vs `main.tex:316, 575`): in `ℝ²` with `s = 2 / 3`, `g^- = 2`, `g^+ = 3 < 6 =
g^-_*` (`s * g^+ = 2 = d`), the double-phase kernel `a(x,y,t) = 1 + t` satisfies `AssumesG14`,
`AssumesBf`, `TwoPointA1`, `AssumesG5`, and `MonotoneOn`, yet `\widehat{G}_x^*` grows
exponentially and fails `HasScalingBounds` for *every* pair of finite exponents `(ℓ_*, m_*)`. -/
theorem lem2_2_without_subcritical_upper_counterexample :
    ∃ (a : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ → ℝ),
      AssumesG14 2 (2 / 3) Set.univ a 2 3 ∧
      AssumesBf Set.univ (twoPointNFunctionOfDensity a) (5 / 6) (5 / 6) ∧
      TwoPointA1 2 Set.univ (twoPointNFunctionOfDensity a) 1 ∧
      AssumesG5 (2 / 3) Set.univ (diagTrace (twoPointNFunctionOfDensity a)) ∧
      (∀ x y, MonotoneOn (a x y) (Ioi 0)) ∧
      ∀ ℓstar mstar : ℝ,
        ¬ HasScalingBounds
          (fracSobolevConjugate 2 (2 / 3) (diagTrace (twoPointNFunctionOfDensity a) 0))
          ℓstar mstar := by
  let a : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ → ℝ :=
    fun _ _ t ↦ t ^ (2 - 2 : ℝ) + t ^ (3 - 2 : ℝ)
  have ha_pos : ∀ x y : EuclideanSpace ℝ (Fin 2), ∀ {t : ℝ}, 0 < t → a x y t = 1 + t := by
    intro _ _ t _
    dsimp [a]
    rw [show (2 - 2 : ℝ) = 0 by ring, show (3 - 2 : ℝ) = 1 by ring, Real.rpow_zero, Real.rpow_one]
  let Φ : ℝ → ℝ := fun t ↦ |t| ^ 2 / 2 + |t| ^ 3 / 3
  have hG_eq : ∀ x y : EuclideanSpace ℝ (Fin 2), ∀ t : ℝ,
      twoPointNFunctionOfDensity a x y t = Φ t := by
    intro x y t
    rw [twoPointNFunctionOfDensity_def, nFunctionOfDensity_def]
    have hcongr : ∫ τ in (0 : ℝ)..|t|, τ * a x y τ = ∫ τ in (0 : ℝ)..|t|, (τ ^ 1 + τ ^ 2) := by
      refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
      have hτ0 : 0 ≤ τ := (Set.mem_Icc.1 (by simpa [Set.uIcc_of_le (abs_nonneg t)] using hτ)).1
      rcases eq_or_lt_of_le hτ0 with rfl | hτ_pos
      · simp
      · rw [ha_pos x y hτ_pos]; ring
    rw [hcongr, intervalIntegral.integral_add ((continuous_pow 1).intervalIntegrable _ _)
      ((continuous_pow 2).intervalIntegrable _ _), integral_pow, integral_pow]
    dsimp [Φ]; ring
  have h14 : AssumesG14 2 (2 / 3) Set.univ a 2 3 :=
    mkAssumesG14_univ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num [fracSobolevConjugateExp_def]) (fun _ _ ↦ measurable_const)
      fun x y ↦ by
        refine ⟨isNFunctionDensity_iff.2 ⟨?_, ?_, ?_, ?_, ?_⟩, ?_,
          hasSimonenkoBounds_iff.2 fun t ht ↦ ?_⟩
        · exact (continuous_const.add continuous_id).continuousOn.congr fun _ ht ↦ ha_pos x y ht
        · intro t ht; rw [ha_pos x y ht]; linarith
        · intro s₁ hs₁ s₂ hs₂ hst; dsimp only; rw [ha_pos x y hs₁, ha_pos x y hs₂]
          nlinarith [hs₁.out, hs₂.out]
        · have hc : Continuous fun t : ℝ ↦ t + t ^ 2 := by fun_prop
          exact (by simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds :
            Tendsto (fun t : ℝ ↦ t + t ^ 2) (𝓝[>] 0) (𝓝 0)).congr' <| by
            filter_upwards [self_mem_nhdsWithin] with t ht; rw [ha_pos x y ht]; ring
        · refine tendsto_atTop_mono' atTop ?_ tendsto_id
          filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
          rw [id_eq, ha_pos x y ht]; nlinarith [sq_nonneg t]
        · intro s₁ hs₁ s₂ hs₂ hst; dsimp only; rw [ha_pos x y hs₁, ha_pos x y hs₂]
          nlinarith [hs₁.out, hs₂.out]
        · rw [ha_pos x y ht, hG_eq x y t]; dsimp [Φ]; rw [abs_of_nonneg ht.le]
          exact ⟨by nlinarith [pow_nonneg ht.le 3], by nlinarith [pow_nonneg ht.le 2]⟩
  have hbf : AssumesBf Set.univ (twoPointNFunctionOfDensity a) (5 / 6) (5 / 6) := by
    refine assumesBf_iff.2 ⟨by norm_num, le_rfl, fun x _ y _ ↦ ?_⟩
    rw [hG_eq]; dsimp [Φ]; norm_num
  have ha1 : TwoPointA1 2 Set.univ (twoPointNFunctionOfDensity a) 1 := by
    have hfun : twoPointNFunctionOfDensity a = fun _ _ ↦ Φ := by ext x y t; exact hG_eq x y t
    rw [hfun]; exact twoPointA1_const 2 Set.univ Φ
  have hdiag0 : diagTrace (twoPointNFunctionOfDensity a) 0 = Φ := funext fun t ↦ hG_eq 0 0 t
  have hΦ_N : IsNFunction Φ := by
    have := h14.isGenNFunction_univ.diagTrace.isNFunction 0
    rwa [hdiag0] at this
  have hΦ_sc : HasScalingBounds Φ 2 3 := by
    have := h14.hasUniformScalingBounds_univ.diagTrace_univ 0 (mem_univ 0)
    rwa [hdiag0] at this
  have hdt : FracDonaldsonTrudinger 2 (2 / 3) Φ := by
    refine fracDonaldsonTrudinger_iff.2 ⟨?_, hΦ_sc.lintegral_Ici_fracConjugateIntegrand_eq_top
      (by norm_num) hΦ_N (by norm_num) (by norm_num) (by norm_num)⟩
    have hinv_le : ∀ {σ : ℝ}, 0 < σ → nFunctionInv Φ σ ≤ (2 * σ) ^ (1 / 2 : ℝ) := fun {σ} hσ ↦ by
      have heq := hΦ_N.apply_nFunctionInv hσ.le
      dsimp [Φ] at heq
      rw [abs_of_nonneg (hΦ_N.nFunctionInv_nonneg σ)] at heq
      have hsq : nFunctionInv Φ σ ^ (2 : ℝ) ≤ 2 * σ := by
        rw [Real.rpow_two]
        linarith [pow_nonneg (hΦ_N.nFunctionInv_nonneg σ) 3]
      have hr := Real.rpow_le_rpow (Real.rpow_nonneg (hΦ_N.nFunctionInv_nonneg σ) 2) hsq
        (by norm_num : (0 : ℝ) ≤ 1 / 2)
      rwa [← Real.rpow_mul (hΦ_N.nFunctionInv_nonneg σ),
        show (2 : ℝ) * (1 / 2) = 1 by norm_num, Real.rpow_one] at hr
    have hint_dom : IntervalIntegrable (fun σ : ℝ ↦ (2 : ℝ) ^ (1 / 2 : ℝ) * σ ^ (-5 / 6 : ℝ))
        volume 0 1 :=
      (intervalIntegral.intervalIntegrable_rpow' (by norm_num)).const_mul _
    have h01 : IntervalIntegrable (fracConjugateIntegrand 2 (2 / 3) Φ) volume 0 1 := by
      refine IntervalIntegrable.mono_fun' hint_dom
        (((continuousOn_fracConjugateIntegrand hΦ_N).mono
          (by rw [uIoc_of_le zero_le_one]; exact fun _ hx ↦ hx.1)).aestronglyMeasurable
          measurableSet_uIoc)
        (ae_restrict_of_forall_mem measurableSet_uIoc fun σ hσ ↦ ?_)
      dsimp only
      rw [uIoc_of_le zero_le_one] at hσ
      rw [Real.norm_of_nonneg (fracConjugateIntegrand_nonneg hΦ_N hσ.1.le),
        fracConjugateIntegrand_def]
      calc nFunctionInv Φ σ * σ ^ (-((((2 : ℕ) : ℝ) + 2 / 3) / (2 : ℕ)))
          ≤ (2 * σ) ^ (1 / 2 : ℝ) * σ ^ (-((((2 : ℕ) : ℝ) + 2 / 3) / (2 : ℕ))) :=
            mul_le_mul_of_nonneg_right (hinv_le hσ.1) (Real.rpow_nonneg hσ.1.le _)
        _ = (2 : ℝ) ^ (1 / 2 : ℝ) * σ ^ (-5 / 6 : ℝ) := by
            rw [Real.mul_rpow zero_le_two hσ.1.le, mul_assoc, ← Real.rpow_add hσ.1]
            norm_num
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1 h01
  have hg5 : AssumesG5 (2 / 3) Set.univ (diagTrace (twoPointNFunctionOfDensity a)) := by
    intro x _
    have hx : diagTrace (twoPointNFunctionOfDensity a) x = Φ := funext fun t ↦ hG_eq x x t
    rwa [hx]
  have hmono : ∀ x y, MonotoneOn (a x y) (Ioi 0) := fun x y s₁ hs₁ s₂ hs₂ hst ↦ by
    rw [ha_pos x y hs₁, ha_pos x y hs₂]; linarith
  refine ⟨a, h14, hbf, ha1, hg5, hmono, fun ℓstar mstar hsc ↦ ?_⟩
  rw [hdiag0] at hsc
  have hinv_cube : ∀ {σ : ℝ}, 0 < σ → nFunctionInv Φ σ ≤ 2 * σ ^ (1 / 3 : ℝ) := fun {σ} hσ ↦ by
    let w : ℝ := 2 * σ ^ (1 / 3 : ℝ)
    have hw_nn : 0 ≤ w := by dsimp [w]; positivity
    have hcube : w ^ 3 = 8 * σ := by
      dsimp [w]
      rw [mul_pow, ← Real.rpow_natCast (σ ^ _) 3, ← Real.rpow_mul hσ.le]
      norm_num
    have hle_Φw : Φ (nFunctionInv Φ σ) ≤ Φ w := by
      rw [hΦ_N.apply_nFunctionInv hσ.le]
      dsimp [Φ]; rw [abs_of_nonneg hw_nn, hcube]
      linarith [sq_nonneg w]
    by_contra hlt; push Not at hlt
    exact (hΦ_N.strictMonoOn_Ici hw_nn (hΦ_N.nFunctionInv_nonneg σ) hlt).not_ge hle_Φw
  let Ψ1 : ℝ := fracSobolevConjugateInv 2 (2 / 3) Φ 1
  have hΨ1_nn : 0 ≤ Ψ1 := fracSobolevConjugateInv_nonneg hΦ_N 1
  have hΨ_le_log : ∀ {u : ℝ}, 1 ≤ u →
      fracSobolevConjugateInv 2 (2 / 3) Φ u ≤ Ψ1 + 2 * Real.log u := fun {u} hu ↦ by
    have hu_pos : 0 < u := zero_lt_one.trans_le hu
    rw [fracSobolevConjugateInv_of_nonneg 2 (2 / 3) Φ hu_pos.le]
    dsimp [Ψ1]
    rw [fracSobolevConjugateInv_of_nonneg 2 (2 / 3) Φ zero_le_one,
      ← intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_fracConjugateIntegrand hΦ_N hdt le_rfl zero_le_one)
        (intervalIntegrable_fracConjugateIntegrand hΦ_N hdt zero_le_one hu_pos.le)]
    refine add_le_add le_rfl ?_
    have hi2 : IntervalIntegrable (fun σ : ℝ ↦ 2 * σ⁻¹) volume 1 u :=
      ((continuousOn_inv₀.mono fun x hx ↦ ne_of_gt (lt_of_lt_of_le zero_lt_one
        (by rw [Set.uIcc_of_le hu] at hx; exact hx.1))).intervalIntegrable).const_mul 2
    have hmono_int := intervalIntegral.integral_mono_on hu
      (intervalIntegrable_fracConjugateIntegrand hΦ_N hdt zero_le_one hu_pos.le) hi2
      fun σ hσ ↦ by
        have hσ_pos : 0 < σ := lt_of_lt_of_le zero_lt_one hσ.1
        rw [fracConjugateIntegrand_def]
        calc nFunctionInv Φ σ * σ ^ (-((((2 : ℕ) : ℝ) + 2 / 3) / (2 : ℕ)))
            ≤ 2 * σ ^ (1 / 3 : ℝ) * σ ^ (-((((2 : ℕ) : ℝ) + 2 / 3) / (2 : ℕ))) :=
              mul_le_mul_of_nonneg_right (hinv_cube hσ_pos) (Real.rpow_nonneg hσ_pos.le _)
          _ = 2 * σ⁻¹ := by
              rw [mul_assoc, ← Real.rpow_add hσ_pos, show (1 / 3 : ℝ) +
                -((((2 : ℕ) : ℝ) + 2 / 3) / (2 : ℕ)) = -1 by norm_num, Real.rpow_neg_one]
    refine hmono_int.trans_eq ?_
    rw [intervalIntegral.integral_const_mul, integral_inv_of_pos zero_lt_one hu_pos, div_one]
  obtain ⟨n, hn_gt⟩ := exists_nat_gt (max 1 (max ℓstar mstar))
  have hℓ_le_n : ℓstar ≤ n :=
    ((le_max_left ℓstar mstar).trans (le_max_right 1 _)).trans hn_gt.le
  have hm_le_n : mstar ≤ n :=
    ((le_max_right ℓstar mstar).trans (le_max_right 1 _)).trans hn_gt.le
  let Cstar : ℝ := max 1 (fracSobolevConjugate 2 (2 / 3) Φ 1)
  have hCstar_pos : 0 < Cstar := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let y : ℝ := 3 ^ n * ((Nat.factorial (n + 1) : ℕ) : ℝ) * Cstar + Ψ1 + 2
  have hterm_nn : 0 ≤ 3 ^ n * ((Nat.factorial (n + 1) : ℕ) : ℝ) * Cstar := by positivity
  have hy_ge_Ψ1 : Ψ1 + 2 ≤ y := by dsimp [y]; linarith
  have hy_pos : 0 < y := by linarith
  let τ : ℝ := 2 * y + Ψ1
  have hτ_gt1 : 1 ≤ τ := by dsimp [τ]; linarith
  have hτ_le_3y : τ ≤ 3 * y := by dsimp [τ]; linarith
  let u : ℝ := fracSobolevConjugate 2 (2 / 3) Φ τ
  have hu_nn : 0 ≤ u := fracSobolevConjugate_nonneg hΦ_N hdt τ
  have hΨu : fracSobolevConjugateInv 2 (2 / 3) Φ u = τ := by
    simpa [u, abs_of_nonneg (zero_le_one.trans hτ_gt1)] using
      fracSobolevConjugateInv_fracSobolevConjugate hΦ_N hdt τ
  have hu_ge1 : 1 ≤ u := by
    by_contra hlt; push Not at hlt
    have hle := (strictMonoOn_fracSobolevConjugateInv hΦ_N hdt).monotoneOn hu_nn zero_le_one hlt.le
    rw [hΨu] at hle
    dsimp [τ] at hle
    linarith
  have hlog_ge : y ≤ Real.log u := by
    have hle := hΨ_le_log hu_ge1
    rw [hΨu] at hle
    dsimp [τ] at hle
    linarith
  have hexp_le : Real.exp y ≤ u := by
    have := Real.exp_le_exp.2 hlog_ge
    rwa [Real.exp_log (zero_lt_one.trans_le hu_ge1)] at this
  have hpoly_le_exp : y ^ (n + 1) / ((Nat.factorial (n + 1) : ℕ) : ℝ) ≤ Real.exp y :=
    Real.pow_div_factorial_le_exp y hy_pos.le (n + 1)
  have hsc_up := (hasScalingBounds_iff.1 hsc 1 zero_le_one τ (zero_le_one.trans hτ_gt1)).2
  rw [one_mul] at hsc_up
  have hsim_le : simonenkoUpper ℓstar mstar τ ≤ τ ^ n := by
    rw [simonenkoUpper_def, ← Real.rpow_natCast τ n]
    exact max_le (Real.rpow_le_rpow_of_exponent_le hτ_gt1 hℓ_le_n)
      (Real.rpow_le_rpow_of_exponent_le hτ_gt1 hm_le_n)
  have hu_upper : u ≤ (3 * y) ^ n * Cstar := by
    calc u ≤ simonenkoUpper ℓstar mstar τ * fracSobolevConjugate 2 (2 / 3) Φ 1 := hsc_up
      _ ≤ τ ^ n * Cstar := mul_le_mul hsim_le (le_max_right _ _)
          (fracSobolevConjugate_nonneg hΦ_N hdt 1) (by positivity)
      _ ≤ (3 * y) ^ n * Cstar :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hτ_le_3y n) hCstar_pos.le
  have hgt_poly : (3 * y) ^ n * Cstar < y ^ (n + 1) / ((Nat.factorial (n + 1) : ℕ) : ℝ) := by
    have hfac_pos : (0 : ℝ) < (Nat.factorial (n + 1) : ℕ) :=
      Nat.cast_pos.2 (Nat.factorial_pos (n + 1))
    rw [lt_div_iff₀ hfac_pos, mul_pow, pow_succ]
    have hy_big : 3 ^ n * Cstar * ((Nat.factorial (n + 1) : ℕ) : ℝ) < y := by
      dsimp [y]; linarith
    have hyn_pos : 0 < y ^ n := pow_pos hy_pos n
    calc 3 ^ n * y ^ n * Cstar * ((Nat.factorial (n + 1) : ℕ) : ℝ)
        = y ^ n * (3 ^ n * Cstar * ((Nat.factorial (n + 1) : ℕ) : ℝ)) := by ring
      _ < y ^ n * y := mul_lt_mul_of_pos_left hy_big hyn_pos
  linarith

end
end
end Papers.arxiv_2302_09073
