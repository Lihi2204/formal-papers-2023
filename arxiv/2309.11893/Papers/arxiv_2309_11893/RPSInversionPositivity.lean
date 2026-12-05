module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dimitris Selimis, Kostas P. Peppas, George
   C. Alexandropoulos, Fotis I. Lazarakis, "On the Performance Analysis of RIS-Empowered
   Communications Over Nakagami-m Fading", arXiv:2309.11893 (v1),
   https://arxiv.org/abs/2309.11893. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2309_11893/README.md.
-/

public import Papers.arxiv_2309_11893.RPSInversion
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Kummer
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Rayleigh Witness and No-Direct-Link Hankel Integral Positivity for RPS

This module proves joint satisfiability of the Hankel-inversion integrability hypotheses in the
Rayleigh fading case and establishes strict positivity of
$\int_0^\infty t\,\mathcal{H}_{\mathrm{noDirect}}(t)\,\mathrm{d}t$ whenever $|s| \ge 2$ and
$\sum_{n \in s} \min(m_{h_n}, m_{g_n}) > 1$ (Section IV-C, `RISCOMMLsubmitted.tex:231-233`) for
Selimis, Peppas, Alexandropoulos, and Lazarakis, *On the Performance Analysis of RIS-Empowered
Communications Over Nakagami-$m$ Fading* (`arXiv:2309.11893v1`).

## Main declarations

- `integrableOn_mul_rpsCharacteristicHankel_rayleigh`: Continuity, integrability of $H$ and
  $t \mapsto t\,\|H(t)\|$, and positivity of $\int_0^\infty t\,H(t)\,\mathrm{d}t$ under Rayleigh
  fading.
- `rpsCharacteristicHankel_noDirect_integral_pos`: Strict positivity
  $0 < \int_0^\infty t\,\mathcal{H}_{\mathrm{noDirect}}(t)\,\mathrm{d}t$ for $|s| \ge 2$ and
  $\sum_{n \in s} \min(m_{h_n}, m_{g_n}) > 1$.

## Source correspondence

- Section IV-C (`RISCOMMLsubmitted.tex:231-233`): `rpsCharacteristicHankel_noDirect_integral_pos`.
-/

namespace Papers.arxiv_2309_11893

open MeasureTheory ProbabilityTheory Set Real Filter
open scoped Topology NNReal ENNReal InnerProductSpace

public section

/-! ### Rayleigh Joint Satisfiability and No-Direct-Link Strict Positivity -/

/-- Integrability and positivity of $t \mapsto t\,\mathcal{H}(t)$ for Rayleigh fading channels. -/
theorem integrableOn_mul_rpsCharacteristicHankel_rayleigh {ι : Type*} (s : Finset ι)
    {ΩH ΩG : ι → ℝ} (hΩH : ∀ n ∈ s, 0 ≤ ΩH n) (hΩG : ∀ n ∈ s, 0 ≤ ΩG n)
    {ΩHd : ℝ} (hΩHd : 0 < ΩHd) :
    let H := rpsCharacteristicHankel s (fun _ ↦ 1) (fun _ ↦ 1) ΩH ΩG 1 ΩHd
    Continuous H ∧ IntegrableOn H (Ioi 0) ∧
      IntegrableOn (fun t ↦ t * ‖H t‖) (Ioi 0) ∧ 0 < ∫ t in Ioi (0 : ℝ), t * H t := by
  intro H
  have hΩ : ∀ n ∈ s, 0 ≤ ΩH n * ΩG n := fun n hn ↦ mul_nonneg (hΩH n hn) (hΩG n hn)
  have hH_eq : ∀ t : ℝ, H t = Real.exp (-0.25 * ΩHd * t ^ 2) *
      ∏ n ∈ s, (1 + 0.25 * (ΩH n * ΩG n) * t ^ 2)⁻¹ := fun t ↦ by
    dsimp only [H]
    rw [rpsCharacteristicHankel_def, nakagamiHankelTransform_def,
      Real.kummerM_self (fun n : ℕ ↦ by positivity),
      show (-0.25 * (ΩHd / 1) * t ^ 2) = -0.25 * ΩHd * t ^ 2 by ring]
    exact congrArg _ (Finset.prod_congr rfl fun n _ ↦
      doubleNakagamiHankelTransform_one_one (ΩH n) (ΩG n) t)
  have hH_cont : Continuous H := by
    rw [funext hH_eq]
    exact Continuous.mul (by fun_prop) (continuous_finsetProd s fun n hn ↦
      Continuous.inv₀ (by fun_prop) fun t ↦ by have := hΩ n hn; positivity)
  have hH_pos : ∀ t : ℝ, 0 < H t := fun t ↦ by
    rw [hH_eq t]; exact mul_pos (Real.exp_pos _)
      (Finset.prod_pos fun n hn ↦ by have := hΩ n hn; positivity)
  have hH_le : ∀ t : ℝ, H t ≤ Real.exp (-0.25 * ΩHd * t ^ 2) := fun t ↦ by
    rw [hH_eq t]; exact mul_le_of_le_one_right (Real.exp_pos _).le (Finset.prod_le_one₀
      (fun n hn ↦ inv_nonneg.mpr (by nlinarith [hΩ n hn, sq_nonneg t]))
      (fun n hn ↦ inv_le_one_of_one_le₀ (by nlinarith [hΩ n hn, sq_nonneg t])))
  have hint_H : IntegrableOn H (Ioi 0) :=
    (integrable_exp_neg_mul_sq (by positivity : 0 < 0.25 * ΩHd)).integrableOn.mono'
      hH_cont.aestronglyMeasurable (ae_of_all _ fun t ↦ by
        rw [Real.norm_of_nonneg (hH_pos t).le]; simpa [neg_mul] using hH_le t)
  have hc : (0 : ℝ) < 0.125 * ΩHd := by positivity
  let M : ℝ := max 1 (1 / (0.125 * ΩHd))
  have hint_tH : IntegrableOn (fun t ↦ t * ‖H t‖) (Ioi 0) := by
    refine ((integrable_exp_neg_mul_sq hc).const_mul M).integrableOn.mono'
      (continuous_id.mul hH_cont.norm).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    have hM0 : 0 ≤ M := le_trans zero_le_one (le_max_left _ _)
    rw [Real.norm_of_nonneg (mul_nonneg ht.le (norm_nonneg _)), Real.norm_of_nonneg (hH_pos t).le]
    have ht_bound : t ≤ M * Real.exp ((0.125 * ΩHd) * t ^ 2) := by
      have h1 : (1 : ℝ) ≤ M := le_max_left _ _
      have h2 : 1 ≤ M * (0.125 * ΩHd) :=
        calc (1 : ℝ) = (1 / (0.125 * ΩHd)) * (0.125 * ΩHd) := by field_simp [hc.ne']
          _ ≤ M * (0.125 * ΩHd) := mul_le_mul_of_nonneg_right (le_max_right _ _) hc.le
      calc t ≤ 1 + t ^ 2 := by nlinarith [sq_nonneg (t - 1 / 2)]
        _ ≤ M * 1 + (M * (0.125 * ΩHd)) * t ^ 2 := by nlinarith [sq_nonneg t]
        _ = M * (1 + (0.125 * ΩHd) * t ^ 2) := by ring
        _ ≤ M * Real.exp ((0.125 * ΩHd) * t ^ 2) := mul_le_mul_of_nonneg_left
            (by linarith [Real.add_one_le_exp ((0.125 * ΩHd) * t ^ 2)]) hM0
    calc t * H t ≤ t * Real.exp (-0.25 * ΩHd * t ^ 2) := mul_le_mul_of_nonneg_left (hH_le t) ht.le
      _ ≤ (M * Real.exp ((0.125 * ΩHd) * t ^ 2)) * Real.exp (-0.25 * ΩHd * t ^ 2) :=
          mul_le_mul_of_nonneg_right ht_bound (Real.exp_pos _).le
      _ = M * Real.exp (-(0.125 * ΩHd) * t ^ 2) := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  have hint_tH_plain : IntegrableOn (fun t ↦ t * H t) (Ioi 0) := hint_tH.congr_fun
    (fun t _ ↦ by dsimp only; rw [Real.norm_of_nonneg (hH_pos t).le]) measurableSet_Ioi
  have hpos_int : 0 < ∫ t in Ioi (0 : ℝ), t * H t := by
    have hsub : Ioo (1 : ℝ) 2 ⊆ Ioi 0 := fun t ht ↦ zero_lt_one.trans ht.1
    have hmono_set := setIntegral_mono_set hint_tH_plain
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ mul_nonneg ht.le (hH_pos t).le)
      (Eventually.of_forall hsub)
    have hlower : ∀ t ∈ Ioo (1 : ℝ) 2, H 2 ≤ t * H t := fun t ht ↦ by
      have ht2 : t ^ 2 ≤ 2 ^ 2 := by nlinarith [ht.1, ht.2]
      have hH2 : H 2 ≤ H t := by
        rw [hH_eq 2, hH_eq t]
        exact mul_le_mul (Real.exp_le_exp.mpr (by nlinarith [hΩHd])) (Finset.prod_le_prod₀
          (fun n hn ↦ by have := hΩ n hn; positivity)
          (fun n hn ↦ (inv_le_inv₀ (by have := hΩ n hn; positivity)
            (by have := hΩ n hn; positivity)).mpr (by have := hΩ n hn; nlinarith)))
          (Finset.prod_nonneg fun n hn ↦ by have := hΩ n hn; positivity) (Real.exp_pos _).le
      exact (one_mul _).symm.le.trans (mul_le_mul ht.1.le hH2 (hH_pos 2).le
        (zero_le_one.trans ht.1.le))
    have hmono_on := setIntegral_mono_on (integrableOn_const (hs := measure_Ioo_lt_top.ne))
      (hint_tH_plain.mono_set hsub) measurableSet_Ioo hlower
    have hconst_val : ∫ _ in Ioo (1 : ℝ) 2, H 2 = H 2 := by
      rw [setIntegral_const, Measure.real_def, Real.volume_Ioo,
        ENNReal.toReal_ofReal (by norm_num)]; norm_num
    linarith [hH_pos 2]
  exact ⟨hH_cont, hint_H, hint_tH, hpos_int⟩

private lemma nakagamiMeasure_Icc_lower {m Ω a b : ℝ} (hm : 0 < m) (hΩ : 0 < Ω)
    (ha : 0 < a) (hab : a ≤ b) :
    ∃ c > 0, ∀ u v : ℝ, a ≤ u → u ≤ v → v ≤ b →
      ENNReal.ofReal (c * (v - u)) ≤ TauCeti.Probability.nakagamiMeasure m Ω (Icc u v) := by
  let f : ℝ → ℝ := fun x ↦
    2 * (m / Ω) ^ m / Real.Gamma m * x ^ (2 * m - 1) * Real.exp (-(m / Ω * x ^ 2))
  have hf_cont : ContinuousOn f (Icc a b) := ((continuousOn_const.mul
    ((continuousOn_id (α := ℝ)).rpow_const fun x (hx : x ∈ Icc a b) ↦
      Or.inl (lt_of_lt_of_le ha hx.1).ne')).mul (by fun_prop))
  obtain ⟨x₀, hx₀, hx₀_min⟩ := isCompact_Icc.exists_isMinOn (s := Icc a b) ⟨a, le_rfl, hab⟩ hf_cont
  have hc : 0 < f x₀ := by have := lt_of_lt_of_le ha hx₀.1; dsimp only [f]; positivity
  refine ⟨f x₀, hc, fun u v hau huv hvb ↦ ?_⟩
  rw [TauCeti.Probability.nakagamiMeasure_eq_withDensity, withDensity_apply _ measurableSet_Icc]
  refine le_trans (by rw [setLIntegral_const, Real.volume_Icc, ← ENNReal.ofReal_mul hc.le])
    (setLIntegral_mono' measurableSet_Icc fun x hx ↦ ?_)
  rw [TauCeti.Probability.nakagamiPDF_of_pos hm hΩ (lt_of_lt_of_le ha (hau.trans hx.1))]
  exact ENNReal.ofReal_le_ofReal (hx₀_min ⟨hau.trans hx.1, hx.2.trans hvb⟩)

private lemma nakagamiMeasure_Icc_pos {m Ω a b : ℝ} (hm : 0 < m) (hΩ : 0 < Ω)
    (ha : 0 < a) (hab : a < b) : 0 < TauCeti.Probability.nakagamiMeasure m Ω (Icc a b) := by
  obtain ⟨c, hc, hcc⟩ := nakagamiMeasure_Icc_lower hm hΩ ha hab.le
  exact lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (mul_pos hc (sub_pos.mpr hab)))
    (hcc a b le_rfl hab.le le_rfl)

private lemma norm_polarVec2D_sub_polarVec2D_le {r₁ θ₁ r₂ θ₂ : ℝ} (hr₂ : 0 ≤ r₂) :
    ‖MeasureTheory.polarVec2D r₁ θ₁ - MeasureTheory.polarVec2D r₂ θ₂‖ ≤
      |r₁ - r₂| + 2 * r₂ * |θ₁ - θ₂| := by
  have hsplit : MeasureTheory.polarVec2D r₁ θ₁ - MeasureTheory.polarVec2D r₂ θ₂ =
      MeasureTheory.polarVec2D (r₁ - r₂) θ₁ +
        (MeasureTheory.polarVec2D r₂ θ₁ - MeasureTheory.polarVec2D r₂ θ₂) := by
    ext i; fin_cases i <;> simp [sub_mul]
  have h2 : ‖MeasureTheory.polarVec2D r₂ θ₁ - MeasureTheory.polarVec2D r₂ θ₂‖ ≤
      2 * r₂ * |θ₁ - θ₂| := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [PiLp.sub_apply, MeasureTheory.polarVec2D_apply_zero,
      MeasureTheory.polarVec2D_apply_one, Real.norm_eq_abs, sq_abs]
    have h0 : (r₂ * Real.cos θ₁ - r₂ * Real.cos θ₂) ^ 2 ≤ (r₂ * |θ₁ - θ₂|) ^ 2 := by
      rw [show r₂ * Real.cos θ₁ - r₂ * Real.cos θ₂ = r₂ * (Real.cos θ₁ - Real.cos θ₂) by ring,
        mul_pow, mul_pow, ← sq_abs (Real.cos θ₁ - Real.cos θ₂)]
      have hlo : -|θ₁ - θ₂| ≤ |Real.cos θ₁ - Real.cos θ₂| := by
        linarith [abs_nonneg (Real.cos θ₁ - Real.cos θ₂), abs_nonneg (θ₁ - θ₂)]
      exact mul_le_mul_of_nonneg_left
        (sq_le_sq' hlo (Real.abs_cos_sub_cos_le θ₁ θ₂)) (sq_nonneg r₂)
    have h1 : (r₂ * Real.sin θ₁ - r₂ * Real.sin θ₂) ^ 2 ≤ (r₂ * |θ₁ - θ₂|) ^ 2 := by
      rw [show r₂ * Real.sin θ₁ - r₂ * Real.sin θ₂ = r₂ * (Real.sin θ₁ - Real.sin θ₂) by ring,
        mul_pow, mul_pow, ← sq_abs (Real.sin θ₁ - Real.sin θ₂)]
      have hlo : -|θ₁ - θ₂| ≤ |Real.sin θ₁ - Real.sin θ₂| := by
        linarith [abs_nonneg (Real.sin θ₁ - Real.sin θ₂), abs_nonneg (θ₁ - θ₂)]
      exact mul_le_mul_of_nonneg_left
        (sq_le_sq' hlo (Real.abs_sin_sub_sin_le θ₁ θ₂)) (sq_nonneg r₂)
    nlinarith [sq_nonneg (r₂ * |θ₁ - θ₂|)]
  exact (hsplit ▸ norm_add_le _ _).trans (by rw [MeasureTheory.norm_polarVec2D]; linarith)

private lemma rpsNoDirect_fiber_lower {mH ΩH cH r Rmax gj : ℝ} {u : EuclideanSpace ℝ (Fin 2)}
    (hcH_pos : 0 < cH) (hcH : ∀ a b : ℝ, 3 ≤ a → a ≤ b → b ≤ 2 * Rmax + 1 →
      ENNReal.ofReal (cH * (b - a)) ≤ TauCeti.Probability.nakagamiMeasure mH ΩH (Icc a b))
    (hr0 : 0 < r) (hr1 : r ≤ 1) (hRmax : 10 ≤ Rmax)
    (hu_lo : 4 ≤ ‖u‖) (hu_hi : ‖u‖ ≤ Rmax) (hgj_lo : 1 / 2 ≤ gj) (hgj_hi : gj ≤ 1) :
    ∃ I_H I_θ : Set ℝ,
      ENNReal.ofReal (cH * r) ≤ TauCeti.Probability.nakagamiMeasure mH ΩH I_H ∧
      ENNReal.ofReal (r / (8 * π * Rmax)) ≤ TauCeti.Probability.uniformMeasure 0 (2 * π) I_θ ∧
      (∀ h ∈ I_H, ∀ φ ∈ I_θ, ‖MeasureTheory.polarVec2D (h * gj) φ - u‖ ≤ r) := by
  obtain ⟨θu, hθu0, hθu2pi, hθu_eq⟩ := exists_polarVec2D_Ico u
  let I_H : Set ℝ := Icc (‖u‖ / gj - r / (2 * gj)) (‖u‖ / gj + r / (2 * gj))
  let δθ : ℝ := r / (4 * Rmax)
  let I_θ : Set ℝ := if θu ≤ π then Ioo θu (θu + δθ) else Ioo (θu - δθ) θu
  have hgj_pos : 0 < gj := by linarith
  have hδ_pos : 0 < δθ := div_pos hr0 (by linarith)
  refine ⟨I_H, I_θ, ?_, ?_, ?_⟩
  · have h1 : (4 : ℝ) ≤ ‖u‖ / gj := (le_div_iff₀ hgj_pos).mpr (by nlinarith)
    have h2 : ‖u‖ / gj ≤ 2 * Rmax := (div_le_iff₀ hgj_pos).mpr (by nlinarith)
    have h3 : r / (2 * gj) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    have hlen : r ≤ (‖u‖ / gj + r / (2 * gj)) - (‖u‖ / gj - r / (2 * gj)) := by
      rw [show (‖u‖ / gj + r / (2 * gj)) - (‖u‖ / gj - r / (2 * gj)) = r / gj by ring]
      exact (le_div_iff₀ hgj_pos).mpr (mul_le_of_le_one_right hr0.le hgj_hi)
    exact (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hlen hcH_pos.le)).trans
      (hcH _ _ (by linarith) (by linarith [div_nonneg hr0.le (by positivity : 0 ≤ 2 * gj)])
        (by linarith))
  · have hδ_lt_pi : δθ < π := by
      have h1 : δθ ≤ 1 / 40 := by
        dsimp only [δθ]; rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
      linarith [Real.two_le_pi]
    rw [TauCeti.Probability.uniformMeasure_apply]
    have hlen_eq : volume (I_θ ∩ Ioc 0 (2 * π)) = ENNReal.ofReal δθ := by
      dsimp only [I_θ]; split_ifs with hθ
      · have hsub : Ioo θu (θu + δθ) ⊆ Ioc 0 (2 * π) := fun x hx ↦
          ⟨lt_of_le_of_lt hθu0 hx.1, hx.2.le.trans (by linarith [Real.two_le_pi])⟩
        rw [Set.inter_eq_left.mpr hsub, Real.volume_Ioo, add_sub_cancel_left]
      · have hsub : Ioo (θu - δθ) θu ⊆ Ioc 0 (2 * π) := fun x hx ↦
          ⟨lt_of_lt_of_le (by linarith [Real.two_le_pi]) hx.1.le, (hx.2.trans hθu2pi).le⟩
        rw [Set.inter_eq_left.mpr hsub, Real.volume_Ioo, sub_sub_cancel]
    rw [hlen_eq, sub_zero, ← ENNReal.ofReal_inv_of_pos (by positivity : 0 < 2 * π),
      ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (le_of_eq (by
      dsimp only [δθ]; field_simp [Real.pi_ne_zero, show Rmax ≠ 0 by linarith]; ring))
  · intro h hh φ hφ
    have habs : |h - ‖u‖ / gj| ≤ r / (2 * gj) :=
      abs_sub_le_iff.mpr ⟨by linarith [hh.2], by linarith [hh.1]⟩
    have hrad_diff : |h * gj - ‖u‖| ≤ r / 2 :=
      calc |h * gj - ‖u‖| = |gj * (h - ‖u‖ / gj)| := by congr 1; field_simp [hgj_pos.ne']
        _ = gj * |h - ‖u‖ / gj| := by rw [abs_mul, abs_of_pos hgj_pos]
        _ ≤ gj * (r / (2 * gj)) := mul_le_mul_of_nonneg_left habs hgj_pos.le
        _ = r / 2 := by field_simp [hgj_pos.ne']
    have hang_diff : |φ - θu| ≤ δθ := by
      dsimp only [I_θ] at hφ
      split_ifs at hφ <;> exact abs_le.mpr ⟨by linarith [hφ.1], by linarith [hφ.2]⟩
    have hang_prod : 2 * ‖u‖ * |φ - θu| ≤ 2 * Rmax * δθ := mul_le_mul
      (mul_le_mul_of_nonneg_left hu_hi (by norm_num)) hang_diff (abs_nonneg _) (by positivity)
    rw [← hθu_eq]; exact (norm_polarVec2D_sub_polarVec2D_le (norm_nonneg _)).trans
      (by have : r / 2 + 2 * Rmax * δθ = r := by
            dsimp only [δθ]; field_simp [show Rmax ≠ 0 by linarith]; ring
          linarith)

private noncomputable def rpsNoDirectPiCoord {ι : Type*} (s : Finset ι) (mH mG ΩH ΩG : ι → ℝ) :
    s × Fin 3 → Measure ℝ := fun k ↦ match k.2 with
  | 0 => TauCeti.Probability.nakagamiMeasure (mH k.1.1) (ΩH k.1.1)
  | 1 => TauCeti.Probability.nakagamiMeasure (mG k.1.1) (ΩG k.1.1)
  | 2 => TauCeti.Probability.uniformMeasure 0 (2 * π)

private lemma isProbabilityMeasure_rpsNoDirectPiCoord {ι : Type*} (s : Finset ι)
    {mH mG ΩH ΩG : ι → ℝ} (hmH : ∀ n ∈ s, 0 < mH n) (hmG : ∀ n ∈ s, 0 < mG n)
    (hΩH : ∀ n ∈ s, 0 < ΩH n) (hΩG : ∀ n ∈ s, 0 < ΩG n) (k : s × Fin 3) :
    IsProbabilityMeasure (rpsNoDirectPiCoord s mH mG ΩH ΩG k) := by
  rcases k with ⟨n, c⟩; fin_cases c
  · exact TauCeti.Probability.isProbabilityMeasure_nakagamiMeasure (hmH n.1 n.2) (hΩH n.1 n.2)
  · exact TauCeti.Probability.isProbabilityMeasure_nakagamiMeasure (hmG n.1 n.2) (hΩG n.1 n.2)
  · exact TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by positivity)

private lemma rpsNoDirect_pi_closedBall_lower {ι : Type*} (s : Finset ι) (hs : 2 ≤ s.card)
    {mH mG ΩH ΩG : ι → ℝ} (hmH : ∀ n ∈ s, 0 < mH n) (hmG : ∀ n ∈ s, 0 < mG n)
    (hΩH : ∀ n ∈ s, 0 < ΩH n) (hΩG : ∀ n ∈ s, 0 < ΩG n) :
    let μ_coord := rpsNoDirectPiCoord s mH mG ΩH ΩG
    let P : Measure ((s × Fin 3) → ℝ) := Measure.pi μ_coord
    let V : ((s × Fin 3) → ℝ) → EuclideanSpace ℝ (Fin 2) := rpsVector_noDirect
      (Finset.univ : Finset s) (fun n ω ↦ ω (n, 0)) (fun n ω ↦ ω (n, 1)) (fun n ω ↦ ω (n, 2))
    ∃ c₀ > 0, ∀ r : ℝ, 0 < r → r ≤ 1 → c₀ * r ^ 2 ≤ P.real {ω | ‖V ω‖ ≤ r} := by
  classical
  intro μ_coord P V
  have : ∀ k, IsProbabilityMeasure (μ_coord k) :=
    isProbabilityMeasure_rpsNoDirectPiCoord s hmH hmG hΩH hΩG
  obtain ⟨i₀, hi₀, j₀, hj₀, hij₀⟩ := Finset.one_lt_card.mp (by omega : 1 < s.card)
  let i : s := ⟨i₀, hi₀⟩; let j : s := ⟨j₀, hj₀⟩
  have hij : i ≠ j := fun h ↦ hij₀ (congrArg Subtype.val h)
  let s' : Finset s := (Finset.univ.erase j).erase i
  let M : ℝ := 4 * (s.card : ℝ) + 2; let Rmax : ℝ := 3 * M + 4
  have hM_ge : 2 ≤ M := by dsimp only [M]; linarith [Nat.cast_nonneg (α := ℝ) s.card]
  have hRmax_ge : 10 ≤ Rmax := by dsimp only [Rmax]; linarith
  let p_j : s × Fin 3 → Prop := fun k ↦ k.1 = j ∧ (k.2 = 0 ∨ k.2 = 2)
  let e_split := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : s × Fin 3 ↦ ℝ) p_j
  have he_symm : ∀ (x : {k // p_j k} → ℝ) (y : {k // ¬ p_j k} → ℝ) (k : s × Fin 3),
      e_split.symm (x, y) k = if hk : p_j k then x ⟨k, hk⟩ else y ⟨k, hk⟩ := fun _ _ _ ↦ rfl
  let P₁ : Measure ({k // p_j k} → ℝ) := Measure.pi fun k ↦ μ_coord k.1
  let P₂ : Measure ({k // ¬ p_j k} → ℝ) := Measure.pi fun k ↦ μ_coord k.1
  have hmp_split : MeasurePreserving e_split.symm (P₁.prod P₂) P :=
    (measurePreserving_piEquivPiSubtypeProd μ_coord p_j).symm
  let box : (k : {k // ¬ p_j k}) → Set ℝ := fun k ↦
    if k.1.1 = i ∧ k.1.2 = 0 then Icc (M + 2) (M + 3) else if k.1.1 = j ∧ k.1.2 = 1 then
      Icc (1 / 2) 1 else if k.1.2 = 2 then Icc 0 1 else Icc 1 2
  let B_rest : Set ({k // ¬ p_j k} → ℝ) := Set.univ.pi box
  have hB_pos : 0 < P₂ B_rest := by
    rw [pos_iff_ne_zero, Measure.pi_pi, Finset.prod_ne_zero_iff]; intro k _; rw [← pos_iff_ne_zero]
    dsimp only [box]; split_ifs with h1 h2 h3
    · rw [show μ_coord k.1 = TauCeti.Probability.nakagamiMeasure (mH k.1.1.1) (ΩH k.1.1.1) by
        simp [μ_coord, rpsNoDirectPiCoord, h1.2]]
      exact nakagamiMeasure_Icc_pos (hmH _ k.1.1.2) (hΩH _ k.1.1.2) (by linarith) (by linarith)
    · rw [show μ_coord k.1 = TauCeti.Probability.nakagamiMeasure (mG k.1.1.1) (ΩG k.1.1.1) by
        simp [μ_coord, rpsNoDirectPiCoord, h2.2]]
      exact nakagamiMeasure_Icc_pos (hmG _ k.1.1.2) (hΩG _ k.1.1.2) (by norm_num) (by norm_num)
    · rw [show μ_coord k.1 = TauCeti.Probability.uniformMeasure 0 (2 * π) by
        simp [μ_coord, rpsNoDirectPiCoord, h3], TauCeti.Probability.uniformMeasure_apply]
      have hsub : Ioc (0 : ℝ) 1 ⊆ Icc (0 : ℝ) 1 ∩ Ioc 0 (2 * π) := fun x hx ↦
        ⟨⟨hx.1.le, hx.2⟩, hx.1, hx.2.trans (by linarith [Real.two_le_pi])⟩
      have hvol : ENNReal.ofReal 1 ≤ volume (Icc (0 : ℝ) 1 ∩ Ioc 0 (2 * π)) := by
        simpa [Real.volume_Ioc] using (measure_mono hsub : volume (Ioc (0 : ℝ) 1) ≤ _)
      exact ENNReal.mul_pos (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top)
        (lt_of_lt_of_le (ENNReal.ofReal_pos.mpr one_pos) hvol).ne'
    · rcases k with ⟨⟨n, ⟨c, hc⟩⟩, _⟩; interval_cases c
      · exact nakagamiMeasure_Icc_pos (hmH n.1 n.2) (hΩH n.1 n.2) one_pos (by norm_num)
      · exact nakagamiMeasure_Icc_pos (hmG n.1 n.2) (hΩG n.1 n.2) one_pos (by norm_num)
      · exact absurd rfl h3
  obtain ⟨cH, hcH_pos, hcH⟩ := nakagamiMeasure_Icc_lower (hmH j.1 hj₀) (hΩH j.1 hj₀)
    (a := 3) (b := 2 * Rmax + 1) (by norm_num) (by linarith)
  let c₀ : ℝ := (P₂ B_rest).toReal * (cH / (8 * π * Rmax))
  have hc_rest_pos : 0 < (P₂ B_rest).toReal :=
    ENNReal.toReal_pos hB_pos.ne' (measure_ne_top P₂ B_rest)
  refine ⟨c₀, by positivity, fun r hr0 hr1 ↦ ?_⟩
  have hV_meas : Measurable V := by
    dsimp only [V]; rw [rpsVector_noDirect_def]
    exact Finset.measurable_fun_sum Finset.univ fun n _ ↦ MeasureTheory.measurable_polarVec2D.comp
      (Measurable.prodMk (Measurable.mul (measurable_pi_apply (n, 0)) (measurable_pi_apply (n, 1)))
        (measurable_pi_apply (n, 2)))
  have hE_eq : {ω | ‖V ω‖ ≤ r} = V ⁻¹' Metric.closedBall 0 r := by
    ext ω; simp [Metric.closedBall, dist_zero_right]
  have hE_meas : MeasurableSet {ω | ‖V ω‖ ≤ r} := hE_eq ▸ hV_meas measurableSet_closedBall
  rw [measureReal_def, ← hmp_split.measure_preimage hE_meas.nullMeasurableSet,
    Measure.prod_apply_symm (hE_meas.preimage e_split.symm.measurable)]
  let vec : ((s × Fin 3) → ℝ) → s → EuclideanSpace ℝ (Fin 2) := fun ω n ↦
    MeasureTheory.polarVec2D (ω (n, 0) * ω (n, 1)) (ω (n, 2))
  let u_of : ({k // ¬ p_j k} → ℝ) → EuclideanSpace ℝ (Fin 2) := fun y ↦
    -(∑ n ∈ Finset.univ.erase j, vec (e_split.symm (0, y)) n)
  have hy_prop : ∀ y ∈ B_rest, 4 ≤ ‖u_of y‖ ∧ ‖u_of y‖ ≤ Rmax ∧
      (1 / 2 : ℝ) ≤ e_split.symm (0, y) (j, 1) ∧ e_split.symm (0, y) (j, 1) ≤ 1 := by
    intro y hy; have hy_mem : ∀ k, y k ∈ box k := fun k ↦ hy k (Set.mem_univ k)
    have hGj_eq : e_split.symm (0, y) (j, 1) = y ⟨(j, 1), by simp [p_j]⟩ := by simp [he_symm, p_j]
    have hGj_mem : y ⟨(j, 1), by simp [p_j]⟩ ∈ Icc (1 / 2 : ℝ) 1 := by
      simpa [box, hij.symm] using hy_mem ⟨(j, 1), by simp [p_j]⟩
    have hw_bound : ‖∑ n ∈ s', vec (e_split.symm (0, y)) n‖ ≤ 4 * (s.card : ℝ) :=
      (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ ↦ (4 : ℝ)) fun n hn ↦ by
        have hni := (Finset.mem_erase.mp hn).1
        have hnj := (Finset.mem_erase.mp (Finset.mem_erase.mp hn).2).1
        have hH_mem : e_split.symm (0, y) (n, 0) ∈ Icc (1 : ℝ) 2 := by
          simpa [he_symm, p_j, hnj, box, hni] using hy_mem ⟨(n, 0), by simp [p_j, hnj]⟩
        have hG_mem : e_split.symm (0, y) (n, 1) ∈ Icc (1 : ℝ) 2 := by
          simpa [he_symm, p_j, box, hnj] using hy_mem ⟨(n, 1), by simp [p_j]⟩
        dsimp only [vec]; rw [MeasureTheory.norm_polarVec2D, abs_of_nonneg (mul_nonneg
          (by linarith [hH_mem.1]) (by linarith [hG_mem.1]))]
        nlinarith [hH_mem.1, hH_mem.2, hG_mem.1, hG_mem.2]).trans (by
          rw [Finset.sum_const, nsmul_eq_mul]
          have hc := Finset.card_le_univ s'; rw [Fintype.card_coe] at hc
          nlinarith [show (s'.card : ℝ) ≤ s.card from Nat.cast_le.mpr hc]))
    have hi_H : e_split.symm (0, y) (i, 0) ∈ Icc (M + 2) (M + 3) := by
      simpa [he_symm, p_j, hij, box] using hy_mem ⟨(i, 0), by simp [p_j, hij]⟩
    have hi_G : e_split.symm (0, y) (i, 1) ∈ Icc (1 : ℝ) 2 := by
      simpa [he_symm, p_j, box, hij] using hy_mem ⟨(i, 1), by simp [p_j]⟩
    have hi_lo : M + 2 ≤ ‖vec (e_split.symm (0, y)) i‖ := by
      dsimp only [vec]; rw [MeasureTheory.norm_polarVec2D, abs_of_nonneg (mul_nonneg
        (by linarith [hi_H.1]) (by linarith [hi_G.1]))]; nlinarith [hi_H.1, hi_G.1]
    have hi_hi : ‖vec (e_split.symm (0, y)) i‖ ≤ 2 * M + 6 := by
      dsimp only [vec]; rw [MeasureTheory.norm_polarVec2D, abs_of_nonneg (mul_nonneg
        (by linarith [hi_H.1]) (by linarith [hi_G.1]))]; nlinarith [hi_H.1, hi_H.2, hi_G.1, hi_G.2]
    have hu_eq : u_of y = -(vec (e_split.symm (0, y)) i + ∑ n ∈ s', vec (e_split.symm (0, y)) n) :=
      by dsimp only [u_of, s']; rw [Finset.add_sum_erase _ _ (Finset.mem_erase.mpr
        ⟨hij, Finset.mem_univ _⟩)]
    rw [hu_eq, norm_neg]
    have htri_lo := norm_sub_norm_le (vec (e_split.symm (0, y)) i)
      (-(∑ n ∈ s', vec (e_split.symm (0, y)) n)); rw [sub_neg_eq_add, norm_neg] at htri_lo
    have htri_hi := norm_add_le (vec (e_split.symm (0, y)) i)
      (∑ n ∈ s', vec (e_split.symm (0, y)) n)
    refine ⟨?_, ?_, hGj_eq ▸ hGj_mem.1, hGj_eq ▸ hGj_mem.2⟩
    · have := (sub_le_sub hi_lo hw_bound).trans htri_lo; dsimp only [M] at this ⊢; linarith
    · have h_ub := htri_hi.trans (add_le_add hi_hi hw_bound)
      dsimp only [Rmax, M] at h_ub ⊢; linarith
  have h_inner : ∀ y ∈ B_rest, ENNReal.ofReal ((cH / (8 * π * Rmax)) * r ^ 2) ≤
      P₁ ((fun x ↦ (x, y)) ⁻¹' (e_split.symm ⁻¹' {ω | ‖V ω‖ ≤ r})) := fun y hy ↦ by
    obtain ⟨hu_lo, hu_hi, hgj_lo, hgj_hi⟩ := hy_prop y hy
    obtain ⟨I_H, I_θ, hH_m, hphi_m, hball⟩ := rpsNoDirect_fiber_lower hcH_pos hcH hr0 hr1
      hRmax_ge hu_lo hu_hi hgj_lo hgj_hi
    let kH : {k // p_j k} := ⟨(j, 0), by simp [p_j]⟩
    let kphi : {k // p_j k} := ⟨(j, 2), by simp [p_j]⟩
    let B_j : Set ({k // p_j k} → ℝ) := Set.univ.pi fun k ↦ if k.1.2 = 0 then I_H else I_θ
    have hsub_prod : B_j ⊆ (fun x ↦ (x, y)) ⁻¹' (e_split.symm ⁻¹' {ω | ‖V ω‖ ≤ r}) := by
      intro x hx; change ‖V (e_split.symm (x, y))‖ ≤ r
      have hh : x kH ∈ I_H := by simpa [kH] using hx kH (Set.mem_univ kH)
      have hφ : x kphi ∈ I_θ := by simpa [kphi] using hx kphi (Set.mem_univ kphi)
      have hV_eq : V (e_split.symm (x, y)) =
          MeasureTheory.polarVec2D (x kH * e_split.symm (0, y) (j, 1)) (x kphi) - u_of y := by
        dsimp only [V, u_of]
        rw [rpsVector_noDirect_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
        have hsum_eq : ∑ n ∈ Finset.univ.erase j, vec (e_split.symm (x, y)) n = -u_of y := by
          rw [neg_neg]; refine Finset.sum_congr rfl fun n hn ↦ ?_
          have hnj := (Finset.mem_erase.mp hn).1; simp [vec, he_symm, p_j, hnj]
        have hj0 : e_split.symm (x, y) (j, 0) = x kH := by simp [he_symm, p_j, kH]
        have hj1 : e_split.symm (x, y) (j, 1) = e_split.symm (0, y) (j, 1) := by simp [he_symm, p_j]
        have hj2 : e_split.symm (x, y) (j, 2) = x kphi := by simp [he_symm, p_j, kphi]
        change vec (e_split.symm (x, y)) j +
          ∑ n ∈ Finset.univ.erase j, vec (e_split.symm (x, y)) n = _
        rw [hsum_eq]; dsimp only [vec]; rw [hj0, hj1, hj2, sub_eq_add_neg]
      rw [hV_eq]; exact hball (x kH) hh (x kphi) hφ
    have huniv_eq : (Finset.univ : Finset {k // p_j k}) = {kH, kphi} := by
      ext ⟨⟨a, c⟩, ha⟩; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
        true_iff, Subtype.mk.injEq, Prod.mk.injEq, kH, kphi]
      rcases ha with ⟨rfl, rfl | rfl⟩ <;> simp
    have hP1 : P₁ B_j = μ_coord kH.1 I_H * μ_coord kphi.1 I_θ := by
      dsimp only [P₁, B_j]
      rw [Measure.pi_pi, huniv_eq, Finset.prod_pair (by simp [kH, kphi])]; simp [kH, kphi]
    have hH_mass' : ENNReal.ofReal (cH * r) ≤ μ_coord kH.1 I_H := by
      simpa [μ_coord, rpsNoDirectPiCoord, kH] using hH_m
    have hphi_mass' : ENNReal.ofReal (r / (8 * π * Rmax)) ≤ μ_coord kphi.1 I_θ := by
      simpa [μ_coord, rpsNoDirectPiCoord, kphi] using hphi_m
    refine le_trans ?_ (le_trans (hP1 ▸ mul_le_mul' hH_mass' hphi_mass') (measure_mono hsub_prod))
    rw [← ENNReal.ofReal_mul (by positivity)]; exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))
  have h_int_ge : P₂ B_rest * ENNReal.ofReal ((cH / (8 * π * Rmax)) * r ^ 2) ≤
      ∫⁻ y, P₁ ((fun x ↦ (x, y)) ⁻¹' (e_split.symm ⁻¹' {ω | ‖V ω‖ ≤ r})) ∂P₂ :=
    calc P₂ B_rest * ENNReal.ofReal ((cH / (8 * π * Rmax)) * r ^ 2)
      _ = ∫⁻ _ in B_rest, ENNReal.ofReal ((cH / (8 * π * Rmax)) * r ^ 2) ∂P₂ := by
          rw [setLIntegral_const, mul_comm]
      _ ≤ ∫⁻ y in B_rest, P₁ ((fun x ↦ (x, y)) ⁻¹' (e_split.symm ⁻¹' {ω | ‖V ω‖ ≤ r})) ∂P₂ :=
          setLIntegral_mono' (.univ_pi fun _ ↦ by dsimp [box]; split_ifs <;>
            exact measurableSet_Icc) h_inner
      _ ≤ ∫⁻ y, P₁ ((fun x ↦ (x, y)) ⁻¹' (e_split.symm ⁻¹' {ω | ‖V ω‖ ≤ r})) ∂P₂ :=
          setLIntegral_le_lintegral _ _
  have h_toReal := ENNReal.toReal_mono (by
    rw [← Measure.prod_apply_symm (hE_meas.preimage e_split.symm.measurable)]
    exact measure_ne_top _ _) h_int_ge
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at h_toReal
  simpa only [c₀, mul_assoc] using h_toReal

/-- Strict positivity of $\int_0^\infty t\,\mathcal{H}_{\mathrm{noDirect}}(t)\,\mathrm{d}t$
whenever $|s| \ge 2$, $m_{h_n}, m_{g_n}, \Omega_{h_n}, \Omega_{g_n} > 0$, and
$\sum_{n \in s} \min(m_{h_n}, m_{g_n}) > 1$ (Section IV-C, `RISCOMMLsubmitted.tex:231-233`). -/
theorem rpsCharacteristicHankel_noDirect_integral_pos {ι : Type*} (s : Finset ι)
    (hs : 2 ≤ s.card) {mH mG ΩH ΩG : ι → ℝ} (hmH : ∀ n ∈ s, 0 < mH n)
    (hmG : ∀ n ∈ s, 0 < mG n) (hΩH : ∀ n ∈ s, 0 < ΩH n) (hΩG : ∀ n ∈ s, 0 < ΩG n)
    (hsum : 1 < ∑ n ∈ s, min (mH n) (mG n)) :
    0 < ∫ t in Ioi (0 : ℝ), t * rpsCharacteristicHankel_noDirect s mH mG ΩH ΩG t := by
  classical
  let Hfn := rpsCharacteristicHankel_noDirect s mH mG ΩH ΩG
  have hH_int := (integrableOn_mul_rpsCharacteristicHankel_noDirect s hmH hmG hΩH hΩG hsum).2.2
  let μ_coord := rpsNoDirectPiCoord s mH mG ΩH ΩG
  have : ∀ k, IsProbabilityMeasure (μ_coord k) :=
    isProbabilityMeasure_rpsNoDirectPiCoord s hmH hmG hΩH hΩG
  let Ω₀ := (s × Fin 3) → ℝ; let P : Measure Ω₀ := Measure.pi μ_coord
  have : IsProbabilityMeasure P := inferInstance
  let H_rv : s → Ω₀ → ℝ := fun n ω ↦ ω (n, 0)
  let G_rv : s → Ω₀ → ℝ := fun n ω ↦ ω (n, 1)
  let phi_rv : s → Ω₀ → ℝ := fun n ω ↦ ω (n, 2)
  have hH_law : ∀ n ∈ (Finset.univ : Finset s),
      HasLaw (H_rv n) (TauCeti.Probability.nakagamiMeasure (mH n.1) (ΩH n.1)) P :=
    fun n _ ↦ (measurePreserving_eval μ_coord (n, 0)).hasLaw
  have hG_law : ∀ n ∈ (Finset.univ : Finset s),
      HasLaw (G_rv n) (TauCeti.Probability.nakagamiMeasure (mG n.1) (ΩG n.1)) P :=
    fun n _ ↦ (measurePreserving_eval μ_coord (n, 1)).hasLaw
  have hphi_law : ∀ n ∈ (Finset.univ : Finset s),
      HasLaw (phi_rv n) (TauCeti.Probability.uniformMeasure 0 (2 * π)) P :=
    fun n _ ↦ (measurePreserving_eval μ_coord (n, 2)).hasLaw
  have hindep_pi : iIndepFun (fun (k : ↥(Finset.univ : Finset s) × Fin 3) ↦ (match k.2 with
      | 0 => H_rv k.1.1 | 1 => G_rv k.1.1 | 2 => phi_rv k.1.1 : Ω₀ → ℝ)) P := by
    let e : ↥(Finset.univ : Finset s) × Fin 3 ≃ s × Fin 3 :=
      (Equiv.subtypeUnivEquiv fun _ : s ↦ Finset.mem_univ _).prodCongr (Equiv.refl _)
    refine ((ProbabilityTheory.iIndepFun_pi (μ := μ_coord) (X := fun _ x ↦ x)
      (fun _ ↦ aemeasurable_id)).precomp e.injective).congr fun k ↦ ae_of_all _ fun ω ↦ ?_
    rcases k with ⟨⟨n, _⟩, c⟩; fin_cases c <;> rfl
  let V : Ω₀ → EuclideanSpace ℝ (Fin 2) := rpsVector_noDirect Finset.univ H_rv G_rv phi_rv
  have hHfn_eq : rpsCharacteristicHankel_noDirect (Finset.univ : Finset s)
      (fun n ↦ mH n.1) (fun n ↦ mG n.1) (fun n ↦ ΩH n.1) (fun n ↦ ΩG n.1) = Hfn := by
    ext t; dsimp only [Hfn]
    rw [rpsCharacteristicHankel_noDirect_def, rpsCharacteristicHankel_noDirect_def,
      Finset.univ_eq_attach, Finset.prod_attach s fun n ↦
        doubleNakagamiHankelTransform (mH n) (mG n) (ΩH n) (ΩG n) t]
  have hcf : ∀ ξ : EuclideanSpace ℝ (Fin 2), charFun (P.map V) ξ = (Hfn ‖ξ‖ : ℂ) := fun ξ ↦ by
    rw [← hHfn_eq]
    exact charFun_map_rpsVector_noDirect_of_iIndepFun Finset.univ (fun n _ ↦ hmH n.1 n.2)
      (fun n _ ↦ hmG n.1 n.2) (fun n _ ↦ hΩH n.1 n.2) (fun n _ ↦ hΩG n.1 n.2)
      hH_law hG_law hphi_law hindep_pi ξ
  obtain ⟨hmapV, hg_nonneg, hg_cont⟩ := radialVector_map_eq_withDensity hcf hH_int
  let g : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦
    (2 * π)⁻¹ * ∫ t in Ioi (0 : ℝ), t * Real.besselJ 0 (t * ‖x‖) * Hfn t
  have hg0_val : g 0 = (2 * π)⁻¹ * ∫ t in Ioi (0 : ℝ), t * Hfn t := by dsimp only [g]; simp
  obtain ⟨c₀, hc₀_pos, hlower⟩ := rpsNoDirect_pi_closedBall_lower s hs hmH hmG hΩH hΩG
  by_contra h_not_pos
  have hg0_zero : g 0 = 0 := le_antisymm (by
    rw [hg0_val]; exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (not_lt.mp h_not_pos))
    (hg_nonneg 0)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hg_cont.continuousAt
    (c₀ / (4 * π)) (by positivity)
  let r : ℝ := min 1 (δ / 2); have hr_pos : 0 < r := lt_min zero_lt_one (by positivity)
  have h_lo := hlower r hr_pos (min_le_left _ _)
  have h_up : P.real {ω | ‖V ω‖ ≤ r} ≤ (c₀ / (4 * π)) * (π * r ^ 2) := by
    have hV_ae : AEMeasurable V P := aemeasurable_rpsVector_noDirect Finset.univ
      (fun n hn ↦ (hH_law n hn).aemeasurable) (fun n hn ↦ (hG_law n hn).aemeasurable)
      (fun n hn ↦ (hphi_law n hn).aemeasurable)
    have hcb : (P.map V) (Metric.closedBall 0 r) = P {ω | ‖V ω‖ ≤ r} := by
      rw [Measure.map_apply_of_aemeasurable hV_ae measurableSet_closedBall]
      simp only [Set.preimage, Metric.mem_closedBall, dist_zero_right]
    have hg_le_ball : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) r,
        g x ≤ c₀ / (4 * π) := fun x hx ↦ by
      have hdist := hδ ((Metric.mem_closedBall.mp hx).trans_lt
        ((min_le_right _ _).trans_lt (by linarith)))
      change |g x - g 0| < c₀ / (4 * π) at hdist; rw [hg0_zero, sub_zero] at hdist
      exact (le_abs_self (g x)).trans hdist.le
    have hmeas_le : P {ω | ‖V ω‖ ≤ r} ≤ ENNReal.ofReal (c₀ / (4 * π)) *
        volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) r) := by
      rw [← hcb, hmapV, withDensity_apply _ measurableSet_closedBall]
      exact (setLIntegral_mono' measurableSet_closedBall fun x hx ↦
        ENNReal.ofReal_le_ofReal (hg_le_ball x hx)).trans_eq (by rw [setLIntegral_const, mul_comm])
    rw [EuclideanSpace.volume_closedBall_fin_two 0 r, ← ENNReal.ofReal_pow hr_pos.le,
      ← ENNReal.ofReal_mul (sq_nonneg r), ← ENNReal.ofReal_mul (by positivity)] at hmeas_le
    have h_final := ENNReal.toReal_mono ENNReal.ofReal_ne_top hmeas_le
    rw [measureReal_def]
    exact h_final.trans_eq (by rw [ENNReal.toReal_ofReal (by positivity)]; ring)
  have hbad : c₀ * r ^ 2 ≤ (c₀ / 4) * r ^ 2 :=
    h_lo.trans (h_up.trans_eq (by field_simp [Real.pi_ne_zero]))
  nlinarith [sq_pos_of_pos hr_pos]

end

end Papers.arxiv_2309_11893
