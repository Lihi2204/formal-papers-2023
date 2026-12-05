module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Reynolds, "Extended
   Blumberg-Dieckmann Series", arXiv:2306.12565, https://arxiv.org/abs/2306.12565. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_12565.ComplexBeta
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Complex Slit-Plane Bounds for Example 6 (`arXiv:2306.12565`)

Auxiliary complex argument and slit-plane bounds establishing that all fractional-power bases and
the inner logarithmic argument in Example 6 (`main.tex:281-293`) stay inside `Complex.slitPlane`
across `{z : ℂ | 2 < z.re}`.

## Main declarations

- `Papers.arxiv_2306_12565.ex6Inner`: inner Gamma quotient appearing inside `3 * Complex.log` in
  Example 6 (`main.tex:287-291`).
- `Papers.arxiv_2306_12565.ex6Inner_eq`: definitional equation for `ex6Inner`.
- `Papers.arxiv_2306_12565.ex6_slitPlane_data`: proves `(z - 2) * (z - 1) ^ (1 / 2)`,
  `Gamma ((z - 2) / 2) / Gamma ((z - 1) / 2)`, and `ex6Inner z` all lie in `Complex.slitPlane`
  for `2 < z.re`.
-/

public section

open Complex Real

namespace Papers.arxiv_2306_12565

private lemma arg_cpow_ofReal_of_pos {u : ℂ} (hu : u ≠ 0) {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    (u ^ (r : ℂ)).arg = r * u.arg := by
  have hn : 0 < ‖u‖ ^ r := Real.rpow_pos_of_pos (norm_pos_iff.mpr hu) r
  have h1 : -Real.pi < r * u.arg := by
    have hlt := Complex.neg_pi_lt_arg u
    nlinarith [Real.pi_pos]
  have h2 : r * u.arg ≤ Real.pi := by
    have hle := Complex.arg_le_pi u
    nlinarith [Real.pi_pos]
  have heq : u ^ (r : ℂ) = ((‖u‖ ^ r : ℝ) : ℂ) *
      Complex.exp (((r * u.arg : ℝ) : ℂ) * Complex.I) := by
    rw [Complex.cpow_def_of_ne_zero hu,
      show Complex.log u = ((Real.log ‖u‖ : ℝ) : ℂ) + ((u.arg : ℝ) : ℂ) * Complex.I by
        apply Complex.ext <;> simp [Complex.log_re, Complex.log_im],
      add_mul, Complex.exp_add, ← Complex.ofReal_mul, ← Complex.ofReal_exp,
      ← Real.rpow_def_of_pos (norm_pos_iff.mpr hu)]
    congr 2; push_cast; ring
  rw [heq, Complex.exp_mul_I]
  exact Complex.arg_mul_cos_add_sin_mul_I hn ⟨h1, h2⟩

private lemma slitPlane_mul_of_arg {w₁ w₂ : ℂ} (hw₁ : w₁ ≠ 0) (hw₂ : w₂ ≠ 0)
    (hlo : -Real.pi < w₁.arg + w₂.arg) (hhi : w₁.arg + w₂.arg < Real.pi) :
    w₁ * w₂ ∈ Complex.slitPlane ∧ (w₁ * w₂).arg = w₁.arg + w₂.arg := by
  have hn : 0 < ‖w₁‖ * ‖w₂‖ := mul_pos (norm_pos_iff.mpr hw₁) (norm_pos_iff.mpr hw₂)
  have heq : w₁ * w₂ = ((‖w₁‖ * ‖w₂‖ : ℝ) : ℂ) *
      Complex.exp (((w₁.arg + w₂.arg : ℝ) : ℂ) * Complex.I) := by
    conv_lhs =>
      rw [← Complex.norm_mul_exp_arg_mul_I w₁, ← Complex.norm_mul_exp_arg_mul_I w₂]
    rw [show ((‖w₁‖ : ℂ) * Complex.exp ((w₁.arg : ℂ) * Complex.I)) *
        ((‖w₂‖ : ℂ) * Complex.exp ((w₂.arg : ℂ) * Complex.I)) =
        ((‖w₁‖ * ‖w₂‖ : ℝ) : ℂ) * (Complex.exp ((w₁.arg : ℂ) * Complex.I) *
          Complex.exp ((w₂.arg : ℂ) * Complex.I)) by push_cast; ring,
      ← Complex.exp_add]
    congr 2; push_cast; ring
  have harg : (w₁ * w₂).arg = w₁.arg + w₂.arg := by
    rw [heq, Complex.exp_mul_I]
    exact Complex.arg_mul_cos_add_sin_mul_I hn ⟨hlo, hhi.le⟩
  have hslit : w₁ * w₂ ∈ Complex.slitPlane := by
    rw [heq, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Complex.mem_slitPlane_iff]
    rcases lt_trichotomy (w₁.arg + w₂.arg) 0 with hlt | heq0 | hgt
    · right
      have hs : 0 < Real.sin (-(w₁.arg + w₂.arg)) :=
        Real.sin_pos_of_pos_of_lt_pi (neg_pos.mpr hlt) (by linarith)
      rw [Real.sin_neg] at hs
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re,
        Complex.add_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul, add_zero, mul_one]
      nlinarith
    · left
      rw [heq0, Real.cos_zero, Real.sin_zero]
      simp [hn]
    · right
      have hs : 0 < Real.sin (w₁.arg + w₂.arg) := Real.sin_pos_of_pos_of_lt_pi hgt hhi
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re,
        Complex.add_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul, add_zero, mul_one]
      nlinarith
  exact ⟨hslit, harg⟩

/-- Inner Gamma quotient appearing inside the logarithm of Example 6 (`main.tex:287-291`). -/
noncomputable def ex6Inner (z : ℂ) : ℂ :=
  (Real.sqrt 3 : ℂ) *
    (Complex.Gamma ((z - 2) / 2) / Complex.Gamma ((z - 1) / 2)) ^ (1 / 3 : ℂ) *
    Complex.Gamma ((z + 1) / 6) /
    (((z - 2) * (z - 1) ^ (1 / 2 : ℂ)) ^ (2 / 3 : ℂ) *
      Complex.Gamma ((z - 2) / 6))

/-- Definitional formula for `ex6Inner`. -/
lemma ex6Inner_eq (z : ℂ) :
    ex6Inner z =
      (Real.sqrt 3 : ℂ) *
        (Complex.Gamma ((z - 2) / 2) / Complex.Gamma ((z - 1) / 2)) ^ (1 / 3 : ℂ) *
        Complex.Gamma ((z + 1) / 6) /
        (((z - 2) * (z - 1) ^ (1 / 2 : ℂ)) ^ (2 / 3 : ℂ) *
          Complex.Gamma ((z - 2) / 6)) := by rfl

/-- On `{z : ℂ | 2 < z.re}`, all principal fractional-power bases and the inner argument
`ex6Inner z` of Example 6 lie in `Complex.slitPlane`. -/
theorem ex6_slitPlane_data {z : ℂ} (hz : 2 < z.re) :
    ((z - 2) * (z - 1) ^ (1 / 2 : ℂ) ∈ Complex.slitPlane) ∧
    (Complex.Gamma ((z - 2) / 2) / Complex.Gamma ((z - 1) / 2) ∈ Complex.slitPlane) ∧
    ex6Inner z ∈ Complex.slitPlane := by
  suffices hnonneg : ∀ {w : ℂ}, 2 < w.re → 0 ≤ w.im →
      ((w - 2) * (w - 1) ^ (1 / 2 : ℂ) ∈ Complex.slitPlane) ∧
      (Complex.Gamma ((w - 2) / 2) / Complex.Gamma ((w - 1) / 2) ∈ Complex.slitPlane) ∧
      ex6Inner w ∈ Complex.slitPlane by
    rcases le_or_gt 0 z.im with him | him
    · exact hnonneg hz him
    · have hconj := hnonneg (w := starRingEnd ℂ z) (by simpa using hz) (by simp [him.le])
      have hconj_slit : ∀ {u : ℂ}, starRingEnd ℂ u ∈ Complex.slitPlane → u ∈ Complex.slitPlane :=
        fun hu ↦ by
          rw [Complex.mem_slitPlane_iff] at hu ⊢
          rcases hu with hre | him'
          · exact Or.inl (by simpa using hre)
          · exact Or.inr (fun h ↦ him' (by simp [h]))
      have hw1 : (z - 1) ∈ Complex.slitPlane :=
        Complex.mem_slitPlane_iff.mpr (Or.inl (by simp; linarith))
      have hr12 : starRingEnd ℂ (1 / 2 : ℂ) = 1 / 2 := by
        rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, Complex.conj_ofReal]
      have hr13 : starRingEnd ℂ (1 / 3 : ℂ) = 1 / 3 := by
        rw [show (1 / 3 : ℂ) = ((1 / 3 : ℝ) : ℂ) by norm_num, Complex.conj_ofReal]
      have hr23 : starRingEnd ℂ (2 / 3 : ℂ) = 2 / 3 := by
        rw [show (2 / 3 : ℂ) = ((2 / 3 : ℝ) : ℂ) by norm_num, Complex.conj_ofReal]
      have hc1 : ((starRingEnd ℂ z - 2) * (starRingEnd ℂ z - 1) ^ (1 / 2 : ℂ)) =
          starRingEnd ℂ ((z - 2) * (z - 1) ^ (1 / 2 : ℂ)) := by
        have hzs : starRingEnd ℂ z - 1 = starRingEnd ℂ (z - 1) := by
          rw [map_sub, map_one]
        have hpow : (starRingEnd ℂ (z - 1)) ^ (1 / 2 : ℂ) =
            starRingEnd ℂ ((z - 1) ^ (1 / 2 : ℂ)) := by
          rw [Complex.conj_cpow _ _ (Complex.slitPlane_arg_ne_pi hw1), hr12]
        rw [hzs, hpow, map_mul, map_sub, map_ofNat]
      have hA_eq : Complex.Gamma ((starRingEnd ℂ z - 2) / 2) /
            Complex.Gamma ((starRingEnd ℂ z - 1) / 2) =
          starRingEnd ℂ (Complex.Gamma ((z - 2) / 2) / Complex.Gamma ((z - 1) / 2)) := by
        simp only [map_div₀, ← Complex.Gamma_conj, map_sub, map_ofNat, map_one]
      have hA_slit : Complex.Gamma ((z - 2) / 2) / Complex.Gamma ((z - 1) / 2) ∈
          Complex.slitPlane := hconj_slit (hA_eq ▸ hconj.2.1)
      have hc2 : (z - 2) * (z - 1) ^ (1 / 2 : ℂ) ∈ Complex.slitPlane :=
        hconj_slit (hc1 ▸ hconj.1)
      have hc_ex : ex6Inner (starRingEnd ℂ z) = starRingEnd ℂ (ex6Inner z) := by
        dsimp [ex6Inner]
        rw [hc1, hA_eq,
          Complex.conj_cpow _ _ (Complex.slitPlane_arg_ne_pi hA_slit), hr13,
          Complex.conj_cpow _ _ (Complex.slitPlane_arg_ne_pi hc2), hr23,
          show (starRingEnd ℂ z + 1) / 6 = starRingEnd ℂ ((z + 1) / 6) by
            simp only [map_div₀, map_add, map_one, map_ofNat],
          show (starRingEnd ℂ z - 2) / 6 = starRingEnd ℂ ((z - 2) / 6) by
            simp only [map_div₀, map_sub, map_ofNat],
          Complex.Gamma_conj, Complex.Gamma_conj]
        simp only [map_div₀, map_mul, Complex.conj_ofReal]
      exact ⟨hc2, hA_slit, hconj_slit (hc_ex ▸ hconj.2.2)⟩
  intro w hw hwm
  have hw2_re : 0 < (w - 2).re := by simp; linarith
  have hw1_re : 0 < (w - 1).re := by simp; linarith
  have hw2_ne : w - 2 ≠ 0 := fun h ↦ by rw [h, Complex.zero_re] at hw2_re; exact lt_irrefl 0 hw2_re
  have hw1_ne : w - 1 ≠ 0 := fun h ↦ by rw [h, Complex.zero_re] at hw1_re; exact lt_irrefl 0 hw1_re
  have harg_w2 : 0 ≤ (w - 2).arg ∧ (w - 2).arg < Real.pi / 2 :=
    ⟨Complex.arg_nonneg_iff.mpr (by simp [hwm]),
      (abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hw2_re))).2⟩
  have harg_w1 : 0 ≤ (w - 1).arg ∧ (w - 1).arg < Real.pi / 2 :=
    ⟨Complex.arg_nonneg_iff.mpr (by simp [hwm]),
      (abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hw1_re))).2⟩
  have hsqrt_ne : (w - 1) ^ (1 / 2 : ℂ) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hw1_ne)
  have harg_sqrt : 0 ≤ ((w - 1) ^ (1 / 2 : ℂ)).arg ∧
      ((w - 1) ^ (1 / 2 : ℂ)).arg < Real.pi / 4 := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
      arg_cpow_ofReal_of_pos hw1_ne (by norm_num) (by norm_num)]
    exact ⟨by linarith, by linarith⟩
  obtain ⟨hC_slit, hC_arg⟩ := slitPlane_mul_of_arg hw2_ne hsqrt_ne
    (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  set C : ℂ := (w - 2) * (w - 1) ^ (1 / 2 : ℂ)
  have hC_ne : C ≠ 0 := Complex.slitPlane_ne_zero hC_slit
  set D : ℂ := C ^ (2 / 3 : ℂ)
  have hD_ne : D ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hC_ne)
  have hD_arg : 0 ≤ D.arg ∧ D.arg < Real.pi / 2 := by
    rw [show D = C ^ ((2 / 3 : ℝ) : ℂ) by push_cast; rfl,
      arg_cpow_ofReal_of_pos hC_ne (by norm_num) (by norm_num)]
    exact ⟨by linarith, by linarith⟩
  have hD_re : 0 < D.re := (Complex.abs_arg_lt_pi_div_two_iff.mp
    (abs_lt.mpr ⟨by linarith [Real.pi_pos], hD_arg.2⟩)).resolve_right hD_ne
  have hD_im : 0 ≤ D.im := Complex.arg_nonneg_iff.mp hD_arg.1
  set F₃ : ℂ := D⁻¹
  have hF₃_ne : F₃ ≠ 0 := inv_ne_zero hD_ne
  have hF₃_re : 0 < F₃.re := by
    rw [Complex.inv_re]; exact div_pos hD_re (Complex.normSq_pos.mpr hD_ne)
  have hF₃_im : F₃.im ≤ 0 := by
    rw [Complex.inv_im, neg_div]
    exact neg_nonpos.mpr (div_nonneg hD_im (Complex.normSq_nonneg D))
  have hF₃_arg : -Real.pi / 2 < F₃.arg ∧ F₃.arg ≤ 0 := by
    refine ⟨by linarith [(abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hF₃_re))).1], ?_⟩
    rcases eq_or_lt_of_le hF₃_im with h0 | hlt
    · exact (Complex.arg_eq_zero_iff.mpr ⟨hF₃_re.le, h0⟩).le
    · exact (Complex.arg_neg_iff.mpr hlt).le
  have hw22_re : 0 < ((w - 2) / 2).re := by simp; linarith
  have hA_re : 0 < (Complex.Gamma ((w - 2) / 2) / Complex.Gamma ((w - 1) / 2)).re := by
    simpa only [show ((w - 2) / 2 + 1 / 2) = (w - 1) / 2 by ring] using
      re_gamma_div_gamma_add_half_pos hw22_re
  have hA_slit : Complex.Gamma ((w - 2) / 2) / Complex.Gamma ((w - 1) / 2) ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inl hA_re)
  have hA_ne : Complex.Gamma ((w - 2) / 2) / Complex.Gamma ((w - 1) / 2) ≠ 0 :=
    Complex.slitPlane_ne_zero hA_slit
  set F₁ : ℂ := (Complex.Gamma ((w - 2) / 2) / Complex.Gamma ((w - 1) / 2)) ^ (1 / 3 : ℂ)
  have hF₁_ne : F₁ ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hA_ne)
  have hF₁_arg : |F₁.arg| < Real.pi / 6 := by
    rw [show F₁ = (Complex.Gamma ((w - 2) / 2) /
        Complex.Gamma ((w - 1) / 2)) ^ ((1 / 3 : ℝ) : ℂ) by push_cast; rfl,
      arg_cpow_ofReal_of_pos hA_ne (by norm_num) (by norm_num), abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 3)]
    linarith [Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hA_re)]
  have hw26_re : 0 < ((w - 2) / 6).re := by simp; linarith
  have hw26_im : 0 ≤ ((w - 2) / 6).im := by
    simp only [Complex.div_ofNat_im, Complex.sub_im, Complex.im_ofNat, sub_zero]
    exact div_nonneg hwm (by norm_num)
  set B : ℂ := Complex.Gamma ((w - 2) / 6) / Complex.Gamma ((w + 1) / 6)
  have hB_re : 0 < B.re := by
    simpa only [show ((w - 2) / 6 + 1 / 2) = (w + 1) / 6 by ring] using
      re_gamma_div_gamma_add_half_pos hw26_re
  have hB_im : B.im ≤ 0 := by
    simpa only [show ((w - 2) / 6 + 1 / 2) = (w + 1) / 6 by ring] using
      im_gamma_div_gamma_add_half_nonpos hw26_re hw26_im
  have hB_ne : B ≠ 0 := fun h ↦ by rw [h, Complex.zero_re] at hB_re; exact lt_irrefl 0 hB_re
  set F₂ : ℂ := B⁻¹
  have hF₂_ne : F₂ ≠ 0 := inv_ne_zero hB_ne
  have hF₂_re : 0 < F₂.re := by
    rw [Complex.inv_re]; exact div_pos hB_re (Complex.normSq_pos.mpr hB_ne)
  have hF₂_im : 0 ≤ F₂.im := by
    rw [Complex.inv_im]
    exact div_nonneg (neg_nonneg.mpr hB_im) (Complex.normSq_nonneg B)
  have hF₂_arg : 0 ≤ F₂.arg ∧ F₂.arg < Real.pi / 2 :=
    ⟨Complex.arg_nonneg_iff.mpr hF₂_im,
      (abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hF₂_re))).2⟩
  obtain ⟨h23_slit, h23_arg⟩ := slitPlane_mul_of_arg hF₂_ne hF₃_ne
    (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  have h23_ne : F₂ * F₃ ≠ 0 := Complex.slitPlane_ne_zero h23_slit
  obtain ⟨h123_slit, _⟩ := slitPlane_mul_of_arg hF₁_ne h23_ne
    (by rw [h23_arg]; linarith [abs_lt.mp hF₁_arg, Real.pi_pos])
    (by rw [h23_arg]; linarith [abs_lt.mp hF₁_arg, Real.pi_pos])
  have hex_eq : ex6Inner w = (Real.sqrt 3 : ℂ) * (F₁ * (F₂ * F₃)) := by
    dsimp [ex6Inner, F₁, F₂, B, F₃, D, C]
    rw [inv_div, div_eq_mul_inv, mul_inv]; ring
  have hsq3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hex_slit : ex6Inner w ∈ Complex.slitPlane := by
    rw [hex_eq, Complex.mem_slitPlane_iff]
    rw [Complex.mem_slitPlane_iff] at h123_slit
    rcases h123_slit with hre | him
    · exact Or.inl (by
        rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
        exact mul_pos hsq3 hre)
    · exact Or.inr (by
        rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
        exact mul_ne_zero hsq3.ne' him)
  exact ⟨hC_slit, hA_slit, hex_slit⟩

end Papers.arxiv_2306_12565
