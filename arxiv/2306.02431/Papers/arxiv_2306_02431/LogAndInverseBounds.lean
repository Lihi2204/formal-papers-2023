module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sercan Kazımoğlu, Erhan Deniz, Hari Mohan
   Srivastava, "Sharp coefficients bounds for Starlike functions associated with Gregory
   coefficients", arXiv:2306.02431, https://arxiv.org/abs/2306.02431. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2306.02431/README.md.
-/

public import PaperLib.Analysis.Prestarlike.Basic
public import PaperLib.Analysis.UnivalentFunctions.HankelDeterminant
public import PaperLib.Analysis.UnivalentFunctions.LogarithmicCoeff
public import Papers.arxiv_2306_02431.GregoryKernel

import PaperLib.Analysis.Complex.PositiveRealPart
import PaperLib.Analysis.UnivalentFunctions.LiberaZlotkiewicz
import PaperLib.Analysis.UnivalentFunctions.LogarithmicHankel
import PaperLib.Analysis.UnivalentFunctions.QuadraticDiscMax
import Papers.arxiv_2306_02431.CaratheodoryLemmas
import Papers.arxiv_2306_02431.GregoryCoeffs

/-!
# Sharp Logarithmic and Inverse Coefficient Bounds for $\mathcal{S}_G^*$

Formalizes Theorems `\ref{logT1}` (`\label{eq319}`) and `\ref{InvT1}` (`\label{eq325}`) from
`Gregory1.tex` for the Gregory-starlike class $\mathcal{S}_G^*$
(`IsGregoryStarlike`), together with sharpness witnesses and `Function.invFunOn` corollaries.

All results are proved under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2306.02431».norm_logCoeff_one_le`, `norm_logCoeff_two_le`,
  `norm_logCoeff_three_le`, `norm_logCoeff_four_le`, `gregoryStarlike_logCoeff_bounds`,
  `exists_isGregoryStarlike_norm_logCoeff_eq`: sharp bounds `‖logCoeff f n‖ ≤ 1 / (4 * n)` for
  `n = 1, 2, 3, 4` (`\label{logT1}`).
- `Papers.«arxiv-2306.02431».norm_invTaylorCoeff_two_le`, `norm_invTaylorCoeff_three_le`,
  `norm_invTaylorCoeff_four_le`, `gregoryStarlike_invTaylorCoeff_bounds`, and `Function.invFunOn`
  corollaries `norm_taylorCoeffZero_invFunOn_{two,three,four}_le`: sharp bounds `|A₂| ≤ 1/2`,
  `|A₃| ≤ 5/12`, and `|A₄| ≤ 31/72` (`\label{InvT1}`).
- `Papers.«arxiv-2306.02431».exists_isGregoryStarlike_norm_invTaylorCoeff_two_eq`,
  `exists_isGregoryStarlike_norm_invTaylorCoeff_three_eq`,
  `exists_isGregoryStarlike_norm_invTaylorCoeff_four_eq` (and `Function.invFunOn` counterparts):
  sharpness witnesses on `gregoryExtremal 1`.

## Source correspondence

In `Gregory1.tex`:
- Section 3.1 (`Gregory1.tex:689-749`, `\label{logT1}`, `\label{eq319}`): `norm_logCoeff_one_le`
  through `exists_isGregoryStarlike_norm_logCoeff_eq`, using the repaired `\label{eq324}` formula
  from `GregoryCoeffs.lean` (`-2880 p₄` rather than the typo `-2280 p₄` in `\label{ba4}`).
- Section 3.2 (`Gregory1.tex:788-936`, `\label{InvT1}`, `\label{eq325}`):
  `norm_invTaylorCoeff_two_le` through `gregoryStarlike_taylorCoeffZero_invFunOn_bounds`, following
  cases `A`, `B`, `C1`–`C5` via `ohno_sugawa_disc_max_le` and `choiKimSugawaY` /
  `choiKimSugawaR`. Note that while `Gregory1.tex:798` remarks "except $A_4$" (and line `935`
  prints $|A_3|$ for $|A_4|$), the boundary case $\sigma = 2$ occurs at `gregoryExtremal 1` where
  `invTaylorCoeff (gregoryExtremal 1) 4 = -31 / 72`, so `|A₄| ≤ 31 / 72` is in fact sharp too.
-/

public section

namespace Papers.arxiv_2306_02431

open Complex Metric Set

/-! ### 1. Sharp bounds on logarithmic coefficients $\beta_1, \dots, \beta_4$ -/

section LogarithmicBounds

/-- Sharp bound `‖logCoeff f 1‖ ≤ 1 / 4` for every `f ∈ IsGregoryStarlike`. -/
theorem norm_logCoeff_one_le {f : ℂ → ℂ} (hf : IsGregoryStarlike f) :
    ‖logCoeff f 1‖ ≤ 1 / 4 := by
  obtain ⟨p, hp, heq, _⟩ := exists_caratheodory_taylorCoeffs_of_isGregoryStarlike hf
  have hb1 := (gregoryStarlike_logCoeffs hf hp heq).1
  have hp1 := caratheodory_coeff_norm_le_two hp le_rfl
  rw [hb1, norm_div, show ‖(8 : ℂ)‖ = 8 by norm_num]
  linarith

/-- Sharp bound `‖logCoeff f 2‖ ≤ 1 / 8` for every `f ∈ IsGregoryStarlike`. -/
theorem norm_logCoeff_two_le {f : ℂ → ℂ} (hf : IsGregoryStarlike f) :
    ‖logCoeff f 2‖ ≤ 1 / 8 := by
  obtain ⟨p, hp, heq, _⟩ := exists_caratheodory_taylorCoeffs_of_isGregoryStarlike hf
  have hb2 := (gregoryStarlike_logCoeffs hf hp heq).2.1
  have hrew : logCoeff f 2 =
      (1 / 16 : ℂ) *
        (taylorCoeffZero p 2 - ((7 / 12 : ℝ) : ℂ) * taylorCoeffZero p 1 * taylorCoeffZero p 1) := by
    rw [hb2]; push_cast; ring
  have hineq := caratheodory_coeff_add_sub_mul_real_le hp le_rfl le_rfl (7 / 12)
  have hcond : (0 : ℝ) ≤ 7 / 12 ∧ (7 / 12 : ℝ) ≤ 1 := by norm_num
  rw [ite_eq_left_iff.mpr fun h ↦ absurd hcond h, mul_one] at hineq
  rw [hrew, norm_mul, show ‖(1 / 16 : ℂ)‖ = 1 / 16 by norm_num]
  linarith

/-- Sharp bound `‖logCoeff f 3‖ ≤ 1 / 12` for every `f ∈ IsGregoryStarlike`. -/
theorem norm_logCoeff_three_le {f : ℂ → ℂ} (hf : IsGregoryStarlike f) :
    ‖logCoeff f 3‖ ≤ 1 / 12 := by
  obtain ⟨p, hp, heq, _⟩ := exists_caratheodory_taylorCoeffs_of_isGregoryStarlike hf
  have hb3 := (gregoryStarlike_logCoeffs hf hp heq).2.2.1
  have hrew : logCoeff f 3 = (1 / 24 : ℂ) *
      (taylorCoeffZero p 3 - 2 * ((7 / 12 : ℝ) : ℂ) * taylorCoeffZero p 1 * taylorCoeffZero p 2 +
        ((17 / 48 : ℝ) : ℂ) * taylorCoeffZero p 1 ^ 3) := by
    rw [hb3]; push_cast; ring
  have hineq := caratheodory_third_sub_two_mul_add_le_two hp (Q := 7 / 12) (R := 17 / 48)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [hrew, norm_mul, show ‖(1 / 24 : ℂ)‖ = 1 / 24 by norm_num]
  linarith

/-- Sharp bound `‖logCoeff f 4‖ ≤ 1 / 16` for every `f ∈ IsGregoryStarlike`. -/
theorem norm_logCoeff_four_le {f : ℂ → ℂ} (hf : IsGregoryStarlike f) :
    ‖logCoeff f 4‖ ≤ 1 / 16 := by
  obtain ⟨p, hp, heq, _⟩ := exists_caratheodory_taylorCoeffs_of_isGregoryStarlike hf
  have hb4 := (gregoryStarlike_logCoeffs hf hp heq).2.2.2.2
  have hcond : ravichandranVermaCond (7 / 12) (17 / 24) (649 / 2880) (7 / 12) := by
    rw [ravichandranVermaCond_iff]; norm_num
  have hineq := ravichandran_verma_ineq hp hcond
  have hrew : logCoeff f 4 = -(1 / 32 : ℂ) *
      (((649 / 2880 : ℝ) : ℂ) * taylorCoeffZero p 1 ^ 4 +
        ((7 / 12 : ℝ) : ℂ) * taylorCoeffZero p 2 ^ 2 +
        2 * ((7 / 12 : ℝ) : ℂ) * taylorCoeffZero p 1 * taylorCoeffZero p 3 -
        (3 / 2 : ℂ) * ((17 / 24 : ℝ) : ℂ) * taylorCoeffZero p 1 ^ 2 * taylorCoeffZero p 2 -
        taylorCoeffZero p 4) := by
    rw [hb4]; push_cast; ring
  rw [hrew, norm_mul, norm_neg, show ‖(1 / 32 : ℂ)‖ = 1 / 32 by norm_num]
  linarith

/-- Combined sharp logarithmic coefficient bounds `‖logCoeff f n‖ ≤ 1 / (4 * n)` for `f ∈ 𝒮_G^*`
and `1 ≤ n ≤ 4`. -/
theorem gregoryStarlike_logCoeff_bounds {f : ℂ → ℂ} (hf : IsGregoryStarlike f)
    {n : ℕ} (hn1 : 1 ≤ n) (hn4 : n ≤ 4) :
    ‖logCoeff f n‖ ≤ 1 / (4 * (n : ℝ)) := by
  interval_cases n
  · exact (norm_logCoeff_one_le hf).trans_eq (by norm_num)
  · exact (norm_logCoeff_two_le hf).trans_eq (by norm_num)
  · exact (norm_logCoeff_three_le hf).trans_eq (by norm_num)
  · exact (norm_logCoeff_four_le hf).trans_eq (by norm_num)

/-- Sharpness of `‖logCoeff f n‖ ≤ 1 / (4 * n)` for `1 ≤ n ≤ 4`, realized by `gregoryExtremal n`.
-/
theorem exists_isGregoryStarlike_norm_logCoeff_eq {n : ℕ} (hn1 : 1 ≤ n) (hn4 : n ≤ 4) :
    ∃ f : ℂ → ℂ, IsGregoryStarlike f ∧ ‖logCoeff f n‖ = 1 / (4 * (n : ℝ)) := by
  interval_cases n
  · exact ⟨gregoryExtremal 1, isGregoryStarlike_gregoryExtremal (by decide),
      by rw [logCoeff_gregoryExtremal_self (by decide)]; norm_num⟩
  · exact ⟨gregoryExtremal 2, isGregoryStarlike_gregoryExtremal (by decide),
      by rw [logCoeff_gregoryExtremal_self (by decide)]; norm_num⟩
  · exact ⟨gregoryExtremal 3, isGregoryStarlike_gregoryExtremal (by decide),
      by rw [logCoeff_gregoryExtremal_self (by decide)]; norm_num⟩
  · exact ⟨gregoryExtremal 4, isGregoryStarlike_gregoryExtremal (by decide),
      by rw [logCoeff_gregoryExtremal_self (by decide)]; norm_num⟩

end LogarithmicBounds

/-! ### 2. Sharp bounds on inverse Taylor coefficients $A_2, A_3, A_4$ -/

section InverseBounds

private lemma norm_invTaylorCoeff_four_conj_unit {f : ℂ → ℂ} (hf : IsNormalizedAnalytic f)
    {u : ℂ} (hu : ‖u‖ = 1) :
    ‖invTaylorCoeff (fun z ↦ u⁻¹ * f (u * z)) 4‖ = ‖invTaylorCoeff f 4‖ := by
  let g : ℂ → ℂ := fun z ↦ u⁻¹ * f (u * z)
  have hg : IsNormalizedAnalytic g := hf.conj_unit hu
  have ha2 : taylorCoeffZero g 2 = u * taylorCoeffZero f 2 := by
    simpa using hf.taylorCoeffZero_conj_unit hu 1
  have ha3 : taylorCoeffZero g 3 = u ^ 2 * taylorCoeffZero f 3 := by
    simpa using hf.taylorCoeffZero_conj_unit hu 2
  have ha4 : taylorCoeffZero g 4 = u ^ 3 * taylorCoeffZero f 4 := by
    simpa using hf.taylorCoeffZero_conj_unit hu 3
  have hA4 : invTaylorCoeff g 4 = u ^ 3 * invTaylorCoeff f 4 := by
    rw [hg.invTaylorCoeff_four, hf.invTaylorCoeff_four, ha2, ha3, ha4]
    ring
  rw [hA4, norm_mul, norm_pow, hu, one_pow, one_mul]

private lemma invTaylorCoeff_four_params {σ : ℝ} (hσ0 : 0 < σ) (hσ2 : σ < 2) :
    let A : ℝ := 31 * σ ^ 3 / (24 * (4 - σ ^ 2))
    let B : ℝ := -5 * σ / 3
    let C : ℝ := -σ / 2
    0 < 4 - σ ^ 2 ∧ A * C < 0 ∧ -4 * A * C * (C ^ (-2 : ℤ) - 1) ≤ B ^ 2 ∧
      |A| = A ∧ |B| = 5 * σ / 3 ∧ |C| = σ / 2 := by
  intro A B C
  have h4σ : 0 < 4 - σ ^ 2 := by nlinarith
  have hAC : A * C < 0 := by
    rw [show A * C = -(31 * σ ^ 4) / (48 * (4 - σ ^ 2)) by
      dsimp only [A, C]; rw [div_mul_div_comm]; ring]
    exact div_neg_of_neg_of_pos (neg_lt_zero.mpr (by positivity)) (by positivity)
  have hC2 : C ^ (-2 : ℤ) = 4 / σ ^ 2 := by
    change (C ^ (2 : ℕ))⁻¹ = 4 / σ ^ 2
    dsimp only [C]; field_simp [hσ0.ne']; ring
  have hM_eq : -4 * A * C * (C ^ (-2 : ℤ) - 1) = 31 * σ ^ 2 / 12 := by
    dsimp only [A]; rw [hC2]; field_simp [hσ0.ne', h4σ.ne']; ring
  have hM_le : -4 * A * C * (C ^ (-2 : ℤ) - 1) ≤ B ^ 2 := by
    rw [hM_eq]; dsimp only [B]; nlinarith [sq_nonneg σ]
  have hB_abs : |B| = 5 * σ / 3 := by dsimp only [B]; rw [abs_of_neg (by linarith)]; ring
  have hC_abs : |C| = σ / 2 := by dsimp only [C]; rw [abs_of_neg (by linarith)]; ring
  have hA_abs : |A| = A := abs_of_pos (by dsimp only [A]; positivity)
  exact ⟨h4σ, hAC, hM_le, hA_abs, hB_abs, hC_abs⟩

private lemma invTaylorCoeff_four_subcase_C1 {σ : ℝ} (hσ0 : 0 < σ) (hσ34 : σ < 3 / 4) :
    let A : ℝ := 31 * σ ^ 3 / (24 * (4 - σ ^ 2))
    let B : ℝ := -5 * σ / 3
    let C : ℝ := -σ / 2
    ((4 - σ ^ 2) / 24) * choiKimSugawaY A B C ≤ 31 / 72 := by
  intro A B C
  obtain ⟨_, hAC, hM_le, hA_abs, hB_abs, hC_abs⟩ :=
    invTaylorCoeff_four_params hσ0 (by linarith)
  have hBlt : |B| < 2 * (1 - |C|) := by rw [hB_abs, hC_abs]; linarith
  rw [choiKimSugawaY_of_mul_neg_of_first hAC hM_le hBlt, hA_abs, hC_abs]
  have halg : ((4 - σ ^ 2) / 24) * (1 - A + B ^ 2 / (4 * (1 - σ / 2))) =
      (7 * σ ^ 3 + 128 * σ ^ 2 + 288) / 1728 := by
    have h2σ : 2 - σ ≠ 0 := by linarith
    have h2pσ : 2 + σ ≠ 0 := by linarith
    rw [show 1 - σ / 2 = (2 - σ) / 2 by ring,
      show 4 - σ ^ 2 = (2 - σ) * (2 + σ) by ring]
    dsimp only [A, B]; field_simp [h2σ, h2pσ]; ring
  rw [halg]
  have hcube : σ ^ 3 ≤ (3 / 4 : ℝ) ^ 3 := pow_le_pow_left₀ hσ0.le hσ34.le 3
  have hsq : σ ^ 2 ≤ (3 / 4 : ℝ) ^ 2 := pow_le_pow_left₀ hσ0.le hσ34.le 2
  linarith

private lemma invTaylorCoeff_four_subcase_C4 {σ : ℝ} (hσ34 : 3 / 4 ≤ σ)
    (hσ_hi : 401 * σ ^ 2 ≤ 240) :
    let A : ℝ := 31 * σ ^ 3 / (24 * (4 - σ ^ 2))
    let B : ℝ := -5 * σ / 3
    let C : ℝ := -σ / 2
    ((4 - σ ^ 2) / 24) * choiKimSugawaY A B C ≤ 31 / 72 := by
  intro A B C
  have hσ0 : 0 < σ := lt_of_lt_of_le (by norm_num) hσ34
  obtain ⟨h4σ, hAC, hM_le, hA_abs, hB_abs, hC_abs⟩ :=
    invTaylorCoeff_four_params hσ0 (by nlinarith)
  have hnot_first : ¬ (-4 * A * C * (C ^ (-2 : ℤ) - 1) ≤ B ^ 2 ∧ |B| < 2 * (1 - |C|)) := by
    intro h; rw [hB_abs, hC_abs] at h; linarith
  have hotherwise : min (4 * (1 + |C|) ^ 2) (-4 * A * C * (C ^ (-2 : ℤ) - 1)) ≤ B ^ 2 :=
    (min_le_right _ _).trans hM_le
  rw [choiKimSugawaY_of_mul_neg_of_otherwise hAC hnot_first hotherwise]
  have hR2 : |A * B| ≤ |C| * (|B| - 4 * |A|) := by
    rw [abs_mul, hA_abs, hB_abs, hC_abs, ← sub_nonneg]
    have hdiff : (σ / 2) * (5 * σ / 3 - 4 * A) - A * (5 * σ / 3) =
        σ ^ 2 * (240 - 401 * σ ^ 2) / (72 * (4 - σ ^ 2)) := by
      dsimp only [A]; field_simp [h4σ.ne']; ring
    rw [hdiff]
    exact div_nonneg (mul_nonneg (sq_nonneg σ) (by linarith)) (by positivity)
  rw [choiKimSugawaR_of_le_second hAC hR2, hA_abs, hB_abs, hC_abs]
  have halg : ((4 - σ ^ 2) / 24) * (-A + 5 * σ / 3 + σ / 2) = (208 * σ - 83 * σ ^ 3) / 576 := by
    dsimp only [A]; field_simp [h4σ.ne']; ring
  rw [halg]
  set s₁ : ℝ := 4 * Real.sqrt (15 / 401)
  have hs1_nonneg : 0 ≤ s₁ := by positivity
  have hs1_sq : s₁ ^ 2 = 240 / 401 := by
    dsimp only [s₁]; rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hσ_le : σ ≤ s₁ :=
    (abs_le_of_sq_le_sq' (by linarith [hs1_sq, hσ_hi]) hs1_nonneg).2
  have hmono : 208 * σ - 83 * σ ^ 3 ≤ 208 * s₁ - 83 * s₁ ^ 3 := by
    have hdiff : (208 * s₁ - 83 * s₁ ^ 3) - (208 * σ - 83 * σ ^ 3) =
        (s₁ - σ) * (208 - 83 * (s₁ ^ 2 + s₁ * σ + σ ^ 2)) := by ring
    have hfac1 : 0 ≤ s₁ - σ := sub_nonneg.mpr hσ_le
    have hsum_sq : s₁ ^ 2 + s₁ * σ + σ ^ 2 ≤ 3 * (240 / 401) := by
      nlinarith [mul_nonneg hσ0.le hs1_nonneg]
    have hfac2 : 0 ≤ 208 - 83 * (s₁ ^ 2 + s₁ * σ + σ ^ 2) := by linarith
    nlinarith [mul_nonneg hfac1 hfac2]
  have hs1_val : (208 * s₁ - 83 * s₁ ^ 3) / 576 = (3968 / 1203 : ℝ) * Real.sqrt (5 / 1203) := by
    have hs1_alt : s₁ = 12 * Real.sqrt (5 / 1203) := by
      dsimp only [s₁]
      rw [show (15 / 401 : ℝ) = 3 ^ 2 * (5 / 1203) by norm_num,
        Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
      ring
    have hs1_cube : s₁ ^ 3 = (240 / 401) * s₁ := by
      rw [show s₁ ^ 3 = s₁ ^ 2 * s₁ by ring, hs1_sq]
    rw [hs1_cube, hs1_alt]; ring
  have hbound_exact : (208 * σ - 83 * σ ^ 3) / 576 ≤
      (3968 / 1203 : ℝ) * Real.sqrt (5 / 1203) := by
    linarith [div_le_div_of_nonneg_right hmono (by norm_num : (0 : ℝ) ≤ 576)]
  have hsq_le : ((3968 / 1203 : ℝ) * Real.sqrt (5 / 1203)) ^ 2 ≤ (31 / 72 : ℝ) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hsqrt_le : (3968 / 1203 : ℝ) * Real.sqrt (5 / 1203) ≤ 31 / 72 :=
    (abs_le_of_sq_le_sq' hsq_le (by norm_num)).2
  exact hbound_exact.trans hsqrt_le

private lemma invTaylorCoeff_four_subcase_C5 {σ : ℝ} (hσ_lo : 240 < 401 * σ ^ 2) (hσ0 : 0 < σ)
    (hσ2 : σ < 2) :
    let A : ℝ := 31 * σ ^ 3 / (24 * (4 - σ ^ 2))
    let B : ℝ := -5 * σ / 3
    let C : ℝ := -σ / 2
    ((4 - σ ^ 2) / 24) * choiKimSugawaY A B C ≤ 31 / 72 := by
  intro A B C
  have hσ34 : 3 / 4 < σ := by nlinarith
  obtain ⟨h4σ, hAC, hM_le, hA_abs, hB_abs, hC_abs⟩ := invTaylorCoeff_four_params hσ0 hσ2
  have hnot_first : ¬ (-4 * A * C * (C ^ (-2 : ℤ) - 1) ≤ B ^ 2 ∧ |B| < 2 * (1 - |C|)) := by
    intro h; rw [hB_abs, hC_abs] at h; linarith
  have hotherwise : min (4 * (1 + |C|) ^ 2) (-4 * A * C * (C ^ (-2 : ℤ) - 1)) ≤ B ^ 2 :=
    (min_le_right _ _).trans hM_le
  rw [choiKimSugawaY_of_mul_neg_of_otherwise hAC hnot_first hotherwise]
  have hR1 : |A * B| < |C| * (|B| + 4 * |A|) := by
    rw [abs_mul, hA_abs, hB_abs, hC_abs, ← sub_pos]
    have hdiff : (σ / 2) * (5 * σ / 3 + 4 * A) - A * (5 * σ / 3) =
        σ ^ 2 * (240 - 29 * σ ^ 2) / (72 * (4 - σ ^ 2)) := by
      dsimp only [A]; field_simp [h4σ.ne']; ring
    rw [hdiff]
    exact div_pos (mul_pos (sq_pos_of_pos hσ0) (by nlinarith)) (by positivity)
  have hR2 : |C| * (|B| - 4 * |A|) < |A * B| := by
    rw [abs_mul, hA_abs, hB_abs, hC_abs, ← sub_pos]
    have hdiff : A * (5 * σ / 3) - (σ / 2) * (5 * σ / 3 - 4 * A) =
        σ ^ 2 * (401 * σ ^ 2 - 240) / (72 * (4 - σ ^ 2)) := by
      dsimp only [A]; field_simp [h4σ.ne']; ring
    rw [hdiff]
    exact div_pos (mul_pos (sq_pos_of_pos hσ0) (by linarith)) (by positivity)
  rw [choiKimSugawaR_of_otherwise hR1 hR2, hA_abs, hC_abs]
  have hpre : ((4 - σ ^ 2) / 24) * (A + σ / 2) = σ * (19 * σ ^ 2 + 48) / 576 := by
    dsimp only [A]; field_simp [h4σ.ne']; ring
  have hrad : 1 - B ^ 2 / (4 * A * C) = (400 - 7 * σ ^ 2) / (93 * σ ^ 2) := by
    dsimp only [A, B, C]; field_simp [hσ0.ne', h4σ.ne']; ring
  have hsqrt_eq : Real.sqrt (1 - B ^ 2 / (4 * A * C)) =
      Real.sqrt (400 - 7 * σ ^ 2) / (σ * Real.sqrt 93) := by
    rw [hrad, Real.sqrt_div (by nlinarith), Real.sqrt_mul (by norm_num),
      Real.sqrt_sq hσ0.le, mul_comm (Real.sqrt 93) σ]
  have hprod : ((4 - σ ^ 2) / 24) * ((A + σ / 2) * Real.sqrt (1 - B ^ 2 / (4 * A * C))) =
      Real.sqrt (400 - 7 * σ ^ 2) * (19 * σ ^ 2 + 48) / (576 * Real.sqrt 93) := by
    rw [← mul_assoc, hpre, hsqrt_eq]
    field_simp [hσ0.ne']
  rw [hprod]
  set t : ℝ := σ ^ 2
  have ht4 : t < 4 := by nlinarith
  have hpoly : 93 * (248 : ℝ) ^ 2 - (400 - 7 * t) * (19 * t + 48) ^ 2 =
      (4 - t) * (1199568 + (121524 - 2527 * t) * t) := by ring
  have hpos_poly : 0 < (4 - t) * (1199568 + (121524 - 2527 * t) * t) := by
    have h1 : 0 < 4 - t := by linarith
    have h2 : 0 < 121524 - 2527 * t := by linarith
    have ht0 : 0 < t := sq_pos_of_pos hσ0
    have h3 : 0 < 1199568 + (121524 - 2527 * t) * t := by
      have hmul : 0 < (121524 - 2527 * t) * t := mul_pos h2 ht0
      linarith
    exact mul_pos h1 h3
  have hsq_le : (Real.sqrt (400 - 7 * t) * (19 * t + 48)) ^ 2 ≤ (248 * Real.sqrt 93) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by linarith), mul_pow, Real.sq_sqrt (by norm_num)]
    linarith
  have hnum_le : Real.sqrt (400 - 7 * t) * (19 * t + 48) ≤ 248 * Real.sqrt 93 :=
    (abs_le_of_sq_le_sq' hsq_le (by positivity)).2
  have hden : 0 < (576 : ℝ) * Real.sqrt 93 := by positivity
  calc Real.sqrt (400 - 7 * t) * (19 * t + 48) / (576 * Real.sqrt 93)
      ≤ (248 * Real.sqrt 93) / (576 * Real.sqrt 93) := div_le_div_of_nonneg_right hnum_le hden.le
    _ = 31 / 72 := by
      have hs93 : Real.sqrt 93 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      field_simp [hs93]; norm_num

/-- Sharp bound `‖invTaylorCoeff f 2‖ ≤ 1 / 2` for every `f ∈ IsGregoryStarlike`. -/
theorem norm_invTaylorCoeff_two_le {f : ℂ → ℂ} (hf : IsGregoryStarlike f) :
    ‖invTaylorCoeff f 2‖ ≤ 1 / 2 := by
  obtain ⟨p, hp, heq, _⟩ := exists_caratheodory_taylorCoeffs_of_isGregoryStarlike hf
  have hA2 := (gregoryStarlike_invCoeffs hf hp heq).1
  have hp1 := caratheodory_coeff_norm_le_two hp le_rfl
  rw [hA2, norm_div, norm_neg, show ‖(4 : ℂ)‖ = 4 by norm_num]
  linarith

/-- Sharp bound `‖invTaylorCoeff f 3‖ ≤ 5 / 12` for every `f ∈ IsGregoryStarlike`. -/
theorem norm_invTaylorCoeff_three_le {f : ℂ → ℂ} (hf : IsGregoryStarlike f) :
    ‖invTaylorCoeff f 3‖ ≤ 5 / 12 := by
  obtain ⟨p, hp, heq, _⟩ := exists_caratheodory_taylorCoeffs_of_isGregoryStarlike hf
  have hA3 := (gregoryStarlike_invCoeffs hf hp heq).2.1
  have hrew : invTaylorCoeff f 3 = -(1 / 8 : ℂ) *
      (taylorCoeffZero p 2 - ((4 / 3 : ℝ) : ℂ) * taylorCoeffZero p 1 * taylorCoeffZero p 1) := by
    rw [hA3]; push_cast; ring
  have hineq := caratheodory_coeff_add_sub_mul_real_le hp le_rfl le_rfl (4 / 3)
  have hnot : ¬ ((0 : ℝ) ≤ 4 / 3 ∧ (4 / 3 : ℝ) ≤ 1) := by norm_num
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot,
    show |(2 : ℝ) * (4 / 3) - 1| = 5 / 3 by norm_num] at hineq
  rw [hrew, norm_mul, norm_neg, show ‖(1 / 8 : ℂ)‖ = 1 / 8 by norm_num]
  linarith

/-- Sharp bound `‖invTaylorCoeff f 4‖ ≤ 31 / 72` for every `f ∈ IsGregoryStarlike`. -/
theorem norm_invTaylorCoeff_four_le {f : ℂ → ℂ} (hf : IsGregoryStarlike f) :
    ‖invTaylorCoeff f 4‖ ≤ 31 / 72 := by
  obtain ⟨u, p, hu, hg, hp, ⟨σ, hσ0, hσ2, hp1⟩, heq⟩ :=
    isGregoryStarlike_conj_unit_caratheodory_nonneg hf
  rw [← norm_invTaylorCoeff_four_conj_unit hf.isNormalizedAnalytic hu]
  set g : ℂ → ℂ := fun z ↦ u⁻¹ * f (u * z)
  have hA4 := (gregoryStarlike_invCoeffs hg hp heq).2.2
  obtain ⟨_, x, y, hx, hy, hp2, hp3⟩ := libera_zlotkiewicz_repr hp hσ0 hp1
  have hrep : invTaylorCoeff g 4 = -(31 / 576 : ℂ) * (σ : ℂ) ^ 3 -
      ((4 - σ ^ 2 : ℝ) : ℂ) / 24 *
        (-(5 * (σ : ℂ) / 3) * x - ((σ : ℂ) / 2) * x ^ 2 +
          ((1 - ‖x‖ ^ 2 : ℝ) : ℂ) * y) := by
    rw [hA4, hp1]
    linear_combination (1 / 9 : ℂ) * (σ : ℂ) * hp2 - (1 / 48 : ℂ) * hp3
  rcases eq_or_lt_of_le hσ0 with rfl | hσ_pos
  · have hrep0 : invTaylorCoeff g 4 = -(1 / 6 : ℂ) * (((1 - ‖x‖ ^ 2 : ℝ) : ℂ) * y) := by
      rw [hrep]; push_cast; ring
    have h1x : 0 ≤ 1 - ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
    have hxy : ‖((1 - ‖x‖ ^ 2 : ℝ) : ℂ) * y‖ ≤ 1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg h1x]
      calc (1 - ‖x‖ ^ 2) * ‖y‖ ≤ (1 - ‖x‖ ^ 2) * 1 := mul_le_mul_of_nonneg_left hy h1x
        _ ≤ 1 := by nlinarith [norm_nonneg x]
    rw [hrep0, norm_mul, norm_neg, show ‖(1 / 6 : ℂ)‖ = 1 / 6 by norm_num]
    linarith
  · rcases eq_or_lt_of_le hσ2 with rfl | hσ_lt2
    · have hrep2 : invTaylorCoeff g 4 = -(31 / 72 : ℂ) := by rw [hrep]; push_cast; ring
      rw [hrep2, norm_neg, show ‖(31 / 72 : ℂ)‖ = 31 / 72 by norm_num]
    · have h4σ : 0 < 4 - σ ^ 2 := by nlinarith
      set A : ℝ := 31 * σ ^ 3 / (24 * (4 - σ ^ 2))
      set B : ℝ := -5 * σ / 3
      set C : ℝ := -σ / 2
      have hrep_ABC : invTaylorCoeff g 4 = -(((4 - σ ^ 2 : ℝ) : ℂ) / 24) *
          (((A : ℂ) + (B : ℂ) * x + (C : ℂ) * x ^ 2) + ((1 - ‖x‖ ^ 2 : ℝ) : ℂ) * y) := by
        rw [hrep]
        dsimp only [A, B, C]
        have h4C : (4 : ℂ) - (σ : ℂ) ^ 2 ≠ 0 := by exact_mod_cast h4σ.ne'
        push_cast
        field_simp [h4C]
        ring
      have h1x : 0 ≤ 1 - ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
      have htri : ‖((A : ℂ) + (B : ℂ) * x + (C : ℂ) * x ^ 2) + ((1 - ‖x‖ ^ 2 : ℝ) : ℂ) * y‖ ≤
          choiKimSugawaY A B C := by
        have hdisc := ohno_sugawa_disc_max_le A B C (mem_closedBall_zero_iff.mpr hx)
        have hnorm_y : ‖((1 - ‖x‖ ^ 2 : ℝ) : ℂ) * y‖ ≤ 1 - ‖x‖ ^ 2 := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg h1x]
          exact mul_le_of_le_one_right h1x hy
        linarith [norm_add_le ((A : ℂ) + (B : ℂ) * x + (C : ℂ) * x ^ 2)
          (((1 - ‖x‖ ^ 2 : ℝ) : ℂ) * y)]
      have hnorm_g4 : ‖invTaylorCoeff g 4‖ ≤ ((4 - σ ^ 2) / 24) * choiKimSugawaY A B C := by
        rw [hrep_ABC, norm_mul, norm_neg, norm_div, Complex.norm_real,
          Real.norm_of_nonneg h4σ.le, show ‖(24 : ℂ)‖ = 24 by norm_num]
        exact mul_le_mul_of_nonneg_left htri (by positivity)
      refine hnorm_g4.trans ?_
      by_cases hσ34 : σ < 3 / 4
      · exact invTaylorCoeff_four_subcase_C1 hσ_pos hσ34
      · push Not at hσ34
        by_cases hσ_hi : 401 * σ ^ 2 ≤ 240
        · exact invTaylorCoeff_four_subcase_C4 hσ34 hσ_hi
        · push Not at hσ_hi
          exact invTaylorCoeff_four_subcase_C5 hσ_hi hσ_pos hσ_lt2

/-- Combined sharp inverse Taylor coefficient bounds `|A₂| ≤ 1 / 2`, `|A₃| ≤ 5 / 12`, and
`|A₄| ≤ 31 / 72` for every `f ∈ IsGregoryStarlike`. -/
theorem gregoryStarlike_invTaylorCoeff_bounds {f : ℂ → ℂ} (hf : IsGregoryStarlike f) :
    ‖invTaylorCoeff f 2‖ ≤ 1 / 2 ∧
      ‖invTaylorCoeff f 3‖ ≤ 5 / 12 ∧
      ‖invTaylorCoeff f 4‖ ≤ 31 / 72 :=
  ⟨norm_invTaylorCoeff_two_le hf, norm_invTaylorCoeff_three_le hf,
    norm_invTaylorCoeff_four_le hf⟩

/-- Global inverse Taylor coefficient bound `‖taylorCoeffZero (Function.invFunOn f (ball 0 1)) 2‖
≤ 1 / 2` for `f ∈ IsGregoryStarlike`. -/
theorem norm_taylorCoeffZero_invFunOn_two_le {f : ℂ → ℂ} (hf : IsGregoryStarlike f) :
    ‖taylorCoeffZero (Function.invFunOn f (ball 0 1)) 2‖ ≤ 1 / 2 := by
  rw [← hf.isSchlicht.invTaylorCoeff_eq_invFunOn 2]
  exact norm_invTaylorCoeff_two_le hf

/-- Global inverse Taylor coefficient bound `‖taylorCoeffZero (Function.invFunOn f (ball 0 1)) 3‖
≤ 5 / 12` for `f ∈ IsGregoryStarlike`. -/
theorem norm_taylorCoeffZero_invFunOn_three_le {f : ℂ → ℂ} (hf : IsGregoryStarlike f) :
    ‖taylorCoeffZero (Function.invFunOn f (ball 0 1)) 3‖ ≤ 5 / 12 := by
  rw [← hf.isSchlicht.invTaylorCoeff_eq_invFunOn 3]
  exact norm_invTaylorCoeff_three_le hf

/-- Global inverse Taylor coefficient bound `‖taylorCoeffZero (Function.invFunOn f (ball 0 1)) 4‖
≤ 31 / 72` for `f ∈ IsGregoryStarlike`. -/
theorem norm_taylorCoeffZero_invFunOn_four_le {f : ℂ → ℂ} (hf : IsGregoryStarlike f) :
    ‖taylorCoeffZero (Function.invFunOn f (ball 0 1)) 4‖ ≤ 31 / 72 := by
  rw [← hf.isSchlicht.invTaylorCoeff_eq_invFunOn 4]
  exact norm_invTaylorCoeff_four_le hf

/-- Combined global inverse Taylor coefficient bounds for `Function.invFunOn f (ball 0 1)` when
`f ∈ IsGregoryStarlike`. -/
theorem gregoryStarlike_taylorCoeffZero_invFunOn_bounds {f : ℂ → ℂ} (hf : IsGregoryStarlike f) :
    ‖taylorCoeffZero (Function.invFunOn f (ball 0 1)) 2‖ ≤ 1 / 2 ∧
      ‖taylorCoeffZero (Function.invFunOn f (ball 0 1)) 3‖ ≤ 5 / 12 ∧
      ‖taylorCoeffZero (Function.invFunOn f (ball 0 1)) 4‖ ≤ 31 / 72 :=
  ⟨norm_taylorCoeffZero_invFunOn_two_le hf, norm_taylorCoeffZero_invFunOn_three_le hf,
    norm_taylorCoeffZero_invFunOn_four_le hf⟩

/-- Fourth inverse Taylor coefficient of `gregoryExtremal 1`: equals `-31 / 72`. -/
theorem invTaylorCoeff_gregoryExtremal_one_four :
    invTaylorCoeff (gregoryExtremal 1) 4 = -31 / 72 := by
  have heq : ∀ z ∈ ball (0 : ℂ) 1,
      logDerivNormalized (gregoryExtremal 1) z =
        gregoryKernel (cayleySchwarzMap cayleyCaratheodoryKernel z) := fun z hz ↦ by
    have h1 : (1 : ℂ) - z ≠ 0 := (isUnit_one_sub_of_norm_lt_one (mem_ball_zero_iff.mp hz)).ne_zero
    have h2 : cayleyCaratheodoryKernel z + 1 ≠ 0 := by
      rw [cayleyCaratheodoryKernel_apply,
        show (1 + z) / (1 - z) + 1 = 2 / (1 - z) by field_simp [h1]; ring]
      exact div_ne_zero two_ne_zero h1
    have hsw : cayleySchwarzMap cayleyCaratheodoryKernel z = z ^ 1 := by
      rw [cayleySchwarzMap_apply, cayleyCaratheodoryKernel_apply]; field_simp [h1, h2]; ring
    rw [hsw]; exact logDerivNormalized_gregoryExtremal le_rfl hz
  have hck : ∀ {k : ℕ}, 1 ≤ k → taylorCoeffZero cayleyCaratheodoryKernel k = 2 := fun hk ↦ by
    rw [taylorCoeffZero_def, iteratedDeriv_cayleyCaratheodoryKernel_zero hk]
  have hA4 := (gregoryStarlike_invCoeffs (isGregoryStarlike_gregoryExtremal le_rfl)
    isNormalizedCaratheodory_cayleyCaratheodoryKernel heq).2.2
  rw [hA4, hck (by decide : 1 ≤ 1), hck (by decide : 1 ≤ 2), hck (by decide : 1 ≤ 3)]
  norm_num

/-- Sharpness of `‖invTaylorCoeff f 2‖ ≤ 1 / 2`, realized by `gregoryExtremal 1`. -/
theorem exists_isGregoryStarlike_norm_invTaylorCoeff_two_eq :
    ∃ f : ℂ → ℂ, IsGregoryStarlike f ∧ ‖invTaylorCoeff f 2‖ = 1 / 2 := by
  refine ⟨gregoryExtremal 1, isGregoryStarlike_gregoryExtremal le_rfl, ?_⟩
  rw [invTaylorCoeff_gregoryExtremal_one_two]; norm_num

/-- Sharpness of `‖invTaylorCoeff f 3‖ ≤ 5 / 12`, realized by `gregoryExtremal 1`. -/
theorem exists_isGregoryStarlike_norm_invTaylorCoeff_three_eq :
    ∃ f : ℂ → ℂ, IsGregoryStarlike f ∧ ‖invTaylorCoeff f 3‖ = 5 / 12 := by
  refine ⟨gregoryExtremal 1, isGregoryStarlike_gregoryExtremal le_rfl, ?_⟩
  rw [invTaylorCoeff_gregoryExtremal_one_three]; norm_num

/-- Sharpness of `‖invTaylorCoeff f 4‖ ≤ 31 / 72`, realized by `gregoryExtremal 1`. -/
theorem exists_isGregoryStarlike_norm_invTaylorCoeff_four_eq :
    ∃ f : ℂ → ℂ, IsGregoryStarlike f ∧ ‖invTaylorCoeff f 4‖ = 31 / 72 := by
  refine ⟨gregoryExtremal 1, isGregoryStarlike_gregoryExtremal le_rfl, ?_⟩
  rw [invTaylorCoeff_gregoryExtremal_one_four]; norm_num

/-- Sharpness of `‖taylorCoeffZero (Function.invFunOn f (ball 0 1)) 2‖ ≤ 1 / 2`, realized by
`gregoryExtremal 1`. -/
theorem exists_isGregoryStarlike_norm_taylorCoeffZero_invFunOn_two_eq :
    ∃ f : ℂ → ℂ, IsGregoryStarlike f ∧
      ‖taylorCoeffZero (Function.invFunOn f (ball 0 1)) 2‖ = 1 / 2 := by
  have hf := isGregoryStarlike_gregoryExtremal (k := 1) le_rfl
  refine ⟨gregoryExtremal 1, hf, ?_⟩
  rw [← hf.isSchlicht.invTaylorCoeff_eq_invFunOn 2, invTaylorCoeff_gregoryExtremal_one_two]
  norm_num

/-- Sharpness of `‖taylorCoeffZero (Function.invFunOn f (ball 0 1)) 3‖ ≤ 5 / 12`, realized by
`gregoryExtremal 1`. -/
theorem exists_isGregoryStarlike_norm_taylorCoeffZero_invFunOn_three_eq :
    ∃ f : ℂ → ℂ, IsGregoryStarlike f ∧
      ‖taylorCoeffZero (Function.invFunOn f (ball 0 1)) 3‖ = 5 / 12 := by
  have hf := isGregoryStarlike_gregoryExtremal (k := 1) le_rfl
  refine ⟨gregoryExtremal 1, hf, ?_⟩
  rw [← hf.isSchlicht.invTaylorCoeff_eq_invFunOn 3, invTaylorCoeff_gregoryExtremal_one_three]
  norm_num

/-- Sharpness of `‖taylorCoeffZero (Function.invFunOn f (ball 0 1)) 4‖ ≤ 31 / 72`, realized by
`gregoryExtremal 1`. -/
theorem exists_isGregoryStarlike_norm_taylorCoeffZero_invFunOn_four_eq :
    ∃ f : ℂ → ℂ, IsGregoryStarlike f ∧
      ‖taylorCoeffZero (Function.invFunOn f (ball 0 1)) 4‖ = 31 / 72 := by
  have hf := isGregoryStarlike_gregoryExtremal (k := 1) le_rfl
  refine ⟨gregoryExtremal 1, hf, ?_⟩
  rw [← hf.isSchlicht.invTaylorCoeff_eq_invFunOn 4, invTaylorCoeff_gregoryExtremal_one_four]
  norm_num

end InverseBounds

/-! ### 3. Joint non-vacuity and concrete evaluation witnesses -/

section NonVacuity

/-- Joint non-vacuity check on `id`: `id ∈ IsGregoryStarlike` satisfies all logarithmic and
inverse coefficient bounds strictly with zero coefficients. -/
theorem id_log_and_invTaylorCoeff_witness :
    IsGregoryStarlike id ∧
      (∀ n : ℕ, 1 ≤ n → logCoeff id n = 0) ∧
      invTaylorCoeff id 2 = 0 ∧
      invTaylorCoeff id 3 = 0 ∧
      invTaylorCoeff id 4 = 0 := by
  have hidA : IsNormalizedAnalytic id := isGregoryStarlike_id.isNormalizedAnalytic
  have ha0 : ∀ k : ℕ, 2 ≤ k → taylorCoeffZero (id : ℂ → ℂ) k = 0 := fun k hk ↦ by
    rw [taylorCoeffZero_def]
    change iteratedDeriv k (fun z : ℂ ↦ z) 0 / (k.factorial : ℂ) = 0
    rw [iteratedDeriv_fun_id_zero]
    simp [show k ≠ 1 by omega]
  have hdslope_id : dslope (id : ℂ → ℂ) 0 = fun _ ↦ 1 := funext fun z ↦ by
    by_cases hz : z = 0
    · subst hz; simp [dslope_same]
    · simp [dslope_of_ne _ hz, slope_def_field, hz]
  refine ⟨isGregoryStarlike_id, fun n hn ↦ ?_, ?_, ?_, ?_⟩
  · rcases Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0) with ⟨m, rfl⟩
    rw [logCoeff_def, hdslope_id]
    simp
  · rw [hidA.invTaylorCoeff_two, ha0 2 (by decide)]; norm_num
  · rw [hidA.invTaylorCoeff_three, ha0 2 (by decide), ha0 3 (by decide)]; norm_num
  · rw [hidA.invTaylorCoeff_four, ha0 2 (by decide), ha0 3 (by decide), ha0 4 (by decide)]
    norm_num

/-- Joint non-vacuity check on `gregoryExtremal 1`: simultaneously belongs to `IsGregoryStarlike`,
achieves `logCoeff _ 1 = 1 / 4`, and achieves `invTaylorCoeff _ 2..4` equal to `-1 / 2`, `5 / 12`,
and `-31 / 72`. -/
theorem gregoryExtremal_one_log_and_invTaylorCoeff_witness :
    IsGregoryStarlike (gregoryExtremal 1) ∧
      logCoeff (gregoryExtremal 1) 1 = 1 / 4 ∧
      invTaylorCoeff (gregoryExtremal 1) 2 = -1 / 2 ∧
      invTaylorCoeff (gregoryExtremal 1) 3 = 5 / 12 ∧
      invTaylorCoeff (gregoryExtremal 1) 4 = -31 / 72 :=
  ⟨isGregoryStarlike_gregoryExtremal le_rfl,
    by simpa using logCoeff_gregoryExtremal_self (k := 1) le_rfl,
    invTaylorCoeff_gregoryExtremal_one_two,
    invTaylorCoeff_gregoryExtremal_one_three,
    invTaylorCoeff_gregoryExtremal_one_four⟩

end NonVacuity

end Papers.arxiv_2306_02431
