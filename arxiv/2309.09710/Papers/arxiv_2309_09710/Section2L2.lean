module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Y. V. Semenova, S. G. Solodky, "About
   optimization of methods for mixed derivatives of bivariate functions", arXiv:2309.09710,
   https://arxiv.org/abs/2309.09710v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2309_09710/README.md.
-/

public import Papers.arxiv_2309_09710.Section2L2Helpers

/-!
# Section 2 (Part 1): Hyperbolic-Cross Approximation Error in $L_2(Q)$ (Lemma 2.1)

Formalizes Lemma 2.1 of Y. V. Semenova and S. G. Solodky,
*About optimization of methods for mixed derivatives of bivariate functions*
(`main.tex`, `arXiv:2309.09710v1`, lines 429–671).

## Main declarations

* `lemma_boundErrHC_eq` (Case I: $r_1 = r_2$, $\gamma = 1$).
* `lemma_boundErrHC_gt_reg`, `lemma_boundErrHC_gt_crit1`, `lemma_boundErrHC_gt_crit3`,
  `lemma_boundErrHC_gt_crit2` (Case II: $r_1 > r_2$).

## Source correspondence

* `main.tex`, Lemma 2.1 `\label{lemma_BoundErrHC}` (lines 429–671).

## Formalization notes

None.
-/

public section

noncomputable section

open Finset MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2309_09710

/-! ### 3. Remainder Decomposition and Lemma 2.1 -/

private lemma norm_mixedDerivL2_sub_hcTruncL2_sq_decomp {r₁ r₂ : ℕ} {s μ γ n : ℝ}
    (hs : 1 ≤ s) (hr₂ : 1 ≤ r₂) (hr : r₂ ≤ r₁)
    (hμ : 2 * (r₁ : ℝ) - 1 / s + 1 / 2 < μ) (hγ : 1 ≤ γ) {f : L2Square}
    (hf : MemMixedSmoothSpace s μ f) :
    ‖mixedDerivL2 r₁ r₂ f - hcTruncL2 r₁ r₂ n γ (fun ij ↦ fourierLegendreCoeff f ij.1 ij.2)‖ ^ 2 ≤
      (4 : ℝ) ^ (r₁ + r₂ + 1) *
        ((∑' lm : ℕ × ℕ,
          if lm ∉ Real.hyperbolicCrossShift r₁ r₂ n γ then
            ((lm.1 : ℝ) + 1 / 2) * ((lm.2 : ℝ) + 1 / 2) *
              (∑' ij : ℕ × ℕ,
                if (((lm.1 + r₁ : ℕ) : ℝ) ≤ (ij.1 : ℝ) ∧
                    ((lm.2 + r₂ : ℕ) : ℝ) ≤ (ij.2 : ℝ)) ∧ 1 ≤ ij.1 ∧ 1 ≤ ij.2 then
                  coeffPowWeight r₁ r₂ (fun p ↦ fourierLegendreCoeff f p.1 p.2) ij else 0) ^ 2
          else 0) +
        2 * ∑ lm ∈ Real.hyperbolicCrossShift r₁ r₂ n γ,
          ((lm.1 : ℝ) + 1 / 2) * ((lm.2 : ℝ) + 1 / 2) *
            ((∑' ij : ℕ × ℕ,
              if (n / ((lm.2 + r₂ : ℕ) : ℝ) ^ γ ≤ (ij.1 : ℝ) ∧
                  ((lm.2 + r₂ : ℕ) : ℝ) ≤ (ij.2 : ℝ)) ∧ 1 ≤ ij.1 ∧ 1 ≤ ij.2 then
                coeffPowWeight r₁ r₂ (fun p ↦ fourierLegendreCoeff f p.1 p.2) ij else 0) ^ 2 +
            (∑' ij : ℕ × ℕ,
              if (ij.1 ∈ Finset.Icc (lm.1 + r₁) ⌊n / ((lm.2 + r₂ : ℕ) : ℝ) ^ γ⌋₊ ∧
                  (n / (ij.1 : ℝ)) ^ (1 / γ) < (ij.2 : ℝ)) ∧ 1 ≤ ij.1 ∧ 1 ≤ ij.2 then
                coeffPowWeight r₁ r₂ (fun p ↦ fourierLegendreCoeff f p.1 p.2) ij else 0) ^ 2)) := by
  classical
  have hr₁ : 1 ≤ r₁ := hr₂.trans hr
  have hγ_pos : 0 < γ := by linarith
  let Ω := Real.hyperbolicCross r₁ r₂ n γ
  let S := Real.hyperbolicCrossShift r₁ r₂ n γ
  let w := coeffPowWeight r₁ r₂ (fun p ↦ fourierLegendreCoeff f p.1 p.2)
  obtain ⟨_, _, hbd_init⟩ := inner_sq_tail_le hs hr hμ
  obtain ⟨hw_all, _⟩ := hbd_init 1 1 le_rfl le_rfl f hf
  have hstep1 := norm_mixedDerivL2_sub_truncOpL2_sq hs hr₂ hr hμ Ω hf
  rw [← hcTruncL2_def] at hstep1
  have hterm_lm : ∀ lm : ℕ × ℕ,
      (∑' ij : ℕ × ℕ,
        if ij ∉ Ω then
          fourierLegendreCoeff f ij.1 ij.2 *
            fourierLegendreCoeff (basisDerivL2 r₁ r₂ ij.1 ij.2) lm.1 lm.2 else 0) ^ 2 ≤
      (4 : ℝ) ^ (r₁ + r₂ + 1) *
        ((if lm ∉ S then
          ((lm.1 : ℝ) + 1 / 2) * ((lm.2 : ℝ) + 1 / 2) *
            (∑' ij : ℕ × ℕ,
              if (((lm.1 + r₁ : ℕ) : ℝ) ≤ (ij.1 : ℝ) ∧
                  ((lm.2 + r₂ : ℕ) : ℝ) ≤ (ij.2 : ℝ)) ∧ 1 ≤ ij.1 ∧ 1 ≤ ij.2 then w ij else 0) ^ 2
        else 0) +
        (if lm ∈ S then
          2 * (((lm.1 : ℝ) + 1 / 2) * ((lm.2 : ℝ) + 1 / 2) *
            ((∑' ij : ℕ × ℕ,
              if (n / ((lm.2 + r₂ : ℕ) : ℝ) ^ γ ≤ (ij.1 : ℝ) ∧
                  ((lm.2 + r₂ : ℕ) : ℝ) ≤ (ij.2 : ℝ)) ∧ 1 ≤ ij.1 ∧ 1 ≤ ij.2 then w ij else 0) ^ 2 +
            (∑' ij : ℕ × ℕ,
              if (ij.1 ∈ Finset.Icc (lm.1 + r₁) ⌊n / ((lm.2 + r₂ : ℕ) : ℝ) ^ γ⌋₊ ∧
                  (n / (ij.1 : ℝ)) ^ (1 / γ) < (ij.2 : ℝ)) ∧ 1 ≤ ij.1 ∧ 1 ≤ ij.2 then
                w ij else 0) ^ 2))
        else 0)) := by
    rintro ⟨l, m⟩
    have hw_sub : Summable (fun ij : ℕ × ℕ ↦
        if ij ∉ Ω ∧ l + r₁ ≤ ij.1 ∧ m + r₂ ≤ ij.2 then w ij else 0) :=
      Summable.of_nonneg_of_le
        (fun _ ↦ by split_ifs <;> [exact coeffPowWeight_nonneg _ _ _ _; exact le_rfl])
        (fun ij ↦ by
          by_cases h1 : ij ∉ Ω ∧ l + r₁ ≤ ij.1 ∧ m + r₂ ≤ ij.2
          · simp only [h1, and_self, ↓reduceIte, hr₁.trans ((Nat.le_add_left r₁ l).trans h1.2.1),
              hr₂.trans ((Nat.le_add_left r₂ m).trans h1.2.2), Nat.one_le_cast]
            exact le_rfl
          · simp only [h1, ↓reduceIte]
            split_ifs <;> [exact coeffPowWeight_nonneg _ _ _ _; exact le_rfl]) hw_all
    have hpt : ∀ ij : ℕ × ℕ,
        |if ij ∉ Ω then
          fourierLegendreCoeff f ij.1 ij.2 *
            fourierLegendreCoeff (basisDerivL2 r₁ r₂ ij.1 ij.2) l m else 0| ≤
        (2 : ℝ) ^ (r₁ + r₂ + 1) * Real.sqrt ((l : ℝ) + 1 / 2) * Real.sqrt ((m : ℝ) + 1 / 2) *
          (if ij ∉ Ω ∧ l + r₁ ≤ ij.1 ∧ m + r₂ ≤ ij.2 then w ij else 0) := by
      rintro ⟨k, j⟩
      by_cases hmem : (k, j) ∉ Ω
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hmem h, abs_mul]
        have hcoeff_nn : 0 ≤ fourierLegendreCoeff (basisDerivL2 r₁ r₂ k j) l m := by
          rw [fourierLegendreCoeff_basisDerivL2 hr₁ hr₂ k j l m]
          exact mul_nonneg (mul_nonneg (by positivity)
            (Polynomial.legendreDerivCoeff_nonneg r₁ k l))
            (Polynomial.legendreDerivCoeff_nonneg r₂ j m)
        rw [abs_of_nonneg hcoeff_nn]
        refine (mul_le_mul_of_nonneg_left (fourierLegendreCoeff_basisDerivL2_le_ite hr₁ hr₂ k j l m)
          (abs_nonneg _)).trans_eq ?_
        by_cases hle : l + r₁ ≤ k ∧ m + r₂ ≤ j
        · simp only [hmem, hle, and_self, not_false_eq_true, ↓reduceIte]
          dsimp only [w]; rw [coeffPowWeight_def]; ring
        · simp [hmem, hle]
      · simp [hmem]
    have hcol : Summable (fun ij : ℕ × ℕ ↦
        if ij ∉ Ω then
          fourierLegendreCoeff f ij.1 ij.2 *
            fourierLegendreCoeff (basisDerivL2 r₁ r₂ ij.1 ij.2) l m else 0) :=
      Summable.of_norm (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
        (fun ij ↦ (Real.norm_eq_abs _).trans_le (hpt ij)) (hw_sub.mul_left _))
    have habs_le :
        |∑' ij : ℕ × ℕ,
          if ij ∉ Ω then
            fourierLegendreCoeff f ij.1 ij.2 *
              fourierLegendreCoeff (basisDerivL2 r₁ r₂ ij.1 ij.2) l m else 0| ≤
        (2 : ℝ) ^ (r₁ + r₂ + 1) * Real.sqrt ((l : ℝ) + 1 / 2) * Real.sqrt ((m : ℝ) + 1 / 2) *
          ∑' ij : ℕ × ℕ, if ij ∉ Ω ∧ l + r₁ ≤ ij.1 ∧ m + r₂ ≤ ij.2 then w ij else 0 := by
      calc |∑' ij : ℕ × ℕ,
            if ij ∉ Ω then
              fourierLegendreCoeff f ij.1 ij.2 *
                fourierLegendreCoeff (basisDerivL2 r₁ r₂ ij.1 ij.2) l m else 0|
          = ‖∑' ij : ℕ × ℕ,
              if ij ∉ Ω then
                fourierLegendreCoeff f ij.1 ij.2 *
                  fourierLegendreCoeff (basisDerivL2 r₁ r₂ ij.1 ij.2) l m else 0‖ :=
            (Real.norm_eq_abs _).symm
        _ ≤ ∑' ij : ℕ × ℕ,
              ‖if ij ∉ Ω then
                fourierLegendreCoeff f ij.1 ij.2 *
                  fourierLegendreCoeff (basisDerivL2 r₁ r₂ ij.1 ij.2) l m else 0‖ :=
            norm_tsum_le_tsum_norm hcol.norm
        _ = ∑' ij : ℕ × ℕ,
              |if ij ∉ Ω then
                fourierLegendreCoeff f ij.1 ij.2 *
                  fourierLegendreCoeff (basisDerivL2 r₁ r₂ ij.1 ij.2) l m else 0| := by
            simp only [Real.norm_eq_abs]
        _ ≤ ∑' ij : ℕ × ℕ,
              (2 : ℝ) ^ (r₁ + r₂ + 1) * Real.sqrt ((l : ℝ) + 1 / 2) *
                Real.sqrt ((m : ℝ) + 1 / 2) *
                (if ij ∉ Ω ∧ l + r₁ ≤ ij.1 ∧ m + r₂ ≤ ij.2 then w ij else 0) :=
            hcol.abs.tsum_le_tsum hpt (hw_sub.mul_left _)
        _ = _ := tsum_mul_left
    have hsq_le :
        (∑' ij : ℕ × ℕ,
          if ij ∉ Ω then
            fourierLegendreCoeff f ij.1 ij.2 *
              fourierLegendreCoeff (basisDerivL2 r₁ r₂ ij.1 ij.2) l m else 0) ^ 2 ≤
        (4 : ℝ) ^ (r₁ + r₂ + 1) * ((l : ℝ) + 1 / 2) * ((m : ℝ) + 1 / 2) *
          (∑' ij : ℕ × ℕ, if ij ∉ Ω ∧ l + r₁ ≤ ij.1 ∧ m + r₂ ≤ ij.2 then w ij else 0) ^ 2 := by
      calc _ = |∑' ij, _| ^ 2 := (sq_abs _).symm
        _ ≤ ((2 : ℝ) ^ (r₁ + r₂ + 1) * Real.sqrt ((l : ℝ) + 1 / 2) *
              Real.sqrt ((m : ℝ) + 1 / 2) * ∑' ij, _) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) habs_le 2
        _ = _ := by
            rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity),
              Real.sq_sqrt (by positivity), ← pow_mul, mul_comm (r₁ + r₂ + 1) 2, pow_mul]
            norm_num
    refine hsq_le.trans ?_
    by_cases hS : (l, m) ∈ S
    · simp only [hS, not_true_eq_false, ite_false, ite_true, zero_add]
      let fA : ℕ × ℕ → ℝ := fun ij ↦
        if (n / ((m + r₂ : ℕ) : ℝ) ^ γ ≤ (ij.1 : ℝ) ∧
            ((m + r₂ : ℕ) : ℝ) ≤ (ij.2 : ℝ)) ∧ 1 ≤ ij.1 ∧ 1 ≤ ij.2 then w ij else 0
      let fB : ℕ × ℕ → ℝ := fun ij ↦
        if (ij.1 ∈ Finset.Icc (l + r₁) ⌊n / ((m + r₂ : ℕ) : ℝ) ^ γ⌋₊ ∧
            (n / (ij.1 : ℝ)) ^ (1 / γ) < (ij.2 : ℝ)) ∧ 1 ≤ ij.1 ∧ 1 ≤ ij.2 then w ij else 0
      have hfA : Summable fA := Summable.of_nonneg_of_le
        (fun _ ↦ by dsimp [fA]; split_ifs <;> [exact coeffPowWeight_nonneg _ _ _ _; exact le_rfl])
        (fun ij ↦ by
          dsimp only [fA]
          by_cases h1 : (n / ((m + r₂ : ℕ) : ℝ) ^ γ ≤ (ij.1 : ℝ) ∧
              ((m + r₂ : ℕ) : ℝ) ≤ (ij.2 : ℝ)) ∧ 1 ≤ ij.1 ∧ 1 ≤ ij.2
          · rw [ite_eq_left_iff.mpr fun h ↦ absurd h1 h,
              ite_eq_left_iff.mpr fun h ↦ absurd ⟨⟨by exact_mod_cast h1.2.1,
                by exact_mod_cast h1.2.2⟩, h1.2.1, h1.2.2⟩ h]
          · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1]
            split_ifs <;> [exact coeffPowWeight_nonneg _ _ _ _; exact le_rfl]) hw_all
      have hfB : Summable fB := Summable.of_nonneg_of_le
        (fun _ ↦ by dsimp [fB]; split_ifs <;> [exact coeffPowWeight_nonneg _ _ _ _; exact le_rfl])
        (fun ij ↦ by
          dsimp only [fB]
          by_cases h1 : (ij.1 ∈ Finset.Icc (l + r₁) ⌊n / ((m + r₂ : ℕ) : ℝ) ^ γ⌋₊ ∧
              (n / (ij.1 : ℝ)) ^ (1 / γ) < (ij.2 : ℝ)) ∧ 1 ≤ ij.1 ∧ 1 ≤ ij.2
          · rw [ite_eq_left_iff.mpr fun h ↦ absurd h1 h,
              ite_eq_left_iff.mpr fun h ↦ absurd ⟨⟨by exact_mod_cast h1.2.1,
                by exact_mod_cast h1.2.2⟩, h1.2.1, h1.2.2⟩ h]
          · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1]
            split_ifs <;> [exact coeffPowWeight_nonneg _ _ _ _; exact le_rfl]) hw_all
      have hsum_le : (∑' ij : ℕ × ℕ, if ij ∉ Ω ∧ l + r₁ ≤ ij.1 ∧ m + r₂ ≤ ij.2 then w ij else 0) ≤
          (∑' ij, fA ij) + ∑' ij, fB ij := by
        rw [← hfA.tsum_add hfB]
        refine hw_sub.tsum_le_tsum (fun ij ↦ ?_) (hfA.add hfB)
        dsimp only [fA, fB]
        by_cases hij : ij ∉ Ω ∧ l + r₁ ≤ ij.1 ∧ m + r₂ ≤ ij.2
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd hij h]
          rcases hij with ⟨hnotΩ, hk_ge, hj_ge⟩
          have hk1 : 1 ≤ ij.1 := hr₁.trans ((Nat.le_add_left r₁ l).trans hk_ge)
          have hj1 : 1 ≤ ij.2 := hr₂.trans ((Nat.le_add_left r₂ m).trans hj_ge)
          have hnot_prod : n < (ij.1 : ℝ) * (ij.2 : ℝ) ^ γ := by
            by_contra hle; push Not at hle
            exact hnotΩ ((Real.mem_hyperbolicCross_iff hr₁ hr₂ hγ).mpr
              ⟨(Nat.le_add_left r₁ l).trans hk_ge, (Nat.le_add_left r₂ m).trans hj_ge, hle⟩)
          by_cases hk_cut : n / ((m + r₂ : ℕ) : ℝ) ^ γ ≤ (ij.1 : ℝ)
          · have hA_true : (n / ((m + r₂ : ℕ) : ℝ) ^ γ ≤ (ij.1 : ℝ) ∧
                ((m + r₂ : ℕ) : ℝ) ≤ (ij.2 : ℝ)) ∧ 1 ≤ ij.1 ∧ 1 ≤ ij.2 :=
              ⟨⟨hk_cut, by exact_mod_cast hj_ge⟩, hk1, hj1⟩
            rw [ite_eq_left_iff.mpr fun h ↦ absurd hA_true h]
            exact le_add_of_nonneg_right
              (by split_ifs <;> [exact coeffPowWeight_nonneg _ _ _ _; exact le_rfl])
          · push Not at hk_cut
            have hn_nn : 0 ≤ n := le_trans (by positivity)
              ((Real.mem_hyperbolicCrossShift_iff hr₁ hr₂ hγ).mp hS)
            have hk_pos : (0 : ℝ) < ij.1 := Nat.cast_pos.mpr hk1
            have hj_gt : (n / (ij.1 : ℝ)) ^ (1 / γ) < (ij.2 : ℝ) := by
              have hpow := Real.rpow_lt_rpow (div_nonneg hn_nn hk_pos.le)
                ((div_lt_iff₀' hk_pos).mpr hnot_prod) (one_div_pos.mpr hγ_pos)
              rwa [← Real.rpow_mul (Nat.cast_nonneg _), mul_one_div_cancel hγ_pos.ne',
                Real.rpow_one] at hpow
            have hB_true : (ij.1 ∈ Finset.Icc (l + r₁) ⌊n / ((m + r₂ : ℕ) : ℝ) ^ γ⌋₊ ∧
                (n / (ij.1 : ℝ)) ^ (1 / γ) < (ij.2 : ℝ)) ∧ 1 ≤ ij.1 ∧ 1 ≤ ij.2 :=
              ⟨⟨Finset.mem_Icc.mpr ⟨hk_ge, Nat.le_floor hk_cut.le⟩, hj_gt⟩, hk1, hj1⟩
            rw [ite_eq_left_iff.mpr fun h ↦ absurd hB_true h]
            exact le_add_of_nonneg_left
              (by split_ifs <;> [exact coeffPowWeight_nonneg _ _ _ _; exact le_rfl])
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hij]
          exact add_nonneg (by split_ifs <;> [exact coeffPowWeight_nonneg _ _ _ _; exact le_rfl])
            (by split_ifs <;> [exact coeffPowWeight_nonneg _ _ _ _; exact le_rfl])
      have hsq2 : (∑' ij : ℕ × ℕ, if ij ∉ Ω ∧ l + r₁ ≤ ij.1 ∧ m + r₂ ≤ ij.2 then w ij else 0) ^ 2 ≤
          2 * ((∑' ij, fA ij) ^ 2 + (∑' ij, fB ij) ^ 2) :=
        (pow_le_pow_left₀
          (tsum_nonneg fun _ ↦ by split_ifs <;> [exact coeffPowWeight_nonneg _ _ _ _; exact le_rfl])
          hsum_le 2).trans (by nlinarith [sq_nonneg ((∑' ij, fA ij) - ∑' ij, fB ij)])
      exact (mul_le_mul_of_nonneg_left hsq2 (by positivity)).trans_eq (by ring)
    · simp only [hS, not_false_eq_true, ite_true, ite_false, add_zero]
      have hfOut : Summable (fun ij : ℕ × ℕ ↦
          if (((l + r₁ : ℕ) : ℝ) ≤ (ij.1 : ℝ) ∧ ((m + r₂ : ℕ) : ℝ) ≤ (ij.2 : ℝ)) ∧
              1 ≤ ij.1 ∧ 1 ≤ ij.2 then w ij else 0) :=
        Summable.of_nonneg_of_le
          (fun _ ↦ by split_ifs <;> [exact coeffPowWeight_nonneg _ _ _ _; exact le_rfl])
          (fun ij ↦ by
            by_cases h1 : (((l + r₁ : ℕ) : ℝ) ≤ (ij.1 : ℝ) ∧ ((m + r₂ : ℕ) : ℝ) ≤ (ij.2 : ℝ)) ∧
                1 ≤ ij.1 ∧ 1 ≤ ij.2
            · rw [ite_eq_left_iff.mpr fun h ↦ absurd h1 h,
                ite_eq_left_iff.mpr fun h ↦ absurd ⟨⟨by exact_mod_cast h1.2.1,
                  by exact_mod_cast h1.2.2⟩, h1.2.1, h1.2.2⟩ h]
            · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1]
              split_ifs <;> [exact coeffPowWeight_nonneg _ _ _ _; exact le_rfl]) hw_all
      have hsum_le : (∑' ij : ℕ × ℕ, if ij ∉ Ω ∧ l + r₁ ≤ ij.1 ∧ m + r₂ ≤ ij.2 then w ij else 0) ≤
          ∑' ij : ℕ × ℕ,
            if (((l + r₁ : ℕ) : ℝ) ≤ (ij.1 : ℝ) ∧ ((m + r₂ : ℕ) : ℝ) ≤ (ij.2 : ℝ)) ∧
                1 ≤ ij.1 ∧ 1 ≤ ij.2 then w ij else 0 := by
        refine hw_sub.tsum_le_tsum (fun ij ↦ ?_) hfOut
        by_cases hij : ij ∉ Ω ∧ l + r₁ ≤ ij.1 ∧ m + r₂ ≤ ij.2
        · have htrue : (((l + r₁ : ℕ) : ℝ) ≤ (ij.1 : ℝ) ∧ ((m + r₂ : ℕ) : ℝ) ≤ (ij.2 : ℝ)) ∧
              1 ≤ ij.1 ∧ 1 ≤ ij.2 :=
            ⟨⟨by exact_mod_cast hij.2.1, by exact_mod_cast hij.2.2⟩,
              hr₁.trans ((Nat.le_add_left r₁ l).trans hij.2.1),
              hr₂.trans ((Nat.le_add_left r₂ m).trans hij.2.2)⟩
          rw [ite_eq_left_iff.mpr fun h ↦ absurd hij h, ite_eq_left_iff.mpr fun h ↦ absurd htrue h]
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hij]
          split_ifs <;> [exact coeffPowWeight_nonneg _ _ _ _; exact le_rfl]
      simp only [mul_assoc]
      gcongr
      exact tsum_nonneg fun _ ↦ by split_ifs <;> [exact coeffPowWeight_nonneg _ _ _ _; exact le_rfl]
  obtain ⟨C_out, hC_out, hbd_out⟩ := inner_sq_tail_le hs hr hμ
  set β₁ := μ - 2 * (r₁ : ℝ) + 1 / s + 1 / 2
  set β₂ := μ - 2 * (r₂ : ℝ) + 1 / s + 1 / 2
  have hβ₁_gt : 1 < β₁ := by dsimp [β₁]; linarith
  have hβ₂_gt : 1 < β₂ := by
    have hr_cast : (r₂ : ℝ) ≤ r₁ := by exact_mod_cast hr
    dsimp [β₁, β₂] at hβ₁_gt ⊢; linarith
  have hmaj_out : Summable (fun lm : ℕ × ℕ ↦
      ((lm.1 + r₁ : ℕ) : ℝ) ^ (1 - 2 * β₁) * ((lm.2 + r₂ : ℕ) : ℝ) ^ (1 - 2 * β₂)) :=
    (Real.summable_nat_add_rpow_of_lt_neg_one (by linarith) r₁ hr₁).mul_of_nonneg
      (Real.summable_nat_add_rpow_of_lt_neg_one (by linarith) r₂ hr₂)
      (fun _ ↦ by positivity) (fun _ ↦ by positivity)
  have hout_sum : Summable (fun lm : ℕ × ℕ ↦
      if lm ∉ S then
        ((lm.1 : ℝ) + 1 / 2) * ((lm.2 : ℝ) + 1 / 2) *
          (∑' ij : ℕ × ℕ,
            if (((lm.1 + r₁ : ℕ) : ℝ) ≤ (ij.1 : ℝ) ∧
                ((lm.2 + r₂ : ℕ) : ℝ) ≤ (ij.2 : ℝ)) ∧ 1 ≤ ij.1 ∧ 1 ≤ ij.2 then w ij else 0) ^ 2
      else 0) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity) (fun lm ↦ ?_)
      (hmaj_out.mul_left (C_out * (mixedSmoothNorm s μ f) ^ 2))
    by_cases hlm : lm ∉ S
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hlm h]
      have hL1 : (1 : ℝ) ≤ ((lm.1 + r₁ : ℕ) : ℝ) := by
        exact_mod_cast hr₁.trans (Nat.le_add_left r₁ lm.1)
      have hM1 : (1 : ℝ) ≤ ((lm.2 + r₂ : ℕ) : ℝ) := by
        exact_mod_cast hr₂.trans (Nat.le_add_left r₂ lm.2)
      have h1 := (hbd_out ((lm.1 + r₁ : ℕ) : ℝ) ((lm.2 + r₂ : ℕ) : ℝ) hL1 hM1 f hf).2
      have hl_pos : (0 : ℝ) < ((lm.1 + r₁ : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hm_pos : (0 : ℝ) < ((lm.2 + r₂ : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hl_le : (lm.1 : ℝ) + 1 / 2 ≤ ((lm.1 + r₁ : ℕ) : ℝ) := by
        push_cast; linarith [show (1 : ℝ) ≤ r₁ by exact_mod_cast hr₁]
      have hm_le : (lm.2 : ℝ) + 1 / 2 ≤ ((lm.2 + r₂ : ℕ) : ℝ) := by
        push_cast; linarith [show (1 : ℝ) ≤ r₂ by exact_mod_cast hr₂]
      calc ((lm.1 : ℝ) + 1 / 2) * ((lm.2 : ℝ) + 1 / 2) * _
          ≤ ((lm.1 + r₁ : ℕ) : ℝ) * ((lm.2 + r₂ : ℕ) : ℝ) *
              (C_out * (mixedSmoothNorm s μ f) ^ 2 *
                ((lm.1 + r₁ : ℕ) : ℝ) ^ (-2 * β₁) * ((lm.2 + r₂ : ℕ) : ℝ) ^ (-2 * β₂)) :=
            mul_le_mul (mul_le_mul hl_le hm_le (by positivity) (by positivity)) h1
              (by positivity) (by positivity)
        _ = C_out * (mixedSmoothNorm s μ f) ^ 2 *
              ((((lm.1 + r₁ : ℕ) : ℝ) ^ (1 : ℝ) * ((lm.1 + r₁ : ℕ) : ℝ) ^ (-2 * β₁)) *
                (((lm.2 + r₂ : ℕ) : ℝ) ^ (1 : ℝ) * ((lm.2 + r₂ : ℕ) : ℝ) ^ (-2 * β₂))) := by
            rw [Real.rpow_one, Real.rpow_one]; ring
        _ = _ := by
            rw [← Real.rpow_add hl_pos, ← Real.rpow_add hm_pos]
            congr 2 <;> ring
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hlm]; positivity
  have hin_sum : Summable (fun lm : ℕ × ℕ ↦
      if lm ∈ S then
        2 * (((lm.1 : ℝ) + 1 / 2) * ((lm.2 : ℝ) + 1 / 2) *
          ((∑' ij : ℕ × ℕ,
            if (n / ((lm.2 + r₂ : ℕ) : ℝ) ^ γ ≤ (ij.1 : ℝ) ∧
                ((lm.2 + r₂ : ℕ) : ℝ) ≤ (ij.2 : ℝ)) ∧ 1 ≤ ij.1 ∧ 1 ≤ ij.2 then w ij else 0) ^ 2 +
          (∑' ij : ℕ × ℕ,
            if (ij.1 ∈ Finset.Icc (lm.1 + r₁) ⌊n / ((lm.2 + r₂ : ℕ) : ℝ) ^ γ⌋₊ ∧
                (n / (ij.1 : ℝ)) ^ (1 / γ) < (ij.2 : ℝ)) ∧ 1 ≤ ij.1 ∧ 1 ≤ ij.2 then
              w ij else 0) ^ 2))
      else 0) :=
    summable_of_ne_finset_zero (s := S) fun lm hlm ↦ by simp [hlm]
  have hlhs_sum : Summable (fun lm : ℕ × ℕ ↦
      (∑' ij : ℕ × ℕ,
        if ij ∉ Ω then
          fourierLegendreCoeff f ij.1 ij.2 *
            fourierLegendreCoeff (basisDerivL2 r₁ r₂ ij.1 ij.2) lm.1 lm.2 else 0) ^ 2) :=
    Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) hterm_lm ((hout_sum.add hin_sum).mul_left _)
  rw [hstep1]
  calc ∑' lm : ℕ × ℕ, _
      ≤ ∑' lm : ℕ × ℕ, (4 : ℝ) ^ (r₁ + r₂ + 1) *
          ((if lm ∉ S then _ else 0) + (if lm ∈ S then _ else 0)) :=
        hlhs_sum.tsum_le_tsum hterm_lm ((hout_sum.add hin_sum).mul_left _)
    _ = (4 : ℝ) ^ (r₁ + r₂ + 1) * ((∑' lm, if lm ∉ S then _ else 0) +
          ∑' lm, if lm ∈ S then _ else 0) := by
        rw [tsum_mul_left, hout_sum.tsum_add hin_sum]
    _ = _ := by
        congr 1; congr 1
        rw [tsum_eq_sum (s := S) (fun lm hlm ↦ by simp [hlm])]
        have hsimpl :
            (∑ lm ∈ S,
              if lm ∈ S then
                2 * (((lm.1 : ℝ) + 1 / 2) * ((lm.2 : ℝ) + 1 / 2) *
                  ((∑' ij : ℕ × ℕ,
                    if (n / ((lm.2 + r₂ : ℕ) : ℝ) ^ γ ≤ (ij.1 : ℝ) ∧
                        ((lm.2 + r₂ : ℕ) : ℝ) ≤ (ij.2 : ℝ)) ∧ 1 ≤ ij.1 ∧ 1 ≤ ij.2 then
                      w ij else 0) ^ 2 +
                  (∑' ij : ℕ × ℕ,
                    if (ij.1 ∈ Finset.Icc (lm.1 + r₁) ⌊n / ((lm.2 + r₂ : ℕ) : ℝ) ^ γ⌋₊ ∧
                        (n / (ij.1 : ℝ)) ^ (1 / γ) < (ij.2 : ℝ)) ∧ 1 ≤ ij.1 ∧ 1 ≤ ij.2 then
                      w ij else 0) ^ 2))
              else 0) =
            2 * ∑ lm ∈ S,
              ((lm.1 : ℝ) + 1 / 2) * ((lm.2 : ℝ) + 1 / 2) *
                ((∑' ij : ℕ × ℕ,
                  if (n / ((lm.2 + r₂ : ℕ) : ℝ) ^ γ ≤ (ij.1 : ℝ) ∧
                      ((lm.2 + r₂ : ℕ) : ℝ) ≤ (ij.2 : ℝ)) ∧ 1 ≤ ij.1 ∧ 1 ≤ ij.2 then
                    w ij else 0) ^ 2 +
                (∑' ij : ℕ × ℕ,
                  if (ij.1 ∈ Finset.Icc (lm.1 + r₁) ⌊n / ((lm.2 + r₂ : ℕ) : ℝ) ^ γ⌋₊ ∧
                      (n / (ij.1 : ℝ)) ^ (1 / γ) < (ij.2 : ℝ)) ∧ 1 ≤ ij.1 ∧ 1 ≤ ij.2 then
                    w ij else 0) ^ 2) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun lm hlm ↦ ?_
          rw [ite_eq_left_iff.mpr fun h ↦ absurd hlm h]
        exact hsimpl

private lemma shift_2A_sq_bound {r₁ r₂ : ℕ} {s μ γ : ℝ} (hs : 1 ≤ s) (hr₁ : 1 ≤ r₁)
    (hr₂ : 1 ≤ r₂) (hr : r₂ ≤ r₁) (hμ : 2 * (r₁ : ℝ) - 1 / s + 1 / 2 < μ)
    (hγ : 1 ≤ γ) (hθ : -1 ≤ 1 - 2 * (μ - 2 * (r₁ : ℝ) + 1 / s + 1 / 2) +
      (2 * (μ - 2 * (r₂ : ℝ) + 1 / s + 1 / 2) - 2) / γ) :
    let β₁ := μ - 2 * (r₁ : ℝ) + 1 / s + 1 / 2
    let β₂ := μ - 2 * (r₂ : ℝ) + 1 / s + 1 / 2
    let b := 2 * (γ * β₁ - β₂) + 1
    ∃ C > 0, ∀ (n : ℝ), 2 ≤ n → ∀ f : L2Square, MemMixedSmoothSpace s μ f →
      (∑ lm ∈ Real.hyperbolicCrossShift r₁ r₂ n γ,
        ((lm.1 : ℝ) + 1 / 2) * ((lm.2 : ℝ) + 1 / 2) *
          (∑' ij : ℕ × ℕ,
            if (n / ((lm.2 + r₂ : ℕ) : ℝ) ^ γ ≤ (ij.1 : ℝ) ∧
                ((lm.2 + r₂ : ℕ) : ℝ) ≤ (ij.2 : ℝ)) ∧ 1 ≤ ij.1 ∧ 1 ≤ ij.2 then
              coeffPowWeight r₁ r₂ (fun p ↦ fourierLegendreCoeff f p.1 p.2) ij else 0) ^ 2) ≤
      C * (mixedSmoothNorm s μ f) ^ 2 * n ^ (-2 * (β₁ - 1)) *
        (if b = -1 ∨ 1 - 2 * β₁ + (2 * β₂ - 2) / γ = -1 then Real.log n else 1) := by
  intro β₁ β₂ b
  have hγ_pos : 0 < γ := by linarith
  obtain ⟨C_out, hC_out, hbd_out⟩ := inner_sq_tail_le hs hr hμ
  have hθ_b : 1 + (0 : ℝ) - (b + 1) / γ = 1 - 2 * β₁ + (2 * β₂ - 2) / γ := by
    dsimp [b]; field_simp [hγ_pos.ne']; ring
  have hsum_m : ∃ C_sh > 0, ∀ n : ℝ, 2 ≤ n →
      ∑ lm ∈ Real.hyperbolicCrossShift r₁ r₂ n γ,
        ((lm.1 : ℝ) + 1 / 2) * (((lm.2 : ℝ) + 1 / 2) * ((lm.2 + r₂ : ℕ) : ℝ) ^ (b - 1)) ≤
        C_sh * n ^ 2 *
          (if b = -1 ∨ 1 - 2 * β₁ + (2 * β₂ - 2) / γ = -1 then Real.log n else 1) := by
    rcases lt_trichotomy b (-1) with hb_lt | hb_eq | hb_gt
    · obtain ⟨C_sh, hC_sh, hbd⟩ :=
        Real.sum_hyperbolicCrossShift_mul_add_half_le_of_lt_neg_one r₁ hr₂ γ hb_lt
      refine ⟨2 * C_sh, by positivity, fun n hn ↦ ?_⟩
      have hge : (1 : ℝ) ≤ 2 * (if b = -1 ∨ 1 - 2 * β₁ + (2 * β₂ - 2) / γ = -1 then
          Real.log n else 1) := by split_ifs <;> linarith [half_le_log_of_two_le hn]
      exact (hbd n hn).trans ((le_mul_of_one_le_right (by positivity) hge).trans_eq (by ring))
    · obtain ⟨C_sh, hC_sh, hbd⟩ :=
        Real.sum_hyperbolicCrossShift_mul_add_half_le_of_eq_neg_one r₁ hr₂ γ
      exact ⟨C_sh, hC_sh, fun n hn ↦ by
        rw [hb_eq, show (-1 : ℝ) - 1 = -2 by norm_num]; simpa [hb_eq] using hbd n hn⟩
    · rcases eq_or_lt_of_le hθ with hcrit | hreg
      · obtain ⟨C_sh, hC_sh, hbd⟩ :=
          Real.sum_hyperbolicCrossShift_mul_add_half_le_log_of_neg_one_lt hr₁ hr₂ hγ_pos hb_gt
            (hθ_b.trans hcrit.symm)
        refine ⟨C_sh, hC_sh, fun n hn ↦ ?_⟩
        rw [ite_eq_left_iff.mpr fun h ↦ absurd (Or.inr hcrit.symm) h]
        simpa [Real.rpow_zero, mul_one, add_zero, Real.rpow_two] using hbd n hn
      · obtain ⟨C_sh, hC_sh, hbd⟩ :=
          Real.sum_hyperbolicCrossShift_mul_add_half_le_of_neg_one_lt hr₁ hr₂ hγ_pos hb_gt
            (hθ_b.symm ▸ hreg)
        refine ⟨C_sh, hC_sh, fun n hn ↦ ?_⟩
        rw [ite_eq_right_iff.mpr fun h ↦ False.elim (h.elim hb_gt.ne' hreg.ne')]
        simpa [Real.rpow_zero, mul_one, add_zero, Real.rpow_two] using hbd n hn
  obtain ⟨C_sh, hC_sh, hbd_sh⟩ := hsum_m
  refine ⟨C_out * C_sh, by positivity, fun n hn f hf ↦ ?_⟩
  have hn_pos : 0 < n := by linarith
  have hterm : ∀ lm ∈ Real.hyperbolicCrossShift r₁ r₂ n γ,
      ((lm.1 : ℝ) + 1 / 2) * ((lm.2 : ℝ) + 1 / 2) *
        (∑' ij : ℕ × ℕ,
          if (n / ((lm.2 + r₂ : ℕ) : ℝ) ^ γ ≤ (ij.1 : ℝ) ∧
              ((lm.2 + r₂ : ℕ) : ℝ) ≤ (ij.2 : ℝ)) ∧ 1 ≤ ij.1 ∧ 1 ≤ ij.2 then
            coeffPowWeight r₁ r₂ (fun p ↦ fourierLegendreCoeff f p.1 p.2) ij else 0) ^ 2 ≤
        C_out * (mixedSmoothNorm s μ f) ^ 2 * n ^ (-2 * β₁) *
          (((lm.1 : ℝ) + 1 / 2) * (((lm.2 : ℝ) + 1 / 2) * ((lm.2 + r₂ : ℕ) : ℝ) ^ (b - 1))) := by
    intro lm hlm
    set M := ((lm.2 + r₂ : ℕ) : ℝ)
    have hM_pos : 0 < M := by dsimp [M]; exact Nat.cast_pos.mpr (by omega)
    have hM_one : 1 ≤ M := by dsimp [M]; exact_mod_cast hr₂.trans (Nat.le_add_left r₂ lm.2)
    have hLM := (Real.mem_hyperbolicCrossShift_iff hr₁ hr₂ hγ).mp hlm
    have hA1 : 1 ≤ n / M ^ γ := (one_le_div (by positivity)).mpr
      (le_trans (le_mul_of_one_le_left (by positivity)
        (by exact_mod_cast hr₁.trans (Nat.le_add_left r₁ lm.1))) hLM)
    have h2 := (hbd_out (n / M ^ γ) M hA1 hM_one f hf).2
    have hpow : (n / M ^ γ) ^ (-2 * β₁) * M ^ (-2 * β₂) = n ^ (-2 * β₁) * M ^ (b - 1) := by
      rw [Real.div_rpow hn_pos.le (by positivity), div_eq_mul_inv,
        ← Real.rpow_neg (by positivity), ← Real.rpow_mul hM_pos.le, mul_assoc,
        ← Real.rpow_add hM_pos, show γ * -(-2 * β₁) + -2 * β₂ = b - 1 by dsimp [b]; ring]
    calc ((lm.1 : ℝ) + 1 / 2) * ((lm.2 : ℝ) + 1 / 2) * _
        ≤ ((lm.1 : ℝ) + 1 / 2) * ((lm.2 : ℝ) + 1 / 2) *
            (C_out * (mixedSmoothNorm s μ f) ^ 2 * ((n / M ^ γ) ^ (-2 * β₁) * M ^ (-2 * β₂))) := by
          rw [← mul_assoc (C_out * _)]; exact mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = C_out * (mixedSmoothNorm s μ f) ^ 2 * n ^ (-2 * β₁) *
            (((lm.1 : ℝ) + 1 / 2) * (((lm.2 : ℝ) + 1 / 2) * M ^ (b - 1))) := by
          rw [hpow]; ring
  calc ∑ lm ∈ Real.hyperbolicCrossShift r₁ r₂ n γ,
        ((lm.1 : ℝ) + 1 / 2) * ((lm.2 : ℝ) + 1 / 2) *
          (∑' ij : ℕ × ℕ,
            if (n / ((lm.2 + r₂ : ℕ) : ℝ) ^ γ ≤ (ij.1 : ℝ) ∧
                ((lm.2 + r₂ : ℕ) : ℝ) ≤ (ij.2 : ℝ)) ∧ 1 ≤ ij.1 ∧ 1 ≤ ij.2 then
              coeffPowWeight r₁ r₂ (fun p ↦ fourierLegendreCoeff f p.1 p.2) ij else 0) ^ 2
      ≤ C_out * (mixedSmoothNorm s μ f) ^ 2 * n ^ (-2 * β₁) *
          ∑ lm ∈ Real.hyperbolicCrossShift r₁ r₂ n γ,
            ((lm.1 : ℝ) + 1 / 2) * (((lm.2 : ℝ) + 1 / 2) * ((lm.2 + r₂ : ℕ) : ℝ) ^ (b - 1)) :=
        (Finset.sum_le_sum hterm).trans_eq (Finset.mul_sum _ _ _).symm
    _ ≤ C_out * (mixedSmoothNorm s μ f) ^ 2 * n ^ (-2 * β₁) *
          (C_sh * n ^ 2 *
            (if b = -1 ∨ 1 - 2 * β₁ + (2 * β₂ - 2) / γ = -1 then Real.log n else 1)) :=
        mul_le_mul_of_nonneg_left (hbd_sh n hn) (by positivity)
    _ = C_out * C_sh * (mixedSmoothNorm s μ f) ^ 2 * (n ^ (-2 * β₁) * n ^ (2 : ℝ)) *
          (if b = -1 ∨ 1 - 2 * β₁ + (2 * β₂ - 2) / γ = -1 then Real.log n else 1) := by
        rw [Real.rpow_two]; ring
    _ = C_out * C_sh * (mixedSmoothNorm s μ f) ^ 2 * n ^ (-2 * (β₁ - 1)) *
          (if b = -1 ∨ 1 - 2 * β₁ + (2 * β₂ - 2) / γ = -1 then Real.log n else 1) := by
        rw [← Real.rpow_add hn_pos, show -2 * β₁ + 2 = -2 * (β₁ - 1) by ring]

private lemma outer_rem_sq_le {r₁ r₂ : ℕ} {s μ γ : ℝ} (hs : 1 ≤ s) (hr₁ : 1 ≤ r₁)
    (hr₂ : 1 ≤ r₂) (hr : r₂ ≤ r₁) (hμ : 2 * (r₁ : ℝ) - 1 / s + 1 / 2 < μ)
    (hγ : 1 ≤ γ) (hθ : -1 ≤ 1 - 2 * (μ - 2 * (r₁ : ℝ) + 1 / s + 1 / 2) +
      (2 * (μ - 2 * (r₂ : ℝ) + 1 / s + 1 / 2) - 2) / γ) :
    let β₁ := μ - 2 * (r₁ : ℝ) + 1 / s + 1 / 2
    let β₂ := μ - 2 * (r₂ : ℝ) + 1 / s + 1 / 2
    ∃ C > 0, ∀ (n : ℝ), 2 ≤ n → ∀ f : L2Square, MemMixedSmoothSpace s μ f →
      (∑' lm : ℕ × ℕ,
        if lm ∉ Real.hyperbolicCrossShift r₁ r₂ n γ then
          ((lm.1 : ℝ) + 1 / 2) * ((lm.2 : ℝ) + 1 / 2) *
            (∑' ij : ℕ × ℕ,
              if (((lm.1 + r₁ : ℕ) : ℝ) ≤ (ij.1 : ℝ) ∧
                  ((lm.2 + r₂ : ℕ) : ℝ) ≤ (ij.2 : ℝ)) ∧ 1 ≤ ij.1 ∧ 1 ≤ ij.2 then
                coeffPowWeight r₁ r₂ (fun p ↦ fourierLegendreCoeff f p.1 p.2) ij else 0) ^ 2
        else 0) ≤
      C * (mixedSmoothNorm s μ f) ^ 2 * n ^ (-2 * (β₁ - 1)) *
        (if 1 - 2 * β₁ + (2 * β₂ - 2) / γ = -1 then Real.log n else 1) := by
  intro β₁ β₂
  have hβ₁_gt : 1 < β₁ := by dsimp [β₁]; linarith
  have hβ₂_gt : 1 < β₂ := by
    have hr_cast : (r₂ : ℝ) ≤ r₁ := by exact_mod_cast hr
    dsimp [β₁, β₂] at hβ₁_gt ⊢; linarith
  obtain ⟨C_out, hC_out, hbd_out⟩ := inner_sq_tail_le hs hr hμ
  obtain ⟨C_ext, hC_ext, hbd_ext⟩ := outer_complement_sq_bound hr₁ hr₂ hγ
    (by linarith : 2 < 2 * β₁) (by linarith : 2 < 2 * β₂) hθ
  refine ⟨C_out * C_ext, by positivity, fun n hn f hf ↦ ?_⟩
  obtain ⟨hsum_e, he_bd⟩ := hbd_ext n hn
  let fL : ℕ × ℕ → ℝ := fun lm ↦
    if lm ∉ Real.hyperbolicCrossShift r₁ r₂ n γ then
      ((lm.1 : ℝ) + 1 / 2) * ((lm.2 : ℝ) + 1 / 2) *
        (∑' ij : ℕ × ℕ,
          if (((lm.1 + r₁ : ℕ) : ℝ) ≤ (ij.1 : ℝ) ∧
              ((lm.2 + r₂ : ℕ) : ℝ) ≤ (ij.2 : ℝ)) ∧ 1 ≤ ij.1 ∧ 1 ≤ ij.2 then
            coeffPowWeight r₁ r₂ (fun p ↦ fourierLegendreCoeff f p.1 p.2) ij else 0) ^ 2
    else 0
  let fR : ℕ × ℕ → ℝ := fun lm ↦
    if lm ∉ Real.hyperbolicCrossShift r₁ r₂ n γ then
      ((lm.1 : ℝ) + 1 / 2) * ((lm.2 : ℝ) + 1 / 2) *
        ((lm.1 + r₁ : ℕ) : ℝ) ^ (-(2 * β₁)) * ((lm.2 + r₂ : ℕ) : ℝ) ^ (-(2 * β₂)) else 0
  have hpt : ∀ lm : ℕ × ℕ, fL lm ≤ C_out * (mixedSmoothNorm s μ f) ^ 2 * fR lm := by
    intro lm
    dsimp only [fL, fR]
    by_cases hlm : lm ∉ Real.hyperbolicCrossShift r₁ r₂ n γ
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hlm h, ite_eq_left_iff.mpr fun h ↦ absurd hlm h]
      have hL1 : (1 : ℝ) ≤ ((lm.1 + r₁ : ℕ) : ℝ) := by
        exact_mod_cast hr₁.trans (Nat.le_add_left r₁ lm.1)
      have hM1 : (1 : ℝ) ≤ ((lm.2 + r₂ : ℕ) : ℝ) := by
        exact_mod_cast hr₂.trans (Nat.le_add_left r₂ lm.2)
      have h2 := (hbd_out ((lm.1 + r₁ : ℕ) : ℝ) ((lm.2 + r₂ : ℕ) : ℝ) hL1 hM1 f hf).2
      rw [show -2 * (μ - 2 * (r₁ : ℝ) + 1 / s + 1 / 2) = -(2 * β₁) by dsimp [β₁]; ring,
        show -2 * (μ - 2 * (r₂ : ℝ) + 1 / s + 1 / 2) = -(2 * β₂) by dsimp [β₂]; ring] at h2
      exact (mul_le_mul_of_nonneg_left h2 (by positivity)).trans_eq (by ring)
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hlm,
        ite_eq_right_iff.mpr fun h ↦ absurd h hlm, mul_zero]
  have hsumR : Summable fR := hsum_e
  have he_bdR : ∑' lm : ℕ × ℕ, fR lm ≤
      C_ext * n ^ (2 - 2 * β₁) *
        (if 1 - 2 * β₁ + (2 * β₂ - 2) / γ = -1 then Real.log n else 1) := he_bd
  have hsumL : Summable fL :=
    Summable.of_nonneg_of_le (fun _ ↦ by dsimp [fL]; split_ifs <;> positivity) hpt
      (hsumR.mul_left (C_out * (mixedSmoothNorm s μ f) ^ 2))
  calc ∑' lm : ℕ × ℕ, fL lm
      ≤ ∑' lm : ℕ × ℕ, C_out * (mixedSmoothNorm s μ f) ^ 2 * fR lm :=
        hsumL.tsum_le_tsum hpt (hsumR.mul_left (C_out * (mixedSmoothNorm s μ f) ^ 2))
    _ = C_out * (mixedSmoothNorm s μ f) ^ 2 * ∑' lm : ℕ × ℕ, fR lm := tsum_mul_left
    _ ≤ C_out * (mixedSmoothNorm s μ f) ^ 2 *
          (C_ext * n ^ (2 - 2 * β₁) *
            (if 1 - 2 * β₁ + (2 * β₂ - 2) / γ = -1 then Real.log n else 1)) :=
        mul_le_mul_of_nonneg_left he_bdR (by positivity)
    _ = C_out * C_ext * (mixedSmoothNorm s μ f) ^ 2 * n ^ (-2 * (β₁ - 1)) *
          (if 1 - 2 * β₁ + (2 * β₂ - 2) / γ = -1 then Real.log n else 1) := by
        rw [show 2 - 2 * β₁ = -2 * (β₁ - 1) by ring]; ring

private lemma shift_2B_sq_bound {r₁ r₂ : ℕ} {s μ γ : ℝ} (hs : 1 ≤ s) (hr₁ : 1 ≤ r₁)
    (hr₂ : 1 ≤ r₂) (hr : r₂ ≤ r₁) (hμ : 2 * (r₁ : ℝ) - 1 / s + 1 / 2 < μ)
    (hγ : 1 ≤ γ) (hθ : -1 ≤ 1 - 2 * (μ - 2 * (r₁ : ℝ) + 1 / s + 1 / 2) +
      (2 * (μ - 2 * (r₂ : ℝ) + 1 / s + 1 / 2) - 2) / γ) :
    let β₁ := μ - 2 * (r₁ : ℝ) + 1 / s + 1 / 2
    let β₂ := μ - 2 * (r₂ : ℝ) + 1 / s + 1 / 2
    let b := 2 * (γ * β₁ - β₂) + 1
    let eB : ℝ :=
      if γ < γL2₂ r₁ r₂ s μ then (if b = -1 then 1 else 0)
      else if γ = γL2₂ r₁ r₂ s μ then (if γ = 1 then 3 - 2 / s else 2 - 2 / s)
      else (if 1 - 2 * β₁ + (2 * β₂ - 2) / γ = -1 then 1 else 0)
    ∃ C > 0, ∀ (n : ℝ), 2 ≤ n → ∀ f : L2Square, MemMixedSmoothSpace s μ f →
      (∑ lm ∈ Real.hyperbolicCrossShift r₁ r₂ n γ,
        ((lm.1 : ℝ) + 1 / 2) * ((lm.2 : ℝ) + 1 / 2) *
          (∑' ij : ℕ × ℕ,
            if (ij.1 ∈ Finset.Icc (lm.1 + r₁) ⌊n / ((lm.2 + r₂ : ℕ) : ℝ) ^ γ⌋₊ ∧
                (n / (ij.1 : ℝ)) ^ (1 / γ) < (ij.2 : ℝ)) ∧ 1 ≤ ij.1 ∧ 1 ≤ ij.2 then
              coeffPowWeight r₁ r₂ (fun p ↦ fourierLegendreCoeff f p.1 p.2) ij else 0) ^ 2) ≤
      C * (mixedSmoothNorm s μ f) ^ 2 * n ^ (-2 * (β₁ - 1)) * (Real.log n) ^ eB := by
  intro β₁ β₂ b eB
  have hγ_pos : 0 < γ := by linarith
  rcases lt_trichotomy γ (γL2₂ r₁ r₂ s μ) with hlt | heq | hgt
  · obtain ⟨C_b, hC_b, hbd_b⟩ := inner_sq_band_lt_le hs hr₁ hr₂ hr hμ hγ hlt
    have hθ_b : 1 + (0 : ℝ) - (b + 1) / γ = 1 - 2 * β₁ + (2 * β₂ - 2) / γ := by
      dsimp [b]; field_simp [hγ_pos.ne']; ring
    have hθ_gt : -1 < 1 - 2 * β₁ + (2 * β₂ - 2) / γ := by
      have hβ₁_pos : 0 < β₁ := by
        have : 1 / s ≤ 1 := div_le_one_of_le₀ hs (by linarith); dsimp [β₁]; linarith
      have hr_lt : r₂ < r₁ := by
        by_contra hle
        have h1 : r₁ = r₂ := by omega
        subst h1
        rw [γL2₂_def, div_self (by dsimp [β₁] at hβ₁_pos; linarith :
          μ - 2 * (r₁ : ℝ) + 1 / s + 1 / 2 ≠ 0)] at hlt
        linarith
      have hlt3 : γ < γL2₃ r₁ r₂ s μ := hlt.trans (gammaCritL2_ordered hr_lt hμ).2.2
      rw [γL2₃_def] at hlt3
      have hden3 : 0 < μ - 2 * (r₁ : ℝ) + 1 / s - 1 / 2 := by linarith
      have hmul := (lt_div_iff₀ hden3).mp hlt3
      have hdiv : (2 * (β₁ - 1)) < (2 * β₂ - 2) / γ :=
        (lt_div_iff₀ hγ_pos).mpr (by dsimp [β₁, β₂]; linarith)
      linarith
    have hsum_m : ∃ C_sh > 0, ∀ n : ℝ, 2 ≤ n →
        ∑ lm ∈ Real.hyperbolicCrossShift r₁ r₂ n γ,
          ((lm.1 : ℝ) + 1 / 2) * (((lm.2 : ℝ) + 1 / 2) * ((lm.2 + r₂ : ℕ) : ℝ) ^ (b - 1)) ≤
          C_sh * n ^ 2 * (Real.log n) ^ (if b = -1 then (1 : ℝ) else 0) := by
      rcases lt_trichotomy b (-1) with hb_lt | hb_eq | hb_gt
      · obtain ⟨C_sh, hC_sh, hbd⟩ :=
          Real.sum_hyperbolicCrossShift_mul_add_half_le_of_lt_neg_one r₁ hr₂ γ hb_lt
        exact ⟨C_sh, hC_sh, fun n hn ↦ by simpa [hb_lt.ne] using hbd n hn⟩
      · obtain ⟨C_sh, hC_sh, hbd⟩ :=
          Real.sum_hyperbolicCrossShift_mul_add_half_le_of_eq_neg_one r₁ hr₂ γ
        exact ⟨C_sh, hC_sh, fun n hn ↦ by
          rw [hb_eq, show (-1 : ℝ) - 1 = -2 by norm_num]; simpa [hb_eq] using hbd n hn⟩
      · obtain ⟨C_sh, hC_sh, hbd⟩ :=
          Real.sum_hyperbolicCrossShift_mul_add_half_le_of_neg_one_lt hr₁ hr₂ hγ_pos hb_gt
            (hθ_b.symm ▸ hθ_gt)
        exact ⟨C_sh, hC_sh, fun n hn ↦ by
          simpa [hb_gt.ne', Real.rpow_zero, mul_one, add_zero, Real.rpow_two] using hbd n hn⟩
    obtain ⟨C_sh, hC_sh, hbd_sh⟩ := hsum_m
    refine ⟨C_b * C_sh, by positivity, fun n hn f hf ↦ ?_⟩
    have hn_pos : 0 < n := by linarith
    have heB : eB = if b = -1 then 1 else 0 := by
      dsimp [eB]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt h]
    rw [heB]
    calc ∑ lm ∈ Real.hyperbolicCrossShift r₁ r₂ n γ,
          ((lm.1 : ℝ) + 1 / 2) * ((lm.2 : ℝ) + 1 / 2) *
            (∑' ij : ℕ × ℕ,
              if (ij.1 ∈ Finset.Icc (lm.1 + r₁) ⌊n / ((lm.2 + r₂ : ℕ) : ℝ) ^ γ⌋₊ ∧
                  (n / (ij.1 : ℝ)) ^ (1 / γ) < (ij.2 : ℝ)) ∧ 1 ≤ ij.1 ∧ 1 ≤ ij.2 then
                coeffPowWeight r₁ r₂ (fun p ↦ fourierLegendreCoeff f p.1 p.2) ij else 0) ^ 2
        ≤ C_b * (mixedSmoothNorm s μ f) ^ 2 * n ^ (-2 * β₁) *
            ∑ lm ∈ Real.hyperbolicCrossShift r₁ r₂ n γ,
              ((lm.1 : ℝ) + 1 / 2) * (((lm.2 : ℝ) + 1 / 2) * ((lm.2 + r₂ : ℕ) : ℝ) ^ (b - 1)) := by
          rw [Finset.mul_sum]; refine Finset.sum_le_sum fun lm hlm ↦ ?_
          have h2 := hbd_b n hn lm.1 lm.2 hlm f hf
          rw [show 2 * (γ * β₁ - β₂) = b - 1 by dsimp [b]; ring] at h2
          exact (mul_le_mul_of_nonneg_left h2 (by positivity)).trans_eq (by ring)
      _ ≤ C_b * (mixedSmoothNorm s μ f) ^ 2 * n ^ (-2 * β₁) *
            (C_sh * n ^ 2 * (Real.log n) ^ (if b = -1 then (1 : ℝ) else 0)) :=
          mul_le_mul_of_nonneg_left (hbd_sh n hn) (by positivity)
      _ = C_b * C_sh * (mixedSmoothNorm s μ f) ^ 2 * (n ^ (-2 * β₁) * n ^ (2 : ℝ)) *
            (Real.log n) ^ (if b = -1 then (1 : ℝ) else 0) := by
          rw [Real.rpow_two]; ring
      _ = C_b * C_sh * (mixedSmoothNorm s μ f) ^ 2 * n ^ (-2 * (β₁ - 1)) *
            (Real.log n) ^ (if b = -1 then (1 : ℝ) else 0) := by
          rw [← Real.rpow_add hn_pos, show -2 * β₁ + 2 = -2 * (β₁ - 1) by ring]
  · obtain ⟨C_b, hC_b, hbd_b⟩ := inner_sq_band_eq_le hs hr₁ hr₂ hr hμ hγ heq
    have hsum_sh : ∃ C_sh > 0, ∀ n : ℝ, 2 ≤ n →
        ∑ lm ∈ Real.hyperbolicCrossShift r₁ r₂ n γ,
          ((lm.1 : ℝ) + 1 / 2) * ((lm.2 : ℝ) + 1 / 2) ≤
          C_sh * n ^ 2 * (Real.log n) ^ (if γ = 1 then (1 : ℝ) else 0) := by
      rcases eq_or_lt_of_le hγ with rfl | hγ1
      · obtain ⟨C_sh, hC_sh, hbd⟩ :=
          Real.sum_hyperbolicCrossShift_mul_add_half_le_log_of_neg_one_lt
            (b := 1) (c := 0) hr₁ hr₂ zero_lt_one (by norm_num) (by norm_num)
        exact ⟨C_sh, hC_sh, fun n hn ↦ by
          simpa [Real.rpow_zero, sub_self, mul_one, add_zero, Real.rpow_two] using hbd n hn⟩
      · obtain ⟨C_sh, hC_sh, hbd⟩ :=
          Real.sum_hyperbolicCrossShift_mul_add_half_le_of_neg_one_lt
            (b := 1) (c := 0) hr₁ hr₂ hγ_pos (by norm_num)
            (by have : (2 : ℝ) / γ < 2 := (div_lt_iff₀ hγ_pos).mpr (by linarith); linarith)
        exact ⟨C_sh, hC_sh, fun n hn ↦ by
          simpa [hγ1.ne', Real.rpow_zero, sub_self, mul_one, add_zero, Real.rpow_two] using
            hbd n hn⟩
    obtain ⟨C_sh, hC_sh, hbd_sh⟩ := hsum_sh
    refine ⟨C_b * C_sh, by positivity, fun n hn f hf ↦ ?_⟩
    have hn_pos : 0 < n := by linarith
    have hlog_pos : 0 < Real.log n := by linarith [half_le_log_of_two_le hn]
    have heB : eB = if γ = 1 then 3 - 2 / s else 2 - 2 / s := by
      dsimp [eB]
      rw [ite_eq_right_iff.mpr (fun h ↦ by linarith), ite_eq_left_iff.mpr (fun h ↦ absurd heq h)]
    rw [heB]
    calc _ ≤ C_b * (mixedSmoothNorm s μ f) ^ 2 * n ^ (-2 * β₁) *
            (Real.log n) ^ (2 * (1 - 1 / s)) *
            ∑ lm ∈ Real.hyperbolicCrossShift r₁ r₂ n γ,
              ((lm.1 : ℝ) + 1 / 2) * ((lm.2 : ℝ) + 1 / 2) := by
          rw [Finset.mul_sum]; refine Finset.sum_le_sum fun lm hlm ↦ ?_
          exact (mul_le_mul_of_nonneg_left (hbd_b n hn lm.1 lm.2 hlm f hf)
            (by positivity)).trans_eq (by ring)
      _ ≤ C_b * (mixedSmoothNorm s μ f) ^ 2 * n ^ (-2 * β₁) *
            (Real.log n) ^ (2 * (1 - 1 / s)) *
            (C_sh * n ^ 2 * (Real.log n) ^ (if γ = 1 then (1 : ℝ) else 0)) :=
          mul_le_mul_of_nonneg_left (hbd_sh n hn) (by positivity)
      _ = C_b * C_sh * (mixedSmoothNorm s μ f) ^ 2 * (n ^ (-2 * β₁) * n ^ (2 : ℝ)) *
            ((Real.log n) ^ (2 * (1 - 1 / s)) *
              (Real.log n) ^ (if γ = 1 then (1 : ℝ) else 0)) := by rw [Real.rpow_two]; ring
      _ = _ := by
          rw [← Real.rpow_add hn_pos, ← Real.rpow_add hlog_pos,
            show -2 * β₁ + 2 = -2 * (β₁ - 1) by ring]
          congr 2; split_ifs <;> ring
  · obtain ⟨C_b, hC_b, hbd_b⟩ := inner_sq_band_gt_le hs hr₁ hr₂ hr hμ hγ hgt
    have hθ_c : 1 + 2 * (β₂ / γ - β₁) - ((1 : ℝ) + 1) / γ = 1 - 2 * β₁ + (2 * β₂ - 2) / γ := by
      field_simp [hγ_pos.ne']; ring
    have hsum_sh : ∃ C_sh > 0, ∀ n : ℝ, 2 ≤ n →
        ∑ lm ∈ Real.hyperbolicCrossShift r₁ r₂ n γ,
          ((lm.1 : ℝ) + 1 / 2) * ((lm.1 + r₁ : ℕ) : ℝ) ^ (2 * (β₂ / γ - β₁)) *
            (((lm.2 : ℝ) + 1 / 2) * ((lm.2 + r₂ : ℕ) : ℝ) ^ ((1 : ℝ) - 1)) ≤
          C_sh * n ^ (2 + 2 * (β₂ / γ - β₁)) *
            (Real.log n) ^ (if 1 - 2 * β₁ + (2 * β₂ - 2) / γ = -1 then (1 : ℝ) else 0) := by
      rcases eq_or_lt_of_le hθ with hcrit | hreg
      · obtain ⟨C_sh, hC_sh, hbd⟩ :=
          Real.sum_hyperbolicCrossShift_mul_add_half_le_log_of_neg_one_lt hr₁ hr₂ hγ_pos
            (by norm_num : (-1 : ℝ) < 1) (hθ_c.trans hcrit.symm)
        exact ⟨C_sh, hC_sh, fun n hn ↦ by
          rw [ite_eq_left_iff.mpr fun h ↦ absurd hcrit.symm h, Real.rpow_one]
          exact hbd n hn⟩
      · obtain ⟨C_sh, hC_sh, hbd⟩ :=
          Real.sum_hyperbolicCrossShift_mul_add_half_le_of_neg_one_lt hr₁ hr₂ hγ_pos
            (by norm_num : (-1 : ℝ) < 1) (hθ_c.symm ▸ hreg)
        exact ⟨C_sh, hC_sh, fun n hn ↦ by
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hreg.ne', Real.rpow_zero, mul_one]
          exact hbd n hn⟩
    obtain ⟨C_sh, hC_sh, hbd_sh⟩ := hsum_sh
    refine ⟨C_b * C_sh, by positivity, fun n hn f hf ↦ ?_⟩
    have hn_pos : 0 < n := by linarith
    have heB : eB = if 1 - 2 * β₁ + (2 * β₂ - 2) / γ = -1 then 1 else 0 := by
      dsimp [eB]
      rw [ite_eq_right_iff.mpr (fun h ↦ by linarith),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hgt.ne')]
    rw [heB]
    calc ∑ lm ∈ Real.hyperbolicCrossShift r₁ r₂ n γ,
          ((lm.1 : ℝ) + 1 / 2) * ((lm.2 : ℝ) + 1 / 2) *
            (∑' ij : ℕ × ℕ,
              if (ij.1 ∈ Finset.Icc (lm.1 + r₁) ⌊n / ((lm.2 + r₂ : ℕ) : ℝ) ^ γ⌋₊ ∧
                  (n / (ij.1 : ℝ)) ^ (1 / γ) < (ij.2 : ℝ)) ∧ 1 ≤ ij.1 ∧ 1 ≤ ij.2 then
                coeffPowWeight r₁ r₂ (fun p ↦ fourierLegendreCoeff f p.1 p.2) ij else 0) ^ 2
        ≤ C_b * (mixedSmoothNorm s μ f) ^ 2 * n ^ (-2 * β₂ / γ) *
            ∑ lm ∈ Real.hyperbolicCrossShift r₁ r₂ n γ,
              ((lm.1 : ℝ) + 1 / 2) * ((lm.1 + r₁ : ℕ) : ℝ) ^ (2 * (β₂ / γ - β₁)) *
                (((lm.2 : ℝ) + 1 / 2) * ((lm.2 + r₂ : ℕ) : ℝ) ^ ((1 : ℝ) - 1)) := by
          rw [Finset.mul_sum]; refine Finset.sum_le_sum fun lm hlm ↦ ?_
          have h2 := hbd_b n hn lm.1 lm.2 hlm f hf
          simp only [sub_self, Real.rpow_zero, mul_one]
          exact (mul_le_mul_of_nonneg_left h2 (by positivity)).trans_eq (by ring)
      _ ≤ C_b * (mixedSmoothNorm s μ f) ^ 2 * n ^ (-2 * β₂ / γ) *
            (C_sh * n ^ (2 + 2 * (β₂ / γ - β₁)) *
              (Real.log n) ^ (if 1 - 2 * β₁ + (2 * β₂ - 2) / γ = -1 then (1 : ℝ) else 0)) :=
          mul_le_mul_of_nonneg_left (hbd_sh n hn) (by positivity)
      _ = C_b * C_sh * (mixedSmoothNorm s μ f) ^ 2 *
            (n ^ (-2 * β₂ / γ) * n ^ (2 + 2 * (β₂ / γ - β₁))) *
            (Real.log n) ^ (if 1 - 2 * β₁ + (2 * β₂ - 2) / γ = -1 then (1 : ℝ) else 0) := by ring
      _ = C_b * C_sh * (mixedSmoothNorm s μ f) ^ 2 * n ^ (-2 * (β₁ - 1)) *
            (Real.log n) ^ (if 1 - 2 * β₁ + (2 * β₂ - 2) / γ = -1 then (1 : ℝ) else 0) := by
          rw [← Real.rpow_add hn_pos,
            show -2 * β₂ / γ + (2 + 2 * (β₂ / γ - β₁)) = -2 * (β₁ - 1) by ring]

private lemma boundErrHC_master {r₁ r₂ : ℕ} {s μ γ e : ℝ} (hs : 1 ≤ s) (hr₂ : 1 ≤ r₂)
    (hr : r₂ ≤ r₁) (hμ : 2 * (r₁ : ℝ) - 1 / s + 1 / 2 < μ) (hγ : 1 ≤ γ)
    (hθ : -1 ≤ 1 - 2 * (μ - 2 * (r₁ : ℝ) + 1 / s + 1 / 2) +
      (2 * (μ - 2 * (r₂ : ℝ) + 1 / s + 1 / 2) - 2) / γ)
    (he_out : (if 1 - 2 * (μ - 2 * (r₁ : ℝ) + 1 / s + 1 / 2) +
        (2 * (μ - 2 * (r₂ : ℝ) + 1 / s + 1 / 2) - 2) / γ = -1 then (1 : ℝ) else 0) ≤ 2 * e)
    (he_A : (if 2 * (γ * (μ - 2 * (r₁ : ℝ) + 1 / s + 1 / 2) -
          (μ - 2 * (r₂ : ℝ) + 1 / s + 1 / 2)) + 1 = -1 ∨
        1 - 2 * (μ - 2 * (r₁ : ℝ) + 1 / s + 1 / 2) +
          (2 * (μ - 2 * (r₂ : ℝ) + 1 / s + 1 / 2) - 2) / γ = -1 then (1 : ℝ) else 0) ≤ 2 * e)
    (he_B : (if γ < γL2₂ r₁ r₂ s μ then
        (if 2 * (γ * (μ - 2 * (r₁ : ℝ) + 1 / s + 1 / 2) -
            (μ - 2 * (r₂ : ℝ) + 1 / s + 1 / 2)) + 1 = -1 then (1 : ℝ) else 0)
      else if γ = γL2₂ r₁ r₂ s μ then (if γ = 1 then 3 - 2 / s else 2 - 2 / s)
      else (if 1 - 2 * (μ - 2 * (r₁ : ℝ) + 1 / s + 1 / 2) +
          (2 * (μ - 2 * (r₂ : ℝ) + 1 / s + 1 / 2) - 2) / γ = -1 then 1 else 0)) ≤ 2 * e) :
    ∃ c > 0, ∀ (n : ℝ), 2 ≤ n → ∀ f : L2Square, MemMixedSmoothSpace s μ f →
      ‖mixedDerivL2 r₁ r₂ f -
          hcTruncL2 r₁ r₂ n γ (fun ij ↦ fourierLegendreCoeff f ij.1 ij.2)‖ ≤
        c * mixedSmoothNorm s μ f * n ^ (-μ + 2 * (r₁ : ℝ) - 1 / s + 1 / 2) *
          (Real.log n) ^ e := by
  have hr₁ : 1 ≤ r₁ := hr₂.trans hr
  set β₁ := μ - 2 * (r₁ : ℝ) + 1 / s + 1 / 2
  set β₂ := μ - 2 * (r₂ : ℝ) + 1 / s + 1 / 2
  set b := 2 * (γ * β₁ - β₂) + 1
  set e_out : ℝ := if 1 - 2 * β₁ + (2 * β₂ - 2) / γ = -1 then 1 else 0
  set e_A : ℝ := if b = -1 ∨ 1 - 2 * β₁ + (2 * β₂ - 2) / γ = -1 then 1 else 0
  set e_B : ℝ :=
    if γ < γL2₂ r₁ r₂ s μ then (if b = -1 then 1 else 0)
    else if γ = γL2₂ r₁ r₂ s μ then (if γ = 1 then 3 - 2 / s else 2 - 2 / s)
    else (if 1 - 2 * β₁ + (2 * β₂ - 2) / γ = -1 then 1 else 0)
  obtain ⟨C_out, hC_out, hbd_out⟩ := outer_rem_sq_le hs hr₁ hr₂ hr hμ hγ hθ
  obtain ⟨C_A, hC_A, hbd_A⟩ := shift_2A_sq_bound hs hr₁ hr₂ hr hμ hγ hθ
  obtain ⟨C_B, hC_B, hbd_B⟩ := shift_2B_sq_bound hs hr₁ hr₂ hr hμ hγ hθ
  set K_out := C_out * (2 : ℝ) ^ (2 * e - e_out)
  set K_A := C_A * (2 : ℝ) ^ (2 * e - e_A)
  set K_B := C_B * (2 : ℝ) ^ (2 * e - e_B)
  set C_tot := (4 : ℝ) ^ (r₁ + r₂ + 1) * (K_out + 2 * (K_A + K_B))
  have hC_tot : 0 < C_tot := by positivity
  refine ⟨Real.sqrt C_tot, Real.sqrt_pos.mpr hC_tot, fun n hn f hf ↦ ?_⟩
  have hn_pos : 0 < n := by linarith
  have he_out' : e_out ≤ 2 * e := he_out
  have he_A' : e_A ≤ 2 * e := he_A
  have he_B' : e_B ≤ 2 * e := he_B
  have h_out_n :
      (∑' lm : ℕ × ℕ,
        if lm ∉ Real.hyperbolicCrossShift r₁ r₂ n γ then
          ((lm.1 : ℝ) + 1 / 2) * ((lm.2 : ℝ) + 1 / 2) *
            (∑' ij : ℕ × ℕ,
              if (((lm.1 + r₁ : ℕ) : ℝ) ≤ (ij.1 : ℝ) ∧
                  ((lm.2 + r₂ : ℕ) : ℝ) ≤ (ij.2 : ℝ)) ∧ 1 ≤ ij.1 ∧ 1 ≤ ij.2 then
                coeffPowWeight r₁ r₂ (fun p ↦ fourierLegendreCoeff f p.1 p.2) ij else 0) ^ 2
        else 0) ≤
      K_out * (mixedSmoothNorm s μ f) ^ 2 * n ^ (-2 * (β₁ - 1)) * (Real.log n) ^ (2 * e) := by
    have h1 := hbd_out n hn f hf
    have hlog_eq : (if 1 - 2 * β₁ + (2 * β₂ - 2) / γ = -1 then Real.log n else 1) =
        (Real.log n) ^ e_out := by
      dsimp [e_out]; split_ifs <;> simp [Real.rpow_one, Real.rpow_zero]
    rw [hlog_eq] at h1
    calc _ ≤ C_out * (mixedSmoothNorm s μ f) ^ 2 * n ^ (-2 * (β₁ - 1)) * (Real.log n) ^ e_out := h1
      _ ≤ C_out * (mixedSmoothNorm s μ f) ^ 2 * n ^ (-2 * (β₁ - 1)) *
            ((2 : ℝ) ^ (2 * e - e_out) * (Real.log n) ^ (2 * e)) :=
          mul_le_mul_of_nonneg_left (log_rpow_le_log_rpow_of_le hn he_out') (by positivity)
      _ = K_out * (mixedSmoothNorm s μ f) ^ 2 * n ^ (-2 * (β₁ - 1)) * (Real.log n) ^ (2 * e) := by
          dsimp [K_out]; ring
  have h_A_n :
      (∑ lm ∈ Real.hyperbolicCrossShift r₁ r₂ n γ,
        ((lm.1 : ℝ) + 1 / 2) * ((lm.2 : ℝ) + 1 / 2) *
          (∑' ij : ℕ × ℕ,
            if (n / ((lm.2 + r₂ : ℕ) : ℝ) ^ γ ≤ (ij.1 : ℝ) ∧
                ((lm.2 + r₂ : ℕ) : ℝ) ≤ (ij.2 : ℝ)) ∧ 1 ≤ ij.1 ∧ 1 ≤ ij.2 then
              coeffPowWeight r₁ r₂ (fun p ↦ fourierLegendreCoeff f p.1 p.2) ij else 0) ^ 2) ≤
      K_A * (mixedSmoothNorm s μ f) ^ 2 * n ^ (-2 * (β₁ - 1)) * (Real.log n) ^ (2 * e) := by
    have h1 := hbd_A n hn f hf
    have hlog_eq : (if b = -1 ∨ 1 - 2 * β₁ + (2 * β₂ - 2) / γ = -1 then Real.log n else 1) =
        (Real.log n) ^ e_A := by
      dsimp [e_A]; split_ifs <;> simp [Real.rpow_one, Real.rpow_zero]
    rw [hlog_eq] at h1
    calc _ ≤ C_A * (mixedSmoothNorm s μ f) ^ 2 * n ^ (-2 * (β₁ - 1)) * (Real.log n) ^ e_A := h1
      _ ≤ C_A * (mixedSmoothNorm s μ f) ^ 2 * n ^ (-2 * (β₁ - 1)) *
            ((2 : ℝ) ^ (2 * e - e_A) * (Real.log n) ^ (2 * e)) :=
          mul_le_mul_of_nonneg_left (log_rpow_le_log_rpow_of_le hn he_A') (by positivity)
      _ = K_A * (mixedSmoothNorm s μ f) ^ 2 * n ^ (-2 * (β₁ - 1)) * (Real.log n) ^ (2 * e) := by
          dsimp [K_A]; ring
  have h_B_n :
      (∑ lm ∈ Real.hyperbolicCrossShift r₁ r₂ n γ,
        ((lm.1 : ℝ) + 1 / 2) * ((lm.2 : ℝ) + 1 / 2) *
          (∑' ij : ℕ × ℕ,
            if (ij.1 ∈ Finset.Icc (lm.1 + r₁) ⌊n / ((lm.2 + r₂ : ℕ) : ℝ) ^ γ⌋₊ ∧
                (n / (ij.1 : ℝ)) ^ (1 / γ) < (ij.2 : ℝ)) ∧ 1 ≤ ij.1 ∧ 1 ≤ ij.2 then
              coeffPowWeight r₁ r₂ (fun p ↦ fourierLegendreCoeff f p.1 p.2) ij else 0) ^ 2) ≤
      K_B * (mixedSmoothNorm s μ f) ^ 2 * n ^ (-2 * (β₁ - 1)) * (Real.log n) ^ (2 * e) := by
    calc _ ≤ C_B * (mixedSmoothNorm s μ f) ^ 2 * n ^ (-2 * (β₁ - 1)) * (Real.log n) ^ e_B :=
          hbd_B n hn f hf
      _ ≤ C_B * (mixedSmoothNorm s μ f) ^ 2 * n ^ (-2 * (β₁ - 1)) *
            ((2 : ℝ) ^ (2 * e - e_B) * (Real.log n) ^ (2 * e)) :=
          mul_le_mul_of_nonneg_left (log_rpow_le_log_rpow_of_le hn he_B') (by positivity)
      _ = K_B * (mixedSmoothNorm s μ f) ^ 2 * n ^ (-2 * (β₁ - 1)) * (Real.log n) ^ (2 * e) := by
          dsimp [K_B]; ring
  have h_AB_n :
      (∑ lm ∈ Real.hyperbolicCrossShift r₁ r₂ n γ,
        ((lm.1 : ℝ) + 1 / 2) * ((lm.2 : ℝ) + 1 / 2) *
          ((∑' ij : ℕ × ℕ,
            if (n / ((lm.2 + r₂ : ℕ) : ℝ) ^ γ ≤ (ij.1 : ℝ) ∧
                ((lm.2 + r₂ : ℕ) : ℝ) ≤ (ij.2 : ℝ)) ∧ 1 ≤ ij.1 ∧ 1 ≤ ij.2 then
              coeffPowWeight r₁ r₂ (fun p ↦ fourierLegendreCoeff f p.1 p.2) ij else 0) ^ 2 +
          (∑' ij : ℕ × ℕ,
            if (ij.1 ∈ Finset.Icc (lm.1 + r₁) ⌊n / ((lm.2 + r₂ : ℕ) : ℝ) ^ γ⌋₊ ∧
                (n / (ij.1 : ℝ)) ^ (1 / γ) < (ij.2 : ℝ)) ∧ 1 ≤ ij.1 ∧ 1 ≤ ij.2 then
              coeffPowWeight r₁ r₂ (fun p ↦ fourierLegendreCoeff f p.1 p.2) ij else 0) ^ 2)) ≤
      K_A * (mixedSmoothNorm s μ f) ^ 2 * n ^ (-2 * (β₁ - 1)) * (Real.log n) ^ (2 * e) +
        K_B * (mixedSmoothNorm s μ f) ^ 2 * n ^ (-2 * (β₁ - 1)) * (Real.log n) ^ (2 * e) := by
    have hdist : ∀ lm : ℕ × ℕ,
        ((lm.1 : ℝ) + 1 / 2) * ((lm.2 : ℝ) + 1 / 2) *
          ((∑' ij : ℕ × ℕ,
            if (n / ((lm.2 + r₂ : ℕ) : ℝ) ^ γ ≤ (ij.1 : ℝ) ∧
                ((lm.2 + r₂ : ℕ) : ℝ) ≤ (ij.2 : ℝ)) ∧ 1 ≤ ij.1 ∧ 1 ≤ ij.2 then
              coeffPowWeight r₁ r₂ (fun p ↦ fourierLegendreCoeff f p.1 p.2) ij else 0) ^ 2 +
          (∑' ij : ℕ × ℕ,
            if (ij.1 ∈ Finset.Icc (lm.1 + r₁) ⌊n / ((lm.2 + r₂ : ℕ) : ℝ) ^ γ⌋₊ ∧
                (n / (ij.1 : ℝ)) ^ (1 / γ) < (ij.2 : ℝ)) ∧ 1 ≤ ij.1 ∧ 1 ≤ ij.2 then
              coeffPowWeight r₁ r₂ (fun p ↦ fourierLegendreCoeff f p.1 p.2) ij else 0) ^ 2) =
        ((lm.1 : ℝ) + 1 / 2) * ((lm.2 : ℝ) + 1 / 2) *
          (∑' ij : ℕ × ℕ,
            if (n / ((lm.2 + r₂ : ℕ) : ℝ) ^ γ ≤ (ij.1 : ℝ) ∧
                ((lm.2 + r₂ : ℕ) : ℝ) ≤ (ij.2 : ℝ)) ∧ 1 ≤ ij.1 ∧ 1 ≤ ij.2 then
              coeffPowWeight r₁ r₂ (fun p ↦ fourierLegendreCoeff f p.1 p.2) ij else 0) ^ 2 +
        ((lm.1 : ℝ) + 1 / 2) * ((lm.2 : ℝ) + 1 / 2) *
          (∑' ij : ℕ × ℕ,
            if (ij.1 ∈ Finset.Icc (lm.1 + r₁) ⌊n / ((lm.2 + r₂ : ℕ) : ℝ) ^ γ⌋₊ ∧
                (n / (ij.1 : ℝ)) ^ (1 / γ) < (ij.2 : ℝ)) ∧ 1 ≤ ij.1 ∧ 1 ≤ ij.2 then
              coeffPowWeight r₁ r₂ (fun p ↦ fourierLegendreCoeff f p.1 p.2) ij else 0) ^ 2 :=
      fun _ ↦ mul_add _ _ _
    simp_rw [hdist]
    rw [Finset.sum_add_distrib]
    exact add_le_add h_A_n h_B_n
  have hsq :
      ‖mixedDerivL2 r₁ r₂ f -
          hcTruncL2 r₁ r₂ n γ (fun ij ↦ fourierLegendreCoeff f ij.1 ij.2)‖ ^ 2 ≤
        (C_tot * (mixedSmoothNorm s μ f) ^ 2) *
          n ^ (2 * (-μ + 2 * (r₁ : ℝ) - 1 / s + 1 / 2)) * (Real.log n) ^ (2 * e) := by
    have hdec := norm_mixedDerivL2_sub_hcTruncL2_sq_decomp (n := n) hs hr₂ hr hμ hγ hf
    calc ‖mixedDerivL2 r₁ r₂ f -
            hcTruncL2 r₁ r₂ n γ (fun ij ↦ fourierLegendreCoeff f ij.1 ij.2)‖ ^ 2
        ≤ (4 : ℝ) ^ (r₁ + r₂ + 1) *
            (K_out * (mixedSmoothNorm s μ f) ^ 2 * n ^ (-2 * (β₁ - 1)) * (Real.log n) ^ (2 * e) +
              2 * (K_A * (mixedSmoothNorm s μ f) ^ 2 * n ^ (-2 * (β₁ - 1)) *
                  (Real.log n) ^ (2 * e) +
                K_B * (mixedSmoothNorm s μ f) ^ 2 * n ^ (-2 * (β₁ - 1)) *
                  (Real.log n) ^ (2 * e))) :=
          hdec.trans (mul_le_mul_of_nonneg_left
            (add_le_add h_out_n (mul_le_mul_of_nonneg_left h_AB_n zero_le_two)) (by positivity))
      _ = (C_tot * (mixedSmoothNorm s μ f) ^ 2) *
            n ^ (2 * (-μ + 2 * (r₁ : ℝ) - 1 / s + 1 / 2)) * (Real.log n) ^ (2 * e) := by
          rw [show -2 * (β₁ - 1) = 2 * (-μ + 2 * (r₁ : ℝ) - 1 / s + 1 / 2) by dsimp [β₁]; ring]
          dsimp [C_tot]; ring
  have hlin := sq_le_const_mul_log_rpow (by positivity) hn hsq
  rw [Real.sqrt_mul hC_tot.le, Real.sqrt_sq (mixedSmoothNorm_nonneg s μ f)] at hlin
  exact hlin.trans_eq (by ring)

/-! ### 4. Public Theorems of Lemma 2.1 -/

/-- **Lemma 2.1, Case I**: Hyperbolic-cross approximation error
bound in $L_2(Q)$ when $r_1 = r_2 \ge 1$ and $\gamma = 1$. -/
theorem lemma_boundErrHC_eq {r₁ : ℕ} {s μ : ℝ} (hs : 1 ≤ s) (hr₁ : 1 ≤ r₁)
    (hμ : 2 * (r₁ : ℝ) - 1 / s + 1 / 2 < μ) :
    ∃ c > 0, ∀ (n : ℝ), 2 ≤ n → ∀ f : L2Square, MemMixedSmoothSpace s μ f →
      ‖mixedDerivL2 r₁ r₁ f - hcTruncL2 r₁ r₁ n 1 (fun ij ↦ fourierLegendreCoeff f ij.1 ij.2)‖ ≤
        c * mixedSmoothNorm s μ f * n ^ (-μ + 2 * (r₁ : ℝ) - 1 / s + 1 / 2) *
          (Real.log n) ^ (3 / 2 - 1 / s) := by
  have hs_pos : 0 < s := by linarith
  have h1s : 1 / s ≤ 1 := div_le_one_of_le₀ hs hs_pos.le
  set β := μ - 2 * (r₁ : ℝ) + 1 / s + 1 / 2
  have hβ_gt1 : 1 < β := by dsimp [β]; linarith
  have hθ_eq : 1 - 2 * β + (2 * β - 2) / (1 : ℝ) = -1 := by ring
  have hγ2_eq : (1 : ℝ) = γL2₂ r₁ r₁ s μ := by
    rw [γL2₂_def, div_self (by dsimp [β] at hβ_gt1; linarith)]
  refine boundErrHC_master (r₁ := r₁) (r₂ := r₁) (γ := 1) (e := 3 / 2 - 1 / s)
    hs hr₁ le_rfl hμ le_rfl (by change -1 ≤ 1 - 2 * β + (2 * β - 2) / 1; linarith [hθ_eq])
    ?_ ?_ ?_
  · change (if 1 - 2 * β + (2 * β - 2) / (1 : ℝ) = -1 then (1 : ℝ) else 0) ≤ 2 * (3 / 2 - 1 / s)
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hθ_eq h]; linarith
  · change (if 2 * ((1 : ℝ) * β - β) + 1 = -1 ∨ 1 - 2 * β + (2 * β - 2) / (1 : ℝ) = -1 then
      (1 : ℝ) else 0) ≤ 2 * (3 / 2 - 1 / s)
    rw [ite_eq_left_iff.mpr fun h ↦ absurd (Or.inr hθ_eq) h]; linarith
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd hγ2_eq (by linarith)),
      ite_eq_left_iff.mpr (fun h ↦ absurd hγ2_eq h),
      ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
    ring_nf; exact le_rfl

private lemma neg_one_lt_theta_of_lt_γL2₃ {r₁ r₂ : ℕ} {s μ γ : ℝ}
    (hμ : 2 * (r₁ : ℝ) - 1 / s + 1 / 2 < μ) (hγ_pos : 0 < γ) (hγ_lt3 : γ < γL2₃ r₁ r₂ s μ) :
    -1 < 1 - 2 * (μ - 2 * (r₁ : ℝ) + 1 / s + 1 / 2) +
      (2 * (μ - 2 * (r₂ : ℝ) + 1 / s + 1 / 2) - 2) / γ := by
  set β₁ := μ - 2 * (r₁ : ℝ) + 1 / s + 1 / 2
  set β₂ := μ - 2 * (r₂ : ℝ) + 1 / s + 1 / 2
  have hβ₁_gt1 : 1 < β₁ := by dsimp [β₁]; linarith
  rw [γL2₃_def] at hγ_lt3
  have hmul : γ * (β₁ - 1) < β₂ - 1 := by
    have h1 := (lt_div_iff₀ (by dsimp [β₁] at hβ₁_gt1; linarith)).mp hγ_lt3
    dsimp [β₁, β₂]; linarith
  have hdiv : 2 * (β₁ - 1) < (2 * β₂ - 2) / γ :=
    (lt_div_iff₀ hγ_pos).mpr (by linarith)
  linarith

/-- **Lemma 2.1, Case II(a)**: Non-critical hyperbolic-cross
approximation error bound in $L_2(Q)$ when $r_1 > r_2 \ge 1$ and
$\gamma \in [1, \gamma_{L_2, 1}) \cup (\gamma_{L_2, 1}, \gamma_{L_2, 2}) \cup
(\gamma_{L_2, 2}, \gamma_{L_2, 3})$. -/
theorem lemma_boundErrHC_gt_reg {r₁ r₂ : ℕ} {s μ γ : ℝ} (hs : 1 ≤ s) (hr₂ : 1 ≤ r₂)
    (hr : r₂ < r₁) (hμ : 2 * (r₁ : ℝ) - 1 / s + 1 / 2 < μ)
    (hγ : (1 ≤ γ ∧ γ < γL2₁ r₁ r₂ s μ) ∨
      (γL2₁ r₁ r₂ s μ < γ ∧ γ < γL2₂ r₁ r₂ s μ) ∨
      (γL2₂ r₁ r₂ s μ < γ ∧ γ < γL2₃ r₁ r₂ s μ)) :
    ∃ c > 0, ∀ (n : ℝ), 2 ≤ n → ∀ f : L2Square, MemMixedSmoothSpace s μ f →
      ‖mixedDerivL2 r₁ r₂ f - hcTruncL2 r₁ r₂ n γ (fun ij ↦ fourierLegendreCoeff f ij.1 ij.2)‖ ≤
        c * mixedSmoothNorm s μ f * n ^ (-μ + 2 * (r₁ : ℝ) - 1 / s + 1 / 2) := by
  obtain ⟨hc1_gt, h12_lt, h23_lt⟩ := gammaCritL2_ordered hr hμ
  set β₁ := μ - 2 * (r₁ : ℝ) + 1 / s + 1 / 2
  set β₂ := μ - 2 * (r₂ : ℝ) + 1 / s + 1 / 2
  have hβ₁_gt1 : 1 < β₁ := by dsimp [β₁]; linarith
  have hβ₂_gt1 : 1 < β₂ := by
    have hr_cast : (r₂ : ℝ) ≤ r₁ := by exact_mod_cast hr.le
    dsimp [β₁, β₂] at hβ₁_gt1 ⊢; linarith
  have hγ_ge1 : 1 ≤ γ := by
    rcases hγ with h | h | h
    · exact h.1
    · exact (hc1_gt.trans h.1).le
    · exact ((hc1_gt.trans h12_lt).trans h.1).le
  have hγ_pos : 0 < γ := by linarith
  have hγ_lt3 : γ < γL2₃ r₁ r₂ s μ := by
    rcases hγ with h | h | h
    · exact h.2.trans (h12_lt.trans h23_lt)
    · exact h.2.trans h23_lt
    · exact h.2
  have hγ_ne1 : γ ≠ γL2₁ r₁ r₂ s μ := by
    rcases hγ with h | h | h
    · exact h.2.ne
    · exact h.1.ne'
    · exact (h12_lt.trans h.1).ne'
  have hγ_ne2 : γ ≠ γL2₂ r₁ r₂ s μ := by
    rcases hγ with h | h | h
    · exact (h.2.trans h12_lt).ne
    · exact h.2.ne
    · exact h.1.ne'
  have hθ_gt : -1 < 1 - 2 * β₁ + (2 * β₂ - 2) / γ :=
    neg_one_lt_theta_of_lt_γL2₃ hμ hγ_pos hγ_lt3
  have hb_ne : 2 * (γ * β₁ - β₂) + 1 ≠ -1 := by
    intro hb_eq
    apply hγ_ne1
    rw [γL2₁_def]
    have hmul : γ * β₁ = β₂ - 1 := by linarith
    exact (eq_div_iff (by dsimp [β₁] at hβ₁_gt1; linarith)).mpr
      (by dsimp [β₁, β₂] at hmul ⊢; linarith)
  obtain ⟨c, hc, hbd⟩ := boundErrHC_master (r₁ := r₁) (r₂ := r₂) (γ := γ) (e := 0)
    hs hr₂ hr.le hμ hγ_ge1 hθ_gt.le
    (by change (if 1 - 2 * β₁ + (2 * β₂ - 2) / γ = -1 then (1 : ℝ) else 0) ≤ 2 * 0
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hθ_gt.ne']; norm_num)
    (by change (if 2 * (γ * β₁ - β₂) + 1 = -1 ∨ 1 - 2 * β₁ + (2 * β₂ - 2) / γ = -1 then
          (1 : ℝ) else 0) ≤ 2 * 0
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_or.mpr ⟨hb_ne, hθ_gt.ne'⟩)]; norm_num)
    (by change (if γ < γL2₂ r₁ r₂ s μ then
          (if 2 * (γ * β₁ - β₂) + 1 = -1 then (1 : ℝ) else 0)
        else if γ = γL2₂ r₁ r₂ s μ then (if γ = 1 then 3 - 2 / s else 2 - 2 / s)
        else (if 1 - 2 * β₁ + (2 * β₂ - 2) / γ = -1 then 1 else 0)) ≤ 2 * 0
        by_cases hlt2 : γ < γL2₂ r₁ r₂ s μ
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt2 h,
            ite_eq_right_iff.mpr fun h ↦ absurd h hb_ne]; norm_num
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hlt2,
            ite_eq_right_iff.mpr fun h ↦ absurd h hγ_ne2,
            ite_eq_right_iff.mpr fun h ↦ absurd h hθ_gt.ne']; norm_num)
  exact ⟨c, hc, fun n hn f hf ↦ by simpa [Real.rpow_zero] using hbd n hn f hf⟩

/-- **Lemma 2.1, Case II(b), first critical exponent**:
Hyperbolic-cross approximation error bound in $L_2(Q)$ when $r_1 > r_2 \ge 1$ and
$\gamma = \gamma_{L_2, 1}$. -/
theorem lemma_boundErrHC_gt_crit1 {r₁ r₂ : ℕ} {s μ : ℝ} (hs : 1 ≤ s) (hr₂ : 1 ≤ r₂)
    (hr : r₂ < r₁) (hμ : 2 * (r₁ : ℝ) - 1 / s + 1 / 2 < μ) :
    ∃ c > 0, ∀ (n : ℝ), 2 ≤ n → ∀ f : L2Square, MemMixedSmoothSpace s μ f →
      ‖mixedDerivL2 r₁ r₂ f -
          hcTruncL2 r₁ r₂ n (γL2₁ r₁ r₂ s μ) (fun ij ↦ fourierLegendreCoeff f ij.1 ij.2)‖ ≤
        c * mixedSmoothNorm s μ f * n ^ (-μ + 2 * (r₁ : ℝ) - 1 / s + 1 / 2) *
          (Real.log n) ^ (1 / 2 : ℝ) := by
  obtain ⟨hc1_gt, h12_lt, h23_lt⟩ := gammaCritL2_ordered hr hμ
  set β₁ := μ - 2 * (r₁ : ℝ) + 1 / s + 1 / 2
  set β₂ := μ - 2 * (r₂ : ℝ) + 1 / s + 1 / 2
  set γ := γL2₁ r₁ r₂ s μ
  have hβ₁_gt1 : 1 < β₁ := by dsimp [β₁]; linarith
  have hγ_pos : 0 < γ := by linarith
  have hb_eq : 2 * (γ * β₁ - β₂) + 1 = -1 := by
    have hmul : γ * β₁ = β₂ - 1 := by
      dsimp [γ, β₁, β₂]; rw [γL2₁_def]
      rw [div_mul_cancel₀ _ (by dsimp [β₁] at hβ₁_gt1; linarith :
        μ - 2 * (r₁ : ℝ) + 1 / s + 1 / 2 ≠ 0)]
      ring
    linarith
  have hθ_gt : -1 < 1 - 2 * β₁ + (2 * β₂ - 2) / γ :=
    neg_one_lt_theta_of_lt_γL2₃ hμ hγ_pos (h12_lt.trans h23_lt)
  refine boundErrHC_master (r₁ := r₁) (r₂ := r₂) (γ := γ) (e := 1 / 2)
    hs hr₂ hr.le hμ hc1_gt.le hθ_gt.le
    (by change (if 1 - 2 * β₁ + (2 * β₂ - 2) / γ = -1 then (1 : ℝ) else 0) ≤ 2 * (1 / 2)
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hθ_gt.ne']; norm_num)
    (by change (if 2 * (γ * β₁ - β₂) + 1 = -1 ∨ 1 - 2 * β₁ + (2 * β₂ - 2) / γ = -1 then
          (1 : ℝ) else 0) ≤ 2 * (1 / 2)
        rw [ite_eq_left_iff.mpr fun h ↦ absurd (Or.inl hb_eq) h]; norm_num)
    (by change (if γ < γL2₂ r₁ r₂ s μ then
          (if 2 * (γ * β₁ - β₂) + 1 = -1 then (1 : ℝ) else 0)
        else if γ = γL2₂ r₁ r₂ s μ then (if γ = 1 then 3 - 2 / s else 2 - 2 / s)
        else (if 1 - 2 * β₁ + (2 * β₂ - 2) / γ = -1 then 1 else 0)) ≤ 2 * (1 / 2)
        rw [ite_eq_left_iff.mpr fun h ↦ absurd h12_lt h,
          ite_eq_left_iff.mpr fun h ↦ absurd hb_eq h]; norm_num)

/-- **Lemma 2.1, Case II(b), second critical exponent**:
Hyperbolic-cross approximation error bound in $L_2(Q)$ when $r_1 > r_2 \ge 1$ and
$\gamma = \gamma_{L_2, 3}$. -/
theorem lemma_boundErrHC_gt_crit3 {r₁ r₂ : ℕ} {s μ : ℝ} (hs : 1 ≤ s) (hr₂ : 1 ≤ r₂)
    (hr : r₂ < r₁) (hμ : 2 * (r₁ : ℝ) - 1 / s + 1 / 2 < μ) :
    ∃ c > 0, ∀ (n : ℝ), 2 ≤ n → ∀ f : L2Square, MemMixedSmoothSpace s μ f →
      ‖mixedDerivL2 r₁ r₂ f -
          hcTruncL2 r₁ r₂ n (γL2₃ r₁ r₂ s μ) (fun ij ↦ fourierLegendreCoeff f ij.1 ij.2)‖ ≤
        c * mixedSmoothNorm s μ f * n ^ (-μ + 2 * (r₁ : ℝ) - 1 / s + 1 / 2) *
          (Real.log n) ^ (1 / 2 : ℝ) := by
  obtain ⟨hc1_gt, h12_lt, h23_lt⟩ := gammaCritL2_ordered hr hμ
  set β₁ := μ - 2 * (r₁ : ℝ) + 1 / s + 1 / 2
  set β₂ := μ - 2 * (r₂ : ℝ) + 1 / s + 1 / 2
  set γ := γL2₃ r₁ r₂ s μ
  have hβ₁_gt1 : 1 < β₁ := by dsimp [β₁]; linarith
  have hβ₂_gt1 : 1 < β₂ := by
    have hr_cast : (r₂ : ℝ) ≤ r₁ := by exact_mod_cast hr.le
    dsimp [β₁, β₂] at hβ₁_gt1 ⊢; linarith
  have hγ_ge1 : 1 ≤ γ := ((hc1_gt.trans h12_lt).trans h23_lt).le
  have hθ_eq : 1 - 2 * β₁ + (2 * β₂ - 2) / γ = -1 := by
    have hγ_eq : γ = (β₂ - 1) / (β₁ - 1) := by
      dsimp [γ, β₁, β₂]; rw [γL2₃_def]; congr 1 <;> ring
    have hdiv : (2 * β₂ - 2) / γ = 2 * (β₁ - 1) := by
      rw [hγ_eq]
      field_simp [show (0 : ℝ) < β₂ - 1 by linarith, show (0 : ℝ) < β₁ - 1 by linarith]
    linarith
  refine boundErrHC_master (r₁ := r₁) (r₂ := r₂) (γ := γ) (e := 1 / 2)
    hs hr₂ hr.le hμ hγ_ge1 (by change -1 ≤ 1 - 2 * β₁ + (2 * β₂ - 2) / γ; linarith [hθ_eq])
    (by change (if 1 - 2 * β₁ + (2 * β₂ - 2) / γ = -1 then (1 : ℝ) else 0) ≤ 2 * (1 / 2)
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hθ_eq h]; norm_num)
    (by change (if 2 * (γ * β₁ - β₂) + 1 = -1 ∨ 1 - 2 * β₁ + (2 * β₂ - 2) / γ = -1 then
          (1 : ℝ) else 0) ≤ 2 * (1 / 2)
        rw [ite_eq_left_iff.mpr fun h ↦ absurd (Or.inr hθ_eq) h]; norm_num)
    (by change (if γ < γL2₂ r₁ r₂ s μ then
          (if 2 * (γ * β₁ - β₂) + 1 = -1 then (1 : ℝ) else 0)
        else if γ = γL2₂ r₁ r₂ s μ then (if γ = 1 then 3 - 2 / s else 2 - 2 / s)
        else (if 1 - 2 * β₁ + (2 * β₂ - 2) / γ = -1 then 1 else 0)) ≤ 2 * (1 / 2)
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.mpr h23_lt.le)),
          ite_eq_right_iff.mpr (fun h ↦ absurd h h23_lt.ne'),
          ite_eq_left_iff.mpr fun h ↦ absurd hθ_eq h]; norm_num)

/-- **Lemma 2.1, Case II(c)**: Hyperbolic-cross approximation
error bound in $L_2(Q)$ when $r_1 > r_2 \ge 1$ and $\gamma = \gamma_{L_2, 2}$. -/
theorem lemma_boundErrHC_gt_crit2 {r₁ r₂ : ℕ} {s μ : ℝ} (hs : 1 ≤ s) (hr₂ : 1 ≤ r₂)
    (hr : r₂ < r₁) (hμ : 2 * (r₁ : ℝ) - 1 / s + 1 / 2 < μ) :
    ∃ c > 0, ∀ (n : ℝ), 2 ≤ n → ∀ f : L2Square, MemMixedSmoothSpace s μ f →
      ‖mixedDerivL2 r₁ r₂ f -
          hcTruncL2 r₁ r₂ n (γL2₂ r₁ r₂ s μ) (fun ij ↦ fourierLegendreCoeff f ij.1 ij.2)‖ ≤
        c * mixedSmoothNorm s μ f * n ^ (-μ + 2 * (r₁ : ℝ) - 1 / s + 1 / 2) *
          (Real.log n) ^ (1 - 1 / s) := by
  obtain ⟨hc1_gt, h12_lt, h23_lt⟩ := gammaCritL2_ordered hr hμ
  have hs_pos : 0 < s := by linarith
  have h1s : 1 / s ≤ 1 := div_le_one_of_le₀ hs hs_pos.le
  set β₁ := μ - 2 * (r₁ : ℝ) + 1 / s + 1 / 2
  set β₂ := μ - 2 * (r₂ : ℝ) + 1 / s + 1 / 2
  set γ := γL2₂ r₁ r₂ s μ
  have hβ₁_gt1 : 1 < β₁ := by dsimp [β₁]; linarith
  have hγ_gt1 : 1 < γ := hc1_gt.trans h12_lt
  have hγ_pos : 0 < γ := by linarith
  have hθ_gt : -1 < 1 - 2 * β₁ + (2 * β₂ - 2) / γ :=
    neg_one_lt_theta_of_lt_γL2₃ hμ hγ_pos h23_lt
  have hb_ne : 2 * (γ * β₁ - β₂) + 1 ≠ -1 := by
    have hmul : γ * β₁ = β₂ := by
      dsimp [γ, β₁, β₂]; rw [γL2₂_def]
      exact div_mul_cancel₀ _ (by dsimp [β₁] at hβ₁_gt1; linarith)
    linarith
  refine boundErrHC_master (r₁ := r₁) (r₂ := r₂) (γ := γ) (e := 1 - 1 / s)
    hs hr₂ hr.le hμ hγ_gt1.le hθ_gt.le
    (by change (if 1 - 2 * β₁ + (2 * β₂ - 2) / γ = -1 then (1 : ℝ) else 0) ≤ 2 * (1 - 1 / s)
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hθ_gt.ne']; linarith)
    (by change (if 2 * (γ * β₁ - β₂) + 1 = -1 ∨ 1 - 2 * β₁ + (2 * β₂ - 2) / γ = -1 then
          (1 : ℝ) else 0) ≤ 2 * (1 - 1 / s)
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_or.mpr ⟨hb_ne, hθ_gt.ne'⟩)]; linarith)
    (by change (if γ < γL2₂ r₁ r₂ s μ then
          (if 2 * (γ * β₁ - β₂) + 1 = -1 then (1 : ℝ) else 0)
        else if γ = γL2₂ r₁ r₂ s μ then (if γ = 1 then 3 - 2 / s else 2 - 2 / s)
        else (if 1 - 2 * β₁ + (2 * β₂ - 2) / γ = -1 then 1 else 0)) ≤ 2 * (1 - 1 / s)
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (lt_irrefl _)),
          ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
          ite_eq_right_iff.mpr fun h ↦ absurd h hγ_gt1.ne']
        ring_nf; exact le_rfl)

end Papers.arxiv_2309_09710
