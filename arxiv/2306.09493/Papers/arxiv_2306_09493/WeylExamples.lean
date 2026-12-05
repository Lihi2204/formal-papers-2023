module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Divya Jindal, Jyoti, and Lalit Kumar Vashisht, "Sums of Frames from the Weyl--Heisenberg Group
and Applications to Frame Algorithm", arXiv:2306.09493 (v1), https://arxiv.org/abs/2306.09493
(also published in Advances in Pure and Applied Mathematics, 2026, DOI:
10.21494/ISTE.OP.2026.1441). Original paper copyright (c) 2023 the authors, licensed under CC BY
4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2306_09493/README.md. -/

public import Papers.arxiv_2306_09493.WeylHeisenberg

import PaperLib.Analysis.Gabor.WalnutCriterion
import PaperLib.Analysis.InnerProductSpace.FrameAlgorithm
import Mathlib.Analysis.Fourier.AddCircle
import Papers.arxiv_2306_09493.HilbertFrameSums

/-!
# Concrete `L²(ℝ)` Weyl--Heisenberg Frame Examples, Counterexamples, and Repairs

Formalization of all four `L²(ℝ)` examples in Section 3 (`\label{finiteexa}`, `\label{dualexa}`,
`\label{operexa1}`, `\label{bddexa}`) of Divya Jindal, Jyoti, and Lalit Kumar Vashisht,
*Sums of Frames from the Weyl--Heisenberg Group and Applications to Frame Algorithm*,
`arXiv:2306.09493v1`, including both verified counterexamples to the printed bounds/constructions
and sharp repaired bounds.

## Main declarations

- **Example 1 (`\label{finiteexa}`)**: `exFinitePhi1Fun`, `exFinitePhi1Lp`,
  `isHilbertFrame_exFinitePhi1`, `not_isHilbertFrame_exFinitePhi1_four_sixteen`,
  `exFinitePhi1RepairedFun`, `exFinitePhi1RepairedLp`, `isHilbertFrame_exFinitePhi1Repaired`,
  `exFinitePhi2Fun`, `exFinitePhi2Lp`, `isHilbertFrame_exFinitePhi2`,
  `not_isHilbertFrame_exFinitePhi2_one_four`, `isHilbertFrame_exFinite_sum`.
- **Example 2 (`\label{dualexa}`)**: `exDualVarphi1Fun`, `exDualVarphi1Lp`,
  `isHilbertFrame_exDualVarphi1`, `not_isTightFrame_exDualVarphi1_two`, `exDualVarphi2Fun`,
  `exDualVarphi2Lp`, `isHilbertFrame_exDualVarphi2`, `not_isParsevalFrame_exDualVarphi2`,
  `exDualVarphi1RepairedFun`, `exDualVarphi1RepairedLp`, `isTightFrame_exDualVarphi1Repaired`,
  `exDualVarphi2RepairedFun`, `exDualVarphi2RepairedLp`, `isParsevalFrame_exDualVarphi2Repaired`,
  `isTightFrame_exDual_combined`, `exDualPhi`, `exDualPsi`, `isHilbertFrame_exDualPhi`,
  `isHilbertFrame_exDualPsi`, `isDualFrame_exDualPhi_exDualPsi`, `isHilbertFrame_exDual_add`,
  `exDualPsiOmitted`, `isHilbertFrame_exDualPsiOmitted`, `not_hasSum_exDualPhi_exDualPsiOmitted`,
  `not_hasSum_exDualPsiOmitted_exDualPhi`, `not_isDualFrame_exDualPsiOmitted`.
- **Example 3 (`\label{operexa1}`)**: `exOperPsiFun`, `exOperPsiLp`, `isHilbertFrame_exOperPsi`,
  `not_isTightFrame_exOperPsi_four`, `not_cond_operexa1_actual_bounds`,
  `isHilbertFrame_exOper_repaired_sum`.
- **Example 4 (`\label{bddexa}`)**: `exBddAlpha`, `exBddBeta`, `exBddBetaRepaired`,
  `not_cond_bddexa_actual_bounds`, `isHilbertFrame_bddexa_repaired`,
  `isHilbertFrame_bddexa_abstract`.

## Source correspondence

From `LKVashisht.tex` (`\label{sec3}`):
- `\label{finiteexa}`: finite linear combination of two `L²(ℝ)` Weyl--Heisenberg frames.
- `\label{dualexa}`: dual pair and sum of a frame and its dual in `L²(ℝ)`.
- `\label{operexa1}`: operator-weighted sum of two `L²(ℝ)` Weyl--Heisenberg frames.
- `\label{bddexa}`: bounded-sequence-weighted sum of two `L²(ℝ)` Weyl--Heisenberg frames.

## Implementation notes

- In `\label{finiteexa}`: `exFinitePhi1Fun` (`√(4x + 2)` on `(1, 2]`) has sharp bounds `(12, 24)`
  rather than `(4, 16)` (refuted on `1_{(3/2, 2]}`), while `exFinitePhi1RepairedFun` (`√(4x - 2)`)
  has `(4, 16)`; `exFinitePhi2Fun` has sharp bounds `(4/5, 4)` rather than `(1, 4)` (refuted on
  `1_{(7/20, 9/20]}`).
- In `\label{dualexa}`: `exDualVarphi1Fun` has sharp bounds `(1, 2)` rather than `2`-tight
  (refuted on `1_{(1/4, 3/4]}`), and `exDualVarphi2Fun` has sharp bounds `(7/8, 1)` rather than
  Parseval (refuted on `1_{(1/4, 3/4]}`); replacing `x - 1`, `1 - x`, `x / 2` by `√(1 - x)`,
  `√(x - 1)`, `√x / 2` restores `2`-tightness and `1`-tightness (`3`-tight combined). Moreover, the
  explicit dual construction requires all four quadrants of `ℤ × ℤ` (`exDualPhi`, `exDualPsi`);
  omitting the mixed-sign quadrants (`exDualPsiOmitted`) fails dual reconstruction
  (`not_isDualFrame_exDualPsiOmitted`).
- In `\label{operexa1}` and `\label{bddexa}`: `exOperPsiFun` has sharp bounds `(2, 4)` rather than
  `4`-tight (refuted on `1_{(1/4, 3/4]}`). Together with `(12, 24)` for `exFinitePhi1Fun`, the
  printed parameters `Θ₁ = (1/4) • 1` (`11/4 < 2√6`) and `β = (-1)^n * 3` (`21 < 12√6`) violate the
  sufficient conditions, which hold after replacing `1/4` by `1/16` and `3` by `6`.
-/

public section
noncomputable section

open MeasureTheory Set Filter
open scoped InnerProductSpace ComplexConjugate

namespace Papers.arxiv_2306_09493

namespace WeylHeisenberg

/-! ### Shared `L²`, Walnut, and Parseval counterexample helpers -/

private lemma memLp_real_piecewise {a b M : ℝ} (ha : 0 < a) (hb : b = 2 * a) (hM : 0 ≤ M)
    (g₁ g₂ : ℝ → ℝ) (hg₁ : Continuous g₁) (hg₂ : Continuous g₂)
    (hbd₁ : ∀ x ∈ Set.Ioc 0 a, |g₁ x| ≤ M) (hbd₂ : ∀ x ∈ Set.Ioc a b, |g₂ x| ≤ M) :
    MemLp (fun x : ℝ ↦
      if 0 < x ∧ x ≤ a then (g₁ x : ℂ) else if a < x ∧ x ≤ b then (g₂ x : ℂ) else 0)
      2 volume := by
  let φ : ℝ → ℂ := fun x ↦
    if 0 < x ∧ x ≤ a then (g₁ x : ℂ) else if a < x ∧ x ≤ b then (g₂ x : ℂ) else 0
  have hmeas : Measurable φ := Measurable.ite measurableSet_Ioc
    (Complex.continuous_ofReal.comp hg₁).measurable
    (Measurable.ite measurableSet_Ioc (Complex.continuous_ofReal.comp hg₂).measurable
      measurable_const)
  have hmem : MemLp (Set.indicator (Set.Ioc 0 b) (fun _ ↦ (M : ℂ))) 2 volume :=
    memLp_indicator_const 2 measurableSet_Ioc.nullMeasurableSet (M : ℂ)
      (Or.inr (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top))
  refine hmem.norm.mono' hmeas.aestronglyMeasurable (.of_forall fun x ↦ ?_)
  by_cases hx : x ∈ Set.Ioc 0 b
  · simp only [Set.indicator_of_mem hx, Complex.norm_real, Real.norm_of_nonneg hM]
    split_ifs with h1 h2
    · simpa [Real.norm_eq_abs] using hbd₁ x h1
    · simpa [Real.norm_eq_abs] using hbd₂ x h2
    · simpa using hM
  · simp only [Set.indicator_of_notMem hx, norm_zero]
    have h1 : ¬ (0 < x ∧ x ≤ a) := fun ⟨h0, h1⟩ ↦ hx ⟨h0, h1.trans (by linarith)⟩
    have h2 : ¬ (a < x ∧ x ≤ b) := fun ⟨h1, h2⟩ ↦ hx ⟨ha.trans h1, h2⟩
    simp [h1, h2]
private lemma shift_mem_Ioc_two_iff {a x : ℝ} (ha : 0 < a) (hx : x ∈ Set.Ioc 0 a) (n : ℤ) :
    x - (n : ℝ) * a ∈ Set.Ioc 0 (2 * a) ↔ n = 0 ∨ n = -1 := by
  refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun hn ↦ ?_⟩
  · have hlo : (-2 : ℤ) < n := by
      exact_mod_cast (by rw [← mul_lt_mul_iff_right₀ ha]; linarith [hx.1, h2] : (-2 : ℝ) < n)
    have hhi : n < 1 := by
      exact_mod_cast (by rw [← mul_lt_mul_iff_right₀ ha]; linarith [hx.2, h1] : (n : ℝ) < 1)
    omega
  · rcases hn with rfl | rfl <;> push_cast <;> constructor <;> linarith [hx.1, hx.2]
private lemma kshift_mem_Ioc_two_eq_zero {a u : ℝ} (ha : 0 < a) (hu : u ∈ Set.Ioc 0 (2 * a))
    {k : ℤ} (huk : u - (k : ℝ) / (2 * a)⁻¹ ∈ Set.Ioc 0 (2 * a)) : k = 0 := by
  rw [div_inv_eq_mul] at huk
  have ha2 : 0 < 2 * a := by linarith
  have hk_comm : (k : ℝ) * (2 * a) = (2 * a) * (k : ℝ) := mul_comm _ _
  have hlo : (-1 : ℤ) < k := by
    exact_mod_cast (by rw [← mul_lt_mul_iff_right₀ ha2]; linarith [hu.1, huk.2, hk_comm] :
      (-1 : ℝ) < k)
  have hhi : k < 1 := by
    exact_mod_cast (by rw [← mul_lt_mul_iff_right₀ ha2]; linarith [hu.2, huk.1, hk_comm] :
      (k : ℝ) < 1)
  omega

private lemma piecewise_real_eval_and_supp {a b : ℝ} (ha : 0 < a) (hb : b = 2 * a) {φ : ℝ → ℂ}
    (g₁ g₂ : ℝ → ℝ) (hdef : ∀ x, φ x =
      if 0 < x ∧ x ≤ a then (g₁ x : ℂ) else if a < x ∧ x ≤ b then (g₂ x : ℂ) else 0) :
    (∀ x, x ∉ Set.Ioc 0 (2 * a) → φ x = 0) ∧
    (∀ x ∈ Set.Ioc 0 a, ‖φ x‖ ^ 2 + ‖φ (x + a)‖ ^ 2 = g₁ x ^ 2 + g₂ (x + a) ^ 2) := by
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · have h1 : ¬ (0 < x ∧ x ≤ a) := fun ⟨h0, h1⟩ ↦ hx ⟨h0, h1.trans (by linarith)⟩
    have h2 : ¬ (a < x ∧ x ≤ b) := fun ⟨h1, h2⟩ ↦ hx ⟨ha.trans h1, by linarith⟩
    simp [hdef x, h1, h2]
  · have h1 : φ x = (g₁ x : ℂ) := by
      rw [hdef x, ite_eq_left_iff.mpr fun h ↦ absurd ⟨hx.1, hx.2⟩ h]
    have h2 : φ (x + a) = (g₂ (x + a) : ℂ) := by
      rw [hdef (x + a), ite_eq_right_iff.mpr fun h ↦ by linarith [hx.1, h.2],
        ite_eq_left_iff.mpr fun h ↦ absurd ⟨by linarith [hx.1], by linarith [hx.2]⟩ h]
    rw [h1, h2, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      sq_abs, sq_abs]

private lemma isHilbertFrame_whAtom_real_piecewise (g₁ g₂ : ℝ → ℝ)
    {φ : ℝ → ℂ} {P Q q₀ p₀ a b A B : ℝ} (ha : 0 < a) (hb : b = 2 * a) (hq : |q₀| = a)
    (hp : |P * p₀ / (2 * Real.pi)| = (2 * a)⁻¹) (hφ : MemLp φ 2 volume)
    (hdef : ∀ x, φ x =
      if 0 < x ∧ x ≤ a then (g₁ x : ℂ) else if a < x ∧ x ≤ b then (g₂ x : ℂ) else 0)
    (hA : 0 < A) (hAB : A ≤ B) (hbd : ∀ x ∈ Set.Ioc 0 a,
      A ≤ (2 * a) * (g₁ x ^ 2 + g₂ (x + a) ^ 2) ∧ (2 * a) * (g₁ x ^ 2 + g₂ (x + a) ^ 2) ≤ B) :
    InnerProductSpace.IsHilbertFrame ℂ
      (fun mn : ℤ × ℤ ↦ whAtom P Q q₀ p₀ (hφ.toLp φ) mn.1 mn.2) A B := by
  obtain ⟨hsupp, heval⟩ := piecewise_real_eval_and_supp ha hb g₁ g₂ hdef
  let b' : ℝ := (2 * a)⁻¹; have hb' : 0 < b' := inv_pos.mpr (by linarith)
  rw [isHilbertFrame_whAtom_iff_gabor_abs, hq, hp]
  have hdiag_sum : ∀ x ∈ Set.Ioc 0 a,
      (∑' n : ℤ, ‖φ (x - n * a)‖ ^ 2) = ‖φ x‖ ^ 2 + ‖φ (x + a)‖ ^ 2 := fun x hx ↦ by
    have hvan : ∀ n : ℤ, n ∉ ({0, -1} : Finset ℤ) → ‖φ (x - n * a)‖ ^ 2 = 0 := fun n hn ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
      rw [hsupp _ (mt (shift_mem_Ioc_two_iff ha hx n).mp (not_or.mpr hn)), norm_zero,
        sq_eq_zero_iff]
    rw [tsum_eq_sum hvan, Finset.sum_pair (by decide : (0 : ℤ) ≠ -1)]; simp
  have hcoeff_off : ∀ x ∈ Set.Ioc 0 a, ∀ k : ℤ, k ≠ 0 →
      Gabor.walnutCoeff φ a b' k x = 0 := fun x hx k hk ↦ by
    rw [Gabor.walnutCoeff_apply]
    have hzero : ∀ n : ℤ, φ (x - n * a) * star (φ (x - n * a - k / b')) = 0 := fun n ↦ by
      by_cases hn : x - (n : ℝ) * a ∈ Set.Ioc 0 (2 * a)
      · rw [hsupp _ (fun hmem ↦ hk (kshift_mem_Ioc_two_eq_zero ha hn hmem)), star_zero, mul_zero]
      · rw [hsupp _ hn, zero_mul]
    rw [tsum_congr hzero, tsum_zero]
  refine Gabor.isHilbertFrame_gaborSystemLp_of_walnut_Ioc_le ha hb' hφ hA hAB ?_ ?_ ?_ ?_
  · intro x hx; refine summable_of_ne_finset_zero (s := {0, -1}) fun n hn ↦ ?_
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
    rw [hsupp _ (mt (shift_mem_Ioc_two_iff ha hx n).mp (not_or.mpr hn)), norm_zero, sq_eq_zero_iff]
  · intro x hx; refine summable_of_ne_finset_zero (s := {0}) fun k hk ↦ ?_
    rw [Finset.mem_singleton] at hk; rw [hcoeff_off x hx k hk, norm_zero]
  · intro x hx
    have hzero : ∀ k : ℤ, (if k = 0 then (0 : ℝ) else ‖Gabor.walnutCoeff φ a b' k x‖) = 0 :=
      fun k ↦ by
        by_cases hk : k = 0
        · simp only [hk, ↓reduceIte]
        · simp only [hk, ↓reduceIte, hcoeff_off x hx k hk, norm_zero]
    rw [Gabor.walnutLower_apply, hdiag_sum x hx, tsum_congr hzero, tsum_zero, sub_zero, heval x hx]
    simpa only [b', ← mul_assoc, inv_mul_cancel₀ (by linarith : 2 * a ≠ 0), one_mul, mul_comm A]
      using mul_le_mul_of_nonneg_left (hbd x hx).1 hb'.le
  · intro x hx
    rw [Gabor.walnutUpper_apply,
      tsum_eq_single (0 : ℤ) fun k hk ↦ by rw [hcoeff_off x hx k hk, norm_zero],
      Gabor.norm_walnutCoeff_zero, hdiag_sum x hx, heval x hx]
    simpa only [b', ← mul_assoc, inv_mul_cancel₀ (by linarith : 2 * a ≠ 0), one_mul, mul_comm B]
      using mul_le_mul_of_nonneg_left (hbd x hx).2 hb'.le
private lemma memLp_unit_piecewise {M : ℝ} (hM : 0 ≤ M) (g₁ g₂ : ℝ → ℝ)
    (hg₁ : Continuous g₁) (hg₂ : Continuous g₂)
    (hbd₁ : ∀ x ∈ Set.Ioc 0 1, |g₁ x| ≤ M) (hbd₂ : ∀ x ∈ Set.Ioc 1 2, |g₂ x| ≤ M) :
    MemLp (fun x : ℝ ↦
      if 0 < x ∧ x ≤ 1 then (g₁ x : ℂ) else if 1 < x ∧ x ≤ 2 then (g₂ x : ℂ) else 0) 2 volume :=
  memLp_real_piecewise (a := 1) (b := 2) zero_lt_one (by norm_num) hM g₁ g₂ hg₁ hg₂ hbd₁ hbd₂
private lemma isHilbertFrame_whAtom_unit_neg (g₁ g₂ : ℝ → ℝ) {φ : ℝ → ℂ} {A B : ℝ}
    (hφ : MemLp φ 2 volume) (hdef : ∀ x, φ x =
      if 0 < x ∧ x ≤ 1 then (g₁ x : ℂ) else if 1 < x ∧ x ≤ 2 then (g₂ x : ℂ) else 0)
    (hA : 0 < A) (hAB : A ≤ B) (hbd : ∀ x ∈ Set.Ioc 0 1, A ≤ 2 * (g₁ x ^ 2 + g₂ (x + 1) ^ 2) ∧
      2 * (g₁ x ^ 2 + g₂ (x + 1) ^ 2) ≤ B) :
    InnerProductSpace.IsHilbertFrame ℂ
      (fun mn : ℤ × ℤ ↦ whAtom 1 0 (-1) Real.pi (hφ.toLp φ) mn.1 mn.2) A B :=
  isHilbertFrame_whAtom_real_piecewise g₁ g₂ (a := 1) (b := 2) zero_lt_one (by norm_num)
    (by norm_num) (by rw [one_mul, div_mul_eq_div_div, div_right_comm, div_self Real.pi_ne_zero]
                      norm_num) hφ hdef hA hAB (fun x hx ↦ by simpa using hbd x hx)
private lemma norm_sq_indicatorConstLp_Ioc {c d : ℝ} (hcd : c ≤ d) (hμ : volume (Set.Ioc c d) ≠ ⊤) :
    ‖indicatorConstLp 2 (s := Set.Ioc c d) measurableSet_Ioc hμ (1 : ℂ)‖ ^ 2 = d - c := by
  rw [norm_indicatorConstLp two_ne_zero ENNReal.ofNat_ne_top]
  simp only [norm_one, one_mul, ENNReal.toReal_ofNat, one_div, Measure.real, Real.volume_Ioc,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hcd)]
  rw [show (2 : ℝ)⁻¹ = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow, Real.sq_sqrt (sub_nonneg.mpr hcd)]

private lemma nontrivial_L2_real : Nontrivial (Lp ℂ 2 (volume : Measure ℝ)) := by
  have hμ : volume (Set.Ioc (0 : ℝ) 1) ≠ ⊤ := by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top
  let f₀ : Lp ℂ 2 (volume : Measure ℝ) :=
    indicatorConstLp 2 (s := Set.Ioc (0 : ℝ) 1) measurableSet_Ioc hμ (1 : ℂ)
  have hne : f₀ ≠ 0 := fun h0 ↦ by
    have h := norm_sq_indicatorConstLp_Ioc zero_le_one hμ
    change ‖f₀‖ ^ 2 = 1 - 0 at h; rw [h0, norm_zero] at h; norm_num at h
  exact ⟨⟨f₀, 0, hne⟩⟩

private lemma hasSum_gabor_row_indicator_Ioc {φ : ℝ → ℂ} {a : ℝ} (c d : ℝ)
    (ha : 0 < a) (hφ : MemLp φ 2 volume) (hc0 : 0 ≤ c) (_hcd : c < d) (hd2 : d ≤ 2 * a)
    (n : ℤ) :
    let hμ : volume (Set.Ioc c d) ≠ ⊤ := by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top
    let f : Lp ℂ 2 (volume : Measure ℝ) :=
      indicatorConstLp 2 (s := Set.Ioc c d) measurableSet_Ioc hμ (1 : ℂ)
    HasSum (fun m : ℤ ↦ ‖⟪Gabor.gaborSystemLp (hφ.toLp φ) a (2 * a)⁻¹ (n, m), f⟫_ℂ‖ ^ 2)
      ((2 * a) * ∫ x in Set.Ioc c d, ‖φ (x - (n : ℝ) * a)‖ ^ 2 ∂volume) := by
  intro hμ f; have ha2 : 0 < 2 * a := by linarith
  let g : ℝ → ℂ := Set.indicator (Set.Ioc c d) (fun x ↦ star (φ (x - (n : ℝ) * a)))
  have hφ_shift : MemLp (fun x : ℝ ↦ star (φ (x - (n : ℝ) * a))) 2 volume :=
    (hφ.comp_measurePreserving (measurePreserving_sub_right volume ((n : ℝ) * a))).norm.mono'
      (continuous_star.comp_aestronglyMeasurable
        (hφ.aestronglyMeasurable.comp_quasiMeasurePreserving
          (measurePreserving_sub_right volume ((n : ℝ) * a)).quasiMeasurePreserving))
      (.of_forall fun _ ↦ by simp)
  have hg_mem : MemLp g 2 (volume.restrict (Set.Ioc 0 (2 * a))) :=
    (hφ_shift.norm.mono' (hφ_shift.aestronglyMeasurable.indicator measurableSet_Ioc)
      (.of_forall fun x ↦ by by_cases hx : x ∈ Set.Ioc c d <;> simp [hx])).restrict _
  have hP := hasSum_sq_fourierCoeffOn ha2 hg_mem
  have hcoeff : ∀ m : ℤ, fourierCoeffOn ha2 g m =
      ((2 * a)⁻¹ : ℂ) * ⟪Gabor.gaborSystemLp (hφ.toLp φ) a (2 * a)⁻¹ (n, m), f⟫_ℂ := fun m ↦ by
    rw [fourierCoeffOn_eq_integral, sub_zero, intervalIntegral.integral_of_le ha2.le,
      setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx ↦ by
        simp only [smul_eq_mul, g, Set.indicator_of_notMem (fun hmem ↦
          hx (Set.Ioc_subset_Ioc hc0 hd2 hmem)), mul_zero]),
      Gabor.gaborSystemLp_apply, L2.inner_def, Complex.real_smul, one_div]
    push_cast; congr 1; refine integral_congr_ae ?_
    have hf' : (⇑f : ℝ → ℂ) =ᵐ[volume] Set.indicator (Set.Ioc c d) (fun _ ↦ (1 : ℂ)) :=
      indicatorConstLp_coeFn (p := 2) (hs := measurableSet_Ioc (a := c) (b := d)) (hμs := hμ)
        (c := (1 : ℂ))
    filter_upwards [Gabor.coeFn_timeFreqShiftLp_toLp (a * n) ((2 * a)⁻¹ * m) hφ, hf'] with
      x hx hf
    simp only [RCLike.inner_apply, hx, hf, Gabor.timeFreqShiftFun_apply, smul_eq_mul,
      fourier_coe_apply, g, map_mul, map_inv₀, map_ofNat, map_intCast, ← Complex.exp_conj,
      Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_mul, Complex.ofReal_inv,
      Complex.ofReal_ofNat, Complex.ofReal_intCast, Complex.star_def]
    by_cases hmem : x ∈ Set.Ioc c d
    · simp only [Set.indicator_of_mem hmem, one_mul]
      rw [show a * (n : ℝ) = (n : ℝ) * a by ring]
      congr 2; push_cast; field_simp [ha.ne']
    · simp only [Set.indicator_of_notMem hmem, mul_zero, zero_mul]
  simp_rw [hcoeff] at hP
  have hint_g : ∫ x in (0 : ℝ)..(2 * a), ‖g x‖ ^ 2 =
      ∫ x in Set.Ioc c d, ‖φ (x - (n : ℝ) * a)‖ ^ 2 ∂volume := by
    rw [intervalIntegral.integral_of_le ha2.le,
      show (fun x : ℝ ↦ ‖g x‖ ^ 2) = Set.indicator (Set.Ioc c d)
        (fun x ↦ ‖φ (x - (n : ℝ) * a)‖ ^ 2) from funext fun x ↦ by
          by_cases hx : x ∈ Set.Ioc c d <;> simp [g, hx],
      setIntegral_indicator measurableSet_Ioc, Set.inter_eq_right.mpr (Set.Ioc_subset_Ioc hc0 hd2)]
  have hP' := hP.mul_left ((2 * a) ^ 2)
  rw [sub_zero, smul_eq_mul, hint_g, show (2 * a) ^ 2 * ((2 * a)⁻¹ *
      ∫ x in Set.Ioc c d, ‖φ (x - (n : ℝ) * a)‖ ^ 2 ∂volume) = (2 * a) *
      ∫ x in Set.Ioc c d, ‖φ (x - (n : ℝ) * a)‖ ^ 2 ∂volume by field_simp [ha2.ne']] at hP'
  refine hP'.congr_fun fun m ↦ ?_
  rw [norm_mul, norm_inv, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num, Complex.norm_real,
    Real.norm_of_nonneg ha.le, mul_pow]
  field_simp [ha.ne']

private lemma not_isHilbertFrame_whAtom_real_piecewise (g₁ g₂ : ℝ → ℝ)
    {φ : ℝ → ℂ} {P Q q₀ p₀ a b c d M A B : ℝ} (ha : 0 < a) (hb : b = 2 * a) (hq : |q₀| = a)
    (hp : |P * p₀ / (2 * Real.pi)| = (2 * a)⁻¹) (hφ : MemLp φ 2 volume)
    (hdef : ∀ x, φ x =
      if 0 < x ∧ x ≤ a then (g₁ x : ℂ) else if a < x ∧ x ≤ b then (g₂ x : ℂ) else 0)
    (hc0 : 0 < c) (hcd : c < d) (hda : d ≤ a)
    (hM : ∀ x ∈ Set.Ioc c d, (2 * a) * (g₁ x ^ 2 + g₂ (x + a) ^ 2) ≤ M) (hMA : M < A) :
    ¬ InnerProductSpace.IsHilbertFrame ℂ
      (fun mn : ℤ × ℤ ↦ whAtom P Q q₀ p₀ (hφ.toLp φ) mn.1 mn.2) A B := by
  intro hf
  obtain ⟨hsupp, heval⟩ := piecewise_real_eval_and_supp ha hb g₁ g₂ hdef
  rw [isHilbertFrame_whAtom_iff_gabor_abs, hq, hp] at hf
  have hμ : volume (Set.Ioc c d) ≠ ⊤ := by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top
  let f : Lp ℂ 2 (volume : Measure ℝ) :=
    indicatorConstLp 2 (s := Set.Ioc c d) measurableSet_Ioc hμ (1 : ℂ)
  obtain ⟨hsum, hA_le, _⟩ := (InnerProductSpace.isHilbertFrame_iff.mp hf).2.2 f
  rw [norm_sq_indicatorConstLp_Ioc hcd.le hμ, hsum.tsum_prod] at hA_le
  have hrow_eq : ∀ n : ℤ,
      (∑' m : ℤ, ‖⟪Gabor.gaborSystemLp (hφ.toLp φ) a (2 * a)⁻¹ (n, m), f⟫_ℂ‖ ^ 2) =
        (2 * a) * ∫ x in Set.Ioc c d, ‖φ (x - (n : ℝ) * a)‖ ^ 2 ∂volume := fun n ↦
    (hasSum_gabor_row_indicator_Ioc c d ha hφ hc0.le hcd (hda.trans (by linarith)) n).tsum_eq
  simp_rw [hrow_eq] at hA_le
  have hvan : ∀ n : ℤ, n ∉ ({0, -1} : Finset ℤ) →
      (2 * a) * ∫ x in Set.Ioc c d, ‖φ (x - (n : ℝ) * a)‖ ^ 2 ∂volume = 0 := fun n hn ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
    rw [setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_, mul_zero]
    rw [hsupp _ (mt (shift_mem_Ioc_two_iff ha (Set.Ioc_subset_Ioc hc0.le hda hx) n).mp
      (not_or.mpr hn)), norm_zero, sq_eq_zero_iff]
  rw [tsum_eq_sum hvan, Finset.sum_pair (by decide : (0 : ℤ) ≠ -1)] at hA_le
  have hint_fn : ∀ n : ℤ,
      IntegrableOn (fun x : ℝ ↦ ‖φ (x - (n : ℝ) * a)‖ ^ 2) (Set.Ioc c d) volume := fun n ↦
    (hφ.comp_measurePreserving (measurePreserving_sub_right volume ((n : ℝ) * a))).norm
      |>.integrable_sq.integrableOn
  have hsum_int :
      (2 * a) * (∫ x in Set.Ioc c d, ‖φ (x - (0 : ℤ) * a)‖ ^ 2 ∂volume) +
        (2 * a) * (∫ x in Set.Ioc c d, ‖φ (x - ((-1 : ℤ) : ℝ) * a)‖ ^ 2 ∂volume) =
        ∫ x in Set.Ioc c d, (2 * a) * (‖φ x‖ ^ 2 + ‖φ (x + a)‖ ^ 2) ∂volume := by
    rw [← mul_add, ← integral_add (hint_fn 0) (hint_fn (-1)), ← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioc fun x _ ↦ by simp
  have hint_comb : IntegrableOn (fun x : ℝ ↦ (2 * a) * (‖φ x‖ ^ 2 + ‖φ (x + a)‖ ^ 2))
      (Set.Ioc c d) volume :=
    IntegrableOn.congr_fun (((hint_fn 0).add (hint_fn (-1))).const_mul (2 * a)) (fun x _ ↦ by
      change (2 * a) * (‖φ (x - (0 : ℤ) * a)‖ ^ 2 + ‖φ (x - ((-1 : ℤ) : ℝ) * a)‖ ^ 2) =
        (2 * a) * (‖φ x‖ ^ 2 + ‖φ (x + a)‖ ^ 2)
      simp only [Int.cast_zero, zero_mul, sub_zero, Int.cast_neg, Int.cast_one, neg_mul,
        one_mul, sub_neg_eq_add]) measurableSet_Ioc
  have hmono : ∫ x in Set.Ioc c d, (2 * a) * (‖φ x‖ ^ 2 + ‖φ (x + a)‖ ^ 2) ∂volume ≤
      (d - c) * M := by
    calc ∫ x in Set.Ioc c d, (2 * a) * (‖φ x‖ ^ 2 + ‖φ (x + a)‖ ^ 2) ∂volume
        ≤ ∫ _ in Set.Ioc c d, M ∂volume := setIntegral_mono_on hint_comb
          (integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top))
          measurableSet_Ioc fun x hx ↦ by
            rw [heval x (Set.Ioc_subset_Ioc hc0.le hda hx)]; exact hM x hx
      _ = (d - c) * M := by rw [setIntegral_const, Measure.real_def, Real.volume_Ioc,
          ENNReal.toReal_ofReal (sub_nonneg.mpr hcd.le), smul_eq_mul]
  rw [hsum_int] at hA_le; have hdc : 0 < d - c := sub_pos.mpr hcd; nlinarith [hA_le, hmono]
private lemma summable_and_tsum_subtype_nonneg {α : Type*} {P : α → Prop} {f : α → ℝ}
    (hf0 : ∀ a, 0 ≤ f a) (hf : Summable f) :
    Summable (fun x : Subtype P ↦ f x.1) ∧ (∑' x : Subtype P, f x.1) ≤ ∑' a, f a := by
  have hs : Summable (fun x : Subtype P ↦ f x.1) :=
    summable_of_sum_le (fun _ ↦ hf0 _) fun s ↦ by
      simpa [Finset.sum_map] using hf.sum_le_tsum (s.map (Function.Embedding.subtype P))
        (fun _ _ ↦ hf0 _)
  exact ⟨hs, hs.tsum_le_of_sum_le fun s ↦ by
    simpa [Finset.sum_map] using hf.sum_le_tsum (s.map (Function.Embedding.subtype P))
      (fun _ _ ↦ hf0 _)⟩
private lemma norm_real_smul_inner_sq (c : ℝ) (x y : Lp ℂ 2 (volume : Measure ℝ)) :
    ‖⟪(c : ℂ) • x, y⟫_ℂ‖ ^ 2 = c ^ 2 * ‖⟪x, y⟫_ℂ‖ ^ 2 := by
  rw [inner_smul_left, norm_mul, RCLike.norm_conj, Complex.norm_real, Real.norm_eq_abs, mul_pow,
    sq_abs]
private lemma abs_one_pi_div_two_pi :
    |(1 : ℝ) * Real.pi / (2 * Real.pi)| = (2 * (1 : ℝ))⁻¹ := by
  rw [one_mul, div_mul_eq_div_div, div_right_comm, div_self Real.pi_ne_zero]; norm_num
private lemma two_mul_setIntegral_Ioc_linear (c d k m : ℝ) (hcd : c ≤ d) :
    2 * ∫ x in Set.Ioc c d, (k * x + m) ∂volume =
      2 * (k * ((d ^ 2 - c ^ 2) / 2) + m * (d - c)) := by
  rw [← intervalIntegral.integral_of_le hcd, intervalIntegral.integral_add
    (f := fun x ↦ k * x) (g := fun _ ↦ m)
    (continuous_const.mul continuous_id |>.intervalIntegrable c d)
    (continuous_const.intervalIntegrable c d), intervalIntegral.integral_const_mul, integral_id,
    intervalIntegral.integral_const, smul_eq_mul]
  ring
private lemma mul_sqrt_six_eq {c : ℝ} (hc : 0 ≤ c) : c * Real.sqrt 6 = Real.sqrt (c ^ 2 * 6) := by
  rw [Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]
private lemma sqrt_twenty_four : Real.sqrt 24 = 2 * Real.sqrt 6 := by
  rw [mul_sqrt_six_eq (by norm_num)]; norm_num
private lemma sqrt_ninety_six : Real.sqrt (24 * 4) = 4 * Real.sqrt 6 := by
  rw [mul_sqrt_six_eq (by norm_num)]; norm_num
private lemma sqrt_four : Real.sqrt 4 = 2 := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-! ### Example `\label{finiteexa}`: Finite Linear Combinations of Weyl--Heisenberg Frames -/

/-- First window function `φ₁` of Section 3, Example 3.3. -/
def exFinitePhi1Fun (x : ℝ) : ℂ :=
  if 0 < x ∧ x ≤ 1 then (Real.sqrt (2 * x) : ℂ)
  else if 1 < x ∧ x ≤ 2 then (Real.sqrt (4 * x + 2) : ℂ) else 0
theorem exFinitePhi1Fun_def (x : ℝ) : exFinitePhi1Fun x =
    if 0 < x ∧ x ≤ 1 then (Real.sqrt (2 * x) : ℂ)
    else if 1 < x ∧ x ≤ 2 then (Real.sqrt (4 * x + 2) : ℂ) else 0 := by rfl
@[simp, grind =] theorem exFinitePhi1Fun_apply (x : ℝ) : exFinitePhi1Fun x =
    if 0 < x ∧ x ≤ 1 then (Real.sqrt (2 * x) : ℂ)
    else if 1 < x ∧ x ≤ 2 then (Real.sqrt (4 * x + 2) : ℂ) else 0 := by rfl

/-- `exFinitePhi1Fun` belongs to `L²(ℝ, ℂ)`. -/
theorem memLp_exFinitePhi1Fun : MemLp exFinitePhi1Fun 2 volume := by
  refine memLp_unit_piecewise (M := 4) (by norm_num) (fun x ↦ Real.sqrt (2 * x))
    (fun x ↦ Real.sqrt (4 * x + 2)) (by fun_prop) (by fun_prop) (fun x hx ↦ ?_) (fun x hx ↦ ?_) <;>
  · rw [abs_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_le_iff]
    exact ⟨by norm_num, by nlinarith [hx.2]⟩

/-- `L²(ℝ, ℂ)` lift of `exFinitePhi1Fun`. -/
def exFinitePhi1Lp : Lp ℂ 2 (volume : Measure ℝ) := memLp_exFinitePhi1Fun.toLp exFinitePhi1Fun
theorem exFinitePhi1Lp_def :
    exFinitePhi1Lp = memLp_exFinitePhi1Fun.toLp exFinitePhi1Fun := by rfl

/-- Sharp frame bounds `(12, 24)` for `exFinitePhi1Lp` at `P = 1, Q = 0, q₀ = -1, p₀ = π`. -/
theorem isHilbertFrame_exFinitePhi1 :
    InnerProductSpace.IsHilbertFrame ℂ
      (fun mn : ℤ × ℤ ↦ whAtom 1 0 (-1) Real.pi exFinitePhi1Lp mn.1 mn.2) 12 24 := by
  refine isHilbertFrame_whAtom_unit_neg (fun x ↦ Real.sqrt (2 * x))
    (fun x ↦ Real.sqrt (4 * x + 2)) memLp_exFinitePhi1Fun (fun _ ↦ rfl) (by norm_num) (by norm_num)
    fun x hx ↦ ?_
  rw [Real.sq_sqrt (by linarith [hx.1]), Real.sq_sqrt (by linarith [hx.1])]
  exact ⟨by linarith [hx.1], by linarith [hx.2]⟩

/-- Counterexample showing that the printed upper bound `B₁ = 16` fails for `exFinitePhi1Lp`:
evaluating on `1_{(3/2, 2]}` (`‖f‖² = 1/2`) yields sum `≥ 9 + 3/2 = 21/2 > 8 = 16 * ‖f‖²`. -/
theorem not_isHilbertFrame_exFinitePhi1_four_sixteen :
    ¬ InnerProductSpace.IsHilbertFrame ℂ
      (fun mn : ℤ × ℤ ↦ whAtom 1 0 (-1) Real.pi exFinitePhi1Lp mn.1 mn.2) 4 16 := by
  intro hf
  rw [isHilbertFrame_whAtom_iff_gabor_abs, abs_neg, abs_one, abs_one_pi_div_two_pi] at hf
  have hμ : volume (Set.Ioc (3 / 2 : ℝ) 2) ≠ ⊤ := by
    rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top
  let f : Lp ℂ 2 (volume : Measure ℝ) :=
    indicatorConstLp 2 (s := Set.Ioc (3 / 2 : ℝ) 2) measurableSet_Ioc hμ (1 : ℂ)
  obtain ⟨hsum, _, hB_le⟩ := (InnerProductSpace.isHilbertFrame_iff.mp hf).2.2 f
  rw [norm_sq_indicatorConstLp_Ioc (by norm_num) hμ, hsum.tsum_prod] at hB_le
  have hrow0 := hasSum_gabor_row_indicator_Ioc (φ := exFinitePhi1Fun) (a := 1) (3 / 2) 2
    zero_lt_one memLp_exFinitePhi1Fun (by norm_num) (by norm_num) (by norm_num) 0
  have hrow1 := hasSum_gabor_row_indicator_Ioc (φ := exFinitePhi1Fun) (a := 1) (3 / 2) 2
    zero_lt_one memLp_exFinitePhi1Fun (by norm_num) (by norm_num) (by norm_num) 1
  have htsum_ge : (∑' m : ℤ, ‖⟪Gabor.gaborSystemLp exFinitePhi1Lp 1 (2 * (1 : ℝ))⁻¹ (0, m),
      f⟫_ℂ‖ ^ 2) +
      (∑' m : ℤ, ‖⟪Gabor.gaborSystemLp exFinitePhi1Lp 1 (2 * (1 : ℝ))⁻¹ (1, m), f⟫_ℂ‖ ^ 2) ≤
      ∑' n : ℤ, ∑' m : ℤ,
        ‖⟪Gabor.gaborSystemLp exFinitePhi1Lp 1 (2 * (1 : ℝ))⁻¹ (n, m), f⟫_ℂ‖ ^ 2 := by
    have houter : Summable fun n : ℤ ↦ ∑' m : ℤ,
        ‖⟪Gabor.gaborSystemLp exFinitePhi1Lp 1 (2 * (1 : ℝ))⁻¹ (n, m), f⟫_ℂ‖ ^ 2 :=
      ((summable_prod_of_nonneg (fun _ ↦ sq_nonneg _)).mp hsum).2
    simpa [Finset.sum_pair (by decide : (0 : ℤ) ≠ 1)] using
      houter.sum_le_tsum ({0, 1} : Finset ℤ) (fun _ _ ↦ tsum_nonneg fun _ ↦ sq_nonneg _)
  have hint0 : (2 * (1 : ℝ)) * ∫ x in Set.Ioc (3 / 2 : ℝ) 2,
      ‖exFinitePhi1Fun (x - (0 : ℤ) * 1)‖ ^ 2 ∂volume = 9 := by
    rw [show ∫ x in Set.Ioc (3 / 2 : ℝ) 2, ‖exFinitePhi1Fun (x - (0 : ℤ) * 1)‖ ^ 2 ∂volume =
        ∫ x in Set.Ioc (3 / 2 : ℝ) 2, (4 * x + 2) ∂volume from
      setIntegral_congr_fun measurableSet_Ioc fun x hx ↦ by
        rw [Int.cast_zero, zero_mul, sub_zero, exFinitePhi1Fun_apply,
          ite_eq_right_iff.mpr fun h ↦ absurd h.2 (by linarith [hx.1]),
          ite_eq_left_iff.mpr fun h ↦ absurd ⟨by linarith [hx.1], hx.2⟩ h,
          Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (by linarith [hx.1])],
      mul_one, two_mul_setIntegral_Ioc_linear _ _ _ _ (by norm_num)]; norm_num
  have hint1 : (2 * (1 : ℝ)) * ∫ x in Set.Ioc (3 / 2 : ℝ) 2,
      ‖exFinitePhi1Fun (x - (1 : ℤ) * 1)‖ ^ 2 ∂volume = 3 / 2 := by
    rw [show ∫ x in Set.Ioc (3 / 2 : ℝ) 2, ‖exFinitePhi1Fun (x - (1 : ℤ) * 1)‖ ^ 2 ∂volume =
        ∫ x in Set.Ioc (3 / 2 : ℝ) 2, (2 * x + (-2)) ∂volume from
      setIntegral_congr_fun measurableSet_Ioc fun x hx ↦ by
        rw [Int.cast_one, one_mul, exFinitePhi1Fun_apply,
          ite_eq_left_iff.mpr fun h ↦ absurd ⟨by linarith [hx.1], by linarith [hx.2]⟩ h,
          Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (by linarith [hx.1])]
        ring,
      mul_one, two_mul_setIntegral_Ioc_linear _ _ _ _ (by norm_num)]; norm_num
  have hval0 : (∑' m : ℤ,
      ‖⟪Gabor.gaborSystemLp exFinitePhi1Lp 1 (2 * (1 : ℝ))⁻¹ (0, m), f⟫_ℂ‖ ^ 2) = 9 :=
    (hrow0.tsum_eq).trans hint0
  have hval1 : (∑' m : ℤ,
      ‖⟪Gabor.gaborSystemLp exFinitePhi1Lp 1 (2 * (1 : ℝ))⁻¹ (1, m), f⟫_ℂ‖ ^ 2) = 3 / 2 :=
    (hrow1.tsum_eq).trans hint1
  linarith [hB_le, htsum_ge, hval0, hval1]

/-- Repaired first window function of Section 3, Example 3.3 with `√(4x - 2)` on `(1, 2]`. -/
def exFinitePhi1RepairedFun (x : ℝ) : ℂ :=
  if 0 < x ∧ x ≤ 1 then (Real.sqrt (2 * x) : ℂ)
  else if 1 < x ∧ x ≤ 2 then (Real.sqrt (4 * x - 2) : ℂ) else 0
theorem exFinitePhi1RepairedFun_def (x : ℝ) : exFinitePhi1RepairedFun x =
    if 0 < x ∧ x ≤ 1 then (Real.sqrt (2 * x) : ℂ)
    else if 1 < x ∧ x ≤ 2 then (Real.sqrt (4 * x - 2) : ℂ) else 0 := by rfl
@[simp, grind =] theorem exFinitePhi1RepairedFun_apply (x : ℝ) : exFinitePhi1RepairedFun x =
    if 0 < x ∧ x ≤ 1 then (Real.sqrt (2 * x) : ℂ)
    else if 1 < x ∧ x ≤ 2 then (Real.sqrt (4 * x - 2) : ℂ) else 0 := by rfl

/-- `exFinitePhi1RepairedFun` belongs to `L²(ℝ, ℂ)`. -/
theorem memLp_exFinitePhi1RepairedFun : MemLp exFinitePhi1RepairedFun 2 volume := by
  refine memLp_unit_piecewise (M := 4) (by norm_num) (fun x ↦ Real.sqrt (2 * x))
    (fun x ↦ Real.sqrt (4 * x - 2)) (by fun_prop) (by fun_prop) (fun x hx ↦ ?_) (fun x hx ↦ ?_) <;>
  · rw [abs_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_le_iff]
    exact ⟨by norm_num, by nlinarith [hx.2]⟩

/-- `L²(ℝ, ℂ)` lift of `exFinitePhi1RepairedFun`. -/
def exFinitePhi1RepairedLp : Lp ℂ 2 (volume : Measure ℝ) :=
  memLp_exFinitePhi1RepairedFun.toLp exFinitePhi1RepairedFun
theorem exFinitePhi1RepairedLp_def :
    exFinitePhi1RepairedLp = memLp_exFinitePhi1RepairedFun.toLp exFinitePhi1RepairedFun := by rfl

/-- The repaired window `exFinitePhi1RepairedLp` generates a `(4, 16)`-Hilbert frame at
`P = 1, Q = 0, q₀ = -1, p₀ = π`. -/
theorem isHilbertFrame_exFinitePhi1Repaired :
    InnerProductSpace.IsHilbertFrame ℂ
      (fun mn : ℤ × ℤ ↦ whAtom 1 0 (-1) Real.pi exFinitePhi1RepairedLp mn.1 mn.2) 4 16 := by
  refine isHilbertFrame_whAtom_unit_neg (fun x ↦ Real.sqrt (2 * x))
    (fun x ↦ Real.sqrt (4 * x - 2)) memLp_exFinitePhi1RepairedFun (fun _ ↦ rfl) (by norm_num)
    (by norm_num) fun x hx ↦ ?_
  rw [Real.sq_sqrt (by linarith [hx.1]), Real.sq_sqrt (by linarith [hx.1])]
  exact ⟨by linarith [hx.1], by linarith [hx.2]⟩

/-- Second window function `ψ` of Section 3, Example 3.3. -/
def exFinitePhi2Fun (x : ℝ) : ℂ :=
  if 0 < x ∧ x ≤ 1 / 2 then ((2 * x : ℝ) : ℂ)
  else if 1 / 2 < x ∧ x ≤ 1 then ((4 * (1 - x) : ℝ) : ℂ) else 0
theorem exFinitePhi2Fun_def (x : ℝ) : exFinitePhi2Fun x =
    if 0 < x ∧ x ≤ 1 / 2 then ((2 * x : ℝ) : ℂ)
    else if 1 / 2 < x ∧ x ≤ 1 then ((4 * (1 - x) : ℝ) : ℂ) else 0 := by rfl
@[simp, grind =] theorem exFinitePhi2Fun_apply (x : ℝ) : exFinitePhi2Fun x =
    if 0 < x ∧ x ≤ 1 / 2 then ((2 * x : ℝ) : ℂ)
    else if 1 / 2 < x ∧ x ≤ 1 then ((4 * (1 - x) : ℝ) : ℂ) else 0 := by rfl

/-- `exFinitePhi2Fun` belongs to `L²(ℝ, ℂ)`. -/
theorem memLp_exFinitePhi2Fun : MemLp exFinitePhi2Fun 2 volume := by
  refine memLp_real_piecewise (a := 1 / 2) (b := 1) (M := 2) (by norm_num) (by norm_num)
    (by norm_num) (fun x ↦ 2 * x) (fun x ↦ 4 * (1 - x)) (by fun_prop) (by fun_prop)
    (fun x hx ↦ ?_) (fun x hx ↦ ?_)
  · rw [abs_le]; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  · rw [abs_le]; exact ⟨by linarith [hx.2], by linarith [hx.1]⟩

/-- `L²(ℝ, ℂ)` lift of `exFinitePhi2Fun`. -/
def exFinitePhi2Lp : Lp ℂ 2 (volume : Measure ℝ) := memLp_exFinitePhi2Fun.toLp exFinitePhi2Fun
theorem exFinitePhi2Lp_def :
    exFinitePhi2Lp = memLp_exFinitePhi2Fun.toLp exFinitePhi2Fun := by rfl

private lemma abs_two_pi_div_two_pi :
    |(1 : ℝ) * (2 * Real.pi) / (2 * Real.pi)| = (2 * (1 / 2 : ℝ))⁻¹ := by
  rw [one_mul, div_self (mul_ne_zero two_ne_zero Real.pi_ne_zero), abs_one]; norm_num

/-- Sharp frame bounds `(4 / 5, 4)` for `exFinitePhi2Lp` at `P = 1, Q = 0, q₀ = 1 / 2, p₀ = 2π`. -/
theorem isHilbertFrame_exFinitePhi2 :
    InnerProductSpace.IsHilbertFrame ℂ
      (fun mn : ℤ × ℤ ↦ whAtom 1 0 (1 / 2) (2 * Real.pi) exFinitePhi2Lp mn.1 mn.2)
      (4 / 5) 4 := by
  refine isHilbertFrame_whAtom_real_piecewise (fun x ↦ 2 * x) (fun x ↦ 4 * (1 - x))
    (a := 1 / 2) (b := 1) (by norm_num) (by norm_num) (by norm_num) abs_two_pi_div_two_pi
    memLp_exFinitePhi2Fun (fun _ ↦ rfl) (by norm_num) (by norm_num) fun x hx ↦ ?_
  exact ⟨by nlinarith [sq_nonneg (x - 2 / 5)], by nlinarith [hx.1, hx.2]⟩

/-- Counterexample showing that the printed lower bound `A₂ = 1` fails for `exFinitePhi2Lp`:
on `1_{(7/20, 9/20]}` (`‖f‖² = 1/10`), `20(x - 2/5)² + 4/5 ≤ 17/20 < 1`. -/
theorem not_isHilbertFrame_exFinitePhi2_one_four :
    ¬ InnerProductSpace.IsHilbertFrame ℂ
      (fun mn : ℤ × ℤ ↦ whAtom 1 0 (1 / 2) (2 * Real.pi) exFinitePhi2Lp mn.1 mn.2) 1 4 := by
  refine not_isHilbertFrame_whAtom_real_piecewise (fun x ↦ 2 * x) (fun x ↦ 4 * (1 - x))
    (a := 1 / 2) (b := 1) (c := 7 / 20) (d := 9 / 20) (M := 17 / 20) (by norm_num) (by norm_num)
    (by norm_num) abs_two_pi_div_two_pi memLp_exFinitePhi2Fun (fun _ ↦ rfl) (by norm_num)
    (by norm_num) (by norm_num) (fun x hx ↦ by nlinarith [hx.1, hx.2]) (by norm_num)

/-- Valid frame bounds `((2003 - 200 * √6) / 1000000, 5003 / 250000)` for the weighted sum of
`exFinitePhi1Lp` `(12, 24)` and `exFinitePhi2Lp` `(4/5, 4)` with weights
`c₁ = -1/2000, c₂ = 1/20`. -/
theorem isHilbertFrame_exFinite_sum :
    InnerProductSpace.IsHilbertFrame ℂ
      (fun mn : ℤ × ℤ ↦
        (-1 / 2000 : ℂ) • whAtom 1 0 (-1) Real.pi exFinitePhi1Lp mn.1 mn.2 +
          (1 / 20 : ℂ) • whAtom 1 0 (1 / 2) (2 * Real.pi) exFinitePhi2Lp mn.1 mn.2)
      ((2003 - 200 * Real.sqrt 6) / 1000000) (5003 / 250000) := by
  let v : Fin 2 → ℤ × ℤ → Lp ℂ 2 (volume : Measure ℝ) :=
    ![fun mn ↦ whAtom 1 0 (-1) Real.pi exFinitePhi1Lp mn.1 mn.2,
      fun mn ↦ whAtom 1 0 (1 / 2) (2 * Real.pi) exFinitePhi2Lp mn.1 mn.2]
  let c : Fin 2 → ℂ := ![-1 / 2000, 1 / 20]
  let A : Fin 2 → ℝ := ![12, 4 / 5]; let B : Fin 2 → ℝ := ![24, 4]
  have hv : ∀ i : Fin 2, InnerProductSpace.IsHilbertFrame ℂ (v i) (A i) (B i) := fun i ↦ by
    fin_cases i <;> [exact isHilbertFrame_exFinitePhi1; exact isHilbertFrame_exFinitePhi2]
  have hnorm0 : ‖(-1 / 2000 : ℂ)‖ = 1 / 2000 := by rw [norm_div, norm_neg, norm_one]; norm_num
  have hnorm1 : ‖(1 / 20 : ℂ)‖ = 1 / 20 := by rw [norm_div, norm_one]; norm_num
  have hc0 : ‖c 0‖ = 1 / 2000 := hnorm0
  have hc1 : ‖c 1‖ = 1 / 20 := hnorm1
  have hsqrt6 : Real.sqrt 6 < 5 / 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have her : Finset.univ.erase (0 : Fin 2) = {1} := by decide
  have hcond : 2 * Real.sqrt (B 0) *
      (∑ i ∈ Finset.univ.erase (0 : Fin 2), ‖c i‖ * Real.sqrt (B i)) <
      ‖c 0‖ * A 0 + ∑ i ∈ Finset.univ.erase (0 : Fin 2), (‖c i‖ ^ 2 / ‖c 0‖) * A i := by
    rw [her, Finset.sum_singleton, Finset.sum_singleton, hc0, hc1]
    simp only [A, B, Matrix.cons_val_zero, Matrix.cons_val_one, sqrt_four, sqrt_twenty_four]
    linarith
  have hf := isHilbertFrame_sum_smul_of_le_two (k := 2) le_rfl hv 0
    (by change (-1 / 2000 : ℂ) ≠ 0; norm_num) hcond
  rw [Fin.sum_univ_two, hc0, hc1, her, Finset.sum_singleton] at hf
  simp only [Fin.sum_univ_two, v, c, A, B, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, hnorm0, hnorm1] at hf
  rw [show (1 / 2000 : ℝ) ^ 2 * 12 + (1 / 20 : ℝ) ^ 2 * (4 / 5) -
      2 * ((1 / 2000 : ℝ) * (1 / 20) * Real.sqrt (24 * 4)) =
      (2003 - 200 * Real.sqrt 6) / 1000000 by rw [sqrt_ninety_six]; ring,
    show ((2 : ℕ) : ℝ) * ((1 / 2000 : ℝ) ^ 2 * 24 + (1 / 20 : ℝ) ^ 2 * 4) =
      5003 / 250000 by norm_num] at hf
  exact hf

/-! ### Example `\label{dualexa}`: Sum of a Frame and its Dual Frame -/

/-- First printed generator `φ₁` of Section 3, Example 3.5. -/
def exDualVarphi1Fun (x : ℝ) : ℂ :=
  if 0 < x ∧ x ≤ 1 then ((x - 1 : ℝ) : ℂ)
  else if 1 < x ∧ x ≤ 2 then ((1 - x : ℝ) : ℂ) else 0
theorem exDualVarphi1Fun_def (x : ℝ) : exDualVarphi1Fun x =
    if 0 < x ∧ x ≤ 1 then ((x - 1 : ℝ) : ℂ)
    else if 1 < x ∧ x ≤ 2 then ((1 - x : ℝ) : ℂ) else 0 := by rfl
@[simp, grind =] theorem exDualVarphi1Fun_apply (x : ℝ) : exDualVarphi1Fun x =
    if 0 < x ∧ x ≤ 1 then ((x - 1 : ℝ) : ℂ)
    else if 1 < x ∧ x ≤ 2 then ((1 - x : ℝ) : ℂ) else 0 := by rfl

/-- `exDualVarphi1Fun` belongs to `L²(ℝ, ℂ)`. -/
theorem memLp_exDualVarphi1Fun : MemLp exDualVarphi1Fun 2 volume := by
  refine memLp_unit_piecewise zero_le_one (fun x ↦ x - 1) (fun x ↦ 1 - x) (by fun_prop)
    (by fun_prop) (fun x hx ↦ ?_) (fun x hx ↦ ?_)
  · rw [abs_le]; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  · rw [abs_le]; exact ⟨by linarith [hx.2], by linarith [hx.1]⟩

/-- `L²(ℝ, ℂ)` lift of `exDualVarphi1Fun`. -/
def exDualVarphi1Lp : Lp ℂ 2 (volume : Measure ℝ) := memLp_exDualVarphi1Fun.toLp exDualVarphi1Fun
theorem exDualVarphi1Lp_def :
    exDualVarphi1Lp = memLp_exDualVarphi1Fun.toLp exDualVarphi1Fun := by rfl

/-- Sharp frame bounds `(1, 2)` for `exDualVarphi1Lp` at `P = 1, Q = 0, q₀ = -1, p₀ = π`. -/
theorem isHilbertFrame_exDualVarphi1 :
    InnerProductSpace.IsHilbertFrame ℂ
      (fun mn : ℤ × ℤ ↦ whAtom 1 0 (-1) Real.pi exDualVarphi1Lp mn.1 mn.2) 1 2 :=
  isHilbertFrame_whAtom_unit_neg (fun x ↦ x - 1) (fun x ↦ 1 - x) memLp_exDualVarphi1Fun
    (fun _ ↦ rfl) zero_lt_one (by norm_num) fun x hx ↦
      ⟨by nlinarith [sq_nonneg (x - 1 / 2)], by nlinarith [hx.1, hx.2]⟩

/-- Counterexample showing `exDualVarphi1Lp` is not a `2`-tight frame (evaluated on
`1_{(1/4, 3/4]}`, where `4x² - 4x + 2 ≤ 5/4 < 2`). -/
theorem not_isTightFrame_exDualVarphi1_two :
    ¬ InnerProductSpace.IsTightFrame ℂ
      (fun mn : ℤ × ℤ ↦ whAtom 1 0 (-1) Real.pi exDualVarphi1Lp mn.1 mn.2) 2 := by
  rw [InnerProductSpace.isTightFrame_iff]
  exact not_isHilbertFrame_whAtom_real_piecewise (fun x ↦ x - 1) (fun x ↦ 1 - x) (a := 1) (b := 2)
    (c := 1 / 4) (d := 3 / 4) (M := 5 / 4) zero_lt_one (by norm_num) (by norm_num)
    abs_one_pi_div_two_pi memLp_exDualVarphi1Fun (fun _ ↦ rfl) (by norm_num) (by norm_num)
    (by norm_num) (fun x hx ↦ by nlinarith [hx.1, hx.2]) (by norm_num)

/-- Second printed generator `φ₂` of Section 3, Example 3.5. -/
def exDualVarphi2Fun (x : ℝ) : ℂ :=
  if 0 < x ∧ x ≤ 1 then ((x / 2 : ℝ) : ℂ)
  else if 1 < x ∧ x ≤ 2 then ((Real.sqrt (3 - x) / 2 : ℝ) : ℂ) else 0
theorem exDualVarphi2Fun_def (x : ℝ) : exDualVarphi2Fun x =
    if 0 < x ∧ x ≤ 1 then ((x / 2 : ℝ) : ℂ)
    else if 1 < x ∧ x ≤ 2 then ((Real.sqrt (3 - x) / 2 : ℝ) : ℂ) else 0 := by rfl
@[simp, grind =] theorem exDualVarphi2Fun_apply (x : ℝ) : exDualVarphi2Fun x =
    if 0 < x ∧ x ≤ 1 then ((x / 2 : ℝ) : ℂ)
    else if 1 < x ∧ x ≤ 2 then ((Real.sqrt (3 - x) / 2 : ℝ) : ℂ) else 0 := by rfl

/-- `exDualVarphi2Fun` belongs to `L²(ℝ, ℂ)`. -/
theorem memLp_exDualVarphi2Fun : MemLp exDualVarphi2Fun 2 volume := by
  refine memLp_unit_piecewise zero_le_one (fun x ↦ x / 2) (fun x ↦ Real.sqrt (3 - x) / 2)
    (by fun_prop) (by fun_prop) (fun x hx ↦ ?_) (fun x hx ↦ ?_)
  · rw [abs_of_nonneg (by linarith [hx.1])]; linarith [hx.2]
  · rw [abs_of_nonneg (div_nonneg (Real.sqrt_nonneg _) (by norm_num))]
    have hs : Real.sqrt (3 - x) ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith [hx.1]⟩
    linarith

/-- `L²(ℝ, ℂ)` lift of `exDualVarphi2Fun`. -/
def exDualVarphi2Lp : Lp ℂ 2 (volume : Measure ℝ) := memLp_exDualVarphi2Fun.toLp exDualVarphi2Fun
theorem exDualVarphi2Lp_def :
    exDualVarphi2Lp = memLp_exDualVarphi2Fun.toLp exDualVarphi2Fun := by rfl

/-- Sharp frame bounds `(7 / 8, 1)` for `exDualVarphi2Lp` at `P = 1, Q = 0, q₀ = -1, p₀ = π`. -/
theorem isHilbertFrame_exDualVarphi2 :
    InnerProductSpace.IsHilbertFrame ℂ
      (fun mn : ℤ × ℤ ↦ whAtom 1 0 (-1) Real.pi exDualVarphi2Lp mn.1 mn.2) (7 / 8) 1 := by
  refine isHilbertFrame_whAtom_unit_neg (fun x ↦ x / 2) (fun x ↦ Real.sqrt (3 - x) / 2)
    memLp_exDualVarphi2Fun (fun _ ↦ rfl) (by norm_num) (by norm_num) fun x hx ↦ ?_
  rw [div_pow, div_pow, Real.sq_sqrt (by linarith [hx.2])]
  exact ⟨by nlinarith [sq_nonneg (x - 1 / 2)], by nlinarith [hx.1, hx.2]⟩

/-- Counterexample showing `exDualVarphi2Lp` is not a Parseval frame (evaluated on
`1_{(1/4, 3/4]}`, where `(x² - x + 2) / 2 ≤ 29 / 32 < 1`). -/
theorem not_isParsevalFrame_exDualVarphi2 :
    ¬ InnerProductSpace.IsParsevalFrame ℂ
      (fun mn : ℤ × ℤ ↦ whAtom 1 0 (-1) Real.pi exDualVarphi2Lp mn.1 mn.2) := by
  rw [InnerProductSpace.isParsevalFrame_iff]
  refine not_isHilbertFrame_whAtom_real_piecewise (fun x ↦ x / 2) (fun x ↦ Real.sqrt (3 - x) / 2)
    (a := 1) (b := 2) (c := 1 / 4) (d := 3 / 4) (M := 29 / 32) zero_lt_one (by norm_num)
    (by norm_num) abs_one_pi_div_two_pi memLp_exDualVarphi2Fun (fun _ ↦ rfl) (by norm_num)
    (by norm_num) (by norm_num) (fun x hx ↦ ?_) (by norm_num)
  rw [div_pow, div_pow, Real.sq_sqrt (by linarith [hx.2])]
  nlinarith [hx.1, hx.2]

/-- Repaired first generator `φ₁` (`√(1 - x)` on `(0, 1]`, `√(x - 1)` on `(1, 2]`) yielding a
`2`-tight Weyl--Heisenberg frame. -/
def exDualVarphi1RepairedFun (x : ℝ) : ℂ :=
  if 0 < x ∧ x ≤ 1 then (Real.sqrt (1 - x) : ℂ)
  else if 1 < x ∧ x ≤ 2 then (Real.sqrt (x - 1) : ℂ) else 0
theorem exDualVarphi1RepairedFun_def (x : ℝ) : exDualVarphi1RepairedFun x =
    if 0 < x ∧ x ≤ 1 then (Real.sqrt (1 - x) : ℂ)
    else if 1 < x ∧ x ≤ 2 then (Real.sqrt (x - 1) : ℂ) else 0 := by rfl
@[simp, grind =] theorem exDualVarphi1RepairedFun_apply (x : ℝ) : exDualVarphi1RepairedFun x =
    if 0 < x ∧ x ≤ 1 then (Real.sqrt (1 - x) : ℂ)
    else if 1 < x ∧ x ≤ 2 then (Real.sqrt (x - 1) : ℂ) else 0 := by rfl

/-- `exDualVarphi1RepairedFun` belongs to `L²(ℝ, ℂ)`. -/
theorem memLp_exDualVarphi1RepairedFun : MemLp exDualVarphi1RepairedFun 2 volume := by
  refine memLp_unit_piecewise zero_le_one (fun x ↦ Real.sqrt (1 - x))
    (fun x ↦ Real.sqrt (x - 1)) (by fun_prop) (by fun_prop) (fun x hx ↦ ?_) (fun x hx ↦ ?_)
  · rw [abs_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_le_iff]
    exact ⟨zero_le_one, by linarith [hx.1]⟩
  · rw [abs_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_le_iff]
    exact ⟨zero_le_one, by linarith [hx.2]⟩

/-- `L²(ℝ, ℂ)` lift of `exDualVarphi1RepairedFun`. -/
def exDualVarphi1RepairedLp : Lp ℂ 2 (volume : Measure ℝ) :=
  memLp_exDualVarphi1RepairedFun.toLp exDualVarphi1RepairedFun
theorem exDualVarphi1RepairedLp_def :
    exDualVarphi1RepairedLp =
      memLp_exDualVarphi1RepairedFun.toLp exDualVarphi1RepairedFun := by rfl

/-- The repaired generator `exDualVarphi1RepairedLp` produces a `2`-tight frame at
`P = 1, Q = 0, q₀ = -1, p₀ = π`. -/
theorem isTightFrame_exDualVarphi1Repaired :
    InnerProductSpace.IsTightFrame ℂ
      (fun mn : ℤ × ℤ ↦ whAtom 1 0 (-1) Real.pi exDualVarphi1RepairedLp mn.1 mn.2) 2 := by
  rw [InnerProductSpace.isTightFrame_iff]
  refine isHilbertFrame_whAtom_unit_neg (fun x ↦ Real.sqrt (1 - x)) (fun x ↦ Real.sqrt (x - 1))
    memLp_exDualVarphi1RepairedFun (fun _ ↦ rfl) (by norm_num) le_rfl fun x hx ↦ ?_
  rw [Real.sq_sqrt (by linarith [hx.2]), Real.sq_sqrt (by linarith [hx.1])]
  exact ⟨by linarith, by linarith⟩

/-- Repaired second generator `φ₂` (`√x / 2` on `(0, 1]`, `√(3 - x) / 2` on `(1, 2]`) yielding a
Parseval frame. -/
def exDualVarphi2RepairedFun (x : ℝ) : ℂ :=
  if 0 < x ∧ x ≤ 1 then ((Real.sqrt x / 2 : ℝ) : ℂ)
  else if 1 < x ∧ x ≤ 2 then ((Real.sqrt (3 - x) / 2 : ℝ) : ℂ) else 0
theorem exDualVarphi2RepairedFun_def (x : ℝ) : exDualVarphi2RepairedFun x =
    if 0 < x ∧ x ≤ 1 then ((Real.sqrt x / 2 : ℝ) : ℂ)
    else if 1 < x ∧ x ≤ 2 then ((Real.sqrt (3 - x) / 2 : ℝ) : ℂ) else 0 := by rfl
@[simp, grind =] theorem exDualVarphi2RepairedFun_apply (x : ℝ) : exDualVarphi2RepairedFun x =
    if 0 < x ∧ x ≤ 1 then ((Real.sqrt x / 2 : ℝ) : ℂ)
    else if 1 < x ∧ x ≤ 2 then ((Real.sqrt (3 - x) / 2 : ℝ) : ℂ) else 0 := by rfl

/-- `exDualVarphi2RepairedFun` belongs to `L²(ℝ, ℂ)`. -/
theorem memLp_exDualVarphi2RepairedFun : MemLp exDualVarphi2RepairedFun 2 volume := by
  refine memLp_unit_piecewise zero_le_one (fun x ↦ Real.sqrt x / 2)
    (fun x ↦ Real.sqrt (3 - x) / 2) (by fun_prop) (by fun_prop) (fun x hx ↦ ?_) (fun x hx ↦ ?_)
  · rw [abs_of_nonneg (div_nonneg (Real.sqrt_nonneg _) (by norm_num))]
    have hs : Real.sqrt x ≤ 1 := Real.sqrt_le_iff.mpr ⟨zero_le_one, by linarith [hx.2]⟩
    linarith
  · rw [abs_of_nonneg (div_nonneg (Real.sqrt_nonneg _) (by norm_num))]
    have hs : Real.sqrt (3 - x) ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith [hx.1]⟩
    linarith

/-- `L²(ℝ, ℂ)` lift of `exDualVarphi2RepairedFun`. -/
def exDualVarphi2RepairedLp : Lp ℂ 2 (volume : Measure ℝ) :=
  memLp_exDualVarphi2RepairedFun.toLp exDualVarphi2RepairedFun
theorem exDualVarphi2RepairedLp_def :
    exDualVarphi2RepairedLp =
      memLp_exDualVarphi2RepairedFun.toLp exDualVarphi2RepairedFun := by rfl

/-- The repaired generator `exDualVarphi2RepairedLp` produces a Parseval (`1`-tight) frame at
`P = 1, Q = 0, q₀ = -1, p₀ = π`. -/
theorem isParsevalFrame_exDualVarphi2Repaired :
    InnerProductSpace.IsParsevalFrame ℂ
      (fun mn : ℤ × ℤ ↦ whAtom 1 0 (-1) Real.pi exDualVarphi2RepairedLp mn.1 mn.2) := by
  rw [InnerProductSpace.isParsevalFrame_iff]
  refine isHilbertFrame_whAtom_unit_neg (fun x ↦ Real.sqrt x / 2)
    (fun x ↦ Real.sqrt (3 - x) / 2) memLp_exDualVarphi2RepairedFun (fun _ ↦ rfl) zero_lt_one
    le_rfl fun x hx ↦ ?_
  rw [div_pow, div_pow, Real.sq_sqrt hx.1.le, Real.sq_sqrt (by linarith [hx.2])]
  exact ⟨by linarith, by linarith⟩

/-- The combined two-generator Weyl--Heisenberg family for `(exDualVarphi1RepairedLp,
exDualVarphi2RepairedLp)` is a `3`-tight frame for `L²(ℝ, ℂ)`. -/
theorem isTightFrame_exDual_combined :
    InnerProductSpace.IsTightFrame ℂ
      (whFamily 2 1 0 (fun _ ↦ -1) (fun _ ↦ Real.pi)
        ![exDualVarphi1RepairedLp, exDualVarphi2RepairedLp]) 3 := by
  rw [InnerProductSpace.isTightFrame_iff, isHilbertFrame_whFamily_iff]
  refine ⟨by norm_num, le_rfl, fun f ↦ ?_⟩
  have h1 := (InnerProductSpace.isHilbertFrame_iff.mp
    isTightFrame_exDualVarphi1Repaired.isHilbertFrame).2.2 f
  have h2 := (InnerProductSpace.isHilbertFrame_iff.mp
    (InnerProductSpace.isParsevalFrame_iff.mp isParsevalFrame_exDualVarphi2Repaired)).2.2 f
  refine ⟨fun l ↦ by fin_cases l <;> [exact h1.1; exact h2.1], ?_⟩
  have heq : (∑ l : Fin 2, ∑' mn : ℤ × ℤ, ‖⟪whAtom 1 0 (-1) Real.pi
      (![exDualVarphi1RepairedLp, exDualVarphi2RepairedLp] l) mn.1 mn.2, f⟫_ℂ‖ ^ 2) =
      3 * ‖f‖ ^ 2 := by
    rw [Fin.sum_univ_two]; dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    linarith [le_antisymm h1.2.2 h1.2.1, le_antisymm h2.2.2 h2.2.1]
  exact ⟨heq.ge, heq.le⟩

/-- Repaired first frame `φ` of Section 3, Example 3.5 indexed by all four quadrants via
`{ p : ℤ × ℤ // p.1 < 0 ∧ p.2 < 0 } ⊕ (Fin 2 × ℤ × ℤ)`. -/
def exDualPhi :
    { p : ℤ × ℤ // p.1 < 0 ∧ p.2 < 0 } ⊕ (Fin 2 × ℤ × ℤ) → Lp ℂ 2 (volume : Measure ℝ)
  | Sum.inl p => whAtom 1 0 (-1) Real.pi exDualVarphi1RepairedLp p.1.1 p.1.2
  | Sum.inr idx => (1 / 3 : ℂ) • whFamily 2 1 0 (fun _ ↦ -1) (fun _ ↦ Real.pi)
      ![exDualVarphi1RepairedLp, exDualVarphi2RepairedLp] idx
theorem exDualPhi_def : exDualPhi = fun idx ↦ match idx with
    | Sum.inl p => whAtom 1 0 (-1) Real.pi exDualVarphi1RepairedLp p.1.1 p.1.2
    | Sum.inr idx => (1 / 3 : ℂ) • whFamily 2 1 0 (fun _ ↦ -1) (fun _ ↦ Real.pi)
        ![exDualVarphi1RepairedLp, exDualVarphi2RepairedLp] idx := by rfl
@[simp, grind =] theorem exDualPhi_inl (p : { p : ℤ × ℤ // p.1 < 0 ∧ p.2 < 0 }) :
    exDualPhi (Sum.inl p) =
      whAtom 1 0 (-1) Real.pi exDualVarphi1RepairedLp p.1.1 p.1.2 := by rfl
@[simp, grind =] theorem exDualPhi_inr (idx : Fin 2 × ℤ × ℤ) : exDualPhi (Sum.inr idx) =
    (1 / 3 : ℂ) • whFamily 2 1 0 (fun _ ↦ -1) (fun _ ↦ Real.pi)
      ![exDualVarphi1RepairedLp, exDualVarphi2RepairedLp] idx := by rfl

/-- Repaired four-quadrant dual frame `ψ` of `exDualPhi`. -/
def exDualPsi :
    { p : ℤ × ℤ // p.1 < 0 ∧ p.2 < 0 } ⊕ (Fin 2 × ℤ × ℤ) → Lp ℂ 2 (volume : Measure ℝ)
  | Sum.inl p => (1 / 6 : ℂ) • whAtom 1 0 (-1) Real.pi exDualVarphi1RepairedLp p.1.1 p.1.2
  | Sum.inr (l, m, n) => if l = 0 then
      if m < 0 ∧ n < 0 then (1 / 2 : ℂ) • whAtom 1 0 (-1) Real.pi exDualVarphi1RepairedLp m n
      else whAtom 1 0 (-1) Real.pi exDualVarphi1RepairedLp m n
    else whAtom 1 0 (-1) Real.pi exDualVarphi2RepairedLp m n
theorem exDualPsi_def : exDualPsi = fun idx ↦ match idx with
    | Sum.inl p => (1 / 6 : ℂ) • whAtom 1 0 (-1) Real.pi exDualVarphi1RepairedLp p.1.1 p.1.2
    | Sum.inr (l, m, n) => if l = 0 then
        if m < 0 ∧ n < 0 then
          (1 / 2 : ℂ) • whAtom 1 0 (-1) Real.pi exDualVarphi1RepairedLp m n
        else whAtom 1 0 (-1) Real.pi exDualVarphi1RepairedLp m n
      else whAtom 1 0 (-1) Real.pi exDualVarphi2RepairedLp m n := by rfl
@[simp, grind =] theorem exDualPsi_inl (p : { p : ℤ × ℤ // p.1 < 0 ∧ p.2 < 0 }) :
    exDualPsi (Sum.inl p) =
      (1 / 6 : ℂ) • whAtom 1 0 (-1) Real.pi exDualVarphi1RepairedLp p.1.1 p.1.2 := by rfl
@[simp, grind =] theorem exDualPsi_inr_zero (m n : ℤ) : exDualPsi (Sum.inr (0, m, n)) =
    if m < 0 ∧ n < 0 then (1 / 2 : ℂ) • whAtom 1 0 (-1) Real.pi exDualVarphi1RepairedLp m n
    else whAtom 1 0 (-1) Real.pi exDualVarphi1RepairedLp m n := by simp [exDualPsi_def]
@[simp, grind =] theorem exDualPsi_inr_one (m n : ℤ) :
    exDualPsi (Sum.inr (1, m, n)) = whAtom 1 0 (-1) Real.pi exDualVarphi2RepairedLp m n := by
  simp [exDualPsi_def]

private lemma negQuad_exDualVarphi1_bounds (f : Lp ℂ 2 (volume : Measure ℝ)) :
    Summable (fun p : { p : ℤ × ℤ // p.1 < 0 ∧ p.2 < 0 } ↦
      ‖⟪whAtom 1 0 (-1) Real.pi exDualVarphi1RepairedLp p.1.1 p.1.2, f⟫_ℂ‖ ^ 2) ∧
    (∑' p : { p : ℤ × ℤ // p.1 < 0 ∧ p.2 < 0 },
      ‖⟪whAtom 1 0 (-1) Real.pi exDualVarphi1RepairedLp p.1.1 p.1.2, f⟫_ℂ‖ ^ 2) ≤ 2 * ‖f‖ ^ 2 := by
  have h1 := (InnerProductSpace.isHilbertFrame_iff.mp
    isTightFrame_exDualVarphi1Repaired.isHilbertFrame).2.2 f
  obtain ⟨hs, hle⟩ := summable_and_tsum_subtype_nonneg
    (P := fun p : ℤ × ℤ ↦ p.1 < 0 ∧ p.2 < 0) (fun _ ↦ sq_nonneg _) h1.1
  exact ⟨hs, hle.trans h1.2.2⟩

/-- `exDualPhi` is a `(1 / 3, 7 / 3)`-Hilbert frame for `L²(ℝ, ℂ)`. -/
theorem isHilbertFrame_exDualPhi :
    InnerProductSpace.IsHilbertFrame ℂ exDualPhi (1 / 3) (7 / 3) := by
  refine InnerProductSpace.isHilbertFrame_iff.mpr ⟨by norm_num, by norm_num, fun f ↦ ?_⟩
  obtain ⟨hinl_s, hinl_le⟩ := negQuad_exDualVarphi1_bounds f
  have hc_sum := (InnerProductSpace.isHilbertFrame_iff.mp
    isTightFrame_exDual_combined.isHilbertFrame).2.2 f
  have hinl : Summable fun p : { p : ℤ × ℤ // p.1 < 0 ∧ p.2 < 0 } ↦
      ‖⟪exDualPhi (Sum.inl p), f⟫_ℂ‖ ^ 2 := by simpa only [exDualPhi_inl] using hinl_s
  have hinr : Summable fun idx : Fin 2 × ℤ × ℤ ↦ ‖⟪exDualPhi (Sum.inr idx), f⟫_ℂ‖ ^ 2 :=
    (hc_sum.1.mul_left ((1 / 3 : ℝ) ^ 2)).congr fun idx ↦ by
      rw [exDualPhi_inr, ← norm_real_smul_inner_sq (1 / 3 : ℝ)]; push_cast; rfl
  have htsum_eq : (∑' idx, ‖⟪exDualPhi idx, f⟫_ℂ‖ ^ 2) =
      (∑' p : { p : ℤ × ℤ // p.1 < 0 ∧ p.2 < 0 },
        ‖⟪whAtom 1 0 (-1) Real.pi exDualVarphi1RepairedLp p.1.1 p.1.2, f⟫_ℂ‖ ^ 2) +
      (1 / 3 : ℝ) * ‖f‖ ^ 2 := by
    rw [hinl.tsum_sum hinr]; congr 1
    rw [show (∑' idx : Fin 2 × ℤ × ℤ, ‖⟪exDualPhi (Sum.inr idx), f⟫_ℂ‖ ^ 2) =
        (1 / 3 : ℝ) ^ 2 * ∑' idx : Fin 2 × ℤ × ℤ, ‖⟪whFamily 2 1 0 (fun _ ↦ -1) (fun _ ↦ Real.pi)
          ![exDualVarphi1RepairedLp, exDualVarphi2RepairedLp] idx, f⟫_ℂ‖ ^ 2 by
        rw [← tsum_mul_left]; refine tsum_congr fun idx ↦ ?_
        rw [exDualPhi_inr, ← norm_real_smul_inner_sq (1 / 3 : ℝ)]; push_cast; rfl,
      le_antisymm hc_sum.2.2 hc_sum.2.1]; ring
  have hinl_nn : 0 ≤ ∑' p : { p : ℤ × ℤ // p.1 < 0 ∧ p.2 < 0 },
      ‖⟪whAtom 1 0 (-1) Real.pi exDualVarphi1RepairedLp p.1.1 p.1.2, f⟫_ℂ‖ ^ 2 :=
    tsum_nonneg fun _ ↦ sq_nonneg _
  exact ⟨Summable.sum _ hinl hinr, by linarith, by linarith⟩

/-- `exDualPsi` is a `(1, 5)`-Hilbert frame for `L²(ℝ, ℂ)`. -/
theorem isHilbertFrame_exDualPsi :
    InnerProductSpace.IsHilbertFrame ℂ exDualPsi 1 5 := by
  refine InnerProductSpace.isHilbertFrame_iff.mpr ⟨zero_lt_one, by norm_num, fun f ↦ ?_⟩
  have h1_sum := (InnerProductSpace.isHilbertFrame_iff.mp
    isTightFrame_exDualVarphi1Repaired.isHilbertFrame).2.2 f
  have h2_sum := (InnerProductSpace.isHilbertFrame_iff.mp
    (InnerProductSpace.isParsevalFrame_iff.mp isParsevalFrame_exDualVarphi2Repaired)).2.2 f
  obtain ⟨hinl_base, hinl_base_le⟩ := negQuad_exDualVarphi1_bounds f
  have hinl : Summable fun p : { p : ℤ × ℤ // p.1 < 0 ∧ p.2 < 0 } ↦
      ‖⟪exDualPsi (Sum.inl p), f⟫_ℂ‖ ^ 2 :=
    (hinl_base.mul_left ((1 / 6 : ℝ) ^ 2)).congr fun p ↦ by
      rw [exDualPsi_inl, ← norm_real_smul_inner_sq (1 / 6 : ℝ)]; push_cast; rfl
  have hinr0 : Summable fun mn : ℤ × ℤ ↦ ‖⟪exDualPsi (Sum.inr (0, mn)), f⟫_ℂ‖ ^ 2 := by
    refine h1_sum.1.of_nonneg_of_le (fun _ ↦ sq_nonneg _) fun ⟨m, n⟩ ↦ ?_
    rw [exDualPsi_inr_zero]; split_ifs
    · rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, norm_real_smul_inner_sq]
      nlinarith [sq_nonneg ‖⟪whAtom 1 0 (-1) Real.pi exDualVarphi1RepairedLp m n, f⟫_ℂ‖]
    · exact le_rfl
  have hinr1 : Summable fun mn : ℤ × ℤ ↦ ‖⟪exDualPsi (Sum.inr (1, mn)), f⟫_ℂ‖ ^ 2 :=
    h2_sum.1.congr fun ⟨m, n⟩ ↦ by rw [exDualPsi_inr_one]
  have hinr : Summable fun idx : Fin 2 × ℤ × ℤ ↦ ‖⟪exDualPsi (Sum.inr idx), f⟫_ℂ‖ ^ 2 :=
    (summable_prod_of_nonneg (fun _ ↦ sq_nonneg _)).mpr ⟨fun l ↦ by
      fin_cases l <;> [exact hinr0; exact hinr1], Summable.of_finite⟩
  have htsum_eq : (∑' idx, ‖⟪exDualPsi idx, f⟫_ℂ‖ ^ 2) =
      (∑' p : { p : ℤ × ℤ // p.1 < 0 ∧ p.2 < 0 }, ‖⟪exDualPsi (Sum.inl p), f⟫_ℂ‖ ^ 2) +
      (∑' mn : ℤ × ℤ, ‖⟪exDualPsi (Sum.inr (0, mn)), f⟫_ℂ‖ ^ 2) +
      (∑' mn : ℤ × ℤ, ‖⟪exDualPsi (Sum.inr (1, mn)), f⟫_ℂ‖ ^ 2) := by
    rw [hinl.tsum_sum hinr, add_assoc]; congr 1
    rw [hinr.tsum_prod' (fun l ↦ by fin_cases l <;> [exact hinr0; exact hinr1]),
      tsum_fintype, Fin.sum_univ_two]
  have hinl_le : (∑' p : { p : ℤ × ℤ // p.1 < 0 ∧ p.2 < 0 },
      ‖⟪exDualPsi (Sum.inl p), f⟫_ℂ‖ ^ 2) ≤ 2 * ‖f‖ ^ 2 := by
    have hpt : ∀ p : { p : ℤ × ℤ // p.1 < 0 ∧ p.2 < 0 }, ‖⟪exDualPsi (Sum.inl p), f⟫_ℂ‖ ^ 2 ≤
        ‖⟪whAtom 1 0 (-1) Real.pi exDualVarphi1RepairedLp p.1.1 p.1.2, f⟫_ℂ‖ ^ 2 := fun p ↦ by
      rw [exDualPsi_inl, show (1 / 6 : ℂ) = ((1 / 6 : ℝ) : ℂ) by push_cast; rfl,
        norm_real_smul_inner_sq]
      nlinarith [sq_nonneg ‖⟪whAtom 1 0 (-1) Real.pi exDualVarphi1RepairedLp p.1.1 p.1.2, f⟫_ℂ‖]
    exact (hinl.tsum_le_tsum hpt hinl_base).trans hinl_base_le
  have hinr0_le : (∑' mn : ℤ × ℤ, ‖⟪exDualPsi (Sum.inr (0, mn)), f⟫_ℂ‖ ^ 2) ≤ 2 * ‖f‖ ^ 2 := by
    have hpt : ∀ mn : ℤ × ℤ, ‖⟪exDualPsi (Sum.inr (0, mn)), f⟫_ℂ‖ ^ 2 ≤
        ‖⟪whAtom 1 0 (-1) Real.pi exDualVarphi1RepairedLp mn.1 mn.2, f⟫_ℂ‖ ^ 2 := fun ⟨m, n⟩ ↦ by
      rw [exDualPsi_inr_zero]; split_ifs
      · rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, norm_real_smul_inner_sq]
        nlinarith [sq_nonneg ‖⟪whAtom 1 0 (-1) Real.pi exDualVarphi1RepairedLp m n, f⟫_ℂ‖]
      · exact le_rfl
    exact (hinr0.tsum_le_tsum hpt h1_sum.1).trans h1_sum.2.2
  have hinr1_eq : (∑' mn : ℤ × ℤ, ‖⟪exDualPsi (Sum.inr (1, mn)), f⟫_ℂ‖ ^ 2) = 1 * ‖f‖ ^ 2 := by
    have heq : (∑' mn : ℤ × ℤ, ‖⟪exDualPsi (Sum.inr (1, mn)), f⟫_ℂ‖ ^ 2) =
        ∑' mn : ℤ × ℤ, ‖⟪whAtom 1 0 (-1) Real.pi exDualVarphi2RepairedLp mn.1 mn.2, f⟫_ℂ‖ ^ 2 :=
      tsum_congr fun ⟨m, n⟩ ↦ by rw [exDualPsi_inr_one]
    rw [heq]; exact le_antisymm h2_sum.2.2 h2_sum.2.1
  have hinl_nn : 0 ≤ ∑' p : { p : ℤ × ℤ // p.1 < 0 ∧ p.2 < 0 },
      ‖⟪exDualPsi (Sum.inl p), f⟫_ℂ‖ ^ 2 := tsum_nonneg fun _ ↦ sq_nonneg _
  have hinr0_nn : 0 ≤ ∑' mn : ℤ × ℤ, ‖⟪exDualPsi (Sum.inr (0, mn)), f⟫_ℂ‖ ^ 2 :=
    tsum_nonneg fun _ ↦ sq_nonneg _
  exact ⟨Summable.sum _ hinl hinr, by linarith, by linarith⟩

/-- `(exDualPhi, exDualPsi)` is a dual frame pair on `L²(ℝ, ℂ)`. -/
theorem isDualFrame_exDualPhi_exDualPsi : IsDualFrame ℂ exDualPhi exDualPsi := by
  refine isDualFrame_of_hasBounds_and_hasSum_or
    isHilbertFrame_exDualPhi isHilbertFrame_exDualPsi (Or.inl fun f ↦ ?_)
  have h1 := isTightFrame_exDualVarphi1Repaired.hasSum_inner_smul_eq f
  have h2 : HasSum (fun mn : ℤ × ℤ ↦
      ⟪whAtom 1 0 (-1) Real.pi exDualVarphi2RepairedLp mn.1 mn.2, f⟫_ℂ •
        whAtom 1 0 (-1) Real.pi exDualVarphi2RepairedLp mn.1 mn.2) f := by
    simpa using isParsevalFrame_exDualVarphi2Repaired.hasSum_inner_smul f
  let T₁ : ℤ × ℤ → Lp ℂ 2 (volume : Measure ℝ) := fun mn ↦
    ⟪whAtom 1 0 (-1) Real.pi exDualVarphi1RepairedLp mn.1 mn.2, f⟫_ℂ •
      whAtom 1 0 (-1) Real.pi exDualVarphi1RepairedLp mn.1 mn.2
  let P : ℤ × ℤ → Prop := fun p ↦ p.1 < 0 ∧ p.2 < 0
  let s : Set (ℤ × ℤ) := { p | P p }
  let e_sub : Subtype P ≃ s :=
    { toFun := fun p ↦ ⟨p.1, p.2⟩, invFun := fun p ↦ ⟨p.1, p.2⟩,
      left_inv := fun ⟨_, _⟩ ↦ rfl, right_inv := fun ⟨_, _⟩ ↦ rfl }
  have hT₁_sub : Summable fun p : Subtype P ↦ (1 / 6 : ℂ) • T₁ p.1 :=
    (h1.summable.const_smul (1 / 6 : ℂ)).subtype P
  set S : Lp ℂ 2 (volume : Measure ℝ) := ∑' p : Subtype P, (1 / 6 : ℂ) • T₁ p.1
  have hinl : HasSum (fun p : Subtype P ↦
      ⟪exDualPhi (Sum.inl p), f⟫_ℂ • exDualPsi (Sum.inl p)) S :=
    hT₁_sub.hasSum.congr_fun fun p ↦ by rw [exDualPhi_inl, exDualPsi_inl, smul_comm]
  have hB_ind : HasSum (fun mn : ℤ × ℤ ↦
      if mn.1 < 0 ∧ mn.2 < 0 then (1 / 6 : ℂ) • T₁ mn else 0) S :=
    ((hasSum_subtype_iff_indicator (s := s) (f := fun mn ↦ (1 / 6 : ℂ) • T₁ mn)).mp
      ((e_sub.hasSum_iff).mp hT₁_sub.hasSum)).congr_fun fun ⟨m, n⟩ ↦ by
        simp [s, P, Set.indicator_apply]
  have hstar : (starRingEnd ℂ) (1 / 3 : ℂ) = 1 / 3 := by rw [map_div₀, map_one, map_ofNat]
  have hinr0 : HasSum (fun mn : ℤ × ℤ ↦
      ⟪exDualPhi (Sum.inr (0, mn)), f⟫_ℂ • exDualPsi (Sum.inr (0, mn)))
      ((1 / 3 : ℂ) • ((2 : ℂ) • f) - S) := by
    refine ((h1.const_smul (1 / 3 : ℂ)).sub hB_ind).congr_fun fun ⟨m, n⟩ ↦ ?_
    rw [exDualPhi_inr, exDualPsi_inr_zero, whFamily_apply]
    dsimp only [Matrix.cons_val_zero]; rw [inner_smul_left, hstar]
    split_ifs with hmn
    · rw [smul_smul, smul_smul, show (1 / 3 : ℂ) *
          ⟪whAtom 1 0 (-1) Real.pi exDualVarphi1RepairedLp m n, f⟫_ℂ * (1 / 2 : ℂ) =
          (1 / 3 - 1 / 6) * ⟪whAtom 1 0 (-1) Real.pi exDualVarphi1RepairedLp m n, f⟫_ℂ by ring,
        sub_mul, sub_smul, ← smul_smul, ← smul_smul]
    · rw [smul_smul, sub_zero]
  have hinr1 : HasSum (fun mn : ℤ × ℤ ↦
      ⟪exDualPhi (Sum.inr (1, mn)), f⟫_ℂ • exDualPsi (Sum.inr (1, mn))) ((1 / 3 : ℂ) • f) := by
    refine (h2.const_smul (1 / 3 : ℂ)).congr_fun fun ⟨m, n⟩ ↦ ?_
    rw [exDualPhi_inr, exDualPsi_inr_one, whFamily_apply]
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero]; rw [inner_smul_left, hstar, smul_smul]
  have hinr : HasSum (fun idx : Fin 2 × ℤ × ℤ ↦
      ⟪exDualPhi (Sum.inr idx), f⟫_ℂ • exDualPsi (Sum.inr idx))
      (((1 / 3 : ℂ) • ((2 : ℂ) • f) - S) + (1 / 3 : ℂ) • f) :=
    ({ toFun := Sum.elim (fun mn ↦ (0, mn)) (fun mn ↦ (1, mn))
       invFun := fun idx ↦ if idx.1 = 0 then Sum.inl idx.2 else Sum.inr idx.2
       left_inv := fun x ↦ by rcases x with mn | mn <;> simp
       right_inv := fun ⟨l, mn⟩ ↦ by fin_cases l <;> simp } :
      (ℤ × ℤ) ⊕ (ℤ × ℤ) ≃ Fin 2 × ℤ × ℤ).hasSum_iff.mp (hinr0.sum hinr1)
  have hsum_f : S + (((1 / 3 : ℂ) • ((2 : ℂ) • f) - S) + (1 / 3 : ℂ) • f) = f := by
    calc S + (((1 / 3 : ℂ) • ((2 : ℂ) • f) - S) + (1 / 3 : ℂ) • f)
        = (S - S) + ((1 / 3 : ℂ) * 2 + 1 / 3) • f := by rw [smul_smul, add_smul]; abel
      _ = f := by norm_num
  have htot : HasSum (fun idx ↦ ⟪exDualPhi idx, f⟫_ℂ • exDualPsi idx)
      (S + (((1 / 3 : ℂ) • ((2 : ℂ) • f) - S) + (1 / 3 : ℂ) • f)) := HasSum.sum hinl hinr
  rwa [hsum_f] at htot

/-- The sum `exDualPhi + exDualPsi` is a `(10 / 3, 28 / 3)`-Hilbert frame for `L²(ℝ, ℂ)`. -/
theorem isHilbertFrame_exDual_add :
    InnerProductSpace.IsHilbertFrame ℂ (fun idx ↦ exDualPhi idx + exDualPsi idx)
      (10 / 3) (28 / 3) := by
  have h := isHilbertFrame_add_of_isDualFrame
    isHilbertFrame_exDualPhi isHilbertFrame_exDualPsi isDualFrame_exDualPhi_exDualPsi
  rw [show (1 / 3 : ℝ) + 1 + 2 = 10 / 3 by norm_num,
    show (7 / 3 : ℝ) + 5 + 2 = 28 / 3 by norm_num] at h
  exact h

/-- Literal printed second family from Section 3, Example 3.5, omitting the mixed-sign
quadrants `(m < 0 ∧ 0 ≤ n) ∨ (0 ≤ m ∧ n < 0)` on the `l = 0` sheet. -/
def exDualPsiOmitted :
    { p : ℤ × ℤ // p.1 < 0 ∧ p.2 < 0 } ⊕ (Fin 2 × ℤ × ℤ) → Lp ℂ 2 (volume : Measure ℝ)
  | Sum.inl p => (1 / 6 : ℂ) • whAtom 1 0 (-1) Real.pi exDualVarphi1RepairedLp p.1.1 p.1.2
  | Sum.inr (l, m, n) => if l = 0 then
      if m < 0 ∧ n < 0 then
        (1 / 2 : ℂ) • whAtom 1 0 (-1) Real.pi exDualVarphi1RepairedLp m n
      else if 0 ≤ m ∧ 0 ≤ n then whAtom 1 0 (-1) Real.pi exDualVarphi1RepairedLp m n
      else 0
    else whAtom 1 0 (-1) Real.pi exDualVarphi2RepairedLp m n

theorem exDualPsiOmitted_def : exDualPsiOmitted = fun idx ↦ match idx with
    | Sum.inl p => (1 / 6 : ℂ) • whAtom 1 0 (-1) Real.pi exDualVarphi1RepairedLp p.1.1 p.1.2
    | Sum.inr (l, m, n) => if l = 0 then
        if m < 0 ∧ n < 0 then
          (1 / 2 : ℂ) • whAtom 1 0 (-1) Real.pi exDualVarphi1RepairedLp m n
        else if 0 ≤ m ∧ 0 ≤ n then whAtom 1 0 (-1) Real.pi exDualVarphi1RepairedLp m n
        else 0
      else whAtom 1 0 (-1) Real.pi exDualVarphi2RepairedLp m n := by rfl

@[simp, grind =] theorem exDualPsiOmitted_inl (p : { p : ℤ × ℤ // p.1 < 0 ∧ p.2 < 0 }) :
    exDualPsiOmitted (Sum.inl p) =
      (1 / 6 : ℂ) • whAtom 1 0 (-1) Real.pi exDualVarphi1RepairedLp p.1.1 p.1.2 := by rfl

@[simp, grind =] theorem exDualPsiOmitted_inr_zero (m n : ℤ) :
    exDualPsiOmitted (Sum.inr (0, m, n)) =
      if m < 0 ∧ n < 0 then
        (1 / 2 : ℂ) • whAtom 1 0 (-1) Real.pi exDualVarphi1RepairedLp m n
      else if 0 ≤ m ∧ 0 ≤ n then whAtom 1 0 (-1) Real.pi exDualVarphi1RepairedLp m n
      else 0 := by simp [exDualPsiOmitted_def]

@[simp, grind =] theorem exDualPsiOmitted_inr_one (m n : ℤ) :
    exDualPsiOmitted (Sum.inr (1, m, n)) =
      whAtom 1 0 (-1) Real.pi exDualVarphi2RepairedLp m n := by
  simp [exDualPsiOmitted_def]

/-- `exDualPsiOmitted` forms a `(1, 5)`-Hilbert frame for `L²(ℝ, ℂ)`. -/
theorem isHilbertFrame_exDualPsiOmitted :
    InnerProductSpace.IsHilbertFrame ℂ exDualPsiOmitted 1 5 := by
  refine InnerProductSpace.isHilbertFrame_iff.mpr ⟨zero_lt_one, by norm_num, fun f ↦ ?_⟩
  have hpsi := (InnerProductSpace.isHilbertFrame_iff.mp isHilbertFrame_exDualPsi).2.2 f
  have h2_sum := (InnerProductSpace.isHilbertFrame_iff.mp
    (InnerProductSpace.isParsevalFrame_iff.mp isParsevalFrame_exDualVarphi2Repaired)).2.2 f
  have hle_pt : ∀ idx, ‖⟪exDualPsiOmitted idx, f⟫_ℂ‖ ^ 2 ≤ ‖⟪exDualPsi idx, f⟫_ℂ‖ ^ 2 := by
    intro idx
    rcases idx with p | ⟨l, m, n⟩
    · simp only [exDualPsiOmitted_inl, exDualPsi_inl, le_rfl]
    · fin_cases l
      · change ‖⟪exDualPsiOmitted (Sum.inr (0, m, n)), f⟫_ℂ‖ ^ 2 ≤
          ‖⟪exDualPsi (Sum.inr (0, m, n)), f⟫_ℂ‖ ^ 2
        simp only [exDualPsiOmitted_inr_zero, exDualPsi_inr_zero]
        split_ifs
        · exact le_rfl
        · exact le_rfl
        · rw [inner_zero_left, norm_zero, zero_pow two_ne_zero]
          exact sq_nonneg _
      · change ‖⟪exDualPsiOmitted (Sum.inr (1, m, n)), f⟫_ℂ‖ ^ 2 ≤
          ‖⟪exDualPsi (Sum.inr (1, m, n)), f⟫_ℂ‖ ^ 2
        simp only [exDualPsiOmitted_inr_one, exDualPsi_inr_one, le_rfl]
  have hsum : Summable fun idx ↦ ‖⟪exDualPsiOmitted idx, f⟫_ℂ‖ ^ 2 :=
    hpsi.1.of_nonneg_of_le (fun _ ↦ sq_nonneg _) hle_pt
  have hupper : (∑' idx, ‖⟪exDualPsiOmitted idx, f⟫_ℂ‖ ^ 2) ≤ 5 * ‖f‖ ^ 2 :=
    (hsum.tsum_le_tsum hle_pt hpsi.1).trans hpsi.2.2
  have hinr : Summable fun idx : Fin 2 × ℤ × ℤ ↦
      ‖⟪exDualPsiOmitted (Sum.inr idx), f⟫_ℂ‖ ^ 2 :=
    hsum.comp_injective Sum.inr_injective
  have hinr1 : Summable fun mn : ℤ × ℤ ↦
      ‖⟪exDualPsiOmitted (Sum.inr (1, mn)), f⟫_ℂ‖ ^ 2 :=
    hinr.comp_injective fun _ _ h ↦ by simpa using h
  have h1_le : 1 * ‖f‖ ^ 2 ≤
      ∑' mn : ℤ × ℤ, ‖⟪exDualPsiOmitted (Sum.inr (1, mn)), f⟫_ℂ‖ ^ 2 := by
    have heq : (∑' mn : ℤ × ℤ, ‖⟪exDualPsiOmitted (Sum.inr (1, mn)), f⟫_ℂ‖ ^ 2) =
        ∑' mn : ℤ × ℤ, ‖⟪whAtom 1 0 (-1) Real.pi exDualVarphi2RepairedLp mn.1 mn.2, f⟫_ℂ‖ ^ 2 :=
      tsum_congr fun ⟨m, n⟩ ↦ by rw [exDualPsiOmitted_inr_one]
    rw [heq]
    exact h2_sum.2.1
  have hsub1 : (∑' mn : ℤ × ℤ, ‖⟪exDualPsiOmitted (Sum.inr (1, mn)), f⟫_ℂ‖ ^ 2) ≤
      ∑' idx : Fin 2 × ℤ × ℤ, ‖⟪exDualPsiOmitted (Sum.inr idx), f⟫_ℂ‖ ^ 2 :=
    hinr1.tsum_le_of_sum_le fun s ↦ by
      have hinj : Function.Injective (fun mn : ℤ × ℤ ↦ ((1 : Fin 2), mn)) :=
        fun _ _ h ↦ by simpa using h
      simpa [Finset.sum_map] using
        hinr.sum_le_tsum (s.map ⟨fun mn ↦ ((1 : Fin 2), mn), hinj⟩) fun _ _ ↦ sq_nonneg _
  have hsub2 : (∑' idx : Fin 2 × ℤ × ℤ, ‖⟪exDualPsiOmitted (Sum.inr idx), f⟫_ℂ‖ ^ 2) ≤
      ∑' idx, ‖⟪exDualPsiOmitted idx, f⟫_ℂ‖ ^ 2 := by
    have hinl : Summable fun p : { p : ℤ × ℤ // p.1 < 0 ∧ p.2 < 0 } ↦
        ‖⟪exDualPsiOmitted (Sum.inl p), f⟫_ℂ‖ ^ 2 :=
      hsum.comp_injective Sum.inl_injective
    rw [hinl.tsum_sum hinr]
    exact le_add_of_nonneg_left (tsum_nonneg fun _ ↦ sq_nonneg _)
  exact ⟨hsum, h1_le.trans (hsub1.trans hsub2), hupper⟩

private lemma exDualVarphi1RepairedLp_ne_zero : exDualVarphi1RepairedLp ≠ 0 := by
  intro h0
  have hz : ∀ mn : ℤ × ℤ,
      whAtom 1 0 (-1) Real.pi exDualVarphi1RepairedLp mn.1 mn.2 = 0 := fun mn ↦ by
    rw [whAtom_def, h0, map_zero]
  have : Nontrivial (Lp ℂ 2 (volume : Measure ℝ)) := nontrivial_L2_real
  obtain ⟨x, hx0⟩ := exists_ne (0 : Lp ℂ 2 (volume : Measure ℝ))
  exact hx0 (isTightFrame_exDualVarphi1Repaired.isHilbertFrame.eq_zero_of_forall_inner_eq_zero
    fun mn ↦ by rw [hz mn, inner_zero_left])

/-- The literal printed family `exDualPsiOmitted` (omitting mixed-sign quadrants `(m < 0 ∧ 0 ≤ n)`
and `(0 ≤ m ∧ n < 0)`) fails dual reconstruction with `exDualPhi` on `L²(ℝ, ℂ)`. -/
theorem not_hasSum_exDualPhi_exDualPsiOmitted :
    ¬ ∀ f : Lp ℂ 2 (volume : Measure ℝ),
      HasSum (fun idx ↦ ⟪exDualPhi idx, f⟫_ℂ • exDualPsiOmitted idx) f := by
  intro hrec
  let f₀ : Lp ℂ 2 (volume : Measure ℝ) :=
    whAtom 1 0 (-1) Real.pi exDualVarphi1RepairedLp (-1) 0
  have hf₀_ne : f₀ ≠ 0 := fun h0 ↦ exDualVarphi1RepairedLp_ne_zero <|
    (weylRepₗᵢ 1 0 (weylDiscreteElt (-1) Real.pi (-1) 0)).injective (by
      rw [map_zero, ← whAtom_def]
      exact h0)
  have h1 := isDualFrame_exDualPhi_exDualPsi.hasSum_right f₀
  have h2 := hrec f₀
  have hdiff : HasSum (fun idx ↦ ⟪exDualPhi idx, f₀⟫_ℂ • (exDualPsi idx - exDualPsiOmitted idx))
      (0 : Lp ℂ 2 (volume : Measure ℝ)) := by
    simpa only [smul_sub, sub_self] using h1.sub h2
  have hinner : HasSum (fun idx ↦
      RCLike.re ⟪f₀, ⟪exDualPhi idx, f₀⟫_ℂ • (exDualPsi idx - exDualPsiOmitted idx)⟫_ℂ) 0 := by
    simpa only [RCLike.reCLM_apply, innerSL_apply_apply, map_zero] using
      RCLike.reCLM.hasSum ((innerSL ℂ f₀).hasSum hdiff)
  have hre_eq : ∀ idx,
      RCLike.re ⟪f₀, ⟪exDualPhi idx, f₀⟫_ℂ • (exDualPsi idx - exDualPsiOmitted idx)⟫_ℂ =
        match idx with
        | Sum.inl _ => 0
        | Sum.inr (l, m, n) =>
          if l = 0 ∧ ¬ (m < 0 ∧ n < 0) ∧ ¬ (0 ≤ m ∧ 0 ≤ n) then
            (1 / 3 : ℝ) * ‖⟪whAtom 1 0 (-1) Real.pi exDualVarphi1RepairedLp m n, f₀⟫_ℂ‖ ^ 2
          else 0 := fun idx ↦ by
    rcases idx with p | ⟨l, m, n⟩
    · simp only [exDualPsi_inl, exDualPsiOmitted_inl, sub_self, smul_zero, inner_zero_right,
        map_zero]
    · fin_cases l
      · change RCLike.re ⟪f₀, ⟪exDualPhi (Sum.inr (0, m, n)), f₀⟫_ℂ •
            (exDualPsi (Sum.inr (0, m, n)) - exDualPsiOmitted (Sum.inr (0, m, n)))⟫_ℂ =
          if (0 : Fin 2) = 0 ∧ ¬ (m < 0 ∧ n < 0) ∧ ¬ (0 ≤ m ∧ 0 ≤ n) then
            (1 / 3 : ℝ) * ‖⟪whAtom 1 0 (-1) Real.pi exDualVarphi1RepairedLp m n, f₀⟫_ℂ‖ ^ 2
          else 0
        simp only [true_and, exDualPhi_inr, whFamily_apply, Matrix.cons_val_zero,
          exDualPsi_inr_zero, exDualPsiOmitted_inr_zero]
        by_cases hneg : m < 0 ∧ n < 0
        · simp [hneg]
        · by_cases hpos : 0 ≤ m ∧ 0 ≤ n
          · simp [hneg, hpos]
          · simp only [hneg, hpos, ↓reduceIte, sub_zero, not_false_eq_true, and_self]
            rw [show (1 / 3 : ℂ) = ((1 / 3 : ℝ) : ℂ) by norm_num, inner_smul_left,
              Complex.conj_ofReal, inner_smul_right, mul_assoc, ← inner_conj_symm f₀,
              RCLike.re_eq_complex_re, Complex.mul_conj', ← Complex.ofReal_pow,
              ← Complex.ofReal_mul, Complex.ofReal_re]
      · change RCLike.re ⟪f₀, ⟪exDualPhi (Sum.inr (1, m, n)), f₀⟫_ℂ •
            (exDualPsi (Sum.inr (1, m, n)) - exDualPsiOmitted (Sum.inr (1, m, n)))⟫_ℂ =
          if (1 : Fin 2) = 0 ∧ ¬ (m < 0 ∧ n < 0) ∧ ¬ (0 ≤ m ∧ 0 ≤ n) then
            (1 / 3 : ℝ) * ‖⟪whAtom 1 0 (-1) Real.pi exDualVarphi1RepairedLp m n, f₀⟫_ℂ‖ ^ 2
          else 0
        simp [exDualPsi_inr_one, exDualPsiOmitted_inr_one]
  have hnonneg : ∀ idx,
      0 ≤ RCLike.re ⟪f₀, ⟪exDualPhi idx, f₀⟫_ℂ • (exDualPsi idx - exDualPsiOmitted idx)⟫_ℂ :=
    fun idx ↦ by
      rw [hre_eq idx]
      rcases idx with _ | ⟨l, m, n⟩
      · exact le_rfl
      · dsimp only
        split_ifs <;> positivity
  have hle0 := le_hasSum hinner (Sum.inr (0, -1, 0)) fun idx _ ↦ hnonneg idx
  have hval := hre_eq (Sum.inr (0, -1, 0))
  simp only [show ¬ ((-1 : ℤ) < 0 ∧ (0 : ℤ) < 0) by omega,
    show ¬ ((0 : ℤ) ≤ -1 ∧ (0 : ℤ) ≤ 0) by omega, not_false_eq_true, and_self, ↓reduceIte] at hval
  rw [hval] at hle0
  change (1 / 3 : ℝ) * ‖⟪f₀, f₀⟫_ℂ‖ ^ 2 ≤ 0 at hle0
  rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal,
    abs_of_nonneg (norm_nonneg _)] at hle0
  have hf₀_sq0 : ‖f₀‖ ^ 2 = 0 := by nlinarith [sq_nonneg (‖f₀‖ ^ 2)]
  exact hf₀_ne (norm_eq_zero.mp (sq_eq_zero_iff.mp hf₀_sq0))

/-- The transposed reconstruction series `∑' idx, ⟪exDualPsiOmitted idx, f⟫_ℂ • exDualPhi idx = f`
also fails on `L²(ℝ, ℂ)`. -/
theorem not_hasSum_exDualPsiOmitted_exDualPhi :
    ¬ ∀ f : Lp ℂ 2 (volume : Measure ℝ),
      HasSum (fun idx ↦ ⟪exDualPsiOmitted idx, f⟫_ℂ • exDualPhi idx) f := fun hrec ↦
  not_hasSum_exDualPhi_exDualPsiOmitted
    ((InnerProductSpace.hasSum_inner_smul_eq_iff_adjoint
      isHilbertFrame_exDualPsiOmitted.isBesselFamily
      isHilbertFrame_exDualPhi.isBesselFamily).mp hrec)

/-- Counterexample showing that omitting the mixed-sign quadrants `(m < 0 ∧ 0 ≤ n)` and
`(0 ≤ m ∧ n < 0)` as in the literal text of Section 3, Example 3.5 fails to produce a dual
frame of `exDualPhi`. -/
theorem not_isDualFrame_exDualPsiOmitted :
    ¬ IsDualFrame ℂ exDualPhi exDualPsiOmitted :=
  fun hd ↦ not_hasSum_exDualPhi_exDualPsiOmitted hd.hasSum_right

/-! ### Example `\label{operexa1}`: Sums of Images under Bounded Linear Operators -/

/-- Second generator `ψ` of Section 3, Examples 3.8 and 3.10. -/
def exOperPsiFun (x : ℝ) : ℂ :=
  if 0 < x ∧ x ≤ 1 then ((Real.sqrt 2 * x : ℝ) : ℂ)
  else if 1 < x ∧ x ≤ 2 then ((Real.sqrt 2 * x - 2 * Real.sqrt 2 : ℝ) : ℂ) else 0
theorem exOperPsiFun_def (x : ℝ) : exOperPsiFun x =
    if 0 < x ∧ x ≤ 1 then ((Real.sqrt 2 * x : ℝ) : ℂ)
    else if 1 < x ∧ x ≤ 2 then ((Real.sqrt 2 * x - 2 * Real.sqrt 2 : ℝ) : ℂ) else 0 := by rfl
@[simp, grind =] theorem exOperPsiFun_apply (x : ℝ) : exOperPsiFun x =
    if 0 < x ∧ x ≤ 1 then ((Real.sqrt 2 * x : ℝ) : ℂ)
    else if 1 < x ∧ x ≤ 2 then ((Real.sqrt 2 * x - 2 * Real.sqrt 2 : ℝ) : ℂ) else 0 := by rfl

/-- `exOperPsiFun` belongs to `L²(ℝ, ℂ)`. -/
theorem memLp_exOperPsiFun : MemLp exOperPsiFun 2 volume := by
  refine memLp_unit_piecewise (M := 2) (by norm_num) (fun x ↦ Real.sqrt 2 * x)
    (fun x ↦ Real.sqrt 2 * x - 2 * Real.sqrt 2) (by fun_prop) (by fun_prop)
    (fun x hx ↦ ?_) (fun x hx ↦ ?_)
  · have hs2 : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    rw [abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) hx.1.le)]
    nlinarith [hx.2, Real.sqrt_nonneg 2]
  · have hs2 : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    rw [abs_le]
    exact ⟨by nlinarith [hx.1, Real.sqrt_nonneg 2], by nlinarith [hx.2, Real.sqrt_nonneg 2]⟩

/-- `L²(ℝ, ℂ)` lift of `exOperPsiFun`. -/
def exOperPsiLp : Lp ℂ 2 (volume : Measure ℝ) := memLp_exOperPsiFun.toLp exOperPsiFun
theorem exOperPsiLp_def : exOperPsiLp = memLp_exOperPsiFun.toLp exOperPsiFun := by rfl

/-- Sharp frame bounds `(2, 4)` for `exOperPsiLp` at `P = 1, Q = 0, q₀ = 1, p₀ = π`. -/
theorem isHilbertFrame_exOperPsi :
    InnerProductSpace.IsHilbertFrame ℂ
      (fun mn : ℤ × ℤ ↦ whAtom 1 0 1 Real.pi exOperPsiLp mn.1 mn.2) 2 4 := by
  refine isHilbertFrame_whAtom_real_piecewise (fun x ↦ Real.sqrt 2 * x)
    (fun x ↦ Real.sqrt 2 * x - 2 * Real.sqrt 2) (a := 1) (b := 2) zero_lt_one (by norm_num)
    (by norm_num) abs_one_pi_div_two_pi memLp_exOperPsiFun (fun _ ↦ rfl) (by norm_num) (by norm_num)
    fun x hx ↦ ?_
  rw [show Real.sqrt 2 * (x + 1) - 2 * Real.sqrt 2 = Real.sqrt 2 * (x - 1) by ring,
    mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]
  exact ⟨by nlinarith [sq_nonneg (x - 1 / 2)], by nlinarith [hx.1, hx.2]⟩

/-- Counterexample showing `exOperPsiLp` is not a `4`-tight frame (evaluated on `1_{(1/4, 3/4]}`,
where `8(x - 1/2)² + 2 ≤ 5/2 < 4`). -/
theorem not_isTightFrame_exOperPsi_four :
    ¬ InnerProductSpace.IsTightFrame ℂ
      (fun mn : ℤ × ℤ ↦ whAtom 1 0 1 Real.pi exOperPsiLp mn.1 mn.2) 4 := by
  rw [InnerProductSpace.isTightFrame_iff]
  refine not_isHilbertFrame_whAtom_real_piecewise (fun x ↦ Real.sqrt 2 * x)
    (fun x ↦ Real.sqrt 2 * x - 2 * Real.sqrt 2) (a := 1) (b := 2) (c := 1 / 4) (d := 3 / 4)
    (M := 5 / 2) zero_lt_one (by norm_num) (by norm_num) abs_one_pi_div_two_pi memLp_exOperPsiFun
    (fun _ ↦ rfl) (by norm_num) (by norm_num) (by norm_num) (fun x hx ↦ ?_) (by norm_num)
  rw [show Real.sqrt 2 * (x + 1) - 2 * Real.sqrt 2 = Real.sqrt 2 * (x - 1) by ring,
    mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]
  nlinarith [hx.1, hx.2]

private lemma opNorm_real_smul_one_L2 {c : ℂ} {r : ℝ} (hc : c = (r : ℂ)) (hr : 0 ≤ r) :
    ‖c • (1 : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ))‖ = r := by
  have hnt := nontrivial_L2_real
  have hid : (1 : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ)) =
      ContinuousLinearMap.id ℂ _ := rfl
  rw [hc, norm_smul, hid, ContinuousLinearMap.norm_id, mul_one, Complex.norm_real,
    Real.norm_of_nonneg hr]

/-- With the true frame bounds `(12, 24)` for `exFinitePhi1Lp` and `(2, 4)` for `exOperPsiLp`,
the printed scaling `Θ₁ = (1/4) • 1, Θ₂ = 1` violates the operator-sum condition
(`11 / 4 < 2 √6`). -/
theorem not_cond_operexa1_actual_bounds :
    let Θ₁ : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) := (1 / 4 : ℂ) • 1
    let Θ₂ : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) := 1
    ¬ (2 * Real.sqrt (24 * 4) * ‖Θ₁‖ * ‖Θ₂‖ < 12 * (1 / 4 : ℝ) ^ 2 + 2 * (1 : ℝ) ^ 2) := by
  intro Θ₁ Θ₂
  have h1 : ‖Θ₁‖ = 1 / 4 := opNorm_real_smul_one_L2 (by push_cast; rfl) (by norm_num)
  have h2 : ‖Θ₂‖ = 1 := by
    dsimp only [Θ₂]; rw [← one_smul ℂ (1 : Lp ℂ 2 volume →L[ℂ] Lp ℂ 2 volume)]
    exact opNorm_real_smul_one_L2 (by push_cast; rfl) zero_le_one
  rw [h1, h2, sqrt_ninety_six]
  have hlt : 11 / 4 < 2 * Real.sqrt 6 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 11 / 4), mul_sqrt_six_eq (by norm_num)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith

/-- Repaired operator-weighted sum in Section 3, Example 3.8 with `Θ₁ = (1/16) • 1, Θ₂ = 1`
for `exFinitePhi1Lp` `(12, 24)` and `exOperPsiLp` `(2, 4)`. -/
theorem isHilbertFrame_exOper_repaired_sum :
    let Θ₁ : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) := (1 / 16 : ℂ) • 1
    let Θ₂ : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) := 1
    InnerProductSpace.IsHilbertFrame ℂ
      (fun mn : ℤ × ℤ ↦
        Θ₁ (whAtom 1 0 (-1) Real.pi exFinitePhi1Lp mn.1 mn.2) +
          Θ₂ (whAtom 1 0 1 Real.pi exOperPsiLp mn.1 mn.2))
      (131 / 64 - Real.sqrt 6 / 2) ((Real.sqrt 6 / 8 + 2) ^ 2) := by
  intro Θ₁ Θ₂; have hnt := nontrivial_L2_real
  have h1 : ‖Θ₁‖ = 1 / 16 := opNorm_real_smul_one_L2 (by push_cast; rfl) (by norm_num)
  have h2 : ‖Θ₂‖ = 1 := by
    dsimp only [Θ₂]; rw [← one_smul ℂ (1 : Lp ℂ 2 volume →L[ℂ] Lp ℂ 2 volume)]
    exact opNorm_real_smul_one_L2 (by push_cast; rfl) zero_le_one
  have hadj1 : ∀ x : Lp ℂ 2 (volume : Measure ℝ), (1 / 16 : ℝ) * ‖x‖ ≤ ‖Θ₁.adjoint x‖ := fun x ↦ by
    have ha : Θ₁.adjoint = Θ₁ := ((ContinuousLinearMap.eq_adjoint_iff Θ₁ Θ₁).mpr fun u v ↦ by
      simp only [Θ₁, smul_apply, one_apply_eq_self, inner_smul_left, inner_smul_right,
        show (starRingEnd ℂ) (1 / 16 : ℂ) = 1 / 16 by rw [map_div₀, map_one, map_ofNat]]).symm
    rw [ha]; simp only [Θ₁, smul_apply, one_apply_eq_self, norm_smul,
      show ‖(1 / 16 : ℂ)‖ = (1 / 16 : ℝ) by norm_num]; exact le_rfl
  have hadj2 : ∀ x : Lp ℂ 2 (volume : Measure ℝ), (1 : ℝ) * ‖x‖ ≤ ‖Θ₂.adjoint x‖ := fun x ↦ by
    dsimp only [Θ₂]; rw [ContinuousLinearMap.adjoint_one, one_apply_eq_self, one_mul]
  have hsqrt6 : Real.sqrt 6 / 2 < 2 := by
    have : Real.sqrt 6 < 4 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    linarith
  have hf := isHilbertFrame_map_add_map
    isHilbertFrame_exFinitePhi1 isHilbertFrame_exOperPsi Θ₁ Θ₂
    (by norm_num) zero_le_one hadj1 hadj2 (by rw [h1, h2, sqrt_ninety_six]; linarith)
  rw [show 12 * (1 / 16 : ℝ) ^ 2 + 2 * (1 : ℝ) ^ 2 - 2 * Real.sqrt (24 * 4) * ‖Θ₁‖ * ‖Θ₂‖ =
      131 / 64 - Real.sqrt 6 / 2 by rw [h1, h2, sqrt_ninety_six]; ring,
    show (Real.sqrt 24 * ‖Θ₁‖ + Real.sqrt 4 * ‖Θ₂‖) ^ 2 = (Real.sqrt 6 / 8 + 2) ^ 2 by
      rw [h1, h2, sqrt_twenty_four, sqrt_four]; ring] at hf
  exact hf

/-! ### Example `\label{bddexa}`: Perturbed Sums by Bounded Scalar Sequences -/

/-- First bounded scalar weight sequence `α_{m,n} = (-1)^(m n) / 2` of Section 3, Example 3.10. -/
def exBddAlpha (mn : ℤ × ℤ) : ℂ := (-1 : ℂ) ^ (mn.1 * mn.2) / 2
theorem exBddAlpha_def (mn : ℤ × ℤ) : exBddAlpha mn = (-1 : ℂ) ^ (mn.1 * mn.2) / 2 := by rfl
@[simp, grind =] theorem exBddAlpha_apply (mn : ℤ × ℤ) :
    exBddAlpha mn = (-1 : ℂ) ^ (mn.1 * mn.2) / 2 := by rfl

/-- Second printed bounded scalar weight sequence `β_{m,n} = (-1)^n * 3` of Section 3,
Example 3.10. -/
def exBddBeta (mn : ℤ × ℤ) : ℂ := (-1 : ℂ) ^ mn.2 * 3
theorem exBddBeta_def (mn : ℤ × ℤ) : exBddBeta mn = (-1 : ℂ) ^ mn.2 * 3 := by rfl
@[simp, grind =] theorem exBddBeta_apply (mn : ℤ × ℤ) :
    exBddBeta mn = (-1 : ℂ) ^ mn.2 * 3 := by rfl

/-- Repaired second bounded scalar weight sequence `β'_{m,n} = (-1)^n * 6` for Section 3,
Example 3.10. -/
def exBddBetaRepaired (mn : ℤ × ℤ) : ℂ := (-1 : ℂ) ^ mn.2 * 6
theorem exBddBetaRepaired_def (mn : ℤ × ℤ) :
    exBddBetaRepaired mn = (-1 : ℂ) ^ mn.2 * 6 := by rfl
@[simp, grind =] theorem exBddBetaRepaired_apply (mn : ℤ × ℤ) :
    exBddBetaRepaired mn = (-1 : ℂ) ^ mn.2 * 6 := by rfl

private lemma range_norm_const {ι : Type*} [Nonempty ι] {α : ι → ℂ} {r : ℝ}
    (h : ∀ i, ‖α i‖ = r) : BddAbove (Set.range fun i ↦ ‖α i‖) ∧
      sInf (Set.range fun i ↦ ‖α i‖) = r ∧ sSup (Set.range fun i ↦ ‖α i‖) = r := by
  have hrange : (Set.range fun i ↦ ‖α i‖) = {r} := by ext y; simp [h]
  rw [hrange]; exact ⟨bddAbove_singleton, csInf_singleton r, csSup_singleton r⟩
private lemma norm_exBddAlpha (mn : ℤ × ℤ) : ‖exBddAlpha mn‖ = 1 / 2 := by
  rw [exBddAlpha_apply, norm_div, norm_zpow, norm_neg, norm_one, one_zpow,
    show ‖(2 : ℂ)‖ = (2 : ℝ) by norm_num, one_div]
private lemma norm_exBddBeta (mn : ℤ × ℤ) : ‖exBddBeta mn‖ = 3 := by
  rw [exBddBeta_apply, norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul,
    show ‖(3 : ℂ)‖ = (3 : ℝ) by norm_num]
private lemma norm_exBddBetaRepaired (mn : ℤ × ℤ) : ‖exBddBetaRepaired mn‖ = 6 := by
  rw [exBddBetaRepaired_apply, norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul,
    show ‖(6 : ℂ)‖ = (6 : ℝ) by norm_num]

/-- With the true frame bounds `(12, 24)` and `(2, 4)` and printed weights `α = (-1)^(mn)/2`,
`β = (-1)^n * 3`, the bounded-sequence condition fails (`12 √6 > 21`). -/
theorem not_cond_bddexa_actual_bounds :
    ¬ (2 * sSup (Set.range fun mn : ℤ × ℤ ↦ ‖exBddAlpha mn‖) *
        sSup (Set.range fun mn : ℤ × ℤ ↦ ‖exBddBeta mn‖) * Real.sqrt (24 * 4) <
      sInf (Set.range fun mn : ℤ × ℤ ↦ ‖exBddAlpha mn‖) ^ 2 * 12 +
        sInf (Set.range fun mn : ℤ × ℤ ↦ ‖exBddBeta mn‖) ^ 2 * 2) := by
  obtain ⟨_, ha_inf, ha_sup⟩ := range_norm_const norm_exBddAlpha
  obtain ⟨_, hb_inf, hb_sup⟩ := range_norm_const norm_exBddBeta
  rw [ha_inf, ha_sup, hb_inf, hb_sup, sqrt_ninety_six]
  have hlt : 21 < 12 * Real.sqrt 6 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 21), mul_sqrt_six_eq (by norm_num)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith

/-- Repaired bounded-sequence sum in Section 3, Example 3.10 using `β' = (-1)^n * 6` with
`exFinitePhi1Lp` `(12, 24)` and `exOperPsiLp` `(2, 4)` (`24 √6 < 75`). -/
theorem isHilbertFrame_bddexa_repaired :
    InnerProductSpace.IsHilbertFrame ℂ
      (fun mn : ℤ × ℤ ↦
        exBddAlpha mn • whAtom 1 0 (-1) Real.pi exFinitePhi1Lp mn.1 mn.2 +
          exBddBetaRepaired mn • whAtom 1 0 1 Real.pi exOperPsiLp mn.1 mn.2)
      (75 - 24 * Real.sqrt 6) ((Real.sqrt 6 + 12) ^ 2) := by
  obtain ⟨ha_bdd, ha_inf, ha_sup⟩ := range_norm_const norm_exBddAlpha
  obtain ⟨hb_bdd, hb_inf, hb_sup⟩ := range_norm_const norm_exBddBetaRepaired
  have hlt : 24 * Real.sqrt 6 < 75 := by
    rw [mul_sqrt_six_eq (by norm_num), Real.sqrt_lt' (by norm_num)]; norm_num
  have hf := isHilbertFrame_smul_add_smul
    isHilbertFrame_exFinitePhi1 isHilbertFrame_exOperPsi exBddAlpha exBddBetaRepaired
    ha_bdd hb_bdd (by rw [ha_inf, ha_sup, hb_inf, hb_sup, sqrt_ninety_six]; linarith)
  rw [ha_inf, ha_sup, hb_inf, hb_sup, sqrt_ninety_six, sqrt_twenty_four, sqrt_four,
    show (1 / 2 : ℝ) ^ 2 * 12 + 6 ^ 2 * 2 - 2 * (1 / 2) * 6 * (4 * Real.sqrt 6) =
      75 - 24 * Real.sqrt 6 by ring,
    show ((1 / 2 : ℝ) * (2 * Real.sqrt 6) + 6 * 2) ^ 2 = (Real.sqrt 6 + 12) ^ 2 by ring] at hf
  exact hf

/-- Abstract validation of the printed arithmetic in Section 3, Example 3.10: for any `(4, 16)`
and `(4, 4)` Hilbert frames `v, w : ℤ × ℤ → H`, `exBddAlpha • v + exBddBeta • w` is a `(13, 64)`
frame. -/
theorem isHilbertFrame_bddexa_abstract {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {v w : ℤ × ℤ → H}
    (hv : InnerProductSpace.IsHilbertFrame ℂ v 4 16)
    (hw : InnerProductSpace.IsHilbertFrame ℂ w 4 4) :
    InnerProductSpace.IsHilbertFrame ℂ
      (fun mn : ℤ × ℤ ↦ exBddAlpha mn • v mn + exBddBeta mn • w mn) 13 64 := by
  obtain ⟨ha_bdd, ha_inf, ha_sup⟩ := range_norm_const norm_exBddAlpha
  obtain ⟨hb_bdd, hb_inf, hb_sup⟩ := range_norm_const norm_exBddBeta
  have hsqrt64 : Real.sqrt (16 * 4) = 8 := by
    rw [show (16 * 4 : ℝ) = 8 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsqrt16 : Real.sqrt 16 = 4 := by
    rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hf := isHilbertFrame_smul_add_smul hv hw exBddAlpha exBddBeta
    ha_bdd hb_bdd (by rw [ha_inf, ha_sup, hb_inf, hb_sup, hsqrt64]; norm_num)
  rw [ha_inf, ha_sup, hb_inf, hb_sup, hsqrt64, hsqrt16, sqrt_four,
    show (1 / 2 : ℝ) ^ 2 * 4 + 3 ^ 2 * 4 - 2 * (1 / 2) * 3 * 8 = 13 by norm_num,
    show ((1 / 2 : ℝ) * 4 + 3 * 2) ^ 2 = 64 by norm_num] at hf
  exact hf

end WeylHeisenberg

end Papers.arxiv_2306_09493
