module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Melanie Kircheis, Daniel Potts, Manfred
   Tasche, "On numerical realizations of Shannon's sampling theorem", arXiv:2306.17594,
   https://arxiv.org/abs/2306.17594, DOI: https://doi.org/10.1007/s43670-024-00087-9. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_17594.TimeWindowError

import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Asymptotics
import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.FirstKind
import PaperLib.Analysis.SpecialFunctions.Sinc
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.Linarith

/-!
# Worst-Case Robustness of Time-Domain Regularized Shannon Sampling

Formalization of the three worst-case perturbation robustness theorems in Section 4 of Melanie
Kircheis, Daniel Potts, and Manfred Tasche,
*On numerical realizations of Shannon's sampling theorem* (`arXiv:2306.17594`), under standard Lean
axioms.

## Main declarations

* Noisy regularized Shannon sampling sum and evaluation API:
  `regShannonNoisySum`, `regShannonNoisySum_def`, `regShannonNoisySum_apply`,
  `regShannonNoisySum_eq_regShannonSum`
* General time-window worst-case robustness:
  `regShannon_robustness`, `regShannon_robustness_cos_zero`, `regShannon_total_robustness`
* Explicit `O(√m)` robustness for the `sinh`-type window:
  `sinhRegShannon_robustness`
* Explicit `O(√m)` robustness for the continuous Kaiser–Bessel window:
  `cKBRegShannon_robustness`

## Source correspondence (`Shannonsampl.tex`)

* `\label{Theorem:robustness-Rmf}`, `\label{eq:result_robustness}`:
  `regShannonNoisySum`, `regShannon_robustness`, `regShannon_robustness_cos_zero`,
  `regShannon_total_robustness`
* `\label{Theorem:robustness-Rmf-sinh}`: `sinhRegShannon_robustness`
* `\label{Theorem:robustness-Rmf-cKB}`, `\label{eq:result_robustness_cKB}`:
  `cKBRegShannon_robustness`

## Formalization Notes

None for the robustness theorems in Section 4.
-/

public section
noncomputable section

open MeasureTheory Real Set Filter
open scoped Topology

namespace Papers.arxiv_2306_17594

/-! ### 1. Noisy Regularized Shannon Sampling Sum -/

/-- The regularized Shannon sampling series `(R_{φ, m} f̃)(t)` evaluated on arbitrary (possibly
noisy) sample values `f̃ : ℤ → ℂ`. -/
def regShannonNoisySum (L : ℝ) (φ : ℝ → ℝ) (fTilde : ℤ → ℂ) (t : ℝ) : ℂ :=
  ∑' k : ℤ, fTilde k * (regSincKernel L φ (t - (k : ℝ) / L) : ℂ)

/-- Unfolding lemma for `regShannonNoisySum`. -/
theorem regShannonNoisySum_def (L : ℝ) (φ : ℝ → ℝ) (fTilde : ℤ → ℂ) :
    regShannonNoisySum L φ fTilde = fun t : ℝ ↦
      ∑' k : ℤ, fTilde k * (regSincKernel L φ (t - (k : ℝ) / L) : ℂ) := by
  unfold regShannonNoisySum; rfl

/-- Pointwise evaluation of `regShannonNoisySum`. -/
@[simp, grind =]
theorem regShannonNoisySum_apply (L : ℝ) (φ : ℝ → ℝ) (fTilde : ℤ → ℂ) (t : ℝ) :
    regShannonNoisySum L φ fTilde t =
      ∑' k : ℤ, fTilde k * (regSincKernel L φ (t - (k : ℝ) / L) : ℂ) := by
  unfold regShannonNoisySum; rfl

/-- On exact sample values `k ↦ f (k / L)`, `regShannonNoisySum` coincides with
`regShannonSum`. -/
theorem regShannonNoisySum_eq_regShannonSum (L : ℝ) (φ : ℝ → ℝ) (f : ℝ → ℂ) (t : ℝ) :
    regShannonNoisySum L φ (fun k ↦ f ((k : ℝ) / L)) t = regShannonSum L φ f t := by
  rw [regShannonNoisySum_apply, regShannonSum_apply]

/-! ### 2. General Time-Window Worst-Case Robustness -/

private lemma integral_timeWindow_eq_two_mul {L : ℝ} (hL : 0 < L) {m : ℕ} {φ : ℝ → ℝ}
    (hφ : IsTimeWindow L m φ) :
    ∫ s : ℝ, φ s = 2 * ∫ s in (0 : ℝ)..((m : ℝ) / L), φ s := by
  rcases isTimeWindow_iff.mp hφ with ⟨_, hsupp, heven, hcont, _, _⟩
  let R : ℝ := (m : ℝ) / L
  have hR : 0 ≤ R := div_nonneg (Nat.cast_nonneg m) hL.le
  have hind : φ = Set.indicator (Icc (-R) R) φ := by
    ext s
    rw [Set.indicator_apply]
    split_ifs with hs
    · rfl
    · refine hsupp s ?_
      rw [← not_le]
      exact fun hle ↦ hs (abs_le.mp hle)
  have hIcc : ∫ s : ℝ, φ s = ∫ s in (-R)..R, φ s := by
    conv_lhs => rw [hind]
    rw [integral_indicator measurableSet_Icc, MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith)]
  have hint_L : IntervalIntegrable φ volume (-R) 0 :=
    (hcont.mono (by rw [uIcc_of_le (by linarith)]; intro s hs; exact ⟨hs.1, hs.2.trans hR⟩))
      |>.intervalIntegrable
  have hint_R : IntervalIntegrable φ volume 0 R :=
    (hcont.mono (by
      rw [uIcc_of_le hR]; intro s hs; exact ⟨(by linarith : -R ≤ 0).trans hs.1, hs.2⟩))
      |>.intervalIntegrable
  have hsym : ∫ s in (-R)..(0 : ℝ), φ s = ∫ s in (0 : ℝ)..R, φ s := by
    have hcomp := (intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := R) φ).symm
    simp only [neg_zero] at hcomp
    rw [hcomp]
    exact intervalIntegral.integral_congr fun s _ ↦ heven s
  rw [hIcc, ← intervalIntegral.integral_add_adjacent_intervals hint_L hint_R, hsym, two_mul]

private lemma timeWindow_step_le_integral {L : ℝ} (hL : 0 < L) {m : ℕ} {φ : ℝ → ℝ}
    (hφ : IsTimeWindow L m φ) {j : ℕ} (hj : j < m) :
    φ (((j + 1 : ℕ) : ℝ) / L) ≤
      L * ∫ s in ((j : ℝ) / L)..(((j + 1 : ℕ) : ℝ) / L), φ s := by
  rcases isTimeWindow_iff.mp hφ with ⟨_, _, _, hcont, hanti, _⟩
  have hle : (j : ℝ) / L ≤ ((j + 1 : ℕ) : ℝ) / L := by
    gcongr; exact_mod_cast Nat.le_succ j
  have hjm : ((j + 1 : ℕ) : ℝ) / L ≤ (m : ℝ) / L := by
    gcongr; exact_mod_cast Nat.succ_le_of_lt hj
  have hsub : uIcc ((j : ℝ) / L) (((j + 1 : ℕ) : ℝ) / L) ⊆ Icc (-((m : ℝ) / L)) ((m : ℝ) / L) := by
    rw [uIcc_of_le hle]
    intro s hs
    have hj0 : 0 ≤ (j : ℝ) / L := div_nonneg (Nat.cast_nonneg j) hL.le
    have hm0 : 0 ≤ (m : ℝ) / L := div_nonneg (Nat.cast_nonneg m) hL.le
    exact ⟨by linarith [hs.1], hs.2.trans hjm⟩
  have hint : IntervalIntegrable φ volume ((j : ℝ) / L) (((j + 1 : ℕ) : ℝ) / L) :=
    (hcont.mono hsub).intervalIntegrable
  have hmono : ∫ _ in ((j : ℝ) / L)..(((j + 1 : ℕ) : ℝ) / L), φ (((j + 1 : ℕ) : ℝ) / L) ≤
      ∫ s in ((j : ℝ) / L)..(((j + 1 : ℕ) : ℝ) / L), φ s := by
    refine intervalIntegral.integral_mono_on hle intervalIntegrable_const hint fun s hs ↦ ?_
    have hj0 : 0 ≤ (j : ℝ) / L := div_nonneg (Nat.cast_nonneg j) hL.le
    exact hanti ⟨hj0.trans hs.1, hs.2.trans hjm⟩ ⟨hj0.trans hle, hjm⟩ hs.2
  rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
  have hlen : ((j + 1 : ℕ) : ℝ) / L - (j : ℝ) / L = 1 / L := by push_cast; ring
  rw [hlen] at hmono
  have hmul := mul_le_mul_of_nonneg_left hmono hL.le
  have hcancel : L * (1 / L * φ (((j + 1 : ℕ) : ℝ) / L)) = φ (((j + 1 : ℕ) : ℝ) / L) := by
    field_simp [hL.ne']
  linarith

private lemma timeWindow_le_of_ge {L : ℝ} {m : ℕ} {φ : ℝ → ℝ}
    (hφ : IsTimeWindow L m φ) {x y : ℝ} (hx0 : 0 ≤ x) (hxm : x ≤ (m : ℝ) / L) (hxy : x ≤ y) :
    φ y ≤ φ x := by
  rcases isTimeWindow_iff.mp hφ with ⟨hIcc, hsupp, _, _, hanti, _⟩
  by_cases hym : y ≤ (m : ℝ) / L
  · exact hanti ⟨hx0, hxm⟩ ⟨hx0.trans hxy, hym⟩ hxy
  · push Not at hym
    rw [hsupp y (by rwa [abs_of_nonneg (hx0.trans hxy)])]
    exact (hIcc x).1

private lemma abs_sinc_le_inv_pi {x : ℝ} (hx : Real.pi ≤ |x|) :
    |Real.sinc x| ≤ 1 / Real.pi := by
  have hx_pos : 0 < |x| := Real.pi_pos.trans_le hx
  have hx_ne : x ≠ 0 := abs_pos.mp hx_pos
  rw [Real.sinc_of_ne_zero hx_ne, abs_div]
  calc |Real.sin x| / |x|
      ≤ 1 / |x| := div_le_div_of_nonneg_right (Real.abs_sin_le_one x) hx_pos.le
    _ ≤ 1 / Real.pi := div_le_div_of_nonneg_left zero_le_one Real.pi_pos hx

/-- Worst-case robustness bound for regularized Shannon sampling: under sample perturbations
bounded by `ε`,
`‖(R_{φ, m} f̃)(t) - (R_{φ, m} f)(t)‖ ≤ ε * (2 + L * ∫ s, φ s)`. -/
theorem regShannon_robustness {L : ℝ} (hL : 0 < L) {m : ℕ} (hm : 2 ≤ m) {φ : ℝ → ℝ}
    (hφ : IsTimeWindow L m φ) (f : ℝ → ℂ) {ε : ℝ} (hε : 0 ≤ ε) {ε_seq : ℤ → ℂ}
    (hε_bound : ∀ k : ℤ, ‖ε_seq k‖ ≤ ε) (t : ℝ) :
    ‖regShannonNoisySum L φ (fun k ↦ f ((k : ℝ) / L) + ε_seq k) t -
        regShannonSum L φ f t‖ ≤
      ε * (2 + L * ∫ s : ℝ, φ s) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  rcases isTimeWindow_iff.mp hφ with ⟨hIcc, hsupp, heven, hcont, _, _⟩
  let n : ℤ := ⌊L * t⌋
  let δ : ℝ := L * t - (n : ℝ)
  have hδ0 : 0 ≤ δ := sub_nonneg.mpr (Int.floor_le (L * t))
  have hδ1 : δ < 1 := sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one (L * t))
  let S : Finset ℤ := Finset.Icc (n - (m : ℤ)) (n + 1 + (m : ℤ))
  have hker_zero : ∀ k : ℤ, k ∉ S → regSincKernel L φ (t - (k : ℝ) / L) = 0 := by
    intro k hk
    rw [regSincKernel_apply]
    suffices hφ0 : φ (t - (k : ℝ) / L) = 0 by rw [hφ0, mul_zero]
    refine hsupp _ ?_
    rw [div_lt_iff₀ hL]
    have habs : |t - (k : ℝ) / L| * L = |L * t - (k : ℝ)| := by
      rw [← abs_of_pos hL, ← abs_mul]
      congr 1; rw [abs_of_pos hL]; field_simp [hL.ne']
    rw [habs]
    simp only [S, Finset.mem_Icc, not_and_or, not_le] at hk
    rcases hk with hlt | hgt
    · have hk_le : (k : ℝ) ≤ (n : ℝ) - (m : ℝ) - 1 := by
        have : k ≤ n - (m : ℤ) - 1 := by omega
        exact_mod_cast this
      exact lt_abs.mpr (Or.inl (by dsimp only [δ] at hδ0; linarith))
    · have hk_ge : (n : ℝ) + (m : ℝ) + 2 ≤ (k : ℝ) := by
        have : n + (m : ℤ) + 2 ≤ k := by omega
        exact_mod_cast this
      exact lt_abs.mpr (Or.inr (by dsimp only [δ] at hδ1; linarith))
  have hnoisy_fin : regShannonNoisySum L φ (fun k ↦ f ((k : ℝ) / L) + ε_seq k) t =
      ∑ k ∈ S, (f ((k : ℝ) / L) + ε_seq k) * (regSincKernel L φ (t - (k : ℝ) / L) : ℂ) := by
    rw [regShannonNoisySum_apply]
    refine tsum_eq_sum fun k hk ↦ ?_
    rw [hker_zero k hk, Complex.ofReal_zero, mul_zero]
  have hexact_fin : regShannonSum L φ f t =
      ∑ k ∈ S, f ((k : ℝ) / L) * (regSincKernel L φ (t - (k : ℝ) / L) : ℂ) := by
    rw [regShannonSum_apply]
    refine tsum_eq_sum fun k hk ↦ ?_
    rw [hker_zero k hk, Complex.ofReal_zero, mul_zero]
  have hdiff : regShannonNoisySum L φ (fun k ↦ f ((k : ℝ) / L) + ε_seq k) t -
      regShannonSum L φ f t =
      ∑ k ∈ S, ε_seq k * (regSincKernel L φ (t - (k : ℝ) / L) : ℂ) := by
    rw [hnoisy_fin, hexact_fin, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  have hnorm_le : ‖regShannonNoisySum L φ (fun k ↦ f ((k : ℝ) / L) + ε_seq k) t -
      regShannonSum L φ f t‖ ≤
      ε * ∑ k ∈ S, |Real.sinc (L * Real.pi * (t - (k : ℝ) / L))| * φ (t - (k : ℝ) / L) := by
    rw [hdiff, Finset.mul_sum]
    refine (norm_sum_le S _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, regSincKernel_apply, abs_mul,
      abs_of_nonneg (hIcc _).1]
    exact mul_le_mul_of_nonneg_right (hε_bound k) (mul_nonneg (abs_nonneg _) (hIcc _).1)
  let term : ℤ → ℝ := fun k ↦ |Real.sinc (L * Real.pi * (t - (k : ℝ) / L))| * φ (t - (k : ℝ) / L)
  have hterm_le1 : ∀ k : ℤ, term k ≤ 1 := fun k ↦ by
    dsimp only [term]
    exact (mul_le_of_le_one_left (hIcc _).1 (Real.abs_sinc_le_one _)).trans (hIcc _).2
  let S_left : Finset ℤ := Finset.Icc (n - (m : ℤ)) (n - 1)
  let S_mid : Finset ℤ := {n, n + 1}
  let S_right : Finset ℤ := Finset.Icc (n + 2) (n + 1 + (m : ℤ))
  have hS_eq : S = S_left ∪ (S_mid ∪ S_right) := by
    ext k
    simp only [S, S_left, S_mid, S_right, Finset.mem_Icc, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton]
    omega
  have hdisj1 : Disjoint S_left (S_mid ∪ S_right) := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    simp only [S_left, S_mid, S_right, Finset.mem_Icc, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton] at hk1 hk2
    omega
  have hdisj2 : Disjoint S_mid S_right := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    simp only [S_mid, S_right, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton] at hk1 hk2
    omega
  have hsum_split : ∑ k ∈ S, term k =
      (∑ k ∈ S_left, term k) + (∑ k ∈ S_mid, term k) + ∑ k ∈ S_right, term k := by
    rw [hS_eq, Finset.sum_union hdisj1, Finset.sum_union hdisj2, add_assoc]
  have hmid_le : ∑ k ∈ S_mid, term k ≤ 2 := by
    have hne : n ≠ n + 1 := by omega
    rw [show S_mid = {n, n + 1} from rfl, Finset.sum_pair hne]
    linarith [hterm_le1 n, hterm_le1 (n + 1)]
  have hint_sum : ∑ j ∈ Finset.range m, ∫ s in ((j : ℝ) / L)..(((j + 1 : ℕ) : ℝ) / L), φ s =
      ∫ s in (0 : ℝ)..((m : ℝ) / L), φ s := by
    have h := intervalIntegral.sum_integral_adjacent_intervals (μ := volume)
      (a := fun j : ℕ ↦ (j : ℝ) / L) (n := m) fun j hj ↦ by
        have hle : (j : ℝ) / L ≤ ((j + 1 : ℕ) : ℝ) / L := by gcongr; exact_mod_cast Nat.le_succ j
        have hjm : ((j + 1 : ℕ) : ℝ) / L ≤ (m : ℝ) / L := by
          gcongr; exact_mod_cast Nat.succ_le_of_lt hj
        refine (hcont.mono ?_).intervalIntegrable
        rw [uIcc_of_le hle]
        intro s hs
        have hj0 : 0 ≤ (j : ℝ) / L := div_nonneg (Nat.cast_nonneg j) hL.le
        have hm0 : 0 ≤ (m : ℝ) / L := div_nonneg (Nat.cast_nonneg m) hL.le
        exact ⟨by linarith [hs.1], hs.2.trans hjm⟩
    simpa [Nat.cast_zero, zero_div] using h
  have hleft_le : ∑ k ∈ S_left, term k ≤
      (1 / Real.pi) * (L * ∫ s in (0 : ℝ)..((m : ℝ) / L), φ s) := by
    have hbij : ∑ k ∈ S_left, term k = ∑ j ∈ Finset.range m, term (n - ((j + 1 : ℕ) : ℤ)) := by
      refine Finset.sum_bij (fun k _ ↦ (n - k - 1).toNat) ?_ ?_ ?_ ?_
      · intro k hk; simp only [S_left, Finset.mem_Icc] at hk; rw [Finset.mem_range]; omega
      · intro k₁ hk₁ k₂ hk₂ heq; simp only [S_left, Finset.mem_Icc] at hk₁ hk₂; omega
      · intro j hj; rw [Finset.mem_range] at hj
        exact ⟨n - ((j + 1 : ℕ) : ℤ), Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro k hk; simp only [S_left, Finset.mem_Icc] at hk
        congr 1; omega
    rw [hbij, ← hint_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    have hjm : j < m := Finset.mem_range.mp hj
    dsimp only [term]
    have hdiff_eq : t - ((n - ((j + 1 : ℕ) : ℤ) : ℤ) : ℝ) / L =
        (((j + 1 : ℕ) : ℝ) + δ) / L := by
      dsimp only [δ]; push_cast; field_simp [hL.ne']; ring
    have hj1 : (1 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos j
    have hsinc_le :
        |Real.sinc (L * Real.pi * (t - ((n - ((j + 1 : ℕ) : ℤ) : ℤ) : ℝ) / L))| ≤
          1 / Real.pi := by
      refine abs_sinc_le_inv_pi ?_
      have harg : L * Real.pi * (t - ((n - ((j + 1 : ℕ) : ℤ) : ℤ) : ℝ) / L) =
          Real.pi * (((j + 1 : ℕ) : ℝ) + δ) := by
        rw [hdiff_eq]; field_simp [hL.ne']
      rw [harg, abs_of_pos (mul_pos Real.pi_pos (by linarith))]
      nlinarith [Real.pi_pos]
    have hφ_le : φ (t - ((n - ((j + 1 : ℕ) : ℤ) : ℤ) : ℝ) / L) ≤ φ (((j + 1 : ℕ) : ℝ) / L) := by
      rw [hdiff_eq]
      exact timeWindow_le_of_ge hφ (by positivity)
        (div_le_div_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hjm) hL.le)
        (div_le_div_of_nonneg_right (by linarith) hL.le)
    calc |Real.sinc (L * Real.pi * (t - ((n - ((j + 1 : ℕ) : ℤ) : ℤ) : ℝ) / L))| *
            φ (t - ((n - ((j + 1 : ℕ) : ℤ) : ℤ) : ℝ) / L)
        ≤ (1 / Real.pi) * φ (((j + 1 : ℕ) : ℝ) / L) :=
          mul_le_mul hsinc_le hφ_le (hIcc _).1 (by positivity)
      _ ≤ (1 / Real.pi) * (L * ∫ s in ((j : ℝ) / L)..(((j + 1 : ℕ) : ℝ) / L), φ s) :=
          mul_le_mul_of_nonneg_left (timeWindow_step_le_integral hL hφ hjm) (by positivity)
  have hright_le : ∑ k ∈ S_right, term k ≤
      (1 / Real.pi) * (L * ∫ s in (0 : ℝ)..((m : ℝ) / L), φ s) := by
    have hbij : ∑ k ∈ S_right, term k =
        ∑ j ∈ Finset.range m, term (n + 1 + ((j + 1 : ℕ) : ℤ)) := by
      refine Finset.sum_bij (fun k _ ↦ (k - n - 2).toNat) ?_ ?_ ?_ ?_
      · intro k hk; simp only [S_right, Finset.mem_Icc] at hk; rw [Finset.mem_range]; omega
      · intro k₁ hk₁ k₂ hk₂ heq; simp only [S_right, Finset.mem_Icc] at hk₁ hk₂; omega
      · intro j hj; rw [Finset.mem_range] at hj
        exact ⟨n + 1 + ((j + 1 : ℕ) : ℤ), Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro k hk; simp only [S_right, Finset.mem_Icc] at hk
        congr 1; omega
    rw [hbij, ← hint_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    have hjm : j < m := Finset.mem_range.mp hj
    dsimp only [term]
    have hdiff_eq : t - ((n + 1 + ((j + 1 : ℕ) : ℤ) : ℤ) : ℝ) / L =
        -((((j + 1 : ℕ) : ℝ) + (1 - δ)) / L) := by
      dsimp only [δ]; push_cast; field_simp [hL.ne']; ring
    have hj1 : (1 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos j
    have hsinc_le :
        |Real.sinc (L * Real.pi * (t - ((n + 1 + ((j + 1 : ℕ) : ℤ) : ℤ) : ℝ) / L))| ≤
          1 / Real.pi := by
      refine abs_sinc_le_inv_pi ?_
      have harg : L * Real.pi * (t - ((n + 1 + ((j + 1 : ℕ) : ℤ) : ℤ) : ℝ) / L) =
          -(Real.pi * (((j + 1 : ℕ) : ℝ) + (1 - δ))) := by
        rw [hdiff_eq]; field_simp [hL.ne']
      rw [harg, abs_neg, abs_of_pos (mul_pos Real.pi_pos (by linarith))]
      nlinarith [Real.pi_pos]
    have hφ_le :
        φ (t - ((n + 1 + ((j + 1 : ℕ) : ℤ) : ℤ) : ℝ) / L) ≤ φ (((j + 1 : ℕ) : ℝ) / L) := by
      rw [hdiff_eq, heven]
      exact timeWindow_le_of_ge hφ (by positivity)
        (div_le_div_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hjm) hL.le)
        (div_le_div_of_nonneg_right (by linarith) hL.le)
    calc |Real.sinc (L * Real.pi * (t - ((n + 1 + ((j + 1 : ℕ) : ℤ) : ℤ) : ℝ) / L))| *
            φ (t - ((n + 1 + ((j + 1 : ℕ) : ℤ) : ℤ) : ℝ) / L)
        ≤ (1 / Real.pi) * φ (((j + 1 : ℕ) : ℝ) / L) :=
          mul_le_mul hsinc_le hφ_le (hIcc _).1 (by positivity)
      _ ≤ (1 / Real.pi) * (L * ∫ s in ((j : ℝ) / L)..(((j + 1 : ℕ) : ℝ) / L), φ s) :=
          mul_le_mul_of_nonneg_left (timeWindow_step_le_integral hL hφ hjm) (by positivity)
  have hint_nn : 0 ≤ ∫ s : ℝ, φ s := integral_nonneg fun s ↦ (hIcc s).1
  have hpi_inv : 1 / Real.pi ≤ 1 := by
    rw [div_le_one Real.pi_pos]; linarith [Real.pi_gt_three]
  have hsum_le : ∑ k ∈ S, term k ≤ 2 + L * ∫ s : ℝ, φ s := by
    have htwo := integral_timeWindow_eq_two_mul hL hφ
    have hcomb : (1 / Real.pi) * (L * ∫ s in (0 : ℝ)..((m : ℝ) / L), φ s) +
        (1 / Real.pi) * (L * ∫ s in (0 : ℝ)..((m : ℝ) / L), φ s) =
        (1 / Real.pi) * (L * ∫ s : ℝ, φ s) := by
      rw [htwo]; ring
    have hpi_mul : (1 / Real.pi) * (L * ∫ s : ℝ, φ s) ≤ L * ∫ s : ℝ, φ s := by
      nlinarith [mul_nonneg hL.le hint_nn]
    linarith [hsum_split, hmid_le, hleft_le, hright_le, hcomb, hpi_mul]
  exact hnorm_le.trans (mul_le_mul_of_nonneg_left hsum_le hε)

/-- Equivalent form of `regShannon_robustness` written with the zero-frequency Fourier integral
`φ̂(0) = ∫ s, φ s * cos (2 π · 0 · s)`. -/
theorem regShannon_robustness_cos_zero {L : ℝ} (hL : 0 < L) {m : ℕ} (hm : 2 ≤ m) {φ : ℝ → ℝ}
    (hφ : IsTimeWindow L m φ) (f : ℝ → ℂ) {ε : ℝ} (hε : 0 ≤ ε) {ε_seq : ℤ → ℂ}
    (hε_bound : ∀ k : ℤ, ‖ε_seq k‖ ≤ ε) (t : ℝ) :
    ‖regShannonNoisySum L φ (fun k ↦ f ((k : ℝ) / L) + ε_seq k) t -
        regShannonSum L φ f t‖ ≤
      ε * (2 + L * ∫ s : ℝ, φ s * Real.cos (2 * Real.pi * 0 * s)) := by
  simpa only [mul_zero, zero_mul, Real.cos_zero, mul_one] using
    regShannon_robustness hL hm hφ f hε hε_bound t

/-- Total reconstruction error under noisy samples:
`‖f t - (R_{φ, m} f̃)(t)‖ ≤ ‖f t - (R_{φ, m} f)(t)‖ + ε * (2 + L * ∫ s, φ s)`. -/
theorem regShannon_total_robustness {L : ℝ} (hL : 0 < L) {m : ℕ} (hm : 2 ≤ m) {φ : ℝ → ℝ}
    (hφ : IsTimeWindow L m φ) (f : ℝ → ℂ) {ε : ℝ} (hε : 0 ≤ ε) {ε_seq : ℤ → ℂ}
    (hε_bound : ∀ k : ℤ, ‖ε_seq k‖ ≤ ε) (t : ℝ) :
    ‖f t - regShannonNoisySum L φ (fun k ↦ f ((k : ℝ) / L) + ε_seq k) t‖ ≤
      ‖f t - regShannonSum L φ f t‖ + ε * (2 + L * ∫ s : ℝ, φ s) := by
  have hdecomp : f t - regShannonNoisySum L φ (fun k ↦ f ((k : ℝ) / L) + ε_seq k) t =
      (f t - regShannonSum L φ f t) -
        (regShannonNoisySum L φ (fun k ↦ f ((k : ℝ) / L) + ε_seq k) t -
          regShannonSum L φ f t) := by
    ring
  rw [hdecomp]
  exact (norm_sub_le _ _).trans
    (add_le_add le_rfl (regShannon_robustness hL hm hφ f hε hε_bound t))

/-! ### 3. `sinh`-Type Window Robustness -/

private lemma besselI_one_le_exp_div_sqrt {β : ℝ} (hβ : 0 < β) :
    Real.besselI 1 β ≤ Real.exp β / Real.sqrt (2 * Real.pi * β) := by
  have hpois := Real.besselI_eq_poisson_integral (ν := 1) (by norm_num) hβ
  have hG32 : Real.Gamma (1 + 1 / 2 : ℝ) = Real.sqrt Real.pi / 2 := by
    rw [show (1 : ℝ) + 1 / 2 = 1 / 2 + 1 by ring, Real.Gamma_add_one (by norm_num),
      Real.Gamma_one_half_eq]
    ring
  have hpref : (β / 2) ^ (1 : ℝ) / (Real.Gamma (1 + 1 / 2 : ℝ) * Real.sqrt Real.pi) =
      β / Real.pi := by
    rw [Real.rpow_one, hG32]
    have hsq : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi := Real.mul_self_sqrt Real.pi_pos.le
    have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp [hpi_ne]
    nlinarith
  rw [hpref] at hpois
  have hcont1 : Continuous (fun s : ℝ ↦ Real.exp (-β * s) * (1 - s ^ 2) ^ (1 - 1 / 2 : ℝ)) := by
    have heq : (fun s : ℝ ↦ Real.exp (-β * s) * (1 - s ^ 2) ^ (1 - 1 / 2 : ℝ)) =
        fun s : ℝ ↦ Real.exp (-β * s) * Real.sqrt (1 - s ^ 2) := by
      ext s; rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, Real.sqrt_eq_rpow]
    rw [heq]; fun_prop
  have hcont2 : Continuous (fun s : ℝ ↦ Real.sqrt 2 * (Real.exp (-β * s) * Real.sqrt (1 + s))) := by
    fun_prop
  have hint_le : ∫ s in (-1 : ℝ)..1, Real.exp (-β * s) * (1 - s ^ 2) ^ (1 - 1 / 2 : ℝ) ≤
      Real.sqrt 2 * ∫ s in (-1 : ℝ)..1, Real.exp (-β * s) * Real.sqrt (1 + s) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on (by norm_num)
      (hcont1.intervalIntegrable _ _) (hcont2.intervalIntegrable _ _) fun s hs ↦ ?_
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
    have h1s : 1 - s ^ 2 ≤ 2 * (1 + s) := by nlinarith [hs.1, hs.2]
    have hsqrt : Real.sqrt (1 - s ^ 2) ≤ Real.sqrt 2 * Real.sqrt (1 + s) := by
      rw [← Real.sqrt_mul zero_le_two]
      exact Real.sqrt_le_sqrt h1s
    have hexp_nn : 0 ≤ Real.exp (-β * s) := (Real.exp_pos _).le
    nlinarith
  have hsubst : ∫ s in (-1 : ℝ)..1, Real.exp (-β * s) * Real.sqrt (1 + s) =
      (Real.exp β / (β * Real.sqrt β)) *
        ∫ u in (0 : ℝ)..(2 * β), Real.exp (-u) * u ^ (1 / 2 : ℝ) := by
    have hcomp := intervalIntegral.integral_comp_mul_add
      (f := fun u : ℝ ↦ Real.exp (β - u) * Real.sqrt (u / β)) (a := (-1 : ℝ)) (b := 1) hβ.ne' β
    have h0 : β * (-1 : ℝ) + β = 0 := by ring
    have h1 : β * (1 : ℝ) + β = 2 * β := by ring
    rw [h0, h1, smul_eq_mul] at hcomp
    have hlhs : ∫ s in (-1 : ℝ)..1, Real.exp (-β * s) * Real.sqrt (1 + s) =
        ∫ s in (-1 : ℝ)..1, Real.exp (β - (β * s + β)) * Real.sqrt ((β * s + β) / β) := by
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      have he1 : β - (β * s + β) = -β * s := by ring
      have he2 : (β * s + β) / β = 1 + s := by field_simp [hβ.ne']; ring
      rw [he1, he2]
    rw [hlhs, hcomp]
    have hrhs : ∫ u in (0 : ℝ)..(2 * β), Real.exp (β - u) * Real.sqrt (u / β) =
        (Real.exp β / Real.sqrt β) *
          ∫ u in (0 : ℝ)..(2 * β), Real.exp (-u) * u ^ (1 / 2 : ℝ) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun u hu ↦ ?_
      rw [uIcc_of_le (by linarith : (0 : ℝ) ≤ 2 * β)] at hu
      rw [Real.exp_sub, Real.exp_neg, Real.sqrt_div hu.1, Real.sqrt_eq_rpow]
      ring
    rw [hrhs]
    field_simp [hβ.ne', (Real.sqrt_pos.mpr hβ).ne']
  have hgam_le : ∫ u in (0 : ℝ)..(2 * β), Real.exp (-u) * u ^ (1 / 2 : ℝ) ≤
      Real.sqrt Real.pi / 2 := by
    have hG : IntegrableOn (fun u : ℝ ↦ Real.exp (-u) * u ^ (1 / 2 : ℝ)) (Ioi 0) := by
      have h := Real.GammaIntegral_convergent (s := (3 / 2 : ℝ)) (by norm_num)
      refine h.congr_fun (fun u _ ↦ ?_) measurableSet_Ioi
      rw [show (3 / 2 : ℝ) - 1 = 1 / 2 by norm_num]
    rw [intervalIntegral.integral_of_le (by linarith : (0 : ℝ) ≤ 2 * β)]
    have hmono : ∫ u in Ioc (0 : ℝ) (2 * β), Real.exp (-u) * u ^ (1 / 2 : ℝ) ≤
        ∫ u in Ioi (0 : ℝ), Real.exp (-u) * u ^ (1 / 2 : ℝ) := by
      refine setIntegral_mono_set hG ?_ Ioc_subset_Ioi_self.eventuallySubset
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      exact mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hu.le _)
    have hval : ∫ u in Ioi (0 : ℝ), Real.exp (-u) * u ^ (1 / 2 : ℝ) = Real.sqrt Real.pi / 2 := by
      have h := Real.Gamma_eq_integral (s := (3 / 2 : ℝ)) (by norm_num)
      have hcongr : ∫ u in Ioi (0 : ℝ), Real.exp (-u) * u ^ ((3 / 2 : ℝ) - 1) =
          ∫ u in Ioi (0 : ℝ), Real.exp (-u) * u ^ (1 / 2 : ℝ) :=
        setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ by
          rw [show (3 / 2 : ℝ) - 1 = 1 / 2 by norm_num]
      rw [← hcongr, ← h, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, hG32]
    linarith
  have hfinal_eq : (β / Real.pi) * (Real.sqrt 2 * ((Real.exp β / (β * Real.sqrt β)) *
      (Real.sqrt Real.pi / 2))) = Real.exp β / Real.sqrt (2 * Real.pi * β) := by
    have hsqrt_prod : Real.sqrt (2 * Real.pi * β) =
        Real.sqrt 2 * Real.sqrt Real.pi * Real.sqrt β := by
      rw [Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * Real.pi),
        Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    rw [hsqrt_prod]
    have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
    have hpi : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi := Real.mul_self_sqrt Real.pi_pos.le
    have hne2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
    have hnepi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have hneβ : Real.sqrt β ≠ 0 := (Real.sqrt_pos.mpr hβ).ne'
    field_simp [hβ.ne', Real.pi_ne_zero, hne2, hnepi, hneβ]
    nlinarith
  calc Real.besselI 1 β
      = (β / Real.pi) * ∫ s in (-1 : ℝ)..1, Real.exp (-β * s) * (1 - s ^ 2) ^ (1 - 1 / 2 : ℝ) :=
        hpois
    _ ≤ (β / Real.pi) * (Real.sqrt 2 * ∫ s in (-1 : ℝ)..1, Real.exp (-β * s) * Real.sqrt (1 + s)) :=
        mul_le_mul_of_nonneg_left hint_le (by positivity)
    _ = (β / Real.pi) * (Real.sqrt 2 * ((Real.exp β / (β * Real.sqrt β)) *
          ∫ u in (0 : ℝ)..(2 * β), Real.exp (-u) * u ^ (1 / 2 : ℝ))) := by rw [hsubst]
    _ ≤ (β / Real.pi) * (Real.sqrt 2 * ((Real.exp β / (β * Real.sqrt β)) *
          (Real.sqrt Real.pi / 2))) := by
        gcongr
    _ = Real.exp β / Real.sqrt (2 * Real.pi * β) := hfinal_eq

/-- Worst-case robustness bound for the `sinh`-type regularized Shannon sampling formula: the
perturbation amplification grows as `O(√m)`. -/
theorem sinhRegShannon_robustness {N L lam : ℝ} (hN : 0 < N) (hlam : 0 < lam)
    (hL : L = N * (1 + lam)) {m : ℕ} (hm : 2 ≤ m) (f : ℝ → ℂ) {ε : ℝ} (hε : 0 ≤ ε)
    {ε_seq : ℤ → ℂ} (hε_bound : ∀ k : ℤ, ‖ε_seq k‖ ≤ ε) (t : ℝ) :
    ‖regShannonNoisySum L (sinhWindow N L m) (fun k ↦ f ((k : ℝ) / L) + ε_seq k) t -
        regShannonSum L (sinhWindow N L m) f t‖ ≤
      ε * (2 + Real.sqrt ((2 + 2 * lam) / lam) *
        (1 / (1 - Real.exp (-2 * windowBeta N L m))) * Real.sqrt (m : ℝ)) := by
  have hNL : N < L := by rw [hL]; nlinarith
  have hL_pos : 0 < L := lt_trans hN hNL
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  set β : ℝ := windowBeta N L m
  have hβ_eq : β = Real.pi * (m : ℝ) * lam / (1 + lam) := by
    dsimp only [β]
    rw [windowBeta_apply, hL]
    have h1lam : 1 + lam ≠ 0 := by linarith
    field_simp [hN.ne', h1lam]
    ring
  have hβ_pos : 0 < β := by rw [hβ_eq]; positivity
  have hsinh_pos : 0 < Real.sinh β := Real.sinh_pos_iff.mpr hβ_pos
  have hbase := regShannon_robustness hL_pos hm (sinhWindow_mem_isTimeWindow hN hNL hm) f hε
    hε_bound t
  have hft := sinhWindow_fourierTransform hN hNL hm 0
  simp only [mul_zero, zero_mul, Real.cos_zero, mul_one, abs_zero, zero_lt_one, ↓reduceIte,
    zero_pow (by norm_num : 2 ≠ 0), sub_zero, Real.sqrt_one] at hft
  have hLint : L * ∫ s : ℝ, sinhWindow N L m s =
      ((m : ℝ) * Real.pi / Real.sinh β) * Real.besselI 1 β := by
    rw [hft]
    dsimp only [β]
    field_simp [hL_pos.ne', hsinh_pos.ne']
  have hI1 := besselI_one_le_exp_div_sqrt hβ_pos
  have hexp_sinh : Real.exp β / (2 * Real.sinh β) = 1 / (1 - Real.exp (-2 * β)) := by
    have h1 : 2 * Real.sinh β = Real.exp β * (1 - Real.exp (-2 * β)) := by
      rw [Real.sinh_eq]
      have he : Real.exp β * Real.exp (-2 * β) = Real.exp (-β) := by
        rw [← Real.exp_add]; congr 1; ring
      linarith
    have hden : 1 - Real.exp (-2 * β) ≠ 0 := by
      have : Real.exp (-2 * β) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
      linarith
    rw [h1]
    field_simp [(Real.exp_pos β).ne', hden]
  have hcoeff_eq : 2 * (m : ℝ) * Real.pi / Real.sqrt (2 * Real.pi * β) =
      Real.sqrt ((2 + 2 * lam) / lam) * Real.sqrt (m : ℝ) := by
    have hLHS_nn : 0 ≤ 2 * (m : ℝ) * Real.pi / Real.sqrt (2 * Real.pi * β) := by positivity
    have hRHS_nn : 0 ≤ Real.sqrt ((2 + 2 * lam) / lam) * Real.sqrt (m : ℝ) := by positivity
    rw [← Real.sqrt_sq hLHS_nn, ← Real.sqrt_sq hRHS_nn]
    congr 1
    rw [div_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity),
      Real.sq_sqrt (by positivity), Real.sq_sqrt hm_pos.le, hβ_eq]
    have h1lam : 1 + lam ≠ 0 := by linarith
    field_simp [Real.pi_ne_zero, hm_pos.ne', hlam.ne', h1lam]
  have hbound : L * ∫ s : ℝ, sinhWindow N L m s ≤
      Real.sqrt ((2 + 2 * lam) / lam) * (1 / (1 - Real.exp (-2 * β))) * Real.sqrt (m : ℝ) := by
    calc L * ∫ s : ℝ, sinhWindow N L m s
        = ((m : ℝ) * Real.pi / Real.sinh β) * Real.besselI 1 β := hLint
      _ ≤ ((m : ℝ) * Real.pi / Real.sinh β) * (Real.exp β / Real.sqrt (2 * Real.pi * β)) :=
          mul_le_mul_of_nonneg_left hI1 (by positivity)
      _ = (2 * (m : ℝ) * Real.pi / Real.sqrt (2 * Real.pi * β)) *
            (Real.exp β / (2 * Real.sinh β)) := by ring
      _ = Real.sqrt ((2 + 2 * lam) / lam) * (1 / (1 - Real.exp (-2 * β))) * Real.sqrt (m : ℝ) := by
          rw [hcoeff_eq, hexp_sinh]; ring
  exact hbase.trans (mul_le_mul_of_nonneg_left (by linarith) hε)

/-! ### 4. Continuous Kaiser–Bessel Window Robustness -/

private lemma le_of_hasDerivAt_le {f g f' g' : ℝ → ℝ} {b : ℝ} (hb : 0 ≤ b) (h0 : f 0 ≤ g 0)
    (hf : ∀ x ∈ Icc (0 : ℝ) b, HasDerivAt f (f' x) x)
    (hg : ∀ x ∈ Icc (0 : ℝ) b, HasDerivAt g (g' x) x)
    (hfg : ∀ x ∈ Icc (0 : ℝ) b, f' x ≤ g' x) : ∀ x ∈ Icc (0 : ℝ) b, f x ≤ g x := by
  have hmono : MonotoneOn (fun x : ℝ ↦ g x - f x) (Icc 0 b) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 b) ?_ ?_ ?_
    · exact fun x hx ↦ ((hg x hx).sub (hf x hx)).continuousAt.continuousWithinAt
    · exact fun x hx ↦ ((hg x (interior_subset hx)).sub
        (hf x (interior_subset hx))).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx' := interior_subset hx
      have hsub : HasDerivAt (fun t : ℝ ↦ g t - f t) (g' x - f' x) x :=
        (hg x hx').sub (hf x hx')
      rw [hsub.deriv]
      linarith [hfg x hx']
  intro x hx
  have hle := hmono ⟨le_rfl, hb⟩ hx hx.1
  dsimp only at hle
  linarith

private lemma sinh_sub_le_small {β : ℝ} (hβ0 : 0 ≤ β) (hβ2 : β ≤ 2) :
    Real.sinh β - β ≤ (7 / 32) * β ^ 3 := by
  have hcosh_le4 : ∀ x ∈ Icc (0 : ℝ) 2, Real.cosh x ≤ 4 := by
    intro x hx
    have hexp1_lt : Real.exp 1 < 272 / 100 := by linarith [Real.exp_one_lt_d9]
    have hexp1_gt : 27 / 10 < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have hexp2_lt : Real.exp 2 < (272 / 100 : ℝ) ^ 2 := by
      rw [show (2 : ℝ) = (2 : ℕ) * (1 : ℝ) by norm_num, Real.exp_nat_mul]
      exact pow_lt_pow_left₀ hexp1_lt (Real.exp_pos 1).le (by norm_num)
    have hexp2_gt : (27 / 10 : ℝ) ^ 2 < Real.exp 2 := by
      rw [show (2 : ℝ) = (2 : ℕ) * (1 : ℝ) by norm_num, Real.exp_nat_mul]
      exact pow_lt_pow_left₀ hexp1_gt (by norm_num) (by norm_num)
    have hneg2 : Real.exp (-2) < 1 / 4 := by
      rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 2) (by norm_num)]
      norm_num at hexp2_gt ⊢; linarith
    have hcosh2 : Real.cosh 2 < 4 := by
      rw [Real.cosh_eq]; norm_num at hexp2_lt; linarith
    have hmono : Real.cosh x ≤ Real.cosh 2 := by
      have hderiv : MonotoneOn Real.cosh (Icc 0 2) :=
        monotoneOn_of_deriv_nonneg (convex_Icc 0 2) Real.continuous_cosh.continuousOn
          (fun _ _ ↦ (Real.hasDerivAt_cosh _).differentiableAt.differentiableWithinAt)
          (fun t ht ↦ by
            rw [(Real.hasDerivAt_cosh t).deriv]
            exact Real.sinh_nonneg_iff.mpr (interior_subset ht).1)
      exact hderiv hx ⟨by norm_num, le_rfl⟩ hx.2
    linarith
  have h1 : ∀ x ∈ Icc (0 : ℝ) 2, Real.sinh x ≤ 4 * x :=
    le_of_hasDerivAt_le (by norm_num) (by norm_num)
      (fun x _ ↦ Real.hasDerivAt_sinh x)
      (fun x _ ↦ ((hasDerivAt_id x).const_mul 4).congr_deriv (by ring))
      hcosh_le4
  have h2 : ∀ x ∈ Icc (0 : ℝ) 2, Real.cosh x ≤ 1 + 2 * x ^ 2 :=
    le_of_hasDerivAt_le (by norm_num) (by norm_num)
      (fun x _ ↦ Real.hasDerivAt_cosh x)
      (fun x _ ↦ ((hasDerivAt_const x (1 : ℝ)).add ((hasDerivAt_pow 2 x).const_mul 2)).congr_deriv
        (by simp only [Nat.cast_ofNat]; ring))
      h1
  have h3 : ∀ x ∈ Icc (0 : ℝ) 2, Real.sinh x ≤ x + 2 / 3 * x ^ 3 :=
    le_of_hasDerivAt_le (by norm_num) (by norm_num)
      (fun x _ ↦ Real.hasDerivAt_sinh x)
      (fun x _ ↦ ((hasDerivAt_id x).add ((hasDerivAt_pow 3 x).const_mul (2 / 3))).congr_deriv
        (by simp only [Nat.cast_ofNat]; ring))
      h2
  have h4 : ∀ x ∈ Icc (0 : ℝ) 2, Real.cosh x ≤ 1 + x ^ 2 / 2 + x ^ 4 / 6 :=
    le_of_hasDerivAt_le (by norm_num) (by norm_num)
      (fun x _ ↦ Real.hasDerivAt_cosh x)
      (fun x _ ↦ (((hasDerivAt_const x (1 : ℝ)).add ((hasDerivAt_pow 2 x).div_const 2)).add
        ((hasDerivAt_pow 4 x).div_const 6)).congr_deriv (by simp only [Nat.cast_ofNat]; ring))
      h3
  have h5 : ∀ x ∈ Icc (0 : ℝ) 2, Real.sinh x ≤ x + x ^ 3 / 6 + x ^ 5 / 30 :=
    le_of_hasDerivAt_le (by norm_num) (by norm_num)
      (fun x _ ↦ Real.hasDerivAt_sinh x)
      (fun x _ ↦ (((hasDerivAt_id x).add ((hasDerivAt_pow 3 x).div_const 6)).add
        ((hasDerivAt_pow 5 x).div_const 30)).congr_deriv (by simp only [Nat.cast_ofNat]; ring))
      h4
  have h6 : ∀ x ∈ Icc (0 : ℝ) 2, Real.cosh x ≤ 1 + x ^ 2 / 2 + x ^ 4 / 24 + x ^ 6 / 180 :=
    le_of_hasDerivAt_le (by norm_num) (by norm_num)
      (fun x _ ↦ Real.hasDerivAt_cosh x)
      (fun x _ ↦ ((((hasDerivAt_const x (1 : ℝ)).add ((hasDerivAt_pow 2 x).div_const 2)).add
        ((hasDerivAt_pow 4 x).div_const 24)).add
        ((hasDerivAt_pow 6 x).div_const 180)).congr_deriv (by simp only [Nat.cast_ofNat]; ring))
      h5
  have h7 : ∀ x ∈ Icc (0 : ℝ) 2,
      Real.sinh x ≤ x + x ^ 3 / 6 + x ^ 5 / 120 + x ^ 7 / 1260 :=
    le_of_hasDerivAt_le (by norm_num) (by norm_num)
      (fun x _ ↦ Real.hasDerivAt_sinh x)
      (fun x _ ↦ ((((hasDerivAt_id x).add ((hasDerivAt_pow 3 x).div_const 6)).add
        ((hasDerivAt_pow 5 x).div_const 120)).add
        ((hasDerivAt_pow 7 x).div_const 1260)).congr_deriv (by simp only [Nat.cast_ofNat]; ring))
      h6
  have hβ7 := h7 β ⟨hβ0, hβ2⟩
  have hβ2_le : β ^ 2 ≤ 4 := by nlinarith
  have hβ4_le : β ^ 4 ≤ 16 := by nlinarith [sq_nonneg β]
  have hβ3_nn : 0 ≤ β ^ 3 := pow_nonneg hβ0 3
  have htail : β ^ 3 / 6 + β ^ 5 / 120 + β ^ 7 / 1260 ≤ (7 / 32) * β ^ 3 := by
    have hpow : β ^ 3 / 6 + β ^ 5 / 120 + β ^ 7 / 1260 =
        β ^ 3 * (1 / 6 + β ^ 2 / 120 + β ^ 4 / 1260) := by ring
    rw [hpow]
    nlinarith
  linarith

private lemma besselI_zero_sub_one_ge_sq_div_four (β : ℝ) :
    β ^ 2 / 4 ≤ Real.besselI 0 β - 1 := by
  have hs := Real.hasSum_besselI_natCast 0 β
  simp only [Nat.cast_zero, add_zero] at hs
  have hle := hs.summable.sum_le_tsum (Finset.range 2) fun k _ ↦ by
    rw [pow_mul]; positivity
  rw [hs.tsum_eq, Finset.sum_range_succ, Finset.sum_range_one] at hle
  norm_num at hle
  linarith

private lemma besselI_one_one_lt : Real.besselI 1 1 ≤ 7 / 12 := by
  have hs := Real.hasSum_besselI_natCast 1 1
  simp only [Nat.cast_one] at hs
  have hshift := (hasSum_nat_add_iff' 1).mpr hs
  rw [Finset.sum_range_one] at hshift
  have hterm0 : (1 / 2 : ℝ) ^ (2 * 0 + 1) / ((Nat.factorial 0 : ℝ) * (Nat.factorial (0 + 1) : ℝ)) =
      1 / 2 := by norm_num
  rw [hterm0] at hshift
  have hgeom : HasSum (fun k : ℕ ↦ (1 / 16 : ℝ) * (1 / 4 : ℝ) ^ k) (1 / 12 : ℝ) := by
    have hg := (hasSum_geometric_of_lt_one (r := (1 / 4 : ℝ)) (by norm_num) (by norm_num)).mul_left
      (1 / 16 : ℝ)
    convert hg using 1; norm_num
  have hle : Real.besselI 1 1 - 1 / 2 ≤ 1 / 12 := by
    refine hasSum_le (fun k ↦ ?_) hshift hgeom
    have hf1 : (1 : ℝ) ≤ ((k + 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (k + 1)
    have hf2 : (2 : ℝ) ≤ ((k + 1 + 1).factorial : ℝ) := by
      have : 2 ≤ (k + 2).factorial := by
        rw [Nat.factorial_succ]; nlinarith [Nat.factorial_pos (k + 1)]
      exact_mod_cast this
    have hden : (2 : ℝ) ≤ ((k + 1).factorial : ℝ) * ((k + 1 + 1).factorial : ℝ) := by nlinarith
    have hnum : (1 / 2 : ℝ) ^ (2 * (k + 1) + 1) = (1 / 8 : ℝ) * (1 / 4 : ℝ) ^ k := by
      rw [show 2 * (k + 1) + 1 = 2 * k + 3 by omega, pow_add, pow_mul]; norm_num; ring
    rw [hnum]
    calc (1 / 8 : ℝ) * (1 / 4 : ℝ) ^ k / (((k + 1).factorial : ℝ) * ((k + 1 + 1).factorial : ℝ))
        ≤ (1 / 8 : ℝ) * (1 / 4 : ℝ) ^ k / 2 :=
          div_le_div_of_nonneg_left (by positivity) zero_lt_two hden
      _ = (1 / 16 : ℝ) * (1 / 4 : ℝ) ^ k := by ring
  linarith

private lemma one_le_sqrt_mul_exp_neg_mul_besselI_zero {x : ℝ} (hx : 1 ≤ x) :
    1 ≤ Real.sqrt (2 * Real.pi * x) * Real.exp (-x) * Real.besselI 0 x := by
  have hd0 : ∀ y : ℝ, 0 < y → HasDerivAt (Real.besselI 0) (Real.besselI 1 y) y := fun y hy ↦ by
    simpa [zero_add, zero_div, zero_mul, add_zero] using Real.hasDerivAt_besselI 0 hy.ne'
  have hd1 : ∀ y : ℝ, 0 < y →
      HasDerivAt (Real.besselI 1) (Real.besselI 0 y - Real.besselI 1 y / y) y := fun y hy ↦ by
    refine (Real.hasDerivAt_besselI 1 hy.ne').congr_deriv ?_
    have hrec := Real.besselI_sub_besselI 1 hy.ne'
    norm_num at hrec
    have h2 : Real.besselI (1 + 1 : ℝ) y = Real.besselI 0 y - 2 / y * Real.besselI 1 y := by
      norm_num; linarith
    rw [h2]; ring
  let g : ℝ → ℝ := fun y ↦ (y - 1 / 2) * Real.besselI 0 y - y * Real.besselI 1 y
  have hdg : ∀ y : ℝ, 0 < y →
      HasDerivAt g ((y - 1 / 2) * Real.besselI 1 y - (y - 1) * Real.besselI 0 y) y := fun y hy ↦ by
    have h1 := (((hasDerivAt_id y).sub_const (1 / 2 : ℝ)).mul (hd0 y hy))
    have h2 := ((hasDerivAt_id y).mul (hd1 y hy))
    refine (h1.sub h2).congr_deriv ?_
    dsimp only [id_eq]
    field_simp [hy.ne']; ring
  let h : ℝ → ℝ := fun y ↦ y ^ (-(1 / 2 : ℝ)) * Real.exp y * g y
  have hdh : ∀ y : ℝ, 0 < y →
      HasDerivAt h ((1 / 4 : ℝ) * y ^ (-(3 / 2 : ℝ)) * Real.exp y * Real.besselI 0 y) y := by
    intro y hy
    have hp : HasDerivAt (fun t : ℝ ↦ t ^ (-(1 / 2 : ℝ)))
        (-(1 / 2 : ℝ) * y ^ (-(3 / 2 : ℝ))) y := by
      have h1 := hasDerivAt_rpow_const (x := y) (p := -(1 / 2 : ℝ)) (Or.inl hy.ne')
      refine h1.congr_deriv ?_
      rw [show -(1 / 2 : ℝ) - 1 = -(3 / 2 : ℝ) by norm_num]
    have hprod := (hp.mul (Real.hasDerivAt_exp y)).mul (hdg y hy)
    refine hprod.congr_deriv ?_
    have hy_pow : y ^ (-(1 / 2 : ℝ)) = y ^ (-(3 / 2 : ℝ)) * y := by
      rw [← Real.rpow_add_one hy.ne', show -(3 / 2 : ℝ) + 1 = -(1 / 2 : ℝ) by norm_num]
    dsimp only [g, Pi.mul_apply]
    rw [hy_pow]; ring
  have hh_mono : MonotoneOn h (Ici 1) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 1)
      (fun y hy ↦ (hdh y (lt_of_lt_of_le zero_lt_one hy)).continuousAt.continuousWithinAt)
      (fun y hy ↦
        (hdh y (lt_of_lt_of_le zero_lt_one
          (interior_subset hy))).differentiableAt.differentiableWithinAt)
      (fun y hy ↦ by
        have hy_pos : 0 < y := lt_of_lt_of_le zero_lt_one (interior_subset hy)
        rw [(hdh y hy_pos).deriv]
        have hI0 : 0 < Real.besselI 0 y := Real.besselI_zero_left_pos y
        positivity)
  have hg1_pos : 0 < g 1 := by
    have hI0 : (5 / 4 : ℝ) ≤ Real.besselI 0 1 := by
      have := besselI_zero_sub_one_ge_sq_div_four 1; norm_num at this; linarith
    have hI1 := besselI_one_one_lt
    dsimp only [g]; linarith
  have hg_pos : ∀ y : ℝ, 1 ≤ y → 0 < g y := by
    intro y hy
    have hle := hh_mono le_rfl hy hy
    have hh1 : 0 < h 1 := by
      dsimp only [h]; rw [Real.one_rpow, one_mul]; exact mul_pos (Real.exp_pos 1) hg1_pos
    have hhy : 0 < y ^ (-(1 / 2 : ℝ)) * Real.exp y * g y := lt_of_lt_of_le hh1 hle
    have hfac : 0 < y ^ (-(1 / 2 : ℝ)) * Real.exp y :=
      mul_pos (Real.rpow_pos_of_pos (lt_of_lt_of_le zero_lt_one hy) _) (Real.exp_pos y)
    nlinarith
  let F : ℝ → ℝ := fun y ↦ Real.sqrt (2 * Real.pi * y) * Real.exp (-y) * Real.besselI 0 y
  have hdF : ∀ y : ℝ, 0 < y →
      HasDerivAt F (-(Real.sqrt (2 * Real.pi) / Real.sqrt y * Real.exp (-y) * g y)) y := by
    intro y hy
    have hsq : HasDerivAt (fun t : ℝ ↦ Real.sqrt (2 * Real.pi * t))
        ((2 * Real.pi) / (2 * Real.sqrt (2 * Real.pi * y))) y := by
      have hlin : HasDerivAt (fun t : ℝ ↦ 2 * Real.pi * t) (2 * Real.pi) y := by
        simpa using (hasDerivAt_id y).const_mul (2 * Real.pi)
      exact hlin.sqrt (by positivity)
    have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (-Real.exp (-y)) y :=
      ((Real.hasDerivAt_exp (-y)).comp y (hasDerivAt_id y).neg).congr_deriv (by simp)
    refine ((hsq.mul hexp).mul (hd0 y hy)).congr_deriv ?_
    have hsqrt_mul : Real.sqrt (2 * Real.pi * y) = Real.sqrt (2 * Real.pi) * Real.sqrt y :=
      Real.sqrt_mul (by positivity) y
    have hsq_2pi : Real.sqrt (2 * Real.pi) ^ 2 = 2 * Real.pi := Real.sq_sqrt (by positivity)
    have hsq_y : Real.sqrt y ^ 2 = y := Real.sq_sqrt hy.le
    have hne1 : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    have hne2 : Real.sqrt y ≠ 0 := (Real.sqrt_pos.mpr hy).ne'
    dsimp only [g, Pi.mul_apply]
    simp_rw [hsqrt_mul]
    field_simp [hne1, hne2]
    rw [hsq_2pi, hsq_y]
    ring
  have hF_anti : AntitoneOn F (Ici 1) :=
    antitoneOn_of_deriv_nonpos (convex_Ici 1)
      (fun y hy ↦ (hdF y (lt_of_lt_of_le zero_lt_one hy)).continuousAt.continuousWithinAt)
      (fun y hy ↦
        (hdF y (lt_of_lt_of_le zero_lt_one
          (interior_subset hy))).differentiableAt.differentiableWithinAt)
      (fun y hy ↦ by
        have hy1 : 1 ≤ y := interior_subset hy
        have hy_pos : 0 < y := lt_of_lt_of_le zero_lt_one hy1
        rw [(hdF y hy_pos).deriv]
        have hpos : 0 < Real.sqrt (2 * Real.pi) / Real.sqrt y * Real.exp (-y) * g y :=
          mul_pos (mul_pos (div_pos (Real.sqrt_pos.mpr (by positivity))
            (Real.sqrt_pos.mpr hy_pos)) (Real.exp_pos _)) (hg_pos y hy1)
        linarith)
  have hlim : Tendsto F atTop (𝓝 1) := Real.tendsto_sqrt_mul_exp_neg_mul_besselI 0
  refine le_of_tendsto hlim ?_
  filter_upwards [eventually_ge_atTop x] with y hy
  exact hF_anti hx (hx.trans hy) hy

private lemma sqrt_two_mul_sinh_sub_le {β : ℝ} (hβ : 0 < β) :
    Real.sqrt 2 * (Real.sinh β - β) ≤
      Real.sqrt Real.pi * Real.sqrt β * (Real.besselI 0 β - 1) := by
  by_cases hβ2 : β ≤ 2
  · have hsinh := sinh_sub_le_small hβ.le hβ2
    have hI0 := besselI_zero_sub_one_ge_sq_div_four β
    have hsqrt_le : Real.sqrt 2 * Real.sqrt β ≤ 2 := by
      have h1 : Real.sqrt β ≤ Real.sqrt 2 := Real.sqrt_le_sqrt hβ2
      nlinarith [Real.mul_self_sqrt zero_le_two, Real.sqrt_nonneg 2]
    have hpi_gt : (7 / 4 : ℝ) < Real.sqrt Real.pi := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 7 / 4)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by linarith [Real.pi_gt_d2])
    have hsq_β : Real.sqrt β * Real.sqrt β = β := Real.mul_self_sqrt hβ.le
    have hβ_pow : β ^ 3 = (Real.sqrt β * β ^ 2) * Real.sqrt β := by nlinarith
    have h1 : Real.sqrt 2 * (Real.sinh β - β) ≤ Real.sqrt 2 * ((7 / 32) * β ^ 3) :=
      mul_le_mul_of_nonneg_left hsinh (Real.sqrt_nonneg 2)
    have h2 : Real.sqrt 2 * ((7 / 32) * β ^ 3) ≤ (7 / 16) * (Real.sqrt β * β ^ 2) := by
      rw [hβ_pow]
      have hnn : 0 ≤ Real.sqrt β * β ^ 2 := by positivity
      nlinarith
    have h3 : (7 / 16) * (Real.sqrt β * β ^ 2) ≤ Real.sqrt Real.pi * Real.sqrt β * (β ^ 2 / 4) := by
      have hnn : 0 ≤ Real.sqrt β * β ^ 2 := by positivity
      nlinarith
    have h4 : Real.sqrt Real.pi * Real.sqrt β * (β ^ 2 / 4) ≤
        Real.sqrt Real.pi * Real.sqrt β * (Real.besselI 0 β - 1) :=
      mul_le_mul_of_nonneg_left hI0 (by positivity)
    linarith
  · push Not at hβ2
    have hF := one_le_sqrt_mul_exp_neg_mul_besselI_zero (by linarith : 1 ≤ β)
    have hexp_le : Real.exp β ≤ Real.sqrt (2 * Real.pi * β) * Real.besselI 0 β := by
      have h := mul_le_mul_of_nonneg_right hF (Real.exp_pos β).le
      have hcancel : Real.exp (-β) * Real.exp β = 1 := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      have hlhs : Real.sqrt (2 * Real.pi * β) * Real.exp (-β) * Real.besselI 0 β * Real.exp β =
          Real.sqrt (2 * Real.pi * β) * Real.besselI 0 β := by
        calc Real.sqrt (2 * Real.pi * β) * Real.exp (-β) * Real.besselI 0 β * Real.exp β
            = Real.sqrt (2 * Real.pi * β) * Real.besselI 0 β * (Real.exp (-β) * Real.exp β) := by
              ring
          _ = Real.sqrt (2 * Real.pi * β) * Real.besselI 0 β := by rw [hcancel, mul_one]
      linarith
    have h2sinh : 2 * Real.sinh β ≤ Real.exp β := by
      rw [Real.sinh_eq]; linarith [Real.exp_pos (-β)]
    have hsqrt_split : Real.sqrt (2 * Real.pi * β) =
        Real.sqrt 2 * (Real.sqrt Real.pi * Real.sqrt β) := by
      rw [Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * Real.pi),
        Real.sqrt_mul zero_le_two, mul_assoc]
    have hfirst : Real.sqrt 2 * Real.sinh β ≤
        Real.sqrt Real.pi * Real.sqrt β * Real.besselI 0 β := by
      have h2eq : 2 * Real.sinh β = Real.sqrt 2 * (Real.sqrt 2 * Real.sinh β) := by
        calc 2 * Real.sinh β = (Real.sqrt 2 * Real.sqrt 2) * Real.sinh β := by
              rw [Real.mul_self_sqrt zero_le_two]
          _ = Real.sqrt 2 * (Real.sqrt 2 * Real.sinh β) := by ring
      rw [hsqrt_split] at hexp_le
      have hle : Real.sqrt 2 * (Real.sqrt 2 * Real.sinh β) ≤
          Real.sqrt 2 * (Real.sqrt Real.pi * Real.sqrt β * Real.besselI 0 β) := by
        linarith
      exact le_of_mul_le_mul_left hle (Real.sqrt_pos.mpr zero_lt_two)
    have hsecond : Real.sqrt Real.pi * Real.sqrt β ≤ Real.sqrt 2 * β := by
      have hpi_lt : Real.pi * β ≤ 2 * β ^ 2 := by nlinarith [Real.pi_lt_four]
      have hsq := Real.sqrt_le_sqrt hpi_lt
      rw [Real.sqrt_mul Real.pi_pos.le, Real.sqrt_mul zero_le_two, Real.sqrt_sq hβ.le] at hsq
      exact hsq
    linarith

/-- Worst-case robustness bound for the continuous Kaiser–Bessel regularized Shannon sampling
formula: the
perturbation amplification grows uniformly as `O(√m)`. -/
theorem cKBRegShannon_robustness {N L lam : ℝ} (hN : 0 < N) (hlam : 0 < lam)
    (hL : L = N * (1 + lam)) {m : ℕ} (hm : 2 ≤ m) (f : ℝ → ℂ) {ε : ℝ} (hε : 0 ≤ ε)
    {ε_seq : ℤ → ℂ} (hε_bound : ∀ k : ℤ, ‖ε_seq k‖ ≤ ε) (t : ℝ) :
    ‖regShannonNoisySum L (cKBWindow N L m) (fun k ↦ f ((k : ℝ) / L) + ε_seq k) t -
        regShannonSum L (cKBWindow N L m) f t‖ ≤
      ε * (2 + Real.sqrt ((2 + 2 * lam) / lam) * Real.sqrt (m : ℝ)) := by
  have hNL : N < L := by rw [hL]; nlinarith
  have hL_pos : 0 < L := lt_trans hN hNL
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  set β : ℝ := windowBeta N L m
  have hβ_eq : β = Real.pi * (m : ℝ) * lam / (1 + lam) := by
    dsimp only [β]
    rw [windowBeta_apply, hL]
    have h1lam : 1 + lam ≠ 0 := by linarith
    field_simp [hN.ne', h1lam]
    ring
  have hβ_pos : 0 < β := by rw [hβ_eq]; positivity
  have hI0_pos : 0 < Real.besselI 0 β - 1 := by
    have := besselI_zero_sub_one_ge_sq_div_four β; nlinarith [sq_pos_of_pos hβ_pos]
  have hbase := regShannon_robustness hL_pos hm (cKBWindow_mem_isTimeWindow hN hNL hm) f hε
    hε_bound t
  have hft := cKBWindow_fourierTransform hN hNL hm 0
  rw [cKBWindowFT_apply] at hft
  simp only [mul_zero, zero_mul, Real.cos_zero, mul_one, abs_zero, zero_lt_one, ↓reduceIte,
    zero_pow (by norm_num : 2 ≠ 0), sub_zero, Real.sqrt_one, Real.sinc_zero] at hft
  have hLint : L * ∫ s : ℝ, cKBWindow N L m s =
      (2 * (m : ℝ) * (Real.sinh β - β)) / (β * (Real.besselI 0 β - 1)) := by
    rw [hft]
    dsimp only [β]
    field_simp [hL_pos.ne', hβ_pos.ne', hI0_pos.ne']
  have hcoeff_eq : Real.sqrt (2 * Real.pi) * (m : ℝ) / Real.sqrt β =
      Real.sqrt ((2 + 2 * lam) / lam) * Real.sqrt (m : ℝ) := by
    have hLHS_nn : 0 ≤ Real.sqrt (2 * Real.pi) * (m : ℝ) / Real.sqrt β := by positivity
    have hRHS_nn : 0 ≤ Real.sqrt ((2 + 2 * lam) / lam) * Real.sqrt (m : ℝ) := by positivity
    rw [← Real.sqrt_sq hLHS_nn, ← Real.sqrt_sq hRHS_nn]
    congr 1
    rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hβ_pos.le,
      Real.sq_sqrt (by positivity), Real.sq_sqrt hm_pos.le, hβ_eq]
    have h1lam : 1 + lam ≠ 0 := by linarith
    field_simp [Real.pi_ne_zero, hm_pos.ne', hlam.ne', h1lam]
  have hbound : L * ∫ s : ℝ, cKBWindow N L m s ≤
      Real.sqrt ((2 + 2 * lam) / lam) * Real.sqrt (m : ℝ) := by
    rw [hLint, ← hcoeff_eq, div_le_div_iff₀ (mul_pos hβ_pos hI0_pos) (Real.sqrt_pos.mpr hβ_pos)]
    have hkey := sqrt_two_mul_sinh_sub_le hβ_pos
    have hsq_2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
    have hsq_β : Real.sqrt β * Real.sqrt β = β := Real.mul_self_sqrt hβ_pos.le
    have h2pi : Real.sqrt (2 * Real.pi) = Real.sqrt 2 * Real.sqrt Real.pi :=
      Real.sqrt_mul zero_le_two Real.pi
    rw [h2pi]
    calc 2 * (m : ℝ) * (Real.sinh β - β) * Real.sqrt β
        = (m : ℝ) * (Real.sqrt 2 * Real.sqrt β) * (Real.sqrt 2 * (Real.sinh β - β)) := by
          calc 2 * (m : ℝ) * (Real.sinh β - β) * Real.sqrt β
              = (m : ℝ) * ((Real.sqrt 2 * Real.sqrt 2) * Real.sqrt β) * (Real.sinh β - β) := by
                rw [hsq_2]; ring
            _ = (m : ℝ) * (Real.sqrt 2 * Real.sqrt β) * (Real.sqrt 2 * (Real.sinh β - β)) := by
                ring
      _ ≤ (m : ℝ) * (Real.sqrt 2 * Real.sqrt β) *
            (Real.sqrt Real.pi * Real.sqrt β * (Real.besselI 0 β - 1)) :=
          mul_le_mul_of_nonneg_left hkey (by positivity)
      _ = Real.sqrt 2 * Real.sqrt Real.pi * (m : ℝ) * (β * (Real.besselI 0 β - 1)) := by
          calc (m : ℝ) * (Real.sqrt 2 * Real.sqrt β) *
                (Real.sqrt Real.pi * Real.sqrt β * (Real.besselI 0 β - 1))
              = Real.sqrt 2 * Real.sqrt Real.pi * (m : ℝ) *
                  ((Real.sqrt β * Real.sqrt β) * (Real.besselI 0 β - 1)) := by ring
            _ = Real.sqrt 2 * Real.sqrt Real.pi * (m : ℝ) * (β * (Real.besselI 0 β - 1)) := by
                rw [hsq_β]
  exact hbase.trans (mul_le_mul_of_nonneg_left (by linarith) hε)

end Papers.arxiv_2306_17594

end
