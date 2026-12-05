module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Swarnalipa Datta, Arijit Ghosh, Chandrima
   Kayal, Manaswi Paraashar, Manmatha Roy, "Spectral Norm, Economical Sieve, and Linear
   Invariance Testing of Boolean Functions", arXiv:2308.02662, https://arxiv.org/abs/2308.02662.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.BooleanAnalysis.SignApproximation
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2308_02662.Defs
import CslibFrontier.Foundations.Data.BitString.Basic
import CslibFrontier.Probability.Concentration
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Projection
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bruck–Smolensky / Haviv–Regev Spectral Approximation and Linear Compression

This module formalizes the spectral approximation lemmas in Section 3
(`section: Communication protocol for linear isomorphism testing`) of `arXiv:2308.02662`:

- `havivRegev_subset_counterexample`: a counterexample for all `n ≥ 1` showing that the literal
  subset wording in Lemma `lemma: Bruck Smolensky` (requiring a *subset* `𝒮 ⊆ 𝔽₂ⁿ` rather than a
  multiset/list of sampled characters) is false.
- `havivRegev_multiset_approx`: the repaired multiset version of Lemma `lemma: Bruck Smolensky`
  (Haviv–Regev 2015 / Bruck–Smolensky 1992), proved unconditionally under standard Lean axioms via
  Hoeffding's inequality and probabilistic averaging.
- `bs_approx_spectral`: Lemma `lemma: BS approximation` (approximate spectral norm variant).
- `exists_gl_compress_characters`: the linear-algebraic compression step (Step 3 of Algorithm 1)
  mapping the span of `m` characters into the first `min m n` coordinate basis vectors via
  `GL_n(𝔽₂)`.
-/

public section

namespace Papers.arxiv_2308_02662

open Cslib Cslib.BitString Cslib.Probability Finset Matrix
open scoped BigOperators ENNReal

/-! ### Counterexample to the literal subset wording of Lemma `lemma: Bruck Smolensky` -/

/-- Counterexample for every `n ≥ 1` to the literal subset reading of Lemma `lemma: Bruck Smolensky`
in `arXiv:2308.02662` (`main.tex:405-415`): taking `p(x) = 2/3 + (1/3) χ_{0}(x)` (which has
`‖p‖₁ = 1`), `δ = 1/1000 ∈ (0, 1/2]`, and `ε = 1/10 > 0`, no nonempty subset `𝒮 ⊆ 𝔽₂ⁿ` with unit
signs `a_S ∈ {-1, 1}` approximates `p` within `ε` on all but a `δ` fraction of `𝔽₂ⁿ`. -/
theorem havivRegev_subset_counterexample {n : ℕ} (hn : 1 ≤ n) :
    ∃ (p : BitString n → ℝ) (δ ε : ℝ),
      0 < δ ∧ δ ≤ 1 / 2 ∧ 0 < ε ∧ spectralNorm p = 1 ∧
      ∀ (𝒮 : Finset (Finset (Fin n))), 𝒮.Nonempty → ∀ (a : Finset (Fin n) → Bool),
        let q : BitString n → ℝ := fun x ↦
          (spectralNorm p / (#𝒮 : ℝ)) * ∑ S ∈ 𝒮, signVal (a S) * chi ℝ S x
        δ < (#{x : BitString n | ε ≤ |p x - q x|} : ℝ) / (2 : ℝ) ^ n := by
  let i0 : Fin n := ⟨0, hn⟩
  let p : BitString n → ℝ := fun x ↦ (2 / 3 : ℝ) + (1 / 3 : ℝ) * chi ℝ {i0} x
  have hfc : ∀ S : Finset (Fin n),
      fourierCoeff p S = (if S = ∅ then (2 / 3 : ℝ) else 0) +
        (if {i0} = S then (1 / 3 : ℝ) else 0) := by
    intro S
    simp only [p, fourierCoeff_add, fourierCoeff_const, fourierCoeff_const_mul, fourierCoeff_chi,
      mul_ite, mul_one, mul_zero]
  have hpnorm : spectralNorm p = 1 := by
    rw [spectralNorm_eq_sum]
    have hne : ({i0} : Finset (Fin n)) ≠ ∅ := Finset.singleton_ne_empty i0
    have hpt (S : Finset (Fin n)) :
        |fourierCoeff p S| =
          (if S = ∅ then (2 / 3 : ℝ) else 0) + (if S = {i0} then (1 / 3 : ℝ) else 0) := by
      rw [hfc S]
      by_cases h0 : S = ∅
      · subst h0
        simp [hne]
        norm_num
      · by_cases h1 : S = {i0}
        · subst h1
          simp [hne]
        · have h1' : {i0} ≠ S := Ne.symm h1
          simp [h0, h1, h1']
    simp only [hpt, sum_add_distrib, sum_ite_eq', mem_univ, ite_true]
    norm_num
  refine ⟨p, 1 / 1000, 1 / 10, by norm_num, by norm_num, by norm_num, hpnorm, ?_⟩
  intro 𝒮 h𝒮 a
  dsimp only
  set q : BitString n → ℝ := fun x ↦
    (spectralNorm p / (#𝒮 : ℝ)) * ∑ S ∈ 𝒮, signVal (a S) * chi ℝ S x
  have hk_pos : (0 : ℝ) < (#𝒮 : ℝ) := Nat.cast_pos.mpr h𝒮.card_pos
  have hfc_q : fourierCoeff q ∅ =
      (if ∅ ∈ 𝒮 then signVal (a ∅) else 0) / (#𝒮 : ℝ) := by
    have hq_eq : q = fun x ↦ ∑ S ∈ 𝒮, ((1 / (#𝒮 : ℝ)) * signVal (a S)) * chi ℝ S x := by
      funext x
      simp only [q, hpnorm, mul_sum, mul_assoc]
    rw [hq_eq]
    simp only [fourierCoeff, sum_mul, mul_assoc]
    rw [expect_sum_comm]
    simp only [← mul_expect, expect_chi_mul_chi, mul_ite, mul_one, mul_zero]
    rw [sum_ite_eq']
    by_cases hmem : ∅ ∈ 𝒮 <;> simp [hmem, div_eq_inv_mul]
  have hgap : (1 / 6 : ℝ) ≤ |fourierCoeff p ∅ - fourierCoeff q ∅| := by
    have hp0 : fourierCoeff p ∅ = 2 / 3 := by
      rw [hfc ∅]
      have hne : ({i0} : Finset (Fin n)) ≠ ∅ := Finset.singleton_ne_empty i0
      simp [hne]
    rw [hp0, hfc_q]
    by_cases hmem : ∅ ∈ 𝒮
    · simp only [hmem, ↓reduceIte]
      cases a ∅
      · simp only [signVal_false]
        have hk : #𝒮 = 1 ∨ #𝒮 = 2 ∨ 3 ≤ #𝒮 := by
          have := h𝒮.card_pos; omega
        rcases hk with h1 | h2 | h3
        · rw [h1]; norm_num
        · rw [h2]; norm_num
        · have hk3 : (3 : ℝ) ≤ (#𝒮 : ℝ) := by exact_mod_cast h3
          have hinv : (1 : ℝ) / (#𝒮 : ℝ) ≤ 1 / 3 :=
            one_div_le_one_div_of_le (by norm_num) hk3
          rw [abs_of_nonneg (by linarith)]
          linarith
      · simp only [signVal_true]
        have hpos : (0 : ℝ) < 1 / (#𝒮 : ℝ) := one_div_pos.mpr hk_pos
        rw [show (2 / 3 : ℝ) - (-1) / (#𝒮 : ℝ) = 2 / 3 + 1 / (#𝒮 : ℝ) by ring,
          abs_of_pos (by linarith)]
        linarith
    · simp only [hmem, ↓reduceIte, zero_div, sub_zero]
      norm_num
  have hL2_lower : (1 / 36 : ℝ) ≤ 𝔼 x : BitString n, (p x - q x) ^ 2 := by
    rw [expect_sq_eq_sum_fourierCoeff_sq]
    have hsingle : fourierCoeff (fun x ↦ p x - q x) ∅ ^ 2 ≤
        ∑ S : Finset (Fin n), fourierCoeff (fun x ↦ p x - q x) S ^ 2 :=
      single_le_sum (fun _ _ ↦ sq_nonneg _) (mem_univ ∅)
    refine le_trans ?_ hsingle
    rw [fourierCoeff_sub, ← sq_abs]
    nlinarith
  have hpt_le : ∀ x : BitString n, |p x - q x| ≤ 2 := by
    intro x
    have hp_le : |p x| ≤ 1 := by
      have := abs_le_spectralNorm p x
      rwa [hpnorm] at this
    have hq_le : |q x| ≤ 1 := by
      simp only [q, hpnorm, abs_mul, abs_div, abs_one, abs_of_pos hk_pos]
      have hsum : |∑ S ∈ 𝒮, signVal (a S) * chi ℝ S x| ≤ (#𝒮 : ℝ) := by
        calc |∑ S ∈ 𝒮, signVal (a S) * chi ℝ S x|
            ≤ ∑ S ∈ 𝒮, |signVal (a S) * chi ℝ S x| := abs_sum_le_sum_abs _ _
          _ = ∑ _S ∈ 𝒮, (1 : ℝ) := sum_congr rfl fun S _ ↦ by simp
          _ = (#𝒮 : ℝ) := by simp
      calc (1 / (#𝒮 : ℝ)) * |∑ S ∈ 𝒮, signVal (a S) * chi ℝ S x|
          ≤ (1 / (#𝒮 : ℝ)) * (#𝒮 : ℝ) := by gcongr
        _ = 1 := one_div_mul_cancel hk_pos.ne'
    calc |p x - q x| ≤ |p x| + |q x| := abs_sub _ _
      _ ≤ 1 + 1 := add_le_add hp_le hq_le
      _ = 2 := by norm_num
  by_contra hle
  push Not at hle
  have hL2_upper : 𝔼 x : BitString n, (p x - q x) ^ 2 ≤
      (1 / 10 : ℝ) ^ 2 + 4 * ((#{x : BitString n | (1 / 10 : ℝ) ≤ |p x - q x|} : ℝ) /
        (2 : ℝ) ^ n) := by
    have hpoint (x : BitString n) :
        (p x - q x) ^ 2 ≤ (1 / 10 : ℝ) ^ 2 +
          4 * (if (1 / 10 : ℝ) ≤ |p x - q x| then (1 : ℝ) else 0) := by
      by_cases hx : (1 / 10 : ℝ) ≤ |p x - q x|
      · simp only [hx, ↓reduceIte, mul_one]
        have h2 := hpt_le x
        rw [← sq_abs]
        nlinarith [abs_nonneg (p x - q x)]
      · simp only [hx, ↓reduceIte, mul_zero, add_zero]
        push Not at hx
        rw [← sq_abs]
        nlinarith [abs_nonneg (p x - q x)]
    calc 𝔼 x : BitString n, (p x - q x) ^ 2
        ≤ 𝔼 x : BitString n, ((1 / 10 : ℝ) ^ 2 +
            4 * (if (1 / 10 : ℝ) ≤ |p x - q x| then (1 : ℝ) else 0)) :=
          expect_le_expect fun x _ ↦ hpoint x
      _ = (1 / 10 : ℝ) ^ 2 + 4 * 𝔼 x : BitString n,
            (if (1 / 10 : ℝ) ≤ |p x - q x| then (1 : ℝ) else 0) := by
          rw [expect_add_distrib, Fintype.expect_const, ← mul_expect]
      _ = (1 / 10 : ℝ) ^ 2 + 4 * ((#{x : BitString n | (1 / 10 : ℝ) ≤ |p x - q x|} : ℝ) /
            (2 : ℝ) ^ n) := by
          rw [expect_eq_sum_div_card]
          congr 2
          rw [card_filter, Nat.cast_sum]
          congr 1
          · refine sum_congr rfl fun x _ ↦ ?_
            split_ifs <;> simp
          · simp only [card_univ, BitString.card, Nat.cast_pow, Nat.cast_ofNat]
  linarith

/-! ### Repaired multiset Haviv–Regev / Bruck–Smolensky lemma -/

/-- Exact sample count used in the multiset Haviv–Regev / Bruck–Smolensky lemma. -/
noncomputable def havivRegevSampleCount (normL1 ε δ : ℝ) : ℕ :=
  max 1 (Nat.ceil (2 * normL1 ^ 2 / ε ^ 2 * Real.log (2 / δ)) + 1)

/-- Sample count is always positive. -/
theorem havivRegevSampleCount_pos (normL1 ε δ : ℝ) :
    0 < havivRegevSampleCount normL1 ε δ :=
  lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)

/-- Sample count strictly exceeds `2 · normL1² / ε² · log (2 / δ)`. -/
theorem havivRegevSampleCount_gt (normL1 ε δ : ℝ) :
    2 * normL1 ^ 2 / ε ^ 2 * Real.log (2 / δ) < (havivRegevSampleCount normL1 ε δ : ℝ) := by
  have h1 : (Nat.ceil (2 * normL1 ^ 2 / ε ^ 2 * Real.log (2 / δ)) + 1 : ℕ) ≤
      havivRegevSampleCount normL1 ε δ := le_max_right _ _
  have h2 : 2 * normL1 ^ 2 / ε ^ 2 * Real.log (2 / δ) ≤
      (Nat.ceil (2 * normL1 ^ 2 / ε ^ 2 * Real.log (2 / δ)) : ℝ) := Nat.le_ceil _
  have h3 : (Nat.ceil (2 * normL1 ^ 2 / ε ^ 2 * Real.log (2 / δ)) : ℝ) + 1 ≤
      (havivRegevSampleCount normL1 ε δ : ℝ) := by exact_mod_cast h1
  linarith

/-- General-`m` form of Lemma `lemma: Bruck Smolensky` (Haviv & Regev 2015, Bruck & Smolensky
1992; multiset form): for any `m > 0` strictly exceeding `2 ‖p‖₁² / ε² · log(2/δ)`, there exist
`m` characters `S : Fin m → Finset (Fin n)` and signs `a : Fin m → Bool` such that strictly fewer
than a `δ` fraction of points `x ∈ 𝔽₂ⁿ` fail
`|p(x) - (‖p‖₁ / m) ∑_j (-1)^{a_j} χ_{S_j}(x)| < ε`. -/
theorem havivRegev_multiset_approx_of_gt {n m : ℕ} (p : BitString n → ℝ) {δ ε : ℝ}
    (hδ : 0 < δ) (hε : 0 < ε) (hm_pos : 0 < m)
    (hm_gt : 2 * spectralNorm p ^ 2 / ε ^ 2 * Real.log (2 / δ) < (m : ℝ)) :
    ∃ (S : Fin m → Finset (Fin n)) (a : Fin m → Bool),
      (#{x : BitString n | ε ≤ |p x - (spectralNorm p / (m : ℝ)) *
          ∑ j : Fin m, signVal (a j) * chi ℝ (S j) x|} : ℝ) / (2 : ℝ) ^ n < δ := by
  classical
  have hm_posR : (0 : ℝ) < m := Nat.cast_pos.mpr hm_pos
  rcases eq_or_lt_of_le (spectralNorm_nonneg p) with hzero | hnorm_pos
  · refine ⟨fun _ ↦ ∅, fun _ ↦ false, ?_⟩
    have hp0 : ∀ x : BitString n, p x = 0 := fun x ↦ by
      have h := abs_le_spectralNorm p x
      rw [← hzero] at h
      exact abs_nonpos_iff.mp h
    have hempty : ({x : BitString n | ε ≤ |p x - (spectralNorm p / (m : ℝ)) *
        ∑ j : Fin m, signVal false * chi ℝ ∅ x|} : Finset (BitString n)) = ∅ := by
      ext x
      simp only [mem_filter, mem_univ, true_and, hp0, ← hzero, zero_div, zero_mul, sub_zero,
        abs_zero, notMem_empty, iff_false, not_le]
      exact hε
    rw [hempty, card_empty, Nat.cast_zero, zero_div]
    exact hδ
  · set L := spectralNorm p with hL_def
    have hsum_prob : ∑ T : Finset (Fin n), ENNReal.ofReal (|fourierCoeff p T| / L) = 1 := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by positivity), ← sum_div,
        ← spectralNorm_eq_sum p, ← hL_def, div_self hnorm_pos.ne', ENNReal.ofReal_one]
    let μ : PMF (Finset (Fin n)) :=
      PMF.ofFintype (fun T ↦ ENNReal.ofReal (|fourierCoeff p T| / L)) hsum_prob
    let sgn : Finset (Fin n) → Bool := fun T ↦ decide (fourierCoeff p T < 0)
    have hsgn_mul (T : Finset (Fin n)) :
        signVal (sgn T) * |fourierCoeff p T| = fourierCoeff p T := by
      dsimp only [sgn]
      by_cases hneg : fourierCoeff p T < 0
      · simp [hneg, abs_of_neg hneg]
      · simp [hneg, abs_of_nonneg (not_lt.mp hneg)]
    let P : PMF (Fin m → Finset (Fin n)) := PMF.pi fun _ : Fin m ↦ μ
    let bad (ω : Fin m → Finset (Fin n)) (x : BitString n) : Prop :=
      ε ≤ |p x - (L / (m : ℝ)) * ∑ j : Fin m, signVal (sgn (ω j)) * chi ℝ (ω j) x|
    have hpoint_lt (x : BitString n) :
        (P.toOuterMeasure {ω | bad ω x}).toReal < δ := by
      let sx : Finset (Fin n) → ℝ := fun T ↦ signVal (sgn T) * chi ℝ T x
      have hsx_le (T : Finset (Fin n)) : |sx T| ≤ 1 := by simp [sx]
      have hmean : ∑ T : Finset (Fin n), (μ T).toReal * sx T = p x / L := by
        have hterm (T : Finset (Fin n)) :
            (μ T).toReal * sx T = fourierCoeff p T * chi ℝ T x / L := by
          simp only [μ, PMF.ofFintype_apply, ENNReal.toReal_ofReal (div_nonneg (abs_nonneg _)
            hnorm_pos.le), sx]
          calc |fourierCoeff p T| / L * (signVal (sgn T) * chi ℝ T x)
              = (signVal (sgn T) * |fourierCoeff p T|) * chi ℝ T x / L := by ring
            _ = fourierCoeff p T * chi ℝ T x / L := by rw [hsgn_mul]
        simp_rw [hterm, ← sum_div, sum_fourierCoeff_mul_chi]
      have hevent : {ω : Fin m → Finset (Fin n) | bad ω x} =
          {ω | ε / L ≤ |(∑ j : Fin m, sx (ω j)) / (m : ℝ) -
            ∑ T : Finset (Fin n), (μ T).toReal * sx T|} := by
        ext ω
        simp only [Set.mem_ofPred_eq, bad, hmean, sx]
        have hdiff : p x - (L / (m : ℝ)) * ∑ j : Fin m, signVal (sgn (ω j)) * chi ℝ (ω j) x =
            -(L * ((∑ j : Fin m, signVal (sgn (ω j)) * chi ℝ (ω j) x) / (m : ℝ) - p x / L)) := by
          field_simp [hnorm_pos.ne', hm_posR.ne']
          ring
        rw [hdiff, abs_neg, abs_mul, abs_of_pos hnorm_pos]
        exact (div_le_iff₀' hnorm_pos).symm
      have hhoeff := PMF.pi_abs_sum_div_sub_sum_mul_ge_le (m := m) μ sx hsx_le
        (div_nonneg hε.le hnorm_pos.le)
      rw [← hevent] at hhoeff
      have hreal : (P.toOuterMeasure {ω | bad ω x}).toReal ≤
          2 * Real.exp (-((m : ℝ) * (ε / L) ^ 2) / 2) := by
        have hne := PMF.toOuterMeasure_ne_top P {ω | bad ω x}
        exact (ENNReal.le_ofReal_iff_toReal_le hne (by positivity)).mp hhoeff
      refine lt_of_le_of_lt hreal ?_
      have hexp_lt : -((m : ℝ) * (ε / L) ^ 2) / 2 < -Real.log (2 / δ) := by
        have hpos : 0 < (ε / L) ^ 2 / 2 := by positivity
        have hmul := mul_lt_mul_of_pos_right hm_gt hpos
        have hlhs : 2 * L ^ 2 / ε ^ 2 * Real.log (2 / δ) * ((ε / L) ^ 2 / 2) =
            Real.log (2 / δ) := by
          field_simp [hε.ne', hnorm_pos.ne']
        have hrhs : (m : ℝ) * ((ε / L) ^ 2 / 2) = (m : ℝ) * (ε / L) ^ 2 / 2 := by ring
        linarith
      calc 2 * Real.exp (-((m : ℝ) * (ε / L) ^ 2) / 2)
          < 2 * Real.exp (-Real.log (2 / δ)) := by gcongr
        _ = 2 * (2 / δ)⁻¹ := by rw [Real.exp_neg, Real.exp_log (by positivity)]
        _ = δ := by field_simp [hδ.ne']
    let badFrac (ω : Fin m → Finset (Fin n)) : ℝ :=
      (#{x : BitString n | bad ω x} : ℝ) / (2 : ℝ) ^ n
    have havg : ∑ ω : Fin m → Finset (Fin n), (P ω).toReal * badFrac ω < δ := by
      have hcard : (#(univ : Finset (BitString n)) : ℝ) = (2 : ℝ) ^ n := by
        simp only [card_univ, BitString.card, Nat.cast_pow, Nat.cast_ofNat]
      have hswap : ∑ ω : Fin m → Finset (Fin n), (P ω).toReal * badFrac ω =
          𝔼 x : BitString n, (P.toOuterMeasure {ω | bad ω x}).toReal := by
        rw [expect_eq_sum_div_card, hcard]
        dsimp only [badFrac]
        simp_rw [← mul_div_assoc]
        rw [← sum_div]
        congr 1
        simp_rw [card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, mul_sum,
          mul_ite, mul_one, mul_zero]
        rw [sum_comm]
        refine sum_congr rfl fun x _ ↦ ?_
        rw [PMF.toOuterMeasure_apply_toReal]
        rfl
      rw [hswap, expect_eq_sum_div_card, hcard]
      have hsum_lt : ∑ x : BitString n, (P.toOuterMeasure {ω | bad ω x}).toReal <
          ∑ _x : BitString n, δ :=
        sum_lt_sum_of_nonempty univ_nonempty fun x _ ↦ hpoint_lt x
      rw [div_lt_iff₀ (by positivity)]
      simpa [sum_const, nsmul_eq_mul, hcard, mul_comm] using hsum_lt
    have hexists : ∃ ω : Fin m → Finset (Fin n), badFrac ω < δ := by
      by_contra hno
      push Not at hno
      have hge : δ ≤ ∑ ω : Fin m → Finset (Fin n), (P ω).toReal * badFrac ω := by
        calc δ = (∑ ω : Fin m → Finset (Fin n), (P ω).toReal) * δ := by
              rw [PMF.sum_toReal, one_mul]
          _ = ∑ ω : Fin m → Finset (Fin n), (P ω).toReal * δ := sum_mul ..
          _ ≤ ∑ ω : Fin m → Finset (Fin n), (P ω).toReal * badFrac ω :=
              sum_le_sum fun ω _ ↦ mul_le_mul_of_nonneg_left (hno ω) ENNReal.toReal_nonneg
      linarith
    obtain ⟨ω, hω⟩ := hexists
    exact ⟨ω, fun j ↦ sgn (ω j), hω⟩

/-- Lemma `lemma: Bruck Smolensky` (Haviv & Regev 2015, Bruck & Smolensky 1992; multiset form):
for every `p : 𝔽₂ⁿ → ℝ`, `δ > 0`, and `ε > 0`, letting
`m = havivRegevSampleCount ‖p‖₁ ε δ = O(‖p‖₁² / ε² · log(2/δ))`, there exist `m` characters
`S : Fin m → Finset (Fin n)` and signs `a : Fin m → Bool` such that strictly fewer than a `δ`
fraction of points `x ∈ 𝔽₂ⁿ` fail `|p(x) - (‖p‖₁ / m) ∑_j (-1)^{a_j} χ_{S_j}(x)| < ε`. -/
theorem havivRegev_multiset_approx {n : ℕ} (p : BitString n → ℝ) {δ ε : ℝ}
    (hδ : 0 < δ) (hε : 0 < ε) :
    let m := havivRegevSampleCount (spectralNorm p) ε δ
    ∃ (S : Fin m → Finset (Fin n)) (a : Fin m → Bool),
      (#{x : BitString n | ε ≤ |p x - (spectralNorm p / (m : ℝ)) *
          ∑ j : Fin m, signVal (a j) * chi ℝ (S j) x|} : ℝ) / (2 : ℝ) ^ n < δ :=
  havivRegev_multiset_approx_of_gt p hδ hε (havivRegevSampleCount_pos _ _ _)
    (havivRegevSampleCount_gt _ _ _)

/-! ### Lemma `lemma: BS approximation` (Approximate spectral norm variant) -/

/-- Elementary lower bound `1 / 2 ≤ Real.log 2`. -/
theorem half_le_log_two : (1 / 2 : ℝ) ≤ Real.log 2 := by
  have h1 : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
  have h2 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    rw [Real.exp_neg] at h1
    have hpos : 0 < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
    have h3 : 1 / 2 * Real.exp (1 / 2 : ℝ) ≤ 1 := by
      calc (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ)
          ≤ (Real.exp (1 / 2 : ℝ))⁻¹ * Real.exp (1 / 2 : ℝ) :=
            mul_le_mul_of_nonneg_right h1 hpos.le
        _ = 1 := inv_mul_cancel₀ hpos.ne'
    linarith
  have := Real.log_le_log (Real.exp_pos (1 / 2 : ℝ)) h2
  rwa [Real.log_exp] at this

/-- Exact sample bound for `bs_approx_spectral`: `m = O(t² / (1 - α)² · log(1/δ))`. -/
theorem havivRegevSampleCount_le_eight_mul {t α δ : ℝ} (hα1 : α < 1) (ht : 1 - α ≤ t)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) :
    (havivRegevSampleCount t (1 - α) δ : ℝ) ≤
      8 * (t ^ 2 / (1 - α) ^ 2 * Real.log (1 / δ)) := by
  have h1a : 0 < 1 - α := sub_pos.mpr hα1
  have hlog2_le : Real.log 2 ≤ Real.log (1 / δ) :=
    Real.log_le_log (by norm_num) (by rw [le_div_iff₀ hδ0]; linarith)
  have hlog_ge : (1 / 2 : ℝ) ≤ Real.log (1 / δ) := half_le_log_two.trans hlog2_le
  have hlog_2div : Real.log (2 / δ) ≤ 2 * Real.log (1 / δ) := by
    rw [show (2 / δ : ℝ) = 2 * (1 / δ) by ring, Real.log_mul (by norm_num) (by positivity)]
    linarith
  have hlog_2div_nn : 0 ≤ Real.log (2 / δ) :=
    Real.log_nonneg (by rw [one_le_div hδ0]; linarith)
  have hratio_ge : (1 : ℝ) ≤ t ^ 2 / (1 - α) ^ 2 := by
    rw [one_le_div (by positivity)]
    nlinarith
  have hprod_ge : (1 / 2 : ℝ) ≤ t ^ 2 / (1 - α) ^ 2 * Real.log (1 / δ) := by nlinarith
  have hval_le : 2 * t ^ 2 / (1 - α) ^ 2 * Real.log (2 / δ) ≤
      4 * (t ^ 2 / (1 - α) ^ 2 * Real.log (1 / δ)) := by
    have h1 : 2 * t ^ 2 / (1 - α) ^ 2 * Real.log (2 / δ) =
        2 * (t ^ 2 / (1 - α) ^ 2) * Real.log (2 / δ) := by ring
    rw [h1]
    nlinarith
  unfold havivRegevSampleCount
  push_cast
  rw [max_le_iff]
  refine ⟨by linarith, ?_⟩
  have hceil : (Nat.ceil (2 * t ^ 2 / (1 - α) ^ 2 * Real.log (2 / δ)) : ℝ) <
      2 * t ^ 2 / (1 - α) ^ 2 * Real.log (2 / δ) + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  linarith

/-- General-budget form of Lemma `lemma: BS approximation`: for any upper bound `T ≥ ‖f‖_{1,α}`,
setting `m = havivRegevSampleCount T (1 - α) δ`, there exist `m` characters and signs whose
`signRound` is within fractional Hamming distance `δ` of `f`. -/
theorem bs_approx_spectral_of_le {n : ℕ} (f : BooleanFunction n) {α δ T : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2)
    (hT : approxSpectralNorm α (fun x ↦ signVal (f x)) ≤ T) :
    let m := havivRegevSampleCount T (1 - α) δ
    ∃ (S : Fin m → Finset (Fin n)) (a : Fin m → Bool),
      fracHammingDist f (signRound fun x ↦ ∑ j : Fin m, signVal (a j) * chi ℝ (S j) x) ≤ δ := by
  dsimp only
  set t := approxSpectralNorm α (fun x ↦ signVal (f x)) with ht_def
  set m := havivRegevSampleCount T (1 - α) δ with hm_def
  have h1a : 0 < 1 - α := sub_pos.mpr hα1
  have ht_ge : 1 - α ≤ t := one_sub_le_approxSpectralNorm_bool hα0 f
  have ht_pos : 0 < t := lt_of_lt_of_le h1a ht_ge
  have hm_pos : 0 < m := havivRegevSampleCount_pos _ _ _
  have hm_posR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
  obtain ⟨p, hp_approx, hp_norm⟩ := exists_isApprox_spectralNorm_eq hα0 (fun x ↦ signVal (f x))
  have hlog_nn : 0 ≤ Real.log (2 / δ) :=
    Real.log_nonneg (by rw [one_le_div hδ0]; linarith)
  have hm_gt : 2 * spectralNorm p ^ 2 / (1 - α) ^ 2 * Real.log (2 / δ) < (m : ℝ) := by
    have hsq : spectralNorm p ^ 2 ≤ T ^ 2 := by
      rw [hp_norm]
      nlinarith
    have hle : 2 * spectralNorm p ^ 2 / (1 - α) ^ 2 * Real.log (2 / δ) ≤
        2 * T ^ 2 / (1 - α) ^ 2 * Real.log (2 / δ) := by gcongr
    exact lt_of_le_of_lt hle (havivRegevSampleCount_gt T (1 - α) δ)
  obtain ⟨S, a, hbad⟩ := havivRegev_multiset_approx_of_gt p hδ0 h1a hm_pos hm_gt
  refine ⟨S, a, ?_⟩
  set F : BooleanFunction n := signRound fun x ↦ ∑ j : Fin m, signVal (a j) * chi ℝ (S j) x
  have hsub : (univ.filter fun x : BitString n ↦ f x ≠ F x) ⊆
      univ.filter fun x : BitString n ↦
        1 - α ≤ |p x - (spectralNorm p / (m : ℝ)) *
          ∑ j : Fin m, signVal (a j) * chi ℝ (S j) x| := by
    intro x hx
    simp only [mem_filter, mem_univ, true_and] at hx ⊢
    by_contra hlt
    push Not at hlt
    have htri : |signVal (f x) - (t / (m : ℝ)) *
        ∑ j : Fin m, signVal (a j) * chi ℝ (S j) x| < 1 := by
      have h1 : |signVal (f x) - p x| ≤ α := hp_approx.apply x
      rw [hp_norm] at hlt
      calc |signVal (f x) - (t / (m : ℝ)) * ∑ j : Fin m, signVal (a j) * chi ℝ (S j) x|
          = |(signVal (f x) - p x) +
              (p x - (t / (m : ℝ)) * ∑ j : Fin m, signVal (a j) * chi ℝ (S j) x)| := by ring_nf
        _ ≤ |signVal (f x) - p x| +
              |p x - (t / (m : ℝ)) * ∑ j : Fin m, signVal (a j) * chi ℝ (S j) x| := abs_add_le _ _
        _ < α + (1 - α) := by linarith
        _ = 1 := by ring
    set sumVal : ℝ := ∑ j : Fin m, signVal (a j) * chi ℝ (S j) x
    have hscale_pos : 0 < t / (m : ℝ) := div_pos ht_pos hm_posR
    apply hx
    cases hfx : f x
    · rw [hfx, signVal_false] at htri
      have hpos : 0 < (t / (m : ℝ)) * sumVal := by linarith [(abs_lt.mp htri).2]
      have hspos : 0 < sumVal := pos_of_mul_pos_right hpos hscale_pos.le
      simp only [F, signRound_apply]
      exact (decide_eq_false_iff_not.mpr (not_lt.mpr hspos.le)).symm
    · rw [hfx, signVal_true] at htri
      have hneg : (t / (m : ℝ)) * sumVal < 0 := by linarith [(abs_lt.mp htri).1]
      have hsneg : sumVal < 0 := neg_of_mul_neg_right hneg hscale_pos.le
      simp only [F, signRound_apply]
      exact (decide_eq_true_iff.mpr hsneg).symm
  have hle_frac : fracHammingDist f F ≤
      (#{x : BitString n | 1 - α ≤ |p x - (spectralNorm p / (m : ℝ)) *
        ∑ j : Fin m, signVal (a j) * chi ℝ (S j) x|} : ℝ) / (2 : ℝ) ^ n := by
    rw [fracHammingDist_eq]
    unfold hammingDist
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    exact_mod_cast card_le_card hsub
  exact hle_frac.trans hbad.le

/-- Lemma `lemma: BS approximation` (Approximate spectral norm variant of Bruck–Smolensky /
Haviv–Regev): for any Boolean function `f : 𝔽₂ⁿ → {-1, 1}`, `α ∈ [0, 1)`, and `δ ∈ (0, 1/2]`,
there exist `m` characters `S : Fin m → Finset (Fin n)` and signs `a : Fin m → Bool` with
`m ≤ 8 · ‖f‖_{1,α}² / (1 - α)² · log(1/δ)` such that the sign function
`F(x) = signRound (∑_j (-1)^{a_j} χ_{S_j}(x))` satisfies `δ(f, F) ≤ δ`. -/
theorem bs_approx_spectral {n : ℕ} (f : BooleanFunction n) {α δ : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) :
    let t := approxSpectralNorm α (fun x ↦ signVal (f x))
    let m := havivRegevSampleCount t (1 - α) δ
    (m : ℝ) ≤ 8 * (t ^ 2 / (1 - α) ^ 2 * Real.log (1 / δ)) ∧
    ∃ (S : Fin m → Finset (Fin n)) (a : Fin m → Bool),
      fracHammingDist f (signRound fun x ↦ ∑ j : Fin m, signVal (a j) * chi ℝ (S j) x) ≤ δ :=
  ⟨havivRegevSampleCount_le_eight_mul hα1 (one_sub_le_approxSpectralNorm_bool hα0 f) hδ0 hδ1,
    bs_approx_spectral_of_le f hα0 hα1 hδ0 hδ1 le_rfl⟩

/-! ### Linear compression of a multiset of characters (Step 3 of Algorithm 1) -/

/-- Step 3 of Algorithm 1: given any `m` characters `S : Fin m → Finset (Fin n)`, there exists
`M ∈ GL_n(𝔽₂)` such that every transformed character `dualAct M (S j)` is supported inside the
first `min m n` coordinates `{0, …, min m n - 1}`. -/
theorem exists_gl_compress_characters {n m : ℕ} (S : Fin m → Finset (Fin n)) :
    ∃ M : GL (Fin n) (ZMod 2),
      ∀ (j : Fin m) (i : Fin n), min m n ≤ i.val → i ∉ dualAct M (S j) := by
  let V : Submodule (ZMod 2) (Fin n → ZMod 2) :=
    Submodule.span (ZMod 2) (Set.range fun j : Fin m ↦ setToVec n (S j))
  obtain ⟨W, hVW⟩ := Submodule.exists_isCompl V
  set r := Module.finrank (ZMod 2) V with hr_def
  set s := Module.finrank (ZMod 2) W with hs_def
  have hrs : r + s = n := by
    have h := Submodule.finrank_add_eq_of_isCompl hVW
    simpa [Module.finrank_fin_fun] using h
  have hr_le_m : r ≤ m := by
    have h := finrank_span_le_card (R := ZMod 2) (Set.range fun j : Fin m ↦ setToVec n (S j))
    have hto : (Set.range fun j : Fin m ↦ setToVec n (S j)).toFinset =
        Finset.univ.image (fun j : Fin m ↦ setToVec n (S j)) := by
      ext v; simp
    have hcard : #(Set.range fun j : Fin m ↦ setToVec n (S j)).toFinset ≤ m := by
      rw [hto]
      exact (Finset.card_image_le).trans_eq (by simp)
    exact h.trans hcard
  have hr_le_n : r ≤ n := by omega
  have hr_le_min : r ≤ min m n := le_min hr_le_m hr_le_n
  let bV := Module.finBasis (ZMod 2) V
  let bW := Module.finBasis (ZMod 2) W
  let eVW : (V × W) ≃ₗ[ZMod 2] (Fin n → ZMod 2) := Submodule.prodEquivOfIsCompl V W hVW
  let L1 : (Fin n → ZMod 2) ≃ₗ[ZMod 2] ((Fin r → ZMod 2) × (Fin s → ZMod 2)) :=
    eVW.symm.trans (bV.equivFun.prodCongr bW.equivFun)
  let L2 : ((Fin r → ZMod 2) × (Fin s → ZMod 2)) ≃ₗ[ZMod 2] (Fin n → ZMod 2) :=
    { toFun := fun p i ↦ if h : i.val < r then p.1 ⟨i.val, h⟩ else p.2 ⟨i.val - r, by omega⟩
      invFun := fun z ↦ (fun i ↦ z ⟨i.val, by omega⟩, fun j ↦ z ⟨r + j.val, by omega⟩)
      left_inv := fun ⟨u, w⟩ ↦ by
        ext i
        · simp [i.isLt]
        · have hnot : ¬ (r + i.val < r) := by omega
          simp [hnot]
      right_inv := fun z ↦ by
        funext i
        by_cases h : i.val < r
        · simp [h]
        · simp only [h, ↓reduceDIte]
          congr 1
          exact Fin.ext (by change r + (i.val - r) = i.val; omega)
      map_add' := fun p q ↦ by
        funext i
        by_cases h : i.val < r <;> simp [h]
      map_smul' := fun c p ↦ by
        funext i
        by_cases h : i.val < r <;> simp [h] }
  let L : (Fin n → ZMod 2) ≃ₗ[ZMod 2] (Fin n → ZMod 2) := L1.trans L2
  let A : Matrix (Fin n) (Fin n) (ZMod 2) := LinearMap.toMatrix' L.toLinearMap
  let B : Matrix (Fin n) (Fin n) (ZMod 2) := LinearMap.toMatrix' L.symm.toLinearMap
  have hAB : A * B = 1 := by
    rw [← LinearMap.toMatrix'_comp]
    have hcomp : L.toLinearMap.comp L.symm.toLinearMap = LinearMap.id := by
      ext v; simp
    rw [hcomp, LinearMap.toMatrix'_id]
  have hBA : B * A = 1 := by
    rw [← LinearMap.toMatrix'_comp]
    have hcomp : L.symm.toLinearMap.comp L.toLinearMap = LinearMap.id := by
      ext v; simp
    rw [hcomp, LinearMap.toMatrix'_id]
  let M : GL (Fin n) (ZMod 2) :=
    ⟨A.transpose, B.transpose,
      by rw [← transpose_mul, hBA, transpose_one],
      by rw [← transpose_mul, hAB, transpose_one]⟩
  refine ⟨M, fun j i hi hmem ↦ ?_⟩
  have hvec_one : setToVec n (dualAct M (S j)) i = 1 := by simp [hmem]
  have hmul : M.val.transpose.mulVec (setToVec n (S j)) = L (setToVec n (S j)) := by
    change A.transpose.transpose *ᵥ setToVec n (S j) = L (setToVec n (S j))
    rw [transpose_transpose]
    exact LinearMap.toMatrix'_mulVec L.toLinearMap (setToVec n (S j))
  have hv_mem : setToVec n (S j) ∈ V := Submodule.subset_span ⟨j, rfl⟩
  have heVW_snd : (eVW.symm (setToVec n (S j))).2 = 0 :=
    (Submodule.prodEquivOfIsCompl_symm_apply_snd_eq_zero V W hVW).mpr hv_mem
  have hL1_snd : (L1 (setToVec n (S j))).2 = 0 := by
    simp [L1, heVW_snd]
  have hnot_lt : ¬ (i.val < r) := by omega
  have hLi : L (setToVec n (S j)) i = 0 := by
    simp [L, L2, hnot_lt, hL1_snd]
  rw [setToVec_dualAct, hmul, hLi] at hvec_one
  exact zero_ne_one hvec_one

/-- Transforming a `signRound` of a signed character sum by `M ∈ GL_n(𝔽₂)` transforms each
character by `dualAct M`. -/
theorem linearTransform_signRound_sum_chi {n m : ℕ} (S : Fin m → Finset (Fin n)) (a : Fin m → Bool)
    (M : GL (Fin n) (ZMod 2)) :
    linearTransform (signRound fun x ↦ ∑ j : Fin m, signVal (a j) * chi ℝ (S j) x) M =
      signRound fun x ↦ ∑ j : Fin m, signVal (a j) * chi ℝ (dualAct M (S j)) x := by
  funext x
  simp only [linearTransform_apply, signRound_apply, chi_linearAct]

end Papers.arxiv_2308_02662
