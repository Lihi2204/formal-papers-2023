module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Helen W.J. Zhang, Ying Zhong, "Asymptotics
   for k-crank of k-colored partitions", arXiv:2304.06316v1, https://arxiv.org/abs/2304.06316,
   DOI: https://doi.org/10.1016/j.jmaa.2025.129447. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2304_06316.Defs
public import TauCeti.Analysis.SpecialFunctions.BesselI

import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.OrderDeriv
import Papers.arxiv_2304_06316.MainAsymptotics
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Composite-Modulus Counterexample to Literal Theorem 1.1 (`main.tex:224–240`)

This module formalizes the literal unreduced asymptotic expression `literalAsympM` from Eq. (1.4)
(`main.tex:226–238`, `arXiv:2304.06316v1`) and proves a standard-Lean-axioms counterexample
`not_kCrankModCount_asymp_literal` showing that omitting the `\gcd(\beta, c)` reduction fails
at composite odd modulus `c = 9`, `k = 3`, `a = 1`, `ε = 1 / 4` (satisfying all standing
hypotheses `1 ≤ 3 ≤ 12`, `0 < 1 < 9`, `Nat.Coprime 1 9`, `Odd 9`, `0 < 1 / 4`).

## Main declarations

- `Papers.arxiv_2304_06316.literalAsympM`,
  `Papers.arxiv_2304_06316.literalAsympM_def`
- `Papers.arxiv_2304_06316.not_kCrankModCount_asymp_literal`

## Source correspondence

- `main.tex` (`arXiv:2304.06316v1`):
  - Theorem 1.1, Eq. (1.4) (`L224–240`): `literalAsympM`,
    `not_kCrankModCount_asymp_literal`.
-/

public section

namespace Papers.arxiv_2304_06316

open Asymptotics Complex Filter Finset
open scoped BigOperators Nat Real Topology

/-- Literal unreduced Rademacher--Bessel expansion from Theorem 1.1, Eq. (1.4)
(`main.tex:226–238`), substituting `(β, c)` directly without `\gcd(β, c)` reduction. -/
noncomputable def literalAsympM (k : ℕ) (a : ℤ) (c n : ℕ) : ℂ :=
  ((2 * Real.pi / (c : ℝ) *
      ((n : ℝ) - (k : ℝ) / 24) ^ (-((k : ℝ) / 4 + 1 / 2)) *
      ((k : ℝ) / 24) ^ ((k : ℝ) / 4 + 1 / 2) : ℝ) : ℂ) *
    (∑' p : ℕ,
      (sumA (p + 1) k (n : ℤ) 0 / ((p + 1 : ℕ) : ℂ)) *
        (Real.besselI ((k : ℝ) / 2 + 1)
          (4 * Real.pi / ((p + 1 : ℕ) : ℝ) *
            Real.sqrt ((k : ℝ) / 24 * ((n : ℝ) - (k : ℝ) / 24))) : ℂ)) +
  (1 / (c : ℂ)) *
    ∑ β ∈ Finset.Ico 1 c,
      Complex.exp (-2 * Real.pi * Complex.I * (a : ℂ) * (β : ℂ) / (c : ℂ)) *
        (2 * Real.pi * Complex.I *
            ((((k : ℝ) / (24 * (n : ℝ) - (k : ℝ))) ^ ((k : ℝ) / 4) : ℝ) : ℂ) *
          ∑ p ∈ (Finset.Icc 1 (Nat.sqrt n)).filter (fun p ↦ c ∣ p),
            (sumB (β : ℤ) c p k (-n) 0 / (p : ℂ)) *
              (Real.besselI ((k : ℝ) / 2)
                (Real.pi * Real.sqrt ((k : ℝ) * (24 * (n : ℝ) - (k : ℝ))) /
                  (6 * (p : ℝ))) : ℂ) +
        ((4 * (24 : ℝ) ^ ((k : ℝ) / 4) * Real.pi *
            Real.sin (Real.pi * (β : ℝ) / (c : ℝ)) /
            (24 * (n : ℝ) - (k : ℝ)) ^ ((k : ℝ) / 4) : ℝ) : ℂ) *
          ∑ p ∈ (Finset.Icc 1 (Nat.sqrt n)).filter (fun p ↦ ¬ c ∣ p),
            ((∑ r ∈ (Finset.range (k * c + 1)).filter
                (fun r ↦ 0 < deltaPlus (β : ℤ) c p r k),
                ((deltaPlus (β : ℤ) c p r k ^ ((k : ℝ) / 4) : ℝ) : ℂ) *
                  sumD (β : ℤ) c p k (-n) (mPlus (β : ℤ) c p r) / (p : ℂ) *
                  (Real.besselI ((k : ℝ) / 2)
                    (Real.pi / (p : ℝ) * Real.sqrt
                      (2 * deltaPlus (β : ℤ) c p r k *
                        (24 * (n : ℝ) - (k : ℝ)) / 3)) : ℂ)) +
             (∑ r ∈ (Finset.range (k * c + 1)).filter
                (fun r ↦ 0 < deltaMinus (β : ℤ) c p r k),
                ((deltaMinus (β : ℤ) c p r k ^ ((k : ℝ) / 4) : ℝ) : ℂ) *
                  sumD (β : ℤ) c p k (-n) (mMinus (β : ℤ) c p r) / (p : ℂ) *
                  (Real.besselI ((k : ℝ) / 2)
                    (Real.pi / (p : ℝ) * Real.sqrt
                      (2 * deltaMinus (β : ℤ) c p r k *
                        (24 * (n : ℝ) - (k : ℝ)) / 3)) : ℂ))))

/-- Definitional unfolding of `literalAsympM`. -/
theorem literalAsympM_def (k : ℕ) (a : ℤ) (c n : ℕ) :
    literalAsympM k a c n =
      ((2 * Real.pi / (c : ℝ) *
          ((n : ℝ) - (k : ℝ) / 24) ^ (-((k : ℝ) / 4 + 1 / 2)) *
          ((k : ℝ) / 24) ^ ((k : ℝ) / 4 + 1 / 2) : ℝ) : ℂ) *
        (∑' p : ℕ,
          (sumA (p + 1) k (n : ℤ) 0 / ((p + 1 : ℕ) : ℂ)) *
            (Real.besselI ((k : ℝ) / 2 + 1)
              (4 * Real.pi / ((p + 1 : ℕ) : ℝ) *
                Real.sqrt ((k : ℝ) / 24 * ((n : ℝ) - (k : ℝ) / 24))) : ℂ)) +
      (1 / (c : ℂ)) *
        ∑ β ∈ Finset.Ico 1 c,
          Complex.exp (-2 * Real.pi * Complex.I * (a : ℂ) * (β : ℂ) / (c : ℂ)) *
            (2 * Real.pi * Complex.I *
                ((((k : ℝ) / (24 * (n : ℝ) - (k : ℝ))) ^ ((k : ℝ) / 4) : ℝ) : ℂ) *
              ∑ p ∈ (Finset.Icc 1 (Nat.sqrt n)).filter (fun p ↦ c ∣ p),
                (sumB (β : ℤ) c p k (-n) 0 / (p : ℂ)) *
                  (Real.besselI ((k : ℝ) / 2)
                    (Real.pi * Real.sqrt ((k : ℝ) * (24 * (n : ℝ) - (k : ℝ))) /
                      (6 * (p : ℝ))) : ℂ) +
            ((4 * (24 : ℝ) ^ ((k : ℝ) / 4) * Real.pi *
                Real.sin (Real.pi * (β : ℝ) / (c : ℝ)) /
                (24 * (n : ℝ) - (k : ℝ)) ^ ((k : ℝ) / 4) : ℝ) : ℂ) *
              ∑ p ∈ (Finset.Icc 1 (Nat.sqrt n)).filter (fun p ↦ ¬ c ∣ p),
                ((∑ r ∈ (Finset.range (k * c + 1)).filter
                    (fun r ↦ 0 < deltaPlus (β : ℤ) c p r k),
                    ((deltaPlus (β : ℤ) c p r k ^ ((k : ℝ) / 4) : ℝ) : ℂ) *
                      sumD (β : ℤ) c p k (-n) (mPlus (β : ℤ) c p r) / (p : ℂ) *
                      (Real.besselI ((k : ℝ) / 2)
                        (Real.pi / (p : ℝ) * Real.sqrt
                          (2 * deltaPlus (β : ℤ) c p r k *
                            (24 * (n : ℝ) - (k : ℝ)) / 3)) : ℂ)) +
                 (∑ r ∈ (Finset.range (k * c + 1)).filter
                    (fun r ↦ 0 < deltaMinus (β : ℤ) c p r k),
                    ((deltaMinus (β : ℤ) c p r k ^ ((k : ℝ) / 4) : ℝ) : ℂ) *
                      sumD (β : ℤ) c p k (-n) (mMinus (β : ℤ) c p r) / (p : ℂ) *
                      (Real.besselI ((k : ℝ) / 2)
                        (Real.pi / (p : ℝ) * Real.sqrt
                          (2 * deltaMinus (β : ℤ) c p r k *
                            (24 * (n : ℝ) - (k : ℝ)) / 3)) : ℂ)))) := by rfl

private lemma literalAsympM_eq_rootSigma {k c : ℕ} (hk1 : 1 ≤ k) (hk12 : k ≤ 12) (hc : 0 < c)
    (a : ℤ) {n : ℕ} (hn : 1 ≤ n) :
    literalAsympM k a c n =
      ((∑' p : ℕ, coloredPartitionRademacherTerm k n p) +
        ∑ β ∈ Finset.Ico 1 c,
          Complex.exp (-2 * Real.pi * Complex.I * (a : ℂ) * (β : ℂ) / (c : ℂ)) *
            (rootSigmaOneMain k β c n + rootSigmaTwoMain k β c n)) / (c : ℂ) := by
  have hcC : (c : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hc.ne'
  have hradem : (∑' p : ℕ, coloredPartitionRademacherTerm k n p) / (c : ℂ) =
      ((2 * Real.pi / (c : ℝ) *
          ((n : ℝ) - (k : ℝ) / 24) ^ (-((k : ℝ) / 4 + 1 / 2)) *
          ((k : ℝ) / 24) ^ ((k : ℝ) / 4 + 1 / 2) : ℝ) : ℂ) *
        ∑' p : ℕ,
          (sumA (p + 1) k (n : ℤ) 0 / ((p + 1 : ℕ) : ℂ)) *
            (Real.besselI ((k : ℝ) / 2 + 1)
              (4 * Real.pi / ((p + 1 : ℕ) : ℝ) *
                Real.sqrt ((k : ℝ) / 24 * ((n : ℝ) - (k : ℝ) / 24))) : ℂ) := by
    have hsumm : Summable (coloredPartitionRademacherTerm k n) :=
      (summable_norm_coloredPartitionRademacherTerm hk1 (by
        have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
        have hk12R : (k : ℝ) ≤ 12 := mod_cast hk12
        linarith)).of_norm
    rw [hsumm.tsum_eq_zero_add, coloredPartitionRademacherTerm_zero_right, zero_add]
    have hterm : ∀ p : ℕ, coloredPartitionRademacherTerm k n (p + 1) =
        ((2 * Real.pi * ((n : ℝ) - (k : ℝ) / 24) ^ (-((k : ℝ) / 4 + 1 / 2)) *
            ((k : ℝ) / 24) ^ ((k : ℝ) / 4 + 1 / 2) : ℝ) : ℂ) *
          ((sumA (p + 1) k (n : ℤ) 0 / ((p + 1 : ℕ) : ℂ)) *
            (Real.besselI ((k : ℝ) / 2 + 1)
              (4 * Real.pi / ((p + 1 : ℕ) : ℝ) *
                Real.sqrt ((k : ℝ) / 24 * ((n : ℝ) - (k : ℝ) / 24))) : ℂ)) := fun p ↦ by
      rw [coloredPartitionRademacherTerm_def, ite_eq_right (Nat.succ_ne_zero p), mul_assoc]
    simp_rw [hterm, tsum_mul_left]; push_cast; field_simp [hcC]
  rw [literalAsympM_def, add_div, hradem]
  congr 1; rw [one_div_mul_eq_div]; congr 1
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  rw [rootSigmaOneMain_eq_besselSum hk12 hn, rootSigmaTwoMain_eq_besselSum hk12 hn]

private lemma literal_sub_reduced_nine {n : ℕ} (hn : 1 ≤ n) :
    literalAsympM 3 1 9 n -
        ((∑' p : ℕ, coloredPartitionRademacherTerm 3 n p) +
          ∑ β ∈ Finset.Ico (1 : ℕ) 9,
            Complex.exp (-2 * Real.pi * Complex.I * (1 : ℂ) * (β : ℂ) / (9 : ℂ)) *
              (rootSigmaOneMain 3 (β / Nat.gcd β 9) (9 / Nat.gcd β 9) n +
                rootSigmaTwoMain 3 (β / Nat.gcd β 9) (9 / Nat.gcd β 9) n)) / (9 : ℂ) =
      (1 / 9 : ℂ) *
        (Complex.exp (-2 * Real.pi * Complex.I * (1 : ℂ) * (3 : ℂ) / (9 : ℂ)) *
          ((rootSigmaOneMain 3 3 9 n + rootSigmaTwoMain 3 3 9 n) -
           (rootSigmaOneMain 3 1 3 n + rootSigmaTwoMain 3 1 3 n)) +
         Complex.exp (-2 * Real.pi * Complex.I * (1 : ℂ) * (6 : ℂ) / (9 : ℂ)) *
          ((rootSigmaOneMain 3 6 9 n + rootSigmaTwoMain 3 6 9 n) -
           (rootSigmaOneMain 3 2 3 n + rootSigmaTwoMain 3 2 3 n))) := by
  rw [literalAsympM_eq_rootSigma (by decide) (by decide) (by decide) 1 hn]
  have hIco : Finset.Ico (1 : ℕ) 9 = {1, 2, 3, 4, 5, 6, 7, 8} := by decide
  simp only [Nat.cast_ofNat]
  rw [show ∀ R S₁ S₂ : ℂ,
      (R + S₁) / (9 : ℂ) - (R + S₂) / (9 : ℂ) = (1 / 9 : ℂ) * (S₁ - S₂) by
    intro R S₁ S₂; ring]
  congr 1; rw [hIco]
  simp only [Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2, 3, 4, 5, 6, 7, 8} : Finset ℕ)),
    Finset.sum_insert (by decide : (2 : ℕ) ∉ ({3, 4, 5, 6, 7, 8} : Finset ℕ)),
    Finset.sum_insert (by decide : (3 : ℕ) ∉ ({4, 5, 6, 7, 8} : Finset ℕ)),
    Finset.sum_insert (by decide : (4 : ℕ) ∉ ({5, 6, 7, 8} : Finset ℕ)),
    Finset.sum_insert (by decide : (5 : ℕ) ∉ ({6, 7, 8} : Finset ℕ)),
    Finset.sum_insert (by decide : (6 : ℕ) ∉ ({7, 8} : Finset ℕ)),
    Finset.sum_insert (by decide : (7 : ℕ) ∉ ({8} : Finset ℕ)), Finset.sum_singleton]
  rw [show Nat.gcd 1 9 = 1 by decide, show Nat.gcd 2 9 = 1 by decide,
    show Nat.gcd 3 9 = 3 by decide, show Nat.gcd 4 9 = 1 by decide,
    show Nat.gcd 5 9 = 1 by decide, show Nat.gcd 6 9 = 3 by decide,
    show Nat.gcd 7 9 = 1 by decide, show Nat.gcd 8 9 = 1 by decide]
  norm_num; ring

private lemma modNegInv_three_aux {h : ℤ} (hcop : Int.gcd h 3 = 1) :
    0 ≤ modNegInv h 3 ∧ modNegInv h 3 < 3 ∧ (3 : ℤ) ∣ h * modNegInv h 3 + 1 := by
  have hcon := mul_modNegInv_modEq_neg_one hcop
  rw [Int.modEq_iff_dvd] at hcon; obtain ⟨k, hk⟩ := hcon
  simp only [Nat.cast_ofNat] at hk
  refine ⟨?_, ?_, ⟨-k, by linarith⟩⟩
  · rw [modNegInv_def]; simp only [show ¬ Even 3 by decide, ↓reduceIte, Nat.cast_ofNat]
    exact Int.emod_nonneg _ (by decide)
  · rw [modNegInv_def]; simp only [show ¬ Even 3 by decide, ↓reduceIte, Nat.cast_ofNat]
    exact Int.emod_lt_of_pos _ (by decide)

private lemma modNegInv_one_three_ce : modNegInv 1 3 = 2 := by
  obtain ⟨_, _, ⟨k, hk⟩⟩ := modNegInv_three_aux (by decide : Int.gcd 1 3 = 1); omega

private lemma modNegInv_two_three_ce : modNegInv 2 3 = 1 := by
  obtain ⟨_, _, ⟨k, hk⟩⟩ := modNegInv_three_aux (by decide : Int.gcd 2 3 = 1); omega

private lemma coprimeResidues_three_ce : coprimeResidues 3 = {1, 2} := by
  rw [coprimeResidues_def]
  ext h
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hh, hcop⟩
    interval_cases h <;> simp_all
  · rintro (rfl | rfl) <;> exact ⟨by decide, by decide⟩

private lemma sumB_three_three_neg_mul (β₁ : ℕ) (hβ : β₁ = 1 ∨ β₁ = 2) (m : ℕ) :
    sumB (β₁ : ℤ) 3 3 3 (-3 * (m : ℤ)) 0 = -2 * Complex.I := by
  have hds2 : GaussSum.dedekindSum 2 3 = -1 / 18 := by
    rw [show (2 : ℤ) = -1 + 1 * 3 by norm_num, GaussSum.dedekindSum_add_mul,
      GaussSum.dedekindSum_neg_left, GaussSum.dedekindSum_one_three]; norm_num
  have hcexp : Complex.exp (-(Real.pi / 2 : ℝ) * Complex.I) = -Complex.I := by
    rw [show -(Real.pi / 2 : ℝ) * Complex.I = ((-(Real.pi / 2) : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.exp_mul_I, Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg]
    simp
  have hcexp_pos : Complex.exp ((Real.pi / 2 : ℝ) * Complex.I) = Complex.I := by
    rw [show (Real.pi / 2 : ℝ) * Complex.I = ((Real.pi / 2 : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.exp_mul_I]
    simp
  have hred : reducedP1 3 3 = 1 := by rw [reducedP1_def, Nat.gcd_self, Nat.div_self (by decide)]
  have hsin1 : Real.sin (Real.pi / 3) = Real.sqrt 3 / 2 := Real.sin_pi_div_three
  have hsin2 : Real.sin (Real.pi * 2 / 3) = Real.sqrt 3 / 2 := by
    rw [show Real.pi * 2 / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub,
      Real.sin_pi_div_three]
  have hsin4 : Real.sin (Real.pi * 2 * 2 / 3) = -(Real.sqrt 3 / 2) := by
    rw [show Real.pi * 2 * 2 / 3 = Real.pi / 3 + Real.pi by ring, Real.sin_add_pi,
      Real.sin_pi_div_three]
  have he1 : Complex.exp (2 * Real.pi * Complex.I / 3 * (-(3 : ℂ) * (m : ℂ))) = 1 := by
    rw [show 2 * Real.pi * Complex.I / 3 * (-(3 : ℂ) * (m : ℂ)) =
      ((-(m : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring,
      Complex.exp_int_mul_two_pi_mul_I]
  have he2 : Complex.exp (2 * Real.pi * Complex.I / 3 * (-(3 : ℂ) * (m : ℂ) * 2)) = 1 := by
    rw [show 2 * Real.pi * Complex.I / 3 * (-(3 : ℂ) * (m : ℂ) * 2) =
      ((-2 * (m : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring,
      Complex.exp_int_mul_two_pi_mul_I]
  have hsq3 : ((Real.sqrt 3 / 2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (by positivity : Real.sqrt 3 / 2 ≠ 0)
  rcases hβ with rfl | rfl
  · rw [sumB_def, coprimeResidues_three_ce, Finset.sum_pair (by decide), hred]
    simp only [Nat.cast_one, Nat.cast_ofNat, Int.cast_one, Int.cast_ofNat, Int.cast_neg,
      Int.cast_mul, Int.cast_natCast, Int.cast_zero, mul_one]
    rw [modNegInv_one_three_ce, modNegInv_two_three_ce]
    simp only [Int.cast_ofNat, Int.cast_one, mul_one, zero_mul, add_zero]
    have ho1 : dedekindOmega 1 3 ^ 3 * Complex.exp (-Real.pi * Complex.I * 1 ^ 2 * 2 / 3) =
        -Complex.I := by
      rw [dedekindOmega_def]; simp only [Nat.cast_ofNat]
      rw [GaussSum.dedekindSum_one_three, ← Complex.exp_nat_mul, ← Complex.exp_add]
      rw [show ((3 : ℕ) : ℂ) * (Real.pi * Complex.I * ((1 / 18 : ℚ) : ℂ)) +
          (-Real.pi * Complex.I * 1 ^ 2 * 2 / 3) = -(Real.pi / 2 : ℝ) * Complex.I by
        push_cast; norm_num; ring, hcexp]
    have ho2 : dedekindOmega 2 3 ^ 3 * Complex.exp (-Real.pi * Complex.I * 1 ^ 2 / 3) =
        -Complex.I := by
      rw [dedekindOmega_def]; simp only [Nat.cast_ofNat]
      rw [hds2, ← Complex.exp_nat_mul, ← Complex.exp_add]
      rw [show ((3 : ℕ) : ℂ) * (Real.pi * Complex.I * ((-1 / 18 : ℚ) : ℂ)) +
          (-Real.pi * Complex.I * 1 ^ 2 / 3) = -(Real.pi / 2 : ℝ) * Complex.I by
        push_cast; norm_num; ring, hcexp]
    rw [hsin1, hsin2, he1, he2, mul_one, mul_one,
      show (-1 : ℂ) ^ ((1 : ℤ) * 3 + 1) = 1 by norm_num, one_mul,
      div_mul_eq_mul_div, ho1, div_mul_eq_mul_div, ho2]
    field_simp [hsq3]; ring
  · rw [sumB_def, coprimeResidues_three_ce, Finset.sum_pair (by decide), hred]
    simp only [Nat.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg, Int.cast_mul,
      Int.cast_natCast, Int.cast_zero, mul_one]
    rw [modNegInv_one_three_ce, modNegInv_two_three_ce]
    simp only [Int.cast_ofNat, Int.cast_one, mul_one, zero_mul, add_zero]
    have ho1 : dedekindOmega 1 3 ^ 3 * Complex.exp (-Real.pi * Complex.I * 2 ^ 2 * 2 / 3) =
        -Complex.I := by
      rw [dedekindOmega_def]; simp only [Nat.cast_ofNat]
      rw [GaussSum.dedekindSum_one_three, ← Complex.exp_nat_mul, ← Complex.exp_add]
      rw [show ((3 : ℕ) : ℂ) * (Real.pi * Complex.I * ((1 / 18 : ℚ) : ℂ)) +
          (-Real.pi * Complex.I * 2 ^ 2 * 2 / 3) =
          -(Real.pi / 2 : ℝ) * Complex.I + ((-1 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by
        push_cast; norm_num; ring, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one,
        hcexp]
    have ho2 : dedekindOmega 2 3 ^ 3 * Complex.exp (-Real.pi * Complex.I * 2 ^ 2 / 3) =
        Complex.I := by
      rw [dedekindOmega_def]; simp only [Nat.cast_ofNat]
      rw [hds2, ← Complex.exp_nat_mul, ← Complex.exp_add]
      rw [show ((3 : ℕ) : ℂ) * (Real.pi * Complex.I * ((-1 / 18 : ℚ) : ℂ)) +
          (-Real.pi * Complex.I * 2 ^ 2 / 3) =
          (Real.pi / 2 : ℝ) * Complex.I + ((-1 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by
        push_cast; norm_num; ring, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one,
        hcexp_pos]
    rw [hsin2, hsin4, he1, he2, mul_one, mul_one,
      show (-1 : ℂ) ^ ((2 : ℤ) * 3 + 1) = -1 by norm_num,
      div_mul_eq_mul_div, ho1, div_mul_eq_mul_div, ho2]
    push_cast; field_simp [hsq3]; ring

private lemma sum_range_28_cube_root {z : ℂ} (hz3 : z ^ 3 = 1) (hz1 : z ≠ 1) :
    ∑ r ∈ Finset.range 28, z ^ r = 1 := by
  have h1 : (z - 1) * ∑ r ∈ Finset.range 28, z ^ r = z ^ 28 - 1 := by
    rw [mul_comm, geom_sum_mul]
  have h28 : z ^ 28 = z := by
    calc z ^ 28 = (z ^ 3) ^ 9 * z := by ring
      _ = 1 ^ 9 * z := by rw [hz3]
      _ = z := by ring
  rw [h28] at h1
  have hdiff : z - 1 ≠ 0 := sub_ne_zero.mpr hz1
  exact mul_left_cancel₀ hdiff (h1.trans (mul_one _).symm)

private lemma sum_sumD_three_nine_three (β : ℕ) (hβ : β = 3 ∨ β = 6) (m : ℕ) :
    ∑ r ∈ Finset.range 28, sumD (β : ℤ) 9 3 3 (-3 * (m : ℤ)) (mPlus (β : ℤ) 9 3 r) =
      (Real.sqrt 3 : ℂ) := by
  have hds2 : GaussSum.dedekindSum 2 3 = -1 / 18 := by
    rw [show (2 : ℤ) = -1 + 1 * 3 by norm_num, GaussSum.dedekindSum_add_mul,
      GaussSum.dedekindSum_neg_left, GaussSum.dedekindSum_one_three]; norm_num
  have ho1 : dedekindOmega 1 3 ^ 3 = Complex.exp (Real.pi * Complex.I / 6) := by
    rw [dedekindOmega_def]; simp only [Nat.cast_ofNat]
    rw [GaussSum.dedekindSum_one_three, ← Complex.exp_nat_mul]
    congr 1; push_cast; norm_num; ring
  have ho2 : dedekindOmega 2 3 ^ 3 = Complex.exp (-Real.pi * Complex.I / 6) := by
    rw [dedekindOmega_def]; simp only [Nat.cast_ofNat]
    rw [hds2, ← Complex.exp_nat_mul]
    congr 1; push_cast; norm_num; ring
  set ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / 3)
  have hω3 : ω ^ 3 = 1 := by
    rw [← Complex.exp_nat_mul]
    rw [show ((3 : ℕ) : ℂ) * (2 * Real.pi * Complex.I / 3) =
      ((1 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring,
      Complex.exp_int_mul_two_pi_mul_I]
  have hω2_3 : (ω ^ 2) ^ 3 = 1 := by
    calc (ω ^ 2) ^ 3 = (ω ^ 3) ^ 2 := by ring
      _ = 1 := by rw [hω3]; ring
  have hω_ne : ω ≠ 1 := by
    intro h
    have hre := congrArg Complex.re h
    dsimp [ω] at hre
    rw [show (2 * Real.pi * Complex.I / 3 : ℂ) = ((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin] at hre
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_self, add_zero] at hre
    have hcos : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
      rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
        Real.cos_pi_div_three]; norm_num
    linarith
  have hω2_ne : ω ^ 2 ≠ 1 := by
    intro h
    have h1 : ω = ω ^ 3 * ω := by rw [hω3]; ring
    have h2 : ω ^ 3 * ω = (ω ^ 2) ^ 2 := by ring
    rw [h, one_pow] at h2
    exact hω_ne (h1.trans h2)
  have hsum1 : ∑ r ∈ Finset.range 28, ω ^ r = 1 := sum_range_28_cube_root hω3 hω_ne
  have hsum2 : ∑ r ∈ Finset.range 28, (ω ^ 2) ^ r = 1 := sum_range_28_cube_root hω2_3 hω2_ne
  have hredP : reducedP1 3 9 = 1 := by rw [reducedP1_def]; decide
  have hredC : reducedC1 3 9 = 3 := by rw [reducedC1_def]; decide
  rcases hβ with rfl | rfl
  · simp only [Nat.cast_ofNat]
    have hL : paramL 3 3 9 = 0 := by rw [paramL_def, hredP, hredC]; norm_num
    have hmP : ∀ r : ℕ, mPlus 3 9 3 r = -1 - (r : ℤ) := fun r ↦ by
      rw [mPlus_def, hredP, hredC]; norm_num; ring
    have hterm : ∀ r : ℕ,
        sumD (3 : ℤ) 9 3 3 (-3 * (m : ℤ)) (mPlus 3 9 3 r) =
          -(Complex.exp (Real.pi * Complex.I / 6) * ω * ω ^ r +
            Complex.exp (-Real.pi * Complex.I / 6) * ω ^ 2 * (ω ^ 2) ^ r) := fun r ↦ by
      rw [sumD_def, hL, coprimeResidues_three_ce, Finset.sum_pair (by decide), hmP r]
      simp only [Nat.cast_one, Nat.cast_ofNat]
      rw [ho1, ho2, modNegInv_one_three_ce, modNegInv_two_three_ce]
      simp only [Int.cast_ofNat, Int.cast_one, Int.cast_neg, Int.cast_mul, Int.cast_natCast,
        Int.cast_sub, mul_one]
      have hneg1 : (-1 : ℂ) ^ ((3 : ℤ) * 3 + 0) = -1 := by norm_num
      have he1 : Complex.exp (2 * Real.pi * Complex.I / 3 *
          (-(3 : ℂ) * (m : ℂ) + (-1 - (r : ℂ)) * 2)) = ω * ω ^ r := by
        rw [show 2 * Real.pi * Complex.I / 3 *
            (-(3 : ℂ) * (m : ℂ) + (-1 - (r : ℂ)) * 2) =
            (2 * Real.pi * Complex.I / 3) * (1 + (r : ℂ)) +
              ((-(m : ℤ) - 1 - (r : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by
          push_cast; ring,
          Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one,
          mul_add, mul_one, Complex.exp_add]
        congr 1; dsimp [ω]; rw [← Complex.exp_nat_mul]; congr 1; ring
      have he2 : Complex.exp (2 * Real.pi * Complex.I / 3 *
          (-(3 : ℂ) * (m : ℂ) * 2 + (-1 - (r : ℂ)))) = ω ^ 2 * (ω ^ 2) ^ r := by
        rw [show 2 * Real.pi * Complex.I / 3 *
            (-(3 : ℂ) * (m : ℂ) * 2 + (-1 - (r : ℂ))) =
            (2 * (2 * Real.pi * Complex.I / 3)) * (1 + (r : ℂ)) +
              ((-2 * (m : ℤ) - 1 - (r : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by
          push_cast; ring,
          Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one,
          mul_add, mul_one, Complex.exp_add]
        dsimp [ω]
        rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
        congr 2; push_cast; ring
      rw [hneg1, he1, he2]; ring
    simp_rw [hterm, Finset.sum_neg_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      hsum1, hsum2, mul_one]
    have h5pi : Complex.exp (Real.pi * Complex.I / 6) * ω +
        Complex.exp (-Real.pi * Complex.I / 6) * ω ^ 2 = -(Real.sqrt 3 : ℂ) := by
      have ha : Complex.exp (Real.pi * Complex.I / 6) * ω =
          Complex.exp (((5 * Real.pi / 6 : ℝ) : ℂ) * Complex.I) := by
        dsimp [ω]; rw [← Complex.exp_add]; congr 1; push_cast; ring
      have hb : Complex.exp (-Real.pi * Complex.I / 6) * ω ^ 2 =
          Complex.exp ((-(5 * Real.pi / 6 : ℝ) : ℂ) * Complex.I) := by
        dsimp [ω]; rw [← Complex.exp_nat_mul, ← Complex.exp_add]
        rw [show (-Real.pi * Complex.I / 6 + (2 : ℕ) * (2 * Real.pi * Complex.I / 3)) =
          (-(5 * Real.pi / 6 : ℝ) : ℂ) * Complex.I +
            ((1 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring,
          Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
      rw [ha, hb, Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
      have hcos : Real.cos (5 * Real.pi / 6) = -(Real.sqrt 3 / 2) := by
        rw [show 5 * Real.pi / 6 = Real.pi - Real.pi / 6 by ring, Real.cos_pi_sub,
          Real.cos_pi_div_six]
      rw [← Complex.ofReal_cos, hcos]; push_cast; ring
    rw [h5pi, neg_neg]
  · simp only [Nat.cast_ofNat]
    have hL : paramL 6 3 9 = 0 := by rw [paramL_def, hredP, hredC]; norm_num
    have hmP : ∀ r : ℕ, mPlus 6 9 3 r = -3 - 2 * (r : ℤ) := fun r ↦ by
      rw [mPlus_def, hredP, hredC]; norm_num; ring
    have hterm : ∀ r : ℕ,
        sumD (6 : ℤ) 9 3 3 (-3 * (m : ℤ)) (mPlus 6 9 3 r) =
          Complex.exp (Real.pi * Complex.I / 6) * (ω ^ 2) ^ r +
            Complex.exp (-Real.pi * Complex.I / 6) * ω ^ r := fun r ↦ by
      rw [sumD_def, hL, coprimeResidues_three_ce, Finset.sum_pair (by decide), hmP r]
      simp only [Nat.cast_one, Nat.cast_ofNat]
      rw [ho1, ho2, modNegInv_one_three_ce, modNegInv_two_three_ce]
      simp only [Int.cast_ofNat, Int.cast_one, Int.cast_neg, Int.cast_mul, Int.cast_natCast,
        Int.cast_sub, mul_one]
      have hpos1 : (-1 : ℂ) ^ ((6 : ℤ) * 3 + 0) = 1 := by norm_num
      have he1 : Complex.exp (2 * Real.pi * Complex.I / 3 *
          (-(3 : ℂ) * (m : ℂ) + (-3 - 2 * (r : ℂ)) * 2)) = (ω ^ 2) ^ r := by
        rw [show 2 * Real.pi * Complex.I / 3 *
            (-(3 : ℂ) * (m : ℂ) + (-3 - 2 * (r : ℂ)) * 2) =
            (2 * Real.pi * Complex.I / 3) * (2 * (r : ℂ)) +
              ((-(m : ℤ) - 2 - 2 * (r : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by
          push_cast; ring,
          Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
        dsimp [ω]; rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
        congr 1; push_cast; ring
      have he2 : Complex.exp (2 * Real.pi * Complex.I / 3 *
          (-(3 : ℂ) * (m : ℂ) * 2 + (-3 - 2 * (r : ℂ)))) = ω ^ r := by
        rw [show 2 * Real.pi * Complex.I / 3 *
            (-(3 : ℂ) * (m : ℂ) * 2 + (-3 - 2 * (r : ℂ))) =
            (2 * Real.pi * Complex.I / 3) * (r : ℂ) +
              ((-2 * (m : ℤ) - 1 - (r : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by
          push_cast; ring,
          Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
        dsimp [ω]; rw [← Complex.exp_nat_mul]; congr 1; ring
      rw [hpos1, one_mul, he1, he2]
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, hsum2, hsum1, mul_one]
    have hpi6 : Complex.exp (Real.pi * Complex.I / 6) +
        Complex.exp (-Real.pi * Complex.I / 6) = (Real.sqrt 3 : ℂ) := by
      rw [show (Real.pi * Complex.I / 6 : ℂ) = ((Real.pi / 6 : ℝ) : ℂ) * Complex.I by
        push_cast; ring, show (-Real.pi * Complex.I / 6 : ℂ) =
        (-(Real.pi / 6 : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
      rw [← Complex.ofReal_cos, Real.cos_pi_div_six]; push_cast; ring
    exact hpi6

private lemma p1_rootSigmaTwoMain_eq (β β₁ c₁ : ℕ)
    (hβ : (β = 3 ∧ β₁ = 1 ∧ c₁ = 3) ∨ (β = 6 ∧ β₁ = 2 ∧ c₁ = 3)) (n : ℕ) :
    Real.sin (Real.pi * (β : ℝ) / (9 : ℝ)) *
        ((∑ r ∈ (Finset.range (3 * 9 + 1)).filter (fun r ↦ 0 < deltaPlus (β : ℤ) 9 1 r 3),
            sumD (β : ℤ) 9 1 3 (-n) (mPlus (β : ℤ) 9 1 r) *
              mainBesselTerm 3 1 n (deltaPlus (β : ℤ) 9 1 r 3)) +
         (∑ r ∈ (Finset.range (3 * 9 + 1)).filter (fun r ↦ 0 < deltaMinus (β : ℤ) 9 1 r 3),
            sumD (β : ℤ) 9 1 3 (-n) (mMinus (β : ℤ) 9 1 r) *
              mainBesselTerm 3 1 n (deltaMinus (β : ℤ) 9 1 r 3))) =
      Real.sin (Real.pi * (β₁ : ℝ) / (c₁ : ℝ)) *
        ((∑ r ∈ (Finset.range (3 * c₁ + 1)).filter
            (fun r ↦ 0 < deltaPlus (β₁ : ℤ) c₁ 1 r 3),
            sumD (β₁ : ℤ) c₁ 1 3 (-n) (mPlus (β₁ : ℤ) c₁ 1 r) *
              mainBesselTerm 3 1 n (deltaPlus (β₁ : ℤ) c₁ 1 r 3)) +
         (∑ r ∈ (Finset.range (3 * c₁ + 1)).filter
            (fun r ↦ 0 < deltaMinus (β₁ : ℤ) c₁ 1 r 3),
            sumD (β₁ : ℤ) c₁ 1 3 (-n) (mMinus (β₁ : ℤ) c₁ 1 r) *
              mainBesselTerm 3 1 n (deltaMinus (β₁ : ℤ) c₁ 1 r 3))) := by
  have hrp1_9 : reducedP1 1 9 = 1 := by rw [reducedP1_def]; decide
  have hrc1_9 : reducedC1 1 9 = 9 := by rw [reducedC1_def]; decide
  have hrp1_3 : reducedP1 1 3 = 1 := by rw [reducedP1_def]; decide
  have hrc1_3 : reducedC1 1 3 = 3 := by rw [reducedC1_def]; decide
  have hfilt0 : ∀ (N : ℕ) (hN : 0 < N) (f : ℕ → ℝ) (hf0 : 0 < f 0)
      (hfr : ∀ r, 1 ≤ r → f r ≤ 0), (Finset.range N).filter (fun r ↦ 0 < f r) = {0} := by
    intro N hN f hf0 hfr; ext r
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
    refine ⟨fun ⟨_, hr⟩ ↦ by_contra fun h0 ↦
        not_le.mpr hr (hfr r (Nat.pos_of_ne_zero h0)),
      fun h ↦ h ▸ ⟨hN, hf0⟩⟩
  rcases hβ with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · have hdp9 : ∀ r : ℕ, deltaPlus 3 9 1 r 3 = 1 / 72 - (r : ℝ) / 3 := fun r ↦ by
      rw [deltaPlus_def, paramL_def, hrp1_9, hrc1_9]; norm_num; ring
    have hdp3 : ∀ r : ℕ, deltaPlus 1 3 1 r 3 = 1 / 72 - (r : ℝ) / 3 := fun r ↦ by
      rw [deltaPlus_def, paramL_def, hrp1_3, hrc1_3]; norm_num; ring
    have hdm9 : ∀ r : ℕ, deltaMinus 3 9 1 r 3 < 0 := fun r ↦ by
      rw [deltaMinus_def, paramL_def, hrp1_9, hrc1_9]; norm_num; linarith
    have hdm3 : ∀ r : ℕ, deltaMinus 1 3 1 r 3 < 0 := fun r ↦ by
      rw [deltaMinus_def, paramL_def, hrp1_3, hrc1_3]; norm_num; linarith
    have hf9p := hfilt0 (3 * 9 + 1) (by decide) (fun r ↦ deltaPlus 3 9 1 r 3)
      (by rw [hdp9]; norm_num) fun r hr ↦ by
      rw [hdp9]; have : (1 : ℝ) ≤ (r : ℝ) := mod_cast hr; linarith
    have hf3p := hfilt0 (3 * 3 + 1) (by decide) (fun r ↦ deltaPlus 1 3 1 r 3)
      (by rw [hdp3]; norm_num) fun r hr ↦ by
      rw [hdp3]; have : (1 : ℝ) ≤ (r : ℝ) := mod_cast hr; linarith
    have hf9m : (Finset.range (3 * 9 + 1)).filter (fun r ↦ 0 < deltaMinus 3 9 1 r 3) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun r _ ↦ not_lt.mpr (hdm9 r).le
    have hf3m : (Finset.range (3 * 3 + 1)).filter (fun r ↦ 0 < deltaMinus 1 3 1 r 3) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun r _ ↦ not_lt.mpr (hdm3 r).le
    have hsD9 : sumD 3 9 1 3 (-n) (mPlus 3 9 1 0) = 1 := by
      rw [sumD_def, paramL_def, hrp1_9, hrc1_9]; simp; norm_num
    have hsD3 : sumD 1 3 1 3 (-n) (mPlus 1 3 1 0) = 1 := by
      rw [sumD_def, paramL_def, hrp1_3, hrc1_3]; simp
    simp only [Nat.cast_one, Nat.cast_ofNat]
    rw [hf9p, hf3p, hf9m, hf3m, Finset.sum_singleton, Finset.sum_singleton,
      Finset.sum_empty, Finset.sum_empty, add_zero, add_zero, hsD9, hsD3, hdp9 0, hdp3 0,
      show Real.pi * 3 / 9 = Real.pi * 1 / 3 by ring]
  · have hdp9 : ∀ r : ℕ, deltaPlus 6 9 1 r 3 = 1 / 72 - 2 * (r : ℝ) / 3 := fun r ↦ by
      rw [deltaPlus_def, paramL_def, hrp1_9, hrc1_9]; norm_num; ring
    have hdp3 : ∀ r : ℕ, deltaPlus 2 3 1 r 3 = 1 / 72 - 2 * (r : ℝ) / 3 := fun r ↦ by
      rw [deltaPlus_def, paramL_def, hrp1_3, hrc1_3]; norm_num; ring
    have hdm9 : ∀ r : ℕ, deltaMinus 6 9 1 r 3 < 0 := fun r ↦ by
      rw [deltaMinus_def, paramL_def, hrp1_9, hrc1_9]; norm_num; linarith
    have hdm3 : ∀ r : ℕ, deltaMinus 2 3 1 r 3 < 0 := fun r ↦ by
      rw [deltaMinus_def, paramL_def, hrp1_3, hrc1_3]; norm_num; linarith
    have hf9p := hfilt0 (3 * 9 + 1) (by decide) (fun r ↦ deltaPlus 6 9 1 r 3)
      (by rw [hdp9]; norm_num) fun r hr ↦ by
      rw [hdp9]; have : (1 : ℝ) ≤ (r : ℝ) := mod_cast hr; linarith
    have hf3p := hfilt0 (3 * 3 + 1) (by decide) (fun r ↦ deltaPlus 2 3 1 r 3)
      (by rw [hdp3]; norm_num) fun r hr ↦ by
      rw [hdp3]; have : (1 : ℝ) ≤ (r : ℝ) := mod_cast hr; linarith
    have hf9m : (Finset.range (3 * 9 + 1)).filter (fun r ↦ 0 < deltaMinus 6 9 1 r 3) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun r _ ↦ not_lt.mpr (hdm9 r).le
    have hf3m : (Finset.range (3 * 3 + 1)).filter (fun r ↦ 0 < deltaMinus 2 3 1 r 3) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun r _ ↦ not_lt.mpr (hdm3 r).le
    have hsD9 : sumD 6 9 1 3 (-n) (mPlus 6 9 1 0) = 1 := by
      rw [sumD_def, paramL_def, hrp1_9, hrc1_9]; simp; norm_num
    have hsD3 : sumD 2 3 1 3 (-n) (mPlus 2 3 1 0) = 1 := by
      rw [sumD_def, paramL_def, hrp1_3, hrc1_3]; simp; norm_num
    simp only [Nat.cast_ofNat]
    rw [hf9p, hf3p, hf9m, hf3m, Finset.sum_singleton, Finset.sum_singleton,
      Finset.sum_empty, Finset.sum_empty, add_zero, add_zero, hsD9, hsD3, hdp9 0, hdp3 0,
      show Real.pi * 6 / 9 = Real.pi * 2 / 3 by ring]

private lemma abs_sin_pi_mul_div_three {x : ℤ} (hx : ¬ (3 : ℤ) ∣ x) :
    |Real.sin (Real.pi * (x : ℝ) / 3)| = Real.sqrt 3 / 2 := by
  have hmod : x % 3 = 1 ∨ x % 3 = 2 := by
    have : x % 3 ≠ 0 := fun h0 ↦ hx (Int.dvd_of_emod_eq_zero h0)
    omega
  have hsplit : Real.pi * (x : ℝ) / 3 =
      Real.pi * ((x % 3 : ℤ) : ℝ) / 3 + ((x / 3 : ℤ) : ℝ) * Real.pi := by
    have hdiv_int : x = 3 * (x / 3) + x % 3 := by omega
    have hdiv : (x : ℝ) = 3 * ((x / 3 : ℤ) : ℝ) + ((x % 3 : ℤ) : ℝ) := by
      exact_mod_cast hdiv_int
    rw [hdiv]; ring
  rw [hsplit, Real.sin_add_int_mul_pi, abs_mul, abs_neg_one_zpow, one_mul]
  rcases hmod with h1 | h2
  · rw [h1, Int.cast_one, mul_one, Real.sin_pi_div_three, abs_of_nonneg (by positivity)]
  · rw [h2, Int.cast_ofNat, show Real.pi * 2 / 3 = Real.pi - Real.pi / 3 by ring,
      Real.sin_pi_sub, Real.sin_pi_div_three, abs_of_nonneg (by positivity)]

private lemma norm_sumB_three_nine_le (β c p : ℕ)
    (hβc : (c = 3 ∧ (β = 1 ∨ β = 2)) ∨ (c = 9 ∧ (β = 3 ∨ β = 6)))
    (_hp : 1 ≤ p) (hcp : c ∣ p) (n : ℤ) :
    ‖sumB (β : ℤ) c p 3 n 0‖ ≤ 2 * (p : ℝ) := by
  have h3p : 3 ∣ p := by
    rcases hβc with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact hcp
    · exact dvd_trans (by decide : 3 ∣ 9) hcp
  have hterm : ∀ h ∈ coprimeResidues p,
      ‖(dedekindOmega (h : ℤ) p ^ 3 /
          (Real.sin (Real.pi * (β : ℝ) * (modNegInv (h : ℤ) p : ℝ) / (c : ℝ)) : ℂ)) *
        Complex.exp (-Real.pi * Complex.I * (β : ℂ) ^ 2 * (reducedP1 p c : ℂ) *
          (modNegInv (h : ℤ) p : ℂ) / (c : ℂ)) *
        Complex.exp (2 * Real.pi * Complex.I / (p : ℂ) *
          ((n : ℂ) * (h : ℂ) + (0 : ℂ) * (modNegInv (h : ℤ) p : ℂ)))‖ ≤ 2 :=
      fun h hh ↦ by
    have hcop_hp : Int.gcd (h : ℤ) p = 1 := by
      rw [coprimeResidues_def] at hh
      simpa [Int.gcd_natCast_natCast] using (Finset.mem_filter.mp hh).2
    have hmul := mul_modNegInv_modEq_neg_one hcop_hp
    have hndvd3 : ¬ (3 : ℤ) ∣ (modNegInv (h : ℤ) p) := by
      intro hdvd
      have hdvd_p : (3 : ℤ) ∣ (p : ℤ) := Int.natCast_dvd_natCast.mpr h3p
      have h1 : (3 : ℤ) ∣ (h : ℤ) * modNegInv (h : ℤ) p + 1 :=
        Int.dvd_trans hdvd_p (Int.modEq_iff_dvd.mp hmul.symm)
      have h2 : (3 : ℤ) ∣ (h : ℤ) * modNegInv (h : ℤ) p := dvd_mul_of_dvd_right hdvd _
      have h3 : (3 : ℤ) ∣ 1 := (Int.dvd_add_right h2).mp h1
      exact absurd (Int.le_of_dvd (by decide) h3) (by decide)
    have hsin_eq : |Real.sin (Real.pi * (β : ℝ) * (modNegInv (h : ℤ) p : ℝ) / (c : ℝ))| =
        Real.sqrt 3 / 2 := by
      rcases hβc with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩
      · simpa using abs_sin_pi_mul_div_three hndvd3
      · have hnd2 : ¬ (3 : ℤ) ∣ (2 * modNegInv (h : ℤ) p) := by omega
        simpa [mul_assoc, mul_comm, mul_left_comm] using abs_sin_pi_mul_div_three hnd2
      · have heq :
            Real.pi * ((3 : ℕ) : ℝ) * (modNegInv (h : ℤ) p : ℝ) / ((9 : ℕ) : ℝ) =
              Real.pi * (modNegInv (h : ℤ) p : ℝ) / 3 := by push_cast; ring
        rw [heq]; exact abs_sin_pi_mul_div_three hndvd3
      · have heq :
            Real.pi * ((6 : ℕ) : ℝ) * (modNegInv (h : ℤ) p : ℝ) / ((9 : ℕ) : ℝ) =
              Real.pi * ((2 * modNegInv (h : ℤ) p : ℤ) : ℝ) / 3 := by push_cast; ring
        have hnd2 : ¬ (3 : ℤ) ∣ (2 * modNegInv (h : ℤ) p) := by omega
        rw [heq]; exact abs_sin_pi_mul_div_three hnd2
    rw [norm_mul, norm_mul, norm_div, norm_pow, norm_dedekindOmega, one_pow,
      Complex.norm_real, Real.norm_eq_abs, hsin_eq]
    have harg1 : (-Real.pi * Complex.I * (β : ℂ) ^ 2 * (reducedP1 p c : ℂ) *
        (modNegInv (h : ℤ) p : ℂ) / (c : ℂ)) =
        ((-Real.pi * (β : ℝ) ^ 2 * (reducedP1 p c : ℝ) *
          (modNegInv (h : ℤ) p : ℝ) / (c : ℝ) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    have harg2 : (2 * Real.pi * Complex.I / (p : ℂ) *
        ((n : ℂ) * (h : ℂ) + (0 : ℂ) * (modNegInv (h : ℤ) p : ℂ))) =
        ((2 * Real.pi / (p : ℝ) * ((n : ℝ) * (h : ℝ)) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [harg1, Complex.norm_exp_ofReal_mul_I, harg2, Complex.norm_exp_ofReal_mul_I,
      mul_one, mul_one]
    have hsq3 : 1 ≤ Real.sqrt 3 := Real.le_sqrt_of_sq_le (by norm_num)
    rw [div_le_iff₀ (by positivity)]
    linarith
  rw [sumB_def, norm_mul, norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul,
    Complex.norm_real, Real.norm_eq_abs]
  simp only [Int.cast_natCast, Int.cast_zero]
  calc |Real.sin (Real.pi * (β : ℝ) / (c : ℝ))| *
        ‖∑ h ∈ coprimeResidues p,
          (dedekindOmega (h : ℤ) p ^ 3 /
              (Real.sin (Real.pi * (β : ℝ) * (modNegInv (h : ℤ) p : ℝ) / (c : ℝ)) : ℂ)) *
            Complex.exp (-Real.pi * Complex.I * (β : ℂ) ^ 2 * (reducedP1 p c : ℂ) *
              (modNegInv (h : ℤ) p : ℂ) / (c : ℂ)) *
            Complex.exp (2 * Real.pi * Complex.I / (p : ℂ) *
              ((n : ℂ) * (h : ℂ) + (0 : ℂ) * (modNegInv (h : ℤ) p : ℂ)))‖
      ≤ 1 * ∑ _h ∈ coprimeResidues p, (2 : ℝ) := by
        refine mul_le_mul (Real.abs_sin_le_one _)
          ((norm_sum_le _ _).trans (Finset.sum_le_sum fun h hh ↦ hterm h hh))
          (norm_nonneg _) zero_le_one
    _ = 2 * ((coprimeResidues p).card : ℝ) := by
        rw [one_mul, Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ 2 * (p : ℝ) := by
        gcongr
        have hsub : coprimeResidues p ⊆ Finset.range p := by
          rw [coprimeResidues_def]; exact Finset.filter_subset _ _
        exact (Finset.card_le_card hsub).trans_eq (Finset.card_range p)

private lemma norm_sumD_le_ce (β : ℤ) (c p : ℕ) (n m : ℤ) :
    ‖sumD β c p 3 n m‖ ≤ (p : ℝ) := by
  rw [sumD_def, norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul]
  calc ‖∑ h ∈ coprimeResidues p, dedekindOmega (h : ℤ) p ^ 3 *
        Complex.exp (2 * Real.pi * Complex.I / (p : ℂ) *
          ((n : ℂ) * (h : ℂ) + (m : ℂ) * (modNegInv (h : ℤ) p : ℂ)))‖
      ≤ ∑ _h ∈ coprimeResidues p, (1 : ℝ) := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun h _ ↦ ?_)
        rw [norm_mul, norm_pow, norm_dedekindOmega, one_pow, one_mul]
        have harg : (2 * Real.pi * Complex.I / (p : ℂ) *
            ((n : ℂ) * (h : ℂ) + (m : ℂ) * (modNegInv (h : ℤ) p : ℂ))) =
            ((2 * Real.pi / (p : ℝ) *
              ((n : ℝ) * (h : ℝ) + (m : ℝ) * (modNegInv (h : ℤ) p : ℝ)) : ℝ) : ℂ) *
              Complex.I := by
          push_cast; ring
        rw [harg, Complex.norm_exp_ofReal_mul_I]
    _ ≤ (p : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_one, coprimeResidues_def]
        exact_mod_cast (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq
          (Finset.card_range p)

private lemma norm_mainBesselTerm_three_le {p n : ℕ} (hp1 : 1 ≤ p) (hn : 9 ≤ n)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ24 : 24 * δ ≤ 21) (hδp : 288 * δ ≤ (p : ℝ) ^ 2) :
    ‖mainBesselTerm 3 p n δ‖ ≤ 2 * Real.pi * Real.exp (muThree n / 6) := by
  have hnR : (9 : ℝ) ≤ (n : ℝ) := mod_cast hn
  have hpR : (1 : ℝ) ≤ (p : ℝ) := mod_cast hp1
  have hden_pos : 0 < 24 * (n : ℝ) - 3 := by linarith
  have hratio_le : 24 * δ / (24 * (n : ℝ) - 3) ≤ 1 := by
    rw [div_le_one hden_pos]; linarith
  have hrpow_le : (24 * δ / (24 * (n : ℝ) - 3)) ^ ((3 : ℝ) / 4) ≤ 1 :=
    Real.rpow_le_one (by positivity) hratio_le (by norm_num)
  set x : ℝ := Real.pi / (p : ℝ) * Real.sqrt (2 * δ * (24 * (n : ℝ) - 3) / 3)
  have hμ6_ge : 2 ≤ muThree n / 6 := by
    rw [muThree_def]
    have hsq : 4 ≤ Real.sqrt (2 * (n : ℝ) - 1 / 4) :=
      Real.le_sqrt_of_sq_le (by linarith)
    nlinarith [Real.pi_gt_three]
  have hx_pos : 0 < x := by dsimp [x]; positivity
  have hx_le : x ≤ muThree n / 6 := by
    rw [← Real.sqrt_sq hx_pos.le, ← Real.sqrt_sq (by linarith : 0 ≤ muThree n / 6)]
    refine Real.sqrt_le_sqrt ?_
    have hpow : x ^ 2 =
        Real.pi ^ 2 * (288 * δ / (p : ℝ) ^ 2) * (2 * (n : ℝ) - 1 / 4) / 36 := by
      dsimp [x]
      rw [mul_pow, div_pow, Real.sq_sqrt (by positivity)]
      ring
    have hmu : (muThree n / 6) ^ 2 = Real.pi ^ 2 * (2 * (n : ℝ) - 1 / 4) / 36 := by
      rw [div_pow, muThree_def, mul_pow, Real.sq_sqrt (by linarith)]
      norm_num
    have hpi2 : 0 ≤ Real.pi ^ 2 := by positivity
    have h2n : 0 ≤ 2 * (n : ℝ) - 1 / 4 := by linarith
    have hle1 : 288 * δ / (p : ℝ) ^ 2 ≤ 1 := by
      rw [div_le_one (by positivity)]; exact hδp
    rw [hpow, hmu]
    nlinarith [mul_nonneg hpi2 h2n]
  have hI_mono := (strictMonoOn_besselI (by norm_num : (0 : ℝ) ≤ 3 / 2)).monotoneOn
  have hI_le : Real.besselI (3 / 2) x ≤ Real.exp (muThree n / 6) := by
    calc Real.besselI (3 / 2) x
        ≤ Real.besselI (3 / 2) (muThree n / 6) :=
          hI_mono (Set.mem_Ioi.mpr hx_pos) (Set.mem_Ioi.mpr (by linarith)) hx_le
      _ ≤ Real.exp (muThree n / 6) / Real.sqrt (2 * Real.pi * (muThree n / 6)) :=
          besselI_three_halves_le (by linarith)
      _ ≤ Real.exp (muThree n / 6) := by
          have hsq : 1 ≤ Real.sqrt (2 * Real.pi * (muThree n / 6)) :=
            Real.le_sqrt_of_sq_le (by nlinarith [Real.pi_gt_three])
          exact div_le_self (Real.exp_pos _).le hsq
  rw [mainBesselTerm_def, Complex.norm_real, Real.norm_eq_abs]
  simp only [Nat.cast_ofNat]
  have hI_nn : 0 ≤ Real.besselI (3 / 2) x := (Real.besselI_pos (by norm_num) hx_pos).le
  rw [abs_of_nonneg (by positivity)]
  have h2pi : 2 * Real.pi / (p : ℝ) ≤ 2 * Real.pi :=
    div_le_self (by positivity) hpR
  calc 2 * Real.pi / (p : ℝ) * (24 * δ / (24 * (n : ℝ) - 3)) ^ ((3 : ℝ) / 4) *
        Real.besselI (3 / 2) x
      ≤ (2 * Real.pi * 1) * Real.besselI (3 / 2) x :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul h2pi hrpow_le (by positivity) (by positivity)) hI_nn
    _ ≤ 2 * Real.pi * Real.exp (muThree n / 6) := by
        rw [mul_one]; exact mul_le_mul_of_nonneg_left hI_le (by positivity)

private lemma rootSigmaTwo_delta_bound_nine (β : ℕ) (hβ : β = 3 ∨ β = 6)
    {p : ℕ} (hp2 : 2 ≤ p) (hp3 : p ≠ 3) :
    (∀ r ∈ (Finset.range (3 * 9 + 1)).filter (fun r ↦ 0 < deltaPlus (β : ℤ) 9 p r 3),
      0 < deltaPlus (β : ℤ) 9 p r 3 ∧ 24 * deltaPlus (β : ℤ) 9 p r 3 ≤ 21 ∧
        288 * deltaPlus (β : ℤ) 9 p r 3 ≤ (p : ℝ) ^ 2) ∧
    (∀ r ∈ (Finset.range (3 * 9 + 1)).filter (fun r ↦ 0 < deltaMinus (β : ℤ) 9 p r 3),
      0 < deltaMinus (β : ℤ) 9 p r 3 ∧ 24 * deltaMinus (β : ℤ) 9 p r 3 ≤ 21 ∧
        288 * deltaMinus (β : ℤ) 9 p r 3 ≤ (p : ℝ) ^ 2) := by
  by_cases h3p : 3 ∣ p
  · have hp6 : 6 ≤ p := by
      obtain ⟨q, rfl⟩ := h3p
      have : q ≠ 0 ∧ q ≠ 1 := ⟨fun h ↦ by omega, fun h ↦ by omega⟩
      omega
    have hpR6 : (6 : ℝ) ≤ (p : ℝ) := mod_cast hp6
    have hp2_36 : (36 : ℝ) ≤ (p : ℝ) ^ 2 := by nlinarith
    have hc1_cases : reducedC1 p 9 = 1 ∨ reducedC1 p 9 = 3 := by
      rw [reducedC1_def]
      have hd9 : Nat.gcd p 9 ∣ 9 := Nat.gcd_dvd_right p 9
      have hd3 : 3 ∣ Nat.gcd p 9 := Nat.dvd_gcd h3p (by decide)
      have hle : Nat.gcd p 9 ≤ 9 := Nat.le_of_dvd (by decide) hd9
      interval_cases h : Nat.gcd p 9 <;> simp_all
    have hL0 : paramL (β : ℤ) p 9 = 0 := by
      rw [paramL_def]
      have h3β : (3 : ℤ) ∣ (β : ℤ) := by rcases hβ with rfl | rfl <;> decide
      rcases hc1_cases with hc1 | hc1 <;> rw [hc1]
      · simp
      · obtain ⟨q, hq⟩ := h3β
        rw [hq]
        simp only [Nat.cast_ofNat]
        rw [show (3 * q * (reducedP1 p 9 : ℤ)) = 3 * (q * (reducedP1 p 9 : ℤ)) by ring,
          Int.mul_emod_right]
    have hdp_le : ∀ r : ℕ, deltaPlus (β : ℤ) 9 p r 3 ≤ 1 / 8 := fun r ↦ by
      rw [deltaPlus_def, hL0]; norm_num
    have hdm_le : ∀ r : ℕ, deltaMinus (β : ℤ) 9 p r 3 ≤ 1 / 8 := fun r ↦ by
      rw [deltaMinus_def, hL0]
      have hr0 : (0 : ℝ) ≤ (r : ℝ) := by exact_mod_cast Nat.zero_le r
      norm_num; linarith
    refine ⟨fun r hr ↦ ?_, fun r hr ↦ ?_⟩
    · have hrp := (Finset.mem_filter.mp hr).2
      have hle := hdp_le r
      exact ⟨hrp, by linarith, by linarith⟩
    · have hrm := (Finset.mem_filter.mp hr).2
      have hle := hdm_le r
      exact ⟨hrm, by linarith, by linarith⟩
  · have hcop : Nat.Coprime p 9 := by
      rw [show (9 : ℕ) = 3 ^ 2 by decide]
      exact ((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 3)).mpr h3p).symm.pow_right 2
    have hgc : Nat.gcd p 9 = 1 := hcop
    have hrp1 : reducedP1 p 9 = p := by rw [reducedP1_def, hgc, Nat.div_one]
    have hrc1 : reducedC1 p 9 = 9 := by rw [reducedC1_def, hgc, Nat.div_one]
    have hL_cases : paramL (β : ℤ) p 9 = 3 ∨ paramL (β : ℤ) p 9 = 6 := by
      rw [paramL_def, hrp1, hrc1]
      have hp_mod : p % 3 = 1 ∨ p % 3 = 2 := by omega
      rcases hβ with rfl | rfl <;> rcases hp_mod with h1 | h2 <;> omega
    have hdp_le : ∀ r : ℕ, deltaPlus (β : ℤ) 9 p r 3 ≤ 1 / 72 := fun r ↦ by
      rw [deltaPlus_def, hrc1]
      have hr0 : (0 : ℝ) ≤ (r : ℝ) := by exact_mod_cast Nat.zero_le r
      rcases hL_cases with hL | hL <;> rw [hL]
      · norm_num; nlinarith
      · norm_num; nlinarith
    have hdm_neg : ∀ r : ℕ, deltaMinus (β : ℤ) 9 p r 3 < 0 := fun r ↦ by
      rw [deltaMinus_def, hrc1]
      have hr0 : (0 : ℝ) ≤ (r : ℝ) := by exact_mod_cast Nat.zero_le r
      rcases hL_cases with hL | hL <;> rw [hL]
      · norm_num; nlinarith
      · norm_num; nlinarith
    have hpR2 : (2 : ℝ) ≤ (p : ℝ) := mod_cast hp2
    have hp2_4 : (4 : ℝ) ≤ (p : ℝ) ^ 2 := by nlinarith
    refine ⟨fun r hr ↦ ?_, fun r hr ↦ ?_⟩
    · have hrp := (Finset.mem_filter.mp hr).2
      have hle := hdp_le r
      exact ⟨hrp, by linarith, by linarith⟩
    · exact absurd (Finset.mem_filter.mp hr).2 (not_lt.mpr (hdm_neg r).le)

private lemma rootSigmaTwo_delta_bound_three (β₁ : ℕ) (hβ₁ : β₁ = 1 ∨ β₁ = 2)
    {p : ℕ} (hp2 : 2 ≤ p) (hnd3 : ¬ 3 ∣ p) :
    (∀ r ∈ (Finset.range (3 * 3 + 1)).filter (fun r ↦ 0 < deltaPlus (β₁ : ℤ) 3 p r 3),
      0 < deltaPlus (β₁ : ℤ) 3 p r 3 ∧ 24 * deltaPlus (β₁ : ℤ) 3 p r 3 ≤ 21 ∧
        288 * deltaPlus (β₁ : ℤ) 3 p r 3 ≤ (p : ℝ) ^ 2) ∧
    (∀ r ∈ (Finset.range (3 * 3 + 1)).filter (fun r ↦ 0 < deltaMinus (β₁ : ℤ) 3 p r 3),
      0 < deltaMinus (β₁ : ℤ) 3 p r 3 ∧ 24 * deltaMinus (β₁ : ℤ) 3 p r 3 ≤ 21 ∧
        288 * deltaMinus (β₁ : ℤ) 3 p r 3 ≤ (p : ℝ) ^ 2) := by
  have hcop : Nat.Coprime p 3 :=
    ((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 3)).mpr hnd3).symm
  have hgc : Nat.gcd p 3 = 1 := hcop
  have hrp1 : reducedP1 p 3 = p := by rw [reducedP1_def, hgc, Nat.div_one]
  have hrc1 : reducedC1 p 3 = 3 := by rw [reducedC1_def, hgc, Nat.div_one]
  have hl_pos : 0 < paramL (β₁ : ℤ) p 3 := by
    rw [paramL_def, hrp1, hrc1]
    rcases hβ₁ with rfl | rfl <;> simp only [Nat.cast_one, Nat.cast_ofNat] <;> omega
  have hl_lt : paramL (β₁ : ℤ) p 3 < (reducedC1 p 3 : ℤ) := by
    rw [paramL_def, hrp1, hrc1]
    rcases hβ₁ with rfl | rfl <;> simp only [Nat.cast_one, Nat.cast_ofNat] <;> omega
  have hc1_le : reducedC1 p 3 ≤ 3 := by rw [hrc1]
  have hdz : deltaZero 3 3 = 1 / 72 := by rw [deltaZero_def]; norm_num
  have hpR2 : (2 : ℝ) ≤ (p : ℝ) := mod_cast hp2
  have hp2_4 : (4 : ℝ) ≤ (p : ℝ) ^ 2 := by nlinarith
  refine ⟨fun r hr ↦ ?_, fun r hr ↦ ?_⟩
  · have hrp := (Finset.mem_filter.mp hr).2
    have hle := deltaPlus_le_deltaZero hl_pos hl_lt hc1_le (r := r) (k := 3)
    rw [hdz] at hle
    exact ⟨hrp, by linarith, by linarith⟩
  · have hrm := (Finset.mem_filter.mp hr).2
    have hle := (deltaMinus_lt_deltaZero hl_pos hl_lt hc1_le (r := r) (k := 3)).le
    rw [hdz] at hle
    exact ⟨hrm, by linarith, by linarith⟩

private lemma nat_sqrt_cast_le (n : ℕ) : (Nat.sqrt n : ℝ) ≤ Real.sqrt (n : ℝ) :=
  Real.le_sqrt_of_sq_le (by have := Nat.sqrt_le n; rw [sq]; exact_mod_cast this)

private lemma norm_rootSigmaOne_tail_le (β c : ℕ)
    (hβc : (c = 3 ∧ (β = 1 ∨ β = 2)) ∨ (c = 9 ∧ (β = 3 ∨ β = 6)))
    {n : ℕ} (hn : 9 ≤ n) :
    ‖Complex.I * ∑ p ∈ ((Finset.Icc 1 (Nat.sqrt n)).filter (fun p ↦ c ∣ p)).erase 3,
        sumB (β : ℤ) c p 3 (-n) 0 * mainBesselTerm 3 p n ((3 : ℝ) / 24)‖ ≤
      4 * Real.pi * (n : ℝ) * Real.exp (muThree n / 6) := by
  rw [norm_mul, Complex.norm_I, one_mul]
  refine (norm_sum_le _ _).trans ?_
  have hcard : (((Finset.Icc 1 (Nat.sqrt n)).filter (fun p ↦ c ∣ p)).erase 3).card ≤
      Nat.sqrt n := by
    calc (((Finset.Icc 1 (Nat.sqrt n)).filter (fun p ↦ c ∣ p)).erase 3).card
        ≤ ((Finset.Icc 1 (Nat.sqrt n)).filter (fun p ↦ c ∣ p)).card := Finset.card_erase_le
      _ ≤ (Finset.Icc 1 (Nat.sqrt n)).card := Finset.card_filter_le _ _
      _ = Nat.sqrt n := by simp
  have hterm : ∀ p ∈ ((Finset.Icc 1 (Nat.sqrt n)).filter (fun p ↦ c ∣ p)).erase 3,
      ‖sumB (β : ℤ) c p 3 (-n) 0 * mainBesselTerm 3 p n ((3 : ℝ) / 24)‖ ≤
        4 * Real.pi * Real.sqrt (n : ℝ) * Real.exp (muThree n / 6) := fun p hp ↦ by
    have hne3 : p ≠ 3 := (Finset.mem_erase.mp hp).1
    have hmem := Finset.mem_filter.mp (Finset.mem_erase.mp hp).2
    have hp1 : 1 ≤ p := (Finset.mem_Icc.mp hmem.1).1
    have hcp : c ∣ p := hmem.2
    have hp6 : 6 ≤ p := by
      rcases hβc with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · obtain ⟨q, rfl⟩ := hcp
        have hq : 2 ≤ q := by omega
        omega
      · exact (Nat.le_of_dvd hp1 hcp).trans' (by decide)
    have hB : ‖sumB (β : ℤ) c p 3 (-n) 0‖ ≤ 2 * (p : ℝ) :=
      norm_sumB_three_nine_le β c p hβc hp1 hcp (-n)
    have hI :
        ‖mainBesselTerm 3 p n ((3 : ℝ) / 24)‖ ≤ 2 * Real.pi * Real.exp (muThree n / 6) :=
      norm_mainBesselTerm_three_le hp1 hn (by norm_num) (by norm_num) (by
        have hpR6 : (6 : ℝ) ≤ (p : ℝ) := mod_cast hp6
        nlinarith)
    have hpN : (p : ℝ) ≤ Real.sqrt (n : ℝ) :=
      (Nat.cast_le.mpr (Finset.mem_Icc.mp hmem.1).2).trans (nat_sqrt_cast_le n)
    calc ‖sumB (β : ℤ) c p 3 (-n) 0 * mainBesselTerm 3 p n ((3 : ℝ) / 24)‖
        ≤ (2 * (p : ℝ)) * (2 * Real.pi * Real.exp (muThree n / 6)) := by
          rw [norm_mul]; exact mul_le_mul hB hI (norm_nonneg _) (by positivity)
      _ ≤ (2 * Real.sqrt (n : ℝ)) * (2 * Real.pi * Real.exp (muThree n / 6)) := by
          gcongr
      _ = 4 * Real.pi * Real.sqrt (n : ℝ) * Real.exp (muThree n / 6) := by ring
  calc ∑ p ∈ ((Finset.Icc 1 (Nat.sqrt n)).filter (fun p ↦ c ∣ p)).erase 3,
        ‖sumB (β : ℤ) c p 3 (-n) 0 * mainBesselTerm 3 p n ((3 : ℝ) / 24)‖
      ≤ ∑ _p ∈ ((Finset.Icc 1 (Nat.sqrt n)).filter (fun p ↦ c ∣ p)).erase 3,
          4 * Real.pi * Real.sqrt (n : ℝ) * Real.exp (muThree n / 6) :=
        Finset.sum_le_sum hterm
    _ ≤ (Nat.sqrt n : ℝ) * (4 * Real.pi * Real.sqrt (n : ℝ) * Real.exp (muThree n / 6)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) (by positivity)
    _ ≤ Real.sqrt (n : ℝ) * (4 * Real.pi * Real.sqrt (n : ℝ) * Real.exp (muThree n / 6)) := by
        exact mul_le_mul_of_nonneg_right (nat_sqrt_cast_le n) (by positivity)
    _ = 4 * Real.pi * (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) * Real.exp (muThree n / 6) := by
        ring
    _ = 4 * Real.pi * (n : ℝ) * Real.exp (muThree n / 6) := by
        rw [Real.mul_self_sqrt (by positivity)]

private lemma norm_rootSigmaTwo_tail_le (β c : ℕ)
    (hβc : (c = 3 ∧ (β = 1 ∨ β = 2)) ∨ (c = 9 ∧ (β = 3 ∨ β = 6)))
    {n : ℕ} (hn : 9 ≤ n) :
    ‖2 * (Real.sin (Real.pi * (β : ℝ) / (c : ℝ)) : ℂ) *
      ∑ p ∈ (((Finset.Icc 1 (Nat.sqrt n)).filter (fun p ↦ ¬ c ∣ p)).erase 1).erase 3,
        ((∑ r ∈ (Finset.range (3 * c + 1)).filter (fun r ↦ 0 < deltaPlus (β : ℤ) c p r 3),
            sumD (β : ℤ) c p 3 (-n) (mPlus (β : ℤ) c p r) *
              mainBesselTerm 3 p n (deltaPlus (β : ℤ) c p r 3)) +
         (∑ r ∈ (Finset.range (3 * c + 1)).filter (fun r ↦ 0 < deltaMinus (β : ℤ) c p r 3),
            sumD (β : ℤ) c p 3 (-n) (mMinus (β : ℤ) c p r) *
              mainBesselTerm 3 p n (deltaMinus (β : ℤ) c p r 3)))‖ ≤
      224 * Real.pi * (n : ℝ) * Real.exp (muThree n / 6) := by
  set S := (((Finset.Icc 1 (Nat.sqrt n)).filter (fun p ↦ ¬ c ∣ p)).erase 1).erase 3
  rw [norm_mul, norm_mul, norm_ofNat, Complex.norm_real, Real.norm_eq_abs]
  have hsin_le : 2 * |Real.sin (Real.pi * (β : ℝ) / (c : ℝ))| ≤ 2 := by
    linarith [Real.abs_sin_le_one (Real.pi * (β : ℝ) / (c : ℝ))]
  have hcard : S.card ≤ Nat.sqrt n := by
    calc S.card ≤ ((Finset.Icc 1 (Nat.sqrt n)).filter (fun p ↦ ¬ c ∣ p)).card :=
          Finset.card_erase_le.trans Finset.card_erase_le
      _ ≤ (Finset.Icc 1 (Nat.sqrt n)).card := Finset.card_filter_le _ _
      _ = Nat.sqrt n := by simp
  have hterm : ∀ p ∈ S,
      ‖(∑ r ∈ (Finset.range (3 * c + 1)).filter (fun r ↦ 0 < deltaPlus (β : ℤ) c p r 3),
            sumD (β : ℤ) c p 3 (-n) (mPlus (β : ℤ) c p r) *
              mainBesselTerm 3 p n (deltaPlus (β : ℤ) c p r 3)) +
       (∑ r ∈ (Finset.range (3 * c + 1)).filter (fun r ↦ 0 < deltaMinus (β : ℤ) c p r 3),
            sumD (β : ℤ) c p 3 (-n) (mMinus (β : ℤ) c p r) *
              mainBesselTerm 3 p n (deltaMinus (β : ℤ) c p r 3))‖ ≤
        112 * Real.pi * Real.sqrt (n : ℝ) * Real.exp (muThree n / 6) := fun p hp ↦ by
    have hp3 : p ≠ 3 := (Finset.mem_erase.mp hp).1
    have hp1_ne : p ≠ 1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hp).2).1
    have hmem := Finset.mem_filter.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hp).2).2
    have hp1 : 1 ≤ p := (Finset.mem_Icc.mp hmem.1).1
    have hp2 : 2 ≤ p := by omega
    have hnd : ¬ c ∣ p := hmem.2
    have hpN : (p : ℝ) ≤ Real.sqrt (n : ℝ) :=
      (Nat.cast_le.mpr (Finset.mem_Icc.mp hmem.1).2).trans (nat_sqrt_cast_le n)
    have hbounds :
        (∀ r ∈ (Finset.range (3 * c + 1)).filter (fun r ↦ 0 < deltaPlus (β : ℤ) c p r 3),
          0 < deltaPlus (β : ℤ) c p r 3 ∧ 24 * deltaPlus (β : ℤ) c p r 3 ≤ 21 ∧
            288 * deltaPlus (β : ℤ) c p r 3 ≤ (p : ℝ) ^ 2) ∧
        (∀ r ∈ (Finset.range (3 * c + 1)).filter (fun r ↦ 0 < deltaMinus (β : ℤ) c p r 3),
          0 < deltaMinus (β : ℤ) c p r 3 ∧ 24 * deltaMinus (β : ℤ) c p r 3 ≤ 21 ∧
            288 * deltaMinus (β : ℤ) c p r 3 ≤ (p : ℝ) ^ 2) := by
      rcases hβc with ⟨rfl, hβ⟩ | ⟨rfl, hβ⟩
      · exact rootSigmaTwo_delta_bound_three β hβ hp2 hnd
      · exact rootSigmaTwo_delta_bound_nine β hβ hp2 hp3
    have hc_le : 3 * c + 1 ≤ 28 := by
      rcases hβc with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide
    have hP : ‖∑ r ∈ (Finset.range (3 * c + 1)).filter
          (fun r ↦ 0 < deltaPlus (β : ℤ) c p r 3),
          sumD (β : ℤ) c p 3 (-n) (mPlus (β : ℤ) c p r) *
            mainBesselTerm 3 p n (deltaPlus (β : ℤ) c p r 3)‖ ≤
        56 * Real.pi * Real.sqrt (n : ℝ) * Real.exp (muThree n / 6) := by
      refine (norm_sum_le _ _).trans ?_
      have hcardP : ((Finset.range (3 * c + 1)).filter
          (fun r ↦ 0 < deltaPlus (β : ℤ) c p r 3)).card ≤ 28 :=
        (Finset.card_filter_le _ _).trans ((Finset.card_range _).le.trans hc_le)
      calc ∑ r ∈ (Finset.range (3 * c + 1)).filter (fun r ↦ 0 < deltaPlus (β : ℤ) c p r 3),
            ‖sumD (β : ℤ) c p 3 (-n) (mPlus (β : ℤ) c p r) *
              mainBesselTerm 3 p n (deltaPlus (β : ℤ) c p r 3)‖
          ≤ ∑ _r ∈ (Finset.range (3 * c + 1)).filter
              (fun r ↦ 0 < deltaPlus (β : ℤ) c p r 3),
              2 * Real.pi * Real.sqrt (n : ℝ) * Real.exp (muThree n / 6) := by
            refine Finset.sum_le_sum fun r hr ↦ ?_
            obtain ⟨h1, h2, h3⟩ := hbounds.1 r hr
            have hD : ‖sumD (β : ℤ) c p 3 (-n) (mPlus (β : ℤ) c p r)‖ ≤ (p : ℝ) :=
              norm_sumD_le_ce (β : ℤ) c p (-n) (mPlus (β : ℤ) c p r)
            have hI := norm_mainBesselTerm_three_le hp1 hn h1 h2 h3
            calc ‖sumD (β : ℤ) c p 3 (-n) (mPlus (β : ℤ) c p r) *
                  mainBesselTerm 3 p n (deltaPlus (β : ℤ) c p r 3)‖
                ≤ (p : ℝ) * (2 * Real.pi * Real.exp (muThree n / 6)) := by
                  rw [norm_mul]; exact mul_le_mul hD hI (norm_nonneg _) (by positivity)
              _ ≤ Real.sqrt (n : ℝ) * (2 * Real.pi * Real.exp (muThree n / 6)) := by gcongr
              _ = 2 * Real.pi * Real.sqrt (n : ℝ) * Real.exp (muThree n / 6) := by ring
        _ ≤ (28 : ℝ) * (2 * Real.pi * Real.sqrt (n : ℝ) * Real.exp (muThree n / 6)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
            gcongr
            exact_mod_cast hcardP
        _ = 56 * Real.pi * Real.sqrt (n : ℝ) * Real.exp (muThree n / 6) := by ring
    have hM : ‖∑ r ∈ (Finset.range (3 * c + 1)).filter
          (fun r ↦ 0 < deltaMinus (β : ℤ) c p r 3),
          sumD (β : ℤ) c p 3 (-n) (mMinus (β : ℤ) c p r) *
            mainBesselTerm 3 p n (deltaMinus (β : ℤ) c p r 3)‖ ≤
        56 * Real.pi * Real.sqrt (n : ℝ) * Real.exp (muThree n / 6) := by
      refine (norm_sum_le _ _).trans ?_
      have hcardM : ((Finset.range (3 * c + 1)).filter
          (fun r ↦ 0 < deltaMinus (β : ℤ) c p r 3)).card ≤ 28 :=
        (Finset.card_filter_le _ _).trans ((Finset.card_range _).le.trans hc_le)
      calc ∑ r ∈ (Finset.range (3 * c + 1)).filter
              (fun r ↦ 0 < deltaMinus (β : ℤ) c p r 3),
            ‖sumD (β : ℤ) c p 3 (-n) (mMinus (β : ℤ) c p r) *
              mainBesselTerm 3 p n (deltaMinus (β : ℤ) c p r 3)‖
          ≤ ∑ _r ∈ (Finset.range (3 * c + 1)).filter
              (fun r ↦ 0 < deltaMinus (β : ℤ) c p r 3),
              2 * Real.pi * Real.sqrt (n : ℝ) * Real.exp (muThree n / 6) := by
            refine Finset.sum_le_sum fun r hr ↦ ?_
            obtain ⟨h1, h2, h3⟩ := hbounds.2 r hr
            have hD : ‖sumD (β : ℤ) c p 3 (-n) (mMinus (β : ℤ) c p r)‖ ≤ (p : ℝ) :=
              norm_sumD_le_ce (β : ℤ) c p (-n) (mMinus (β : ℤ) c p r)
            have hI := norm_mainBesselTerm_three_le hp1 hn h1 h2 h3
            calc ‖sumD (β : ℤ) c p 3 (-n) (mMinus (β : ℤ) c p r) *
                  mainBesselTerm 3 p n (deltaMinus (β : ℤ) c p r 3)‖
                ≤ (p : ℝ) * (2 * Real.pi * Real.exp (muThree n / 6)) := by
                  rw [norm_mul]; exact mul_le_mul hD hI (norm_nonneg _) (by positivity)
              _ ≤ Real.sqrt (n : ℝ) * (2 * Real.pi * Real.exp (muThree n / 6)) := by gcongr
              _ = 2 * Real.pi * Real.sqrt (n : ℝ) * Real.exp (muThree n / 6) := by ring
        _ ≤ (28 : ℝ) * (2 * Real.pi * Real.sqrt (n : ℝ) * Real.exp (muThree n / 6)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
            gcongr
            exact_mod_cast hcardM
        _ = 56 * Real.pi * Real.sqrt (n : ℝ) * Real.exp (muThree n / 6) := by ring
    exact (norm_add_le _ _).trans (by linarith)
  have hsum : ‖∑ p ∈ S,
      ((∑ r ∈ (Finset.range (3 * c + 1)).filter (fun r ↦ 0 < deltaPlus (β : ℤ) c p r 3),
            sumD (β : ℤ) c p 3 (-n) (mPlus (β : ℤ) c p r) *
              mainBesselTerm 3 p n (deltaPlus (β : ℤ) c p r 3)) +
       (∑ r ∈ (Finset.range (3 * c + 1)).filter (fun r ↦ 0 < deltaMinus (β : ℤ) c p r 3),
            sumD (β : ℤ) c p 3 (-n) (mMinus (β : ℤ) c p r) *
              mainBesselTerm 3 p n (deltaMinus (β : ℤ) c p r 3)))‖ ≤
      112 * Real.pi * (n : ℝ) * Real.exp (muThree n / 6) := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ p ∈ S, ‖_‖
        ≤ ∑ _p ∈ S, 112 * Real.pi * Real.sqrt (n : ℝ) * Real.exp (muThree n / 6) :=
          Finset.sum_le_sum hterm
      _ ≤ (Nat.sqrt n : ℝ) *
            (112 * Real.pi * Real.sqrt (n : ℝ) * Real.exp (muThree n / 6)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) (by positivity)
      _ ≤ Real.sqrt (n : ℝ) *
            (112 * Real.pi * Real.sqrt (n : ℝ) * Real.exp (muThree n / 6)) := by
          exact mul_le_mul_of_nonneg_right (nat_sqrt_cast_le n) (by positivity)
      _ = 112 * Real.pi *
            (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) * Real.exp (muThree n / 6) := by
          ring
      _ = 112 * Real.pi * (n : ℝ) * Real.exp (muThree n / 6) := by
          rw [Real.mul_self_sqrt (by positivity)]
  calc 2 * |Real.sin (Real.pi * (β : ℝ) / (c : ℝ))| * ‖∑ p ∈ S, _‖
      ≤ 2 * (112 * Real.pi * (n : ℝ) * Real.exp (muThree n / 6)) :=
        mul_le_mul hsin_le hsum (norm_nonneg _) zero_le_two
    _ = 224 * Real.pi * (n : ℝ) * Real.exp (muThree n / 6) := by ring

private lemma norm_mainBesselTerm_three_three_lb {n : ℕ} (hn : 9 ≤ n) :
    Real.exp (muThree n / 3) / (576 * (n : ℝ) ^ 2) ≤
      ‖(1 / 9 : ℂ) * mainBesselTerm 3 3 n (1 / 8)‖ := by
  have hnR : (9 : ℝ) ≤ (n : ℝ) := mod_cast hn
  set x : ℝ := muThree n / 3
  have hx_ge : 4 ≤ x := by
    dsimp [x]; rw [muThree_def]
    have hsq : 4 ≤ Real.sqrt (2 * (n : ℝ) - 1 / 4) :=
      Real.le_sqrt_of_sq_le (by linarith)
    nlinarith [Real.pi_gt_three]
  have hx_le : x ≤ 4 * (n : ℝ) := by
    dsimp [x]; rw [muThree_def]
    have hsq : Real.sqrt (2 * (n : ℝ) - 1 / 4) ≤ 3 * (n : ℝ) :=
      Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
    nlinarith [Real.pi_pos, Real.pi_lt_four]
  have harg_eq :
      Real.pi / (3 : ℝ) * Real.sqrt (2 * (1 / 8 : ℝ) * (24 * (n : ℝ) - 3) / 3) = x := by
    dsimp [x]; rw [muThree_def]
    have hsq : Real.sqrt (2 * (1 / 8 : ℝ) * (24 * (n : ℝ) - 3) / 3) =
        Real.sqrt (2 * (n : ℝ) - 1 / 4) := by congr 1; ring
    rw [hsq]; ring
  have hI_lb : Real.exp x / (16 * (n : ℝ)) ≤ Real.besselI (3 / 2) x := by
    rw [Real.besselI_three_halves (by linarith)]
    have hsq_rad : (1 / (4 * (n : ℝ))) ^ 2 ≤ 2 / (Real.pi * x) := by
      have h1 : Real.pi * x ≤ 16 * (n : ℝ) := by nlinarith [Real.pi_lt_four]
      have h2 : 2 / (16 * (n : ℝ)) ≤ 2 / (Real.pi * x) :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) h1
      have h3 : (1 / (4 * (n : ℝ))) ^ 2 ≤ 2 / (16 * (n : ℝ)) := by
        rw [div_pow, one_pow, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      exact h3.trans h2
    have hsq_lb : 1 / (4 * (n : ℝ)) ≤ Real.sqrt (2 / (Real.pi * x)) :=
      Real.le_sqrt_of_sq_le hsq_rad
    have hcosh_lb : (1 / 4 : ℝ) * Real.exp x ≤ Real.cosh x - Real.sinh x / x := by
      rw [Real.cosh_eq, Real.sinh_eq]
      have hcoef : (1 / 2 : ℝ) ≤ 1 - 1 / x := by
        have h14 : 1 / x ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hx_ge
        linarith
      have h1 : (1 / 2 : ℝ) * Real.exp x ≤ (1 - 1 / x) * Real.exp x :=
        mul_le_mul_of_nonneg_right hcoef (Real.exp_pos x).le
      have h2 : 0 ≤ (1 + 1 / x) * Real.exp (-x) := by positivity
      have heq : (Real.exp x + Real.exp (-x)) / 2 - (Real.exp x - Real.exp (-x)) / 2 / x =
          ((1 - 1 / x) * Real.exp x + (1 + 1 / x) * Real.exp (-x)) / 2 := by
        field_simp [(by linarith : x ≠ 0)]; ring
      rw [heq]; linarith
    calc Real.exp x / (16 * (n : ℝ))
        = (1 / (4 * (n : ℝ))) * ((1 / 4 : ℝ) * Real.exp x) := by ring
      _ ≤ Real.sqrt (2 / (Real.pi * x)) * (Real.cosh x - Real.sinh x / x) :=
          mul_le_mul hsq_lb hcosh_lb (by positivity) (by positivity)
  have hrpow_lb :
      1 / (8 * (n : ℝ)) ≤ (24 * (1 / 8 : ℝ) / (24 * (n : ℝ) - 3)) ^ ((3 : ℝ) / 4) := by
    have heq : 24 * (1 / 8 : ℝ) / (24 * (n : ℝ) - 3) = (8 * (n : ℝ) - 1)⁻¹ := by
      have h8n : 8 * (n : ℝ) - 1 ≠ 0 := by linarith
      have h24n : 24 * (n : ℝ) - 3 ≠ 0 := by linarith
      field_simp [h8n, h24n]; ring
    rw [heq]
    have h8n1 : (1 : ℝ) ≤ 8 * (n : ℝ) - 1 := by linarith
    calc 1 / (8 * (n : ℝ)) ≤ 1 / (8 * (n : ℝ) - 1) :=
          one_div_le_one_div_of_le (by linarith) (by linarith)
      _ = ((8 * (n : ℝ) - 1)⁻¹) ^ (1 : ℝ) := by rw [one_div, Real.rpow_one]
      _ ≤ ((8 * (n : ℝ) - 1)⁻¹) ^ ((3 : ℝ) / 4) := by
          refine Real.rpow_le_rpow_of_exponent_ge (by positivity) ?_ (by norm_num)
          exact inv_le_one_of_one_le₀ h8n1
  rw [norm_mul, norm_div, norm_one, Complex.norm_ofNat, mainBesselTerm_def,
    Complex.norm_real, Real.norm_eq_abs]
  simp only [Nat.cast_ofNat]
  rw [harg_eq]
  have hI_nn : 0 ≤ Real.besselI (3 / 2) x :=
    le_trans (by positivity) hI_lb
  have hden : 0 < 24 * (n : ℝ) - 3 := by linarith
  rw [abs_of_nonneg (by positivity)]
  have h2pi3 : (2 : ℝ) ≤ 2 * Real.pi / 3 := by linarith [Real.pi_gt_three]
  calc Real.exp (muThree n / 3) / (576 * (n : ℝ) ^ 2)
      = (1 / 9) * (2 * (1 / (8 * (n : ℝ))) * (Real.exp x / (16 * (n : ℝ)))) := by
        dsimp [x]; ring
    _ ≤ (1 / 9) * ((2 * Real.pi / 3) *
          (24 * (1 / 8 : ℝ) / (24 * (n : ℝ) - 3)) ^ ((3 : ℝ) / 4) *
          Real.besselI (3 / 2) x) := by
        gcongr
    _ = 1 / 9 * (2 * Real.pi / 3 *
          (24 * (1 / 8 : ℝ) / (24 * (n : ℝ) - 3)) ^ ((3 : ℝ) / 4) *
          Real.besselI (3 / 2) x) := by ring

/-- **Source discrepancy counterexample**: the literal unreduced Eq. (1.4) of Theorem 1.1
(`main.tex:226–238`, `kCrankModCount_asymp_prime` without the `Nat.Prime c` hypothesis) fails
for composite odd modulus `c = 9` at `k = 3`, `a = 1`, `ε = 1 / 4` (satisfying all standing
hypotheses `1 ≤ 3 ≤ 12`, `0 < 1 < 9`, `Nat.Coprime 1 9`, `Odd 9`, `0 < 1 / 4`). -/
theorem not_kCrankModCount_asymp_literal :
    ¬ ((fun n : ℕ ↦ (kCrankModCount 3 1 9 n : ℂ) - literalAsympM 3 1 9 n) =O[atTop]
        fun n : ℕ ↦ (n : ℝ) ^ (1 / 4 : ℝ)) := by
  intro hlit
  have hred := kCrankModCount_asymp_reduced (by decide : 1 ≤ 3) (by decide : 3 ≤ 12)
    (by decide : Odd 9) 1 (by norm_num : (0 : ℝ) < 1 / 4)
  have hdiff_O : (fun n : ℕ ↦
      literalAsympM 3 1 9 n -
        ((∑' p : ℕ, coloredPartitionRademacherTerm 3 n p) +
          ∑ β ∈ Finset.Ico (1 : ℕ) 9,
            Complex.exp (-2 * Real.pi * Complex.I * (1 : ℂ) * (β : ℂ) / (9 : ℂ)) *
              (rootSigmaOneMain 3 (β / Nat.gcd β 9) (9 / Nat.gcd β 9) n +
                rootSigmaTwoMain 3 (β / Nat.gcd β 9) (9 / Nat.gcd β 9) n)) /
          (9 : ℂ)) =O[atTop]
      fun n : ℕ ↦ (n : ℝ) ^ (1 / 4 : ℝ) := by
    have hsub := hred.sub hlit
    refine hsub.congr' (Eventually.of_forall fun n ↦ ?_) EventuallyEq.rfl
    simp only [Int.cast_one, Nat.cast_ofNat]
    ring
  obtain ⟨C₀, hbound⟩ := hdiff_O.bound
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hbound
  set C : ℝ := max C₀ 0
  have hC_nn : 0 ≤ C := le_max_right _ _
  have hzeta : Complex.exp (-2 * Real.pi * Complex.I * (1 : ℂ) * (3 : ℂ) / (9 : ℂ)) +
      Complex.exp (-2 * Real.pi * Complex.I * (1 : ℂ) * (6 : ℂ) / (9 : ℂ)) = -1 := by
    have hcos : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
      rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
        Real.cos_pi_div_three]; norm_num
    have h1 : Complex.exp (-2 * Real.pi * Complex.I * (1 : ℂ) * (3 : ℂ) / (9 : ℂ)) =
        ((Real.cos (2 * Real.pi / 3) : ℝ) : ℂ) -
          ((Real.sin (2 * Real.pi / 3) : ℝ) : ℂ) * Complex.I := by
      rw [show (-2 * Real.pi * Complex.I * (1 : ℂ) * (3 : ℂ) / (9 : ℂ)) =
        ((-(2 * Real.pi / 3) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Real.cos_neg, Real.sin_neg]
      push_cast; ring
    have h2 : Complex.exp (-2 * Real.pi * Complex.I * (1 : ℂ) * (6 : ℂ) / (9 : ℂ)) =
        ((Real.cos (2 * Real.pi / 3) : ℝ) : ℂ) +
          ((Real.sin (2 * Real.pi / 3) : ℝ) : ℂ) * Complex.I := by
      rw [show (-2 * Real.pi * Complex.I * (1 : ℂ) * (6 : ℂ) / (9 : ℂ)) =
        ((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I +
          ((-1 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring,
        Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one,
        Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    rw [h1, h2, hcos]; push_cast; norm_num
  have hkey : ∀ m : ℕ, max 3 N₀ ≤ m →
      Real.exp (muThree (3 * m) / 6) ≤
        576 * (C + 410) * ((3 * m : ℕ) : ℝ) ^ 3 := fun m hm ↦ by
    set n : ℕ := 3 * m
    have hn9 : 9 ≤ n := by omega
    have hnN : N₀ ≤ n := by omega
    have hn1 : 1 ≤ n := by omega
    have hnR : (9 : ℝ) ≤ (n : ℝ) := mod_cast hn9
    have h3_mem : 3 ∈ Finset.Icc 1 (Nat.sqrt n) :=
      Finset.mem_Icc.mpr ⟨by decide, Nat.le_sqrt.mpr (by omega)⟩
    have h1_mem : 1 ∈ Finset.Icc 1 (Nat.sqrt n) :=
      Finset.mem_Icc.mpr ⟨by decide, Nat.le_sqrt.mpr (by omega)⟩
    have h1_mem9 : 1 ∈ (Finset.Icc 1 (Nat.sqrt n)).filter (fun p ↦ ¬ 9 ∣ p) :=
      Finset.mem_filter.mpr ⟨h1_mem, by decide⟩
    have h3_mem9 : 3 ∈ ((Finset.Icc 1 (Nat.sqrt n)).filter (fun p ↦ ¬ 9 ∣ p)).erase 1 :=
      Finset.mem_erase.mpr ⟨by decide, Finset.mem_filter.mpr ⟨h3_mem, by decide⟩⟩
    have h1_mem3 : 1 ∈ (Finset.Icc 1 (Nat.sqrt n)).filter (fun p ↦ ¬ 3 ∣ p) :=
      Finset.mem_filter.mpr ⟨h1_mem, by decide⟩
    have h3_mem3 : 3 ∈ (Finset.Icc 1 (Nat.sqrt n)).filter (fun p ↦ 3 ∣ p) :=
      Finset.mem_filter.mpr ⟨h3_mem, by decide⟩
    have h_erase3_eq : ((Finset.Icc 1 (Nat.sqrt n)).filter (fun p ↦ ¬ 3 ∣ p)).erase 1 =
        (((Finset.Icc 1 (Nat.sqrt n)).filter (fun p ↦ ¬ 3 ∣ p)).erase 1).erase 3 := by
      refine (Finset.erase_eq_self.mpr fun h ↦ ?_).symm
      exact (Finset.mem_filter.mp (Finset.mem_erase.mp h).2).2 (by decide)
    have h_erase9_eq : (Finset.Icc 1 (Nat.sqrt n)).filter (fun p ↦ 9 ∣ p) =
        ((Finset.Icc 1 (Nat.sqrt n)).filter (fun p ↦ 9 ∣ p)).erase 3 := by
      refine (Finset.erase_eq_self.mpr fun h ↦ ?_).symm
      exact absurd (Finset.mem_filter.mp h).2 (by decide)
    have hfilt28 : ∀ β : ℕ, β = 3 ∨ β = 6 →
        (Finset.range (3 * 9 + 1)).filter (fun r ↦ 0 < deltaPlus (β : ℤ) 9 3 r 3) =
          Finset.range 28 := by
      intro β hβ
      refine Finset.filter_eq_self.mpr fun r _ ↦ ?_
      have hL : paramL (β : ℤ) 3 9 = 0 := by
        rw [paramL_def, reducedP1_def, reducedC1_def, show Nat.gcd 3 9 = 3 by decide]
        rcases hβ with rfl | rfl <;> norm_num
      rw [deltaPlus_def, hL]; norm_num
    have hfilt28m : ∀ β : ℕ, β = 3 ∨ β = 6 →
        (Finset.range (3 * 9 + 1)).filter (fun r ↦ 0 < deltaMinus (β : ℤ) 9 3 r 3) = ∅ := by
      intro β hβ
      refine Finset.filter_eq_empty_iff.mpr fun r _ ↦ ?_
      have hL : paramL (β : ℤ) 3 9 = 0 := by
        rw [paramL_def, reducedP1_def, reducedC1_def, show Nat.gcd 3 9 = 3 by decide]
        rcases hβ with rfl | rfl <;> norm_num
      rw [deltaMinus_def, hL, show reducedC1 3 9 = 3 by rw [reducedC1_def]; decide]
      norm_num; linarith
    let rem : ℕ → ℕ → ℂ := fun β β₁ ↦
      (Complex.I * ∑ p ∈ ((Finset.Icc 1 (Nat.sqrt n)).filter (fun p ↦ 9 ∣ p)).erase 3,
          sumB (β : ℤ) 9 p 3 (-n) 0 * mainBesselTerm 3 p n ((3 : ℝ) / 24) -
        Complex.I * ∑ p ∈ ((Finset.Icc 1 (Nat.sqrt n)).filter (fun p ↦ 3 ∣ p)).erase 3,
          sumB (β₁ : ℤ) 3 p 3 (-n) 0 * mainBesselTerm 3 p n ((3 : ℝ) / 24)) +
      ((2 * (Real.sin (Real.pi * (β : ℝ) / 9) : ℂ) *
          ∑ p ∈ (((Finset.Icc 1 (Nat.sqrt n)).filter (fun p ↦ ¬ 9 ∣ p)).erase 1).erase 3,
            ((∑ r ∈ (Finset.range (3 * 9 + 1)).filter
                (fun r ↦ 0 < deltaPlus (β : ℤ) 9 p r 3),
                sumD (β : ℤ) 9 p 3 (-n) (mPlus (β : ℤ) 9 p r) *
                  mainBesselTerm 3 p n (deltaPlus (β : ℤ) 9 p r 3)) +
             (∑ r ∈ (Finset.range (3 * 9 + 1)).filter
                (fun r ↦ 0 < deltaMinus (β : ℤ) 9 p r 3),
                sumD (β : ℤ) 9 p 3 (-n) (mMinus (β : ℤ) 9 p r) *
                  mainBesselTerm 3 p n (deltaMinus (β : ℤ) 9 p r 3)))) -
       (2 * (Real.sin (Real.pi * (β₁ : ℝ) / 3) : ℂ) *
          ∑ p ∈ (((Finset.Icc 1 (Nat.sqrt n)).filter (fun p ↦ ¬ 3 ∣ p)).erase 1).erase 3,
            ((∑ r ∈ (Finset.range (3 * 3 + 1)).filter
                (fun r ↦ 0 < deltaPlus (β₁ : ℤ) 3 p r 3),
                sumD (β₁ : ℤ) 3 p 3 (-n) (mPlus (β₁ : ℤ) 3 p r) *
                  mainBesselTerm 3 p n (deltaPlus (β₁ : ℤ) 3 p r 3)) +
             (∑ r ∈ (Finset.range (3 * 3 + 1)).filter
                (fun r ↦ 0 < deltaMinus (β₁ : ℤ) 3 p r 3),
                sumD (β₁ : ℤ) 3 p 3 (-n) (mMinus (β₁ : ℤ) 3 p r) *
                  mainBesselTerm 3 p n (deltaMinus (β₁ : ℤ) 3 p r 3)))))
    have hp3_main : ∀ (β β₁ : ℕ), (β = 3 ∧ β₁ = 1) ∨ (β = 6 ∧ β₁ = 2) →
        (rootSigmaOneMain 3 β 9 n + rootSigmaTwoMain 3 β 9 n) -
          (rootSigmaOneMain 3 β₁ 3 n + rootSigmaTwoMain 3 β₁ 3 n) =
        mainBesselTerm 3 3 n (1 / 8) + rem β β₁ := by
      intro β β₁ hβ
      have hβ_or : β = 3 ∨ β = 6 := by rcases hβ with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp
      have hβ₁_or : β₁ = 1 ∨ β₁ = 2 := by
        rcases hβ with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp
      have hp3_s2_9 :
          2 * (Real.sin (Real.pi * (β : ℝ) / 9) : ℂ) *
            ((∑ r ∈ (Finset.range (3 * 9 + 1)).filter
                (fun r ↦ 0 < deltaPlus (β : ℤ) 9 3 r 3),
                sumD (β : ℤ) 9 3 3 (-n) (mPlus (β : ℤ) 9 3 r) *
                  mainBesselTerm 3 3 n (deltaPlus (β : ℤ) 9 3 r 3)) +
             (∑ r ∈ (Finset.range (3 * 9 + 1)).filter
                (fun r ↦ 0 < deltaMinus (β : ℤ) 9 3 r 3),
                sumD (β : ℤ) 9 3 3 (-n) (mMinus (β : ℤ) 9 3 r) *
                  mainBesselTerm 3 3 n (deltaMinus (β : ℤ) 9 3 r 3))) =
          3 * mainBesselTerm 3 3 n (1 / 8) := by
        rw [hfilt28 β hβ_or, hfilt28m β hβ_or, Finset.sum_empty, add_zero]
        have hdp8 : ∀ r : ℕ, deltaPlus (β : ℤ) 9 3 r 3 = 1 / 8 := fun r ↦ by
          have hL : paramL (β : ℤ) 3 9 = 0 := by
            rw [paramL_def, reducedP1_def, reducedC1_def, show Nat.gcd 3 9 = 3 by decide]
            rcases hβ_or with rfl | rfl <;> norm_num
          rw [deltaPlus_def, hL]; norm_num
        simp_rw [hdp8, ← Finset.sum_mul]
        have hn_eq : (-n : ℤ) = -3 * (m : ℤ) := by dsimp [n]; ring
        rw [hn_eq, sum_sumD_three_nine_three β hβ_or m]
        have hsin : Real.sin (Real.pi * (β : ℝ) / 9) = Real.sqrt 3 / 2 := by
          rcases hβ_or with rfl | rfl
          · rw [show Real.pi * ((3 : ℕ) : ℝ) / 9 = Real.pi / 3 by push_cast; ring,
              Real.sin_pi_div_three]
          · rw [show Real.pi * ((6 : ℕ) : ℝ) / 9 = Real.pi - Real.pi / 3 by push_cast; ring,
              Real.sin_pi_sub, Real.sin_pi_div_three]
        rw [hsin]
        have hsq3 : (Real.sqrt 3 : ℂ) * (Real.sqrt 3 : ℂ) = 3 := by
          rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
        calc 2 * ((Real.sqrt 3 / 2 : ℝ) : ℂ) *
              ((Real.sqrt 3 : ℂ) * mainBesselTerm 3 3 n (1 / 8))
            = ((Real.sqrt 3 : ℂ) * (Real.sqrt 3 : ℂ)) * mainBesselTerm 3 3 n (1 / 8) := by
              push_cast; ring
          _ = 3 * mainBesselTerm 3 3 n (1 / 8) := by rw [hsq3]
      have hp3_s1_3 :
          Complex.I * (sumB (β₁ : ℤ) 3 3 3 (-n) 0 * mainBesselTerm 3 3 n ((3 : ℝ) / 24)) =
            2 * mainBesselTerm 3 3 n (1 / 8) := by
        have hn_eq : (-n : ℤ) = -3 * (m : ℤ) := by dsimp [n]; ring
        rw [hn_eq, sumB_three_three_neg_mul β₁ hβ₁_or m,
          show ((3 : ℝ) / 24 : ℝ) = 1 / 8 by norm_num]
        calc Complex.I * (-2 * Complex.I * mainBesselTerm 3 3 n (1 / 8))
            = -2 * (Complex.I * Complex.I) * mainBesselTerm 3 3 n (1 / 8) := by ring
          _ = 2 * mainBesselTerm 3 3 n (1 / 8) := by rw [Complex.I_mul_I]; ring
      have hp1_eq := p1_rootSigmaTwoMain_eq β β₁ 3 (by
        rcases hβ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp) n
      rw [rootSigmaOneMain_def, rootSigmaOneMain_def, rootSigmaTwoMain_def, rootSigmaTwoMain_def]
      simp only [Nat.cast_ofNat]
      rw [h_erase9_eq, ← Finset.add_sum_erase _ _ h3_mem3, mul_add, hp3_s1_3]
      rw [← Finset.add_sum_erase _ _ h1_mem9, ← Finset.add_sum_erase _ _ h3_mem9]
      rw [← Finset.add_sum_erase _ _ h1_mem3, h_erase3_eq]
      have hdist3 : ∀ x a b c : ℂ, x * (a + (b + c)) = x * a + x * b + x * c :=
        fun _ _ _ _ ↦ by ring
      have hdist2 : ∀ x a c : ℂ, x * (a + c) = x * a + x * c := fun _ _ _ ↦ by ring
      rw [hdist3 (2 * (Real.sin (Real.pi * (β : ℝ) / 9) : ℂ)),
        hdist2 (2 * (Real.sin (Real.pi * (β₁ : ℝ) / 3) : ℂ))]
      have hp1c : 2 * (Real.sin (Real.pi * (β : ℝ) / 9) : ℂ) *
          ((∑ r ∈ (Finset.range (3 * 9 + 1)).filter
              (fun r ↦ 0 < deltaPlus (β : ℤ) 9 1 r 3),
              sumD (β : ℤ) 9 1 3 (-n) (mPlus (β : ℤ) 9 1 r) *
                mainBesselTerm 3 1 n (deltaPlus (β : ℤ) 9 1 r 3)) +
           (∑ r ∈ (Finset.range (3 * 9 + 1)).filter
              (fun r ↦ 0 < deltaMinus (β : ℤ) 9 1 r 3),
              sumD (β : ℤ) 9 1 3 (-n) (mMinus (β : ℤ) 9 1 r) *
                mainBesselTerm 3 1 n (deltaMinus (β : ℤ) 9 1 r 3))) =
          2 * (Real.sin (Real.pi * (β₁ : ℝ) / 3) : ℂ) *
            ((∑ r ∈ (Finset.range (3 * 3 + 1)).filter
                (fun r ↦ 0 < deltaPlus (β₁ : ℤ) 3 1 r 3),
                sumD (β₁ : ℤ) 3 1 3 (-n) (mPlus (β₁ : ℤ) 3 1 r) *
                  mainBesselTerm 3 1 n (deltaPlus (β₁ : ℤ) 3 1 r 3)) +
             (∑ r ∈ (Finset.range (3 * 3 + 1)).filter
                (fun r ↦ 0 < deltaMinus (β₁ : ℤ) 3 1 r 3),
                sumD (β₁ : ℤ) 3 1 3 (-n) (mMinus (β₁ : ℤ) 3 1 r) *
                  mainBesselTerm 3 1 n (deltaMinus (β₁ : ℤ) 3 1 r 3))) := by
        have := congrArg (fun x : ℂ ↦ 2 * x) hp1_eq
        simpa [mul_assoc, Nat.cast_ofNat] using this
      rw [hp1c, hp3_s2_9]
      dsimp [rem]
      ring
    have hsplit := literal_sub_reduced_nine hn1
    rw [hp3_main 3 1 (Or.inl ⟨rfl, rfl⟩), hp3_main 6 2 (Or.inr ⟨rfl, rfl⟩)] at hsplit
    have hO_bd : ‖literalAsympM 3 1 9 n -
        ((∑' p : ℕ, coloredPartitionRademacherTerm 3 n p) +
          ∑ β ∈ Finset.Ico (1 : ℕ) 9,
            Complex.exp (-2 * Real.pi * Complex.I * (1 : ℂ) * (β : ℂ) / (9 : ℂ)) *
              (rootSigmaOneMain 3 (β / Nat.gcd β 9) (9 / Nat.gcd β 9) n +
                rootSigmaTwoMain 3 (β / Nat.gcd β 9) (9 / Nat.gcd β 9) n)) /
          (9 : ℂ)‖ ≤ C * (n : ℝ) := by
      have h1 := hN₀ n hnN
      rw [Real.norm_of_nonneg (by positivity)] at h1
      have hnr : (n : ℝ) ^ (1 / 4 : ℝ) ≤ (n : ℝ) := by
        calc (n : ℝ) ^ (1 / 4 : ℝ) ≤ (n : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
          _ = (n : ℝ) := Real.rpow_one _
      calc ‖_‖ ≤ C₀ * (n : ℝ) ^ (1 / 4 : ℝ) := h1
        _ ≤ C * (n : ℝ) ^ (1 / 4 : ℝ) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
        _ ≤ C * (n : ℝ) := mul_le_mul_of_nonneg_left hnr hC_nn
    have he1_norm :
        ‖Complex.exp (-2 * Real.pi * Complex.I * (1 : ℂ) * (3 : ℂ) / (9 : ℂ))‖ = 1 := by
      rw [show (-2 * Real.pi * Complex.I * (1 : ℂ) * (3 : ℂ) / (9 : ℂ)) =
        ((-2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
    have he2_norm :
        ‖Complex.exp (-2 * Real.pi * Complex.I * (1 : ℂ) * (6 : ℂ) / (9 : ℂ))‖ = 1 := by
      rw [show (-2 * Real.pi * Complex.I * (1 : ℂ) * (6 : ℂ) / (9 : ℂ)) =
        ((-4 * Real.pi / 3 : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
    have htail_bd : ∀ (β β₁ : ℕ), (β = 3 ∧ β₁ = 1) ∨ (β = 6 ∧ β₁ = 2) →
        ‖rem β β₁‖ ≤ 456 * Real.pi * (n : ℝ) * Real.exp (muThree n / 6) := by
      intro β β₁ hβ
      have hβ_or : β = 3 ∨ β = 6 := by rcases hβ with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp
      have hβ₁_or : β₁ = 1 ∨ β₁ = 2 := by
        rcases hβ with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp
      have h1 := norm_rootSigmaOne_tail_le β 9 (Or.inr ⟨rfl, hβ_or⟩) hn9
      have h2 := norm_rootSigmaOne_tail_le β₁ 3 (Or.inl ⟨rfl, hβ₁_or⟩) hn9
      have h3 := norm_rootSigmaTwo_tail_le β 9 (Or.inr ⟨rfl, hβ_or⟩) hn9
      have h4 := norm_rootSigmaTwo_tail_le β₁ 3 (Or.inl ⟨rfl, hβ₁_or⟩) hn9
      simp only [Nat.cast_ofNat] at h1 h2 h3 h4
      dsimp [rem]
      exact (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add h1 h2))
        ((norm_sub_le _ _).trans (add_le_add h3 h4))) |>.trans_eq (by ring)
    set D : ℂ := literalAsympM 3 1 9 n -
      ((∑' p : ℕ, coloredPartitionRademacherTerm 3 n p) +
        ∑ β ∈ Finset.Ico (1 : ℕ) 9,
          Complex.exp (-2 * Real.pi * Complex.I * (1 : ℂ) * (β : ℂ) / (9 : ℂ)) *
            (rootSigmaOneMain 3 (β / Nat.gcd β 9) (9 / Nat.gcd β 9) n +
              rootSigmaTwoMain 3 (β / Nat.gcd β 9) (9 / Nat.gcd β 9) n)) / (9 : ℂ)
    set e3 : ℂ := Complex.exp (-2 * Real.pi * Complex.I * (1 : ℂ) * (3 : ℂ) / (9 : ℂ))
    set e6 : ℂ := Complex.exp (-2 * Real.pi * Complex.I * (1 : ℂ) * (6 : ℂ) / (9 : ℂ))
    have h_diff_eq :
        -((1 / 9 : ℂ) * mainBesselTerm 3 3 n (1 / 8)) =
          D - (1 / 9 : ℂ) * (e3 * rem 3 1 + e6 * rem 6 2) := by
      have h1 : D = (1 / 9 : ℂ) * ((e3 + e6) * mainBesselTerm 3 3 n (1 / 8)) +
          (1 / 9 : ℂ) * (e3 * rem 3 1 + e6 * rem 6 2) := by
        rw [hsplit]; ring
      have hzeta' : e3 + e6 = -1 := hzeta
      rw [hzeta'] at h1
      linear_combination -h1
    have hrem_bd : ‖(1 / 9 : ℂ) * (e3 * rem 3 1 + e6 * rem 6 2)‖ ≤
        410 * (n : ℝ) * Real.exp (muThree n / 6) := by
      have ht3 := htail_bd 3 1 (Or.inl ⟨rfl, rfl⟩)
      have ht6 := htail_bd 6 2 (Or.inr ⟨rfl, rfl⟩)
      have h9 : ‖(1 / 9 : ℂ)‖ = 1 / 9 := by norm_num
      have hpi : Real.pi < 4 := Real.pi_lt_four
      calc ‖(1 / 9 : ℂ) * (e3 * rem 3 1 + e6 * rem 6 2)‖
          = (1 / 9 : ℝ) * ‖e3 * rem 3 1 + e6 * rem 6 2‖ := by rw [norm_mul, h9]
        _ ≤ (1 / 9 : ℝ) * (‖e3‖ * ‖rem 3 1‖ + ‖e6‖ * ‖rem 6 2‖) := by
            gcongr
            exact (norm_add_le _ _).trans (by rw [norm_mul, norm_mul])
        _ = (1 / 9 : ℝ) * (‖rem 3 1‖ + ‖rem 6 2‖) := by
            rw [he1_norm, he2_norm, one_mul, one_mul]
        _ ≤ (1 / 9 : ℝ) * (456 * Real.pi * (n : ℝ) * Real.exp (muThree n / 6) +
              456 * Real.pi * (n : ℝ) * Real.exp (muThree n / 6)) := by gcongr
        _ = (912 / 9 : ℝ) * Real.pi * (n : ℝ) * Real.exp (muThree n / 6) := by ring
        _ ≤ 410 * (n : ℝ) * Real.exp (muThree n / 6) := by
            have hne_exp : 0 ≤ (n : ℝ) * Real.exp (muThree n / 6) := by positivity
            nlinarith [mul_le_mul_of_nonneg_right hpi.le hne_exp]
    have hnorm_ub : ‖(1 / 9 : ℂ) * mainBesselTerm 3 3 n (1 / 8)‖ ≤
        (C + 410) * (n : ℝ) * Real.exp (muThree n / 6) := by
      have hexp_ge1 : 1 ≤ Real.exp (muThree n / 6) := by
        rw [Real.one_le_exp_iff, muThree_def]
        have : 0 ≤ Real.sqrt (2 * (n : ℝ) - 1 / 4) := Real.sqrt_nonneg _
        positivity
      have hD_le : ‖D‖ ≤ C * (n : ℝ) * Real.exp (muThree n / 6) := by
        calc ‖D‖ ≤ C * (n : ℝ) := by dsimp [D]; exact hO_bd
          _ = C * (n : ℝ) * 1 := by ring
          _ ≤ C * (n : ℝ) * Real.exp (muThree n / 6) := by
              gcongr
      calc ‖(1 / 9 : ℂ) * mainBesselTerm 3 3 n (1 / 8)‖
          = ‖-((1 / 9 : ℂ) * mainBesselTerm 3 3 n (1 / 8))‖ := (norm_neg _).symm
        _ = ‖D - (1 / 9 : ℂ) * (e3 * rem 3 1 + e6 * rem 6 2)‖ := by rw [h_diff_eq]
        _ ≤ ‖D‖ + ‖(1 / 9 : ℂ) * (e3 * rem 3 1 + e6 * rem 6 2)‖ := norm_sub_le _ _
        _ ≤ C * (n : ℝ) * Real.exp (muThree n / 6) +
              410 * (n : ℝ) * Real.exp (muThree n / 6) := add_le_add hD_le hrem_bd
        _ = (C + 410) * (n : ℝ) * Real.exp (muThree n / 6) := by ring
    have hcomb : Real.exp (muThree n / 3) / (576 * (n : ℝ) ^ 2) ≤
        (C + 410) * (n : ℝ) * Real.exp (muThree n / 6) :=
      (norm_mainBesselTerm_three_three_lb hn9).trans hnorm_ub
    have hexp_split : Real.exp (muThree n / 3) =
        Real.exp (muThree n / 6) * Real.exp (muThree n / 6) := by
      rw [← Real.exp_add]; congr 1; ring
    have hexp_pos : 0 < Real.exp (muThree n / 6) := Real.exp_pos _
    have hden_pos : 0 < 576 * (n : ℝ) ^ 2 := by positivity
    rw [hexp_split, div_le_iff₀ hden_pos] at hcomb
    have hcomb' : Real.exp (muThree n / 6) * Real.exp (muThree n / 6) ≤
        (576 * (C + 410) * (n : ℝ) ^ 3) * Real.exp (muThree n / 6) := by
      linarith [show (C + 410) * (n : ℝ) * Real.exp (muThree n / 6) * (576 * (n : ℝ) ^ 2) =
        (576 * (C + 410) * (n : ℝ) ^ 3) * Real.exp (muThree n / 6) by ring]
    exact le_of_mul_le_mul_right hcomb' hexp_pos
  have hM : ∃ m : ℕ, max 3 N₀ ≤ m ∧
      576 * (C + 410) * ((3 * m : ℕ) : ℝ) ^ 3 <
        Real.exp (muThree (3 * m) / 6) := by
    set K : ℝ := 576 * (C + 410)
    have hK_nn : 0 ≤ K := by positivity
    obtain ⟨M, hM⟩ := exists_nat_gt ((128 * 5040 * K) ^ 2 + 1)
    refine ⟨max (max 3 N₀) M, le_max_left _ _, ?_⟩
    set m : ℕ := max (max 3 N₀) M
    set n : ℕ := 3 * m
    have hn1 : 1 ≤ n := by omega
    have hm_ge : (M : ℝ) ≤ (m : ℝ) := mod_cast le_max_right _ _
    have hn_ge : (128 * 5040 * K) ^ 2 < (n : ℝ) := by
      have : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : m ≤ 3 * m)
      linarith
    have hsqn_gt : 128 * 5040 * K < Real.sqrt (n : ℝ) :=
      Real.lt_sqrt_of_sq_lt hn_ge
    set x : ℝ := muThree n / 6
    have hx_ge : Real.sqrt (n : ℝ) / 2 ≤ x := by
      dsimp [x]; rw [muThree_def]
      have hsq : Real.sqrt (n : ℝ) ≤ Real.sqrt (2 * (n : ℝ) - 1 / 4) := by
        refine Real.sqrt_le_sqrt ?_
        have : (1 : ℝ) ≤ (n : ℝ) := mod_cast hn1
        linarith
      nlinarith [Real.pi_gt_three]
    have hx_nn : 0 ≤ x := le_trans (by positivity) hx_ge
    have hexp_lb : x ^ 7 / (Nat.factorial 7 : ℝ) ≤ Real.exp x :=
      Real.pow_div_factorial_le_exp x hx_nn 7
    have hpow_lb : (n : ℝ) ^ 3 * Real.sqrt (n : ℝ) / 128 ≤ x ^ 7 := by
      have h1 : (Real.sqrt (n : ℝ) / 2) ^ 7 ≤ x ^ 7 :=
        pow_le_pow_left₀ (by positivity) hx_ge 7
      have heq : (Real.sqrt (n : ℝ) / 2) ^ 7 =
          (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) ^ 3 * Real.sqrt (n : ℝ) / 128 := by ring
      rw [heq, Real.mul_self_sqrt (by positivity)] at h1
      exact h1
    have hfac : (Nat.factorial 7 : ℝ) = 5040 := by norm_num [Nat.factorial]
    rw [hfac] at hexp_lb
    have hmul : K * (n : ℝ) ^ 3 < (n : ℝ) ^ 3 * Real.sqrt (n : ℝ) / (128 * 5040) := by
      have hn3_pos : 0 < (n : ℝ) ^ 3 := by positivity
      nlinarith [mul_lt_mul_of_pos_left hsqn_gt hn3_pos]
    have hdiv : (n : ℝ) ^ 3 * Real.sqrt (n : ℝ) / (128 * 5040) ≤ x ^ 7 / 5040 := by
      rw [← div_div]
      exact div_le_div_of_nonneg_right hpow_lb (by norm_num)
    exact hmul.trans_le (hdiv.trans hexp_lb)
  obtain ⟨m, hm1, hm2⟩ := hM
  linarith [hkey m hm1]

end Papers.arxiv_2304_06316
