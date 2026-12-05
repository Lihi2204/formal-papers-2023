module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yasushi Ieno, "Research for a set of
   particular primitive Pythagorean triples", arXiv:2310.06060 (v1),
   https://arxiv.org/abs/2310.06060v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_06060.RecurrencePrediction
public import Papers.arxiv_2310_06060.PellParametrization

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bidirectional Expansion, Single-Recurrence Duality, and Cimmino's Theorem

This module formalizes Section 3 and Cimmino's leg-difference-`1` classification from Section 0 of
Yasushi Ieno, *Research for a set of particular primitive Pythagorean triples*
(`arXiv:2310.06060v1`). Extending `k, n ∈ ℤ` reveals `biSeqA (-n) = biSeqB n`, so a single
bidirectional recurrence enumerates all primitive Pythagorean triples of leg difference `7`
bijectively over `{n : ℤ | n ≠ 0}`, whereas Cimmino's difference-`1` family satisfies
`biCimminoSeq (-n) = biCimminoSeq (n - 1)`. All results are proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2310_06060.realEmbed_mul_pellUnit_inv`, `errata_sec3_L544_counterexample`,
  `paramPA_sub_one`, `paramQA_sub_one`, `paramPB_sub_one`, `paramQB_sub_one`,
  `paramPCimmino_sub_one`, `paramQCimmino_sub_one`: backward `ℤ√2` parameter recurrences.
* `Papers.arxiv_2310_06060.biSeqA_sub_one`, `biSeqB_sub_one`, `biSeqA_neg`,
  `biSeqA_neg_natCast`, `biSeqB_neg`, `biSeqB_neg_natCast`, `isVirtualDiffTriple_biSeqA`,
  `isVirtualDiffTriple_biSeqB`, `legXA_neg_and_legYA_neg`: reversed recurrence and reflection.
* `Papers.arxiv_2310_06060.diffSevenHypotenuseSet_eq_biSeqA`,
  `diffSevenHypotenuseSet_eq_biSeqB`, `biSeqA_bijOn_diffSevenHypotenuseSet`,
  `biSeqB_bijOn_diffSevenHypotenuseSet`: single-recurrence enumeration and bijections.
* `Papers.arxiv_2310_06060.pos_isSignedPellSolution_two_iff_mem_cimminoOrbit`,
  `isDiffOnePrimitiveTriple_cimminoSeq`, `isDiffOnePrimitiveTriple_iff_mem_cimminoOrbit`,
  `diffOneHypotenuseSet_eq_cimminoSeq`, `cimminoSeq_strictMono`,
  `cimminoSeq_bijOn_diffOneHypotenuseSet`, `biCimminoSeq_neg`,
  `biCimminoSeq_set_eq_cimminoSeq`: Cimmino's difference-`1` theorem and bidirectional collapse.
* `Papers.arxiv_2310_06060.figure1_and_figure3_values`, `figure2_and_figure4_values`,
  `figure5_cimmino_values`: exact verification of all five figure tables for `n = -4 .. 4`.

## Source correspondence

* `pythagorean_seven.tex`, Section 0 (L49–53), Section 1 (L67–69), and Section 3 (L514–518,
  L588–594, Figure 5): Cimmino's difference-`1` classification and bidirectional table.
* `pythagorean_seven.tex`, Section 3, Eqs. (24)–(25) (L540–587, Figures 1–4): backward parameter
  step, reversed recurrence, reflection duality, and single-recurrence enumeration.

## Formalization Notes

* L544 (`errata_sec3_L544_counterexample`): the intermediate display writes
  `(2 q_k - p_k) - \sqrt{2}(p_k - q_k)` instead of `(2 q_k - p_k) + \sqrt{2}(p_k - q_k)` before
  recording the intended recurrence `p_{k-1} = 2 q_k - p_k`, `q_{k-1} = p_k - q_k` in Eq. (24).
-/

public section

namespace Papers.arxiv_2310_06060

/-! ### Backward Parameter Step and Source Erratum -/

private lemma mul_pellUnit_inv_re_im (z : ℤ√2) :
    (z * ((pellUnit⁻¹ : (ℤ√2)ˣ) : ℤ√2)).re = 2 * z.im - z.re ∧
      (z * ((pellUnit⁻¹ : (ℤ√2)ˣ) : ℤ√2)).im = z.re - z.im := by
  rw [pellUnit_inv_val]; exact ⟨by simp [Zsqrtd.re_mul]; ring, by simp [Zsqrtd.im_mul]; ring⟩

/-- Multiplying `z ∈ ℤ√2` by `pellUnit⁻¹ = -1 + √2` scales `realEmbed z` by `(1 + √2)⁻¹` and
expands to `(2 z.im - z.re) + √2 (z.re - z.im)`. -/
theorem realEmbed_mul_pellUnit_inv (z : ℤ√2) :
    realEmbed (z * ((pellUnit⁻¹ : (ℤ√2)ˣ) : ℤ√2)) = (1 + Real.sqrt 2)⁻¹ * realEmbed z ∧
      realEmbed (z * ((pellUnit⁻¹ : (ℤ√2)ˣ) : ℤ√2)) =
        ((2 * z.im - z.re : ℤ) : ℝ) + Real.sqrt 2 * ((z.re - z.im : ℤ) : ℝ) :=
  ⟨by rw [map_mul, ← zpow_neg_one, realEmbed_pellUnit_zpow, zpow_neg_one, mul_comm],
   by rw [realEmbed_apply, (mul_pellUnit_inv_re_im z).1, (mul_pellUnit_inv_re_im z).2]⟩

/-- Counterexample to the minus-sign typo before `√2 (p_k - q_k)` in the backward real-embedding
display line: at `k = 1` for `(paramPA, paramQA)`, subtracting `√2 (p_1 - q_1)` gives `3 + √2`
rather than `p_0 + √2 q_0 = 3 - √2`. -/
theorem errata_sec3_L544_counterexample :
    (paramPA 0 : ℝ) + Real.sqrt 2 * paramQA 0 ≠
      (2 * paramQA 1 - paramPA 1 : ℝ) - Real.sqrt 2 * (paramPA 1 - paramQA 1) := by
  obtain ⟨h0, h1, -⟩ := paramA_initial_values
  obtain ⟨hp0, hq0⟩ := Prod.mk.inj h0; obtain ⟨hp1, hq1⟩ := Prod.mk.inj h1
  rw [hp0, hq0, hp1, hq1]; push_cast; linarith [show (0 : ℝ) < Real.sqrt 2 by positivity]

/-- Backward recurrence `p_{k-1} = 2 q_k - p_k` for the first parameter family `paramPA`. -/
theorem paramPA_sub_one (k : ℤ) : paramPA (k - 1) = 2 * paramQA k - paramPA k := by
  simp [zsqrtdA_sub_one]; ring

/-- Backward recurrence `q_{k-1} = p_k - q_k` for the first parameter family `paramQA`. -/
theorem paramQA_sub_one (k : ℤ) : paramQA (k - 1) = paramPA k - paramQA k := by
  simp [zsqrtdA_sub_one]; ring

/-- Backward recurrence `p_{k-1} = 2 q_k - p_k` for the second parameter family `paramPB`. -/
theorem paramPB_sub_one (k : ℤ) : paramPB (k - 1) = 2 * paramQB k - paramPB k := by
  simp [zsqrtdB_sub_one]; ring

/-- Backward recurrence `q_{k-1} = p_k - q_k` for the second parameter family `paramQB`. -/
theorem paramQB_sub_one (k : ℤ) : paramQB (k - 1) = paramPB k - paramQB k := by
  simp [zsqrtdB_sub_one]; ring

/-- Backward recurrence `p_{k-1} = 2 q_k - p_k` for Cimmino's parameter family `paramPCimmino`. -/
theorem paramPCimmino_sub_one (k : ℤ) :
    paramPCimmino (k - 1) = 2 * paramQCimmino k - paramPCimmino k := by
  simp [zsqrtdCimmino_sub_one]; ring

/-- Backward recurrence `q_{k-1} = p_k - q_k` for Cimmino's parameter family `paramQCimmino`. -/
theorem paramQCimmino_sub_one (k : ℤ) :
    paramQCimmino (k - 1) = paramPCimmino k - paramQCimmino k := by
  simp [zsqrtdCimmino_sub_one]; ring

/-! ### Reversed Recurrence, Bidirectional Duality, and Single-Recurrence Enumeration -/

/-- Reversed second-order recurrence `biSeqA (n - 1) = 6 * biSeqA n - biSeqA (n + 1)` on `ℤ`. -/
theorem biSeqA_sub_one (n : ℤ) : biSeqA (n - 1) = 6 * biSeqA n - biSeqA (n + 1) :=
  isBidirectionalSixSubRecurrence_iff_rev.mp isBidirectionalSixSubRecurrence_biSeqA n

/-- Reversed second-order recurrence `biSeqB (n - 1) = 6 * biSeqB n - biSeqB (n + 1)` on `ℤ`. -/
theorem biSeqB_sub_one (n : ℤ) : biSeqB (n - 1) = 6 * biSeqB n - biSeqB (n + 1) :=
  isBidirectionalSixSubRecurrence_iff_rev.mp isBidirectionalSixSubRecurrence_biSeqB n

private lemma isBidirectionalSixSubRecurrence_comp_neg {u : ℤ → ℤ}
    (hu : IsBidirectionalSixSubRecurrence u) :
    IsBidirectionalSixSubRecurrence (fun n ↦ u (-n)) :=
  isBidirectionalSixSubRecurrence_iff.mpr fun n ↦ by
    simpa only [show -(n + 1) = -n - 1 by ring, show -(n - 1) = -n + 1 by ring] using
      isBidirectionalSixSubRecurrence_iff_rev.mp hu (-n)

private lemma isBidirectionalSixSubRecurrence_sub_const {u : ℤ → ℤ}
    (hu : IsBidirectionalSixSubRecurrence u) (c : ℤ) :
    IsBidirectionalSixSubRecurrence (fun n ↦ u (n - c)) :=
  isBidirectionalSixSubRecurrence_iff.mpr fun n ↦ by
    simpa only [show n + 1 - c = n - c + 1 by ring, show n - 1 - c = n - c - 1 by ring] using
      isBidirectionalSixSubRecurrence_iff.mp hu (n - c)

/-- Bidirectional reflection duality `biSeqA (-n) = biSeqB n` for all `n : ℤ`. -/
theorem biSeqA_neg (n : ℤ) : biSeqA (-n) = biSeqB n := by
  have hm1 := biSeqA_sub_one 0; simp at hm1
  exact congrFun ((isBidirectionalSixSubRecurrence_comp_neg
    isBidirectionalSixSubRecurrence_biSeqA).eq_of_zero_of_one
    isBidirectionalSixSubRecurrence_biSeqB (by simp) (by simp; linarith)) n

/-- Evaluating `biSeqA` at `-n` (`n : ℕ`) recovers the second forward sequence `seqB n`. -/
theorem biSeqA_neg_natCast (n : ℕ) : biSeqA (-n) = seqB n := by rw [biSeqA_neg, biSeqB_natCast]

/-- Bidirectional reflection duality `biSeqB (-n) = biSeqA n` for all `n : ℤ`. -/
theorem biSeqB_neg (n : ℤ) : biSeqB (-n) = biSeqA n := by rw [← biSeqA_neg (-n), neg_neg]

/-- Evaluating `biSeqB` at `-n` (`n : ℕ`) recovers the first forward sequence `seqA n`. -/
theorem biSeqB_neg_natCast (n : ℕ) : biSeqB (-n) = seqA n := by rw [biSeqB_neg, biSeqA_natCast]

private lemma gcd_eq_one_and_odd_of_abs_pell {d p q : ℤ}
    (hd : d = 1 ∨ d = 7) (hsol : |p ^ 2 - 2 * q ^ 2| = d) :
    Int.gcd p q = 1 ∧ Odd p := by
  have hp_sq_mod : p ^ 2 % 2 = 1 := by
    have hcases := (abs_eq (by rcases hd with rfl | rfl <;> omega)).mp hsol
    rcases hd with rfl | rfl <;> rcases hcases with h | h <;> omega
  have hodd : Odd p := Int.odd_iff.mpr (by
    rcases Int.emod_two_eq_zero_or_one p with hp0 | hp1
    · rw [sq, Int.mul_emod, hp0] at hp_sq_mod; omega
    · exact hp1)
  have hdsq : (Int.gcd p q : ℤ) ^ 2 ∣ |p ^ 2 - 2 * q ^ 2| := by
    rw [dvd_abs]; exact dvd_sub (pow_dvd_pow_of_dvd (Int.gcd_dvd_left p q) 2)
      ((pow_dvd_pow_of_dvd (Int.gcd_dvd_right p q) 2).mul_left 2)
  rw [hsol] at hdsq; refine ⟨?_, hodd⟩
  rcases hd with rfl | rfl
  · have hnat : Int.gcd p q ^ 2 ∣ 1 := Int.natCast_dvd_natCast.mp (by simpa using hdsq)
    have hle : Int.gcd p q ≤ 1 := by nlinarith [Nat.le_of_dvd (by decide) hnat]
    rcases (by omega : Int.gcd p q = 0 ∨ Int.gcd p q = 1) with h0 | h1
    · rw [h0] at hnat; norm_num at hnat
    · exact h1
  · have hnat : Int.gcd p q ^ 2 ∣ 7 := Int.natCast_dvd_natCast.mp (by simpa using hdsq)
    have hle : Int.gcd p q ≤ 2 := by nlinarith [Nat.le_of_dvd (by decide) hnat]
    rcases (by omega : Int.gcd p q = 0 ∨ Int.gcd p q = 1 ∨ Int.gcd p q = 2) with h0 | h1 | h2
    · rw [h0] at hnat; norm_num at hnat
    · exact h1
    · rw [h2] at hnat; norm_num at hnat

private lemma isVirtualDiffTriple_of_abs_pell {d p q : ℤ}
    (hd : d = 1 ∨ d = 7) (hsol : |p ^ 2 - 2 * q ^ 2| = d) :
    IsVirtualDiffTriple d (euclidMinLeg (p + q) q) (euclidMaxLeg (p + q) q)
      (euclidHyp (p + q) q) := by
  obtain ⟨hcop, hodd⟩ := gcd_eq_one_and_odd_of_abs_pell hd hsol
  have hcop_rs : Int.gcd (p + q) q = 1 := by simpa [Int.gcd_add_self_right] using hcop
  have hodd_mod : p % 2 = 1 := Int.odd_iff.mp hodd
  have hgcd3 := (gcd_eq_one_iff_gcd_euclid_triple_eq_one (by omega)).mp hcop_rs
  rw [isVirtualDiffTriple_iff]; refine ⟨pythagoreanTriple_euclidOrdered (p + q) q, ?_, ?_, ?_⟩
  · have hdiff := euclidMaxLeg_sub_euclidMinLeg (p + q) q
    rw [show (p + q) - q = p by ring, hsol] at hdiff; linarith
  · rw [euclidHyp_apply]
    rcases eq_or_lt_of_le (by positivity : 0 ≤ (p + q) ^ 2 + q ^ 2) with hz | hpos
    · exfalso; have hq2 : q ^ 2 ≤ 0 := by linarith [sq_nonneg (p + q)]
      have hq0 : q = 0 := by nlinarith
      subst hq0; have hp0 : p = 0 := by nlinarith
      omega
    · exact hpos
  · rw [euclidMinLeg_apply, euclidMaxLeg_apply, euclidHyp_apply]
    rcases le_total ((p + q) ^ 2 - q ^ 2) (2 * (p + q) * q) with hle | hle
    · rwa [min_eq_left hle, max_eq_right hle]
    · rwa [min_eq_right hle, max_eq_left hle, Int.gcd_comm (2 * (p + q) * q)]

/-- For every integer `k : ℤ`, `(legXA k, legYA k, biSeqA k)` forms a signed virtual primitive
Pythagorean triple of leg difference `7`. -/
theorem isVirtualDiffTriple_biSeqA (k : ℤ) :
    IsVirtualDiffTriple 7 (legXA k) (legYA k) (biSeqA k) := by
  have habs : |paramPA k ^ 2 - 2 * paramQA k ^ 2| = 7 := by
    rcases neg_one_pow_eq_or ℤ k.natAbs with h | h <;>
      rw [paramPA_sq_sub_two_paramQA_sq, h] <;> decide
  have hv := isVirtualDiffTriple_of_abs_pell (Or.inr rfl) habs
  rwa [← paramRA_apply, ← paramSA_apply, ← legXA_apply, ← legYA_apply, ← hypCA_apply,
    hypCA_eq_biSeqA] at hv

/-- For every integer `k : ℤ`, `(legXB k, legYB k, biSeqB k)` forms a signed virtual primitive
Pythagorean triple of leg difference `7`. -/
theorem isVirtualDiffTriple_biSeqB (k : ℤ) :
    IsVirtualDiffTriple 7 (legXB k) (legYB k) (biSeqB k) := by
  have habs : |paramPB k ^ 2 - 2 * paramQB k ^ 2| = 7 := by
    rcases neg_one_pow_eq_or ℤ k.natAbs with h | h <;>
      rw [paramPB_sq_sub_two_paramQB_sq, h] <;> decide
  have hv := isVirtualDiffTriple_of_abs_pell (Or.inr rfl) habs
  rwa [← paramRB_apply, ← paramSB_apply, ← legXB_apply, ← legYB_apply, ← hypCB_apply,
    hypCB_eq_biSeqB] at hv

private lemma pell_dual_params {r₁ s₁ r₂ s₂ : ℤ → ℤ}
    (hs₁ : ∀ m, s₁ m = r₁ (m - 1)) (hr₁ : ∀ m, r₁ m = 2 * s₁ m + s₁ (m - 1))
    (hs₂ : ∀ m, s₂ m = r₂ (m - 1)) (hr₂ : ∀ m, r₂ m = 2 * s₂ m + s₂ (m - 1))
    (h0_r : r₁ 0 = s₂ 0) (h0_s : s₁ 0 = -r₂ 0) (k : ℤ) :
    ∃ ε : ℤ, ε ^ 2 = 1 ∧ r₁ (-k) = ε * s₂ k ∧ s₁ (-k) = -ε * r₂ k := by
  induction k using Int.induction_on with
  | zero => exact ⟨1, by ring, by simpa using h0_r, by simpa using h0_s⟩
  | succ n ih =>
    obtain ⟨ε, hε, hrn, hsn⟩ := ih
    have hs2_n1 : s₂ ((n : ℤ) + 1) = r₂ (n : ℤ) := by
      simpa [add_sub_cancel_right] using hs₂ ((n : ℤ) + 1)
    refine ⟨-ε, by linear_combination hε, ?_, ?_⟩
    · rw [show -((n : ℤ) + 1) = -(n : ℤ) - 1 by ring, ← hs₁ (-(n : ℤ)), hsn, hs2_n1]
    · have h1 := hr₁ (-(n : ℤ))
      have h2 := hr₂ ((n : ℤ) + 1); rw [add_sub_cancel_right, hs2_n1] at h2
      rw [show -((n : ℤ) + 1) = -(n : ℤ) - 1 by ring,
        show s₁ (-(n : ℤ) - 1) = r₁ (-(n : ℤ)) - 2 * s₁ (-(n : ℤ)) by linarith, hrn, hsn, h2]
      ring
  | pred n ih =>
    obtain ⟨ε, hε, hrn, hsn⟩ := ih; rw [neg_neg] at hrn hsn
    have hs1_n1 : s₁ ((n : ℤ) + 1) = r₁ (n : ℤ) := by
      simpa [add_sub_cancel_right] using hs₁ ((n : ℤ) + 1)
    refine ⟨-ε, by linear_combination hε, ?_, ?_⟩
    · have h1 := hr₁ ((n : ℤ) + 1); rw [add_sub_cancel_right, hs1_n1] at h1
      have h2 := hr₂ (-(n : ℤ))
      rw [show -((-(n : ℤ)) - 1) = (n : ℤ) + 1 by ring, h1, hrn, hsn,
        show s₂ (-(n : ℤ) - 1) = r₂ (-(n : ℤ)) - 2 * s₂ (-(n : ℤ)) by linarith]; ring
    · rw [show -((-(n : ℤ)) - 1) = (n : ℤ) + 1 by ring, hs1_n1, hrn, hs₂ (-(n : ℤ))]; ring

private lemma min_max_neg_swap (a b : ℤ) :
    min (-a) (-b) = -max a b ∧ max (-a) (-b) = -min a b := by
  rcases le_total a b with h | h <;>
    [ (have hn : -b ≤ -a := by omega
       rw [min_eq_right hn, max_eq_left hn, max_eq_right h, min_eq_left h]; exact ⟨rfl, rfl⟩);
      (have hn : -a ≤ -b := by omega
       rw [min_eq_left hn, max_eq_right hn, max_eq_left h, min_eq_right h]; exact ⟨rfl, rfl⟩) ]

private lemma euclid_legs_of_signed_swap {r₁ s₁ r₂ s₂ ε : ℤ}
    (hε : ε ^ 2 = 1) (hr : r₁ = ε * s₂) (hs : s₁ = -ε * r₂) :
    euclidMinLeg r₁ s₁ = -euclidMaxLeg r₂ s₂ ∧ euclidMaxLeg r₁ s₁ = -euclidMinLeg r₂ s₂ := by
  rw [euclidMinLeg_apply, euclidMaxLeg_apply, euclidMinLeg_apply, euclidMaxLeg_apply,
    show r₁ ^ 2 - s₁ ^ 2 = -(r₂ ^ 2 - s₂ ^ 2) by
      rw [hr, hs]; linear_combination (s₂ ^ 2 - r₂ ^ 2) * hε,
    show 2 * r₁ * s₁ = -(2 * r₂ * s₂) by rw [hr, hs]; linear_combination -2 * r₂ * s₂ * hε]
  exact min_max_neg_swap (r₂ ^ 2 - s₂ ^ 2) (2 * r₂ * s₂)

/-- Leg reflection duality `legXA (-k) = -legYB k` and `legYA (-k) = -legXB k`
across all `k : ℤ`. -/
theorem legXA_neg_and_legYA_neg (k : ℤ) :
    legXA (-k) = -legYB k ∧ legYA (-k) = -legXB k := by
  have hrA : ∀ m, paramRA m = 2 * paramSA m + paramSA (m - 1) := fun m ↦ by
    have h := (paramR_paramS_pell_recurrences m).1
    rwa [← paramSA_eq_paramRA_sub_one m,
      show m - 2 = (m - 1) - 1 by ring, ← paramSA_eq_paramRA_sub_one (m - 1)] at h
  have hrB : ∀ m, paramRB m = 2 * paramSB m + paramSB (m - 1) := fun m ↦ by
    have h := (paramR_paramS_pell_recurrences m).2.2.1
    rwa [← paramSB_eq_paramRB_sub_one m,
      show m - 2 = (m - 1) - 1 by ring, ← paramSB_eq_paramRB_sub_one (m - 1)] at h
  obtain ⟨hA0, -⟩ := paramA_initial_values; obtain ⟨hB0, -⟩ := paramB_initial_values
  obtain ⟨hpA0, hqA0⟩ := Prod.mk.inj hA0; obtain ⟨hpB0, hqB0⟩ := Prod.mk.inj hB0
  obtain ⟨ε, hε, hr, hs⟩ := pell_dual_params paramSA_eq_paramRA_sub_one hrA
    paramSB_eq_paramRB_sub_one hrB
    (by rw [paramRA_apply, paramSB_apply, hpA0, hqA0, hqB0]; decide)
    (by rw [paramSA_apply, paramRB_apply, hqA0, hpB0, hqB0]; decide) k
  simpa only [legXA_apply, legYA_apply, legXB_apply, legYB_apply] using
    euclid_legs_of_signed_swap hε hr hs

/-- All hypotenuses of positive primitive Pythagorean triples with `y = x + 7` are enumerated by
the single bidirectional sequence `biSeqA` over nonzero integers `n ≠ 0`. -/
theorem diffSevenHypotenuseSet_eq_biSeqA :
    { z : ℤ | ∃ x y : ℤ, IsDiffSevenPrimitiveTriple x y z } =
      { z : ℤ | ∃ n : ℤ, n ≠ 0 ∧ z = biSeqA n } := by
  rw [diffSevenHypotenuseSet_eq_union]; ext z; simp only [Set.mem_union, Set.mem_ofPred]
  refine ⟨?_, ?_⟩
  · rintro (⟨n, hn, rfl⟩ | ⟨n, hn, rfl⟩)
    · exact ⟨(n : ℤ), by omega, (biSeqA_natCast n).symm⟩
    · exact ⟨-(n : ℤ), by omega, (biSeqA_neg_natCast n).symm⟩
  · rintro ⟨n, hn, rfl⟩
    rcases (by omega : 0 < n ∨ n < 0) with hpos | hneg
    · lift n to ℕ using hpos.le with k; exact Or.inl ⟨k, by omega, biSeqA_natCast k⟩
    · lift (-n) to ℕ using (by omega) with k hk
      rw [show n = -(k : ℤ) by omega]; exact Or.inr ⟨k, by omega, biSeqA_neg_natCast k⟩

/-- All hypotenuses of positive primitive Pythagorean triples with `y = x + 7` are equivalently
enumerated by the dual bidirectional sequence `biSeqB` over nonzero integers `n ≠ 0`. -/
theorem diffSevenHypotenuseSet_eq_biSeqB :
    { z : ℤ | ∃ x y : ℤ, IsDiffSevenPrimitiveTriple x y z } =
      { z : ℤ | ∃ n : ℤ, n ≠ 0 ∧ z = biSeqB n } := by
  rw [diffSevenHypotenuseSet_eq_biSeqA]; ext z; simp only [Set.mem_ofPred]
  exact ⟨fun ⟨n, hn, hz⟩ ↦ ⟨-n, neg_ne_zero.mpr hn, by rwa [biSeqB_neg]⟩,
    fun ⟨n, hn, hz⟩ ↦ ⟨-n, neg_ne_zero.mpr hn, by rwa [biSeqA_neg]⟩⟩

private lemma biSeqA_injOn_ne_zero : Set.InjOn biSeqA { n : ℤ | n ≠ 0 } := by
  intro m hm n hn hmn; simp only [Set.mem_ofPred] at hm hn
  rcases (by omega : 0 < m ∨ m < 0) with hm_pos | hm_neg <;>
    rcases (by omega : 0 < n ∨ n < 0) with hn_pos | hn_neg
  · lift m to ℕ using hm_pos.le with a; lift n to ℕ using hn_pos.le with b
    rw [biSeqA_natCast, biSeqA_natCast] at hmn
    exact congrArg Nat.cast (seqA_strictMono.injective hmn)
  · lift m to ℕ using hm_pos.le with a; lift (-n) to ℕ using (by omega) with b hb
    rw [show n = -(b : ℤ) by omega, biSeqA_natCast, biSeqA_neg_natCast] at hmn
    exact False.elim
      (Set.disjoint_left.mp disjoint_seqA_seqB_sets ⟨a, by omega, rfl⟩ ⟨b, by omega, hmn⟩)
  · lift (-m) to ℕ using (by omega) with a ha; lift n to ℕ using hn_pos.le with b
    rw [show m = -(a : ℤ) by omega, biSeqA_neg_natCast, biSeqA_natCast] at hmn
    exact False.elim
      (Set.disjoint_left.mp disjoint_seqA_seqB_sets ⟨b, by omega, rfl⟩ ⟨a, by omega, hmn.symm⟩)
  · lift (-m) to ℕ using (by omega) with a ha; lift (-n) to ℕ using (by omega) with b hb
    rw [show m = -(a : ℤ) by omega, show n = -(b : ℤ) by omega,
      biSeqA_neg_natCast, biSeqA_neg_natCast] at hmn
    have hab : a = b := seqB_strictMono.injective hmn; omega

/-- `biSeqA` restricts to a bijection from `{n : ℤ | n ≠ 0}` onto the set of hypotenuses of
positive primitive Pythagorean triples with `y = x + 7`. -/
theorem biSeqA_bijOn_diffSevenHypotenuseSet :
    Set.BijOn biSeqA { n : ℤ | n ≠ 0 } { z : ℤ | ∃ x y : ℤ, IsDiffSevenPrimitiveTriple x y z } := by
  rw [diffSevenHypotenuseSet_eq_biSeqA]
  exact ⟨fun n hn ↦ ⟨n, hn, rfl⟩, biSeqA_injOn_ne_zero, fun _ ⟨n, hn, hz⟩ ↦ ⟨n, hn, hz.symm⟩⟩

/-- `biSeqB` restricts to a bijection from `{n : ℤ | n ≠ 0}` onto the set of hypotenuses of
positive primitive Pythagorean triples with `y = x + 7`. -/
theorem biSeqB_bijOn_diffSevenHypotenuseSet :
    Set.BijOn biSeqB { n : ℤ | n ≠ 0 } { z : ℤ | ∃ x y : ℤ, IsDiffSevenPrimitiveTriple x y z } := by
  rw [diffSevenHypotenuseSet_eq_biSeqB]
  refine ⟨fun n hn ↦ ⟨n, hn, rfl⟩, fun m hm n hn hmn ↦ ?_, fun _ ⟨n, hn, hz⟩ ↦ ⟨n, hn, hz.symm⟩⟩
  rw [← biSeqA_neg, ← biSeqA_neg] at hmn
  exact neg_inj.mp (biSeqA_injOn_ne_zero (neg_ne_zero.mpr hm) (neg_ne_zero.mpr hn) hmn)

/-! ### Unconditional Proof of Cimmino's Difference-`1` Theorem and Bidirectional Symmetry -/

/-- Signed Pell identity `paramPCimmino k ^ 2 - 2 * paramQCimmino k ^ 2 = (-1)^|k|` on `ℤ`. -/
theorem paramPCimmino_sq_sub_two_paramQCimmino_sq (k : ℤ) :
    paramPCimmino k ^ 2 - 2 * paramQCimmino k ^ 2 = (-1 : ℤ) ^ k.natAbs := by
  have hnorm := norm_pellUnit_zpow k; rw [← zsqrtdCimmino_def, Zsqrtd.norm_def] at hnorm
  simp only [paramPCimmino_apply, paramQCimmino_apply]; linear_combination hnorm

private lemma paramPCimmino_add_one (k : ℤ) :
    paramPCimmino (k + 1) = paramPCimmino k + 2 * paramQCimmino k := by
  simp only [paramPCimmino_apply, paramQCimmino_apply, zsqrtdCimmino_add_one, pellUnit_val,
    Zsqrtd.re_mul]; ring

private lemma paramQCimmino_add_one (k : ℤ) :
    paramQCimmino (k + 1) = paramPCimmino k + paramQCimmino k := by
  simp only [paramPCimmino_apply, paramQCimmino_apply, zsqrtdCimmino_add_one, pellUnit_val,
    Zsqrtd.im_mul]; ring

private lemma zsqrtdCimmino_one : zsqrtdCimmino 1 = ⟨1, 1⟩ := by
  rw [zsqrtdCimmino_def, zpow_one, pellUnit_val]

/-- Shift identity `paramSCimmino k = paramRCimmino (k - 1)` for Cimmino's parameter sequence. -/
theorem paramSCimmino_eq_paramRCimmino_sub_one (k : ℤ) :
    paramSCimmino k = paramRCimmino (k - 1) := by
  have h := paramQCimmino_add_one (k - 1); rw [sub_add_cancel] at h
  rw [paramSCimmino_apply, paramRCimmino_apply, h]

private lemma paramSCimmino_pell_recurrence (k : ℤ) :
    paramSCimmino k = 2 * paramSCimmino (k - 1) + paramSCimmino (k - 2) := by
  have hp1 := paramPCimmino_add_one (k - 2); have hq1 := paramQCimmino_add_one (k - 2)
  have hq2 := paramQCimmino_add_one (k - 1)
  rw [show k - 2 + 1 = k - 1 by ring] at hp1 hq1; rw [sub_add_cancel] at hq2
  simp only [paramSCimmino_apply]; linarith

/-- Term-by-term identity `hypCCimmino k = biCimminoSeq k` across all `k : ℤ`. -/
theorem hypCCimmino_eq_biCimminoSeq (k : ℤ) : hypCCimmino k = biCimminoSeq k := by
  have hrec : IsBidirectionalSixSubRecurrence hypCCimmino :=
    isBidirectionalSixSubRecurrence_iff.mpr fun n ↦ by
      simp only [hypCCimmino_apply, euclidHyp_apply]
      have hs2 := paramSCimmino_pell_recurrence (n + 2)
      have hs1 := paramSCimmino_pell_recurrence (n + 1)
      rw [show n + 2 - 1 = n + 1 by ring, show n + 2 - 2 = n by ring] at hs2
      rw [add_sub_cancel_right, show n + 1 - 2 = n - 1 by ring] at hs1
      rw [show paramRCimmino (n + 1) = paramSCimmino (n + 2) by
          simpa [show n + 2 - 1 = n + 1 by ring] using
            (paramSCimmino_eq_paramRCimmino_sub_one (n + 2)).symm,
        show paramRCimmino n = paramSCimmino (n + 1) by
          simpa [add_sub_cancel_right] using (paramSCimmino_eq_paramRCimmino_sub_one (n + 1)).symm,
        (paramSCimmino_eq_paramRCimmino_sub_one n).symm, hs2, hs1]; ring
  exact congrFun (hrec.eq_of_zero_of_one isBidirectionalSixSubRecurrence_biCimminoSeq
    (by simp) (by simp [zsqrtdCimmino_one])) k

/-- Term-by-term identity `hypCCimmino n = cimminoSeq n` for all `n : ℕ`. -/
theorem hypCCimmino_natCast_eq_cimminoSeq (n : ℕ) : hypCCimmino n = cimminoSeq n := by
  rw [hypCCimmino_eq_biCimminoSeq, biCimminoSeq_natCast]

private lemma paramCimmino_pos_of_one_le :
    ∀ n : ℕ, 1 ≤ n → 0 < paramPCimmino n ∧ 0 < paramQCimmino n
  | 0, hn => by omega
  | 1, _ => by simp [zsqrtdCimmino_one]
  | m + 2, _ => by
    obtain ⟨hp, hq⟩ := paramCimmino_pos_of_one_le (m + 1) (by omega)
    rw [show ((m + 2 : ℕ) : ℤ) = ((m + 1 : ℕ) : ℤ) + 1 by push_cast; ring,
      paramPCimmino_add_one, paramQCimmino_add_one]; exact ⟨by omega, by omega⟩

private lemma exists_cimminoOrbit_of_pos_signedPell_nat :
    ∀ q : ℕ, ∀ p : ℤ, 0 < p → 1 ≤ q → Pell.IsSignedPellSolution 2 p q →
      ∃ n : ℕ, 1 ≤ n ∧ p = paramPCimmino n ∧ (q : ℤ) = paramQCimmino n := by
  intro q; induction q using Nat.strong_induction_on with
  | ind q ih =>
    intro p hp hq hsol; rw [Pell.isSignedPellSolution_iff] at hsol
    rcases eq_or_lt_of_le hq with rfl | hq2
    · norm_num at hsol
      have hp1 : p = 1 := by
        rcases hsol with h1 | hm1
        · exfalso; rcases (by omega : p ≤ 1 ∨ 2 ≤ p) with hle | hge <;> nlinarith
        · nlinarith
      exact ⟨1, le_rfl, by simp [hp1, zsqrtdCimmino_one], by simp [zsqrtdCimmino_one]⟩
    · set p' : ℤ := 2 * (q : ℤ) - p; set q' : ℤ := p - (q : ℤ)
      have hq_int : (2 : ℤ) ≤ (q : ℤ) := by exact_mod_cast hq2
      have hsq_ge : 2 * (q : ℤ) ^ 2 - 1 ≤ p ^ 2 := by rcases hsol with h | h <;> linarith
      have hsq_le : p ^ 2 ≤ 2 * (q : ℤ) ^ 2 + 1 := by rcases hsol with h | h <;> linarith
      have hq'_pos : 0 < q' := by nlinarith [show 0 < (p - (q : ℤ)) * (p + (q : ℤ)) by nlinarith]
      have hp'_pos : 0 < p' := by
        nlinarith [show 0 < (2 * (q : ℤ) - p) * (2 * (q : ℤ) + p) by nlinarith]
      have hsol' : Pell.IsSignedPellSolution 2 p' q' := by
        rw [Pell.isSignedPellSolution_iff,
          show p' ^ 2 - 2 * q' ^ 2 = -(p ^ 2 - 2 * (q : ℤ) ^ 2) by dsimp [p', q']; ring]
        rcases hsol with h1 | hm1 <;> [exact Or.inr (by linarith); exact Or.inl (by linarith)]
      lift q' to ℕ using hq'_pos.le with r hr
      obtain ⟨m, hm, hp_m, hq_m⟩ := ih r (by omega) p' hp'_pos (by omega) hsol'
      refine ⟨m + 1, by omega, ?_, ?_⟩ <;>
        [rw [Nat.cast_add, Nat.cast_one, paramPCimmino_add_one, ← hp_m, ← hq_m];
         rw [Nat.cast_add, Nat.cast_one, paramQCimmino_add_one, ← hp_m, ← hq_m]] <;>
        (dsimp [p']; omega)

/-- Complete parameterization of positive integer solutions to `p^2 - 2 q^2 = ±1` by Cimmino's
`ℤ√2` orbit `(paramPCimmino n, paramQCimmino n)` for `n ≥ 1`. -/
theorem pos_isSignedPellSolution_two_iff_mem_cimminoOrbit {p q : ℤ} :
    (0 < p ∧ 0 < q ∧ Pell.IsSignedPellSolution 2 p q) ↔
      ∃ n : ℕ, 1 ≤ n ∧ p = paramPCimmino n ∧ q = paramQCimmino n := by
  refine ⟨fun ⟨hp, hq, hsol⟩ ↦ ?_, ?_⟩
  · lift q to ℕ using hq.le with k
    exact exists_cimminoOrbit_of_pos_signedPell_nat k p hp (by omega) hsol
  · rintro ⟨n, hn, rfl, rfl⟩
    obtain ⟨hp, hq⟩ := paramCimmino_pos_of_one_le n hn
    rw [Pell.isSignedPellSolution_iff, paramPCimmino_sq_sub_two_paramQCimmino_sq,
      Int.natAbs_natCast]
    exact ⟨hp, hq, neg_one_pow_eq_or ℤ n⟩

/-- For every integer `k : ℤ`, `(legXCimmino k, legYCimmino k, biCimminoSeq k)` forms a signed
virtual primitive Pythagorean triple of leg difference `1`. -/
theorem isVirtualDiffTriple_biCimminoSeq (k : ℤ) :
    IsVirtualDiffTriple 1 (legXCimmino k) (legYCimmino k) (biCimminoSeq k) := by
  have habs : |paramPCimmino k ^ 2 - 2 * paramQCimmino k ^ 2| = 1 := by
    rw [paramPCimmino_sq_sub_two_paramQCimmino_sq, abs_pow, abs_neg, abs_one, one_pow]
  have hv := isVirtualDiffTriple_of_abs_pell (Or.inl rfl) habs
  rwa [← paramRCimmino_apply, ← paramSCimmino_apply, ← legXCimmino_apply, ← legYCimmino_apply,
    ← hypCCimmino_apply, hypCCimmino_eq_biCimminoSeq] at hv

/-- Every term `(legXCimmino n, legYCimmino n, cimminoSeq n)` for `n ≥ 1` is a positive primitive
Pythagorean triple with leg difference `1`. -/
theorem isDiffOnePrimitiveTriple_cimminoSeq {n : ℕ} (hn : 1 ≤ n) :
    IsDiffOnePrimitiveTriple (legXCimmino n) (legYCimmino n) (cimminoSeq n) := by
  obtain ⟨hp, hq⟩ := paramCimmino_pos_of_one_le n hn
  have hv := isVirtualDiffTriple_biCimminoSeq n
  rw [biCimminoSeq_natCast, isVirtualDiffTriple_iff, PythagoreanTriple] at hv
  rcases hv with ⟨hpt, hy, hz, hgcd⟩
  have hs_pos : 0 < paramSCimmino n := by rwa [paramSCimmino_apply]
  have hr_gt_s : paramSCimmino n < paramRCimmino n := by
    rw [paramRCimmino_apply, paramSCimmino_apply]; omega
  have hr_pos : 0 < paramRCimmino n := by omega
  have hx_pos : 0 < legXCimmino n := by
    rw [legXCimmino_apply, euclidMinLeg_apply, lt_min_iff]; exact ⟨by nlinarith, by positivity⟩
  rw [isDiffOnePrimitiveTriple_iff_spec]
  exact ⟨by linear_combination hpt, hy, hx_pos, by omega, hz, hgcd⟩

/-- Complete classification of positive primitive Pythagorean triples with leg difference `1` by
Cimmino's sequence `(legXCimmino n, legYCimmino n, cimminoSeq n)` for `n ≥ 1`. -/
theorem isDiffOnePrimitiveTriple_iff_mem_cimminoOrbit {x y z : ℤ} :
    IsDiffOnePrimitiveTriple x y z ↔
      ∃ n : ℕ, 1 ≤ n ∧ (x, y, z) = (legXCimmino n, legYCimmino n, cimminoSeq n) := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · obtain ⟨hprim, hy⟩ := isDiffOnePrimitiveTriple_iff.mp h; subst hy
    obtain ⟨r, s, hs, hsr, -, -, hcases, hz⟩ :=
      PythagoreanTriple.isPosPrimitive_iff_euclid.mp hprim
    have hid : (r - s) ^ 2 - 2 * s ^ 2 = (r ^ 2 - s ^ 2) - 2 * r * s := by ring
    have ⟨hx_min, hx1_max, hsol⟩ :
        x = euclidMinLeg r s ∧ x + 1 = euclidMaxLeg r s ∧
          Pell.IsSignedPellSolution 2 (r - s) s := by
      rw [euclidMinLeg_apply, euclidMaxLeg_apply, Pell.isSignedPellSolution_iff]
      rcases hcases with ⟨hx_eq, hx1_eq⟩ | ⟨hx_eq, hx1_eq⟩
      · exact ⟨hx_eq.trans (min_eq_left (by linarith)).symm,
          hx1_eq.trans (max_eq_right (by linarith)).symm, Or.inr (by linarith)⟩
      · exact ⟨hx_eq.trans (min_eq_right (by linarith)).symm,
          hx1_eq.trans (max_eq_left (by linarith)).symm, Or.inl (by linarith)⟩
    obtain ⟨n, hn, hp_eq, hq_eq⟩ :=
      pos_isSignedPellSolution_two_iff_mem_cimminoOrbit.mp ⟨by omega, hs, hsol⟩
    have hr_eq : r = paramRCimmino n := by rw [paramRCimmino_apply, ← hp_eq, ← hq_eq]; ring
    have hs_eq : s = paramSCimmino n := by rw [paramSCimmino_apply, ← hq_eq]
    exact ⟨n, hn, Prod.ext (by rw [hx_min, hr_eq, hs_eq, ← legXCimmino_apply])
      (Prod.ext (by rw [hx1_max, hr_eq, hs_eq, ← legYCimmino_apply])
        (by rw [hz, ← euclidHyp_apply, hr_eq, hs_eq, ← hypCCimmino_apply,
          hypCCimmino_natCast_eq_cimminoSeq]))⟩
  · rintro ⟨n, hn, htuple⟩
    obtain ⟨rfl, h23⟩ := Prod.mk.inj htuple; obtain ⟨rfl, rfl⟩ := Prod.mk.inj h23
    exact isDiffOnePrimitiveTriple_cimminoSeq hn

/-- Cimmino's hypotenuse theorem: the set of hypotenuses of positive primitive Pythagorean triples
with `y = x + 1` equals `{cimminoSeq n | 1 ≤ n}`. -/
theorem diffOneHypotenuseSet_eq_cimminoSeq :
    { z : ℤ | ∃ x y : ℤ, IsDiffOnePrimitiveTriple x y z } =
      { z : ℤ | ∃ n : ℕ, 1 ≤ n ∧ z = cimminoSeq n } := by
  ext z; simp only [Set.mem_ofPred]; refine ⟨fun ⟨x, y, h⟩ ↦ ?_, fun ⟨n, hn, hz⟩ ↦ ?_⟩
  · obtain ⟨n, hn, ht⟩ := isDiffOnePrimitiveTriple_iff_mem_cimminoOrbit.mp h
    exact ⟨n, hn, congrArg (fun t ↦ t.2.2) ht⟩
  · exact hz ▸ ⟨legXCimmino n, legYCimmino n, isDiffOnePrimitiveTriple_cimminoSeq hn⟩

/-- Cimmino's hypotenuse sequence `cimminoSeq` is strictly increasing on `ℕ`. -/
theorem cimminoSeq_strictMono : StrictMono cimminoSeq := by
  have hstep : ∀ n : ℕ, 0 < cimminoSeq n ∧ cimminoSeq n < cimminoSeq (n + 1) := fun n ↦ by
    induction n with
    | zero => exact ⟨by simp, by simp⟩
    | succ k ih => refine ⟨by linarith [ih.1, ih.2], ?_⟩; rw [cimminoSeq_add_two k]; linarith
  exact strictMono_nat_of_lt_succ fun n ↦ (hstep n).2

/-- `cimminoSeq` restricts to a bijection from `{n : ℕ | 1 ≤ n}` onto the set of hypotenuses of
positive primitive Pythagorean triples with `y = x + 1`. -/
theorem cimminoSeq_bijOn_diffOneHypotenuseSet :
    Set.BijOn cimminoSeq { n : ℕ | 1 ≤ n }
      { z : ℤ | ∃ x y : ℤ, IsDiffOnePrimitiveTriple x y z } := by
  rw [diffOneHypotenuseSet_eq_cimminoSeq]
  exact ⟨fun n hn ↦ ⟨n, hn, rfl⟩, cimminoSeq_strictMono.injective.injOn,
    fun _ ⟨n, hn, hz⟩ ↦ ⟨n, hn, hz.symm⟩⟩

/-- Self-reflection symmetry `biCimminoSeq (-n) = biCimminoSeq (n - 1)` across all `n : ℤ`. -/
theorem biCimminoSeq_neg (n : ℤ) : biCimminoSeq (-n) = biCimminoSeq (n - 1) := by
  have hm1 := isBidirectionalSixSubRecurrence_iff_rev.mp
    isBidirectionalSixSubRecurrence_biCimminoSeq 0
  simp at hm1
  exact congrFun ((isBidirectionalSixSubRecurrence_comp_neg
    isBidirectionalSixSubRecurrence_biCimminoSeq).eq_of_zero_of_one
    (isBidirectionalSixSubRecurrence_sub_const isBidirectionalSixSubRecurrence_biCimminoSeq 1)
    (by simp; linarith) (by simp; linarith)) n

/-- Bidirectional collapse for leg difference `1`: excluding the two virtual indices `0` and `-1`,
the bidirectional sequence `biCimminoSeq` produces the exact same hypotenuse set as the forward
sequence `{cimminoSeq n | 1 ≤ n}`. -/
theorem biCimminoSeq_set_eq_cimminoSeq :
    { z : ℤ | ∃ n : ℤ, n ≠ 0 ∧ n ≠ -1 ∧ z = biCimminoSeq n } =
      { z : ℤ | ∃ n : ℕ, 1 ≤ n ∧ z = cimminoSeq n } := by
  ext z; simp only [Set.mem_ofPred]; refine ⟨?_, ?_⟩
  · rintro ⟨n, hn0, hnm1, rfl⟩
    rcases (by omega : 1 ≤ n ∨ n ≤ -2) with hpos | hneg
    · lift n to ℕ using (by omega) with k; exact ⟨k, by omega, biCimminoSeq_natCast k⟩
    · lift (-n - 1) to ℕ using (by omega) with k hk
      rw [show n = -((k + 1 : ℕ) : ℤ) by push_cast; omega, biCimminoSeq_neg,
        show ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) by push_cast; ring, biCimminoSeq_natCast]
      exact ⟨k, by omega, rfl⟩
  · rintro ⟨n, hn, rfl⟩; exact ⟨(n : ℤ), by omega, by omega, (biCimminoSeq_natCast n).symm⟩

/-! ### Exact Verification of All Five Figure Tables (`n = -4 .. 4`) -/

private lemma zsqrtd_fwd_step {f : ℤ → ℤ√2} (hf : ∀ k, f (k + 1) = f k * (pellUnit : ℤ√2))
    {k k' p q p' q' : ℤ} (h : f k = ⟨p, q⟩) (hk : k' = k + 1 := by decide)
    (hp : p + 2 * q = p' := by decide) (hq : p + q = q' := by decide) : f k' = ⟨p', q'⟩ := by
  rw [hk, hf, h, pellUnit_val]
  simp only [Zsqrtd.ext_iff, Zsqrtd.re_mul, Zsqrtd.im_mul]; exact ⟨by linarith, by linarith⟩

private lemma zsqrtd_bwd_step {f : ℤ → ℤ√2}
    (hf : ∀ k, f (k - 1) = f k * ((pellUnit⁻¹ : (ℤ√2)ˣ) : ℤ√2))
    {k k' p q p' q' : ℤ} (h : f k = ⟨p, q⟩) (hk : k' = k - 1 := by decide)
    (hp : 2 * q - p = p' := by decide) (hq : p - q = q' := by decide) : f k' = ⟨p', q'⟩ := by
  rw [hk, hf, h, pellUnit_inv_val]
  simp only [Zsqrtd.ext_iff, Zsqrtd.re_mul, Zsqrtd.im_mul]; exact ⟨by linarith, by linarith⟩

private lemma rowA_eq {n p q r x y c : ℤ} (hz : zsqrtdA n = ⟨p, q⟩) (hr : p + q = r := by decide)
    (hx : min (r ^ 2 - q ^ 2) (2 * r * q) = x := by omega)
    (hy : max (r ^ 2 - q ^ 2) (2 * r * q) = y := by omega) (hc : r ^ 2 + q ^ 2 = c := by decide) :
    (paramPA n, paramQA n, paramRA n, paramSA n, legXA n, legYA n, biSeqA n) =
      (p, q, r, q, x, y, c) := by simp [← hypCA_eq_biSeqA, hz, hr, hx, hy, hc]

private lemma rowB_eq {n p q r x y c : ℤ} (hz : zsqrtdB n = ⟨p, q⟩) (hr : p + q = r := by decide)
    (hx : min (r ^ 2 - q ^ 2) (2 * r * q) = x := by omega)
    (hy : max (r ^ 2 - q ^ 2) (2 * r * q) = y := by omega) (hc : r ^ 2 + q ^ 2 = c := by decide) :
    (paramPB n, paramQB n, paramRB n, paramSB n, legXB n, legYB n, biSeqB n) =
      (p, q, r, q, x, y, c) := by simp [← hypCB_eq_biSeqB, hz, hr, hx, hy, hc]

private lemma rowC_eq {n p q r x y c : ℤ} (hz : zsqrtdCimmino n = ⟨p, q⟩)
    (hr : p + q = r := by decide) (hx : min (r ^ 2 - q ^ 2) (2 * r * q) = x := by omega)
    (hy : max (r ^ 2 - q ^ 2) (2 * r * q) = y := by omega) (hc : r ^ 2 + q ^ 2 = c := by decide) :
    (paramPCimmino n, paramQCimmino n, paramRCimmino n, paramSCimmino n,
      legXCimmino n, legYCimmino n, biCimminoSeq n) = (p, q, r, q, x, y, c) := by
  simp [← hypCCimmino_eq_biCimminoSeq, hz, hr, hx, hy, hc]

/-- Exact parameter, leg, and hypotenuse tuples `(p_n, q_n, r_n, s_n, x_n, y_n, c_n)` for the
first difference-`7` family across `n ∈ {-4, -3, -2, -1, 0, 1, 2, 3, 4}`. -/
theorem figure1_and_figure3_values :
    (paramPA (-4), paramQA (-4), paramRA (-4), paramSA (-4), legXA (-4), legYA (-4),
        biSeqA (-4)) = (75, -53, 22, -53, -2332, -2325, 3293) ∧
      (paramPA (-3), paramQA (-3), paramRA (-3), paramSA (-3), legXA (-3), legYA (-3),
        biSeqA (-3)) = (-31, 22, -9, 22, -403, -396, 565) ∧
      (paramPA (-2), paramQA (-2), paramRA (-2), paramSA (-2), legXA (-2), legYA (-2),
        biSeqA (-2)) = (13, -9, 4, -9, -72, -65, 97) ∧
      (paramPA (-1), paramQA (-1), paramRA (-1), paramSA (-1), legXA (-1), legYA (-1),
        biSeqA (-1)) = (-5, 4, -1, 4, -15, -8, 17) ∧
      (paramPA 0, paramQA 0, paramRA 0, paramSA 0, legXA 0, legYA 0, biSeqA 0) =
        (3, -1, 2, -1, -4, 3, 5) ∧
      (paramPA 1, paramQA 1, paramRA 1, paramSA 1, legXA 1, legYA 1, biSeqA 1) =
        (1, 2, 3, 2, 5, 12, 13) ∧
      (paramPA 2, paramQA 2, paramRA 2, paramSA 2, legXA 2, legYA 2, biSeqA 2) =
        (5, 3, 8, 3, 48, 55, 73) ∧
      (paramPA 3, paramQA 3, paramRA 3, paramSA 3, legXA 3, legYA 3, biSeqA 3) =
        (11, 8, 19, 8, 297, 304, 425) ∧
      (paramPA 4, paramQA 4, paramRA 4, paramSA 4, legXA 4, legYA 4, biSeqA 4) =
        (27, 19, 46, 19, 1748, 1755, 2477) := by
  have h0 : zsqrtdA 0 = ⟨3, -1⟩ := by rw [zsqrtdA_zero]; exact Zsqrtd.ext seedA_re seedA_im
  have h1 : zsqrtdA 1 = ⟨1, 2⟩ := zsqrtd_fwd_step zsqrtdA_add_one h0
  have h2 : zsqrtdA 2 = ⟨5, 3⟩ := zsqrtd_fwd_step zsqrtdA_add_one h1
  have h3 : zsqrtdA 3 = ⟨11, 8⟩ := zsqrtd_fwd_step zsqrtdA_add_one h2
  have h4 : zsqrtdA 4 = ⟨27, 19⟩ := zsqrtd_fwd_step zsqrtdA_add_one h3
  have hm1 : zsqrtdA (-1) = ⟨-5, 4⟩ := zsqrtd_bwd_step zsqrtdA_sub_one h0
  have hm2 : zsqrtdA (-2) = ⟨13, -9⟩ := zsqrtd_bwd_step zsqrtdA_sub_one hm1
  have hm3 : zsqrtdA (-3) = ⟨-31, 22⟩ := zsqrtd_bwd_step zsqrtdA_sub_one hm2
  have hm4 : zsqrtdA (-4) = ⟨75, -53⟩ := zsqrtd_bwd_step zsqrtdA_sub_one hm3
  exact ⟨rowA_eq hm4, rowA_eq hm3, rowA_eq hm2, rowA_eq hm1, rowA_eq h0,
    rowA_eq h1, rowA_eq h2, rowA_eq h3, rowA_eq h4⟩

/-- Exact parameter, leg, and hypotenuse tuples `(p_n, q_n, r_n, s_n, x_n, y_n, c_n)` for the
second difference-`7` family across `n ∈ {-4, -3, -2, -1, 0, 1, 2, 3, 4}`. -/
theorem figure2_and_figure4_values :
    (paramPB (-4), paramQB (-4), paramRB (-4), paramSB (-4), legXB (-4), legYB (-4),
        biSeqB (-4)) = (-65, 46, -19, 46, -1755, -1748, 2477) ∧
      (paramPB (-3), paramQB (-3), paramRB (-3), paramSB (-3), legXB (-3), legYB (-3),
        biSeqB (-3)) = (27, -19, 8, -19, -304, -297, 425) ∧
      (paramPB (-2), paramQB (-2), paramRB (-2), paramSB (-2), legXB (-2), legYB (-2),
        biSeqB (-2)) = (-11, 8, -3, 8, -55, -48, 73) ∧
      (paramPB (-1), paramQB (-1), paramRB (-1), paramSB (-1), legXB (-1), legYB (-1),
        biSeqB (-1)) = (5, -3, 2, -3, -12, -5, 13) ∧
      (paramPB 0, paramQB 0, paramRB 0, paramSB 0, legXB 0, legYB 0, biSeqB 0) =
        (-1, 2, 1, 2, -3, 4, 5) ∧
      (paramPB 1, paramQB 1, paramRB 1, paramSB 1, legXB 1, legYB 1, biSeqB 1) =
        (3, 1, 4, 1, 8, 15, 17) ∧
      (paramPB 2, paramQB 2, paramRB 2, paramSB 2, legXB 2, legYB 2, biSeqB 2) =
        (5, 4, 9, 4, 65, 72, 97) ∧
      (paramPB 3, paramQB 3, paramRB 3, paramSB 3, legXB 3, legYB 3, biSeqB 3) =
        (13, 9, 22, 9, 396, 403, 565) ∧
      (paramPB 4, paramQB 4, paramRB 4, paramSB 4, legXB 4, legYB 4, biSeqB 4) =
        (31, 22, 53, 22, 2325, 2332, 3293) := by
  have h0 : zsqrtdB 0 = ⟨-1, 2⟩ := by rw [zsqrtdB_zero]; exact Zsqrtd.ext seedB_re seedB_im
  have h1 : zsqrtdB 1 = ⟨3, 1⟩ := zsqrtd_fwd_step zsqrtdB_add_one h0
  have h2 : zsqrtdB 2 = ⟨5, 4⟩ := zsqrtd_fwd_step zsqrtdB_add_one h1
  have h3 : zsqrtdB 3 = ⟨13, 9⟩ := zsqrtd_fwd_step zsqrtdB_add_one h2
  have h4 : zsqrtdB 4 = ⟨31, 22⟩ := zsqrtd_fwd_step zsqrtdB_add_one h3
  have hm1 : zsqrtdB (-1) = ⟨5, -3⟩ := zsqrtd_bwd_step zsqrtdB_sub_one h0
  have hm2 : zsqrtdB (-2) = ⟨-11, 8⟩ := zsqrtd_bwd_step zsqrtdB_sub_one hm1
  have hm3 : zsqrtdB (-3) = ⟨27, -19⟩ := zsqrtd_bwd_step zsqrtdB_sub_one hm2
  have hm4 : zsqrtdB (-4) = ⟨-65, 46⟩ := zsqrtd_bwd_step zsqrtdB_sub_one hm3
  exact ⟨rowB_eq hm4, rowB_eq hm3, rowB_eq hm2, rowB_eq hm1, rowB_eq h0,
    rowB_eq h1, rowB_eq h2, rowB_eq h3, rowB_eq h4⟩

/-- Exact parameter, leg, and hypotenuse tuples `(p_n, q_n, r_n, s_n, x_n, y_n, c_n)` for
Cimmino's difference-`1` family across `n ∈ {-4, -3, -2, -1, 0, 1, 2, 3, 4}`. -/
theorem figure5_cimmino_values :
    (paramPCimmino (-4), paramQCimmino (-4), paramRCimmino (-4), paramSCimmino (-4),
        legXCimmino (-4), legYCimmino (-4), biCimminoSeq (-4)) =
      (17, -12, 5, -12, -120, -119, 169) ∧
      (paramPCimmino (-3), paramQCimmino (-3), paramRCimmino (-3), paramSCimmino (-3),
        legXCimmino (-3), legYCimmino (-3), biCimminoSeq (-3)) =
      (-7, 5, -2, 5, -21, -20, 29) ∧
      (paramPCimmino (-2), paramQCimmino (-2), paramRCimmino (-2), paramSCimmino (-2),
        legXCimmino (-2), legYCimmino (-2), biCimminoSeq (-2)) =
      (3, -2, 1, -2, -4, -3, 5) ∧
      (paramPCimmino (-1), paramQCimmino (-1), paramRCimmino (-1), paramSCimmino (-1),
        legXCimmino (-1), legYCimmino (-1), biCimminoSeq (-1)) =
      (-1, 1, 0, 1, -1, 0, 1) ∧
      (paramPCimmino 0, paramQCimmino 0, paramRCimmino 0, paramSCimmino 0, legXCimmino 0,
        legYCimmino 0, biCimminoSeq 0) = (1, 0, 1, 0, 0, 1, 1) ∧
      (paramPCimmino 1, paramQCimmino 1, paramRCimmino 1, paramSCimmino 1, legXCimmino 1,
        legYCimmino 1, biCimminoSeq 1) = (1, 1, 2, 1, 3, 4, 5) ∧
      (paramPCimmino 2, paramQCimmino 2, paramRCimmino 2, paramSCimmino 2, legXCimmino 2,
        legYCimmino 2, biCimminoSeq 2) = (3, 2, 5, 2, 20, 21, 29) ∧
      (paramPCimmino 3, paramQCimmino 3, paramRCimmino 3, paramSCimmino 3, legXCimmino 3,
        legYCimmino 3, biCimminoSeq 3) = (7, 5, 12, 5, 119, 120, 169) ∧
      (paramPCimmino 4, paramQCimmino 4, paramRCimmino 4, paramSCimmino 4, legXCimmino 4,
        legYCimmino 4, biCimminoSeq 4) = (17, 12, 29, 12, 696, 697, 985) := by
  have h0 : zsqrtdCimmino 0 = ⟨1, 0⟩ := by rw [zsqrtdCimmino_zero]; rfl
  have h1 : zsqrtdCimmino 1 = ⟨1, 1⟩ := zsqrtdCimmino_one
  have h2 : zsqrtdCimmino 2 = ⟨3, 2⟩ := zsqrtd_fwd_step zsqrtdCimmino_add_one h1
  have h3 : zsqrtdCimmino 3 = ⟨7, 5⟩ := zsqrtd_fwd_step zsqrtdCimmino_add_one h2
  have h4 : zsqrtdCimmino 4 = ⟨17, 12⟩ := zsqrtd_fwd_step zsqrtdCimmino_add_one h3
  have hm1 : zsqrtdCimmino (-1) = ⟨-1, 1⟩ := zsqrtd_bwd_step zsqrtdCimmino_sub_one h0
  have hm2 : zsqrtdCimmino (-2) = ⟨3, -2⟩ := zsqrtd_bwd_step zsqrtdCimmino_sub_one hm1
  have hm3 : zsqrtdCimmino (-3) = ⟨-7, 5⟩ := zsqrtd_bwd_step zsqrtdCimmino_sub_one hm2
  have hm4 : zsqrtdCimmino (-4) = ⟨17, -12⟩ := zsqrtd_bwd_step zsqrtdCimmino_sub_one hm3
  exact ⟨rowC_eq hm4, rowC_eq hm3, rowC_eq hm2, rowC_eq hm1,
    rowC_eq h0, rowC_eq h1, rowC_eq h2, rowC_eq h3, rowC_eq h4⟩

end Papers.arxiv_2310_06060
