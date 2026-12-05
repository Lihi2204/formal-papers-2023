module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ralf Fröberg,
"Hilbert coefficients of quadratic algebras", arXiv:2311.02860 (v1),
https://arxiv.org/abs/2311.02860. Original paper copyright (c) 2023
Ralf Fröberg, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized
in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2311_02860.GenericQuadrics
public import Papers.arxiv_2311_02860.VeroneseSquare

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import TauCeti.RingTheory.MvPolynomial.Homogeneous

/-!
# Five Generic Quadrics in Three Variables, Question 2.1, and Conjecture 2

Formalization of Theorem 11 (lines 184–193), Question 2.1 (lines 195–199), and Conjecture 2
(lines 201–221) from Section 2 of Ralf Fröberg, *Hilbert coefficients of quadratic algebras*
(`arXiv:2311.02860v1`), under standard Lean axioms.

Over any field `k` (including characteristic `2`), we exhibit an explicit characteristic-free
5-quadric basis `fiveQuadricsBasis k` generating an ideal `I` satisfying `I ^ s = m ^ (2 * s)` for
all `s ≥ 2`. By specialization minimality (`quotientHilbertFun_genericQuadricIdeal_pow_le`), this
establishes Theorem 11 unconditionally in every characteristic: `genericQuadricIdeal k 3 5 ^ s =
idealOfVars (Fin 3) (GenericQuadricField k 3 5) ^ (2 * s)` for all `s ≥ 2`, with vanishing tail
`H_s = 0` and Hilbert coefficients `(8, 4, 0, 0)`. We also formalize Fröberg's witness
`frobergFiveQuadrics k = (x^2, y^2, z^2, xy + xz + yz, xz + 2yz)` for `(2 : k) ≠ 0` (covering
`s = 2, 3, 4, 5` and the `3a + 4b + 5c` decomposition) and show it fails over characteristic `2`.

We then formalize Question 2.1 (`veroneseStabilizesAt_three_five`, upper bound
`minVeroneseQuadricCount k 3 ≤ 5`, criterion `minVeroneseQuadricCount_three_eq_of_forall_lt`,
and `MinVeroneseQuadricFormulaConjecture`) and all four parts of Conjecture 2, proving
unconditional Hilbert-coefficient deductions together with refutations of the literal source
errata.

## Main declarations

* `Papers.«arxiv-2311.02860».fiveQuadricsBasis`,
  `Papers.«arxiv-2311.02860».fiveQuadricsBasis_pow_two_eq`,
  `Papers.«arxiv-2311.02860».fiveQuadricsBasis_pow_three_eq`,
  `Papers.«arxiv-2311.02860».fiveQuadricsBasis_pow_eq`: characteristic-free 5-quadric basis with
  `I ^ s = idealOfVars (Fin 3) k ^ (2 * s)` for all `2 ≤ s`.
* `Papers.«arxiv-2311.02860».genericQuadricIdeal_three_five_pow_eq`,
  `Papers.«arxiv-2311.02860».hilbertSeriesTail_genericQuadricIdeal_three_five`,
  `Papers.«arxiv-2311.02860».hilbertSeriesPoly_genericQuadricIdeal_three_five`,
  `Papers.«arxiv-2311.02860».idealHilbertCoeff_genericQuadricIdeal_three_five`,
  `Papers.«arxiv-2311.02860».idealHilbertCoeff_genericQuadricIdeal_three_five_nonneg`,
  `Papers.«arxiv-2311.02860».not_hilbertSeriesPoly_three_five_paper_raw`: Theorem 11 over every
  field `k` and refutation of the `C(2i + 2, 2)` typo in `main.tex` line 185.
* `Papers.«arxiv-2311.02860».frobergFiveQuadrics`,
  `Papers.«arxiv-2311.02860».frobergFiveQuadrics_pow_eq`,
  `Papers.«arxiv-2311.02860».not_frobergFiveQuadrics_pow_eq_of_two_eq_zero`: Fröberg's witness for
  `(2 : k) ≠ 0` and characteristic-`2` counterexample.
* `Papers.«arxiv-2311.02860».veroneseStabilizesAt_three_five`,
  `Papers.«arxiv-2311.02860».minVeroneseQuadricCount_three_le_five`,
  `Papers.«arxiv-2311.02860».minVeroneseQuadricCount_three_eq_of_forall_lt`,
  `Papers.«arxiv-2311.02860».MinVeroneseQuadricFormulaConjecture`: Question 2.1 (`φ(3) ≤ 5` and
  `φ(n) = 2n - 1` conjecture for `1 ≤ n`).
* `Papers.«arxiv-2311.02860».ConjTwoPart1`,
  `Papers.«arxiv-2311.02860».ConjTwoPart2`,
  `Papers.«arxiv-2311.02860».ConjTwoPart3`,
  `Papers.«arxiv-2311.02860».ConjTwoPart4`,
  `Papers.«arxiv-2311.02860».ConjTwoFull`,
  `Papers.«arxiv-2311.02860».idealHilbertCoeff_four_five_of_conjTwoPart1`,
  `Papers.«arxiv-2311.02860».idealHilbertCoeff_four_six_of_conjTwoPart2`,
  `Papers.«arxiv-2311.02860».not_idealHilbertCoeff_four_six_three_eq_ten_of_conjTwoPart2`,
  `Papers.«arxiv-2311.02860».not_quadraticHilbertCoeffNonnegFor_of_conjTwoPart2`,
  `Papers.«arxiv-2311.02860».idealHilbertCoeff_four_seven_of_conjTwoPart3`,
  `Papers.«arxiv-2311.02860».idealHilbertCoeff_five_nine_of_conjTwoPart4`: all four parts of
  Conjecture 2, conditional Hilbert-coefficient deductions, and sign/degree errata refutations.

## Source correspondence

* `arXiv:2311.02860v1`, Section 2, Theorem 11 and proof (lines 184–193):
  `genericQuadricIdeal_three_five_pow_eq`, `hilbertSeriesTail_genericQuadricIdeal_three_five`,
  `hilbertSeriesPoly_genericQuadricIdeal_three_five`,
  `idealHilbertCoeff_genericQuadricIdeal_three_five`, `not_hilbertSeriesPoly_three_five_paper_raw`,
  `frobergFiveQuadrics_pow_eq`.
* `arXiv:2311.02860v1`, Section 2, Question 2.1 (lines 195–199):
  `veroneseStabilizesAt_three_five`, `minVeroneseQuadricCount_three_le_five`,
  `minVeroneseQuadricCount_three_eq_of_forall_lt`, `MinVeroneseQuadricFormulaConjecture`.
* `arXiv:2311.02860v1`, Section 2, Conjecture 2 (lines 201–221):
  `ConjTwoPart1`–`ConjTwoPart4`, `ConjTwoFull`, `idealHilbertCoeff_four_five_of_conjTwoPart1`,
  `idealHilbertCoeff_four_six_of_conjTwoPart2`, `idealHilbertCoeff_four_seven_of_conjTwoPart3`,
  `idealHilbertCoeff_five_nine_of_conjTwoPart4`.
-/

public section

namespace Papers.arxiv_2311_02860

open Finset MvPolynomial

attribute [local instance] MvPolynomial.gradedAlgebra

/-! ### 1. Characteristic-free 5-quadric basis and Theorem 11 -/

section FiveQuadricsBasis

/-- Characteristic-free 5-quadric basis in 3 variables over any commutative ring `k` whose powers
`I ^ s` (`2 ≤ s`) coincide with `idealOfVars (Fin 3) k ^ (2 * s)`. -/
noncomputable def fiveQuadricsBasis (k : Type*) [CommRing k] : Fin 5 → MvPolynomial (Fin 3) k
  | 0 => X 1 ^ 2 + X 0 * X 1 + X 0 * X 2
  | 1 => X 0 ^ 2 + X 1 * X 2
  | 2 => X 2 ^ 2 + X 0 * X 1 + X 0 * X 2 + X 1 * X 2
  | 3 => X 0 ^ 2
  | 4 => X 0 * X 2 + X 1 * X 2

lemma fiveQuadricsBasis_def (k : Type*) [CommRing k] :
    fiveQuadricsBasis k = ![X 1 ^ 2 + X 0 * X 1 + X 0 * X 2, X 0 ^ 2 + X 1 * X 2,
      X 2 ^ 2 + X 0 * X 1 + X 0 * X 2 + X 1 * X 2, X 0 ^ 2, X 0 * X 2 + X 1 * X 2] := by
  ext j; fin_cases j <;> rfl

/-- Every generator of `fiveQuadricsBasis k` is homogeneous of degree `2`. -/
theorem isHomogeneous_fiveQuadricsBasis (k : Type*) [CommRing k] (j : Fin 5) :
    (fiveQuadricsBasis k j).IsHomogeneous 2 := by
  have hX : ∀ a b : Fin 3, ((X a : MvPolynomial (Fin 3) k) * X b).IsHomogeneous 2 := fun a b ↦ by
    simpa only [one_add_one_eq_two] using (isHomogeneous_X k a).mul (isHomogeneous_X k b)
  have hsq : ∀ a : Fin 3, ((X a : MvPolynomial (Fin 3) k) ^ 2).IsHomogeneous 2 := fun a ↦ by
    simpa only [one_mul, smul_eq_mul] using (isHomogeneous_X k a).pow 2
  fin_cases j
  · exact ((hsq 1).add (hX 0 1)).add (hX 0 2)
  · exact (hsq 0).add (hX 1 2)
  · exact (((hsq 2).add (hX 0 1)).add (hX 0 2)).add (hX 1 2)
  · exact hsq 0
  · exact (hX 0 2).add (hX 1 2)

private lemma ideal_fiveQuadricsBasis_le_idealOfVars_sq (k : Type*) [CommRing k] :
    Ideal.span (Set.range (fiveQuadricsBasis k)) ≤ idealOfVars (Fin 3) k ^ 2 := by
  rw [Ideal.span_le]
  rintro _ ⟨j, rfl⟩
  exact (mem_pow_idealOfVars_iff 2 _).mpr fun α hα ↦ by
    rw [Finsupp.degree_eq_weight_one]
    exact (isHomogeneous_fiveQuadricsBasis k j (mem_support_iff.mp hα)).ge

private lemma monomial_fin_three_eq_X_pow (k : Type*) [CommRing k] (α : Fin 3 →₀ ℕ) :
    monomial α (1 : k) =
      (X 0 : MvPolynomial (Fin 3) k) ^ α 0 * X 1 ^ α 1 * X 2 ^ α 2 := by
  have hα : α = Finsupp.single 0 (α 0) + Finsupp.single 1 (α 1) + Finsupp.single 2 (α 2) := by
    ext i; fin_cases i <;> simp
  conv_lhs => rw [hα]
  rw [X_pow_eq_monomial, X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul_monomial,
    monomial_mul_monomial, mul_one, mul_one]

private lemma sum_zsmul_mul_mem_sq {R : Type*} [CommRing R] {I : Ideal R} {g : Fin 5 → R}
    (hg : ∀ i, g i ∈ I) :
    ∀ l : List (ℤ × Fin 5 × Fin 5),
      (l.map fun p ↦ (p.1 : R) * (g p.2.1 * g p.2.2)).sum ∈ I ^ 2
  | [] => by simp
  | p :: l => by
    simp only [List.map_cons, List.sum_cons]
    exact (I ^ 2).add_mem
      ((I ^ 2).mul_mem_left _ (pow_two I ▸ Ideal.mul_mem_mul (hg p.2.1) (hg p.2.2)))
      (sum_zsmul_mul_mem_sq hg l)

private noncomputable def fiveQuadricsAux (k : Type*) [CommRing k] :
    Fin 5 → MvPolynomial (Fin 3) k
  | 0 => X 0 ^ 2
  | 1 => X 1 * X 2
  | 2 => X 0 * X 2
  | 3 => X 1 ^ 2 + X 0 * X 1
  | 4 => X 2 ^ 2 + X 0 * X 1

private lemma fiveQuadricsAux_mem (k : Type*) [CommRing k] (j : Fin 5) :
    fiveQuadricsAux k j ∈ Ideal.span (Set.range (fiveQuadricsBasis k)) := by
  let I := Ideal.span (Set.range (fiveQuadricsBasis k))
  have hf : ∀ i, fiveQuadricsBasis k i ∈ I := fun i ↦ Ideal.subset_span ⟨i, rfl⟩
  have h1 : fiveQuadricsAux k 1 ∈ I :=
    (show fiveQuadricsAux k 1 = fiveQuadricsBasis k 1 - fiveQuadricsBasis k 3 by
      simp [fiveQuadricsAux, fiveQuadricsBasis]) ▸ I.sub_mem (hf 1) (hf 3)
  have h2 : fiveQuadricsAux k 2 ∈ I :=
    (show fiveQuadricsAux k 2 = fiveQuadricsBasis k 4 - fiveQuadricsAux k 1 by
      simp [fiveQuadricsAux, fiveQuadricsBasis]) ▸ I.sub_mem (hf 4) h1
  fin_cases j
  · exact hf 3
  · exact h1
  · exact h2
  · exact (show fiveQuadricsAux k 3 = fiveQuadricsBasis k 0 - fiveQuadricsAux k 2 by
      simp only [fiveQuadricsAux, fiveQuadricsBasis]; ring) ▸ I.sub_mem (hf 0) h2
  · exact (show fiveQuadricsAux k 4 = fiveQuadricsBasis k 2 - fiveQuadricsBasis k 4 by
      simp only [fiveQuadricsAux, fiveQuadricsBasis]; ring) ▸ I.sub_mem (hf 2) (hf 4)

private lemma X_pow_deg_four_mem_fiveQuadrics_sq (k : Type*) [CommRing k] :
    ∀ {a b c : ℕ}, a + b + c = 4 →
      (X 0 : MvPolynomial (Fin 3) k) ^ a * X 1 ^ b * X 2 ^ c ∈
        Ideal.span (Set.range (fiveQuadricsBasis k)) ^ 2 := by
  have hg := fiveQuadricsAux_mem k
  have step : ∀ (a b c : ℕ) (l : List (ℤ × Fin 5 × Fin 5)),
      (X 0 : MvPolynomial (Fin 3) k) ^ a * X 1 ^ b * X 2 ^ c =
        (l.map fun p ↦ (p.1 : MvPolynomial (Fin 3) k) *
          (fiveQuadricsAux k p.2.1 * fiveQuadricsAux k p.2.2)).sum →
      (X 0 : MvPolynomial (Fin 3) k) ^ a * X 1 ^ b * X 2 ^ c ∈
        Ideal.span (Set.range (fiveQuadricsBasis k)) ^ 2 :=
    fun _ _ _ l h ↦ h ▸ sum_zsmul_mul_mem_sq hg l
  intro a b c habc
  have ha : a ≤ 4 := by omega
  have hb : b ≤ 4 := by omega
  interval_cases a <;> interval_cases b
  all_goals try (exfalso; omega)
  · obtain rfl : c = 4 := by omega
    exact step 0 0 4 [(-1, 0, 3), (1, 0, 4), (-2, 1, 2), (-1, 2, 2), (1, 4, 4)] (by
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, fiveQuadricsAux]
      push_cast; ring)
  · obtain rfl : c = 3 := by omega
    exact step 0 1 3 [(1, 0, 1), (1, 1, 4), (-1, 2, 3)] (by
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, fiveQuadricsAux]
      push_cast; ring)
  · obtain rfl : c = 2 := by omega
    exact step 0 2 2 [(1, 1, 1)] (by
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, fiveQuadricsAux]
      push_cast; ring)
  · obtain rfl : c = 1 := by omega
    exact step 0 3 1 [(1, 0, 1), (1, 1, 3), (-1, 2, 3)] (by
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, fiveQuadricsAux]
      push_cast; ring)
  · obtain rfl : c = 0 := by omega
    exact step 0 4 0
      [(1, 0, 3), (-1, 0, 4), (2, 1, 1), (2, 1, 2), (1, 2, 2), (1, 3, 3), (-2, 3, 4)] (by
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, fiveQuadricsAux]
      push_cast; ring)
  · obtain rfl : c = 3 := by omega
    exact step 1 0 3 [(-1, 0, 1), (1, 2, 4)] (by
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, fiveQuadricsAux]
      push_cast; ring)
  · obtain rfl : c = 2 := by omega
    exact step 1 1 2 [(1, 1, 2)] (by
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, fiveQuadricsAux]
      push_cast; ring)
  · obtain rfl : c = 1 := by omega
    exact step 1 2 1 [(-1, 0, 1), (1, 2, 3)] (by
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, fiveQuadricsAux]
      push_cast; ring)
  · obtain rfl : c = 0 := by omega
    exact step 1 3 0 [(-1, 0, 3), (1, 0, 4), (-1, 1, 1), (-1, 1, 2), (-1, 2, 2), (1, 3, 4)] (by
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, fiveQuadricsAux]
      push_cast; ring)
  · obtain rfl : c = 2 := by omega
    exact step 2 0 2 [(1, 2, 2)] (by
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, fiveQuadricsAux]
      push_cast; ring)
  · obtain rfl : c = 1 := by omega
    exact step 2 1 1 [(1, 0, 1)] (by
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, fiveQuadricsAux]
      push_cast; ring)
  · obtain rfl : c = 0 := by omega
    exact step 2 2 0 [(1, 0, 3), (-1, 0, 4), (1, 2, 2)] (by
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, fiveQuadricsAux]
      push_cast; ring)
  · obtain rfl : c = 1 := by omega
    exact step 3 0 1 [(1, 0, 2)] (by
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, fiveQuadricsAux]
      push_cast; ring)
  · obtain rfl : c = 0 := by omega
    exact step 3 1 0 [(1, 0, 4), (-1, 2, 2)] (by
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, fiveQuadricsAux]
      push_cast; ring)
  · obtain rfl : c = 0 := by omega
    exact step 4 0 0 [(1, 0, 0)] (by
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, fiveQuadricsAux]
      push_cast; ring)

/-- Over every commutative ring `k`, the square of the ideal generated by `fiveQuadricsBasis k`
equals `idealOfVars (Fin 3) k ^ 4`. -/
theorem fiveQuadricsBasis_pow_two_eq (k : Type*) [CommRing k] :
    Ideal.span (Set.range (fiveQuadricsBasis k)) ^ 2 = idealOfVars (Fin 3) k ^ 4 := by
  refine le_antisymm ?_ ?_
  · calc Ideal.span (Set.range (fiveQuadricsBasis k)) ^ 2
        ≤ (idealOfVars (Fin 3) k ^ 2) ^ 2 :=
          Ideal.pow_right_mono (ideal_fiveQuadricsBasis_le_idealOfVars_sq k) 2
      _ = idealOfVars (Fin 3) k ^ 4 := by rw [← pow_mul]
  · rw [pow_idealOfVars_eq_span, Ideal.span_le]
    rintro _ ⟨α, hα, rfl⟩
    have hsum : α 0 + α 1 + α 2 = 4 := by
      have hd : α.degree = 4 := hα
      rwa [Finsupp.degree_eq_sum, Fin.sum_univ_three] at hd
    dsimp only
    rw [monomial_fin_three_eq_X_pow]
    exact X_pow_deg_four_mem_fiveQuadrics_sq k hsum

/-- Over every commutative ring `k`, the cube of the ideal generated by `fiveQuadricsBasis k`
equals `idealOfVars (Fin 3) k ^ 6`. -/
theorem fiveQuadricsBasis_pow_three_eq (k : Type*) [CommRing k] :
    Ideal.span (Set.range (fiveQuadricsBasis k)) ^ 3 = idealOfVars (Fin 3) k ^ 6 := by
  let I := Ideal.span (Set.range (fiveQuadricsBasis k))
  refine le_antisymm ?_ ?_
  · calc I ^ 3
        ≤ (idealOfVars (Fin 3) k ^ 2) ^ 3 :=
          Ideal.pow_right_mono (ideal_fiveQuadricsBasis_le_idealOfVars_sq k) 3
      _ = idealOfVars (Fin 3) k ^ 6 := by rw [← pow_mul]
  · have hg0 : fiveQuadricsAux k 0 ∈ I := fiveQuadricsAux_mem k 0
    have hg1 : fiveQuadricsAux k 1 ∈ I := fiveQuadricsAux_mem k 1
    have hg2 : fiveQuadricsAux k 2 ∈ I := fiveQuadricsAux_mem k 2
    have hg3 : fiveQuadricsAux k 3 ∈ I := fiveQuadricsAux_mem k 3
    have hg4 : fiveQuadricsAux k 4 ∈ I := fiveQuadricsAux_mem k 4
    have hmul3 : ∀ {u v : MvPolynomial (Fin 3) k}, u ∈ I → v ∈ I ^ 2 → u * v ∈ I ^ 3 :=
      fun hu hv ↦ pow_succ' I 2 ▸ Ideal.mul_mem_mul hu hv
    have hdeg4 : ∀ {a b c : ℕ}, a + b + c = 4 →
        (X 0 : MvPolynomial (Fin 3) k) ^ a * X 1 ^ b * X 2 ^ c ∈ I ^ 2 :=
      X_pow_deg_four_mem_fiveQuadrics_sq k
    rw [pow_idealOfVars_eq_span, Ideal.span_le]
    rintro _ ⟨α, hα, rfl⟩
    have hsum : α 0 + α 1 + α 2 = 6 := by
      have hd : α.degree = 6 := hα
      rwa [Finsupp.degree_eq_sum, Fin.sum_univ_three] at hd
    dsimp only
    rw [monomial_fin_three_eq_X_pow]
    by_cases ha2 : 2 ≤ α 0
    · have hfac : (X 0 : MvPolynomial (Fin 3) k) ^ α 0 * X 1 ^ α 1 * X 2 ^ α 2 =
          fiveQuadricsAux k 0 * (X 0 ^ (α 0 - 2) * X 1 ^ α 1 * X 2 ^ α 2) := by
        simp only [fiveQuadricsAux]
        rw [← mul_assoc, ← mul_assoc, ← pow_add, show 2 + (α 0 - 2) = α 0 by omega]
      exact hfac ▸ hmul3 hg0 (hdeg4 (by omega))
    · by_cases hbc : 1 ≤ α 1 ∧ 1 ≤ α 2
      · have hfac : (X 0 : MvPolynomial (Fin 3) k) ^ α 0 * X 1 ^ α 1 * X 2 ^ α 2 =
            fiveQuadricsAux k 1 * (X 0 ^ α 0 * X 1 ^ (α 1 - 1) * X 2 ^ (α 2 - 1)) := by
          have hb : (X 1 : MvPolynomial (Fin 3) k) ^ α 1 = X 1 * X 1 ^ (α 1 - 1) := by
            rw [← pow_succ', show α 1 - 1 + 1 = α 1 by omega]
          have hc : (X 2 : MvPolynomial (Fin 3) k) ^ α 2 = X 2 * X 2 ^ (α 2 - 1) := by
            rw [← pow_succ', show α 2 - 1 + 1 = α 2 by omega]
          rw [hb, hc]; simp only [fiveQuadricsAux]; ring
        exact hfac ▸ hmul3 hg1 (hdeg4 (by omega))
      · by_cases hac : 1 ≤ α 0 ∧ 1 ≤ α 2
        · have hfac : (X 0 : MvPolynomial (Fin 3) k) ^ α 0 * X 1 ^ α 1 * X 2 ^ α 2 =
              fiveQuadricsAux k 2 * (X 0 ^ (α 0 - 1) * X 1 ^ α 1 * X 2 ^ (α 2 - 1)) := by
            have ha : (X 0 : MvPolynomial (Fin 3) k) ^ α 0 = X 0 * X 0 ^ (α 0 - 1) := by
              rw [← pow_succ', show α 0 - 1 + 1 = α 0 by omega]
            have hc : (X 2 : MvPolynomial (Fin 3) k) ^ α 2 = X 2 * X 2 ^ (α 2 - 1) := by
              rw [← pow_succ', show α 2 - 1 + 1 = α 2 by omega]
            rw [ha, hc]; simp only [fiveQuadricsAux]; ring
          exact hfac ▸ hmul3 hg2 (hdeg4 (by omega))
        · have htri : (α 0 = 0 ∧ α 1 = 0 ∧ α 2 = 6) ∨
              (α 0 = 1 ∧ α 1 = 5 ∧ α 2 = 0) ∨ (α 0 = 0 ∧ α 1 = 6 ∧ α 2 = 0) := by omega
          rcases htri with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
          · rw [h0, h1, h2]
            have hrem1 : (X 0 : MvPolynomial (Fin 3) k) ^ 1 * X 1 ^ 3 * X 2 ^ 0 +
                3 * (X 0 ^ 0 * X 1 ^ 2 * X 2 ^ 2) ∈ I ^ 2 :=
              (I ^ 2).add_mem (hdeg4 (by decide)) ((I ^ 2).mul_mem_left 3 (hdeg4 (by decide)))
            have hrem2 : (X 0 : MvPolynomial (Fin 3) k) ^ 0 * X 1 ^ 1 * X 2 ^ 3 ∈ I ^ 2 :=
              hdeg4 (by decide)
            have hid : (X 0 : MvPolynomial (Fin 3) k) ^ 0 * X 1 ^ 0 * X 2 ^ 6 =
                fiveQuadricsAux k 4 * (fiveQuadricsAux k 4 * fiveQuadricsAux k 4) -
                  fiveQuadricsAux k 0 *
                    ((X 0 ^ 1 * X 1 ^ 3 * X 2 ^ 0) + 3 * (X 0 ^ 0 * X 1 ^ 2 * X 2 ^ 2)) -
                  3 * (fiveQuadricsAux k 2 * (X 0 ^ 0 * X 1 ^ 1 * X 2 ^ 3)) := by
              simp only [fiveQuadricsAux]; ring
            exact hid ▸ (I ^ 3).sub_mem ((I ^ 3).sub_mem
              (hmul3 hg4 (pow_two I ▸ Ideal.mul_mem_mul hg4 hg4)) (hmul3 hg0 hrem1))
              ((I ^ 3).mul_mem_left 3 (hmul3 hg2 hrem2))
          · rw [h0, h1, h2]
            have hrem1 : (X 0 : MvPolynomial (Fin 3) k) ^ 1 * X 1 ^ 3 * X 2 ^ 0 +
                2 * (X 0 ^ 0 * X 1 ^ 4 * X 2 ^ 0) + (X 0 ^ 0 * X 1 ^ 2 * X 2 ^ 2) ∈ I ^ 2 :=
              (I ^ 2).add_mem
                ((I ^ 2).add_mem (hdeg4 (by decide)) ((I ^ 2).mul_mem_left 2 (hdeg4 (by decide))))
                (hdeg4 (by decide))
            have hrem2 : 2 * ((X 0 : MvPolynomial (Fin 3) k) ^ 1 * X 1 ^ 2 * X 2 ^ 1) +
                (X 0 ^ 0 * X 1 ^ 3 * X 2 ^ 1) ∈ I ^ 2 :=
              (I ^ 2).add_mem ((I ^ 2).mul_mem_left 2 (hdeg4 (by decide))) (hdeg4 (by decide))
            have hid : (X 0 : MvPolynomial (Fin 3) k) ^ 1 * X 1 ^ 5 * X 2 ^ 0 =
                fiveQuadricsAux k 4 * (fiveQuadricsAux k 3 * fiveQuadricsAux k 3) -
                  fiveQuadricsAux k 0 *
                    ((X 0 ^ 1 * X 1 ^ 3 * X 2 ^ 0) + 2 * (X 0 ^ 0 * X 1 ^ 4 * X 2 ^ 0) +
                      (X 0 ^ 0 * X 1 ^ 2 * X 2 ^ 2)) -
                  fiveQuadricsAux k 1 *
                    (2 * (X 0 ^ 1 * X 1 ^ 2 * X 2 ^ 1) + (X 0 ^ 0 * X 1 ^ 3 * X 2 ^ 1)) := by
              simp only [fiveQuadricsAux]; ring
            exact hid ▸ (I ^ 3).sub_mem ((I ^ 3).sub_mem
              (hmul3 hg4 (pow_two I ▸ Ideal.mul_mem_mul hg3 hg3)) (hmul3 hg0 hrem1))
              (hmul3 hg1 hrem2)
          · rw [h0, h1, h2]
            have hrem1 : 2 * ((X 0 : MvPolynomial (Fin 3) k) ^ 1 * X 1 ^ 3 * X 2 ^ 0) +
                3 * (X 0 ^ 0 * X 1 ^ 4 * X 2 ^ 0) +
                3 * (X 0 ^ 0 * X 1 ^ 2 * X 2 ^ 2) ∈ I ^ 2 :=
              (I ^ 2).add_mem ((I ^ 2).add_mem ((I ^ 2).mul_mem_left 2 (hdeg4 (by decide)))
                ((I ^ 2).mul_mem_left 3 (hdeg4 (by decide))))
                ((I ^ 2).mul_mem_left 3 (hdeg4 (by decide)))
            have hrem2 : 2 * ((X 0 : MvPolynomial (Fin 3) k) ^ 1 * X 1 ^ 2 * X 2 ^ 1) +
                (X 0 ^ 0 * X 1 ^ 3 * X 2 ^ 1) ∈ I ^ 2 :=
              (I ^ 2).add_mem ((I ^ 2).mul_mem_left 2 (hdeg4 (by decide))) (hdeg4 (by decide))
            have hid : (X 0 : MvPolynomial (Fin 3) k) ^ 0 * X 1 ^ 6 * X 2 ^ 0 =
                fiveQuadricsAux k 3 * (fiveQuadricsAux k 3 * fiveQuadricsAux k 3) -
                  3 * (fiveQuadricsAux k 4 * (fiveQuadricsAux k 3 * fiveQuadricsAux k 3)) +
                  fiveQuadricsAux k 0 *
                    (2 * (X 0 ^ 1 * X 1 ^ 3 * X 2 ^ 0) + 3 * (X 0 ^ 0 * X 1 ^ 4 * X 2 ^ 0) +
                      3 * (X 0 ^ 0 * X 1 ^ 2 * X 2 ^ 2)) +
                  3 * (fiveQuadricsAux k 1 *
                    (2 * (X 0 ^ 1 * X 1 ^ 2 * X 2 ^ 1) + (X 0 ^ 0 * X 1 ^ 3 * X 2 ^ 1))) := by
              simp only [fiveQuadricsAux]; ring
            exact hid ▸ (I ^ 3).add_mem ((I ^ 3).add_mem ((I ^ 3).sub_mem
              (hmul3 hg3 (pow_two I ▸ Ideal.mul_mem_mul hg3 hg3))
              ((I ^ 3).mul_mem_left 3 (hmul3 hg4 (pow_two I ▸ Ideal.mul_mem_mul hg3 hg3))))
              (hmul3 hg0 hrem1)) ((I ^ 3).mul_mem_left 3 (hmul3 hg1 hrem2))

/-- Over every commutative ring `k` and for every `2 ≤ s`, the `s`-th power of the ideal
generated by `fiveQuadricsBasis k` equals `idealOfVars (Fin 3) k ^ (2 * s)`. -/
theorem fiveQuadricsBasis_pow_eq (k : Type*) [CommRing k] :
    ∀ {s : ℕ}, 2 ≤ s →
      Ideal.span (Set.range (fiveQuadricsBasis k)) ^ s = idealOfVars (Fin 3) k ^ (2 * s)
  | 0, hs => by omega
  | 1, hs => by omega
  | 2, _ => fiveQuadricsBasis_pow_two_eq k
  | 3, _ => fiveQuadricsBasis_pow_three_eq k
  | s + 4, _ => by
    have ih := fiveQuadricsBasis_pow_eq k (s := s + 2) (by omega)
    rw [show s + 4 = (s + 2) + 2 from rfl, pow_add, ih, fiveQuadricsBasis_pow_two_eq k, ← pow_add,
      show 2 * (s + 2) + 4 = 2 * (s + 4) by omega]

/-- **Theorem 11 (`R_{3, 5, s}`, ideal equality)**: over every field `k` and for every `2 ≤ s`,
the `s`-th power of `genericQuadricIdeal k 3 5` coincides with the full Veronese power
`idealOfVars (Fin 3) (GenericQuadricField k 3 5) ^ (2 * s)`. -/
theorem genericQuadricIdeal_three_five_pow_eq (k : Type*) [Field k] {s : ℕ} (hs : 2 ≤ s) :
    genericQuadricIdeal k 3 5 ^ s =
      idealOfVars (Fin 3) (GenericQuadricField k 3 5) ^ (2 * s) := by
  have hle : genericQuadricIdeal k 3 5 ^ s ≤
      idealOfVars (Fin 3) (GenericQuadricField k 3 5) ^ (2 * s) := by
    rw [pow_mul]
    exact Ideal.pow_right_mono (isQuadraticIdeal_genericQuadricIdeal k 3 5).le_idealOfVars_sq s
  have hhom :
      (idealOfVars (Fin 3) (GenericQuadricField k 3 5) ^ (2 * s)).IsHomogeneous
        (homogeneousSubmodule (Fin 3) (GenericQuadricField k 3 5)) := by
    rw [pow_mul]
    exact isHomogeneous_ideal_pow (isHomogeneous_idealOfVars_sq (GenericQuadricField k 3 5) 3) s
  refine eq_of_le_of_quotientHilbertFun_eq hle hhom fun i ↦ ?_
  by_cases hi : i < 2 * s
  · have h1 := quotientHilbertFun_pow_of_le_idealOfVars_sq
      (isQuadraticIdeal_genericQuadricIdeal k 3 5).le_idealOfVars_sq hi
    have h2 := quotientHilbertFun_pow_of_le_idealOfVars_sq
      (le_rfl : idealOfVars (Fin 3) (GenericQuadricField k 3 5) ^ 2 ≤ _) hi
    rw [← pow_mul] at h2
    exact h1.trans h2.symm
  · have hge : 2 * s ≤ i := Nat.le_of_not_lt hi
    have hspec := quotientHilbertFun_genericQuadricIdeal_pow_le
      (isHomogeneous_fiveQuadricsBasis k) s i
    rw [fiveQuadricsBasis_pow_eq k hs,
      quotientHilbertFun_eq_zero_of_pow_idealOfVars_le le_rfl hge] at hspec
    rw [Nat.eq_zero_of_le_zero hspec,
      quotientHilbertFun_eq_zero_of_pow_idealOfVars_le le_rfl hge]

/-- **Theorem 11 (`R_{3, 5, s}`, tail vanishing)**: for every field `k` and `2 ≤ s`, the
high-degree Hilbert series tail `H_s` of `genericQuadricIdeal k 3 5` vanishes identically. -/
@[simp]
theorem hilbertSeriesTail_genericQuadricIdeal_three_five (k : Type*) [Field k] {s : ℕ}
    (hs : 2 ≤ s) :
    hilbertSeriesTail (GenericQuadricField k 3 5) 3 (genericQuadricIdeal k 3 5) s = 0 := by
  have := isArtinianRing_quotient_genericQuadricIdeal_of_le (k := k) (by decide : 3 ≤ 5)
  rw [hilbertSeriesTail_eq_iff (isHomogeneous_genericQuadricIdeal k 3 5) s 0]
  refine ⟨fun _ _ ↦ Polynomial.coeff_zero _, fun i hi ↦ ?_⟩
  rw [genericQuadricIdeal_three_five_pow_eq k hs,
    quotientHilbertFun_eq_zero_of_pow_idealOfVars_le le_rfl hi, Nat.cast_zero,
    Polynomial.coeff_zero]

/-- **Theorem 11 (`R_{3, 5, s}`, Hilbert series)**: over every field `k` and for every `2 ≤ s`,
the Hilbert series polynomial of `R_{3, 5, s}` is `∑_{i < 2s} Nat.choose (i + 2) 2 * X ^ i`. -/
theorem hilbertSeriesPoly_genericQuadricIdeal_three_five (k : Type*) [Field k] {s : ℕ}
    (hs : 2 ≤ s) :
    hilbertSeriesPoly (GenericQuadricField k 3 5) 3 (genericQuadricIdeal k 3 5 ^ s) =
      ∑ i ∈ Finset.range (2 * s),
        Polynomial.C (Nat.choose (i + 2) 2 : ℤ) * Polynomial.X ^ i := by
  have := isArtinianRing_quotient_genericQuadricIdeal_of_le (k := k) (by decide : 3 ≤ 5)
  have := isArtinianRing_quotient_pow (isHomogeneous_genericQuadricIdeal k 3 5) s
  rw [hilbertSeriesPoly_pow_eq_add_hilbertSeriesTail,
    hilbertSeriesTail_genericQuadricIdeal_three_five k hs, add_zero]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [quotientHilbertFun_pow_of_le_idealOfVars_sq
      (isQuadraticIdeal_genericQuadricIdeal k 3 5).le_idealOfVars_sq (Finset.mem_range.mp hi),
    ← quotientHilbertFun_bot (GenericQuadricField k 3 5) 3 i,
    quotientHilbertFun_bot_eq_choose _ (by decide : 1 ≤ 3) i,
    show i + 3 - 1 = i + 2 by omega, show 3 - 1 = 2 from rfl,
    Polynomial.C_mul_X_pow_eq_monomial]

/-- **Theorem 11 (`R_{3, 5, s}`, Hilbert coefficients)**: over every field `k`, the Hilbert
coefficients of `genericQuadricIdeal k 3 5` are `(e_0, e_1, e_2, e_3) = (8, 4, 0, 0)`. -/
theorem idealHilbertCoeff_genericQuadricIdeal_three_five (k : Type*) [Field k] :
    idealHilbertCoeff (GenericQuadricField k 3 5) 3 (genericQuadricIdeal k 3 5) 0 = 8 ∧
      idealHilbertCoeff (GenericQuadricField k 3 5) 3 (genericQuadricIdeal k 3 5) 1 = 4 ∧
      idealHilbertCoeff (GenericQuadricField k 3 5) 3 (genericQuadricIdeal k 3 5) 2 = 0 ∧
      idealHilbertCoeff (GenericQuadricField k 3 5) 3 (genericQuadricIdeal k 3 5) 3 = 0 := by
  have := isArtinianRing_quotient_genericQuadricIdeal_of_le (k := k) (by decide : 3 ≤ 5)
  let e : ℕ → ℤ := fun i ↦ match i with | 0 => 8 | 1 => 4 | _ => 0
  have hev : ∃ s₀ ≥ 1, ∀ s ≥ s₀,
      (Module.finrank (GenericQuadricField k 3 5)
        (MvPolynomial (Fin 3) (GenericQuadricField k 3 5) ⧸
          genericQuadricIdeal k 3 5 ^ s) : ℤ) =
        ∑ i ∈ Finset.range (3 + 1),
          (-1 : ℤ) ^ i * e i * (Nat.choose (s + 3 - i - 1) (3 - i) : ℤ) := by
    refine ⟨2, by decide, fun s hs ↦ ?_⟩
    rw [genericQuadricIdeal_three_five_pow_eq k hs, pow_mul,
      finrank_quotient_idealOfVars_sq_pow _ 3 (by omega : 1 ≤ s),
      show 3 + 2 * s - 1 = 2 * s - 1 + 3 by omega,
      choose_two_mul_sub_one_add_three (by omega : 1 ≤ s)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, e]
    rw [show s + 3 - 0 - 1 = s + 2 by omega, show s + 3 - 1 - 1 = s + 1 by omega]
    ring
  have hcoeff := fun {i : ℕ} (hi : i ≤ 3) ↦
    idealHilbertCoeff_eq_of_eventually_finrank_eq
      (isHomogeneous_genericQuadricIdeal k 3 5) hev hi
  exact ⟨hcoeff (by decide), hcoeff (by decide), hcoeff (by decide), hcoeff (by decide)⟩

/-- All Hilbert coefficients `e_i` (`i ≤ 3`) of `genericQuadricIdeal k 3 5` are nonnegative. -/
theorem idealHilbertCoeff_genericQuadricIdeal_three_five_nonneg (k : Type*) [Field k] {i : ℕ}
    (hi : i ≤ 3) :
    0 ≤ idealHilbertCoeff (GenericQuadricField k 3 5) 3 (genericQuadricIdeal k 3 5) i := by
  obtain ⟨h0, h1, h2, h3⟩ := idealHilbertCoeff_genericQuadricIdeal_three_five k
  interval_cases i <;> omega

private lemma coeff_sum_range_C_mul_X_pow (M : ℕ) (c : ℕ → ℤ) (i : ℕ) :
    (∑ m ∈ Finset.range M, Polynomial.C (c m) * Polynomial.X ^ m).coeff i =
      if i < M then c i else 0 := by
  simp_rw [Polynomial.C_mul_X_pow_eq_monomial]
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_monomial, Finsupp.single_apply]
  split_ifs with hi
  · rw [Finset.sum_eq_single i (fun m _ hmi ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hmi)
      (fun hnot ↦ False.elim (hnot (Finset.mem_range.mpr hi))),
      ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
  · exact Finset.sum_eq_zero fun m hm ↦
      ite_eq_right_iff.mpr (by have := Finset.mem_range.mp hm; omega)

/-- Refutation of the `C(2i + 2, 2)` misprint in `main.tex` line 185: for every field `k` and
every `2 ≤ s`, comparing degree-`1` coefficients gives `C(3, 2) = 3 ≠ 6 = C(4, 2)`. -/
theorem not_hilbertSeriesPoly_three_five_paper_raw (k : Type*) [Field k] {s : ℕ} (hs : 2 ≤ s) :
    hilbertSeriesPoly (GenericQuadricField k 3 5) 3 (genericQuadricIdeal k 3 5 ^ s) ≠
      ∑ i ∈ Finset.range (2 * s),
        Polynomial.C (Nat.choose (2 * i + 2) 2 : ℤ) * Polynomial.X ^ i := by
  intro heq
  rw [hilbertSeriesPoly_genericQuadricIdeal_three_five k hs] at heq
  have hc := congrArg (fun P : Polynomial ℤ ↦ P.coeff 1) heq
  rw [coeff_sum_range_C_mul_X_pow, coeff_sum_range_C_mul_X_pow,
    ite_eq_left_iff.mpr (by omega), ite_eq_left_iff.mpr (by omega)] at hc
  norm_num [show (Nat.choose (1 + 2) 2 : ℤ) = 3 by decide,
    show (Nat.choose (2 * 1 + 2) 2 : ℤ) = 6 by decide] at hc

end FiveQuadricsBasis

/-! ### 2. Fröberg's witness in `char k ≠ 2` and characteristic-`2` sharpness -/

section FrobergWitness

/-- Fröberg's explicit 5-quadric ideal `(x^2, y^2, z^2, xy + xz + yz, xz + 2yz)` from the proof of
Theorem 11 (`main.tex` line 190). -/
noncomputable def frobergFiveQuadrics (k : Type*) [CommRing k] : Fin 5 → MvPolynomial (Fin 3) k
  | 0 => X 0 ^ 2
  | 1 => X 1 ^ 2
  | 2 => X 2 ^ 2
  | 3 => X 0 * X 1 + X 0 * X 2 + X 1 * X 2
  | 4 => X 0 * X 2 + 2 * (X 1 * X 2)

lemma frobergFiveQuadrics_def (k : Type*) [CommRing k] :
    frobergFiveQuadrics k = ![X 0 ^ 2, X 1 ^ 2, X 2 ^ 2,
      X 0 * X 1 + X 0 * X 2 + X 1 * X 2, X 0 * X 2 + 2 * (X 1 * X 2)] := by
  ext j; fin_cases j <;> rfl

/-- Every generator of `frobergFiveQuadrics k` is homogeneous of degree `2`. -/
theorem isHomogeneous_frobergFiveQuadrics (k : Type*) [CommRing k] (j : Fin 5) :
    (frobergFiveQuadrics k j).IsHomogeneous 2 := by
  have hX : ∀ a b : Fin 3, ((X a : MvPolynomial (Fin 3) k) * X b).IsHomogeneous 2 := fun a b ↦ by
    simpa only [one_add_one_eq_two] using (isHomogeneous_X k a).mul (isHomogeneous_X k b)
  have hsq : ∀ a : Fin 3, ((X a : MvPolynomial (Fin 3) k) ^ 2).IsHomogeneous 2 := fun a ↦ by
    simpa only [one_mul, smul_eq_mul] using (isHomogeneous_X k a).pow 2
  fin_cases j
  · exact hsq 0
  · exact hsq 1
  · exact hsq 2
  · exact ((hX 0 1).add (hX 0 2)).add (hX 1 2)
  · have h2c : (C (2 : k) : MvPolynomial (Fin 3) k).IsHomogeneous 0 :=
      isHomogeneous_C (Fin 3) (2 : k)
    have h2mul : ((2 : MvPolynomial (Fin 3) k) * (X 1 * X 2)).IsHomogeneous 2 := by
      simpa only [map_ofNat, zero_add] using h2c.mul (hX 1 2)
    exact (hX 0 2).add h2mul

private lemma ideal_frobergFiveQuadrics_le_idealOfVars_sq (k : Type*) [CommRing k] :
    Ideal.span (Set.range (frobergFiveQuadrics k)) ≤ idealOfVars (Fin 3) k ^ 2 := by
  rw [Ideal.span_le]
  rintro _ ⟨j, rfl⟩
  exact (mem_pow_idealOfVars_iff 2 _).mpr fun α hα ↦ by
    rw [Finsupp.degree_eq_weight_one]
    exact (isHomogeneous_frobergFiveQuadrics k j (mem_support_iff.mp hα)).ge

private lemma X_pow_deg_four_mem_frobergFiveQuadrics_sq (k : Type*) [Field k] (h2 : (2 : k) ≠ 0) :
    ∀ {a b c : ℕ}, a + b + c = 4 →
      (X 0 : MvPolynomial (Fin 3) k) ^ a * X 1 ^ b * X 2 ^ c ∈
        Ideal.span (Set.range (frobergFiveQuadrics k)) ^ 2 := by
  let I := Ideal.span (Set.range (frobergFiveQuadrics k))
  have hf : ∀ i, frobergFiveQuadrics k i ∈ I := fun i ↦ Ideal.subset_span ⟨i, rfl⟩
  have h4_ne : (4 : k) ≠ 0 := by
    rw [show (4 : k) = 2 * 2 by ring]
    exact mul_ne_zero h2 h2
  have step1 : ∀ (a b c : ℕ) (l : List (ℤ × Fin 5 × Fin 5)),
      (X 0 : MvPolynomial (Fin 3) k) ^ a * X 1 ^ b * X 2 ^ c =
        (l.map fun p ↦ (p.1 : MvPolynomial (Fin 3) k) *
          (frobergFiveQuadrics k p.2.1 * frobergFiveQuadrics k p.2.2)).sum →
      (X 0 : MvPolynomial (Fin 3) k) ^ a * X 1 ^ b * X 2 ^ c ∈ I ^ 2 :=
    fun _ _ _ l h ↦ h ▸ sum_zsmul_mul_mem_sq hf l
  have step4 : ∀ (a b c : ℕ) (l : List (ℤ × Fin 5 × Fin 5)),
      4 * ((X 0 : MvPolynomial (Fin 3) k) ^ a * X 1 ^ b * X 2 ^ c) =
        (l.map fun p ↦ (p.1 : MvPolynomial (Fin 3) k) *
          (frobergFiveQuadrics k p.2.1 * frobergFiveQuadrics k p.2.2)).sum →
      (X 0 : MvPolynomial (Fin 3) k) ^ a * X 1 ^ b * X 2 ^ c ∈ I ^ 2 := fun a b c l h ↦ by
    have heq : (X 0 : MvPolynomial (Fin 3) k) ^ a * X 1 ^ b * X 2 ^ c =
        C (4 : k)⁻¹ * (4 * (X 0 ^ a * X 1 ^ b * X 2 ^ c)) := by
      rw [← mul_assoc, show C (4 : k)⁻¹ * (4 : MvPolynomial (Fin 3) k) = 1 by
        rw [← map_ofNat C 4, ← map_mul, inv_mul_cancel₀ h4_ne, map_one], one_mul]
    rw [heq, h]
    exact (I ^ 2).mul_mem_left _ (sum_zsmul_mul_mem_sq hf l)
  intro a b c habc
  have ha : a ≤ 4 := by omega
  have hb : b ≤ 4 := by omega
  interval_cases a <;> interval_cases b
  all_goals try (exfalso; omega)
  · obtain rfl : c = 4 := by omega
    exact step1 0 0 4 [(1, 2, 2)] (by
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, frobergFiveQuadrics]
      push_cast; ring)
  · obtain rfl : c = 3 := by omega
    exact step4 0 1 3 [(-1, 0, 2), (-4, 1, 2), (-4, 2, 3), (4, 2, 4), (1, 4, 4)] (by
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, frobergFiveQuadrics]
      push_cast; ring)
  · obtain rfl : c = 2 := by omega
    exact step1 0 2 2 [(1, 1, 2)] (by
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, frobergFiveQuadrics]
      push_cast; ring)
  · obtain rfl : c = 1 := by omega
    exact step4 0 3 1 [(-1, 0, 1), (-1, 1, 2), (2, 1, 4), (1, 3, 3), (-2, 3, 4), (1, 4, 4)] (by
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, frobergFiveQuadrics]
      push_cast; ring)
  · obtain rfl : c = 0 := by omega
    exact step1 0 4 0 [(1, 1, 1)] (by
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, frobergFiveQuadrics]
      push_cast; ring)
  · obtain rfl : c = 3 := by omega
    exact step4 1 0 3 [(2, 0, 2), (8, 1, 2), (8, 2, 3), (-4, 2, 4), (-2, 4, 4)] (by
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, frobergFiveQuadrics]
      push_cast; ring)
  · obtain rfl : c = 2 := by omega
    exact step4 1 1 2 [(-1, 0, 2), (-4, 1, 2), (1, 4, 4)] (by
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, frobergFiveQuadrics]
      push_cast; ring)
  · obtain rfl : c = 1 := by omega
    exact step4 1 2 1 [(2, 0, 1), (2, 1, 2), (-2, 3, 3), (4, 3, 4), (-2, 4, 4)] (by
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, frobergFiveQuadrics]
      push_cast; ring)
  · obtain rfl : c = 0 := by omega
    exact step4 1 3 0
      [(-1, 0, 1), (-1, 1, 2), (4, 1, 3), (-2, 1, 4), (1, 3, 3), (-2, 3, 4), (1, 4, 4)] (by
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, frobergFiveQuadrics]
      push_cast; ring)
  · obtain rfl : c = 2 := by omega
    exact step1 2 0 2 [(1, 0, 2)] (by
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, frobergFiveQuadrics]
      push_cast; ring)
  · obtain rfl : c = 1 := by omega
    exact step4 2 1 1 [(-4, 0, 1), (-1, 0, 2), (4, 3, 3), (-4, 3, 4), (1, 4, 4)] (by
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, frobergFiveQuadrics]
      push_cast; ring)
  · obtain rfl : c = 0 := by omega
    exact step1 2 2 0 [(1, 0, 1)] (by
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, frobergFiveQuadrics]
      push_cast; ring)
  · obtain rfl : c = 1 := by omega
    exact step4 3 0 1 [(8, 0, 1), (2, 0, 2), (4, 0, 4), (-8, 3, 3), (8, 3, 4), (-2, 4, 4)] (by
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, frobergFiveQuadrics]
      push_cast; ring)
  · obtain rfl : c = 0 := by omega
    exact step4 3 1 0
      [(-4, 0, 1), (-1, 0, 2), (4, 0, 3), (-4, 0, 4), (4, 3, 3), (-4, 3, 4), (1, 4, 4)] (by
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, frobergFiveQuadrics]
      push_cast; ring)
  · obtain rfl : c = 0 := by omega
    exact step1 4 0 0 [(1, 0, 0)] (by
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, frobergFiveQuadrics]
      push_cast; ring)

/-- When `(2 : k) ≠ 0`, `frobergFiveQuadrics k` satisfies `I ^ 2 = idealOfVars (Fin 3) k ^ 4`. -/
theorem frobergFiveQuadrics_pow_two_eq (k : Type*) [Field k] (h2 : (2 : k) ≠ 0) :
    Ideal.span (Set.range (frobergFiveQuadrics k)) ^ 2 = idealOfVars (Fin 3) k ^ 4 := by
  refine le_antisymm ?_ ?_
  · calc Ideal.span (Set.range (frobergFiveQuadrics k)) ^ 2
        ≤ (idealOfVars (Fin 3) k ^ 2) ^ 2 :=
          Ideal.pow_right_mono (ideal_frobergFiveQuadrics_le_idealOfVars_sq k) 2
      _ = idealOfVars (Fin 3) k ^ 4 := by rw [← pow_mul]
  · rw [pow_idealOfVars_eq_span, Ideal.span_le]
    rintro _ ⟨α, hα, rfl⟩
    have hsum : α 0 + α 1 + α 2 = 4 := by
      have hd : α.degree = 4 := hα
      rwa [Finsupp.degree_eq_sum, Fin.sum_univ_three] at hd
    dsimp only
    rw [monomial_fin_three_eq_X_pow]
    exact X_pow_deg_four_mem_frobergFiveQuadrics_sq k h2 hsum

/-- When `(2 : k) ≠ 0`, `frobergFiveQuadrics k` satisfies `I ^ 3 = idealOfVars (Fin 3) k ^ 6`. -/
theorem frobergFiveQuadrics_pow_three_eq (k : Type*) [Field k] (h2 : (2 : k) ≠ 0) :
    Ideal.span (Set.range (frobergFiveQuadrics k)) ^ 3 = idealOfVars (Fin 3) k ^ 6 := by
  let I := Ideal.span (Set.range (frobergFiveQuadrics k))
  refine le_antisymm ?_ ?_
  · calc I ^ 3
        ≤ (idealOfVars (Fin 3) k ^ 2) ^ 3 :=
          Ideal.pow_right_mono (ideal_frobergFiveQuadrics_le_idealOfVars_sq k) 3
      _ = idealOfVars (Fin 3) k ^ 6 := by rw [← pow_mul]
  · have hmul3 : ∀ {u v : MvPolynomial (Fin 3) k}, u ∈ I → v ∈ I ^ 2 → u * v ∈ I ^ 3 :=
      fun hu hv ↦ pow_succ' I 2 ▸ Ideal.mul_mem_mul hu hv
    have hf0 : (X 0 : MvPolynomial (Fin 3) k) ^ 2 ∈ I := Ideal.subset_span ⟨0, rfl⟩
    have hf1 : (X 1 : MvPolynomial (Fin 3) k) ^ 2 ∈ I := Ideal.subset_span ⟨1, rfl⟩
    have hf2 : (X 2 : MvPolynomial (Fin 3) k) ^ 2 ∈ I := Ideal.subset_span ⟨2, rfl⟩
    have hdeg4 : ∀ {a b c : ℕ}, a + b + c = 4 →
        (X 0 : MvPolynomial (Fin 3) k) ^ a * X 1 ^ b * X 2 ^ c ∈ I ^ 2 :=
      X_pow_deg_four_mem_frobergFiveQuadrics_sq k h2
    rw [pow_idealOfVars_eq_span, Ideal.span_le]
    rintro _ ⟨α, hα, rfl⟩
    have hsum : α 0 + α 1 + α 2 = 6 := by
      have hd : α.degree = 6 := hα
      rwa [Finsupp.degree_eq_sum, Fin.sum_univ_three] at hd
    dsimp only
    rw [monomial_fin_three_eq_X_pow]
    by_cases ha : 2 ≤ α 0
    · have hfac : (X 0 : MvPolynomial (Fin 3) k) ^ α 0 * X 1 ^ α 1 * X 2 ^ α 2 =
          X 0 ^ 2 * (X 0 ^ (α 0 - 2) * X 1 ^ α 1 * X 2 ^ α 2) := by
        rw [← mul_assoc, ← mul_assoc, ← pow_add, show 2 + (α 0 - 2) = α 0 by omega]
      exact hfac ▸ hmul3 hf0 (hdeg4 (by omega))
    · by_cases hb : 2 ≤ α 1
      · have hfac : (X 0 : MvPolynomial (Fin 3) k) ^ α 0 * X 1 ^ α 1 * X 2 ^ α 2 =
            X 1 ^ 2 * (X 0 ^ α 0 * X 1 ^ (α 1 - 2) * X 2 ^ α 2) := by
          have hb' : (X 1 : MvPolynomial (Fin 3) k) ^ α 1 = X 1 ^ 2 * X 1 ^ (α 1 - 2) := by
            rw [← pow_add, show 2 + (α 1 - 2) = α 1 by omega]
          rw [hb']; ring
        exact hfac ▸ hmul3 hf1 (hdeg4 (by omega))
      · have hc : 2 ≤ α 2 := by omega
        have hfac : (X 0 : MvPolynomial (Fin 3) k) ^ α 0 * X 1 ^ α 1 * X 2 ^ α 2 =
            X 2 ^ 2 * (X 0 ^ α 0 * X 1 ^ α 1 * X 2 ^ (α 2 - 2)) := by
          have hc' : (X 2 : MvPolynomial (Fin 3) k) ^ α 2 = X 2 ^ 2 * X 2 ^ (α 2 - 2) := by
            rw [← pow_add, show 2 + (α 2 - 2) = α 2 by omega]
          rw [hc']; ring
        exact hfac ▸ hmul3 hf2 (hdeg4 (by omega))

/-- When `(2 : k) ≠ 0`, `frobergFiveQuadrics k` satisfies `I ^ 4 = idealOfVars (Fin 3) k ^ 8`. -/
theorem frobergFiveQuadrics_pow_four_eq (k : Type*) [Field k] (h2 : (2 : k) ≠ 0) :
    Ideal.span (Set.range (frobergFiveQuadrics k)) ^ 4 = idealOfVars (Fin 3) k ^ 8 := by
  rw [show (4 : ℕ) = 2 + 2 from rfl, pow_add, frobergFiveQuadrics_pow_two_eq k h2, ← pow_add]

/-- When `(2 : k) ≠ 0`, `frobergFiveQuadrics k` satisfies `I ^ 5 = idealOfVars (Fin 3) k ^ 10`. -/
theorem frobergFiveQuadrics_pow_five_eq (k : Type*) [Field k] (h2 : (2 : k) ≠ 0) :
    Ideal.span (Set.range (frobergFiveQuadrics k)) ^ 5 = idealOfVars (Fin 3) k ^ 10 := by
  calc Ideal.span (Set.range (frobergFiveQuadrics k)) ^ 5
      = Ideal.span (Set.range (frobergFiveQuadrics k)) ^ (3 + 2) := rfl
    _ = Ideal.span (Set.range (frobergFiveQuadrics k)) ^ 3 *
          Ideal.span (Set.range (frobergFiveQuadrics k)) ^ 2 := pow_add _ 3 2
    _ = idealOfVars (Fin 3) k ^ 6 * idealOfVars (Fin 3) k ^ 4 := by
        rw [frobergFiveQuadrics_pow_three_eq k h2, frobergFiveQuadrics_pow_two_eq k h2]
    _ = idealOfVars (Fin 3) k ^ 10 := by rw [← pow_add]

/-- Frobenius/chicken-McNugget decomposition used in Fröberg's proof (`main.tex` line 191): every
`s ≥ 3` can be written as `s = 3 * a + 4 * b + 5 * c`. -/
theorem exists_add_three_four_five_of_ge_three :
    ∀ {s : ℕ}, 3 ≤ s → ∃ a b c : ℕ, s = 3 * a + 4 * b + 5 * c
  | 0, hs => by omega
  | 1, hs => by omega
  | 2, hs => by omega
  | 3, _ => ⟨1, 0, 0, rfl⟩
  | 4, _ => ⟨0, 1, 0, rfl⟩
  | 5, _ => ⟨0, 0, 1, rfl⟩
  | s + 6, _ => by
    obtain ⟨a, b, c, h⟩ := exists_add_three_four_five_of_ge_three (s := s + 3) (by omega)
    exact ⟨a + 1, b, c, by omega⟩

/-- Faithful reproduction of Fröberg's proof of Theorem 11 for `3 ≤ s` when `(2 : k) ≠ 0`,
deriving `I ^ s = idealOfVars (Fin 3) k ^ (2 * s)` via `s = 3 * a + 4 * b + 5 * c`. -/
theorem frobergFiveQuadrics_pow_eq_of_ge_three (k : Type*) [Field k] (h2 : (2 : k) ≠ 0) {s : ℕ}
    (hs : 3 ≤ s) :
    Ideal.span (Set.range (frobergFiveQuadrics k)) ^ s = idealOfVars (Fin 3) k ^ (2 * s) := by
  obtain ⟨a, b, c, rfl⟩ := exists_add_three_four_five_of_ge_three hs
  let I := Ideal.span (Set.range (frobergFiveQuadrics k))
  let m := idealOfVars (Fin 3) k
  calc I ^ (3 * a + 4 * b + 5 * c)
      = (I ^ 3) ^ a * (I ^ 4) ^ b * (I ^ 5) ^ c := by simp only [pow_add, pow_mul]
    _ = (m ^ 6) ^ a * (m ^ 8) ^ b * (m ^ 10) ^ c := by
        rw [frobergFiveQuadrics_pow_three_eq k h2, frobergFiveQuadrics_pow_four_eq k h2,
          frobergFiveQuadrics_pow_five_eq k h2]
    _ = m ^ (2 * (3 * a + 4 * b + 5 * c)) := by
        simp only [← pow_mul, ← pow_add]; congr 1; omega

/-- Complete stabilization of `frobergFiveQuadrics k` for all `2 ≤ s` whenever `(2 : k) ≠ 0`. -/
theorem frobergFiveQuadrics_pow_eq (k : Type*) [Field k] (h2 : (2 : k) ≠ 0) {s : ℕ} (hs : 2 ≤ s) :
    Ideal.span (Set.range (frobergFiveQuadrics k)) ^ s = idealOfVars (Fin 3) k ^ (2 * s) := by
  rcases eq_or_lt_of_le hs with rfl | h3
  · exact frobergFiveQuadrics_pow_two_eq k h2
  · exact frobergFiveQuadrics_pow_eq_of_ge_three k h2 h3

private lemma support_mul_X_sq_le {k : Type*} [CommRing k] {p : MvPolynomial (Fin 2) k}
    {j : Fin 2} {α : Fin 2 →₀ ℕ} (hα : α ∈ (p * X j ^ 2).support) :
    ∃ δ ∈ p.support, α = δ + Finsupp.single j 2 := by
  have h1 : α ∈ (p * monomial (Finsupp.single j 2) (1 : k)).support := by
    simpa only [X_pow_eq_monomial] using hα
  obtain ⟨δ, hδ, γ, hγ, hsum⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ h1)
  have hγj : γ = Finsupp.single j 2 :=
    Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hγ)
  exact ⟨δ, hδ, (hγj ▸ hsum).symm⟩

/-- Sharpness of `(2 : k) ≠ 0` for Fröberg's witness: over any field `k` of characteristic `2`,
the monomial `X 1 ^ (2 * s - 1) * X 2 ∈ idealOfVars (Fin 3) k ^ (2 * s)` does not lie in
`Ideal.span (Set.range (frobergFiveQuadrics k)) ^ s` for any `1 ≤ s`. -/
theorem not_frobergFiveQuadrics_pow_eq_of_two_eq_zero (k : Type*) [Field k] (h2 : (2 : k) = 0)
    {s : ℕ} (hs : 1 ≤ s) :
    Ideal.span (Set.range (frobergFiveQuadrics k)) ^ s ≠ idealOfVars (Fin 3) k ^ (2 * s) := by
  classical
  let φ : MvPolynomial (Fin 3) k →+* MvPolynomial (Fin 2) k :=
    (aeval ![X 0, X 1, X 0]).toRingHom
  let J : Ideal (MvPolynomial (Fin 2) k) :=
    Ideal.span {(X 0 : MvPolynomial (Fin 2) k) ^ 2, X 1 ^ 2}
  have hmem_J : ∀ t : ℕ, ∀ p ∈ J ^ t, ∀ α ∈ p.support, t ≤ α 0 / 2 + α 1 / 2 := by
    intro t
    induction t with
    | zero => intro _ _ _ _; exact Nat.zero_le _
    | succ t ih =>
      intro p hp
      rw [pow_succ] at hp
      refine Submodule.mul_induction_on hp ?_ ?_
      · intro a ha b hb α hα
        rw [Ideal.mem_span_pair] at hb
        obtain ⟨u, v, rfl⟩ := hb
        have hsub : (a * (u * X 0 ^ 2 + v * X 1 ^ 2)).support ⊆
            (a * u * X 0 ^ 2).support ∪ (a * v * X 1 ^ 2).support := by
          rw [mul_add, ← mul_assoc, ← mul_assoc]; exact MvPolynomial.support_add
        rcases Finset.mem_union.mp (hsub hα) with h0 | h1
        · obtain ⟨β, hβ, rfl⟩ := support_mul_X_sq_le h0
          obtain ⟨δ, hδ, ε, _, hβε⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hβ)
          have ihδ := ih a ha δ hδ
          rw [← hβε]
          simp only [Finsupp.add_apply, Finsupp.single_apply, Fin.reduceEq, ↓reduceIte]
          omega
        · obtain ⟨β, hβ, rfl⟩ := support_mul_X_sq_le h1
          obtain ⟨δ, hδ, ε, _, hβε⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hβ)
          have ihδ := ih a ha δ hδ
          rw [← hβε]
          simp only [Finsupp.add_apply, Finsupp.single_apply, Fin.reduceEq, ↓reduceIte]
          omega
      · intro x y hx hy α hα
        rcases Finset.mem_union.mp (MvPolynomial.support_add hα) with hx' | hy'
        · exact hx α hx'
        · exact hy α hy'
  have hI_le : Ideal.span (Set.range (frobergFiveQuadrics k)) ≤ J.comap φ := by
    rw [Ideal.span_le]
    rintro _ ⟨j, rfl⟩
    rw [SetLike.mem_coe, Ideal.mem_comap]
    have hX0 : (X 0 : MvPolynomial (Fin 2) k) ^ 2 ∈ J := Ideal.subset_span (Set.mem_insert _ _)
    have hX1 : (X 1 : MvPolynomial (Fin 2) k) ^ 2 ∈ J :=
      Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    fin_cases j <;> simp only [frobergFiveQuadrics, φ, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, map_add, map_mul, map_pow, map_ofNat, aeval_X, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    · exact hX0
    · exact hX1
    · exact hX0
    · have heq : (X 0 : MvPolynomial (Fin 2) k) * X 1 + X 0 * X 0 + X 1 * X 0 = X 0 ^ 2 := by
        calc (X 0 : MvPolynomial (Fin 2) k) * X 1 + X 0 * X 0 + X 1 * X 0
            = X 0 ^ 2 + C (2 : k) * (X 0 * X 1) := by simp only [map_ofNat]; ring
          _ = X 0 ^ 2 := by rw [h2, map_zero, zero_mul, add_zero]
      exact heq ▸ hX0
    · have heq : (X 0 : MvPolynomial (Fin 2) k) * X 0 + 2 * (X 1 * X 0) = X 0 ^ 2 := by
        calc (X 0 : MvPolynomial (Fin 2) k) * X 0 + 2 * (X 1 * X 0)
            = X 0 ^ 2 + C (2 : k) * (X 0 * X 1) := by simp only [map_ofNat]; ring
          _ = X 0 ^ 2 := by rw [h2, map_zero, zero_mul, add_zero]
      exact heq ▸ hX0
  have hpow_le : ∀ t : ℕ, Ideal.span (Set.range (frobergFiveQuadrics k)) ^ t ≤ (J ^ t).comap φ := by
    intro t
    induction t with
    | zero => simp only [pow_zero, Ideal.one_eq_top, Ideal.comap_top, le_rfl]
    | succ t ih =>
      rw [pow_succ, pow_succ]
      refine Ideal.mul_le.mpr fun a ha b hb ↦ ?_
      change φ (a * b) ∈ J ^ t * J
      rw [map_mul]
      exact Ideal.mul_mem_mul (ih ha) (hI_le hb)
  intro heq
  let w : MvPolynomial (Fin 3) k := X 1 ^ (2 * s - 1) * X 2
  have hw_m : w ∈ idealOfVars (Fin 3) k ^ (2 * s) := by
    have heq_m : w = monomial (Finsupp.single 1 (2 * s - 1) + Finsupp.single 2 1) 1 := by
      have hw' : w = monomial (Finsupp.single (1 : Fin 3) (2 * s - 1)) (1 : k) *
          monomial (Finsupp.single 2 1) 1 := by
        rw [← X_pow_eq_monomial]; rfl
      rw [hw', monomial_mul_monomial, mul_one]
    rw [heq_m]
    refine (monomial_mem_pow_idealOfVars_iff (2 * s) _ one_ne_zero).mpr ?_
    rw [Finsupp.degree_eq_sum, Fin.sum_univ_three]
    simp only [Finsupp.add_apply, Finsupp.single_apply, Fin.reduceEq, ↓reduceIte]
    omega
  have hw_J : φ w ∈ J ^ s := hpow_le s (heq ▸ hw_m)
  have hφw : φ w = monomial (Finsupp.single 0 1 + Finsupp.single 1 (2 * s - 1)) (1 : k) := by
    simp only [w, φ, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul, map_pow, aeval_X,
      Matrix.cons_val_one, Matrix.cons_val, Matrix.cons_val_zero]
    rw [X_pow_eq_monomial, X, monomial_mul_monomial, mul_one, add_comm]
  have hsupp : Finsupp.single (0 : Fin 2) 1 + Finsupp.single 1 (2 * s - 1) ∈ (φ w).support := by
    rw [hφw, support_monomial, ite_eq_right_iff.mpr fun h ↦ absurd h one_ne_zero]
    exact Finset.mem_singleton_self _
  have hbad := hmem_J s (φ w) hw_J _ hsupp
  simp only [Finsupp.add_apply, Finsupp.single_apply, Fin.reduceEq, ↓reduceIte] at hbad
  omega

end FrobergWitness

/-! ### 3. Question 2.1 (`φ(3) = 5` and `MinVeroneseQuadricFormulaConjecture`) -/

section QuestionTwoOne

/-- Over every field `k`, `5` generic quadratic forms in `3` variables stabilize to the full
Veronese powers (`VeroneseStabilizesAt k 3 5`). -/
theorem veroneseStabilizesAt_three_five (k : Type*) [Field k] : VeroneseStabilizesAt k 3 5 :=
  (veroneseStabilizesAt_iff k 3 5).mpr
    ⟨2, by decide, fun _ hs ↦ genericQuadricIdeal_three_five_pow_eq k hs⟩

/-- Upper bound `φ(3) ≤ 5` over every field `k`. -/
theorem minVeroneseQuadricCount_three_le_five (k : Type*) [Field k] :
    minVeroneseQuadricCount k 3 ≤ 5 :=
  minVeroneseQuadricCount_le (veroneseStabilizesAt_three_five k)

/-- Exact identification `φ(3) = 5` given non-stabilization for all `r < 5`. -/
theorem minVeroneseQuadricCount_three_eq_of_forall_lt (k : Type*) [Field k]
    (hlt : ∀ r < 5, ¬ VeroneseStabilizesAt k 3 r) :
    minVeroneseQuadricCount k 3 = 5 :=
  minVeroneseQuadricCount_eq_iff.mpr ⟨veroneseStabilizesAt_three_five k, hlt⟩

universe u in
/-- **Question 2.1 (`main.tex` line 196)**: Fröberg's open question asking whether
`φ(n) = 2 * n - 1` (`minVeroneseQuadricCount k n = 2 * n - 1`) for every field `k : Type u` and
`1 ≤ n`. -/
def MinVeroneseQuadricFormulaConjecture : Prop :=
  ∀ (k : Type u) [Field k] {n : ℕ}, 1 ≤ n → minVeroneseQuadricCount k n = 2 * n - 1

universe u in
lemma minVeroneseQuadricFormulaConjecture_def :
    MinVeroneseQuadricFormulaConjecture.{u} =
      (∀ (k : Type u) [Field k] {n : ℕ}, 1 ≤ n → minVeroneseQuadricCount k n = 2 * n - 1) := by
  rfl

universe u in
@[simp, grind =]
theorem minVeroneseQuadricFormulaConjecture_iff :
    MinVeroneseQuadricFormulaConjecture.{u} ↔
      ∀ (k : Type u) [Field k] {n : ℕ}, 1 ≤ n → minVeroneseQuadricCount k n = 2 * n - 1 := by
  rfl

/-- Base check at `n = 1`: over every field `k`, `minVeroneseQuadricCount k 1 = 1 = 2 * 1 - 1`. -/
theorem minVeroneseQuadricCount_one_eq_one (k : Type*) [Field k] :
    minVeroneseQuadricCount k 1 = 1 := by
  refine minVeroneseQuadricCount_eq_iff.mpr ⟨?_, ?_⟩
  · have h1 := veroneseStabilizesAt_card_quadMonomialIdx k 1
    rw [card_quadMonomialIdx, Nat.multichoose_eq] at h1
    simpa only [show Nat.choose (1 + 2 - 1) 2 = 1 by decide] using h1
  · intro r hr hstab
    obtain rfl : r = 0 := by omega
    rw [veroneseStabilizesAt_iff] at hstab
    obtain ⟨s₀, hs₀, hpow⟩ := hstab
    have hzero : genericQuadricIdeal k 1 0 = ⊥ := by
      rw [genericQuadricIdeal_def, Set.range_eq_empty, Ideal.span_empty]
    have heq := hpow s₀ le_rfl
    rw [hzero, Ideal.bot_pow (by omega)] at heq
    have hmem : (X 0 : MvPolynomial (Fin 1) (GenericQuadricField k 1 0)) ^ (2 * s₀) ∈
        idealOfVars (Fin 1) (GenericQuadricField k 1 0) ^ (2 * s₀) := by
      rw [X_pow_eq_monomial]
      refine (monomial_mem_pow_idealOfVars_iff (2 * s₀) _ one_ne_zero).mpr ?_
      rw [Finsupp.degree_single]
    rw [← heq, Ideal.mem_bot] at hmem
    have hne : (X 0 : MvPolynomial (Fin 1) (GenericQuadricField k 1 0)) ^ (2 * s₀) ≠ 0 := by
      rw [X_pow_eq_monomial]
      simp
    exact hne hmem

end QuestionTwoOne

/-! ### 4. Conjecture 2 (`lines 201–221`) and conditional Hilbert-coefficient deductions -/

section ConjectureTwo

/-- Unconditional low-degree decomposition of the Hilbert series polynomial of
`genericQuadricIdeal k n r ^ s` for `1 ≤ n`. -/
theorem hilbertSeriesPoly_genericQuadricIdeal_pow_eq_add_tail (k : Type*) [Field k]
    {n r : ℕ} (hn : 1 ≤ n) (s : ℕ) :
    hilbertSeriesPoly (GenericQuadricField k n r) n (genericQuadricIdeal k n r ^ s) =
      (∑ i ∈ Finset.range (2 * s),
        Polynomial.C (Nat.choose (i + n - 1) (n - 1) : ℤ) * Polynomial.X ^ i) +
        hilbertSeriesTail (GenericQuadricField k n r) n (genericQuadricIdeal k n r) s := by
  rw [hilbertSeriesPoly_pow_eq_add_hilbertSeriesTail]
  congr 1
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [quotientHilbertFun_pow_of_le_idealOfVars_sq
      (isQuadraticIdeal_genericQuadricIdeal k n r).le_idealOfVars_sq (Finset.mem_range.mp hi),
    ← quotientHilbertFun_bot (GenericQuadricField k n r) n i,
    quotientHilbertFun_bot_eq_choose _ hn i, Polynomial.C_mul_X_pow_eq_monomial]

private lemma eval_one_sum_range_choose_add (m : ℕ) {s : ℕ} (hs : 1 ≤ s) :
    (∑ i ∈ Finset.range (2 * s),
      Polynomial.C (Nat.choose (i + m) m : ℤ) * Polynomial.X ^ i).eval 1 =
      (Nat.choose (2 * s + m) (m + 1) : ℤ) := by
  rw [Polynomial.eval_finsetSum]
  have hsum : ∑ i ∈ Finset.range (2 * s), Nat.choose (i + m) m =
      Nat.choose (2 * s + m) (m + 1) := by
    have hcongr : ∑ i ∈ Finset.range (2 * s), Nat.choose (i + m) m =
        ∑ i ∈ Finset.range ((2 * s - 1) + 1), (m + 1).multichoose i := by
      rw [show (2 * s - 1) + 1 = 2 * s by omega]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Nat.multichoose_eq, show m + 1 + i - 1 = i + m by omega]
      exact (Nat.choose_symm_of_eq_add (by omega)).symm
    rw [hcongr, Nat.sum_range_multichoose, show 2 * s + m = (m + 1) + (2 * s - 1) by omega]
    exact Nat.add_comm _ _ ▸ rfl
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
    one_pow, mul_one, ← Nat.cast_sum, hsum]

private lemma two_mul_choose_succ_two (s : ℕ) :
    2 * (Nat.choose (s + 1) 2 : ℤ) = (s : ℤ) * ((s : ℤ) + 1) := by
  induction s with
  | zero => decide
  | succ s ih =>
    rw [Nat.choose_succ_succ (s + 1) 1, Nat.choose_one_right, Nat.cast_add, mul_add]
    push_cast
    linarith

/-- **Conjecture 2, Part 1 (`R_{4, 5, s}`, `main.tex` lines 203–205)**: repaired with the
missing `t^{2s}` factor on the tail `(10 s^2 - 25 s + 35) t^{2s}` for `4 ≤ s`. -/
def ConjTwoPart1 (k : Type*) [Field k] : Prop :=
  ∀ s ≥ 4,
    hilbertSeriesPoly (GenericQuadricField k 4 5) 4 (genericQuadricIdeal k 4 5 ^ s) =
      (∑ i ∈ Finset.range (2 * s),
        Polynomial.C (Nat.choose (i + 3) 3 : ℤ) * Polynomial.X ^ i) +
        Polynomial.C (10 * (s : ℤ) ^ 2 - 25 * (s : ℤ) + 35) * Polynomial.X ^ (2 * s)

lemma conjTwoPart1_def (k : Type*) [Field k] :
    ConjTwoPart1 k =
      (∀ s ≥ 4,
        hilbertSeriesPoly (GenericQuadricField k 4 5) 4 (genericQuadricIdeal k 4 5 ^ s) =
          (∑ i ∈ Finset.range (2 * s),
            Polynomial.C (Nat.choose (i + 3) 3 : ℤ) * Polynomial.X ^ i) +
            Polynomial.C (10 * (s : ℤ) ^ 2 - 25 * (s : ℤ) + 35) * Polynomial.X ^ (2 * s)) := by
  rfl

@[simp, grind =]
theorem conjTwoPart1_iff (k : Type*) [Field k] :
    ConjTwoPart1 k ↔
      ∀ s ≥ 4,
        hilbertSeriesPoly (GenericQuadricField k 4 5) 4 (genericQuadricIdeal k 4 5 ^ s) =
          (∑ i ∈ Finset.range (2 * s),
            Polynomial.C (Nat.choose (i + 3) 3 : ℤ) * Polynomial.X ^ i) +
            Polynomial.C (10 * (s : ℤ) ^ 2 - 25 * (s : ℤ) + 35) * Polynomial.X ^ (2 * s) := by
  rfl

theorem conjTwoPart1_iff_tail (k : Type*) [Field k] :
    ConjTwoPart1 k ↔
      ∀ s ≥ 4,
        hilbertSeriesTail (GenericQuadricField k 4 5) 4 (genericQuadricIdeal k 4 5) s =
          Polynomial.C (10 * (s : ℤ) ^ 2 - 25 * (s : ℤ) + 35) * Polynomial.X ^ (2 * s) := by
  refine forall₂_congr fun s _ ↦ ?_
  rw [hilbertSeriesPoly_genericQuadricIdeal_pow_eq_add_tail k (by decide : 1 ≤ 4) s]
  exact add_left_cancel_iff

/-- **Conjecture 2, Part 2 (`R_{4, 6, s}`, `main.tex` lines 207–209)**: repaired with the
missing `t^{2s}` factor on the tail `10 s t^{2s}` for `4 ≤ s`. -/
def ConjTwoPart2 (k : Type*) [Field k] : Prop :=
  ∀ s ≥ 4,
    hilbertSeriesPoly (GenericQuadricField k 4 6) 4 (genericQuadricIdeal k 4 6 ^ s) =
      (∑ i ∈ Finset.range (2 * s),
        Polynomial.C (Nat.choose (i + 3) 3 : ℤ) * Polynomial.X ^ i) +
        Polynomial.C (10 * (s : ℤ)) * Polynomial.X ^ (2 * s)

lemma conjTwoPart2_def (k : Type*) [Field k] :
    ConjTwoPart2 k =
      (∀ s ≥ 4,
        hilbertSeriesPoly (GenericQuadricField k 4 6) 4 (genericQuadricIdeal k 4 6 ^ s) =
          (∑ i ∈ Finset.range (2 * s),
            Polynomial.C (Nat.choose (i + 3) 3 : ℤ) * Polynomial.X ^ i) +
            Polynomial.C (10 * (s : ℤ)) * Polynomial.X ^ (2 * s)) := by
  rfl

@[simp, grind =]
theorem conjTwoPart2_iff (k : Type*) [Field k] :
    ConjTwoPart2 k ↔
      ∀ s ≥ 4,
        hilbertSeriesPoly (GenericQuadricField k 4 6) 4 (genericQuadricIdeal k 4 6 ^ s) =
          (∑ i ∈ Finset.range (2 * s),
            Polynomial.C (Nat.choose (i + 3) 3 : ℤ) * Polynomial.X ^ i) +
            Polynomial.C (10 * (s : ℤ)) * Polynomial.X ^ (2 * s) := by
  rfl

theorem conjTwoPart2_iff_tail (k : Type*) [Field k] :
    ConjTwoPart2 k ↔
      ∀ s ≥ 4,
        hilbertSeriesTail (GenericQuadricField k 4 6) 4 (genericQuadricIdeal k 4 6) s =
          Polynomial.C (10 * (s : ℤ)) * Polynomial.X ^ (2 * s) := by
  refine forall₂_congr fun s _ ↦ ?_
  rw [hilbertSeriesPoly_genericQuadricIdeal_pow_eq_add_tail k (by decide : 1 ≤ 4) s]
  exact add_left_cancel_iff

/-- **Conjecture 2, Part 3 (`R_{4, 7, s}`, `main.tex` lines 212–214)**: Hilbert series
`∑_{i < 2s} C(i + 3, 3) t^i` for `3 ≤ s`. -/
def ConjTwoPart3 (k : Type*) [Field k] : Prop :=
  ∀ s ≥ 3,
    hilbertSeriesPoly (GenericQuadricField k 4 7) 4 (genericQuadricIdeal k 4 7 ^ s) =
      ∑ i ∈ Finset.range (2 * s),
        Polynomial.C (Nat.choose (i + 3) 3 : ℤ) * Polynomial.X ^ i

lemma conjTwoPart3_def (k : Type*) [Field k] :
    ConjTwoPart3 k =
      (∀ s ≥ 3,
        hilbertSeriesPoly (GenericQuadricField k 4 7) 4 (genericQuadricIdeal k 4 7 ^ s) =
          ∑ i ∈ Finset.range (2 * s),
            Polynomial.C (Nat.choose (i + 3) 3 : ℤ) * Polynomial.X ^ i) := by
  rfl

@[simp, grind =]
theorem conjTwoPart3_iff (k : Type*) [Field k] :
    ConjTwoPart3 k ↔
      ∀ s ≥ 3,
        hilbertSeriesPoly (GenericQuadricField k 4 7) 4 (genericQuadricIdeal k 4 7 ^ s) =
          ∑ i ∈ Finset.range (2 * s),
            Polynomial.C (Nat.choose (i + 3) 3 : ℤ) * Polynomial.X ^ i := by
  rfl

theorem conjTwoPart3_iff_tail (k : Type*) [Field k] :
    ConjTwoPart3 k ↔
      ∀ s ≥ 3,
        hilbertSeriesTail (GenericQuadricField k 4 7) 4 (genericQuadricIdeal k 4 7) s = 0 := by
  refine forall₂_congr fun s _ ↦ ?_
  rw [hilbertSeriesPoly_genericQuadricIdeal_pow_eq_add_tail k (by decide : 1 ≤ 4) s]
  exact add_eq_left

/-- **Conjecture 2, Part 4 (`R_{5, 9, s}`, `main.tex` lines 217–219)**: Hilbert series
`∑_{i < 2s} C(i + 4, 4) t^i` for `4 ≤ s`. -/
def ConjTwoPart4 (k : Type*) [Field k] : Prop :=
  ∀ s ≥ 4,
    hilbertSeriesPoly (GenericQuadricField k 5 9) 5 (genericQuadricIdeal k 5 9 ^ s) =
      ∑ i ∈ Finset.range (2 * s),
        Polynomial.C (Nat.choose (i + 4) 4 : ℤ) * Polynomial.X ^ i

lemma conjTwoPart4_def (k : Type*) [Field k] :
    ConjTwoPart4 k =
      (∀ s ≥ 4,
        hilbertSeriesPoly (GenericQuadricField k 5 9) 5 (genericQuadricIdeal k 5 9 ^ s) =
          ∑ i ∈ Finset.range (2 * s),
            Polynomial.C (Nat.choose (i + 4) 4 : ℤ) * Polynomial.X ^ i) := by
  rfl

@[simp, grind =]
theorem conjTwoPart4_iff (k : Type*) [Field k] :
    ConjTwoPart4 k ↔
      ∀ s ≥ 4,
        hilbertSeriesPoly (GenericQuadricField k 5 9) 5 (genericQuadricIdeal k 5 9 ^ s) =
          ∑ i ∈ Finset.range (2 * s),
            Polynomial.C (Nat.choose (i + 4) 4 : ℤ) * Polynomial.X ^ i := by
  rfl

theorem conjTwoPart4_iff_tail (k : Type*) [Field k] :
    ConjTwoPart4 k ↔
      ∀ s ≥ 4,
        hilbertSeriesTail (GenericQuadricField k 5 9) 5 (genericQuadricIdeal k 5 9) s = 0 := by
  refine forall₂_congr fun s _ ↦ ?_
  rw [hilbertSeriesPoly_genericQuadricIdeal_pow_eq_add_tail k (by decide : 1 ≤ 5) s]
  exact add_eq_left

/-- Combined statement of all four parts of Conjecture 2 over a field `k`. -/
def ConjTwoFull (k : Type*) [Field k] : Prop :=
  ConjTwoPart1 k ∧ ConjTwoPart2 k ∧ ConjTwoPart3 k ∧ ConjTwoPart4 k

lemma conjTwoFull_def (k : Type*) [Field k] :
    ConjTwoFull k = (ConjTwoPart1 k ∧ ConjTwoPart2 k ∧ ConjTwoPart3 k ∧ ConjTwoPart4 k) := by
  rfl

@[simp, grind =]
theorem conjTwoFull_iff (k : Type*) [Field k] :
    ConjTwoFull k ↔ ConjTwoPart1 k ∧ ConjTwoPart2 k ∧ ConjTwoPart3 k ∧ ConjTwoPart4 k := by
  rfl

/-- **Conditional deduction for Conjecture 2, Part 1 (`R_{4, 5, s}`)**: `ConjTwoPart1 k` implies
`(e_0, e_1, e_2, e_3, e_4) = (16, 12, 21, 35, 35)`. -/
theorem idealHilbertCoeff_four_five_of_conjTwoPart1 (k : Type*) [Field k] (h : ConjTwoPart1 k) :
    let K := GenericQuadricField k 4 5
    let I := genericQuadricIdeal k 4 5
    idealHilbertCoeff K 4 I 0 = 16 ∧ idealHilbertCoeff K 4 I 1 = 12 ∧
      idealHilbertCoeff K 4 I 2 = 21 ∧ idealHilbertCoeff K 4 I 3 = 35 ∧
      idealHilbertCoeff K 4 I 4 = 35 := by
  have := isArtinianRing_quotient_genericQuadricIdeal_of_le (k := k) (by decide : 4 ≤ 5)
  let e : ℕ → ℤ := fun i ↦ match i with | 0 => 16 | 1 => 12 | 2 => 21 | 3 => 35 | _ => 35
  have hev : ∃ s₀ ≥ 1, ∀ s ≥ s₀,
      (Module.finrank (GenericQuadricField k 4 5)
        (MvPolynomial (Fin 4) (GenericQuadricField k 4 5) ⧸
          genericQuadricIdeal k 4 5 ^ s) : ℤ) =
        ∑ i ∈ Finset.range (4 + 1),
          (-1 : ℤ) ^ i * e i * (Nat.choose (s + 4 - i - 1) (4 - i) : ℤ) := by
    refine ⟨4, by decide, fun s hs ↦ ?_⟩
    have := isArtinianRing_quotient_pow (isHomogeneous_genericQuadricIdeal k 4 5) s
    rw [← eval_one_hilbertSeriesPoly
        (isHomogeneous_ideal_pow (isHomogeneous_genericQuadricIdeal k 4 5) s),
      h s hs, Polynomial.eval_add, eval_one_sum_range_choose_add 3 (by omega),
      show 2 * s + 3 = 2 * s - 1 + 4 by omega,
      choose_two_mul_sub_one_add_four (by omega : 1 ≤ s)]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
      one_pow, mul_one, Finset.sum_range_succ, Finset.sum_range_zero, e]
    rw [show s + 4 - 0 - 1 = s + 3 by omega, show s + 4 - 1 - 1 = s + 2 by omega,
      show s + 4 - 2 - 1 = s + 1 by omega, show s + 4 - 3 - 1 = s by omega,
      Nat.choose_one_right, Nat.choose_zero_right]
    have hquad := two_mul_choose_succ_two s
    push_cast
    linarith
  have hcoeff := fun {i : ℕ} (hi : i ≤ 4) ↦
    idealHilbertCoeff_eq_of_eventually_finrank_eq
      (isHomogeneous_genericQuadricIdeal k 4 5) hev hi
  exact ⟨hcoeff (by decide), hcoeff (by decide), hcoeff (by decide),
    hcoeff (by decide), hcoeff (by decide)⟩

/-- **Conditional deduction for Conjecture 2, Part 2 (`R_{4, 6, s}`)**: `ConjTwoPart2 k` implies
`(e_0, e_1, e_2, e_3, e_4) = (16, 12, 1, -10, 0)`, correcting the printed `e_3 = +10`. -/
theorem idealHilbertCoeff_four_six_of_conjTwoPart2 (k : Type*) [Field k] (h : ConjTwoPart2 k) :
    let K := GenericQuadricField k 4 6
    let I := genericQuadricIdeal k 4 6
    idealHilbertCoeff K 4 I 0 = 16 ∧ idealHilbertCoeff K 4 I 1 = 12 ∧
      idealHilbertCoeff K 4 I 2 = 1 ∧ idealHilbertCoeff K 4 I 3 = -10 ∧
      idealHilbertCoeff K 4 I 4 = 0 := by
  have := isArtinianRing_quotient_genericQuadricIdeal_of_le (k := k) (by decide : 4 ≤ 6)
  let e : ℕ → ℤ := fun i ↦ match i with | 0 => 16 | 1 => 12 | 2 => 1 | 3 => -10 | _ => 0
  have hev : ∃ s₀ ≥ 1, ∀ s ≥ s₀,
      (Module.finrank (GenericQuadricField k 4 6)
        (MvPolynomial (Fin 4) (GenericQuadricField k 4 6) ⧸
          genericQuadricIdeal k 4 6 ^ s) : ℤ) =
        ∑ i ∈ Finset.range (4 + 1),
          (-1 : ℤ) ^ i * e i * (Nat.choose (s + 4 - i - 1) (4 - i) : ℤ) := by
    refine ⟨4, by decide, fun s hs ↦ ?_⟩
    have := isArtinianRing_quotient_pow (isHomogeneous_genericQuadricIdeal k 4 6) s
    rw [← eval_one_hilbertSeriesPoly
        (isHomogeneous_ideal_pow (isHomogeneous_genericQuadricIdeal k 4 6) s),
      h s hs, Polynomial.eval_add, eval_one_sum_range_choose_add 3 (by omega),
      show 2 * s + 3 = 2 * s - 1 + 4 by omega,
      choose_two_mul_sub_one_add_four (by omega : 1 ≤ s)]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
      one_pow, mul_one, Finset.sum_range_succ, Finset.sum_range_zero, e]
    rw [show s + 4 - 0 - 1 = s + 3 by omega, show s + 4 - 1 - 1 = s + 2 by omega,
      show s + 4 - 2 - 1 = s + 1 by omega, show s + 4 - 3 - 1 = s by omega,
      Nat.choose_one_right, Nat.choose_zero_right]
    ring
  have hcoeff := fun {i : ℕ} (hi : i ≤ 4) ↦
    idealHilbertCoeff_eq_of_eventually_finrank_eq
      (isHomogeneous_genericQuadricIdeal k 4 6) hev hi
  exact ⟨hcoeff (by decide), hcoeff (by decide), hcoeff (by decide),
    hcoeff (by decide), hcoeff (by decide)⟩

/-- Refutation of `e_3 = 10` in Conjecture 2 Part 2 (`main.tex` line 209): under `ConjTwoPart2 k`,
`e_3 = -10 ≠ 10`. -/
theorem not_idealHilbertCoeff_four_six_three_eq_ten_of_conjTwoPart2 (k : Type*) [Field k]
    (h : ConjTwoPart2 k) :
    idealHilbertCoeff (GenericQuadricField k 4 6) 4 (genericQuadricIdeal k 4 6) 3 ≠ 10 := by
  rw [(idealHilbertCoeff_four_six_of_conjTwoPart2 k h).2.2.2.1]
  decide

/-- Unconditional algebraic refutation of `(16, 12, 1, 10)` in Conjecture 2 Part 2: the `(-1)^3`
sign yields `-10 * s` instead of `+10 * s` for every `1 ≤ s`. -/
theorem not_hilbertBinomEval_four_six_paper_raw {s : ℕ} (hs : 1 ≤ s) :
    (Nat.choose (2 * s + 3) 4 : ℤ) + 10 * (s : ℤ) ≠
      16 * (Nat.choose (s + 3) 4 : ℤ) - 12 * (Nat.choose (s + 2) 3 : ℤ) +
        (Nat.choose (s + 1) 2 : ℤ) - 10 * (Nat.choose s 1 : ℤ) := by
  rw [show 2 * s + 3 = 2 * s - 1 + 4 by omega, choose_two_mul_sub_one_add_four hs,
    Nat.choose_one_right]
  omega

/-- Because `ConjTwoPart2 k` forces `e_3(I_{4, 6}) = -10 < 0`, Conjecture 2 Part 2 implies the
failure of Conjecture 1 (`QuadraticHilbertCoeffNonnegFor`) on `GenericQuadricField k 4 6`. -/
theorem not_quadraticHilbertCoeffNonnegFor_of_conjTwoPart2 (k : Type*) [Field k]
    (h : ConjTwoPart2 k) :
    ¬ QuadraticHilbertCoeffNonnegFor (GenericQuadricField k 4 6) 4 := by
  intro hnonneg
  rw [quadraticHilbertCoeffNonnegFor_iff] at hnonneg
  have := isArtinianRing_quotient_genericQuadricIdeal_of_le (k := k) (by decide : 4 ≤ 6)
  have hle := hnonneg (genericQuadricIdeal k 4 6) (isQuadraticIdeal_genericQuadricIdeal k 4 6)
    inferInstance 3 (by decide)
  rw [(idealHilbertCoeff_four_six_of_conjTwoPart2 k h).2.2.2.1] at hle
  omega

/-- Refutation of the literal missing-`t^{2s}` formula in `main.tex` line 203 at degree `0`:
the constant coefficient of `hilbertSeriesPoly` is `1`, whereas adding `10s^2 - 25s + 35` at `t^0`
gives `1 + (10s^2 - 25s + 35) ≥ 21`. -/
theorem not_hilbertSeriesPoly_four_five_paper_raw (k : Type*) [Field k] {s : ℕ} (hs : 1 ≤ s) :
    hilbertSeriesPoly (GenericQuadricField k 4 5) 4 (genericQuadricIdeal k 4 5 ^ s) ≠
      (∑ i ∈ Finset.range (2 * s),
        Polynomial.C (Nat.choose (i + 3) 3 : ℤ) * Polynomial.X ^ i) +
        Polynomial.C (10 * (s : ℤ) ^ 2 - 25 * (s : ℤ) + 35) := by
  have := isArtinianRing_quotient_genericQuadricIdeal_of_le (k := k) (by decide : 4 ≤ 5)
  have := isArtinianRing_quotient_pow (isHomogeneous_genericQuadricIdeal k 4 5) s
  intro heq
  have hc := congrArg (fun P : Polynomial ℤ ↦ P.coeff 0) heq
  rw [coeff_hilbertSeriesPoly (isHomogeneous_ideal_pow (isHomogeneous_genericQuadricIdeal k 4 5) s),
    quotientHilbertFun_pow_of_le_idealOfVars_sq
      (isQuadraticIdeal_genericQuadricIdeal k 4 5).le_idealOfVars_sq (by omega : 0 < 2 * s),
    Polynomial.coeff_add, coeff_sum_range_C_mul_X_pow, ite_eq_left_iff.mpr (by omega),
    Polynomial.coeff_C_zero] at hc
  have hpoly : (1 : ℤ) ≤ 10 * (s : ℤ) ^ 2 - 25 * (s : ℤ) + 35 := by nlinarith
  norm_num at hc
  omega

/-- Refutation of the literal missing-`t^{2s}` formula in `main.tex` line 207 at degree `0`. -/
theorem not_hilbertSeriesPoly_four_six_paper_raw (k : Type*) [Field k] {s : ℕ} (hs : 1 ≤ s) :
    hilbertSeriesPoly (GenericQuadricField k 4 6) 4 (genericQuadricIdeal k 4 6 ^ s) ≠
      (∑ i ∈ Finset.range (2 * s),
        Polynomial.C (Nat.choose (i + 3) 3 : ℤ) * Polynomial.X ^ i) +
        Polynomial.C (10 * (s : ℤ)) := by
  have := isArtinianRing_quotient_genericQuadricIdeal_of_le (k := k) (by decide : 4 ≤ 6)
  have := isArtinianRing_quotient_pow (isHomogeneous_genericQuadricIdeal k 4 6) s
  intro heq
  have hc := congrArg (fun P : Polynomial ℤ ↦ P.coeff 0) heq
  rw [coeff_hilbertSeriesPoly (isHomogeneous_ideal_pow (isHomogeneous_genericQuadricIdeal k 4 6) s),
    quotientHilbertFun_pow_of_le_idealOfVars_sq
      (isQuadraticIdeal_genericQuadricIdeal k 4 6).le_idealOfVars_sq (by omega : 0 < 2 * s),
    Polynomial.coeff_add, coeff_sum_range_C_mul_X_pow, ite_eq_left_iff.mpr (by omega),
    Polynomial.coeff_C_zero] at hc
  norm_num at hc
  omega

private lemma veroneseStabilizesAt_of_hilbertSeriesPoly_eq (k : Type*) [Field k]
    {n r s₀ : ℕ} (hs₀ : 1 ≤ s₀) (hnr : n ≤ r)
    (h : ∀ s ≥ s₀,
      hilbertSeriesPoly (GenericQuadricField k n r) n (genericQuadricIdeal k n r ^ s) =
        ∑ i ∈ Finset.range (2 * s),
          Polynomial.C (Nat.choose (i + (n - 1)) (n - 1) : ℤ) * Polynomial.X ^ i) :
    VeroneseStabilizesAt k n r := by
  have := isArtinianRing_quotient_genericQuadricIdeal_of_le (k := k) hnr
  rw [veroneseStabilizesAt_iff]
  refine ⟨s₀, hs₀, fun s hs ↦ ?_⟩
  have := isArtinianRing_quotient_pow (isHomogeneous_genericQuadricIdeal k n r) s
  have hle : genericQuadricIdeal k n r ^ s ≤
      idealOfVars (Fin n) (GenericQuadricField k n r) ^ (2 * s) := by
    rw [pow_mul]
    exact Ideal.pow_right_mono (isQuadraticIdeal_genericQuadricIdeal k n r).le_idealOfVars_sq s
  have hhom : (idealOfVars (Fin n) (GenericQuadricField k n r) ^ (2 * s)).IsHomogeneous
      (homogeneousSubmodule (Fin n) (GenericQuadricField k n r)) := by
    rw [pow_mul]
    exact isHomogeneous_ideal_pow (isHomogeneous_idealOfVars_sq (GenericQuadricField k n r) n) s
  refine eq_of_le_of_quotientHilbertFun_eq hle hhom fun i ↦ ?_
  by_cases hi : i < 2 * s
  · have h1 := quotientHilbertFun_pow_of_le_idealOfVars_sq
      (isQuadraticIdeal_genericQuadricIdeal k n r).le_idealOfVars_sq hi
    have h2 := quotientHilbertFun_pow_of_le_idealOfVars_sq
      (le_rfl : idealOfVars (Fin n) (GenericQuadricField k n r) ^ 2 ≤ _) hi
    rw [← pow_mul] at h2
    exact h1.trans h2.symm
  · have hge : 2 * s ≤ i := Nat.le_of_not_lt hi
    have hc := congrArg (fun P : Polynomial ℤ ↦ P.coeff i) (h s hs)
    rw [coeff_hilbertSeriesPoly
        (isHomogeneous_ideal_pow (isHomogeneous_genericQuadricIdeal k n r) s),
      coeff_sum_range_C_mul_X_pow, ite_eq_right_iff.mpr (by omega)] at hc
    have h0 : quotientHilbertFun (GenericQuadricField k n r) n (genericQuadricIdeal k n r ^ s) i =
        0 := by exact_mod_cast hc
    rw [h0, quotientHilbertFun_eq_zero_of_pow_idealOfVars_le le_rfl hge]

/-- **Conditional deduction for Conjecture 2, Part 3 (`R_{4, 7, s}`)**: `ConjTwoPart3 k` implies
`(e_0, e_1, e_2, e_3, e_4) = (16, 12, 1, 0, 0)`. -/
theorem idealHilbertCoeff_four_seven_of_conjTwoPart3 (k : Type*) [Field k] (h : ConjTwoPart3 k) :
    let K := GenericQuadricField k 4 7
    let I := genericQuadricIdeal k 4 7
    idealHilbertCoeff K 4 I 0 = 16 ∧ idealHilbertCoeff K 4 I 1 = 12 ∧
      idealHilbertCoeff K 4 I 2 = 1 ∧ idealHilbertCoeff K 4 I 3 = 0 ∧
      idealHilbertCoeff K 4 I 4 = 0 := by
  have := isArtinianRing_quotient_genericQuadricIdeal_of_le (k := k) (by decide : 4 ≤ 7)
  let e : ℕ → ℤ := fun i ↦ match i with | 0 => 16 | 1 => 12 | 2 => 1 | _ => 0
  have hev : ∃ s₀ ≥ 1, ∀ s ≥ s₀,
      (Module.finrank (GenericQuadricField k 4 7)
        (MvPolynomial (Fin 4) (GenericQuadricField k 4 7) ⧸
          genericQuadricIdeal k 4 7 ^ s) : ℤ) =
        ∑ i ∈ Finset.range (4 + 1),
          (-1 : ℤ) ^ i * e i * (Nat.choose (s + 4 - i - 1) (4 - i) : ℤ) := by
    refine ⟨3, by decide, fun s hs ↦ ?_⟩
    have := isArtinianRing_quotient_pow (isHomogeneous_genericQuadricIdeal k 4 7) s
    rw [← eval_one_hilbertSeriesPoly
        (isHomogeneous_ideal_pow (isHomogeneous_genericQuadricIdeal k 4 7) s),
      h s hs, eval_one_sum_range_choose_add 3 (by omega),
      show 2 * s + 3 = 2 * s - 1 + 4 by omega,
      choose_two_mul_sub_one_add_four (by omega : 1 ≤ s)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, e]
    rw [show s + 4 - 0 - 1 = s + 3 by omega, show s + 4 - 1 - 1 = s + 2 by omega,
      show s + 4 - 2 - 1 = s + 1 by omega]
    ring
  have hcoeff := fun {i : ℕ} (hi : i ≤ 4) ↦
    idealHilbertCoeff_eq_of_eventually_finrank_eq
      (isHomogeneous_genericQuadricIdeal k 4 7) hev hi
  exact ⟨hcoeff (by decide), hcoeff (by decide), hcoeff (by decide),
    hcoeff (by decide), hcoeff (by decide)⟩

/-- `ConjTwoPart3 k` implies `VeroneseStabilizesAt k 4 7` (hence `φ(4) ≤ 7`). -/
theorem veroneseStabilizesAt_four_seven_of_conjTwoPart3 (k : Type*) [Field k]
    (h : ConjTwoPart3 k) : VeroneseStabilizesAt k 4 7 :=
  veroneseStabilizesAt_of_hilbertSeriesPoly_eq k (by decide : 1 ≤ 3) (by decide : 4 ≤ 7) h

/-- `ConjTwoPart3 k` implies `minVeroneseQuadricCount k 4 ≤ 7`. -/
theorem minVeroneseQuadricCount_four_le_seven_of_conjTwoPart3 (k : Type*) [Field k]
    (h : ConjTwoPart3 k) : minVeroneseQuadricCount k 4 ≤ 7 :=
  minVeroneseQuadricCount_le (veroneseStabilizesAt_four_seven_of_conjTwoPart3 k h)

/-- **Conditional deduction for Conjecture 2, Part 4 (`R_{5, 9, s}`)**: `ConjTwoPart4 k` implies
`(e_0, e_1, e_2, e_3, e_4, e_5) = (32, 32, 6, 0, 0, 0)`. -/
theorem idealHilbertCoeff_five_nine_of_conjTwoPart4 (k : Type*) [Field k] (h : ConjTwoPart4 k) :
    let K := GenericQuadricField k 5 9
    let I := genericQuadricIdeal k 5 9
    idealHilbertCoeff K 5 I 0 = 32 ∧ idealHilbertCoeff K 5 I 1 = 32 ∧
      idealHilbertCoeff K 5 I 2 = 6 ∧ idealHilbertCoeff K 5 I 3 = 0 ∧
      idealHilbertCoeff K 5 I 4 = 0 ∧ idealHilbertCoeff K 5 I 5 = 0 := by
  have := isArtinianRing_quotient_genericQuadricIdeal_of_le (k := k) (by decide : 5 ≤ 9)
  let e : ℕ → ℤ := fun i ↦ match i with | 0 => 32 | 1 => 32 | 2 => 6 | _ => 0
  have hev : ∃ s₀ ≥ 1, ∀ s ≥ s₀,
      (Module.finrank (GenericQuadricField k 5 9)
        (MvPolynomial (Fin 5) (GenericQuadricField k 5 9) ⧸
          genericQuadricIdeal k 5 9 ^ s) : ℤ) =
        ∑ i ∈ Finset.range (5 + 1),
          (-1 : ℤ) ^ i * e i * (Nat.choose (s + 5 - i - 1) (5 - i) : ℤ) := by
    refine ⟨4, by decide, fun s hs ↦ ?_⟩
    have := isArtinianRing_quotient_pow (isHomogeneous_genericQuadricIdeal k 5 9) s
    rw [← eval_one_hilbertSeriesPoly
        (isHomogeneous_ideal_pow (isHomogeneous_genericQuadricIdeal k 5 9) s),
      h s hs, eval_one_sum_range_choose_add 4 (by omega),
      show 2 * s + 4 = 2 * s - 1 + 5 by omega,
      choose_two_mul_sub_one_add_five (by omega : 1 ≤ s)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, e]
    rw [show s + 5 - 0 - 1 = s + 4 by omega, show s + 5 - 1 - 1 = s + 3 by omega,
      show s + 5 - 2 - 1 = s + 2 by omega]
    ring
  have hcoeff := fun {i : ℕ} (hi : i ≤ 5) ↦
    idealHilbertCoeff_eq_of_eventually_finrank_eq
      (isHomogeneous_genericQuadricIdeal k 5 9) hev hi
  exact ⟨hcoeff (by decide), hcoeff (by decide), hcoeff (by decide),
    hcoeff (by decide), hcoeff (by decide), hcoeff (by decide)⟩

/-- `ConjTwoPart4 k` implies `VeroneseStabilizesAt k 5 9` (hence `φ(5) ≤ 9`). -/
theorem veroneseStabilizesAt_five_nine_of_conjTwoPart4 (k : Type*) [Field k]
    (h : ConjTwoPart4 k) : VeroneseStabilizesAt k 5 9 :=
  veroneseStabilizesAt_of_hilbertSeriesPoly_eq k (by decide : 1 ≤ 4) (by decide : 5 ≤ 9) h

/-- `ConjTwoPart4 k` implies `minVeroneseQuadricCount k 5 ≤ 9`. -/
theorem minVeroneseQuadricCount_five_le_nine_of_conjTwoPart4 (k : Type*) [Field k]
    (h : ConjTwoPart4 k) : minVeroneseQuadricCount k 5 ≤ 9 :=
  minVeroneseQuadricCount_le (veroneseStabilizesAt_five_nine_of_conjTwoPart4 k h)

end ConjectureTwo

end Papers.arxiv_2311_02860
