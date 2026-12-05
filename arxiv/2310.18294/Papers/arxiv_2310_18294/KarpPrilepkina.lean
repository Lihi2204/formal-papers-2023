module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amílcar Branquinho, Juan EF Díaz, Ana
   Foulquié Moreno, Manuel Mañas, "Hypergeometric Expressions for Type I Jacobi-Pi\~neiro
   Orthogonal Polynomials with Arbitrary Number of Weights", arXiv:2310.18294,
   https://arxiv.org/abs/2310.18294, DOI: https://doi.org/10.1090/bproc/225. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.KarpPrilepkina
public import Papers.arxiv_2310_18294.Defs
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Balanced
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.ComplexSummation

/-!
# Karp--Prilepkina Hypergeometric Summation and Block-Reversed Reformulation

Unit-argument generalized hypergeometric summation with integral parameter differences, block
reorganization of the pole-shift sum, Slater reversal into terminating `_{r+l+1}F_{r+l}(1)` sums,
real-parameter specialization, and concrete counterexamples documenting omitted non-pole and
disjointness hypotheses, proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2310_18294.generalizedCoeff_reindex`,
  `Papers.arxiv_2310_18294.terminatingGeneralized_reindex`,
  `Papers.arxiv_2310_18294.generalized_reindex`,
  `Papers.arxiv_2310_18294.terminatingGeneralizedPoly_reindex`,
  `Papers.arxiv_2310_18294.generalized_congr_reindex`: invariance of generalized hypergeometric
  coefficients, terminating sums, infinite series, and terminating hypergeometric polynomials
  under index equivalences of upper and lower parameter tuples.
* `Papers.arxiv_2310_18294.karpPrilepkina_theorem_regularized`,
  `Papers.arxiv_2310_18294.karpPrilepkina_theorem`: Karp--Prilepkina unit-argument summation
  expressed via `multiIndexNorm`.
* `Papers.arxiv_2310_18294.kpTildeF`, `Papers.arxiv_2310_18294.kpReformulatedUpper`,
  `Papers.arxiv_2310_18294.kpReformulatedLower`,
  `Papers.arxiv_2310_18294.kpUnreversedUpper`, `Papers.arxiv_2310_18294.kpUnreversedLower`:
  shifted parameter vectors for the block-grouped unreversed and Slater-reversed hypergeometric
  representations.
* `Papers.arxiv_2310_18294.karpPrilepkina_unreversed_blocks`,
  `Papers.arxiv_2310_18294.kpUnreversed_generalized_eq_reformulated`,
  `Papers.arxiv_2310_18294.karpPrilepkina_reformulated`: intermediate unreversed block-sum
  identity, termwise Slater unit-argument reversal, and the block-reversed Karp--Prilepkina
  summation identity over `ℂ`.
* `Papers.arxiv_2310_18294.kpUpperReal`, `Papers.arxiv_2310_18294.kpLowerReal`,
  `Papers.arxiv_2310_18294.kpBetaReal`, `Papers.arxiv_2310_18294.karpPrilepkina_theorem_real`,
  `Papers.arxiv_2310_18294.karpPrilepkina_reformulated_real`: real-parameter carriers and
  Karp--Prilepkina summation identities over `ℝ`.
* `Papers.arxiv_2310_18294.kp_errata_counterexample_pos_nat_a`,
  `Papers.arxiv_2310_18294.kp_reformulated_errata_counterexample_overlapping_shifts`,
  `Papers.arxiv_2310_18294.kp_reformulated_errata_counterexample_slater_zero`: concrete
  counterexamples witnessing the three omitted regularity hypotheses in the source statements.

## Source correspondence

Source file: `main.tex` (`arXiv:2310.18294`):

* `\label{KPTheorem}`: `Papers.arxiv_2310_18294.karpPrilepkina_theorem_regularized`,
  `Papers.arxiv_2310_18294.karpPrilepkina_theorem`.
* `\label{KP}`, `\label{KPTheoremReformulated}`:
  `Papers.arxiv_2310_18294.kpTildeF`, `Papers.arxiv_2310_18294.kpReformulatedUpper`,
  `Papers.arxiv_2310_18294.kpReformulatedLower`,
  `Papers.arxiv_2310_18294.kpUnreversedUpper`, `Papers.arxiv_2310_18294.kpUnreversedLower`,
  `Papers.arxiv_2310_18294.karpPrilepkina_unreversed_blocks`,
  `Papers.arxiv_2310_18294.kpUnreversed_generalized_eq_reformulated`,
  `Papers.arxiv_2310_18294.karpPrilepkina_reformulated`,
  `Papers.arxiv_2310_18294.karpPrilepkina_reformulated_real`.

## Formalization Notes

1. In `\label{KPTheorem}`, `Γ(1 - a)` on the right-hand side has poles whenever `1 - a ∈ -ℕ₀`
   (`a ∈ {1, 2, …}`), even when `Re(|k| - a - |m|) > 0` and the left-hand series converges to a
   nonzero value; `kp_errata_counterexample_pos_nat_a` exhibits `a = 1`, `f = (1)`, `m = (1)`,
   `b = (1)`, `k = (3)`, where the left-hand series equals `3` while `Γ(1 - a) = 0`.
2. In `\label{KP}`, distinctness is assumed only on the entries
   of `b` rather than all shifts `b_q + s` (`0 ≤ s < k_q`);
   `kp_reformulated_errata_counterexample_overlapping_shifts` exhibits `b = (1/2, 3/2)`,
   `k = (2, 1)`, where the left-hand series equals `104 / 125` while every summand on the
   right-hand side has `∏_{v ≠ q} (b_v - b_q - k_q + 1)_{k_v} = 0`.
3. In `\label{KP}`, Slater's reversal formula produces lower
   parameters `\tilde{f}_j - m_j = f_j - b_q + 1 - k_q`, requiring
   `(\tilde{f}_j - m_j)_{k_q - 1} ≠ 0`; `kp_reformulated_errata_counterexample_slater_zero`
   exhibits `a = -1`, `f = (3/2)`, `m = (1)`, `b = (1/2)`, `k = (2)`, where the left-hand series
   equals `2 / 3` while `\tilde{f}_1 - m_1 = 0` makes both the prefactor Pochhammer symbol and the
   reversed lower parameter vanish.
-/

public section

namespace Papers.arxiv_2310_18294

open Finset Polynomial
open scoped Nat

/-! ### 1. Hypergeometric Parameter Reindexing -/

/-- Reindexing upper and lower parameter tuples along equivalences preserves
`Hypergeometric.generalizedCoeff`. -/
theorem generalizedCoeff_reindex {K : Type*} [Field K] {u₁ u₂ v₁ v₂ : ℕ}
    (e₁ : Fin u₁ ≃ Fin u₂) (e₂ : Fin v₁ ≃ Fin v₂) (a : Fin u₂ → K) (b : Fin v₂ → K) (z : K)
    (n : ℕ) :
    Hypergeometric.generalizedCoeff (a ∘ e₁) (b ∘ e₂) z n =
      Hypergeometric.generalizedCoeff a b z n := by
  rw [Hypergeometric.generalizedCoeff_def, Hypergeometric.generalizedCoeff_def]
  have hu := e₁.prod_comp fun i ↦ (ascPochhammer K n).eval (a i)
  have hv := e₂.prod_comp fun j ↦ (ascPochhammer K n).eval (b j)
  simp only [Function.comp_apply, hu, hv]

/-- Reindexing upper and lower parameter tuples along equivalences preserves
`Hypergeometric.terminatingGeneralized`. -/
theorem terminatingGeneralized_reindex {K : Type*} [Field K] {u₁ u₂ v₁ v₂ : ℕ}
    (e₁ : Fin u₁ ≃ Fin u₂) (e₂ : Fin v₁ ≃ Fin v₂) (m : ℕ) (a : Fin u₂ → K) (b : Fin v₂ → K)
    (z : K) :
    Hypergeometric.terminatingGeneralized m (a ∘ e₁) (b ∘ e₂) z =
      Hypergeometric.terminatingGeneralized m a b z := by
  rw [Hypergeometric.terminatingGeneralized_def, Hypergeometric.terminatingGeneralized_def]
  exact Finset.sum_congr rfl fun n _ ↦ generalizedCoeff_reindex e₁ e₂ a b z n

/-- Reindexing upper and lower parameter tuples along equivalences preserves
`Hypergeometric.generalized`. -/
theorem generalized_reindex {K : Type*} [Field K] [TopologicalSpace K] {u₁ u₂ v₁ v₂ : ℕ}
    (e₁ : Fin u₁ ≃ Fin u₂) (e₂ : Fin v₁ ≃ Fin v₂) (a : Fin u₂ → K) (b : Fin v₂ → K) (z : K) :
    Hypergeometric.generalized (a ∘ e₁) (b ∘ e₂) z = Hypergeometric.generalized a b z := by
  rw [Hypergeometric.generalized_def, Hypergeometric.generalized_def]
  congr 1; funext n; exact generalizedCoeff_reindex e₁ e₂ a b z n

/-- Reindexing upper and lower parameter tuples along equivalences preserves
`terminatingGeneralizedPoly`. -/
theorem terminatingGeneralizedPoly_reindex {K : Type*} [Field K] {u₁ u₂ v₁ v₂ : ℕ}
    (e₁ : Fin u₁ ≃ Fin u₂) (e₂ : Fin v₁ ≃ Fin v₂) (m : ℕ) (a : Fin u₂ → K) (b : Fin v₂ → K) :
    terminatingGeneralizedPoly m (a ∘ e₁) (b ∘ e₂) = terminatingGeneralizedPoly m a b := by
  rw [terminatingGeneralizedPoly_def, terminatingGeneralizedPoly_def]
  exact Finset.sum_congr rfl fun n _ ↦ by rw [generalizedCoeff_reindex e₁ e₂ a b 1 n]

/-- Pointwise congruence form of `generalized_reindex` across index equivalences. -/
theorem generalized_congr_reindex {K : Type*} [Field K] [TopologicalSpace K] {u₁ u₂ v₁ v₂ : ℕ}
    (e₁ : Fin u₁ ≃ Fin u₂) (e₂ : Fin v₁ ≃ Fin v₂) {a₁ : Fin u₁ → K} {a₂ : Fin u₂ → K}
    {b₁ : Fin v₁ → K} {b₂ : Fin v₂ → K} (ha : ∀ i, a₁ i = a₂ (e₁ i))
    (hb : ∀ j, b₁ j = b₂ (e₂ j)) (z : K) :
    Hypergeometric.generalized a₁ b₁ z = Hypergeometric.generalized a₂ b₂ z := by
  rw [show a₁ = a₂ ∘ e₁ from funext ha, show b₁ = b₂ ∘ e₂ from funext hb, generalized_reindex]

/-! ### 2. Karp--Prilepkina Summation in Multi-Index Norm Form -/

/-- Regularized Karp--Prilepkina unit-argument summation theorem with convergence condition stated
in terms of `multiIndexNorm`. -/
theorem karpPrilepkina_theorem_regularized {r l : ℕ}
    (a : ℂ) (f : Fin r → ℂ) (m : Fin r → ℕ) (b : Fin l → ℂ) (k : Fin l → ℕ)
    (hβ : Function.Injective (Complex.kpBeta b k)) (hf : ∀ j : Fin r, ∀ n : ℕ, f j + n ≠ 0)
    (hb : ∀ q : Fin l, ∀ n : ℕ, b q + n ≠ 0)
    (hconv : 0 < ((multiIndexNorm k : ℂ) - a - (multiIndexNorm m : ℂ)).re) :
    (Complex.Gamma (1 - a))⁻¹ *
        Hypergeometric.generalized (Complex.kpUpper a f m b) (Complex.kpLower f b k) 1 =
      ((∏ q : Fin l, (ascPochhammer ℂ (k q)).eval (b q)) /
        (∏ j : Fin r, (ascPochhammer ℂ (m j)).eval (f j))) *
      ∑ i : Σ q : Fin l, Fin (k q),
        (Complex.Gamma (Complex.kpBeta b k i) / Complex.Gamma (Complex.kpBeta b k i - a + 1)) *
        ((∏ j : Fin r, (ascPochhammer ℂ (m j)).eval (f j - Complex.kpBeta b k i)) /
          ∏ j ∈ Finset.univ.erase i, (Complex.kpBeta b k j - Complex.kpBeta b k i)) :=
  Complex.karpPrilepkina_regularized a f m b k hβ hf hb
    (by simpa [multiIndexNorm_def, Nat.cast_sum] using hconv)

/-- Karp--Prilepkina unit-argument summation theorem with convergence condition stated in terms of
`multiIndexNorm`. -/
theorem karpPrilepkina_theorem {r l : ℕ}
    (a : ℂ) (f : Fin r → ℂ) (m : Fin r → ℕ) (b : Fin l → ℂ) (k : Fin l → ℕ)
    (hβ : Function.Injective (Complex.kpBeta b k)) (hf : ∀ j : Fin r, ∀ n : ℕ, f j + n ≠ 0)
    (hb : ∀ q : Fin l, ∀ n : ℕ, b q + n ≠ 0) (ha : ∀ n : ℕ, 1 - a ≠ -(n : ℂ))
    (hconv : 0 < ((multiIndexNorm k : ℂ) - a - (multiIndexNorm m : ℂ)).re) :
    Hypergeometric.generalized (Complex.kpUpper a f m b) (Complex.kpLower f b k) 1 =
      Complex.Gamma (1 - a) *
        ((∏ q : Fin l, (ascPochhammer ℂ (k q)).eval (b q)) /
          (∏ j : Fin r, (ascPochhammer ℂ (m j)).eval (f j))) *
        ∑ i : Σ q : Fin l, Fin (k q),
          (Complex.Gamma (Complex.kpBeta b k i) / Complex.Gamma (Complex.kpBeta b k i - a + 1)) *
          ((∏ j : Fin r, (ascPochhammer ℂ (m j)).eval (f j - Complex.kpBeta b k i)) /
            ∏ j ∈ Finset.univ.erase i, (Complex.kpBeta b k j - Complex.kpBeta b k i)) :=
  Complex.karpPrilepkina_summation a f m b k hβ hf hb ha
    (by simpa [multiIndexNorm_def, Nat.cast_sum] using hconv)

/-! ### 3. Shifted Parameter Vectors for Block-Grouped and Reversed Sums -/

/-- Shifted parameter `\tilde{f}_j = f_j - b_q + 1 - k_q + m_j` associated with block `q`. -/
def kpTildeF {K : Type*} [Ring K] {r l : ℕ} (f : Fin r → K) (m : Fin r → ℕ) (b : Fin l → K)
    (k : Fin l → ℕ) (q : Fin l) (j : Fin r) : K :=
  f j - b q + 1 - (k q : K) + (m j : K)

/-- Definitional expansion of `kpTildeF`. -/
theorem kpTildeF_def {K : Type*} [Ring K] {r l : ℕ} (f : Fin r → K) (m : Fin r → ℕ)
    (b : Fin l → K) (k : Fin l → ℕ) (q : Fin l) :
    kpTildeF f m b k q = fun j ↦ f j - b q + 1 - (k q : K) + (m j : K) := by rfl

/-- Pointwise evaluation of `kpTildeF`. -/
@[simp, grind =]
theorem kpTildeF_apply {K : Type*} [Ring K] {r l : ℕ} (f : Fin r → K) (m : Fin r → ℕ)
    (b : Fin l → K) (k : Fin l → ℕ) (q : Fin l) (j : Fin r) :
    kpTildeF f m b k q j = f j - b q + 1 - (k q : K) + (m j : K) := by rfl

/-- Upper parameter vector
`(-k_q + 1, -b_q - k_q + 1 + a, \tilde{f}_1, …, \tilde{f}_r, b^{(q)} - (b_q + k_q - 1) e_{l-1})`
of the `q`-th terminating hypergeometric series in the block-reversed Karp--Prilepkina formula. -/
def kpReformulatedUpper {K : Type*} [Ring K] {r l : ℕ} (a : K) (f : Fin r → K) (m : Fin r → ℕ)
    (b : Fin l → K) (k : Fin l → ℕ) (q : Fin l) : Fin ((r + (l - 1)) + 1 + 1) → K :=
  Fin.cons (-(k q : K) + 1)
    (Fin.cons (-b q - (k q : K) + 1 + a)
      (Fin.append (kpTildeF f m b k q)
        (removeEntry b q - (b q + (k q : K) - 1) • onesVec (l - 1))))

/-- Definitional expansion of `kpReformulatedUpper`. -/
theorem kpReformulatedUpper_def {K : Type*} [Ring K] {r l : ℕ} (a : K) (f : Fin r → K)
    (m : Fin r → ℕ) (b : Fin l → K) (k : Fin l → ℕ) (q : Fin l) :
    kpReformulatedUpper a f m b k q =
      Fin.cons (-(k q : K) + 1) (Fin.cons (-b q - (k q : K) + 1 + a)
        (Fin.append (kpTildeF f m b k q)
          (removeEntry b q - (b q + (k q : K) - 1) • onesVec (l - 1)))) := by rfl

/-- Coordinate `0` of `kpReformulatedUpper`. -/
@[simp, grind =]
theorem kpReformulatedUpper_zero {K : Type*} [Ring K] {r l : ℕ} (a : K) (f : Fin r → K)
    (m : Fin r → ℕ) (b : Fin l → K) (k : Fin l → ℕ) (q : Fin l) :
    kpReformulatedUpper a f m b k q 0 = -(k q : K) + 1 := by rfl

/-- Coordinate `1` of `kpReformulatedUpper`. -/
@[simp, grind =]
theorem kpReformulatedUpper_one {K : Type*} [Ring K] {r l : ℕ} (a : K) (f : Fin r → K)
    (m : Fin r → ℕ) (b : Fin l → K) (k : Fin l → ℕ) (q : Fin l) :
    kpReformulatedUpper a f m b k q 1 = -b q - (k q : K) + 1 + a := by rfl

/-- Left appended coordinates of `kpReformulatedUpper` corresponding to `\tilde{f}_j`. -/
@[simp, grind =]
theorem kpReformulatedUpper_succ_succ_castAdd {K : Type*} [Ring K] {r l : ℕ} (a : K)
    (f : Fin r → K) (m : Fin r → ℕ) (b : Fin l → K) (k : Fin l → ℕ) (q : Fin l) (j : Fin r) :
    kpReformulatedUpper a f m b k q (Fin.castAdd (l - 1) j).succ.succ =
      kpTildeF f m b k q j := by simp [kpReformulatedUpper_def]

/-- Right appended coordinates of `kpReformulatedUpper` corresponding to `b^{(q)}`. -/
@[simp, grind =]
theorem kpReformulatedUpper_succ_succ_natAdd {K : Type*} [Ring K] {r l : ℕ} (a : K)
    (f : Fin r → K) (m : Fin r → ℕ) (b : Fin l → K) (k : Fin l → ℕ) (q : Fin l)
    (v : Fin (l - 1)) :
    kpReformulatedUpper a f m b k q (Fin.natAdd r v).succ.succ =
      b (removeIndex q v) - (b q + (k q : K) - 1) := by simp [kpReformulatedUpper_def]

/-- Lower parameter vector
`(-b_q - k_q + 2, \tilde{f}_1 - m_1, …, \tilde{f}_r - m_r,
b^{(q)} + k^{(q)} - (b_q + k_q - 1) e_{l-1})`
of the `q`-th terminating hypergeometric series in the block-reversed Karp--Prilepkina formula. -/
def kpReformulatedLower {K : Type*} [Ring K] {r l : ℕ} (f : Fin r → K) (m : Fin r → ℕ)
    (b : Fin l → K) (k : Fin l → ℕ) (q : Fin l) : Fin ((r + (l - 1)) + 1) → K :=
  Fin.cons (-b q - (k q : K) + 2)
    (Fin.append (fun j ↦ kpTildeF f m b k q j - (m j : K))
      (removeEntry b q + (fun v : Fin (l - 1) ↦ ((removeEntry k q v : ℕ) : K)) -
        (b q + (k q : K) - 1) • onesVec (l - 1)))

/-- Definitional expansion of `kpReformulatedLower`. -/
theorem kpReformulatedLower_def {K : Type*} [Ring K] {r l : ℕ} (f : Fin r → K) (m : Fin r → ℕ)
    (b : Fin l → K) (k : Fin l → ℕ) (q : Fin l) :
    kpReformulatedLower f m b k q =
      Fin.cons (-b q - (k q : K) + 2)
        (Fin.append (fun j ↦ kpTildeF f m b k q j - (m j : K))
          (removeEntry b q + (fun v : Fin (l - 1) ↦ ((removeEntry k q v : ℕ) : K)) -
            (b q + (k q : K) - 1) • onesVec (l - 1))) := by rfl

/-- Coordinate `0` of `kpReformulatedLower`. -/
@[simp, grind =]
theorem kpReformulatedLower_zero {K : Type*} [Ring K] {r l : ℕ} (f : Fin r → K) (m : Fin r → ℕ)
    (b : Fin l → K) (k : Fin l → ℕ) (q : Fin l) :
    kpReformulatedLower f m b k q 0 = -b q - (k q : K) + 2 := by rfl

/-- Left appended coordinates of `kpReformulatedLower` corresponding to `\tilde{f}_j - m_j`. -/
@[simp, grind =]
theorem kpReformulatedLower_succ_castAdd {K : Type*} [Ring K] {r l : ℕ} (f : Fin r → K)
    (m : Fin r → ℕ) (b : Fin l → K) (k : Fin l → ℕ) (q : Fin l) (j : Fin r) :
    kpReformulatedLower f m b k q (Fin.castAdd (l - 1) j).succ =
      kpTildeF f m b k q j - (m j : K) := by simp [kpReformulatedLower_def]

/-- Right appended coordinates of `kpReformulatedLower` corresponding to `b^{(q)} + k^{(q)}`. -/
@[simp, grind =]
theorem kpReformulatedLower_succ_natAdd {K : Type*} [Ring K] {r l : ℕ} (f : Fin r → K)
    (m : Fin r → ℕ) (b : Fin l → K) (k : Fin l → ℕ) (q : Fin l) (v : Fin (l - 1)) :
    kpReformulatedLower f m b k q (Fin.natAdd r v).succ =
      b (removeIndex q v) + (k (removeIndex q v) : K) - (b q + (k q : K) - 1) := by
  simp [kpReformulatedLower_def]

/-- Upper parameter vector
`(-k_q + 1, b_q, -f_1 + b_q + 1, …, -f_r + b_q + 1, (b_q + 1) e_{l-1} - b^{(q)} - k^{(q)})`
of the intermediate unreversed `q`-th block hypergeometric series. -/
def kpUnreversedUpper {K : Type*} [Ring K] {r l : ℕ} (f : Fin r → K) (b : Fin l → K)
    (k : Fin l → ℕ) (q : Fin l) : Fin ((r + (l - 1)) + 1 + 1) → K :=
  Fin.cons (-(k q : K) + 1) (Fin.cons (b q)
    (Fin.append (fun j ↦ -f j + b q + 1)
      ((b q + 1) • onesVec (l - 1) - removeEntry b q -
        (fun v : Fin (l - 1) ↦ ((removeEntry k q v : ℕ) : K)))))

/-- Definitional expansion of `kpUnreversedUpper`. -/
theorem kpUnreversedUpper_def {K : Type*} [Ring K] {r l : ℕ} (f : Fin r → K) (b : Fin l → K)
    (k : Fin l → ℕ) (q : Fin l) :
    kpUnreversedUpper f b k q =
      Fin.cons (-(k q : K) + 1) (Fin.cons (b q)
        (Fin.append (fun j ↦ -f j + b q + 1)
          ((b q + 1) • onesVec (l - 1) - removeEntry b q -
            (fun v : Fin (l - 1) ↦ ((removeEntry k q v : ℕ) : K))))) := by rfl

/-- Coordinate `0` of `kpUnreversedUpper`. -/
@[simp, grind =]
theorem kpUnreversedUpper_zero {K : Type*} [Ring K] {r l : ℕ} (f : Fin r → K) (b : Fin l → K)
    (k : Fin l → ℕ) (q : Fin l) :
    kpUnreversedUpper f b k q 0 = -(k q : K) + 1 := by rfl

/-- Lower parameter vector
`(b_q + 1 - a, -f_1 + b_q - m_1 + 1, …, -f_r + b_q - m_r + 1, (b_q + 1) e_{l-1} - b^{(q)})`
of the intermediate unreversed `q`-th block hypergeometric series. -/
def kpUnreversedLower {K : Type*} [Ring K] {r l : ℕ} (a : K) (f : Fin r → K) (m : Fin r → ℕ)
    (b : Fin l → K) (q : Fin l) : Fin ((r + (l - 1)) + 1) → K :=
  Fin.cons (b q + 1 - a)
    (Fin.append (fun j ↦ -f j + b q - (m j : K) + 1)
      ((b q + 1) • onesVec (l - 1) - removeEntry b q))

/-- Definitional expansion of `kpUnreversedLower`. -/
theorem kpUnreversedLower_def {K : Type*} [Ring K] {r l : ℕ} (a : K) (f : Fin r → K)
    (m : Fin r → ℕ) (b : Fin l → K) (q : Fin l) :
    kpUnreversedLower a f m b q =
      Fin.cons (b q + 1 - a) (Fin.append (fun j ↦ -f j + b q - (m j : K) + 1)
        ((b q + 1) • onesVec (l - 1) - removeEntry b q)) := by rfl

/-- Coordinate `0` of `kpUnreversedLower`. -/
@[simp, grind =]
theorem kpUnreversedLower_zero {K : Type*} [Ring K] {r l : ℕ} (a : K) (f : Fin r → K)
    (m : Fin r → ℕ) (b : Fin l → K) (q : Fin l) :
    kpUnreversedLower a f m b q 0 = b q + 1 - a := by rfl

/-! ### 4. Block-Grouped and Slater-Reversed Karp--Prilepkina Identities -/

private lemma prod_univ_ite_one {M : Type*} [CommMonoid M] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (i₀ : ι) (g : ι → M) :
    (∏ i : ι, if i = i₀ then 1 else g i) = ∏ i ∈ Finset.univ.erase i₀, g i := by
  rw [← Finset.mul_prod_erase Finset.univ (fun i ↦ if i = i₀ then 1 else g i)
    (Finset.mem_univ i₀)]
  simp only [↓reduceIte, one_mul]
  exact Finset.prod_congr rfl fun i hi ↦
    ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.ne_of_mem_erase hi)

private lemma prod_sigma_erase {M : Type*} [CommMonoid M] {l : ℕ} {k : Fin l → ℕ}
    (q : Fin l) (s : Fin (k q)) (g : (Σ q' : Fin l, Fin (k q')) → M) :
    (∏ j ∈ Finset.univ.erase (⟨q, s⟩ : Σ q' : Fin l, Fin (k q')), g j) =
      (∏ s' ∈ Finset.univ.erase s, g ⟨q, s'⟩) *
        ∏ q' ∈ Finset.univ.erase q, ∏ s' : Fin (k q'), g ⟨q', s'⟩ := by
  classical
  rw [← prod_univ_ite_one (⟨q, s⟩ : Σ q' : Fin l, Fin (k q')) g, Fintype.prod_sigma,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ q)]
  refine congrArg₂ _ ?_ (Finset.prod_congr rfl fun q' hq' ↦ Finset.prod_congr rfl fun _ _ ↦
    ite_eq_right_iff.mpr fun h ↦ absurd (congrArg Sigma.fst h) (Finset.ne_of_mem_erase hq'))
  rw [← prod_univ_ite_one s (fun s' ↦ g ⟨q, s'⟩)]
  exact Finset.prod_congr rfl fun _ _ ↦ by simp

private lemma prod_range_succ_natCast {R : Type*} [CommRing R] (M : ℕ) :
    (∏ m ∈ Finset.range M, ((m + 1 : ℕ) : R)) = (M ! : R) := by
  induction M with
  | zero => simp
  | succ M ih => rw [Finset.prod_range_succ, ih, Nat.factorial_succ, Nat.cast_mul, mul_comm]

private lemma prod_range_natCast_sub_self {R : Type*} [CommRing R] (M : ℕ) :
    (∏ m ∈ Finset.range M, ((m : R) - (M : R))) = (-1 : R) ^ M * (M ! : R) := by
  rw [← Finset.prod_range_reflect]
  have h1 : ∀ m ∈ Finset.range M,
      (((M - 1 - m : ℕ) : R) - (M : R)) = (-1 : R) * ((m + 1 : ℕ) : R) := fun m hm ↦ by
    have hlt : m < M := Finset.mem_range.mp hm
    have hcast := congrArg (Nat.cast (R := R)) (show M - 1 - m + (m + 1) = M by omega)
    push_cast at hcast ⊢; linear_combination hcast
  rw [Finset.prod_congr rfl h1, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range,
    prod_range_succ_natCast]

private lemma prod_range_erase_natCast_sub {R : Type*} [CommRing R] :
    ∀ N m : ℕ, m ≤ N → (∏ u ∈ (Finset.range (N + 1)).erase m, ((u : R) - (m : R))) =
      (-1 : R) ^ m * (m ! : R) * (((N - m)! : R)) := by
  intro N; induction N with
  | zero => intro m hm; cases Nat.eq_zero_of_le_zero hm; simp [Finset.range_one]
  | succ N ih =>
    intro m hm; by_cases htop : m = N + 1
    · subst htop
      have her : (Finset.range (N + 1 + 1)).erase (N + 1) = Finset.range (N + 1) := by
        ext u; simp only [Finset.mem_erase, Finset.mem_range]; omega
      rw [her, prod_range_natCast_sub_self, Nat.sub_self, Nat.factorial_zero, Nat.cast_one,
        mul_one]
    · have her : (Finset.range (N + 1 + 1)).erase m =
          insert (N + 1) ((Finset.range (N + 1)).erase m) := by
        ext u; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_range]; omega
      rw [her, Finset.prod_insert (by simp [Finset.mem_erase, Finset.mem_range]), ih m (by omega)]
      have hcast := congrArg (Nat.cast (R := R)) (show (N + 1 - m) + m = N + 1 by omega)
      push_cast at hcast
      rw [show ((N + 1 : ℕ) : R) - (m : R) = ((N + 1 - m : ℕ) : R) by
          push_cast; linear_combination -hcast,
        show N + 1 - m = (N - m) + 1 by omega, Nat.factorial_succ, Nat.cast_mul]
      ring

private lemma prod_fin_erase_natCast_sub {R : Type*} [CommRing R] {K_len : ℕ}
    (hpos : 0 < K_len) (s : Fin K_len) :
    (∏ s' ∈ Finset.univ.erase s, (((s' : ℕ) : R) - ((s : ℕ) : R))) =
      (-1 : R) ^ (s : ℕ) * ((s : ℕ)! : R) * (((K_len - 1 - (s : ℕ))! : R)) := by
  have hmap : (Finset.univ.erase s).map ⟨Fin.val, Fin.val_injective⟩ =
      (Finset.range (K_len - 1 + 1)).erase (s : ℕ) := by
    ext u; simp only [Finset.mem_map, Finset.mem_erase, Finset.mem_univ, and_true,
      Function.Embedding.coeFn_mk, Finset.mem_range]
    exact ⟨fun ⟨s', hne, h⟩ ↦ ⟨fun hs ↦ hne (Fin.ext (h.trans hs)), by omega⟩,
      fun ⟨hne, hlt⟩ ↦ ⟨⟨u, by omega⟩, fun h ↦ hne (congrArg Fin.val h), rfl⟩⟩
  rw [← prod_range_erase_natCast_sub (K_len - 1) (s : ℕ) (by omega), ← hmap, Finset.prod_map]; rfl

private lemma factorial_mul_ascPochhammer_succ {R : Type*} [CommSemiring R] (M t : ℕ) :
    (M ! : R) * (ascPochhammer R t).eval ((M + 1 : ℕ) : R) = ((M + t)! : R) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [ascPochhammer_succ_eval, ← mul_assoc, ih, show M + (t + 1) = (M + t) + 1 by omega,
      Nat.factorial_succ, Nat.cast_mul]; push_cast; ring

private lemma ascPochhammer_eval_neg_natCast_mul_sub_factorial {R : Type*} [CommRing R]
    {N t : ℕ} (ht : t ≤ N) :
    (ascPochhammer R t).eval (-(N : R)) * (((N - t)! : R)) = (-1 : R) ^ t * (N ! : R) := by
  have h1 := Hypergeometric.ascPochhammer_eval_one_sub_sub_nat (R := R) t (((N - t + 1 : ℕ) : R))
  have hcast := congrArg (Nat.cast (R := R)) (show (N - t + 1) + t = N + 1 by omega)
  push_cast at hcast
  rw [show (1 : R) - (((N - t + 1 : ℕ) : R)) - (t : R) = -(N : R) by
      push_cast; linear_combination -hcast] at h1
  rw [h1, mul_assoc, mul_comm ((ascPochhammer R t).eval _) (((N - t)! : R)),
    factorial_mul_ascPochhammer_succ, Nat.sub_add_cancel ht]

private lemma ascPochhammer_eval_sub_nat_mul {R : Type*} [CommRing R] (u : R) (m s : ℕ) :
    (ascPochhammer R m).eval (u - (s : R)) * (ascPochhammer R s).eval (-u - (m : R) + 1) =
      (ascPochhammer R m).eval u * (ascPochhammer R s).eval (-u + 1) := by
  have h1 := Hypergeometric.ascPochhammer_eval_one_sub_sub_nat s (u - (s : R) + (m : R))
  rw [show 1 - (u - (s : R) + (m : R)) - (s : R) = -u - (m : R) + 1 by ring] at h1
  have h2 := Hypergeometric.ascPochhammer_eval_one_sub_sub_nat s (u - (s : R))
  rw [show 1 - (u - (s : R)) - (s : R) = -u + 1 by ring] at h2
  have ha := Hypergeometric.ascPochhammer_eval_add m s (u - (s : R))
  have hb := Hypergeometric.ascPochhammer_eval_add s m (u - (s : R))
  rw [sub_add_cancel, Nat.add_comm s m] at hb; rw [h1, h2]
  linear_combination (-1 : R) ^ s * ha.symm.trans hb

private lemma ascPochhammer_eval_add_nat_mul {R : Type*} [CommRing R] (w : R) (m t : ℕ) :
    (ascPochhammer R t).eval w * (ascPochhammer R m).eval (w + (t : R)) =
      (ascPochhammer R m).eval w * (ascPochhammer R t).eval (w + (m : R)) := by
  rw [← Hypergeometric.ascPochhammer_eval_add, ← Hypergeometric.ascPochhammer_eval_add,
    Nat.add_comm]

private lemma ascPochhammer_eval_eq_prod_fin {R : Type*} [CommSemiring R] (d : ℕ) (w : R) :
    (ascPochhammer R d).eval w = ∏ s : Fin d, (w + (s : ℕ)) := by
  rw [Fin.prod_univ_eq_prod_range (fun s : ℕ ↦ w + (s : R)) d]
  induction d with
  | zero => simp
  | succ d ih => rw [ascPochhammer_succ_eval, Finset.prod_range_succ, ih]

private lemma gamma_add_natCast (z : ℂ) (s : ℕ) (hz : ∀ n : ℕ, z + (n : ℂ) ≠ 0) :
    Complex.Gamma (z + (s : ℂ)) = Complex.Gamma z * (ascPochhammer ℂ s).eval z := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Nat.cast_succ, ← add_assoc, Complex.Gamma_add_one (z + (s : ℂ)) (hz s), ih,
      ascPochhammer_succ_eval]; ring

private lemma one_div_gamma_sub_natCast (z : ℂ) :
    ∀ t : ℕ, 1 / Complex.Gamma (z - (t : ℂ)) =
      (-1 : ℂ) ^ t * (ascPochhammer ℂ t).eval (1 - z) / Complex.Gamma z := by
  intro t; induction t with
  | zero => simp
  | succ t ih =>
    let w : ℂ := z - ((t + 1 : ℕ) : ℂ); change 1 / Complex.Gamma w = _
    by_cases hpol : ∃ n : ℕ, w = -(n : ℂ)
    · rcases hpol with ⟨n, hn⟩; rw [hn, Complex.Gamma_neg_nat_eq_zero n, div_zero]
      by_cases hle : t + 1 ≤ n
      · have hcast : ((n - (t + 1) : ℕ) : ℂ) + ((t + 1 : ℕ) : ℂ) = (n : ℂ) := by
          exact_mod_cast (show (n - (t + 1)) + (t + 1) = n by omega)
        rw [show z = -(((n - (t + 1) : ℕ) : ℂ)) by
            dsimp only [w] at hn; linear_combination hn + hcast,
          Complex.Gamma_neg_nat_eq_zero, div_zero]
      · have hzero : (ascPochhammer ℂ (t + 1)).eval (1 - z) = 0 := by
          rw [ascPochhammer_eval_eq_prod_fin]
          refine Finset.prod_eq_zero (Finset.mem_univ ⟨t - n, by omega⟩) ?_
          have hcast : ((t - n : ℕ) : ℂ) + (n : ℂ) + 1 = ((t + 1 : ℕ) : ℂ) := by
            exact_mod_cast (show (t - n) + n + 1 = t + 1 by omega)
          dsimp only [w] at hn; simp only; linear_combination -hn + hcast
        rw [hzero, mul_zero, zero_div]
    · push Not at hpol
      have hw0 : w ≠ 0 := by simpa using hpol 0
      have hw_ne : Complex.Gamma w ≠ 0 := Complex.Gamma_ne_zero hpol
      have hstep : Complex.Gamma (z - (t : ℂ)) = w * Complex.Gamma w := by
        rw [← show w + 1 = z - (t : ℂ) by dsimp only [w]; push_cast; ring,
          Complex.Gamma_add_one w hw0]
      rw [show 1 / Complex.Gamma w = w * (1 / Complex.Gamma (z - (t : ℂ))) by
          rw [hstep]; field_simp [hw0, hw_ne],
        ih, ascPochhammer_succ_eval,
        show w = -((1 - z) + (t : ℂ)) by dsimp only [w]; push_cast; ring, pow_succ]; ring

private lemma ascPochhammer_ne_zero_of_kpBeta {l d : ℕ} {b : Fin l → ℂ} {k : Fin l → ℕ}
    (hβ : Function.Injective (Complex.kpBeta b k)) {w : ℂ}
    (hw : ∀ s : Fin d, ∃ i j : Σ q : Fin l, Fin (k q), i ≠ j ∧
      w + (s : ℕ) = Complex.kpBeta b k i - Complex.kpBeta b k j) :
    (ascPochhammer ℂ d).eval w ≠ 0 := by
  rw [ascPochhammer_eval_eq_prod_fin]; refine Finset.prod_ne_zero_iff.mpr fun s _ ↦ ?_
  rcases hw s with ⟨i, j, hij, heq⟩; rw [heq]; exact sub_ne_zero.mpr (hβ.ne hij)

private lemma kp_cross_unrev_prefactor_ne_zero {l : ℕ} {b : Fin l → ℂ} {k : Fin l → ℕ}
    (hk_pos : ∀ q : Fin l, 0 < k q) (hβ : Function.Injective (Complex.kpBeta b k))
    {q v : Fin l} (hv : v ≠ q) : (ascPochhammer ℂ (k v)).eval (b v - b q) ≠ 0 :=
  ascPochhammer_ne_zero_of_kpBeta hβ fun s ↦
    ⟨⟨v, s⟩, ⟨q, ⟨0, hk_pos q⟩⟩, fun h ↦ hv (congrArg Sigma.fst h), by
      simp only [Complex.kpBeta_apply, Nat.cast_zero, add_zero]; ring⟩

private lemma kp_cross_unrev_lower_ne_zero {l : ℕ} {b : Fin l → ℂ} {k : Fin l → ℕ}
    (hk_pos : ∀ q : Fin l, 0 < k q) (hβ : Function.Injective (Complex.kpBeta b k))
    {q v : Fin l} (hv : v ≠ q) : (ascPochhammer ℂ (k q - 1)).eval (b q + 1 - b v) ≠ 0 := by
  have hkq := hk_pos q
  refine ascPochhammer_ne_zero_of_kpBeta hβ fun s ↦
    ⟨⟨q, ⟨(s : ℕ) + 1, by omega⟩⟩, ⟨v, ⟨0, hk_pos v⟩⟩, fun h ↦ hv.symm (congrArg Sigma.fst h), ?_⟩
  simp only [Complex.kpBeta_apply, Nat.cast_add, Nat.cast_one, Nat.cast_zero, add_zero]; ring

private lemma kp_cross_rev_prefactor_ne_zero {l : ℕ} {b : Fin l → ℂ} {k : Fin l → ℕ}
    (hk_pos : ∀ q : Fin l, 0 < k q) (hβ : Function.Injective (Complex.kpBeta b k))
    {q v : Fin l} (hv : v ≠ q) :
    (ascPochhammer ℂ (k v)).eval (b v - b q - (k q : ℂ) + 1) ≠ 0 := by
  have hkq := hk_pos q
  refine ascPochhammer_ne_zero_of_kpBeta hβ fun s ↦
    ⟨⟨v, s⟩, ⟨q, ⟨k q - 1, by omega⟩⟩, fun h ↦ hv (congrArg Sigma.fst h), ?_⟩
  simp only [Complex.kpBeta_apply, Nat.cast_sub hkq, Nat.cast_one]; ring

private lemma kp_cross_rev_lower_ne_zero {l : ℕ} {b : Fin l → ℂ} {k : Fin l → ℕ}
    (hk_pos : ∀ q : Fin l, 0 < k q) (hβ : Function.Injective (Complex.kpBeta b k))
    {q v : Fin l} (hv : v ≠ q) :
    (ascPochhammer ℂ (k q - 1)).eval (b v + (k v : ℂ) - (b q + (k q : ℂ) - 1)) ≠ 0 := by
  have hkq := hk_pos q; have hkv := hk_pos v
  refine ascPochhammer_ne_zero_of_kpBeta hβ fun r ↦
    ⟨⟨v, ⟨k v - 1, by omega⟩⟩, ⟨q, ⟨k q - 2 - (r : ℕ), by omega⟩⟩,
      fun h ↦ hv (congrArg Sigma.fst h), ?_⟩
  have hcast : ((k q - 2 - (r : ℕ) : ℕ) : ℂ) + (r : ℕ) + 2 = (k q : ℂ) := by
    exact_mod_cast (show (k q - 2 - (r : ℕ)) + (r : ℕ) + 2 = k q by omega)
  simp only [Complex.kpBeta_apply, Nat.cast_sub hkv, Nat.cast_one]; linear_combination hcast

private noncomputable def kpBlockTerm {r l : ℕ} (a : ℂ) (f : Fin r → ℂ) (m : Fin r → ℕ)
    (b : Fin l → ℂ) (k : Fin l → ℕ) (q : Fin l) (u : ℕ) : ℂ :=
  (Complex.Gamma (b q + (u : ℂ)) / Complex.Gamma (b q + (u : ℂ) - a + 1)) *
    ((∏ j : Fin r, (ascPochhammer ℂ (m j)).eval (f j - (b q + (u : ℂ)))) /
      (((-1 : ℂ) ^ u * (u ! : ℂ) * (((k q - 1 - u)! : ℂ))) *
        ∏ v ∈ Finset.univ.erase q, (ascPochhammer ℂ (k v)).eval (b v - b q - (u : ℂ))))

private lemma kp_block_sum_eq_sum_range {r l : ℕ} (a : ℂ) (f : Fin r → ℂ) (m : Fin r → ℕ)
    (b : Fin l → ℂ) (k : Fin l → ℕ) {q : Fin l} (hkq : 0 < k q) :
    (∑ s : Fin (k q),
        (Complex.Gamma (Complex.kpBeta b k ⟨q, s⟩) /
          Complex.Gamma (Complex.kpBeta b k ⟨q, s⟩ - a + 1)) *
        ((∏ j : Fin r, (ascPochhammer ℂ (m j)).eval (f j - Complex.kpBeta b k ⟨q, s⟩)) /
          ∏ i ∈ Finset.univ.erase (⟨q, s⟩ : Σ q', Fin (k q')),
            (Complex.kpBeta b k i - Complex.kpBeta b k ⟨q, s⟩))) =
      ∑ u ∈ Finset.range (k q), kpBlockTerm a f m b k q u := by
  have hcongr : ∀ s : Fin (k q),
      (Complex.Gamma (Complex.kpBeta b k ⟨q, s⟩) /
          Complex.Gamma (Complex.kpBeta b k ⟨q, s⟩ - a + 1)) *
        ((∏ j : Fin r, (ascPochhammer ℂ (m j)).eval (f j - Complex.kpBeta b k ⟨q, s⟩)) /
          ∏ i ∈ Finset.univ.erase (⟨q, s⟩ : Σ q', Fin (k q')),
            (Complex.kpBeta b k i - Complex.kpBeta b k ⟨q, s⟩)) =
        kpBlockTerm a f m b k q (s : ℕ) := fun s ↦ by
    rw [prod_sigma_erase]
    have hsame : (∏ s' ∈ Finset.univ.erase s,
        (Complex.kpBeta b k ⟨q, s'⟩ - Complex.kpBeta b k ⟨q, s⟩)) =
        (-1 : ℂ) ^ (s : ℕ) * ((s : ℕ)! : ℂ) * (((k q - 1 - (s : ℕ))! : ℂ)) := by
      rw [Finset.prod_congr rfl fun s' _ ↦
        (by simp only [Complex.kpBeta_apply]; ring :
          Complex.kpBeta b k ⟨q, s'⟩ - Complex.kpBeta b k ⟨q, s⟩ =
            ((s' : ℕ) : ℂ) - ((s : ℕ) : ℂ)),
        prod_fin_erase_natCast_sub hkq s]
    have hcross : (∏ v ∈ Finset.univ.erase q, ∏ s' : Fin (k v),
        (Complex.kpBeta b k ⟨v, s'⟩ - Complex.kpBeta b k ⟨q, s⟩)) =
        ∏ v ∈ Finset.univ.erase q, (ascPochhammer ℂ (k v)).eval (b v - b q - ((s : ℕ) : ℂ)) :=
      Finset.prod_congr rfl fun v _ ↦ by
        rw [ascPochhammer_eval_eq_prod_fin]
        exact Finset.prod_congr rfl fun _ _ ↦ by simp only [Complex.kpBeta_apply]; ring
    rw [hsame, hcross]; simp only [Complex.kpBeta_apply, kpBlockTerm]
  rw [Finset.sum_congr rfl fun s _ ↦ hcongr s,
    Fin.sum_univ_eq_sum_range (kpBlockTerm a f m b k q) (k q)]

private lemma neg_one_pow_sq {K : Type*} [Ring K] (n : ℕ) : ((-1 : K) ^ n) ^ 2 = 1 := by
  rw [sq, ← pow_add, ← two_mul, pow_mul]; norm_num

private lemma kp_block_sum_eq_unreversed {r l : ℕ} (a : ℂ) (f : Fin r → ℂ) (m : Fin r → ℕ)
    (b : Fin l → ℂ) (k : Fin l → ℕ) (q : Fin l) (hk_pos : ∀ q', 0 < k q')
    (hβ : Function.Injective (Complex.kpBeta b k)) (hb_q : ∀ n : ℕ, b q + n ≠ 0)
    (hba_q : ∀ n : ℕ, b q + 1 - a + n ≠ 0)
    (hunrev_q : ∀ j : Fin r,
      (ascPochhammer ℂ (k q - 1)).eval (-f j + b q - (m j : ℂ) + 1) ≠ 0) :
    (∑ s : Fin (k q),
        (Complex.Gamma (Complex.kpBeta b k ⟨q, s⟩) /
          Complex.Gamma (Complex.kpBeta b k ⟨q, s⟩ - a + 1)) *
        ((∏ j : Fin r, (ascPochhammer ℂ (m j)).eval (f j - Complex.kpBeta b k ⟨q, s⟩)) /
          ∏ i ∈ Finset.univ.erase (⟨q, s⟩ : Σ q', Fin (k q')),
            (Complex.kpBeta b k i - Complex.kpBeta b k ⟨q, s⟩))) =
      (((∏ j : Fin r, (ascPochhammer ℂ (m j)).eval (f j - b q)) * Complex.Gamma (b q)) /
        (((k q - 1)! : ℂ) *
          (∏ v ∈ Finset.univ.erase q, (ascPochhammer ℂ (k v)).eval (b v - b q)) *
          Complex.Gamma (b q + 1 - a))) *
      Hypergeometric.generalized (kpUnreversedUpper f b k q) (kpUnreversedLower a f m b q) 1 := by
  let N : ℕ := k q - 1
  have hkq : 0 < k q := hk_pos q
  have hN_cast : -(k q : ℂ) + 1 = -(N : ℂ) := by rw [show k q = N + 1 by omega]; push_cast; ring
  have hup0 : kpUnreversedUpper f b k q 0 = -(N : ℂ) := by rw [kpUnreversedUpper_zero, hN_cast]
  rw [kp_block_sum_eq_sum_range a f m b k hkq,
    show Finset.range (k q) = Finset.range (N + 1) by rw [show k q = N + 1 by omega],
    ← Hypergeometric.terminatingGeneralized_eq_generalized _ 1 hup0,
    Hypergeometric.terminatingGeneralized_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u hu ↦ ?_
  have huN : u ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hu)
  have hGb := gamma_add_natCast (b q) u hb_q
  have hGba : Complex.Gamma (b q + (u : ℂ) - a + 1) =
      Complex.Gamma (b q + 1 - a) * (ascPochhammer ℂ u).eval (b q + 1 - a) := by
    rw [show b q + (u : ℂ) - a + 1 = (b q + 1 - a) + (u : ℂ) by ring]
    exact gamma_add_natCast (b q + 1 - a) u hba_q
  have hGba_ne : Complex.Gamma (b q + 1 - a) ≠ 0 :=
    Complex.Gamma_ne_zero fun n hn ↦ hba_q n (by linear_combination hn)
  have hpba_ne : (ascPochhammer ℂ u).eval (b q + 1 - a) ≠ 0 := by
    rw [ascPochhammer_eval_eq_prod_fin]; exact Finset.prod_ne_zero_iff.mpr fun s _ ↦ hba_q s
  have hpf_ne : (∏ j : Fin r, (ascPochhammer ℂ u).eval (-f j + b q - (m j : ℂ) + 1)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ ↦
      Hypergeometric.ascPochhammer_eval_ne_zero_of_le huN (hunrev_q j)
  have hpb_pre_ne : (∏ v ∈ Finset.univ.erase q, (ascPochhammer ℂ (k v)).eval (b v - b q)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun v hv ↦
      kp_cross_unrev_prefactor_ne_zero hk_pos hβ (Finset.ne_of_mem_erase hv)
  have hpb_low_ne :
      (∏ v : Fin (l - 1), (ascPochhammer ℂ u).eval (b q + 1 - b (removeIndex q v))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun v _ ↦
      Hypergeometric.ascPochhammer_eval_ne_zero_of_le huN
        (kp_cross_unrev_lower_ne_zero hk_pos hβ (removeIndex_ne q v))
  have hpb_u_ne :
      (∏ v ∈ Finset.univ.erase q, (ascPochhammer ℂ (k v)).eval (b v - b q - (u : ℂ))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun v hv ↦
      ascPochhammer_ne_zero_of_kpBeta hβ fun s' ↦
        ⟨⟨v, s'⟩, ⟨q, ⟨u, by omega⟩⟩, fun h ↦ Finset.ne_of_mem_erase hv (congrArg Sigma.fst h),
          by simp only [Complex.kpBeta_apply]; ring⟩
  have hfu_ne : (u ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr u.factorial_ne_zero
  have hfNu_ne : (((N - u)! : ℂ)) ≠ 0 := Nat.cast_ne_zero.mpr (N - u).factorial_ne_zero
  have hfN_ne : ((N ! : ℂ)) ≠ 0 := Nat.cast_ne_zero.mpr N.factorial_ne_zero
  have hsign_ne : (-1 : ℂ) ^ u ≠ 0 := pow_ne_zero u (neg_ne_zero.mpr one_ne_zero)
  have hf_div : (∏ j : Fin r, (ascPochhammer ℂ (m j)).eval (f j - (b q + (u : ℂ)))) =
      (∏ j : Fin r, (ascPochhammer ℂ (m j)).eval (f j - b q)) *
        (∏ j : Fin r, (ascPochhammer ℂ u).eval (-f j + b q + 1)) /
        (∏ j : Fin r, (ascPochhammer ℂ u).eval (-f j + b q - (m j : ℂ) + 1)) := by
    refine eq_div_of_mul_eq hpf_ne ?_; rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    simpa only [show f j - b q - (u : ℂ) = f j - (b q + (u : ℂ)) by ring,
      show -(f j - b q) - (m j : ℂ) + 1 = -f j + b q - (m j : ℂ) + 1 by ring,
      show -(f j - b q) + 1 = -f j + b q + 1 by ring] using
        ascPochhammer_eval_sub_nat_mul (f j - b q) (m j) u
  have hb_div : (∏ v : Fin (l - 1),
        (ascPochhammer ℂ u).eval (b q + 1 - b (removeIndex q v) - (k (removeIndex q v) : ℂ))) =
      (∏ v ∈ Finset.univ.erase q, (ascPochhammer ℂ (k v)).eval (b v - b q)) *
        (∏ v : Fin (l - 1), (ascPochhammer ℂ u).eval (b q + 1 - b (removeIndex q v))) /
        (∏ v ∈ Finset.univ.erase q, (ascPochhammer ℂ (k v)).eval (b v - b q - (u : ℂ))) := by
    refine eq_div_of_mul_eq hpb_u_ne ?_
    rw [mul_comm,
      ← prod_removeIndex q (fun v ↦ (ascPochhammer ℂ (k v)).eval (b v - b q - (u : ℂ))),
      ← prod_removeIndex q (fun v ↦ (ascPochhammer ℂ (k v)).eval (b v - b q)),
      ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun v _ ↦ ?_
    simpa only [
      show -(b (removeIndex q v) - b q) - (k (removeIndex q v) : ℂ) + 1 =
        b q + 1 - b (removeIndex q v) - (k (removeIndex q v) : ℂ) by ring,
      show -(b (removeIndex q v) - b q) + 1 = b q + 1 - b (removeIndex q v) by ring] using
        ascPochhammer_eval_sub_nat_mul (b (removeIndex q v) - b q) (k (removeIndex q v)) u
  have hneg_div :
      (ascPochhammer ℂ u).eval (-(N : ℂ)) = (-1 : ℂ) ^ u * (N ! : ℂ) / ((N - u)! : ℂ) :=
    eq_div_of_mul_eq hfNu_ne (ascPochhammer_eval_neg_natCast_mul_sub_factorial (R := ℂ) huN)
  rw [kpBlockTerm, Hypergeometric.generalizedCoeff_def, one_pow, mul_one, kpUnreversedUpper_def,
    kpUnreversedLower_def, Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_succ,
    Fin.prod_univ_add, Fin.prod_univ_add]
  simp only [Fin.cons_zero, Fin.cons_succ, Fin.append_left, Fin.append_right, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul, onesVec_apply, mul_one, removeEntry_apply, hN_cast]
  dsimp only [N] at *; rw [hGb, hGba, hf_div, hb_div, hneg_div]
  field_simp [hGba_ne, hpba_ne, hpf_ne, hpb_pre_ne, hpb_low_ne, hpb_u_ne, hfu_ne, hfNu_ne, hfN_ne,
    hsign_ne]
  rw [neg_one_pow_sq]; ring

/-- Intermediate block-grouped unreversed Karp--Prilepkina summation formula obtained by splitting
the `kpBeta` sum across blocks `q : Fin l` prior to Slater reversal. -/
theorem karpPrilepkina_unreversed_blocks {r l : ℕ}
    (a : ℂ) (f : Fin r → ℂ) (m : Fin r → ℕ) (b : Fin l → ℂ) (k : Fin l → ℕ)
    (hk_pos : ∀ q : Fin l, 0 < k q) (hβ : Function.Injective (Complex.kpBeta b k))
    (hf : ∀ j : Fin r, ∀ n : ℕ, f j + n ≠ 0) (hb : ∀ q : Fin l, ∀ n : ℕ, b q + n ≠ 0)
    (ha : ∀ n : ℕ, 1 - a ≠ -(n : ℂ)) (hba : ∀ q : Fin l, ∀ n : ℕ, b q + 1 - a + n ≠ 0)
    (hunrev : ∀ q : Fin l, ∀ j : Fin r,
      (ascPochhammer ℂ (k q - 1)).eval (-f j + b q - (m j : ℂ) + 1) ≠ 0)
    (hconv : 0 < ((multiIndexNorm k : ℂ) - a - (multiIndexNorm m : ℂ)).re) :
    Hypergeometric.generalized (Complex.kpUpper a f m b) (Complex.kpLower f b k) 1 =
      Complex.Gamma (1 - a) *
        ((∏ q : Fin l, (ascPochhammer ℂ (k q)).eval (b q)) /
          (∏ j : Fin r, (ascPochhammer ℂ (m j)).eval (f j))) *
        ∑ q : Fin l,
          (((∏ j : Fin r, (ascPochhammer ℂ (m j)).eval (f j - b q)) * Complex.Gamma (b q)) /
            (((k q - 1)! : ℂ) *
              (∏ v ∈ Finset.univ.erase q, (ascPochhammer ℂ (k v)).eval (b v - b q)) *
              Complex.Gamma (b q + 1 - a))) *
          Hypergeometric.generalized
            (kpUnreversedUpper f b k q) (kpUnreversedLower a f m b q) 1 := by
  rw [karpPrilepkina_theorem a f m b k hβ hf hb ha hconv, Fintype.sum_sigma]
  exact congrArg _ (Finset.sum_congr rfl fun q _ ↦
    kp_block_sum_eq_unreversed a f m b k q hk_pos hβ (hb q) (hba q) (hunrev q))

/-- Slater's unit-argument reversal (`Hypergeometric.generalized_reversal_one`) transforms the
unreversed `q`-th block hypergeometric series into the reversed `q`-th block hypergeometric
series. -/
theorem kpUnreversed_generalized_eq_reformulated {r l : ℕ}
    (a : ℂ) (f : Fin r → ℂ) (m : Fin r → ℕ) (b : Fin l → ℂ) (k : Fin l → ℕ) (q : Fin l)
    (hk_pos : ∀ q' : Fin l, 0 < k q') (hβ : Function.Injective (Complex.kpBeta b k))
    (hb_q : ∀ n : ℕ, b q + n ≠ 0) (hba_q : ∀ n : ℕ, b q + 1 - a + n ≠ 0)
    (hrev_q : ∀ j : Fin r,
      (ascPochhammer ℂ (k q - 1)).eval (kpTildeF f m b k q j - (m j : ℂ)) ≠ 0)
    (hunrev_q : ∀ j : Fin r,
      (ascPochhammer ℂ (k q - 1)).eval (-f j + b q - (m j : ℂ) + 1) ≠ 0) :
    Hypergeometric.generalized (kpUnreversedUpper f b k q) (kpUnreversedLower a f m b q) 1 =
      (-1 : ℂ) ^ (k q - 1) *
        (((ascPochhammer ℂ (k q - 1)).eval (b q) *
            (∏ j : Fin r, (ascPochhammer ℂ (k q - 1)).eval (-f j + b q + 1)) *
            (∏ v : Fin (l - 1),
              (ascPochhammer ℂ (k q - 1)).eval
                (b q + 1 - b (removeIndex q v) - (k (removeIndex q v) : ℂ)))) /
          ((ascPochhammer ℂ (k q - 1)).eval (b q + 1 - a) *
            (∏ j : Fin r, (ascPochhammer ℂ (k q - 1)).eval (-f j + b q - (m j : ℂ) + 1)) *
            (∏ v : Fin (l - 1),
              (ascPochhammer ℂ (k q - 1)).eval (b q + 1 - b (removeIndex q v))))) *
        Hypergeometric.generalized
          (kpReformulatedUpper a f m b k q) (kpReformulatedLower f m b k q) 1 := by
  let N : ℕ := k q - 1
  have hN_cast : ((N : ℂ)) = (k q : ℂ) - 1 := by
    dsimp only [N]; rw [Nat.cast_sub (hk_pos q), Nat.cast_one]
  let uTail : Fin ((r + (l - 1)) + 1) → ℂ :=
    Fin.cons (b q) (Fin.append (fun j ↦ -f j + b q + 1)
      ((b q + 1) • onesVec (l - 1) - removeEntry b q -
        (fun v : Fin (l - 1) ↦ ((removeEntry k q v : ℕ) : ℂ))))
  let vTail : Fin ((r + (l - 1)) + 1) → ℂ := kpUnreversedLower a f m b q
  have hup_eq : kpUnreversedUpper f b k q = Fin.cons (-(N : ℂ)) uTail := by
    funext i; refine Fin.cases ?_ (fun _ ↦ rfl) i
    simp only [kpUnreversedUpper_zero, Fin.cons_zero, hN_cast]; ring
  have hu_ne : ∀ i : Fin ((r + (l - 1)) + 1), (ascPochhammer ℂ N).eval (uTail i) ≠ 0 := by
    refine Fin.cases ?_ (fun i ↦ Fin.addCases (fun j ↦ ?_) (fun v ↦ ?_) i)
    · simp only [uTail, Fin.cons_zero]; rw [ascPochhammer_eval_eq_prod_fin]
      exact Finset.prod_ne_zero_iff.mpr fun s _ ↦ hb_q s
    · simp only [uTail, Fin.cons_succ, Fin.append_left]
      have href := Hypergeometric.ascPochhammer_eval_one_sub_sub_nat N (-f j + b q + 1)
      rw [show 1 - (-f j + b q + 1) - (N : ℂ) = kpTildeF f m b k q j - (m j : ℂ) by
        rw [kpTildeF_apply, hN_cast]; ring] at href
      exact right_ne_zero_of_mul (href ▸ hrev_q j)
    · simp only [uTail, Fin.cons_succ, Fin.append_right, Pi.sub_apply, Pi.smul_apply,
        smul_eq_mul, onesVec_apply, mul_one, removeEntry_apply]
      have href := Hypergeometric.ascPochhammer_eval_one_sub_sub_nat N
        (b q + 1 - b (removeIndex q v) - (k (removeIndex q v) : ℂ))
      rw [show 1 - (b q + 1 - b (removeIndex q v) - (k (removeIndex q v) : ℂ)) - (N : ℂ) =
        b (removeIndex q v) + (k (removeIndex q v) : ℂ) - (b q + (k q : ℂ) - 1) by
          rw [hN_cast]; ring] at href
      exact right_ne_zero_of_mul
        (href ▸ kp_cross_rev_lower_ne_zero hk_pos hβ (removeIndex_ne q v))
  have hv_ne : ∀ i : Fin ((r + (l - 1)) + 1), (ascPochhammer ℂ N).eval (vTail i) ≠ 0 := by
    refine Fin.cases ?_ (fun i ↦ Fin.addCases (fun j ↦ ?_) (fun v ↦ ?_) i)
    · simp only [vTail, kpUnreversedLower_zero]; rw [ascPochhammer_eval_eq_prod_fin]
      exact Finset.prod_ne_zero_iff.mpr fun s _ ↦ hba_q s
    · simp only [vTail, kpUnreversedLower_def, Fin.cons_succ, Fin.append_left]; exact hunrev_q j
    · simp only [vTail, kpUnreversedLower_def, Fin.cons_succ, Fin.append_right, Pi.sub_apply,
        Pi.smul_apply, smul_eq_mul, onesVec_apply, mul_one, removeEntry_apply]
      exact kp_cross_unrev_lower_ne_zero hk_pos hβ (removeIndex_ne q v)
  rw [hup_eq, Hypergeometric.generalized_reversal_one N uTail vTail hu_ne hv_ne]
  have hup_rev : Fin.cons (-(N : ℂ)) (fun j ↦ 1 - vTail j - (N : ℂ)) =
      kpReformulatedUpper a f m b k q := by
    funext i; refine Fin.cases ?_ (fun i' ↦ Fin.cases ?_ (fun i'' ↦ Fin.addCases (fun j ↦ ?_)
      (fun v ↦ ?_) i'') i') i
    · simp only [Fin.cons_zero, kpReformulatedUpper_zero, hN_cast]; ring
    · simp [vTail, hN_cast]; ring
    · simp only [Fin.cons_succ, vTail, kpUnreversedLower_def, Fin.append_left,
        kpReformulatedUpper_succ_succ_castAdd, kpTildeF_apply, hN_cast]; ring
    · simp only [Fin.cons_succ, vTail, kpUnreversedLower_def, Fin.append_right, Pi.sub_apply,
        Pi.smul_apply, smul_eq_mul, onesVec_apply, mul_one, removeEntry_apply,
        kpReformulatedUpper_succ_succ_natAdd, hN_cast]; ring
  have hlo_rev : (fun i ↦ 1 - uTail i - (N : ℂ)) = kpReformulatedLower f m b k q := by
    funext i; refine Fin.cases ?_ (fun i' ↦ Fin.addCases (fun j ↦ ?_) (fun v ↦ ?_) i') i
    · simp only [uTail, Fin.cons_zero, kpReformulatedLower_zero, hN_cast]; ring
    · simp only [uTail, Fin.cons_succ, Fin.append_left, kpReformulatedLower_succ_castAdd,
        kpTildeF_apply, hN_cast]; ring
    · simp only [uTail, Fin.cons_succ, Fin.append_right, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        onesVec_apply, mul_one, removeEntry_apply, kpReformulatedLower_succ_natAdd, hN_cast]; ring
  rw [hup_rev, hlo_rev]; congr 2
  rw [Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_add, Fin.prod_univ_add]
  simp only [uTail, vTail, kpUnreversedLower_def, Fin.cons_zero, Fin.cons_succ, Fin.append_left,
    Fin.append_right, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, onesVec_apply, mul_one,
    removeEntry_apply, N]; ring

private lemma kp_block_sum_eq_reformulated {r l : ℕ} (a : ℂ) (f : Fin r → ℂ) (m : Fin r → ℕ)
    (b : Fin l → ℂ) (k : Fin l → ℕ) (q : Fin l) (hk_pos : ∀ q', 0 < k q')
    (hβ : Function.Injective (Complex.kpBeta b k)) (hb_q : ∀ n : ℕ, b q + n ≠ 0)
    (hrev_q : ∀ j : Fin r,
      (ascPochhammer ℂ (k q - 1)).eval (kpTildeF f m b k q j - (m j : ℂ)) ≠ 0) :
    (∑ s : Fin (k q),
        (Complex.Gamma (Complex.kpBeta b k ⟨q, s⟩) /
          Complex.Gamma (Complex.kpBeta b k ⟨q, s⟩ - a + 1)) *
        ((∏ j : Fin r, (ascPochhammer ℂ (m j)).eval (f j - Complex.kpBeta b k ⟨q, s⟩)) /
          ∏ i ∈ Finset.univ.erase (⟨q, s⟩ : Σ q', Fin (k q')),
            (Complex.kpBeta b k i - Complex.kpBeta b k ⟨q, s⟩))) =
      (((-1 : ℂ) ^ (k q - 1) *
          (∏ j : Fin r, (ascPochhammer ℂ (m j)).eval (kpTildeF f m b k q j - (m j : ℂ))) *
          Complex.Gamma (b q + (k q : ℂ) - 1)) /
        (((k q - 1)! : ℂ) *
          (∏ v ∈ Finset.univ.erase q,
            (ascPochhammer ℂ (k v)).eval (b v - b q - (k q : ℂ) + 1)) *
          Complex.Gamma (b q + (k q : ℂ) - a))) *
      Hypergeometric.generalized
        (kpReformulatedUpper a f m b k q) (kpReformulatedLower f m b k q) 1 := by
  let N : ℕ := k q - 1
  have hkq : 0 < k q := hk_pos q
  have hN_cast : ((N : ℂ)) = (k q : ℂ) - 1 := by
    dsimp only [N]; rw [Nat.cast_sub hkq, Nat.cast_one]
  have hup0 : kpReformulatedUpper a f m b k q 0 = -(N : ℂ) := by
    rw [kpReformulatedUpper_zero, hN_cast]; ring
  rw [kp_block_sum_eq_sum_range a f m b k hkq,
    show Finset.range (k q) = Finset.range (N + 1) by rw [show k q = N + 1 by omega],
    ← Finset.sum_range_reflect, ← Hypergeometric.terminatingGeneralized_eq_generalized _ 1 hup0,
    Hypergeometric.terminatingGeneralized_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  have htN : t ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
  rw [show N + 1 - 1 - t = N - t by omega]
  have hNt_cast : ((N - t : ℕ) : ℂ) = (k q : ℂ) - 1 - (t : ℂ) := by rw [Nat.cast_sub htN, hN_cast]
  have hb_Nt : ∀ n : ℕ, (b q + ((N - t : ℕ) : ℂ)) + (n : ℂ) ≠ 0 := fun n ↦ by
    simpa only [add_assoc, ← Nat.cast_add] using hb_q ((N - t) + n)
  have hGb_step : Complex.Gamma (b q + (k q : ℂ) - 1) = Complex.Gamma (b q + ((N - t : ℕ) : ℂ)) *
      (ascPochhammer ℂ t).eval (b q + ((N - t : ℕ) : ℂ)) := by
    rw [show b q + (k q : ℂ) - 1 = (b q + ((N - t : ℕ) : ℂ)) + (t : ℂ) by rw [hNt_cast]; ring]
    exact gamma_add_natCast (b q + ((N - t : ℕ) : ℂ)) t hb_Nt
  have hb_ref : (ascPochhammer ℂ t).eval (-b q - (k q : ℂ) + 2) =
      (-1 : ℂ) ^ t * (ascPochhammer ℂ t).eval (b q + ((N - t : ℕ) : ℂ)) := by
    have h1 := Hypergeometric.ascPochhammer_eval_one_sub_sub_nat t (b q + ((N - t : ℕ) : ℂ))
    rwa [show 1 - (b q + ((N - t : ℕ) : ℂ)) - (t : ℂ) = -b q - (k q : ℂ) + 2 by
      rw [hNt_cast]; ring] at h1
  have hpb0_ne : (ascPochhammer ℂ t).eval (-b q - (k q : ℂ) + 2) ≠ 0 := by
    rw [hb_ref]; refine mul_ne_zero (pow_ne_zero t (neg_ne_zero.mpr one_ne_zero)) ?_
    rw [ascPochhammer_eval_eq_prod_fin]; exact Finset.prod_ne_zero_iff.mpr fun s _ ↦ hb_Nt s
  have hGb_eq : Complex.Gamma (b q + ((N - t : ℕ) : ℂ)) =
      (-1 : ℂ) ^ t * Complex.Gamma (b q + (k q : ℂ) - 1) /
        (ascPochhammer ℂ t).eval (-b q - (k q : ℂ) + 2) := by
    rw [eq_div_iff hpb0_ne, hb_ref, hGb_step]; ring
  have hGba_inv : 1 / Complex.Gamma (b q + ((N - t : ℕ) : ℂ) - a + 1) =
      (-1 : ℂ) ^ t * (ascPochhammer ℂ t).eval (-b q - (k q : ℂ) + 1 + a) /
        Complex.Gamma (b q + (k q : ℂ) - a) := by
    rw [show b q + ((N - t : ℕ) : ℂ) - a + 1 = (b q + (k q : ℂ) - a) - (t : ℂ) by
        rw [hNt_cast]; ring, one_div_gamma_sub_natCast,
      show 1 - (b q + (k q : ℂ) - a) = -b q - (k q : ℂ) + 1 + a by ring]
  have hpf_ne :
      (∏ j : Fin r, (ascPochhammer ℂ t).eval (kpTildeF f m b k q j - (m j : ℂ))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ ↦
      Hypergeometric.ascPochhammer_eval_ne_zero_of_le htN (hrev_q j)
  have hpb_pre_ne : (∏ v ∈ Finset.univ.erase q,
      (ascPochhammer ℂ (k v)).eval (b v - b q - (k q : ℂ) + 1)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun v hv ↦
      kp_cross_rev_prefactor_ne_zero hk_pos hβ (Finset.ne_of_mem_erase hv)
  have hpb_low_ne : (∏ v : Fin (l - 1), (ascPochhammer ℂ t).eval
      (b (removeIndex q v) + (k (removeIndex q v) : ℂ) - (b q + (k q : ℂ) - 1))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun v _ ↦ Hypergeometric.ascPochhammer_eval_ne_zero_of_le htN
      (kp_cross_rev_lower_ne_zero hk_pos hβ (removeIndex_ne q v))
  have hpb_Nt_ne : (∏ v ∈ Finset.univ.erase q,
      (ascPochhammer ℂ (k v)).eval (b v - b q - ((N - t : ℕ) : ℂ))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun v hv ↦ ascPochhammer_ne_zero_of_kpBeta hβ fun s' ↦
      ⟨⟨v, s'⟩, ⟨q, ⟨N - t, by omega⟩⟩, fun h ↦ Finset.ne_of_mem_erase hv (congrArg Sigma.fst h),
        by simp only [Complex.kpBeta_apply]; ring⟩
  have hft_ne : (t ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr t.factorial_ne_zero
  have hfNt_ne : (((N - t)! : ℂ)) ≠ 0 := Nat.cast_ne_zero.mpr (N - t).factorial_ne_zero
  have hfN_ne : ((N ! : ℂ)) ≠ 0 := Nat.cast_ne_zero.mpr N.factorial_ne_zero
  have hsign_Nt_ne : (-1 : ℂ) ^ (N - t) ≠ 0 := pow_ne_zero (N - t) (neg_ne_zero.mpr one_ne_zero)
  have hf_div : (∏ j : Fin r, (ascPochhammer ℂ (m j)).eval (f j - (b q + ((N - t : ℕ) : ℂ)))) =
      (∏ j : Fin r, (ascPochhammer ℂ (m j)).eval (kpTildeF f m b k q j - (m j : ℂ))) *
        (∏ j : Fin r, (ascPochhammer ℂ t).eval (kpTildeF f m b k q j)) /
        (∏ j : Fin r, (ascPochhammer ℂ t).eval (kpTildeF f m b k q j - (m j : ℂ))) := by
    refine eq_div_of_mul_eq hpf_ne ?_
    rw [mul_comm, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have h := ascPochhammer_eval_add_nat_mul (kpTildeF f m b k q j - (m j : ℂ)) (m j) t
    rwa [show (kpTildeF f m b k q j - (m j : ℂ)) + (t : ℂ) = f j - (b q + ((N - t : ℕ) : ℂ)) by
        rw [kpTildeF_apply, hNt_cast]; ring,
      show (kpTildeF f m b k q j - (m j : ℂ)) + (m j : ℂ) = kpTildeF f m b k q j by ring] at h
  have hb_div : (∏ v : Fin (l - 1),
        (ascPochhammer ℂ t).eval (b (removeIndex q v) - (b q + (k q : ℂ) - 1))) =
      (∏ v ∈ Finset.univ.erase q, (ascPochhammer ℂ (k v)).eval (b v - b q - (k q : ℂ) + 1)) *
        (∏ v : Fin (l - 1), (ascPochhammer ℂ t).eval
          (b (removeIndex q v) + (k (removeIndex q v) : ℂ) - (b q + (k q : ℂ) - 1))) /
        (∏ v ∈ Finset.univ.erase q,
          (ascPochhammer ℂ (k v)).eval (b v - b q - ((N - t : ℕ) : ℂ))) := by
    refine eq_div_of_mul_eq hpb_Nt_ne ?_
    rw [← prod_removeIndex q
        (fun v ↦ (ascPochhammer ℂ (k v)).eval (b v - b q - ((N - t : ℕ) : ℂ))),
      ← prod_removeIndex q
        (fun v ↦ (ascPochhammer ℂ (k v)).eval (b v - b q - (k q : ℂ) + 1)),
      ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun v _ ↦ ?_
    have h := ascPochhammer_eval_add_nat_mul
      (b (removeIndex q v) - (b q + (k q : ℂ) - 1)) (k (removeIndex q v)) t
    rw [show (b (removeIndex q v) - (b q + (k q : ℂ) - 1)) + (t : ℂ) =
        b (removeIndex q v) - b q - ((N - t : ℕ) : ℂ) by rw [hNt_cast]; ring,
      show (b (removeIndex q v) - (b q + (k q : ℂ) - 1)) + (k (removeIndex q v) : ℂ) =
        b (removeIndex q v) + (k (removeIndex q v) : ℂ) - (b q + (k q : ℂ) - 1) by ring] at h
    simpa only [show b (removeIndex q v) - (b q + (k q : ℂ) - 1) =
      b (removeIndex q v) - b q - (k q : ℂ) + 1 by ring] using h
  have hneg_div :
      (ascPochhammer ℂ t).eval (-(N : ℂ)) = (-1 : ℂ) ^ t * (N ! : ℂ) / ((N - t)! : ℂ) :=
    eq_div_of_mul_eq hfNt_ne (ascPochhammer_eval_neg_natCast_mul_sub_factorial (R := ℂ) htN)
  have hpow_Nt : (-1 : ℂ) ^ (N - t) * (-1 : ℂ) ^ N = (-1 : ℂ) ^ t := by
    rw [← pow_add, show (N - t) + N = 2 * (N - t) + t by omega, pow_add, pow_mul]; norm_num
  have hNegK : -(k q : ℂ) + 1 = -(N : ℂ) := by rw [hN_cast]; ring
  have hsub : k q - 1 - (N - t) = t := by omega
  rw [kpBlockTerm, hsub, div_eq_mul_one_div (Complex.Gamma (b q + ((N - t : ℕ) : ℂ))),
    hGb_eq, hGba_inv, Hypergeometric.generalizedCoeff_def, one_pow, mul_one,
    kpReformulatedUpper_def, kpReformulatedLower_def, Fin.prod_univ_succ, Fin.prod_univ_succ,
    Fin.prod_univ_succ, Fin.prod_univ_add, Fin.prod_univ_add]
  simp only [Fin.cons_zero, Fin.cons_succ, Fin.append_left, Fin.append_right, Pi.sub_apply,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, onesVec_apply, mul_one, removeEntry_apply, hNegK]
  dsimp only [N] at *; rw [hf_div, hb_div, hneg_div]
  by_cases hGba0 : Complex.Gamma (b q + (k q : ℂ) - a) = 0
  · simp [hGba0]
  · field_simp [hpb0_ne, hGba0, hpf_ne, hpb_pre_ne, hpb_low_ne, hpb_Nt_ne, hft_ne, hfNt_ne,
      hfN_ne, hsign_Nt_ne]
    rw [mul_assoc _ ((-1 : ℂ) ^ (k q - 1 - t)), hpow_Nt]; ring

/-- Block-reversed Karp--Prilepkina summation formula over `ℂ`: under positive block
multiplicities `0 < k q`, distinct shifted poles `Complex.kpBeta b k`, non-pole conditions
`f j + n ≠ 0`, `b q + n ≠ 0`, `1 - a ≠ -n`, non-vanishing reversed lower Pochhammer symbols
`(\tilde{f}_j - m_j)_{k_q - 1} ≠ 0`, and
`0 < ((multiIndexNorm k : ℂ) - a - (multiIndexNorm m : ℂ)).re`, the unit-argument generalized
hypergeometric series `_{r+l+1}F_{r+l}(1)` decomposes into a finite sum of `l` terminating
`_{r+l+1}F_{r+l}(1)` hypergeometric functions. -/
theorem karpPrilepkina_reformulated {r l : ℕ}
    (a : ℂ) (f : Fin r → ℂ) (m : Fin r → ℕ) (b : Fin l → ℂ) (k : Fin l → ℕ)
    (hk_pos : ∀ q : Fin l, 0 < k q) (hβ : Function.Injective (Complex.kpBeta b k))
    (hf : ∀ j : Fin r, ∀ n : ℕ, f j + n ≠ 0) (hb : ∀ q : Fin l, ∀ n : ℕ, b q + n ≠ 0)
    (ha : ∀ n : ℕ, 1 - a ≠ -(n : ℂ))
    (hrev : ∀ q : Fin l, ∀ j : Fin r,
      (ascPochhammer ℂ (k q - 1)).eval (kpTildeF f m b k q j - (m j : ℂ)) ≠ 0)
    (hconv : 0 < ((multiIndexNorm k : ℂ) - a - (multiIndexNorm m : ℂ)).re) :
    Hypergeometric.generalized (Complex.kpUpper a f m b) (Complex.kpLower f b k) 1 =
      Complex.Gamma (1 - a) *
        ((∏ q : Fin l, (ascPochhammer ℂ (k q)).eval (b q)) /
          (∏ j : Fin r, (ascPochhammer ℂ (m j)).eval (f j))) *
        ∑ q : Fin l,
          (((-1 : ℂ) ^ (k q - 1) *
              (∏ j : Fin r, (ascPochhammer ℂ (m j)).eval (kpTildeF f m b k q j - (m j : ℂ))) *
              Complex.Gamma (b q + (k q : ℂ) - 1)) /
            (((k q - 1)! : ℂ) *
              (∏ v ∈ Finset.univ.erase q,
                (ascPochhammer ℂ (k v)).eval (b v - b q - (k q : ℂ) + 1)) *
              Complex.Gamma (b q + (k q : ℂ) - a))) *
          Hypergeometric.generalized
            (kpReformulatedUpper a f m b k q) (kpReformulatedLower f m b k q) 1 := by
  rw [karpPrilepkina_theorem a f m b k hβ hf hb ha hconv, Fintype.sum_sigma]
  exact congrArg _ (Finset.sum_congr rfl fun q _ ↦
    kp_block_sum_eq_reformulated a f m b k q hk_pos hβ (hb q) (hrev q))

/-! ### 5. Real-Parameter Specialization -/

/-- Real upper parameter vector `(a, f₁ + m₁, …, fᵣ + mᵣ, b₁, …, bₗ)` of length `r + l + 1`. -/
def kpUpperReal {r l : ℕ} (a : ℝ) (f : Fin r → ℝ) (m : Fin r → ℕ) (b : Fin l → ℝ) :
    Fin (r + l + 1) → ℝ :=
  Fin.cons a (Fin.append (fun j ↦ f j + (m j : ℝ)) b)

/-- Definitional expansion of `kpUpperReal`. -/
theorem kpUpperReal_def {r l : ℕ} (a : ℝ) (f : Fin r → ℝ) (m : Fin r → ℕ) (b : Fin l → ℝ) :
    kpUpperReal a f m b = Fin.cons a (Fin.append (fun j ↦ f j + (m j : ℝ)) b) := by rfl

/-- Coordinate `0` of `kpUpperReal`. -/
@[simp, grind =]
theorem kpUpperReal_zero {r l : ℕ} (a : ℝ) (f : Fin r → ℝ) (m : Fin r → ℕ) (b : Fin l → ℝ) :
    kpUpperReal a f m b 0 = a := by rfl

/-- Successor coordinates of `kpUpperReal`. -/
@[simp, grind =]
theorem kpUpperReal_succ {r l : ℕ} (a : ℝ) (f : Fin r → ℝ) (m : Fin r → ℕ) (b : Fin l → ℝ)
    (i : Fin (r + l)) :
    kpUpperReal a f m b i.succ = Fin.append (fun j ↦ f j + (m j : ℝ)) b i := by rfl

/-- Real lower parameter vector `(f₁, …, fᵣ, b₁ + k₁, …, bₗ + kₗ)` of length `r + l`. -/
def kpLowerReal {r l : ℕ} (f : Fin r → ℝ) (b : Fin l → ℝ) (k : Fin l → ℕ) : Fin (r + l) → ℝ :=
  Fin.append f (fun q ↦ b q + (k q : ℝ))

/-- Definitional expansion of `kpLowerReal`. -/
theorem kpLowerReal_def {r l : ℕ} (f : Fin r → ℝ) (b : Fin l → ℝ) (k : Fin l → ℕ) :
    kpLowerReal f b k = Fin.append f (fun q ↦ b q + (k q : ℝ)) := by rfl

/-- Left appended coordinates of `kpLowerReal`. -/
@[simp, grind =]
theorem kpLowerReal_castAdd {r l : ℕ} (f : Fin r → ℝ) (b : Fin l → ℝ) (k : Fin l → ℕ)
    (j : Fin r) :
    kpLowerReal f b k (Fin.castAdd l j) = f j := Fin.append_left f (fun q ↦ b q + (k q : ℝ)) j

/-- Right appended coordinates of `kpLowerReal`. -/
@[simp, grind =]
theorem kpLowerReal_natAdd {r l : ℕ} (f : Fin r → ℝ) (b : Fin l → ℝ) (k : Fin l → ℕ) (q : Fin l) :
    kpLowerReal f b k (Fin.natAdd r q) = b q + (k q : ℝ) :=
  Fin.append_right f (fun q ↦ b q + (k q : ℝ)) q

/-- Real pole-shift family `β_{q, s} = b_q + s` indexed by `Σ q : Fin l, Fin (k q)`. -/
def kpBetaReal {l : ℕ} (b : Fin l → ℝ) (k : Fin l → ℕ) (i : Σ q : Fin l, Fin (k q)) : ℝ :=
  b i.1 + (i.2 : ℕ)

/-- Definitional expansion of `kpBetaReal`. -/
theorem kpBetaReal_def {l : ℕ} (b : Fin l → ℝ) (k : Fin l → ℕ) :
    kpBetaReal b k = fun i ↦ b i.1 + (i.2 : ℕ) := by rfl

/-- Pointwise evaluation of `kpBetaReal`. -/
@[simp, grind =]
theorem kpBetaReal_apply {l : ℕ} (b : Fin l → ℝ) (k : Fin l → ℕ) (i : Σ q : Fin l, Fin (k q)) :
    kpBetaReal b k i = b i.1 + (i.2 : ℕ) := by rfl

private lemma ofReal_ascPochhammer_eval (d : ℕ) (x : ℝ) :
    (((ascPochhammer ℝ d).eval x : ℝ) : ℂ) = (ascPochhammer ℂ d).eval (x : ℂ) := by
  induction d with
  | zero => simp
  | succ d ih => rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval]; push_cast; rw [ih]

private lemma ofReal_generalized {u v : ℕ} (a : Fin u → ℝ) (b : Fin v → ℝ) (x : ℝ) :
    ((Hypergeometric.generalized a b x : ℝ) : ℂ) =
      Hypergeometric.generalized (K := ℂ) (fun i ↦ (a i : ℂ)) (fun j ↦ (b j : ℂ)) (x : ℂ) := by
  rw [Hypergeometric.generalized_def, Hypergeometric.generalized_def, Complex.ofReal_tsum]
  congr 1; funext n; exact Hypergeometric.map_generalizedCoeff Complex.ofRealHom a b x n

private lemma ofReal_kpUpperReal {r l : ℕ} (a : ℝ) (f : Fin r → ℝ) (m : Fin r → ℕ)
    (b : Fin l → ℝ) :
    (fun i ↦ (kpUpperReal a f m b i : ℂ)) =
      Complex.kpUpper (a : ℂ) (fun j ↦ (f j : ℂ)) m (fun q ↦ (b q : ℂ)) := by
  funext i; refine Fin.cases ?_ (fun i' ↦ Fin.addCases (fun _ ↦ ?_) (fun _ ↦ ?_) i') i <;> simp

private lemma ofReal_kpLowerReal {r l : ℕ} (f : Fin r → ℝ) (b : Fin l → ℝ) (k : Fin l → ℕ) :
    (fun i ↦ (kpLowerReal f b k i : ℂ)) =
      Complex.kpLower (fun j ↦ (f j : ℂ)) (fun q ↦ (b q : ℂ)) k := by
  funext i; refine Fin.addCases (fun _ ↦ ?_) (fun _ ↦ ?_) i <;> simp

private lemma ofReal_kpReformulatedUpper {r l : ℕ} (a : ℝ) (f : Fin r → ℝ) (m : Fin r → ℕ)
    (b : Fin l → ℝ) (k : Fin l → ℕ) (q : Fin l) :
    (fun i ↦ ((kpReformulatedUpper a f m b k q i : ℝ) : ℂ)) =
      kpReformulatedUpper (K := ℂ) (a : ℂ) (fun j ↦ (f j : ℂ)) m (fun q' ↦ (b q' : ℂ)) k q := by
  funext i; refine Fin.cases ?_ (fun i' ↦ Fin.cases ?_ (fun i'' ↦ Fin.addCases (fun _ ↦ ?_)
    (fun _ ↦ ?_) i'') i') i <;> simp

private lemma ofReal_kpReformulatedLower {r l : ℕ} (f : Fin r → ℝ) (m : Fin r → ℕ)
    (b : Fin l → ℝ) (k : Fin l → ℕ) (q : Fin l) :
    (fun i ↦ ((kpReformulatedLower f m b k q i : ℝ) : ℂ)) =
      kpReformulatedLower (K := ℂ) (fun j ↦ (f j : ℂ)) m (fun q' ↦ (b q' : ℂ)) k q := by
  funext i; refine Fin.cases ?_ (fun i' ↦ Fin.addCases (fun _ ↦ ?_) (fun _ ↦ ?_) i') i <;> simp

private lemma ofReal_add_nat_ne_zero {x : ℝ} {n : ℕ} (h : x + (n : ℝ) ≠ 0) :
    (x : ℂ) + (n : ℂ) ≠ 0 := fun hc ↦ h (Complex.ofReal_injective (by push_cast; exact hc))

/-- Real-parameter Karp--Prilepkina summation formula over `ℝ`. -/
theorem karpPrilepkina_theorem_real {r l : ℕ}
    (a : ℝ) (f : Fin r → ℝ) (m : Fin r → ℕ) (b : Fin l → ℝ) (k : Fin l → ℕ)
    (hβ : Function.Injective (kpBetaReal b k)) (hf : ∀ j : Fin r, ∀ n : ℕ, f j + (n : ℝ) ≠ 0)
    (hb : ∀ q : Fin l, ∀ n : ℕ, b q + (n : ℝ) ≠ 0) (ha : ∀ n : ℕ, 1 - a ≠ -(n : ℝ))
    (hconv : 0 < (multiIndexNorm k : ℝ) - a - (multiIndexNorm m : ℝ)) :
    Hypergeometric.generalized (kpUpperReal a f m b) (kpLowerReal f b k) 1 =
      Real.Gamma (1 - a) *
        ((∏ q : Fin l, (ascPochhammer ℝ (k q)).eval (b q)) /
          (∏ j : Fin r, (ascPochhammer ℝ (m j)).eval (f j))) *
        ∑ i : Σ q : Fin l, Fin (k q),
          (Real.Gamma (kpBetaReal b k i) / Real.Gamma (kpBetaReal b k i - a + 1)) *
          ((∏ j : Fin r, (ascPochhammer ℝ (m j)).eval (f j - kpBetaReal b k i)) /
            ∏ j ∈ Finset.univ.erase i, (kpBetaReal b k j - kpBetaReal b k i)) := by
  apply Complex.ofReal_injective
  have hβC : Function.Injective (Complex.kpBeta (fun q ↦ (b q : ℂ)) k) := fun _ _ h ↦
    hβ (Complex.ofReal_injective (by simpa [kpBetaReal_apply, Complex.kpBeta_apply] using h))
  have haC : ∀ n : ℕ, (1 : ℂ) - (a : ℂ) ≠ -(n : ℂ) := fun n h ↦
    ha n (Complex.ofReal_injective (by push_cast; exact h))
  rw [ofReal_generalized, ofReal_kpUpperReal, ofReal_kpLowerReal, Complex.ofReal_one,
    karpPrilepkina_theorem (a : ℂ) (fun j ↦ (f j : ℂ)) m (fun q ↦ (b q : ℂ)) k hβC
      (fun j n ↦ ofReal_add_nat_ne_zero (hf j n)) (fun q n ↦ ofReal_add_nat_ne_zero (hb q n))
      haC (by simpa using hconv)]
  push_cast
  simp only [← Complex.Gamma_ofReal, ofReal_ascPochhammer_eval, kpBetaReal_apply,
    Complex.kpBeta_apply]
  push_cast; rfl

/-- Real-parameter block-reversed Karp--Prilepkina summation formula over `ℝ`. -/
theorem karpPrilepkina_reformulated_real {r l : ℕ}
    (a : ℝ) (f : Fin r → ℝ) (m : Fin r → ℕ) (b : Fin l → ℝ) (k : Fin l → ℕ)
    (hk_pos : ∀ q : Fin l, 0 < k q) (hβ : Function.Injective (kpBetaReal b k))
    (hf : ∀ j : Fin r, ∀ n : ℕ, f j + (n : ℝ) ≠ 0) (hb : ∀ q : Fin l, ∀ n : ℕ, b q + (n : ℝ) ≠ 0)
    (ha : ∀ n : ℕ, 1 - a ≠ -(n : ℝ))
    (hrev : ∀ q : Fin l, ∀ j : Fin r,
      (ascPochhammer ℝ (k q - 1)).eval (kpTildeF f m b k q j - (m j : ℝ)) ≠ 0)
    (hconv : 0 < (multiIndexNorm k : ℝ) - a - (multiIndexNorm m : ℝ)) :
    Hypergeometric.generalized (kpUpperReal a f m b) (kpLowerReal f b k) 1 =
      Real.Gamma (1 - a) *
        ((∏ q : Fin l, (ascPochhammer ℝ (k q)).eval (b q)) /
          (∏ j : Fin r, (ascPochhammer ℝ (m j)).eval (f j))) *
        ∑ q : Fin l,
          (((-1 : ℝ) ^ (k q - 1) *
              (∏ j : Fin r, (ascPochhammer ℝ (m j)).eval (kpTildeF f m b k q j - (m j : ℝ))) *
              Real.Gamma (b q + (k q : ℝ) - 1)) /
            (((k q - 1)! : ℝ) *
              (∏ v ∈ Finset.univ.erase q,
                (ascPochhammer ℝ (k v)).eval (b v - b q - (k q : ℝ) + 1)) *
              Real.Gamma (b q + (k q : ℝ) - a))) *
          Hypergeometric.generalized
            (kpReformulatedUpper a f m b k q) (kpReformulatedLower f m b k q) 1 := by
  apply Complex.ofReal_injective
  have hβC : Function.Injective (Complex.kpBeta (fun q ↦ (b q : ℂ)) k) := fun _ _ h ↦
    hβ (Complex.ofReal_injective (by simpa [kpBetaReal_apply, Complex.kpBeta_apply] using h))
  have haC : ∀ n : ℕ, (1 : ℂ) - (a : ℂ) ≠ -(n : ℂ) := fun n h ↦
    ha n (Complex.ofReal_injective (by push_cast; exact h))
  have hrevC : ∀ q : Fin l, ∀ j : Fin r,
      (ascPochhammer ℂ (k q - 1)).eval
        (kpTildeF (fun j' ↦ (f j' : ℂ)) m (fun q' ↦ (b q' : ℂ)) k q j - (m j : ℂ)) ≠ 0 := by
    intro q j h; apply hrev q j; apply Complex.ofReal_injective
    rw [ofReal_ascPochhammer_eval]; simpa [kpTildeF_apply] using h
  rw [ofReal_generalized, ofReal_kpUpperReal, ofReal_kpLowerReal, Complex.ofReal_one,
    karpPrilepkina_reformulated (a : ℂ) (fun j ↦ (f j : ℂ)) m (fun q ↦ (b q : ℂ)) k hk_pos hβC
      (fun j n ↦ ofReal_add_nat_ne_zero (hf j n)) (fun q n ↦ ofReal_add_nat_ne_zero (hb q n))
      haC hrevC (by simpa using hconv)]
  push_cast
  simp only [← Complex.Gamma_ofReal, ofReal_ascPochhammer_eval, ofReal_generalized,
    ofReal_kpReformulatedUpper, ofReal_kpReformulatedLower, Complex.ofReal_one, kpTildeF_apply]
  push_cast; rfl

/-! ### 6. Source Discrepancy Counterexamples -/

private lemma pos_re_add_nat_ne_zero {z : ℂ} (hz : 0 < z.re) (n : ℕ) :
    z + (n : ℂ) ≠ 0 := fun h ↦ by
  have hre := congrArg Complex.re h
  simp only [Complex.add_re, Complex.natCast_re, Complex.zero_re] at hre
  linarith [Nat.cast_nonneg (α := ℝ) n]

/-- Counterexample showing the necessity of `∀ n : ℕ, 1 - a ≠ -n` in the unregularized
Karp--Prilepkina summation formula: at `a = 1`, `f = (1)`, `m = (1)`, `b = (1)`, `k = (3)`, all
standing hypotheses hold and the left-hand series equals `3`, while
`Complex.Gamma (1 - a) = 0`. -/
theorem kp_errata_counterexample_pos_nat_a :
    (∀ j : Fin 1, 0 < (![1] j)) ∧ (∀ q : Fin 1, 0 < (![3] q)) ∧
    Function.Injective (Complex.kpBeta ![(1 : ℂ)] ![3]) ∧
    (∀ j : Fin 1, ∀ n : ℕ, (![(1 : ℂ)] j) + n ≠ 0) ∧
    (∀ q : Fin 1, ∀ n : ℕ, (![(1 : ℂ)] q) + n ≠ 0) ∧
    0 < ((multiIndexNorm ![3] : ℂ) - (1 : ℂ) - (multiIndexNorm ![1] : ℂ)).re ∧
    Hypergeometric.generalized
      (Complex.kpUpper (1 : ℂ) ![1] ![1] ![1]) (Complex.kpLower ![1] ![1] ![3]) 1 = 3 ∧
    Complex.Gamma (1 - (1 : ℂ)) = 0 := by
  refine ⟨Fin.forall_fin_one.mpr (by decide), Fin.forall_fin_one.mpr (by decide), ?_,
    Fin.forall_fin_one.mpr (pos_re_add_nat_ne_zero (by norm_num)),
    Fin.forall_fin_one.mpr (pos_re_add_nat_ne_zero (by norm_num)),
    by simp [multiIndexNorm_def]; norm_num, ?_, by simp⟩
  · rintro ⟨q₁, s₁⟩ ⟨q₂, s₂⟩ h
    fin_cases q₁; fin_cases q₂; fin_cases s₁ <;> fin_cases s₂ <;> simp_all [Complex.kpBeta_apply]
  · have hc : ∀ n : ℕ, (4 : ℂ) + (n : ℂ) ≠ 0 := pos_re_add_nat_ne_zero (by norm_num)
    have hG := Complex.hasSum_ordinaryHypergeometricCoefficient (a := (2 : ℂ)) (b := (1 : ℂ))
      (c := (4 : ℂ)) hc (by norm_num)
    have hG2 : Complex.Gamma (2 : ℂ) = 1 := by
      rw [show (2 : ℂ) = (1 : ℕ) + 1 by norm_num, Complex.Gamma_nat_eq_factorial]; norm_num
    have hG3 : Complex.Gamma (3 : ℂ) = 2 := by
      rw [show (3 : ℂ) = (2 : ℕ) + 1 by norm_num, Complex.Gamma_nat_eq_factorial]
      norm_num [Nat.factorial]
    have hG4 : Complex.Gamma (4 : ℂ) = 6 := by
      rw [show (4 : ℂ) = (3 : ℕ) + 1 by norm_num, Complex.Gamma_nat_eq_factorial]
      norm_num [Nat.factorial]
    rw [show Complex.Gamma 4 * Complex.Gamma ((4 : ℂ) - 2 - 1) /
        (Complex.Gamma ((4 : ℂ) - 2) * Complex.Gamma ((4 : ℂ) - 1)) = 3 by
      rw [show (4 : ℂ) - 2 - 1 = 1 by norm_num, show (4 : ℂ) - 2 = 2 by norm_num,
        show (4 : ℂ) - 1 = 3 by norm_num, hG4, Complex.Gamma_one, hG2, hG3]; norm_num] at hG
    have hterm : Hypergeometric.generalizedCoeff
        (Complex.kpUpper (1 : ℂ) ![1] ![1] ![1]) (Complex.kpLower ![1] ![1] ![3]) 1 =
        ordinaryHypergeometricCoefficient (2 : ℂ) 1 4 := by
      funext n
      have hp1 : (ascPochhammer ℂ n).eval (1 : ℂ) = (n ! : ℂ) := by
        simpa only [Nat.factorial_zero, Nat.cast_one, one_mul, zero_add] using
          factorial_mul_ascPochhammer_succ (R := ℂ) 0 n
      have hfn_ne : (n ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
      have hp4_ne : (ascPochhammer ℂ n).eval (4 : ℂ) ≠ 0 := by
        rw [ascPochhammer_eval_eq_prod_fin]; exact Finset.prod_ne_zero_iff.mpr fun s _ ↦ hc s
      rw [Hypergeometric.generalizedCoeff_def, one_pow, mul_one, Complex.kpUpper_def,
        Complex.kpLower_def, Fin.prod_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      rw [Fin.prod_univ_add (a := 1) (b := 1), Fin.prod_univ_add (a := 1) (b := 1)]
      simp only [Fin.prod_univ_one, Fin.append_left, Fin.append_right, Matrix.cons_val_zero,
        Nat.cast_one, Nat.cast_ofNat, ordinaryHypergeometricCoefficient]
      rw [show (1 : ℂ) + 1 = 2 by norm_num, show (1 : ℂ) + 3 = 4 by norm_num, hp1]
      field_simp [hfn_ne, hp4_ne]
    rw [Hypergeometric.generalized_def, hterm]; exact hG.tsum_eq

/-- Counterexample showing that distinctness of the components of `b` alone (without distinctness
of `Complex.kpBeta b k`) is insufficient in the block-reversed Karp--Prilepkina formula: at
`a = -1`, `f = (5 / 2)`, `m = (1)`, `b = (1 / 2, 3 / 2)`, `k = (2, 1)`, `b` is injective and the
left-hand series equals `104 / 125`, while `∏_{v ≠ q} (b_v - b_q - k_q + 1)_{k_v} = 0` for all
`q`. -/
theorem kp_reformulated_errata_counterexample_overlapping_shifts :
    Function.Injective ![(1 / 2 : ℂ), 3 / 2] ∧
    (∀ j : Fin 1, 0 < (![1] j)) ∧ (∀ q : Fin 2, 0 < (![2, 1] q)) ∧
    (∀ j : Fin 1, ∀ n : ℕ, (![(5 / 2 : ℂ)] j) + n ≠ 0) ∧
    (∀ q : Fin 2, ∀ n : ℕ, (![(1 / 2 : ℂ), 3 / 2] q) + n ≠ 0) ∧
    (∀ n : ℕ, (1 : ℂ) - (-1 : ℂ) ≠ -(n : ℂ)) ∧
    (∀ q : Fin 2, ∀ j : Fin 1,
      (ascPochhammer ℂ ((![2, 1] q) - 1)).eval
        (kpTildeF ![(5 / 2 : ℂ)] ![1] ![(1 / 2 : ℂ), 3 / 2] ![2, 1] q j -
          ((![1] j : ℕ) : ℂ)) ≠ 0) ∧
    0 < ((multiIndexNorm ![2, 1] : ℂ) - (-1 : ℂ) - (multiIndexNorm ![1] : ℂ)).re ∧
    Hypergeometric.generalized
      (Complex.kpUpper (-1 : ℂ) ![5 / 2] ![1] ![1 / 2, 3 / 2])
      (Complex.kpLower ![5 / 2] ![1 / 2, 3 / 2] ![2, 1]) 1 = 104 / 125 ∧
    (∀ q : Fin 2, (∏ v ∈ Finset.univ.erase q, (ascPochhammer ℂ (![2, 1] v)).eval
        (![(1 / 2 : ℂ), 3 / 2] v - ![(1 / 2 : ℂ), 3 / 2] q -
          ((![2, 1] q : ℕ) : ℂ) + 1)) = 0) := by
  refine ⟨Fin.forall_fin_two.mpr
      ⟨Fin.forall_fin_two.mpr ⟨fun _ ↦ rfl, fun h ↦ by norm_num at h⟩,
        Fin.forall_fin_two.mpr ⟨fun h ↦ by norm_num at h, fun _ ↦ rfl⟩⟩,
    Fin.forall_fin_one.mpr (by decide), Fin.forall_fin_two.mpr ⟨by decide, by decide⟩,
    Fin.forall_fin_one.mpr (pos_re_add_nat_ne_zero (by norm_num)),
    Fin.forall_fin_two.mpr
      ⟨pos_re_add_nat_ne_zero (by norm_num), pos_re_add_nat_ne_zero (by norm_num)⟩,
    fun n h ↦ pos_re_add_nat_ne_zero (z := 2) (by norm_num) n (by linear_combination h),
    Fin.forall_fin_two.mpr
      ⟨Fin.forall_fin_one.mpr (by simp [kpTildeF_apply, ascPochhammer_one]; norm_num),
        Fin.forall_fin_one.mpr (by simp)⟩,
    by simp [multiIndexNorm_def, Fin.sum_univ_two], ?_, Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩
  · have hup0 : Complex.kpUpper (-1 : ℂ) ![5 / 2] ![1] ![1 / 2, 3 / 2] 0 = -((1 : ℕ) : ℂ) := by
      simp [Complex.kpUpper_zero]
    rw [← Hypergeometric.terminatingGeneralized_eq_generalized _ 1 hup0,
      Hypergeometric.terminatingGeneralized_def, Finset.sum_range_succ, Finset.sum_range_one,
      Hypergeometric.generalizedCoeff_zero, Hypergeometric.generalizedCoeff_def,
      Complex.kpUpper_def, Complex.kpLower_def, Fin.prod_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    rw [Fin.prod_univ_add (a := 1) (b := 2), Fin.prod_univ_add (a := 1) (b := 2),
      Fin.prod_univ_one, Fin.prod_univ_two]
    simp only [Fin.append_left, Fin.append_right, ascPochhammer_one, eval_X]; norm_num
  · rw [show Finset.univ.erase (0 : Fin 2) = {1} by decide, Finset.prod_singleton]
    norm_num [ascPochhammer_one]
  · rw [show Finset.univ.erase (1 : Fin 2) = {0} by decide, Finset.prod_singleton]
    simp [ascPochhammer_succ_eval, ascPochhammer_one]; norm_num

/-- Counterexample showing the necessity of `(\tilde{f}_j - m_j)_{k_q - 1} ≠ 0` in the
block-reversed Karp--Prilepkina formula: at `a = -1`, `f = (3 / 2)`, `m = (1)`, `b = (1 / 2)`,
`k = (2)`, `Complex.kpBeta` is injective and the left-hand series equals `2 / 3`, while
`\tilde{f}_1 - m_1 = 0` vanishes in both the prefactor Pochhammer symbol and the reversed lower
parameter vector. -/
theorem kp_reformulated_errata_counterexample_slater_zero :
    Function.Injective (Complex.kpBeta ![(1 / 2 : ℂ)] ![2]) ∧
    (∀ j : Fin 1, 0 < (![1] j)) ∧ (∀ q : Fin 1, 0 < (![2] q)) ∧
    (∀ j : Fin 1, ∀ n : ℕ, (![(3 / 2 : ℂ)] j) + n ≠ 0) ∧
    (∀ q : Fin 1, ∀ n : ℕ, (![(1 / 2 : ℂ)] q) + n ≠ 0) ∧
    (∀ n : ℕ, (1 : ℂ) - (-1 : ℂ) ≠ -(n : ℂ)) ∧
    0 < ((multiIndexNorm ![2] : ℂ) - (-1 : ℂ) - (multiIndexNorm ![1] : ℂ)).re ∧
    Hypergeometric.generalized
      (Complex.kpUpper (-1 : ℂ) ![3 / 2] ![1] ![1 / 2])
      (Complex.kpLower ![3 / 2] ![1 / 2] ![2]) 1 = 2 / 3 ∧
    (ascPochhammer ℂ 1).eval (kpTildeF ![(3 / 2 : ℂ)] ![1] ![(1 / 2 : ℂ)] ![2] 0 0 - 1) = 0 ∧
    kpReformulatedLower ![(3 / 2 : ℂ)] ![1] ![(1 / 2 : ℂ)] ![2] 0 1 = 0 := by
  refine ⟨?_, Fin.forall_fin_one.mpr (by decide), Fin.forall_fin_one.mpr (by decide),
    Fin.forall_fin_one.mpr (pos_re_add_nat_ne_zero (by norm_num)),
    Fin.forall_fin_one.mpr (pos_re_add_nat_ne_zero (by norm_num)),
    fun n h ↦ pos_re_add_nat_ne_zero (z := 2) (by norm_num) n (by linear_combination h),
    by simp [multiIndexNorm_def], ?_,
    by simp [kpTildeF_apply, ascPochhammer_one]; norm_num, ?_⟩
  · rintro ⟨q₁, s₁⟩ ⟨q₂, s₂⟩ h
    fin_cases q₁; fin_cases q₂; fin_cases s₁ <;> fin_cases s₂ <;> simp_all [Complex.kpBeta_apply]
  · have hup0 : Complex.kpUpper (-1 : ℂ) ![3 / 2] ![1] ![1 / 2] 0 = -((1 : ℕ) : ℂ) := by
      simp [Complex.kpUpper_zero]
    rw [← Hypergeometric.terminatingGeneralized_eq_generalized _ 1 hup0,
      Hypergeometric.terminatingGeneralized_def, Finset.sum_range_succ, Finset.sum_range_one,
      Hypergeometric.generalizedCoeff_zero, Hypergeometric.generalizedCoeff_def,
      Complex.kpUpper_def, Complex.kpLower_def, Fin.prod_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    rw [Fin.prod_univ_add (a := 1) (b := 1), Fin.prod_univ_add (a := 1) (b := 1),
      Fin.prod_univ_one, Fin.prod_univ_one]
    simp only [Fin.append_left, Fin.append_right, ascPochhammer_one, eval_X]; norm_num
  · change kpReformulatedLower ![(3 / 2 : ℂ)] ![1] ![(1 / 2 : ℂ)] ![2] 0
      (Fin.castAdd 0 0).succ = 0
    rw [kpReformulatedLower_succ_castAdd, kpTildeF_apply]; norm_num

end Papers.arxiv_2310_18294
