module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juan Gomez, Haily Martinez, Mrinal K.
   Roychowdhury, Alexis Salazar, Daniel J. Vallez, "Quantization for a set of discrete
   distributions on the set of natural numbers", arXiv:2305.02372,
   https://arxiv.org/abs/2305.02372. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_02372.DyadicTailClassification

/-!
# Main Classification Theorem and Quantization Dimension (`arXiv:2305.02372`)

Formalizes Theorem 1.3 (`\label{main}`), the `k = 4, n = 6` illustrative example, and
Proposition 3.3.3 (`\label{prop3333}`, zero quantization dimension under Conjecture 1.5).

## Main declarations

- `Papers.arxiv_2305_02372.main_theorem`: Theorem 1.3 (`\label{main}`), characterizing the
  last three quantizers and exact quantization error `(4 / 3) * 2⁻¹ ^ (n - 1)` when `n ≥ k + 2`
  and `a 0 = 1, ..., a (n - 4) = n - 3`.
- `Papers.arxiv_2305_02372.main_theorem_candidates`: Converse optimality of both candidate
  cutpoint sets `dyadicTailCutpointsA n` and `dyadicTailCutpointsB n`.
- `Papers.arxiv_2305_02372.exampleDistPMF` and `Papers.arxiv_2305_02372.example_k4_n6`:
  Explicit `k = 4` permutation `(1/8, 1/4, 1/2)` and its `n = 6` optimal quantizer alternatives
  with quantization error `1 / 24`.
- `Papers.arxiv_2305_02372.quantizationDimension_eq_zero_of_conjecture`: Proposition 3.3.3
  (`\label{prop3333}`), proving `D(P) = 0` under Conjecture 1.5.

## Source correspondence

- `main.tex`, Theorem 1.3 (`\label{main}`, lines 289–292, proof
  lines 331–365), Example (lines 294–298), and Proposition 3.3.3 (`\label{prop3333}`,
  lines 449–455).
-/

public section

namespace Papers.arxiv_2305_02372

open MeasureTheory ProbabilityTheory Filter Topology

/-! ### 1. Theorem 1.3 (`\label{main}`) -/

/-- **Theorem 1.3 (`\label{main}`)**: for any dyadic prefix-permutation distribution `p` of
order `k ≥ 2` and any `n ≥ k + 2`, if `α` is an optimal set of `n`-means of `natPosMeasure p`
whose strictly increasing enumeration `a : Fin n → ℝ` satisfies `a i = i + 1` for `i < n - 3`,
then `quantizationError n (natPosMeasure p) = (4 / 3) * 2⁻¹ ^ (n - 1)` and `(a (n - 3),
a (n - 2), a (n - 1))` equals either `(n - 2, Av[n - 1, n], Av[n + 1, ∞))` or
`(Av[n - 2, n - 1], Av[n, n + 1], Av[n + 2, ∞))`. -/
theorem main_theorem {k : ℕ} {p : ℕ → ℝ} (hp : IsDyadicPrefixPermPMF k p) {n : ℕ}
    (hn : k + 2 ≤ n) {α : Finset ℝ} (hopt : IsOptimalNMeans n (natPosMeasure p) α)
    {a : Fin n → ℝ} (ha : StrictMono a) (hα : Finset.univ.image a = α)
    (hpref : ∀ i : Fin n, i.1 < n - 3 → a i = (i.1 + 1 : ℝ)) :
    quantizationError n (natPosMeasure p) = (4 / 3 : ℝ) * (2 : ℝ)⁻¹ ^ (n - 1) ∧
      ((a ⟨n - 3, by omega⟩ = (n - 2 : ℝ) ∧
          a ⟨n - 2, by omega⟩ = natIntervalAv p (n - 1) n ∧
          a ⟨n - 1, by omega⟩ = natTailAv p (n + 1)) ∨
        (a ⟨n - 3, by omega⟩ = natIntervalAv p (n - 2) (n - 1) ∧
          a ⟨n - 2, by omega⟩ = natIntervalAv p n (n + 1) ∧
          a ⟨n - 1, by omega⟩ = natTailAv p (n + 2))) ∧
      (α = Finset.univ.image (natCutpointMeans p n (dyadicTailCutpointsA n)) ∨
        α = Finset.univ.image (natCutpointMeans p n (dyadicTailCutpointsB n))) :=
  (tail_dyadic_optimal_classification hp.isPosNatPMF (by have := hp.two_le; omega)
    (fun _ hj ↦ hp.tail_eq hj) hn).2 hopt ha hα hpref

/-- Converse optimality for Theorem 1.3: whenever `n ≥ k + 2` and the `n`-th quantization error
equals `(4 / 3) * 2⁻¹ ^ (n - 1)`, both candidate sets `dyadicTailCutpointsA n` and
`dyadicTailCutpointsB n` are optimal sets of `n`-means. -/
theorem main_theorem_candidates {k : ℕ} {p : ℕ → ℝ} (hp : IsDyadicPrefixPermPMF k p) {n : ℕ}
    (hn : k + 2 ≤ n)
    (hq : quantizationError n (natPosMeasure p) = (4 / 3 : ℝ) * (2 : ℝ)⁻¹ ^ (n - 1)) :
    IsOptimalNMeans n (natPosMeasure p)
        (Finset.univ.image (natCutpointMeans p n (dyadicTailCutpointsA n))) ∧
      IsOptimalNMeans n (natPosMeasure p)
        (Finset.univ.image (natCutpointMeans p n (dyadicTailCutpointsB n))) :=
  isOptimalNMeans_dyadicTailCandidates hp.isPosNatPMF (by have := hp.two_le; omega)
    (fun _ hj ↦ hp.tail_eq hj) hn hq

/-! ### 2. Illustrative Example (`k = 4`, `n = 6`, `main.tex` lines 294–298) -/

/-- Probability mass function for the `k = 4` permutation `(1 / 8, 1 / 4, 1 / 2)` on `{1, 2, 3}`
with dyadic tail `2⁻¹ ^ j` for `j ≥ 4`. -/
@[expose] noncomputable def exampleDistPMF (j : ℕ) : ℝ :=
  if j = 0 then 0
  else if j = 1 then 1 / 8
  else if j = 2 then 1 / 4
  else if j = 3 then 1 / 2
  else (2 : ℝ)⁻¹ ^ j

/-- Definitional unfolding of `exampleDistPMF`. -/
theorem exampleDistPMF_def (j : ℕ) :
    exampleDistPMF j =
      if j = 0 then 0
      else if j = 1 then 1 / 8
      else if j = 2 then 1 / 4
      else if j = 3 then 1 / 2
      else (2 : ℝ)⁻¹ ^ j := rfl

@[simp]
theorem exampleDistPMF_zero : exampleDistPMF 0 = 0 := by simp [exampleDistPMF_def]

@[simp]
theorem exampleDistPMF_one : exampleDistPMF 1 = 1 / 8 := by simp [exampleDistPMF_def]

@[simp]
theorem exampleDistPMF_two : exampleDistPMF 2 = 1 / 4 := by simp [exampleDistPMF_def]

@[simp]
theorem exampleDistPMF_three : exampleDistPMF 3 = 1 / 2 := by simp [exampleDistPMF_def]

/-- On `{4, 5, ...}`, `exampleDistPMF j = 2⁻¹ ^ j`. -/
theorem exampleDistPMF_ge_four {j : ℕ} (hj : 4 ≤ j) :
    exampleDistPMF j = (2 : ℝ)⁻¹ ^ j := by
  simp [exampleDistPMF_def, show j ≠ 0 by omega, show j ≠ 1 by omega,
    show j ≠ 2 by omega, show j ≠ 3 by omega]

/-- `exampleDistPMF` is a dyadic prefix-permutation distribution of order `k = 4`. -/
theorem isDyadicPrefixPermPMF_exampleDistPMF : IsDyadicPrefixPermPMF 4 exampleDistPMF := by
  refine ⟨by omega, exampleDistPMF_zero, ⟨Equiv.swap (0 : Fin 3) 2, fun i ↦ ?_⟩,
    fun j hj ↦ exampleDistPMF_ge_four hj⟩
  fin_cases i <;> norm_num [Equiv.swap_apply_def]

/-- **Example (`main.tex` lines 294–298)**: for `exampleDistPMF` (`k = 4`) and `n = 6`, if `α`
is an optimal set of `6`-means whose ordered enumeration satisfies `a 0 = 1, a 1 = 2, a 2 = 3`,
then `quantizationError 6 (natPosMeasure exampleDistPMF) = 1 / 24` and `(a 3, a 4, a 5)` equals
either `(4, Av[5, 6], Av[7, ∞))` or `(Av[4, 5], Av[6, 7], Av[8, ∞))`. -/
theorem example_k4_n6 {α : Finset ℝ}
    (hopt : IsOptimalNMeans 6 (natPosMeasure exampleDistPMF) α) {a : Fin 6 → ℝ}
    (ha : StrictMono a) (hα : Finset.univ.image a = α)
    (ha0 : a 0 = 1) (ha1 : a 1 = 2) (ha2 : a 2 = 3) :
    quantizationError 6 (natPosMeasure exampleDistPMF) = 1 / 24 ∧
      ((a 3 = 4 ∧
          a 4 = natIntervalAv exampleDistPMF 5 6 ∧
          a 5 = natTailAv exampleDistPMF 7) ∨
        (a 3 = natIntervalAv exampleDistPMF 4 5 ∧
          a 4 = natIntervalAv exampleDistPMF 6 7 ∧
          a 5 = natTailAv exampleDistPMF 8)) ∧
      (α = Finset.univ.image (natCutpointMeans exampleDistPMF 6 (dyadicTailCutpointsA 6)) ∨
        α = Finset.univ.image (natCutpointMeans exampleDistPMF 6 (dyadicTailCutpointsB 6))) := by
  have hpref : ∀ i : Fin 6, i.1 < 6 - 3 → a i = (i.1 + 1 : ℝ) := by
    intro i hi
    fin_cases i <;> simp at hi <;> norm_num [ha0, ha1, ha2]
  obtain ⟨hq, hmeans, hsets⟩ :=
    main_theorem isDyadicPrefixPermPMF_exampleDistPMF (by omega : 4 + 2 ≤ 6) hopt ha hα hpref
  norm_num at hq hmeans
  exact ⟨hq, hmeans, hsets⟩

/-! ### 3. Proposition 3.3.3 (`\label{prop3333}`, quantization dimension) -/

/-- **Proposition 3.3.3 (`\label{prop3333}`)**: assuming Conjecture 1.5
(`DyadicPrefixPermConjecture`), for any dyadic prefix-permutation distribution `p` of order
`k ≥ 2`, the quantization dimension of `natPosMeasure p` exists and equals `0`. -/
theorem quantizationDimension_eq_zero_of_conjecture (hconj : DyadicPrefixPermConjecture)
    {k : ℕ} {p : ℕ → ℝ} (hp : IsDyadicPrefixPermPMF k p) :
    HasQuantizationDimension (natPosMeasure p) 0 ∧
      quantizationDimension (natPosMeasure p) = 0 := by
  have := hp.isProbabilityMeasure
  have hint := (integrable_sq_natPosMeasure_iff hp.isPosNatPMF.nonneg).2 hp.summable_mul_sq
  have hsupp := infinite_support_natPosMeasure hp.isPosNatPMF
  have hev : ∀ᶠ n : ℕ in atTop,
      0 < quantizationError n (natPosMeasure p) ∧
        quantizationError n (natPosMeasure p) ≤ (8 / 3 : ℝ) * (2 : ℝ)⁻¹ ^ n := by
    refine eventually_atTop.2 ⟨k + 2, fun n hn ↦ ?_⟩
    obtain ⟨α, hopt⟩ := exists_isOptimalNMeans hint (by omega : 1 ≤ n)
    obtain ⟨a, ha, hα⟩ :=
      exists_strictMono_enum_of_isOptimalNMeans hp.isPosNatPMF hp.summable_mul_sq hopt
    have hq := (main_theorem hp hn hopt ha hα (hconj k p hp n hn α hopt a ha hα)).1
    refine ⟨quantizationError_pos_of_infinite_support hint hsupp (by omega : 1 ≤ n), ?_⟩
    rw [hq]
    conv_rhs => rw [show n = (n - 1) + 1 by omega, pow_succ]
    linarith [show (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ (n - 1) by positivity]
  exact ⟨hasQuantizationDimension_zero_of_eventually_exp_decay
      (by norm_num) (by norm_num) (by norm_num) hev,
    quantizationDimension_eq_zero_of_eventually_exp_decay
      (by norm_num) (by norm_num) (by norm_num) hev⟩

end Papers.arxiv_2305_02372
