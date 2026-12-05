module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. Mahesh Krishna, "Continuous Rankin Bound
   for Hilbert and Banach Spaces", arXiv:2311.07606 (v1), https://arxiv.org/abs/2311.07606v1, DOI:
   https://doi.org/10.7153/mia-2025-28-20. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Prod
public import PaperLib.Analysis.ContinuousFrame.Defs
public import PaperLib.MeasureTheory.Integral.PettisDunford

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Continuous Rankin Bound for Hilbert Spaces

Formalization under standard Lean axioms of Sections 1 and 2 of K. Mahesh Krishna,
"Continuous Rankin Bound for Hilbert and Banach Spaces", `arXiv:2311.07606v1`.

## Main declarations

- Off-diagonal functionals: `offDiagPairs`, `minOffDiagDistSq`, `maxOffDiagInner`,
  `maxOffDiagInner_eq_one_sub_half_minOffDiagDistSq`,
  `minOffDiagDistSq_eq_two_mul_one_sub_maxOffDiagInner`.
- Classical finite Rankin bound: `offDiag_univ_nonempty_of_two_le_card`,
  `sup'_offDiag_inner_eq_maxOffDiagInner`, `inf'_offDiag_distSq_eq_minOffDiagDistSq`,
  `rankin_bound_fintype_inner`, `rankin_bound_fintype_dist_sq`, `rankin_bound_inner`,
  `rankin_bound_dist_sq`, `rankin_bound_fin_sup'`, `rankin_bound_fin_inf'`.
- Continuous frames, Bessel families, and bridges: `IsContinuousFrameWithBounds`,
  `IsContinuousFrame`, `IsContinuousBesselWithBound`, `IsContinuousBessel`,
  `IsNormalizedContinuousBessel`, `isContinuousFrameWithBounds_iff_innerProductSpace`,
  `isContinuousFrameWithBounds_iff_of_stronglyMeasurable`,
  `isContinuousBessel_iff_innerProductSpace`.
- Operators and Pettis integrals: `hilbertAnalysisCLM`, `coeFn_hilbertAnalysisCLM`,
  `norm_hilbertAnalysisCLM_apply_sq`, `opNorm_hilbertAnalysisCLM_le`, `hilbertSynthesisCLM`,
  `inner_hilbertSynthesisCLM_right`, `hasPettisExpectation_smul_of_mem_Lp`,
  `isPettisIntegrable_smul_of_mem_Lp`, `hilbertSynthesisCLM_eq_pettisExpectation`,
  `hilbertFrameCLM`, `inner_hilbertFrameCLM_self`, `isSelfAdjoint_hilbertFrameCLM`,
  `isPositive_hilbertFrameCLM`, `hilbertFrameCLM_eq_pettisExpectation`.
- Measure finiteness and counterexamples: `measure_univ_lt_top_of_finiteDimensional`,
  `measureReal_univ_le_finrank_mul_bound`, `counterexample_infinite_measure_count_lp2`,
  `counterexample_zero_offDiag_measure_hilbert`, `counterexample_zero_offDiag_measure_parseval`.
- Continuous Rankin bound and discrete specialization: `continuous_rankin_bound_mul`,
  `continuous_rankin_bound_inner`, `continuous_rankin_bound_dist_sq`,
  `continuous_rankin_bound_inner_of_finiteDimensional`,
  `continuous_rankin_bound_dist_sq_of_finiteDimensional`, `rankin_bound_inner_via_continuous`,
  `rankin_bound_dist_sq_via_continuous`.
- Continuous Rankin/Grassmannian optimization and witnesses: `optimalContinuousRankinValue`,
  `optimalContinuousSeparationValue`, `IsOptimalContinuousRankinFamily`,
  `IsMaxSeparationContinuousBesselFamily`, `isOptimalContinuousRankinFamily_iff_isMaxSeparation`,
  `isOptimalContinuousRankinFamily_of_eq_rankin_bound`,
  `exists_isOptimalContinuousRankinFamily_fin_two_lp2`,
  `exists_isOptimalContinuousRankinFamily_Icc_lp2_real`,
  `witness_continuous_rankin_bound_lp2_mixed`.

## Source correspondence

- Section 1, Theorem 1.1: `rankin_bound_fin_sup'`,
  `rankin_bound_fin_inf'`, `rankin_bound_inner`, `rankin_bound_dist_sq`.
- Section 2, Definition 2.1 (lines 118–128) & Operators/Pettis integrals (lines 129–141):
  `IsContinuousFrameWithBounds`, `IsContinuousBessel`, `hilbertAnalysisCLM`, `hilbertSynthesisCLM`,
  `hilbertFrameCLM`, `hilbertSynthesisCLM_eq_pettisExpectation`,
  `hilbertFrameCLM_eq_pettisExpectation`.
- Section 2, Theorem 2.2 & Corollary 2.3:
  `measure_univ_lt_top_of_finiteDimensional`, `continuous_rankin_bound_mul`,
  `continuous_rankin_bound_inner`, `continuous_rankin_bound_dist_sq`,
  `rankin_bound_inner_via_continuous`, `rankin_bound_dist_sq_via_continuous`.
- Section 2, Question 2.4: `optimalContinuousRankinValue`,
  `IsOptimalContinuousRankinFamily`, `IsMaxSeparationContinuousBesselFamily`,
  `isOptimalContinuousRankinFamily_iff_isMaxSeparation`.

## Formalization Notes

1. **Infinite-dimensional measure finiteness in Theorem 2.2 (`RANKIN.tex` lines 117, 153)**:
   Line 117 allows infinite-dimensional $\mathcal{H}$, while line 153 cites Lemma 2.3 of Krishna
   (2023) for $\mu(\Omega) < \infty$ and $\chi_\Omega \in \mathcal{L}^2(\Omega)$. This holds
   unconditionally on every measure space when $\dim \mathcal{H} < \infty$
   (`measure_univ_lt_top_of_finiteDimensional`), but fails for the orthonormal basis of
   $\ell^2(\mathbb{N})$ over $(\mathbb{N}, \mathrm{count})$ where
   $\mu(\mathbb{N}) = (\mu \times \mu)(\Delta) = (\mu \times \mu)(\Delta^c) = \infty$
   (`counterexample_infinite_measure_count_lp2`). Assuming `[IsFiniteMeasure μ]` (as in Theorem 3.2)
   or `[FiniteDimensional ℝ H]` repairs Theorem 2.2.
2. **Positivity of off-diagonal product measure in Theorem 2.2 (`RANKIN.tex` lines 145, 149, 165)**:
   The cleared-denominator inequality (`continuous_rankin_bound_mul`) holds for any finite measure,
   whereas dividing by $(\mu \times \mu)((\Omega \times \Omega) \setminus \Delta)$ in (4) and (5)
   requires $0 < (\mu \times \mu)((\Omega \times \Omega) \setminus \Delta)$, as witnessed on
   $(\mathrm{Bool}, \delta_{\mathrm{false}})$ (`counterexample_zero_offDiag_measure_hilbert`,
   `counterexample_zero_offDiag_measure_parseval`).
-/

@[expose] public section

open Filter MeasureTheory Set Topology ContinuousLinearMap
open scoped InnerProductSpace ENNReal NNReal ComplexConjugate lp

namespace Papers.arxiv_2311_07606

/-! ### Off-diagonal index pairs, mutual coherence, and minimum squared separation -/

section OffDiagFunctionals

/-- The set of off-diagonal index pairs `{p : Ω × Ω | p.1 ≠ p.2}`. -/
def offDiagPairs (Ω : Type*) : Set (Ω × Ω) := {p : Ω × Ω | p.1 ≠ p.2}

/-- Definitional equation for `offDiagPairs`. -/
theorem offDiagPairs_def (Ω : Type*) : offDiagPairs Ω = {p : Ω × Ω | p.1 ≠ p.2} := rfl

/-- Membership characterization for `offDiagPairs`. -/
@[simp, grind =] theorem mem_offDiagPairs_iff {Ω : Type*} {p : Ω × Ω} :
    p ∈ offDiagPairs Ω ↔ p.1 ≠ p.2 := Iff.rfl

/-- Removing `Set.diagonal Ω` from `Set.univ ×ˢ Set.univ` yields `offDiagPairs Ω`. -/
theorem univ_prod_univ_diff_diagonal_eq (Ω : Type*) :
    (Set.univ ×ˢ Set.univ) \ Set.diagonal Ω = offDiagPairs Ω := by ext ⟨α, β⟩; simp [offDiagPairs]

/-- The complement of `Set.diagonal Ω` in `Ω × Ω` equals `offDiagPairs Ω`. -/
@[simp] theorem compl_diagonal_eq (Ω : Type*) : (Set.diagonal Ω)ᶜ = offDiagPairs Ω := by
  ext ⟨α, β⟩; simp [offDiagPairs]

/-- `offDiagPairs Ω` is nonempty if and only if `Ω` has at least two distinct elements. -/
theorem offDiagPairs_nonempty_iff {Ω : Type*} : (offDiagPairs Ω).Nonempty ↔ Nontrivial Ω :=
  ⟨fun ⟨⟨α, β⟩, h⟩ ↦ ⟨⟨α, β, h⟩⟩, fun ⟨⟨α, β, h⟩⟩ ↦ ⟨(α, β), h⟩⟩

/-- When `Ω` is a subsingleton, `offDiagPairs Ω` is empty. -/
theorem offDiagPairs_eq_empty_of_subsingleton {Ω : Type*} [Subsingleton Ω] :
    offDiagPairs Ω = ∅ := by ext ⟨α, β⟩; simp [Subsingleton.elim α β]

section NormOnly

variable {Ω H : Type*} [NormedAddCommGroup H]

/-- Off-diagonal squared-distance infimum $\mathcal{N}(\tau) = \inf_{\alpha \neq \beta}
\|\tau_\alpha - \tau_\beta\|^2$ of `τ : Ω → H`. -/
noncomputable def minOffDiagDistSq (τ : Ω → H) : ℝ :=
  sInf ((fun p : Ω × Ω ↦ ‖τ p.1 - τ p.2‖ ^ 2) '' offDiagPairs Ω)

/-- Definitional equation for `minOffDiagDistSq`. -/
theorem minOffDiagDistSq_def (τ : Ω → H) :
    minOffDiagDistSq τ = sInf ((fun p : Ω × Ω ↦ ‖τ p.1 - τ p.2‖ ^ 2) '' offDiagPairs Ω) := rfl

/-- For any family `τ : Ω → H`, the off-diagonal squared-distance image is bounded below by `0`. -/
theorem bddBelow_image_offDiag_distSq (τ : Ω → H) :
    BddBelow ((fun p : Ω × Ω ↦ ‖τ p.1 - τ p.2‖ ^ 2) '' offDiagPairs Ω) :=
  ⟨0, by rintro _ ⟨_, -, rfl⟩; exact sq_nonneg _⟩

/-- Every distinct pair `α ≠ β` satisfies `minOffDiagDistSq τ ≤ ‖τ α - τ β‖ ^ 2`. -/
theorem minOffDiagDistSq_le_distSq (τ : Ω → H) {α β : Ω} (hne : α ≠ β) :
    minOffDiagDistSq τ ≤ ‖τ α - τ β‖ ^ 2 :=
  csInf_le (bddBelow_image_offDiag_distSq τ) ⟨(α, β), hne, rfl⟩

/-- Unconditional upper bound `minOffDiagDistSq τ ≤ 4` for any unit-norm family `τ : Ω → H`. -/
theorem minOffDiagDistSq_le_four {τ : Ω → H} (hu : ∀ α, ‖τ α‖ = 1) : minOffDiagDistSq τ ≤ 4 := by
  by_cases hΩ : Nontrivial Ω
  · obtain ⟨α, β, hne⟩ := hΩ
    have hle : ‖τ α - τ β‖ ≤ 2 :=
      (norm_sub_le (τ α) (τ β)).trans_eq (by rw [hu α, hu β]; norm_num)
    exact (minOffDiagDistSq_le_distSq τ hne).trans
      ((pow_le_pow_left₀ (norm_nonneg _) hle 2).trans_eq (by norm_num))
  · rw [not_nontrivial_iff_subsingleton] at hΩ
    simp [minOffDiagDistSq, offDiagPairs_eq_empty_of_subsingleton]

end NormOnly

variable {Ω H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Off-diagonal inner-product supremum $\mathcal{M}(\tau) = \sup_{\alpha \neq \beta}
\langle \tau_\alpha, \tau_\beta \rangle$ of `τ : Ω → H`. -/
noncomputable def maxOffDiagInner (τ : Ω → H) : ℝ :=
  sSup ((fun p : Ω × Ω ↦ ⟪τ p.1, τ p.2⟫_ℝ) '' offDiagPairs Ω)

/-- Definitional equation for `maxOffDiagInner`. -/
theorem maxOffDiagInner_def (τ : Ω → H) :
    maxOffDiagInner τ = sSup ((fun p : Ω × Ω ↦ ⟪τ p.1, τ p.2⟫_ℝ) '' offDiagPairs Ω) := rfl

/-- For a unit-norm family `τ : Ω → H`, the off-diagonal inner-product image is bounded above
by `1`. -/
theorem bddAbove_image_offDiag_inner {τ : Ω → H} (h_unit : ∀ α, ‖τ α‖ = 1) :
    BddAbove ((fun p : Ω × Ω ↦ ⟪τ p.1, τ p.2⟫_ℝ) '' offDiagPairs Ω) := by
  refine ⟨1, ?_⟩; rintro _ ⟨⟨α, β⟩, -, rfl⟩
  exact (le_abs_self _).trans ((abs_real_inner_le_norm (τ α) (τ β)).trans_eq
    (by rw [h_unit α, h_unit β, mul_one]))

/-- Every distinct pair `α ≠ β` satisfies `⟪τ α, τ β⟫_ℝ ≤ maxOffDiagInner τ` when `τ` is
unit-norm. -/
theorem inner_le_maxOffDiagInner {τ : Ω → H} (h_unit : ∀ α, ‖τ α‖ = 1) {α β : Ω} (hne : α ≠ β) :
    ⟪τ α, τ β⟫_ℝ ≤ maxOffDiagInner τ :=
  le_csSup (bddAbove_image_offDiag_inner h_unit) ⟨(α, β), hne, rfl⟩

/-- Unconditional lower bound `-1 ≤ maxOffDiagInner τ` for any unit-norm family `τ : Ω → H`. -/
theorem neg_one_le_maxOffDiagInner {τ : Ω → H} (h_unit : ∀ α, ‖τ α‖ = 1) :
    -1 ≤ maxOffDiagInner τ := by
  by_cases hΩ : Nontrivial Ω
  · obtain ⟨α, β, hne⟩ := hΩ
    exact (neg_le_of_abs_le ((abs_real_inner_le_norm (τ α) (τ β)).trans_eq
      (by rw [h_unit α, h_unit β, mul_one]))).trans (inner_le_maxOffDiagInner h_unit hne)
  · rw [not_nontrivial_iff_subsingleton] at hΩ
    simp [maxOffDiagInner, offDiagPairs_eq_empty_of_subsingleton]

private lemma norm_sub_sq_eq_two_mul_one_sub_inner {x y : H} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    ‖x - y‖ ^ 2 = 2 * (1 - ⟪x, y⟫_ℝ) := by rw [norm_sub_sq_real, hx, hy]; ring

private lemma inner_eq_one_sub_half_norm_sub_sq {x y : H} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    ⟪x, y⟫_ℝ = 1 - ‖x - y‖ ^ 2 / 2 := by rw [norm_sub_sq_eq_two_mul_one_sub_inner hx hy]; ring

/-- For a unit-norm family `τ : Ω → H` on a nontrivial index type `Ω`,
`maxOffDiagInner τ = 1 - minOffDiagDistSq τ / 2`. -/
theorem maxOffDiagInner_eq_one_sub_half_minOffDiagDistSq [Nontrivial Ω] {τ : Ω → H}
    (h_unit : ∀ α, ‖τ α‖ = 1) : maxOffDiagInner τ = 1 - minOffDiagDistSq τ / 2 := by
  obtain ⟨p₀, hp₀⟩ := offDiagPairs_nonempty_iff.mpr ‹Nontrivial Ω›
  refine le_antisymm (csSup_le ⟨_, p₀, hp₀, rfl⟩ ?_) ?_
  · rintro _ ⟨⟨α, β⟩, hne, rfl⟩; dsimp only
    rw [inner_eq_one_sub_half_norm_sub_sq (h_unit α) (h_unit β)]
    linarith [minOffDiagDistSq_le_distSq τ hne]
  · have hle : 2 * (1 - maxOffDiagInner τ) ≤ minOffDiagDistSq τ := by
      refine le_csInf ⟨_, p₀, hp₀, rfl⟩ ?_; rintro _ ⟨⟨α, β⟩, hne, rfl⟩; dsimp only
      rw [norm_sub_sq_eq_two_mul_one_sub_inner (h_unit α) (h_unit β)]
      linarith [inner_le_maxOffDiagInner h_unit hne]
    linarith

/-- For a unit-norm family `τ : Ω → H` on a nontrivial index type `Ω`,
`minOffDiagDistSq τ = 2 * (1 - maxOffDiagInner τ)`. -/
theorem minOffDiagDistSq_eq_two_mul_one_sub_maxOffDiagInner [Nontrivial Ω] {τ : Ω → H}
    (h_unit : ∀ α, ‖τ α‖ = 1) : minOffDiagDistSq τ = 2 * (1 - maxOffDiagInner τ) := by
  rw [maxOffDiagInner_eq_one_sub_half_minOffDiagDistSq h_unit]; ring

end OffDiagFunctionals

/-! ### Classical finite Rankin bound -/

section FiniteRankinBound

/-- When `2 ≤ Fintype.card ι`, `(Finset.univ : Finset ι).offDiag` is nonempty. -/
theorem offDiag_univ_nonempty_of_two_le_card {ι : Type*} [Fintype ι] (h : 2 ≤ Fintype.card ι) :
    (Finset.univ : Finset ι).offDiag.Nonempty := by
  obtain ⟨j, k, hjk⟩ := Fintype.one_lt_card_iff_nontrivial.mp (by omega : 1 < Fintype.card ι)
  exact ⟨(j, k), Finset.mem_offDiag.mpr ⟨Finset.mem_univ j, Finset.mem_univ k, hjk⟩⟩

/-- `Finset.sup'` of `⟪τ j, τ k⟫_ℝ` over `Finset.univ.offDiag` agrees with `maxOffDiagInner τ`. -/
theorem sup'_offDiag_inner_eq_maxOffDiagInner {ι H : Type*} [Fintype ι] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (h : (Finset.univ : Finset ι).offDiag.Nonempty) (τ : ι → H) :
    ((Finset.univ : Finset ι).offDiag.sup' h fun p ↦ ⟪τ p.1, τ p.2⟫_ℝ) = maxOffDiagInner τ := by
  refine le_antisymm (Finset.sup'_le h _ fun p hp ↦
    le_csSup (Set.Finite.bddAbove ((Set.toFinite _).image _))
      ⟨p, (Finset.mem_offDiag.mp hp).2.2, rfl⟩) ?_
  obtain ⟨p₀, hp₀⟩ := h
  refine csSup_le ⟨_, p₀, (Finset.mem_offDiag.mp hp₀).2.2, rfl⟩ ?_; rintro _ ⟨p, hp, rfl⟩
  exact Finset.le_sup' (fun q : ι × ι ↦ ⟪τ q.1, τ q.2⟫_ℝ)
    (Finset.mem_offDiag.mpr ⟨Finset.mem_univ p.1, Finset.mem_univ p.2, hp⟩)

/-- `Finset.inf'` of `‖τ j - τ k‖ ^ 2` over `Finset.univ.offDiag` agrees with
`minOffDiagDistSq τ`. -/
theorem inf'_offDiag_distSq_eq_minOffDiagDistSq {ι H : Type*} [Fintype ι] [NormedAddCommGroup H]
    (h : (Finset.univ : Finset ι).offDiag.Nonempty) (τ : ι → H) :
    ((Finset.univ : Finset ι).offDiag.inf' h fun p ↦ ‖τ p.1 - τ p.2‖ ^ 2) = minOffDiagDistSq τ := by
  have ⟨p₀, hp₀⟩ := h
  refine le_antisymm (le_csInf ⟨_, p₀, (Finset.mem_offDiag.mp hp₀).2.2, rfl⟩ ?_)
    (Finset.le_inf' h _ fun p hp ↦
      csInf_le (bddBelow_image_offDiag_distSq τ) ⟨p, (Finset.mem_offDiag.mp hp).2.2, rfl⟩)
  rintro _ ⟨p, hp, rfl⟩
  exact Finset.inf'_le (fun q : ι × ι ↦ ‖τ q.1 - τ q.2‖ ^ 2)
    (Finset.mem_offDiag.mpr ⟨Finset.mem_univ p.1, Finset.mem_univ p.2, hp⟩)

variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Classical finite Rankin bound for mutual coherence on a finite index type `ι` with
`2 ≤ Fintype.card ι`: `-(1 : ℝ) / ((Fintype.card ι : ℝ) - 1) ≤ maxOffDiagInner τ`. -/
theorem rankin_bound_fintype_inner [Fintype ι] (hcard : 2 ≤ Fintype.card ι) {τ : ι → H}
    (h_unit : ∀ j, ‖τ j‖ = 1) : -(1 : ℝ) / ((Fintype.card ι : ℝ) - 1) ≤ maxOffDiagInner τ := by
  classical
  have hrow : ∀ j : ι,
      (∑ k : ι, ⟪τ j, τ k⟫_ℝ) ≤ 1 + ((Fintype.card ι : ℝ) - 1) * maxOffDiagInner τ := fun j ↦ by
    rw [← Finset.add_sum_erase Finset.univ (fun k ↦ ⟪τ j, τ k⟫_ℝ) (Finset.mem_univ j),
      real_inner_self_eq_norm_sq, h_unit j, one_pow]
    have hsum_le : (∑ k ∈ Finset.univ.erase j, ⟪τ j, τ k⟫_ℝ) ≤
        ∑ _ ∈ Finset.univ.erase j, maxOffDiagInner τ := Finset.sum_le_sum fun k hk ↦
      inner_le_maxOffDiagInner h_unit (Finset.ne_of_mem_erase hk).symm
    rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ,
      nsmul_eq_mul, Nat.cast_sub (by omega), Nat.cast_one] at hsum_le; linarith
  have h0 : (0 : ℝ) ≤ ∑ j : ι, ∑ k : ι, ⟪τ j, τ k⟫_ℝ := (sq_nonneg ‖∑ j : ι, τ j‖).trans_eq <|
    (real_inner_self_eq_norm_sq _).symm.trans (by simp_rw [sum_inner, inner_sum])
  have htot : (∑ j : ι, ∑ k : ι, ⟪τ j, τ k⟫_ℝ) ≤
      (Fintype.card ι : ℝ) * (1 + ((Fintype.card ι : ℝ) - 1) * maxOffDiagInner τ) :=
    (Finset.sum_le_sum fun j _ ↦ hrow j).trans_eq
      (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul])
  have hnm1_pos : (0 : ℝ) < (Fintype.card ι : ℝ) - 1 := by
    have : (2 : ℝ) ≤ Fintype.card ι := Nat.ofNat_le_cast.mpr hcard; linarith
  have h1 := nonneg_of_mul_nonneg_right (h0.trans htot) (Nat.cast_pos.mpr (by omega))
  rw [div_le_iff₀ hnm1_pos]; linarith

/-- Classical finite Rankin bound for minimum squared separation on `ι` (`2 ≤ Fintype.card ι`). -/
theorem rankin_bound_fintype_dist_sq [Fintype ι] (hcard : 2 ≤ Fintype.card ι) {τ : ι → H}
    (h_unit : ∀ j, ‖τ j‖ = 1) :
    minOffDiagDistSq τ ≤ (2 * (Fintype.card ι : ℝ)) / ((Fintype.card ι : ℝ) - 1) := by
  have : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hinner := rankin_bound_fintype_inner hcard h_unit
  rw [maxOffDiagInner_eq_one_sub_half_minOffDiagDistSq h_unit] at hinner
  have hnm1_pos : (0 : ℝ) < (Fintype.card ι : ℝ) - 1 := by
    have : (2 : ℝ) ≤ Fintype.card ι := Nat.ofNat_le_cast.mpr hcard; linarith
  rw [le_div_iff₀ hnm1_pos]; rw [div_le_iff₀ hnm1_pos] at hinner; linarith

/-- Finite Rankin mutual-coherence bound for `n` unit vectors (`2 ≤ n`) in `H`. -/
theorem rankin_bound_inner {n : ℕ} (hn : 2 ≤ n) {τ : Fin n → H} (h_unit : ∀ j, ‖τ j‖ = 1) :
    -(1 : ℝ) / ((n : ℝ) - 1) ≤ maxOffDiagInner τ := by
  simpa [Fintype.card_fin] using rankin_bound_fintype_inner (ι := Fin n) (by simpa) h_unit

/-- Finite Rankin squared-distance bound for `n` unit vectors (`2 ≤ n`) in `H`. -/
theorem rankin_bound_dist_sq {n : ℕ} (hn : 2 ≤ n) {τ : Fin n → H} (h_unit : ∀ j, ‖τ j‖ = 1) :
    minOffDiagDistSq τ ≤ (2 * (n : ℝ)) / ((n : ℝ) - 1) := by
  simpa [Fintype.card_fin] using rankin_bound_fintype_dist_sq (ι := Fin n) (by simpa) h_unit

/-- Classical Rankin maximum inner-product bound in `EuclideanSpace ℝ (Fin d)` via `Finset.sup'`. -/
theorem rankin_bound_fin_sup' {d n : ℕ} (hn : 2 ≤ n) {τ : Fin n → EuclideanSpace ℝ (Fin d)}
    (h_unit : ∀ j, ‖τ j‖ = 1) : -(1 : ℝ) / ((n : ℝ) - 1) ≤
      ((Finset.univ : Finset (Fin n)).offDiag.sup'
        (offDiag_univ_nonempty_of_two_le_card (by simpa using hn)) fun p ↦ ⟪τ p.1, τ p.2⟫_ℝ) := by
  rw [sup'_offDiag_inner_eq_maxOffDiagInner]; exact rankin_bound_inner hn h_unit

/-- Classical Rankin minimum squared-distance bound in `EuclideanSpace ℝ (Fin d)` via
`Finset.inf'`. -/
theorem rankin_bound_fin_inf' {d n : ℕ} (hn : 2 ≤ n) {τ : Fin n → EuclideanSpace ℝ (Fin d)}
    (h_unit : ∀ j, ‖τ j‖ = 1) : ((Finset.univ : Finset (Fin n)).offDiag.inf'
      (offDiag_univ_nonempty_of_two_le_card (by simpa using hn)) fun p ↦ ‖τ p.1 - τ p.2‖ ^ 2) ≤
      (2 * (n : ℝ)) / ((n : ℝ) - 1) := by
  rw [inf'_offDiag_distSq_eq_minOffDiagDistSq]; exact rankin_bound_dist_sq hn h_unit

end FiniteRankinBound

/-! ### Continuous frames, continuous Bessel families, and bridges -/

section ContinuousBesselDefs

variable (𝕜 : Type*) [RCLike 𝕜]
variable {Ω H : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- `τ : Ω → H` is a continuous `(a, b)`-frame over `(Ω, μ)` if `α ↦ ⟪h, τ α⟫_𝕜` is measurable for
each `h : H`, `0 < a ≤ b`, and `a * ‖h‖ ^ 2 ≤ ∫ α, ‖⟪h, τ α⟫_𝕜‖ ^ 2 ∂μ ≤ b * ‖h‖ ^ 2`. -/
def IsContinuousFrameWithBounds (μ : Measure Ω) (τ : Ω → H) (a b : ℝ) : Prop :=
  (∀ h : H, Measurable (fun α ↦ ⟪h, τ α⟫_𝕜)) ∧
    0 < a ∧ a ≤ b ∧ ∀ h : H, Integrable (fun α ↦ ‖⟪h, τ α⟫_𝕜‖ ^ 2) μ ∧
      a * ‖h‖ ^ 2 ≤ (∫ α, ‖⟪h, τ α⟫_𝕜‖ ^ 2 ∂μ) ∧ (∫ α, ‖⟪h, τ α⟫_𝕜‖ ^ 2 ∂μ) ≤ b * ‖h‖ ^ 2

/-- Definitional equation for `IsContinuousFrameWithBounds`. -/
theorem isContinuousFrameWithBounds_def (μ : Measure Ω) (τ : Ω → H) (a b : ℝ) :
    IsContinuousFrameWithBounds 𝕜 μ τ a b =
      ((∀ h : H, Measurable (fun α ↦ ⟪h, τ α⟫_𝕜)) ∧ 0 < a ∧ a ≤ b ∧
        ∀ h : H, Integrable (fun α ↦ ‖⟪h, τ α⟫_𝕜‖ ^ 2) μ ∧
          a * ‖h‖ ^ 2 ≤ (∫ α, ‖⟪h, τ α⟫_𝕜‖ ^ 2 ∂μ) ∧
            (∫ α, ‖⟪h, τ α⟫_𝕜‖ ^ 2 ∂μ) ≤ b * ‖h‖ ^ 2) := rfl

variable {𝕜}

/-- Unfolding equivalence for `IsContinuousFrameWithBounds`. -/
@[simp, grind =]
theorem isContinuousFrameWithBounds_iff {μ : Measure Ω} {τ : Ω → H} {a b : ℝ} :
    IsContinuousFrameWithBounds 𝕜 μ τ a b ↔
      (∀ h : H, Measurable (fun α ↦ ⟪h, τ α⟫_𝕜)) ∧ 0 < a ∧ a ≤ b ∧
        ∀ h : H, Integrable (fun α ↦ ‖⟪h, τ α⟫_𝕜‖ ^ 2) μ ∧
          a * ‖h‖ ^ 2 ≤ (∫ α, ‖⟪h, τ α⟫_𝕜‖ ^ 2 ∂μ) ∧
            (∫ α, ‖⟪h, τ α⟫_𝕜‖ ^ 2 ∂μ) ≤ b * ‖h‖ ^ 2 := Iff.rfl

variable (𝕜) in
/-- `τ : Ω → H` is a continuous frame over `(Ω, μ)` if it admits frame bounds `0 < a ≤ b`. -/
def IsContinuousFrame (μ : Measure Ω) (τ : Ω → H) : Prop :=
  ∃ a b, IsContinuousFrameWithBounds 𝕜 μ τ a b

variable (𝕜) in
/-- Definitional equation for `IsContinuousFrame`. -/
theorem isContinuousFrame_def (μ : Measure Ω) (τ : Ω → H) :
    IsContinuousFrame 𝕜 μ τ = ∃ a b, IsContinuousFrameWithBounds 𝕜 μ τ a b := rfl

/-- Unfolding equivalence for `IsContinuousFrame`. -/
@[simp, grind =] theorem isContinuousFrame_iff {μ : Measure Ω} {τ : Ω → H} :
    IsContinuousFrame 𝕜 μ τ ↔ ∃ a b, IsContinuousFrameWithBounds 𝕜 μ τ a b := Iff.rfl

variable (𝕜) in
/-- `τ : Ω → H` is a continuous `b`-Bessel family over `(Ω, μ)` if `α ↦ ⟪h, τ α⟫_𝕜` is measurable,
`0 < b`, and `∫ α, ‖⟪h, τ α⟫_𝕜‖ ^ 2 ∂μ ≤ b * ‖h‖ ^ 2` for every `h : H`. -/
def IsContinuousBesselWithBound (μ : Measure Ω) (τ : Ω → H) (b : ℝ) : Prop :=
  (∀ h : H, Measurable (fun α ↦ ⟪h, τ α⟫_𝕜)) ∧
    0 < b ∧ ∀ h : H, Integrable (fun α ↦ ‖⟪h, τ α⟫_𝕜‖ ^ 2) μ ∧
      (∫ α, ‖⟪h, τ α⟫_𝕜‖ ^ 2 ∂μ) ≤ b * ‖h‖ ^ 2

variable (𝕜) in
/-- Definitional equation for `IsContinuousBesselWithBound`. -/
theorem isContinuousBesselWithBound_def (μ : Measure Ω) (τ : Ω → H) (b : ℝ) :
    IsContinuousBesselWithBound 𝕜 μ τ b =
      ((∀ h : H, Measurable (fun α ↦ ⟪h, τ α⟫_𝕜)) ∧ 0 < b ∧
        ∀ h : H, Integrable (fun α ↦ ‖⟪h, τ α⟫_𝕜‖ ^ 2) μ ∧
          (∫ α, ‖⟪h, τ α⟫_𝕜‖ ^ 2 ∂μ) ≤ b * ‖h‖ ^ 2) := rfl

/-- Unfolding equivalence for `IsContinuousBesselWithBound`. -/
@[simp, grind =] theorem isContinuousBesselWithBound_iff {μ : Measure Ω} {τ : Ω → H} {b : ℝ} :
    IsContinuousBesselWithBound 𝕜 μ τ b ↔
      (∀ h : H, Measurable (fun α ↦ ⟪h, τ α⟫_𝕜)) ∧ 0 < b ∧
        ∀ h : H, Integrable (fun α ↦ ‖⟪h, τ α⟫_𝕜‖ ^ 2) μ ∧
          (∫ α, ‖⟪h, τ α⟫_𝕜‖ ^ 2 ∂μ) ≤ b * ‖h‖ ^ 2 := Iff.rfl

variable (𝕜) in
/-- `τ : Ω → H` is a continuous Bessel family over `(Ω, μ)` if it admits some bound `b > 0`. -/
def IsContinuousBessel (μ : Measure Ω) (τ : Ω → H) : Prop :=
  ∃ b, IsContinuousBesselWithBound 𝕜 μ τ b

variable (𝕜) in
/-- Definitional equation for `IsContinuousBessel`. -/
theorem isContinuousBessel_def (μ : Measure Ω) (τ : Ω → H) :
    IsContinuousBessel 𝕜 μ τ = ∃ b, IsContinuousBesselWithBound 𝕜 μ τ b := rfl

/-- Unfolding equivalence for `IsContinuousBessel`. -/
@[simp, grind =] theorem isContinuousBessel_iff {μ : Measure Ω} {τ : Ω → H} :
    IsContinuousBessel 𝕜 μ τ ↔ ∃ b, IsContinuousBesselWithBound 𝕜 μ τ b := Iff.rfl

variable (𝕜) in
/-- `τ : Ω → H` is a normalized continuous Bessel family if it is continuous Bessel and
unit-norm. -/
def IsNormalizedContinuousBessel (μ : Measure Ω) (τ : Ω → H) : Prop :=
  IsContinuousBessel 𝕜 μ τ ∧ ∀ α : Ω, ‖τ α‖ = 1

variable (𝕜) in
/-- Definitional equation for `IsNormalizedContinuousBessel`. -/
theorem isNormalizedContinuousBessel_def (μ : Measure Ω) (τ : Ω → H) :
    IsNormalizedContinuousBessel 𝕜 μ τ = (IsContinuousBessel 𝕜 μ τ ∧ ∀ α : Ω, ‖τ α‖ = 1) := rfl

/-- Unfolding equivalence for `IsNormalizedContinuousBessel`. -/
@[simp, grind =] theorem isNormalizedContinuousBessel_iff {μ : Measure Ω} {τ : Ω → H} :
    IsNormalizedContinuousBessel 𝕜 μ τ ↔ IsContinuousBessel 𝕜 μ τ ∧ ∀ α : Ω, ‖τ α‖ = 1 := Iff.rfl

/-- Every continuous `(a, b)`-frame is a continuous `b`-Bessel family. -/
theorem IsContinuousFrameWithBounds.isContinuousBesselWithBound {μ : Measure Ω} {τ : Ω → H}
    {a b : ℝ} (hτ : IsContinuousFrameWithBounds 𝕜 μ τ a b) : IsContinuousBesselWithBound 𝕜 μ τ b :=
  ⟨hτ.1, hτ.2.1.trans_le hτ.2.2.1, fun h ↦ ⟨(hτ.2.2.2 h).1, (hτ.2.2.2 h).2.2⟩⟩

/-- Every continuous `(a, b)`-frame is a continuous frame. -/
theorem IsContinuousFrameWithBounds.isContinuousFrame {μ : Measure Ω} {τ : Ω → H} {a b : ℝ}
    (hτ : IsContinuousFrameWithBounds 𝕜 μ τ a b) : IsContinuousFrame 𝕜 μ τ := ⟨a, b, hτ⟩

/-- Every continuous frame is a continuous Bessel family. -/
theorem IsContinuousFrame.isContinuousBessel {μ : Measure Ω} {τ : Ω → H}
    (hτ : IsContinuousFrame 𝕜 μ τ) : IsContinuousBessel 𝕜 μ τ :=
  let ⟨_, b, hab⟩ := hτ; ⟨b, hab.isContinuousBesselWithBound⟩

/-- Every continuous `b`-Bessel family is a continuous Bessel family. -/
theorem IsContinuousBesselWithBound.isContinuousBessel {μ : Measure Ω} {τ : Ω → H} {b : ℝ}
    (hτ : IsContinuousBesselWithBound 𝕜 μ τ b) : IsContinuousBessel 𝕜 μ τ := ⟨b, hτ⟩

/-- Scalar measurability of `α ↦ ⟪h, τ α⟫_𝕜` for a continuous Bessel family. -/
theorem IsContinuousBessel.measurable_inner {μ : Measure Ω} {τ : Ω → H}
    (hτ : IsContinuousBessel 𝕜 μ τ) (h : H) : Measurable (fun α ↦ ⟪h, τ α⟫_𝕜) :=
  let ⟨_, hb⟩ := hτ; hb.1 h

/-- Scalar measurability of `α ↦ ⟪τ α, h⟫_𝕜` for a continuous Bessel family. -/
theorem IsContinuousBessel.measurable_inner_left {μ : Measure Ω} {τ : Ω → H}
    (hτ : IsContinuousBessel 𝕜 μ τ) (h : H) : Measurable (fun α ↦ ⟪τ α, h⟫_𝕜) := by
  have hfun : (fun α ↦ ⟪τ α, h⟫_𝕜) = fun α ↦ conj ⟪h, τ α⟫_𝕜 :=
    funext fun α ↦ (inner_conj_symm (τ α) h).symm
  exact hfun ▸ (RCLike.conjCLE (K := 𝕜)).continuous.measurable.comp (hτ.measurable_inner h)

/-- Integrability of `α ↦ ‖⟪h, τ α⟫_𝕜‖ ^ 2` for a continuous Bessel family. -/
theorem IsContinuousBessel.integrable_sq {μ : Measure Ω} {τ : Ω → H}
    (hτ : IsContinuousBessel 𝕜 μ τ) (h : H) : Integrable (fun α ↦ ‖⟪h, τ α⟫_𝕜‖ ^ 2) μ :=
  let ⟨_, hb⟩ := hτ; (hb.2.2 h).1

/-- Membership of `α ↦ ⟪τ α, h⟫_𝕜` in `MemLp · 2 μ` for a continuous Bessel family. -/
theorem IsContinuousBessel.memLp_inner_left {μ : Measure Ω} {τ : Ω → H}
    (hτ : IsContinuousBessel 𝕜 μ τ) (h : H) : MemLp (fun α ↦ ⟪τ α, h⟫_𝕜) 2 μ := by
  rw [memLp_two_iff_integrable_sq_norm (hτ.measurable_inner_left h).aestronglyMeasurable]
  simpa only [norm_inner_symm] using hτ.integrable_sq h

/-- Membership of `α ↦ ⟪h, τ α⟫_𝕜` in `MemLp · 2 μ` for a continuous Bessel family. -/
theorem IsContinuousBessel.memLp_inner_right {μ : Measure Ω} {τ : Ω → H}
    (hτ : IsContinuousBessel 𝕜 μ τ) (h : H) : MemLp (fun α ↦ ⟪h, τ α⟫_𝕜) 2 μ :=
  (memLp_two_iff_integrable_sq_norm (hτ.measurable_inner h).aestronglyMeasurable).mpr
    (hτ.integrable_sq h)

/-- Underlying continuous Bessel family of a normalized continuous Bessel family. -/
theorem IsNormalizedContinuousBessel.isContinuousBessel {μ : Measure Ω} {τ : Ω → H}
    (hτ : IsNormalizedContinuousBessel 𝕜 μ τ) : IsContinuousBessel 𝕜 μ τ := hτ.1

/-- Unit-norm property `‖τ α‖ = 1` for a normalized continuous Bessel family. -/
theorem IsNormalizedContinuousBessel.norm_eq_one {μ : Measure Ω} {τ : Ω → H}
    (hτ : IsNormalizedContinuousBessel 𝕜 μ τ) (α : Ω) : ‖τ α‖ = 1 := hτ.2 α

/-- Pointwise self-inner-product `⟪τ α, τ α⟫_ℝ = 1` for a real normalized continuous Bessel
family. -/
theorem IsNormalizedContinuousBessel.inner_self_eq_one {H' : Type*} [NormedAddCommGroup H']
    [InnerProductSpace ℝ H'] {μ : Measure Ω} {τ : Ω → H'}
    (hτ : IsNormalizedContinuousBessel ℝ μ τ) (α : Ω) : ⟪τ α, τ α⟫_ℝ = 1 := by
  rw [real_inner_self_eq_norm_sq, hτ.norm_eq_one α, one_pow]

/-- Exact bridge between `IsContinuousFrameWithBounds` and
`InnerProductSpace.IsContinuousFrameWithBounds`. -/
theorem isContinuousFrameWithBounds_iff_innerProductSpace {μ : Measure Ω} {τ : Ω → H} {a b : ℝ} :
    IsContinuousFrameWithBounds 𝕜 μ τ a b ↔
      (∀ h : H, Measurable (fun α ↦ ⟪h, τ α⟫_𝕜)) ∧
        InnerProductSpace.IsContinuousFrameWithBounds 𝕜 μ τ a b := by
  simp only [isContinuousFrameWithBounds_iff, InnerProductSpace.isContinuousFrameWithBounds_iff,
    norm_inner_symm (x := _)]

/-- Under strong measurability of `τ : Ω → H`, `IsContinuousFrameWithBounds` coincides with
`InnerProductSpace.IsContinuousFrameWithBounds`. -/
theorem isContinuousFrameWithBounds_iff_of_stronglyMeasurable {μ : Measure Ω} {τ : Ω → H}
    (hτ : StronglyMeasurable τ) {a b : ℝ} :
    IsContinuousFrameWithBounds 𝕜 μ τ a b ↔
      InnerProductSpace.IsContinuousFrameWithBounds 𝕜 μ τ a b := by
  rw [isContinuousFrameWithBounds_iff_innerProductSpace, and_iff_right_iff_imp]
  exact fun _ h ↦ (stronglyMeasurable_const.inner hτ).measurable

/-- Exact bridge between `IsContinuousFrame` and `InnerProductSpace.IsContinuousFrame`. -/
theorem isContinuousFrame_iff_innerProductSpace {μ : Measure Ω} {τ : Ω → H} :
    IsContinuousFrame 𝕜 μ τ ↔
      (∀ h : H, Measurable (fun α ↦ ⟪h, τ α⟫_𝕜)) ∧ InnerProductSpace.IsContinuousFrame 𝕜 μ τ := by
  simp only [isContinuousFrame_iff, InnerProductSpace.isContinuousFrame_iff,
    isContinuousFrameWithBounds_iff_innerProductSpace]
  exact ⟨fun ⟨a, b, hm, hab⟩ ↦ ⟨hm, a, b, hab⟩, fun ⟨hm, a, b, hab⟩ ↦ ⟨a, b, hm, hab⟩⟩

/-- Exact bridge between `IsContinuousBessel` and `InnerProductSpace.IsContinuousBessel`. -/
theorem isContinuousBessel_iff_innerProductSpace {μ : Measure Ω} {τ : Ω → H} :
    IsContinuousBessel 𝕜 μ τ ↔
      (∀ h : H, Measurable (fun α ↦ ⟪h, τ α⟫_𝕜)) ∧ InnerProductSpace.IsContinuousBessel 𝕜 μ τ := by
  constructor
  · rintro ⟨b, hm, hb_pos, hb⟩
    exact ⟨hm, b, hb_pos.le, fun h ↦ by simpa only [norm_inner_symm (τ _) h] using hb h⟩
  · rintro ⟨hm, B, _, hB⟩
    refine ⟨max B 1, hm, lt_of_lt_of_le zero_lt_one (le_max_right B 1), fun h ↦ ?_⟩
    have hh := hB h; simp only [norm_inner_symm (τ _) h] at hh
    exact ⟨hh.1, hh.2.trans (mul_le_mul_of_nonneg_right (le_max_left B 1) (sq_nonneg ‖h‖))⟩

end ContinuousBesselDefs

/-! ### Analysis, synthesis, and frame operators and Pettis integral representation -/

section ContinuousBesselOperators

private lemma norm_toLp_sq_eq_integral {𝕜 Ω : Type*} [RCLike 𝕜] [MeasurableSpace Ω]
    {μ : Measure Ω} {g : Ω → 𝕜} (hg : MemLp g 2 μ) : ‖hg.toLp g‖ ^ 2 = ∫ α, ‖g α‖ ^ 2 ∂μ := by
  rw [norm_sq_eq_re_inner (𝕜 := 𝕜), L2.inner_def]
  have hre := (RCLike.reCLM (K := 𝕜)).integral_comp_comm
    (L2.integrable_inner (hg.toLp g) (hg.toLp g))
  change ∫ α, RCLike.re ⟪hg.toLp g α, hg.toLp g α⟫_𝕜 ∂μ =
    RCLike.re (∫ α, ⟪hg.toLp g α, hg.toLp g α⟫_𝕜 ∂μ) at hre
  rw [← hre]; refine integral_congr_ae ?_
  filter_upwards [hg.coeFn_toLp] with α hα; rw [hα, inner_self_eq_norm_sq]

section RCLikeOperators

variable {𝕜 Ω H : Type*} [RCLike 𝕜] [MeasurableSpace Ω] [NormedAddCommGroup H]
  [InnerProductSpace 𝕜 H]

variable (𝕜) in
/-- Bounded continuous analysis operator $\theta_\tau : \mathcal{H} \to L^2(\Omega, \mu;
\mathbb{K})$ sending `h` to the $L^2(\mu)$ class of `α ↦ ⟪τ α, h⟫_𝕜` (equal to `α ↦ ⟪h, τ α⟫_ℝ`
over `ℝ`) when `IsContinuousBessel 𝕜 μ τ`, and `0` otherwise. -/
noncomputable def hilbertAnalysisCLM (μ : Measure Ω) (τ : Ω → H) : H →L[𝕜] Lp 𝕜 2 μ := by
  classical
  exact if hτ : IsContinuousBessel 𝕜 μ τ then
    LinearMap.mkContinuous
      { toFun := fun h ↦ (hτ.memLp_inner_left h).toLp (fun α ↦ ⟪τ α, h⟫_𝕜)
        map_add' := fun x y ↦ by
          rw [← MemLp.toLp_add]
          exact MemLp.toLp_congr _ _ (.of_forall fun α ↦ inner_add_right (τ α) x y)
        map_smul' := fun c x ↦ by
          rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
          exact MemLp.toLp_congr _ _ (.of_forall fun α ↦ inner_smul_right (τ α) x c) }
      (Real.sqrt hτ.choose) fun h ↦ by
        change ‖(hτ.memLp_inner_left h).toLp (fun α ↦ ⟪τ α, h⟫_𝕜)‖ ≤ Real.sqrt hτ.choose * ‖h‖
        rw [← Real.sqrt_sq (norm_nonneg _),
          ← Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg h))]
        refine Real.sqrt_le_sqrt ?_
        rw [norm_toLp_sq_eq_integral, mul_pow, Real.sq_sqrt hτ.choose_spec.2.1.le]
        simpa only [norm_inner_symm (τ _) h] using (hτ.choose_spec.2.2 h).2
  else 0

/-- When `τ` is not a continuous Bessel family, `hilbertAnalysisCLM 𝕜 μ τ` defaults to `0`. -/
theorem hilbertAnalysisCLM_of_not_isContinuousBessel {μ : Measure Ω} {τ : Ω → H}
    (hτ : ¬ IsContinuousBessel 𝕜 μ τ) : hilbertAnalysisCLM 𝕜 μ τ = 0 := by
  classical simp only [hilbertAnalysisCLM, hτ, ↓reduceDIte]

/-- Almost-everywhere evaluation `(hilbertAnalysisCLM 𝕜 μ τ h) =ᵐ[μ] fun α ↦ ⟪τ α, h⟫_𝕜`. -/
theorem coeFn_hilbertAnalysisCLM_rclike {μ : Measure Ω} {τ : Ω → H}
    (hτ : IsContinuousBessel 𝕜 μ τ) (h : H) :
    (hilbertAnalysisCLM 𝕜 μ τ h : Ω → 𝕜) =ᵐ[μ] fun α ↦ ⟪τ α, h⟫_𝕜 := by
  classical
  simp only [hilbertAnalysisCLM, hτ, ↓reduceDIte, LinearMap.mkContinuous_apply,
    LinearMap.coe_mk, AddHom.coe_mk]
  exact (hτ.memLp_inner_left h).coeFn_toLp

/-- Squared $L^2$-norm identity `‖hilbertAnalysisCLM 𝕜 μ τ h‖ ^ 2 = ∫ α, ‖⟪h, τ α⟫_𝕜‖ ^ 2 ∂μ`. -/
theorem norm_hilbertAnalysisCLM_apply_sq {μ : Measure Ω} {τ : Ω → H}
    (hτ : IsContinuousBessel 𝕜 μ τ) (h : H) :
    ‖hilbertAnalysisCLM 𝕜 μ τ h‖ ^ 2 = ∫ α, ‖⟪h, τ α⟫_𝕜‖ ^ 2 ∂μ := by
  classical
  simp only [hilbertAnalysisCLM, hτ, ↓reduceDIte, LinearMap.mkContinuous_apply,
    LinearMap.coe_mk, AddHom.coe_mk]
  rw [norm_toLp_sq_eq_integral]; simp_rw [norm_inner_symm (τ _) h]

/-- Operator norm bound `‖hilbertAnalysisCLM 𝕜 μ τ‖ ≤ √b` for a continuous `b`-Bessel family. -/
theorem opNorm_hilbertAnalysisCLM_le {μ : Measure Ω} {τ : Ω → H} {b : ℝ}
    (hτ : IsContinuousBesselWithBound 𝕜 μ τ b) : ‖hilbertAnalysisCLM 𝕜 μ τ‖ ≤ Real.sqrt b := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg b) fun h ↦ ?_
  rw [← Real.sqrt_sq (norm_nonneg _),
    ← Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg b) (norm_nonneg h))]
  refine Real.sqrt_le_sqrt ?_
  rw [norm_hilbertAnalysisCLM_apply_sq hτ.isContinuousBessel h, mul_pow, Real.sq_sqrt hτ.2.1.le]
  exact (hτ.2.2 h).2

section CompleteExplicitField

variable (𝕜) [CompleteSpace H]

/-- Bounded continuous synthesis operator $\theta_\tau^* : L^2(\Omega, \mu; \mathbb{K}) \to
\mathcal{H}$, defined as `(hilbertAnalysisCLM 𝕜 μ τ).adjoint`. -/
noncomputable def hilbertSynthesisCLM (μ : Measure Ω) (τ : Ω → H) : Lp 𝕜 2 μ →L[𝕜] H :=
  (hilbertAnalysisCLM 𝕜 μ τ).adjoint

/-- Definitional equation for `hilbertSynthesisCLM`. -/
theorem hilbertSynthesisCLM_def (μ : Measure Ω) (τ : Ω → H) :
    hilbertSynthesisCLM 𝕜 μ τ = (hilbertAnalysisCLM 𝕜 μ τ).adjoint := rfl

/-- The Hilbert adjoint of `hilbertSynthesisCLM` recovers `hilbertAnalysisCLM`. -/
@[simp] theorem adjoint_hilbertSynthesisCLM (μ : Measure Ω) (τ : Ω → H) :
    (hilbertSynthesisCLM 𝕜 μ τ).adjoint = hilbertAnalysisCLM 𝕜 μ τ :=
  ContinuousLinearMap.adjoint_adjoint _

/-- Continuous frame operator $S_\tau := \theta_\tau^* \theta_\tau$ on `H`. -/
noncomputable def hilbertFrameCLM (μ : Measure Ω) (τ : Ω → H) : H →L[𝕜] H :=
  (hilbertSynthesisCLM 𝕜 μ τ).comp (hilbertAnalysisCLM 𝕜 μ τ)

/-- Definitional equation for `hilbertFrameCLM`. -/
theorem hilbertFrameCLM_def (μ : Measure Ω) (τ : Ω → H) :
    hilbertFrameCLM 𝕜 μ τ = (hilbertSynthesisCLM 𝕜 μ τ).comp (hilbertAnalysisCLM 𝕜 μ τ) := rfl

/-- Pointwise evaluation `hilbertFrameCLM 𝕜 μ τ h = hilbertSynthesisCLM (hilbertAnalysisCLM h)`. -/
theorem hilbertFrameCLM_apply (μ : Measure Ω) (τ : Ω → H) (h : H) :
    hilbertFrameCLM 𝕜 μ τ h = hilbertSynthesisCLM 𝕜 μ τ (hilbertAnalysisCLM 𝕜 μ τ h) := rfl

/-- Sesquilinear form of `hilbertFrameCLM`. -/
theorem inner_hilbertFrameCLM_left (μ : Measure Ω) (τ : Ω → H) (g h : H) :
    ⟪hilbertFrameCLM 𝕜 μ τ g, h⟫_𝕜 =
      ⟪hilbertAnalysisCLM 𝕜 μ τ g, hilbertAnalysisCLM 𝕜 μ τ h⟫_𝕜 := by
  rw [hilbertFrameCLM_apply, hilbertSynthesisCLM_def, ContinuousLinearMap.adjoint_inner_left]

/-- `hilbertFrameCLM 𝕜 μ τ` is self-adjoint. -/
theorem isSelfAdjoint_hilbertFrameCLM (μ : Measure Ω) (τ : Ω → H) :
    IsSelfAdjoint (hilbertFrameCLM 𝕜 μ τ) :=
  (ContinuousLinearMap.isPositive_adjoint_comp_self (hilbertAnalysisCLM 𝕜 μ τ)).isSelfAdjoint

/-- `hilbertFrameCLM 𝕜 μ τ` is positive in the Loewner order. -/
theorem isPositive_hilbertFrameCLM (μ : Measure Ω) (τ : Ω → H) :
    ContinuousLinearMap.IsPositive (hilbertFrameCLM 𝕜 μ τ) :=
  ContinuousLinearMap.isPositive_adjoint_comp_self (hilbertAnalysisCLM 𝕜 μ τ)

end CompleteExplicitField

variable [CompleteSpace H]

/-- Operator norm bound `‖hilbertSynthesisCLM 𝕜 μ τ‖ ≤ √b` for a continuous `b`-Bessel family. -/
theorem opNorm_hilbertSynthesisCLM_le {μ : Measure Ω} {τ : Ω → H} {b : ℝ}
    (hτ : IsContinuousBesselWithBound 𝕜 μ τ b) : ‖hilbertSynthesisCLM 𝕜 μ τ‖ ≤ Real.sqrt b := by
  rw [hilbertSynthesisCLM_def, LinearIsometryEquiv.norm_map]; exact opNorm_hilbertAnalysisCLM_le hτ

/-- Weak integral formula `⟪h, hilbertSynthesisCLM 𝕜 μ τ f⟫_𝕜 = ∫ α, ⟪h, (f α) • τ α⟫_𝕜 ∂μ`. -/
theorem inner_hilbertSynthesisCLM_right_rclike {μ : Measure Ω} {τ : Ω → H}
    (hτ : IsContinuousBessel 𝕜 μ τ) (h : H) (f : Lp 𝕜 2 μ) :
    ⟪h, hilbertSynthesisCLM 𝕜 μ τ f⟫_𝕜 = ∫ α, ⟪h, (f α) • τ α⟫_𝕜 ∂μ := by
  rw [hilbertSynthesisCLM_def, ContinuousLinearMap.adjoint_inner_right, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_hilbertAnalysisCLM_rclike hτ h] with α hα
  rw [hα, RCLike.inner_apply, inner_conj_symm, inner_smul_right, mul_comm]

/-- Quadratic form `RCLike.re ⟪hilbertFrameCLM 𝕜 μ τ h, h⟫_𝕜 = ∫ α, ‖⟪h, τ α⟫_𝕜‖ ^ 2 ∂μ`. -/
theorem re_inner_hilbertFrameCLM_self {μ : Measure Ω} {τ : Ω → H}
    (hτ : IsContinuousBessel 𝕜 μ τ) (h : H) :
    RCLike.re ⟪hilbertFrameCLM 𝕜 μ τ h, h⟫_𝕜 = ∫ α, ‖⟪h, τ α⟫_𝕜‖ ^ 2 ∂μ := by
  rw [inner_hilbertFrameCLM_left, inner_self_eq_norm_sq, norm_hilbertAnalysisCLM_apply_sq hτ h]

/-- Operator norm bound `‖hilbertFrameCLM 𝕜 μ τ‖ ≤ b` for a continuous `b`-Bessel family. -/
theorem opNorm_hilbertFrameCLM_le {μ : Measure Ω} {τ : Ω → H} {b : ℝ}
    (hτ : IsContinuousBesselWithBound 𝕜 μ τ b) : ‖hilbertFrameCLM 𝕜 μ τ‖ ≤ b := by
  rw [hilbertFrameCLM_def, hilbertSynthesisCLM_def, ContinuousLinearMap.norm_adjoint_comp_self]
  exact (mul_le_mul (opNorm_hilbertAnalysisCLM_le hτ) (opNorm_hilbertAnalysisCLM_le hτ)
    (norm_nonneg _) (Real.sqrt_nonneg b)).trans_eq (Real.mul_self_sqrt hτ.2.1.le)

end RCLikeOperators

/-- Almost-everywhere evaluation `(hilbertAnalysisCLM ℝ μ τ h) =ᵐ[μ] fun α ↦ ⟪h, τ α⟫_ℝ`. -/
theorem coeFn_hilbertAnalysisCLM {Ω H : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {μ : Measure Ω} {τ : Ω → H} (hτ : IsContinuousBessel ℝ μ τ) (h : H) :
    (hilbertAnalysisCLM ℝ μ τ h : Ω → ℝ) =ᵐ[μ] fun α ↦ ⟪h, τ α⟫_ℝ := by
  filter_upwards [coeFn_hilbertAnalysisCLM_rclike hτ h] with α hα; rw [hα, real_inner_comm]

private lemma toDual_symm_inner {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (xStar : StrongDual ℝ H) (w : H) :
    xStar w = ⟪(InnerProductSpace.toDual ℝ H).symm xStar, w⟫_ℝ := by
  simp only [InnerProductSpace.toDual_symm_apply]

section RealPettisOperators

variable {Ω H : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H] {μ : Measure Ω} {τ : Ω → H}

/-- Weak integral formula `⟪h, hilbertSynthesisCLM ℝ μ τ f⟫_ℝ = ∫ α, f α * ⟪h, τ α⟫_ℝ ∂μ`. -/
theorem inner_hilbertSynthesisCLM_right (hτ : IsContinuousBessel ℝ μ τ) (h : H) (f : Lp ℝ 2 μ) :
    ⟪h, hilbertSynthesisCLM ℝ μ τ f⟫_ℝ = ∫ α, f α * ⟪h, τ α⟫_ℝ ∂μ := by
  simpa only [inner_smul_right] using inner_hilbertSynthesisCLM_right_rclike hτ h f

/-- Real quadratic form `⟪hilbertFrameCLM ℝ μ τ h, h⟫_ℝ = ∫ α, ‖⟪h, τ α⟫_ℝ‖ ^ 2 ∂μ`. -/
theorem inner_hilbertFrameCLM_self (hτ : IsContinuousBessel ℝ μ τ) (h : H) :
    ⟪hilbertFrameCLM ℝ μ τ h, h⟫_ℝ = ∫ α, ‖⟪h, τ α⟫_ℝ‖ ^ 2 ∂μ :=
  re_inner_hilbertFrameCLM_self hτ h

/-- `α ↦ (f α) • τ α` is Dunford integrable with respect to `μ`. -/
theorem isDunfordIntegrable_smul_of_mem_Lp (hτ : IsContinuousBessel ℝ μ τ) (f : Lp ℝ 2 μ) :
    MeasureTheory.IsDunfordIntegrable (fun α ↦ (f α) • τ α) μ := fun xStar ↦ by
  let v : H := (InnerProductSpace.toDual ℝ H).symm xStar
  refine (integrable_congr ?_).mp (L2.integrable_inner (hilbertAnalysisCLM ℝ μ τ v) f)
  filter_upwards [coeFn_hilbertAnalysisCLM hτ v] with α hα
  rw [toDual_symm_inner xStar ((f α) • τ α), inner_smul_right, hα, RCLike.inner_apply,
    RCLike.conj_to_real]

private lemma apply_hilbertSynthesisCLM_eq_integral (hτ : IsContinuousBessel ℝ μ τ) (f : Lp ℝ 2 μ)
    (xStar : StrongDual ℝ H) :
    xStar (hilbertSynthesisCLM ℝ μ τ f) = ∫ α, xStar ((f α) • τ α) ∂μ := by
  rw [toDual_symm_inner xStar, inner_hilbertSynthesisCLM_right_rclike hτ _ f]
  exact integral_congr_ae (.of_forall fun α ↦ (toDual_symm_inner xStar ((f α) • τ α)).symm)

/-- `α ↦ (f α) • τ α` admits a Pettis expectation with respect to `μ`. -/
theorem hasPettisExpectation_smul_of_mem_Lp (hτ : IsContinuousBessel ℝ μ τ) (f : Lp ℝ 2 μ) :
    MeasureTheory.HasPettisExpectation (fun α ↦ (f α) • τ α) μ :=
  ⟨isDunfordIntegrable_smul_of_mem_Lp hτ f, hilbertSynthesisCLM ℝ μ τ f,
    apply_hilbertSynthesisCLM_eq_integral hτ f⟩

/-- Pettis integral representation of `hilbertSynthesisCLM`. -/
theorem hilbertSynthesisCLM_eq_pettisExpectation (hτ : IsContinuousBessel ℝ μ τ) (f : Lp ℝ 2 μ) :
    hilbertSynthesisCLM ℝ μ τ f = MeasureTheory.pettisExpectation (fun α ↦ (f α) • τ α) μ :=
  MeasureTheory.eq_pettisExpectation_of_forall_apply_eq (isDunfordIntegrable_smul_of_mem_Lp hτ f)
    (apply_hilbertSynthesisCLM_eq_integral hτ f)

/-- `α ↦ (f α) • τ α` is Pettis integrable over every measurable subset of `Ω`. -/
theorem isPettisIntegrable_smul_of_mem_Lp (hτ : IsContinuousBessel ℝ μ τ) (f : Lp ℝ 2 μ) :
    MeasureTheory.IsPettisIntegrable (fun α ↦ (f α) • τ α) μ := fun E hE ↦ by
  let hmem : MemLp (E.indicator f) 2 μ := MemLp.indicator hE.nullMeasurableSet (Lp.memLp f)
  let fE : Lp ℝ 2 μ := hmem.toLp (E.indicator f)
  have hpet := hasPettisExpectation_smul_of_mem_Lp hτ fE
  have hae : (fE : Ω → ℝ) =ᵐ[μ] E.indicator f := hmem.coeFn_toLp
  refine ⟨fun xStar ↦ (integrable_congr ?_).mp (hpet.isDunfordIntegrable xStar),
    hilbertSynthesisCLM ℝ μ τ fE, fun xStar ↦ ?_⟩
  · filter_upwards [hae] with α hα; rw [hα]; by_cases hαE : α ∈ E <;> simp [hαE]
  · rw [hilbertSynthesisCLM_eq_pettisExpectation hτ fE,
      MeasureTheory.apply_pettisExpectation hpet xStar]
    refine integral_congr_ae ?_
    filter_upwards [hae] with α hα; rw [hα]; by_cases hαE : α ∈ E <;> simp [hαE]

private lemma apply_hilbertFrameCLM_eq_integral (hτ : IsContinuousBessel ℝ μ τ) (h : H)
    (xStar : StrongDual ℝ H) :
    xStar (hilbertFrameCLM ℝ μ τ h) = ∫ α, xStar (⟪h, τ α⟫_ℝ • τ α) ∂μ := by
  let f : Lp ℝ 2 μ := hilbertAnalysisCLM ℝ μ τ h
  change xStar (hilbertSynthesisCLM ℝ μ τ f) = _
  rw [hilbertSynthesisCLM_eq_pettisExpectation hτ f,
    MeasureTheory.apply_pettisExpectation (hasPettisExpectation_smul_of_mem_Lp hτ f) xStar]
  refine integral_congr_ae ?_; filter_upwards [coeFn_hilbertAnalysisCLM hτ h] with α hα; rw [hα]

/-- Frame integrand `α ↦ ⟪h, τ α⟫_ℝ • τ α` admits a Pettis expectation with respect to `μ`. -/
theorem hasPettisExpectation_frame_integrand (hτ : IsContinuousBessel ℝ μ τ) (h : H) :
    MeasureTheory.HasPettisExpectation (fun α ↦ ⟪h, τ α⟫_ℝ • τ α) μ := by
  refine ⟨fun xStar ↦ (integrable_congr ?_).mp
    ((hasPettisExpectation_smul_of_mem_Lp hτ (hilbertAnalysisCLM ℝ μ τ h)).isDunfordIntegrable
      xStar), hilbertFrameCLM ℝ μ τ h, apply_hilbertFrameCLM_eq_integral hτ h⟩
  filter_upwards [coeFn_hilbertAnalysisCLM hτ h] with α hα; rw [hα]

/-- Pettis integral representation of `hilbertFrameCLM`. -/
theorem hilbertFrameCLM_eq_pettisExpectation (hτ : IsContinuousBessel ℝ μ τ) (h : H) :
    hilbertFrameCLM ℝ μ τ h = MeasureTheory.pettisExpectation (fun α ↦ ⟪h, τ α⟫_ℝ • τ α) μ :=
  MeasureTheory.eq_pettisExpectation_of_forall_apply_eq
    (hasPettisExpectation_frame_integrand hτ h).isDunfordIntegrable
    (apply_hilbertFrameCLM_eq_integral hτ h)

end RealPettisOperators

end ContinuousBesselOperators

/-! ### Finite-dimensional measure finiteness and infinite-dimensional / atomic counterexamples -/

section MeasureFinitenessAndCounterexamples

section FiniteDimensionalMeasure

variable (𝕜 : Type*) [RCLike 𝕜] {Ω H : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H]
  [InnerProductSpace 𝕜 H] [FiniteDimensional 𝕜 H] {μ : Measure Ω} {τ : Ω → H}

/-- On a finite-dimensional inner product space `H` over `𝕜`, any subset `E : Set Ω` under a
normalized continuous `b`-Bessel family satisfies `μ.real E ≤ (Module.finrank 𝕜 H : ℝ) * b`. -/
theorem measureReal_le_finrank_mul_bound_of_finiteDimensional {b : ℝ}
    (hb : IsContinuousBesselWithBound 𝕜 μ τ b) (h_unit : ∀ α, ‖τ α‖ = 1) (E : Set Ω) :
    μ.real E ≤ (Module.finrank 𝕜 H : ℝ) * b := by
  let e := stdOrthonormalBasis 𝕜 H
  have hparseval : ∀ α : Ω, ∑ i : Fin (Module.finrank 𝕜 H), ‖⟪e i, τ α⟫_𝕜‖ ^ 2 = 1 := fun α ↦ by
    rw [e.sum_sq_norm_inner_right (τ α), h_unit α, one_pow]
  have heq : μ.real E = ∫ α in E, (∑ i : Fin (Module.finrank 𝕜 H), ‖⟪e i, τ α⟫_𝕜‖ ^ 2) ∂μ := by
    simp_rw [hparseval]; rw [setIntegral_const, smul_eq_mul, mul_one]
  rw [heq, integral_finsetSum Finset.univ fun i _ ↦ ((hb.2.2 (e i)).1).integrableOn]
  refine (Finset.sum_le_sum fun i _ ↦ ?_).trans_eq
    (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
  exact (setIntegral_le_integral (hb.2.2 (e i)).1 (.of_forall fun _ ↦ sq_nonneg _)).trans
    ((hb.2.2 (e i)).2.trans_eq (by rw [e.orthonormal.1 i, one_pow, mul_one]))

/-- On a finite-dimensional inner product space `H` over `𝕜` and any measure space `(Ω, μ)`, the
existence of a normalized continuous Bessel family forces `μ Set.univ < ∞`. -/
theorem measure_univ_lt_top_of_finiteDimensional
    (hτ : IsNormalizedContinuousBessel 𝕜 μ τ) : μ Set.univ < ∞ := by
  rcases hτ with ⟨⟨b, hb⟩, h_unit⟩; let e := stdOrthonormalBasis 𝕜 H
  have hsum : Integrable (fun α ↦ ∑ i : Fin (Module.finrank 𝕜 H), ‖⟪e i, τ α⟫_𝕜‖ ^ 2) μ :=
    integrable_finsetSum Finset.univ fun i _ ↦ (hb.2.2 (e i)).1
  have h1 : (fun α ↦ ∑ i : Fin (Module.finrank 𝕜 H), ‖⟪e i, τ α⟫_𝕜‖ ^ 2) = fun _ : Ω ↦ (1 : ℝ) :=
    funext fun α ↦ by rw [e.sum_sq_norm_inner_right (τ α), h_unit α, one_pow]
  exact ((integrable_const_iff.mp (h1 ▸ hsum)).resolve_left one_ne_zero).measure_univ_lt_top

/-- On a finite-dimensional inner product space `H` over `𝕜`,
`μ.real Set.univ ≤ (Module.finrank 𝕜 H : ℝ) * b`. -/
theorem measureReal_univ_le_finrank_mul_bound {b : ℝ} (hb : IsContinuousBesselWithBound 𝕜 μ τ b)
    (h_unit : ∀ α, ‖τ α‖ = 1) : μ.real Set.univ ≤ (Module.finrank 𝕜 H : ℝ) * b :=
  measureReal_le_finrank_mul_bound_of_finiteDimensional 𝕜 hb h_unit Set.univ

end FiniteDimensionalMeasure

private lemma integral_count_eq_tsum {ι : Type*} [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {g : ι → ℝ} (hint : Integrable g Measure.count) : (∫ i, g i ∂Measure.count) = ∑' i, g i := by
  rw [Measure.count] at hint ⊢; rw [integral_sum_measure hint]; congr 1 with i
  exact integral_dirac g i

private lemma lp2_norm_single_one {ι : Type*} [DecidableEq ι] (i : ι) :
    ‖(lp.single 2 i (1 : ℝ) : lp (fun _ : ι ↦ ℝ) 2)‖ = 1 := by
  rw [lp.norm_single zero_lt_two, norm_one]

/-- Counterexample on `lp (fun _ : ℕ ↦ ℝ) 2` over `(ℕ, Measure.count)`: the standard orthonormal
basis is a normalized Parseval continuous frame with measurable diagonal, yet
`Measure.count Set.univ = ∞`, `χ_ℕ ∉ L²(ℕ, Measure.count)`, and both `(μ × μ)(Δ) = ∞` and
`(μ × μ)((ℕ × ℕ) \ Δ) = ∞`. -/
theorem counterexample_infinite_measure_count_lp2 :
    let H := lp (fun _ : ℕ ↦ ℝ) 2; let μ : Measure ℕ := Measure.count
    let τ : ℕ → H := fun n ↦ lp.single 2 n 1
    SigmaFinite μ ∧ IsContinuousFrameWithBounds ℝ μ τ 1 1 ∧ IsNormalizedContinuousBessel ℝ μ τ ∧
      ¬ FiniteDimensional ℝ H ∧ MeasurableSet (Set.diagonal ℕ) ∧ μ Set.univ = ∞ ∧
      ¬ MemLp (Set.univ.indicator fun _ : ℕ ↦ (1 : ℝ)) 2 μ ∧ (μ.prod μ) (Set.diagonal ℕ) = ∞ ∧
      (μ.prod μ) ((Set.univ ×ˢ Set.univ) \ Set.diagonal ℕ) = ∞ := by
  intro H μ τ
  have hframe : IsContinuousFrameWithBounds ℝ μ τ 1 1 := by
    refine ⟨fun _ ↦ Measurable.of_discrete, zero_lt_one, le_rfl, fun h ↦ ?_⟩
    simp_rw [show ∀ n : ℕ, ‖⟪h, τ n⟫_ℝ‖ ^ 2 = ‖h n‖ ^ 2 from fun n ↦ by
      dsimp only [τ]; rw [lp.inner_single_right]; simp]
    have hsum : HasSum (fun n : ℕ ↦ ‖h n‖ ^ 2) (‖h‖ ^ 2) := by
      simpa only [real_inner_self_eq_norm_sq] using lp.hasSum_inner (𝕜 := ℝ) h h
    have hint : Integrable (fun n : ℕ ↦ ‖h n‖ ^ 2) Measure.count := integrable_count_iff.mpr <|
      (summable_congr fun n ↦ Real.norm_of_nonneg (sq_nonneg _)).mpr hsum.summable
    have heq : (∫ n, ‖h n‖ ^ 2 ∂μ) = ‖h‖ ^ 2 := (integral_count_eq_tsum hint).trans hsum.tsum_eq
    exact ⟨hint, by linarith, by linarith⟩
  have hbessel : IsNormalizedContinuousBessel ℝ μ τ :=
    ⟨hframe.isContinuousFrame.isContinuousBessel, fun n ↦ lp2_norm_single_one n⟩
  have huniv : μ Set.univ = ∞ := Measure.count_apply_infinite Set.infinite_univ
  have hnot_fd : ¬ FiniteDimensional ℝ H := fun _ ↦
    (measure_univ_lt_top_of_finiteDimensional ℝ hbessel).ne huniv
  have hnot_memLp : ¬ MemLp (Set.univ.indicator fun _ : ℕ ↦ (1 : ℝ)) 2 μ := by
    rw [Set.indicator_univ, memLp_two_iff_integrable_sq Measurable.of_discrete.aestronglyMeasurable,
      integrable_count_iff]; intro hs
    have hlim := hs.tendsto_atTop_zero; simp only [one_pow, norm_one] at hlim
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hlim)
  have hdiag_top : (μ.prod μ) (Set.diagonal ℕ) = ∞ := by
    rw [Measure.prod_apply measurableSet_diagonal]
    have hslice : ∀ n : ℕ, μ (Prod.mk n ⁻¹' Set.diagonal ℕ) = 1 := fun n ↦ by
      rw [show Prod.mk n ⁻¹' Set.diagonal ℕ = ({n} : Set ℕ) by ext m; simp [eq_comm]]
      exact Measure.count_singleton n
    simp_rw [hslice, lintegral_const, huniv, one_mul]
  have hoff_top : (μ.prod μ) ((Set.univ ×ˢ Set.univ) \ Set.diagonal ℕ) = ∞ := by
    rw [Measure.prod_apply ((MeasurableSet.univ.prod MeasurableSet.univ).diff
      measurableSet_diagonal)]
    have hslice : ∀ n : ℕ, μ (Prod.mk n ⁻¹' ((Set.univ ×ˢ Set.univ) \ Set.diagonal ℕ)) = ∞ :=
      fun n ↦ by
        rw [show Prod.mk n ⁻¹' ((Set.univ ×ˢ Set.univ) \ Set.diagonal ℕ) = Set.univ \ {n} by
          ext m; simp [eq_comm]]
        exact Measure.count_apply_infinite (Set.infinite_univ.sdiff (Set.finite_singleton n))
    simp_rw [hslice, lintegral_const, huniv, ENNReal.top_mul_top]
  exact ⟨inferInstance, hframe, hbessel, hnot_fd, measurableSet_diagonal, huniv, hnot_memLp,
    hdiag_top, hoff_top⟩

private lemma maxOffDiagInner_bool_antipodal {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {u : H} (hu : ‖u‖ = 1) :
    maxOffDiagInner (fun b : Bool ↦ if b then -u else u) = -1 := by
  let τ : Bool → H := fun b ↦ if b then -u else u
  have hunit : ∀ b : Bool, ‖τ b‖ = 1 := by rintro (_ | _) <;> simp [τ, hu]
  have hft : ⟪τ false, τ true⟫_ℝ = -1 := by dsimp only [τ]; simp [inner_neg_right, hu]
  refine le_antisymm (csSup_le ⟨-1, (false, true), Bool.false_ne_true, hft⟩ ?_)
    (neg_one_le_maxOffDiagInner hunit)
  rintro _ ⟨⟨(_ | _), (_ | _)⟩, hne, rfl⟩
  · exact (hne rfl).elim
  · exact hft.le
  · dsimp only; simp [inner_neg_left, hu]
  · exact (hne rfl).elim

private lemma dirac_false_bool_diag_offDiag :
    let μ : Measure Bool := Measure.dirac false
    (μ.prod μ) (Set.diagonal Bool) = 1 ∧
      (μ.prod μ) ((Set.univ ×ˢ Set.univ) \ Set.diagonal Bool) = 0 := by
  intro μ; have hprod : μ.prod μ = Measure.dirac (false, false) := Measure.dirac_prod_dirac
  refine ⟨by rw [hprod, Measure.dirac_apply' _ measurableSet_diagonal]; simp, ?_⟩
  rw [hprod, Measure.dirac_apply' _
    ((MeasurableSet.univ.prod MeasurableSet.univ).diff measurableSet_diagonal)]; simp

/-- Counterexample on `(Bool, Measure.dirac false)` and `lp (fun _ : ℕ ↦ ℝ) 2`: `τ false = e_0`
and `τ true = -e_0` form a normalized continuous Bessel family with `maxOffDiagInner τ = -1` and
`minOffDiagDistSq τ = 4`, while `(μ.prod μ) ((Set.univ ×ˢ Set.univ) \ Set.diagonal Bool) = 0`. -/
theorem counterexample_zero_offDiag_measure_hilbert :
    let H := lp (fun _ : ℕ ↦ ℝ) 2
    let μ : Measure Bool := Measure.dirac false
    let τ : Bool → H := fun b ↦ if b then -lp.single 2 0 1 else lp.single 2 0 1
    IsProbabilityMeasure μ ∧ ¬ FiniteDimensional ℝ H ∧ Nontrivial Bool ∧
      MeasurableSet (Set.diagonal Bool) ∧ IsNormalizedContinuousBessel ℝ μ τ ∧
      (μ.prod μ) (Set.diagonal Bool) = 1 ∧
      (μ.prod μ) ((Set.univ ×ˢ Set.univ) \ Set.diagonal Bool) = 0 ∧
      maxOffDiagInner τ = -1 ∧ minOffDiagDistSq τ = 4 := by
  intro H μ τ
  have he0 : ‖(lp.single 2 0 1 : H)‖ = 1 := lp2_norm_single_one 0
  have hunit : ∀ b : Bool, ‖τ b‖ = 1 := by rintro (_ | _) <;> simp [τ, he0]
  have hbessel : IsNormalizedContinuousBessel ℝ μ τ := by
    refine ⟨⟨1, fun _ ↦ Measurable.of_discrete, zero_lt_one, fun h ↦
      ⟨Integrable.of_finite, ?_⟩⟩, hunit⟩
    dsimp only [μ]; rw [integral_dirac]; simp only [τ, Bool.false_eq_true, ↓reduceIte, one_mul]
    exact (pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm h _) 2).trans_eq
      (by rw [he0, mul_one])
  have hmax : maxOffDiagInner τ = -1 := maxOffDiagInner_bool_antipodal he0
  exact ⟨inferInstance, counterexample_infinite_measure_count_lp2.2.2.2.1, inferInstance,
    measurableSet_diagonal, hbessel, dirac_false_bool_diag_offDiag.1,
    dirac_false_bool_diag_offDiag.2, hmax,
    by rw [minOffDiagDistSq_eq_two_mul_one_sub_maxOffDiagInner hunit, hmax]; norm_num⟩

/-- Strengthened Parseval continuous frame counterexample on `(Bool, Measure.dirac false)` and
`EuclideanSpace ℝ (Fin 1)`: even for a normalized Parseval continuous frame, the off-diagonal
product measure can vanish while `maxOffDiagInner τ = -1` and `minOffDiagDistSq τ = 4`. -/
theorem counterexample_zero_offDiag_measure_parseval :
    let H := EuclideanSpace ℝ (Fin 1)
    let μ : Measure Bool := Measure.dirac false
    let τ : Bool → H := fun b ↦
      if b then -EuclideanSpace.single 0 (1 : ℝ) else EuclideanSpace.single 0 (1 : ℝ)
    IsProbabilityMeasure μ ∧ IsContinuousFrameWithBounds ℝ μ τ 1 1 ∧
      IsNormalizedContinuousBessel ℝ μ τ ∧
      (μ.prod μ) ((Set.univ ×ˢ Set.univ) \ Set.diagonal Bool) = 0 ∧
      maxOffDiagInner τ = -1 ∧ minOffDiagDistSq τ = 4 := by
  intro H μ τ
  have he0 : ‖(EuclideanSpace.single 0 (1 : ℝ) : H)‖ = 1 := by simp
  have hunit : ∀ b : Bool, ‖τ b‖ = 1 := by rintro (_ | _) <;> simp [τ, he0]
  have hframe : IsContinuousFrameWithBounds ℝ μ τ 1 1 := by
    refine ⟨fun _ ↦ Measurable.of_discrete, zero_lt_one, le_rfl, fun h ↦
      ⟨Integrable.of_finite, ?_⟩⟩
    have heq : (∫ b, ‖⟪h, τ b⟫_ℝ‖ ^ 2 ∂μ) = 1 * ‖h‖ ^ 2 := by
      dsimp only [μ]; rw [integral_dirac]
      have hsq : ‖h‖ ^ 2 = ‖h 0‖ ^ 2 := by
        simpa [Fin.sum_univ_one] using EuclideanSpace.norm_sq_eq h
      have hin : ⟪h, EuclideanSpace.single 0 (1 : ℝ)⟫_ℝ = h 0 := by
        rw [EuclideanSpace.inner_single_right]; simp
      simp [τ, hin, hsq]
    exact ⟨heq.symm.le, heq.le⟩
  have hmax : maxOffDiagInner τ = -1 := maxOffDiagInner_bool_antipodal he0
  exact ⟨inferInstance, hframe, ⟨hframe.isContinuousFrame.isContinuousBessel, hunit⟩,
    dirac_false_bool_diag_offDiag.2, hmax,
    by rw [minOffDiagDistSq_eq_two_mul_one_sub_maxOffDiagInner hunit, hmax]; norm_num⟩

end MeasureFinitenessAndCounterexamples

/-! ### Continuous Rankin bound and specialization to finite counting measure -/

section ContinuousRankinBound

private lemma integral_measureReal_prodMk_preimage {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] {s : Set (Ω × Ω)} (hs : MeasurableSet s) :
    (∫ x, μ.real (Prod.mk x ⁻¹' s) ∂μ) = (μ.prod μ).real s := by
  simp_rw [measureReal_def,
    integral_toReal (measurable_measure_prodMk_left hs).aemeasurable
      (MeasureTheory.Measure.ae_measure_lt_top hs (measure_ne_top (μ.prod μ) s)),
    Measure.prod_apply hs]

section GeneralHilbert

variable {Ω H : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {μ : Measure Ω} {τ : Ω → H}

/-- Cleared-denominator continuous Rankin inequality on a finite measure space `(Ω, μ)`: for any
normalized continuous Bessel family `τ : Ω → H` in a real Hilbert space `H` with measurable
diagonal, `0 ≤ (μ.prod μ).real (Set.diagonal Ω) + maxOffDiagInner τ * (μ.prod μ).real _`. -/
theorem continuous_rankin_bound_mul [CompleteSpace H] [IsFiniteMeasure μ]
    (hτ : IsNormalizedContinuousBessel ℝ μ τ) (hΔ : MeasurableSet (Set.diagonal Ω)) :
    0 ≤ (μ.prod μ).real (Set.diagonal Ω) +
      maxOffDiagInner τ * (μ.prod μ).real ((Set.univ ×ˢ Set.univ) \ Set.diagonal Ω) := by
  by_cases hΩ : Nontrivial Ω
  · let oneLp : Lp ℝ 2 μ := (memLp_const (1 : ℝ)).toLp (fun _ : Ω ↦ (1 : ℝ))
    have hae_one : (oneLp : Ω → ℝ) =ᵐ[μ] fun _ : Ω ↦ (1 : ℝ) := (memLp_const (1 : ℝ)).coeFn_toLp
    let v : H := hilbertSynthesisCLM ℝ μ τ oneLp
    have hv_sq : ‖v‖ ^ 2 = ∫ β, ⟪v, τ β⟫_ℝ ∂μ := by
      rw [← real_inner_self_eq_norm_sq,
        inner_hilbertSynthesisCLM_right hτ.isContinuousBessel v oneLp]
      refine integral_congr_ae ?_; filter_upwards [hae_one] with β hβ; rw [hβ, one_mul]
    have hint_v : Integrable (fun β ↦ ⟪v, τ β⟫_ℝ) μ :=
      (hτ.isContinuousBessel.memLp_inner_right v).integrable one_le_two
    have hoff_meas : MeasurableSet ((Set.univ ×ˢ Set.univ) \ Set.diagonal Ω) :=
      (MeasurableSet.univ.prod MeasurableSet.univ).diff hΔ
    have hint_diag : Integrable (fun β ↦ μ.real (Prod.mk β ⁻¹' Set.diagonal Ω)) μ :=
      MeasureTheory.Measure.integrable_measure_prodMk_left hΔ (measure_ne_top (μ.prod μ) _)
    have hint_off :
        Integrable (fun β ↦ μ.real (Prod.mk β ⁻¹' ((Set.univ ×ˢ Set.univ) \ Set.diagonal Ω))) μ :=
      MeasureTheory.Measure.integrable_measure_prodMk_left hoff_meas (measure_ne_top (μ.prod μ) _)
    have hslice_le : ∀ β : Ω, ⟪v, τ β⟫_ℝ ≤ μ.real (Prod.mk β ⁻¹' Set.diagonal Ω) +
        maxOffDiagInner τ * μ.real (Prod.mk β ⁻¹' ((Set.univ ×ˢ Set.univ) \ Set.diagonal Ω)) := by
      intro β
      have h_eq_int : ⟪v, τ β⟫_ℝ = ∫ α, ⟪τ α, τ β⟫_ℝ ∂μ := by
        rw [real_inner_comm (τ β) v,
          inner_hilbertSynthesisCLM_right hτ.isContinuousBessel (τ β) oneLp]
        refine integral_congr_ae ?_
        filter_upwards [hae_one] with α hα; rw [hα, one_mul, real_inner_comm]
      have hpre_diag : Prod.mk β ⁻¹' Set.diagonal Ω = ({β} : Set Ω) := by ext α; simp [eq_comm]
      have hpre_off : Prod.mk β ⁻¹' ((Set.univ ×ˢ Set.univ) \ Set.diagonal Ω) = ({β} : Set Ω)ᶜ := by
        ext α; simp [eq_comm]
      have hsing : MeasurableSet ({β} : Set Ω) := hpre_diag ▸ measurable_prodMk_left hΔ
      have hint_β : Integrable (fun α ↦ ⟪τ α, τ β⟫_ℝ) μ := by
        simpa only [real_inner_comm (τ β)] using
          (hτ.isContinuousBessel.memLp_inner_right (τ β)).integrable one_le_two
      rw [h_eq_int, hpre_diag, hpre_off, ← integral_add_compl hsing hint_β]
      have hdiag_β : (∫ α in ({β} : Set Ω), ⟪τ α, τ β⟫_ℝ ∂μ) = μ.real {β} := by
        rw [setIntegral_congr_fun hsing fun α hα ↦ by
          rw [Set.mem_singleton_iff.mp hα, hτ.inner_self_eq_one β],
          setIntegral_const, smul_eq_mul, mul_one]
      have hoff_β : (∫ α in ({β} : Set Ω)ᶜ, ⟪τ α, τ β⟫_ℝ ∂μ) ≤
          maxOffDiagInner τ * μ.real ({β} : Set Ω)ᶜ := by
        have hmono := setIntegral_mono_on hint_β.integrableOn
          (integrable_const (maxOffDiagInner τ)).integrableOn hsing.compl
          fun α hα ↦ inner_le_maxOffDiagInner hτ.norm_eq_one hα
        rwa [setIntegral_const, smul_eq_mul, mul_comm] at hmono
      linarith
    calc (0 : ℝ) ≤ ‖v‖ ^ 2 := sq_nonneg _
      _ = ∫ β, ⟪v, τ β⟫_ℝ ∂μ := hv_sq
      _ ≤ ∫ β, (μ.real (Prod.mk β ⁻¹' Set.diagonal Ω) + maxOffDiagInner τ *
            μ.real (Prod.mk β ⁻¹' ((Set.univ ×ˢ Set.univ) \ Set.diagonal Ω))) ∂μ :=
          integral_mono hint_v (hint_diag.add (hint_off.const_mul _)) hslice_le
      _ = (μ.prod μ).real (Set.diagonal Ω) +
            maxOffDiagInner τ * (μ.prod μ).real ((Set.univ ×ˢ Set.univ) \ Set.diagonal Ω) := by
          rw [integral_add hint_diag (hint_off.const_mul _), integral_const_mul,
            integral_measureReal_prodMk_preimage μ hΔ,
            integral_measureReal_prodMk_preimage μ hoff_meas]
  · rw [not_nontrivial_iff_subsingleton] at hΩ
    rw [univ_prod_univ_diff_diagonal_eq, offDiagPairs_eq_empty_of_subsingleton, measureReal_empty,
      mul_zero, add_zero]
    exact measureReal_nonneg

/-- Continuous Rankin bound for mutual coherence on a finite measure space `(Ω, μ)` with
`0 < (μ.prod μ) ((Set.univ ×ˢ Set.univ) \ Set.diagonal Ω)`. -/
theorem continuous_rankin_bound_inner [CompleteSpace H] [IsFiniteMeasure μ]
    (hτ : IsNormalizedContinuousBessel ℝ μ τ) (hΔ : MeasurableSet (Set.diagonal Ω))
    (h_off : 0 < (μ.prod μ) ((Set.univ ×ˢ Set.univ) \ Set.diagonal Ω)) :
    -((μ.prod μ).real (Set.diagonal Ω)) /
      ((μ.prod μ).real ((Set.univ ×ˢ Set.univ) \ Set.diagonal Ω)) ≤ maxOffDiagInner τ := by
  have hpos : 0 < (μ.prod μ).real ((Set.univ ×ˢ Set.univ) \ Set.diagonal Ω) :=
    ENNReal.toReal_pos h_off.ne' (measure_ne_top (μ.prod μ) _)
  have hmul := continuous_rankin_bound_mul hτ hΔ
  rw [div_le_iff₀ hpos]; linarith

/-- Continuous Rankin bound for minimum squared separation on a finite measure space `(Ω, μ)` with
`0 < (μ.prod μ) ((Set.univ ×ˢ Set.univ) \ Set.diagonal Ω)`. -/
theorem continuous_rankin_bound_dist_sq [CompleteSpace H] [IsFiniteMeasure μ]
    (hτ : IsNormalizedContinuousBessel ℝ μ τ) (hΔ : MeasurableSet (Set.diagonal Ω))
    (h_off : 0 < (μ.prod μ) ((Set.univ ×ˢ Set.univ) \ Set.diagonal Ω)) :
    minOffDiagDistSq τ ≤ 2 * (1 + ((μ.prod μ).real (Set.diagonal Ω)) /
      ((μ.prod μ).real ((Set.univ ×ˢ Set.univ) \ Set.diagonal Ω))) := by
  have hne_empty : ((Set.univ ×ˢ Set.univ) \ Set.diagonal Ω).Nonempty :=
    Set.nonempty_iff_ne_empty.mpr fun h0 ↦ by rw [h0, measure_empty] at h_off; exact h_off.false
  have : Nontrivial Ω :=
    offDiagPairs_nonempty_iff.mp (univ_prod_univ_diff_diagonal_eq Ω ▸ hne_empty)
  have hinner := continuous_rankin_bound_inner hτ hΔ h_off
  rw [maxOffDiagInner_eq_one_sub_half_minOffDiagDistSq hτ.norm_eq_one, neg_div] at hinner
  linarith

/-- Finite-dimensional continuous Rankin bound on any measure space `(Ω, μ)`, deducing
`[IsFiniteMeasure μ]` automatically. -/
theorem continuous_rankin_bound_inner_of_finiteDimensional [FiniteDimensional ℝ H]
    (hτ : IsNormalizedContinuousBessel ℝ μ τ) (hΔ : MeasurableSet (Set.diagonal Ω))
    (h_off : 0 < (μ.prod μ) ((Set.univ ×ˢ Set.univ) \ Set.diagonal Ω)) :
    -((μ.prod μ).real (Set.diagonal Ω)) /
      ((μ.prod μ).real ((Set.univ ×ˢ Set.univ) \ Set.diagonal Ω)) ≤ maxOffDiagInner τ := by
  have : IsFiniteMeasure μ := ⟨measure_univ_lt_top_of_finiteDimensional ℝ hτ⟩
  exact continuous_rankin_bound_inner hτ hΔ h_off

/-- Finite-dimensional continuous Rankin squared-separation bound on any measure space `(Ω, μ)`,
deducing `[IsFiniteMeasure μ]` automatically. -/
theorem continuous_rankin_bound_dist_sq_of_finiteDimensional [FiniteDimensional ℝ H]
    (hτ : IsNormalizedContinuousBessel ℝ μ τ) (hΔ : MeasurableSet (Set.diagonal Ω))
    (h_off : 0 < (μ.prod μ) ((Set.univ ×ˢ Set.univ) \ Set.diagonal Ω)) :
    minOffDiagDistSq τ ≤ 2 * (1 + ((μ.prod μ).real (Set.diagonal Ω)) /
      ((μ.prod μ).real ((Set.univ ×ˢ Set.univ) \ Set.diagonal Ω))) := by
  have : IsFiniteMeasure μ := ⟨measure_univ_lt_top_of_finiteDimensional ℝ hτ⟩
  exact continuous_rankin_bound_dist_sq hτ hΔ h_off

end GeneralHilbert

private lemma isNormalizedContinuousBessel_count_fin {n : ℕ} (hn : 2 ≤ n) {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {τ : Fin n → H} (h_unit : ∀ j, ‖τ j‖ = 1) :
    IsNormalizedContinuousBessel ℝ (Measure.count : Measure (Fin n)) τ := by
  refine ⟨⟨(n : ℝ), fun _ ↦ Measurable.of_discrete, Nat.cast_pos.mpr (by omega),
    fun h ↦ ⟨Integrable.of_finite, ?_⟩⟩, h_unit⟩
  rw [integral_count_eq_tsum Integrable.of_finite, tsum_fintype]
  refine (Finset.sum_le_sum fun j _ ↦ ?_).trans_eq
    (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm h (τ j)) 2).trans_eq
    (by rw [h_unit j, mul_one])

private lemma count_fin_univ (n : ℕ) : (Measure.count : Measure (Fin n)) Set.univ = n := by
  rw [← Finset.coe_univ, Measure.count_apply_finset, Finset.card_univ, Fintype.card_fin]

private lemma count_prod_count_fin_diagonal {n : ℕ} :
    ((Measure.count : Measure (Fin n)).prod Measure.count) (Set.diagonal (Fin n)) = n := by
  rw [Measure.prod_apply measurableSet_diagonal]
  have hslice : ∀ j : Fin n,
      (Measure.count : Measure (Fin n)) (Prod.mk j ⁻¹' Set.diagonal (Fin n)) = 1 := fun j ↦ by
    have hset : Prod.mk j ⁻¹' Set.diagonal (Fin n) = ({j} : Set (Fin n)) := by ext k; simp [eq_comm]
    rw [hset, Measure.count_singleton]
  simp_rw [hslice, lintegral_const, count_fin_univ, one_mul]

private lemma count_prod_count_fin_offDiag {n : ℕ} :
    ((Measure.count : Measure (Fin n)).prod Measure.count)
      ((Set.univ ×ˢ Set.univ) \ Set.diagonal (Fin n)) = (n : ℝ≥0∞) * (n - 1 : ℕ) := by
  have hmeas : MeasurableSet ((Set.univ ×ˢ Set.univ) \ Set.diagonal (Fin n)) :=
    (MeasurableSet.univ.prod MeasurableSet.univ).diff measurableSet_diagonal
  rw [Measure.prod_apply hmeas]
  have hslice : ∀ j : Fin n, (Measure.count : Measure (Fin n))
      (Prod.mk j ⁻¹' ((Set.univ ×ˢ Set.univ) \ Set.diagonal (Fin n))) = (n - 1 : ℕ) := fun j ↦ by
    have hset : Prod.mk j ⁻¹' ((Set.univ ×ˢ Set.univ) \ Set.diagonal (Fin n)) =
        ((Finset.univ.erase j : Finset (Fin n)) : Set (Fin n)) := by ext k; simp [eq_comm]
    rw [hset, Measure.count_apply_finset, Finset.card_erase_of_mem (Finset.mem_univ j),
      Finset.card_univ, Fintype.card_fin]
  simp_rw [hslice, lintegral_const, count_fin_univ, mul_comm]

private lemma count_prod_count_fin_offDiag_pos {n : ℕ} (hn : 2 ≤ n) :
    0 < ((Measure.count : Measure (Fin n)).prod Measure.count)
      ((Set.univ ×ˢ Set.univ) \ Set.diagonal (Fin n)) := by
  rw [count_prod_count_fin_offDiag]
  exact ENNReal.mul_pos (Nat.cast_ne_zero.mpr (by omega)) (Nat.cast_ne_zero.mpr (by omega))

private lemma count_prod_count_fin_real {n : ℕ} (hn : 2 ≤ n) :
    ((Measure.count : Measure (Fin n)).prod Measure.count).real (Set.diagonal (Fin n)) = n ∧
      ((Measure.count : Measure (Fin n)).prod Measure.count).real
        ((Set.univ ×ˢ Set.univ) \ Set.diagonal (Fin n)) = (n : ℝ) * ((n : ℝ) - 1) := by
  refine ⟨by rw [measureReal_def, count_prod_count_fin_diagonal, ENNReal.toReal_natCast], ?_⟩
  rw [measureReal_def, count_prod_count_fin_offDiag, ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ENNReal.toReal_natCast, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]

/-- Deduction of the classical finite Rankin mutual-coherence bound from
`continuous_rankin_bound_inner` on `(Fin n, Measure.count)`. -/
theorem rankin_bound_inner_via_continuous {n : ℕ} (hn : 2 ≤ n) {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {τ : Fin n → H}
    (h_unit : ∀ j, ‖τ j‖ = 1) : -(1 : ℝ) / ((n : ℝ) - 1) ≤ maxOffDiagInner τ := by
  have hbound := continuous_rankin_bound_inner
    (isNormalizedContinuousBessel_count_fin hn h_unit) measurableSet_diagonal
    (count_prod_count_fin_offDiag_pos hn)
  obtain ⟨hd, ho⟩ := count_prod_count_fin_real hn
  rw [hd, ho] at hbound
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rwa [show -((n : ℝ)) / ((n : ℝ) * ((n : ℝ) - 1)) = -(1 : ℝ) / ((n : ℝ) - 1) by
    field_simp [hn_ne]] at hbound

/-- Deduction of the classical finite Rankin squared-distance bound from
`continuous_rankin_bound_dist_sq` on `(Fin n, Measure.count)`. -/
theorem rankin_bound_dist_sq_via_continuous {n : ℕ} (hn : 2 ≤ n) {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {τ : Fin n → H}
    (h_unit : ∀ j, ‖τ j‖ = 1) : minOffDiagDistSq τ ≤ (2 * (n : ℝ)) / ((n : ℝ) - 1) := by
  have hbound := continuous_rankin_bound_dist_sq
    (isNormalizedContinuousBessel_count_fin hn h_unit) measurableSet_diagonal
    (count_prod_count_fin_offDiag_pos hn)
  obtain ⟨hd, ho⟩ := count_prod_count_fin_real hn
  rw [hd, ho] at hbound
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hnm1_ne : (n : ℝ) - 1 ≠ 0 := by have : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn; linarith
  rwa [show 2 * (1 + (n : ℝ) / ((n : ℝ) * ((n : ℝ) - 1))) = (2 * (n : ℝ)) / ((n : ℝ) - 1) by
    field_simp [hn_ne, hnm1_ne]; ring] at hbound

end ContinuousRankinBound

/-! ### Optimal continuous Rankin families and intended-domain non-vacuity witnesses -/

section OptimalRankinAndWitnesses

section DefsAndEquiv

variable {Ω H : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H] [InnerProductSpace ℝ H]

variable (H) in
/-- Infimum of `maxOffDiagInner` over all normalized continuous Bessel families for `H` on
`(Ω, μ)`. -/
noncomputable def optimalContinuousRankinValue (μ : Measure Ω) : ℝ :=
  sInf (maxOffDiagInner '' {ω : Ω → H | IsNormalizedContinuousBessel ℝ μ ω})

variable (H) in
/-- Definitional equation for `optimalContinuousRankinValue`. -/
theorem optimalContinuousRankinValue_def (μ : Measure Ω) : optimalContinuousRankinValue H μ =
    sInf (maxOffDiagInner '' {ω : Ω → H | IsNormalizedContinuousBessel ℝ μ ω}) := rfl

variable (H) in
/-- Supremum of `minOffDiagDistSq` over all normalized continuous Bessel families for `H` on
`(Ω, μ)`. -/
noncomputable def optimalContinuousSeparationValue (μ : Measure Ω) : ℝ :=
  sSup (minOffDiagDistSq '' {ω : Ω → H | IsNormalizedContinuousBessel ℝ μ ω})

variable (H) in
/-- Definitional equation for `optimalContinuousSeparationValue`. -/
theorem optimalContinuousSeparationValue_def (μ : Measure Ω) :
    optimalContinuousSeparationValue H μ =
      sSup (minOffDiagDistSq '' {ω : Ω → H | IsNormalizedContinuousBessel ℝ μ ω}) := rfl

/-- `τ : Ω → H` is an optimal continuous Rankin family over `(Ω, μ)` if it is a normalized
continuous Bessel family attaining `optimalContinuousRankinValue H μ`. -/
def IsOptimalContinuousRankinFamily (μ : Measure Ω) (τ : Ω → H) : Prop :=
  IsNormalizedContinuousBessel ℝ μ τ ∧ maxOffDiagInner τ = optimalContinuousRankinValue H μ

/-- Definitional equation for `IsOptimalContinuousRankinFamily`. -/
theorem isOptimalContinuousRankinFamily_def (μ : Measure Ω) (τ : Ω → H) :
    IsOptimalContinuousRankinFamily μ τ = (IsNormalizedContinuousBessel ℝ μ τ ∧
      maxOffDiagInner τ = optimalContinuousRankinValue H μ) := rfl

/-- Unfolding equivalence for `IsOptimalContinuousRankinFamily`. -/
@[simp, grind =] theorem isOptimalContinuousRankinFamily_iff {μ : Measure Ω} {τ : Ω → H} :
    IsOptimalContinuousRankinFamily μ τ ↔ IsNormalizedContinuousBessel ℝ μ τ ∧
      maxOffDiagInner τ = optimalContinuousRankinValue H μ := Iff.rfl

/-- `τ : Ω → H` is a maximum-separation normalized continuous Bessel family over `(Ω, μ)` if it is
a normalized continuous Bessel family attaining `optimalContinuousSeparationValue H μ`. -/
def IsMaxSeparationContinuousBesselFamily (μ : Measure Ω) (τ : Ω → H) : Prop :=
  IsNormalizedContinuousBessel ℝ μ τ ∧ minOffDiagDistSq τ = optimalContinuousSeparationValue H μ

/-- Definitional equation for `IsMaxSeparationContinuousBesselFamily`. -/
theorem isMaxSeparationContinuousBesselFamily_def (μ : Measure Ω) (τ : Ω → H) :
    IsMaxSeparationContinuousBesselFamily μ τ = (IsNormalizedContinuousBessel ℝ μ τ ∧
      minOffDiagDistSq τ = optimalContinuousSeparationValue H μ) := rfl

/-- Unfolding equivalence for `IsMaxSeparationContinuousBesselFamily`. -/
@[simp, grind =] theorem isMaxSeparationContinuousBesselFamily_iff {μ : Measure Ω} {τ : Ω → H} :
    IsMaxSeparationContinuousBesselFamily μ τ ↔ IsNormalizedContinuousBessel ℝ μ τ ∧
      minOffDiagDistSq τ = optimalContinuousSeparationValue H μ := Iff.rfl

/-- Universal minimality characterization of `IsOptimalContinuousRankinFamily`. -/
theorem isOptimalContinuousRankinFamily_iff_forall_le {μ : Measure Ω} {τ : Ω → H} :
    IsOptimalContinuousRankinFamily μ τ ↔ IsNormalizedContinuousBessel ℝ μ τ ∧
      ∀ ω : Ω → H, IsNormalizedContinuousBessel ℝ μ ω → maxOffDiagInner τ ≤ maxOffDiagInner ω := by
  refine and_congr_right fun hτ ↦ ?_
  have hbdd : BddBelow (maxOffDiagInner '' {ω : Ω → H | IsNormalizedContinuousBessel ℝ μ ω}) :=
    ⟨-1, by rintro _ ⟨ω, hω, rfl⟩; exact neg_one_le_maxOffDiagInner hω.norm_eq_one⟩
  refine ⟨fun heq ω hω ↦ heq ▸ csInf_le hbdd ⟨ω, hω, rfl⟩, fun hmin ↦ ?_⟩
  refine le_antisymm (le_csInf ⟨_, τ, hτ, rfl⟩ ?_) (csInf_le hbdd ⟨τ, hτ, rfl⟩)
  rintro _ ⟨ω, hω, rfl⟩; exact hmin ω hω

/-- Universal maximality characterization of `IsMaxSeparationContinuousBesselFamily`. -/
theorem isMaxSeparationContinuousBesselFamily_iff_forall_ge {μ : Measure Ω} {τ : Ω → H} :
    IsMaxSeparationContinuousBesselFamily μ τ ↔ IsNormalizedContinuousBessel ℝ μ τ ∧
      ∀ ω : Ω → H, IsNormalizedContinuousBessel ℝ μ ω →
        minOffDiagDistSq ω ≤ minOffDiagDistSq τ := by
  refine and_congr_right fun hτ ↦ ?_
  have hbdd : BddAbove (minOffDiagDistSq '' {ω : Ω → H | IsNormalizedContinuousBessel ℝ μ ω}) :=
    ⟨4, by rintro _ ⟨ω, hω, rfl⟩; exact minOffDiagDistSq_le_four hω.norm_eq_one⟩
  refine ⟨fun heq ω hω ↦ heq ▸ le_csSup hbdd ⟨ω, hω, rfl⟩, fun hmax ↦ ?_⟩
  refine le_antisymm (le_csSup hbdd ⟨τ, hτ, rfl⟩) (csSup_le ⟨_, τ, hτ, rfl⟩ ?_)
  rintro _ ⟨ω, hω, rfl⟩; exact hmax ω hω

/-- Equivalence of the two dual optimization problems on a nontrivial index space `Ω`. -/
theorem isOptimalContinuousRankinFamily_iff_isMaxSeparation [Nontrivial Ω] {μ : Measure Ω}
    {τ : Ω → H} :
    IsOptimalContinuousRankinFamily μ τ ↔ IsMaxSeparationContinuousBesselFamily μ τ := by
  rw [isOptimalContinuousRankinFamily_iff_forall_le,
    isMaxSeparationContinuousBesselFamily_iff_forall_ge]
  refine and_congr_right fun hτ ↦ forall_congr' fun ω ↦ imp_congr_right fun hω ↦ ?_
  rw [maxOffDiagInner_eq_one_sub_half_minOffDiagDistSq hτ.norm_eq_one,
    maxOffDiagInner_eq_one_sub_half_minOffDiagDistSq hω.norm_eq_one]
  constructor <;> intro h <;> linarith

end DefsAndEquiv

/-- Any normalized continuous Bessel family attaining equality in the continuous Rankin bound on a
finite measure space is automatically an optimal continuous Rankin family. -/
theorem isOptimalContinuousRankinFamily_of_eq_rankin_bound {Ω H : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {μ : Measure Ω}
    [IsFiniteMeasure μ] {τ : Ω → H} (hτ : IsNormalizedContinuousBessel ℝ μ τ)
    (hΔ : MeasurableSet (Set.diagonal Ω))
    (h_off : 0 < (μ.prod μ) ((Set.univ ×ˢ Set.univ) \ Set.diagonal Ω))
    (heq : maxOffDiagInner τ = -((μ.prod μ).real (Set.diagonal Ω)) /
      ((μ.prod μ).real ((Set.univ ×ˢ Set.univ) \ Set.diagonal Ω))) :
    IsOptimalContinuousRankinFamily μ τ := by
  rw [isOptimalContinuousRankinFamily_iff_forall_le]
  exact ⟨hτ, fun ω hω ↦ heq ▸ continuous_rankin_bound_inner hω hΔ h_off⟩

/-- Existence of an optimal continuous Rankin family on `(Fin 2, Measure.count)` in
`lp (fun _ : ℕ ↦ ℝ) 2`, attaining `-1` and maximum squared separation `4`. -/
theorem exists_isOptimalContinuousRankinFamily_fin_two_lp2 :
    ∃ τ : Fin 2 → lp (fun _ : ℕ ↦ ℝ) 2,
      IsOptimalContinuousRankinFamily (Measure.count : Measure (Fin 2)) τ ∧
      IsMaxSeparationContinuousBesselFamily (Measure.count : Measure (Fin 2)) τ ∧
      maxOffDiagInner τ = -1 ∧ minOffDiagDistSq τ = 4 := by
  let H := lp (fun _ : ℕ ↦ ℝ) 2
  let μ : Measure (Fin 2) := Measure.count
  let e₀ : H := lp.single 2 0 1
  have he0 : ‖e₀‖ = 1 := lp2_norm_single_one 0
  let τ : Fin 2 → H := fun j ↦ if j = 0 then e₀ else -e₀
  have hunit : ∀ j : Fin 2, ‖τ j‖ = 1 := fun j ↦ by fin_cases j <;> simp [τ, he0]
  have hbessel : IsNormalizedContinuousBessel ℝ μ τ :=
    isNormalizedContinuousBessel_count_fin (by decide) hunit
  have hoff_pos := count_prod_count_fin_offDiag_pos (n := 2) (by decide)
  have hinner01 : ⟪τ 0, τ 1⟫_ℝ = -1 := by dsimp only [τ]; simp [inner_neg_right, he0]
  have hmax : maxOffDiagInner τ = -1 := by
    refine le_antisymm (csSup_le ⟨-1, (0, 1), (by decide : (0 : Fin 2) ≠ 1), hinner01⟩ ?_)
      (neg_one_le_maxOffDiagInner hunit)
    rintro _ ⟨⟨i, j⟩, hne, rfl⟩; fin_cases i <;> fin_cases j
    · exact (hne rfl).elim
    · exact hinner01.le
    · change ⟪τ 1, τ 0⟫_ℝ ≤ -1; rw [real_inner_comm (τ 0) (τ 1)]; exact hinner01.le
    · exact (hne rfl).elim
  have hopt : IsOptimalContinuousRankinFamily μ τ := by
    refine isOptimalContinuousRankinFamily_of_eq_rankin_bound hbessel measurableSet_diagonal
      hoff_pos ?_
    obtain ⟨hd, ho⟩ := count_prod_count_fin_real (n := 2) (by decide)
    dsimp only [μ]; rw [hmax, hd, ho]; norm_num
  exact ⟨τ, hopt, isOptimalContinuousRankinFamily_iff_isMaxSeparation.mp hopt, hmax,
    by rw [minOffDiagDistSq_eq_two_mul_one_sub_maxOffDiagInner hunit, hmax]; norm_num⟩

private lemma measurable_of_countable_support_real {X : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] {g : X → ℝ} (hc : (Function.support g).Countable) :
    Measurable g := fun s _ ↦ by
  by_cases h0 : (0 : ℝ) ∈ s
  · refine MeasurableSet.of_compl (hc.mono (?_ : (g ⁻¹' s)ᶜ ⊆ Function.support g)).measurableSet
    exact fun x hx hg0 ↦ hx (by simpa [Set.mem_preimage, hg0] using h0)
  · refine (hc.mono (?_ : g ⁻¹' s ⊆ Function.support g)).measurableSet
    exact fun x hx hg0 ↦ h0 (by simpa [hg0] using hx)

/-- Existence of an optimal continuous Rankin family on `(ℝ, volume.restrict (Set.Icc 0 1))` in
`lp (fun _ : ℝ ↦ ℝ) 2`, attaining `maxOffDiagInner τ = 0` and `minOffDiagDistSq τ = 2`. -/
theorem exists_isOptimalContinuousRankinFamily_Icc_lp2_real :
    let μ : Measure ℝ := (volume : Measure ℝ).restrict (Set.Icc 0 1)
    ∃ τ : ℝ → lp (fun _ : ℝ ↦ ℝ) 2,
      IsFiniteMeasure μ ∧ MeasurableSet (Set.diagonal ℝ) ∧ (μ.prod μ) (Set.diagonal ℝ) = 0 ∧
      0 < (μ.prod μ) ((Set.univ ×ˢ Set.univ) \ Set.diagonal ℝ) ∧
      IsOptimalContinuousRankinFamily μ τ ∧ IsMaxSeparationContinuousBesselFamily μ τ ∧
      maxOffDiagInner τ = 0 ∧ minOffDiagDistSq τ = 2 := by
  intro μ; classical
  let H := lp (fun _ : ℝ ↦ ℝ) 2
  let τ : ℝ → H := fun t ↦ lp.single 2 t 1
  have hunit : ∀ t : ℝ, ‖τ t‖ = 1 := fun t ↦ lp2_norm_single_one t
  have huniv_one : μ Set.univ = 1 := by
    dsimp only [μ]; rw [Measure.restrict_apply_univ, Real.volume_Icc]; norm_num
  have hfin : IsFiniteMeasure μ := ⟨by rw [huniv_one]; exact ENNReal.one_lt_top⟩
  have hdiag_zero : (μ.prod μ) (Set.diagonal ℝ) = 0 := by
    rw [Measure.prod_apply measurableSet_diagonal]
    have hslice : ∀ t : ℝ, μ (Prod.mk t ⁻¹' Set.diagonal ℝ) = 0 := fun t ↦ by
      rw [show Prod.mk t ⁻¹' Set.diagonal ℝ = ({t} : Set ℝ) by ext s; simp [eq_comm]]
      exact MeasureTheory.measure_singleton t
    simp_rw [hslice, lintegral_zero]
  have hoff_pos : 0 < (μ.prod μ) ((Set.univ ×ˢ Set.univ) \ Set.diagonal ℝ) := by
    have huniv_prod : (μ.prod μ) Set.univ = 1 := by
      rw [← Set.univ_prod_univ, Measure.prod_prod, huniv_one, mul_one]
    rw [Set.univ_prod_univ, MeasureTheory.measure_sdiff (Set.subset_univ _)
      measurableSet_diagonal.nullMeasurableSet (by rw [hdiag_zero]; exact ENNReal.zero_ne_top),
      huniv_prod, hdiag_zero, tsub_zero]
    exact zero_lt_one
  have hsum_h : ∀ h : H, Summable (fun x : ℝ ↦ ‖h x‖ ^ 2) := fun h ↦
    (summable_congr fun x ↦ by rw [real_inner_self_eq_norm_sq]).mp
      (lp.hasSum_inner (𝕜 := ℝ) h h).summable
  have hfun_h : ∀ h : H, (fun t : ℝ ↦ ⟪h, τ t⟫_ℝ) = fun t : ℝ ↦ h t := fun h ↦ by
    ext t; dsimp only [τ]; rw [lp.inner_single_right]; simp
  have hbessel : IsNormalizedContinuousBessel ℝ μ τ := by
    refine ⟨⟨1, fun h ↦ ?_, zero_lt_one, fun h ↦ ?_⟩, hunit⟩
    · rw [hfun_h h]
      refine measurable_of_countable_support_real ((hsum_h h).countable_support.mono fun x hx ↦ ?_)
      simp only [Function.mem_support, ne_eq, sq_eq_zero_iff, norm_eq_zero] at hx ⊢; exact hx
    · simp_rw [congr_fun (hfun_h h)]
      have hae0 : (fun t : ℝ ↦ ‖h t‖ ^ 2) =ᵐ[μ] 0 := by
        rw [Filter.EventuallyEq, ae_iff]
        exact nonpos_iff_eq_zero.mp ((Measure.restrict_apply_le _ _).trans_eq
          (Set.Countable.measure_zero (hsum_h h).countable_support (volume : Measure ℝ)))
      refine ⟨(integrable_congr hae0).mpr (integrable_zero _ _ _), ?_⟩
      rw [integral_eq_zero_of_ae hae0]; exact mul_nonneg zero_le_one (sq_nonneg ‖h‖)
  have hinner_off : ∀ p ∈ offDiagPairs ℝ, ⟪τ p.1, τ p.2⟫_ℝ = 0 := by
    rintro ⟨s, t⟩ hne; dsimp only [τ]
    rw [lp.inner_single_right, lp.coeFn_single, Pi.single_eq_of_ne (Ne.symm hne)]; simp
  have hmax : maxOffDiagInner τ = 0 := by
    refine le_antisymm (csSup_le ⟨0, (0, 1), zero_ne_one, hinner_off (0, 1) zero_ne_one⟩ ?_) ?_
    · rintro _ ⟨p, hp, rfl⟩; dsimp only; rw [hinner_off p hp]
    · have h := inner_le_maxOffDiagInner hunit (zero_ne_one (α := ℝ))
      rwa [hinner_off (0, 1) zero_ne_one] at h
  have hopt : IsOptimalContinuousRankinFamily μ τ :=
    isOptimalContinuousRankinFamily_of_eq_rankin_bound hbessel measurableSet_diagonal hoff_pos
      (by simp [hmax, measureReal_def, hdiag_zero])
  exact ⟨τ, hfin, measurableSet_diagonal, hdiag_zero, hoff_pos, hopt,
    isOptimalContinuousRankinFamily_iff_isMaxSeparation.mp hopt, hmax,
    by rw [minOffDiagDistSq_eq_two_mul_one_sub_maxOffDiagInner hunit, hmax]; ring⟩

/-- Joint intended-domain non-vacuity witness for `continuous_rankin_bound_inner` and
`continuous_rankin_bound_dist_sq` on `lp (fun _ : ℕ ↦ ℝ) 2` over `ℝ` with mixed atomic + Lebesgue
measure `μ = volume.restrict (Set.Icc 0 1) + δ_0 + δ_1`, where both `(μ.prod μ) (Set.diagonal ℝ)`
and `(μ.prod μ) (offDiagPairs ℝ)` are strictly positive. -/
theorem witness_continuous_rankin_bound_lp2_mixed :
    let μ : Measure ℝ :=
      (volume : Measure ℝ).restrict (Set.Icc 0 1) + Measure.dirac 0 + Measure.dirac 1
    ∃ τ : ℝ → lp (fun _ : ℕ ↦ ℝ) 2,
      ¬ FiniteDimensional ℝ (lp (fun _ : ℕ ↦ ℝ) 2) ∧
      Continuous τ ∧ τ 0 ≠ τ 1 ∧ IsFiniteMeasure μ ∧ MeasurableSet (Set.diagonal ℝ) ∧
      0 < (μ.prod μ) (Set.diagonal ℝ) ∧
      0 < (μ.prod μ) ((Set.univ ×ˢ Set.univ) \ Set.diagonal ℝ) ∧
      IsNormalizedContinuousBessel ℝ μ τ ∧
      -((μ.prod μ).real (Set.diagonal ℝ)) /
        ((μ.prod μ).real ((Set.univ ×ˢ Set.univ) \ Set.diagonal ℝ)) ≤ maxOffDiagInner τ ∧
      minOffDiagDistSq τ ≤ 2 * (1 + ((μ.prod μ).real (Set.diagonal ℝ)) /
        ((μ.prod μ).real ((Set.univ ×ˢ Set.univ) \ Set.diagonal ℝ))) := by
  intro μ
  let H := lp (fun _ : ℕ ↦ ℝ) 2
  let e₀ : H := lp.single 2 0 1
  let e₁ : H := lp.single 2 1 1
  let τ : ℝ → H := fun t ↦ Real.cos (Real.pi * t) • e₀ + Real.sin (Real.pi * t) • e₁
  have hcont : Continuous τ :=
    ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).smul continuous_const).add
      ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).smul continuous_const)
  have hne01 : τ 0 ≠ τ 1 := fun heq ↦ by
    have h0 := congr_arg (fun x : H ↦ x 0) heq; simp [τ, e₀, e₁] at h0; linarith
  have he0_norm : ‖e₀‖ = 1 := lp2_norm_single_one 0
  have he1_norm : ‖e₁‖ = 1 := lp2_norm_single_one 1
  have he01_orth : ⟪e₀, e₁⟫_ℝ = 0 := by dsimp only [e₀, e₁]; rw [lp.inner_single_right]; simp
  have hunit : ∀ t : ℝ, ‖τ t‖ = 1 := fun t ↦ by
    have hsq : ‖τ t‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq]
      simp only [τ, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
        RCLike.conj_to_real]
      rw [real_inner_comm e₀ e₁, he01_orth, real_inner_self_eq_norm_sq, he0_norm,
        real_inner_self_eq_norm_sq, he1_norm]
      nlinarith [Real.cos_sq_add_sin_sq (Real.pi * t)]
    nlinarith [norm_nonneg (τ t)]
  have hvol_one : ((volume : Measure ℝ).restrict (Set.Icc 0 1)) Set.univ = 1 := by
    rw [Measure.restrict_apply_univ, Real.volume_Icc]; norm_num
  have hμ_univ : μ Set.univ = 3 := by
    simp only [μ, FunLike.coe_add, Pi.add_apply, hvol_one,
      Measure.dirac_apply_of_mem (mem_univ _)]; norm_num
  have hfin : IsFiniteMeasure μ := ⟨by rw [hμ_univ]; norm_num⟩
  have ht0_pos : 1 ≤ μ {0} := by
    simp only [μ, FunLike.coe_add, Pi.add_apply,
      Measure.dirac_apply_of_mem (Set.mem_singleton _)]
    exact le_add_of_le_of_nonneg le_add_self zero_le
  have ht1_pos : 1 ≤ μ {1} := by
    simp only [μ, FunLike.coe_add, Pi.add_apply,
      Measure.dirac_apply_of_mem (Set.mem_singleton _)]
    exact le_add_self
  have hpair_pos : ∀ a b : ℝ, 1 ≤ μ {a} → 1 ≤ μ {b} → 0 < (μ.prod μ) {(a, b)} :=
    fun a b ha hb ↦ by
      rw [show ({(a, b)} : Set (ℝ × ℝ)) = ({a} : Set ℝ) ×ˢ ({b} : Set ℝ) by ext ⟨x, y⟩; simp,
        Measure.prod_prod]
      exact lt_of_lt_of_le zero_lt_one (by simpa using mul_le_mul' ha hb)
  have hdiag_pos : 0 < (μ.prod μ) (Set.diagonal ℝ) :=
    (hpair_pos 0 0 ht0_pos ht0_pos).trans_le (measure_mono (by simp))
  have hoff_pos : 0 < (μ.prod μ) ((Set.univ ×ˢ Set.univ) \ Set.diagonal ℝ) :=
    (hpair_pos 0 1 ht0_pos ht1_pos).trans_le (measure_mono fun _ hp ↦
      (Set.mem_singleton_iff.mp hp) ▸ ⟨⟨mem_univ _, mem_univ _⟩, zero_ne_one⟩)
  have hbessel : IsNormalizedContinuousBessel ℝ μ τ := by
    refine ⟨⟨3, fun h ↦ (continuous_const.inner hcont).measurable, by norm_num, fun h ↦ ?_⟩, hunit⟩
    have hle_pt : ∀ t : ℝ, ‖⟪h, τ t⟫_ℝ‖ ^ 2 ≤ ‖h‖ ^ 2 := fun t ↦
      (pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm h (τ t)) 2).trans_eq
        (by rw [hunit t, mul_one])
    have hint : Integrable (fun t : ℝ ↦ ‖⟪h, τ t⟫_ℝ‖ ^ 2) μ :=
      (integrable_const (‖h‖ ^ 2)).mono'
        (((continuous_const.inner hcont).norm).pow 2).measurable.aestronglyMeasurable
        (.of_forall fun t ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hle_pt t)
    refine ⟨hint, (integral_mono hint (integrable_const _) hle_pt).trans_eq ?_⟩
    rw [integral_const, smul_eq_mul]; simp [measureReal_def, hμ_univ]
  exact ⟨τ, counterexample_infinite_measure_count_lp2.2.2.2.1, hcont, hne01, hfin,
    measurableSet_diagonal, hdiag_pos, hoff_pos, hbessel,
    continuous_rankin_bound_inner hbessel measurableSet_diagonal hoff_pos,
    continuous_rankin_bound_dist_sq hbessel measurableSet_diagonal hoff_pos⟩

end OptimalRankinAndWitnesses

end Papers.arxiv_2311_07606
