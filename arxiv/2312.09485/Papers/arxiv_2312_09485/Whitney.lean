module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taekyun Kim, Dae San Kim, "Probabilistic
   degenerate Dowling polynomials associated with random variables", arXiv:2312.09485 (v1),
   https://arxiv.org/abs/2312.09485v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_09485.Defs
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic

import PaperLib.Probability.Moments.Cumulant
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Probability.HasLawExists
import Mathlib.Probability.Independence.Integration
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Real
import TauCeti.Probability.Distributions.Rademacher.Basic

/-!
# Probabilistic Degenerate Whitney Numbers, Forward Differences, and Dobinski Formulas

Formalization under standard Lean axioms of the Section 2 identities for probabilistic
degenerate Whitney and $r$-Whitney numbers of the second kind, forward-difference operator
representations, degenerate Stirling expansions, binomial inversion sum identities, Dobinski-like
infinite series formulas for probabilistic degenerate Dowling and $r$-Dowling polynomials, and a
non-degenerate Rademacher i.i.d. separation witness.

## Main declarations

- `Papers.arxiv_2312_09485.zero_mem_interior_integrableExpSet_iidPartialSum`,
  `Papers.arxiv_2312_09485.zero_mem_interior_integrableExpSet_mul_iidPartialSum_add`,
  `Papers.arxiv_2312_09485.probDegExpSeries_iidPartialSum`,
  `Papers.arxiv_2312_09485.probDegExpSeries_iidPartialSum_add`: exponential-integrability domain
  persistence and formal EGF multiplicativity for independent partial sums $S_j$.
- `Papers.arxiv_2312_09485.probDegRWhitney_eq_alternating_sum`,
  `Papers.arxiv_2312_09485.probDegWhitney_eq_alternating_sum`,
  `Papers.arxiv_2312_09485.exists_counterexample_thm_2_1_printed_subscript`: alternating-sum
  expectations for $W_{m,\lambda}^{(Y,r)}(n,k)$ and $W_{m,\lambda}^Y(n,k)$, and counterexample to
  the literal printed subscript in the $r = 1$ statement.
- `Papers.arxiv_2312_09485.iteratedFwdDiff_degenerateExp`,
  `Papers.arxiv_2312_09485.iteratedFwdDiff_ofFn`,
  `Papers.arxiv_2312_09485.integral_iteratedFwdDiff_eq_alternating_sum`,
  `Papers.arxiv_2312_09485.integral_iteratedFwdDiff_degenerateDescFactorial`,
  `Papers.arxiv_2312_09485.inv_factorial_mul_pow_integral_iteratedFwdDiff_eq_probDegWhitney`:
  iterated forward-difference identities and expectation formulas.
- `Papers.arxiv_2312_09485.probDegWhitney_eq_sum_degenerateStirlingSecond`: expansion of
  $W_{m,\lambda}^Y(n,k)$ in degenerate Stirling numbers of the second kind and falling-factorial
  expectations.
- `Papers.arxiv_2312_09485.binomial_inversion_iff`,
  `Papers.arxiv_2312_09485.integral_degenerateDescFactorial_iidPartialSum_eq_sum`,
  `Papers.arxiv_2312_09485.sum_integral_degenerateDescFactorial_eq_sum_probDegWhitney`:
  binomial inversion equivalence, inverted partial-sum moments, and hockey-stick finite sums.
- `Papers.arxiv_2312_09485.hasSum_probDegRDowling_dobinski`,
  `Papers.arxiv_2312_09485.probDegRDowling_eq_exp_mul_tsum`,
  `Papers.arxiv_2312_09485.hasSum_probDegDowling_dobinski`,
  `Papers.arxiv_2312_09485.probDegDowling_eq_exp_mul_tsum`,
  `Papers.arxiv_2312_09485.hasSum_probDegDowlingNum_dobinski`,
  `Papers.arxiv_2312_09485.probDegDowlingNum_eq_exp_mul_tsum`: convergent Dobinski-like series
  for $D_{m,\lambda}^{(Y,r)}(n,x)$, $D_{m,\lambda}^Y(n,x)$, and $D_{m,\lambda}^Y(n)$.
- `Papers.arxiv_2312_09485.exists_nondegenerate_iid_probDegDowling_witness`: non-degenerate
  symmetric Rademacher i.i.d. witness satisfying all standing hypotheses and separating the
  probabilistic Whitney and Dowling values from the deterministic $Y = 1$ values.

## Source correspondence

Source file: `main.tex` (`arXiv:2312.09485v1`):

- Section 2, Theorem 2.10, lines 358–363 (generalized to all $r \in \mathbb{R}$, $n, k \in
  \mathbb{N}$): `probDegRWhitney_eq_alternating_sum`.
- Section 2, Theorem 2.1, lines 196–201 (repaired subscript $n, \lambda$, generalized to all $n, k
  \in \mathbb{N}$): `probDegWhitney_eq_alternating_sum`.
- Section 2, Eqs. (27), (29), (30) and Theorem 2.2, lines 209–235:
  `iteratedFwdDiff_degenerateExp`, `integral_iteratedFwdDiff_eq_alternating_sum`,
  `integral_iteratedFwdDiff_degenerateDescFactorial`,
  `inv_factorial_mul_pow_integral_iteratedFwdDiff_eq_probDegWhitney`.
- Section 2, Theorem 2.3, lines 243–248: `probDegWhitney_eq_sum_degenerateStirlingSecond`.
- Section 2, Eq. (31-1) and Theorem 2.4, lines 249–265: `binomial_inversion_iff`,
  `integral_degenerateDescFactorial_iidPartialSum_eq_sum`,
  `sum_integral_degenerateDescFactorial_eq_sum_probDegWhitney`.
- Section 2, Theorem 2.17, lines 484–489 (generalized to all $r \in \mathbb{R}$):
  `hasSum_probDegRDowling_dobinski`, `probDegRDowling_eq_exp_mul_tsum`.
- Section 2, Theorem 2.6, lines 291–296: `hasSum_probDegDowling_dobinski`,
  `probDegDowling_eq_exp_mul_tsum`, `hasSum_probDegDowlingNum_dobinski`,
  `probDegDowlingNum_eq_exp_mul_tsum`.

## Formalization Notes

- Section 2, Theorem 2.1, line 199 (`arXiv:2312.09485v1`): the displayed formula prints the
  degenerate falling factorial subscript as $(m S_j + 1)_{m,\lambda}$ rather than
  $(m S_j + 1)_{n,\lambda}$ (whereas the preceding derivation in Eq. (25) line 193 and Eq. (31)
  line 238 both write $(m S_j + 1)_{n,\lambda}$). Counterexample proved in
  `exists_counterexample_thm_2_1_printed_subscript`; see `README.md#formalization-notes`.
-/

public section

open Filter Finset MeasureTheory Polynomial
open scoped Topology PowerSeries ProbabilityTheory

namespace Papers.arxiv_2312_09485

/-! ### Private probability, combinatorics, and power-series helpers -/

section Helpers

private lemma inv_factorial_mul_choose_real {n k : ℕ} (hk : k ≤ n) :
    (n.factorial : ℝ)⁻¹ * (n.choose k : ℝ) =
      (k.factorial : ℝ)⁻¹ * ((n - k).factorial : ℝ)⁻¹ := by
  have hch : (n.choose k : ℝ) * (k.factorial : ℝ) * ((n - k).factorial : ℝ) =
      (n.factorial : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk
  have hk0 : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hnk0 : ((n - k).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - k))
  have hn0 : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  field_simp [hk0, hnk0, hn0]
  linarith

private lemma integrableExpSet_eq_of_identDistrib {Ω Ω' : Type*} {mΩ : MeasurableSpace Ω}
    {mΩ' : MeasurableSpace Ω'} {μ : Measure Ω} {ν : Measure Ω'} {X : Ω → ℝ} {Z : Ω' → ℝ}
    (hXZ : ProbabilityTheory.IdentDistrib X Z μ ν) :
    ProbabilityTheory.integrableExpSet X μ = ProbabilityTheory.integrableExpSet Z ν := by
  ext t
  simp only [ProbabilityTheory.integrableExpSet, Set.mem_ofPred_eq]
  exact (hXZ.comp (measurable_const_mul t).exp).integrable_iff

private lemma continuous_degenerateDescFactorial_arg (lam : ℝ) (n : ℕ) :
    Continuous fun z : ℝ ↦ degenerateDescFactorial lam z n := by
  induction n with
  | zero =>
    have hfn : (fun z : ℝ ↦ degenerateDescFactorial lam z 0) = fun _ ↦ 1 := by
      funext z; exact degenerateDescFactorial_zero lam z
    rw [hfn]; exact continuous_const
  | succ n ih =>
    have hfn : (fun z : ℝ ↦ degenerateDescFactorial lam z (n + 1)) =
        fun z ↦ degenerateDescFactorial lam z n * (z - (n : ℝ) * lam) := by
      funext z; exact degenerateDescFactorial_succ lam z n
    rw [hfn]; exact ih.mul (continuous_id.sub continuous_const)

private lemma measurable_degenerateDescFactorial_arg (lam : ℝ) (n : ℕ) :
    Measurable fun z : ℝ ↦ degenerateDescFactorial lam z n :=
  (continuous_degenerateDescFactorial_arg lam n).measurable

private lemma identDistrib_add_of_indepFun {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X₁ X₂ Z₁ Z₂ : Ω → ℝ}
    (h₁ : X₁ ⟂ᵢ[μ] Z₁) (h₂ : X₂ ⟂ᵢ[μ] Z₂)
    (hX : ProbabilityTheory.IdentDistrib X₁ X₂ μ μ)
    (hZ : ProbabilityTheory.IdentDistrib Z₁ Z₂ μ μ) :
    ProbabilityTheory.IdentDistrib (fun ω ↦ X₁ ω + Z₁ ω) (fun ω ↦ X₂ ω + Z₂ ω) μ μ := by
  have hpair : ProbabilityTheory.IdentDistrib (fun ω ↦ (X₁ ω, Z₁ ω))
      (fun ω ↦ (X₂ ω, Z₂ ω)) μ μ :=
    { aemeasurable_fst := hX.aemeasurable_fst.prodMk hZ.aemeasurable_fst
      aemeasurable_snd := hX.aemeasurable_snd.prodMk hZ.aemeasurable_snd
      map_eq := by
        rw [h₁.map_prod_eq_prod_map_map hX.aemeasurable_fst hZ.aemeasurable_fst,
          h₂.map_prod_eq_prod_map_map hX.aemeasurable_snd hZ.aemeasurable_snd,
          hX.map_eq, hZ.map_eq] }
  exact hpair.comp measurable_add

private lemma identDistrib_sum_eq_iidPartialSum {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Y : Ω → ℝ} {Yseq : ℕ → Ω → ℝ}
    (h_indep : ProbabilityTheory.iIndepFun Yseq μ)
    (h_ident : ∀ j : ℕ, ProbabilityTheory.IdentDistrib (Yseq j) Y μ μ)
    (s : Finset ℕ) :
    ProbabilityTheory.IdentDistrib (fun ω ↦ ∑ j ∈ s, Yseq j ω)
      (iidPartialSum Yseq s.card) μ μ := by
  classical
  have hmeas : ∀ j : ℕ, AEMeasurable (Yseq j) μ := fun j ↦ (h_ident j).aemeasurable_fst
  induction s using Finset.induction_on with
  | empty =>
    have heq : (fun ω ↦ ∑ j ∈ (∅ : Finset ℕ), Yseq j ω) =
        iidPartialSum Yseq (∅ : Finset ℕ).card := by
      funext ω; simp [iidPartialSum_zero]
    rw [heq]
    exact ProbabilityTheory.IdentDistrib.refl measurable_const.aemeasurable
  | insert a s ha ih =>
    have hind1 : (fun ω ↦ ∑ j ∈ s, Yseq j ω) ⟂ᵢ[μ] Yseq a := by
      have h := h_indep.indepFun_finsetSum_of_notMem₀ hmeas ha
      rwa [show (∑ j ∈ s, Yseq j) = fun ω ↦ ∑ j ∈ s, Yseq j ω from by funext ω; simp] at h
    have hind2 : iidPartialSum Yseq s.card ⟂ᵢ[μ] Yseq s.card := by
      rw [iidPartialSum_eq_sum_fn]
      exact h_indep.indepFun_finsetSum_of_notMem₀ hmeas Finset.notMem_range_self
    have hadd := identDistrib_add_of_indepFun hind1 hind2 ih
      ((h_ident a).trans (h_ident s.card).symm)
    have hL : (fun ω ↦ ∑ j ∈ insert a s, Yseq j ω) =
        fun ω ↦ (∑ j ∈ s, Yseq j ω) + Yseq a ω := by
      funext ω; rw [Finset.sum_insert ha, add_comm]
    have hR : iidPartialSum Yseq (insert a s).card =
        fun ω ↦ iidPartialSum Yseq s.card ω + Yseq s.card ω := by
      funext ω; rw [Finset.card_insert_of_notMem ha, iidPartialSum_succ]
    rw [hL, hR]
    exact hadd

private lemma probDegExpSeries_const_mul_add {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} {Z : Ω → ℝ}
    (hZ : 0 ∈ interior (ProbabilityTheory.integrableExpSet Z μ)) (m lam r : ℝ) :
    probDegExpSeries 1 lam (fun ω ↦ m * Z ω + r) μ =
      probDegExpSeries m lam Z μ * PowerSeries.degExp lam r := by
  have hmZ : 0 ∈ interior (ProbabilityTheory.integrableExpSet (fun ω ↦ m * Z ω) μ) :=
    ProbabilityTheory.zero_mem_interior_integrableExpSet_const_mul hZ m
  have hint : ∀ k : ℕ, Integrable (fun ω ↦ degenerateDescFactorial lam (m * Z ω) k) μ :=
    fun k ↦ integrable_degenerateDescFactorial_of_zero_mem_interior hmZ lam k
  ext n
  rw [coeff_probDegExpSeries, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have hpt : (fun ω ↦ degenerateDescFactorial lam (1 * (m * Z ω + r)) n) =
      fun ω ↦ ∑ k ∈ Finset.range (n + 1),
        ((n.choose k : ℝ) * degenerateDescFactorial lam r (n - k)) *
          degenerateDescFactorial lam (m * Z ω) k := by
    funext ω
    rw [one_mul, degenerateDescFactorial_add]
    refine Finset.sum_congr rfl fun _ _ ↦ by ring
  have hint_term : ∀ k ∈ Finset.range (n + 1),
      Integrable (fun ω ↦ ((n.choose k : ℝ) * degenerateDescFactorial lam r (n - k)) *
        degenerateDescFactorial lam (m * Z ω) k) μ :=
    fun k _ ↦ (hint k).const_mul _
  rw [hpt, integral_finsetSum _ hint_term, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [integral_const_mul, coeff_probDegExpSeries, PowerSeries.coeff_degExp, Algebra.smul_def,
    eq_ratCast, Rat.cast_inv, Rat.cast_natCast]
  have hch := inv_factorial_mul_choose_real hkn
  linear_combination
    (∫ ω, degenerateDescFactorial lam (m * Z ω) k ∂μ) *
      degenerateDescFactorial lam r (n - k) * hch

private lemma sum_range_choose_real_eq (N l : ℕ) :
    ∑ k ∈ Finset.range (N + 1), (k.choose l : ℝ) = ((N + 1).choose (l + 1) : ℝ) := by
  induction N with
  | zero =>
    cases l with
    | zero => norm_num
    | succ l => simp [Nat.choose_eq_zero_of_lt]
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, Nat.choose_succ_succ (N + 1) l, Nat.cast_add]
    ring

private lemma iIndepFun_const_one {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] :
    ProbabilityTheory.iIndepFun (fun (_ : ℕ) (_ : Ω) ↦ (1 : ℝ)) μ := by
  classical
  rw [ProbabilityTheory.iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets _
  by_cases hmem : ∀ i ∈ S, (1 : ℝ) ∈ sets i
  · have hpre : ∀ i ∈ S, (fun _ : Ω ↦ (1 : ℝ)) ⁻¹' sets i = Set.univ := by
      intro i hi; ext ω; simp [hmem i hi]
    have hinter : (⋂ i ∈ S, (fun _ : Ω ↦ (1 : ℝ)) ⁻¹' sets i) = Set.univ := by
      ext ω
      simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_univ, iff_true]
      exact hmem
    rw [hinter, measure_univ, Finset.prod_eq_one]
    intro i hi; rw [hpre i hi, measure_univ]
  · simp only [not_forall] at hmem
    obtain ⟨i₀, hi₀, hnot⟩ := hmem
    have hinter : (⋂ i ∈ S, (fun _ : Ω ↦ (1 : ℝ)) ⁻¹' sets i) = ∅ := by
      ext ω
      simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
      exact fun h ↦ hnot (h i₀ hi₀)
    have hpre0 : (fun _ : Ω ↦ (1 : ℝ)) ⁻¹' sets i₀ = ∅ := by
      ext ω; simp [hnot]
    rw [hinter, measure_empty, Finset.prod_eq_zero hi₀]
    rw [hpre0, measure_empty]

end Helpers

/-! ### Section 1: Moment EGF of independent partial sums -/

section PartialSumEGF

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {Y : Ω → ℝ} {Yseq : ℕ → Ω → ℝ}

/-- If $Y$ has finite exponential moments in a neighborhood of $0$ and $(Y_j)$ are i.i.d.
copies of $Y$, then every partial sum $S_j = \sum_{i=0}^{j-1} Y_i$ satisfies
$0 \in \mathrm{int}(\mathcal{D}_{S_j, \mu})$. -/
theorem zero_mem_interior_integrableExpSet_iidPartialSum
    (hY : 0 ∈ interior (ProbabilityTheory.integrableExpSet Y μ))
    (h_indep : ProbabilityTheory.iIndepFun Yseq μ)
    (h_ident : ∀ j : ℕ, ProbabilityTheory.IdentDistrib (Yseq j) Y μ μ) (j : ℕ) :
    0 ∈ interior (ProbabilityTheory.integrableExpSet (iidPartialSum Yseq j) μ) := by
  have hYseq : ∀ i ∈ Finset.range j,
      0 ∈ interior (ProbabilityTheory.integrableExpSet (Yseq i) μ) := by
    intro i _
    rw [integrableExpSet_eq_of_identDistrib (h_ident i)]
    exact hY
  rw [iidPartialSum_eq_sum_fn]
  exact h_indep.zero_mem_interior_integrableExpSet_sum hYseq

/-- Affine shift persistence: $0 \in \mathrm{int}(\mathcal{D}_{m S_j + r, \mu})$ for all
$m, r \in \mathbb{R}$ and $j \in \mathbb{N}$. -/
theorem zero_mem_interior_integrableExpSet_mul_iidPartialSum_add
    (hY : 0 ∈ interior (ProbabilityTheory.integrableExpSet Y μ))
    (h_indep : ProbabilityTheory.iIndepFun Yseq μ)
    (h_ident : ∀ j : ℕ, ProbabilityTheory.IdentDistrib (Yseq j) Y μ μ)
    (m r : ℝ) (j : ℕ) :
    0 ∈ interior (ProbabilityTheory.integrableExpSet
      (fun ω ↦ m * iidPartialSum Yseq j ω + r) μ) :=
  ProbabilityTheory.zero_mem_interior_integrableExpSet_add_const
    (ProbabilityTheory.zero_mem_interior_integrableExpSet_const_mul
      (zero_mem_interior_integrableExpSet_iidPartialSum hY h_indep h_ident j) m) r

/-- Multiplicative formal degenerate-moment EGF for partial sums $S_j$ of i.i.d. copies of $Y$:
$e_\lambda^{m S_j}(X) = \left(\mathbb{E}[e_\lambda^{m Y}(X)]\right)^j$. -/
theorem probDegExpSeries_iidPartialSum
    (hY : 0 ∈ interior (ProbabilityTheory.integrableExpSet Y μ))
    (h_indep : ProbabilityTheory.iIndepFun Yseq μ)
    (h_ident : ∀ j : ℕ, ProbabilityTheory.IdentDistrib (Yseq j) Y μ μ)
    (m lam : ℝ) (j : ℕ) :
    probDegExpSeries m lam (iidPartialSum Yseq j) μ = probDegExpSeries m lam Y μ ^ j := by
  have hmeas : ∀ i : ℕ, AEMeasurable (Yseq i) μ := fun i ↦ (h_ident i).aemeasurable_fst
  have hmY : 0 ∈ interior (ProbabilityTheory.integrableExpSet (fun ω ↦ m * Y ω) μ) :=
    ProbabilityTheory.zero_mem_interior_integrableExpSet_const_mul hY m
  induction j with
  | zero =>
    have h0 : iidPartialSum Yseq 0 = fun _ ↦ (0 : ℝ) := by
      funext ω; exact iidPartialSum_zero Yseq ω
    rw [h0, probDegExpSeries_const m lam 0 μ, mul_zero, PowerSeries.degExp_zero_right, pow_zero]
  | succ j ih =>
    have hSj : 0 ∈ interior (ProbabilityTheory.integrableExpSet
        (fun ω ↦ m * iidPartialSum Yseq j ω) μ) :=
      ProbabilityTheory.zero_mem_interior_integrableExpSet_const_mul
        (zero_mem_interior_integrableExpSet_iidPartialSum hY h_indep h_ident j) m
    have hYj : 0 ∈ interior (ProbabilityTheory.integrableExpSet (fun ω ↦ m * Yseq j ω) μ) := by
      rw [integrableExpSet_eq_of_identDistrib ((h_ident j).const_mul m)]
      exact hmY
    have hind : iidPartialSum Yseq j ⟂ᵢ[μ] Yseq j := by
      rw [iidPartialSum_eq_sum_fn]
      exact h_indep.indepFun_finsetSum_of_notMem₀ hmeas Finset.notMem_range_self
    rw [pow_succ, ← ih]
    ext n
    rw [coeff_probDegExpSeries, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    have hpt : (fun ω ↦ degenerateDescFactorial lam (m * iidPartialSum Yseq (j + 1) ω) n) =
        fun ω ↦ ∑ k ∈ Finset.range (n + 1),
          (n.choose k : ℝ) * (degenerateDescFactorial lam (m * iidPartialSum Yseq j ω) k *
            degenerateDescFactorial lam (m * Yseq j ω) (n - k)) := by
      funext ω
      rw [iidPartialSum_succ, mul_add, degenerateDescFactorial_add]
      refine Finset.sum_congr rfl fun _ _ ↦ by ring
    have hint_Sj : ∀ k : ℕ,
        Integrable (fun ω ↦ degenerateDescFactorial lam (m * iidPartialSum Yseq j ω) k) μ :=
      fun k ↦ integrable_degenerateDescFactorial_of_zero_mem_interior hSj lam k
    have hint_Yj : ∀ k : ℕ,
        Integrable (fun ω ↦ degenerateDescFactorial lam (m * Yseq j ω) k) μ :=
      fun k ↦ integrable_degenerateDescFactorial_of_zero_mem_interior hYj lam k
    have hind_fac : ∀ k : ℕ,
        (fun ω ↦ degenerateDescFactorial lam (m * iidPartialSum Yseq j ω) k) ⟂ᵢ[μ]
          (fun ω ↦ degenerateDescFactorial lam (m * Yseq j ω) (n - k)) := fun k ↦ by
      have hm1 : Measurable fun z : ℝ ↦ degenerateDescFactorial lam (m * z) k :=
        (measurable_degenerateDescFactorial_arg lam k).comp (measurable_const_mul m)
      have hm2 : Measurable fun z : ℝ ↦ degenerateDescFactorial lam (m * z) (n - k) :=
        (measurable_degenerateDescFactorial_arg lam (n - k)).comp (measurable_const_mul m)
      exact hind.comp hm1 hm2
    have hint_prod : ∀ k ∈ Finset.range (n + 1),
        Integrable (fun ω ↦ (n.choose k : ℝ) *
          (degenerateDescFactorial lam (m * iidPartialSum Yseq j ω) k *
            degenerateDescFactorial lam (m * Yseq j ω) (n - k))) μ := fun k _ ↦
      ((hind_fac k).integrable_mul (hint_Sj k) (hint_Yj (n - k))).const_mul _
    rw [hpt, integral_finsetSum _ hint_prod, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [integral_const_mul,
      (hind_fac k).integral_fun_mul_eq_mul_integral
        (hint_Sj k).aestronglyMeasurable (hint_Yj (n - k)).aestronglyMeasurable]
    have hid_eq : ∫ ω, degenerateDescFactorial lam (m * Yseq j ω) (n - k) ∂μ =
        ∫ ω, degenerateDescFactorial lam (m * Y ω) (n - k) ∂μ :=
      (((h_ident j).const_mul m).comp
        (measurable_degenerateDescFactorial_arg lam (n - k))).integral_eq
    rw [hid_eq, coeff_probDegExpSeries, coeff_probDegExpSeries]
    have hch := inv_factorial_mul_choose_real hkn
    linear_combination
      (∫ ω, degenerateDescFactorial lam (m * iidPartialSum Yseq j ω) k ∂μ) *
        (∫ ω, degenerateDescFactorial lam (m * Y ω) (n - k) ∂μ) * hch

/-- Affine multiplicative formal EGF identity for partial sums $S_j$ of i.i.d. copies of $Y$:
$e_\lambda^{m S_j + r}(X) = \left(\mathbb{E}[e_\lambda^{m Y}(X)]\right)^j e_\lambda^r(X)$. -/
theorem probDegExpSeries_iidPartialSum_add
    (hY : 0 ∈ interior (ProbabilityTheory.integrableExpSet Y μ))
    (h_indep : ProbabilityTheory.iIndepFun Yseq μ)
    (h_ident : ∀ j : ℕ, ProbabilityTheory.IdentDistrib (Yseq j) Y μ μ)
    (m lam r : ℝ) (j : ℕ) :
    probDegExpSeries 1 lam (fun ω ↦ m * iidPartialSum Yseq j ω + r) μ =
      probDegExpSeries m lam Y μ ^ j * PowerSeries.degExp lam r := by
  rw [probDegExpSeries_const_mul_add
      (zero_mem_interior_integrableExpSet_iidPartialSum hY h_indep h_ident j) m lam r,
    probDegExpSeries_iidPartialSum hY h_indep h_ident m lam j]

end PartialSumEGF

/-! ### Section 2: Alternating-sum expectations for Whitney and r-Whitney numbers -/

section AlternatingSum

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {Y : Ω → ℝ} {Yseq : ℕ → Ω → ℝ}

/-- Alternating-sum expectation formula for the probabilistic degenerate $r$-Whitney numbers of
the second kind $W_{m,\lambda}^{(Y,r)}(n,k)$ ($m \neq 0$, all $r \in \mathbb{R}$, $n, k \in
\mathbb{N}$). -/
theorem probDegRWhitney_eq_alternating_sum {m : ℝ} (hm : m ≠ 0)
    (hY : 0 ∈ interior (ProbabilityTheory.integrableExpSet Y μ))
    (h_indep : ProbabilityTheory.iIndepFun Yseq μ)
    (h_ident : ∀ j : ℕ, ProbabilityTheory.IdentDistrib (Yseq j) Y μ μ)
    (lam r : ℝ) (n k : ℕ) :
    probDegRWhitney m lam Y μ r n k =
      1 / (m ^ k * (k.factorial : ℝ)) *
        ∑ j ∈ Finset.range (k + 1),
          (k.choose j : ℝ) * (-1 : ℝ) ^ (k - j) *
            ∫ ω, degenerateDescFactorial lam (m * iidPartialSum Yseq j ω + r) n ∂μ := by
  let u : ℝ⟦X⟧ := probDegExpSeries m lam Y μ - 1
  have hu1 : u = PowerSeries.C m * (m⁻¹ • u) := by
    rw [← PowerSeries.smul_eq_C_mul, smul_smul, mul_inv_cancel₀ hm, one_smul]
  have hu2 : u ^ k = (m ^ k) • (m⁻¹ • u) ^ k := by
    calc u ^ k = (PowerSeries.C m * (m⁻¹ • u)) ^ k := congrArg (· ^ k) hu1
      _ = PowerSeries.C (m ^ k) * (m⁻¹ • u) ^ k := by rw [mul_pow, ← map_pow]
      _ = (m ^ k) • (m⁻¹ • u) ^ k := (PowerSeries.smul_eq_C_mul _ _).symm
  have hk0 : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hm0 : m ^ k ≠ 0 := pow_ne_zero k hm
  have hn0 : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hser : (m ^ k * (k.factorial : ℝ)) • probDegRWhitneySeries m lam Y μ r k =
      u ^ k * PowerSeries.degExp lam r := by
    rw [probDegRWhitneySeries_def]
    change (m ^ k * (k.factorial : ℝ)) • ((k.factorial : ℝ)⁻¹ •
      ((m⁻¹ • u) ^ k * PowerSeries.degExp lam r)) = u ^ k * PowerSeries.degExp lam r
    rw [smul_smul, mul_assoc, mul_inv_cancel₀ hk0, mul_one, ← smul_mul_assoc, ← hu2]
  have hexp : u ^ k * PowerSeries.degExp lam r =
      ∑ j ∈ Finset.range (k + 1), ((k.choose j : ℝ) * (-1 : ℝ) ^ (k - j)) •
        probDegExpSeries 1 lam (fun ω ↦ m * iidPartialSum Yseq j ω + r) μ := by
    have hpow : u ^ k = ∑ j ∈ Finset.range (k + 1),
        ((k.choose j : ℝ) * (-1 : ℝ) ^ (k - j)) • probDegExpSeries m lam Y μ ^ j := by
      dsimp only [u]
      rw [sub_eq_add_neg, add_pow]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      calc probDegExpSeries m lam Y μ ^ j * (-1 : ℝ⟦X⟧) ^ (k - j) * (k.choose j : ℝ⟦X⟧)
          = ((-1 : ℝ⟦X⟧) ^ (k - j) * (k.choose j : ℝ⟦X⟧)) * probDegExpSeries m lam Y μ ^ j := by
            ring
        _ = PowerSeries.C ((k.choose j : ℝ) * (-1 : ℝ) ^ (k - j)) *
              probDegExpSeries m lam Y μ ^ j := by
            simp [mul_comm]
        _ = ((k.choose j : ℝ) * (-1 : ℝ) ^ (k - j)) • probDegExpSeries m lam Y μ ^ j :=
            (PowerSeries.smul_eq_C_mul _ _).symm
    rw [hpow, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [smul_mul_assoc, probDegExpSeries_iidPartialSum_add hY h_indep h_ident m lam r j]
  have hcoeff := congrArg (fun p : ℝ⟦X⟧ ↦ (n.factorial : ℝ) * PowerSeries.coeff n p)
    (hser.trans hexp)
  simp only [PowerSeries.coeff_smul, coeff_probDegRWhitneySeries, smul_eq_mul, map_sum,
    coeff_probDegExpSeries] at hcoeff
  have hmul_eq : (m ^ k * (k.factorial : ℝ)) * probDegRWhitney m lam Y μ r n k =
      ∑ j ∈ Finset.range (k + 1),
        (k.choose j : ℝ) * (-1 : ℝ) ^ (k - j) *
          ∫ ω, degenerateDescFactorial lam (m * iidPartialSum Yseq j ω + r) n ∂μ := by
    calc (m ^ k * (k.factorial : ℝ)) * probDegRWhitney m lam Y μ r n k
        = (n.factorial : ℝ) *
            ((m ^ k * (k.factorial : ℝ)) * ((n.factorial : ℝ)⁻¹ *
              probDegRWhitney m lam Y μ r n k)) := by
          field_simp [hn0]
      _ = (n.factorial : ℝ) * ∑ j ∈ Finset.range (k + 1),
            (k.choose j : ℝ) * (-1 : ℝ) ^ (k - j) * ((n.factorial : ℝ)⁻¹ *
              ∫ ω, degenerateDescFactorial lam (1 * (m * iidPartialSum Yseq j ω + r)) n ∂μ) :=
          hcoeff
      _ = ∑ j ∈ Finset.range (k + 1),
            (k.choose j : ℝ) * (-1 : ℝ) ^ (k - j) *
              ∫ ω, degenerateDescFactorial lam (m * iidPartialSum Yseq j ω + r) n ∂μ := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp_rw [one_mul]
          field_simp [hn0]
  rw [← hmul_eq]
  field_simp [hm0, hk0]

/-- Alternating-sum expectation formula for the probabilistic degenerate Whitney numbers of the
second kind $W_{m,\lambda}^Y(n,k)$ ($m \neq 0$, all $n, k \in \mathbb{N}$). -/
theorem probDegWhitney_eq_alternating_sum {m : ℝ} (hm : m ≠ 0)
    (hY : 0 ∈ interior (ProbabilityTheory.integrableExpSet Y μ))
    (h_indep : ProbabilityTheory.iIndepFun Yseq μ)
    (h_ident : ∀ j : ℕ, ProbabilityTheory.IdentDistrib (Yseq j) Y μ μ)
    (lam : ℝ) (n k : ℕ) :
    probDegWhitney m lam Y μ n k =
      1 / (m ^ k * (k.factorial : ℝ)) *
        ∑ j ∈ Finset.range (k + 1),
          (k.choose j : ℝ) * (-1 : ℝ) ^ (k - j) *
            ∫ ω, degenerateDescFactorial lam (m * iidPartialSum Yseq j ω + 1) n ∂μ := by
  rw [probDegWhitney_def]
  exact probDegRWhitney_eq_alternating_sum hm hY h_indep h_ident lam 1 n k

/-- Concrete counterexample on genuine probability carriers demonstrating that replacing the
order subscript $n$ by $m$ in the alternating-sum expectation formula for $W_{m,\lambda}^Y(n,k)$
fails under all standing and local hypotheses ($m = 2$, $\lambda = 1 \neq 0$, $n = 1$, $k = 1$,
deterministic $Y = 1$ on `Unit`): the true value is $1$, whereas the $m$-subscripted RHS is $3$.
-/
theorem exists_counterexample_thm_2_1_printed_subscript :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω)
      (Y : Ω → ℝ) (Yseq : ℕ → Ω → ℝ) (m_nat n k : ℕ) (lam : ℝ),
      IsProbabilityMeasure μ ∧ 2 ≤ m_nat ∧ lam ≠ 0 ∧
        0 ∈ interior (ProbabilityTheory.integrableExpSet Y μ) ∧
        ProbabilityTheory.iIndepFun Yseq μ ∧
        (∀ j : ℕ, ProbabilityTheory.IdentDistrib (Yseq j) Y μ μ) ∧
        k ≤ n ∧
        probDegWhitney (m_nat : ℝ) lam Y μ n k = 1 ∧
        (1 / ((m_nat : ℝ) ^ k * (k.factorial : ℝ)) *
          ∑ j ∈ Finset.range (k + 1),
            (k.choose j : ℝ) * (-1 : ℝ) ^ (k - j) *
              ∫ ω, degenerateDescFactorial lam
                ((m_nat : ℝ) * iidPartialSum Yseq j ω + 1) m_nat ∂μ = 3) ∧
        probDegWhitney (m_nat : ℝ) lam Y μ n k ≠
          1 / ((m_nat : ℝ) ^ k * (k.factorial : ℝ)) *
            ∑ j ∈ Finset.range (k + 1),
              (k.choose j : ℝ) * (-1 : ℝ) ^ (k - j) *
                ∫ ω, degenerateDescFactorial lam
                  ((m_nat : ℝ) * iidPartialSum Yseq j ω + 1) m_nat ∂μ := by
  let Ω : Type := Unit
  let μ : Measure Ω := Measure.dirac ()
  let Y : Ω → ℝ := fun _ ↦ 1
  let Yseq : ℕ → Ω → ℝ := fun _ _ ↦ 1
  have hprob : IsProbabilityMeasure μ := inferInstance
  have hY : 0 ∈ interior (ProbabilityTheory.integrableExpSet Y μ) := by
    simp [Y, μ, ProbabilityTheory.integrableExpSet]
  have hind : ProbabilityTheory.iIndepFun Yseq μ := iIndepFun_const_one
  have hid : ∀ j : ℕ, ProbabilityTheory.IdentDistrib (Yseq j) Y μ μ :=
    fun _ ↦ ProbabilityTheory.IdentDistrib.refl measurable_const.aemeasurable
  have hS0 : ∀ ω : Ω, iidPartialSum Yseq 0 ω = 0 := fun ω ↦ by
    cases ω; exact iidPartialSum_zero Yseq ()
  have hS1 : ∀ ω : Ω, iidPartialSum Yseq 1 ω = 1 := fun ω ↦ by
    cases ω; rw [iidPartialSum_succ, iidPartialSum_zero, zero_add]
  have htrue : probDegWhitney ((2 : ℕ) : ℝ) 1 Y μ 1 1 = 1 := by
    rw [Nat.cast_ofNat, probDegWhitney_eq_alternating_sum (by norm_num) hY hind hid 1 1 1]
    simp only [pow_one, Nat.factorial_one, Nat.cast_one, mul_one,
      Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.choose_zero_right,
      Nat.choose_self, tsub_zero, tsub_self, pow_zero, hS0, hS1,
      degenerateDescFactorial_one]
    dsimp only [μ]
    simp only [integral_dirac]
    norm_num
  have hprinted :
      1 / (((2 : ℕ) : ℝ) ^ 1 * ((1 : ℕ).factorial : ℝ)) *
        ∑ j ∈ Finset.range (1 + 1),
          ((1 : ℕ).choose j : ℝ) * (-1 : ℝ) ^ (1 - j) *
            ∫ ω, degenerateDescFactorial 1
              (((2 : ℕ) : ℝ) * iidPartialSum Yseq j ω + 1) 2 ∂μ = 3 := by
    simp only [Nat.cast_ofNat, pow_one, Nat.factorial_one, Nat.cast_one, mul_one,
      Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.choose_zero_right,
      Nat.choose_self, tsub_zero, tsub_self, pow_zero, hS0, hS1]
    dsimp only [μ]
    simp only [integral_dirac, degenerateDescFactorial_succ, degenerateDescFactorial_zero]
    norm_num
  refine ⟨Ω, inferInstance, μ, Y, Yseq, 2, 1, 1, 1, hprob, le_rfl, one_ne_zero, hY, hind, hid,
    le_rfl, htrue, hprinted, ?_⟩
  rw [htrue, hprinted]
  norm_num

end AlternatingSum

/-! ### Section 2: Forward difference identities -/

section ForwardDifferences

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {Y : Ω → ℝ} {Yseq : ℕ → Ω → ℝ}

/-- Action of the iterated forward-difference operator $\Delta_{m y_1, \dots, m y_k}$ on the
real degenerate exponential $z \mapsto e_\lambda^z(t)$ whenever $1 + \lambda t > 0$. -/
theorem iteratedFwdDiff_degenerateExp (ys : List ℝ) (m lam x t : ℝ) (hpos : 0 < 1 + lam * t) :
    iteratedFwdDiff (ys.map (m * ·)) (fun z ↦ Real.degenerateExp lam z t) x =
      (ys.map fun y ↦ Real.degenerateExp lam (m * y) t - 1).prod * Real.degenerateExp lam x t := by
  induction ys generalizing x with
  | nil => simp [iteratedFwdDiff_nil]
  | cons y ys ih =>
    rw [List.map_cons, iteratedFwdDiff_cons, fwdDiff_def, ih (x + m * y), ih x,
      Real.degenerateExp_add x (m * y) t hpos, List.map_cons, List.prod_cons]
    ring

/-- Subset expansion of the iterated forward-difference operator $\Delta_{v_0, \dots, v_{k-1}} f$:
$\Delta_{v_0, \dots, v_{k-1}} f(x) = \sum_{s \subseteq \{0, \dots, k-1\}} (-1)^{k - |s|}
f(x + \sum_{i \in s} v_i)$. -/
theorem iteratedFwdDiff_ofFn {k : ℕ} (v : Fin k → ℝ) (f : ℝ → ℝ) (x : ℝ) :
    iteratedFwdDiff (List.ofFn v) f x =
      ∑ s ∈ (Finset.univ : Finset (Fin k)).powerset,
        (-1 : ℝ) ^ (k - s.card) * f (x + ∑ i ∈ s, v i) := by
  classical
  induction k generalizing x with
  | zero =>
    simp [List.ofFn_zero, iteratedFwdDiff_nil]
  | succ k ih =>
    rw [List.ofFn_succ, iteratedFwdDiff_cons, fwdDiff_def, ih (fun i ↦ v i.succ) (x + v 0),
      ih (fun i ↦ v i.succ) x]
    let P : Finset (Finset (Fin (k + 1))) := (Finset.univ : Finset (Fin (k + 1))).powerset
    rw [← Finset.sum_filter_add_sum_filter_not P (fun s ↦ (0 : Fin (k + 1)) ∈ s)]
    have hpos :
        ∑ s ∈ P.filter (fun s ↦ (0 : Fin (k + 1)) ∈ s),
            (-1 : ℝ) ^ (k + 1 - s.card) * f (x + ∑ i ∈ s, v i) =
          ∑ s ∈ (Finset.univ : Finset (Fin k)).powerset,
            (-1 : ℝ) ^ (k - s.card) * f (x + v 0 + ∑ i ∈ s, v i.succ) := by
      refine Finset.sum_bij
        (fun t _ ↦ t.preimage Fin.succ (Fin.succ_injective (n := k)).injOn)
        (fun _ _ ↦ Finset.mem_powerset.mpr (Finset.subset_univ _)) ?_ ?_ ?_
      · intro t₁ ht₁ t₂ ht₂ hpre
        have h01 : (0 : Fin (k + 1)) ∈ t₁ := (Finset.mem_filter.mp ht₁).2
        have h02 : (0 : Fin (k + 1)) ∈ t₂ := (Finset.mem_filter.mp ht₂).2
        ext i
        cases i using Fin.cases with
        | zero => simp [h01, h02]
        | succ j =>
          have := Finset.ext_iff.mp hpre j
          simpa using this
      · intro s _
        refine ⟨insert 0 (s.map (Fin.succEmb k)), Finset.mem_filter.mpr
          ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), Finset.mem_insert_self _ _⟩, ?_⟩
        ext j
        simp [Fin.succ_ne_zero]
      · intro t ht
        have h0t : (0 : Fin (k + 1)) ∈ t := (Finset.mem_filter.mp ht).2
        let s := t.preimage Fin.succ (Fin.succ_injective (n := k)).injOn
        have hts : t = insert 0 (s.map (Fin.succEmb k)) := by
          ext i
          cases i using Fin.cases with
          | zero => simp [h0t]
          | succ j => simp [s, Fin.succ_ne_zero]
        have h0s : (0 : Fin (k + 1)) ∉ s.map (Fin.succEmb k) := by simp
        have hcard : t.card = s.card + 1 := by
          rw [hts, Finset.card_insert_of_notMem h0s, Finset.card_map]
        have hsum : ∑ i ∈ t, v i = v 0 + ∑ j ∈ s, v j.succ := by
          rw [hts, Finset.sum_insert h0s, Finset.sum_map]
          rfl
        rw [hcard, hsum, show k + 1 - (s.card + 1) = k - s.card by omega, add_assoc]
    have hneg :
        ∑ s ∈ P.filter (fun s ↦ (0 : Fin (k + 1)) ∉ s),
            (-1 : ℝ) ^ (k + 1 - s.card) * f (x + ∑ i ∈ s, v i) =
          -∑ s ∈ (Finset.univ : Finset (Fin k)).powerset,
            (-1 : ℝ) ^ (k - s.card) * f (x + ∑ i ∈ s, v i.succ) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_bij
        (fun t _ ↦ t.preimage Fin.succ (Fin.succ_injective (n := k)).injOn)
        (fun _ _ ↦ Finset.mem_powerset.mpr (Finset.subset_univ _)) ?_ ?_ ?_
      · intro t₁ ht₁ t₂ ht₂ hpre
        have h01 : (0 : Fin (k + 1)) ∉ t₁ := (Finset.mem_filter.mp ht₁).2
        have h02 : (0 : Fin (k + 1)) ∉ t₂ := (Finset.mem_filter.mp ht₂).2
        ext i
        cases i using Fin.cases with
        | zero => simp [h01, h02]
        | succ j =>
          have := Finset.ext_iff.mp hpre j
          simpa using this
      · intro s _
        refine ⟨s.map (Fin.succEmb k), Finset.mem_filter.mpr
          ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), by simp⟩, ?_⟩
        ext j; simp
      · intro t ht
        have h0t : (0 : Fin (k + 1)) ∉ t := (Finset.mem_filter.mp ht).2
        let s := t.preimage Fin.succ (Fin.succ_injective (n := k)).injOn
        have hts : t = s.map (Fin.succEmb k) := by
          ext i
          cases i using Fin.cases with
          | zero => simp [h0t]
          | succ j => simp [s]
        have hle : s.card ≤ k := by simpa using Finset.card_le_univ s
        have hcard : t.card = s.card := by rw [hts, Finset.card_map]
        have hsum : ∑ i ∈ t, v i = ∑ j ∈ s, v j.succ := by
          rw [hts, Finset.sum_map]; rfl
        rw [hcard, hsum, show k + 1 - s.card = (k - s.card) + 1 by omega, pow_succ]
        ring
    rw [hpos, hneg, sub_eq_add_neg]

/-- Expectation of the iterated forward difference along i.i.d. increments $(m Y_0, \dots,
m Y_{k-1})$ for any measurable function $f : \mathbb{R} \to \mathbb{R}$ whose shifted finite
sums are $\mu$-integrable. -/
theorem integral_iteratedFwdDiff_eq_alternating_sum
    (h_indep : ProbabilityTheory.iIndepFun Yseq μ)
    (h_ident : ∀ j : ℕ, ProbabilityTheory.IdentDistrib (Yseq j) Y μ μ)
    (m x : ℝ) (k : ℕ) {f : ℝ → ℝ} (hf_meas : Measurable f)
    (hf_int : ∀ s : Finset ℕ, Integrable (fun ω ↦ f (x + m * ∑ j ∈ s, Yseq j ω)) μ) :
    ∫ ω, iteratedFwdDiff (List.ofFn fun i : Fin k ↦ m * Yseq i.1 ω) f x ∂μ =
      ∑ l ∈ Finset.range (k + 1),
        (k.choose l : ℝ) * (-1 : ℝ) ^ (k - l) *
          ∫ ω, f (x + m * iidPartialSum Yseq l ω) ∂μ := by
  classical
  have hpt : (fun ω ↦ iteratedFwdDiff (List.ofFn fun i : Fin k ↦ m * Yseq i.1 ω) f x) =
      fun ω ↦ ∑ s ∈ (Finset.univ : Finset (Fin k)).powerset,
        (-1 : ℝ) ^ (k - s.card) * f (x + m * ∑ j ∈ s.map Fin.valEmbedding, Yseq j ω) := by
    funext ω
    rw [iteratedFwdDiff_ofFn]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Finset.sum_map, Finset.mul_sum]
    rfl
  have hint_s : ∀ s ∈ (Finset.univ : Finset (Fin k)).powerset,
      Integrable (fun ω ↦ (-1 : ℝ) ^ (k - s.card) *
        f (x + m * ∑ j ∈ s.map Fin.valEmbedding, Yseq j ω)) μ :=
    fun s _ ↦ (hf_int (s.map Fin.valEmbedding)).const_mul _
  rw [hpt, integral_finsetSum _ hint_s]
  have heq_int :
      ∑ s ∈ (Finset.univ : Finset (Fin k)).powerset,
          ∫ ω, (-1 : ℝ) ^ (k - s.card) *
            f (x + m * ∑ j ∈ s.map Fin.valEmbedding, Yseq j ω) ∂μ =
        ∑ s ∈ (Finset.univ : Finset (Fin k)).powerset,
          (-1 : ℝ) ^ (k - s.card) * ∫ ω, f (x + m * iidPartialSum Yseq s.card ω) ∂μ := by
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [integral_const_mul]
    congr 1
    have hid := (((identDistrib_sum_eq_iidPartialSum h_indep h_ident
      (s.map Fin.valEmbedding)).const_mul m).const_add x).comp hf_meas
    simpa [Finset.card_map, add_comm] using hid.integral_eq
  rw [heq_int]
  have hmap : ∀ s ∈ (Finset.univ : Finset (Fin k)).powerset,
      s.card ∈ Finset.range (k + 1) := by
    intro s _
    rw [Finset.mem_range]
    have hle : s.card ≤ k := by simpa using Finset.card_le_univ s
    omega
  rw [← Finset.sum_fiberwise_of_maps_to hmap]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have hconst :
      ∑ s ∈ ((Finset.univ : Finset (Fin k)).powerset).filter (fun s ↦ s.card = l),
          (-1 : ℝ) ^ (k - s.card) * ∫ ω, f (x + m * iidPartialSum Yseq s.card ω) ∂μ =
        ∑ _s ∈ (Finset.univ : Finset (Fin k)).powersetCard l,
          (-1 : ℝ) ^ (k - l) * ∫ ω, f (x + m * iidPartialSum Yseq l ω) ∂μ := by
    rw [Finset.powersetCard_eq_filter]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    rw [(Finset.mem_filter.mp hs).2]
  rw [hconst, Finset.sum_const, Finset.card_powersetCard, Finset.card_fin, nsmul_eq_mul]
  ring

/-- Expectation of the iterated forward difference applied to $(x)_{n,\lambda}$ at $x = 1$. -/
theorem integral_iteratedFwdDiff_degenerateDescFactorial
    (hY : 0 ∈ interior (ProbabilityTheory.integrableExpSet Y μ))
    (h_indep : ProbabilityTheory.iIndepFun Yseq μ)
    (h_ident : ∀ j : ℕ, ProbabilityTheory.IdentDistrib (Yseq j) Y μ μ)
    (m lam : ℝ) (n k : ℕ) :
    ∫ ω, iteratedFwdDiff (List.ofFn fun i : Fin k ↦ m * Yseq i.1 ω)
        (fun z ↦ degenerateDescFactorial lam z n) 1 ∂μ =
      ∑ l ∈ Finset.range (k + 1),
        (k.choose l : ℝ) * (-1 : ℝ) ^ (k - l) *
          ∫ ω, degenerateDescFactorial lam (m * iidPartialSum Yseq l ω + 1) n ∂μ := by
  have hint : ∀ s : Finset ℕ, Integrable (fun ω ↦
      degenerateDescFactorial lam (1 + m * ∑ j ∈ s, Yseq j ω) n) μ := by
    intro s
    have hYs : ∀ i ∈ s, 0 ∈ interior (ProbabilityTheory.integrableExpSet (Yseq i) μ) := by
      intro i _
      rw [integrableExpSet_eq_of_identDistrib (h_ident i)]
      exact hY
    have hsum : 0 ∈ interior (ProbabilityTheory.integrableExpSet
        (fun ω ↦ ∑ j ∈ s, Yseq j ω) μ) := by
      have heq : (fun ω ↦ ∑ j ∈ s, Yseq j ω) = ∑ j ∈ s, Yseq j := by
        funext ω; simp
      rw [heq]
      exact h_indep.zero_mem_interior_integrableExpSet_sum hYs
    have haff : 0 ∈ interior (ProbabilityTheory.integrableExpSet
        (fun ω ↦ 1 + m * ∑ j ∈ s, Yseq j ω) μ) := by
      have heq : (fun ω ↦ 1 + m * ∑ j ∈ s, Yseq j ω) =
          fun ω ↦ m * (∑ j ∈ s, Yseq j ω) + 1 := by
        funext ω; ring
      rw [heq]
      exact ProbabilityTheory.zero_mem_interior_integrableExpSet_add_const
        (ProbabilityTheory.zero_mem_interior_integrableExpSet_const_mul hsum m) 1
    exact integrable_degenerateDescFactorial_of_zero_mem_interior haff lam n
  rw [integral_iteratedFwdDiff_eq_alternating_sum h_indep h_ident m 1 k
    (measurable_degenerateDescFactorial_arg lam n) hint]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  simp_rw [add_comm (1 : ℝ) (m * iidPartialSum Yseq l _)]

/-- Forward-difference expectation representation of $W_{m,\lambda}^Y(n,k)$ ($m \neq 0$, all
$n, k \in \mathbb{N}$). -/
theorem inv_factorial_mul_pow_integral_iteratedFwdDiff_eq_probDegWhitney {m : ℝ} (hm : m ≠ 0)
    (hY : 0 ∈ interior (ProbabilityTheory.integrableExpSet Y μ))
    (h_indep : ProbabilityTheory.iIndepFun Yseq μ)
    (h_ident : ∀ j : ℕ, ProbabilityTheory.IdentDistrib (Yseq j) Y μ μ)
    (lam : ℝ) (n k : ℕ) :
    1 / ((k.factorial : ℝ) * m ^ k) *
        ∫ ω, iteratedFwdDiff (List.ofFn fun i : Fin k ↦ m * Yseq i.1 ω)
          (fun z ↦ degenerateDescFactorial lam z n) 1 ∂μ =
      probDegWhitney m lam Y μ n k := by
  rw [integral_iteratedFwdDiff_degenerateDescFactorial hY h_indep h_ident m lam n k,
    probDegWhitney_eq_alternating_sum hm hY h_indep h_ident lam n k, mul_comm (k.factorial : ℝ)]

end ForwardDifferences

/-! ### Section 2: Degenerate Stirling expansion of Whitney numbers -/

section DegenerateStirlingExpansion

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {Y : Ω → ℝ} {Yseq : ℕ → Ω → ℝ}

/-- Degenerate Stirling expansion of $W_{m,\lambda}^Y(n,k)$ in terms of
`degenerateStirlingSecond` and falling-factorial expectations ($m \neq 0$, all
$n, k \in \mathbb{N}$). -/
theorem probDegWhitney_eq_sum_degenerateStirlingSecond {m : ℝ} (hm : m ≠ 0)
    (hY : 0 ∈ interior (ProbabilityTheory.integrableExpSet Y μ))
    (h_indep : ProbabilityTheory.iIndepFun Yseq μ)
    (h_ident : ∀ j : ℕ, ProbabilityTheory.IdentDistrib (Yseq j) Y μ μ)
    (lam : ℝ) (n k : ℕ) :
    probDegWhitney m lam Y μ n k =
      1 / (m ^ k * (k.factorial : ℝ)) *
        ∑ j ∈ Finset.range (n + 1), degenerateStirlingSecond lam n j *
          ∑ l ∈ Finset.range (k + 1),
            (k.choose l : ℝ) * (-1 : ℝ) ^ (k - l) *
              ∫ ω, (descPochhammer ℝ j).eval (m * iidPartialSum Yseq l ω + 1) ∂μ := by
  rw [probDegWhitney_eq_alternating_sum hm hY h_indep h_ident lam n k]
  congr 1
  have hint_desc : ∀ l : ℕ, ∀ j : ℕ,
      Integrable (fun ω ↦ degenerateStirlingSecond lam n j *
        (descPochhammer ℝ j).eval (m * iidPartialSum Yseq l ω + 1)) μ := by
    intro l j
    have haff := zero_mem_interior_integrableExpSet_mul_iidPartialSum_add hY h_indep h_ident m 1 l
    have heq : (fun ω ↦ (descPochhammer ℝ j).eval (m * iidPartialSum Yseq l ω + 1)) =
        fun ω ↦ degenerateDescFactorial 1 (m * iidPartialSum Yseq l ω + 1) j := by
      funext ω; exact (degenerateDescFactorial_one_left _ j).symm
    exact (heq ▸ integrable_degenerateDescFactorial_of_zero_mem_interior haff 1 j).const_mul _
  have hinner : ∀ l ∈ Finset.range (k + 1),
      (k.choose l : ℝ) * (-1 : ℝ) ^ (k - l) *
          ∫ ω, degenerateDescFactorial lam (m * iidPartialSum Yseq l ω + 1) n ∂μ =
        ∑ j ∈ Finset.range (n + 1), degenerateStirlingSecond lam n j *
          ((k.choose l : ℝ) * (-1 : ℝ) ^ (k - l) *
            ∫ ω, (descPochhammer ℝ j).eval (m * iidPartialSum Yseq l ω + 1) ∂μ) := by
    intro l _
    have hpt : (fun ω ↦ degenerateDescFactorial lam (m * iidPartialSum Yseq l ω + 1) n) =
        fun ω ↦ ∑ j ∈ Finset.range (n + 1), degenerateStirlingSecond lam n j *
          (descPochhammer ℝ j).eval (m * iidPartialSum Yseq l ω + 1) := by
      funext ω; exact degenerateDescFactorial_eq_sum_degenerateStirlingSecond lam _ n
    rw [hpt, integral_finsetSum _ (fun j _ ↦ hint_desc l j), Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_const_mul]; ring
  rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.mul_sum]

end DegenerateStirlingExpansion

/-! ### Section 2: Binomial inversion and partial-sum identities -/

section BinomialInversion

private lemma sum_range_neg_one_pow_mul_choose_mul_choose (k m : ℕ) :
    ∑ l ∈ Finset.range (k + 1),
        (-1 : ℝ) ^ (k - l) * (k.choose l : ℝ) * (l.choose m : ℝ) =
      if m = k then 1 else 0 := by
  by_cases hmk : m ≤ k
  · have hsub :
        ∑ l ∈ Finset.range (k + 1),
            (-1 : ℝ) ^ (k - l) * (k.choose l : ℝ) * (l.choose m : ℝ) =
          ∑ j ∈ Finset.range (k - m + 1),
            (-1 : ℝ) ^ ((k - m) - j) * (k.choose (m + j) : ℝ) * ((m + j).choose m : ℝ) := by
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (k + 1)) (m ≤ ·)]
      have hzero :
          ∑ l ∈ (Finset.range (k + 1)).filter (fun l ↦ ¬m ≤ l),
              (-1 : ℝ) ^ (k - l) * (k.choose l : ℝ) * (l.choose m : ℝ) = 0 := by
        refine Finset.sum_eq_zero fun l hl ↦ ?_
        have hlt : l < m := Nat.lt_of_not_ge (Finset.mem_filter.mp hl).2
        simp [Nat.choose_eq_zero_of_lt hlt]
      rw [hzero, add_zero]
      refine Finset.sum_bij (fun l _ ↦ l - m) ?_ ?_ ?_ ?_
      · intro l hl
        have h1 : l < k + 1 := Finset.mem_range.mp (Finset.mem_filter.mp hl).1
        have h2 : m ≤ l := (Finset.mem_filter.mp hl).2
        rw [Finset.mem_range]; omega
      · intro l₁ hl₁ l₂ hl₂ heq
        have h1 : m ≤ l₁ := (Finset.mem_filter.mp hl₁).2
        have h2 : m ≤ l₂ := (Finset.mem_filter.mp hl₂).2
        omega
      · intro j hj
        have hj' : j < k - m + 1 := Finset.mem_range.mp hj
        refine ⟨m + j, Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (by omega), Nat.le_add_right m j⟩, Nat.add_sub_cancel_left m j⟩
      · intro l hl
        have h2 : m ≤ l := (Finset.mem_filter.mp hl).2
        rw [Nat.add_sub_of_le h2, show k - m - (l - m) = k - l by omega]
    rw [hsub]
    have hmul : ∀ j ∈ Finset.range (k - m + 1),
        (-1 : ℝ) ^ ((k - m) - j) * (k.choose (m + j) : ℝ) * ((m + j).choose m : ℝ) =
          (k.choose m : ℝ) * (((k - m).choose j : ℝ) * (1 : ℝ) ^ j * (-1 : ℝ) ^ (k - m - j)) := by
      intro j _
      have hch : k.choose (m + j) * (m + j).choose m = k.choose m * (k - m).choose j := by
        have h : k.choose (m + j) * (m + j).choose m =
            k.choose m * (k - m).choose (m + j - m) :=
          Nat.choose_mul (Nat.le_add_right m j)
        simpa [Nat.add_sub_cancel_left] using h
      have hchR : (k.choose (m + j) : ℝ) * ((m + j).choose m : ℝ) =
          (k.choose m : ℝ) * ((k - m).choose j : ℝ) := by
        exact_mod_cast hch
      rw [mul_assoc, hchR, one_pow]
      ring
    have hbin : ∑ j ∈ Finset.range (k - m + 1),
        (1 : ℝ) ^ j * (-1 : ℝ) ^ (k - m - j) * ((k - m).choose j : ℝ) = 0 ^ (k - m) := by
      rw [← add_pow (1 : ℝ) (-1) (k - m), add_neg_cancel]
    have hbin' : ∑ j ∈ Finset.range (k - m + 1),
        ((k - m).choose j : ℝ) * (1 : ℝ) ^ j * (-1 : ℝ) ^ (k - m - j) = 0 ^ (k - m) := by
      rw [← hbin]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [Finset.sum_congr rfl hmul, ← Finset.mul_sum, hbin', zero_pow_eq]
    split_ifs with hkm hmk_eq
    · subst hmk_eq; simp
    · omega
    · omega
    · simp
  · have hlt : k < m := Nat.lt_of_not_ge hmk
    rw [ite_eq_right (by omega)]
    refine Finset.sum_eq_zero fun l hl ↦ ?_
    have hlm : l < m := lt_of_lt_of_le (Finset.mem_range.mp hl) hlt
    simp [Nat.choose_eq_zero_of_lt hlm]

/-- Binomial inversion equivalence for real sequences:
$a_k = \sum_{l=0}^k \binom{k}{l} b_l$ for all $k$ if and only if
$b_k = \sum_{l=0}^k (-1)^{k - l} \binom{k}{l} a_l$ for all $k$. -/
theorem binomial_inversion_iff (a b : ℕ → ℝ) :
    (∀ k : ℕ, a k = ∑ l ∈ Finset.range (k + 1), (k.choose l : ℝ) * b l) ↔
      (∀ k : ℕ, b k = ∑ l ∈ Finset.range (k + 1),
        (-1 : ℝ) ^ (k - l) * (k.choose l : ℝ) * a l) := by
  have hmp : ∀ u v : ℕ → ℝ,
      (∀ k : ℕ, u k = ∑ l ∈ Finset.range (k + 1), (k.choose l : ℝ) * v l) →
      (∀ k : ℕ, v k = ∑ l ∈ Finset.range (k + 1),
        (-1 : ℝ) ^ (k - l) * (k.choose l : ℝ) * u l) := by
    intro u v hu k
    have hsub : ∀ l ∈ Finset.range (k + 1),
        (-1 : ℝ) ^ (k - l) * (k.choose l : ℝ) * u l =
          ∑ m ∈ Finset.range (k + 1),
            ((-1 : ℝ) ^ (k - l) * (k.choose l : ℝ) * (l.choose m : ℝ)) * v m := by
      intro l hl
      have hlk : l ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
      rw [hu l]
      have hext : ∑ m ∈ Finset.range (l + 1), (l.choose m : ℝ) * v m =
          ∑ m ∈ Finset.range (k + 1), (l.choose m : ℝ) * v m := by
        refine Finset.sum_subset (Finset.range_mono (by omega)) fun m _ hm ↦ ?_
        have hlm : l < m := by simp only [Finset.mem_range, not_lt] at hm; omega
        simp [Nat.choose_eq_zero_of_lt hlm]
      rw [hext, Finset.mul_sum]
      exact Finset.sum_congr rfl fun m _ ↦ by ring
    symm
    rw [Finset.sum_congr rfl hsub, Finset.sum_comm]
    have hinner : ∀ m ∈ Finset.range (k + 1),
        (∑ l ∈ Finset.range (k + 1),
            (-1 : ℝ) ^ (k - l) * (k.choose l : ℝ) * (l.choose m : ℝ) * v m) =
          if m = k then v k else 0 := by
      intro m _
      rw [← Finset.sum_mul, sum_range_neg_one_pow_mul_choose_mul_choose k m]
      split_ifs with hmk
      · subst hmk; simp
      · simp
    rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq']
    simp
  constructor
  · exact hmp a b
  · intro hb k
    let u : ℕ → ℝ := fun j ↦ (-1 : ℝ) ^ j * b j
    let v : ℕ → ℝ := fun j ↦ (-1 : ℝ) ^ j * a j
    have hu : ∀ j : ℕ, u j = ∑ l ∈ Finset.range (j + 1), (j.choose l : ℝ) * v l := by
      intro j
      dsimp only [u, v]
      rw [hb j, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l hl ↦ ?_
      have hlj : l ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
      have hsign : (-1 : ℝ) ^ j * (-1 : ℝ) ^ (j - l) = (-1 : ℝ) ^ l := by
        rw [← pow_add, show j + (j - l) = 2 * (j - l) + l by omega, pow_add, pow_mul]
        norm_num
      linear_combination (j.choose l : ℝ) * a l * hsign
    have hv := hmp u v hu k
    have hmul := congrArg ((-1 : ℝ) ^ k * ·) hv
    have hsq : (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 := by rw [← pow_add, ← two_mul, pow_mul]; norm_num
    have hL : (-1 : ℝ) ^ k * v k = a k := by
      dsimp only [v]; rw [← mul_assoc, hsq, one_mul]
    rw [hL, Finset.mul_sum] at hmul
    rw [hmul]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hlk : l ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
    have hsign : (-1 : ℝ) ^ k * (-1 : ℝ) ^ (k - l) * (-1 : ℝ) ^ l = 1 := by
      rw [← pow_add, ← pow_add, show k + (k - l) + l = 2 * k by omega, pow_mul]; norm_num
    dsimp only [u]
    linear_combination (k.choose l : ℝ) * b l * hsign

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {Y : Ω → ℝ} {Yseq : ℕ → Ω → ℝ}

/-- Inverted expectation expansion of $\mathbb{E}[(m S_k + r)_{n,\lambda}]$ in terms of
$W_{m,\lambda}^{(Y,r)}(n,l)$ ($m \neq 0$, all $r \in \mathbb{R}$, $n, k \in \mathbb{N}$). -/
theorem integral_degenerateDescFactorial_iidPartialSum_eq_sum {m : ℝ} (hm : m ≠ 0)
    (hY : 0 ∈ interior (ProbabilityTheory.integrableExpSet Y μ))
    (h_indep : ProbabilityTheory.iIndepFun Yseq μ)
    (h_ident : ∀ j : ℕ, ProbabilityTheory.IdentDistrib (Yseq j) Y μ μ)
    (lam r : ℝ) (n k : ℕ) :
    ∫ ω, degenerateDescFactorial lam (m * iidPartialSum Yseq k ω + r) n ∂μ =
      ∑ l ∈ Finset.range (k + 1),
        (k.choose l : ℝ) * (l.factorial : ℝ) * m ^ l * probDegRWhitney m lam Y μ r n l := by
  let a : ℕ → ℝ := fun j ↦
    ∫ ω, degenerateDescFactorial lam (m * iidPartialSum Yseq j ω + r) n ∂μ
  let b : ℕ → ℝ := fun l ↦
    (l.factorial : ℝ) * m ^ l * probDegRWhitney m lam Y μ r n l
  have hb : ∀ j : ℕ,
      b j = ∑ l ∈ Finset.range (j + 1), (-1 : ℝ) ^ (j - l) * (j.choose l : ℝ) * a l := by
    intro j
    dsimp only [a, b]
    rw [probDegRWhitney_eq_alternating_sum hm hY h_indep h_ident lam r n j]
    have hm0 : m ^ j ≠ 0 := pow_ne_zero j hm
    have hj0 : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
    rw [mul_comm (j.factorial : ℝ) (m ^ j), ← mul_assoc, mul_one_div,
      div_self (mul_ne_zero hm0 hj0), one_mul]
    refine Finset.sum_congr rfl fun l _ ↦ by ring
  have ha := (binomial_inversion_iff a b).mpr hb k
  dsimp only [a, b] at ha
  rw [ha]
  refine Finset.sum_congr rfl fun l _ ↦ by ring

/-- Finite-sum expectation identity for $\sum_{k=0}^N \mathbb{E}[(m S_k + 1)_{n,\lambda}]$
($m \neq 0$, all $N, n \in \mathbb{N}$). -/
theorem sum_integral_degenerateDescFactorial_eq_sum_probDegWhitney {m : ℝ} (hm : m ≠ 0)
    (hY : 0 ∈ interior (ProbabilityTheory.integrableExpSet Y μ))
    (h_indep : ProbabilityTheory.iIndepFun Yseq μ)
    (h_ident : ∀ j : ℕ, ProbabilityTheory.IdentDistrib (Yseq j) Y μ μ)
    (N n : ℕ) (lam : ℝ) :
    ∑ k ∈ Finset.range (N + 1),
        ∫ ω, degenerateDescFactorial lam (m * iidPartialSum Yseq k ω + 1) n ∂μ =
      ∑ l ∈ Finset.range (N + 1),
        (l.factorial : ℝ) * m ^ l * ((N + 1).choose (l + 1) : ℝ) *
          probDegWhitney m lam Y μ n l := by
  have hstep : ∀ k ∈ Finset.range (N + 1),
      ∫ ω, degenerateDescFactorial lam (m * iidPartialSum Yseq k ω + 1) n ∂μ =
        ∑ l ∈ Finset.range (N + 1),
          (k.choose l : ℝ) * ((l.factorial : ℝ) * m ^ l * probDegWhitney m lam Y μ n l) := by
    intro k hk
    have hkN : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [integral_degenerateDescFactorial_iidPartialSum_eq_sum hm hY h_indep h_ident lam 1 n k]
    have hext :
        ∑ l ∈ Finset.range (k + 1),
            (k.choose l : ℝ) * (l.factorial : ℝ) * m ^ l * probDegRWhitney m lam Y μ 1 n l =
          ∑ l ∈ Finset.range (N + 1),
            (k.choose l : ℝ) * (l.factorial : ℝ) * m ^ l * probDegRWhitney m lam Y μ 1 n l := by
      refine Finset.sum_subset (Finset.range_mono (by omega)) fun l _ hl ↦ ?_
      have hkl : k < l := by simp only [Finset.mem_range, not_lt] at hl; omega
      simp [Nat.choose_eq_zero_of_lt hkl]
    rw [hext]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [probDegRWhitney_one_eq_probDegWhitney]; ring
  rw [Finset.sum_congr rfl hstep, Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [← Finset.sum_mul, sum_range_choose_real_eq]
  ring

end BinomialInversion

/-! ### Section 2: Dobinski-like infinite series for probabilistic degenerate Dowling polynomials -/

section Dobinski

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {Y : Ω → ℝ} {Yseq : ℕ → Ω → ℝ}

private lemma hasSum_ite_le_div_factorial (y : ℝ) (l : ℕ) :
    HasSum (fun k : ℕ ↦ if l ≤ k then y ^ (k - l) / ((k - l).factorial : ℝ) else 0)
      (Real.exp y) := by
  have hexp := NormedSpace.expSeries_div_hasSum_exp y
  rw [← Real.exp_eq_exp_ℝ] at hexp
  have hlow : ∑ j ∈ Finset.range l,
      (if l ≤ j then y ^ (j - l) / ((j - l).factorial : ℝ) else 0) = 0 :=
    Finset.sum_eq_zero fun j hj ↦ ite_eq_right (not_le.mpr (Finset.mem_range.mp hj))
  have hshift :
      (fun j : ℕ ↦ if l ≤ j + l then y ^ (j + l - l) / ((j + l - l).factorial : ℝ) else 0) =
        fun j : ℕ ↦ y ^ j / (j.factorial : ℝ) := by
    funext j; simp
  rw [← hasSum_nat_add_iff' l, hlow, sub_zero, hshift]
  exact hexp

/-- Dobinski-like `HasSum` formula for the probabilistic degenerate $r$-Dowling polynomials
$D_{m,\lambda}^{(Y,r)}(n,x)$ ($m \neq 0$, all $r, x \in \mathbb{R}$, $n \in \mathbb{N}$). -/
theorem hasSum_probDegRDowling_dobinski {m : ℝ} (hm : m ≠ 0)
    (hY : 0 ∈ interior (ProbabilityTheory.integrableExpSet Y μ))
    (h_indep : ProbabilityTheory.iIndepFun Yseq μ)
    (h_ident : ∀ j : ℕ, ProbabilityTheory.IdentDistrib (Yseq j) Y μ μ)
    (lam r : ℝ) (n : ℕ) (x : ℝ) :
    HasSum (fun k : ℕ ↦
        Real.exp (-x / m) *
          (x ^ k / ((k.factorial : ℝ) * m ^ k) *
            ∫ ω, degenerateDescFactorial lam (m * iidPartialSum Yseq k ω + r) n ∂μ))
      (probDegRDowling m lam Y μ r n x) := by
  let g : ℕ → ℕ → ℝ := fun l k ↦
    Real.exp (-x / m) * (probDegRWhitney m lam Y μ r n l * x ^ l *
      (if l ≤ k then (x / m) ^ (k - l) / ((k - l).factorial : ℝ) else 0))
  have hg_col : ∀ l ∈ Finset.range (n + 1),
      HasSum (g l) (probDegRWhitney m lam Y μ r n l * x ^ l) := by
    intro l _
    have hcol := (hasSum_ite_le_div_factorial (x / m) l).mul_left
      (Real.exp (-x / m) * (probDegRWhitney m lam Y μ r n l * x ^ l))
    have hlim : Real.exp (-x / m) * (probDegRWhitney m lam Y μ r n l * x ^ l) * Real.exp (x / m) =
        probDegRWhitney m lam Y μ r n l * x ^ l := by
      have hexp : Real.exp (-x / m) * Real.exp (x / m) = 1 := by
        rw [← Real.exp_add, neg_div, neg_add_cancel, Real.exp_zero]
      linear_combination (probDegRWhitney m lam Y μ r n l * x ^ l) * hexp
    refine hlim ▸ hcol.congr_fun fun k ↦ ?_
    dsimp only [g]; ring
  have hsum := hasSum_sum hg_col
  rw [← probDegRDowling_def] at hsum
  refine hsum.congr_fun fun k ↦ ?_
  have hint_exp :
      ∫ ω, degenerateDescFactorial lam (m * iidPartialSum Yseq k ω + r) n ∂μ =
        ∑ l ∈ Finset.range (n + 1),
          (k.choose l : ℝ) * (l.factorial : ℝ) * m ^ l * probDegRWhitney m lam Y μ r n l := by
    rw [integral_degenerateDescFactorial_iidPartialSum_eq_sum hm hY h_indep h_ident lam r n k]
    have hleft :
        ∑ l ∈ Finset.range (k + 1),
            (k.choose l : ℝ) * (l.factorial : ℝ) * m ^ l * probDegRWhitney m lam Y μ r n l =
          ∑ l ∈ Finset.range (max k n + 1),
            (k.choose l : ℝ) * (l.factorial : ℝ) * m ^ l * probDegRWhitney m lam Y μ r n l := by
      refine Finset.sum_subset (Finset.range_mono (by omega)) fun l _ hl ↦ ?_
      have hkl : k < l := by simp only [Finset.mem_range, not_lt] at hl; omega
      simp [Nat.choose_eq_zero_of_lt hkl]
    have hright :
        ∑ l ∈ Finset.range (n + 1),
            (k.choose l : ℝ) * (l.factorial : ℝ) * m ^ l * probDegRWhitney m lam Y μ r n l =
          ∑ l ∈ Finset.range (max k n + 1),
            (k.choose l : ℝ) * (l.factorial : ℝ) * m ^ l * probDegRWhitney m lam Y μ r n l := by
      refine Finset.sum_subset (Finset.range_mono (by omega)) fun l _ hl ↦ ?_
      have hnl : n < l := by simp only [Finset.mem_range, not_lt] at hl; omega
      simp [probDegRWhitney_eq_zero_of_lt m lam Y μ r hnl]
    rw [hleft, hright]
  rw [hint_exp, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  dsimp only [g]
  congr 1
  by_cases hlk : l ≤ k
  · simp only [hlk, ↓reduceIte]
    have hchoose0 : (k.choose l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hlk).ne'
    have hl0 : (l.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero l)
    have hkl0 : ((k - l).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k - l))
    have hml0 : m ^ l ≠ 0 := pow_ne_zero l hm
    have hmkl0 : m ^ (k - l) ≠ 0 := pow_ne_zero (k - l) hm
    have hch : (k.factorial : ℝ) =
        (k.choose l : ℝ) * (l.factorial : ℝ) * ((k - l).factorial : ℝ) := by
      exact_mod_cast (Nat.choose_mul_factorial_mul_factorial hlk).symm
    have hxpow : x ^ k = x ^ l * x ^ (k - l) := by rw [← pow_add, Nat.add_sub_of_le hlk]
    have hmpow : m ^ k = m ^ l * m ^ (k - l) := by rw [← pow_add, Nat.add_sub_of_le hlk]
    rw [div_pow, hxpow, hmpow, hch]
    field_simp [hchoose0, hl0, hkl0, hml0, hmkl0]
  · have hkl : k < l := Nat.lt_of_not_ge hlk
    simp only [hlk, ↓reduceIte, Nat.choose_eq_zero_of_lt hkl]
    simp

/-- Dobinski-like `tsum` formula for the probabilistic degenerate $r$-Dowling polynomials
$D_{m,\lambda}^{(Y,r)}(n,x)$ ($m \neq 0$, all $r, x \in \mathbb{R}$, $n \in \mathbb{N}$). -/
theorem probDegRDowling_eq_exp_mul_tsum {m : ℝ} (hm : m ≠ 0)
    (hY : 0 ∈ interior (ProbabilityTheory.integrableExpSet Y μ))
    (h_indep : ProbabilityTheory.iIndepFun Yseq μ)
    (h_ident : ∀ j : ℕ, ProbabilityTheory.IdentDistrib (Yseq j) Y μ μ)
    (lam r : ℝ) (n : ℕ) (x : ℝ) :
    probDegRDowling m lam Y μ r n x =
      Real.exp (-x / m) *
        ∑' k : ℕ, x ^ k / ((k.factorial : ℝ) * m ^ k) *
          ∫ ω, degenerateDescFactorial lam (m * iidPartialSum Yseq k ω + r) n ∂μ := by
  have hsum := (hasSum_probDegRDowling_dobinski hm hY h_indep h_ident lam r n x).tsum_eq.symm
  rwa [tsum_mul_left] at hsum

/-- Dobinski-like `HasSum` formula for the probabilistic degenerate Dowling polynomials
$D_{m,\lambda}^Y(n,x)$ ($m \neq 0$, all $x \in \mathbb{R}$, $n \in \mathbb{N}$). -/
theorem hasSum_probDegDowling_dobinski {m : ℝ} (hm : m ≠ 0)
    (hY : 0 ∈ interior (ProbabilityTheory.integrableExpSet Y μ))
    (h_indep : ProbabilityTheory.iIndepFun Yseq μ)
    (h_ident : ∀ j : ℕ, ProbabilityTheory.IdentDistrib (Yseq j) Y μ μ)
    (lam : ℝ) (n : ℕ) (x : ℝ) :
    HasSum (fun k : ℕ ↦
        Real.exp (-x / m) *
          (x ^ k / ((k.factorial : ℝ) * m ^ k) *
            ∫ ω, degenerateDescFactorial lam (m * iidPartialSum Yseq k ω + 1) n ∂μ))
      (probDegDowling m lam Y μ n x) := by
  rw [probDegDowling_def]
  exact hasSum_probDegRDowling_dobinski hm hY h_indep h_ident lam 1 n x

/-- Dobinski-like `tsum` formula for the probabilistic degenerate Dowling polynomials
$D_{m,\lambda}^Y(n,x)$ ($m \neq 0$, all $x \in \mathbb{R}$, $n \in \mathbb{N}$). -/
theorem probDegDowling_eq_exp_mul_tsum {m : ℝ} (hm : m ≠ 0)
    (hY : 0 ∈ interior (ProbabilityTheory.integrableExpSet Y μ))
    (h_indep : ProbabilityTheory.iIndepFun Yseq μ)
    (h_ident : ∀ j : ℕ, ProbabilityTheory.IdentDistrib (Yseq j) Y μ μ)
    (lam : ℝ) (n : ℕ) (x : ℝ) :
    probDegDowling m lam Y μ n x =
      Real.exp (-x / m) *
        ∑' k : ℕ, x ^ k / ((k.factorial : ℝ) * m ^ k) *
          ∫ ω, degenerateDescFactorial lam (m * iidPartialSum Yseq k ω + 1) n ∂μ := by
  rw [probDegDowling_def]
  exact probDegRDowling_eq_exp_mul_tsum hm hY h_indep h_ident lam 1 n x

/-- Dobinski-like `HasSum` formula for the probabilistic degenerate Dowling numbers
$D_{m,\lambda}^Y(n) = D_{m,\lambda}^Y(n, 1)$ ($m \neq 0$, all $n \in \mathbb{N}$). -/
theorem hasSum_probDegDowlingNum_dobinski {m : ℝ} (hm : m ≠ 0)
    (hY : 0 ∈ interior (ProbabilityTheory.integrableExpSet Y μ))
    (h_indep : ProbabilityTheory.iIndepFun Yseq μ)
    (h_ident : ∀ j : ℕ, ProbabilityTheory.IdentDistrib (Yseq j) Y μ μ)
    (lam : ℝ) (n : ℕ) :
    HasSum (fun k : ℕ ↦
        Real.exp (-1 / m) *
          (1 / ((k.factorial : ℝ) * m ^ k) *
            ∫ ω, degenerateDescFactorial lam (m * iidPartialSum Yseq k ω + 1) n ∂μ))
      (probDegDowlingNum m lam Y μ n) := by
  rw [probDegDowlingNum_def]
  simpa using hasSum_probDegDowling_dobinski hm hY h_indep h_ident lam n 1

/-- Dobinski-like `tsum` formula for the probabilistic degenerate Dowling numbers
$D_{m,\lambda}^Y(n) = D_{m,\lambda}^Y(n, 1)$ ($m \neq 0$, all $n \in \mathbb{N}$). -/
theorem probDegDowlingNum_eq_exp_mul_tsum {m : ℝ} (hm : m ≠ 0)
    (hY : 0 ∈ interior (ProbabilityTheory.integrableExpSet Y μ))
    (h_indep : ProbabilityTheory.iIndepFun Yseq μ)
    (h_ident : ∀ j : ℕ, ProbabilityTheory.IdentDistrib (Yseq j) Y μ μ)
    (lam : ℝ) (n : ℕ) :
    probDegDowlingNum m lam Y μ n =
      Real.exp (-1 / m) *
        ∑' k : ℕ, 1 / ((k.factorial : ℝ) * m ^ k) *
          ∫ ω, degenerateDescFactorial lam (m * iidPartialSum Yseq k ω + 1) n ∂μ := by
  rw [probDegDowlingNum_def]
  simpa using probDegDowling_eq_exp_mul_tsum hm hY h_indep h_ident lam n 1

end Dobinski

/-! ### Joint intended-domain non-vacuity and separation witness -/

section NonVacuityWitness

/-- Joint intended-domain non-vacuity witness using an i.i.d. sequence of symmetric Rademacher
random variables ($P(Y = \pm 1) = 1 / 2$): exhibits an explicit probability space satisfying
$\mathbb{E}[Y] = 0$, $\mathbb{E}[Y^2] = 1$, $0 \in \mathrm{int}(\mathcal{D}_{Y,\mu})$, and strict
separation from the deterministic $Y = 1$ values at $(m, \lambda, n, k, x) = (2, 1, 2, 1, 1)$. -/
theorem exists_nondegenerate_iid_probDegDowling_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω)
      (Y : Ω → ℝ) (Yseq : ℕ → Ω → ℝ),
      IsProbabilityMeasure μ ∧
        0 ∈ interior (ProbabilityTheory.integrableExpSet Y μ) ∧
        ProbabilityTheory.iIndepFun Yseq μ ∧
        (∀ j : ℕ, ProbabilityTheory.IdentDistrib (Yseq j) Y μ μ) ∧
        (∫ ω, Y ω ∂μ = 0) ∧
        (∫ ω, Y ω ^ 2 ∂μ = 1) ∧
        probDegWhitney 2 1 Y μ 2 1 ≠ degWhitney 2 1 2 1 ∧
        probDegDowling 2 1 Y μ 2 1 ≠ degDowling 2 1 2 1 := by
  obtain ⟨Ω, mΩ, μ, X, _, h_law, h_indep, h_prob⟩ :=
    ProbabilityTheory.exists_iid ℕ TauCeti.Probability.rademacherMeasure
  let Y : Ω → ℝ := X 0
  let Yseq : ℕ → Ω → ℝ := X
  have hid_rad : ProbabilityTheory.IdentDistrib Y id μ TauCeti.Probability.rademacherMeasure :=
    (h_law 0).identDistrib ProbabilityTheory.HasLaw.id
  have hY_int : 0 ∈ interior (ProbabilityTheory.integrableExpSet Y μ) := by
    rw [integrableExpSet_eq_of_identDistrib hid_rad]
    exact ProbabilityTheory.zero_mem_interior_integrableExpSet_rademacherMeasure
  have hid_seq : ∀ j : ℕ, ProbabilityTheory.IdentDistrib (Yseq j) Y μ μ :=
    fun j ↦ (h_law j).identDistrib (h_law 0)
  have hmean : ∫ ω, Y ω ∂μ = 0 := by
    rw [hid_rad.integral_eq]
    exact TauCeti.Probability.integral_id_rademacherMeasure
  have hsq : ∫ ω, Y ω ^ 2 ∂μ = 1 := by
    have h := (hid_rad.pow (n := 2)).integral_eq
    simp only [id_eq] at h
    rw [h, TauCeti.Probability.integral_pow_rademacherMeasure 2]
    simp
  have hpw0 : probDegWhitney 2 1 Y μ 2 0 = 0 := by
    rw [probDegWhitney_zero_right, degenerateDescFactorial_two]
    norm_num
  have hpw1 : probDegWhitney 2 1 Y μ 2 1 = 2 := by
    rw [probDegWhitney_eq_alternating_sum (by norm_num) hY_int h_indep hid_seq 1 2 1]
    simp only [pow_one, Nat.factorial_one, Nat.cast_one, mul_one, Finset.sum_range_succ,
      Finset.sum_range_zero, zero_add, Nat.choose_zero_right, Nat.choose_self, tsub_zero,
      tsub_self, pow_zero]
    have hS0 : ∀ ω, iidPartialSum Yseq 0 ω = 0 := fun ω ↦ iidPartialSum_zero Yseq ω
    have hS1 : ∀ ω, iidPartialSum Yseq 1 ω = Y ω := fun ω ↦ by
      rw [iidPartialSum_succ, hS0, zero_add]
    have hI0 : ∫ ω, degenerateDescFactorial 1 (2 * iidPartialSum Yseq 0 ω + 1) 2 ∂μ = 0 := by
      simp [hS0, degenerateDescFactorial_two]
    have hI1 : ∫ ω, degenerateDescFactorial 1 (2 * iidPartialSum Yseq 1 ω + 1) 2 ∂μ = 4 := by
      have hpt : (fun ω ↦ degenerateDescFactorial 1 (2 * iidPartialSum Yseq 1 ω + 1) 2) =
          fun ω ↦ 4 * Y ω ^ 2 + 2 * Y ω := by
        funext ω; rw [hS1 ω, degenerateDescFactorial_two]; ring
      have hint1 : Integrable (fun ω ↦ 4 * Y ω ^ 2) μ :=
        (ProbabilityTheory.integrable_pow_of_zero_mem_interior_integrableExpSet
          hY_int 2).const_mul _
      have hint2 : Integrable (fun ω ↦ 2 * Y ω) μ :=
        (ProbabilityTheory.integrable_of_mem_interior_integrableExpSet hY_int).const_mul _
      rw [hpt, integral_add hint1 hint2, integral_const_mul, integral_const_mul, hsq, hmean]
      norm_num
    rw [hI0, hI1]
    norm_num
  have hpw2 : probDegWhitney 2 1 Y μ 2 2 = 0 := by
    let u : ℝ⟦X⟧ := (2 : ℝ)⁻¹ • (probDegExpSeries 2 1 Y μ - 1)
    have hu0 : PowerSeries.coeff 0 u = 0 := by
      simp [u, PowerSeries.coeff_zero_eq_constantCoeff_apply]
    have hu1 : PowerSeries.coeff 1 u = 0 := by
      simp only [u, PowerSeries.coeff_smul, map_sub, coeff_probDegExpSeries, Nat.factorial_one,
        Nat.cast_one, inv_one, one_mul, degenerateDescFactorial_one, PowerSeries.coeff_one,
        smul_eq_mul]
      rw [integral_const_mul, hmean]
      norm_num
    have hu2_sq : PowerSeries.coeff 2 (u ^ 2) = 0 := by
      rw [pow_two, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      simp [Finset.sum_range_succ, hu0, hu1]
    have hu1_sq : PowerSeries.coeff 1 (u ^ 2) = 0 := by
      rw [pow_two, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      simp [Finset.sum_range_succ, hu0, hu1]
    have hu0_sq : PowerSeries.coeff 0 (u ^ 2) = 0 := by
      rw [pow_two, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      simp [hu0]
    rw [probDegWhitney_def, probDegRWhitney_def, probDegRWhitneySeries_def]
    change ((2 : ℕ).factorial : ℝ) * PowerSeries.coeff 2
      (((2 : ℕ).factorial : ℝ)⁻¹ • (u ^ 2 * PowerSeries.degExp 1 1)) = 0
    rw [PowerSeries.coeff_smul, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp [Finset.sum_range_succ, hu0_sq, hu1_sq, hu2_sq]
  have hdw0 : degWhitney 2 1 2 0 = 0 := by
    rw [degWhitney_def, degRWhitney_zero_right, degenerateDescFactorial_two]; norm_num
  have hdw1 : degWhitney 2 1 2 1 = 3 := by
    have h1 := degenerateDescFactorial_mul_add_one_eq_sum_degWhitney
      (by norm_num : (2 : ℝ) ≠ 0) 1 1 2
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at h1
    simp only [descPochhammer_zero, descPochhammer_succ_right, eval_one, eval_X,
      eval_mul, eval_sub, eval_natCast, Nat.cast_one, sub_self, mul_zero, mul_one, add_zero, hdw0,
      zero_mul] at h1
    rw [degenerateDescFactorial_two] at h1
    norm_num at h1
    linarith
  have hdw2 : degWhitney 2 1 2 2 = 1 := by
    have h2 := degenerateDescFactorial_mul_add_one_eq_sum_degWhitney
      (by norm_num : (2 : ℝ) ≠ 0) 1 2 2
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at h2
    simp only [descPochhammer_zero, descPochhammer_succ_right, eval_one, eval_X,
      eval_mul, eval_sub, eval_natCast, Nat.cast_one, hdw0, hdw1, zero_mul] at h2
    rw [degenerateDescFactorial_two] at h2
    norm_num at h2
    linarith
  have hpdow : probDegDowling 2 1 Y μ 2 1 = 2 := by
    rw [probDegDowling_eq_sum_probDegWhitney, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one]
    simp [hpw0, hpw1, hpw2]
  have hddow : degDowling 2 1 2 1 = 4 := by
    rw [degDowling_def, degRDowling_def, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one]
    simp [← degWhitney_def, hdw1, hdw2, descPochhammer_succ_right]
    norm_num
  refine ⟨Ω, mΩ, μ, Y, Yseq, h_prob, hY_int, h_indep, hid_seq, hmean, hsq, ?_, ?_⟩
  · rw [hpw1, hdw1]; norm_num
  · rw [hpdow, hddow]; norm_num

end NonVacuityWitness

end Papers.arxiv_2312_09485
