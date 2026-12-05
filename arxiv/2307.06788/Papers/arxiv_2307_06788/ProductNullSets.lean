module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcus Michelen, Xuan-Truong Vu, "Almost
   sure behavior of the zeros of iterated derivatives of random polynomials", arXiv:2307.06788,
   https://arxiv.org/abs/2307.06788v1, DOI: https://doi.org/10.1214/24-ecp596. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_06788.PotentialEstimates
public import Mathlib.MeasureTheory.Constructions.Pi

import PaperLib.Probability.Independence.BorelCantelli
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.Algebra.Polynomial

/-!
# Fubini–Tonelli Product Null Sets and Borel–Cantelli Consequences

This module formalizes the product-measure Fubini–Tonelli and Borel–Cantelli deductions of
Section 3 of Michelen and Vu (`arXiv:2307.06788`):

- `upper_bound_potential` (`Lemma 3.2`, `\label{lem:upper-bound-potential}`): joint almost-sure
  $O(\log n)$ circle maximum bound on $\Omega \times \mathbb{C} \times \mathbb{R}$.
- `upper_bound_potential_mobius` (`Lemma 3.2` pullback): pullback of the circle maximum bound
  to Möbius tuples $(a, b, c, d) \in \mathbb{C}^4$ via the Apollonius linear change of variables.
- `anti_con_application_of_smallBall` (`Lemma 3.3`, `\label{lem:anti-con-application}`): Borel–
  Cantelli and Fubini–Tonelli deduction from the $O(n^{-2})$ small-ball bound.
-/

public section

open Filter MeasureTheory Metric ProbabilityTheory Topology
open scoped ENNReal NNReal Pointwise Real

namespace Papers.arxiv_2307_06788

/-! ### 1. Lemma 3.3: Borel–Cantelli Deduction from Small-Ball Bound -/

/-- **Lemma 3.3** (`\label{lem:anti-con-application}`): if for every injective $L$-tuple
$z : \mathrm{Fin}\;L \to \mathbb{C}$ the simultaneous small-ball/pole probability decays as
$O(n^{-2})$, then for $(\mathbb{P} \otimes \lambda_{\mathbb{C}}^{\otimes L})$-almost every
$(\omega, z)$, eventually in $n$ there is some $j \in \mathrm{Fin}\;L$ with
`¬ IsSmallOrPole Z k n ω (z j)`. -/
theorem anti_con_application_of_smallBall
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : ℕ → Ω → ℂ} (hZ_meas : ∀ j, Measurable (Z j))
    (k L : ℕ)
    (hsmall : ∀ z : Fin L → ℂ, Function.Injective z →
      ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
        P.real {ω | ∀ j : Fin L, IsSmallOrPole Z k n ω (z j)} ≤ C / (n : ℝ) ^ 2) :
    ∀ᵐ q : Ω × (Fin L → ℂ) ∂(P.prod (Measure.pi fun _ : Fin L ↦ volume)),
      ∀ᶠ n : ℕ in atTop, ∃ j : Fin L, ¬ IsSmallOrPole Z k n q.1 (q.2 j) := by
  let μL : Measure (Fin L → ℂ) := Measure.pi fun _ : Fin L ↦ volume
  have h_inj : ∀ᵐ z : Fin L → ℂ ∂μL, Function.Injective z := by
    have hpair : ∀ i j : Fin L, i ≠ j → ∀ᵐ z : Fin L → ℂ ∂μL, z i ≠ z j := by
      intro i j hij
      have h0 : μL {z : Fin L → ℂ | z i = z j} = 0 := by
        have hpos_L : ∃ n : ℕ, L = n + 1 := by
          rcases Nat.eq_zero_or_pos L with rfl | hpos
          · exact Fin.elim0 i
          · exact ⟨L - 1, (Nat.sub_add_cancel hpos).symm⟩
        rcases hpos_L with ⟨n, rfl⟩
        have hpres : MeasurePreserving
            (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℂ) i) μL
            (volume.prod (Measure.pi fun _ : Fin n ↦ volume)) :=
          MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℂ) i
        let j' : Fin n := ⟨if j.1 < i.1 then j.1 else j.1 - 1, by
          have hne_val : j.1 ≠ i.1 := fun h ↦ hij (Fin.ext h).symm
          split_ifs with hlt <;> omega⟩
        have hj'_succ : i.succAbove j' = j := by
          ext
          dsimp only [Fin.succAbove]
          by_cases hlt : j.1 < i.1
          · have hj'_lt : j'.castSucc < i := by
              change j'.1 < i.1
              simp [j', hlt]
            rw [ite_eq_left hj'_lt]
            change j'.1 = j.1
            simp [j', hlt]
          · have hne_val : j.1 ≠ i.1 := fun h ↦ hij (Fin.ext h).symm
            have hgt : i.1 < j.1 := lt_of_le_of_ne (le_of_not_gt hlt) hne_val.symm
            have hj'_nlt : ¬ j'.castSucc < i := by
              change ¬ j'.1 < i.1
              have hval : j'.1 = j.1 - 1 := by simp [j', hlt]
              omega
            rw [ite_eq_right hj'_nlt]
            change j'.1 + 1 = j.1
            have hval : j'.1 = j.1 - 1 := by simp [j', hlt]
            omega
        have hpre : {z : Fin (n + 1) → ℂ | z i = z j} =
            (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℂ) i) ⁻¹'
              {q : ℂ × (Fin n → ℂ) | q.1 = q.2 j'} := by
          ext z
          simp only [Set.mem_ofPred_eq, Set.mem_preimage, MeasurableEquiv.piFinSuccAbove_apply]
          have h1 : (Fin.insertNthEquiv (fun _ : Fin (n + 1) ↦ ℂ) i).symm z =
              (z i, fun m : Fin n ↦ z (i.succAbove m)) := rfl
          rw [h1]
          dsimp only
          rw [hj'_succ]
        have hmeas_q : MeasurableSet {q : ℂ × (Fin n → ℂ) | q.1 = q.2 j'} :=
          (isClosed_eq (continuous_fst : Continuous (Prod.fst : ℂ × (Fin n → ℂ) → ℂ))
            ((continuous_apply j').comp
              (continuous_snd : Continuous (Prod.snd : ℂ × (Fin n → ℂ) → (Fin n → ℂ))))
            ).measurableSet
        rw [hpre, hpres.measure_preimage hmeas_q.nullMeasurableSet,
          Measure.prod_apply_symm hmeas_q]
        refine lintegral_eq_zero_of_ae_eq_zero (Filter.Eventually.of_forall fun y : Fin n → ℂ ↦ ?_)
        have hfib : (fun x : ℂ ↦ (x, y)) ⁻¹' {q : ℂ × (Fin n → ℂ) | q.1 = q.2 j'} =
            ({y j'} : Set ℂ) := by
          ext x
          simp
        dsimp only
        rw [hfib, measure_singleton]
        rfl
      exact ae_iff.mpr (by simpa using h0)
    rw [ae_iff]
    have hunion : {z : Fin L → ℂ | ¬ Function.Injective z} ⊆
        ⋃ i : Fin L, ⋃ j : Fin L, ⋃ (_ : i ≠ j), {z : Fin L → ℂ | z i = z j} := by
      intro z hnot
      unfold Function.Injective at hnot
      push Not at hnot
      obtain ⟨i, j, heq, hij⟩ := hnot
      exact Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨hij, heq⟩⟩⟩
    refine measure_mono_null hunion ?_
    refine measure_iUnion_null fun i ↦ measure_iUnion_null fun j ↦
      measure_iUnion_null fun hij ↦ ?_
    simpa [ae_iff] using hpair i j hij
  have hae_z : ∀ᵐ z : Fin L → ℂ ∂μL,
      ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop, ∃ j : Fin L, ¬ IsSmallOrPole Z k n ω (z j) := by
    filter_upwards [h_inj] with z hinj
    obtain ⟨C, _, hC⟩ := hsmall z hinj
    let E : ℕ → Set Ω := fun n ↦ {ω | ∀ j : Fin L, IsSmallOrPole Z k n ω (z j)}
    have hsum : Summable (fun n : ℕ ↦ P.real (E n)) := by
      rw [← summable_nat_add_iff 1]
      refine Summable.of_nonneg_of_le (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_)
        (((summable_nat_add_iff 1).mpr
          (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2))).mul_left C)
      simpa [div_eq_mul_inv] using hC (n + 1) (by omega)
    have hlim0 : P (limsup E atTop) = 0 :=
      ProbabilityTheory.measure_limsup_eq_zero_of_summable_measureReal hsum
    have hae_not : ∀ᵐ ω ∂P, ω ∉ limsup E atTop := ae_iff.mpr (by simpa using hlim0)
    filter_upwards [hae_not] with ω hnot
    rw [Filter.limsup_eq_iInf_iSup_of_nat] at hnot
    simp only [Set.iInf_eq_iInter, Set.iSup_eq_iUnion, Set.mem_iInter, Set.mem_iUnion] at hnot
    push Not at hnot
    obtain ⟨N, hN⟩ := hnot
    rw [Filter.eventually_atTop]
    exact ⟨N, fun n hn ↦ not_forall.mp (hN n hn)⟩
  have hmeas_evt : MeasurableSet
      {q : Ω × (Fin L → ℂ) |
        ∀ᶠ n : ℕ in atTop, ∃ j : Fin L, ¬ IsSmallOrPole Z k n q.1 (q.2 j)} := by
    have hmeas_single : ∀ (n : ℕ) (j : Fin L),
        MeasurableSet {q : Ω × (Fin L → ℂ) | IsSmallOrPole Z k n q.1 (q.2 j)} := by
      intro n j
      have hm1 : MeasurableSet
          {q : Ω × (Fin L → ℂ) | ∀ m ∈ Finset.range n, q.2 j ≠ Z m q.1} := by
        have heq : {q : Ω × (Fin L → ℂ) | ∀ m ∈ Finset.range n, q.2 j ≠ Z m q.1} =
            ⋂ m ∈ Finset.range n, {q : Ω × (Fin L → ℂ) | q.2 j ≠ Z m q.1} := by
          ext q; simp
        rw [heq]
        refine MeasurableSet.biInter (Set.to_countable _) fun m _ ↦ ?_
        have hsub_meas : Measurable (fun q : Ω × (Fin L → ℂ) ↦ q.2 j - Z m q.1) :=
          ((measurable_pi_apply j).comp measurable_snd).sub ((hZ_meas m).comp measurable_fst)
        have hcompl : {q : Ω × (Fin L → ℂ) | q.2 j ≠ Z m q.1} =
            ((fun q : Ω × (Fin L → ℂ) ↦ q.2 j - Z m q.1) ⁻¹' {0})ᶜ := by
          ext q; simp [sub_eq_zero]
        rw [hcompl]
        exact ((measurableSet_singleton (0 : ℂ)).preimage hsub_meas).compl
      have hm2 : MeasurableSet
          {q : Ω × (Fin L → ℂ) | ‖ratDerivRatio Z k n q.1 (q.2 j)‖ ≤ 1} := by
        have hevalP : Measurable (fun q : Ω × (Fin L → ℂ) ↦ (randPoly Z n q.1).eval (q.2 j)) := by
          have heq : (fun q : Ω × (Fin L → ℂ) ↦ (randPoly Z n q.1).eval (q.2 j)) =
              fun q ↦ ∏ m ∈ Finset.range n, (q.2 j - Z m q.1) := by
            ext q; exact eval_randPoly Z n q.1 (q.2 j)
          rw [heq]
          exact Finset.measurable_prod _ fun m _ ↦
            ((measurable_pi_apply j).comp measurable_snd).sub ((hZ_meas m).comp measurable_fst)
        have hevalQ : Measurable
            (fun q : Ω × (Fin L → ℂ) ↦ (iteratedDerivPoly Z k n q.1).eval (q.2 j)) := by
          have heq : (fun q : Ω × (Fin L → ℂ) ↦ (iteratedDerivPoly Z k n q.1).eval (q.2 j)) =
              fun q ↦ (k.factorial : ℂ) *
                ∑ t ∈ (Finset.range n).powersetCard k,
                  ∏ m ∈ (Finset.range n) \ t, (q.2 j - Z m q.1) := by
            ext q
            rw [iteratedDerivPoly_eq_factorial_mul_sum, Polynomial.eval_mul, Polynomial.eval_C,
              ← Polynomial.coe_evalRingHom, map_sum (Polynomial.evalRingHom (q.2 j))]
            congr 1
            refine Finset.sum_congr rfl fun t _ ↦ ?_
            rw [Polynomial.coe_evalRingHom, Polynomial.eval_prod]
            simp
          rw [heq]
          refine measurable_const.mul (Finset.measurable_sum _ fun t _ ↦ ?_)
          exact Finset.measurable_prod _ fun m _ ↦
            ((measurable_pi_apply j).comp measurable_snd).sub ((hZ_meas m).comp measurable_fst)
        have hrat_meas : Measurable (fun q : Ω × (Fin L → ℂ) ↦
            ‖ratDerivRatio Z k n q.1 (q.2 j)‖) := by
          simp_rw [ratDerivRatio_def]
          exact (hevalQ.div (measurable_const.mul hevalP)).norm
        exact measurableSet_le hrat_meas measurable_const
      exact hm1.inter hm2
    have heq_evt :
        {q : Ω × (Fin L → ℂ) |
          ∀ᶠ n : ℕ in atTop, ∃ j : Fin L, ¬ IsSmallOrPole Z k n q.1 (q.2 j)} =
        ⋃ N : ℕ, ⋂ n ≥ N, ⋃ j : Fin L,
          {q : Ω × (Fin L → ℂ) | IsSmallOrPole Z k n q.1 (q.2 j)}ᶜ := by
      ext q
      simp [Filter.eventually_atTop]
    rw [heq_evt]
    refine MeasurableSet.iUnion fun N ↦ MeasurableSet.iInter fun n ↦
      MeasurableSet.iInter fun _ ↦ MeasurableSet.iUnion fun j ↦ ?_
    exact (hmeas_single n j).compl
  have hmeas_swap : MeasurableSet
      {q : (Fin L → ℂ) × Ω |
        ∀ᶠ n : ℕ in atTop, ∃ j : Fin L, ¬ IsSmallOrPole Z k n q.2 (q.1 j)} :=
    measurable_swap hmeas_evt
  have hae_swap : ∀ᵐ q : (Fin L → ℂ) × Ω ∂(μL.prod P),
      ∀ᶠ n : ℕ in atTop, ∃ j : Fin L, ¬ IsSmallOrPole Z k n q.2 (q.1 j) :=
    (Measure.ae_prod_iff_ae_ae hmeas_swap).mpr hae_z
  have hnull_swap : (μL.prod P)
      {q : (Fin L → ℂ) × Ω |
        ∀ᶠ n : ℕ in atTop, ∃ j : Fin L, ¬ IsSmallOrPole Z k n q.2 (q.1 j)}ᶜ = 0 :=
    ae_iff.mp hae_swap
  have hnull_orig : (P.prod μL)
      {q : Ω × (Fin L → ℂ) |
        ∀ᶠ n : ℕ in atTop, ∃ j : Fin L, ¬ IsSmallOrPole Z k n q.1 (q.2 j)}ᶜ = 0 := by
    have hpre : {q : Ω × (Fin L → ℂ) |
          ∀ᶠ n : ℕ in atTop, ∃ j : Fin L, ¬ IsSmallOrPole Z k n q.1 (q.2 j)}ᶜ =
        Prod.swap ⁻¹' {q : (Fin L → ℂ) × Ω |
          ∀ᶠ n : ℕ in atTop, ∃ j : Fin L, ¬ IsSmallOrPole Z k n q.2 (q.1 j)}ᶜ := by
      ext q; simp
    rw [hpre, ← Measure.map_apply measurable_swap hmeas_swap.compl, Measure.prod_swap]
    exact hnull_swap
  exact ae_iff.mpr hnull_orig

/-! ### 2. Joint Product Formulation of Lemma 3.2 and Möbius Pullback -/

private lemma measurableSet_circle_poly_bound
    {Ω : Type*} [MeasurableSpace Ω] {Z : ℕ → Ω → ℂ} (hZ_meas : ∀ j, Measurable (Z j)) :
    MeasurableSet {q : Ω × ℂ × ℝ |
      0 < q.2.2 → ∀ k : ℕ, ∃ M : ℕ, 1 ≤ M ∧
        ∀ n : ℕ, max k 2 ≤ n → ∀ z : ℂ, ‖z - q.2.1‖ = q.2.2 →
          (∀ j ∈ Finset.range n, z ≠ Z j q.1) ∧
            ‖ratDerivRatio Z k n q.1 z‖ ≤ (n : ℝ) ^ (M : ℝ)} := by
  obtain ⟨D, hD_count, hD_dense⟩ := TopologicalSpace.exists_countable_dense (sphere (0 : ℂ) 1)
  have hmeas_nz : ∀ n : ℕ, MeasurableSet
      {q : Ω × ℂ × ℝ | ∀ j ∈ Finset.range n, ‖Z j q.1 - q.2.1‖ ≠ q.2.2} := by
    intro n
    have heq : {q : Ω × ℂ × ℝ | ∀ j ∈ Finset.range n, ‖Z j q.1 - q.2.1‖ ≠ q.2.2} =
        ⋂ j ∈ Finset.range n, ((fun q : Ω × ℂ × ℝ ↦ ‖Z j q.1 - q.2.1‖ - q.2.2) ⁻¹' {0})ᶜ := by
      ext q; simp [sub_eq_zero]
    rw [heq]
    refine MeasurableSet.biInter (Set.to_countable _) fun j _ ↦ ?_
    have hm : Measurable (fun q : Ω × ℂ × ℝ ↦ ‖Z j q.1 - q.2.1‖ - q.2.2) :=
      (((hZ_meas j).comp measurable_fst).sub (measurable_fst.comp measurable_snd)).norm.sub
        (measurable_snd.comp measurable_snd)
    exact ((measurableSet_singleton (0 : ℝ)).preimage hm).compl
  have hmeas_pt : ∀ (k M n : ℕ) (w : ℂ), MeasurableSet
      {q : Ω × ℂ × ℝ |
        ‖ratDerivRatio Z k n q.1 (q.2.1 + (q.2.2 : ℂ) * w)‖ ≤ (n : ℝ) ^ (M : ℝ)} := by
    intro k M n w
    have hpt_meas : Measurable (fun q : Ω × ℂ × ℝ ↦ q.2.1 + (q.2.2 : ℂ) * w) :=
      (measurable_fst.comp measurable_snd).add
        ((Complex.continuous_ofReal.measurable.comp (measurable_snd.comp measurable_snd)).mul
          measurable_const)
    have hevalP : Measurable (fun q : Ω × ℂ × ℝ ↦
        (randPoly Z n q.1).eval (q.2.1 + (q.2.2 : ℂ) * w)) := by
      have heq : (fun q : Ω × ℂ × ℝ ↦ (randPoly Z n q.1).eval (q.2.1 + (q.2.2 : ℂ) * w)) =
          fun q ↦ ∏ j ∈ Finset.range n, ((q.2.1 + (q.2.2 : ℂ) * w) - Z j q.1) := by
        ext q; exact eval_randPoly Z n q.1 _
      rw [heq]
      exact Finset.measurable_prod _ fun j _ ↦ hpt_meas.sub ((hZ_meas j).comp measurable_fst)
    have hevalQ : Measurable (fun q : Ω × ℂ × ℝ ↦
        (iteratedDerivPoly Z k n q.1).eval (q.2.1 + (q.2.2 : ℂ) * w)) := by
      have heq : (fun q : Ω × ℂ × ℝ ↦
          (iteratedDerivPoly Z k n q.1).eval (q.2.1 + (q.2.2 : ℂ) * w)) =
          fun q ↦ (k.factorial : ℂ) *
            ∑ t ∈ (Finset.range n).powersetCard k,
              ∏ j ∈ (Finset.range n) \ t, ((q.2.1 + (q.2.2 : ℂ) * w) - Z j q.1) := by
        ext q
        rw [iteratedDerivPoly_eq_factorial_mul_sum, Polynomial.eval_mul, Polynomial.eval_C,
          ← Polynomial.coe_evalRingHom, map_sum (Polynomial.evalRingHom _)]
        congr 1
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        rw [Polynomial.coe_evalRingHom, Polynomial.eval_prod]
        simp
      rw [heq]
      refine measurable_const.mul (Finset.measurable_sum _ fun t _ ↦ ?_)
      exact Finset.measurable_prod _ fun j _ ↦ hpt_meas.sub ((hZ_meas j).comp measurable_fst)
    have hrat_meas : Measurable (fun q : Ω × ℂ × ℝ ↦
        ‖ratDerivRatio Z k n q.1 (q.2.1 + (q.2.2 : ℂ) * w)‖) := by
      simp_rw [ratDerivRatio_def]
      exact (hevalQ.div (measurable_const.mul hevalP)).norm
    exact measurableSet_le hrat_meas measurable_const
  have heq_set :
      {q : Ω × ℂ × ℝ |
        0 < q.2.2 → ∀ k : ℕ, ∃ M : ℕ, 1 ≤ M ∧
          ∀ n : ℕ, max k 2 ≤ n → ∀ z : ℂ, ‖z - q.2.1‖ = q.2.2 →
            (∀ j ∈ Finset.range n, z ≠ Z j q.1) ∧
              ‖ratDerivRatio Z k n q.1 z‖ ≤ (n : ℝ) ^ (M : ℝ)} =
      {q : Ω × ℂ × ℝ | 0 < q.2.2}ᶜ ∪
        ⋂ k : ℕ, ⋃ M : ℕ, {q : Ω × ℂ × ℝ | 1 ≤ M} ∩
          ⋂ n : ℕ, ⋂ (_ : max k 2 ≤ n),
            ({q : Ω × ℂ × ℝ | ∀ j ∈ Finset.range n, ‖Z j q.1 - q.2.1‖ ≠ q.2.2} ∩
              ⋂ w : D, {q : Ω × ℂ × ℝ |
                ‖ratDerivRatio Z k n q.1 (q.2.1 + (q.2.2 : ℂ) * (w : ℂ))‖ ≤
                  (n : ℝ) ^ (M : ℝ)}) := by
    ext q
    simp only [Set.mem_union, Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_iInter,
      Set.mem_iUnion, Set.mem_inter_iff]
    constructor
    · intro h
      by_cases hr : 0 < q.2.2
      · right
        intro k
        obtain ⟨M, hM1, hM⟩ := h hr k
        refine ⟨M, hM1, fun n hn ↦ ⟨?_, fun w ↦ ?_⟩⟩
        · intro j hj heq_norm
          have h1 := (hM n hn (Z j q.1) heq_norm).1 j hj
          exact h1 rfl
        · have hw_sphere : (w : ℂ) ∈ sphere (0 : ℂ) 1 := (w.1).2
          have hw_norm : ‖(w : ℂ)‖ = 1 := mem_sphere_zero_iff_norm.mp hw_sphere
          have hz_norm : ‖(q.2.1 + (q.2.2 : ℂ) * (w : ℂ)) - q.2.1‖ = q.2.2 := by
            rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le,
              hw_norm, mul_one]
          exact (hM n hn _ hz_norm).2
      · left; exact hr
    · intro h hr k
      rcases h with hnot | hpos
      · exact False.elim (hnot hr)
      · obtain ⟨M, hM1, hM⟩ := hpos k
        refine ⟨M, hM1, fun n hn z hz ↦ ?_⟩
        obtain ⟨hnz, hdense_le⟩ := hM n hn
        have hz_ne : ∀ j ∈ Finset.range n, z ≠ Z j q.1 := by
          intro j hj hzj
          apply hnz j hj
          rw [← hzj, hz]
        refine ⟨hz_ne, ?_⟩
        let w₀ : sphere (0 : ℂ) 1 := ⟨(z - q.2.1) / (q.2.2 : ℂ), by
          simp only [mem_sphere_iff_norm, sub_zero, norm_div, Complex.norm_real,
            Real.norm_of_nonneg hr.le, hz]
          exact div_self hr.ne'⟩
        have hz_repr : q.2.1 + (q.2.2 : ℂ) * (w₀ : ℂ) = z := by
          have hr_c : (q.2.2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
          dsimp only [w₀]
          rw [mul_div_cancel₀ _ hr_c, add_sub_cancel]
        have hcont_P : Continuous (fun w : sphere (0 : ℂ) 1 ↦
            (randPoly Z n q.1).eval (q.2.1 + (q.2.2 : ℂ) * (w : ℂ))) :=
          (randPoly Z n q.1).continuous.comp
            (continuous_const.add (continuous_const.mul continuous_subtype_val))
        have hcont_Q : Continuous (fun w : sphere (0 : ℂ) 1 ↦
            (iteratedDerivPoly Z k n q.1).eval (q.2.1 + (q.2.2 : ℂ) * (w : ℂ))) :=
          (iteratedDerivPoly Z k n q.1).continuous.comp
            (continuous_const.add (continuous_const.mul continuous_subtype_val))
        have hne_P : ∀ w : sphere (0 : ℂ) 1,
            (randPoly Z n q.1).eval (q.2.1 + (q.2.2 : ℂ) * (w : ℂ)) ≠ 0 := by
          intro w
          rw [eval_randPoly]
          refine Finset.prod_ne_zero_iff.mpr fun j hj hsub ↦ ?_
          have hw_norm : ‖(w : ℂ)‖ = 1 := by simp
          apply hnz j hj
          have heq_z : q.2.1 + (q.2.2 : ℂ) * (w : ℂ) = Z j q.1 := sub_eq_zero.mp hsub
          rw [← heq_z, add_sub_cancel_left, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg hr.le, hw_norm, mul_one]
        have hcont_norm : Continuous (fun w : sphere (0 : ℂ) 1 ↦
            ‖ratDerivRatio Z k n q.1 (q.2.1 + (q.2.2 : ℂ) * (w : ℂ))‖) := by
          simp_rw [ratDerivRatio_def]
          exact (hcont_Q.div (continuous_const.mul hcont_P) fun w ↦
            mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)) (hne_P w)).norm
        have hclosed : IsClosed {w : sphere (0 : ℂ) 1 |
            ‖ratDerivRatio Z k n q.1 (q.2.1 + (q.2.2 : ℂ) * (w : ℂ))‖ ≤ (n : ℝ) ^ (M : ℝ)} :=
          isClosed_le hcont_norm continuous_const
        have hsub_D : D ⊆ {w : sphere (0 : ℂ) 1 |
            ‖ratDerivRatio Z k n q.1 (q.2.1 + (q.2.2 : ℂ) * (w : ℂ))‖ ≤ (n : ℝ) ^ (M : ℝ)} := by
          intro w hw
          exact hdense_le ⟨w, hw⟩
        have hmem_w₀ := hclosed.closure_subset_iff.mpr hsub_D (hD_dense w₀)
        simpa [hz_repr] using hmem_w₀
  rw [heq_set]
  have : Countable D := hD_count.to_subtype
  refine MeasurableSet.union
    (measurableSet_lt measurable_const (measurable_snd.comp measurable_snd)).compl ?_
  refine MeasurableSet.iInter fun k ↦ MeasurableSet.iUnion fun M ↦ ?_
  refine MeasurableSet.inter (by by_cases hM : 1 ≤ M <;> simp [hM]) ?_
  refine MeasurableSet.iInter fun n ↦ MeasurableSet.iInter fun _ ↦ ?_
  exact MeasurableSet.inter (hmeas_nz n) (MeasurableSet.iInter fun w ↦ hmeas_pt k M n w)

/-- **Lemma 3.2** (`\label{lem:upper-bound-potential}`): for
$(\mathbb{P} \otimes \lambda_{\mathbb{C}} \otimes \lambda_{\mathbb{R}})$-almost every
$(\omega, a, r) \in \Omega \times \mathbb{C} \times \mathbb{R}$, if $r > 0$ then for every
$k \in \mathbb{N}$ there is $C > 0$ such that for all $n \ge \max(k, 2)$ and all
$z \in C(a, r)$, $z$ is not a root of $P_n$ and $\|S_n(z)\| \le n^C$. -/
theorem upper_bound_potential
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : ℕ → Ω → ℂ} (hZ_meas : ∀ j, Measurable (Z j))
    (hZ_indep : iIndepFun Z P)
    (hZ_ident : ∀ j, IdentDistrib (Z j) (Z 0) P P) :
    ∀ᵐ q : Ω × ℂ × ℝ ∂(P.prod (volume.prod volume)),
      0 < q.2.2 → ∀ k : ℕ, ∃ C : ℝ, 0 < C ∧
        ∀ n : ℕ, max k 2 ≤ n → ∀ z : ℂ, ‖z - q.2.1‖ = q.2.2 →
          (∀ j ∈ Finset.range n, z ≠ Z j q.1) ∧
            ‖ratDerivRatio Z k n q.1 z‖ ≤ (n : ℝ) ^ C := by
  let S : Set (Ω × ℂ × ℝ) := {q : Ω × ℂ × ℝ |
    0 < q.2.2 → ∀ k : ℕ, ∃ M : ℕ, 1 ≤ M ∧
      ∀ n : ℕ, max k 2 ≤ n → ∀ z : ℂ, ‖z - q.2.1‖ = q.2.2 →
        (∀ j ∈ Finset.range n, z ≠ Z j q.1) ∧
          ‖ratDerivRatio Z k n q.1 z‖ ≤ (n : ℝ) ^ (M : ℝ)}
  have hS_meas : MeasurableSet S := measurableSet_circle_poly_bound hZ_meas
  have hfixed : ∀ a : ℂ, ∀ᵐ r : ℝ ∂volume, ∀ᵐ ω ∂P, (ω, a, r) ∈ S := by
    intro a
    filter_upwards [ae_circle_ratDerivRatio_poly_bound_fixed_center hZ_meas hZ_indep hZ_ident a]
      with r hr
    by_cases hr_pos : 0 < r
    · filter_upwards [hr hr_pos] with ω hω _ k
      obtain ⟨C, _, hC⟩ := hω k
      let M : ℕ := ⌈C⌉₊ + 1
      have hM1 : 1 ≤ M := by omega
      have hCM : C ≤ (M : ℝ) := by
        have h1 : C ≤ (⌈C⌉₊ : ℝ) := Nat.le_ceil C
        have h2 : (⌈C⌉₊ : ℝ) ≤ (M : ℝ) := by exact_mod_cast Nat.le_succ _
        linarith
      refine ⟨M, hM1, fun n hn z hz ↦ ?_⟩
      obtain ⟨hz_ne, hS_le⟩ := hC n hn z hz
      refine ⟨hz_ne, hS_le.trans ?_⟩
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by
        have : 1 ≤ n := le_trans (by omega : 1 ≤ max k 2) hn
        exact_mod_cast this
      exact Real.rpow_le_rpow_of_exponent_le hn1 hCM
    · exact Filter.Eventually.of_forall fun _ hpos ↦ False.elim (hr_pos hpos)
  have hprod1 : ∀ a : ℂ, ∀ᵐ rω : ℝ × Ω ∂(volume.prod P), (rω.2, a, rω.1) ∈ S := by
    intro a
    have hm : MeasurableSet {rω : ℝ × Ω | (rω.2, a, rω.1) ∈ S} :=
      (measurable_snd.prodMk (measurable_const.prodMk measurable_fst)) hS_meas
    exact (Measure.ae_prod_iff_ae_ae hm).mpr (hfixed a)
  have hprod2 : ∀ᵐ a_rω : ℂ × (ℝ × Ω) ∂(volume.prod (volume.prod P)),
      (a_rω.2.2, a_rω.1, a_rω.2.1) ∈ S := by
    have hm : MeasurableSet {a_rω : ℂ × (ℝ × Ω) | (a_rω.2.2, a_rω.1, a_rω.2.1) ∈ S} :=
      ((measurable_snd.comp measurable_snd).prodMk
        (measurable_fst.prodMk (measurable_fst.comp measurable_snd))) hS_meas
    exact (Measure.ae_prod_iff_ae_ae hm).mpr (Filter.Eventually.of_forall hprod1)
  have hnull_arw : (volume.prod (volume.prod P))
      {a_rω : ℂ × (ℝ × Ω) | (a_rω.2.2, a_rω.1, a_rω.2.1) ∈ S}ᶜ = 0 :=
    ae_iff.mp hprod2
  have hnull_S : (P.prod (volume.prod volume)) Sᶜ = 0 := by
    have hm_ar : ∀ ω : Ω,
        Measurable (fun ar : ℂ × ℝ ↦ Sᶜ.indicator (1 : Ω × ℂ × ℝ → ℝ≥0∞) (ω, ar.1, ar.2)) :=
      fun _ ↦ (measurable_const.indicator hS_meas.compl).comp
        (measurable_const.prodMk (measurable_fst.prodMk measurable_snd))
    have hton1 : (P.prod (volume.prod volume)) Sᶜ =
        ∫⁻ ω : Ω, ∫⁻ a : ℂ, ∫⁻ r : ℝ, Sᶜ.indicator 1 (ω, a, r) ∂volume ∂volume ∂P := by
      rw [← lintegral_indicator_one hS_meas.compl, lintegral_prod (Sᶜ.indicator 1)
        (measurable_const.indicator hS_meas.compl).aemeasurable]
      refine lintegral_congr fun ω ↦ ?_
      exact lintegral_prod (fun ar : ℂ × ℝ ↦ Sᶜ.indicator 1 (ω, ar.1, ar.2)) (hm_ar ω).aemeasurable
    have hton2 : (volume.prod (volume.prod P))
        {a_rω : ℂ × (ℝ × Ω) | (a_rω.2.2, a_rω.1, a_rω.2.1) ∈ S}ᶜ =
        ∫⁻ a : ℂ, ∫⁻ r : ℝ, ∫⁻ ω : Ω, Sᶜ.indicator 1 (ω, a, r) ∂P ∂volume ∂volume := by
      let T : Set (ℂ × (ℝ × Ω)) := {a_rω : ℂ × (ℝ × Ω) | (a_rω.2.2, a_rω.1, a_rω.2.1) ∈ S}ᶜ
      have hT_meas : MeasurableSet T :=
        (((measurable_snd.comp measurable_snd).prodMk
          (measurable_fst.prodMk (measurable_fst.comp measurable_snd))) hS_meas).compl
      have hm_rw : ∀ a : ℂ,
          Measurable (fun rω : ℝ × Ω ↦ T.indicator (1 : ℂ × ℝ × Ω → ℝ≥0∞) (a, rω.1, rω.2)) :=
        fun _ ↦ (measurable_const.indicator hT_meas).comp
          (measurable_const.prodMk (measurable_fst.prodMk measurable_snd))
      rw [← lintegral_indicator_one hT_meas, lintegral_prod (T.indicator 1)
        (measurable_const.indicator hT_meas).aemeasurable]
      refine lintegral_congr fun a ↦ ?_
      rw [lintegral_prod (fun rω : ℝ × Ω ↦ T.indicator 1 (a, rω.1, rω.2)) (hm_rw a).aemeasurable]
      refine lintegral_congr fun r ↦ lintegral_congr fun ω ↦ ?_
      by_cases hmem : (ω, a, r) ∈ S <;> simp [T, hmem]
    have hswap_all :
        (∫⁻ ω : Ω, ∫⁻ a : ℂ, ∫⁻ r : ℝ, Sᶜ.indicator 1 (ω, a, r) ∂volume ∂volume ∂P) =
        (∫⁻ a : ℂ, ∫⁻ r : ℝ, ∫⁻ ω : Ω, Sᶜ.indicator 1 (ω, a, r) ∂P ∂volume ∂volume) := by
      have hm_ω_ar : AEMeasurable (Function.uncurry fun (ω : Ω) (a : ℂ) ↦
          ∫⁻ r : ℝ, Sᶜ.indicator 1 (ω, a, r) ∂volume) (P.prod volume) := by
        have hm3 : Measurable (fun q : (Ω × ℂ) × ℝ ↦
            Sᶜ.indicator (1 : Ω × ℂ × ℝ → ℝ≥0∞) (q.1.1, q.1.2, q.2)) :=
          (measurable_const.indicator hS_meas.compl).comp
            ((measurable_fst.comp measurable_fst).prodMk
              ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
        exact hm3.lintegral_prod_right'.aemeasurable
      rw [lintegral_lintegral_swap hm_ω_ar]
      refine lintegral_congr fun a ↦ ?_
      have hm_ω_r : AEMeasurable (Function.uncurry fun (ω : Ω) (r : ℝ) ↦
          Sᶜ.indicator (1 : Ω × ℂ × ℝ → ℝ≥0∞) (ω, a, r)) (P.prod volume) := by
        have hm2 : Measurable (fun q : Ω × ℝ ↦
            Sᶜ.indicator (1 : Ω × ℂ × ℝ → ℝ≥0∞) (q.1, a, q.2)) :=
          (measurable_const.indicator hS_meas.compl).comp
            (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))
        exact hm2.aemeasurable
      exact lintegral_lintegral_swap hm_ω_r
    rw [hton1, hswap_all, ← hton2, hnull_arw]
  have hae_S : ∀ᵐ q : Ω × ℂ × ℝ ∂(P.prod (volume.prod volume)), q ∈ S := ae_iff.mpr hnull_S
  filter_upwards [hae_S] with q hq hr k
  obtain ⟨M, hM1, hM⟩ := hq hr k
  refine ⟨(M : ℝ), Nat.cast_pos.mpr (by omega), hM⟩

private lemma complex_volume_preimage_norm_null {N : Set ℝ} (hN_meas : MeasurableSet N)
    (hN0 : volume N = 0) :
    volume {u : ℂ | ‖u‖ ∈ N} = 0 := by
  have hreal_pos : ∀ (y : ℝ) (M : ℕ), 1 ≤ M →
      volume {x : ℝ | x ∈ Set.Icc (1 / (M : ℝ)) (M : ℝ) ∧ Real.sqrt (x ^ 2 + y ^ 2) ∈ N} = 0 := by
    intro y M hM1
    have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
    let c : ℝ := (1 / (M : ℝ)) / Real.sqrt ((M : ℝ) ^ 2 + y ^ 2)
    have hsqrt_pos : 0 < Real.sqrt ((M : ℝ) ^ 2 + y ^ 2) :=
      Real.sqrt_pos.mpr (by positivity)
    have hc_pos : 0 < c := div_pos (one_div_pos.mpr hM_pos) hsqrt_pos
    let f : Set.Icc (1 / (M : ℝ)) (M : ℝ) → ℝ := fun x ↦ Real.sqrt ((x : ℝ) ^ 2 + y ^ 2)
    have hanti : AntilipschitzWith (Real.toNNReal c⁻¹) f := by
      refine AntilipschitzWith.of_le_mul_dist fun x₁ x₂ ↦ ?_
      rw [Real.coe_toNNReal _ (inv_nonneg.mpr hc_pos.le)]
      have hd1 : dist x₁ x₂ = |(x₁ : ℝ) - (x₂ : ℝ)| := Real.dist_eq (x₁ : ℝ) (x₂ : ℝ)
      have hd2 : dist (f x₁) (f x₂) = |f x₁ - f x₂| := Real.dist_eq (f x₁) (f x₂)
      rw [hd1, hd2]
      have hx₁_ge : 1 / (M : ℝ) ≤ (x₁ : ℝ) := x₁.2.1
      have hx₁_le : (x₁ : ℝ) ≤ (M : ℝ) := x₁.2.2
      have hx₂_ge : 1 / (M : ℝ) ≤ (x₂ : ℝ) := x₂.2.1
      have hx₂_le : (x₂ : ℝ) ≤ (M : ℝ) := x₂.2.2
      have hx₁_nonneg : 0 ≤ (x₁ : ℝ) := le_trans (by positivity) hx₁_ge
      have hx₂_nonneg : 0 ≤ (x₂ : ℝ) := le_trans (by positivity) hx₂_ge
      have hs₁_nonneg : 0 ≤ f x₁ := Real.sqrt_nonneg _
      have hs₂_nonneg : 0 ≤ f x₂ := Real.sqrt_nonneg _
      have hsq₁ : (x₁ : ℝ) ^ 2 ≤ (M : ℝ) ^ 2 := by nlinarith
      have hsq₂ : (x₂ : ℝ) ^ 2 ≤ (M : ℝ) ^ 2 := by nlinarith
      have hs₁_le : f x₁ ≤ Real.sqrt ((M : ℝ) ^ 2 + y ^ 2) :=
        Real.sqrt_le_sqrt (by linarith)
      have hs₂_le : f x₂ ≤ Real.sqrt ((M : ℝ) ^ 2 + y ^ 2) :=
        Real.sqrt_le_sqrt (by linarith)
      have hsum_s_le : f x₁ + f x₂ ≤ 2 * Real.sqrt ((M : ℝ) ^ 2 + y ^ 2) := by linarith
      have hsum_x_ge : 2 * (1 / (M : ℝ)) ≤ (x₁ : ℝ) + (x₂ : ℝ) := by linarith
      have hsq_diff : (f x₁ - f x₂) * (f x₁ + f x₂) =
          ((x₁ : ℝ) - (x₂ : ℝ)) * ((x₁ : ℝ) + (x₂ : ℝ)) := by
        have h1 : f x₁ ^ 2 = (x₁ : ℝ) ^ 2 + y ^ 2 := Real.sq_sqrt (by positivity)
        have h2 : f x₂ ^ 2 = (x₂ : ℝ) ^ 2 + y ^ 2 := Real.sq_sqrt (by positivity)
        linear_combination h1 - h2
      have habs_diff : |f x₁ - f x₂| * (f x₁ + f x₂) =
          |(x₁ : ℝ) - (x₂ : ℝ)| * ((x₁ : ℝ) + (x₂ : ℝ)) := by
        have h1 := congrArg abs hsq_diff
        have hs_sum : 0 ≤ f x₁ + f x₂ := add_nonneg hs₁_nonneg hs₂_nonneg
        have hx_sum : 0 ≤ (x₁ : ℝ) + (x₂ : ℝ) := add_nonneg hx₁_nonneg hx₂_nonneg
        rw [abs_mul, abs_mul, abs_of_nonneg hs_sum, abs_of_nonneg hx_sum] at h1
        exact h1
      have hmul_le : |(x₁ : ℝ) - (x₂ : ℝ)| * (2 * (1 / (M : ℝ))) ≤
          |f x₁ - f x₂| * (2 * Real.sqrt ((M : ℝ) ^ 2 + y ^ 2)) := by
        calc
          |(x₁ : ℝ) - (x₂ : ℝ)| * (2 * (1 / (M : ℝ))) ≤
              |(x₁ : ℝ) - (x₂ : ℝ)| * ((x₁ : ℝ) + (x₂ : ℝ)) :=
            mul_le_mul_of_nonneg_left hsum_x_ge (abs_nonneg _)
          _ = |f x₁ - f x₂| * (f x₁ + f x₂) := habs_diff.symm
          _ ≤ |f x₁ - f x₂| * (2 * Real.sqrt ((M : ℝ) ^ 2 + y ^ 2)) :=
            mul_le_mul_of_nonneg_left hsum_s_le (abs_nonneg _)
      rw [inv_mul_eq_div, le_div_iff₀ hc_pos]
      dsimp only [c]
      rw [mul_div_assoc', div_le_iff₀ hsqrt_pos]
      linarith
    have h_img_null : μH[1] (f '' (f ⁻¹' N)) = 0 := by
      have h1 : μH[1] (f '' (f ⁻¹' N)) ≤ μH[1] N :=
        measure_mono (Set.image_preimage_subset f N)
      rw [← hausdorffMeasure_real] at hN0
      rw [hN0] at h1
      exact nonpos_iff_eq_zero.mp h1
    have h_sub_haus : μH[1] (f ⁻¹' N) = 0 := by
      have hle := hanti.hausdorffMeasure_preimage_le (by norm_num : (0 : ℝ) ≤ 1) (f '' (f ⁻¹' N))
      rw [ENNReal.rpow_one] at hle
      have hpre : f ⁻¹' N ⊆ f ⁻¹' (f '' (f ⁻¹' N)) := Set.subset_preimage_image f _
      have h0 : μH[1] (f ⁻¹' N) ≤ 0 := by
        calc
          μH[1] (f ⁻¹' N) ≤ μH[1] (f ⁻¹' (f '' (f ⁻¹' N))) := measure_mono hpre
          _ ≤ (Real.toNNReal c⁻¹ : ℝ≥0∞) * μH[1] (f '' (f ⁻¹' N)) := hle
          _ = 0 := by rw [h_img_null, mul_zero]
      exact nonpos_iff_eq_zero.mp h0
    have h_val_haus : μH[1] (((↑) : Set.Icc (1 / (M : ℝ)) (M : ℝ) → ℝ) '' (f ⁻¹' N)) = 0 := by
      have hlip : LipschitzWith 1 ((↑) : Set.Icc (1 / (M : ℝ)) (M : ℝ) → ℝ) :=
        LipschitzWith.subtype_val _
      have hle := hlip.hausdorffMeasure_image_le (by norm_num : (0 : ℝ) ≤ 1) (f ⁻¹' N)
      rw [h_sub_haus, mul_zero] at hle
      exact nonpos_iff_eq_zero.mp hle
    have himg_eq : ((↑) : Set.Icc (1 / (M : ℝ)) (M : ℝ) → ℝ) '' (f ⁻¹' N) =
        {x : ℝ | x ∈ Set.Icc (1 / (M : ℝ)) (M : ℝ) ∧ Real.sqrt (x ^ 2 + y ^ 2) ∈ N} := by
      ext x
      simp only [Set.mem_image, Set.mem_preimage, Set.mem_ofPred_eq, Subtype.exists]
      exact ⟨fun ⟨a, ha, haN, hax⟩ ↦ hax ▸ ⟨ha, haN⟩, fun ⟨hx, hxN⟩ ↦ ⟨x, hx, hxN, rfl⟩⟩
    rw [← hausdorffMeasure_real, ← himg_eq]
    exact h_val_haus
  have hreal_all : ∀ y : ℝ, volume {x : ℝ | Real.sqrt (x ^ 2 + y ^ 2) ∈ N} = 0 := by
    intro y
    have hpos_set : volume {x : ℝ | 0 < x ∧ Real.sqrt (x ^ 2 + y ^ 2) ∈ N} = 0 := by
      have hunion : {x : ℝ | 0 < x ∧ Real.sqrt (x ^ 2 + y ^ 2) ∈ N} ⊆
          ⋃ M : ℕ, ⋃ (_ : 1 ≤ M),
            {x : ℝ | x ∈ Set.Icc (1 / (M : ℝ)) (M : ℝ) ∧ Real.sqrt (x ^ 2 + y ^ 2) ∈ N} := by
        intro x ⟨hx_pos, hxN⟩
        obtain ⟨M₁, hM₁⟩ := exists_nat_gt x
        obtain ⟨M₂, hM₂⟩ := exists_nat_gt x⁻¹
        let M : ℕ := max (max M₁ M₂) 1
        refine Set.mem_iUnion.mpr ⟨M, Set.mem_iUnion.mpr ⟨le_max_right _ _, ⟨⟨?_, ?_⟩, hxN⟩⟩⟩
        · have hM_ge2 : (M₂ : ℝ) ≤ (M : ℝ) := by
            exact_mod_cast le_trans (le_max_right M₁ M₂) (le_max_left _ 1)
          have hxinv : x⁻¹ < (M : ℝ) := lt_of_lt_of_le hM₂ hM_ge2
          rw [one_div, inv_le_comm₀ (by positivity) hx_pos]
          exact hxinv.le
        · have hM_ge1 : (M₁ : ℝ) ≤ (M : ℝ) := by
            exact_mod_cast le_trans (le_max_left M₁ M₂) (le_max_left _ 1)
          exact le_trans hM₁.le hM_ge1
      refine measure_mono_null hunion ?_
      refine measure_iUnion_null fun M ↦ measure_iUnion_null fun hM ↦ ?_
      exact hreal_pos y M hM
    have hneg_set : volume {x : ℝ | x < 0 ∧ Real.sqrt (x ^ 2 + y ^ 2) ∈ N} = 0 := by
      have hm_pos_set : MeasurableSet {x : ℝ | 0 < x ∧ Real.sqrt (x ^ 2 + y ^ 2) ∈ N} :=
        (measurableSet_lt measurable_const measurable_id).inter
          (hN_meas.preimage (Real.continuous_sqrt.measurable.comp (by fun_prop)))
      have hpre : {x : ℝ | x < 0 ∧ Real.sqrt (x ^ 2 + y ^ 2) ∈ N} =
          Neg.neg ⁻¹' {x : ℝ | 0 < x ∧ Real.sqrt (x ^ 2 + y ^ 2) ∈ N} := by
        ext x
        simp
      rw [hpre, (Measure.measurePreserving_neg (volume : Measure ℝ)).measure_preimage
        hm_pos_set.nullMeasurableSet]
      exact hpos_set
    have hsub : {x : ℝ | Real.sqrt (x ^ 2 + y ^ 2) ∈ N} ⊆
        {x : ℝ | 0 < x ∧ Real.sqrt (x ^ 2 + y ^ 2) ∈ N} ∪
          ({0} ∪ {x : ℝ | x < 0 ∧ Real.sqrt (x ^ 2 + y ^ 2) ∈ N}) := by
      intro x hx
      rcases lt_trichotomy x 0 with hlt | rfl | hgt
      · right; right; exact ⟨hlt, hx⟩
      · right; left; rfl
      · left; exact ⟨hgt, hx⟩
    refine measure_mono_null hsub ?_
    rw [measure_union_null_iff, measure_union_null_iff]
    exact ⟨hpos_set, measure_singleton 0, hneg_set⟩
  have hprod_null : (volume.prod volume)
      {p : ℝ × ℝ | Real.sqrt (p.1 ^ 2 + p.2 ^ 2) ∈ N} = 0 := by
    have hm : MeasurableSet {p : ℝ × ℝ | Real.sqrt (p.1 ^ 2 + p.2 ^ 2) ∈ N} :=
      hN_meas.preimage (Real.continuous_sqrt.measurable.comp (by fun_prop))
    rw [Measure.measure_prod_null hm]
    refine Filter.Eventually.of_forall fun x : ℝ ↦ ?_
    have hfib : Prod.mk x ⁻¹' {p : ℝ × ℝ | Real.sqrt (p.1 ^ 2 + p.2 ^ 2) ∈ N} =
        {y : ℝ | Real.sqrt (y ^ 2 + x ^ 2) ∈ N} := by
      ext y
      simp [add_comm]
    dsimp only
    rw [hfib]
    exact hreal_all x
  have hpre_c : {u : ℂ | ‖u‖ ∈ N} =
      ⇑Complex.measurableEquivRealProd ⁻¹' {p : ℝ × ℝ | Real.sqrt (p.1 ^ 2 + p.2 ^ 2) ∈ N} := by
    ext u
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Complex.measurableEquivRealProd_apply]
    have hnorm : ‖u‖ = Real.sqrt (u.re ^ 2 + u.im ^ 2) := by
      rw [Complex.norm_def, Complex.normSq_apply]
      ring_nf
    rw [hnorm]
  have hm_prod : NullMeasurableSet {p : ℝ × ℝ | Real.sqrt (p.1 ^ 2 + p.2 ^ 2) ∈ N}
      (volume.prod volume) :=
    (hN_meas.preimage (Real.continuous_sqrt.measurable.comp (by fun_prop))).nullMeasurableSet
  rw [hpre_c, Complex.volume_preserving_equiv_real_prod.measure_preimage hm_prod]
  exact hprod_null

private lemma apollonius_pullback_null {a c : ℂ} (hac : ‖a‖ ≠ ‖c‖)
    {N : Set (ℂ × ℝ)} (hN_meas : MeasurableSet N) (hN0 : (volume.prod volume) N = 0) :
    (volume.prod volume)
      {bd : ℂ × ℂ | (apolloniusCenter a bd.1 c bd.2, apolloniusRadius a bd.1 c bd.2) ∈ N} = 0 := by
  have hD_ne : ‖a‖ ^ 2 - ‖c‖ ^ 2 ≠ 0 := by
    intro h0
    have hsq : ‖a‖ ^ 2 = ‖c‖ ^ 2 := sub_eq_zero.mp h0
    exact hac (by nlinarith [norm_nonneg a, norm_nonneg c])
  let D : ℝ := ‖a‖ ^ 2 - ‖c‖ ^ 2
  let Dc : ℂ := (D : ℂ)
  have hDc_ne : Dc ≠ 0 := Complex.ofReal_ne_zero.mpr hD_ne
  let K : Set (ℂ × ℂ) :=
    {uv : ℂ × ℂ | (uv.2 / Dc, ‖uv.1‖ / |D|) ∈ N}
  have hK_meas : MeasurableSet K := by
    refine hN_meas.preimage (Measurable.prodMk ?_ ?_)
    · exact measurable_snd.div_const Dc
    · exact measurable_fst.norm.div_const _
  have hae_v : ∀ᵐ v : ℂ ∂volume, volume {r : ℝ | (v / Dc, r) ∈ N} = 0 := by
    have hm_vr : MeasurableSet {vr : ℂ × ℝ | (vr.1 / Dc, vr.2) ∈ N} :=
      hN_meas.preimage ((measurable_fst.div_const Dc).prodMk measurable_snd)
    have hnull_vr : (volume.prod volume) {vr : ℂ × ℝ | (vr.1 / Dc, vr.2) ∈ N} = 0 := by
      have hpre_eq : {vr : ℂ × ℝ | (vr.1 / Dc, vr.2) ∈ N} =
          (fun vr : ℂ × ℝ ↦ (vr.1 / Dc, vr.2)) ⁻¹' N := rfl
      have hmap_eq : Measure.map (fun vr : ℂ × ℝ ↦ (vr.1 / Dc, vr.2)) (volume.prod volume) =
          (Measure.map (fun v : ℂ ↦ v / Dc) volume).prod volume := by
        have h1 : (fun vr : ℂ × ℝ ↦ (vr.1 / Dc, vr.2)) =
            Prod.map (fun v : ℂ ↦ v / Dc) id := rfl
        have hm1 : Measurable (fun v : ℂ ↦ v / Dc) := measurable_id.div_const Dc
        have h2 := (Measure.map_prod_map (volume : Measure ℂ) (volume : Measure ℝ)
          hm1 measurable_id).symm
        rw [Measure.map_id] at h2
        rw [h1, h2]
      rw [hpre_eq,
        ← Measure.map_apply ((measurable_fst.div_const Dc).prodMk measurable_snd) hN_meas,
        hmap_eq]
      have hdiv_eq : (fun v : ℂ ↦ v / Dc) = fun v : ℂ ↦ D⁻¹ • v := by
        ext v
        rw [div_eq_inv_mul, Complex.real_smul, Complex.ofReal_inv]
      have hmap_v : Measure.map (fun v : ℂ ↦ v / Dc) volume =
          ENNReal.ofReal |D ^ Module.finrank ℝ ℂ| • volume := by
        rw [hdiv_eq]
        ext s hs
        rw [Measure.map_apply (measurable_const_smul _) hs, smul_apply, smul_eq_mul]
        have hpre_s : (fun v : ℂ ↦ D⁻¹ • v) ⁻¹' s = D • s := by
          ext v
          change D⁻¹ • v ∈ s ↔ v ∈ D • s
          exact (@Set.mem_smul_set_iff_inv_smul_mem₀ ℝ ℂ _ _ D hD_ne s v).symm
        rw [hpre_s, Measure.addHaar_smul volume D s]
      rw [hmap_v, Measure.prod_smul_left, smul_apply, smul_eq_mul, hN0, mul_zero]
    have hae := (Measure.measure_prod_null hm_vr).mp hnull_vr
    filter_upwards [hae] with v hv
    simpa [Pi.zero_apply] using hv
  have hK_null : (volume.prod volume) K = 0 := by
    have hton : (volume.prod volume) K =
        ∫⁻ v : ℂ, volume {u : ℂ | (u, v) ∈ K} ∂volume := by
      rw [Measure.prod_apply_symm hK_meas]
      rfl
    rw [hton, lintegral_congr_ae (hae_v.mono fun v hv ↦ ?_), lintegral_zero]
    have hfib : {u : ℂ | (u, v) ∈ K} =
        {u : ℂ | ‖u‖ ∈ (fun r : ℝ ↦ r / |D|) ⁻¹' {r | (v / Dc, r) ∈ N}} := by
      ext u; simp [K]
    rw [hfib]
    have hm_r : MeasurableSet {r : ℝ | (v / Dc, r) ∈ N} :=
      hN_meas.preimage (measurable_const.prodMk measurable_id)
    have hnull_r : volume ((fun r : ℝ ↦ r / |D|) ⁻¹' {r | (v / Dc, r) ∈ N}) = 0 := by
      have hdiv_r : (fun r : ℝ ↦ r / |D|) = fun r : ℝ ↦ |D|⁻¹ • r := by
        ext r; simp [div_eq_inv_mul, mul_comm]
      rw [hdiv_r]
      have hpre_r : (fun r : ℝ ↦ |D|⁻¹ • r) ⁻¹' {r | (v / Dc, r) ∈ N} =
          |D| • {r : ℝ | (v / Dc, r) ∈ N} := by
        ext r
        change |D|⁻¹ • r ∈ {r | (v / Dc, r) ∈ N} ↔ r ∈ |D| • {r | (v / Dc, r) ∈ N}
        exact (@Set.mem_smul_set_iff_inv_smul_mem₀ ℝ ℝ _ _ |D|
          (abs_ne_zero.mpr hD_ne) {r | (v / Dc, r) ∈ N} r).symm
      rw [hpre_r, Measure.addHaar_smul volume |D| _, hv, mul_zero]
    exact complex_volume_preimage_norm_null (hm_r.preimage (measurable_id.div_const _)) hnull_r
  let e : (ℂ × ℂ) ≃ₗ[ℝ] (ℂ × ℂ) :=
    { toFun := fun bd ↦ (a * bd.2 - bd.1 * c, starRingEnd ℂ c * bd.2 - starRingEnd ℂ a * bd.1)
      map_add' := fun bd₁ bd₂ ↦ by
        ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> ring
      map_smul' := fun r bd ↦ by
        ext
        · simp only [Prod.smul_fst, Prod.smul_snd, Complex.real_smul, RingHom.id_apply]
          ring
        · simp only [Prod.smul_fst, Prod.smul_snd, Complex.real_smul, RingHom.id_apply]
          ring
      invFun := fun uv ↦
        ((starRingEnd ℂ c * uv.1 - a * uv.2) / Dc, (starRingEnd ℂ a * uv.1 - c * uv.2) / Dc)
      left_inv := fun bd ↦ by
        ext
        · dsimp only
          have hid : starRingEnd ℂ c * (a * bd.2 - bd.1 * c) -
              a * (starRingEnd ℂ c * bd.2 - starRingEnd ℂ a * bd.1) = Dc * bd.1 := by
            have ha_sq : a * starRingEnd ℂ a = (‖a‖ : ℂ) ^ 2 := by
              rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
            have hc_sq : c * starRingEnd ℂ c = (‖c‖ : ℂ) ^ 2 := by
              rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
            dsimp only [Dc, D]
            push_cast
            linear_combination bd.1 * ha_sq - bd.1 * hc_sq
          rw [hid, mul_div_cancel_left₀ _ hDc_ne]
        · dsimp only
          have hid : starRingEnd ℂ a * (a * bd.2 - bd.1 * c) -
              c * (starRingEnd ℂ c * bd.2 - starRingEnd ℂ a * bd.1) = Dc * bd.2 := by
            have ha_sq : starRingEnd ℂ a * a = (‖a‖ : ℂ) ^ 2 := by
              rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
            have hc_sq : starRingEnd ℂ c * c = (‖c‖ : ℂ) ^ 2 := by
              rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
            dsimp only [Dc, D]
            push_cast
            linear_combination bd.2 * ha_sq - bd.2 * hc_sq
          rw [hid, mul_div_cancel_left₀ _ hDc_ne]
      right_inv := fun uv ↦ by
        ext
        · dsimp only
          have hid : a * ((starRingEnd ℂ a * uv.1 - c * uv.2) / Dc) -
              ((starRingEnd ℂ c * uv.1 - a * uv.2) / Dc) * c = uv.1 := by
            have ha_sq : a * starRingEnd ℂ a = (‖a‖ : ℂ) ^ 2 := by
              rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
            have hc_sq : starRingEnd ℂ c * c = (‖c‖ : ℂ) ^ 2 := by
              rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
            field_simp [hDc_ne]
            dsimp only [Dc, D]
            push_cast
            linear_combination uv.1 * ha_sq - uv.1 * hc_sq
          exact hid
        · dsimp only
          have hid : starRingEnd ℂ c * ((starRingEnd ℂ a * uv.1 - c * uv.2) / Dc) -
              starRingEnd ℂ a * ((starRingEnd ℂ c * uv.1 - a * uv.2) / Dc) = uv.2 := by
            have ha_sq : starRingEnd ℂ a * a = (‖a‖ : ℂ) ^ 2 := by
              rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
            have hc_sq : starRingEnd ℂ c * c = (‖c‖ : ℂ) ^ 2 := by
              rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
            field_simp [hDc_ne]
            dsimp only [Dc, D]
            push_cast
            linear_combination uv.2 * ha_sq - uv.2 * hc_sq
          exact hid }
  have hpre_K :
      {bd : ℂ × ℂ | (apolloniusCenter a bd.1 c bd.2, apolloniusRadius a bd.1 c bd.2) ∈ N} =
      e ⁻¹' K := by
    ext bd
    dsimp only [Set.mem_ofPred_eq, Set.mem_preimage, K, e, Dc, D]
    rw [apolloniusCenter_def, apolloniusRadius_def]
    simp
  rw [hpre_K, Measure.addHaar_preimage_linearEquiv (volume.prod volume) e K, hK_null, mul_zero]

/-- **Lemma 3.2 (Möbius pullback)** (`\label{lem:upper-bound-potential}`): for
$(\mathbb{P} \otimes \lambda_{\mathbb{C}}^{\otimes 4})$-almost every $(\omega, (a, b, c, d))$,
$ad - bc \ne 0$, $a \ne 0$, $c \ne 0$, $\|a\| \ne \|c\|$, and for every $k \in \mathbb{N}$ there is
$C > 0$ such that for all $n \ge \max(k, 2)$ and all $w \in C(0, 1)$ with $a - cw \ne 0$,
$\psi^{-1}(w) = (dw - b)/(a - cw)$ is not a root of $P_n$ and $\|S_n(\psi^{-1}(w))\| \le n^C$. -/
theorem upper_bound_potential_mobius
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : ℕ → Ω → ℂ} (hZ_meas : ∀ j, Measurable (Z j))
    (hZ_indep : iIndepFun Z P)
    (hZ_ident : ∀ j, IdentDistrib (Z j) (Z 0) P P) :
    ∀ᵐ q : Ω × (ℂ × ℂ × ℂ × ℂ) ∂(P.prod (volume.prod (volume.prod (volume.prod volume)))),
      let a := q.2.1
      let b := q.2.2.1
      let c := q.2.2.2.1
      let d := q.2.2.2.2
      a * d - b * c ≠ 0 ∧ a ≠ 0 ∧ c ≠ 0 ∧ ‖a‖ ≠ ‖c‖ ∧
      ∀ k : ℕ, ∃ C : ℝ, 0 < C ∧
        ∀ n : ℕ, max k 2 ≤ n → ∀ w ∈ sphere (0 : ℂ) 1, a - c * w ≠ 0 →
          (∀ j ∈ Finset.range n, (d * w - b) / (a - c * w) ≠ Z j q.1) ∧
            ‖ratDerivRatio Z k n q.1 ((d * w - b) / (a - c * w))‖ ≤ (n : ℝ) ^ C := by
  let S : Set (Ω × ℂ × ℝ) := {q : Ω × ℂ × ℝ |
    0 < q.2.2 → ∀ k : ℕ, ∃ M : ℕ, 1 ≤ M ∧
      ∀ n : ℕ, max k 2 ≤ n → ∀ z : ℂ, ‖z - q.2.1‖ = q.2.2 →
        (∀ j ∈ Finset.range n, z ≠ Z j q.1) ∧
          ‖ratDerivRatio Z k n q.1 z‖ ≤ (n : ℝ) ^ (M : ℝ)}
  have hS_meas : MeasurableSet S := measurableSet_circle_poly_bound hZ_meas
  have hS_null : (P.prod (volume.prod volume)) Sᶜ = 0 := by
    change (P.prod (volume.prod volume)) {q | ¬ q ∈ S} = 0
    rw [← ae_iff]
    filter_upwards [upper_bound_potential hZ_meas hZ_indep hZ_ident] with q hq hr k
    obtain ⟨C, _, hC⟩ := hq hr k
    let M : ℕ := ⌈C⌉₊ + 1
    have hCM : C ≤ (M : ℝ) := by
      have h1 : C ≤ (⌈C⌉₊ : ℝ) := Nat.le_ceil C
      have h2 : (⌈C⌉₊ : ℝ) ≤ (M : ℝ) := by exact_mod_cast Nat.le_succ _
      linarith
    refine ⟨M, by omega, fun n hn z hz ↦ ?_⟩
    obtain ⟨hz_ne, hS_le⟩ := hC n hn z hz
    refine ⟨hz_ne, hS_le.trans ?_⟩
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by
      have : 1 ≤ n := le_trans (by omega : 1 ≤ max k 2) hn
      exact_mod_cast this
    exact Real.rpow_le_rpow_of_exponent_le hn1 hCM
  have hae_ω_S : ∀ᵐ ω : Ω ∂P, (volume.prod volume) {zr : ℂ × ℝ | (ω, zr) ∉ S} = 0 := by
    have h1 := (Measure.measure_prod_null hS_meas.compl).mp hS_null
    filter_upwards [h1] with ω hω
    have heq : {zr : ℂ × ℝ | (ω, zr) ∉ S} = (Prod.mk ω ⁻¹' S)ᶜ := rfl
    rw [heq]
    exact hω
  let Bad : Set (Ω × (ℂ × ℂ × ℂ × ℂ)) := {q |
    ¬ (q.2.1 * q.2.2.2.2 - q.2.2.1 * q.2.2.2.1 ≠ 0 ∧ q.2.1 ≠ 0 ∧ q.2.2.2.1 ≠ 0 ∧
      ‖q.2.1‖ ≠ ‖q.2.2.2.1‖ ∧
      (q.1, apolloniusCenter q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2,
        apolloniusRadius q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2) ∈ S)}
  have hap_meas : Measurable (fun q : Ω × (ℂ × ℂ × ℂ × ℂ) ↦
      (q.1, apolloniusCenter q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2,
        apolloniusRadius q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2)) := by
    refine measurable_fst.prodMk (Measurable.prodMk ?_ ?_)
    · simp_rw [apolloniusCenter_def]
      fun_prop
    · simp_rw [apolloniusRadius_def]
      fun_prop
  have hBad_meas : MeasurableSet Bad := by
    have hm_det : MeasurableSet
        {q : Ω × (ℂ × ℂ × ℂ × ℂ) | q.2.1 * q.2.2.2.2 - q.2.2.1 * q.2.2.2.1 ≠ 0} :=
      ((measurableSet_singleton (0 : ℂ)).preimage (by fun_prop)).compl
    have hm_a : MeasurableSet {q : Ω × (ℂ × ℂ × ℂ × ℂ) | q.2.1 ≠ 0} :=
      ((measurableSet_singleton (0 : ℂ)).preimage (measurable_fst.comp measurable_snd)).compl
    have hm_c : MeasurableSet {q : Ω × (ℂ × ℂ × ℂ × ℂ) | q.2.2.2.1 ≠ 0} :=
      ((measurableSet_singleton (0 : ℂ)).preimage
        (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))).compl
    have hm_ac : MeasurableSet {q : Ω × (ℂ × ℂ × ℂ × ℂ) | ‖q.2.1‖ ≠ ‖q.2.2.2.1‖} := by
      have hm_diff : Measurable (fun q : Ω × (ℂ × ℂ × ℂ × ℂ) ↦ ‖q.2.1‖ - ‖q.2.2.2.1‖) := by
        fun_prop
      have heq : {q : Ω × (ℂ × ℂ × ℂ × ℂ) | ‖q.2.1‖ ≠ ‖q.2.2.2.1‖} =
          ((fun q : Ω × (ℂ × ℂ × ℂ × ℂ) ↦ ‖q.2.1‖ - ‖q.2.2.2.1‖) ⁻¹' {0})ᶜ := by
        ext q; simp [sub_eq_zero]
      rw [heq]
      exact ((measurableSet_singleton (0 : ℝ)).preimage hm_diff).compl
    exact (hm_det.inter (hm_a.inter (hm_c.inter (hm_ac.inter (hap_meas hS_meas))))).compl
  have hBad_null : (P.prod (volume.prod (volume.prod (volume.prod volume)))) Bad = 0 := by
    rw [Measure.measure_prod_null hBad_meas]
    filter_upwards [hae_ω_S] with ω hω_S
    have hω_S_meas : MeasurableSet {zr : ℂ × ℝ | (ω, zr) ∉ S} :=
      (hS_meas.compl).preimage (measurable_const.prodMk measurable_id)
    have hton_abcd : (volume.prod (volume.prod (volume.prod volume)))
        {abcd : ℂ × ℂ × ℂ × ℂ | (ω, abcd) ∈ Bad} =
        ∫⁻ a : ℂ, ∫⁻ c : ℂ, ∫⁻ bd : ℂ × ℂ,
          ({abcd : ℂ × ℂ × ℂ × ℂ | (ω, abcd) ∈ Bad}).indicator 1 (a, bd.1, c, bd.2)
          ∂(volume.prod volume) ∂volume ∂volume := by
      let Bω : Set (ℂ × ℂ × ℂ × ℂ) := {abcd : ℂ × ℂ × ℂ × ℂ | (ω, abcd) ∈ Bad}
      have hBω_meas : MeasurableSet Bω :=
        hBad_meas.preimage (measurable_const.prodMk measurable_id)
      rw [← lintegral_indicator_one hBω_meas, lintegral_prod (Bω.indicator 1)
        (measurable_const.indicator hBω_meas).aemeasurable]
      refine lintegral_congr fun a ↦ ?_
      have hm_bcd' : Measurable (fun bcd : ℂ × ℂ × ℂ ↦
          Bω.indicator (1 : ℂ × ℂ × ℂ × ℂ → ℝ≥0∞) (a, bcd.1, bcd.2.1, bcd.2.2)) :=
        (measurable_const.indicator hBω_meas).comp
          (measurable_const.prodMk
            (measurable_fst.prodMk
              ((measurable_fst.comp measurable_snd).prodMk (measurable_snd.comp measurable_snd))))
      rw [lintegral_prod (fun bcd : ℂ × ℂ × ℂ ↦ Bω.indicator 1 (a, bcd.1, bcd.2.1, bcd.2.2))
        hm_bcd'.aemeasurable]
      have hswap_bc :
          (∫⁻ b : ℂ, ∫⁻ cd : ℂ × ℂ, Bω.indicator 1 (a, b, cd) ∂(volume.prod volume) ∂volume) =
          ∫⁻ c : ℂ, ∫⁻ bd : ℂ × ℂ, Bω.indicator 1 (a, bd.1, c, bd.2)
            ∂(volume.prod volume) ∂volume := by
        have hm1 : Measurable (fun q : ℂ × ℂ × ℂ ↦
            Bω.indicator (1 : ℂ × ℂ × ℂ × ℂ → ℝ≥0∞) (a, q.1, q.2.1, q.2.2)) :=
          hm_bcd'
        have hm2 : Measurable (fun q : ℂ × ℂ × ℂ ↦
            Bω.indicator (1 : ℂ × ℂ × ℂ × ℂ → ℝ≥0∞) (a, q.2.1, q.1, q.2.2)) :=
          (measurable_const.indicator hBω_meas).comp
            (measurable_const.prodMk
              ((measurable_fst.comp measurable_snd).prodMk
                (measurable_fst.prodMk (measurable_snd.comp measurable_snd))))
        have hstep1 :
            (∫⁻ b : ℂ, ∫⁻ cd : ℂ × ℂ, Bω.indicator 1 (a, b, cd) ∂(volume.prod volume) ∂volume) =
            ∫⁻ b : ℂ, ∫⁻ c : ℂ, ∫⁻ d : ℂ, Bω.indicator 1 (a, b, c, d) ∂volume ∂volume ∂volume := by
          refine lintegral_congr fun b ↦ ?_
          have hm_cd : Measurable (fun cd : ℂ × ℂ ↦
              Bω.indicator (1 : ℂ × ℂ × ℂ × ℂ → ℝ≥0∞) (a, b, cd.1, cd.2)) :=
            hm1.comp (measurable_const.prodMk (measurable_fst.prodMk measurable_snd))
          exact lintegral_prod (fun cd : ℂ × ℂ ↦ Bω.indicator 1 (a, b, cd.1, cd.2))
            hm_cd.aemeasurable
        have hstep2 :
            (∫⁻ c : ℂ, ∫⁻ bd : ℂ × ℂ, Bω.indicator 1 (a, bd.1, c, bd.2)
              ∂(volume.prod volume) ∂volume) =
            ∫⁻ c : ℂ, ∫⁻ b : ℂ, ∫⁻ d : ℂ, Bω.indicator 1 (a, b, c, d) ∂volume ∂volume ∂volume := by
          refine lintegral_congr fun c ↦ ?_
          have hm_bd : Measurable (fun bd : ℂ × ℂ ↦
              Bω.indicator (1 : ℂ × ℂ × ℂ × ℂ → ℝ≥0∞) (a, bd.1, c, bd.2)) :=
            hm2.comp (measurable_const.prodMk (measurable_fst.prodMk measurable_snd))
          exact lintegral_prod (fun bd : ℂ × ℂ ↦ Bω.indicator 1 (a, bd.1, c, bd.2))
            hm_bd.aemeasurable
        rw [hstep1, hstep2]
        have hm_bc : AEMeasurable (Function.uncurry fun (b : ℂ) (c : ℂ) ↦
            ∫⁻ d : ℂ, Bω.indicator 1 (a, b, c, d) ∂volume) (volume.prod volume) := by
          have hm_curry : Measurable (fun q : (ℂ × ℂ) × ℂ ↦
              Bω.indicator (1 : ℂ × ℂ × ℂ × ℂ → ℝ≥0∞) (a, q.1.1, q.1.2, q.2)) :=
            (measurable_const.indicator hBω_meas).comp
              (measurable_const.prodMk
                ((measurable_fst.comp measurable_fst).prodMk
                  ((measurable_snd.comp measurable_fst).prodMk measurable_snd)))
          exact hm_curry.lintegral_prod_right'.aemeasurable
        exact lintegral_lintegral_swap hm_bc
      exact hswap_bc
    have hfib_eq : Prod.mk ω ⁻¹' Bad = {abcd : ℂ × ℂ × ℂ × ℂ | (ω, abcd) ∈ Bad} := rfl
    rw [Pi.zero_apply, hfib_eq, hton_abcd]
    refine lintegral_eq_zero_of_ae_eq_zero ?_
    have ha0_ae : ∀ᵐ a : ℂ ∂volume, a ≠ 0 :=
      ae_iff.mpr (by simp)
    filter_upwards [ha0_ae] with a ha0
    refine lintegral_eq_zero_of_ae_eq_zero ?_
    have hc0_ae : ∀ᵐ c : ℂ ∂volume, c ≠ 0 :=
      ae_iff.mpr (by simp)
    have hac_ae : ∀ᵐ c : ℂ ∂volume, ‖c‖ ≠ ‖a‖ :=
      ae_iff.mpr (by simpa [Metric.sphere] using Measure.addHaar_sphere volume (0 : ℂ) ‖a‖)
    filter_upwards [hc0_ae, hac_ae] with c hc0 hca
    have hac : ‖a‖ ≠ ‖c‖ := hca.symm
    have hfib_sub : {bd : ℂ × ℂ | (ω, a, bd.1, c, bd.2) ∈ Bad} ⊆
        {bd : ℂ × ℂ | a * bd.2 - bd.1 * c = 0} ∪
          {bd : ℂ × ℂ | (apolloniusCenter a bd.1 c bd.2, apolloniusRadius a bd.1 c bd.2) ∈
            {zr : ℂ × ℝ | (ω, zr) ∉ S}} := by
      intro bd hbd
      simp only [Bad, Set.mem_ofPred_eq, not_and_or] at hbd
      rcases hbd with hdet0 | ha_no | hc_no | hac_no | hnotS
      · left; exact not_ne_iff.mp hdet0
      · exact False.elim (ha_no ha0)
      · exact False.elim (hc_no hc0)
      · exact False.elim (hac_no hac)
      · right; exact hnotS
    have hdet_null : (volume.prod volume) {bd : ℂ × ℂ | a * bd.2 - bd.1 * c = 0} = 0 := by
      have hm_det : MeasurableSet {bd : ℂ × ℂ | a * bd.2 - bd.1 * c = 0} :=
        (isClosed_singleton.preimage (by fun_prop)).measurableSet
      rw [Measure.measure_prod_null hm_det]
      refine Filter.Eventually.of_forall fun b : ℂ ↦ ?_
      have hfib_d : Prod.mk b ⁻¹' {bd : ℂ × ℂ | a * bd.2 - bd.1 * c = 0} =
          ({b * c / a} : Set ℂ) := by
        ext d
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_singleton_iff, sub_eq_zero]
        constructor
        · intro h
          field_simp [ha0]
          linear_combination h
        · intro h
          subst h
          field_simp [ha0]
      dsimp only
      rw [hfib_d, measure_singleton]
      rfl
    have hap_null := apollonius_pullback_null hac hω_S_meas hω_S
    have htot_null : (volume.prod volume) {bd : ℂ × ℂ | (ω, a, bd.1, c, bd.2) ∈ Bad} = 0 :=
      measure_mono_null hfib_sub (measure_union_null hdet_null hap_null)
    have hm_bd : MeasurableSet {bd : ℂ × ℂ | (ω, a, bd.1, c, bd.2) ∈ Bad} :=
      hBad_meas.preimage (measurable_const.prodMk
        (measurable_const.prodMk (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))))
    have hind_eq :
        (∫⁻ bd : ℂ × ℂ, {abcd | (ω, abcd) ∈ Bad}.indicator 1 (a, bd.1, c, bd.2)
          ∂(volume.prod volume)) =
        (volume.prod volume) {bd : ℂ × ℂ | (ω, a, bd.1, c, bd.2) ∈ Bad} := by
      rw [← lintegral_indicator_one hm_bd]
      refine lintegral_congr fun bd ↦ ?_
      by_cases hmem : (ω, a, bd.1, c, bd.2) ∈ Bad <;> simp [hmem]
    exact hind_eq.trans htot_null
  have hae_good : ∀ᵐ q : Ω × (ℂ × ℂ × ℂ × ℂ)
      ∂(P.prod (volume.prod (volume.prod (volume.prod volume)))), q ∉ Bad :=
    ae_iff.mpr (by simpa using hBad_null)
  filter_upwards [hae_good] with q hq
  simp only [Bad, Set.mem_ofPred_eq, not_not] at hq
  obtain ⟨hdet, ha0, hc0, hac, hS_mem⟩ := hq
  refine ⟨hdet, ha0, hc0, hac, fun k ↦ ?_⟩
  obtain ⟨M, hM1, hM⟩ := hS_mem (apolloniusRadius_pos hdet hac) k
  refine ⟨(M : ℝ), Nat.cast_pos.mpr (by omega), fun n hn w hw hden ↦ ?_⟩
  have hw_norm : ‖w‖ = 1 := by simpa using hw
  have hdist := dist_apolloniusCenter_eq_of_unit_circle hdet hac hw_norm hden
  exact hM n hn ((q.2.2.2.2 * w - q.2.2.1) / (q.2.1 - q.2.2.2.1 * w)) hdist

end Papers.arxiv_2307_06788
