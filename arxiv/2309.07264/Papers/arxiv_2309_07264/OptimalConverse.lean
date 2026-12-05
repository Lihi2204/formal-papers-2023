module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vivekanand Paligadu, Oliver Johnson,
   Matthew Aldridge, "Small Error Algorithms for Tropical Group Testing", arXiv:2309.07264 (v2),
   https://arxiv.org/abs/2309.07264v2 (arXiv:2309.07264v2), DOI:
   https://doi.org/10.1109/tit.2024.3445271. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Probability.Concentration.MultiplicativeChernoff
public import Papers.arxiv_2309_07264.CountingBound
public import Papers.arxiv_2309_07264.DDConverse
public import Papers.arxiv_2309_07264.Distributions

import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.Probability.Distributions.Binomial.Basic
import TauCeti.Probability.GeneratingFunction

/-!
# Algorithm-Independent Converse for Bernoulli Designs (`arXiv:2309.07264v2`, Sec. 7.2 & App. B.2)

Formalization of the algorithm-independent converse bound under an i.i.d. Bernoulli test design
from Section 7.2 and Appendix B.2 of *Small Error Algorithms for Tropical Group Testing* by
Paligadu, Johnson, and Aldridge (`arXiv:2309.07264v2`, `revised.tex`,
lines 1061–1101 and 1398–1467), verified under standard Lean axioms.

## Main declarations

- **Optimal decoder error probability & test-padding monotonicity**:
  `optDecoderErrorProb`, `optDecoderErrorProb_def`, `optDecoderErrorProb_nonneg`,
  `optDecoderErrorProb_le`, `optDecoderErrorProb_le_one`, `le_optDecoderErrorProb_iff`,
  `exists_decoder_eq_of_le`, `sInf_decoderErrorProb_antitone`.
- **Item-swap invariance & fiber double-counting `1 / 2` bound**:
  `testOutcome_comp_swap_eq`, `le_decoderErrorProb_of_soleDefective_zero_and_testedNondef`,
  `le_optDecoderErrorProb_of_soleDefective_zero_and_testedNondef`.
- **Conditional expectation bound for `H_\ell = 0`**:
  `integral_pow_mul_levelTestCount_intruding`,
  `bernoulliDesignMeasure_real_testedNondef_eq_zero_le`.
- **Upper-tail erratum disproof & Bennett/Chernoff repairs**:
  `exists_not_intruding_eq_zero_le_chernoff_half`,
  `bernoulliDesignMeasure_real_intruding_eq_zero_le_add_tail`,
  `bernoulliDesignMeasure_real_intruding_eq_zero_le_bennett`,
  `bernoulliDesignMeasure_real_intruding_eq_zero_le_chernoff`,
  `bernoulliDesignMeasure_real_intruding_eq_zero_le_chernoff_div_three`.
- **Binomial generating-function bound for `M_\ell`**:
  `integral_one_sub_pow_levelTestCount_eq`,
  `levelTailAvoidProb_mul_zpow_sub_one_eq_levelOutcomeProb`,
  `integral_one_sub_pow_levelTestCount_le`.
- **Algorithm-independent converse**:
  `optDecoderErrorProb_eq_zero_of_all_defective`, `eventually_eta_le_optDecoderErrorProb`,
  `eventually_le_optDecoderErrorProb`, `eventually_le_optDecoderErrorProb_of_div_tendsto_zero`,
  `genconv_section2_scaling`, `optimalConverse_benchmark_witness`.

## Source correspondence

- `revised.tex` lines 1065, 1072: `optDecoderErrorProb`, `exists_decoder_eq_of_le`,
  `sInf_decoderErrorProb_antitone`.
- `revised.tex` lines 1074–1081: `testOutcome_comp_swap_eq`,
  `le_decoderErrorProb_of_soleDefective_zero_and_testedNondef`.
- `revised.tex` lines 1412–1428:
  `integral_pow_mul_levelTestCount_intruding`,
  `bernoulliDesignMeasure_real_testedNondef_eq_zero_le`.
- `revised.tex` lines 1431–1449:
  `exists_not_intruding_eq_zero_le_chernoff_half`,
  `bernoulliDesignMeasure_real_intruding_eq_zero_le_bennett`,
  `bernoulliDesignMeasure_real_intruding_eq_zero_le_chernoff`,
  `bernoulliDesignMeasure_real_intruding_eq_zero_le_chernoff_div_three`.
- `revised.tex` lines 1451–1466:
  `integral_one_sub_pow_levelTestCount_eq`, `integral_one_sub_pow_levelTestCount_le`.
- `revised.tex` lines 1067–1101:
  `eventually_eta_le_optDecoderErrorProb`, `eventually_le_optDecoderErrorProb`,
  `eventually_le_optDecoderErrorProb_of_div_tendsto_zero`, `genconv_section2_scaling`.

## Formalization Notes

- **`revised.tex` lines 1090 & 1431–1448**: Bounds the
  upper tail `\mathbb{P}(\overline{M}_\ell > (1 + \delta) T \psi_\ell)` of
  `\overline{M}_\ell \sim \mathrm{Bin}(T, \psi_\ell)` by `\exp(-\delta^2 T \psi_\ell / 2)`. That
  Gaussian `1 / 2` rate is valid for the lower tail, whereas the multiplicative upper tail has
  Bennett rate `bennettRate \delta = (1 + \delta) \ln(1 + \delta) - \delta < \delta^2 / 2` for all
  `\delta > 0`. Disproved on the canonical carriers at `d = 1, T = 2, N = 2001, K = ![1],
  p = 99 / 100, \delta = 49` in `exists_not_intruding_eq_zero_le_chernoff_half`, and repaired
  with exact Bennett (`bennettRate \delta`), Bernstein (`\delta^2 / (2 + 2 \delta / 3)`), and
  small-`\delta` (`\delta^2 / 3` for `0 \le \delta \le 1`) exponents via `MultiplicativeChernoff`.
- **`revised.tex` line 1441**: Displays `\mathbb{P}(G_\ell = 0 \mid \overline{M}_\ell \le
  m_\ell^*) \mathbb{P}(\overline{M}_\ell = m_\ell^*)` instead of `\mathbb{P}(\overline{M}_\ell \le
  m_\ell^*)` in the law of total probability; lines 1443–1446 use `\le 1` so the derivation of
  line 1446 is unaffected.
- **`revised.tex` line 1422**: Writes `M_\ell = \ell` instead of `M_\ell = m_\ell` inside the sum.
- **`revised.tex` lines 1067–1069 & 1100**: Leaves implicit a
  non-defective margin (such as `(1 + c) K \le N` for `c > 0`, or `K / N \to 0` as in Section 2's
  `K \simeq N^\alpha` with `\alpha \in (0, 1)`). Without non-defective items (`N = K`), at `d = 1`
  the prior support `|\Sigma_{N, K}| = 1` has zero optimal error for every `T`
  (`optDecoderErrorProb_eq_zero_of_all_defective`), and
  `\left(1 - (1 - p)^{m^*}\right)^{N - K} = 1` in `\eqref{eq:glprb}` does not vanish. Also, line
  158 informally summarizes Theorem 7.4 as error tending to `1`, whereas Theorem 7.4 states and
  proves that optimal error is bounded away from `0` (specifically `\liminf \ge 1 / 2`, hence
  `\ge 1 / 4` eventually).
-/

open MeasureTheory ProbabilityTheory Filter Real PaperLib
open scoped BigOperators Topology

namespace Papers.arxiv_2309_07264

@[expose] public section

/-! ### Optimal decoder error probability and test-padding monotonicity -/

/-- Minimum exact-recovery error probability over all deterministic decoders using `T` tests. -/
noncomputable def optDecoderErrorProb (d T : ℕ) [NeZero d] {N : ℕ} {K : Fin d → ℕ}
    (hK : ∑ r, K r ≤ N) (p : unitInterval) : ℝ :=
  sInf (Set.range (decoderErrorProb (T := T) hK p))

/-- Definitional unfolding of `optDecoderErrorProb`. -/
theorem optDecoderErrorProb_def (d T : ℕ) [NeZero d] {N : ℕ} {K : Fin d → ℕ}
    (hK : ∑ r, K r ≤ N) (p : unitInterval) :
    optDecoderErrorProb d T hK p = sInf (Set.range (decoderErrorProb (T := T) hK p)) := rfl

private lemma bddBelow_range_decoderErrorProb {d T N : ℕ} [NeZero d] {K : Fin d → ℕ}
    (hK : ∑ r, K r ≤ N) (p : unitInterval) :
    BddBelow (Set.range (decoderErrorProb (T := T) hK p)) :=
  ⟨0, by rintro _ ⟨alg, rfl⟩; rw [decoderErrorProb_def]; exact measureReal_nonneg⟩

private lemma nonempty_range_decoderErrorProb {d T N : ℕ} [NeZero d] {K : Fin d → ℕ}
    (hK : ∑ r, K r ≤ N) (p : unitInterval) :
    (Set.range (decoderErrorProb (T := T) hK p)).Nonempty :=
  ⟨decoderErrorProb (T := T) hK p (fun _ _ _ ↦ ⊤), ⟨fun _ _ _ ↦ ⊤, rfl⟩⟩

/-- Nonnegativity of `optDecoderErrorProb`. -/
theorem optDecoderErrorProb_nonneg (d T : ℕ) [NeZero d] {N : ℕ} {K : Fin d → ℕ}
    (hK : ∑ r, K r ≤ N) (p : unitInterval) :
    0 ≤ optDecoderErrorProb d T hK p :=
  le_csInf (nonempty_range_decoderErrorProb hK p)
    (by rintro _ ⟨alg, rfl⟩; rw [decoderErrorProb_def]; exact measureReal_nonneg)

/-- `optDecoderErrorProb` is a lower bound on `decoderErrorProb` for every decoder `alg`. -/
theorem optDecoderErrorProb_le {d T N : ℕ} [NeZero d] {K : Fin d → ℕ} (hK : ∑ r, K r ≤ N)
    (p : unitInterval) (alg : Decoder T N (DefectivityLevel d)) :
    optDecoderErrorProb d T hK p ≤ decoderErrorProb (T := T) hK p alg :=
  csInf_le (bddBelow_range_decoderErrorProb hK p) ⟨alg, rfl⟩

/-- Upper bound `optDecoderErrorProb ≤ 1`. -/
theorem optDecoderErrorProb_le_one (d T : ℕ) [NeZero d] {N : ℕ} {K : Fin d → ℕ}
    (hK : ∑ r, K r ≤ N) (p : unitInterval) :
    optDecoderErrorProb d T hK p ≤ 1 :=
  (optDecoderErrorProb_le hK p (fun _ _ _ ↦ ⊤)).trans
    (by rw [decoderErrorProb_def]; exact measureReal_le_one)

/-- Universal lower-bound characterization of `optDecoderErrorProb`. -/
theorem le_optDecoderErrorProb_iff {d T N : ℕ} [NeZero d] {K : Fin d → ℕ} (hK : ∑ r, K r ≤ N)
    (p : unitInterval) {c : ℝ} :
    c ≤ optDecoderErrorProb d T hK p ↔
      ∀ alg : Decoder T N (DefectivityLevel d), c ≤ decoderErrorProb (T := T) hK p alg :=
  ⟨fun hc alg ↦ hc.trans (optDecoderErrorProb_le hK p alg),
    fun h ↦ le_csInf (nonempty_range_decoderErrorProb hK p) (by rintro _ ⟨alg, rfl⟩; exact h alg)⟩

/-- Ignoring extra tests: for `T ≤ T'` and any `T`-test decoder `alg`, restricting to the first
`T` rows yields a `T'`-test decoder `alg'` with identical error probability. -/
theorem exists_decoder_eq_of_le {d T T' N : ℕ} [NeZero d] (hTT' : T ≤ T') {K : Fin d → ℕ}
    (hK : ∑ r, K r ≤ N) (p : unitInterval) (alg : Decoder T N (DefectivityLevel d)) :
    ∃ alg' : Decoder T' N (DefectivityLevel d),
      decoderErrorProb (T := T') hK p alg' = decoderErrorProb (T := T) hK p alg := by
  classical
  let proj : TestMatrix T' N → TestMatrix T N := fun x' t ↦ x' (Fin.castLE hTT' t)
  let alg' : Decoder T' N (DefectivityLevel d) :=
    fun x' y' ↦ alg (proj x') (fun t ↦ y' (Fin.castLE hTT' t))
  refine ⟨alg', ?_⟩
  let R : Finset (Fin T') := Finset.univ.filter fun t' : Fin T' ↦ t'.1 < T
  have hRc : R.card = T :=
    (Finset.card_bij (fun t' ht' ↦ (⟨t'.1, (Finset.mem_filter.mp ht').2⟩ : Fin T))
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
      (fun t _ ↦ ⟨Fin.castLE hTT' t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, t.2⟩, rfl⟩)).trans
      (by simp)
  let e₁ : {t' : Fin T' // t' ∈ R} ≃ Fin T :=
    { toFun := fun t' ↦ ⟨t'.1.1, (Finset.mem_filter.mp t'.2).2⟩
      invFun := fun t ↦ ⟨Fin.castLE hTT' t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, t.2⟩⟩
      left_inv := fun _ ↦ Subtype.ext (Fin.ext rfl)
      right_inv := fun _ ↦ Fin.ext rfl }
  let e₂ : {t' : Fin T' // t' ∉ R} ≃ Fin (T' - T) :=
    Fintype.equivFinOfCardEq (by simp [Fintype.card_subtype_compl, hRc])
  have hmp_split := measurePreserving_splitRows_equiv_bernoulliDesignMeasure N R e₁ e₂ p
  have hmp : MeasurePreserving proj (bernoulliDesignMeasure T' N p)
      (bernoulliDesignMeasure T N p) :=
    measurePreserving_fst.comp hmp_split
  rw [decoderErrorProb_def, decoderErrorProb_def, jointTestMeasure_real_eq_sum_prior,
    jointTestMeasure_real_eq_sum_prior]
  simp only [Set.mem_ofPred_eq]
  congr 1
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  have hout : ∀ x' : TestMatrix T' N,
      (fun t ↦ testOutcome x' u (Fin.castLE hTT' t)) = testOutcome (proj x') u :=
    fun x' ↦ funext fun t ↦ rfl
  have hpre : {x' : TestMatrix T' N | alg' x' (testOutcome x' u) ≠ u} =
      proj ⁻¹' {x : TestMatrix T N | alg x (testOutcome x u) ≠ u} := by
    ext x'
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, alg', hout x']
  rw [hpre, measureReal_def, hmp.measure_preimage MeasurableSet.of_discrete.nullMeasurableSet,
    ← measureReal_def]

/-- Monotonicity of optimal decoding error: more tests cannot increase `optDecoderErrorProb`. -/
theorem sInf_decoderErrorProb_antitone {d T T' N : ℕ} [NeZero d] (hTT' : T ≤ T') {K : Fin d → ℕ}
    (hK : ∑ r, K r ≤ N) (p : unitInterval) :
    optDecoderErrorProb d T' hK p ≤ optDecoderErrorProb d T hK p := by
  rw [le_optDecoderErrorProb_iff]
  intro alg
  obtain ⟨alg', halg'⟩ := exists_decoder_eq_of_le hTT' hK p alg
  exact (optDecoderErrorProb_le hK p alg').trans_eq halg'

/-! ### Item-swap invariance and fiber double-counting `1 / 2` bound -/

/-- Swapping a level-`r` item `i₁` that has zero sole-defective tests with a non-defective item
`i₂` satisfying `itemMaxOutcome x u i₂ = r` yields a distinct vector in `defectiveVectors d N K`
with identical test outcomes `testOutcome x`. -/
theorem testOutcome_comp_swap_eq {T N d : ℕ} [NeZero d] (x : TestMatrix T N)
    (u : Fin N → DefectivityLevel d) {K : Fin d → ℕ} {r : Fin d} {i₁ i₂ : Fin N}
    (hi₁ : u i₁ = (r : DefectivityLevel d)) (hsole : soleDefectiveTestCount x u i₁ = 0)
    (hi₂ : u i₂ = ⊤) (hmax₂ : itemMaxOutcome x u i₂ = (r : DefectivityLevel d)) :
    u ∘ Equiv.swap i₁ i₂ ≠ u ∧
      (u ∈ defectiveVectors d N K → u ∘ Equiv.swap i₁ i₂ ∈ defectiveVectors d N K) ∧
      testOutcome x (u ∘ Equiv.swap i₁ i₂) = testOutcome x u := by
  classical
  have hne_i : i₁ ≠ i₂ := fun h ↦ by
    rw [h, hi₂] at hi₁; exact WithTop.top_ne_coe hi₁
  refine ⟨fun heq ↦ ?_, (comp_equiv_mem_defectiveVectors (Equiv.swap i₁ i₂)).mpr,
    funext fun t ↦ ?_⟩
  · have h1 := congrFun heq i₁
    simp only [Function.comp_apply, Equiv.swap_apply_left, hi₂, hi₁] at h1
    exact WithTop.top_ne_coe h1
  · refine le_antisymm ?_ ?_
    · rcases eq_or_ne (testOutcome x u t) ⊤ with htop | hntop
      · rw [htop]; exact le_top
      · obtain ⟨k, htk, huk⟩ := exists_eq_testOutcome_of_ne_top hntop
        by_cases hk1 : k = i₁
        · subst hk1
          have hnot_sole : ¬ (x t k = true ∧ ∀ j : Fin N, j ≠ k → u j ≤ u k → x t j = false) := by
            rw [soleDefectiveTestCount_def, Finset.card_eq_zero,
              Finset.filter_eq_empty_iff] at hsole
            exact hsole (Finset.mem_univ t)
          push Not at hnot_sole
          obtain ⟨j, hjk, hjle, htj_nf⟩ := hnot_sole htk
          have htj : x t j = true := Bool.eq_true_of_not_eq_false htj_nf
          have hj2 : j ≠ i₂ := fun h ↦ by
            rw [h, hi₂, hi₁] at hjle
            exact absurd hjle (not_le_of_gt (WithTop.coe_lt_top r))
          have hu'j : (u ∘ Equiv.swap k i₂) j = u j := by
            simp [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hjk hj2]
          exact (testOutcome_le htj).trans (hu'j ▸ hjle.trans_eq huk)
        · have hk2 : k ≠ i₂ := fun h ↦ hntop (huk.symm.trans (h ▸ hi₂))
          have hu'k : (u ∘ Equiv.swap i₁ i₂) k = u k := by
            simp [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hk1 hk2]
          exact (testOutcome_le htk).trans_eq (hu'k.trans huk)
    · refine le_testOutcome_iff.mpr fun k htk ↦ ?_
      by_cases hk1 : k = i₁
      · subst hk1; simp [Function.comp_apply, hi₂]
      · by_cases hk2 : k = i₂
        · subst hk2
          simp only [Function.comp_apply, Equiv.swap_apply_right, hi₁]
          exact hmax₂ ▸ testOutcome_le_itemMaxOutcome htk
        · simp only [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hk1 hk2]
          exact testOutcome_le htk

private lemma combinatorialPriorMeasure_real_eq_card_filter_div {d N : ℕ} {K : Fin d → ℕ}
    (hK : ∑ r, K r ≤ N) (P : (Fin N → DefectivityLevel d) → Prop) [DecidablePred P] :
    (combinatorialPriorMeasure hK).real {u | P u} =
      (((defectiveVectors d N K).filter P).card : ℝ) / (Nat.deficientMultinomial N K : ℝ) := by
  rw [measureReal_def, combinatorialPriorMeasure_def, Measure.uniformOfFinset_apply,
    ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast, card_defectiveVectors]
  congr 1
  norm_cast
  congr 1
  ext u
  simp

private lemma card_filter_defectiveVectors_eq_sum_outcomeFiber {d T N : ℕ} [NeZero d]
    (K : Fin d → ℕ) (x : TestMatrix T N) (P : (Fin N → DefectivityLevel d) → Prop)
    [DecidablePred P] :
    ((defectiveVectors d N K).filter P).card =
      ∑ y : Fin T → DefectivityLevel d, ((outcomeFiber K x y).filter P).card := by
  have hpart : (defectiveVectors d N K).filter P =
      Finset.univ.biUnion fun y ↦ (outcomeFiber K x y).filter P := by
    ext u; simp [mem_outcomeFiber]
  have hdisj : ((Finset.univ : Finset (Fin T → DefectivityLevel d)) : Set _).PairwiseDisjoint
      fun y ↦ (outcomeFiber K x y).filter P :=
    fun _ _ _ _ hne ↦ (outcomeFiber_disjoint K x hne).mono
      (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  rw [hpart, Finset.card_biUnion hdisj]

/-- Algorithm-independent fiber double-counting lower bound: for any decoder `alg`, any fixed
reference vector `u₀ ∈ defectiveVectors d N K`, and any level `r : Fin d`,
`(1 / 2) * P(∃ i, u₀ i = r ∧ M_{r,i} = 0) - (1 / 2) * P(H_r = 0) ≤ decoderErrorProb hK p alg`. -/
theorem le_decoderErrorProb_of_soleDefective_zero_and_testedNondef {d T N : ℕ} [NeZero d]
    {K : Fin d → ℕ} (hK : ∑ r, K r ≤ N) {u₀ : Fin N → DefectivityLevel d}
    (hu₀ : u₀ ∈ defectiveVectors d N K) (p : unitInterval) (r : Fin d)
    (alg : Decoder T N (DefectivityLevel d)) :
    (1 / 2 : ℝ) * (bernoulliDesignMeasure T N p).real
        {x | ∃ i : Fin N, u₀ i = (r : DefectivityLevel d) ∧ soleDefectiveTestCount x u₀ i = 0} -
      (1 / 2 : ℝ) * (bernoulliDesignMeasure T N p).real
        {x | testedNondefCount x u₀ (r : DefectivityLevel d) = 0} ≤
      decoderErrorProb (T := T) hK p alg := by
  classical
  let Good : (Fin N → DefectivityLevel d) → TestMatrix T N → Prop := fun u x ↦
    (∃ i : Fin N, u i = (r : DefectivityLevel d) ∧ soleDefectiveTestCount x u i = 0) ∧
      1 ≤ testedNondefCount x u (r : DefectivityLevel d)
  have hGood_perm : (jointTestMeasure T hK p).real {ux | Good ux.1 ux.2} =
      (bernoulliDesignMeasure T N p).real {x | Good u₀ x} := by
    refine jointTestMeasure_real_eq_bernoulliDesignMeasure_of_perm_invariant hK p
      (fun σ u x _ ↦ ?_) hu₀
    simp only [Set.mem_ofPred_eq, Good, Function.comp_apply, soleDefectiveTestCount_permCols,
      testedNondefCount_permCols]
    refine and_congr_left fun _ ↦ ?_
    exact ⟨fun ⟨i, hi, hs⟩ ↦ ⟨σ i, hi, hs⟩,
      fun ⟨j, hj, hs⟩ ↦ ⟨σ.symm j, by simpa using hj, by simpa using hs⟩⟩
  have hdiff : (bernoulliDesignMeasure T N p).real
        {x | ∃ i : Fin N, u₀ i = (r : DefectivityLevel d) ∧ soleDefectiveTestCount x u₀ i = 0} -
      (bernoulliDesignMeasure T N p).real
        {x | testedNondefCount x u₀ (r : DefectivityLevel d) = 0} ≤
      (bernoulliDesignMeasure T N p).real {x | Good u₀ x} := by
    have hsub : {x : TestMatrix T N |
        ∃ i : Fin N, u₀ i = (r : DefectivityLevel d) ∧ soleDefectiveTestCount x u₀ i = 0} ⊆
        {x | Good u₀ x} ∪ {x | testedNondefCount x u₀ (r : DefectivityLevel d) = 0} := by
      intro x hx
      rcases Nat.eq_zero_or_pos (testedNondefCount x u₀ (r : DefectivityLevel d)) with h0 | hpos
      · exact Or.inr h0
      · exact Or.inl ⟨hx, hpos⟩
    have hunion : (bernoulliDesignMeasure T N p).real
        ({x | Good u₀ x} ∪ {x | testedNondefCount x u₀ (r : DefectivityLevel d) = 0}) ≤
        (bernoulliDesignMeasure T N p).real {x | Good u₀ x} +
          (bernoulliDesignMeasure T N p).real
            {x | testedNondefCount x u₀ (r : DefectivityLevel d) = 0} :=
      measureReal_union_le _ _
    have hle := (measureReal_mono hsub).trans hunion
    linarith
  have hprior_le : ∀ x : TestMatrix T N,
      (1 / 2 : ℝ) * (combinatorialPriorMeasure hK).real {u | Good u x} ≤
        (combinatorialPriorMeasure hK).real {u | alg x (testOutcome x u) ≠ u} := fun x ↦ by
    have hmult_pos : (0 : ℝ) < Nat.deficientMultinomial N K :=
      Nat.cast_pos.mpr (Nat.deficientMultinomial_pos_of_le hK)
    have hcard_nat : ((defectiveVectors d N K).filter (fun u ↦ Good u x)).card ≤
        2 * ((defectiveVectors d N K).filter (fun u ↦ alg x (testOutcome x u) ≠ u)).card := by
      rw [card_filter_defectiveVectors_eq_sum_outcomeFiber K x,
        card_filter_defectiveVectors_eq_sum_outcomeFiber K x, Finset.mul_sum]
      refine Finset.sum_le_sum fun y _ ↦ ?_
      by_cases hne : ((outcomeFiber K x y).filter (fun u ↦ Good u x)).Nonempty
      · obtain ⟨u, hu_filt⟩ := hne
        obtain ⟨hu_fib, ⟨i₁, hi₁, hsole⟩, hHpos⟩ := Finset.mem_filter.mp hu_filt
        obtain ⟨hu_def, huy⟩ := mem_outcomeFiber.mp hu_fib
        rw [testedNondefCount_def] at hHpos
        obtain ⟨i₂, hi₂_mem⟩ := Finset.one_le_card.mp hHpos
        obtain ⟨hi₂_top, _, hmax₂⟩ := (Finset.mem_filter.mp hi₂_mem).2
        obtain ⟨hu'_ne, hu'_def, hu'_out⟩ := testOutcome_comp_swap_eq (K := K) x u hi₁ hsole
          hi₂_top hmax₂
        have hu'_fib : u ∘ Equiv.swap i₁ i₂ ∈ outcomeFiber K x y :=
          mem_outcomeFiber.mpr ⟨hu'_def hu_def, hu'_out.trans huy⟩
        have hcard2 : 2 ≤ (outcomeFiber K x y).card :=
          Finset.one_lt_card.mpr ⟨u ∘ Equiv.swap i₁ i₂, hu'_fib, u, hu_fib, hu'_ne⟩
        have herase : (outcomeFiber K x y).filter (fun v ↦ alg x (testOutcome x v) ≠ v) =
            (outcomeFiber K x y).erase (alg x y) := by
          ext v; simp only [Finset.mem_filter, Finset.mem_erase]
          refine ⟨fun ⟨hv, hne_v⟩ ↦ ⟨fun heq ↦ hne_v ?_, hv⟩,
            fun ⟨hne_v, hv⟩ ↦ ⟨hv, fun heq ↦ hne_v ?_⟩⟩
          · rw [(mem_outcomeFiber.mp hv).2] at hne_v; exact (hne_v heq.symm).elim
          · rw [(mem_outcomeFiber.mp hv).2] at heq; exact heq.symm
        have hpred : (outcomeFiber K x y).card - 1 ≤
            ((outcomeFiber K x y).erase (alg x y)).card := Finset.pred_card_le_card_erase
        have hfilt_le : ((outcomeFiber K x y).filter (fun u ↦ Good u x)).card ≤
            (outcomeFiber K x y).card := Finset.card_filter_le _ _
        rw [herase]
        omega
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
        exact Nat.zero_le _
    rw [combinatorialPriorMeasure_real_eq_card_filter_div hK,
      combinatorialPriorMeasure_real_eq_card_filter_div hK]
    have hcard_r : (((defectiveVectors d N K).filter (fun u ↦ Good u x)).card : ℝ) ≤
        2 * (((defectiveVectors d N K).filter
          (fun u ↦ alg x (testOutcome x u) ≠ u)).card : ℝ) := by
      exact_mod_cast hcard_nat
    have hdiv := div_le_div_of_nonneg_right hcard_r hmult_pos.le
    rw [mul_div_assoc] at hdiv
    linarith
  have hjoint_le : (1 / 2 : ℝ) * (jointTestMeasure T hK p).real {ux | Good ux.1 ux.2} ≤
      decoderErrorProb (T := T) hK p alg := by
    rw [decoderErrorProb_def, jointTestMeasure_real_eq_sum_design hK p,
      jointTestMeasure_real_eq_sum_design hK p, Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ ↦ ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hprior_le x) measureReal_nonneg
  calc (1 / 2 : ℝ) * (bernoulliDesignMeasure T N p).real
          {x | ∃ i : Fin N, u₀ i = (r : DefectivityLevel d) ∧ soleDefectiveTestCount x u₀ i = 0} -
        (1 / 2 : ℝ) * (bernoulliDesignMeasure T N p).real
          {x | testedNondefCount x u₀ (r : DefectivityLevel d) = 0}
      ≤ (1 / 2 : ℝ) * (bernoulliDesignMeasure T N p).real {x | Good u₀ x} := by linarith [hdiff]
    _ = (1 / 2 : ℝ) * (jointTestMeasure T hK p).real {ux | Good ux.1 ux.2} := by rw [hGood_perm]
    _ ≤ decoderErrorProb (T := T) hK p alg := hjoint_le

/-- Infimum form of the fiber double-counting `1 / 2` bound for `optDecoderErrorProb`. -/
theorem le_optDecoderErrorProb_of_soleDefective_zero_and_testedNondef {d T N : ℕ} [NeZero d]
    {K : Fin d → ℕ} (hK : ∑ r, K r ≤ N) {u₀ : Fin N → DefectivityLevel d}
    (hu₀ : u₀ ∈ defectiveVectors d N K) (p : unitInterval) (r : Fin d) :
    (1 / 2 : ℝ) * (bernoulliDesignMeasure T N p).real
        {x | ∃ i : Fin N, u₀ i = (r : DefectivityLevel d) ∧ soleDefectiveTestCount x u₀ i = 0} -
      (1 / 2 : ℝ) * (bernoulliDesignMeasure T N p).real
        {x | testedNondefCount x u₀ (r : DefectivityLevel d) = 0} ≤
      optDecoderErrorProb d T hK p :=
  (le_optDecoderErrorProb_iff hK p).mpr
    (le_decoderErrorProb_of_soleDefective_zero_and_testedNondef hK hu₀ p r)

/-! ### Zero-`H_ℓ` conditional expectation identity and upper bound -/

/-- Exact expectation identity `P(H_ℓ = 0) = E[(1 - p) ^ (M_ℓ * G_ℓ)]`. -/
theorem integral_pow_mul_levelTestCount_intruding {T N d : ℕ} [NeZero d]
    (u₀ : Fin N → DefectivityLevel d) (p : unitInterval) (l : Fin d) :
    (bernoulliDesignMeasure T N p).real
        {x | testedNondefCount x u₀ (l : DefectivityLevel d) = 0} =
      ∫ x, (1 - (p : ℝ)) ^
          (levelTestCount x u₀ l * intrudingNondefCount x u₀ (l : DefectivityLevel d))
        ∂(bernoulliDesignMeasure T N p) := by
  classical
  let μ := bernoulliDesignMeasure T N p
  let mgOf : TestMatrix T N → ℕ × ℕ := fun x ↦
    (levelTestCount x u₀ l, intrudingNondefCount x u₀ (l : DefectivityLevel d))
  let MG : Finset (ℕ × ℕ) := Finset.univ.image mgOf
  have hpart : {x : TestMatrix T N | testedNondefCount x u₀ (l : DefectivityLevel d) = 0} =
      ⋃ mg ∈ MG, {x | levelTestCount x u₀ l = mg.1 ∧
        intrudingNondefCount x u₀ (l : DefectivityLevel d) = mg.2 ∧
        testedNondefCount x u₀ (l : DefectivityLevel d) = 0} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_image, Finset.mem_univ, true_and,
      MG, mgOf]
    exact ⟨fun h0 ↦ ⟨(levelTestCount x u₀ l, intrudingNondefCount x u₀ (l : DefectivityLevel d)),
        ⟨x, rfl⟩, rfl, rfl, h0⟩,
      fun ⟨_, _, _, _, h0⟩ ↦ h0⟩
  have hdisj : (MG : Set (ℕ × ℕ)).PairwiseDisjoint fun mg ↦
      {x : TestMatrix T N | levelTestCount x u₀ l = mg.1 ∧
        intrudingNondefCount x u₀ (l : DefectivityLevel d) = mg.2 ∧
        testedNondefCount x u₀ (l : DefectivityLevel d) = 0} :=
    fun _ _ _ _ hne ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦
      hne (Prod.ext (h1.1.symm.trans h2.1) (h1.2.1.symm.trans h2.2.1))
  rw [hpart, measureReal_biUnion_finset hdisj (fun _ _ ↦ MeasurableSet.of_discrete),
    integral_fintype]
  swap
  · exact Integrable.of_finite
  simp only [smul_eq_mul]
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := MG) (g := mgOf)
    (fun x _ ↦ Finset.mem_image_of_mem mgOf (Finset.mem_univ x))]
  refine Finset.sum_congr rfl fun mg _ ↦ ?_
  rw [bernoulliDesignMeasure_real_testedNondef_eq_zero_and_levelTest_and_intruding u₀ p l
    mg.1 mg.2]
  have hsum_singletons : μ.real {x : TestMatrix T N |
      levelTestCount x u₀ l = mg.1 ∧
        intrudingNondefCount x u₀ (l : DefectivityLevel d) = mg.2} =
      ∑ x ∈ Finset.univ.filter (fun x ↦ mgOf x = mg), μ.real {x} := by
    have hset : {x : TestMatrix T N | levelTestCount x u₀ l = mg.1 ∧
        intrudingNondefCount x u₀ (l : DefectivityLevel d) = mg.2} =
        ⋃ x ∈ Finset.univ.filter (fun x ↦ mgOf x = mg), ({x} : Set (TestMatrix T N)) := by
      ext x; simp [mgOf, Prod.ext_iff]
    have hdisj_x : ((Finset.univ.filter (fun x ↦ mgOf x = mg) : Finset (TestMatrix T N)) :
        Set (TestMatrix T N)).PairwiseDisjoint (fun x ↦ ({x} : Set (TestMatrix T N))) :=
      fun _ _ _ _ hne ↦ Set.disjoint_singleton.mpr hne
    rw [hset, measureReal_biUnion_finset hdisj_x (fun _ _ ↦ measurableSet_singleton _)]
  rw [hsum_singletons, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  have hmg : mgOf x = mg := (Finset.mem_filter.mp hx).2
  rw [← hmg, mul_comm]

/-- Upper bound `P(H_ℓ = 0) ≤ P(G_ℓ = 0) + E[(1 - p) ^ M_ℓ]`. -/
theorem bernoulliDesignMeasure_real_testedNondef_eq_zero_le {T N d : ℕ} [NeZero d]
    (u₀ : Fin N → DefectivityLevel d) (p : unitInterval) (l : Fin d) :
    (bernoulliDesignMeasure T N p).real
        {x | testedNondefCount x u₀ (l : DefectivityLevel d) = 0} ≤
      (bernoulliDesignMeasure T N p).real
        {x | intrudingNondefCount x u₀ (l : DefectivityLevel d) = 0} +
        ∫ x, (1 - (p : ℝ)) ^ levelTestCount x u₀ l ∂(bernoulliDesignMeasure T N p) := by
  let μ := bernoulliDesignMeasure T N p
  let S : Set (TestMatrix T N) := {x | intrudingNondefCount x u₀ (l : DefectivityLevel d) = 0}
  rw [integral_pow_mul_levelTestCount_intruding u₀ p l,
    ← integral_indicator_one (μ := μ) (s := S) MeasurableSet.of_discrete,
    ← integral_add Integrable.of_finite Integrable.of_finite]
  refine integral_mono Integrable.of_finite Integrable.of_finite fun x ↦ ?_
  have h1p0 : 0 ≤ 1 - (p : ℝ) := sub_nonneg.mpr p.2.2
  have h1p1 : 1 - (p : ℝ) ≤ 1 := sub_le_self 1 p.2.1
  rcases Nat.eq_zero_or_pos (intrudingNondefCount x u₀ (l : DefectivityLevel d)) with hg0 | hgpos
  · have hxS : x ∈ S := hg0
    simp only [Set.indicator_of_mem hxS, Pi.one_apply, hg0, mul_zero, pow_zero,
      le_add_iff_nonneg_right]
    exact pow_nonneg h1p0 _
  · have hxS : x ∉ S := Nat.ne_of_gt hgpos
    simp only [Set.indicator_of_notMem hxS, zero_add]
    exact pow_le_pow_of_le_one h1p0 h1p1 (Nat.le_mul_of_pos_right _ hgpos)

/-! ### Erratum disproof and Bennett/Chernoff repairs for `P(G_ℓ = 0)` -/

private lemma intruding_eq_zero_counterexample_at (m : ℕ) (hm : m = 2000) :
    let K : Fin 1 → ℕ := ![1]
    let u₀ : Fin (m + 1) → DefectivityLevel 1 := fun i ↦ if i.1 = 0 then 0 else ⊤
    let p : unitInterval := ⟨99 / 100, by norm_num⟩
    let δ : ℝ := 49
    let mStar : ℝ := (2 : ℝ) * levelTailAvoidProb K (p : ℝ) 0 * (1 + δ)
    u₀ ∈ defectiveVectors 1 (m + 1) K ∧ 0 < δ ∧
      (1 - (1 - (p : ℝ)) ^ mStar) ^ ((m + 1) - ∑ s, K s) +
          Real.exp (-δ ^ 2 * 2 * levelTailAvoidProb K (p : ℝ) 0 / 2) <
        (bernoulliDesignMeasure 2 (m + 1) p).real
          {x | intrudingNondefCount x u₀ ((0 : Fin 1) : DefectivityLevel 1) = 0} := by
  intro K u₀ p δ mStar
  have hu₀ : u₀ ∈ defectiveVectors 1 (m + 1) K := by
    rw [mem_defectiveVectors]; intro r
    obtain rfl : r = 0 := Subsingleton.elim r 0
    rw [levelCount_def]
    have hfilt : (Finset.univ.filter fun i : Fin (m + 1) ↦
        u₀ i = ((0 : Fin 1) : DefectivityLevel 1)) = {0} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, u₀]
      split_ifs with hi0
      · exact ⟨fun _ ↦ Fin.ext hi0, fun _ ↦ rfl⟩
      · exact ⟨fun h ↦ absurd h WithTop.top_ne_coe, fun h ↦ absurd (congrArg Fin.val h) hi0⟩
    rw [hfilt]; rfl
  have hKsum : ∑ s : Fin 1, K s = 1 := by simp [K]
  have hm_sub : (m + 1) - ∑ s : Fin 1, K s = m := by omega
  have hpsi : levelTailAvoidProb K (p : ℝ) 0 = 1 / 100 := by
    rw [levelTailAvoidProb_eq_pow,
      show Finset.Iic (0 : Fin 1) = Finset.univ by ext x; fin_cases x; simp, hKsum]
    simp [p]; norm_num
  have hmStar : mStar = 1 := by dsimp [mStar, δ]; rw [hpsi]; norm_num
  have habove2 : (bernoulliDesignMeasure 2 (m + 1) p).real
      {x | aboveLevelTestCount x u₀ 0 = 2} = 1 / 10000 := by
    have hlaw := hasLaw_aboveLevelTestCount (T := 2) hu₀ p 0
    have hmap := map_measureReal_apply (μ := bernoulliDesignMeasure 2 (m + 1) p)
      (f := fun x : TestMatrix 2 (m + 1) ↦ aboveLevelTestCount x u₀ 0)
      Measurable.of_discrete (measurableSet_singleton 2)
    rw [hlaw.map_eq, binomial_real_self, coe_levelTailAvoidProbI, hpsi] at hmap
    norm_num at hmap
    exact hmap.symm
  have hlhs_ge : (8 / 100000 : ℝ) ≤ (bernoulliDesignMeasure 2 (m + 1) p).real
      {x | intrudingNondefCount x u₀ ((0 : Fin 1) : DefectivityLevel 1) = 0} := by
    have hjoint := bernoulliDesignMeasure_real_intruding_eq_zero_and_aboveLevel
      (T := 2) hu₀ p 0 2
    have hsub : {x : TestMatrix 2 (m + 1) |
        aboveLevelTestCount x u₀ 0 = 2 ∧
          intrudingNondefCount x u₀ ((0 : Fin 1) : DefectivityLevel 1) = 0} ⊆
        {x | intrudingNondefCount x u₀ ((0 : Fin 1) : DefectivityLevel 1) = 0} :=
      fun _ h ↦ h.2
    have hbern : (4 / 5 : ℝ) ≤ (1 - (1 - (p : ℝ)) ^ 2) ^ m := by
      have h1 := one_add_mul_le_pow (a := -(1 / 10000 : ℝ)) (by norm_num) m
      have hval : 1 - (1 - (p : ℝ)) ^ 2 = 1 + -(1 / 10000 : ℝ) := by simp [p]; norm_num
      rw [hval]
      have hlin : (4 / 5 : ℝ) ≤ 1 + (m : ℝ) * -(1 / 10000 : ℝ) := by rw [hm]; norm_num
      exact hlin.trans h1
    have hprod : (8 / 100000 : ℝ) ≤ (1 - (1 - (p : ℝ)) ^ 2) ^ ((m + 1) - ∑ s, K s) *
        (bernoulliDesignMeasure 2 (m + 1) p).real {x | aboveLevelTestCount x u₀ 0 = 2} := by
      rw [hm_sub, habove2]
      nlinarith
    exact (hprod.trans_eq hjoint.symm).trans (measureReal_mono hsub)
  have hexp20 : Real.exp (-20 : ℝ) < 1 / 100000 := by
    have hexp1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hpow20 : (100000 : ℝ) < Real.exp 20 := by
      have h1 : (2 : ℝ) ^ 20 ≤ (Real.exp 1) ^ 20 :=
        pow_le_pow_left₀ (by norm_num) hexp1 20
      have h2 : (Real.exp 1) ^ 20 = Real.exp 20 := by rw [← Real.exp_nat_mul]; norm_num
      linarith [show (100000 : ℝ) < (2 : ℝ) ^ 20 by norm_num]
    rw [Real.exp_neg, ← one_div]
    exact one_div_lt_one_div_of_lt (by norm_num) hpow20
  have hterm1 : (1 - (1 - (p : ℝ)) ^ mStar) ^ ((m + 1) - ∑ s, K s) < 1 / 100000 := by
    rw [hmStar, Real.rpow_one, hm_sub]
    have h99 : 1 - (1 - (p : ℝ)) = 99 / 100 := by simp [p]
    rw [h99]
    have hle_exp : (99 / 100 : ℝ) ≤ Real.exp (-1 / 100 : ℝ) := by
      linarith [Real.add_one_le_exp (-1 / 100 : ℝ)]
    have hpow_le : (99 / 100 : ℝ) ^ m ≤ Real.exp (-20 : ℝ) := by
      rw [hm]
      calc (99 / 100 : ℝ) ^ 2000
          ≤ (Real.exp (-1 / 100 : ℝ)) ^ 2000 := pow_le_pow_left₀ (by norm_num) hle_exp 2000
        _ = Real.exp (-20 : ℝ) := by rw [← Real.exp_nat_mul]; norm_num
    exact hpow_le.trans_lt hexp20
  have hterm2 : Real.exp (-δ ^ 2 * 2 * levelTailAvoidProb K (p : ℝ) 0 / 2) < 1 / 100000 := by
    rw [hpsi]
    have hexp_le : Real.exp (-δ ^ 2 * 2 * (1 / 100) / 2) ≤ Real.exp (-20 : ℝ) := by
      apply Real.exp_le_exp.mpr; dsimp [δ]; norm_num
    exact hexp_le.trans_lt hexp20
  exact ⟨hu₀, by dsimp [δ]; norm_num, by linarith⟩

/-- Disproof of the literal `\exp(-\delta^2 T \psi_\ell / 2)` upper-tail bound on `P(G_\ell = 0)`:
at `d = 1, T = 2, N = 2001, K = ![1], p = 99 / 100, \delta = 49, l = 0`, the true probability
`P(G_0 = 0)` exceeds `(1 - (1 - p) ^ m^*) ^ (N - K) + \exp(-\delta^2 T \psi_0 / 2)`. -/
theorem exists_not_intruding_eq_zero_le_chernoff_half :
    let K : Fin 1 → ℕ := ![1]
    let u₀ : Fin 2001 → DefectivityLevel 1 := fun i ↦ if i.1 = 0 then 0 else ⊤
    let p : unitInterval := ⟨99 / 100, by norm_num⟩
    let δ : ℝ := 49
    let mStar : ℝ := (2 : ℝ) * levelTailAvoidProb K (p : ℝ) 0 * (1 + δ)
    u₀ ∈ defectiveVectors 1 2001 K ∧ 0 < δ ∧
      (1 - (1 - (p : ℝ)) ^ mStar) ^ (2001 - ∑ s, K s) +
          Real.exp (-δ ^ 2 * 2 * levelTailAvoidProb K (p : ℝ) 0 / 2) <
        (bernoulliDesignMeasure 2 2001 p).real
          {x | intrudingNondefCount x u₀ ((0 : Fin 1) : DefectivityLevel 1) = 0} :=
  intruding_eq_zero_counterexample_at 2000 rfl

private lemma one_sub_pow_le_one_sub_rpow_of_le (p : unitInterval) {a : ℕ} {mStar : ℝ}
    (ha : (a : ℝ) ≤ mStar) :
    (1 - (1 - (p : ℝ)) ^ a) ≤ 1 - (1 - (p : ℝ)) ^ mStar := by
  have hm0 : 0 ≤ mStar := (Nat.cast_nonneg a).trans ha
  rcases eq_or_lt_of_le p.2.2 with hp1 | hp_lt1
  · have h1p : 1 - (p : ℝ) = 0 := by linarith
    rw [h1p]
    rcases Nat.eq_zero_or_pos a with rfl | hapos
    · simp only [pow_zero, sub_self]
      exact sub_nonneg.mpr (Real.rpow_le_one le_rfl zero_le_one hm0)
    · have hm_pos : 0 < mStar := (Nat.cast_pos.mpr hapos).trans_le ha
      rw [zero_pow hapos.ne', Real.zero_rpow hm_pos.ne']
  · have h1p_pos : 0 < 1 - (p : ℝ) := sub_pos.mpr hp_lt1
    have h1p_le1 : 1 - (p : ℝ) ≤ 1 := sub_le_self 1 p.2.1
    rw [← Real.rpow_natCast (1 - (p : ℝ)) a]
    exact sub_le_sub_left (Real.rpow_le_rpow_of_exponent_ge h1p_pos h1p_le1 ha) 1

/-- Intermediate conditioning split: for any `mStar ≥ 0`,
`P(G_ℓ = 0) ≤ (1 - (1 - p) ^ mStar) ^ (N - K) + P(mStar ≤ \overline{M}_ℓ)`. -/
theorem bernoulliDesignMeasure_real_intruding_eq_zero_le_add_tail {T N d : ℕ} [NeZero d]
    {K : Fin d → ℕ} {u₀ : Fin N → DefectivityLevel d} (hu₀ : u₀ ∈ defectiveVectors d N K)
    (p : unitInterval) (l : Fin d) {mStar : ℝ} (hm0 : 0 ≤ mStar) :
    (bernoulliDesignMeasure T N p).real
        {x | intrudingNondefCount x u₀ (l : DefectivityLevel d) = 0} ≤
      (1 - (1 - (p : ℝ)) ^ mStar) ^ (N - ∑ s, K s) +
        (bernoulliDesignMeasure T N p).real {x | mStar ≤ (aboveLevelTestCount x u₀ l : ℝ)} := by
  classical
  let μ := bernoulliDesignMeasure T N p
  have habove_le : ∀ x : TestMatrix T N, aboveLevelTestCount x u₀ l < T + 1 := fun x ↦ by
    rw [aboveLevelTestCount_def]
    exact Nat.lt_succ_of_le ((Finset.card_le_univ _).trans_eq (by simp))
  have hpart : {x : TestMatrix T N | intrudingNondefCount x u₀ (l : DefectivityLevel d) = 0} =
      ⋃ a ∈ Finset.range (T + 1),
        {x | aboveLevelTestCount x u₀ l = a ∧
          intrudingNondefCount x u₀ (l : DefectivityLevel d) = 0} := by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_range]
    exact ⟨fun h0 ↦ ⟨aboveLevelTestCount x u₀ l, habove_le x, rfl, h0⟩,
      fun ⟨_, _, _, h0⟩ ↦ h0⟩
  have hdisj : ((Finset.range (T + 1) : Finset ℕ) : Set ℕ).PairwiseDisjoint fun a ↦
      {x : TestMatrix T N | aboveLevelTestCount x u₀ l = a ∧
        intrudingNondefCount x u₀ (l : DefectivityLevel d) = 0} :=
    fun _ _ _ _ hne ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦ hne (h1.1.symm.trans h2.1)
  have hdisj_a : ((Finset.range (T + 1) : Finset ℕ) : Set ℕ).PairwiseDisjoint fun a ↦
      {x : TestMatrix T N | aboveLevelTestCount x u₀ l = a} :=
    fun _ _ _ _ hne ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦ hne (h1.symm.trans h2)
  rw [hpart, measureReal_biUnion_finset hdisj (fun _ _ ↦ MeasurableSet.of_discrete)]
  simp_rw [bernoulliDesignMeasure_real_intruding_eq_zero_and_aboveLevel hu₀ p l]
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (T + 1)) (fun a : ℕ ↦ (a : ℝ) ≤ mStar)]
  refine add_le_add ?_ ?_
  · have hterm_le : ∀ a ∈ (Finset.range (T + 1)).filter (fun a : ℕ ↦ (a : ℝ) ≤ mStar),
        (1 - (1 - (p : ℝ)) ^ a) ^ (N - ∑ s, K s) * μ.real {x | aboveLevelTestCount x u₀ l = a} ≤
          (1 - (1 - (p : ℝ)) ^ mStar) ^ (N - ∑ s, K s) *
            μ.real {x | aboveLevelTestCount x u₀ l = a} := fun a ha ↦ by
      have ha_le : (a : ℝ) ≤ mStar := (Finset.mem_filter.mp ha).2
      have h0 : 0 ≤ 1 - (1 - (p : ℝ)) ^ a :=
        sub_nonneg.mpr (pow_le_one₀ (sub_nonneg.mpr p.2.2) (sub_le_self 1 p.2.1))
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ h0 (one_sub_pow_le_one_sub_rpow_of_le p ha_le) _) measureReal_nonneg
    have hsum1 : ∑ a ∈ (Finset.range (T + 1)).filter (fun a : ℕ ↦ (a : ℝ) ≤ mStar),
        μ.real {x | aboveLevelTestCount x u₀ l = a} ≤ 1 := by
      rw [← measureReal_biUnion_finset (hdisj_a.subset (Finset.filter_subset _ _))
        (fun _ _ ↦ MeasurableSet.of_discrete)]
      exact measureReal_le_one
    have hm_nonneg : 0 ≤ (1 - (1 - (p : ℝ)) ^ mStar) ^ (N - ∑ s, K s) :=
      pow_nonneg (sub_nonneg.mpr
        (Real.rpow_le_one (sub_nonneg.mpr p.2.2) (sub_le_self 1 p.2.1) hm0)) _
    calc ∑ a ∈ (Finset.range (T + 1)).filter (fun a : ℕ ↦ (a : ℝ) ≤ mStar),
          (1 - (1 - (p : ℝ)) ^ a) ^ (N - ∑ s, K s) * μ.real {x | aboveLevelTestCount x u₀ l = a}
        ≤ ∑ a ∈ (Finset.range (T + 1)).filter (fun a : ℕ ↦ (a : ℝ) ≤ mStar),
            (1 - (1 - (p : ℝ)) ^ mStar) ^ (N - ∑ s, K s) *
              μ.real {x | aboveLevelTestCount x u₀ l = a} := Finset.sum_le_sum hterm_le
      _ = (1 - (1 - (p : ℝ)) ^ mStar) ^ (N - ∑ s, K s) *
            ∑ a ∈ (Finset.range (T + 1)).filter (fun a : ℕ ↦ (a : ℝ) ≤ mStar),
              μ.real {x | aboveLevelTestCount x u₀ l = a} := (Finset.mul_sum _ _ _).symm
      _ ≤ (1 - (1 - (p : ℝ)) ^ mStar) ^ (N - ∑ s, K s) * 1 :=
          mul_le_mul_of_nonneg_left hsum1 hm_nonneg
      _ = (1 - (1 - (p : ℝ)) ^ mStar) ^ (N - ∑ s, K s) := mul_one _
  · have hterm_le : ∀ a ∈ (Finset.range (T + 1)).filter (fun a : ℕ ↦ ¬ (a : ℝ) ≤ mStar),
        (1 - (1 - (p : ℝ)) ^ a) ^ (N - ∑ s, K s) * μ.real {x | aboveLevelTestCount x u₀ l = a} ≤
          μ.real {x | aboveLevelTestCount x u₀ l = a} := fun a _ ↦ by
      have hpow1 : (1 - (1 - (p : ℝ)) ^ a) ^ (N - ∑ s, K s) ≤ 1 :=
        pow_le_one₀ (sub_nonneg.mpr (pow_le_one₀ (sub_nonneg.mpr p.2.2) (sub_le_self 1 p.2.1)))
          (sub_le_self 1 (pow_nonneg (sub_nonneg.mpr p.2.2) a))
      exact mul_le_of_le_one_left measureReal_nonneg hpow1
    calc ∑ a ∈ (Finset.range (T + 1)).filter (fun a : ℕ ↦ ¬ (a : ℝ) ≤ mStar),
          (1 - (1 - (p : ℝ)) ^ a) ^ (N - ∑ s, K s) * μ.real {x | aboveLevelTestCount x u₀ l = a}
        ≤ ∑ a ∈ (Finset.range (T + 1)).filter (fun a : ℕ ↦ ¬ (a : ℝ) ≤ mStar),
            μ.real {x | aboveLevelTestCount x u₀ l = a} := Finset.sum_le_sum hterm_le
      _ = μ.real (⋃ a ∈ (Finset.range (T + 1)).filter (fun a : ℕ ↦ ¬ (a : ℝ) ≤ mStar),
            {x | aboveLevelTestCount x u₀ l = a}) :=
          (measureReal_biUnion_finset (hdisj_a.subset (Finset.filter_subset _ _))
            (fun _ _ ↦ MeasurableSet.of_discrete)).symm
      _ ≤ μ.real {x | mStar ≤ (aboveLevelTestCount x u₀ l : ℝ)} := by
          refine measureReal_mono fun x hx ↦ ?_
          simp only [Set.mem_iUnion, Finset.mem_filter, not_le, Set.mem_ofPred_eq] at hx ⊢
          obtain ⟨a, ⟨_, hgt⟩, hxa⟩ := hx
          rw [hxa]
          exact hgt.le

private lemma bernoulliDesignMeasure_real_intruding_eq_zero_le_of_tail_bound {T N d : ℕ}
    [NeZero d] {K : Fin d → ℕ} {u₀ : Fin N → DefectivityLevel d}
    (hu₀ : u₀ ∈ defectiveVectors d N K)
    (p : unitInterval) (l : Fin d) {δ tail : ℝ} (hδ : 0 ≤ δ)
    (htail : (bernoulliDesignMeasure T N p).real
        {ω | (1 + δ) * ((levelTailAvoidProbI K p l : ℝ) * T) ≤
          (aboveLevelTestCount ω u₀ l : ℝ)} ≤ tail) :
    (bernoulliDesignMeasure T N p).real
        {x | intrudingNondefCount x u₀ (l : DefectivityLevel d) = 0} ≤
      (1 - (1 - (p : ℝ)) ^ ((1 + δ) * (levelTailAvoidProb K (p : ℝ) l * T))) ^ (N - ∑ s, K s) +
        tail := by
  have hm0 : 0 ≤ (1 + δ) * (levelTailAvoidProb K (p : ℝ) l * T) :=
    mul_nonneg (by linarith)
      (mul_nonneg (levelTailAvoidProb_nonneg K p.2.2 l) (Nat.cast_nonneg T))
  refine (bernoulliDesignMeasure_real_intruding_eq_zero_le_add_tail hu₀ p l hm0).trans
    (add_le_add le_rfl ?_)
  simpa [coe_levelTailAvoidProbI] using htail

/-- Sharp Bennett-rate upper bound on `P(G_ℓ = 0)` for `0 ≤ δ` and
`m_ℓ^* = (1 + δ) * (\psi_ℓ * T)`. -/
theorem bernoulliDesignMeasure_real_intruding_eq_zero_le_bennett {T N d : ℕ} [NeZero d]
    {K : Fin d → ℕ} {u₀ : Fin N → DefectivityLevel d} (hu₀ : u₀ ∈ defectiveVectors d N K)
    (p : unitInterval) (l : Fin d) {δ : ℝ} (hδ : 0 ≤ δ) :
    (bernoulliDesignMeasure T N p).real
        {x | intrudingNondefCount x u₀ (l : DefectivityLevel d) = 0} ≤
      (1 - (1 - (p : ℝ)) ^ ((1 + δ) * (levelTailAvoidProb K (p : ℝ) l * T))) ^ (N - ∑ s, K s) +
        Real.exp (-(levelTailAvoidProb K (p : ℝ) l * T) * bennettRate δ) :=
  bernoulliDesignMeasure_real_intruding_eq_zero_le_of_tail_bound hu₀ p l hδ
    (measureReal_ge_one_add_mul_le_exp_bennettRate_of_hasLaw_binomial
      (hasLaw_aboveLevelTestCount hu₀ p l) hδ)

/-- Multiplicative Chernoff/Bernstein upper bound on `P(G_ℓ = 0)` for `0 ≤ δ` with exponent
`-(ψ_ℓ * T) * δ^2 / (2 + 2 * δ / 3)`. -/
theorem bernoulliDesignMeasure_real_intruding_eq_zero_le_chernoff {T N d : ℕ} [NeZero d]
    {K : Fin d → ℕ} {u₀ : Fin N → DefectivityLevel d} (hu₀ : u₀ ∈ defectiveVectors d N K)
    (p : unitInterval) (l : Fin d) {δ : ℝ} (hδ : 0 ≤ δ) :
    (bernoulliDesignMeasure T N p).real
        {x | intrudingNondefCount x u₀ (l : DefectivityLevel d) = 0} ≤
      (1 - (1 - (p : ℝ)) ^ ((1 + δ) * (levelTailAvoidProb K (p : ℝ) l * T))) ^ (N - ∑ s, K s) +
        Real.exp (-(levelTailAvoidProb K (p : ℝ) l * T) * δ ^ 2 / (2 + 2 * δ / 3)) :=
  bernoulliDesignMeasure_real_intruding_eq_zero_le_of_tail_bound hu₀ p l hδ
    (measureReal_ge_one_add_mul_le_exp_of_hasLaw_binomial
      (hasLaw_aboveLevelTestCount hu₀ p l) hδ)

/-- Simplified `δ^2 / 3` multiplicative Chernoff upper bound on `P(G_ℓ = 0)` for `0 ≤ δ ≤ 1`. -/
theorem bernoulliDesignMeasure_real_intruding_eq_zero_le_chernoff_div_three {T N d : ℕ} [NeZero d]
    {K : Fin d → ℕ} {u₀ : Fin N → DefectivityLevel d} (hu₀ : u₀ ∈ defectiveVectors d N K)
    (p : unitInterval) (l : Fin d) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    (bernoulliDesignMeasure T N p).real
        {x | intrudingNondefCount x u₀ (l : DefectivityLevel d) = 0} ≤
      (1 - (1 - (p : ℝ)) ^ ((1 + δ) * (levelTailAvoidProb K (p : ℝ) l * T))) ^ (N - ∑ s, K s) +
        Real.exp (-(levelTailAvoidProb K (p : ℝ) l * T) * δ ^ 2 / 3) :=
  bernoulliDesignMeasure_real_intruding_eq_zero_le_of_tail_bound hu₀ p l hδ0
    (measureReal_ge_one_add_mul_le_exp_div_three_of_hasLaw_binomial
      (hasLaw_aboveLevelTestCount hu₀ p l) hδ0 hδ1)

/-! ### Binomial generating-function identity and bound for `M_ℓ` -/

/-- Exact Binomial generating-function evaluation `E[(1 - p) ^ M_ℓ] = (1 - p * q_ℓ) ^ T`. -/
theorem integral_one_sub_pow_levelTestCount_eq {T N d : ℕ} [NeZero d] {K : Fin d → ℕ}
    {u₀ : Fin N → DefectivityLevel d} (hu₀ : u₀ ∈ defectiveVectors d N K)
    (p : unitInterval) (l : Fin d) :
    ∫ x, (1 - (p : ℝ)) ^ levelTestCount x u₀ l ∂(bernoulliDesignMeasure T N p) =
      (1 - (p : ℝ) * levelOutcomeProb K (p : ℝ) l) ^ T := by
  rw [← TauCeti.Probability.pgf_def,
    TauCeti.Probability.HasLaw.pgf_eq (hasLaw_levelTestCount hu₀ p l),
    TauCeti.Probability.pgf_binomial, coe_levelOutcomeProbI]
  congr 1; ring

/-- Factorization `ψ_ℓ * ((1 - p) ^ (-K_ℓ) - 1) = q_ℓ` when `p ≠ 1`. -/
theorem levelTailAvoidProb_mul_zpow_sub_one_eq_levelOutcomeProb {d : ℕ} (K : Fin d → ℕ)
    {p : ℝ} (hp : p ≠ 1) (l : Fin d) :
    levelTailAvoidProb K p l * ((1 - p) ^ (-(K l : ℤ)) - 1) = levelOutcomeProb K p l := by
  have h1p : 1 - p ≠ 0 := sub_ne_zero.mpr hp.symm
  have hpow_ne : (1 - p) ^ K l ≠ 0 := pow_ne_zero (K l) h1p
  have hIic : Finset.Iic l = insert l (Finset.Iio l) := by ext; simp [le_iff_lt_or_eq]
  rw [levelTailAvoidProb_def, hIic, Finset.prod_insert Finset.notMem_Iio_self,
    levelOutcomeProb_def, zpow_neg, zpow_natCast]
  calc ((1 - p) ^ K l * ∏ t ∈ Finset.Iio l, (1 - p) ^ K t) * (((1 - p) ^ K l)⁻¹ - 1)
      = (∏ t ∈ Finset.Iio l, (1 - p) ^ K t) *
          ((1 - p) ^ K l * ((1 - p) ^ K l)⁻¹ - (1 - p) ^ K l) := by ring
    _ = (∏ t ∈ Finset.Iio l, (1 - p) ^ K t) * (1 - (1 - p) ^ K l) := by
          rw [mul_inv_cancel₀ hpow_ne]

/-- Exponential upper bound `E[(1 - p) ^ M_ℓ] ≤ \exp(-p * ψ_ℓ * d_ℓ * T)` for `p < 1`, where
`d_ℓ = (1 - p) ^ (-K_ℓ) - 1`. -/
theorem integral_one_sub_pow_levelTestCount_le {T N d : ℕ} [NeZero d] {K : Fin d → ℕ}
    {u₀ : Fin N → DefectivityLevel d} (hu₀ : u₀ ∈ defectiveVectors d N K)
    {p : unitInterval} (hp : (p : ℝ) < 1) (l : Fin d) :
    ∫ x, (1 - (p : ℝ)) ^ levelTestCount x u₀ l ∂(bernoulliDesignMeasure T N p) ≤
      Real.exp (-(p : ℝ) * levelTailAvoidProb K (p : ℝ) l *
        ((1 - (p : ℝ)) ^ (-(K l : ℤ)) - 1) * T) := by
  rw [integral_one_sub_pow_levelTestCount_eq hu₀ p l]
  have hq0 : 0 ≤ levelOutcomeProb K (p : ℝ) l := levelOutcomeProb_nonneg K p.2.1 p.2.2 l
  have hq1 : levelOutcomeProb K (p : ℝ) l ≤ 1 := levelOutcomeProb_le_one K p.2.1 p.2.2 l
  have hpq1 : (p : ℝ) * levelOutcomeProb K (p : ℝ) l ≤ 1 :=
    (mul_le_of_le_one_right p.2.1 hq1).trans p.2.2
  have hbase_le : 1 - (p : ℝ) * levelOutcomeProb K (p : ℝ) l ≤
      Real.exp (-((p : ℝ) * levelOutcomeProb K (p : ℝ) l)) := by
    linarith [Real.add_one_le_exp (-((p : ℝ) * levelOutcomeProb K (p : ℝ) l))]
  calc (1 - (p : ℝ) * levelOutcomeProb K (p : ℝ) l) ^ T
      ≤ (Real.exp (-((p : ℝ) * levelOutcomeProb K (p : ℝ) l))) ^ T :=
        pow_le_pow_left₀ (sub_nonneg.mpr hpq1) hbase_le T
    _ = Real.exp ((T : ℝ) * -((p : ℝ) * levelOutcomeProb K (p : ℝ) l)) :=
        (Real.exp_nat_mul _ T).symm
    _ = Real.exp (-(p : ℝ) * levelTailAvoidProb K (p : ℝ) l *
          ((1 - (p : ℝ)) ^ (-(K l : ℤ)) - 1) * T) := by
        rw [← levelTailAvoidProb_mul_zpow_sub_one_eq_levelOutcomeProb K hp.ne l]
        congr 1; ring

/-! ### Algorithm-independent asymptotic converse -/

/-- Boundary counterexample when there are zero non-defective items (`d = 1`, `K = ![N]`):
`defectiveVectors 1 N ![N]` is a singleton, so the constant decoder has zero error probability for
every `T`, showing that a positive non-defective margin is required in the optimal converse. -/
theorem optDecoderErrorProb_eq_zero_of_all_defective (T N : ℕ) (p : unitInterval) :
    let K : Fin 1 → ℕ := ![N]
    let hK : ∑ r, K r ≤ N := by simp [K]
    optDecoderErrorProb 1 T hK p = 0 := by
  intro K hK
  refine le_antisymm ?_ (optDecoderErrorProb_nonneg 1 T hK p)
  refine (optDecoderErrorProb_le hK p (fun _ _ _ ↦ 0)).trans ?_
  rw [decoderErrorProb_def, jointTestMeasure_real_eq_sum_prior]
  simp only [Set.mem_ofPred_eq]
  have hsum0 : ∑ u ∈ defectiveVectors 1 N K,
      (bernoulliDesignMeasure T N p).real
        {x : TestMatrix T N | (fun _ : Fin N ↦ (0 : DefectivityLevel 1)) ≠ u} = 0 := by
    refine Finset.sum_eq_zero fun u hu ↦ ?_
    have hu_cnt :
        (Finset.univ.filter fun i : Fin N ↦ u i = (0 : DefectivityLevel 1)).card = N := by
      simpa [levelCount_def, K] using mem_defectiveVectors.mp hu 0
    have hall :
        Finset.univ.filter (fun i : Fin N ↦ u i = (0 : DefectivityLevel 1)) = Finset.univ :=
      Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by simp [hu_cnt])
    have hu_eq : u = fun _ ↦ (0 : DefectivityLevel 1) := funext fun i ↦ by
      have hi : i ∈ Finset.univ.filter (fun j : Fin N ↦ u j = (0 : DefectivityLevel 1)) :=
        hall.symm ▸ Finset.mem_univ i
      exact (Finset.mem_filter.mp hi).2
    simp [hu_eq]
  rw [hsum0, mul_zero]

private lemma self_le_choose_of_pos_of_lt {k m : ℕ} (hk : 1 ≤ k) (hkm : k < m) :
    m ≤ m.choose k := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hm0 : k' + 2 ≤ m := by omega
  refine Nat.le_induction ?_ ?_ m hm0
  · simp [Nat.choose_succ_self_right]
  · intro n hn ih
    rw [Nat.choose_succ_succ, Nat.succ_eq_add_one]
    have hpos : 1 ≤ n.choose k' := Nat.choose_pos (by omega)
    omega

private lemma mul_le_zpow_neg_sub_one {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (k : ℕ) :
    (k : ℝ) * q ≤ (1 - q) ^ (-(k : ℤ)) - 1 := by
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  have hinv_ge : 1 + q ≤ (1 - q)⁻¹ := by
    rw [← one_div, le_div_iff₀ h1q]
    nlinarith [sq_nonneg q]
  have hbern : 1 + (k : ℝ) * q ≤ (1 + q) ^ k :=
    one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ q) k
  have hpow : (1 + q) ^ k ≤ (1 - q) ^ (-(k : ℤ)) := by
    rw [zpow_neg, zpow_natCast, ← inv_pow]
    exact pow_le_pow_left₀ (by linarith) hinv_ge k
  linarith

/-- **Algorithm-Independent Converse (sharp `1 / 2` form)**: for fixed `d ≥ 1`, `c > 0`, `ν > 0`,
and `δ > 0`, whenever `(1 + c) * ∑ r, K n r ≤ N n` eventually, `∑ r, K n r → ∞`,
`(p n : ℝ) = ν / ∑ r, K n r` eventually, and `(T n : ℝ) ≤ (1 - δ) * ddTFin (K n) ν` eventually,
every threshold `η < 1 / 2` eventually lower-bounds `optDecoderErrorProb d (T n) (hK n) (p n)`
(and hence the error probability of every decoder). -/
theorem eventually_eta_le_optDecoderErrorProb {d : ℕ} [NeZero d] {N T : ℕ → ℕ}
    {K : ℕ → Fin d → ℕ} (hK : ∀ n, ∑ r, K n r ≤ N n) {c ν δ : ℝ} (hc : 0 < c) (hν : 0 < ν)
    (hδ : 0 < δ) (hN_margin : ∀ᶠ n in atTop, (1 + c) * ((∑ r, K n r : ℕ) : ℝ) ≤ N n)
    (hK_lim : Tendsto (fun n ↦ ∑ r, K n r) atTop atTop) {p : ℕ → unitInterval}
    (hp : ∀ᶠ n in atTop, (p n : ℝ) = ν / (∑ r, K n r : ℕ))
    (hT : ∀ᶠ n in atTop, (T n : ℝ) ≤ (1 - δ) * ddTFin (K n) ν)
    {η : ℝ} (hη : η < 1 / 2) :
    ∀ᶠ n in atTop, η ≤ optDecoderErrorProb d (T n) (hK n) (p n) := by
  let Ktot : ℕ → ℕ := fun n ↦ ∑ r, K n r
  have hKtot_r : Tendsto (fun n ↦ (Ktot n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hK_lim
  rcases le_or_gt 1 δ with hδ1 | hδ1
  · have hcK : Tendsto (fun n ↦ c * (Ktot n : ℝ)) atTop atTop :=
      Tendsto.const_mul_atTop hc hKtot_r
    filter_upwards [hT, hN_margin, hK_lim.eventually_ge_atTop 3,
      hKtot_r.eventually_ge_atTop ν, hcK.eventually_ge_atTop 1]
      with n hTn hNn hK3 hνKn hcKn
    have hdd0 : 0 ≤ ddTFin (K n) ν := ddTFin_nonneg (K n) hν.le hνKn
    have hTn0 : T n = 0 := Nat.eq_zero_of_le_zero (by
      exact_mod_cast hTn.trans (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hδ1) hdd0))
    have hKN_lt : Ktot n < N n := by
      have hlt_r : (Ktot n : ℝ) + 1 ≤ N n := by dsimp [Ktot] at hcKn ⊢; nlinarith
      exact_mod_cast hlt_r
    have hK3' : 3 ≤ Ktot n := hK3
    have hN3 : 3 ≤ N n := by omega
    have hmult_ge : N n ≤ Nat.deficientMultinomial (N n) (K n) := by
      rw [Nat.deficientMultinomial_of_le (hK n)]
      have hch : N n ≤ (N n).choose (Ktot n) := self_le_choose_of_pos_of_lt (by omega) hKN_lt
      have hm_pos : 1 ≤ Nat.multinomial Finset.univ (K n) := Nat.multinomial_pos Finset.univ (K n)
      exact hch.trans (Nat.le_mul_of_pos_right _ hm_pos)
    rw [le_optDecoderErrorProb_iff]
    intro alg
    have hsuc_le : decoderSuccessProb (T := T n) (hK n) (p n) alg ≤ 1 / 3 := by
      rw [decoderSuccessProb_def]
      calc (jointTestMeasure (T n) (hK n) (p n)).real
              {ux | alg ux.2 (testOutcome ux.2 ux.1) = ux.1}
          ≤ ((d + 1 : ℝ) ^ (T n)) / (Nat.deficientMultinomial (N n) (K n) : ℝ) :=
            countingBound_jointTestMeasure_le (hK n) (p n) alg
        _ = 1 / (Nat.deficientMultinomial (N n) (K n) : ℝ) := by rw [hTn0, pow_zero]
        _ ≤ 1 / (N n : ℝ) :=
            one_div_le_one_div_of_le (by exact_mod_cast (by omega : 0 < N n))
              (by exact_mod_cast hmult_ge)
        _ ≤ 1 / 3 :=
            one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hN3)
    have hsum := decoderSuccessProb_add_decoderErrorProb_eq_one (T := T n) (hK n) (p n) alg
    linarith
  · let T' : ℕ → ℕ := fun n ↦ ⌊(1 - δ / 2) * ddTFin (K n) ν⌋₊
    let u₀ : ∀ n, Fin (N n) → DefectivityLevel d :=
      fun n ↦ Classical.choose (defectiveVectors_nonempty_iff.mpr (hK n))
    have hu₀ : ∀ n, u₀ n ∈ defectiveVectors d (N n) (K n) :=
      fun n ↦ Classical.choose_spec (defectiveVectors_nonempty_iff.mpr (hK n))
    let rStar : ℕ → Fin d := fun n ↦ Classical.choose (exists_ddTFin_eq_ddTLevel (K n) ν)
    have hrStar_eq : ∀ n, ddTFin (K n) ν = ddTLevel (K n) ν (rStar n) :=
      fun n ↦ Classical.choose_spec (exists_ddTFin_eq_ddTLevel (K n) ν)
    have hrStar : ∀ n r, ddTLevel (K n) ν r ≤ ddTLevel (K n) ν (rStar n) := fun n r ↦ by
      rw [← hrStar_eq n]; exact ddTLevel_le_ddTFin (K n) ν r
    have hdd_lim : Tendsto (fun n ↦ ddTFin (K n) ν) atTop atTop :=
      tendsto_ddTFin_atTop hν hK_lim
    have hKr_lim : Tendsto (fun n ↦ K n (rStar n)) atTop atTop :=
      tendsto_dd_max_level_atTop hν hK_lim hrStar
    have hKr_log_div : Tendsto
        (fun n ↦ (K n (rStar n) : ℝ) / (Ktot n : ℝ) * Real.log (K n (rStar n))) atTop atTop :=
      tendsto_dd_max_level_mul_log_div_atTop hν hK_lim hrStar
    have hT'_upper : ∀ᶠ n in atTop, (T' n : ℝ) ≤ (1 - δ / 2) * ddTFin (K n) ν := by
      filter_upwards [hKtot_r.eventually_ge_atTop ν] with n hνKn
      exact Nat.floor_le
        (mul_nonneg (by linarith) (ddTFin_nonneg (K n) hν.le hνKn))
    have hT'_lower : ∀ᶠ n in atTop, (1 - δ) * ddTFin (K n) ν ≤ (T' n : ℝ) := by
      have hgap : Tendsto (fun n ↦ (δ / 2) * ddTFin (K n) ν) atTop atTop :=
        Tendsto.const_mul_atTop (half_pos hδ) hdd_lim
      filter_upwards [hgap.eventually_ge_atTop 1] with n hgap1
      have hfl := (Nat.lt_floor_add_one ((1 - δ / 2) * ddTFin (K n) ν)).le
      dsimp [T']
      linarith
    have hsole_lim : Tendsto (fun n ↦ (bernoulliDesignMeasure (T' n) (N n) (p n)).real
        {x | ∃ i : Fin (N n),
          u₀ n i = (rStar n : DefectivityLevel d) ∧ soleDefectiveTestCount x (u₀ n) i = 0})
        atTop (𝓝 1) :=
      tendsto_soleDefectiveTestCount_eq_zero_of_le_ddTFin hu₀ hν (half_pos hδ) hp hK_lim
        hrStar hT'_upper
    have hp_lim : Tendsto (fun n ↦ (p n : ℝ)) atTop (𝓝 0) :=
      (tendsto_const_nhds.div_atTop hKtot_r).congr' (hp.mono fun _ h ↦ h.symm)
    let ψ : ℕ → ℝ := fun n ↦ levelTailAvoidProb (K n) (p n : ℝ) (rStar n)
    have hψT_lim : Tendsto (fun n ↦ ψ n * (T' n : ℝ)) atTop atTop := by
      have hbase : Tendsto
          (fun n ↦ ((1 - δ) / ν) * (Ktot n : ℝ) * Real.log (K n (rStar n))) atTop atTop := by
        have h1 : Tendsto (fun n ↦ ((1 - δ) / ν) * (Ktot n : ℝ)) atTop atTop :=
          Tendsto.const_mul_atTop (div_pos (sub_pos.mpr hδ1) hν) hKtot_r
        exact h1.atTop_mul_atTop₀
          (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hKr_lim))
      refine tendsto_atTop_mono' atTop ?_ hbase
      filter_upwards [hp, hT'_lower, hK_lim.eventually_gt_atTop 0,
        hKtot_r.eventually_gt_atTop ν] with n hpn hT'lo hKpos hνKn
      have hψ_dd : ψ n = ddPsi (K n) ν (rStar n) := by dsimp [ψ]; rw [ddPsi_def, hpn]
      have hcancel := ddPsi_mul_ddTLevel hν.ne' hKpos hνKn (rStar n)
      have hψ0 : 0 ≤ ψ n := levelTailAvoidProb_nonneg (K n) (p n).2.2 (rStar n)
      calc ((1 - δ) / ν) * (Ktot n : ℝ) * Real.log (K n (rStar n))
          = ((1 - δ) / ν) * (ν * ddPsi (K n) ν (rStar n) * ddTFin (K n) ν) := by
            rw [hrStar_eq n, hcancel]; ring
        _ = ψ n * ((1 - δ) * ddTFin (K n) ν) := by rw [hψ_dd]; field_simp [hν.ne']
        _ ≤ ψ n * (T' n : ℝ) := mul_le_mul_of_nonneg_left hT'lo hψ0
    have hG_lim : Tendsto (fun n ↦ (bernoulliDesignMeasure (T' n) (N n) (p n)).real
        {x | intrudingNondefCount x (u₀ n) (rStar n : DefectivityLevel d) = 0}) atTop (𝓝 0) := by
      let mStar : ℕ → ℝ := fun n ↦ (1 + δ / 2) * (ψ n * (T' n : ℝ))
      let chTerm1 : ℕ → ℝ :=
        fun n ↦ (1 - (1 - (p n : ℝ)) ^ (mStar n)) ^ (N n - Ktot n)
      let chTerm2 : ℕ → ℝ :=
        fun n ↦ Real.exp (-(ψ n * (T' n : ℝ)) * (δ / 2) ^ 2 / (2 + 2 * (δ / 2) / 3))
      have hch2_lim : Tendsto chTerm2 atTop (𝓝 0) := by
        have hrate_pos : 0 < (δ / 2) ^ 2 / (2 + 2 * (δ / 2) / 3) :=
          div_pos (sq_pos_of_pos (half_pos hδ)) (by linarith)
        have harg : Tendsto
            (fun n ↦ (ψ n * (T' n : ℝ)) * ((δ / 2) ^ 2 / (2 + 2 * (δ / 2) / 3))) atTop atTop :=
          hψT_lim.atTop_mul_const hrate_pos
        refine (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp harg)).congr fun n ↦ ?_
        dsimp [chTerm2]; congr 1; ring
      have hch1_lim : Tendsto chTerm1 atTop (𝓝 0) := by
        have hδ8_pos : 0 < δ ^ 2 / 8 := by positivity
        have hupper_lim : Tendsto
            (fun n ↦ Real.exp (-(c * (Ktot n : ℝ) ^ (δ ^ 2 / 8)))) atTop (𝓝 0) :=
          Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
            (Tendsto.const_mul_atTop hc ((tendsto_rpow_atTop hδ8_pos).comp hKtot_r)))
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper_lim ?_ ?_
        · exact Eventually.of_forall fun n ↦ by
            have hm0 : 0 ≤ mStar n := mul_nonneg (by linarith)
              (mul_nonneg (levelTailAvoidProb_nonneg (K n) (p n).2.2 _) (Nat.cast_nonneg _))
            exact pow_nonneg (sub_nonneg.mpr
              (Real.rpow_le_one (sub_nonneg.mpr (p n).2.2) (sub_le_self 1 (p n).2.1) hm0)) _
        · filter_upwards [hp, hN_margin, hT'_upper, hK_lim.eventually_gt_atTop 0,
            hKtot_r.eventually_gt_atTop ν, hKr_lim.eventually_ge_atTop 1,
            hp_lim.eventually (Iic_mem_nhds hδ8_pos)]
            with n hpn hNn hT'up hKpos hνKn hKr1 hp_small
          have hKpos_r : (0 : ℝ) < Ktot n := Nat.cast_pos.mpr hKpos
          have hp_lt1 : (p n : ℝ) < 1 := by
            have : δ ^ 2 < 1 := by nlinarith
            linarith
          have h1p_pos : 0 < 1 - (p n : ℝ) := sub_pos.mpr hp_lt1
          have hψ_dd : ψ n = ddPsi (K n) ν (rStar n) := by dsimp [ψ]; rw [ddPsi_def, hpn]
          have hcancel := ddPsi_mul_ddTLevel hν.ne' hKpos hνKn (rStar n)
          have hψ0 : 0 ≤ ψ n := levelTailAvoidProb_nonneg (K n) (p n).2.2 (rStar n)
          have hmStar_le :
              mStar n ≤ (1 - δ ^ 2 / 4) * ((Ktot n : ℝ) / ν) * Real.log (K n (rStar n)) := by
            calc mStar n
                ≤ (1 + δ / 2) * (ψ n * ((1 - δ / 2) * ddTFin (K n) ν)) :=
                  mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hT'up hψ0) (by linarith)
              _ = (1 - δ ^ 2 / 4) *
                    ((1 / ν) * (ν * ddPsi (K n) ν (rStar n) * ddTFin (K n) ν)) := by
                  rw [hψ_dd]; field_simp [hν.ne']; ring
              _ = (1 - δ ^ 2 / 4) * ((Ktot n : ℝ) / ν) * Real.log (K n (rStar n)) := by
                  rw [hrStar_eq n, hcancel]; ring
          have hlog1p_ge : -((p n : ℝ) / (1 - (p n : ℝ))) ≤ Real.log (1 - (p n : ℝ)) := by
            have h1 := Real.log_le_sub_one_of_pos (inv_pos.mpr h1p_pos)
            have h2 : (1 - (p n : ℝ))⁻¹ - 1 = (p n : ℝ) / (1 - (p n : ℝ)) := by
              field_simp [h1p_pos.ne']; ring
            rw [h2] at h1
            rw [← neg_neg (Real.log (1 - (p n : ℝ))), ← Real.log_inv]
            exact neg_le_neg h1
          have hcoeff_le : (1 - δ ^ 2 / 4) / (1 - (p n : ℝ)) ≤ 1 - δ ^ 2 / 8 := by
            rw [div_le_iff₀ h1p_pos]
            nlinarith [(p n).2.1]
          have hKr_le_Ktot : (K n (rStar n) : ℝ) ≤ Ktot n := by
            exact_mod_cast Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
              (Finset.mem_univ (rStar n))
          have hlog_Kr_le : Real.log (K n (rStar n)) ≤ Real.log (Ktot n) :=
            Real.log_le_log (Nat.cast_pos.mpr hKr1) hKr_le_Ktot
          have hm0 : 0 ≤ mStar n :=
            mul_nonneg (by linarith) (mul_nonneg hψ0 (Nat.cast_nonneg _))
          have hexp_ge : -((1 - δ ^ 2 / 8) * Real.log (Ktot n)) ≤
              Real.log (1 - (p n : ℝ)) * mStar n := by
            have hnp_nonneg : 0 ≤ (p n : ℝ) / (1 - (p n : ℝ)) := div_nonneg (p n).2.1 h1p_pos.le
            have hstep1 : -(mStar n * ((p n : ℝ) / (1 - (p n : ℝ)))) ≤
                Real.log (1 - (p n : ℝ)) * mStar n := by
              have := mul_le_mul_of_nonneg_right hlog1p_ge hm0
              linarith
            have hstep2 : mStar n * ((p n : ℝ) / (1 - (p n : ℝ))) ≤
                (1 - δ ^ 2 / 8) * Real.log (Ktot n) := by
              have hpn' : (p n : ℝ) = ν / (Ktot n : ℝ) := hpn
              calc mStar n * ((p n : ℝ) / (1 - (p n : ℝ)))
                  ≤ ((1 - δ ^ 2 / 4) * ((Ktot n : ℝ) / ν) * Real.log (K n (rStar n))) *
                      ((p n : ℝ) / (1 - (p n : ℝ))) :=
                    mul_le_mul_of_nonneg_right hmStar_le hnp_nonneg
                _ = ((1 - δ ^ 2 / 4) / (1 - (p n : ℝ))) * Real.log (K n (rStar n)) := by
                    rw [hpn']; field_simp [hν.ne', hKpos_r.ne', h1p_pos.ne']
                _ ≤ (1 - δ ^ 2 / 8) * Real.log (K n (rStar n)) :=
                    mul_le_mul_of_nonneg_right hcoeff_le (Real.log_natCast_nonneg _)
                _ ≤ (1 - δ ^ 2 / 8) * Real.log (Ktot n) :=
                    mul_le_mul_of_nonneg_left hlog_Kr_le (by nlinarith)
            linarith
          have hrpow_ge : (Ktot n : ℝ) ^ (-(1 - δ ^ 2 / 8)) ≤ (1 - (p n : ℝ)) ^ (mStar n) := by
            rw [Real.rpow_def_of_pos hKpos_r, Real.rpow_def_of_pos h1p_pos]
            refine Real.exp_le_exp.mpr ?_
            linarith [show Real.log (Ktot n) * -(1 - δ ^ 2 / 8) =
              -((1 - δ ^ 2 / 8) * Real.log (Ktot n)) by ring]
          have hNK_ge : c * (Ktot n : ℝ) ≤ ((N n - Ktot n : ℕ) : ℝ) := by
            rw [Nat.cast_sub (hK n)]
            dsimp [Ktot] at hNn ⊢
            linarith
          have hbase_exp : 1 - (1 - (p n : ℝ)) ^ (mStar n) ≤
              Real.exp (-(1 - (p n : ℝ)) ^ (mStar n)) := by
            linarith [Real.add_one_le_exp (-(1 - (p n : ℝ)) ^ (mStar n))]
          have hbase_0 : 0 ≤ 1 - (1 - (p n : ℝ)) ^ (mStar n) :=
            sub_nonneg.mpr (Real.rpow_le_one h1p_pos.le (sub_le_self 1 (p n).2.1) hm0)
          calc chTerm1 n
              ≤ (Real.exp (-(1 - (p n : ℝ)) ^ (mStar n))) ^ (N n - Ktot n) :=
                pow_le_pow_left₀ hbase_0 hbase_exp _
            _ = Real.exp (-(((N n - Ktot n : ℕ) : ℝ) * (1 - (p n : ℝ)) ^ (mStar n))) := by
                rw [← Real.exp_nat_mul]; congr 1; ring
            _ ≤ Real.exp (-(c * (Ktot n : ℝ) * (Ktot n : ℝ) ^ (-(1 - δ ^ 2 / 8)))) := by
                refine Real.exp_le_exp.mpr (neg_le_neg ?_)
                exact mul_le_mul hNK_ge hrpow_ge
                  (Real.rpow_nonneg hKpos_r.le _) (Nat.cast_nonneg _)
            _ = Real.exp (-(c * (Ktot n : ℝ) ^ (δ ^ 2 / 8))) := by
                congr 2; rw [mul_assoc]; congr 1
                calc (Ktot n : ℝ) * (Ktot n : ℝ) ^ (-(1 - δ ^ 2 / 8))
                    = (Ktot n : ℝ) ^ (1 : ℝ) * (Ktot n : ℝ) ^ (-(1 - δ ^ 2 / 8)) := by
                        rw [Real.rpow_one]
                  _ = (Ktot n : ℝ) ^ (1 + -(1 - δ ^ 2 / 8)) :=
                        (Real.rpow_add hKpos_r _ _).symm
                  _ = (Ktot n : ℝ) ^ (δ ^ 2 / 8) := by congr 1; ring
      have hsum_lim : Tendsto (fun n ↦ chTerm1 n + chTerm2 n) atTop (𝓝 0) := by
        simpa using hch1_lim.add hch2_lim
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum_lim
        (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
      exact Eventually.of_forall fun n ↦
        bernoulliDesignMeasure_real_intruding_eq_zero_le_chernoff (hu₀ n) (p n) (rStar n)
          (half_pos hδ).le
    have hM_lim : Tendsto (fun n ↦
        ∫ x, (1 - (p n : ℝ)) ^ levelTestCount x (u₀ n) (rStar n)
          ∂(bernoulliDesignMeasure (T' n) (N n) (p n))) atTop (𝓝 0) := by
      let expM : ℕ → ℝ := fun n ↦
        Real.exp (-(p n : ℝ) * ψ n * ((1 - (p n : ℝ)) ^ (-(K n (rStar n) : ℤ)) - 1) * (T' n : ℝ))
      have hexpM_lim : Tendsto expM atTop (𝓝 0) := by
        have harg_lim : Tendsto (fun n ↦ (p n : ℝ) * ψ n *
            ((1 - (p n : ℝ)) ^ (-(K n (rStar n) : ℤ)) - 1) * (T' n : ℝ)) atTop atTop := by
          have hlow : Tendsto (fun n ↦
              (ν * (1 - δ)) * ((K n (rStar n) : ℝ) / (Ktot n : ℝ) * Real.log (K n (rStar n))))
              atTop atTop :=
            Tendsto.const_mul_atTop (mul_pos hν (sub_pos.mpr hδ1)) hKr_log_div
          refine tendsto_atTop_mono' atTop ?_ hlow
          filter_upwards [hp, hT'_lower, hK_lim.eventually_gt_atTop 0,
            hKtot_r.eventually_gt_atTop ν,
            hp_lim.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))]
            with n hpn hT'lo hKpos hνKn hp_half
          have hKpos_r : (0 : ℝ) < Ktot n := Nat.cast_pos.mpr hKpos
          have hp_lt1 : (p n : ℝ) < 1 := by linarith
          have hdr : (K n (rStar n) : ℝ) * (p n : ℝ) ≤
              (1 - (p n : ℝ)) ^ (-(K n (rStar n) : ℤ)) - 1 :=
            mul_le_zpow_neg_sub_one (p n).2.1 hp_lt1 (K n (rStar n))
          have hψ_dd : ψ n = ddPsi (K n) ν (rStar n) := by dsimp [ψ]; rw [ddPsi_def, hpn]
          have hcancel : ν * ddPsi (K n) ν (rStar n) * ddTLevel (K n) ν (rStar n) =
              (Ktot n : ℝ) * Real.log (K n (rStar n)) :=
            ddPsi_mul_ddTLevel hν.ne' hKpos hνKn (rStar n)
          have hψ0 : 0 ≤ ψ n := levelTailAvoidProb_nonneg (K n) (p n).2.2 (rStar n)
          have hpψT : (1 - δ) * Real.log (K n (rStar n)) ≤ (p n : ℝ) * ψ n * (T' n : ℝ) := by
            calc (1 - δ) * Real.log (K n (rStar n))
                = (1 - δ) * ((1 / (Ktot n : ℝ)) *
                    (ν * ddPsi (K n) ν (rStar n) * ddTFin (K n) ν)) := by
                  rw [hrStar_eq n, hcancel]; field_simp [hKpos_r.ne']
              _ = ((p n : ℝ) * ψ n) * ((1 - δ) * ddTFin (K n) ν) := by
                  rw [hpn, hψ_dd]; ring
              _ ≤ (p n : ℝ) * ψ n * (T' n : ℝ) :=
                  mul_le_mul_of_nonneg_left hT'lo (mul_nonneg (p n).2.1 hψ0)
          calc (ν * (1 - δ)) * ((K n (rStar n) : ℝ) / (Ktot n : ℝ) * Real.log (K n (rStar n)))
              = ((1 - δ) * Real.log (K n (rStar n))) * ((K n (rStar n) : ℝ) * (p n : ℝ)) := by
                rw [hpn]; ring
            _ ≤ ((p n : ℝ) * ψ n * (T' n : ℝ)) *
                  ((1 - (p n : ℝ)) ^ (-(K n (rStar n) : ℤ)) - 1) :=
                mul_le_mul hpψT hdr (mul_nonneg (Nat.cast_nonneg _) (p n).2.1)
                  (mul_nonneg (mul_nonneg (p n).2.1 hψ0) (Nat.cast_nonneg _))
            _ = (p n : ℝ) * ψ n *
                  ((1 - (p n : ℝ)) ^ (-(K n (rStar n) : ℤ)) - 1) * (T' n : ℝ) := by ring
        refine (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp harg_lim)).congr
          fun n ↦ ?_
        dsimp [expM]; congr 1; ring
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexpM_lim ?_ ?_
      · exact Eventually.of_forall fun n ↦
          integral_nonneg fun _ ↦ pow_nonneg (sub_nonneg.mpr (p n).2.2) _
      · filter_upwards [hp_lim.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))]
          with n hp_half
        exact integral_one_sub_pow_levelTestCount_le (hu₀ n) (by linarith) (rStar n)
    have hH_lim : Tendsto (fun n ↦ (bernoulliDesignMeasure (T' n) (N n) (p n)).real
        {x | testedNondefCount x (u₀ n) (rStar n : DefectivityLevel d) = 0}) atTop (𝓝 0) := by
      have hGM : Tendsto (fun n ↦ (bernoulliDesignMeasure (T' n) (N n) (p n)).real
          {x | intrudingNondefCount x (u₀ n) (rStar n : DefectivityLevel d) = 0} +
          ∫ x, (1 - (p n : ℝ)) ^ levelTestCount x (u₀ n) (rStar n)
            ∂(bernoulliDesignMeasure (T' n) (N n) (p n))) atTop (𝓝 0) := by
        simpa using hG_lim.add hM_lim
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hGM
        (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
      exact Eventually.of_forall fun n ↦
        bernoulliDesignMeasure_real_testedNondef_eq_zero_le (u₀ n) (p n) (rStar n)
    have hlb_lim : Tendsto (fun n ↦
        (1 / 2 : ℝ) * (bernoulliDesignMeasure (T' n) (N n) (p n)).real
          {x | ∃ i : Fin (N n),
            u₀ n i = (rStar n : DefectivityLevel d) ∧ soleDefectiveTestCount x (u₀ n) i = 0} -
        (1 / 2 : ℝ) * (bernoulliDesignMeasure (T' n) (N n) (p n)).real
          {x | testedNondefCount x (u₀ n) (rStar n : DefectivityLevel d) = 0})
        atTop (𝓝 (1 / 2)) := by
      have h1 := (tendsto_const_nhds (x := (1 / 2 : ℝ))).mul hsole_lim
      have h2 := (tendsto_const_nhds (x := (1 / 2 : ℝ))).mul hH_lim
      simpa using h1.sub h2
    filter_upwards [hT, hT'_lower, hlb_lim.eventually (Ici_mem_nhds hη)] with n hTn hT'lo hη_le
    have hTT' : T n ≤ T' n := Nat.cast_le.mp (hTn.trans hT'lo)
    exact (hη_le.trans (le_optDecoderErrorProb_of_soleDefective_zero_and_testedNondef
      (hK n) (hu₀ n) (p n) (rStar n))).trans (sInf_decoderErrorProb_antitone hTT' (hK n) (p n))

/-- **Algorithm-Independent Converse (`1 / 4` lower bound)**: under a linear non-defective margin
`(1 + c) * ∑ r, K n r ≤ N n` (`c > 0`), `∑ r, K n r → ∞`, `(p n : ℝ) = ν / ∑ r, K n r`, and
`(T n : ℝ) ≤ (1 - δ) * ddTFin (K n) ν`, eventually `1 / 4 ≤ optDecoderErrorProb` and every
deterministic decoder has error probability at least `1 / 4`. -/
theorem eventually_le_optDecoderErrorProb {d : ℕ} [NeZero d] {N T : ℕ → ℕ} {K : ℕ → Fin d → ℕ}
    (hK : ∀ n, ∑ r, K n r ≤ N n) {c ν δ : ℝ} (hc : 0 < c) (hν : 0 < ν) (hδ : 0 < δ)
    (hN_margin : ∀ᶠ n in atTop, (1 + c) * ((∑ r, K n r : ℕ) : ℝ) ≤ N n)
    (hK_lim : Tendsto (fun n ↦ ∑ r, K n r) atTop atTop) {p : ℕ → unitInterval}
    (hp : ∀ᶠ n in atTop, (p n : ℝ) = ν / (∑ r, K n r : ℕ))
    (hT : ∀ᶠ n in atTop, (T n : ℝ) ≤ (1 - δ) * ddTFin (K n) ν) :
    (∀ᶠ n in atTop, (1 / 4 : ℝ) ≤ optDecoderErrorProb d (T n) (hK n) (p n)) ∧
      (∀ᶠ n in atTop, ∀ alg : Decoder (T n) (N n) (DefectivityLevel d),
        (1 / 4 : ℝ) ≤ decoderErrorProb (T := T n) (hK n) (p n) alg) := by
  have hev := eventually_eta_le_optDecoderErrorProb hK hc hν hδ hN_margin hK_lim hp hT
    (by norm_num : (1 / 4 : ℝ) < 1 / 2)
  exact ⟨hev, hev.mono fun n hn alg ↦ hn.trans (optDecoderErrorProb_le (hK n) (p n) alg)⟩

/-- Sublinear-sparsity corollary of the algorithm-independent converse: when
`(∑ r, K n r : ℝ) / N n → 0` and `∑ r, K n r → ∞`, `optDecoderErrorProb` is eventually at least
`η` for every `η < 1 / 2` (and in particular at least `1 / 4`). -/
theorem eventually_le_optDecoderErrorProb_of_div_tendsto_zero {d : ℕ} [NeZero d] {N T : ℕ → ℕ}
    {K : ℕ → Fin d → ℕ} (hK : ∀ n, ∑ r, K n r ≤ N n) {ν δ : ℝ} (hν : 0 < ν) (hδ : 0 < δ)
    (hKN_zero : Tendsto (fun n ↦ ((∑ r, K n r : ℕ) : ℝ) / (N n : ℝ)) atTop (𝓝 0))
    (hK_lim : Tendsto (fun n ↦ ∑ r, K n r) atTop atTop) {p : ℕ → unitInterval}
    (hp : ∀ᶠ n in atTop, (p n : ℝ) = ν / (∑ r, K n r : ℕ))
    (hT : ∀ᶠ n in atTop, (T n : ℝ) ≤ (1 - δ) * ddTFin (K n) ν) :
    (∀ η : ℝ, η < 1 / 2 → ∀ᶠ n in atTop, η ≤ optDecoderErrorProb d (T n) (hK n) (p n)) ∧
      (∀ᶠ n in atTop, ∀ alg : Decoder (T n) (N n) (DefectivityLevel d),
        (1 / 4 : ℝ) ≤ decoderErrorProb (T := T n) (hK n) (p n) alg) := by
  have hN_margin : ∀ᶠ n in atTop, (1 + (1 : ℝ)) * ((∑ r, K n r : ℕ) : ℝ) ≤ N n := by
    filter_upwards [hKN_zero.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
      hK_lim.eventually_gt_atTop 0] with n hdiv hKpos
    have hNpos : 0 < N n := lt_of_lt_of_le hKpos (hK n)
    have hle := (div_le_iff₀ (Nat.cast_pos.mpr hNpos)).mp hdiv
    linarith
  exact ⟨fun η hη ↦ eventually_eta_le_optDecoderErrorProb hK zero_lt_one hν hδ hN_margin hK_lim
      hp hT hη,
    (eventually_le_optDecoderErrorProb hK zero_lt_one hν hδ hN_margin hK_lim hp hT).2⟩

/-- Power-law sparsity specialization (`0 < α < 1`, `(∑ r, K n r) / N n ^ α → c > 0`, `N n → ∞`):
whenever `(T n : ℝ) ≤ (1 - δ) * ddTFin (K n) ν` eventually, `optDecoderErrorProb` is bounded away
from zero (`≥ η` eventually for every `η < 1 / 2`, and in particular `≥ 1 / 4`). -/
theorem genconv_section2_scaling {d : ℕ} [NeZero d] {N T : ℕ → ℕ} {K : ℕ → Fin d → ℕ}
    (hK : ∀ n, ∑ r, K n r ≤ N n) {α c ν δ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hc : 0 < c)
    (hν : 0 < ν) (hδ : 0 < δ) {p : ℕ → unitInterval}
    (hp : ∀ᶠ n in atTop, (p n : ℝ) = ν / (∑ r, K n r : ℕ)) (hN : Tendsto N atTop atTop)
    (hK_asymp : Tendsto (fun n ↦ ((∑ r, K n r : ℕ) : ℝ) / (N n : ℝ) ^ α) atTop (𝓝 c))
    (hT : ∀ᶠ n in atTop, (T n : ℝ) ≤ (1 - δ) * ddTFin (K n) ν) :
    (∀ η : ℝ, η < 1 / 2 → ∀ᶠ n in atTop, η ≤ optDecoderErrorProb d (T n) (hK n) (p n)) ∧
      (∀ᶠ n in atTop, ∀ alg : Decoder (T n) (N n) (DefectivityLevel d),
        (1 / 4 : ℝ) ≤ decoderErrorProb (T := T n) (hK n) (p n) alg) := by
  have hNr : Tendsto (fun n ↦ (N n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hN
  have hNα : Tendsto (fun n ↦ (N n : ℝ) ^ α) atTop atTop := (tendsto_rpow_atTop hα0).comp hNr
  have hK_r : Tendsto (fun n ↦ ((∑ r, K n r : ℕ) : ℝ)) atTop atTop := by
    refine (hK_asymp.pos_mul_atTop hc hNα).congr' ?_
    filter_upwards [hN.eventually_gt_atTop 0] with n hn
    exact div_mul_cancel₀ _ (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) α).ne'
  have hK_lim : Tendsto (fun n ↦ ∑ r, K n r) atTop atTop := tendsto_natCast_atTop_iff.mp hK_r
  have hKN_zero : Tendsto (fun n ↦ ((∑ r, K n r : ℕ) : ℝ) / (N n : ℝ)) atTop (𝓝 0) := by
    have hrpow0 : Tendsto (fun n ↦ (N n : ℝ) ^ (-(1 - α))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (sub_pos.mpr hα1)).comp hNr
    have hmul := hK_asymp.mul hrpow0
    rw [mul_zero] at hmul
    refine hmul.congr' ?_
    filter_upwards [hN.eventually_gt_atTop 0] with n hn
    have hNpos : (0 : ℝ) < N n := Nat.cast_pos.mpr hn
    calc (((∑ r, K n r : ℕ) : ℝ) / (N n : ℝ) ^ α) * (N n : ℝ) ^ (-(1 - α))
        = ((∑ r, K n r : ℕ) : ℝ) * ((N n : ℝ) ^ (-α) * (N n : ℝ) ^ (-(1 - α))) := by
          rw [div_eq_mul_inv, ← Real.rpow_neg hNpos.le]
          ring
      _ = ((∑ r, K n r : ℕ) : ℝ) * (N n : ℝ) ^ (-1 : ℝ) := by
          rw [← Real.rpow_add hNpos]; congr 2; ring
      _ = ((∑ r, K n r : ℕ) : ℝ) / (N n : ℝ) := by
          rw [Real.rpow_neg_one, div_eq_mul_inv]
  exact eventually_le_optDecoderErrorProb_of_div_tendsto_zero hK hν hδ hKN_zero hK_lim hp hT

/-! ### Non-vacuity benchmark witness -/

/-- Concrete finite-sample non-vacuity witness on `d = 2`, `N = 5`, `K = ![1, 3]`, `T = 2`,
`p = 1 / 4`, `ν = 1`, `δ = 1 / 2`, `c = 1 / 5`: all finite-sample converse conditions hold
simultaneously and the fiber double-counting `1 / 2` bound yields a strictly positive lower bound
`0 < (1 / 2) * P(A) - (1 / 2) * P(H_1 = 0) ≤ optDecoderErrorProb 2 2 hK p < 1`. -/
theorem optimalConverse_benchmark_witness :
    let K : Fin 2 → ℕ := ![1, 3]
    let hK : ∑ r, K r ≤ 5 := by decide
    let p : unitInterval := ⟨1 / 4, by norm_num⟩
    let u₀ : Fin 5 → DefectivityLevel 2 :=
      ![(0 : DefectivityLevel 2), (1 : DefectivityLevel 2), (1 : DefectivityLevel 2),
        (1 : DefectivityLevel 2), ⊤]
    u₀ ∈ defectiveVectors 2 5 K ∧
      (1 + (1 / 5 : ℝ)) * ((∑ r, K r : ℕ) : ℝ) ≤ 5 ∧
      (p : ℝ) = (1 : ℝ) / (∑ r, K r : ℕ) ∧
      (2 : ℝ) ≤ (1 - (1 / 2 : ℝ)) * ddTFin K 1 ∧
      0 < (1 / 2 : ℝ) * (bernoulliDesignMeasure 2 5 p).real
          {x | ∃ i : Fin 5,
            u₀ i = ((1 : Fin 2) : DefectivityLevel 2) ∧ soleDefectiveTestCount x u₀ i = 0} -
        (1 / 2 : ℝ) * (bernoulliDesignMeasure 2 5 p).real
          {x | testedNondefCount x u₀ ((1 : Fin 2) : DefectivityLevel 2) = 0} ∧
      (1 / 2 : ℝ) * (bernoulliDesignMeasure 2 5 p).real
          {x | ∃ i : Fin 5,
            u₀ i = ((1 : Fin 2) : DefectivityLevel 2) ∧ soleDefectiveTestCount x u₀ i = 0} -
        (1 / 2 : ℝ) * (bernoulliDesignMeasure 2 5 p).real
          {x | testedNondefCount x u₀ ((1 : Fin 2) : DefectivityLevel 2) = 0} ≤
        optDecoderErrorProb 2 2 hK p ∧
      optDecoderErrorProb 2 2 hK p < 1 := by
  intro K hK p u₀
  have hKsum : ∑ r, K r = 4 := by decide
  have hu₀_mem : u₀ ∈ defectiveVectors 2 5 K := by
    rw [mem_defectiveVectors]; intro r; fin_cases r <;> decide
  have hmargin : (1 + (1 / 5 : ℝ)) * ((∑ r, K r : ℕ) : ℝ) ≤ 5 := by rw [hKsum]; norm_num
  have hp_eq : (p : ℝ) = (1 : ℝ) / (∑ r, K r : ℕ) := by simp [p, hKsum]
  have hT_cond : (2 : ℝ) ≤ (1 - (1 / 2 : ℝ)) * ddTFin K 1 := by
    have hexp1 : Real.exp 1 < 3 := by
      have h1 := Real.add_one_le_exp (-1 / 6 : ℝ)
      have h2 : (5 / 6 : ℝ) ≤ (Real.exp (1 / 6 : ℝ))⁻¹ := by
        rw [← Real.exp_neg]; convert h1 using 1 <;> norm_num
      have hsix : Real.exp (1 / 6 : ℝ) ≤ 6 / 5 := by
        rw [le_inv_comm₀ (by norm_num) (Real.exp_pos _)] at h2; linarith
      have hpow : Real.exp 1 = (Real.exp (1 / 6 : ℝ)) ^ 6 := by
        rw [← Real.exp_nat_mul]; norm_num
      rw [hpow]
      exact (pow_le_pow_left₀ (Real.exp_pos _).le hsix 6).trans_lt (by norm_num)
    have hlog3 : 1 < Real.log 3 := (lt_log_iff_exp_lt (by norm_num)).mpr hexp1
    have hpsi : ddPsi K 1 1 = 81 / 256 := by
      rw [ddPsi_eq_pow, hKsum, show ∑ t ∈ Finset.Iic (1 : Fin 2), K t = 4 by decide]
      norm_num
    have hlevel : 5 ≤ ddTLevel K 1 1 := by
      rw [ddTLevel_def, hKsum, show K 1 = 3 by decide, hpsi]; nlinarith
    linarith [hlevel.trans (ddTLevel_le_ddTFin K 1 1)]
  have hA_eq1 : (bernoulliDesignMeasure 2 5 p).real
      {x | ∃ i : Fin 5,
        u₀ i = ((1 : Fin 2) : DefectivityLevel 2) ∧ soleDefectiveTestCount x u₀ i = 0} = 1 := by
    have huniv : {x : TestMatrix 2 5 | ∃ i : Fin 5,
        u₀ i = ((1 : Fin 2) : DefectivityLevel 2) ∧ soleDefectiveTestCount x u₀ i = 0} =
        Set.univ := by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      by_contra hnone
      push Not at hnone
      have h1 : 1 ≤ soleDefectiveTestCount x u₀ 1 :=
        Nat.pos_of_ne_zero (hnone 1 (by decide))
      have h2 : 1 ≤ soleDefectiveTestCount x u₀ 2 :=
        Nat.pos_of_ne_zero (hnone 2 (by decide))
      have h3 : 1 ≤ soleDefectiveTestCount x u₀ 3 :=
        Nat.pos_of_ne_zero (hnone 3 (by decide))
      have hsum_le : ∑ i ∈ Finset.univ.filter (fun i : Fin 5 ↦
            u₀ i = ((1 : Fin 2) : DefectivityLevel 2)), soleDefectiveTestCount x u₀ i ≤ 2 := by
        have hpart := levelTestCount_eq_sum_soleDefectiveTestCount_add_multiLevelTestCount x u₀ 1
        have hlt_le : levelTestCount x u₀ 1 ≤ 2 := by
          rw [levelTestCount_def]
          exact (Finset.card_le_univ _).trans_eq (by simp)
        omega
      have hfilt_eq : Finset.univ.filter
          (fun i : Fin 5 ↦ u₀ i = ((1 : Fin 2) : DefectivityLevel 2)) = {1, 2, 3} := by decide
      rw [hfilt_eq] at hsum_le
      simp only [Finset.sum_insert (by decide : (1 : Fin 5) ∉ ({2, 3} : Finset (Fin 5))),
        Finset.sum_insert (by decide : (2 : Fin 5) ∉ ({3} : Finset (Fin 5))),
        Finset.sum_singleton] at hsum_le
      omega
    rw [huniv, probReal_univ]
  have hH_lt1 : (bernoulliDesignMeasure 2 5 p).real
      {x | testedNondefCount x u₀ ((1 : Fin 2) : DefectivityLevel 2) = 0} < 1 := by
    let x₀ : TestMatrix 2 5 :=
      ![![false, true, false, false, true], ![false, true, false, false, true]]
    have hx₀_H : testedNondefCount x₀ u₀ ((1 : Fin 2) : DefectivityLevel 2) = 1 := by decide
    have hx₀_pos : 0 < (bernoulliDesignMeasure 2 5 p).real {x₀} := by
      rw [bernoulliDesignMeasure_real_singleton]
      refine Finset.prod_pos fun _ _ ↦ Finset.prod_pos fun _ _ ↦ ?_
      split_ifs
      · simp [p]
      · simp [p]; norm_num
    have hsub : ({x₀} : Set (TestMatrix 2 5)) ⊆
        {x | testedNondefCount x u₀ ((1 : Fin 2) : DefectivityLevel 2) = 0}ᶜ := by
      intro x hx
      rw [Set.mem_singleton_iff.mp hx]
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, hx₀_H]
      decide
    have hcompl_pos : 0 < (bernoulliDesignMeasure 2 5 p).real
        {x | testedNondefCount x u₀ ((1 : Fin 2) : DefectivityLevel 2) = 0}ᶜ :=
      hx₀_pos.trans_le (measureReal_mono hsub)
    rw [measureReal_compl MeasurableSet.of_discrete, probReal_univ] at hcompl_pos
    linarith
  have hlb_pos : 0 < (1 / 2 : ℝ) * (bernoulliDesignMeasure 2 5 p).real
        {x | ∃ i : Fin 5,
          u₀ i = ((1 : Fin 2) : DefectivityLevel 2) ∧ soleDefectiveTestCount x u₀ i = 0} -
      (1 / 2 : ℝ) * (bernoulliDesignMeasure 2 5 p).real
        {x | testedNondefCount x u₀ ((1 : Fin 2) : DefectivityLevel 2) = 0} := by
    rw [hA_eq1]; linarith
  have hopt_lt1 : optDecoderErrorProb 2 2 hK p < 1 := by
    let alg₀ : Decoder 2 5 (DefectivityLevel 2) := fun _ _ ↦ u₀
    have hsuc_pos : 0 < decoderSuccessProb (T := 2) hK p alg₀ := by
      rw [decoderSuccessProb_def, jointTestMeasure_real_eq_sum_prior]
      simp only [Set.mem_ofPred_eq]
      have hterm_pos : 0 < ∑ u ∈ defectiveVectors 2 5 K,
          (bernoulliDesignMeasure 2 5 p).real {x : TestMatrix 2 5 | u₀ = u} := by
        have hle := Finset.single_le_sum (s := defectiveVectors 2 5 K)
          (f := fun u ↦ (bernoulliDesignMeasure 2 5 p).real {x : TestMatrix 2 5 | u₀ = u})
          (fun _ _ ↦ measureReal_nonneg) hu₀_mem
        have h1 : (bernoulliDesignMeasure 2 5 p).real {x : TestMatrix 2 5 | u₀ = u₀} = 1 := by
          simp [probReal_univ]
        linarith
      exact mul_pos (inv_pos.mpr (Nat.cast_pos.mpr (Nat.deficientMultinomial_pos_of_le hK)))
        hterm_pos
    have hsum := decoderSuccessProb_add_decoderErrorProb_eq_one (T := 2) hK p alg₀
    exact (optDecoderErrorProb_le hK p alg₀).trans_lt (by linarith)
  exact ⟨hu₀_mem, hmargin, hp_eq, hT_cond, hlb_pos,
    le_optDecoderErrorProb_of_soleDefective_zero_and_testedNondef hK hu₀_mem p 1, hopt_lt1⟩

end

end Papers.arxiv_2309_07264
