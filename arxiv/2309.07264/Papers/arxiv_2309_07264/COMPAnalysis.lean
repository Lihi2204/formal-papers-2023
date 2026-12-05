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

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2309_07264.Algorithms

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Analysis of Tropical COMP (`arXiv:2309.07264v2`, Section 5)

Formalization of the finite-sample and asymptotic error-probability analysis of the Tropical COMP
algorithm from Section 5 of *Small Error Algorithms for Tropical Group Testing* by Paligadu,
Johnson, and Aldridge (`arXiv:2309.07264v2`, `revised.tex`,
lines 579–677, plus the Section 2 scaling regime on lines 171–172).

## Main declarations

- **COMP bound terms & properties**:
  `countStrictlyBelow`, `levelCountWithTop`, `compLevelTerm`, `compDefectiveBound`,
  `compNondefectiveTerm`, `compBound`, `compBound_eq_sum_defectivityLevel`,
  `compLevelTerm_mono`, `compLevelTerm_le_exp`, `compBound_le_mul_compLevelTerm`,
  `compBound_le_mul_exp`.
- **Finite-sample Tropical COMP bound**:
  `bernoulliDesignMeasure_real_isIntruding`, `compEstimate_errorProb_item_eq_zero_of_eq_bot`,
  `compEstimate_errorProb_item_eq_of_bot_lt`, `compEstimate_errorProb_item_le`,
  `comp_decoderErrorProb_le_compBound`, `comp_decoderErrorProb_le_mul_pow`,
  `comp_decoderErrorProb_le_mul_exp`.
- **Main achievability theorem & optimal `\nu = 1` remark**:
  `comp_decoderErrorProb_le_of_test_bound`, `exp_mul_one_sub_div_pow_le_one`,
  `neg_sq_div_le_log_exp_mul_one_sub_div_pow`, `one_sub_exp_mul_one_sub_div_pow_le`,
  `comp_decoderErrorProb_eventually_le_rpow_sub`, `tendsto_comp_decoderErrorProb`,
  `comp_decoderErrorProb_eventually_le_one_add_mul_rpow_neg`,
  `limsup_comp_decoderErrorProb_div_rpow_neg_le_one`, `comp_decoderErrorProb_section2_scaling`,
  `exp_one_le_exp_div`, `exp_one_eq_exp_div_iff`, `antitoneOn_exp_div`, `monotoneOn_exp_div`,
  `comp_test_coeff_min_at_one`.
- **Non-defective dominance & uniform case (`\label{eq:doubleexp}`, Section 5.2)**:
  `compNondefectiveTerm_ge_proportion_mul_compBound`,
  `one_sub_div_le_compNondefectiveTerm_div_compBound`, `uniform_compDefectiveBound_eq`,
  `uniform_compLevel_term_le_exp`, `uniform_compLevel_exp_rpow_comparison`,
  `tendsto_uniform_one_sub_pow_div_exp`, `uniform_compLevel_eventually_le_rpow`.
- **Defectivity-sequence partial order (`\label{eq:COMPbd2}`, Section 5.3)**:
  `sortedStrictLowerCounts`, `sum_sortedStrictLowerCounts`,
  `compDefectiveBound_eq_sum_sortedStrictLowerCounts`, `DefectivitySeqLe`,
  `defectivitySeqLe_refl`, `defectivitySeqLe_trans`,
  `sortedStrictLowerCounts_eq_of_defectivitySeqLe`, `defectivitySeqLe_antisymm_of_pos`,
  `defectivitySeqLe_antisymm_same_dim`, `compDefectiveBound_le_of_defectivitySeqLe`,
  `compBound_le_of_defectivitySeqLe`, `singleton_defectivitySeqLe`, `defectivitySeqLe_ones`,
  `compDefectiveBound_singleton_le`, `compDefectiveBound_le_ones`, `example_defectivitySeqLe_eight`.
- **Non-vacuity benchmark witness**: `compAnalysis_benchmark_witness`.

## Source correspondence

- `revised.tex` lines 600–618 (`\label{lem:COMP bound}`, `\eqref{eq:COMPbd}`,
  `\eqref{eq:COMPunion}`, `\eqref{eq:COMPind}`): `compBound`,
  `compEstimate_errorProb_item_eq_zero_of_eq_bot`, `compEstimate_errorProb_item_eq_of_bot_lt`,
  `compEstimate_errorProb_item_le`, `comp_decoderErrorProb_le_compBound`.
- `revised.tex` lines 588–592, 622–636 (`\label{thm:COMPtests}`, `\eqref{eq:sumrep}`):
  `compLevelTerm_mono`, `compBound_le_mul_compLevelTerm`, `compBound_le_mul_exp`,
  `comp_decoderErrorProb_le_of_test_bound`, `comp_decoderErrorProb_eventually_le_rpow_sub`,
  `tendsto_comp_decoderErrorProb`, `comp_decoderErrorProb_eventually_le_one_add_mul_rpow_neg`,
  `limsup_comp_decoderErrorProb_div_rpow_neg_le_one`, `comp_decoderErrorProb_section2_scaling`.
- `revised.tex` lines 594–596 (optimal `\nu = 1` remark): `exp_one_le_exp_div`,
  `exp_one_eq_exp_div_iff`, `antitoneOn_exp_div`, `monotoneOn_exp_div`,
  `comp_test_coeff_min_at_one`.
- `revised.tex` lines 649–657 (Section 5.2, `\eqref{eq:doubleexp}`):
  `compNondefectiveTerm_ge_proportion_mul_compBound`,
  `one_sub_div_le_compNondefectiveTerm_div_compBound`, `uniform_compDefectiveBound_eq`,
  `uniform_compLevel_term_le_exp`, `uniform_compLevel_exp_rpow_comparison`,
  `tendsto_uniform_one_sub_pow_div_exp`, `uniform_compLevel_eventually_le_rpow`.
- `revised.tex` lines 659–677 (Section 5.3, `\eqref{eq:COMPbd2}`): `sortedStrictLowerCounts`,
  `compDefectiveBound_eq_sum_sortedStrictLowerCounts`, `DefectivitySeqLe`,
  `compDefectiveBound_le_of_defectivitySeqLe`, `singleton_defectivitySeqLe`,
  `defectivitySeqLe_ones`, `example_defectivitySeqLe_eight`.

## Formalization Notes

- **`revised.tex` line 613**: As noted in `Model.lean` (`revised.tex` line 215), an untested item
  at the lowest defectivity level `r = ⊥` (`1`) is vacuously intruding yet is never misclassified
  by Tropical COMP (`compEstimate_errorProb_item_eq_zero_of_eq_bot`), because
  `itemMaxOutcome x u i ≤ ⊥` forces `compEstimate x (testOutcome x u) i = ⊥`. Thus
  `\eqref{eq:COMPind}` holds strictly (`0 ≤ (1 - p)^T`) at `r = ⊥` and with exact equality for
  `⊥ < r`, leaving `\eqref{eq:COMPbd}` valid.
- **`revised.tex` lines 588–592 & 631–635**: At finite `K`, `(1 - ν / K) ^ K < exp (-ν)` strictly,
  so the finite-sample test count `T ≥ (1 + δ) (exp ν / ν) K ln N` yields error bound
  `N * exp (-(1 + δ) * exp ν * (1 - ν / K)^K * log N)`. Achieving `N ^ (-δ)` with sub-polynomial
  factor `(1 + o(1))` requires `(log N) / K → 0` (which holds in the Section 2 regime `K ≍ N ^ α`,
  `0 < α < 1`), whereas `K → ∞, N → ∞` alone yields `N ^ (-(δ - ε))` for every `ε > 0`.
- **`revised.tex` lines 663–666**: Two defectivity sequences `K₁, K₂` with zero entries (`K r = 0`)
  can induce identical `L`-sequences; hence `DefectivitySeqLe` is a preorder in general and
  antisymmetric on `L` (and on `K` when all `K r > 0`).
-/

namespace Papers.arxiv_2309_07264

open MeasureTheory ProbabilityTheory Filter PaperLib
open scoped BigOperators Topology

@[expose] public section

/-! ### Definitions for COMP error bounds and defectivity-sequence order -/

/-- Number $\sum_{i < r} K_i$ of defective items strictly below level `r : DefectivityLevel d`,
returning `∑ i, K i` at `r = ⊤`. -/
def countStrictlyBelow {d : ℕ} (K : Fin d → ℕ) : DefectivityLevel d → ℕ :=
  WithTop.recTopCoe (∑ i : Fin d, K i) fun r ↦ ∑ i ∈ Finset.Iio r, K i

/-- Defectivity-level cardinality on `DefectivityLevel d`: `K r` for finite `r` and `N - ∑ s, K s`
for non-defective `⊤`. -/
def levelCountWithTop {d : ℕ} (N : ℕ) (K : Fin d → ℕ) : DefectivityLevel d → ℕ :=
  WithTop.recTopCoe (N - ∑ r : Fin d, K r) K

/-- Single-item COMP misclassification bound factor $f(\ell) = (1 - p (1 - p)^\ell)^T$. -/
def compLevelTerm (T : ℕ) (p : ℝ) (l : ℕ) : ℝ :=
  (1 - p * (1 - p) ^ l) ^ T

/-- Defective-item union-bound contribution $\sum_{r=1}^d K_r f(\sum_{i < r} K_i)$ for Tropical
COMP. -/
def compDefectiveBound (d T : ℕ) (K : Fin d → ℕ) (p : ℝ) : ℝ :=
  ∑ r : Fin d, (K r : ℝ) * compLevelTerm T p (∑ i ∈ Finset.Iio r, K i)

/-- Non-defective (`r = ⊤`) union-bound contribution $(N - K) f(K)$ for Tropical COMP. -/
def compNondefectiveTerm (d T N : ℕ) (K : Fin d → ℕ) (p : ℝ) : ℝ :=
  ((N - ∑ r : Fin d, K r : ℕ) : ℝ) * compLevelTerm T p (∑ r : Fin d, K r)

/-- Total Tropical COMP union bound over all `d` defective levels and `⊤`. -/
def compBound (d T N : ℕ) (K : Fin d → ℕ) (p : ℝ) : ℝ :=
  compDefectiveBound d T K p + compNondefectiveTerm d T N K p

/-- For a defectivity sequence `K : Fin d → ℕ` and sorted defective index `k : Fin (∑ r, K r)`,
the number $L_k$ of defective items with a strictly lower defectivity level. Works for arbitrary
`d` including zero entries `K r = 0`. -/
def sortedStrictLowerCounts {d : ℕ} (K : Fin d → ℕ) (k : Fin (∑ r, K r)) : ℕ :=
  (Finset.univ.filter fun r : Fin d ↦ ∑ s ∈ Finset.Iio r, K s ≤ k.1).sup
    fun r ↦ ∑ s ∈ Finset.Iio r, K s

/-- Partial order $\mathbf{K}^{(1)} \preceq \mathbf{K}^{(2)}$ on defectivity count vectors across
possibly different level counts `d₁, d₂`: equal total defectives and pointwise
`sortedStrictLowerCounts K₁ ≤ sortedStrictLowerCounts K₂`. -/
def DefectivitySeqLe {d₁ d₂ : ℕ} (K₁ : Fin d₁ → ℕ) (K₂ : Fin d₂ → ℕ) : Prop :=
  ∃ hsum : ∑ r, K₁ r = ∑ r, K₂ r, ∀ k : Fin (∑ r, K₁ r),
    sortedStrictLowerCounts K₁ k ≤ sortedStrictLowerCounts K₂ (Fin.cast hsum k)

end

public section

/-! ### API for `countStrictlyBelow`, `levelCountWithTop`, `compLevelTerm`, and `compBound` -/

private lemma finset_Iio_zero_nat {d : ℕ} (hd : 0 < d) : Finset.Iio (⟨0, hd⟩ : Fin d) = ∅ :=
  Finset.eq_empty_of_forall_notMem fun _ hs ↦
    Nat.not_lt_zero _ (Fin.lt_def.mp (Finset.mem_Iio.mp hs))

/-- Definitional unfolding of `countStrictlyBelow`. -/
theorem countStrictlyBelow_def {d : ℕ} (K : Fin d → ℕ) (r : DefectivityLevel d) :
    countStrictlyBelow K r =
      WithTop.recTopCoe (∑ i : Fin d, K i) (fun s ↦ ∑ i ∈ Finset.Iio s, K i) r := rfl

@[simp, grind =] theorem countStrictlyBelow_top {d : ℕ} (K : Fin d → ℕ) :
    countStrictlyBelow K ⊤ = ∑ i : Fin d, K i := rfl

@[simp, grind =] theorem countStrictlyBelow_coe {d : ℕ} (K : Fin d → ℕ) (r : Fin d) :
    countStrictlyBelow K (r : DefectivityLevel d) = ∑ i ∈ Finset.Iio r, K i := rfl

/-- At `⊥`, `countStrictlyBelow K ⊥ = 0`. -/
theorem countStrictlyBelow_bot {d : ℕ} [NeZero d] (K : Fin d → ℕ) :
    countStrictlyBelow K ⊥ = 0 := by
  rw [defectivityLevel_bot_eq_coe_zero, countStrictlyBelow_coe]
  change ∑ i ∈ Finset.Iio (⟨0, NeZero.pos d⟩ : Fin d), K i = 0
  rw [finset_Iio_zero_nat, Finset.sum_empty]

/-- Every `countStrictlyBelow K r` is at most the total defective count `∑ i, K i`. -/
theorem countStrictlyBelow_le_sum {d : ℕ} (K : Fin d → ℕ) (r : DefectivityLevel d) :
    countStrictlyBelow K r ≤ ∑ i : Fin d, K i := by
  induction r using WithTop.recTopCoe with
  | top => exact le_rfl
  | coe r => exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _

/-- `countStrictlyBelow K` is monotone in the defectivity level. -/
theorem countStrictlyBelow_mono {d : ℕ} (K : Fin d → ℕ) : Monotone (countStrictlyBelow K) := by
  intro a b hab
  induction a using WithTop.recTopCoe with
  | top => rw [top_le_iff.mp hab]
  | coe a =>
    induction b using WithTop.recTopCoe with
    | top => exact countStrictlyBelow_le_sum K a
    | coe b =>
      exact Finset.sum_le_sum_of_subset fun x hx ↦
        Finset.mem_Iio.mpr ((Finset.mem_Iio.mp hx).trans_le (WithTop.coe_le_coe.mp hab))

/-- In any vector `u ∈ defectiveVectors d N K`, the number of items strictly below `u i` equals
`countStrictlyBelow K (u i)`. -/
theorem card_filter_lt_eq_countStrictlyBelow {d N : ℕ} {K : Fin d → ℕ}
    {u : Fin N → DefectivityLevel d} (hu : u ∈ defectiveVectors d N K) (i : Fin N) :
    (Finset.univ.filter fun j : Fin N ↦ u j < u i).card = countStrictlyBelow K (u i) := by
  cases h : u i using WithTop.recTopCoe with
  | top =>
    simp only [countStrictlyBelow_top]
    rw [Finset.filter_congr (fun _ _ ↦ lt_top_iff_ne_top),
      card_defectiveSet_of_mem_defectiveVectors hu]
  | coe r =>
    simp only [countStrictlyBelow_coe]
    have hpart : (Finset.univ.filter fun j : Fin N ↦ u j < (r : DefectivityLevel d)) =
        (Finset.Iio r).biUnion fun s : Fin d ↦
          Finset.univ.filter fun j : Fin N ↦ u j = (s : DefectivityLevel d) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_Iio]
      constructor
      · intro hlt
        obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.mp (lt_of_lt_of_le hlt le_top).ne
        exact ⟨s, WithTop.coe_lt_coe.mp (hs ▸ hlt), hs.symm⟩
      · rintro ⟨s, hsr, hs⟩; exact hs ▸ WithTop.coe_lt_coe.mpr hsr
    rw [hpart, Finset.card_biUnion fun _ _ _ _ hne ↦ Finset.disjoint_left.mpr fun _ h1 h2 ↦
      hne <| WithTop.coe_injective <|
        (Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2]
    exact Finset.sum_congr rfl fun s _ ↦ by
      simpa [levelCount_def] using mem_defectiveVectors.mp hu s

/-- Definitional unfolding of `levelCountWithTop`. -/
theorem levelCountWithTop_def {d : ℕ} (N : ℕ) (K : Fin d → ℕ) (r : DefectivityLevel d) :
    levelCountWithTop N K r = WithTop.recTopCoe (N - ∑ s : Fin d, K s) K r := rfl

@[simp, grind =] theorem levelCountWithTop_top {d : ℕ} (N : ℕ) (K : Fin d → ℕ) :
    levelCountWithTop N K ⊤ = N - ∑ r : Fin d, K r := rfl

@[simp, grind =] theorem levelCountWithTop_coe {d : ℕ} (N : ℕ) (K : Fin d → ℕ) (r : Fin d) :
    levelCountWithTop N K (r : DefectivityLevel d) = K r := rfl

/-- Definitional unfolding of `compLevelTerm`. -/
theorem compLevelTerm_def (T : ℕ) (p : ℝ) (l : ℕ) :
    compLevelTerm T p l = (1 - p * (1 - p) ^ l) ^ T := rfl

@[simp, grind =] theorem compLevelTerm_zero_left (p : ℝ) (l : ℕ) :
    compLevelTerm 0 p l = 1 := by simp [compLevelTerm_def]

@[simp, grind =] theorem compLevelTerm_zero_right (T : ℕ) (p : ℝ) :
    compLevelTerm T p 0 = (1 - p) ^ T := by simp [compLevelTerm_def]

@[simp] theorem compLevelTerm_zero_p (T l : ℕ) : compLevelTerm T 0 l = 1 := by
  simp [compLevelTerm_def]

private lemma one_sub_mul_pow_bounds {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (l : ℕ) :
    0 ≤ p * (1 - p) ^ l ∧ p * (1 - p) ^ l ≤ 1 ∧ 0 ≤ 1 - p * (1 - p) ^ l := by
  have h1p0 : 0 ≤ 1 - p := sub_nonneg.mpr hp1
  have hpow : (1 - p) ^ l ≤ 1 := pow_le_one₀ h1p0 (sub_le_self 1 hp0)
  have hmul0 : 0 ≤ p * (1 - p) ^ l := mul_nonneg hp0 (pow_nonneg h1p0 l)
  have hmul1 : p * (1 - p) ^ l ≤ 1 := (mul_le_of_le_one_right hp0 hpow).trans hp1
  exact ⟨hmul0, hmul1, sub_nonneg.mpr hmul1⟩

/-- Nonnegativity of `compLevelTerm T p l` for `0 ≤ p ≤ 1`. -/
theorem compLevelTerm_nonneg (T : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (l : ℕ) :
    0 ≤ compLevelTerm T p l :=
  pow_nonneg (one_sub_mul_pow_bounds hp0 hp1 l).2.2 T

/-- Upper bound `compLevelTerm T p l ≤ 1` for `0 ≤ p ≤ 1`. -/
theorem compLevelTerm_le_one (T : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (l : ℕ) :
    compLevelTerm T p l ≤ 1 := by
  have hb := one_sub_mul_pow_bounds hp0 hp1 l
  exact pow_le_one₀ hb.2.2 (sub_le_self 1 hb.1)

/-- Monotonicity of `compLevelTerm T p` in `l` for `0 ≤ p ≤ 1`. -/
theorem compLevelTerm_mono (T : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    Monotone (compLevelTerm T p) := fun l₁ l₂ hl ↦ by
  have hpow : (1 - p) ^ l₂ ≤ (1 - p) ^ l₁ :=
    pow_le_pow_of_le_one (sub_nonneg.mpr hp1) (sub_le_self 1 hp0) hl
  exact pow_le_pow_left₀ (one_sub_mul_pow_bounds hp0 hp1 l₁).2.2
    (by linarith [mul_le_mul_of_nonneg_left hpow hp0]) T

/-- Exponential upper bound `compLevelTerm T p l ≤ exp (-T * p * (1 - p)^l)` for `0 ≤ p ≤ 1`. -/
theorem compLevelTerm_le_exp (T : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (l : ℕ) :
    compLevelTerm T p l ≤ Real.exp (-(T : ℝ) * p * (1 - p) ^ l) := by
  have hexp : 1 - p * (1 - p) ^ l ≤ Real.exp (-(p * (1 - p) ^ l)) := by
    simpa [sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-(p * (1 - p) ^ l))
  calc (1 - p * (1 - p) ^ l) ^ T
      ≤ (Real.exp (-(p * (1 - p) ^ l))) ^ T :=
        pow_le_pow_left₀ (one_sub_mul_pow_bounds hp0 hp1 l).2.2 hexp T
    _ = Real.exp (-(T : ℝ) * p * (1 - p) ^ l) := by
        rw [← Real.exp_nat_mul]; congr 1; ring

/-- Definitional unfolding of `compDefectiveBound`. -/
theorem compDefectiveBound_def (d T : ℕ) (K : Fin d → ℕ) (p : ℝ) :
    compDefectiveBound d T K p =
      ∑ r : Fin d, (K r : ℝ) * compLevelTerm T p (∑ i ∈ Finset.Iio r, K i) := rfl

@[simp] theorem compDefectiveBound_zero_dim (T : ℕ) (K : Fin 0 → ℕ) (p : ℝ) :
    compDefectiveBound 0 T K p = 0 := by simp [compDefectiveBound_def]

/-- Nonnegativity of `compDefectiveBound` for `0 ≤ p ≤ 1`. -/
theorem compDefectiveBound_nonneg (d T : ℕ) (K : Fin d → ℕ) {p : ℝ} (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) : 0 ≤ compDefectiveBound d T K p :=
  Finset.sum_nonneg fun _ _ ↦ mul_nonneg (Nat.cast_nonneg _) (compLevelTerm_nonneg T hp0 hp1 _)

/-- Definitional unfolding of `compNondefectiveTerm`. -/
theorem compNondefectiveTerm_def (d T N : ℕ) (K : Fin d → ℕ) (p : ℝ) :
    compNondefectiveTerm d T N K p =
      ((N - ∑ r : Fin d, K r : ℕ) : ℝ) * compLevelTerm T p (∑ r : Fin d, K r) := rfl

/-- Nonnegativity of `compNondefectiveTerm` for `0 ≤ p ≤ 1`. -/
theorem compNondefectiveTerm_nonneg (d T N : ℕ) (K : Fin d → ℕ) {p : ℝ} (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) : 0 ≤ compNondefectiveTerm d T N K p :=
  mul_nonneg (Nat.cast_nonneg _) (compLevelTerm_nonneg T hp0 hp1 _)

/-- Definitional unfolding of `compBound`. -/
theorem compBound_def (d T N : ℕ) (K : Fin d → ℕ) (p : ℝ) :
    compBound d T N K p =
      ∑ r : Fin d, (K r : ℝ) * (1 - p * (1 - p) ^ (∑ i ∈ Finset.Iio r, K i)) ^ T +
        ((N - ∑ r : Fin d, K r : ℕ) : ℝ) * (1 - p * (1 - p) ^ (∑ r : Fin d, K r)) ^ T := rfl

/-- Splitting `compBound` into its defective and non-defective parts. -/
theorem compBound_eq_add (d T N : ℕ) (K : Fin d → ℕ) (p : ℝ) :
    compBound d T N K p = compDefectiveBound d T K p + compNondefectiveTerm d T N K p := rfl

/-- Equivalence between `compBound` and the sum over all `r : DefectivityLevel d`. -/
theorem compBound_eq_sum_defectivityLevel (d T N : ℕ) (K : Fin d → ℕ) (p : ℝ) :
    compBound d T N K p = ∑ r : DefectivityLevel d,
      (levelCountWithTop N K r : ℝ) * compLevelTerm T p (countStrictlyBelow K r) := by
  change compBound d T N K p = ∑ r : Option (Fin d),
    (levelCountWithTop N K r : ℝ) * compLevelTerm T p (countStrictlyBelow K r)
  rw [Fintype.sum_option]
  change compBound d T N K p =
    (levelCountWithTop N K ⊤ : ℝ) * compLevelTerm T p (countStrictlyBelow K ⊤) +
      ∑ r : Fin d, (levelCountWithTop N K (r : DefectivityLevel d) : ℝ) *
        compLevelTerm T p (countStrictlyBelow K (r : DefectivityLevel d))
  simp [compBound_eq_add, compDefectiveBound_def, compNondefectiveTerm_def, add_comm]

/-- Nonnegativity of `compBound` for `0 ≤ p ≤ 1`. -/
theorem compBound_nonneg (d T N : ℕ) (K : Fin d → ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    0 ≤ compBound d T N K p :=
  add_nonneg (compDefectiveBound_nonneg d T K hp0 hp1)
    (compNondefectiveTerm_nonneg d T N K hp0 hp1)

/-- Upper bound `compBound d T N K p ≤ N * compLevelTerm T p (∑ r, K r)` for `∑ r, K r ≤ N`
and `0 ≤ p ≤ 1`. -/
theorem compBound_le_mul_compLevelTerm {d T N : ℕ} {K : Fin d → ℕ} (hK : ∑ r, K r ≤ N)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    compBound d T N K p ≤ (N : ℝ) * compLevelTerm T p (∑ r, K r) := by
  have hdef : compDefectiveBound d T K p ≤
      ((∑ r : Fin d, K r : ℕ) : ℝ) * compLevelTerm T p (∑ r, K r) := by
    rw [compDefectiveBound_def, Nat.cast_sum, Finset.sum_mul]
    exact Finset.sum_le_sum fun r _ ↦ mul_le_mul_of_nonneg_left
      (compLevelTerm_mono T hp0 hp1 (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _))
      (Nat.cast_nonneg _)
  have hcast : ((∑ r : Fin d, K r : ℕ) : ℝ) + ((N - ∑ r : Fin d, K r : ℕ) : ℝ) = (N : ℝ) := by
    exact_mod_cast Nat.add_sub_cancel' hK
  rw [compBound_eq_add, compNondefectiveTerm_def]
  linarith [show ((∑ r : Fin d, K r : ℕ) : ℝ) * compLevelTerm T p (∑ r, K r) +
      ((N - ∑ r : Fin d, K r : ℕ) : ℝ) * compLevelTerm T p (∑ r, K r) =
      (N : ℝ) * compLevelTerm T p (∑ r, K r) by rw [← add_mul, hcast]]

/-- Exponential upper bound on `compBound`: for `∑ r, K r ≤ N` and `0 ≤ p ≤ 1`,
`compBound d T N K p ≤ N * exp (-T * p * (1 - p)^(∑ r, K r))`. -/
theorem compBound_le_mul_exp {d T N : ℕ} {K : Fin d → ℕ} (hK : ∑ r, K r ≤ N)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    compBound d T N K p ≤ (N : ℝ) * Real.exp (-(T : ℝ) * p * (1 - p) ^ (∑ r, K r)) :=
  (compBound_le_mul_compLevelTerm (T := T) hK hp0 hp1).trans
    (mul_le_mul_of_nonneg_left (compLevelTerm_le_exp T hp0 hp1 _) (Nat.cast_nonneg N))

/-! ### Finite-sample Tropical COMP bound -/

private lemma isIntruding_iff_forall_not_cylinder {T N d : ℕ} [NeZero d] (x : TestMatrix T N)
    (u₀ : Fin N → DefectivityLevel d) (i : Fin N) :
    IsIntruding x u₀ i ↔
      ∀ t : Fin T, ¬ (x t i = true ∧ ∀ j ∈ Finset.univ.filter (fun j ↦ u₀ j < u₀ i),
        x t j = false) := by
  rw [isIntruding_iff]
  refine forall_congr' fun t ↦
    ⟨fun ht ⟨hti, hfalse⟩ ↦ ht hti ?_, fun hnot hti hteq ↦ hnot ⟨hti, ?_⟩⟩
  · refine le_antisymm (testOutcome_le hti) (le_testOutcome_iff.mpr fun j htj ↦ ?_)
    by_contra hnot
    rw [not_le] at hnot
    have htf := htj.symm.trans (hfalse j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hnot⟩))
    cases htf
  · intro j hj
    by_contra htrue
    exact absurd (hteq ▸ testOutcome_le (Bool.eq_true_of_not_eq_false htrue))
      (not_le_of_gt (Finset.mem_filter.mp hj).2)

/-- Exact probability under `bernoulliDesignMeasure T N p` that item `i` is intruding for `u₀`. -/
theorem bernoulliDesignMeasure_real_isIntruding {T N d : ℕ} [NeZero d] (p : unitInterval)
    (u₀ : Fin N → DefectivityLevel d) (i : Fin N) :
    (bernoulliDesignMeasure T N p).real {x : TestMatrix T N | IsIntruding x u₀ i} =
      compLevelTerm T (p : ℝ) (Finset.univ.filter fun j : Fin N ↦ u₀ j < u₀ i).card := by
  let S : Finset (Fin N) := Finset.univ.filter fun j ↦ u₀ j < u₀ i
  let E : Set (Fin N → Bool) := {r : Fin N → Bool | ¬ (r i = true ∧ ∀ j ∈ S, r j = false)}
  have hset : {x : TestMatrix T N | IsIntruding x u₀ i} = {x | ∀ t ∈ Finset.univ, x t ∈ E} := by
    ext x; simpa [E, S] using isIntruding_iff_forall_not_cylinder x u₀ i
  have hdisj : Disjoint ({i} : Finset (Fin N)) S :=
    Finset.disjoint_singleton_left.mpr (by simp [S])
  have hEcyl : (bernoulliRowMeasure N p).real Eᶜ = (p : ℝ) * (1 - (p : ℝ)) ^ S.card := by
    have hEq : Eᶜ = {r : Fin N → Bool | (∀ j ∈ ({i} : Finset (Fin N)), r j = true) ∧
        (∀ j ∈ S, r j = false)} := by ext r; simp [E]
    rw [hEq, bernoulliRowMeasure_real_cylinder hdisj p, Finset.card_singleton, pow_one]
  have hE : (bernoulliRowMeasure N p).real E = 1 - (p : ℝ) * (1 - (p : ℝ)) ^ S.card := by
    have hcompl : (bernoulliRowMeasure N p).real Eᶜ = 1 - (bernoulliRowMeasure N p).real E := by
      rw [measureReal_compl MeasurableSet.of_discrete, probReal_univ]
    linarith
  rw [hset, bernoulliDesignMeasure_real_forall_rows Finset.univ E p, Finset.card_univ,
    Fintype.card_fin, hE, compLevelTerm_def]

/-- At the lowest defectivity level `u₀ i = ⊥`, Tropical COMP never misclassifies item `i`. -/
theorem compEstimate_errorProb_item_eq_zero_of_eq_bot {T N d : ℕ} [NeZero d] (p : unitInterval)
    {u₀ : Fin N → DefectivityLevel d} {i : Fin N} (hi : u₀ i = ⊥) :
    (bernoulliDesignMeasure T N p).real
      {x : TestMatrix T N | compEstimate x (testOutcome x u₀) i ≠ u₀ i} = 0 := by
  have hemp : {x : TestMatrix T N | compEstimate x (testOutcome x u₀) i ≠ u₀ i} = ∅ := by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_not]
    exact le_antisymm (compEstimate_le x u₀ i) (hi ▸ bot_le)
  rw [hemp, measureReal_empty]

/-- For `⊥ < u₀ i`, the per-item misclassification probability of Tropical COMP under
`bernoulliDesignMeasure T N p` equals `(1 - p * (1 - p) ^ |{j | u₀ j < u₀ i}|) ^ T`. -/
theorem compEstimate_errorProb_item_eq_of_bot_lt {T N d : ℕ} [NeZero d] (p : unitInterval)
    {u₀ : Fin N → DefectivityLevel d} {i : Fin N} (hi : ⊥ < u₀ i) :
    (bernoulliDesignMeasure T N p).real
      {x : TestMatrix T N | compEstimate x (testOutcome x u₀) i ≠ u₀ i} =
      compLevelTerm T (p : ℝ) (Finset.univ.filter fun j : Fin N ↦ u₀ j < u₀ i).card := by
  have hset : {x : TestMatrix T N | compEstimate x (testOutcome x u₀) i ≠ u₀ i} =
      {x : TestMatrix T N | IsIntruding x u₀ i} := by
    ext x
    simp only [Set.mem_ofPred_eq, compEstimate_eq_itemMaxOutcome]
    rw [(itemMaxOutcome_le x u₀ i).lt_iff_ne.symm,
      isIntruding_iff_itemMaxOutcome_lt_of_ne_bot hi.ne']
  rw [hset, bernoulliDesignMeasure_real_isIntruding]

/-- Finite-sample per-item bound on `bernoulliDesignMeasure T N p` for
`u₀ ∈ defectiveVectors d N K`. -/
theorem compEstimate_errorProb_item_le {T N d : ℕ} [NeZero d] {K : Fin d → ℕ} (p : unitInterval)
    {u₀ : Fin N → DefectivityLevel d} (hu₀ : u₀ ∈ defectiveVectors d N K) (i : Fin N) :
    (bernoulliDesignMeasure T N p).real
      {x : TestMatrix T N | compEstimate x (testOutcome x u₀) i ≠ u₀ i} ≤
      compLevelTerm T (p : ℝ) (countStrictlyBelow K (u₀ i)) := by
  rcases eq_or_lt_of_le (bot_le : ⊥ ≤ u₀ i) with hbot | hlt
  · rw [compEstimate_errorProb_item_eq_zero_of_eq_bot p hbot.symm]
    exact compLevelTerm_nonneg T p.2.1 p.2.2 _
  · rw [compEstimate_errorProb_item_eq_of_bot_lt p hlt,
      card_filter_lt_eq_countStrictlyBelow hu₀ i]

/-- **Tropical COMP finite-sample error bound**: for `[NeZero d]` and `∑ r, K r ≤ N`,
`decoderErrorProb (T := T) hK p compEstimate ≤ compBound d T N K p`. -/
theorem comp_decoderErrorProb_le_compBound {d T N : ℕ} [NeZero d] {K : Fin d → ℕ}
    (hK : ∑ r, K r ≤ N) (p : unitInterval) :
    decoderErrorProb (T := T) hK p compEstimate ≤ compBound d T N K (p : ℝ) := by
  obtain ⟨u₀, hu₀⟩ := defectiveVectors_nonempty_iff.mpr hK
  rw [decoderErrorProb_eq_bernoulliDesignMeasure_of_perm hK p compEstimate
    (fun σ x y ↦ funext fun i ↦ compEstimate_permCols σ x y i) hu₀]
  have hunion : {x : TestMatrix T N | compEstimate x (testOutcome x u₀) ≠ u₀} =
      ⋃ i : Fin N, {x : TestMatrix T N | compEstimate x (testOutcome x u₀) i ≠ u₀ i} := by
    ext x; simp [funext_iff]
  have hle_sum : (bernoulliDesignMeasure T N p).real
      {x : TestMatrix T N | compEstimate x (testOutcome x u₀) ≠ u₀} ≤
      ∑ i : Fin N, compLevelTerm T (p : ℝ) (countStrictlyBelow K (u₀ i)) := by
    rw [hunion]
    exact (measureReal_iUnion_fintype_le _).trans
      (Finset.sum_le_sum fun i _ ↦ compEstimate_errorProb_item_le p hu₀ i)
  refine hle_sum.trans_eq ?_
  rw [compBound_eq_sum_defectivityLevel, ← Finset.sum_fiberwise_of_maps_to
    (s := (Finset.univ : Finset (Fin N))) (t := (Finset.univ : Finset (DefectivityLevel d)))
    (g := u₀) (fun _ _ ↦ Finset.mem_univ _)
    (fun i ↦ compLevelTerm T (p : ℝ) (countStrictlyBelow K (u₀ i)))]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hconst : ∑ i ∈ Finset.univ.filter (fun i ↦ u₀ i = r),
      compLevelTerm T (p : ℝ) (countStrictlyBelow K (u₀ i)) =
      ∑ _i ∈ Finset.univ.filter (fun i ↦ u₀ i = r),
        compLevelTerm T (p : ℝ) (countStrictlyBelow K r) :=
    Finset.sum_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2]
  rw [hconst, Finset.sum_const, nsmul_eq_mul]
  congr 2
  induction r using WithTop.recTopCoe with
  | top => rw [levelCountWithTop_top, card_nondefectiveSet_of_mem_defectiveVectors hu₀]
  | coe r =>
    rw [levelCountWithTop_coe]
    simpa [levelCount_def] using mem_defectiveVectors.mp hu₀ r

/-- Uniform-factor upper bound on Tropical COMP error probability:
`decoderErrorProb (T := T) hK p compEstimate ≤ N * (1 - p * (1 - p) ^ Ksum) ^ T`. -/
theorem comp_decoderErrorProb_le_mul_pow {d T N : ℕ} [NeZero d] {K : Fin d → ℕ}
    (hK : ∑ r, K r ≤ N) (p : unitInterval) :
    decoderErrorProb (T := T) hK p compEstimate ≤
      (N : ℝ) * (1 - (p : ℝ) * (1 - (p : ℝ)) ^ (∑ r, K r)) ^ T :=
  (comp_decoderErrorProb_le_compBound hK p).trans
    (compBound_le_mul_compLevelTerm (T := T) hK p.2.1 p.2.2)

/-- Exponential corollary of `comp_decoderErrorProb_le_compBound`:
`decoderErrorProb (T := T) hK p compEstimate ≤ N * exp (-T * p * (1 - p) ^ Ksum)`. -/
theorem comp_decoderErrorProb_le_mul_exp {d T N : ℕ} [NeZero d] {K : Fin d → ℕ}
    (hK : ∑ r, K r ≤ N) (p : unitInterval) :
    decoderErrorProb (T := T) hK p compEstimate ≤
      (N : ℝ) * Real.exp (-(T : ℝ) * (p : ℝ) * (1 - (p : ℝ)) ^ (∑ r, K r)) :=
  (comp_decoderErrorProb_le_compBound hK p).trans
    (compBound_le_mul_exp (T := T) hK p.2.1 p.2.2)

/-! ### Achievability theorem and optimal `\nu = 1` remark -/

/-- Non-asymptotic finite-sample Tropical COMP bound: when `0 < ν < Ksum`, `(p : ℝ) = ν / Ksum`,
and `T ≥ (1 + δ) * (exp ν / ν) * Ksum * log N`, the COMP error probability is at most
`N * exp (-(1 + δ) * (exp ν * (1 - ν / Ksum)^Ksum) * log N)`. -/
theorem comp_decoderErrorProb_le_of_test_bound {d T N : ℕ} [NeZero d] {K : Fin d → ℕ}
    (hK : ∑ r, K r ≤ N) {ν : ℝ} (δ : ℝ) (hν : 0 < ν) (hνK : ν < (∑ r, K r : ℕ))
    {p : unitInterval} (hp : (p : ℝ) = ν / (∑ r, K r : ℕ))
    (hT : (1 + δ) * (Real.exp ν / ν) * (∑ r, K r : ℕ) * Real.log N ≤ T) :
    decoderErrorProb (T := T) hK p compEstimate ≤
      (N : ℝ) * Real.exp (-(1 + δ) * (Real.exp ν *
        (1 - ν / (∑ r, K r : ℕ)) ^ (∑ r, K r)) * Real.log N) := by
  set Ksum : ℕ := ∑ r, K r
  have hKpos : (0 : ℝ) < Ksum := hν.trans hνK
  have h1sub : 0 ≤ 1 - ν / Ksum := sub_nonneg.mpr ((div_le_one hKpos).mpr hνK.le)
  have hfac_nonneg : 0 ≤ (ν / Ksum) * (1 - ν / Ksum) ^ Ksum :=
    mul_nonneg (div_nonneg hν.le hKpos.le) (pow_nonneg h1sub Ksum)
  have hmul := mul_le_mul_of_nonneg_right hT hfac_nonneg
  have heq : (1 + δ) * (Real.exp ν / ν) * (Ksum : ℝ) * Real.log N *
      ((ν / Ksum) * (1 - ν / Ksum) ^ Ksum) =
      (1 + δ) * (Real.exp ν * (1 - ν / Ksum) ^ Ksum) * Real.log N := by
    field_simp [hν.ne', hKpos.ne']
  rw [heq] at hmul
  refine (comp_decoderErrorProb_le_mul_exp (T := T) hK p).trans ?_
  rw [hp]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (Nat.cast_nonneg N)

/-- Elementary bound `exp ν * (1 - ν / K) ^ K ≤ 1` for `ν ≤ K`. -/
theorem exp_mul_one_sub_div_pow_le_one {ν : ℝ} {K : ℕ} (hνK : ν ≤ K) :
    Real.exp ν * (1 - ν / K) ^ K ≤ 1 := by
  rcases Nat.eq_zero_or_pos K with rfl | hKpos
  · simp only [CharP.cast_eq_zero, div_zero, sub_zero, pow_zero, mul_one, Real.exp_le_one_iff]
    simpa using hνK
  · have h1sub : 0 ≤ 1 - ν / K := sub_nonneg.mpr ((div_le_one (Nat.cast_pos.mpr hKpos)).mpr hνK)
    have hexp : 1 - ν / K ≤ Real.exp (-ν / K) := by
      linarith [Real.add_one_le_exp (-ν / K), show -ν / K = -(ν / K) by ring]
    have hpow : (1 - ν / K) ^ K ≤ Real.exp (-ν) := by
      calc (1 - ν / K) ^ K ≤ (Real.exp (-ν / K)) ^ K := pow_le_pow_left₀ h1sub hexp K
        _ = Real.exp ((K : ℝ) * (-ν / K)) := (Real.exp_nat_mul _ K).symm
        _ = Real.exp (-ν) := by congr 1; field_simp [(Nat.cast_pos.mpr hKpos).ne']
    calc Real.exp ν * (1 - ν / K) ^ K ≤ Real.exp ν * Real.exp (-ν) :=
          mul_le_mul_of_nonneg_left hpow (Real.exp_pos ν).le
      _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]

/-- Elementary logarithmic lower bound `log (exp ν * (1 - ν / K) ^ K) ≥ -ν ^ 2 / (K - ν)` for
`0 < K` and `ν < K`, derived from `Real.log_le_sub_one_of_pos` at `(1 - ν / K)⁻¹`. -/
theorem neg_sq_div_le_log_exp_mul_one_sub_div_pow {ν : ℝ} {K : ℕ} (hK : 0 < K)
    (hνK : ν < K) :
    -ν ^ 2 / ((K : ℝ) - ν) ≤ Real.log (Real.exp ν * (1 - ν / K) ^ K) := by
  have hKr : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hKν : 0 < (K : ℝ) - ν := sub_pos.mpr hνK
  have h1sub : 0 < 1 - ν / K := sub_pos.mpr ((div_lt_one hKr).mpr hνK)
  have hlog_inv : Real.log ((1 - ν / K)⁻¹) ≤ ν / ((K : ℝ) - ν) := by
    refine (Real.log_le_sub_one_of_pos (inv_pos.mpr h1sub)).trans_eq ?_
    field_simp [hKr.ne', hKν.ne']; ring
  have hlog_eq : Real.log (Real.exp ν * (1 - ν / K) ^ K) =
      ν - (K : ℝ) * Real.log ((1 - ν / K)⁻¹) := by
    rw [Real.log_mul (Real.exp_pos ν).ne' (pow_pos h1sub K).ne', Real.log_exp, Real.log_pow,
      Real.log_inv]
    ring
  rw [hlog_eq]
  have hmul := mul_le_mul_of_nonneg_left hlog_inv hKr.le
  calc -ν ^ 2 / ((K : ℝ) - ν) = ν - (K : ℝ) * (ν / ((K : ℝ) - ν)) := by
        field_simp [hKν.ne']; ring
    _ ≤ ν - (K : ℝ) * Real.log ((1 - ν / K)⁻¹) := by linarith

/-- Elementary remainder bound `0 ≤ 1 - exp ν * (1 - ν / K) ^ K ≤ ν ^ 2 / (K - ν)` for
`0 < K` and `ν < K`. -/
theorem one_sub_exp_mul_one_sub_div_pow_le {ν : ℝ} {K : ℕ} (hK : 0 < K) (hνK : ν < K) :
    0 ≤ 1 - Real.exp ν * (1 - ν / K) ^ K ∧
      1 - Real.exp ν * (1 - ν / K) ^ K ≤ ν ^ 2 / ((K : ℝ) - ν) := by
  have h1sub : 0 < 1 - ν / K := sub_pos.mpr ((div_lt_one (Nat.cast_pos.mpr hK)).mpr hνK)
  have hpos : 0 < Real.exp ν * (1 - ν / K) ^ K := mul_pos (Real.exp_pos ν) (pow_pos h1sub K)
  refine ⟨sub_nonneg.mpr (exp_mul_one_sub_div_pow_le_one hνK.le), ?_⟩
  have h1 := Real.add_one_le_exp (Real.log (Real.exp ν * (1 - ν / K) ^ K))
  rw [Real.exp_log hpos] at h1
  have h2 := neg_sq_div_le_log_exp_mul_one_sub_div_pow hK hνK
  linarith [show -ν ^ 2 / ((K : ℝ) - ν) = -(ν ^ 2 / ((K : ℝ) - ν)) by ring]

private lemma comp_prod_exp_neg_eq_rpow {N : ℕ} (hN : 0 < N) (c : ℝ) :
    (N : ℝ) * Real.exp (-c * Real.log N) = (N : ℝ) ^ (1 - c) := by
  have hNr : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [Real.rpow_def_of_pos hNr]
  conv_lhs => lhs; rw [← Real.exp_log hNr]
  rw [← Real.exp_add]
  congr 1; ring

private lemma tendsto_exp_mul_one_sub_div_pow_one {Ksum : ℕ → ℕ}
    (hK : Tendsto Ksum atTop atTop) (ν : ℝ) :
    Tendsto (fun n ↦ Real.exp ν * (1 - ν / (Ksum n : ℝ)) ^ (Ksum n)) atTop (𝓝 1) := by
  have hmul : Tendsto (fun n ↦ Real.exp ν * (1 + -ν / (Ksum n : ℝ)) ^ (Ksum n))
      atTop (𝓝 (Real.exp ν * Real.exp (-ν))) :=
    tendsto_const_nhds.mul ((Real.tendsto_one_add_div_pow_exp (-ν)).comp hK)
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hmul
  exact hmul.congr fun n ↦ by simp [sub_eq_add_neg, neg_div]

/-- Asymptotic `K → ∞, N → ∞` Tropical COMP bound: for every `ε > 0`, eventually
`decoderErrorProb (T := T n) (hK n) (p n) compEstimate ≤ (N n : ℝ) ^ (-(δ - ε))`. -/
theorem comp_decoderErrorProb_eventually_le_rpow_sub {d : ℕ} [NeZero d] {N T : ℕ → ℕ}
    {K : ℕ → Fin d → ℕ} (hK : ∀ n, ∑ r, K n r ≤ N n) {ν δ : ℝ} (hν : 0 < ν)
    {p : ℕ → unitInterval} (hp : ∀ᶠ n in atTop, (p n : ℝ) = ν / (∑ r, K n r : ℕ))
    (hN : Tendsto N atTop atTop) (hK_lim : Tendsto (fun n ↦ ∑ r, K n r) atTop atTop)
    (hT : ∀ᶠ n in atTop,
      (1 + δ) * (Real.exp ν / ν) * (∑ r, K n r : ℕ) * Real.log (N n) ≤ T n) :
    ∀ ε > 0, ∀ᶠ n in atTop,
      decoderErrorProb (T := T n) (hK n) (p n) compEstimate ≤ (N n : ℝ) ^ (-(δ - ε)) := by
  intro ε hε
  let E : ℕ → ℝ := fun n ↦ Real.exp ν * (1 - ν / (∑ r, K n r : ℕ)) ^ (∑ r, K n r)
  have hcoeff : Tendsto (fun n ↦ (1 + δ) * E n) atTop (𝓝 (1 + δ)) := by
    dsimp only [E]
    simpa using (tendsto_const_nhds (x := 1 + δ)).mul (tendsto_exp_mul_one_sub_div_pow_one hK_lim ν)
  have hev_coeff : ∀ᶠ n in atTop, 1 + δ - ε ≤ (1 + δ) * E n :=
    hcoeff.eventually (Ici_mem_nhds (by linarith))
  have hev_K : ∀ᶠ n in atTop, ν < ((∑ r, K n r : ℕ) : ℝ) :=
    (tendsto_natCast_atTop_atTop.comp hK_lim).eventually_gt_atTop ν
  have hev_N : ∀ᶠ n in atTop, 1 ≤ N n := hN.eventually_ge_atTop 1
  filter_upwards [hp, hT, hev_coeff, hev_K, hev_N] with n hpn hTn hcn hνKn hN1
  have hbd := comp_decoderErrorProb_le_of_test_bound (T := T n) (hK n) δ hν hνKn hpn hTn
  have hNpos : 0 < N n := lt_of_lt_of_le Nat.zero_lt_one hN1
  rw [show -(1 + δ) * E n = -((1 + δ) * E n) by ring,
    comp_prod_exp_neg_eq_rpow hNpos] at hbd
  refine hbd.trans (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN1) ?_)
  dsimp only [E] at hcn; linarith

/-- Vanishing error probability for Tropical COMP when `δ > 0`:
`decoderErrorProb (T := T n) (hK n) (p n) compEstimate → 0` as `N n → ∞` and `∑ r, K n r → ∞`. -/
theorem tendsto_comp_decoderErrorProb {d : ℕ} [NeZero d] {N T : ℕ → ℕ} {K : ℕ → Fin d → ℕ}
    (hK : ∀ n, ∑ r, K n r ≤ N n) {ν δ : ℝ} (hν : 0 < ν) (hδ : 0 < δ) {p : ℕ → unitInterval}
    (hp : ∀ᶠ n in atTop, (p n : ℝ) = ν / (∑ r, K n r : ℕ)) (hN : Tendsto N atTop atTop)
    (hK_lim : Tendsto (fun n ↦ ∑ r, K n r) atTop atTop)
    (hT : ∀ᶠ n in atTop,
      (1 + δ) * (Real.exp ν / ν) * (∑ r, K n r : ℕ) * Real.log (N n) ≤ T n) :
    Tendsto (fun n ↦ decoderErrorProb (T := T n) (hK n) (p n) compEstimate) atTop (𝓝 0) := by
  have hupper := comp_decoderErrorProb_eventually_le_rpow_sub hK hν hp hN hK_lim hT (δ / 2)
    (half_pos hδ)
  have hlim_rpow : Tendsto (fun n ↦ (N n : ℝ) ^ (-(δ - δ / 2))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by linarith)).comp (tendsto_natCast_atTop_atTop.comp hN)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_rpow
    (Eventually.of_forall fun _ ↦ by rw [decoderErrorProb_def]; exact measureReal_nonneg) hupper

/-- Sharp `N ^ (-δ)` dominance under `K n → ∞` and `(log (N n)) / K n → 0`:
for every `ε > 0`, eventually `decoderErrorProb ≤ (1 + ε) * N ^ (-δ)`. -/
theorem comp_decoderErrorProb_eventually_le_one_add_mul_rpow_neg {d : ℕ} [NeZero d]
    {N T : ℕ → ℕ} {K : ℕ → Fin d → ℕ} (hK : ∀ n, ∑ r, K n r ≤ N n) {ν δ : ℝ} (hν : 0 < ν)
    (hδ : 0 ≤ 1 + δ) {p : ℕ → unitInterval}
    (hp : ∀ᶠ n in atTop, (p n : ℝ) = ν / (∑ r, K n r : ℕ))
    (hK_lim : Tendsto (fun n ↦ ∑ r, K n r) atTop atTop)
    (hlogK : Tendsto (fun n ↦ Real.log (N n) / (∑ r, K n r : ℕ)) atTop (𝓝 0))
    (hT : ∀ᶠ n in atTop,
      (1 + δ) * (Real.exp ν / ν) * (∑ r, K n r : ℕ) * Real.log (N n) ≤ T n) :
    ∀ ε > 0, ∀ᶠ n in atTop,
      decoderErrorProb (T := T n) (hK n) (p n) compEstimate ≤ (1 + ε) * (N n : ℝ) ^ (-δ) := by
  intro ε hε
  let Ksum : ℕ → ℕ := fun n ↦ ∑ r, K n r
  let E : ℕ → ℝ := fun n ↦ Real.exp ν * (1 - ν / (Ksum n : ℝ)) ^ (Ksum n)
  have hK_r : Tendsto (fun n ↦ (Ksum n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hK_lim
  have hratio : Tendsto (fun n ↦ (Ksum n : ℝ) / ((Ksum n : ℝ) - ν)) atTop (𝓝 1) := by
    have h1 : Tendsto (fun n ↦ (1 : ℝ) - ν / (Ksum n : ℝ)) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop hK_r)
    have hinv : Tendsto (fun n ↦ ((1 : ℝ) - ν / (Ksum n : ℝ))⁻¹) atTop (𝓝 1) := by
      simpa using h1.inv₀ one_ne_zero
    refine hinv.congr' ?_
    filter_upwards [hK_r.eventually_gt_atTop ν] with n hn
    have hKpos : (Ksum n : ℝ) ≠ 0 := (hν.trans hn).ne'
    have hKν : (Ksum n : ℝ) - ν ≠ 0 := (sub_pos.mpr hn).ne'
    field_simp [hKpos, hKν]
  have hprod : Tendsto (fun n ↦ (1 + δ) * ν ^ 2 * ((Ksum n : ℝ) / ((Ksum n : ℝ) - ν)) *
      (Real.log (N n) / (Ksum n : ℝ))) atTop (𝓝 0) := by
    convert ((tendsto_const_nhds (x := (1 + δ) * ν ^ 2)).mul hratio).mul hlogK using 1
    simp
  have hev_exp : ∀ᶠ n in atTop,
      Real.exp ((1 + δ) * ν ^ 2 * ((Ksum n : ℝ) / ((Ksum n : ℝ) - ν)) *
        (Real.log (N n) / (Ksum n : ℝ))) ≤ 1 + ε :=
    (Real.continuous_exp.continuousAt.tendsto.comp hprod).eventually
      (Iic_mem_nhds (by simp [hε]))
  filter_upwards [hp, hT, hK_r.eventually_gt_atTop ν, hev_exp] with n hpn hTn hνKn hexpn
  have hKpos : 0 < Ksum n := Nat.cast_pos.mp (hν.trans hνKn)
  have hNr : (0 : ℝ) < N n := Nat.cast_pos.mpr (lt_of_lt_of_le hKpos (hK n))
  have hbd := comp_decoderErrorProb_le_of_test_bound (T := T n) (hK n) δ hν hνKn hpn hTn
  have h1E := one_sub_exp_mul_one_sub_div_pow_le hKpos hνKn
  have hdecomp : (N n : ℝ) * Real.exp (-(1 + δ) * E n * Real.log (N n)) =
      Real.exp ((1 + δ) * (1 - E n) * Real.log (N n)) * (N n : ℝ) ^ (-δ) := by
    rw [Real.rpow_def_of_pos hNr]
    conv_lhs => lhs; rw [← Real.exp_log hNr]
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1; ring
  have hexp_le : (1 + δ) * (1 - E n) * Real.log (N n) ≤
      (1 + δ) * ν ^ 2 * ((Ksum n : ℝ) / ((Ksum n : ℝ) - ν)) *
        (Real.log (N n) / (Ksum n : ℝ)) := by
    have hKpos_r : (Ksum n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hKpos).ne'
    calc (1 + δ) * (1 - E n) * Real.log (N n)
        ≤ (1 + δ) * (ν ^ 2 / ((Ksum n : ℝ) - ν)) * Real.log (N n) := by
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left h1E.2 hδ) (Real.log_natCast_nonneg (N n))
      _ = (1 + δ) * ν ^ 2 * ((Ksum n : ℝ) / ((Ksum n : ℝ) - ν)) *
            (Real.log (N n) / (Ksum n : ℝ)) := by
          field_simp [hKpos_r]
  refine hbd.trans ?_
  change (N n : ℝ) * Real.exp (-(1 + δ) * E n * Real.log (N n)) ≤ (1 + ε) * (N n : ℝ) ^ (-δ)
  rw [hdecomp]
  exact mul_le_mul_of_nonneg_right ((Real.exp_le_exp.mpr hexp_le).trans hexpn)
    (Real.rpow_nonneg hNr.le _)

/-- Limsup form of sharp `N ^ (-δ)` dominance under `K n → ∞` and `(log (N n)) / K n → 0`:
`limsup (fun n ↦ decoderErrorProb / (N n : ℝ) ^ (-δ)) atTop ≤ 1`. -/
theorem limsup_comp_decoderErrorProb_div_rpow_neg_le_one {d : ℕ} [NeZero d] {N T : ℕ → ℕ}
    {K : ℕ → Fin d → ℕ} (hK : ∀ n, ∑ r, K n r ≤ N n) {ν δ : ℝ} (hν : 0 < ν)
    (hδ : 0 ≤ 1 + δ) {p : ℕ → unitInterval}
    (hp : ∀ᶠ n in atTop, (p n : ℝ) = ν / (∑ r, K n r : ℕ))
    (hK_lim : Tendsto (fun n ↦ ∑ r, K n r) atTop atTop)
    (hlogK : Tendsto (fun n ↦ Real.log (N n) / (∑ r, K n r : ℕ)) atTop (𝓝 0))
    (hT : ∀ᶠ n in atTop,
      (1 + δ) * (Real.exp ν / ν) * (∑ r, K n r : ℕ) * Real.log (N n) ≤ T n) :
    limsup (fun n ↦ decoderErrorProb (T := T n) (hK n) (p n) compEstimate / (N n : ℝ) ^ (-δ))
      atTop ≤ 1 := by
  have hcobdd : atTop.IsCoboundedUnder (· ≤ ·)
      (fun n ↦ decoderErrorProb (T := T n) (hK n) (p n) compEstimate / (N n : ℝ) ^ (-δ)) :=
    IsCoboundedUnder.of_frequently_ge (a := 0) (Eventually.of_forall fun n ↦ by
      rw [decoderErrorProb_def]
      exact div_nonneg measureReal_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)).frequently
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hev := comp_decoderErrorProb_eventually_le_one_add_mul_rpow_neg hK hν hδ hp hK_lim hlogK hT
    ε hε
  have hev_N : ∀ᶠ n in atTop, 0 < N n :=
    (hK_lim.eventually_gt_atTop 0).mono fun n hn ↦ lt_of_lt_of_le hn (hK n)
  refine limsup_le_of_le hcobdd ?_
  filter_upwards [hev, hev_N] with n hle hNn
  exact (div_le_iff₀ (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hNn) _)).mpr hle

/-- Power-law sparsity corollary: when `0 < α`, `Ksum n / (N n : ℝ) ^ α → c > 0`, and
`N n → ∞`, Tropical COMP with `T ≥ (1 + δ) (exp ν / ν) Ksum log N` satisfies sharp `N ^ (-δ)`
error dominance and vanishing error probability. -/
theorem comp_decoderErrorProb_section2_scaling {d : ℕ} [NeZero d] {N T : ℕ → ℕ}
    {K : ℕ → Fin d → ℕ} (hK : ∀ n, ∑ r, K n r ≤ N n) {α c ν δ : ℝ} (hα0 : 0 < α)
    (hc : 0 < c) (hν : 0 < ν) (hδ : 0 < δ) {p : ℕ → unitInterval}
    (hp : ∀ᶠ n in atTop, (p n : ℝ) = ν / (∑ r, K n r : ℕ)) (hN : Tendsto N atTop atTop)
    (hK_asymp : Tendsto (fun n ↦ ((∑ r, K n r : ℕ) : ℝ) / (N n : ℝ) ^ α) atTop (𝓝 c))
    (hT : ∀ᶠ n in atTop,
      (1 + δ) * (Real.exp ν / ν) * (∑ r, K n r : ℕ) * Real.log (N n) ≤ T n) :
    (∀ ε > 0, ∀ᶠ n in atTop,
      decoderErrorProb (T := T n) (hK n) (p n) compEstimate ≤ (1 + ε) * (N n : ℝ) ^ (-δ)) ∧
      limsup (fun n ↦ decoderErrorProb (T := T n) (hK n) (p n) compEstimate / (N n : ℝ) ^ (-δ))
        atTop ≤ 1 ∧
      Tendsto (fun n ↦ decoderErrorProb (T := T n) (hK n) (p n) compEstimate) atTop (𝓝 0) := by
  have hNr : Tendsto (fun n ↦ (N n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hN
  have hNα : Tendsto (fun n ↦ (N n : ℝ) ^ α) atTop atTop := (tendsto_rpow_atTop hα0).comp hNr
  have hK_r : Tendsto (fun n ↦ ((∑ r, K n r : ℕ) : ℝ)) atTop atTop := by
    refine (hK_asymp.pos_mul_atTop hc hNα).congr' ?_
    filter_upwards [hN.eventually_gt_atTop 0] with n hn
    exact div_mul_cancel₀ _ (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) α).ne'
  have hK_lim : Tendsto (fun n ↦ ∑ r, K n r) atTop atTop := tendsto_natCast_atTop_iff.mp hK_r
  have hlogNα : Tendsto (fun n ↦ Real.log (N n) / (N n : ℝ) ^ α) atTop (𝓝 0) :=
    (isLittleO_log_rpow_atTop hα0).tendsto_div_nhds_zero.comp hNr
  have hlogK : Tendsto (fun n ↦ Real.log (N n) / (∑ r, K n r : ℕ)) atTop (𝓝 0) := by
    have hdiv := hlogNα.div hK_asymp hc.ne'
    rw [zero_div] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [hN.eventually_gt_atTop 0] with n hn
    exact div_div_div_cancel_right₀ (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) α).ne' _ _
  have hδ1 : 0 ≤ 1 + δ := by linarith
  exact ⟨comp_decoderErrorProb_eventually_le_one_add_mul_rpow_neg hK hν hδ1 hp hK_lim hlogK hT,
    limsup_comp_decoderErrorProb_div_rpow_neg_le_one hK hν hδ1 hp hK_lim hlogK hT,
    tendsto_comp_decoderErrorProb hK hν hδ hp hN hK_lim hT⟩

/-- Global lower bound `exp 1 ≤ exp ν / ν` for all `0 < ν`. -/
theorem exp_one_le_exp_div {ν : ℝ} (hν : 0 < ν) : Real.exp 1 ≤ Real.exp ν / ν :=
  (le_div_iff₀ hν).mpr Real.exp_one_mul_le_exp

/-- Unique minimizer characterization: for `0 < ν`, `exp 1 = exp ν / ν ↔ ν = 1`. -/
theorem exp_one_eq_exp_div_iff {ν : ℝ} (hν : 0 < ν) : Real.exp 1 = Real.exp ν / ν ↔ ν = 1 := by
  constructor
  · intro heq
    by_contra hne
    have hlt := Real.add_one_lt_exp (sub_ne_zero.mpr hne)
    rw [sub_add_cancel, Real.exp_sub, lt_div_iff₀ (Real.exp_pos 1)] at hlt
    have heq' : Real.exp 1 * ν = Real.exp ν := (eq_div_iff hν.ne').mp heq
    linarith
  · rintro rfl; simp

/-- `ν ↦ exp ν / ν` is antitone on `(0, 1]`. -/
theorem antitoneOn_exp_div : AntitoneOn (fun ν : ℝ ↦ Real.exp ν / ν) (Set.Ioc 0 1) := by
  intro a ha b hb hab
  have ha0 : 0 < a := ha.1; have hb0 : 0 < b := hb.1; have hb1 : b ≤ 1 := hb.2
  have hsub : (a - b) / b ≤ a - b := by
    have hnonpos : a - b ≤ 0 := sub_nonpos.mpr hab
    rw [div_le_iff₀ hb0]; nlinarith
  have h1 : a / b ≤ Real.exp (a - b) := by
    have hexp := Real.add_one_le_exp ((a - b) / b)
    have hadd : (a - b) / b + 1 = a / b := by field_simp [hb0.ne']; ring
    rw [hadd] at hexp
    exact hexp.trans (Real.exp_le_exp.mpr hsub)
  rw [Real.exp_sub, le_div_iff₀ (Real.exp_pos b)] at h1
  have h2 := mul_le_mul_of_nonneg_right h1 hb0.le
  rw [mul_right_comm, div_mul_cancel₀ _ hb0.ne'] at h2
  exact (div_le_div_iff₀ hb0 ha0).mpr (by linarith)

/-- `ν ↦ exp ν / ν` is monotone on `[1, ∞)`. -/
theorem monotoneOn_exp_div : MonotoneOn (fun ν : ℝ ↦ Real.exp ν / ν) (Set.Ici 1) := by
  intro a ha b hb hab
  have ha1 : 1 ≤ a := ha
  have ha0 : 0 < a := lt_of_lt_of_le zero_lt_one ha1
  have hb0 : 0 < b := lt_of_lt_of_le ha0 hab
  have hsub : (b - a) / a ≤ b - a := div_le_self (sub_nonneg.mpr hab) ha1
  have h1 : b / a ≤ Real.exp (b - a) := by
    have hexp := Real.add_one_le_exp ((b - a) / a)
    have hadd : (b - a) / a + 1 = b / a := by field_simp [ha0.ne']; ring
    rw [hadd] at hexp
    exact hexp.trans (Real.exp_le_exp.mpr hsub)
  rw [Real.exp_sub, le_div_iff₀ (Real.exp_pos a)] at h1
  have h2 := mul_le_mul_of_nonneg_right h1 ha0.le
  rw [mul_right_comm, div_mul_cancel₀ _ ha0.ne'] at h2
  exact (div_le_div_iff₀ ha0 hb0).mpr (by linarith)

/-- Minimality of the test-count coefficient `(1 + δ) * (exp ν / ν) * K * log N` at `ν = 1`
for `0 ≤ 1 + δ`, `1 ≤ N`, `0 < ν`. -/
theorem comp_test_coeff_min_at_one {ν δ : ℝ} {K N : ℕ} (hν : 0 < ν) (hδ : 0 ≤ 1 + δ)
    (hN : 1 ≤ N) :
    (1 + δ) * Real.exp 1 * (K : ℝ) * Real.log N ≤
      (1 + δ) * (Real.exp ν / ν) * (K : ℝ) * Real.log N := by
  have hcoeff : 0 ≤ (1 + δ) * (K : ℝ) * Real.log N :=
    mul_nonneg (mul_nonneg hδ (Nat.cast_nonneg K)) (Real.log_nonneg (by exact_mod_cast hN))
  calc (1 + δ) * Real.exp 1 * (K : ℝ) * Real.log N
      = Real.exp 1 * ((1 + δ) * (K : ℝ) * Real.log N) := by ring
    _ ≤ (Real.exp ν / ν) * ((1 + δ) * (K : ℝ) * Real.log N) :=
        mul_le_mul_of_nonneg_right (exp_one_le_exp_div hν) hcoeff
    _ = (1 + δ) * (Real.exp ν / ν) * (K : ℝ) * Real.log N := by ring

/-! ### Section 5.2: Non-defective dominance and uniform case -/

/-- Non-defective dominance in `compBound`:
`(1 - K / N) * compBound d T N K p ≤ compNondefectiveTerm d T N K p`. -/
theorem compNondefectiveTerm_ge_proportion_mul_compBound {d T N : ℕ} {K : Fin d → ℕ}
    (hK : ∑ r, K r ≤ N) (hN : 0 < N) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (1 - ((∑ r, K r : ℕ) : ℝ) / N) * compBound d T N K p ≤ compNondefectiveTerm d T N K p := by
  have hNr : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hnonneg : 0 ≤ 1 - ((∑ r, K r : ℕ) : ℝ) / N :=
    sub_nonneg.mpr ((div_le_one hNr).mpr (by exact_mod_cast hK))
  refine (mul_le_mul_of_nonneg_left
    (compBound_le_mul_compLevelTerm (T := T) hK hp0 hp1) hnonneg).trans_eq ?_
  rw [compNondefectiveTerm_def, Nat.cast_sub hK]
  field_simp [hNr.ne']

/-- Ratio form of non-defective dominance: when `0 < N` and `0 < compBound d T N K p`,
`1 - K / N ≤ compNondefectiveTerm d T N K p / compBound d T N K p`. -/
theorem one_sub_div_le_compNondefectiveTerm_div_compBound {d T N : ℕ} {K : Fin d → ℕ}
    (hK : ∑ r, K r ≤ N) (hN : 0 < N) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hpos : 0 < compBound d T N K p) :
    1 - ((∑ r, K r : ℕ) : ℝ) / N ≤ compNondefectiveTerm d T N K p / compBound d T N K p :=
  (le_div_iff₀ hpos).mpr (compNondefectiveTerm_ge_proportion_mul_compBound hK hN hp0 hp1)

/-- Uniform case (`∀ r, K r = K₀`): exact formula for each level contribution and
`compDefectiveBound`. -/
theorem uniform_compDefectiveBound_eq {d T K₀ : ℕ} {K : Fin d → ℕ} (hu : ∀ r : Fin d, K r = K₀)
    (p : ℝ) :
    (∀ r : Fin d, (K r : ℝ) * compLevelTerm T p (∑ i ∈ Finset.Iio r, K i) =
      (K₀ : ℝ) * (1 - p * (1 - p) ^ (r.1 * K₀)) ^ T) ∧
      compDefectiveBound d T K p =
        ∑ r : Fin d, (K₀ : ℝ) * (1 - p * (1 - p) ^ (r.1 * K₀)) ^ T := by
  have hterm : ∀ r : Fin d, (K r : ℝ) * compLevelTerm T p (∑ i ∈ Finset.Iio r, K i) =
      (K₀ : ℝ) * (1 - p * (1 - p) ^ (r.1 * K₀)) ^ T := fun r ↦ by
    have hsum : ∑ i ∈ Finset.Iio r, K i = r.1 * K₀ := by
      rw [Finset.sum_congr rfl (fun i _ ↦ hu i), Finset.sum_const, Fin.card_Iio, smul_eq_mul]
    rw [hu r, hsum, compLevelTerm_def]
  exact ⟨hterm, by rw [compDefectiveBound_def]; exact Finset.sum_congr rfl fun r _ ↦ hterm r⟩

/-- Exponential upper bound in the uniform-level case: when `∀ r, K r = K₀` and `0 ≤ p ≤ 1`,
the level-`r` contribution is at most `K₀ * exp (-T * p * (1 - p)^(r.1 * K₀))`. -/
theorem uniform_compLevel_term_le_exp {d T K₀ : ℕ} {K : Fin d → ℕ} (hu : ∀ r : Fin d, K r = K₀)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (r : Fin d) :
    (K r : ℝ) * compLevelTerm T p (∑ i ∈ Finset.Iio r, K i) ≤
      (K₀ : ℝ) * Real.exp (-(T : ℝ) * p * (1 - p) ^ (r.1 * K₀)) := by
  have hsum : ∑ i ∈ Finset.Iio r, K i = r.1 * K₀ := by
    rw [Finset.sum_congr rfl (fun i _ ↦ hu i), Finset.sum_const, Fin.card_Iio, smul_eq_mul]
  rw [hu r, hsum]
  exact mul_le_mul_of_nonneg_left (compLevelTerm_le_exp T hp0 hp1 (r.1 * K₀)) (Nat.cast_nonneg _)

/-- Finite-sample doubly-exponential comparison across levels `r₁ < r₂` in the uniform case:
for `0 < p < 1` and `0 < K₀`, the exponent base at `r₁` is a `c`-th power of that at `r₂`
with `c = ((1 - p)⁻¹) ^ ((r₂.1 - r₁.1) * K₀) > 1`. -/
theorem uniform_compLevel_exp_rpow_comparison {d T K₀ : ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hK₀ : 0 < K₀) {r₁ r₂ : Fin d} (hr : r₁ < r₂) :
    1 < ((1 - p)⁻¹) ^ ((r₂.1 - r₁.1) * K₀) ∧
      Real.exp (-(T : ℝ) * p * (1 - p) ^ (r₁.1 * K₀)) =
        (Real.exp (-(T : ℝ) * p * (1 - p) ^ (r₂.1 * K₀))) ^
          (((1 - p)⁻¹) ^ ((r₂.1 - r₁.1) * K₀)) := by
  have h1p0 : 0 < 1 - p := sub_pos.mpr hp1
  have hinv_gt : 1 < (1 - p)⁻¹ := (one_lt_inv₀ h1p0).mpr (sub_lt_self 1 hp0)
  refine ⟨one_lt_pow₀ hinv_gt (Nat.mul_pos (Nat.sub_pos_of_lt hr) hK₀).ne', ?_⟩
  rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
  congr 1
  have hsplit : (r₂.1 : ℕ) * K₀ = r₁.1 * K₀ + (r₂.1 - r₁.1) * K₀ := by
    rw [← add_mul, Nat.add_sub_of_le hr.le]
  rw [hsplit, pow_add, inv_pow]
  field_simp [(pow_pos h1p0 ((r₂.1 - r₁.1) * K₀)).ne']

/-- Asymptotic survival-factor limit in the uniform-level case: when `p n = ν / (d * K₀ n)`
with `0 < d` and `K₀ n → ∞`, `(1 - p n) ^ (r.1 * K₀ n) → exp (-ν * r.1 / d)`. -/
theorem tendsto_uniform_one_sub_pow_div_exp {d : ℕ} (r : Fin d) {ν : ℝ}
    {K₀ : ℕ → ℕ} (hK₀ : Tendsto K₀ atTop atTop) {p : ℕ → unitInterval}
    (hp : ∀ᶠ n in atTop, (p n : ℝ) = ν / (d * K₀ n : ℝ)) :
    Tendsto (fun n ↦ (1 - (p n : ℝ)) ^ (r.1 * K₀ n)) atTop
      (𝓝 (Real.exp (-ν * (r.1 : ℝ) / d))) := by
  have hpow := ((Real.tendsto_one_add_div_pow_exp (-ν / d)).comp hK₀).pow r.1
  rw [← Real.exp_nat_mul, show (r.1 : ℝ) * (-ν / d) = -ν * (r.1 : ℝ) / d by ring] at hpow
  refine hpow.congr' ?_
  filter_upwards [hp] with n hpn
  dsimp only [Function.comp_apply]
  rw [hpn, pow_mul']
  congr 2; ring

/-- Asymptotic doubly-exponential upper bound on each uniform-level contribution: when
`p n = ν / (d * K₀ n)` and `T n ≥ (1 + δ) * (exp ν / ν) * (d * K₀ n) * log (N n)` with
`K₀ n → ∞` and `N n → ∞`, eventually `(K₀ n : ℝ) * compLevelTerm (T n) (p n) (r.1 * K₀ n)`
is at most `(K₀ n : ℝ) * (N n : ℝ) ^ (-((1 + δ) * exp (ν * (1 - r.1 / d)) - ε))`. -/
theorem uniform_compLevel_eventually_le_rpow {d : ℕ} [NeZero d] (r : Fin d)
    {N T K₀ : ℕ → ℕ} {ν δ : ℝ} (hν : 0 < ν) {p : ℕ → unitInterval}
    (hp : ∀ᶠ n in atTop, (p n : ℝ) = ν / (d * K₀ n : ℝ))
    (hN : Tendsto N atTop atTop) (hK₀ : Tendsto K₀ atTop atTop)
    (hT : ∀ᶠ n in atTop,
      (1 + δ) * (Real.exp ν / ν) * (d * K₀ n : ℝ) * Real.log (N n) ≤ T n) :
    ∀ ε > 0, ∀ᶠ n in atTop,
      (K₀ n : ℝ) * compLevelTerm (T n) (p n) (r.1 * K₀ n) ≤
        (K₀ n : ℝ) * (N n : ℝ) ^ (-((1 + δ) * Real.exp (ν * (1 - (r.1 : ℝ) / d)) - ε)) := by
  intro ε hε
  have hlim_coeff : Tendsto (fun n ↦ (1 + δ) * Real.exp ν * (1 - (p n : ℝ)) ^ (r.1 * K₀ n))
      atTop (𝓝 ((1 + δ) * Real.exp (ν * (1 - (r.1 : ℝ) / d)))) := by
    have ht := (tendsto_const_nhds (x := (1 + δ) * Real.exp ν)).mul
      (tendsto_uniform_one_sub_pow_div_exp r hK₀ hp)
    convert ht using 2
    rw [mul_assoc, ← Real.exp_add]
    congr 2; ring
  have hev_coeff := hlim_coeff.eventually (Ici_mem_nhds (sub_lt_self _ hε))
  filter_upwards [hp, hT, hev_coeff, hK₀.eventually_gt_atTop 0, hN.eventually_ge_atTop 1]
    with n hpn hTn hcn hKn hNn
  have hdpos : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  have hK₀pos : (0 : ℝ) < K₀ n := Nat.cast_pos.mpr hKn
  have hNr : (0 : ℝ) < N n := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hNn)
  have hfac_nonneg : 0 ≤ (p n : ℝ) * (1 - (p n : ℝ)) ^ (r.1 * K₀ n) :=
    mul_nonneg (p n).2.1 (pow_nonneg (sub_nonneg.mpr (p n).2.2) _)
  have hmul := mul_le_mul_of_nonneg_right hTn hfac_nonneg
  have heq : (1 + δ) * (Real.exp ν / ν) * (d * K₀ n : ℝ) * Real.log (N n) *
      ((p n : ℝ) * (1 - (p n : ℝ)) ^ (r.1 * K₀ n)) =
      ((1 + δ) * Real.exp ν * (1 - (p n : ℝ)) ^ (r.1 * K₀ n)) * Real.log (N n) := by
    rw [hpn]; field_simp [hν.ne', hdpos.ne', hK₀pos.ne']
  rw [heq] at hmul
  refine mul_le_mul_of_nonneg_left
    ((compLevelTerm_le_exp (T n) (p n).2.1 (p n).2.2 (r.1 * K₀ n)).trans ?_) hK₀pos.le
  rw [Real.rpow_def_of_pos hNr, mul_comm (Real.log (N n))]
  refine Real.exp_le_exp.mpr ?_
  linarith [mul_le_mul_of_nonneg_right hcn (Real.log_natCast_nonneg (N n))]

/-! ### Section 5.3: Sorted strict-lower counts `L_k` and partial order `\preceq` -/

private lemma sum_Iio_add_self_le_univ {d : ℕ} (K : Fin d → ℕ) (r : Fin d) :
    (∑ s ∈ Finset.Iio r, K s) + K r ≤ ∑ s : Fin d, K s := by
  have hdisj : Disjoint (Finset.Iio r) {r} := Finset.disjoint_singleton_right.mpr (by simp)
  rw [← Finset.sum_singleton K r, ← Finset.sum_union hdisj]
  exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)

private lemma sum_Iio_mono {d : ℕ} (K : Fin d → ℕ) :
    Monotone (fun r : Fin d ↦ ∑ s ∈ Finset.Iio r, K s) := fun _ _ h ↦
  Finset.sum_le_sum_of_subset fun _ hx ↦ Finset.mem_Iio.mpr ((Finset.mem_Iio.mp hx).trans_le h)

private lemma sum_Iio_add_le_sum_Iio_of_lt {d : ℕ} (K : Fin d → ℕ) {r₁ r₂ : Fin d} (h : r₁ < r₂) :
    (∑ s ∈ Finset.Iio r₁, K s) + K r₁ ≤ ∑ s ∈ Finset.Iio r₂, K s := by
  have hdisj : Disjoint (Finset.Iio r₁) {r₁} := Finset.disjoint_singleton_right.mpr (by simp)
  rw [← Finset.sum_singleton K r₁, ← Finset.sum_union hdisj]
  refine Finset.sum_le_sum_of_subset fun s hs ↦ ?_
  simp only [Finset.mem_union, Finset.mem_Iio, Finset.mem_singleton] at hs ⊢
  rcases hs with hs | rfl <;> [exact hs.trans h; exact h]

private lemma card_filter_block_eq {d : ℕ} (K : Fin d → ℕ) (r : Fin d) :
    (Finset.univ.filter fun k : Fin (∑ s, K s) ↦
      (∑ s ∈ Finset.Iio r, K s) ≤ k.1 ∧ k.1 < (∑ s ∈ Finset.Iio r, K s) + K r).card = K r := by
  let f : Fin (K r) → Fin (∑ s, K s) := fun j ↦ ⟨(∑ s ∈ Finset.Iio r, K s) + j.1,
    lt_of_lt_of_le (Nat.add_lt_add_left j.isLt _) (sum_Iio_add_self_le_univ K r)⟩
  have hf_inj : Function.Injective f := fun j₁ j₂ h ↦ by
    have hv := congrArg Fin.val h; exact Fin.ext (by dsimp [f] at hv; omega)
  have himg : (Finset.univ.filter fun k : Fin (∑ s, K s) ↦
      (∑ s ∈ Finset.Iio r, K s) ≤ k.1 ∧ k.1 < (∑ s ∈ Finset.Iio r, K s) + K r) =
      Finset.univ.image f := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, f]
    constructor
    · rintro ⟨hle, hlt⟩
      exact ⟨⟨k.1 - ∑ s ∈ Finset.Iio r, K s, by omega⟩, Fin.ext (by simp; omega)⟩
    · rintro ⟨j, rfl⟩
      exact ⟨Nat.le_add_right _ _, Nat.add_lt_add_left j.isLt _⟩
  rw [himg, Finset.card_image_of_injective _ hf_inj, Finset.card_fin]

/-- Definitional unfolding of `sortedStrictLowerCounts`. -/
theorem sortedStrictLowerCounts_def {d : ℕ} (K : Fin d → ℕ) (k : Fin (∑ r, K r)) :
    sortedStrictLowerCounts K k =
      (Finset.univ.filter fun r : Fin d ↦ ∑ s ∈ Finset.Iio r, K s ≤ k.1).sup
        fun r ↦ ∑ s ∈ Finset.Iio r, K s := rfl

/-- Unique block theorem: every index `k : Fin (∑ r, K r)` belongs to a unique block `r : Fin d`
with `∑ s < r, K s ≤ k.1 < ∑ s < r, K s + K r`. -/
theorem exists_unique_block_of_fin_sum {d : ℕ} (K : Fin d → ℕ) (k : Fin (∑ r, K r)) :
    ∃! r : Fin d, (∑ s ∈ Finset.Iio r, K s) ≤ k.1 ∧ k.1 < (∑ s ∈ Finset.Iio r, K s) + K r := by
  have hd : 0 < d := by
    by_contra hd0; obtain rfl := Nat.eq_zero_of_not_pos hd0; exact absurd k.isLt (by simp)
  let S : Finset (Fin d) := Finset.univ.filter fun r : Fin d ↦ ∑ s ∈ Finset.Iio r, K s ≤ k.1
  have hS : S.Nonempty := ⟨⟨0, hd⟩, by simp [S, finset_Iio_zero_nat]⟩
  let r₀ : Fin d := S.max' hS
  have hr₀_le : (∑ s ∈ Finset.Iio r₀, K s) ≤ k.1 := (Finset.mem_filter.mp (Finset.max'_mem S hS)).2
  have hr₀_lt : k.1 < (∑ s ∈ Finset.Iio r₀, K s) + K r₀ := by
    have hdisj : Disjoint (Finset.Iio r₀) {r₀} := Finset.disjoint_singleton_right.mpr (by simp)
    by_cases hlast : r₀.1 + 1 < d
    · let r₁ : Fin d := ⟨r₀.1 + 1, hlast⟩
      have hr₁_not : r₁ ∉ S := fun hm ↦
        not_le_of_gt (Nat.lt_succ_self r₀.1 : r₀ < r₁) (Finset.le_max' S r₁ hm)
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hr₁_not
      have hIio : Finset.Iio r₁ = Finset.Iio r₀ ∪ {r₀} := by
        ext s; simp only [Finset.mem_Iio, Finset.mem_union, Finset.mem_singleton, Fin.lt_def,
          Fin.ext_iff, r₁]; omega
      rwa [hIio, Finset.sum_union hdisj, Finset.sum_singleton] at hr₁_not
    · have hIic : Finset.Iio r₀ ∪ {r₀} = Finset.univ := by
        ext s; simp only [Finset.mem_union, Finset.mem_Iio, Finset.mem_singleton, Finset.mem_univ,
          iff_true, Fin.lt_def, Fin.ext_iff]; omega
      rw [← Finset.sum_singleton K r₀, ← Finset.sum_union hdisj, hIic]; exact k.isLt
  refine ⟨r₀, ⟨hr₀_le, hr₀_lt⟩, fun r ⟨hr_le, hr_lt⟩ ↦ ?_⟩
  rcases lt_trichotomy r r₀ with hlt | rfl | hgt
  · have := (sum_Iio_add_le_sum_Iio_of_lt K hlt).trans hr₀_le; omega
  · rfl
  · have := (sum_Iio_add_le_sum_Iio_of_lt K hgt).trans hr_le; omega

/-- Evaluation of `sortedStrictLowerCounts K k` from block membership. -/
theorem sortedStrictLowerCounts_eq_sum_Iio_of_mem {d : ℕ} (K : Fin d → ℕ)
    {k : Fin (∑ r, K r)} {r : Fin d} (hle : (∑ s ∈ Finset.Iio r, K s) ≤ k.1)
    (hlt : k.1 < (∑ s ∈ Finset.Iio r, K s) + K r) :
    sortedStrictLowerCounts K k = ∑ s ∈ Finset.Iio r, K s := by
  rw [sortedStrictLowerCounts_def]
  refine le_antisymm ?_
    (Finset.le_sup (f := fun s ↦ ∑ t ∈ Finset.Iio s, K t)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ r, hle⟩))
  refine Finset.sup_le fun s hs ↦ ?_
  have hs_le : (∑ t ∈ Finset.Iio s, K t) ≤ k.1 := (Finset.mem_filter.mp hs).2
  by_cases hsr : s ≤ r
  · exact sum_Iio_mono K hsr
  · have := (sum_Iio_add_le_sum_Iio_of_lt K (not_le.mp hsr)).trans hs_le; omega

/-- Upper bound `sortedStrictLowerCounts K k ≤ k.1` for every `K` and `k`. -/
theorem sortedStrictLowerCounts_le_self {d : ℕ} (K : Fin d → ℕ) (k : Fin (∑ r, K r)) :
    sortedStrictLowerCounts K k ≤ k.1 := by
  rw [sortedStrictLowerCounts_def]
  exact Finset.sup_le fun r hr ↦ (Finset.mem_filter.mp hr).2

/-- Monotonicity of `sortedStrictLowerCounts K` in the sorted index `k`. -/
theorem sortedStrictLowerCounts_mono {d : ℕ} (K : Fin d → ℕ) :
    Monotone (sortedStrictLowerCounts K) := fun _ _ hk ↦ by
  rw [sortedStrictLowerCounts_def, sortedStrictLowerCounts_def]
  exact Finset.sup_mono (f := fun r ↦ ∑ s ∈ Finset.Iio r, K s) fun r hr ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hr).2.trans hk⟩

/-- General summation identity over `sortedStrictLowerCounts K`:
`∑ k : Fin (∑ r, K r), g (sortedStrictLowerCounts K k) = ∑ r : Fin d, K r • g (∑ s < r, K s)`. -/
theorem sum_sortedStrictLowerCounts {d : ℕ} (K : Fin d → ℕ) {M : Type*} [AddCommMonoid M]
    (g : ℕ → M) :
    ∑ k : Fin (∑ r, K r), g (sortedStrictLowerCounts K k) =
      ∑ r : Fin d, K r • g (∑ s ∈ Finset.Iio r, K s) := by
  classical
  let block : Fin (∑ r, K r) → Fin d := fun k ↦
    Classical.choose (exists_unique_block_of_fin_sum K k).exists
  have hblock : ∀ k : Fin (∑ r, K r),
      (∑ s ∈ Finset.Iio (block k), K s) ≤ k.1 ∧
        k.1 < (∑ s ∈ Finset.Iio (block k), K s) + K (block k) := fun k ↦
    Classical.choose_spec (exists_unique_block_of_fin_sum K k).exists
  have hblock_eq : ∀ k r, block k = r ↔
      (∑ s ∈ Finset.Iio r, K s) ≤ k.1 ∧ k.1 < (∑ s ∈ Finset.Iio r, K s) + K r := fun k r ↦
    ⟨fun h ↦ h ▸ hblock k, fun h ↦ (exists_unique_block_of_fin_sum K k).unique (hblock k) h⟩
  rw [← Finset.sum_fiberwise_of_maps_to
    (s := (Finset.univ : Finset (Fin (∑ r, K r)))) (t := (Finset.univ : Finset (Fin d)))
    (g := block) (fun _ _ ↦ Finset.mem_univ _) (fun k ↦ g (sortedStrictLowerCounts K k))]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hconst : ∑ k ∈ Finset.univ.filter (fun k ↦ block k = r), g (sortedStrictLowerCounts K k) =
      ∑ _k ∈ Finset.univ.filter (fun k ↦ block k = r), g (∑ s ∈ Finset.Iio r, K s) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hmem := (hblock_eq k r).mp (Finset.mem_filter.mp hk).2
    rw [sortedStrictLowerCounts_eq_sum_Iio_of_mem K hmem.1 hmem.2]
  rw [hconst, Finset.sum_const, Finset.filter_congr (fun k _ ↦ hblock_eq k r),
    card_filter_block_eq]

/-- Real-valued summation identity over `sortedStrictLowerCounts K`. -/
theorem sum_sortedStrictLowerCounts_real {d : ℕ} (K : Fin d → ℕ) (g : ℕ → ℝ) :
    ∑ k : Fin (∑ r, K r), g (sortedStrictLowerCounts K k) =
      ∑ r : Fin d, (K r : ℝ) * g (∑ s ∈ Finset.Iio r, K s) := by
  rw [sum_sortedStrictLowerCounts K g]
  exact Finset.sum_congr rfl fun _ _ ↦ nsmul_eq_mul _ _

/-- Exact representation of `compDefectiveBound` via `sortedStrictLowerCounts`. -/
theorem compDefectiveBound_eq_sum_sortedStrictLowerCounts (d T : ℕ) (K : Fin d → ℕ) (p : ℝ) :
    compDefectiveBound d T K p =
      ∑ k : Fin (∑ r, K r), compLevelTerm T p (sortedStrictLowerCounts K k) := by
  rw [compDefectiveBound_def, sum_sortedStrictLowerCounts_real]

/-- Definitional unfolding of `DefectivitySeqLe`. -/
theorem defectivitySeqLe_def {d₁ d₂ : ℕ} (K₁ : Fin d₁ → ℕ) (K₂ : Fin d₂ → ℕ) :
    DefectivitySeqLe K₁ K₂ =
      ∃ hsum : ∑ r, K₁ r = ∑ r, K₂ r, ∀ k : Fin (∑ r, K₁ r),
        sortedStrictLowerCounts K₁ k ≤ sortedStrictLowerCounts K₂ (Fin.cast hsum k) := rfl

/-- Characterization of `DefectivitySeqLe` without `Fin.cast`. -/
theorem defectivitySeqLe_iff {d₁ d₂ : ℕ} {K₁ : Fin d₁ → ℕ} {K₂ : Fin d₂ → ℕ} :
    DefectivitySeqLe K₁ K₂ ↔ (∑ r, K₁ r = ∑ r, K₂ r) ∧
      ∀ (k₁ : Fin (∑ r, K₁ r)) (k₂ : Fin (∑ r, K₂ r)), k₁.1 = k₂.1 →
        sortedStrictLowerCounts K₁ k₁ ≤ sortedStrictLowerCounts K₂ k₂ := by
  constructor
  · rintro ⟨hsum, hle⟩
    exact ⟨hsum, fun k₁ k₂ hk ↦ (Fin.ext (by simpa using hk) : Fin.cast hsum k₁ = k₂) ▸ hle k₁⟩
  · rintro ⟨hsum, hle⟩; exact ⟨hsum, fun k ↦ hle k (Fin.cast hsum k) rfl⟩

/-- Reflexivity of `DefectivitySeqLe`. -/
theorem defectivitySeqLe_refl {d : ℕ} (K : Fin d → ℕ) : DefectivitySeqLe K K :=
  ⟨rfl, fun _ ↦ le_rfl⟩

/-- Transitivity of `DefectivitySeqLe`. -/
theorem defectivitySeqLe_trans {d₁ d₂ d₃ : ℕ} {K₁ : Fin d₁ → ℕ} {K₂ : Fin d₂ → ℕ}
    {K₃ : Fin d₃ → ℕ} (h₁₂ : DefectivitySeqLe K₁ K₂) (h₂₃ : DefectivitySeqLe K₂ K₃) :
    DefectivitySeqLe K₁ K₃ := by
  obtain ⟨hs₁₂, hl₁₂⟩ := h₁₂; obtain ⟨hs₂₃, hl₂₃⟩ := h₂₃
  exact ⟨hs₁₂.trans hs₂₃, fun k ↦ (hl₁₂ k).trans (by simpa using hl₂₃ (Fin.cast hs₁₂ k))⟩

/-- Antisymmetry of `DefectivitySeqLe` on the induced `L`-sequences. -/
theorem sortedStrictLowerCounts_eq_of_defectivitySeqLe {d₁ d₂ : ℕ} {K₁ : Fin d₁ → ℕ}
    {K₂ : Fin d₂ → ℕ} (h₁₂ : DefectivitySeqLe K₁ K₂) (h₂₁ : DefectivitySeqLe K₂ K₁) :
    ∃ hsum : ∑ r, K₁ r = ∑ r, K₂ r, ∀ k : Fin (∑ r, K₁ r),
      sortedStrictLowerCounts K₁ k = sortedStrictLowerCounts K₂ (Fin.cast hsum k) := by
  obtain ⟨hs₁₂, hl₁₂⟩ := h₁₂; obtain ⟨_, hl₂₁⟩ := h₂₁
  exact ⟨hs₁₂, fun k ↦ le_antisymm (hl₁₂ k) (by simpa using hl₂₁ (Fin.cast hs₁₂ k))⟩

private lemma image_sortedStrictLowerCounts_of_pos {d : ℕ} {K : Fin d → ℕ}
    (hpos : ∀ r : Fin d, 0 < K r) :
    (Finset.univ.image (sortedStrictLowerCounts K)).card = d ∧
      ∀ r : Fin d, (Finset.univ.filter fun k : Fin (∑ s, K s) ↦
        sortedStrictLowerCounts K k = ∑ s ∈ Finset.Iio r, K s).card = K r := by
  have hsum_strict : StrictMono (fun r : Fin d ↦ ∑ s ∈ Finset.Iio r, K s) := fun r₁ r₂ hr ↦
    lt_of_lt_of_le (Nat.lt_add_of_pos_right (hpos r₁)) (sum_Iio_add_le_sum_Iio_of_lt K hr)
  have himg : Finset.univ.image (sortedStrictLowerCounts K) =
      Finset.univ.image (fun r : Fin d ↦ ∑ s ∈ Finset.Iio r, K s) := by
    ext v; simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨k, rfl⟩
      obtain ⟨r, ⟨hle, hlt⟩, _⟩ := exists_unique_block_of_fin_sum K k
      exact ⟨r, (sortedStrictLowerCounts_eq_sum_Iio_of_mem K hle hlt).symm⟩
    · rintro ⟨r, rfl⟩
      have hlt_univ : ∑ s ∈ Finset.Iio r, K s < ∑ s : Fin d, K s :=
        lt_of_lt_of_le (Nat.lt_add_of_pos_right (hpos r)) (sum_Iio_add_self_le_univ K r)
      exact ⟨⟨∑ s ∈ Finset.Iio r, K s, hlt_univ⟩,
        sortedStrictLowerCounts_eq_sum_Iio_of_mem K le_rfl (Nat.lt_add_of_pos_right (hpos r))⟩
  refine ⟨by rw [himg, Finset.card_image_of_injective _ hsum_strict.injective, Finset.card_fin],
    fun r ↦ ?_⟩
  have hfilt : (Finset.univ.filter fun k : Fin (∑ s, K s) ↦
        sortedStrictLowerCounts K k = ∑ s ∈ Finset.Iio r, K s) =
      Finset.univ.filter fun k : Fin (∑ s, K s) ↦
        (∑ s ∈ Finset.Iio r, K s) ≤ k.1 ∧ k.1 < (∑ s ∈ Finset.Iio r, K s) + K r := by
    ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun heq ↦ ?_, fun h ↦ sortedStrictLowerCounts_eq_sum_Iio_of_mem K h.1 h.2⟩
    obtain ⟨r', ⟨hle', hlt'⟩, _⟩ := exists_unique_block_of_fin_sum K k
    rw [sortedStrictLowerCounts_eq_sum_Iio_of_mem K hle' hlt'] at heq
    obtain rfl := hsum_strict.injective heq
    exact ⟨hle', hlt'⟩
  rw [hfilt, card_filter_block_eq]

/-- Antisymmetry of `DefectivitySeqLe` for positive-entry sequences across possibly different
dimensions: if `∀ r, 0 < K₁ r`, `∀ r, 0 < K₂ r`, `DefectivitySeqLe K₁ K₂`, and
`DefectivitySeqLe K₂ K₁`, then `d₁ = d₂` and `K₁ r = K₂ (Fin.cast hd r)`. -/
theorem defectivitySeqLe_antisymm_of_pos {d₁ d₂ : ℕ} {K₁ : Fin d₁ → ℕ} {K₂ : Fin d₂ → ℕ}
    (hpos₁ : ∀ r, 0 < K₁ r) (hpos₂ : ∀ r, 0 < K₂ r)
    (h₁₂ : DefectivitySeqLe K₁ K₂) (h₂₁ : DefectivitySeqLe K₂ K₁) :
    ∃ hd : d₁ = d₂, ∀ r : Fin d₁, K₁ r = K₂ (Fin.cast hd r) := by
  obtain ⟨hsum, hLeq⟩ := sortedStrictLowerCounts_eq_of_defectivitySeqLe h₁₂ h₂₁
  obtain ⟨hcard₁, hfib₁⟩ := image_sortedStrictLowerCounts_of_pos hpos₁
  obtain ⟨hcard₂, hfib₂⟩ := image_sortedStrictLowerCounts_of_pos hpos₂
  have himg_eq : Finset.univ.image (sortedStrictLowerCounts K₁) =
      Finset.univ.image (sortedStrictLowerCounts K₂) := by
    ext v; simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun ⟨k, hk⟩ ↦ ⟨Fin.cast hsum k, (hLeq k).symm.trans hk⟩, fun ⟨k, hk⟩ ↦
      ⟨Fin.cast hsum.symm k, by
        have hk' := hLeq (Fin.cast hsum.symm k)
        have hcast : Fin.cast hsum (Fin.cast hsum.symm k) = k := Fin.ext rfl
        rw [hcast] at hk'
        exact hk'.trans hk⟩⟩
  have hd : d₁ = d₂ := by rw [← hcard₁, ← hcard₂, himg_eq]
  have hfib_eq : ∀ v : ℕ, (Finset.univ.filter fun k ↦ sortedStrictLowerCounts K₁ k = v).card =
      (Finset.univ.filter fun k ↦ sortedStrictLowerCounts K₂ k = v).card := fun v ↦
    Finset.card_nbij' (Fin.cast hsum) (Fin.cast hsum.symm)
      (fun k hk ↦ by
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
        exact (hLeq k).symm.trans hk)
      (fun k hk ↦ by
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
        have hk' := hLeq (Fin.cast hsum.symm k)
        have hcast : Fin.cast hsum (Fin.cast hsum.symm k) = k := Fin.ext rfl
        rw [hcast] at hk'
        exact hk'.trans hk)
      (fun _ _ ↦ by ext; simp) (fun _ _ ↦ by ext; simp)
  have hprefix : ∀ n (hn : n < d₁),
      ∑ s ∈ Finset.Iio (⟨n, hn⟩ : Fin d₁), K₁ s =
        ∑ s ∈ Finset.Iio (Fin.cast hd ⟨n, hn⟩), K₂ s := by
    intro n; induction n with
    | zero =>
      intro hn
      have hcast : Fin.cast hd (⟨0, hn⟩ : Fin d₁) = ⟨0, hd ▸ hn⟩ := by ext; rfl
      rw [hcast, finset_Iio_zero_nat hn, finset_Iio_zero_nat (hd ▸ hn),
        Finset.sum_empty, Finset.sum_empty]
    | succ n ih =>
      intro hn
      have hn' : n < d₁ := Nat.lt_of_succ_lt hn
      let r' : Fin d₁ := ⟨n, hn'⟩
      have hIio₁ : Finset.Iio (⟨n + 1, hn⟩ : Fin d₁) = Finset.Iio r' ∪ {r'} := by
        ext s; simp only [Finset.mem_Iio, Finset.mem_union, Finset.mem_singleton, Fin.lt_def,
          Fin.ext_iff, r']; omega
      have hIio₂ : Finset.Iio (Fin.cast hd ⟨n + 1, hn⟩) =
          Finset.Iio (Fin.cast hd r') ∪ {Fin.cast hd r'} := by
        ext s; simp only [Finset.mem_Iio, Finset.mem_union, Finset.mem_singleton, Fin.lt_def,
          Fin.ext_iff, Fin.val_cast, r']; omega
      have hpre' := ih hn'
      have hK' : K₁ r' = K₂ (Fin.cast hd r') := by
        rw [← hfib₁ r', ← hfib₂ (Fin.cast hd r'), ← hpre']; exact hfib_eq _
      rw [hIio₁, Finset.sum_union (Finset.disjoint_singleton_right.mpr (by simp)),
        Finset.sum_singleton, hIio₂, Finset.sum_union
        (Finset.disjoint_singleton_right.mpr (by simp)), Finset.sum_singleton, hpre', hK']
  refine ⟨hd, fun r ↦ ?_⟩
  rw [← hfib₁ r, ← hfib₂ (Fin.cast hd r), ← hprefix r.1 r.2]; exact hfib_eq _

/-- Fixed-dimension antisymmetry of `DefectivitySeqLe` for positive-entry sequences. -/
theorem defectivitySeqLe_antisymm_same_dim {d : ℕ} {K₁ K₂ : Fin d → ℕ}
    (hpos₁ : ∀ r, 0 < K₁ r) (hpos₂ : ∀ r, 0 < K₂ r)
    (h₁₂ : DefectivitySeqLe K₁ K₂) (h₂₁ : DefectivitySeqLe K₂ K₁) : K₁ = K₂ :=
  funext (defectivitySeqLe_antisymm_of_pos hpos₁ hpos₂ h₁₂ h₂₁).2

/-- Monotonicity of `compDefectiveBound` under `DefectivitySeqLe`: `K₁ ⪯ K₂` implies
`compDefectiveBound d₁ T K₁ p ≤ compDefectiveBound d₂ T K₂ p` for `0 ≤ p ≤ 1`. -/
theorem compDefectiveBound_le_of_defectivitySeqLe {d₁ d₂ T : ℕ} {K₁ : Fin d₁ → ℕ}
    {K₂ : Fin d₂ → ℕ} (hle : DefectivitySeqLe K₁ K₂) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    compDefectiveBound d₁ T K₁ p ≤ compDefectiveBound d₂ T K₂ p := by
  obtain ⟨hsum, hL⟩ := hle
  rw [compDefectiveBound_eq_sum_sortedStrictLowerCounts,
    compDefectiveBound_eq_sum_sortedStrictLowerCounts,
    ← (Fintype.sum_equiv (finCongr hsum) _ _ fun _ ↦ rfl)]
  exact Finset.sum_le_sum fun k _ ↦ compLevelTerm_mono T hp0 hp1 (hL k)

/-- Total COMP bound monotonicity under `DefectivitySeqLe`: `K₁ ⪯ K₂` implies
`compBound d₁ T N K₁ p ≤ compBound d₂ T N K₂ p` for `0 ≤ p ≤ 1`. -/
theorem compBound_le_of_defectivitySeqLe {d₁ d₂ T N : ℕ} {K₁ : Fin d₁ → ℕ} {K₂ : Fin d₂ → ℕ}
    (hle : DefectivitySeqLe K₁ K₂) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    compBound d₁ T N K₁ p ≤ compBound d₂ T N K₂ p := by
  rw [compBound_eq_add, compBound_eq_add]
  have hnondef : compNondefectiveTerm d₁ T N K₁ p = compNondefectiveTerm d₂ T N K₂ p := by
    simp only [compNondefectiveTerm_def, hle.1]
  rw [hnondef]
  exact add_le_add (compDefectiveBound_le_of_defectivitySeqLe hle hp0 hp1) le_rfl

/-- `sortedStrictLowerCounts` on the singleton sequence `![Ksum]` is identically `0`. -/
theorem sortedStrictLowerCounts_singleton (Ksum : ℕ) (k : Fin (∑ r, ![Ksum] r)) :
    sortedStrictLowerCounts ![Ksum] k = 0 := by
  have hsum : ∑ r : Fin 1, ![Ksum] r = Ksum := by simp
  have h0 : Finset.Iio (0 : Fin 1) = ∅ := finset_Iio_zero_nat Nat.one_pos
  refine (sortedStrictLowerCounts_eq_sum_Iio_of_mem ![Ksum] (r := 0) ?_ ?_).trans (by simp [h0])
  · simp [h0]
  · simp only [h0, Finset.sum_empty, zero_add, Matrix.cons_val_zero]
    exact lt_of_lt_of_eq k.isLt hsum

/-- `sortedStrictLowerCounts` on the all-ones sequence `fun _ : Fin Ksum ↦ 1` is `k.1`. -/
theorem sortedStrictLowerCounts_ones (Ksum : ℕ) (k : Fin (∑ _r : Fin Ksum, 1)) :
    sortedStrictLowerCounts (fun _ : Fin Ksum ↦ 1) k = k.1 := by
  let r₀ : Fin Ksum := Fin.cast (by simp) k
  have hpre : ∑ s ∈ Finset.Iio r₀, (fun _ : Fin Ksum ↦ 1) s = k.1 := by simp [Fin.card_Iio, r₀]
  exact (sortedStrictLowerCounts_eq_sum_Iio_of_mem _ (r := r₀) (by rw [hpre])
    (by rw [hpre]; omega)).trans hpre

/-- Minimality of the classical single-level sequence `![∑ r, K r]` under `DefectivitySeqLe`. -/
theorem singleton_defectivitySeqLe {d : ℕ} (K : Fin d → ℕ) : DefectivitySeqLe ![∑ r, K r] K :=
  ⟨by simp, fun k ↦ by rw [sortedStrictLowerCounts_singleton]; exact Nat.zero_le _⟩

/-- Maximality of the all-ones sequence `fun _ : Fin (∑ r, K r) ↦ 1` under `DefectivitySeqLe`. -/
theorem defectivitySeqLe_ones {d : ℕ} (K : Fin d → ℕ) :
    DefectivitySeqLe K (fun _ : Fin (∑ r, K r) ↦ 1) :=
  ⟨by simp, fun k ↦ by rw [sortedStrictLowerCounts_ones]; exact sortedStrictLowerCounts_le_self K k⟩

/-- Single-level minimality for `compDefectiveBound` among defectivity vectors of equal sum. -/
theorem compDefectiveBound_singleton_le {d T : ℕ} (K : Fin d → ℕ) {p : ℝ} (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) : compDefectiveBound 1 T ![∑ r, K r] p ≤ compDefectiveBound d T K p :=
  compDefectiveBound_le_of_defectivitySeqLe (singleton_defectivitySeqLe K) hp0 hp1

/-- Distinct-level `(1, ..., 1)` maximality for `compDefectiveBound` among defectivity vectors
of equal sum. -/
theorem compDefectiveBound_le_ones {d T : ℕ} (K : Fin d → ℕ) {p : ℝ} (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) :
    compDefectiveBound d T K p ≤ compDefectiveBound (∑ r, K r) T (fun _ ↦ 1) p :=
  compDefectiveBound_le_of_defectivitySeqLe (defectivitySeqLe_ones K) hp0 hp1

/-- Worked `K = 8` comparison witness: `![2, 2, 2, 2]` induces `![0, 0, 2, 2, 4, 4, 6, 6]`,
`fun _ : Fin 8 ↦ 1` induces `![0, 1, 2, 3, 4, 5, 6, 7]`, and
`DefectivitySeqLe ![2, 2, 2, 2] (fun _ : Fin 8 ↦ 1)` holds strictly. -/
theorem example_defectivitySeqLe_eight :
    let K₁ : Fin 4 → ℕ := ![2, 2, 2, 2]
    let K₂ : Fin 8 → ℕ := fun _ ↦ 1
    (∀ k : Fin (∑ r, K₁ r),
      sortedStrictLowerCounts K₁ k = (![0, 0, 2, 2, 4, 4, 6, 6] : Fin 8 → ℕ)
        (Fin.cast (by decide) k)) ∧
      (∀ k : Fin (∑ r, K₂ r),
        sortedStrictLowerCounts K₂ k = (![0, 1, 2, 3, 4, 5, 6, 7] : Fin 8 → ℕ)
          (Fin.cast (by decide) k)) ∧
      DefectivitySeqLe K₁ K₂ ∧ ¬ DefectivitySeqLe K₂ K₁ := by
  intro K₁ K₂
  refine ⟨fun k ↦ by fin_cases k <;> decide, fun k ↦ by fin_cases k <;> decide,
    ⟨by decide, fun k ↦ by fin_cases k <;> decide⟩, ?_⟩
  rintro ⟨hsum, hle⟩
  have h1 := hle ⟨1, by decide⟩
  rw [sortedStrictLowerCounts_ones] at h1
  have hcast : Fin.cast hsum ⟨1, by decide⟩ = (⟨1, by decide⟩ : Fin (∑ r, K₁ r)) := by ext; rfl
  rw [hcast] at h1
  exact absurd h1 (by decide)

/-! ### Non-vacuity benchmark witness -/

/-- Concrete joint non-vacuity witness on `d = 2`, `N = 5`, `K = ![1, 2]`, `T = 35`, `p = 1 / 3`,
`ν = 1`, `δ = 1`: all finite-sample hypotheses of `lem:COMP bound` and `thm:COMPtests` hold,
and `0 < decoderErrorProb (T := 35) hK p compEstimate ≤ compBound 2 35 5 K (p : ℝ) < 1`, while the
`thm:COMPtests` bound is also strictly less than `1`. -/
theorem compAnalysis_benchmark_witness :
    let K : Fin 2 → ℕ := ![1, 2]
    let hK : ∑ r, K r ≤ 5 := by decide
    let p : unitInterval := ⟨1 / 3, by norm_num⟩
    (p : ℝ) = (1 : ℝ) / (∑ r, K r : ℕ) ∧
      (1 + (1 : ℝ)) * (Real.exp 1 / 1) * (∑ r, K r : ℕ) * Real.log 5 ≤ (35 : ℕ) ∧
      0 < decoderErrorProb (T := 35) hK p compEstimate ∧
      decoderErrorProb (T := 35) hK p compEstimate ≤ compBound 2 35 5 K (p : ℝ) ∧
      compBound 2 35 5 K (p : ℝ) < 1 ∧
      decoderErrorProb (T := 35) hK p compEstimate ≤
        (5 : ℝ) * Real.exp (-(1 + 1) * (Real.exp 1 * (1 - 1 / (∑ r, K r : ℕ)) ^ (∑ r, K r)) *
          Real.log 5) ∧
      (5 : ℝ) * Real.exp (-(1 + 1) * (Real.exp 1 * (1 - 1 / (∑ r, K r : ℕ)) ^ (∑ r, K r)) *
        Real.log 5) < 1 := by
  intro K hK p
  have hKsum : ∑ r, K r = 3 := by decide
  have hKsum_r : ((∑ r, K r : ℕ) : ℝ) = 3 := by exact_mod_cast hKsum
  have hp_eq : (p : ℝ) = (1 : ℝ) / (∑ r, K r : ℕ) := by simp [p, hKsum]
  have hlog5 : Real.log 5 < 2 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    have hexp2 : (2.7182818283 : ℝ) ^ 2 < Real.exp 2 := by
      rw [show (2 : ℝ) = (2 : ℕ) • (1 : ℝ) by norm_num, Real.exp_nsmul]
      exact pow_lt_pow_left₀ Real.exp_one_gt_d9 (by norm_num) (by norm_num)
    linarith [show (5 : ℝ) < (2.7182818283 : ℝ) ^ 2 by norm_num]
  have hT_cond : (1 + (1 : ℝ)) * (Real.exp 1 / 1) * (∑ r, K r : ℕ) * Real.log 5 ≤ (35 : ℕ) := by
    rw [hKsum_r]
    have hexp1 : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have hlog5_nonneg : 0 ≤ Real.log 5 := Real.log_nonneg (by norm_num)
    nlinarith
  have hpos_err : 0 < decoderErrorProb (T := 35) hK p compEstimate := by
    let u₀ : Fin 5 → DefectivityLevel 2 :=
      ![(0 : DefectivityLevel 2), (1 : DefectivityLevel 2), (1 : DefectivityLevel 2), ⊤, ⊤]
    let x₀ : TestMatrix 35 5 := fun _ _ ↦ false
    have hne : compEstimate x₀ (testOutcome x₀ u₀) ≠ u₀ := fun heq ↦ by
      have h3 := congrFun heq 3
      rw [compEstimate_eq_itemMaxOutcome,
        itemMaxOutcome_of_not_tested (fun _ ↦ by simp [x₀])] at h3
      exact absurd h3 (by decide)
    have hpt_pos : 0 < (jointTestMeasure 35 hK p).real {(u₀, x₀)} := by
      rw [measureReal_def, jointTestMeasure_def, ← Set.singleton_prod_singleton, Measure.prod_prod,
        ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def,
        combinatorialPriorMeasure_real_singleton_of_mem hK (by decide),
        bernoulliDesignMeasure_real_singleton]
      refine mul_pos (inv_pos.mpr (Nat.cast_pos.mpr (Nat.deficientMultinomial_pos_of_le hK))) ?_
      exact Finset.prod_pos fun _ _ ↦ Finset.prod_pos fun _ _ ↦ by simp [x₀, p]; norm_num
    rw [decoderErrorProb_def]
    exact hpt_pos.trans_le (measureReal_mono (Set.singleton_subset_iff.mpr hne))
  have hcomp_lt : compBound 2 35 5 K (p : ℝ) < 1 := by
    rw [compBound_def, Fin.sum_univ_two, hKsum,
      show ∑ i ∈ Finset.Iio (0 : Fin 2), K i = 0 by decide,
      show ∑ i ∈ Finset.Iio (1 : Fin 2), K i = 1 by decide]
    simp only [K, p, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  have hthm_lt : (5 : ℝ) * Real.exp (-(1 + 1) * (Real.exp 1 *
      (1 - 1 / (∑ r, K r : ℕ)) ^ (∑ r, K r)) * Real.log 5) < 1 := by
    rw [hKsum]
    have hcoeff_gt : 1 < (1 + (1 : ℝ)) * (Real.exp 1 * (1 - 1 / (3 : ℝ)) ^ 3) := by
      have hexp_gt : (2.718 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
      nlinarith
    have hlog5_pos : 0 < Real.log 5 := Real.log_pos (by norm_num)
    have hexp_lt : Real.exp (-(1 + 1) * (Real.exp 1 * (1 - 1 / ((3 : ℕ) : ℝ)) ^ 3) * Real.log 5) <
        Real.exp (-Real.log 5) := Real.exp_lt_exp.mpr (by nlinarith)
    calc (5 : ℝ) * Real.exp (-(1 + 1) * (Real.exp 1 * (1 - 1 / ((3 : ℕ) : ℝ)) ^ 3) * Real.log 5)
        < 5 * Real.exp (-Real.log 5) := mul_lt_mul_of_pos_left hexp_lt (by norm_num)
      _ = 1 := by rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
  exact ⟨hp_eq, hT_cond, hpos_err, comp_decoderErrorProb_le_compBound hK p, hcomp_lt,
    comp_decoderErrorProb_le_of_test_bound (T := 35) hK 1 zero_lt_one
      (by rw [hKsum_r]; norm_num) hp_eq hT_cond, hthm_lt⟩

end

end Papers.arxiv_2309_07264
