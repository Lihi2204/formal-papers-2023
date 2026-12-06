module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexis Derumigny, Johannes Schmidt-Hieber,
   "Lower bounds for the trade-off between bias and mean absolute deviation", arXiv:2303.11706,
   https://arxiv.org/abs/2303.11706, DOI: https://doi.org/10.1016/j.spl.2024.110182. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Distributions.Bernoulli

/-!
# Finite-Space Reverse MAD Bounds and Conditional-Mean Reduction (`arXiv:2303.11706`)

Formalization of the second half of Section 3 (lines 495–501 and 537–550) of Alexis Derumigny and
Johannes Schmidt-Hieber, *Lower bounds for the trade-off between bias and mean absolute deviation*
(`main_StatsAndProbLetters.tex`):

1. **Finite-space reverse MAD bound (eq. `(7)`, lines 495–500 & 537)**: exact singleton-indicator
   MAD formula `2 * P.real {ω₀} * (1 - P.real {ω₀})`, disproof of the constant-`1` bound on `Bool`
   for observables with `∫ X ∂P ≠ ∫ X ∂Q`, the sharp repaired bound with constant `2` for arbitrary
   distinct probability measures on finite measurable spaces, and sharpness showing no constant
   `c < 2` suffices.
2. **Rao–Blackwell-type conditional-mean MAD reduction (lines 540–550)**: replacing `X` on a
   measurable event `A` where the conditional means under `P` and `Q` coincide preserves both
   expectations while not increasing either mean-centered MAD.

## Main declarations

* `finiteMaxRelRatio`, `finiteMaxRelRatio_def`, `finiteMaxRelRatio_nonneg`,
  `div_max_le_finiteMaxRelRatio`, `finiteMaxRelRatio_pos_of_ne`: maximum relative singleton
  density difference on finite measurable spaces.
* `integral_abs_indicator_singleton_sub`: exact MAD of a singleton indicator.
* `not_exists_bernoulli_mad_le_inv_finiteMaxRelRatio`: counterexample refuting constant `1` in
  eq. `(7)` when `∫ X ∂P ≠ ∫ X ∂Q`.
* `exists_mad_le_two_div_finiteMaxRelRatio`, `finiteMaxRelRatio_const_two_sharp`: sharp repaired
  reverse bound with constant `2`.
* `condMean_replacement_mad_le`: conditional-mean replacement MAD reduction.

## Source correspondence

* `main_StatsAndProbLetters.tex` (Section 3, lines 495–501 &
  537–550):
  * Line 537 singleton MAD: `integral_abs_indicator_singleton_sub`.
  * Eq. `(7)` (lines 495–500): `not_exists_bernoulli_mad_le_inv_finiteMaxRelRatio`,
    `exists_mad_le_two_div_finiteMaxRelRatio`, `finiteMaxRelRatio_const_two_sharp`.
  * Conditional-mean MAD reduction (lines 540–550): `condMean_replacement_mad_le`.

## Formalization Notes

* Section 3, eq. `(7)` (lines 495–500) and line 537 omit a factor of `2` in the singleton-indicator
  MAD (`2 p_j (1 - p_j)` vs `p_j (1 - p_j)`), falsifying constant `1` when requiring
  `E_P[X^*] ≠ E_Q[X^*]`; see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2303_11706

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

/-! ### Finite probability space reverse bound and sharpness -/

section FiniteSpaceBound

/-- Maximum pointwise relative density difference
$\max_\omega \frac{|P(\{\omega\}) - Q(\{\omega\})|}{\max(P(\{\omega\}), Q(\{\omega\}))}$ on a
finite measurable space (with `0 / 0 = 0`, and `0` on an empty space). -/
@[nolint defsWithUnderscore]
noncomputable def finiteMaxRelRatio {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω]
    (P Q : Measure Ω) : ℝ :=
  if h : (Finset.univ : Finset Ω).Nonempty then
    Finset.univ.sup' h fun ω ↦ |P.real {ω} - Q.real {ω}| / max (P.real {ω}) (Q.real {ω})
  else 0

/-- Definitional unfolding of `finiteMaxRelRatio`. -/
theorem finiteMaxRelRatio_def {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω] (P Q : Measure Ω) :
    finiteMaxRelRatio P Q =
      if h : (Finset.univ : Finset Ω).Nonempty then
        Finset.univ.sup' h fun ω ↦ |P.real {ω} - Q.real {ω}| / max (P.real {ω}) (Q.real {ω})
      else 0 := by rfl

/-- Nonnegativity of `finiteMaxRelRatio`. -/
theorem finiteMaxRelRatio_nonneg {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω] (P Q : Measure Ω) :
    0 ≤ finiteMaxRelRatio P Q := by
  rw [finiteMaxRelRatio_def]
  split_ifs with h
  · obtain ⟨ω₀, hω₀⟩ := h
    exact le_trans (div_nonneg (abs_nonneg _) (le_max_of_le_left measureReal_nonneg))
      (Finset.le_sup' (f := fun ω ↦ |P.real {ω} - Q.real {ω}| / max (P.real {ω}) (Q.real {ω}))
        hω₀)
  · exact le_rfl

/-- Each singleton relative density difference is bounded above by `finiteMaxRelRatio P Q`. -/
theorem div_max_le_finiteMaxRelRatio {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω]
    (P Q : Measure Ω) (ω : Ω) :
    |P.real {ω} - Q.real {ω}| / max (P.real {ω}) (Q.real {ω}) ≤ finiteMaxRelRatio P Q := by
  rw [finiteMaxRelRatio_def]
  split_ifs with h
  · exact Finset.le_sup'
      (f := fun ω' ↦ |P.real {ω'} - Q.real {ω'}| / max (P.real {ω'}) (Q.real {ω'}))
      (Finset.mem_univ ω)
  · exact absurd ⟨ω, Finset.mem_univ ω⟩ h

/-- Positivity of `finiteMaxRelRatio P Q` for distinct probability measures on a finite space. -/
theorem finiteMaxRelRatio_pos_of_ne {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] {P Q : Measure Ω}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hPQ : P ≠ Q) :
    0 < finiteMaxRelRatio P Q := by
  refine lt_of_le_of_ne (finiteMaxRelRatio_nonneg P Q) (fun h0 ↦ hPQ ?_)
  have h_sing : ∀ ω : Ω, P.real {ω} = Q.real {ω} := by
    intro ω
    have h_le : |P.real {ω} - Q.real {ω}| / max (P.real {ω}) (Q.real {ω}) ≤ 0 :=
      (div_max_le_finiteMaxRelRatio P Q ω).trans h0.symm.le
    rcases (le_max_of_le_left (measureReal_nonneg (μ := P) (s := {ω})) :
        0 ≤ max (P.real {ω}) (Q.real {ω})).eq_or_lt with hm0 | hm_pos
    · have hP0 : P.real {ω} = 0 :=
        le_antisymm ((le_max_left _ _).trans hm0.symm.le) measureReal_nonneg
      have hQ0 : Q.real {ω} = 0 :=
        le_antisymm ((le_max_right _ _).trans hm0.symm.le) measureReal_nonneg
      exact hP0.trans hQ0.symm
    · have h_abs0 : |P.real {ω} - Q.real {ω}| ≤ 0 := by
        rwa [div_le_iff₀ hm_pos, zero_mul] at h_le
      exact sub_eq_zero.1 (abs_nonpos_iff.1 h_abs0)
  ext s _
  rw [← Set.Finite.coe_toFinset (Set.toFinite s), ← sum_measure_singleton,
    ← sum_measure_singleton]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  rw [← ENNReal.ofReal_toReal (measure_ne_top P {ω}),
    ← ENNReal.ofReal_toReal (measure_ne_top Q {ω})]
  exact congrArg ENNReal.ofReal (h_sing ω)

/-- Exact singleton-indicator MAD formula on a probability space with measurable singletons:
`∫ ω, |Set.indicator {ω₀} (fun _ ↦ (1 : ℝ)) ω - P.real {ω₀}| ∂P =
  2 * P.real {ω₀} * (1 - P.real {ω₀})`. -/
theorem integral_abs_indicator_singleton_sub {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (P : Measure Ω) [IsProbabilityMeasure P] (ω₀ : Ω) :
    ∫ ω, |Set.indicator {ω₀} (fun _ ↦ (1 : ℝ)) ω - P.real {ω₀}| ∂P =
      2 * P.real {ω₀} * (1 - P.real {ω₀}) := by
  have h_sing : MeasurableSet ({ω₀} : Set Ω) := measurableSet_singleton ω₀
  have hp_nn : 0 ≤ P.real {ω₀} := measureReal_nonneg
  have hp_le : P.real {ω₀} ≤ 1 :=
    (measureReal_mono (subset_univ {ω₀})).trans_eq probReal_univ
  have hint : Integrable (fun ω ↦ |Set.indicator {ω₀} (fun _ ↦ (1 : ℝ)) ω - P.real {ω₀}|) P :=
    (((integrable_const (1 : ℝ)).indicator h_sing).sub (integrable_const (P.real {ω₀}))).abs
  rw [← integral_add_compl h_sing hint]
  have h1 : ∫ ω in {ω₀}, |Set.indicator {ω₀} (fun _ ↦ (1 : ℝ)) ω - P.real {ω₀}| ∂P =
      P.real {ω₀} * (1 - P.real {ω₀}) := by
    rw [setIntegral_congr_fun h_sing (g := fun _ ↦ 1 - P.real {ω₀}) fun ω hω ↦ by
      simp [mem_singleton_iff.1 hω, abs_of_nonneg (sub_nonneg.2 hp_le)]]
    rw [setIntegral_const, smul_eq_mul]
  have h2 : ∫ ω in ({ω₀} : Set Ω)ᶜ, |Set.indicator {ω₀} (fun _ ↦ (1 : ℝ)) ω - P.real {ω₀}| ∂P =
      (1 - P.real {ω₀}) * P.real {ω₀} := by
    rw [setIntegral_congr_fun h_sing.compl (g := fun _ ↦ P.real {ω₀}) fun ω hω ↦ by
      simp [Set.indicator_of_notMem hω, abs_of_nonneg hp_nn]]
    rw [setIntegral_const, probReal_compl_eq_one_sub h_sing, smul_eq_mul]
  rw [h1, h2]
  ring

private lemma bernoulliMeasure_true_real_singleton (p : unitInterval) :
    (bernoulliMeasure true false p).real {true} = (p : ℝ) :=
  bernoulliMeasure_real_apply_of_mem_of_notMem p (measurableSet_singleton true) rfl (by simp)

private lemma bernoulliMeasure_false_real_singleton (p : unitInterval) :
    (bernoulliMeasure true false p).real {false} = 1 - (p : ℝ) :=
  bernoulliMeasure_real_apply_of_notMem_of_mem p (measurableSet_singleton false) (by simp) rfl

private lemma finiteMaxRelRatio_bernoulli (p q : unitInterval) :
    finiteMaxRelRatio (bernoulliMeasure true false p) (bernoulliMeasure true false q) =
      max (|(p : ℝ) - q| / max (p : ℝ) (q : ℝ))
        (|(1 - (p : ℝ)) - (1 - (q : ℝ))| / max (1 - (p : ℝ)) (1 - (q : ℝ))) := by
  rw [finiteMaxRelRatio_def]
  split_ifs with h
  · have h_eq : (Finset.univ : Finset Bool) = insert true {false} := by decide
    have h_sup :
        (Finset.univ : Finset Bool).sup' h
            (fun ω ↦
              |(bernoulliMeasure true false p).real {ω} -
                  (bernoulliMeasure true false q).real {ω}| /
                max ((bernoulliMeasure true false p).real {ω})
                  ((bernoulliMeasure true false q).real {ω})) =
          max
            (|(bernoulliMeasure true false p).real {true} -
                (bernoulliMeasure true false q).real {true}| /
              max ((bernoulliMeasure true false p).real {true})
                ((bernoulliMeasure true false q).real {true}))
            (|(bernoulliMeasure true false p).real {false} -
                (bernoulliMeasure true false q).real {false}| /
              max ((bernoulliMeasure true false p).real {false})
                ((bernoulliMeasure true false q).real {false})) := by
      simp_rw [h_eq]
      rw [Finset.sup'_insert (Finset.singleton_nonempty false), Finset.sup'_singleton]
    rw [h_sup, bernoulliMeasure_true_real_singleton, bernoulliMeasure_true_real_singleton,
      bernoulliMeasure_false_real_singleton, bernoulliMeasure_false_real_singleton]
  · exact absurd ⟨true, Finset.mem_univ true⟩ h

private lemma bernoulli_mad_exact (p : unitInterval) (X : Bool → ℝ) :
    ∫ ω, X ω ∂(bernoulliMeasure true false p) = (p : ℝ) * X true + (1 - p : ℝ) * X false ∧
      ∫ ω, |X ω - ∫ ω', X ω' ∂(bernoulliMeasure true false p)| ∂(bernoulliMeasure true false p) =
        2 * (p : ℝ) * (1 - p : ℝ) * |X true - X false| := by
  have hmean :
      ∫ ω, X ω ∂(bernoulliMeasure true false p) = (p : ℝ) * X true + (1 - p : ℝ) * X false := by
    rw [integral_bernoulliMeasure]
    simp [smul_eq_mul]
  refine ⟨hmean, ?_⟩
  rw [integral_bernoulliMeasure]
  simp only [smul_eq_mul, hmean]
  have hp0 : 0 ≤ (p : ℝ) := unitInterval.nonneg p
  have hp1 : 0 ≤ 1 - (p : ℝ) := unitInterval.one_sub_nonneg p
  have ht :
      X true - ((p : ℝ) * X true + (1 - p : ℝ) * X false) =
        (1 - p : ℝ) * (X true - X false) := by ring
  have hf :
      X false - ((p : ℝ) * X true + (1 - p : ℝ) * X false) =
        -(p : ℝ) * (X true - X false) := by ring
  rw [ht, hf, abs_mul, abs_mul, abs_neg, abs_of_nonneg hp1, abs_of_nonneg hp0]
  ring

/-- **Disproof of constant `1` in the finite-space reverse MAD bound for non-constant
expectations**: on `Bool` with `P = bernoulliMeasure true false ⟨1/4, ...⟩` and
`Q = bernoulliMeasure true false ⟨1/3, ...⟩`, no random variable `X : Bool → ℝ` with
`∫ X ∂P ≠ ∫ X ∂Q` satisfies
`max (∫ |X - ∫ X ∂P| ∂P) (∫ |X - ∫ X ∂Q| ∂Q) ≤ (finiteMaxRelRatio P Q)⁻¹ * |∫ X ∂P - ∫ X ∂Q|`. -/
theorem not_exists_bernoulli_mad_le_inv_finiteMaxRelRatio :
    let P : Measure Bool := bernoulliMeasure true false ⟨1 / 4, by norm_num, by norm_num⟩
    let Q : Measure Bool := bernoulliMeasure true false ⟨1 / 3, by norm_num, by norm_num⟩
    ¬ ∃ X : Bool → ℝ, ∫ ω, X ω ∂P ≠ ∫ ω, X ω ∂Q ∧
      max (∫ ω, |X ω - ∫ ω', X ω' ∂P| ∂P) (∫ ω, |X ω - ∫ ω', X ω' ∂Q| ∂Q) ≤
        (finiteMaxRelRatio P Q)⁻¹ * |∫ ω, X ω ∂P - ∫ ω, X ω ∂Q| := by
  intro P Q ⟨X, hne, hle⟩
  let p : unitInterval := ⟨1 / 4, by norm_num, by norm_num⟩
  let q : unitInterval := ⟨1 / 3, by norm_num, by norm_num⟩
  have hratio : finiteMaxRelRatio P Q = 1 / 4 := by
    change finiteMaxRelRatio (bernoulliMeasure true false p) (bernoulliMeasure true false q) = 1 / 4
    rw [finiteMaxRelRatio_bernoulli]
    norm_num [p, q]
  obtain ⟨hmeanP, hmadP⟩ := bernoulli_mad_exact p X
  obtain ⟨hmeanQ, hmadQ⟩ := bernoulli_mad_exact q X
  have hdiff_ne : X true - X false ≠ 0 := by
    intro h0
    apply hne
    change ∫ ω, X ω ∂(bernoulliMeasure true false p) = ∫ ω, X ω ∂(bernoulliMeasure true false q)
    rw [hmeanP, hmeanQ]
    have htf : X true = X false := sub_eq_zero.1 h0
    rw [htf]; ring
  have hdiff_pos : 0 < |X true - X false| := abs_pos.2 hdiff_ne
  change max (∫ ω, |X ω - ∫ ω', X ω' ∂(bernoulliMeasure true false p)|
      ∂(bernoulliMeasure true false p))
    (∫ ω, |X ω - ∫ ω', X ω' ∂(bernoulliMeasure true false q)|
      ∂(bernoulliMeasure true false q)) ≤
    (finiteMaxRelRatio P Q)⁻¹ *
      |∫ ω, X ω ∂(bernoulliMeasure true false p) -
        ∫ ω, X ω ∂(bernoulliMeasure true false q)| at hle
  rw [hmadP, hmadQ, hratio, hmeanP, hmeanQ] at hle
  have h_sub_eq :
      ((p : ℝ) * X true + (1 - (p : ℝ)) * X false) -
          ((q : ℝ) * X true + (1 - (q : ℝ)) * X false) =
        ((p : ℝ) - q) * (X true - X false) := by
    ring
  rw [h_sub_eq, abs_mul] at hle
  norm_num [p, q] at hle
  linarith

/-- **Repaired finite-space reverse bound with constant `2`**: for any distinct probability
measures `P ≠ Q` on a finite measurable space with measurable singletons, there exists
`X : Ω → ℝ` with `∫ X ∂P ≠ ∫ X ∂Q` and
`max (∫ |X - ∫ X ∂P| ∂P) (∫ |X - ∫ X ∂Q| ∂Q) ≤ (2 / finiteMaxRelRatio P Q) * |∫ X ∂P - ∫ X ∂Q|`. -/
theorem exists_mad_le_two_div_finiteMaxRelRatio
    {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    {P Q : Measure Ω} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hPQ : P ≠ Q) :
    ∃ X : Ω → ℝ, ∫ ω, X ω ∂P ≠ ∫ ω, X ω ∂Q ∧
      max (∫ ω, |X ω - ∫ ω', X ω' ∂P| ∂P) (∫ ω, |X ω - ∫ ω', X ω' ∂Q| ∂Q) ≤
        (2 / finiteMaxRelRatio P Q) * |∫ ω, X ω ∂P - ∫ ω, X ω ∂Q| := by
  classical
  have hne_univ : (Finset.univ : Finset Ω).Nonempty := by
    by_contra h_empty
    rw [Finset.not_nonempty_iff_eq_empty] at h_empty
    have h_univ_empty : (Set.univ : Set Ω) = ∅ :=
      Set.eq_empty_iff_forall_notMem.2 fun ω _ ↦ by
        have hmem : ω ∈ (Finset.univ : Finset Ω) := Finset.mem_univ ω
        rw [h_empty] at hmem
        exact Finset.notMem_empty ω hmem
    have h1 : (1 : ℝ≥0∞) = 0 := by rw [← measure_univ (μ := P), h_univ_empty, measure_empty]
    exact one_ne_zero h1
  obtain ⟨ω₀, _, hω₀_eq⟩ := Finset.exists_mem_eq_sup' hne_univ
    (fun ω ↦ |P.real {ω} - Q.real {ω}| / max (P.real {ω}) (Q.real {ω}))
  have hratio_eq :
      finiteMaxRelRatio P Q = |P.real {ω₀} - Q.real {ω₀}| / max (P.real {ω₀}) (Q.real {ω₀}) := by
    rw [finiteMaxRelRatio_def]
    split_ifs
    exact hω₀_eq
  have hratio_pos : 0 < finiteMaxRelRatio P Q := finiteMaxRelRatio_pos_of_ne hPQ
  have hmax_pos : 0 < max (P.real {ω₀}) (Q.real {ω₀}) := by
    by_contra hnot
    have h0 : max (P.real {ω₀}) (Q.real {ω₀}) = 0 :=
      le_antisymm (not_lt.1 hnot) (le_max_of_le_left measureReal_nonneg)
    rw [hratio_eq, h0, div_zero] at hratio_pos
    exact lt_irrefl 0 hratio_pos
  have hpq_ne : P.real {ω₀} ≠ Q.real {ω₀} := by
    intro h_eq
    rw [hratio_eq, h_eq, sub_self, abs_zero, zero_div] at hratio_pos
    exact lt_irrefl 0 hratio_pos
  let X : Ω → ℝ := Set.indicator {ω₀} (fun _ ↦ 1)
  have hmean (μ : Measure Ω) [IsProbabilityMeasure μ] : ∫ ω, X ω ∂μ = μ.real {ω₀} := by
    rw [integral_fintype Integrable.of_finite,
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ ω₀)]
    have hzero : ∑ ω ∈ Finset.univ.erase ω₀, μ.real {ω} • X ω = 0 :=
      Finset.sum_eq_zero fun ω hω ↦ by simp [X, Finset.ne_of_mem_erase hω]
    rw [hzero, add_zero]
    simp [X, smul_eq_mul]
  have hmad (μ : Measure Ω) [IsProbabilityMeasure μ] :
      ∫ ω, |X ω - μ.real {ω₀}| ∂μ ≤ 2 * μ.real {ω₀} := by
    have h_ex := integral_abs_indicator_singleton_sub μ ω₀
    change ∫ ω, |Set.indicator {ω₀} (fun _ ↦ (1 : ℝ)) ω - μ.real {ω₀}| ∂μ ≤ 2 * μ.real {ω₀}
    rw [h_ex]
    have h1m : 1 - μ.real {ω₀} ≤ 1 := by linarith [measureReal_nonneg (μ := μ) (s := {ω₀})]
    nlinarith [measureReal_nonneg (μ := μ) (s := {ω₀})]
  refine ⟨X, ?_, ?_⟩
  · rw [hmean P, hmean Q]; exact hpq_ne
  · rw [hmean P, hmean Q, hratio_eq]
    have h_abs_ne : |P.real {ω₀} - Q.real {ω₀}| ≠ 0 := abs_ne_zero.2 (sub_ne_zero.2 hpq_ne)
    have h_rhs_eq :
        (2 / (|P.real {ω₀} - Q.real {ω₀}| / max (P.real {ω₀}) (Q.real {ω₀}))) *
            |P.real {ω₀} - Q.real {ω₀}| =
          2 * max (P.real {ω₀}) (Q.real {ω₀}) := by
      field_simp [h_abs_ne, hmax_pos.ne']
    rw [h_rhs_eq]
    exact max_le
      ((hmad P).trans (mul_le_mul_of_nonneg_left (le_max_left _ _) zero_le_two))
      ((hmad Q).trans (mul_le_mul_of_nonneg_left (le_max_right _ _) zero_le_two))

/-- **Sharpness of constant `2` in the finite-space reverse bound**: for every `c < 2`, there
exist distinct probability measures `P ≠ Q` on `Bool` such that every `X : Bool → ℝ` with
`∫ X ∂P ≠ ∫ X ∂Q` satisfies
`(c / finiteMaxRelRatio P Q) * |∫ X ∂P - ∫ X ∂Q| <
  max (∫ |X - ∫ X ∂P| ∂P) (∫ |X - ∫ X ∂Q| ∂Q)`. -/
theorem finiteMaxRelRatio_const_two_sharp {c : ℝ} (hc : c < 2) :
    ∃ P Q : Measure Bool, IsProbabilityMeasure P ∧ IsProbabilityMeasure Q ∧ P ≠ Q ∧
      ∀ X : Bool → ℝ, ∫ ω, X ω ∂P ≠ ∫ ω, X ω ∂Q →
        (c / finiteMaxRelRatio P Q) * |∫ ω, X ω ∂P - ∫ ω, X ω ∂Q| <
          max (∫ ω, |X ω - ∫ ω', X ω' ∂P| ∂P) (∫ ω, |X ω - ∫ ω', X ω' ∂Q| ∂Q) := by
  let qv : ℝ := min (1 / 4) ((2 - c) / 4)
  have hqv_pos : 0 < qv := lt_min (by norm_num) (by linarith)
  have hqv_le_quarter : qv ≤ 1 / 4 := min_le_left _ _
  have hqv_le_c : qv ≤ (2 - c) / 4 := min_le_right _ _
  have hqv_le_one : qv ≤ 1 := hqv_le_quarter.trans (by norm_num)
  let pv : ℝ := qv / 2
  have hpv_pos : 0 < pv := by dsimp [pv]; linarith
  have hpv_le_one : pv ≤ 1 := by dsimp [pv]; linarith
  let p : unitInterval := ⟨pv, hpv_pos.le, hpv_le_one⟩
  let q : unitInterval := ⟨qv, hqv_pos.le, hqv_le_one⟩
  let P : Measure Bool := bernoulliMeasure true false p
  let Q : Measure Bool := bernoulliMeasure true false q
  have hPQ_ne : P ≠ Q := by
    intro h_eq
    have h_true := congrArg (fun μ : Measure Bool ↦ μ.real {true}) h_eq
    simp only [P, Q, bernoulliMeasure_true_real_singleton] at h_true
    change pv = qv at h_true
    dsimp [pv] at h_true
    linarith
  have hratio_eq : finiteMaxRelRatio P Q = 1 / 2 := by
    change finiteMaxRelRatio (bernoulliMeasure true false p) (bernoulliMeasure true false q) = 1 / 2
    rw [finiteMaxRelRatio_bernoulli]
    have h1 : |(p : ℝ) - q| / max (p : ℝ) (q : ℝ) = 1 / 2 := by
      change |pv - qv| / max pv qv = 1 / 2
      rw [abs_of_neg (by dsimp [pv]; linarith), max_eq_right (by dsimp [pv]; linarith)]
      have hqv_ne : qv ≠ 0 := hqv_pos.ne'
      dsimp [pv]; field_simp [hqv_ne]; ring
    have h2 :
        |(1 - (p : ℝ)) - (1 - (q : ℝ))| / max (1 - (p : ℝ)) (1 - (q : ℝ)) ≤ 1 / 2 := by
      change |(1 - pv) - (1 - qv)| / max (1 - pv) (1 - qv) ≤ 1 / 2
      rw [show (1 - pv) - (1 - qv) = pv by dsimp [pv]; ring,
        abs_of_pos hpv_pos, max_eq_left (by dsimp [pv]; linarith)]
      rw [div_le_iff₀ (by dsimp [pv]; linarith)]
      dsimp [pv]; linarith
    rw [h1, max_eq_left h2]
  refine ⟨P, Q, inferInstance, inferInstance, hPQ_ne, fun X hXne ↦ ?_⟩
  obtain ⟨hmeanP, _⟩ := bernoulli_mad_exact p X
  obtain ⟨hmeanQ, hmadQ⟩ := bernoulli_mad_exact q X
  have hdiff_ne : X true - X false ≠ 0 := by
    intro h0
    apply hXne
    change ∫ ω, X ω ∂(bernoulliMeasure true false p) = ∫ ω, X ω ∂(bernoulliMeasure true false q)
    rw [hmeanP, hmeanQ, sub_eq_zero.1 h0]; ring
  have hdiff_pos : 0 < |X true - X false| := abs_pos.2 hdiff_ne
  have h_lhs_eq :
      (c / finiteMaxRelRatio P Q) * |∫ ω, X ω ∂P - ∫ ω, X ω ∂Q| =
        c * qv * |X true - X false| := by
    rw [hratio_eq]
    change (c / (1 / 2)) *
        |∫ ω, X ω ∂(bernoulliMeasure true false p) -
          ∫ ω, X ω ∂(bernoulliMeasure true false q)| =
      c * qv * |X true - X false|
    rw [hmeanP, hmeanQ]
    have h_sub :
        ((p : ℝ) * X true + (1 - (p : ℝ)) * X false) -
            ((q : ℝ) * X true + (1 - (q : ℝ)) * X false) =
          -(qv / 2) * (X true - X false) := by
      change (pv * X true + (1 - pv) * X false) - (qv * X true + (1 - qv) * X false) = _
      dsimp [pv]; ring
    rw [h_sub, abs_mul, abs_neg, abs_of_pos (by linarith)]
    ring
  have h_lt : c * qv * |X true - X false| < 2 * qv * (1 - qv) * |X true - X false| := by
    have h_coeff : c * qv < 2 * qv * (1 - qv) := by
      have hc_lt : c < 2 * (1 - qv) := by linarith
      nlinarith
    exact mul_lt_mul_of_pos_right h_coeff hdiff_pos
  have h_rhs_ge :
      2 * qv * (1 - qv) * |X true - X false| ≤
        max (∫ ω, |X ω - ∫ ω', X ω' ∂P| ∂P) (∫ ω, |X ω - ∫ ω', X ω' ∂Q| ∂Q) := by
    refine le_trans (le_of_eq ?_) (le_max_right _ _)
    exact hmadQ.symm
  exact (h_lhs_eq ▸ h_lt).trans_le h_rhs_ge

end FiniteSpaceBound

/-! ### Conditional-mean MAD reduction -/

section RaoBlackwellReduction

private lemma condMean_replacement_single_measure
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → ℝ} (hX : Integrable X μ) {A : Set ℝ} (hA : MeasurableSet A)
    (c : ℝ) (hc : ∫ ω in X ⁻¹' A, X ω ∂μ = μ.real (X ⁻¹' A) * c) :
    let X' : Ω → ℝ := fun ω ↦ by classical exact if X ω ∈ A then c else X ω
    Integrable X' μ ∧
      ∫ ω, X' ω ∂μ = ∫ ω, X ω ∂μ ∧
      ∫ ω, |X' ω - ∫ ω', X' ω' ∂μ| ∂μ ≤ ∫ ω, |X ω - ∫ ω', X ω' ∂μ| ∂μ := by
  classical
  let S : Set Ω := X ⁻¹' A
  have hS : NullMeasurableSet S μ :=
    hX.aestronglyMeasurable.aemeasurable.nullMeasurableSet_preimage hA
  let X' : Ω → ℝ := fun ω ↦ if X ω ∈ A then c else X ω
  have hX'_pw : X' = S.piecewise (fun _ ↦ c) X := by
    ext ω; simp only [X', S, Set.piecewise, mem_preimage]
  have hX'_ind : X' = S.indicator (fun _ ↦ c) + Sᶜ.indicator X := by
    rw [hX'_pw, Set.indicator_add_compl_eq_piecewise]
  have hX'_int1 : Integrable (S.indicator (fun _ ↦ c)) μ :=
    (integrable_const c).integrableOn.integrable_indicator₀ hS
  have hX'_int2 : Integrable (Sᶜ.indicator X) μ :=
    hX.integrableOn.integrable_indicator₀ hS.compl
  have hX'_int : Integrable X' μ := hX'_ind ▸ hX'_int1.add hX'_int2
  have h_mean : ∫ ω, X' ω ∂μ = ∫ ω, X ω ∂μ := by
    rw [← integral_add_compl₀ hS hX'_int, ← integral_add_compl₀ hS hX]
    have h1 : ∫ ω in S, X' ω ∂μ = ∫ ω in S, c ∂μ :=
      setIntegral_congr_fun₀ hS fun ω hω ↦ by simp [X', show X ω ∈ A from hω]
    have h2 : ∫ ω in Sᶜ, X' ω ∂μ = ∫ ω in Sᶜ, X ω ∂μ :=
      setIntegral_congr_fun₀ hS.compl fun ω hω ↦ by simp [X', show X ω ∉ A from hω]
    rw [h1, h2, setIntegral_const, smul_eq_mul, hc]
  refine ⟨hX'_int, h_mean, ?_⟩
  let m := ∫ ω, X ω ∂μ
  have hX'_sub_int : Integrable (fun ω ↦ |X' ω - m|) μ :=
    (hX'_int.sub (integrable_const m)).abs
  have hX_sub_int : Integrable (fun ω ↦ |X ω - m|) μ :=
    (hX.sub (integrable_const m)).abs
  change ∫ ω, |X' ω - ∫ ω', X' ω' ∂μ| ∂μ ≤ ∫ ω, |X ω - m| ∂μ
  rw [h_mean, ← integral_add_compl₀ hS hX'_sub_int, ← integral_add_compl₀ hS hX_sub_int]
  have hS'_eq : ∫ ω in S, |X' ω - m| ∂μ = ∫ ω in S, |c - m| ∂μ :=
    setIntegral_congr_fun₀ hS fun ω hω ↦ by simp [X', show X ω ∈ A from hω]
  have hSc'_eq : ∫ ω in Sᶜ, |X' ω - m| ∂μ = ∫ ω in Sᶜ, |X ω - m| ∂μ :=
    setIntegral_congr_fun₀ hS.compl fun ω hω ↦ by simp [X', show X ω ∉ A from hω]
  rw [hS'_eq, hSc'_eq]
  refine add_le_add ?_ le_rfl
  calc
    ∫ ω in S, |c - m| ∂μ = μ.real S * |c - m| := by rw [setIntegral_const, smul_eq_mul]
    _ = |μ.real S * (c - m)| := by
        rw [abs_mul, abs_of_nonneg (measureReal_nonneg (μ := μ) (s := S))]
    _ = |μ.real S * c - μ.real S * m| := by ring_nf
    _ = |∫ ω in S, X ω ∂μ - ∫ ω in S, m ∂μ| := by
        rw [hc, setIntegral_const, smul_eq_mul]
    _ = |∫ ω in S, (X ω - m) ∂μ| := by
        rw [← integral_sub hX.integrableOn (integrableOn_const)]
    _ ≤ ∫ ω in S, |X ω - m| ∂μ := abs_integral_le_integral_abs

/-- **Rao–Blackwell-type conditional-mean MAD reduction**: if `X` is integrable under both
probability measures `P` and `Q`, `A : Set ℝ` is measurable with positive probability under both
`P` and `Q`, and the conditional means of `X` given `X ∈ A` under `P` and `Q` agree, then
replacing `X` on `X ⁻¹' A` by that common conditional mean yields `X'` integrable under both
measures with identical expectations `∫ X' ∂P = ∫ X ∂P`, `∫ X' ∂Q = ∫ X ∂Q`, and no larger
mean-centered MADs under either `P` or `Q`. -/
theorem condMean_replacement_mad_le
    {Ω : Type*} [MeasurableSpace Ω] {P Q : Measure Ω}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {X : Ω → ℝ} (hXP : Integrable X P) (hXQ : Integrable X Q)
    {A : Set ℝ} (hA : MeasurableSet A)
    (hPA : 0 < P.real (X ⁻¹' A)) (hQA : 0 < Q.real (X ⁻¹' A))
    (hcond : (P.real (X ⁻¹' A))⁻¹ * ∫ ω in X ⁻¹' A, X ω ∂P =
      (Q.real (X ⁻¹' A))⁻¹ * ∫ ω in X ⁻¹' A, X ω ∂Q) :
    let c := (P.real (X ⁻¹' A))⁻¹ * ∫ ω in X ⁻¹' A, X ω ∂P
    let X' : Ω → ℝ := fun ω ↦ by classical exact if X ω ∈ A then c else X ω
    Integrable X' P ∧ Integrable X' Q ∧
      ∫ ω, X' ω ∂P = ∫ ω, X ω ∂P ∧ ∫ ω, X' ω ∂Q = ∫ ω, X ω ∂Q ∧
      ∫ ω, |X' ω - ∫ ω', X' ω' ∂P| ∂P ≤ ∫ ω, |X ω - ∫ ω', X ω' ∂P| ∂P ∧
      ∫ ω, |X' ω - ∫ ω', X' ω' ∂Q| ∂Q ≤ ∫ ω, |X ω - ∫ ω', X ω' ∂Q| ∂Q := by
  classical
  let c := (P.real (X ⁻¹' A))⁻¹ * ∫ ω in X ⁻¹' A, X ω ∂P
  have hcP : ∫ ω in X ⁻¹' A, X ω ∂P = P.real (X ⁻¹' A) * c := by
    dsimp [c]
    rw [← mul_assoc, mul_inv_cancel₀ hPA.ne', one_mul]
  have hcQ : ∫ ω in X ⁻¹' A, X ω ∂Q = Q.real (X ⁻¹' A) * c := by
    dsimp [c]
    rw [hcond, ← mul_assoc, mul_inv_cancel₀ hQA.ne', one_mul]
  obtain ⟨hP_int, hP_mean, hP_mad⟩ := condMean_replacement_single_measure hXP hA c hcP
  obtain ⟨hQ_int, hQ_mean, hQ_mad⟩ := condMean_replacement_single_measure hXQ hA c hcQ
  exact ⟨hP_int, hQ_int, hP_mean, hQ_mean, hP_mad, hQ_mad⟩

end RaoBlackwellReduction

end Papers.arxiv_2303_11706
