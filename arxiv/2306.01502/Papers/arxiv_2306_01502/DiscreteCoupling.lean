module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrius Grigutis, Arvydas Karbonskis, Jonas
   Šiaulys, "Ruin probability for renewal risk models with neutral net profit condition",
   arXiv:2306.01502, https://arxiv.org/abs/2306.01502, DOI:
   https://doi.org/10.15388/namc.2023.28.33507. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2306.01502/README.md.
-/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2306_01502.Defs
public import Papers.arxiv_2306_01502.DiscreteRecurrence

import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Probability.Independence.InfinitePi

/-!
# Coupled Perturbation and Homogeneous Discrete-Time Ruin (`c = 1, N = 1`)

This module constructs the downward coupling `(X^*, X)` for integer-valued claim sequences in
Section 3 of Grigutis, Karbonskis, and Šiaulys (*arXiv:2306.01502*), proves the stochastic
dominance inequalities `\label{P}` and `\label{ineq}`, derives the generating-function derivative
bounds for `φ(n)`, and establishes the homogeneous unit-premium case (`c = 1, N = 1`) of
Theorem 1 (`thm_discrete_unit`).

## Main declarations

* `Papers.«arxiv-2306.01502».coupledDiscretePairLaw`,
  `Papers.«arxiv-2306.01502».coupledDiscretePairLaw_properties`: coupled joint distribution of
  `(X^*, X)` on `ℕ × ℕ` transferring mass `ε / l` from `(l, l)` to `(0, l)`.
* `Papers.«arxiv-2306.01502».coupledDiscrete_sum_le_and_surv_le`: partial-sum dominance `\label{P}`
  and survival comparison `\label{ineq}` (`φ(u) ≤ φ^*_ε(u)`).
* `Papers.«arxiv-2306.01502».discreteSurvivalProb_unit_le_iteratedDeriv`: explicit upper bounds for
  `φ(0)`, `φ(1)`, and `φ(n)` via `iteratedDeriv n (fun s ↦ (pgfNat h^* s - s)⁻¹) 0`.
* `Papers.«arxiv-2306.01502».thm_discrete_unit`: homogeneous `c = 1, N = 1` case of Theorem 1.

## Source correspondence

* `sample.tex` (`arXiv:2306.01502`), Section 3 (`\label{P}`, `\label{ineq}`, lines 189–308).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal MeasureTheory Topology

namespace Papers.arxiv_2306_01502

/-! ### 1. Downward coupling `(X^*, X)` on `ℕ × ℕ` -/

section CouplingConstruction

private lemma exists_ge_two_and_pos_zero_of_unit_net_profit {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℕ} (hX : AEMeasurable X P)
    (hint : Integrable (fun ω ↦ (X ω : ℝ)) P) (hmean : ∫ ω, (X ω : ℝ) ∂P = 1)
    (hnondeg : P {ω | X ω = 1} < 1) :
    0 < discretePMF P X 0 ∧ ∃ l : ℕ, 2 ≤ l ∧ 0 < discretePMF P X l := by
  obtain ⟨hh_sum, hh_one⟩ := discretePMF_tsum hX
  obtain ⟨hkh_sum, hkh_eq⟩ := integral_nat_eq_tsum_mul_discretePMF hX hint
  have hh_nn : ∀ k, 0 ≤ discretePMF P X k := fun _ ↦ by
    rw [discretePMF_apply]
    exact measureReal_nonneg
  have hh1_lt : discretePMF P X 1 < 1 := by
    rw [discretePMF_apply, measureReal_def]
    exact (ENNReal.toReal_strict_mono ENNReal.one_ne_top hnondeg).trans_eq ENNReal.toReal_one
  have hl : ∃ l : ℕ, 2 ≤ l ∧ 0 < discretePMF P X l := by
    by_contra! hall
    have hzero : ∀ k ≥ 2, discretePMF P X k = 0 := fun k hk ↦
      le_antisymm (hall k hk) (hh_nn k)
    have hsum1 : ∑' k : ℕ, discretePMF P X k =
        discretePMF P X 0 + discretePMF P X 1 := by
      rw [tsum_eq_sum (s := {0, 1}) fun k hk ↦ ?_]
      · rw [Finset.sum_pair (by norm_num)]
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
        exact hzero k (by omega)
    have hkh1 : ∑' k : ℕ, (k : ℝ) * discretePMF P X k = discretePMF P X 1 := by
      rw [tsum_eq_sum (s := {1}) fun k hk ↦ ?_]
      · simp
      · simp only [Finset.mem_singleton] at hk
        rcases k with _ | _ | k
        · simp
        · exact (hk rfl).elim
        · rw [hzero (k + 1 + 1) (by omega), mul_zero]
    rw [← hkh_eq, hmean] at hkh1
    linarith
  obtain ⟨l, hl2, hhl_pos⟩ := hl
  have h0_pos : 0 < discretePMF P X 0 := by
    by_contra! hle0
    have h0_eq : discretePMF P X 0 = 0 := le_antisymm hle0 (hh_nn 0)
    have hlt_term : discretePMF P X l < (l : ℝ) * discretePMF P X l := by
      have hl_gt1 : (1 : ℝ) < (l : ℝ) := by exact_mod_cast (by omega : 1 < l)
      nlinarith
    have hle_all : ∀ k : ℕ, discretePMF P X k ≤ (k : ℝ) * discretePMF P X k := fun k ↦ by
      rcases k with _ | k
      · rw [h0_eq]; simp
      · have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
        exact le_mul_of_one_le_left (hh_nn _) hk1
    have hstrict := hh_sum.tsum_lt_tsum hle_all hlt_term hkh_sum
    rw [hh_one, ← hkh_eq, hmean] at hstrict
    exact lt_irrefl (1 : ℝ) hstrict
  exact ⟨h0_pos, l, hl2, hhl_pos⟩

private def bernBool (p : ℝ) : Measure Bool :=
  ENNReal.ofReal p • Measure.dirac true + ENNReal.ofReal (1 - p) • Measure.dirac false

private lemma isProbabilityMeasure_bernBool {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsProbabilityMeasure (bernBool p) := by
  refine ⟨?_⟩
  rw [bernBool, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, measure_univ,
    measure_univ, mul_one, mul_one, ← ENNReal.ofReal_add hp0 (sub_nonneg.mpr hp1),
    add_sub_cancel, ENNReal.ofReal_one]

/-- Joint law of the coupled pair `(X^*, X)` on `ℕ × ℕ` for the `c = 1, N = 1` construction:
taking `X` distributed as `μ` and independently flipping a coin with probability `ε / (l * μ{l})`
when `X = l` to shift mass `ε / l` from `(l, l)` to `(0, l)`. -/
def coupledDiscretePairLaw (μ : Measure ℕ) (l : ℕ) (ε : ℝ) : Measure (ℕ × ℕ) :=
  (μ.prod (ENNReal.ofReal (ε / ((l : ℝ) * μ.real {l})) • Measure.dirac true +
      ENNReal.ofReal (1 - ε / ((l : ℝ) * μ.real {l})) • Measure.dirac false)).map
    fun p : ℕ × Bool ↦ (if p.1 = l ∧ p.2 then 0 else p.1, p.1)

/-- Function-level unfolding of `coupledDiscretePairLaw`. -/
theorem coupledDiscretePairLaw_def (μ : Measure ℕ) (l : ℕ) (ε : ℝ) :
    coupledDiscretePairLaw μ l ε =
      (μ.prod (ENNReal.ofReal (ε / ((l : ℝ) * μ.real {l})) • Measure.dirac true +
          ENNReal.ofReal (1 - ε / ((l : ℝ) * μ.real {l})) • Measure.dirac false)).map
        fun p : ℕ × Bool ↦ (if p.1 = l ∧ p.2 then 0 else p.1, p.1) := (rfl)

private lemma measurable_coupledPairMap (l : ℕ) :
    Measurable fun p : ℕ × Bool ↦ (if p.1 = l ∧ p.2 then 0 else p.1, p.1) := by
  refine Measurable.prodMk ?_ measurable_fst
  have hdec : MeasurableSet {p : ℕ × Bool | p.1 = l ∧ p.2} := by
    rw [show {p : ℕ × Bool | p.1 = l ∧ p.2} = ({l} : Set ℕ) ×ˢ ({true} : Set Bool) by
      ext ⟨x, b⟩; simp]
    exact (measurableSet_singleton l).prod (measurableSet_singleton true)
  exact Measurable.ite hdec measurable_const measurable_fst

/-- Exact probability table and marginal distribution properties of `coupledDiscretePairLaw`. -/
theorem coupledDiscretePairLaw_properties {μ : Measure ℕ} [IsProbabilityMeasure μ]
    {l : ℕ} (hl : 2 ≤ l) (hhl : 0 < μ.real {l}) {ε : ℝ} (hε0 : 0 < ε)
    (hε1 : ε < (l : ℝ) * μ.real {l}) :
    let ν := coupledDiscretePairLaw μ l ε
    IsProbabilityMeasure ν ∧
      ν.map Prod.snd = μ ∧
      (∀ ω : ℕ × ℕ, ω ∈ {p : ℕ × ℕ | p.1 ≤ p.2} ∨ ν {ω} = 0) ∧
      ν {p : ℕ × ℕ | p.1 ≤ p.2} = 1 ∧
      ν.real {(0, l)} = ε / l ∧
      ν.real {(l, l)} = μ.real {l} - ε / l ∧
      (∀ k : ℕ, k ≠ l → ν.real {(k, k)} = μ.real {k}) ∧
      (∀ k m : ℕ, k ≠ m → (k, m) ≠ (0, l) → ν.real {(k, m)} = 0) ∧
      (ν.map Prod.fst).real {0} = μ.real {0} + ε / l ∧
      (ν.map Prod.fst).real {l} = μ.real {l} - ε / l ∧
      (∀ k : ℕ, k ≠ 0 → k ≠ l → (ν.map Prod.fst).real {k} = μ.real {k}) := by
  intro ν
  set q : ℝ := ε / ((l : ℝ) * μ.real {l})
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q ≤ 1 := (div_le_one (by positivity)).mpr hε1.le
  let _ : IsProbabilityMeasure (bernBool q) := isProbabilityMeasure_bernBool hq0 hq1
  have hν_eq : ν = (μ.prod (bernBool q)).map
      fun p : ℕ × Bool ↦ (if p.1 = l ∧ p.2 then 0 else p.1, p.1) :=
    coupledDiscretePairLaw_def μ l ε
  have hν_prob : IsProbabilityMeasure ν := by
    rw [hν_eq]
    exact (Measure.isProbabilityMeasure_map_iff (measurable_coupledPairMap l).aemeasurable).mpr
      inferInstance
  have h_snd : ν.map Prod.snd = μ := by
    rw [hν_eq, Measure.map_map measurable_snd (measurable_coupledPairMap l)]
    change (μ.prod (bernBool q)).map Prod.fst = μ
    rw [Measure.map_fst_prod, measure_univ, one_smul]
  have h_le_all : ∀ p : ℕ × Bool, (if p.1 = l ∧ p.2 then 0 else p.1) ≤ p.1 := fun p ↦ by
    split_ifs <;> omega
  have h_ae_le : ν {p : ℕ × ℕ | p.1 ≤ p.2} = 1 := by
    have hmeas : MeasurableSet {p : ℕ × ℕ | p.1 ≤ p.2} :=
      (Set.to_countable _).measurableSet
    rw [hν_eq, Measure.map_apply (measurable_coupledPairMap l) hmeas]
    have hpre : (fun p : ℕ × Bool ↦ (if p.1 = l ∧ p.2 then 0 else p.1, p.1)) ⁻¹'
        {p : ℕ × ℕ | p.1 ≤ p.2} = Set.univ := by
      ext p
      simp [h_le_all p]
    rw [hpre, measure_univ]
  have h_pt : ∀ k m : ℕ, ν.real {(k, m)} =
      if k = 0 ∧ m = l then ε / l
      else if k = l ∧ m = l then μ.real {l} - ε / l
      else if k = m ∧ k ≠ l then μ.real {k}
      else 0 := fun k m ↦ by
    rw [measureReal_def, hν_eq,
      Measure.map_apply (measurable_coupledPairMap l) (measurableSet_singleton _)]
    have hbern_t : (bernBool q).real {true} = q := by
      simp [bernBool, measureReal_def, ENNReal.toReal_ofReal hq0]
    have hbern_f : (bernBool q).real {false} = 1 - q := by
      simp [bernBool, measureReal_def, ENNReal.toReal_ofReal (sub_nonneg.mpr hq1)]
    have hl0 : l ≠ 0 := by omega
    have hl_ne : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hl0
    have hmul_q : μ.real {l} * q = ε / l := by
      dsimp only [q]
      field_simp [hl_ne, hhl.ne']
    have hmul_1q : μ.real {l} * (1 - q) = μ.real {l} - ε / l := by
      rw [mul_sub, mul_one, hmul_q]
    by_cases h0l : k = 0 ∧ m = l
    · obtain ⟨hk0, hml⟩ := h0l
      rw [hk0, hml]
      have hpre : (fun p : ℕ × Bool ↦ (if p.1 = l ∧ p.2 then 0 else p.1, p.1)) ⁻¹' {(0, l)} =
          ({l} : Set ℕ) ×ˢ ({true} : Set Bool) := by
        ext ⟨x, b⟩
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq, Set.mem_prod]
        constructor
        · rintro ⟨hx, rfl⟩
          have hb : b = true := by
            by_contra hb'
            simp [Bool.eq_false_iff.mpr hb'] at hx
            omega
          exact ⟨rfl, hb⟩
        · rintro ⟨rfl, rfl⟩
          simp
      rw [hpre, Measure.prod_prod, ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def,
        hbern_t, hmul_q]
      simp
    · by_cases hll : k = l ∧ m = l
      · obtain ⟨hkl, hml⟩ := hll
        rw [hkl, hml]
        have hpre : (fun p : ℕ × Bool ↦ (if p.1 = l ∧ p.2 then 0 else p.1, p.1)) ⁻¹' {(l, l)} =
            ({l} : Set ℕ) ×ˢ ({false} : Set Bool) := by
          ext ⟨x, b⟩
          simp only [Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq, Set.mem_prod]
          constructor
          · rintro ⟨hx, rfl⟩
            have hb : b = false := by
              by_contra hb'
              have hbt : b = true := Bool.eq_true_of_not_eq_false hb'
              simp [hbt] at hx
              omega
            exact ⟨rfl, hb⟩
          · rintro ⟨rfl, rfl⟩
            simp
        rw [hpre, Measure.prod_prod, ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def,
          hbern_f, hmul_1q]
        simp [hl0]
      · by_cases hkm : k = m ∧ k ≠ l
        · rcases hkm with ⟨rfl, hne⟩
          have hpre : (fun p : ℕ × Bool ↦ (if p.1 = l ∧ p.2 then 0 else p.1, p.1)) ⁻¹'
              {(k, k)} = ({k} : Set ℕ) ×ˢ Set.univ := by
            ext ⟨x, b⟩
            simp only [Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq, Set.mem_prod,
              Set.mem_univ, and_true]
            constructor
            · rintro ⟨_, rfl⟩; rfl
            · rintro rfl; simp [hne]
          rw [hpre, Measure.prod_prod, measure_univ, mul_one, ← measureReal_def]
          simp [hne]
        · have hpre : (fun p : ℕ × Bool ↦ (if p.1 = l ∧ p.2 then 0 else p.1, p.1)) ⁻¹'
              {(k, m)} = ∅ := by
            ext ⟨x, b⟩
            simp only [Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq,
              Set.mem_empty_iff_false, iff_false]
            rintro ⟨hx, rfl⟩
            by_cases hxb : x = l ∧ b = true
            · simp [hxb] at hx
              exact h0l ⟨hx.symm, hxb.1⟩
            · have hnot : ¬ (x = l ∧ b) := by simpa using hxb
              simp [hnot] at hx
              by_cases hxl : x = l
              · exact hll ⟨hx.symm.trans hxl, hxl⟩
              · exact hkm ⟨hx.symm, fun h ↦ hxl (hx.trans h)⟩
          rw [hpre, measure_empty, ENNReal.toReal_zero]
          simp [h0l, hll, hkm]
  have hfst_0 : (ν.map Prod.fst).real {0} = μ.real {0} + ε / l := by
    rw [measureReal_def, Measure.map_apply measurable_fst (measurableSet_singleton 0),
      show ν = (μ.prod (bernBool q)).map _ from coupledDiscretePairLaw_def μ l ε,
      Measure.map_apply (measurable_coupledPairMap l)
        (measurable_fst (measurableSet_singleton 0))]
    have hpre : (fun p : ℕ × Bool ↦ (if p.1 = l ∧ p.2 then 0 else p.1, p.1)) ⁻¹'
        (Prod.fst ⁻¹' {0}) =
        (({0} : Set ℕ) ×ˢ Set.univ) ∪ (({l} : Set ℕ) ×ˢ ({true} : Set Bool)) := by
      ext ⟨x, b⟩
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_union, Set.mem_prod,
        Set.mem_univ, and_true]
      by_cases hxb : x = l ∧ b = true
      · simp [hxb]
      · have hnot : ¬ (x = l ∧ b) := by simpa using hxb
        simp [hnot]
    have hdisj : Disjoint (({0} : Set ℕ) ×ˢ (Set.univ : Set Bool))
        (({l} : Set ℕ) ×ˢ ({true} : Set Bool)) := by
      refine Set.disjoint_left.mpr fun p h1 h2 ↦ ?_
      have : (0 : ℕ) = l := h1.1.symm.trans h2.1
      omega
    rw [hpre, measure_union hdisj ((measurableSet_singleton l).prod (measurableSet_singleton true)),
      ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), Measure.prod_prod,
      Measure.prod_prod, measure_univ, mul_one, ENNReal.toReal_mul, ← measureReal_def,
      ← measureReal_def, ← measureReal_def]
    have hbern_t : (bernBool q).real {true} = q := by
      simp [bernBool, measureReal_def, ENNReal.toReal_ofReal hq0]
    have hl_ne : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [hbern_t, show μ.real {l} * q = ε / l by dsimp only [q]; field_simp [hl_ne, hhl.ne']]
  have hfst_l : (ν.map Prod.fst).real {l} = μ.real {l} - ε / l := by
    rw [measureReal_def, Measure.map_apply measurable_fst (measurableSet_singleton l),
      show ν = (μ.prod (bernBool q)).map _ from coupledDiscretePairLaw_def μ l ε,
      Measure.map_apply (measurable_coupledPairMap l)
        (measurable_fst (measurableSet_singleton l))]
    have hpre : (fun p : ℕ × Bool ↦ (if p.1 = l ∧ p.2 then 0 else p.1, p.1)) ⁻¹'
        (Prod.fst ⁻¹' {l}) = ({l} : Set ℕ) ×ˢ ({false} : Set Bool) := by
      ext ⟨x, b⟩
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_prod]
      constructor
      · intro hx
        by_cases hxb : x = l ∧ b = true
        · simp [hxb] at hx
          omega
        · have hnot : ¬ (x = l ∧ b) := by simpa using hxb
          rw [ite_eq_right hnot] at hx
          have hbf : b = false := by
            by_contra hb'
            exact hxb ⟨hx, Bool.eq_true_of_not_eq_false hb'⟩
          exact ⟨hx, hbf⟩
      · rintro ⟨rfl, rfl⟩
        simp
    rw [hpre, Measure.prod_prod, ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def]
    have hbern_f : (bernBool q).real {false} = 1 - q := by
      simp [bernBool, measureReal_def, ENNReal.toReal_ofReal (sub_nonneg.mpr hq1)]
    have hl_ne : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [hbern_f, mul_sub, mul_one,
      show μ.real {l} * q = ε / l by dsimp only [q]; field_simp [hl_ne, hhl.ne']]
  have hfst_other : ∀ k : ℕ, k ≠ 0 → k ≠ l → (ν.map Prod.fst).real {k} = μ.real {k} := by
    intro k hk0 hkl
    rw [measureReal_def, Measure.map_apply measurable_fst (measurableSet_singleton k),
      show ν = (μ.prod (bernBool q)).map _ from coupledDiscretePairLaw_def μ l ε,
      Measure.map_apply (measurable_coupledPairMap l)
        (measurable_fst (measurableSet_singleton k))]
    have hpre : (fun p : ℕ × Bool ↦ (if p.1 = l ∧ p.2 then 0 else p.1, p.1)) ⁻¹'
        (Prod.fst ⁻¹' {k}) = ({k} : Set ℕ) ×ˢ Set.univ := by
      ext ⟨x, b⟩
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_prod, Set.mem_univ, and_true]
      by_cases hxb : x = l ∧ b = true
      · simp [hxb, hk0.symm, hkl.symm]
      · have hnot : ¬ (x = l ∧ b) := by simpa using hxb
        simp [hnot]
    rw [hpre, Measure.prod_prod, measure_univ, mul_one, ← measureReal_def]
  refine ⟨hν_prob, h_snd, fun ω ↦ by
      by_cases hle : ω.1 ≤ ω.2
      · exact Or.inl hle
      · right
        have h0 := h_pt ω.1 ω.2
        have hn0 : ¬ (ω.1 = 0 ∧ ω.2 = l) := by rintro ⟨h1, h2⟩; omega
        have hnl : ¬ (ω.1 = l ∧ ω.2 = l) := by rintro ⟨h1, h2⟩; omega
        have hnm : ¬ (ω.1 = ω.2 ∧ ω.1 ≠ l) := by rintro ⟨h1, _⟩; omega
        simp only [hn0, ↓reduceIte, hnl, hnm] at h0
        exact (measureReal_eq_zero_iff (measure_ne_top ν _)).mp h0,
    h_ae_le,
    by simpa using h_pt 0 l,
    by simpa [show l ≠ 0 by omega] using h_pt l l,
    fun k hk ↦ by
      have h1 : ¬ (k = 0 ∧ k = l) := fun h ↦ hk h.2
      have h2 : ¬ (k = l ∧ k = l) := fun h ↦ hk h.1
      simpa [h1, h2, hk] using h_pt k k,
    fun k m hkm h0l ↦ by
      have h0l' : ¬ (k = 0 ∧ m = l) := fun h ↦ h0l (Prod.ext h.1 h.2)
      have hll' : ¬ (k = l ∧ m = l) := fun h ↦ hkm (h.1.trans h.2.symm)
      have hkm' : ¬ (k = m ∧ k ≠ l) := fun h ↦ hkm h.1
      simpa [h0l', hll', hkm'] using h_pt k m,
    hfst_0, hfst_l, hfst_other⟩

/-- **Inequalities `\label{P}` and `\label{ineq}`** on the canonical coupled product space:
for all `n : ℕ`, `∑_{k<n} X^*_k ≤ ∑_{k<n} X_k` holds with probability `1`, and for all `u : ℕ`,
`φ(u) ≤ φ^*_ε(u)`. -/
theorem coupledDiscrete_sum_le_and_surv_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℕ}
    (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    {l : ℕ} (hl : 2 ≤ l) (hhl : 0 < discretePMF P (X 0) l)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < (l : ℝ) * discretePMF P (X 0) l) :
    let X' : ℕ → Ω → ℕ := fun i ↦ (hident i).aemeasurable_fst.mk (X i)
    let μ := P.map (X' 0)
    let Q := Measure.infinitePi fun _ : ℕ ↦ coupledDiscretePairLaw μ l ε
    let Xstar : ℕ → (ℕ → ℕ × ℕ) → ℕ := fun i w ↦ (w i).1
    let Xcopy : ℕ → (ℕ → ℕ × ℕ) → ℕ := fun i w ↦ (w i).2
    (∀ n : ℕ, Q.real {w | ∑ k ∈ Finset.range n, Xstar k w ≤ ∑ k ∈ Finset.range n, Xcopy k w} = 1) ∧
      ∀ u : ℕ, discreteSurvivalProb P u 1 X ≤ discreteSurvivalProb Q u 1 Xstar := by
  intro X' μ Q Xstar Xcopy
  have hX_meas : ∀ i, Measurable (X' i) := fun i ↦ (hident i).aemeasurable_fst.measurable_mk
  have hX_ae : ∀ i, X i =ᵐ[P] X' i := fun i ↦ (hident i).aemeasurable_fst.ae_eq_mk
  let _ : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff (hX_meas 0).aemeasurable).mpr inferInstance
  have hpmf_eq : discretePMF P (X 0) l = μ.real {l} := by
    have hset : ({ω | X 0 ω = l} : Set Ω) =ᵐ[P] {ω | X' 0 ω = l} := by
      filter_upwards [hX_ae 0] with ω hω
      simp [hω]
    rw [discretePMF_apply, measureReal_congr hset, measureReal_def, measureReal_def,
      Measure.map_apply (hX_meas 0) (measurableSet_singleton l)]
    rfl
  rw [hpmf_eq] at hhl hε1
  obtain ⟨hν_prob, h_snd, _, h_ae_le, _⟩ :=
    coupledDiscretePairLaw_properties hl hhl hε0 hε1
  have h_ae_coord : ∀ k : ℕ, Q {w | Xstar k w ≤ Xcopy k w} = 1 := fun k ↦ by
    have hset : {w : ℕ → ℕ × ℕ | Xstar k w ≤ Xcopy k w} =
        (fun w : ℕ → ℕ × ℕ ↦ w k) ⁻¹' {p : ℕ × ℕ | p.1 ≤ p.2} := rfl
    rw [hset, ← Measure.map_apply (measurable_pi_apply k) ((Set.to_countable _).measurableSet),
      Measure.infinitePi_map_eval _ k]
    exact h_ae_le
  have h_all : ∀ k : ℕ, ∀ᵐ w ∂Q, Xstar k w ≤ Xcopy k w := fun k ↦ by
    have hm_k : MeasurableSet {w : ℕ → ℕ × ℕ | Xstar k w ≤ Xcopy k w} := by
      rw [show {w : ℕ → ℕ × ℕ | Xstar k w ≤ Xcopy k w} =
          (fun w : ℕ → ℕ × ℕ ↦ w k) ⁻¹' {p : ℕ × ℕ | p.1 ≤ p.2} from rfl]
      exact (measurable_pi_apply k) ((Set.to_countable _).measurableSet)
    rw [ae_iff]
    exact (prob_compl_eq_zero_iff hm_k).mpr (h_ae_coord k)
  have h_sum_ae : ∀ n : ℕ,
      Q {w | ∑ k ∈ Finset.range n, Xstar k w ≤ ∑ k ∈ Finset.range n, Xcopy k w} = 1 := by
    intro n
    have h_n : ∀ᵐ w ∂Q, ∑ k ∈ Finset.range n, Xstar k w ≤ ∑ k ∈ Finset.range n, Xcopy k w := by
      filter_upwards [ae_all_iff.mpr h_all] with w hw
      exact Finset.sum_le_sum fun k _ ↦ hw k
    have hm_sum : MeasurableSet
        {w : ℕ → ℕ × ℕ | ∑ k ∈ Finset.range n, Xstar k w ≤ ∑ k ∈ Finset.range n, Xcopy k w} := by
      have hpair : Measurable fun w : ℕ → ℕ × ℕ ↦
          (∑ k ∈ Finset.range n, Xstar k w, ∑ k ∈ Finset.range n, Xcopy k w) :=
        (Finset.measurable_sum _ fun k _ ↦ measurable_fst.comp (measurable_pi_apply k)).prodMk
          (Finset.measurable_sum _ fun k _ ↦ measurable_snd.comp (measurable_pi_apply k))
      exact hpair ((Set.to_countable {p : ℕ × ℕ | p.1 ≤ p.2}).measurableSet)
    refine (prob_compl_eq_zero_iff hm_sum).mp ?_
    exact ae_iff.mp h_n
  refine ⟨fun n ↦ by rw [measureReal_def, h_sum_ae n, ENNReal.toReal_one], fun u ↦ ?_⟩
  have hindep' : iIndepFun X' P := hindep.congr hX_ae
  have hident' : ∀ i, IdentDistrib (X' i) (X' 0) P P := fun i ↦
    ((hident i).aemeasurable_fst.identDistrib_mk.symm.trans (hident i)).trans
      (hident 0).aemeasurable_fst.identDistrib_mk
  have hsurv_eq : discreteSurvivalProb P u 1 X = discreteSurvivalProb P u 1 X' := by
    rw [discreteSurvivalProb_def, discreteSurvivalProb_def]
    refine measureReal_congr ?_
    filter_upwards [ae_all_iff.mpr hX_ae] with ω hω
    simp only [supDiscreteGain_le_int_iff]
    exact forall₂_congr fun k _ ↦ by
      have hs : ∑ i ∈ Finset.range k, ((X i ω : ℤ) - ((1 : ℕ) : ℤ)) =
          ∑ i ∈ Finset.range k, ((X' i ω : ℤ) - ((1 : ℕ) : ℤ)) :=
        Finset.sum_congr rfl fun i _ ↦ by rw [hω i]
      rw [hs]
  have hXcopy_surv : discreteSurvivalProb P u 1 X' = discreteSurvivalProb Q u 1 Xcopy := by
    have h1 : P.map (fun ω i ↦ X' i ω) = Measure.infinitePi fun _ : ℕ ↦ μ := by
      rw [hindep'.map_fun_eq_infinitePi_map hX_meas]
      exact congrArg Measure.infinitePi (funext fun i ↦ (hident' i).map_eq)
    have h2 : Q.map (fun w i ↦ Xcopy i w) = Measure.infinitePi fun _ : ℕ ↦ μ := by
      rw [Measure.infinitePi_map_pi _ fun _ ↦ measurable_snd]
      exact congrArg Measure.infinitePi (funext fun _ ↦ h_snd)
    let S : Set (ℕ → ℕ) :=
      {w : ℕ → ℕ | supDiscreteGain 1 (fun i (v : ℕ → ℕ) ↦ v i) w ≤ (((u : ℤ) : ℝ) : EReal)}
    have hS : MeasurableSet S := measurableSet_supDiscreteGain_le
    rw [discreteSurvivalProb_def, discreteSurvivalProb_def, measureReal_def, measureReal_def]
    have hpre1 : (fun ω i ↦ X' i ω) ⁻¹' S =
        {ω | supDiscreteGain 1 X' ω ≤ (((u : ℤ) : ℝ) : EReal)} := by
      ext ω
      simp only [S, Set.mem_preimage, Set.mem_ofPred_eq, supDiscreteGain_le_int_iff]
    have hpre2 : (fun w i ↦ Xcopy i w) ⁻¹' S =
        {w | supDiscreteGain 1 Xcopy w ≤ (((u : ℤ) : ℝ) : EReal)} := by
      ext w
      simp only [S, Set.mem_preimage, Set.mem_ofPred_eq, supDiscreteGain_le_int_iff]
    have hXcopy_pi : Measurable (fun w i ↦ Xcopy i w) :=
      measurable_pi_iff.mpr fun i ↦ measurable_snd.comp (measurable_pi_apply i)
    rw [← hpre1, ← hpre2, ← Measure.map_apply (measurable_pi_iff.mpr hX_meas) hS,
      ← Measure.map_apply hXcopy_pi hS, h1, h2]
  rw [hsurv_eq, hXcopy_surv, discreteSurvivalProb_def, discreteSurvivalProb_def]
  have hae_sub : ∀ᵐ w ∂Q, w ∈ {w | supDiscreteGain 1 Xcopy w ≤ (((u : ℤ) : ℝ) : EReal)} →
      w ∈ {w | supDiscreteGain 1 Xstar w ≤ (((u : ℤ) : ℝ) : EReal)} := by
    filter_upwards [ae_all_iff.mpr h_all] with w hw hcopy
    simp only [supDiscreteGain_le_int_iff] at hcopy ⊢
    intro k hk
    have hsum_le : ∑ i ∈ Finset.range k, ((Xstar i w : ℤ) - 1) ≤
        ∑ i ∈ Finset.range k, ((Xcopy i w : ℤ) - 1) :=
      Finset.sum_le_sum fun i _ ↦ by linarith [Int.ofNat_le.mpr (hw i)]
    exact hsum_le.trans (hcopy k hk)
  rw [measureReal_def, measureReal_def]
  exact ENNReal.toReal_mono (measure_ne_top Q _) (measure_mono_ae hae_sub)

end CouplingConstruction

/-! ### 2. Generating-function derivative bounds and homogeneous Theorem 1 (`c = 1, N = 1`) -/

section HomogeneousUnitTheorem

/-- Generating-function derivative bounds (`sample.tex`, Section 3, lines 285–293):
for `2 ≤ l` with `h_l > 0` and `0 < ε < l * h_l`, the coupled survival probabilities bound `φ(n)`
for `n = 0`, `n = 1`, and all `n : ℕ`. -/
theorem discreteSurvivalProb_unit_le_iteratedDeriv {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℕ}
    (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (h_net : ∫ ω, (X 0 ω : ℝ) ∂P = 1) {l : ℕ} (hl : 2 ≤ l) (hhl : 0 < discretePMF P (X 0) l)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < (l : ℝ) * discretePMF P (X 0) l) :
    let X' : ℕ → Ω → ℕ := fun i ↦ (hident i).aemeasurable_fst.mk (X i)
    let μ := P.map (X' 0)
    let Q := Measure.infinitePi fun _ : ℕ ↦ coupledDiscretePairLaw μ l ε
    let Xstar : ℕ → (ℕ → ℕ × ℕ) → ℕ := fun i w ↦ (w i).1
    let h := discretePMF P (X 0)
    let hstar := discretePMF Q (Xstar 0)
    (0 ≤ discreteSurvivalProb P 0 1 X ∧
        discreteSurvivalProb P 0 1 X ≤ ε / hstar 0 ∧
        hstar 0 = h 0 + ε / l) ∧
      (0 ≤ discreteSurvivalProb P 1 1 X ∧
        discreteSurvivalProb P 1 1 X ≤ ε * (1 - h 1) / (h 0 + ε / l) ^ 2) ∧
      (∀ n : ℕ,
        0 ≤ discreteSurvivalProb P n 1 X ∧
        discreteSurvivalProb P n 1 X ≤
          (ε / (n.factorial : ℝ)) *
            (iteratedDeriv n (fun s : ℂ ↦ (pgfNat hstar s - s)⁻¹) 0).re ∧
        Tendsto (fun s : ℂ ↦
            (ε / (n.factorial : ℝ)) *
              (iteratedDeriv n (fun s : ℂ ↦ (pgfNat hstar s - s)⁻¹) s).re)
          (𝓝 0) (𝓝 ((ε / (n.factorial : ℝ)) *
            (iteratedDeriv n (fun s : ℂ ↦ (pgfNat hstar s - s)⁻¹) 0).re))) := by
  intro X' μ Q Xstar h hstar
  have hX_meas : ∀ i, Measurable (X' i) := fun i ↦ (hident i).aemeasurable_fst.measurable_mk
  have hX_ae : ∀ i, X i =ᵐ[P] X' i := fun i ↦ (hident i).aemeasurable_fst.ae_eq_mk
  let _ : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff (hX_meas 0).aemeasurable).mpr inferInstance
  have hpmf_μ : ∀ k, h k = μ.real {k} := fun k ↦ by
    have hset : ({ω | X 0 ω = k} : Set Ω) =ᵐ[P] {ω | X' 0 ω = k} := by
      filter_upwards [hX_ae 0] with ω hω
      simp [hω]
    dsimp only [h]
    rw [discretePMF_apply, measureReal_congr hset, measureReal_def, measureReal_def,
      Measure.map_apply (hX_meas 0) (measurableSet_singleton k)]
    rfl
  have hhl_μ : 0 < μ.real {l} := by change 0 < h l at hhl; rwa [hpmf_μ l] at hhl
  have hε1_μ : ε < (l : ℝ) * μ.real {l} := by
    change ε < (l : ℝ) * h l at hε1; rwa [hpmf_μ l] at hε1
  obtain ⟨_, hsurv_le⟩ :=
    coupledDiscrete_sum_le_and_surv_le hindep hident hl hhl hε0 hε1
  obtain ⟨hν_prob, h_snd, _, h_ae_le, _, _, _, _, hfst_0, hfst_l, hfst_other⟩ :=
    coupledDiscretePairLaw_properties hl hhl_μ hε0 hε1_μ
  have hXs_meas : ∀ i, Measurable (Xstar i) := fun i ↦
    measurable_fst.comp (measurable_pi_apply i)
  have hXs_indep : iIndepFun Xstar Q :=
    iIndepFun_infinitePi (X := fun _ (p : ℕ × ℕ) ↦ p.1) (fun _ ↦ measurable_fst)
  have hXs_ident : ∀ i, IdentDistrib (Xstar i) (Xstar 0) Q Q := fun i ↦ by
    refine ⟨(hXs_meas i).aemeasurable, (hXs_meas 0).aemeasurable, ?_⟩
    change Q.map (Prod.fst ∘ fun w : ℕ → ℕ × ℕ ↦ w i) =
      Q.map (Prod.fst ∘ fun w : ℕ → ℕ × ℕ ↦ w 0)
    rw [← Measure.map_map measurable_fst (measurable_pi_apply i),
      ← Measure.map_map measurable_fst (measurable_pi_apply 0),
      Measure.infinitePi_map_eval _ i, Measure.infinitePi_map_eval _ 0]
  have hXs_law0 : Q.map (Xstar 0) = (coupledDiscretePairLaw μ l ε).map Prod.fst := by
    change Q.map (Prod.fst ∘ fun w : ℕ → ℕ × ℕ ↦ w 0) = _
    rw [← Measure.map_map measurable_fst (measurable_pi_apply 0),
      Measure.infinitePi_map_eval _ 0]
  have hpmf_star : ∀ k : ℕ,
      hstar k = ((coupledDiscretePairLaw μ l ε).map Prod.fst).real {k} := fun k ↦ by
    dsimp only [hstar]
    rw [discretePMF_apply, measureReal_def, measureReal_def, ← hXs_law0,
      Measure.map_apply (hXs_meas 0) (measurableSet_singleton k)]
    rfl
  have hint_X0 : Integrable (fun ω ↦ (X 0 ω : ℝ)) P :=
    Integrable.of_integral_ne_zero (by rw [h_net]; exact one_ne_zero)
  have hint_Xs0 : Integrable (fun w ↦ (Xstar 0 w : ℝ)) Q := by
    have hint_μ : Integrable (fun x : ℕ ↦ (x : ℝ)) μ := by
      have hmap := integrable_map_measure (μ := P) (f := X' 0) (g := (Nat.cast : ℕ → ℝ))
        (measurable_of_countable _).aestronglyMeasurable (hX_meas 0).aemeasurable
      exact hmap.mpr (hint_X0.congr (by filter_upwards [hX_ae 0] with ω hω; simp [hω]))
    have hlaw2 : Q.map (fun w ↦ (w 0).2) = μ := by
      change Q.map (Prod.snd ∘ fun w : ℕ → ℕ × ℕ ↦ w 0) = μ
      rw [← Measure.map_map measurable_snd (measurable_pi_apply 0),
        Measure.infinitePi_map_eval _ 0]
      exact h_snd
    have hsub_int : Integrable (fun w ↦ ((w 0).2 : ℝ)) Q := by
      have hmap := integrable_map_measure (μ := Q) (f := fun w ↦ (w 0).2)
        (g := (Nat.cast : ℕ → ℝ)) (measurable_of_countable _).aestronglyMeasurable
        (measurable_snd.comp (measurable_pi_apply 0)).aemeasurable
      refine hmap.mp ?_
      rwa [hlaw2]
    refine hsub_int.mono ((measurable_of_countable (Nat.cast : ℕ → ℝ)).comp
      (hXs_meas 0)).aestronglyMeasurable ?_
    have h_ae0 : ∀ᵐ w ∂Q, Xstar 0 w ≤ (w 0).2 := by
      have hm0_meas : MeasurableSet {w : ℕ → ℕ × ℕ | Xstar 0 w ≤ (w 0).2} := by
        rw [show {w : ℕ → ℕ × ℕ | Xstar 0 w ≤ (w 0).2} =
            (fun w : ℕ → ℕ × ℕ ↦ w 0) ⁻¹' {p : ℕ × ℕ | p.1 ≤ p.2} from rfl]
        exact (measurable_pi_apply 0) ((Set.to_countable _).measurableSet)
      have hm0 : Q {w | Xstar 0 w ≤ (w 0).2} = 1 := by
        rw [show {w : ℕ → ℕ × ℕ | Xstar 0 w ≤ (w 0).2} =
            (fun w : ℕ → ℕ × ℕ ↦ w 0) ⁻¹' {p : ℕ × ℕ | p.1 ≤ p.2} from rfl,
          ← Measure.map_apply (measurable_pi_apply 0) ((Set.to_countable _).measurableSet),
          Measure.infinitePi_map_eval _ 0]
        exact h_ae_le
      rw [ae_iff]
      exact (prob_compl_eq_zero_iff hm0_meas).mpr hm0
    filter_upwards [h_ae0] with w hw
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
    exact Nat.cast_le.mpr hw
  have hmean_star : ∫ w, (Xstar 0 w : ℝ) ∂Q = 1 - ε := by
    obtain ⟨_, h_eq_Xs⟩ :=
      integral_nat_eq_tsum_mul_discretePMF (hXs_meas 0).aemeasurable hint_Xs0
    obtain ⟨hsum_X0, h_eq_X0⟩ :=
      integral_nat_eq_tsum_mul_discretePMF (hident 0).aemeasurable_fst hint_X0
    have hterm_eq : ∀ k : ℕ, (k : ℝ) * hstar k =
        (k : ℝ) * h k - if k = l then ε else 0 := fun k ↦ by
      rw [hpmf_star k]
      rcases eq_or_ne k 0 with rfl | hk0
      · have hl0 : (0 : ℕ) ≠ l := by omega
        simp [hl0]
      · rcases eq_or_ne k l with hkl_eq | hkl
        · rw [hkl_eq, hfst_l, ← hpmf_μ l]
          have hl_ne : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          simp [mul_sub, mul_div_cancel₀ _ hl_ne]
        · rw [hfst_other k hk0 hkl, ← hpmf_μ k]
          simp [hkl]
    have hsum_ind : Summable fun k : ℕ ↦ if k = l then ε else (0 : ℝ) :=
      summable_of_ne_finset_zero (s := {l}) fun k hk ↦ by
        simp only [Finset.mem_singleton] at hk
        simp [hk]
    change ∫ w, (Xstar 0 w : ℝ) ∂Q = ∑' k : ℕ, (k : ℝ) * hstar k at h_eq_Xs
    rw [h_eq_Xs]
    simp_rw [hterm_eq]
    rw [hsum_X0.tsum_sub hsum_ind, ← h_eq_X0, h_net, tsum_eq_single l fun k hk ↦ by simp [hk]]
    simp
  have hlt_star : ∫ w, (Xstar 0 w : ℝ) ∂Q < 1 := by linarith
  obtain ⟨h_pgf0, h_disk, h_deriv⟩ :=
    survGenFun_eq_div_pgfNat_sub hXs_indep hXs_ident hint_Xs0 hlt_star
  change hstar 0 * discreteSurvivalProb Q 0 1 Xstar = 1 - ∫ w, (Xstar 0 w : ℝ) ∂Q at h_pgf0
  rw [hmean_star, show 1 - (1 - ε) = ε by ring] at h_pgf0
  have hh0_eq : hstar 0 = h 0 + ε / l := by rw [hpmf_star 0, hfst_0, hpmf_μ 0]
  have hh0_pos : 0 < hstar 0 := by
    rw [hh0_eq]
    have h0_nn : 0 ≤ h 0 := by
      dsimp only [h]
      rw [discretePMF_apply]
      exact measureReal_nonneg
    positivity
  have hφ0_le : discreteSurvivalProb P 0 1 X ≤ ε / hstar 0 := by
    have hsurv0 : discreteSurvivalProb Q 0 1 Xstar = ε / hstar 0 :=
      eq_div_of_mul_eq hh0_pos.ne' (by linarith [h_pgf0])
    exact (hsurv_le 0).trans_eq hsurv0
  have h_gen_n : ∀ n : ℕ,
      0 ≤ discreteSurvivalProb P n 1 X ∧
      discreteSurvivalProb P n 1 X ≤
        (ε / (n.factorial : ℝ)) *
          (iteratedDeriv n (fun s : ℂ ↦ (pgfNat hstar s - s)⁻¹) 0).re ∧
      Tendsto (fun s : ℂ ↦
          (ε / (n.factorial : ℝ)) *
            (iteratedDeriv n (fun s : ℂ ↦ (pgfNat hstar s - s)⁻¹) s).re)
        (𝓝 0) (𝓝 ((ε / (n.factorial : ℝ)) *
          (iteratedDeriv n (fun s : ℂ ↦ (pgfNat hstar s - s)⁻¹) 0).re)) := fun n ↦ by
    obtain ⟨h_eq_c, h_cont⟩ := h_deriv n
    change (discreteSurvivalProb Q n 1 Xstar : ℂ) =
      (((1 - ∫ w, (Xstar 0 w : ℝ) ∂Q : ℝ) : ℂ) / (n.factorial : ℂ)) *
        iteratedDeriv n (fun s : ℂ ↦ (pgfNat hstar s - s)⁻¹) 0 at h_eq_c
    rw [hmean_star, show (1 - (1 - ε) : ℝ) = ε by ring] at h_eq_c
    have h_re_eq : discreteSurvivalProb Q n 1 Xstar =
        (ε / (n.factorial : ℝ)) *
          (iteratedDeriv n (fun s : ℂ ↦ (pgfNat hstar s - s)⁻¹) 0).re := by
      have hre := congrArg Complex.re h_eq_c
      have hcast : ((ε : ℂ) / (n.factorial : ℂ)) = ((ε / (n.factorial : ℝ) : ℝ) : ℂ) := by
        push_cast; rfl
      rw [hcast, Complex.ofReal_re, Complex.re_ofReal_mul] at hre
      exact hre
    have h_tend : Tendsto (fun s : ℂ ↦
          (ε / (n.factorial : ℝ)) *
            (iteratedDeriv n (fun s : ℂ ↦ (pgfNat hstar s - s)⁻¹) s).re)
        (𝓝 0) (𝓝 ((ε / (n.factorial : ℝ)) *
          (iteratedDeriv n (fun s : ℂ ↦ (pgfNat hstar s - s)⁻¹) 0).re)) :=
      ((Complex.continuous_re.continuousAt.comp h_cont).tendsto).const_mul _
    exact ⟨by rw [discreteSurvivalProb_def]; exact measureReal_nonneg,
      (hsurv_le n).trans_eq h_re_eq, h_tend⟩
  have hpgf0 : pgfNat hstar 0 = (hstar 0 : ℂ) := by
    rw [pgfNat_apply, tsum_eq_single 0 fun k hk ↦ by simp [hk]]
    simp
  obtain ⟨hhs_sum, hhs_one⟩ := discretePMF_tsum (P := Q) (hXs_meas 0).aemeasurable
  have hpg_ball := hasFPowerSeriesOnBall_pgfNat (h := hstar)
    (fun _ ↦ by dsimp only [hstar]; rw [discretePMF_apply]; exact measureReal_nonneg)
    hhs_sum hhs_one.le
  have h_ana_pg : AnalyticAt ℂ (pgfNat hstar) 0 := hpg_ball.analyticAt
  have hderiv_pg : deriv (pgfNat hstar) 0 = (hstar 1 : ℂ) := by
    have hpeq := hpg_ball.hasFPowerSeriesAt.eq_formalMultilinearSeries h_ana_pg.hasFPowerSeriesAt
    have h1 := congrArg (fun p : FormalMultilinearSeries ℂ ℂ ℂ ↦ p.coeff 1) hpeq
    simpa [FormalMultilinearSeries.ofScalars, iteratedDeriv_one] using h1.symm
  have h1_star : hstar 1 = h 1 := by
    rw [hpmf_star 1, hfst_other 1 (by norm_num) (by omega), ← hpmf_μ 1]
  have h_deriv1 : iteratedDeriv 1 (fun s : ℂ ↦ (pgfNat hstar s - s)⁻¹) 0 =
      (((1 - h 1 : ℝ) / (h 0 + ε / l) ^ 2 : ℝ) : ℂ) := by
    let g : ℂ → ℂ := fun s ↦ pgfNat hstar s - s
    have hg_diff : DifferentiableAt ℂ g 0 :=
      h_ana_pg.differentiableAt.sub differentiableAt_id
    have hg_deriv : deriv g 0 = (h 1 : ℂ) - 1 := by
      have hsub : HasDerivAt (fun s : ℂ ↦ pgfNat hstar s - s) (deriv (pgfNat hstar) 0 - 1) 0 :=
        h_ana_pg.differentiableAt.hasDerivAt.sub (hasDerivAt_id 0)
      rw [hsub.deriv, hderiv_pg, h1_star]
    have hg0 : g 0 = ((h 0 + ε / l : ℝ) : ℂ) := by
      dsimp only [g]
      rw [hpgf0, sub_zero, hh0_eq]
    have hg0_ne : g 0 ≠ 0 := by
      rw [hg0]
      exact_mod_cast (by rw [← hh0_eq]; exact hh0_pos.ne')
    rw [iteratedDeriv_one]
    change deriv g⁻¹ 0 = _
    rw [deriv_inv'' hg_diff hg0_ne, hg_deriv, hg0]
    push_cast
    ring
  have hφ1_le : discreteSurvivalProb P 1 1 X ≤ ε * (1 - h 1) / (h 0 + ε / l) ^ 2 := by
    have h1 := (h_gen_n 1).2.1
    rw [h_deriv1, Complex.ofReal_re] at h1
    norm_num at h1
    exact h1.trans_eq (mul_div_assoc' _ _ _)
  have hsurv_nn : ∀ m : ℤ, 0 ≤ discreteSurvivalProb P m 1 X := fun _ ↦ by
    rw [discreteSurvivalProb_def]
    exact measureReal_nonneg
  exact ⟨⟨hsurv_nn 0, hφ0_le, hh0_eq⟩, ⟨hsurv_nn 1, hφ1_le⟩, h_gen_n⟩

/-- **Homogeneous Theorem 1 (`c = 1, N = 1`)** (`sample.tex`, Section 3, lines 189–308):
for i.i.d. `ℕ`-valued claims `X` with unit premium `c = 1`, neutral net profit `𝔼[X_0] = 1`, and
`P(X_0 = 1) < 1`, the survival probability vanishes (`φ(u) = 0`) and ultimate ruin probability is
`1` (`ψ(u) = 1`) for every `u : ℕ`. -/
theorem thm_discrete_unit {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℕ} (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (h_net : ∫ ω, (X 0 ω : ℝ) ∂P = 1) (h_nondeg : P {ω | X 0 ω = 1} < 1) (u : ℕ) :
    discreteRuinProb P u 1 X = 1 ∧ discreteSurvivalProb P u 1 X = 0 := by
  let X' : ℕ → Ω → ℕ := fun i ↦ (hident i).aemeasurable_fst.mk (X i)
  have hX_meas : ∀ i, Measurable (X' i) := fun i ↦ (hident i).aemeasurable_fst.measurable_mk
  have hX_ae : ∀ i, X i =ᵐ[P] X' i := fun i ↦ (hident i).aemeasurable_fst.ae_eq_mk
  have hint : Integrable (fun ω ↦ (X 0 ω : ℝ)) P :=
    Integrable.of_integral_ne_zero (by rw [h_net]; exact one_ne_zero)
  obtain ⟨hh0_pos, l, hl2, hhl_pos⟩ :=
    exists_ge_two_and_pos_zero_of_unit_net_profit (hident 0).aemeasurable_fst hint h_net h_nondeg
  have hφ0_eq : discreteSurvivalProb P 0 1 X = 0 := by
    have h0_nn : 0 ≤ discreteSurvivalProb P 0 1 X := by
      rw [discreteSurvivalProb_def]
      exact measureReal_nonneg
    refine le_antisymm ?_ h0_nn
    by_contra! hpos
    set δ : ℝ := min ((l : ℝ) * discretePMF P (X 0) l / 2)
      (discreteSurvivalProb P 0 1 X * discretePMF P (X 0) 0 / 2)
    have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
    have hδ_lt : δ < (l : ℝ) * discretePMF P (X 0) l :=
      (min_le_left _ _).trans_lt (by linarith [mul_pos (by positivity : (0 : ℝ) < l) hhl_pos])
    obtain ⟨⟨_, hφ0_le, hh0_eq⟩, _, _⟩ :=
      discreteSurvivalProb_unit_le_iteratedDeriv hindep hident h_net hl2 hhl_pos hδ_pos hδ_lt
    rw [hh0_eq] at hφ0_le
    have hbd2 : δ / (discretePMF P (X 0) 0 + δ / l) < discreteSurvivalProb P 0 1 X := by
      have hden_pos : 0 < discretePMF P (X 0) 0 + δ / l := by positivity
      have hδ_le : δ ≤ discreteSurvivalProb P 0 1 X * discretePMF P (X 0) 0 / 2 := min_le_right _ _
      rw [div_lt_iff₀ hden_pos]
      nlinarith [div_nonneg hδ_pos.le (by positivity : (0 : ℝ) ≤ l)]
    linarith
  have hφu_eq : discreteSurvivalProb P u 1 X = 0 := by
    have hrec := (discreteSurvivalProb_unit_rec hindep hident hh0_pos).2 u
    rw [hφ0_eq, mul_zero] at hrec
    exact hrec
  have hruin_eq : discreteRuinProb P u 1 X = 1 := by
    have hsurv' : discreteSurvivalProb P u 1 X = discreteSurvivalProb P u 1 X' := by
      rw [discreteSurvivalProb_def, discreteSurvivalProb_def]
      refine measureReal_congr ?_
      filter_upwards [ae_all_iff.mpr hX_ae] with ω hω
      simp only [supDiscreteGain_le_int_iff]
      exact forall₂_congr fun k _ ↦ by
        have hs : ∑ i ∈ Finset.range k, ((X i ω : ℤ) - ((1 : ℕ) : ℤ)) =
            ∑ i ∈ Finset.range k, ((X' i ω : ℤ) - ((1 : ℕ) : ℤ)) :=
          Finset.sum_congr rfl fun i _ ↦ by rw [hω i]
        rw [hs]
    have hruin' : discreteRuinProb P u 1 X = discreteRuinProb P u 1 X' := by
      rw [discreteRuinProb_eq_prob_supDiscreteGain_gt, discreteRuinProb_eq_prob_supDiscreteGain_gt]
      refine measureReal_congr ?_
      filter_upwards [ae_all_iff.mpr hX_ae] with ω hω
      simp only [int_lt_supDiscreteGain_iff]
      exact exists_congr fun k ↦ and_congr_right fun _ ↦ by
        have hs : ∑ i ∈ Finset.range k, ((X i ω : ℤ) - ((1 : ℕ) : ℤ)) =
            ∑ i ∈ Finset.range k, ((X' i ω : ℤ) - ((1 : ℕ) : ℤ)) :=
          Finset.sum_congr rfl fun i _ ↦ by rw [hω i]
        rw [hs]
    have h1sub := discreteSurvivalProb_eq_one_sub_discreteRuinProb (P := P) u 1 hX_meas
    linarith
  exact ⟨hruin_eq, hφu_eq⟩

end HomogeneousUnitTheorem

end Papers.arxiv_2306_01502

end
