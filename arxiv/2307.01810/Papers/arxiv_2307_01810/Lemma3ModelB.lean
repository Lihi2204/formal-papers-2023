module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Isaac M. Sonin, "Symmetric Case of Locks,
   Bombs and Testing Model", arXiv:2307.01810 (v1), https://arxiv.org/abs/2307.01810. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_01810.KeyRatio

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Symmetric LBT Model: Lemma 3 (Proportion Representation) and Model $B(n, \lambda, m)$

This module formalizes Lemma 3 (`\label{Lem3}`, `\ref{rkx2}`, `\ref{px}`) and the single-box
Model $B(n, \lambda, m)$ comparison (`\ref{P}`, `\ref{rB}`) of Isaac M. Sonin's
*"Symmetric Case of Locks, Bombs and Testing Model"* (`arXiv:2307.01810v1`, Sections 3.2 and 6):

- **Conditional distribution and expectations**: `condFalseMinusesProb`
  ($s(t \mid x) = s(t, x) / g_{n,k}(x)$), `condFalseMinusesExp` ($E(N_1 \mid x)$),
  `condCorrectMinusesExp` ($E(N_2 \mid x)$), and `condFalsePlusesExp` ($E(U_2 \mid x)$), linked
  directly to conditional expectations on `(jointPMF π ...).toMeasure`.
- **Lemma 3 (`\ref{rkx2}`, `\ref{px}`)**: $p^-(x) = E(N_2 \mid x) / x$,
  $p^+(x) = E(U_2 \mid x) / (n - x)$, and $r_{n,k}(x) = \frac{n - x}{x} \frac{E(N_2 \mid x)}
  {E(U_2 \mid x)}$.
- **Model $B(n, \lambda, m)$ (`\ref{P}`, `\ref{rB}`)**: single-site joint distribution
  `modelBSinglePMF` on `Bool × Bool`, marginal formulas `\ref{P}`, Bayesian ratio `modelBRatio`
  $= \frac{b}{1 - b} \frac{1 - b + \lambda h}{b - \lambda h}$ ($h = a + b - 1$), and
  threshold equivalence $r_B > 1 \iff a + b > 1$.

## Main declarations

- `Papers.arxiv_2307_01810.condFalseMinusesProb`,
  `Papers.arxiv_2307_01810.condFalseMinusesExp`,
  `Papers.arxiv_2307_01810.condCorrectMinusesExp`,
  `Papers.arxiv_2307_01810.condFalsePlusesExp`.
- `Papers.arxiv_2307_01810.lem3_condFalseMinusesProb_eq_cond`,
  `Papers.arxiv_2307_01810.lem3_pMinus_eq`, `Papers.arxiv_2307_01810.lem3_pPlus_eq`,
  `Papers.arxiv_2307_01810.lem3_keyRatio_eq`.
- `Papers.arxiv_2307_01810.modelBSinglePMF`, `Papers.arxiv_2307_01810.modelBRatio`,
  `Papers.arxiv_2307_01810.modelBRatio_eq_bayes`,
  `Papers.arxiv_2307_01810.modelBRatio_gt_one_iff`.

## Source correspondence

Source file: `main.tex` (`arXiv:2307.01810v1`):

- Lemma 3 (`\label{Lem3}`, Section 6.2):
  `condFalseMinusesProb`, `condFalseMinusesExp`, `condCorrectMinusesExp`, `condFalsePlusesExp`,
  `lem3_condFalseMinusesProb_eq_cond`, `lem3_pMinus_eq`, `lem3_pPlus_eq`, `lem3_keyRatio_eq`.
- Sections 3.2 & 6.3: `symSiteFalseProb`, `symSiteTrueProb`,
  `modelBSinglePMF`, `modelBPMinus`, `modelBPPlus`, `modelBRatio`, `modelBRatio_eq_bayes`,
  `modelBRatio_gt_one_iff`, `modelBRatio_lt_one_iff`, `modelBRatio_eq_one_iff`.

## Formalization notes

None in `(\ref{px})`, `(\ref{rkx2})`, `(\ref{P})`, or `(\ref{rB})`; in the proof of Lemma 3 at
`main.tex:1319`, the narrative refers to $(N = x)$ as a subset of $(S = 0)$ and $(S = 1)$,
whereas the equality $P(N_1 = t \mid S_i = s_i, N = x) = P(N_1 = t \mid N = x)$ for $0 < x < n$
holds by permutation symmetry across signals of weight $x$.
-/

public section

open scoped BigOperators ENNReal ProbabilityTheory

namespace Papers.arxiv_2307_01810

section Lemma3ConditionalExpectations

/-- Conditional probability $s(t \mid x) = s(t, x) / g_{n,k}(x)$ that $N_1 = t$ given $N = x$. -/
noncomputable def condFalseMinusesProb (n k : ℕ) (a b : ℝ) (t x : ℕ) : ℝ :=
  jointN1NProb n k a b t x / poissonBinomProb n k a b x

lemma condFalseMinusesProb_def (n k : ℕ) (a b : ℝ) (t x : ℕ) :
    condFalseMinusesProb n k a b t x =
      jointN1NProb n k a b t x / poissonBinomProb n k a b x := by
  rw [condFalseMinusesProb]

lemma sum_condFalseMinusesProb {n k x : ℕ} (a b : ℝ) (hg : poissonBinomProb n k a b x ≠ 0) :
    ∑ t ∈ Finset.range (x + 1), condFalseMinusesProb n k a b t x = 1 := by
  simp_rw [condFalseMinusesProb_def, ← Finset.sum_div, ← poissonBinomProb_def]
  exact div_self hg

/-- Conditional expectation $E(N_1 \mid N = x) = \sum_{t=0}^x t \, s(t \mid x)$. -/
noncomputable def condFalseMinusesExp (n k : ℕ) (a b : ℝ) (x : ℕ) : ℝ :=
  ∑ t ∈ Finset.range (x + 1), (t : ℝ) * condFalseMinusesProb n k a b t x

lemma condFalseMinusesExp_def (n k : ℕ) (a b : ℝ) (x : ℕ) :
    condFalseMinusesExp n k a b x =
      ∑ t ∈ Finset.range (x + 1), (t : ℝ) * condFalseMinusesProb n k a b t x := by
  rw [condFalseMinusesExp]

/-- Conditional expectation $E(N_2 \mid N = x) = \sum_{t=0}^x (x - t) s(t \mid x)$. -/
noncomputable def condCorrectMinusesExp (n k : ℕ) (a b : ℝ) (x : ℕ) : ℝ :=
  ∑ t ∈ Finset.range (x + 1), ((x - t : ℕ) : ℝ) * condFalseMinusesProb n k a b t x

lemma condCorrectMinusesExp_def (n k : ℕ) (a b : ℝ) (x : ℕ) :
    condCorrectMinusesExp n k a b x =
      ∑ t ∈ Finset.range (x + 1), ((x - t : ℕ) : ℝ) * condFalseMinusesProb n k a b t x := by
  rw [condCorrectMinusesExp]

/-- Conditional expectation $E(U_2 \mid N = x) = (n - k) - E(N_2 \mid N = x)$ of false pluses. -/
noncomputable def condFalsePlusesExp (n k : ℕ) (a b : ℝ) (x : ℕ) : ℝ :=
  ((n - k : ℕ) : ℝ) - condCorrectMinusesExp n k a b x

lemma condFalsePlusesExp_def (n k : ℕ) (a b : ℝ) (x : ℕ) :
    condFalsePlusesExp n k a b x = ((n - k : ℕ) : ℝ) - condCorrectMinusesExp n k a b x := by
  rw [condFalsePlusesExp]

lemma condCorrectMinusesExp_eq_sub {n k x : ℕ} (a b : ℝ) (hg : poissonBinomProb n k a b x ≠ 0) :
    condCorrectMinusesExp n k a b x = (x : ℝ) - condFalseMinusesExp n k a b x := by
  rw [condCorrectMinusesExp_def, condFalseMinusesExp_def]
  have hcast : ∀ t ∈ Finset.range (x + 1),
      ((x - t : ℕ) : ℝ) * condFalseMinusesProb n k a b t x =
        (x : ℝ) * condFalseMinusesProb n k a b t x -
          (t : ℝ) * condFalseMinusesProb n k a b t x := by
    intro t ht
    have htx : t ≤ x := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
    rw [Nat.cast_sub htx]
    ring
  rw [Finset.sum_congr rfl hcast, Finset.sum_sub_distrib, ← Finset.mul_sum,
    sum_condFalseMinusesProb a b hg, mul_one]

lemma condFalsePlusesExp_eq_add {n k x : ℕ} (hk : k ≤ n) (a b : ℝ)
    (hg : poissonBinomProb n k a b x ≠ 0) :
    condFalsePlusesExp n k a b x = (n : ℝ) - x - k + condFalseMinusesExp n k a b x := by
  rw [condFalsePlusesExp_def, condCorrectMinusesExp_eq_sub a b hg, Nat.cast_sub hk]
  ring

/-- Conditional distribution $P_\pi(N_1 = t \mid N = x) = s(t \mid x)$ for **any** prior $\pi$. -/
theorem lem3_condFalseMinusesProb_eq_cond {n k t x : ℕ} (π : PMF (LockConfig n k)) (a b : ℝ)
    (ha : a ∈ Set.Icc 0 1) (hb : b ∈ Set.Icc 0 1) :
    ((jointPMF π (fun _ ↦ a) (fun _ ↦ b) (fun _ ↦ ha) (fun _ ↦ hb)).toMeasure)[|
        {ω | minusCount ω.2 = x}].real {ω | falseMinuses ω.1 ω.2 = t} =
      condFalseMinusesProb n k a b t x := by
  let μ := (jointPMF π (fun _ ↦ a) (fun _ ↦ b) (fun _ ↦ ha) (fun _ ↦ hb)).toMeasure
  have hinter : ({ω : LockConfig n k × Signal n | minusCount ω.2 = x} ∩
      {ω | falseMinuses ω.1 ω.2 = t}) = cellG n k t x := by
    ext ⟨γ, s⟩
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, mem_cellG_iff]
    tauto
  have hinter2 : ({ω : LockConfig n k × Signal n | minusCount ω.2 = x} ∩ cellG n k t x) =
      cellG n k t x := by
    ext ⟨γ, s⟩
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, mem_cellG_iff]
    tauto
  have heq : (μ[|{ω | minusCount ω.2 = x}]).real {ω | falseMinuses ω.1 ω.2 = t} =
      (μ[|{ω | minusCount ω.2 = x}]).real (cellG n k t x) := by
    rw [MeasureTheory.Measure.real_def, MeasureTheory.Measure.real_def,
      ProbabilityTheory.cond_apply MeasurableSet.of_discrete,
      ProbabilityTheory.cond_apply MeasurableSet.of_discrete, hinter, hinter2]
  have hsub : cellG n k t x ⊆ {ω : LockConfig n k × Signal n | minusCount ω.2 = x} := by
    intro ω hω; rw [mem_cellG_iff] at hω; exact hω.2
  rw [heq, ProbabilityTheory.cond_real_of_subset MeasurableSet.of_discrete hsub,
    prop5_prob_cellG, prop5_prob_minusCount, condFalseMinusesProb_def]

/-- Match between `condCorrectMinusesExp` and the conditional expectation of `correctMinuses`
under `jointPMF π a b`. -/
theorem condCorrectMinusesExp_eq_expectation {n k x : ℕ} (π : PMF (LockConfig n k)) (a b : ℝ)
    (ha : a ∈ Set.Icc 0 1) (hb : b ∈ Set.Icc 0 1) :
    condCorrectMinusesExp n k a b x =
      ∑ ω : LockConfig n k × Signal n,
        ((jointPMF π (fun _ ↦ a) (fun _ ↦ b) (fun _ ↦ ha) (fun _ ↦ hb)).toMeasure)[|
            {ω' | minusCount ω'.2 = x}].real {ω} * (correctMinuses ω.1 ω.2 : ℝ) := by
  let μ := (jointPMF π (fun _ ↦ a) (fun _ ↦ b) (fun _ ↦ ha) (fun _ ↦ hb)).toMeasure
  let μc := μ[|{ω' | minusCount ω'.2 = x}]
  let F (t : ℕ) : Finset (LockConfig n k × Signal n) :=
    Finset.univ.filter fun ω ↦ falseMinuses ω.1 ω.2 = t ∧ minusCount ω.2 = x
  have hzero : ∀ ω : LockConfig n k × Signal n, minusCount ω.2 ≠ x → μc.real {ω} = 0 := by
    intro ω hne
    rw [MeasureTheory.Measure.real_def, ProbabilityTheory.cond_apply MeasurableSet.of_discrete]
    have hinter : {ω' : LockConfig n k × Signal n | minusCount ω'.2 = x} ∩ {ω} = ∅ := by
      ext ω'; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_singleton_iff,
        Set.mem_empty_iff_false, iff_false, not_and]; rintro h rfl; exact hne h
    rw [hinter, MeasureTheory.measure_empty, mul_zero, ENNReal.toReal_zero]
  have hsplit : ∑ ω : LockConfig n k × Signal n, μc.real {ω} * (correctMinuses ω.1 ω.2 : ℝ) =
      ∑ t ∈ Finset.range (x + 1), ∑ ω ∈ F t, μc.real {ω} * (correctMinuses ω.1 ω.2 : ℝ) := by
    rw [← Finset.sum_biUnion]
    · refine (Finset.sum_subset (Finset.subset_univ _) fun ω _ hnot ↦ ?_).symm
      have hne : minusCount ω.2 ≠ x := by
        intro hx
        apply hnot
        simp only [F, Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter, Finset.mem_univ,
          true_and]
        have hle := Nat.le.intro (falseMinuses_add_correctMinuses ω.1 ω.2)
        exact ⟨falseMinuses ω.1 ω.2, by omega, rfl, hx⟩
      rw [hzero ω hne, zero_mul]
    · intro t₁ _ t₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro ω h1 h2
      simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      exact hne (h1.1.symm.trans h2.1)
  rw [hsplit, condCorrectMinusesExp_def]
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  have htx : t ≤ x := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
  have hval : ∀ ω ∈ F t,
      μc.real {ω} * (correctMinuses ω.1 ω.2 : ℝ) = ((x - t : ℕ) : ℝ) * μc.real {ω} := by
    intro ω hω
    simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hω
    have hcm := falseMinuses_add_correctMinuses ω.1 ω.2
    rw [show correctMinuses ω.1 ω.2 = x - t by omega, mul_comm]
  rw [Finset.sum_congr rfl hval, ← Finset.mul_sum]
  congr 1
  have hmeas_sum : ∑ ω ∈ F t, μc.real {ω} = μc.real (cellG n k t x) := by
    have hF : (F t : Set (LockConfig n k × Signal n)) = cellG n k t x := by
      ext ω; simp [F]
    have hu : (F t : Set (LockConfig n k × Signal n)) = ⋃ ω ∈ F t, ({ω} : Set _) := by
      ext ω; simp
    rw [← hF, hu, MeasureTheory.measureReal_biUnion_finset
      (fun ω₁ _ ω₂ _ h ↦ Set.disjoint_singleton.mpr h) (fun _ _ ↦ MeasurableSet.of_discrete)]
  have hsub : cellG n k t x ⊆ {ω' : LockConfig n k × Signal n | minusCount ω'.2 = x} := by
    intro ω hω; rw [mem_cellG_iff] at hω; exact hω.2
  rw [hmeas_sum, ProbabilityTheory.cond_real_of_subset MeasurableSet.of_discrete hsub,
    prop5_prob_cellG, prop5_prob_minusCount, condFalseMinusesProb_def]

/-- Match between `condFalsePlusesExp` and the conditional expectation of `falsePluses`
under `jointPMF π a b` whenever $k \le n$ and $g_{n,k}(x) \ne 0$. -/
theorem condFalsePlusesExp_eq_expectation {n k x : ℕ} (hk : k ≤ n) (π : PMF (LockConfig n k))
    (a b : ℝ) (ha : a ∈ Set.Icc 0 1) (hb : b ∈ Set.Icc 0 1)
    (hg : poissonBinomProb n k a b x ≠ 0) :
    condFalsePlusesExp n k a b x =
      ∑ ω : LockConfig n k × Signal n,
        ((jointPMF π (fun _ ↦ a) (fun _ ↦ b) (fun _ ↦ ha) (fun _ ↦ hb)).toMeasure)[|
            {ω' | minusCount ω'.2 = x}].real {ω} * (falsePluses ω.1 ω.2 : ℝ) := by
  let μ := (jointPMF π (fun _ ↦ a) (fun _ ↦ b) (fun _ ↦ ha) (fun _ ↦ hb)).toMeasure
  let μc := μ[|{ω' | minusCount ω'.2 = x}]
  have htot : ∑ ω : LockConfig n k × Signal n, μc.real {ω} = 1 := by
    have hu : (Set.univ : Set (LockConfig n k × Signal n)) =
        ⋃ ω ∈ (Finset.univ : Finset (LockConfig n k × Signal n)), ({ω} : Set _) := by
      ext ω; simp
    have hmeas_sum : ∑ ω : LockConfig n k × Signal n, μc.real {ω} = μc.real Set.univ := by
      rw [hu, MeasureTheory.measureReal_biUnion_finset
        (fun ω₁ _ ω₂ _ h ↦ Set.disjoint_singleton.mpr h) (fun _ _ ↦ MeasurableSet.of_discrete)]
    have hpos : μ {ω' | minusCount ω'.2 = x} ≠ 0 := by
      intro h0
      have hreal : μ.real {ω' | minusCount ω'.2 = x} = 0 := by
        rw [MeasureTheory.Measure.real_def, h0, ENNReal.toReal_zero]
      rw [prop5_prob_minusCount] at hreal
      exact hg hreal
    rw [hmeas_sum, MeasureTheory.Measure.real_def,
      ProbabilityTheory.cond_apply MeasurableSet.of_discrete, Set.inter_univ,
      ENNReal.inv_mul_cancel hpos (MeasureTheory.measure_ne_top μ _), ENNReal.toReal_one]
  have hsum : ∀ ω : LockConfig n k × Signal n,
      μc.real {ω} * (falsePluses ω.1 ω.2 : ℝ) =
        ((n - k : ℕ) : ℝ) * μc.real {ω} - μc.real {ω} * (correctMinuses ω.1 ω.2 : ℝ) := by
    intro ω
    have hcf := correctMinuses_add_falsePluses ω.1 ω.2
    have hle : correctMinuses ω.1 ω.2 ≤ n - k := by omega
    rw [show falsePluses ω.1 ω.2 = (n - k) - correctMinuses ω.1 ω.2 by omega, Nat.cast_sub hle]
    ring
  rw [Finset.sum_congr rfl fun ω _ ↦ hsum ω, Finset.sum_sub_distrib, ← Finset.mul_sum, htot,
    mul_one, ← condCorrectMinusesExp_eq_expectation π a b ha hb]
  exact (condFalsePlusesExp_def n k a b x).symm

end Lemma3ConditionalExpectations

section Lemma3Statements

private lemma mul_binomProb_pred {m : ℕ} (b : ℝ) (j : ℕ) (hj : 1 ≤ j) :
    ((m + 1 : ℕ) : ℝ) * b * binomProb m b (j - 1) = (j : ℝ) * binomProb (m + 1) b j := by
  rw [binomProb_def, binomProb_def]
  have hch : (m + 1) * m.choose (j - 1) = (m + 1).choose j * j := by
    have h := Nat.add_one_mul_choose_eq m (j - 1)
    rwa [show j - 1 + 1 = j by omega] at h
  have hchR : ((m + 1 : ℕ) : ℝ) * (m.choose (j - 1) : ℝ) = ((m + 1).choose j : ℝ) * j := by
    exact_mod_cast hch
  have hbpow : b * b ^ (j - 1) = b ^ j := by
    conv_rhs => rw [show j = (j - 1) + 1 by omega, pow_succ]
    ring
  rw [show m + 1 - j = m - (j - 1) by omega]
  calc ((m + 1 : ℕ) : ℝ) * b * ((m.choose (j - 1) : ℝ) * b ^ (j - 1) * (1 - b) ^ (m - (j - 1)))
      = (((m + 1 : ℕ) : ℝ) * (m.choose (j - 1) : ℝ)) * (b * b ^ (j - 1)) *
          (1 - b) ^ (m - (j - 1)) := by ring
    _ = ((m + 1).choose j : ℝ) * (j : ℝ) * b ^ j * (1 - b) ^ (m - (j - 1)) := by
        rw [hchR, hbpow]
    _ = (j : ℝ) * ((m + 1).choose j : ℝ) * b ^ j * (1 - b) ^ (m - (j - 1)) := by ring
    _ = (j : ℝ) * (((m + 1).choose j : ℝ) * b ^ j * (1 - b) ^ (m - (j - 1))) := by ring

private lemma mul_binomProb_one_sub {m : ℕ} (b : ℝ) (j : ℕ) :
    ((m + 1 : ℕ) : ℝ) * (1 - b) * binomProb m b j =
      ((m + 1 - j : ℕ) : ℝ) * binomProb (m + 1) b j := by
  by_cases hj : j ≤ m + 1
  · have hch : m.choose j * (m + 1) = (m + 1).choose j * (m + 1 - j) :=
      Nat.choose_mul_succ_eq m j
    have hchR : (m.choose j : ℝ) * ((m + 1 : ℕ) : ℝ) =
        ((m + 1).choose j : ℝ) * ((m + 1 - j : ℕ) : ℝ) := by exact_mod_cast hch
    by_cases hjm : j ≤ m
    · rw [binomProb_def, binomProb_def, show m + 1 - j = (m - j) + 1 by omega, pow_succ]
      calc ((m + 1 : ℕ) : ℝ) * (1 - b) * ((m.choose j : ℝ) * b ^ j * (1 - b) ^ (m - j))
          = ((m.choose j : ℝ) * ((m + 1 : ℕ) : ℝ)) * b ^ j *
              ((1 - b) ^ (m - j) * (1 - b)) := by ring
        _ = ((m - j + 1 : ℕ) : ℝ) *
              (((m + 1).choose j : ℝ) * b ^ j * ((1 - b) ^ (m - j) * (1 - b))) := by
            rw [hchR, show m + 1 - j = m - j + 1 by omega]
            ring
    · have hjeq : j = m + 1 := by omega
      subst hjeq
      rw [binomProb_eq_zero_of_lt b (Nat.lt_succ_self m), Nat.sub_self, Nat.cast_zero, mul_zero,
        zero_mul]
  · rw [binomProb_eq_zero_of_lt b (by omega), binomProb_eq_zero_of_lt b (Nat.lt_of_not_ge hj),
      mul_zero, mul_zero]

private lemma sum_correctMinuses_jointN1NProb {n k x : ℕ} (hk : k < n) (hx0 : 0 < x)
    (a b : ℝ) :
    ((n - k : ℕ) : ℝ) * b * poissonBinomProb (n - 1) k a b (x - 1) =
      ∑ t ∈ Finset.range (x + 1), ((x - t : ℕ) : ℝ) * jointN1NProb n k a b t x := by
  let m := n - 1 - k
  have hm_eq : n - k = m + 1 := by omega
  have hsub_eq : n - 1 - k = m := rfl
  have hsum_split :
      ∑ t ∈ Finset.range (x + 1), ((x - t : ℕ) : ℝ) * jointN1NProb n k a b t x =
        ∑ t ∈ Finset.range x, ((x - t : ℕ) : ℝ) * jointN1NProb n k a b t x := by
    rw [Finset.sum_range_succ, Nat.sub_self, Nat.cast_zero, zero_mul, add_zero]
  have hr : Finset.range x = Finset.range ((x - 1) + 1) := by congr 1; omega
  rw [poissonBinomProb_def, Finset.mul_sum, hsum_split, hr]
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  have htx1 : t ≤ x - 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
  rw [jointN1NProb_of_le a b htx1, jointN1NProb_of_le a b (by omega : t ≤ x), hm_eq, hsub_eq,
    show x - 1 - t = (x - t) - 1 by omega]
  have hmul := mul_binomProb_pred (m := m) b (x - t) (by omega)
  calc ((m + 1 : ℕ) : ℝ) * b * (binomProb k (1 - a) t * binomProb m b (x - t - 1))
      = binomProb k (1 - a) t * (((m + 1 : ℕ) : ℝ) * b * binomProb m b (x - t - 1)) := by ring
    _ = binomProb k (1 - a) t * (((x - t : ℕ) : ℝ) * binomProb (m + 1) b (x - t)) := by
        rw [hmul]
    _ = ((x - t : ℕ) : ℝ) * (binomProb k (1 - a) t * binomProb (m + 1) b (x - t)) := by ring

private lemma sum_falsePluses_jointN1NProb {n k x : ℕ} (hk : k < n) (a b : ℝ) :
    ((n - k : ℕ) : ℝ) * (1 - b) * poissonBinomProb (n - 1) k a b x =
      ∑ t ∈ Finset.range (x + 1),
        (((n - k : ℕ) : ℝ) - ((x - t : ℕ) : ℝ)) * jointN1NProb n k a b t x := by
  let m := n - 1 - k
  have hm_eq : n - k = m + 1 := by omega
  have hsub_eq : n - 1 - k = m := rfl
  rw [poissonBinomProb_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  have htx : t ≤ x := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
  rw [jointN1NProb_of_le a b htx, jointN1NProb_of_le a b htx, hm_eq, hsub_eq]
  have hmul := mul_binomProb_one_sub (m := m) b (x - t)
  by_cases hle : x - t ≤ m + 1
  · have hcast : ((m + 1 - (x - t) : ℕ) : ℝ) = ((m + 1 : ℕ) : ℝ) - ((x - t : ℕ) : ℝ) :=
      Nat.cast_sub hle
    calc ((m + 1 : ℕ) : ℝ) * (1 - b) * (binomProb k (1 - a) t * binomProb m b (x - t))
        = binomProb k (1 - a) t * (((m + 1 : ℕ) : ℝ) * (1 - b) * binomProb m b (x - t)) := by
            ring
      _ = binomProb k (1 - a) t *
            (((m + 1 - (x - t) : ℕ) : ℝ) * binomProb (m + 1) b (x - t)) := by rw [hmul]
      _ = (((m + 1 : ℕ) : ℝ) - ((x - t : ℕ) : ℝ)) *
            (binomProb k (1 - a) t * binomProb (m + 1) b (x - t)) := by rw [hcast]; ring
  · rw [binomProb_eq_zero_of_lt b (by omega : m < x - t),
      binomProb_eq_zero_of_lt b (Nat.lt_of_not_ge hle), mul_zero, mul_zero, mul_zero]

/-- **Lemma 3(b), minus case** (`\label{Lem3}`, `\ref{px}`):
$p^-(x) = \frac{E(N_2 \mid x)}{x} = \frac{x - E(N_1 \mid x)}{x}$ for $k < n$, $0 < x \le n$,
and $g_{n,k}(x) \neq 0$. -/
theorem lem3_pMinus_eq {n k x : ℕ} (hk : k < n) (hx0 : 0 < x) (_hxn : x ≤ n) (a b : ℝ)
    (hg : poissonBinomProb n k a b x ≠ 0) :
    pMinus n k a b x = condCorrectMinusesExp n k a b x / x ∧
      pMinus n k a b x = ((x : ℝ) - condFalseMinusesExp n k a b x) / x := by
  have h1 : pMinus n k a b x = condCorrectMinusesExp n k a b x / x := by
    rw [pMinus_def, condCorrectMinusesExp_def]
    simp_rw [condFalseMinusesProb_def, ← mul_div_assoc, ← Finset.sum_div]
    rw [← sum_correctMinuses_jointN1NProb hk hx0 a b]
    have hx_ne : (x : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hx0.ne'
    field_simp
  refine ⟨h1, ?_⟩
  rw [h1, condCorrectMinusesExp_eq_sub a b hg]

/-- **Lemma 3(b), plus case** (`\label{Lem3}`, `\ref{px}`):
$p^+(x) = \frac{E(U_2 \mid x)}{n - x} = \frac{n - x - k + E(N_1 \mid x)}{n - x}$ for
$k < n$, $x < n$, and $g_{n,k}(x) \neq 0$. -/
theorem lem3_pPlus_eq {n k x : ℕ} (hk : k < n) (hxn : x < n) (a b : ℝ)
    (hg : poissonBinomProb n k a b x ≠ 0) :
    pPlus n k a b x = condFalsePlusesExp n k a b x / ((n - x : ℕ) : ℝ) ∧
      pPlus n k a b x = ((n : ℝ) - x - k + condFalseMinusesExp n k a b x) / ((n - x : ℕ) : ℝ) := by
  have h1 : pPlus n k a b x = condFalsePlusesExp n k a b x / ((n - x : ℕ) : ℝ) := by
    rw [pPlus_def, condFalsePlusesExp_def, condCorrectMinusesExp_def]
    have hsplit : ((n - k : ℕ) : ℝ) -
          ∑ t ∈ Finset.range (x + 1), ((x - t : ℕ) : ℝ) * condFalseMinusesProb n k a b t x =
        ∑ t ∈ Finset.range (x + 1),
          (((n - k : ℕ) : ℝ) - ((x - t : ℕ) : ℝ)) * condFalseMinusesProb n k a b t x := by
      simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum,
        sum_condFalseMinusesProb a b hg, mul_one]
    rw [hsplit]
    simp_rw [condFalseMinusesProb_def, ← mul_div_assoc, ← Finset.sum_div,
      ← sum_falsePluses_jointN1NProb hk a b]
    have hnx_ne : ((n - x : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp
  refine ⟨h1, ?_⟩
  rw [h1, condFalsePlusesExp_eq_add hk.le a b hg]

lemma lem3_condFalsePlusesExp_pos {n k x : ℕ} (hk : k < n) (hx0 : 0 < x) (hxn : x < n)
    {a b : ℝ} (ha : a ∈ Set.Ioo 0 1) (hb : b ∈ Set.Ioo 0 1) :
    0 < condFalsePlusesExp n k a b x := by
  have hg := (poissonBinomProb_pos hk.le hxn.le ha hb).ne'
  have hp := pPlus_pos hk hx0 hxn ha hb
  rw [(lem3_pPlus_eq hk hxn a b hg).1] at hp
  have hnx : (0 : ℝ) < ((n - x : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  exact (div_pos_iff_of_pos_right hnx).mp hp

/-- **Lemma 3(a)** (`\label{Lem3}`, `\ref{rkx2}`):
$r_{n,k}(x) = \frac{n - x}{x} \frac{E(N_2 \mid x)}{E(U_2 \mid x)}$ for $k < n$, $0 < x < n$,
and $a, b \in (0, 1)$. -/
theorem lem3_keyRatio_eq {n k x : ℕ} (hk : k < n) (hx0 : 0 < x) (hxn : x < n) {a b : ℝ}
    (ha : a ∈ Set.Ioo 0 1) (hb : b ∈ Set.Ioo 0 1) :
    keyRatio n k a b x =
      ((n - x : ℕ) : ℝ) / x *
        (condCorrectMinusesExp n k a b x / condFalsePlusesExp n k a b x) := by
  have hg := (poissonBinomProb_pos hk.le hxn.le ha hb).ne'
  have hm := (lem3_pMinus_eq hk hx0 hxn.le a b hg).1
  have hp := (lem3_pPlus_eq hk hxn a b hg).1
  rw [← lem2_keyRatio_eq_div hk hx0 hxn ha hb, hm, hp]
  have hx_ne : (x : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hx0.ne'
  have hnx_ne : ((n - x : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hu_ne : condFalsePlusesExp n k a b x ≠ 0 :=
    (lem3_condFalsePlusesExp_pos hk hx0 hxn ha hb).ne'
  field_simp

end Lemma3Statements

section MarginalPAndModelB

/-- General single-box negative-signal probability `(\ref{P})`:
$P(S = 0) = t (1 - a) + (1 - t) b$. -/
def symSiteFalseProb (t a b : ℝ) : ℝ := t * (1 - a) + (1 - t) * b

lemma symSiteFalseProb_def (t a b : ℝ) :
    symSiteFalseProb t a b = t * (1 - a) + (1 - t) * b := by rw [symSiteFalseProb]

/-- General single-box positive-signal probability `(\ref{P})`:
$P(S = 1) = t a + (1 - t) (1 - b)$. -/
def symSiteTrueProb (t a b : ℝ) : ℝ := t * a + (1 - t) * (1 - b)

lemma symSiteTrueProb_def (t a b : ℝ) :
    symSiteTrueProb t a b = t * a + (1 - t) * (1 - b) := by rw [symSiteTrueProb]

lemma symSiteFalseProb_pos {t a b : ℝ} (ht : t ∈ Set.Ioo 0 1) (ha : a ∈ Set.Ioo 0 1)
    (hb : b ∈ Set.Ioo 0 1) : 0 < symSiteFalseProb t a b := by
  rw [symSiteFalseProb_def]
  exact add_pos (mul_pos ht.1 (sub_pos.mpr ha.2)) (mul_pos (sub_pos.mpr ht.2) hb.1)

lemma symSiteTrueProb_pos {t a b : ℝ} (ht : t ∈ Set.Ioo 0 1) (ha : a ∈ Set.Ioo 0 1)
    (hb : b ∈ Set.Ioo 0 1) : 0 < symSiteTrueProb t a b := by
  rw [symSiteTrueProb_def]
  exact add_pos (mul_pos ht.1 ha.1) (mul_pos (sub_pos.mpr ht.2) (sub_pos.mpr hb.2))

/-- Single-site marginal probabilities for S-LBT Model $A(n, k)$ agree with `symSiteFalseProb`
and `symSiteTrueProb` at $t = k / n$ (`(\ref{P})`). -/
theorem symMarginalSignal_eq_symSiteProb {n k : ℕ} (hk : k ≤ n) (a b : ℝ)
    (ha : a ∈ Set.Icc 0 1) (hb : b ∈ Set.Icc 0 1) (i : Fin n) :
    (symJointPMF hk a b ha hb).toMeasure.real {ω | signalInd i ω = false} =
        symSiteFalseProb ((k : ℝ) / n) a b ∧
      (symJointPMF hk a b ha hb).toMeasure.real {ω | signalInd i ω = true} =
        symSiteTrueProb ((k : ℝ) / n) a b := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr i.pos.ne'
  have hsub : 1 - (k : ℝ) / n = ((n - k : ℕ) : ℝ) / n := by
    rw [Nat.cast_sub hk]
    field_simp
  rw [symMarginalSignal_false hk a b ha hb i, symMarginalSignal_true hk a b ha hb i,
    symSiteFalseProb_def, symSiteTrueProb_def, hsub]
  exact ⟨rfl, rfl⟩

/-- Single-box joint `PMF (Bool × Bool)` for Model $B(n, \lambda, m)$ with lock probability
$\lambda$ (`ω.1 = true` locked, `ω.2 = true` positive signal). -/
noncomputable def modelBSinglePMF (lam a b : ℝ) (hlam : lam ∈ Set.Icc 0 1)
    (ha : a ∈ Set.Icc 0 1) (hb : b ∈ Set.Icc 0 1) : PMF (Bool × Bool) :=
  PMF.ofFintype (fun ω ↦ ENNReal.ofReal
    ((if ω.1 then lam else 1 - lam) * siteSignalWeight a b ω.1 ω.2)) (by
    have hnonneg : ∀ ω : Bool × Bool,
        0 ≤ (if ω.1 then lam else 1 - lam) * siteSignalWeight a b ω.1 ω.2 := fun ω ↦ by
      refine mul_nonneg ?_ (siteSignalWeight_nonneg ha hb ω.1 ω.2)
      cases ω.1 <;> simp <;> linarith [hlam.1, hlam.2]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun ω _ ↦ hnonneg ω), Fintype.sum_prod_type]
    have hmul : ∑ t : Bool, ∑ s : Bool,
          (if t then lam else 1 - lam) * siteSignalWeight a b t s =
        ∑ t : Bool, (if t then lam else 1 - lam) * ∑ s : Bool, siteSignalWeight a b t s :=
      Finset.sum_congr rfl fun t _ ↦ (Finset.mul_sum _ _ _).symm
    have hsum_sig : ∀ t : Bool, ∑ s : Bool, siteSignalWeight a b t s = 1 := fun t ↦ by
      rw [Fintype.sum_bool, add_comm, siteSignalWeight_sum_bool]
    rw [hmul]
    simp_rw [hsum_sig, mul_one, Fintype.sum_bool]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [add_sub_cancel, ENNReal.ofReal_one])

lemma modelBSinglePMF_apply (lam a b : ℝ) (hlam : lam ∈ Set.Icc 0 1)
    (ha : a ∈ Set.Icc 0 1) (hb : b ∈ Set.Icc 0 1) (ω : Bool × Bool) :
    modelBSinglePMF lam a b hlam ha hb ω =
      ENNReal.ofReal ((if ω.1 then lam else 1 - lam) * siteSignalWeight a b ω.1 ω.2) := by
  rfl

lemma modelBSingle_marginal_false (lam a b : ℝ) (hlam : lam ∈ Set.Icc 0 1)
    (ha : a ∈ Set.Icc 0 1) (hb : b ∈ Set.Icc 0 1) :
    (modelBSinglePMF lam a b hlam ha hb).toMeasure.real {ω | ω.2 = false} =
      symSiteFalseProb lam a b := by
  have hset : ({ω : Bool × Bool | ω.2 = false}) = ({(true, false), (false, false)} : Finset _) := by
    ext ⟨t, s⟩; cases t <;> cases s <;> simp
  rw [MeasureTheory.Measure.real_def, hset, PMF.toMeasure_apply_finset,
    ENNReal.toReal_sum (fun ω _ ↦ (modelBSinglePMF lam a b hlam ha hb).apply_ne_top ω),
    Finset.sum_pair (by decide)]
  simp only [modelBSinglePMF_apply, siteSignalWeight_true_false, siteSignalWeight_false_false,
    Bool.false_eq_true, ↓reduceIte]
  rw [ENNReal.toReal_ofReal (mul_nonneg hlam.1 (by linarith [ha.2])),
    ENNReal.toReal_ofReal (mul_nonneg (by linarith [hlam.2]) hb.1), symSiteFalseProb_def]

lemma modelBSingle_marginal_true (lam a b : ℝ) (hlam : lam ∈ Set.Icc 0 1)
    (ha : a ∈ Set.Icc 0 1) (hb : b ∈ Set.Icc 0 1) :
    (modelBSinglePMF lam a b hlam ha hb).toMeasure.real {ω | ω.2 = true} =
      symSiteTrueProb lam a b := by
  have hset : ({ω : Bool × Bool | ω.2 = true}) = ({(true, true), (false, true)} : Finset _) := by
    ext ⟨t, s⟩; cases t <;> cases s <;> simp
  rw [MeasureTheory.Measure.real_def, hset, PMF.toMeasure_apply_finset,
    ENNReal.toReal_sum (fun ω _ ↦ (modelBSinglePMF lam a b hlam ha hb).apply_ne_top ω),
    Finset.sum_pair (by decide)]
  simp only [modelBSinglePMF_apply, siteSignalWeight_true_true, siteSignalWeight_false_true,
    Bool.false_eq_true, ↓reduceIte]
  rw [ENNReal.toReal_ofReal (mul_nonneg hlam.1 ha.1),
    ENNReal.toReal_ofReal (mul_nonneg (by linarith [hlam.2]) (by linarith [hb.2])),
    symSiteTrueProb_def]

/-- Conditional probability $P(T = 0 \mid S = 0)$ in Model $B(n, \lambda)$. -/
noncomputable def modelBPMinus (lam a b : ℝ) : ℝ :=
  (1 - lam) * b / symSiteFalseProb lam a b

lemma modelBPMinus_def (lam a b : ℝ) :
    modelBPMinus lam a b = (1 - lam) * b / symSiteFalseProb lam a b := by rw [modelBPMinus]

/-- Conditional probability $P(T = 0 \mid S = 1)$ in Model $B(n, \lambda)$. -/
noncomputable def modelBPPlus (lam a b : ℝ) : ℝ :=
  (1 - lam) * (1 - b) / symSiteTrueProb lam a b

lemma modelBPPlus_def (lam a b : ℝ) :
    modelBPPlus lam a b = (1 - lam) * (1 - b) / symSiteTrueProb lam a b := by rw [modelBPPlus]

/-- Key likelihood ratio $r_B$ (`(\ref{rB})`):
$r_B = \frac{b}{1 - b} \frac{1 - b + \lambda (a + b - 1)}{b - \lambda (a + b - 1)}$. -/
noncomputable def modelBRatio (lam a b : ℝ) : ℝ :=
  b / (1 - b) * ((1 - b + lam * (a + b - 1)) / (b - lam * (a + b - 1)))

lemma modelBRatio_def (lam a b : ℝ) :
    modelBRatio lam a b =
      b / (1 - b) * ((1 - b + lam * (a + b - 1)) / (b - lam * (a + b - 1))) := by
  rw [modelBRatio]

theorem modelBPMinus_eq_cond (lam a b : ℝ) (hlam : lam ∈ Set.Icc 0 1)
    (ha : a ∈ Set.Icc 0 1) (hb : b ∈ Set.Icc 0 1) :
    ((modelBSinglePMF lam a b hlam ha hb).toMeasure)[|{ω | ω.2 = false}].real
        {ω | ω.1 = false} = modelBPMinus lam a b := by
  let μ := (modelBSinglePMF lam a b hlam ha hb).toMeasure
  have hinter : ({ω : Bool × Bool | ω.2 = false} ∩ {ω | ω.1 = false}) = {(false, false)} := by
    ext ⟨t, s⟩; cases t <;> cases s <;> simp
  have hinter2 : ({ω : Bool × Bool | ω.2 = false} ∩ {(false, false)}) = {(false, false)} := by
    ext ⟨t, s⟩; cases t <;> cases s <;> simp
  have heq : (μ[|{ω | ω.2 = false}]).real {ω | ω.1 = false} =
      (μ[|{ω | ω.2 = false}]).real {(false, false)} := by
    rw [MeasureTheory.Measure.real_def, MeasureTheory.Measure.real_def,
      ProbabilityTheory.cond_apply MeasurableSet.of_discrete,
      ProbabilityTheory.cond_apply MeasurableSet.of_discrete, hinter, hinter2]
  have hsub : ({(false, false)} : Set (Bool × Bool)) ⊆ {ω | ω.2 = false} := by
    intro ω hω; simp only [Set.mem_singleton_iff] at hω; subst hω; rfl
  rw [heq, ProbabilityTheory.cond_real_of_subset MeasurableSet.of_discrete hsub,
    modelBSingle_marginal_false, MeasureTheory.Measure.real_def,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), modelBSinglePMF_apply]
  simp only [Bool.false_eq_true, ↓reduceIte, siteSignalWeight_false_false]
  rw [ENNReal.toReal_ofReal (mul_nonneg (by linarith [hlam.2]) hb.1), modelBPMinus_def]

theorem modelBPPlus_eq_cond (lam a b : ℝ) (hlam : lam ∈ Set.Icc 0 1)
    (ha : a ∈ Set.Icc 0 1) (hb : b ∈ Set.Icc 0 1) :
    ((modelBSinglePMF lam a b hlam ha hb).toMeasure)[|{ω | ω.2 = true}].real
        {ω | ω.1 = false} = modelBPPlus lam a b := by
  let μ := (modelBSinglePMF lam a b hlam ha hb).toMeasure
  have hinter : ({ω : Bool × Bool | ω.2 = true} ∩ {ω | ω.1 = false}) = {(false, true)} := by
    ext ⟨t, s⟩; cases t <;> cases s <;> simp
  have hinter2 : ({ω : Bool × Bool | ω.2 = true} ∩ {(false, true)}) = {(false, true)} := by
    ext ⟨t, s⟩; cases t <;> cases s <;> simp
  have heq : (μ[|{ω | ω.2 = true}]).real {ω | ω.1 = false} =
      (μ[|{ω | ω.2 = true}]).real {(false, true)} := by
    rw [MeasureTheory.Measure.real_def, MeasureTheory.Measure.real_def,
      ProbabilityTheory.cond_apply MeasurableSet.of_discrete,
      ProbabilityTheory.cond_apply MeasurableSet.of_discrete, hinter, hinter2]
  have hsub : ({(false, true)} : Set (Bool × Bool)) ⊆ {ω | ω.2 = true} := by
    intro ω hω; simp only [Set.mem_singleton_iff] at hω; subst hω; rfl
  rw [heq, ProbabilityTheory.cond_real_of_subset MeasurableSet.of_discrete hsub,
    modelBSingle_marginal_true, MeasureTheory.Measure.real_def,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), modelBSinglePMF_apply]
  simp only [Bool.false_eq_true, ↓reduceIte, siteSignalWeight_false_true]
  rw [ENNReal.toReal_ofReal (mul_nonneg (by linarith [hlam.2]) (by linarith [hb.2])),
    modelBPPlus_def]

/-- Exact Bayes formula for Model $B(n, \lambda)$ (`(\ref{rB})`):
$r_B = \frac{P(T = 0 \mid S = 0)}{P(T = 0 \mid S = 1)} = \frac{p^-_B}{p^+_B}$. -/
theorem modelBRatio_eq_bayes {lam a b : ℝ} (hlam : lam ∈ Set.Ioo 0 1)
    (ha : a ∈ Set.Ioo 0 1) (hb : b ∈ Set.Ioo 0 1) :
    modelBPMinus lam a b / modelBPPlus lam a b = modelBRatio lam a b := by
  rw [modelBPMinus_def, modelBPPlus_def, modelBRatio_def]
  have hf_eq : symSiteFalseProb lam a b = b - lam * (a + b - 1) := by
    rw [symSiteFalseProb_def]; ring
  have ht_eq : symSiteTrueProb lam a b = 1 - b + lam * (a + b - 1) := by
    rw [symSiteTrueProb_def]; ring
  rw [hf_eq, ht_eq]
  have hf_pos : 0 < b - lam * (a + b - 1) := hf_eq ▸ symSiteFalseProb_pos hlam ha hb
  have ht_pos : 0 < 1 - b + lam * (a + b - 1) := ht_eq ▸ symSiteTrueProb_pos hlam ha hb
  have h1lam : 1 - lam ≠ 0 := (sub_pos.mpr hlam.2).ne'
  have hb1 : 1 - b ≠ 0 := (sub_pos.mpr hb.2).ne'
  field_simp

theorem modelBRatio_sub_one {lam a b : ℝ} (hlam : lam ∈ Set.Ioo 0 1)
    (ha : a ∈ Set.Ioo 0 1) (hb : b ∈ Set.Ioo 0 1) :
    modelBRatio lam a b - 1 =
      lam * (a + b - 1) / ((1 - b) * (b - lam * (a + b - 1))) := by
  have hf_eq : symSiteFalseProb lam a b = b - lam * (a + b - 1) := by
    rw [symSiteFalseProb_def]; ring
  have hf_pos : 0 < b - lam * (a + b - 1) := hf_eq ▸ symSiteFalseProb_pos hlam ha hb
  have hb1 : 1 - b ≠ 0 := (sub_pos.mpr hb.2).ne'
  rw [modelBRatio_def]
  field_simp
  ring

theorem modelBRatio_gt_one_iff {lam a b : ℝ} (hlam : lam ∈ Set.Ioo 0 1)
    (ha : a ∈ Set.Ioo 0 1) (hb : b ∈ Set.Ioo 0 1) :
    1 < modelBRatio lam a b ↔ 1 < a + b := by
  have hf_eq : symSiteFalseProb lam a b = b - lam * (a + b - 1) := by
    rw [symSiteFalseProb_def]; ring
  have hden : 0 < (1 - b) * (b - lam * (a + b - 1)) :=
    mul_pos (sub_pos.mpr hb.2) (hf_eq ▸ symSiteFalseProb_pos hlam ha hb)
  rw [← sub_pos, modelBRatio_sub_one hlam ha hb, div_pos_iff_of_pos_right hden,
    mul_pos_iff_of_pos_left hlam.1, sub_pos]

theorem modelBRatio_lt_one_iff {lam a b : ℝ} (hlam : lam ∈ Set.Ioo 0 1)
    (ha : a ∈ Set.Ioo 0 1) (hb : b ∈ Set.Ioo 0 1) :
    modelBRatio lam a b < 1 ↔ a + b < 1 := by
  have hf_eq : symSiteFalseProb lam a b = b - lam * (a + b - 1) := by
    rw [symSiteFalseProb_def]; ring
  have hden : 0 < (1 - b) * (b - lam * (a + b - 1)) :=
    mul_pos (sub_pos.mpr hb.2) (hf_eq ▸ symSiteFalseProb_pos hlam ha hb)
  rw [← sub_neg, modelBRatio_sub_one hlam ha hb, div_neg_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ Or.inr ⟨mul_neg_of_pos_of_neg hlam.1 (by linarith), hden⟩⟩
  rcases h with ⟨_, h⟩ | ⟨h, _⟩
  · linarith
  · have hsub : a + b - 1 < 0 := (mul_neg_iff.mp h).elim
      (fun ⟨_, h2⟩ ↦ h2) (fun ⟨h1, _⟩ ↦ absurd h1 (not_lt.mpr hlam.1.le))
    linarith

theorem modelBRatio_eq_one_iff {lam a b : ℝ} (hlam : lam ∈ Set.Ioo 0 1)
    (ha : a ∈ Set.Ioo 0 1) (hb : b ∈ Set.Ioo 0 1) :
    modelBRatio lam a b = 1 ↔ a + b = 1 := by
  have hf_eq : symSiteFalseProb lam a b = b - lam * (a + b - 1) := by
    rw [symSiteFalseProb_def]; ring
  have hden : (1 - b) * (b - lam * (a + b - 1)) ≠ 0 :=
    (mul_pos (sub_pos.mpr hb.2) (hf_eq ▸ symSiteFalseProb_pos hlam ha hb)).ne'
  rw [← sub_eq_zero, modelBRatio_sub_one hlam ha hb, div_eq_zero_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ Or.inl (by rw [show a + b - 1 = 0 by linarith, mul_zero])⟩
  rcases h with h | h
  · have hsub : a + b - 1 = 0 := (mul_eq_zero.mp h).resolve_left hlam.1.ne'
    linarith
  · exact absurd h hden

end MarginalPAndModelB

end Papers.arxiv_2307_01810
