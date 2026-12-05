module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Kanstantsin Pashkovich, Alice Sayutina, "Single Sample Prophet Inequality for Uniform Matroids of
Rank 2", arXiv:2306.17716 (v1), https://arxiv.org/abs/2306.17716v1. Original paper copyright (c)
2023 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.Order.Prod.Lex.Basic
public import Papers.arxiv_2306_17716.TwoPointModel

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Lexicographic `[0, 1]` Tie-Breaking and Flip-Symmetry Reduction

This module formalizes the random `[0, 1]` tie-breaking construction (`tieBreakLex` and
`unitTieBreakMeasure`) used in Section 1 of Pashkovich and Sayutina to break ties arbitrarily
among equal item values, together with measurability of the tie-broken online threshold selection,
almost-everywhere distinctness for atomless (`MeasureTheory.NullSingletonClass`) distributions, and
coordinate-wise sample/realization flip-symmetry reduction to the two-point coin-flip model.

## Main declarations

* `Papers.arxiv_2306_17716.tieBreakLex`: lexicographic `[0, 1]` tie-breaking embedding
  `ℝ ×ₗ unitInterval` (`tieBreakLex_def`, `tieBreakLex_nonneg`,
  `injective_sum_elim_tieBreakLex`).
* `Papers.arxiv_2306_17716.unitTieBreakMeasure`: independent uniform `[0, 1]` tie-breaker
  product probability measure (`unitTieBreakMeasure_def`,
  `instIsProbabilityMeasureUnitTieBreakMeasure`).
* `Papers.arxiv_2306_17716.sum_prophetSelect_tieBreakLex`,
  `Papers.arxiv_2306_17716.sum_onlineThresholdSelect_tieBreakLex_le_prophetSelect`,
  `Papers.arxiv_2306_17716.onlineThresholdSelect_tieBreakLex_eq_of_injective`,
  `Papers.arxiv_2306_17716.sum_onlineThresholdSelect_tieBreakLex_eq_of_injective`: invariance
  and comparison properties under tie-breaking.
* `Papers.arxiv_2306_17716.TieBreakCfg`, `Papers.arxiv_2306_17716.cfgTupleEquiv`,
  `Papers.arxiv_2306_17716.liftedPairMeasure`,
  `Papers.arxiv_2306_17716.measurePreserving_cfgTupleEquiv`,
  `Papers.arxiv_2306_17716.measurable_tieBreak_gambler`,
  `Papers.arxiv_2306_17716.ae_injective_sum_elim`,
  `Papers.arxiv_2306_17716.lintegral_flipCfg_prophet_le_two_gambler`: measure-theoretic
  reduction from `Prod.swap`-invariant joint distributions to the two-point model.

## Source correspondence

All labels below refer to `version3.tex` (`arXiv:2306.17716v1`):

* Section 1, lines 45–48 & 67 (`[0, 1]` tie-breaking and pointwise SSPI reduction to the two-point
  model): `Papers.arxiv_2306_17716.tieBreakLex`,
  `Papers.arxiv_2306_17716.unitTieBreakMeasure`,
  `Papers.arxiv_2306_17716.sum_onlineThresholdSelect_tieBreakLex_eq_of_injective`, and
  `Papers.arxiv_2306_17716.lintegral_flipCfg_prophet_le_two_gambler`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators ENNReal Finset
open MeasureTheory (volume)

namespace Papers.arxiv_2306_17716

open ProbabilityTheory

/-! ### 1. Lexicographic `[0, 1]` Tie-Breaking -/

/-- Attaches a `[0, 1]` tie-breaker `u i` to each real value `x i` in the lexicographic order
`ℝ ×ₗ unitInterval`. -/
def tieBreakLex {n : ℕ} (x : Fin n → ℝ) (u : Fin n → unitInterval) :
    Fin n → ℝ ×ₗ unitInterval :=
  fun i ↦ toLex (x i, u i)

/-- Definitional unfolding of `Papers.arxiv_2306_17716.tieBreakLex`. -/
theorem tieBreakLex_def {n : ℕ} (x : Fin n → ℝ) (u : Fin n → unitInterval) (i : Fin n) :
    tieBreakLex x u i = toLex (x i, u i) := rfl

/-- Independent uniform `[0, 1]` tie-breaker product measure for sample and realization tuples
of length `n`. -/
noncomputable def unitTieBreakMeasure (n : ℕ) :
    MeasureTheory.Measure ((Fin n → unitInterval) × (Fin n → unitInterval)) :=
  (MeasureTheory.Measure.pi (fun _ : Fin n ↦ (volume : MeasureTheory.Measure unitInterval))).prod
    (MeasureTheory.Measure.pi (fun _ : Fin n ↦ (volume : MeasureTheory.Measure unitInterval)))

/-- Definitional unfolding of `Papers.arxiv_2306_17716.unitTieBreakMeasure`. -/
theorem unitTieBreakMeasure_def (n : ℕ) :
    unitTieBreakMeasure n =
      (MeasureTheory.Measure.pi
          (fun _ : Fin n ↦ (volume : MeasureTheory.Measure unitInterval))).prod
        (MeasureTheory.Measure.pi
          (fun _ : Fin n ↦ (volume : MeasureTheory.Measure unitInterval))) := rfl

instance instIsProbabilityMeasureUnitTieBreakMeasure (n : ℕ) :
    MeasureTheory.IsProbabilityMeasure (unitTieBreakMeasure n) := by
  rw [unitTieBreakMeasure_def]; infer_instance

/-- Nonnegativity of `x i` implies `toLex (0, 0) ≤ tieBreakLex x u i`. -/
theorem tieBreakLex_nonneg {n : ℕ} {x : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i)
    (u : Fin n → unitInterval) (i : Fin n) :
    toLex (0, (0 : unitInterval)) ≤ tieBreakLex x u i :=
  Prod.Lex.toLex_le_toLex'.mpr ⟨hx i, fun _ ↦ unitInterval.nonneg (u i)⟩

/-- If all `2n` tie-breakers in `u` and `v` are pairwise distinct, then all `2n` tie-broken values
`tieBreakLex s u` and `tieBreakLex r v` are pairwise distinct. -/
theorem injective_sum_elim_tieBreakLex {n : ℕ} {s r : Fin n → ℝ} {u v : Fin n → unitInterval}
    (huv : Function.Injective (Sum.elim u v)) :
    Function.Injective (Sum.elim (tieBreakLex s u) (tieBreakLex r v)) := by
  intro a b h
  apply huv
  have h2 := congrArg (fun z : ℝ ×ₗ unitInterval ↦ (ofLex z).2) h
  rcases a with a | a <;> rcases b with b | b <;> simpa [tieBreakLex_def] using h2

/-- Tie-breaking does not change the total real value selected by `prophetSelect 2` on
nonnegative realization tuples. -/
theorem sum_prophetSelect_tieBreakLex {n : ℕ} {r : Fin n → ℝ} (hr : ∀ i, 0 ≤ r i)
    (v : Fin n → unitInterval) :
    ∑ i ∈ prophetSelect 2 (tieBreakLex r v), r i = ∑ i ∈ prophetSelect 2 r, r i := by
  refine le_antisymm ?_ ?_
  · exact sum_le_sum_prophetSelect_real hr (prophetSelect_indep 2 (tieBreakLex r v))
  · let w : ℝ ×ₗ unitInterval → ℝ := fun z ↦ max (ofLex z).1 0
    have hw_mono : Monotone w :=
      fun a b hab ↦ max_le_max_right 0 (Prod.Lex.monotone_fst a b hab)
    have hw_nonneg : ∀ z, 0 ≤ w z := fun z ↦ le_max_right _ 0
    have hw_eq : ∀ i, w (tieBreakLex r v i) = r i := fun i ↦ max_eq_left (hr i)
    have hle := sum_le_sum_prophetSelect (r := tieBreakLex r v) w hw_mono hw_nonneg
      (prophetSelect_indep 2 r)
    simpa only [hw_eq] using hle

/-- For nonnegative realizations, the tie-broken online threshold selection achieves at most the
offline prophet's real value. -/
theorem sum_onlineThresholdSelect_tieBreakLex_le_prophetSelect {n : ℕ} {s r : Fin n → ℝ}
    (hr : ∀ i, 0 ≤ r i) (u v : Fin n → unitInterval) (σ : Equiv.Perm (Fin n)) :
    ∑ i ∈ onlineThresholdSelect 2 σ
        (algThreshold (toLex (0, 0)) 2 (tieBreakLex s u)) (tieBreakLex r v), r i ≤
      ∑ i ∈ prophetSelect 2 r, r i :=
  sum_le_sum_prophetSelect_real hr (onlineThresholdSelect_indep 2 _ _ _)

private lemma foldl_selectStep_congr {α β : Type*} [LinearOrder α] [LinearOrder β] {n : ℕ}
    (k : ℕ) (f : Fin n → Fin n) (T₁ : α) (r₁ : Fin n → α) (T₂ : β) (r₂ : Fin n → β)
    (hiff : ∀ i, T₁ < r₁ i ↔ T₂ < r₂ i) (S : Finset (Fin n)) (l : List (Fin n)) :
    l.foldl (fun A x ↦ if T₁ < r₁ (f x) ∧ A.card < k then insert (f x) A else A) S =
      l.foldl (fun A x ↦ if T₂ < r₂ (f x) ∧ A.card < k then insert (f x) A else A) S := by
  induction l generalizing S with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldl_cons, hiff (f x)]
    split_ifs
    · exact ih (insert (f x) S)
    · exact ih S

/-- When `2 ≤ n` and all `2n` real values `s_i, r_i` are pairwise distinct, tie-breaking leaves
`onlineThresholdSelect 2` completely unchanged. -/
theorem onlineThresholdSelect_tieBreakLex_eq_of_injective {n : ℕ} (hn : 2 ≤ n)
    {s r : Fin n → ℝ} (hsr : Function.Injective (Sum.elim s r))
    (u v : Fin n → unitInterval) (σ : Equiv.Perm (Fin n)) :
    onlineThresholdSelect 2 σ
        (algThreshold (toLex (0, 0)) 2 (tieBreakLex s u)) (tieBreakLex r v) =
      onlineThresholdSelect 2 σ (algThreshold 0 2 s) r := by
  simp only [onlineThresholdSelect_def]
  refine foldl_selectStep_congr (α := ℝ ×ₗ unitInterval) (β := ℝ) 2 σ
    _ _ _ _ (fun i ↦ ?_) ∅ (List.finRange n)
  rw [algThreshold_lt_iff (α := ℝ ×ₗ unitInterval) (by omega) hn,
    algThreshold_lt_iff (α := ℝ) (by omega) hn]
  have hfilt : Finset.univ.filter (fun j : Fin n ↦ tieBreakLex r v i ≤ tieBreakLex s u j) =
      Finset.univ.filter (fun j : Fin n ↦ r i ≤ s j) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, tieBreakLex_def,
      Prod.Lex.toLex_le_toLex]
    have hne : r i ≠ s j := fun heq ↦
      nomatch hsr (a₁ := Sum.inr i) (a₂ := Sum.inl j) (by simp [heq])
    constructor
    · rintro (hlt | ⟨heq, _⟩)
      · exact hlt.le
      · exact absurd heq hne
    · intro hle; exact Or.inl (lt_of_le_of_ne hle hne)
  rw [hfilt]

/-- When all `2n` real values `s_i, r_i` are pairwise distinct, the total real value accepted by
`onlineThresholdSelect 2` is unchanged by `[0, 1]` tie-breaking for all `n : ℕ`. -/
theorem sum_onlineThresholdSelect_tieBreakLex_eq_of_injective {n : ℕ}
    {s r : Fin n → ℝ} (hsr : Function.Injective (Sum.elim s r))
    (u v : Fin n → unitInterval) (σ : Equiv.Perm (Fin n)) :
    ∑ i ∈ onlineThresholdSelect 2 σ
        (algThreshold (toLex (0, 0)) 2 (tieBreakLex s u)) (tieBreakLex r v), r i =
      ∑ i ∈ onlineThresholdSelect 2 σ (algThreshold 0 2 s) r, r i := by
  rcases Nat.lt_trichotomy n 1 with hn0 | rfl | hn2
  · have hn_eq : n = 0 := by omega
    subst hn_eq
    have hS : ∀ S : Finset (Fin 0), S = ∅ := fun S ↦ Finset.eq_empty_of_isEmpty S
    simp [hS]
  · rw [algThreshold_of_not (by omega), algThreshold_of_not (by omega),
      onlineThresholdSelect_eq_filter_of_le σ ((Finset.card_le_univ _).trans (by simp)),
      onlineThresholdSelect_eq_filter_of_le σ ((Finset.card_le_univ _).trans (by simp)),
      Finset.univ_unique, Finset.sum_filter, Finset.sum_filter, Finset.sum_singleton,
      Finset.sum_singleton]
    simp only [tieBreakLex_def, Prod.Lex.toLex_lt_toLex]
    split_ifs with h1 h2 h2 <;> try rfl
    · rcases h1 with hlt | ⟨heq, _⟩
      · exact absurd hlt h2
      · exact heq.symm
    · exact absurd (Or.inl h2) h1
  · rw [onlineThresholdSelect_tieBreakLex_eq_of_injective (by omega) hsr u v σ]

/-! ### 2. Measurability, A.E. Distinctness, and Flip-Symmetry Reduction -/

/-- Joint sample-realization and `[0, 1]` tie-breaker configuration space. -/
abbrev TieBreakCfg (n : ℕ) :=
  ((Fin n → ℝ) × (Fin n → ℝ)) × ((Fin n → unitInterval) × (Fin n → unitInterval))

private lemma measurable_tbSample {n : ℕ} (i : Fin n) :
    Measurable (fun p : TieBreakCfg n ↦ p.1.1 i) :=
  (measurable_pi_apply i).comp (measurable_fst.comp measurable_fst)

private lemma measurable_tbReal {n : ℕ} (i : Fin n) :
    Measurable (fun p : TieBreakCfg n ↦ p.1.2 i) :=
  (measurable_pi_apply i).comp (measurable_snd.comp measurable_fst)

private lemma measurable_tbTieSample {n : ℕ} (i : Fin n) :
    Measurable (fun p : TieBreakCfg n ↦ (p.2.1 i : ℝ)) :=
  measurable_subtype_coe.comp ((measurable_pi_apply i).comp (measurable_fst.comp measurable_snd))

private lemma measurable_tbTieReal {n : ℕ} (i : Fin n) :
    Measurable (fun p : TieBreakCfg n ↦ (p.2.2 i : ℝ)) :=
  measurable_subtype_coe.comp ((measurable_pi_apply i).comp (measurable_snd.comp measurable_snd))

private lemma measurableSet_tieBreakLex_le {n : ℕ} (i j : Fin n) :
    MeasurableSet {p : TieBreakCfg n |
      tieBreakLex p.1.2 p.2.2 i ≤ tieBreakLex p.1.1 p.2.1 j} := by
  have heq : {p : TieBreakCfg n |
        tieBreakLex p.1.2 p.2.2 i ≤ tieBreakLex p.1.1 p.2.1 j} =
      {p | p.1.2 i < p.1.1 j} ∪
        ({p | p.1.2 i = p.1.1 j} ∩ {p | (p.2.2 i : ℝ) ≤ (p.2.1 j : ℝ)}) := by
    ext p
    simp only [Set.mem_ofPred_eq, tieBreakLex_def, Prod.Lex.toLex_le_toLex,
      Subtype.coe_le_coe, Set.mem_union, Set.mem_inter_iff]
  rw [heq]
  exact (measurableSet_lt (measurable_tbReal i) (measurable_tbSample j)).union
    ((measurableSet_eq_fun (measurable_tbReal i) (measurable_tbSample j)).inter
      (measurableSet_le (measurable_tbTieReal i) (measurable_tbTieSample j)))

private lemma measurableSet_tieBreak_threshold_lt {n : ℕ} (i : Fin n) :
    MeasurableSet {p : TieBreakCfg n |
      algThreshold (toLex (0, 0)) 2 (tieBreakLex p.1.1 p.2.1) < tieBreakLex p.1.2 p.2.2 i} := by
  classical
  by_cases hn : 2 ≤ n
  · have heq : {p : TieBreakCfg n |
          algThreshold (toLex (0, 0)) 2 (tieBreakLex p.1.1 p.2.1) < tieBreakLex p.1.2 p.2.2 i} =
        {p | (∑ j : Fin n,
          if tieBreakLex p.1.2 p.2.2 i ≤ tieBreakLex p.1.1 p.2.1 j then (1 : ℕ) else 0) < 2} := by
      ext p
      simp only [Set.mem_ofPred_eq, algThreshold_lt_iff (by omega : 1 ≤ 2) hn, Finset.card_filter]
    rw [heq]
    have hcnt : Measurable (fun p : TieBreakCfg n ↦
        ∑ j : Fin n,
          if tieBreakLex p.1.2 p.2.2 i ≤ tieBreakLex p.1.1 p.2.1 j then (1 : ℕ) else 0) :=
      Finset.measurable_sum _ fun j _ ↦
        Measurable.ite (measurableSet_tieBreakLex_le i j) measurable_const measurable_const
    exact measurableSet_lt hcnt measurable_const
  · have hT : ∀ p : TieBreakCfg n,
        algThreshold (toLex (0, 0)) 2 (tieBreakLex p.1.1 p.2.1) = toLex (0, 0) :=
      fun _ ↦ algThreshold_of_not (by omega)
    have heq : {p : TieBreakCfg n |
          algThreshold (toLex (0, 0)) 2 (tieBreakLex p.1.1 p.2.1) < tieBreakLex p.1.2 p.2.2 i} =
        {p | (0 : ℝ) < p.1.2 i} ∪
          ({p | (0 : ℝ) = p.1.2 i} ∩ {p | (0 : ℝ) < (p.2.2 i : ℝ)}) := by
      ext p
      simp only [hT p, Set.mem_ofPred_eq, tieBreakLex_def, Prod.Lex.toLex_lt_toLex,
        Set.mem_union, Set.mem_inter_iff]
      rfl
    rw [heq]
    exact (measurableSet_lt measurable_const (measurable_tbReal i)).union
      ((measurableSet_eq_fun measurable_const (measurable_tbReal i)).inter
        (measurableSet_lt measurable_const (measurable_tbTieReal i)))

private lemma measurableSet_foldl_tieBreak {n : ℕ} (l : List (Fin n)) (S₀ S : Finset (Fin n)) :
    MeasurableSet {p : TieBreakCfg n |
      l.foldl (fun A i ↦
        if algThreshold (toLex (0, 0)) 2 (tieBreakLex p.1.1 p.2.1) <
            tieBreakLex p.1.2 p.2.2 i ∧ A.card < 2
          then insert i A else A) S₀ = S} := by
  induction l generalizing S₀ with
  | nil => by_cases h : S₀ = S <;> simp [h]
  | cons i xs ih =>
    let E : Set (TieBreakCfg n) :=
      {p | algThreshold (toLex (0, 0)) 2 (tieBreakLex p.1.1 p.2.1) <
        tieBreakLex p.1.2 p.2.2 i ∧ S₀.card < 2}
    have hE : MeasurableSet E := by
      by_cases hk : S₀.card < 2
      · simpa [E, hk] using measurableSet_tieBreak_threshold_lt i
      · simp [E, hk]
    have hset : {p : TieBreakCfg n |
        (i :: xs).foldl (fun A j ↦
          if algThreshold (toLex (0, 0)) 2 (tieBreakLex p.1.1 p.2.1) <
              tieBreakLex p.1.2 p.2.2 j ∧ A.card < 2
            then insert j A else A) S₀ = S} =
        (E ∩ {p | xs.foldl (fun A j ↦
          if algThreshold (toLex (0, 0)) 2 (tieBreakLex p.1.1 p.2.1) <
              tieBreakLex p.1.2 p.2.2 j ∧ A.card < 2
            then insert j A else A) (insert i S₀) = S}) ∪
        (Eᶜ ∩ {p | xs.foldl (fun A j ↦
          if algThreshold (toLex (0, 0)) 2 (tieBreakLex p.1.1 p.2.1) <
              tieBreakLex p.1.2 p.2.2 j ∧ A.card < 2
            then insert j A else A) S₀ = S}) := by
      ext p; simp only [List.foldl_cons, Set.mem_ofPred_eq, Set.mem_union, Set.mem_inter_iff,
        Set.mem_compl_iff, E]; split_ifs <;> simp_all
    rw [hset]; exact (hE.inter (ih (insert i S₀))).union (hE.compl.inter (ih S₀))

/-- Measurability of the total real value collected by tie-broken Algorithm 1 along permutation
`σ`. -/
theorem measurable_tieBreak_gambler {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    Measurable (fun p : TieBreakCfg n ↦
      ∑ i ∈ onlineThresholdSelect 2 σ
          (algThreshold (toLex (0, 0)) 2 (tieBreakLex p.1.1 p.2.1))
          (tieBreakLex p.1.2 p.2.2), p.1.2 i) := by
  classical
  have hrepr : (fun p : TieBreakCfg n ↦
      ∑ i ∈ onlineThresholdSelect 2 σ
          (algThreshold (toLex (0, 0)) 2 (tieBreakLex p.1.1 p.2.1))
          (tieBreakLex p.1.2 p.2.2), p.1.2 i) =
      fun p ↦ ∑ S : Finset (Fin n),
        if onlineThresholdSelect 2 σ
            (algThreshold (toLex (0, 0)) 2 (tieBreakLex p.1.1 p.2.1))
            (tieBreakLex p.1.2 p.2.2) = S
          then ∑ i ∈ S, p.1.2 i else 0 := by funext p; simp
  rw [hrepr]
  refine Finset.measurable_sum _ fun S _ ↦ Measurable.ite ?_
    (Finset.measurable_sum S fun i _ ↦ measurable_tbReal i) measurable_const
  have heq : {p : TieBreakCfg n |
        onlineThresholdSelect 2 σ
          (algThreshold (toLex (0, 0)) 2 (tieBreakLex p.1.1 p.2.1))
          (tieBreakLex p.1.2 p.2.2) = S} =
      {p | ((List.finRange n).map σ).foldl (fun A i ↦
        if algThreshold (toLex (0, 0)) 2 (tieBreakLex p.1.1 p.2.1) <
            tieBreakLex p.1.2 p.2.2 i ∧ A.card < 2
          then insert i A else A) ∅ = S} := by
    ext p; simp [onlineThresholdSelect_def, List.foldl_map]
  rw [heq]; exact measurableSet_foldl_tieBreak ((List.finRange n).map σ) ∅ S

private lemma ae_pi_coord_ne {ι β : Type*} [Fintype ι]
    [MeasurableSpace β] [MeasurableEq β] (μ : ι → MeasureTheory.Measure β)
    [∀ i, MeasureTheory.IsProbabilityMeasure (μ i)] {i j : ι} (hij : i ≠ j)
    [MeasureTheory.NullSingletonClass (μ j)] :
    ∀ᵐ f : ι → β ∂(MeasureTheory.Measure.pi μ), f i ≠ f j := by
  classical
  let p : ι → Prop := fun k ↦ k ≠ j
  have hmp := MeasureTheory.measurePreserving_piEquivPiSubtypeProd μ p
  let i' : Subtype p := ⟨i, hij⟩
  let j' : {k // ¬ p k} := ⟨j, not_not.mpr rfl⟩
  have hS : MeasurableSet {q : (∀ k : Subtype p, β) × (∀ k : {k // ¬ p k}, β) |
      q.1 i' ≠ q.2 j'} :=
    (measurableSet_eq_fun ((measurable_pi_apply i').comp measurable_fst)
      ((measurable_pi_apply j').comp measurable_snd)).compl
  have hae : ∀ᵐ q ∂((MeasureTheory.Measure.pi fun k : Subtype p ↦ μ k).prod
      (MeasureTheory.Measure.pi fun k : {k // ¬ p k} ↦ μ k)), q.1 i' ≠ q.2 j' := by
    rw [MeasureTheory.Measure.ae_prod_iff_ae_ae hS]
    refine Filter.Eventually.of_forall fun x ↦ ?_
    filter_upwards [MeasureTheory.Measure.ae_eval_ne
      (fun k : {k // ¬ p k} ↦ μ k) j' (x i')] with y hy
    exact hy.symm
  exact hmp.quasiMeasurePreserving.tendsto_ae.eventually hae

/-- For independent atomless (`NullSingletonClass`) probability measures, all `2n` sample and
realization coordinates are almost surely pairwise distinct. -/
theorem ae_injective_sum_elim {n : ℕ} {β : Type*} [MeasurableSpace β] [MeasurableEq β]
    (μ : Fin n → MeasureTheory.Measure β)
    [∀ i, MeasureTheory.IsProbabilityMeasure (μ i)]
    [∀ i, MeasureTheory.NullSingletonClass (μ i)] :
    ∀ᵐ sr : (Fin n → β) × (Fin n → β)
      ∂((MeasureTheory.Measure.pi μ).prod (MeasureTheory.Measure.pi μ)),
      Function.Injective (Sum.elim sr.1 sr.2) := by
  let μ' : Fin n ⊕ Fin n → MeasureTheory.Measure β := Sum.elim μ μ
  have : ∀ a, MeasureTheory.IsProbabilityMeasure (μ' a) := fun a ↦ by
    rcases a with i | i <;> dsimp [μ'] <;> infer_instance
  have : ∀ a, MeasureTheory.NullSingletonClass (μ' a) := fun a ↦ by
    rcases a with i | i <;> dsimp [μ'] <;> infer_instance
  have hmp := MeasureTheory.measurePreserving_sumPiEquivProdPi_symm μ'
  have hall : ∀ᵐ f : Fin n ⊕ Fin n → β ∂(MeasureTheory.Measure.pi μ'),
      ∀ a b : Fin n ⊕ Fin n, f a = f b → a = b := by
    rw [Filter.eventually_all]; intro a; rw [Filter.eventually_all]; intro b
    by_cases hab : a = b
    · subst hab; exact Filter.Eventually.of_forall fun _ _ ↦ rfl
    · filter_upwards [ae_pi_coord_ne μ' hab] with f hf heq; exact absurd heq hf
  have hmu_eq :
      (MeasureTheory.Measure.pi fun i ↦ μ' (Sum.inl i)).prod
        (MeasureTheory.Measure.pi fun i ↦ μ' (Sum.inr i)) =
      (MeasureTheory.Measure.pi μ).prod (MeasureTheory.Measure.pi μ) := rfl
  have hae := hmp.quasiMeasurePreserving.tendsto_ae.eventually hall
  rw [hmu_eq] at hae
  filter_upwards [hae] with sr hsr a b heq
  apply hsr
  rw [MeasurableEquiv.coe_sumPiEquivProdPi_symm]
  rcases a with i | i <;> rcases b with j | j <;> exact heq

/-- Measurable equivalence regrouping sample/realization and tie-breaker pairs. -/
def pairSwapEquiv :
    (ℝ × ℝ) × (unitInterval × unitInterval) ≃ᵐ
      (ℝ × unitInterval) × (ℝ × unitInterval) where
  toFun x := ((x.1.1, x.2.1), (x.1.2, x.2.2))
  invFun y := ((y.1.1, y.2.1), (y.1.2, y.2.2))
  left_inv _ := rfl
  right_inv _ := rfl
  measurable_toFun :=
    ((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd)).prodMk
      ((measurable_snd.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd))
  measurable_invFun :=
    ((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd)).prodMk
      ((measurable_snd.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd))

/-- Measurable equivalence regrouping `n` item-wise sample/realization/tie-breaker quadruples
into a `TieBreakCfg n` pair of tuples. -/
def cfgTupleEquiv (n : ℕ) :
    (Fin n → (ℝ × unitInterval) × (ℝ × unitInterval)) ≃ᵐ TieBreakCfg n where
  toFun γ := ((fun i ↦ (γ i).1.1, fun i ↦ (γ i).2.1),
    (fun i ↦ (γ i).1.2, fun i ↦ (γ i).2.2))
  invFun p i := ((p.1.1 i, p.2.1 i), (p.1.2 i, p.2.2 i))
  left_inv _ := rfl
  right_inv _ := rfl
  measurable_toFun :=
    ((Measurable.of_eval fun i ↦ measurable_fst.comp (measurable_fst.comp (measurable_pi_apply i)))
      |>.prodMk (Measurable.of_eval fun i ↦
        measurable_fst.comp (measurable_snd.comp (measurable_pi_apply i)))).prodMk
      ((Measurable.of_eval fun i ↦
        measurable_snd.comp (measurable_fst.comp (measurable_pi_apply i))).prodMk
        (Measurable.of_eval fun i ↦
          measurable_snd.comp (measurable_snd.comp (measurable_pi_apply i))))
  measurable_invFun := Measurable.of_eval fun i ↦
    (((measurable_pi_apply i).comp (measurable_fst.comp measurable_fst)).prodMk
      ((measurable_pi_apply i).comp (measurable_fst.comp measurable_snd))).prodMk
    (((measurable_pi_apply i).comp (measurable_snd.comp measurable_fst)).prodMk
      ((measurable_pi_apply i).comp (measurable_snd.comp measurable_snd)))

/-- Joint item distribution `D i` on `ℝ × ℝ` paired with independent `[0, 1]` tie-breakers. -/
noncomputable def liftedPairMeasure {n : ℕ}
    (D : Fin n → MeasureTheory.Measure (ℝ × ℝ))
    (i : Fin n) : MeasureTheory.Measure ((ℝ × unitInterval) × (ℝ × unitInterval)) :=
  ((D i).prod ((volume : MeasureTheory.Measure unitInterval).prod volume)).map pairSwapEquiv

instance instIsProbabilityMeasureLiftedPair {n : ℕ}
    (D : Fin n → MeasureTheory.Measure (ℝ × ℝ))
    [∀ i, MeasureTheory.IsProbabilityMeasure (D i)] (i : Fin n) :
    MeasureTheory.IsProbabilityMeasure (liftedPairMeasure D i) := by
  dsimp only [liftedPairMeasure]; infer_instance

private lemma liftedPairMeasure_swap {n : ℕ}
    (D : Fin n → MeasureTheory.Measure (ℝ × ℝ))
    (hD_swap : ∀ i, MeasureTheory.Measure.map Prod.swap (D i) = D i) (i : Fin n) :
    MeasureTheory.Measure.map Prod.swap (liftedPairMeasure D i) = liftedPairMeasure D i := by
  dsimp only [liftedPairMeasure]
  rw [MeasureTheory.Measure.map_map measurable_swap pairSwapEquiv.measurable]
  have hcomp : (Prod.swap ∘ pairSwapEquiv) = (pairSwapEquiv ∘ Prod.map Prod.swap Prod.swap) := by
    ext ⟨⟨s, r⟩, ⟨u, v⟩⟩ <;> rfl
  rw [hcomp, ← MeasureTheory.Measure.map_map pairSwapEquiv.measurable
    (measurable_swap.prodMap measurable_swap),
    ← MeasureTheory.Measure.map_prod_map _ _ measurable_swap measurable_swap,
    hD_swap i, MeasureTheory.Measure.prod_swap]

/-- `cfgTupleEquiv n` pushes `Measure.pi (liftedPairMeasure D)` onto the product of the joint
sample-realization law with `unitTieBreakMeasure n`. -/
theorem measurePreserving_cfgTupleEquiv {n : ℕ}
    (D : Fin n → MeasureTheory.Measure (ℝ × ℝ))
    [∀ i, MeasureTheory.IsProbabilityMeasure (D i)] :
    MeasureTheory.MeasurePreserving (cfgTupleEquiv n)
      (MeasureTheory.Measure.pi (liftedPairMeasure D))
      (((MeasureTheory.Measure.pi D).map
          (MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin n))).prod
        (unitTieBreakMeasure n)) := by
  let ν : MeasureTheory.Measure unitInterval := volume
  let e₁ := MeasurableEquiv.piCongrRight (fun _ : Fin n ↦ pairSwapEquiv.symm)
  let e₂ := MeasurableEquiv.arrowProdEquivProdArrow (ℝ × ℝ) (unitInterval × unitInterval) (Fin n)
  let e₃ := Prod.map (MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin n))
    (MeasurableEquiv.arrowProdEquivProdArrow unitInterval unitInterval (Fin n))
  have hmp₁ : MeasureTheory.MeasurePreserving e₁
      (MeasureTheory.Measure.pi (liftedPairMeasure D))
      (MeasureTheory.Measure.pi (fun i ↦ (D i).prod (ν.prod ν))) := by
    refine ⟨e₁.measurable, ?_⟩
    change (MeasureTheory.Measure.pi (liftedPairMeasure D)).map
        (fun γ i ↦ pairSwapEquiv.symm (γ i)) = _
    rw [MeasureTheory.Measure.pi_map_pi (fun i ↦ pairSwapEquiv.symm.measurable.aemeasurable)]
    congr 1; funext i; dsimp only [liftedPairMeasure]
    rw [MeasureTheory.Measure.map_map pairSwapEquiv.symm.measurable pairSwapEquiv.measurable]
    simp [ν]
  have hmp₂ := MeasureTheory.measurePreserving_arrowProdEquivProdArrow
    (ℝ × ℝ) (unitInterval × unitInterval) (Fin n) D (fun _ ↦ ν.prod ν)
  have hmp₃ : MeasureTheory.MeasurePreserving e₃
      ((MeasureTheory.Measure.pi D).prod (MeasureTheory.Measure.pi (fun _ : Fin n ↦ ν.prod ν)))
      (((MeasureTheory.Measure.pi D).map
        (MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin n))).prod (unitTieBreakMeasure n)) :=
    (⟨(MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin n)).measurable, rfl⟩ :
        MeasureTheory.MeasurePreserving _ _ _).prod
      (MeasureTheory.measurePreserving_arrowProdEquivProdArrow unitInterval unitInterval (Fin n)
        (fun _ ↦ ν) (fun _ ↦ ν))
  have heq : (e₃ ∘ e₂ ∘ e₁) = cfgTupleEquiv n := by funext γ; rfl
  rw [← heq]; exact (hmp₃.comp hmp₂).comp hmp₁

/-- Almost-everywhere nonnegativity of sample and realization coordinates under `Measure.pi D`. -/
theorem ae_pi_pair_nonneg {n : ℕ}
    (D : Fin n → MeasureTheory.Measure (ℝ × ℝ))
    [∀ i, MeasureTheory.IsProbabilityMeasure (D i)]
    (hD_nonneg : ∀ i, ∀ᵐ p ∂(D i), 0 ≤ p.1 ∧ 0 ≤ p.2) :
    ∀ᵐ sr : (Fin n → ℝ) × (Fin n → ℝ)
      ∂((MeasureTheory.Measure.pi D).map
        (MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin n))),
      ∀ i : Fin n, 0 ≤ sr.1 i ∧ 0 ≤ sr.2 i := by
  have hpi : ∀ᵐ f : Fin n → ℝ × ℝ ∂(MeasureTheory.Measure.pi D),
      ∀ i : Fin n, 0 ≤ (f i).1 ∧ 0 ≤ (f i).2 := by
    rw [Filter.eventually_all]
    exact fun i ↦
      (MeasureTheory.measurePreserving_eval D i).quasiMeasurePreserving.tendsto_ae.eventually
        (hD_nonneg i)
  rw [(MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin n)).measurableEmbedding.ae_map_iff]
  filter_upwards [hpi] with f hf i; exact hf i

/-- Almost-everywhere nonnegativity of realization coordinates under
`(Measure.pi μ).prod (Measure.pi μ)`. -/
theorem ae_pi_real_nonneg {n : ℕ}
    (μ : Fin n → MeasureTheory.Measure ℝ)
    [∀ i, MeasureTheory.IsProbabilityMeasure (μ i)]
    (hμ_nonneg : ∀ i, ∀ᵐ x ∂(μ i), 0 ≤ x) :
    ∀ᵐ sr : (Fin n → ℝ) × (Fin n → ℝ)
      ∂((MeasureTheory.Measure.pi μ).prod (MeasureTheory.Measure.pi μ)),
      ∀ i : Fin n, 0 ≤ sr.2 i := by
  have hpi : ∀ᵐ r : Fin n → ℝ ∂(MeasureTheory.Measure.pi μ), ∀ i : Fin n, 0 ≤ r i := by
    rw [Filter.eventually_all]
    exact fun i ↦
      (MeasureTheory.measurePreserving_eval μ i).quasiMeasurePreserving.tendsto_ae.eventually
        (hμ_nonneg i)
  exact MeasureTheory.measurePreserving_snd.quasiMeasurePreserving.tendsto_ae.eventually hpi

/-- Almost-everywhere nonnegativity of pairs under `ν.prod ν`. -/
theorem ae_prod_self_nonneg (ν : MeasureTheory.Measure ℝ)
    [MeasureTheory.IsProbabilityMeasure ν] (hν : ∀ᵐ x ∂ν, 0 ≤ x) :
    ∀ᵐ p ∂(ν.prod ν), 0 ≤ p.1 ∧ 0 ≤ p.2 := by
  have hset : MeasurableSet {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2} :=
    (measurableSet_le measurable_const measurable_fst).inter
      (measurableSet_le measurable_const measurable_snd)
  rw [MeasureTheory.Measure.ae_prod_iff_ae_ae hset]
  filter_upwards [hν] with x hx
  filter_upwards [hν] with y hy
  exact ⟨hx, hy⟩

private lemma ae_good_cfg {n : ℕ}
    (D : Fin n → MeasureTheory.Measure (ℝ × ℝ))
    [∀ i, MeasureTheory.IsProbabilityMeasure (D i)]
    (hD_nonneg : ∀ i, ∀ᵐ p ∂(D i), 0 ≤ p.1 ∧ 0 ≤ p.2) :
    ∀ᵐ γ : Fin n → (ℝ × unitInterval) × (ℝ × unitInterval)
      ∂(MeasureTheory.Measure.pi (liftedPairMeasure D)),
      (∀ i : Fin n, 0 ≤ (γ i).1.1 ∧ 0 ≤ (γ i).2.1) ∧
        Function.Injective (Sum.elim (fun i ↦ (γ i).1.2) (fun i ↦ (γ i).2.2)) := by
  have hae_inj_tie : ∀ᵐ uv : (Fin n → unitInterval) × (Fin n → unitInterval)
      ∂(unitTieBreakMeasure n), Function.Injective (Sum.elim uv.1 uv.2) :=
    ae_injective_sum_elim (fun _ : Fin n ↦ (volume : MeasureTheory.Measure unitInterval))
  have hae_good_P :=
    (MeasureTheory.measurePreserving_fst.quasiMeasurePreserving.tendsto_ae.eventually
      (ae_pi_pair_nonneg D hD_nonneg)).and
    (MeasureTheory.measurePreserving_snd.quasiMeasurePreserving.tendsto_ae.eventually hae_inj_tie)
  exact (measurePreserving_cfgTupleEquiv D).quasiMeasurePreserving.tendsto_ae.eventually
    hae_good_P

private def flipCfg {n : ℕ} (b : Fin n → Bool)
    (γ : Fin n → (ℝ × unitInterval) × (ℝ × unitInterval)) :
    Fin n → (ℝ × unitInterval) × (ℝ × unitInterval) :=
  fun i ↦ if b i then γ i else Prod.swap (γ i)

private lemma measurable_flipCfg {n : ℕ} (b : Fin n → Bool) :
    Measurable (flipCfg (n := n) b) :=
  Measurable.of_eval fun i ↦ by
    dsimp only [flipCfg]; cases b i
    · exact measurable_swap.comp (measurable_pi_apply i)
    · exact measurable_pi_apply i

private noncomputable def alignFlipEquiv {n : ℕ}
    (γ : Fin n → (ℝ × unitInterval) × (ℝ × unitInterval)) :
    (Fin n → Bool) ≃ (Fin n → Bool) where
  toFun b i := if toLex (γ i).2 < toLex (γ i).1 then b i else !b i
  invFun b i := if toLex (γ i).2 < toLex (γ i).1 then b i else !b i
  left_inv b := by funext i; dsimp only; split_ifs <;> simp
  right_inv b := by funext i; dsimp only; split_ifs <;> simp

private noncomputable def swapSum {n : ℕ} (s₀ r₀ : Fin n → ℝ ×ₗ unitInterval) :
    Fin n ⊕ Fin n → Fin n ⊕ Fin n :=
  Sum.elim
    (fun i ↦ if s₀ i ≤ r₀ i then Sum.inr i else Sum.inl i)
    (fun i ↦ if s₀ i ≤ r₀ i then Sum.inl i else Sum.inr i)

private lemma swapSum_involutive {n : ℕ} (s₀ r₀ : Fin n → ℝ ×ₗ unitInterval) :
    Function.Involutive (swapSum s₀ r₀) := by
  intro a
  rcases a with i | i <;> simp only [swapSum, Sum.elim_inl, Sum.elim_inr] <;>
    split_ifs with h <;> simp [h]

private lemma flipCfg_align_coord {n : ℕ}
    (γ : Fin n → (ℝ × unitInterval) × (ℝ × unitInterval))
    (hne : ∀ i : Fin n, toLex (γ i).1 ≠ toLex (γ i).2)
    (b : Fin n → Bool) (i : Fin n) :
    let y : Fin n → ℝ ×ₗ unitInterval := fun j ↦ max (toLex (γ j).1) (toLex (γ j).2)
    let z : Fin n → ℝ ×ₗ unitInterval := fun j ↦ min (toLex (γ j).1) (toLex (γ j).2)
    toLex (flipCfg (alignFlipEquiv γ b) γ i).1 = twoPointSample y z b i ∧
      toLex (flipCfg (alignFlipEquiv γ b) γ i).2 = twoPointRealization y z b i := by
  dsimp only; rw [twoPointSample_def, twoPointRealization_def]; dsimp only [flipCfg, alignFlipEquiv]
  by_cases hlt : toLex (γ i).2 < toLex (γ i).1
  · cases hbi : b i <;> simp [hlt, hbi, max_eq_left hlt.le, min_eq_right hlt.le]
  · have hgt : toLex (γ i).1 < toLex (γ i).2 := lt_of_le_of_ne (not_lt.mp hlt) (hne i)
    cases hbi : b i <;> simp [hlt, hbi, max_eq_right hgt.le, min_eq_left hgt.le]

private lemma good_cfg_pointwise {n : ℕ}
    (h_tp : ∀ {y z : Fin n → ℝ ×ₗ unitInterval}, (∀ i, z i < y i) →
      Function.Injective (Sum.elim y z) → ∀ (w : ℝ ×ₗ unitInterval → ℝ),
      (n = 1 → (∀ i, toLex (0, (0 : unitInterval)) ≤ z i) ∧ w (toLex (0, 0)) = 0) →
      (∀ a, 0 ≤ w a) → Monotone w → ∀ (σ : Equiv.Perm (Fin n)),
      (∫ b : Fin n → Bool,
          ∑ i ∈ prophetSelect 2 (twoPointRealization y z b),
            w (twoPointRealization y z b i)
        ∂(uniformOn (Set.univ : Set (Fin n → Bool)))) ≤
      2 * (∫ b : Fin n → Bool,
          ∑ i ∈ onlineThresholdSelect 2 σ
              (algThreshold (toLex (0, (0 : unitInterval))) 2 (twoPointSample y z b))
              (twoPointRealization y z b),
            w (twoPointRealization y z b i)
        ∂(uniformOn (Set.univ : Set (Fin n → Bool)))))
    (γ : Fin n → (ℝ × unitInterval) × (ℝ × unitInterval))
    (hnonneg : ∀ i, 0 ≤ (γ i).1.1 ∧ 0 ≤ (γ i).2.1)
    (hinj_uv : Function.Injective
      (Sum.elim (fun i ↦ (γ i).1.2) (fun i ↦ (γ i).2.2)))
    (σ : Equiv.Perm (Fin n)) :
    (∫ b : Fin n → Bool,
        ∑ i ∈ prophetSelect 2 (fun i ↦ (flipCfg b γ i).2.1),
          (flipCfg b γ i).2.1
      ∂(uniformOn (Set.univ : Set (Fin n → Bool)))) ≤
    2 * (∫ b : Fin n → Bool,
        ∑ i ∈ onlineThresholdSelect 2 σ
            (algThreshold (toLex (0, 0)) 2 (fun i ↦ toLex (flipCfg b γ i).1))
            (fun i ↦ toLex (flipCfg b γ i).2),
          (flipCfg b γ i).2.1
      ∂(uniformOn (Set.univ : Set (Fin n → Bool)))) := by
  let s₀ : Fin n → ℝ ×ₗ unitInterval := fun i ↦ toLex (γ i).1
  let r₀ : Fin n → ℝ ×ₗ unitInterval := fun i ↦ toLex (γ i).2
  let y : Fin n → ℝ ×ₗ unitInterval := fun i ↦ max (s₀ i) (r₀ i)
  let z : Fin n → ℝ ×ₗ unitInterval := fun i ↦ min (s₀ i) (r₀ i)
  have hne : ∀ i : Fin n, s₀ i ≠ r₀ i := by
    intro i heq
    have h2 : (γ i).1.2 = (γ i).2.2 :=
      congrArg (fun x : ℝ ×ₗ unitInterval ↦ (ofLex x).2) heq
    exact absurd (hinj_uv (a₁ := Sum.inl i) (a₂ := Sum.inr i) (by simp [h2])) Sum.inl_ne_inr
  have hyz : ∀ i, z i < y i := fun i ↦ min_lt_max.mpr (hne i)
  have hinj_sr₀ : Function.Injective (Sum.elim s₀ r₀) := fun a b h ↦ hinj_uv <| by
    have h2 := congrArg (fun x : ℝ ×ₗ unitInterval ↦ (ofLex x).2) h
    rcases a with a | a <;> rcases b with b | b <;> simpa [s₀, r₀] using h2
  let eswap : Fin n ⊕ Fin n ≃ Fin n ⊕ Fin n :=
    { toFun := swapSum s₀ r₀, invFun := swapSum s₀ r₀,
      left_inv := swapSum_involutive s₀ r₀, right_inv := swapSum_involutive s₀ r₀ }
  have hsum_eq : Sum.elim y z = Sum.elim s₀ r₀ ∘ eswap := by
    funext a
    rcases a with i | i <;>
      simp only [Function.comp_apply, eswap, Equiv.coe_fn_mk, swapSum,
        Sum.elim_inl, Sum.elim_inr, y, z] <;> split_ifs with h
    · exact max_eq_right h
    · exact max_eq_left (le_of_lt (not_le.mp h))
    · exact min_eq_left h
    · exact min_eq_right (le_of_lt (not_le.mp h))
  have hinj_yz : Function.Injective (Sum.elim y z) := by
    rw [hsum_eq]; exact hinj_sr₀.comp eswap.injective
  let w : ℝ ×ₗ unitInterval → ℝ := fun x ↦ max (ofLex x).1 0
  have hw_nonneg : ∀ x, 0 ≤ w x := fun x ↦ le_max_right _ 0
  have hw_mono : Monotone w := fun a b hab ↦ max_le_max_right 0 (Prod.Lex.monotone_fst a b hab)
  have hdflt : n = 1 → (∀ i, toLex (0, (0 : unitInterval)) ≤ z i) ∧ w (toLex (0, 0)) = 0 :=
    fun _ ↦ ⟨fun i ↦ le_min
      (Prod.Lex.toLex_le_toLex'.mpr ⟨(hnonneg i).1, fun _ ↦ unitInterval.nonneg _⟩)
      (Prod.Lex.toLex_le_toLex'.mpr ⟨(hnonneg i).2, fun _ ↦ unitInterval.nonneg _⟩),
      max_eq_right le_rfl⟩
  have htp := h_tp hyz hinj_yz w hdflt hw_nonneg hw_mono σ
  let τ := alignFlipEquiv γ
  have halign : ∀ b : Fin n → Bool,
      (fun i ↦ toLex (flipCfg (τ b) γ i).1) = twoPointSample y z b ∧
      (fun i ↦ toLex (flipCfg (τ b) γ i).2) = twoPointRealization y z b := fun b ↦
    ⟨funext fun i ↦ (flipCfg_align_coord γ hne b i).1,
      funext fun i ↦ (flipCfg_align_coord γ hne b i).2⟩
  have hw_real : ∀ (b : Fin n → Bool) (i : Fin n),
      w (twoPointRealization y z b i) = (flipCfg (τ b) γ i).2.1 := fun b i ↦ by
    rw [← (halign b).2]; dsimp only [w, flipCfg]
    cases τ b i <;> [exact max_eq_left (hnonneg i).1; exact max_eq_left (hnonneg i).2]
  have hflip_nonneg : ∀ (b : Fin n → Bool) (i : Fin n), 0 ≤ (flipCfg b γ i).2.1 := fun b i ↦ by
    dsimp only [flipCfg]; cases b i <;> [exact (hnonneg i).1; exact (hnonneg i).2]
  have hre_p : (∫ b : Fin n → Bool,
        ∑ i ∈ prophetSelect 2 (fun i ↦ (flipCfg b γ i).2.1), (flipCfg b γ i).2.1
      ∂(uniformOn (Set.univ : Set (Fin n → Bool)))) =
      ∫ b : Fin n → Bool,
        ∑ i ∈ prophetSelect 2 (twoPointRealization y z b), w (twoPointRealization y z b i)
      ∂(uniformOn (Set.univ : Set (Fin n → Bool))) := by
    rw [integral_uniformOn_bool, integral_uniformOn_bool]; congr 1; rw [← Equiv.sum_comp τ]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [← sum_prophetSelect_tieBreakLex (hflip_nonneg (τ b)) (fun i ↦ (flipCfg (τ b) γ i).2.2),
      show tieBreakLex (fun i ↦ (flipCfg (τ b) γ i).2.1) (fun i ↦ (flipCfg (τ b) γ i).2.2) =
        fun i ↦ toLex (flipCfg (τ b) γ i).2 from rfl, (halign b).2]
    exact Finset.sum_congr rfl fun i _ ↦ (hw_real b i).symm
  have hre_q : (∫ b : Fin n → Bool,
        ∑ i ∈ onlineThresholdSelect 2 σ
            (algThreshold (toLex (0, 0)) 2 (fun i ↦ toLex (flipCfg b γ i).1))
            (fun i ↦ toLex (flipCfg b γ i).2), (flipCfg b γ i).2.1
      ∂(uniformOn (Set.univ : Set (Fin n → Bool)))) =
      ∫ b : Fin n → Bool,
        ∑ i ∈ onlineThresholdSelect 2 σ
            (algThreshold (toLex (0, 0)) 2 (twoPointSample y z b))
            (twoPointRealization y z b), w (twoPointRealization y z b i)
      ∂(uniformOn (Set.univ : Set (Fin n → Bool))) := by
    rw [integral_uniformOn_bool, integral_uniformOn_bool]; congr 1; rw [← Equiv.sum_comp τ]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [(halign b).1, (halign b).2]; exact Finset.sum_congr rfl fun i _ ↦ (hw_real b i).symm
  rw [hre_p, hre_q]; exact htp

private lemma lintegral_avg_flipCfg {n : ℕ}
    (D' : Fin n → MeasureTheory.Measure ((ℝ × unitInterval) × (ℝ × unitInterval)))
    [∀ i, MeasureTheory.IsProbabilityMeasure (D' i)]
    (hD'_swap : ∀ i, MeasureTheory.Measure.map Prod.swap (D' i) = D' i)
    {g : (Fin n → (ℝ × unitInterval) × (ℝ × unitInterval)) → ℝ≥0∞}
    (hg : Measurable g) :
    ∫⁻ γ, g γ ∂(MeasureTheory.Measure.pi D') =
      ∫⁻ γ, (∫⁻ b : Fin n → Bool, g (flipCfg b γ)
        ∂(uniformOn (Set.univ : Set (Fin n → Bool)))) ∂(MeasureTheory.Measure.pi D') := by
  let U : MeasureTheory.Measure (Fin n → Bool) := uniformOn Set.univ
  have hflip_mp : ∀ b : Fin n → Bool,
      MeasureTheory.Measure.map (flipCfg b) (MeasureTheory.Measure.pi D') =
        MeasureTheory.Measure.pi D' := by
    intro b
    let step : Fin n → ((ℝ × unitInterval) × (ℝ × unitInterval)) →
        ((ℝ × unitInterval) × (ℝ × unitInterval)) :=
      fun i x ↦ if b i then x else Prod.swap x
    change (MeasureTheory.Measure.pi D').map (fun γ i ↦ step i (γ i)) = _
    rw [MeasureTheory.Measure.pi_map_pi (fun i ↦ by
      cases hb : b i <;> simp only [step, hb, Bool.false_eq_true, ↓reduceIte]
      · exact measurable_swap.aemeasurable
      · exact measurable_id.aemeasurable)]
    congr 1; funext i
    cases hb : b i
    · simpa [step, hb] using hD'_swap i
    · simp [step, hb]
  have hterm : ∀ b : Fin n → Bool,
      ∫⁻ γ, g γ ∂(MeasureTheory.Measure.pi D') =
        ∫⁻ γ, g (flipCfg b γ) ∂(MeasureTheory.Measure.pi D') := by
    intro b; conv_lhs => rw [← hflip_mp b]
    exact MeasureTheory.lintegral_map hg (measurable_flipCfg b)
  have hlin_sum : ∀ s : Finset (Fin n → Bool),
      (∑ b ∈ s, ∫⁻ γ, g (flipCfg b γ) * U {b} ∂(MeasureTheory.Measure.pi D')) =
        ∫⁻ γ, (∑ b ∈ s, g (flipCfg b γ) * U {b}) ∂(MeasureTheory.Measure.pi D') := by
    intro s; classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      have ha_meas : Measurable (fun γ ↦ g (flipCfg a γ) * U {a}) :=
        (hg.comp (measurable_flipCfg a)).mul_const _
      rw [ih, ← MeasureTheory.lintegral_add_left ha_meas]
  calc
    ∫⁻ γ, g γ ∂(MeasureTheory.Measure.pi D')
      = (∫⁻ γ, g γ ∂(MeasureTheory.Measure.pi D')) * (∑ b : Fin n → Bool, U {b}) := by
        simp [U, MeasureTheory.measure_univ]
    _ = ∑ b : Fin n → Bool, ∫⁻ γ, g (flipCfg b γ) * U {b} ∂(MeasureTheory.Measure.pi D') := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [hterm b, ← MeasureTheory.lintegral_mul_const' (U {b}) _
          (MeasureTheory.measure_ne_top U {b})]
    _ = ∫⁻ γ, (∑ b : Fin n → Bool, g (flipCfg b γ) * U {b}) ∂(MeasureTheory.Measure.pi D') :=
        hlin_sum Finset.univ
    _ = ∫⁻ γ, (∫⁻ b : Fin n → Bool, g (flipCfg b γ) ∂U) ∂(MeasureTheory.Measure.pi D') :=
        MeasureTheory.lintegral_congr fun γ ↦
          (MeasureTheory.lintegral_fintype (fun b ↦ g (flipCfg b γ))).symm

/-- Integrating a first-coordinate function against `μ.prod ν` for a probability measure `ν`. -/
theorem lintegral_comp_fst {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : MeasureTheory.Measure α)
    (ν : MeasureTheory.Measure β) [MeasureTheory.IsProbabilityMeasure ν]
    {F : α → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ p : α × β, F p.1 ∂(μ.prod ν) = ∫⁻ a : α, F a ∂μ := by
  rw [MeasureTheory.lintegral_prod (fun p : α × β ↦ F p.1) (hF.comp measurable_fst).aemeasurable]
  simp [MeasureTheory.lintegral_const, MeasureTheory.measure_univ]

/-- Bochner integrating a first-coordinate function against `μ.prod ν` for a probability measure
`ν`. -/
theorem integral_comp_fst {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : MeasureTheory.Measure α) [MeasureTheory.SFinite μ]
    (ν : MeasureTheory.Measure β) [MeasureTheory.IsProbabilityMeasure ν]
    {F : α → ℝ} (hF : MeasureTheory.Integrable F μ) :
    ∫ p : α × β, F p.1 ∂(μ.prod ν) = ∫ a : α, F a ∂μ := by
  rw [MeasureTheory.integral_prod (fun p : α × β ↦ F p.1) (hF.comp_fst ν)]
  simp [MeasureTheory.integral_const, MeasureTheory.measureReal_def, MeasureTheory.measure_univ]

private lemma f_prop_cfgTupleEquiv {n : ℕ}
    (γ : Fin n → (ℝ × unitInterval) × (ℝ × unitInterval)) :
    ENNReal.ofReal (∑ i ∈ prophetSelect 2 (cfgTupleEquiv n γ).1.2, (cfgTupleEquiv n γ).1.2 i) =
      ENNReal.ofReal (∑ i ∈ prophetSelect 2 (fun i ↦ (γ i).2.1), (γ i).2.1) := rfl

private lemma f_gamb_cfgTupleEquiv {n : ℕ} (σ : Equiv.Perm (Fin n))
    (γ : Fin n → (ℝ × unitInterval) × (ℝ × unitInterval)) :
    ENNReal.ofReal (∑ i ∈ onlineThresholdSelect 2 σ
        (algThreshold (toLex (0, 0)) 2
          (tieBreakLex (cfgTupleEquiv n γ).1.1 (cfgTupleEquiv n γ).2.1))
        (tieBreakLex (cfgTupleEquiv n γ).1.2 (cfgTupleEquiv n γ).2.2),
      (cfgTupleEquiv n γ).1.2 i) =
    ENNReal.ofReal (∑ i ∈ onlineThresholdSelect 2 σ
        (algThreshold (toLex (0, 0)) 2 (fun i ↦ toLex (γ i).1))
        (fun i ↦ toLex (γ i).2), (γ i).2.1) := by
  have hs : tieBreakLex (cfgTupleEquiv n γ).1.1 (cfgTupleEquiv n γ).2.1 =
      fun i ↦ toLex (γ i).1 := by funext i; rfl
  have hr : tieBreakLex (cfgTupleEquiv n γ).1.2 (cfgTupleEquiv n γ).2.2 =
      fun i ↦ toLex (γ i).2 := by funext i; rfl
  rw [hs, hr]; rfl

/-- Reduction of extended-real pointwise `2`-competitiveness under `Prod.swap`-invariant joint
item distributions `D` to the two-point model on `ℝ ×ₗ unitInterval`. -/
theorem lintegral_flipCfg_prophet_le_two_gambler {n : ℕ}
    (h_tp : ∀ {y z : Fin n → ℝ ×ₗ unitInterval}, (∀ i, z i < y i) →
      Function.Injective (Sum.elim y z) → ∀ (w : ℝ ×ₗ unitInterval → ℝ),
      (n = 1 → (∀ i, toLex (0, (0 : unitInterval)) ≤ z i) ∧ w (toLex (0, 0)) = 0) →
      (∀ a, 0 ≤ w a) → Monotone w → ∀ (σ : Equiv.Perm (Fin n)),
      (∫ b : Fin n → Bool,
          ∑ i ∈ prophetSelect 2 (twoPointRealization y z b),
            w (twoPointRealization y z b i)
        ∂(uniformOn (Set.univ : Set (Fin n → Bool)))) ≤
      2 * (∫ b : Fin n → Bool,
          ∑ i ∈ onlineThresholdSelect 2 σ
              (algThreshold (toLex (0, (0 : unitInterval))) 2 (twoPointSample y z b))
              (twoPointRealization y z b),
            w (twoPointRealization y z b i)
        ∂(uniformOn (Set.univ : Set (Fin n → Bool)))))
    (D : Fin n → MeasureTheory.Measure (ℝ × ℝ))
    [∀ i, MeasureTheory.IsProbabilityMeasure (D i)]
    (hD_swap : ∀ i, MeasureTheory.Measure.map Prod.swap (D i) = D i)
    (hD_nonneg : ∀ i, ∀ᵐ p ∂(D i), 0 ≤ p.1 ∧ 0 ≤ p.2)
    (σ : Equiv.Perm (Fin n))
    {f_prop f_gamb : TieBreakCfg n → ℝ≥0∞}
    (hf_prop : ∀ p, f_prop p = ENNReal.ofReal (∑ i ∈ prophetSelect 2 p.1.2, p.1.2 i))
    (hf_gamb : ∀ p, f_gamb p = ENNReal.ofReal (∑ i ∈ onlineThresholdSelect 2 σ
      (algThreshold (toLex (0, 0)) 2 (tieBreakLex p.1.1 p.2.1))
      (tieBreakLex p.1.2 p.2.2), p.1.2 i))
    (hf_prop_meas : Measurable f_prop)
    (hf_gamb_meas : Measurable f_gamb) :
    ∫⁻ γ, f_prop (cfgTupleEquiv n γ) ∂(MeasureTheory.Measure.pi (liftedPairMeasure D)) ≤
      2 * ∫⁻ γ, f_gamb (cfgTupleEquiv n γ) ∂(MeasureTheory.Measure.pi (liftedPairMeasure D)) := by
  have hpoint_ae : ∀ᵐ γ ∂(MeasureTheory.Measure.pi (liftedPairMeasure D)),
      (∫⁻ b : Fin n → Bool, f_prop (cfgTupleEquiv n (flipCfg b γ))
        ∂(uniformOn (Set.univ : Set (Fin n → Bool)))) ≤
      2 * (∫⁻ b : Fin n → Bool, f_gamb (cfgTupleEquiv n (flipCfg b γ))
        ∂(uniformOn (Set.univ : Set (Fin n → Bool)))) := by
    filter_upwards [ae_good_cfg D hD_nonneg] with γ ⟨hnn, hinj⟩
    have hpt := good_cfg_pointwise h_tp γ hnn hinj σ
    have hnn_sum : ∀ (b : Fin n → Bool) (S : Finset (Fin n)),
        0 ≤ ∑ i ∈ S, (flipCfg b γ i).2.1 := fun b S ↦
      Finset.sum_nonneg fun i _ ↦ by
        dsimp only [flipCfg]; cases b i <;> [exact (hnn i).1; exact (hnn i).2]
    have hofReal := ENNReal.ofReal_le_ofReal hpt
    rw [MeasureTheory.ofReal_integral_eq_lintegral_ofReal MeasureTheory.Integrable.of_finite
        (Filter.Eventually.of_forall fun b ↦ hnn_sum b _),
      ENNReal.ofReal_mul (by norm_num),
      MeasureTheory.ofReal_integral_eq_lintegral_ofReal MeasureTheory.Integrable.of_finite
        (Filter.Eventually.of_forall fun b ↦ hnn_sum b _)] at hofReal
    have hrew_p : (fun b : Fin n → Bool ↦
          ENNReal.ofReal (∑ i ∈ prophetSelect 2 (fun i ↦ (flipCfg b γ i).2.1),
            (flipCfg b γ i).2.1)) =
        fun b ↦ f_prop (cfgTupleEquiv n (flipCfg b γ)) :=
      funext fun b ↦ by rw [hf_prop, f_prop_cfgTupleEquiv]
    have hrew_g : (fun b : Fin n → Bool ↦
          ENNReal.ofReal (∑ i ∈ onlineThresholdSelect 2 σ
            (algThreshold (toLex (0, 0)) 2 (fun i ↦ toLex (flipCfg b γ i).1))
            (fun i ↦ toLex (flipCfg b γ i).2), (flipCfg b γ i).2.1)) =
        fun b ↦ f_gamb (cfgTupleEquiv n (flipCfg b γ)) :=
      funext fun b ↦ by rw [hf_gamb, f_gamb_cfgTupleEquiv]
    rw [hrew_p, hrew_g, ENNReal.ofReal_ofNat] at hofReal; exact hofReal
  change (∫⁻ γ, (f_prop ∘ cfgTupleEquiv n) γ ∂(MeasureTheory.Measure.pi (liftedPairMeasure D))) ≤
    2 * (∫⁻ γ, (f_gamb ∘ cfgTupleEquiv n) γ ∂(MeasureTheory.Measure.pi (liftedPairMeasure D)))
  rw [lintegral_avg_flipCfg (liftedPairMeasure D) (liftedPairMeasure_swap D hD_swap)
      (hf_prop_meas.comp (cfgTupleEquiv n).measurable),
    lintegral_avg_flipCfg (liftedPairMeasure D) (liftedPairMeasure_swap D hD_swap)
      (hf_gamb_meas.comp (cfgTupleEquiv n).measurable),
    ← MeasureTheory.lintegral_const_mul' 2 _ (by simp)]
  exact MeasureTheory.lintegral_mono_ae hpoint_ae

/-- Lifting an extended-real `2`-competitiveness bound to a Bochner real-valued bound under
integrability. -/
theorem integral_le_two_mul_of_lintegral {Ω : Type*} [MeasurableSpace Ω]
    {μ : MeasureTheory.Measure Ω} [MeasureTheory.IsFiniteMeasure μ] {f g : Ω → ℝ}
    (hf_int : MeasureTheory.Integrable f μ) (hg_meas : Measurable g)
    (hg_nonneg : 0 ≤ᵐ[μ] g) (hg_le_f : g ≤ᵐ[μ] f)
    (hlint : ∫⁻ x, ENNReal.ofReal (f x) ∂μ ≤ 2 * ∫⁻ x, ENNReal.ofReal (g x) ∂μ) :
    ∫ x, f x ∂μ ≤ 2 * ∫ x, g x ∂μ := by
  have hf_nonneg : 0 ≤ᵐ[μ] f := hg_nonneg.trans hg_le_f
  have hg_int : MeasureTheory.Integrable g μ :=
    MeasureTheory.integrable_of_le_of_le hg_meas.aestronglyMeasurable hg_nonneg hg_le_f
      (MeasureTheory.integrable_const 0) hf_int
  have hg_int_nonneg : 0 ≤ ∫ x, g x ∂μ := MeasureTheory.integral_nonneg_of_ae hg_nonneg
  rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hf_int hf_nonneg,
    ← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hg_int hg_nonneg] at hlint
  have h2 : (2 : ℝ≥0∞) * ENNReal.ofReal (∫ x, g x ∂μ) = ENNReal.ofReal (2 * ∫ x, g x ∂μ) := by
    rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
  rw [h2] at hlint
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by norm_num) hg_int_nonneg)).mp hlint

end Papers.arxiv_2306_17716
