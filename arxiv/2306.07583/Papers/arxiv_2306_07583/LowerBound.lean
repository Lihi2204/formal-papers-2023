module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nils Fleischhacker, Kasper Green Larsen,
   Maciej Obremski, Mark Simkin, "Invertible Bloom Lookup Tables with Less Memory and
   Randomness", arXiv:2306.07583, https://arxiv.org/abs/2306.07583, DOI:
   https://doi.org/10.4230/LIPIcs.ESA.2024.54. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Cslib.Probability.PMF
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Finset.Card
import CslibFrontier.Foundations.Data.Nat.Choose.Real
import CslibFrontier.Probability.Chernoff
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Union
import CslibFrontier.Probability.Product
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lower Bound on the Size of Classic IBLTs (Section 4.3)

This module formalizes the lower bound on the number of cells `m` required by a classic
Goodrich–Mitzenmacher IBLT using `k` perfectly random distinct cell locations per key, from
Section 4.3 (`sec:lower`, `main.tex:646-680`) of Fleischhacker, Larsen, Obremski, and Simkin
(`arXiv:2306.07583`).

## Main definitions

* `Papers.arxiv_2306_07583.ClassicCellSubset`: a `k`-element subset of `[m]`.
* `Papers.arxiv_2306_07583.ClassicIBLTHash`: an assignment of `k` distinct cells in `[m]` to
  each of `n` keys.
* `Papers.arxiv_2306_07583.classicPeelStep`, `classicPeel`, `ClassicPeelSucceeds`: iterative
  peeling of a classic IBLT and the peeling-success event.

## Main results

* `Papers.arxiv_2306_07583.classicIBLT_kn_lt_cm_log_m`: if a classic `k`-hash IBLT of size `m`
  on `n ≥ 2` keys succeeds with probability at least `1 - δ` (`0 < δ ≤ 1/2`), then `2 ≤ m`,
  `1 ≤ k`, and `k * n < 24 * m * log₂ m` (via `Cslib.Probability.PMF.pi_sum_le_one_sub_mul`).
* `Papers.arxiv_2306_07583.classicIBLT_space_lower_bound`: under the same hypotheses,
  `m > n * log₂(1/δ) / (24 * log₂ n * log₂(n * log₂(1/δ))) ≥ ...` (`main.tex:676-679`).
-/

public section

namespace Papers.arxiv_2306_07583

open Finset Cslib.Probability.PMF

/-- A `k`-element subset of the `m` cells `Fin m` of a classic IBLT. -/
abbrev ClassicCellSubset (m k : ℕ) := {s : Finset (Fin m) // s.card = k}

/-- An assignment mapping each of `n` keys to `k` distinct cells in `Fin m`. -/
abbrev ClassicIBLTHash (n m k : ℕ) := Fin n → ClassicCellSubset m k

/-- One peeling round on remaining keys `R`: retain every key `i ∈ R` that collides with some
other remaining key `i' ∈ R` in every cell `j ∈ h i`. -/
def classicPeelStep {n m k : ℕ} (h : ClassicIBLTHash n m k) (R : Finset (Fin n)) :
    Finset (Fin n) :=
  R.filter fun i => ∀ j ∈ (h i).1, ∃ i' ∈ R, i' ≠ i ∧ j ∈ (h i').1

/-- Result of running `n` peeling rounds on all `n` keys. -/
def classicPeel {n m k : ℕ} (h : ClassicIBLTHash n m k) : Finset (Fin n) :=
  (classicPeelStep h)^[n] Finset.univ

/-- Peeling succeeds on a classic IBLT hash assignment `h` if all `n` keys are peeled. -/
def ClassicPeelSucceeds {n m k : ℕ} (h : ClassicIBLTHash n m k) : Prop :=
  classicPeel h = ∅

/-- `ClassicCellSubset m k` is nonempty whenever `k ≤ m`. -/
theorem nonempty_classicCellSubset {m k : ℕ} (hkm : k ≤ m) :
    Nonempty (ClassicCellSubset m k) := by
  have hle : k ≤ (Finset.univ : Finset (Fin m)).card := by simpa using hkm
  obtain ⟨s, _, hcard⟩ := Finset.exists_subset_card_eq hle
  exact ⟨⟨s, hcard⟩⟩

/-- `ClassicIBLTHash n m k` is nonempty whenever `k ≤ m`. -/
theorem nonempty_classicIBLTHash {n m k : ℕ} (hkm : k ≤ m) :
    Nonempty (ClassicIBLTHash n m k) := by
  obtain ⟨s⟩ := nonempty_classicCellSubset hkm
  exact ⟨fun _ => s⟩

private lemma card_classicCellSubset (m k : ℕ) :
    Fintype.card (ClassicCellSubset m k) = m.choose k := by
  rw [← Finset.card_univ]
  have heq : (Finset.univ : Finset (ClassicCellSubset m k)).card =
      (Finset.powersetCard k (Finset.univ : Finset (Fin m))).card := by
    refine Finset.card_bij (fun s _ => s.1) ?_ ?_ ?_
    · intro s _
      simp only [mem_powersetCard, Finset.subset_univ, true_and]
      exact s.2
    · intro _ _ _ _ h; exact Subtype.ext h
    · intro s hs
      simp only [mem_powersetCard, Finset.subset_univ, true_and] at hs
      exact ⟨⟨s, hs⟩, Finset.mem_univ _, rfl⟩
  rw [heq, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- If every key has at least one cell shared with no other key, peeling succeeds in one round. -/
theorem classicPeelSucceeds_of_unique_cell {n m k : ℕ} (hn : 1 ≤ n)
    (h : ClassicIBLTHash n m k)
    (huniq : ∀ i : Fin n, ∃ j ∈ (h i).1, ∀ i' : Fin n, i' ≠ i → j ∉ (h i').1) :
    ClassicPeelSucceeds h := by
  have hstep1 : classicPeelStep h Finset.univ = ∅ := by
    ext i
    simp only [classicPeelStep, mem_filter, mem_univ, true_and, notMem_empty, iff_false,
      not_forall, not_exists, not_and]
    obtain ⟨j, hj, hno⟩ := huniq i
    exact ⟨j, hj, fun i' hne => hno i' hne⟩
  have hstep_empty : classicPeelStep h ∅ = ∅ := by
    ext i
    simp [classicPeelStep]
  have hiter_empty : ∀ t : ℕ, (classicPeelStep h)^[t] ∅ = ∅ := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih => rw [Function.iterate_succ_apply', ih, hstep_empty]
  have hiter_pos : ∀ t : ℕ, 1 ≤ t → (classicPeelStep h)^[t] Finset.univ = ∅ := by
    intro t ht
    cases t with
    | zero => omega
    | succ k => rw [Function.iterate_succ_apply, hstep1, hiter_empty]
  exact hiter_pos n hn

/-- If every cell has count at least `2`, peeling cannot remove any key in round `1` and fails. -/
theorem not_classicPeelSucceeds_of_all_count_ge_two {n m k : ℕ} (hn : 1 ≤ n)
    (h : ClassicIBLTHash n m k)
    (hcnt : ∀ j : Fin m, 2 ≤ (Finset.univ.filter fun i : Fin n => j ∈ (h i).1).card) :
    ¬ ClassicPeelSucceeds h := by
  have hfix : classicPeelStep h Finset.univ = Finset.univ := by
    ext i
    simp only [classicPeelStep, mem_filter, mem_univ, true_and, iff_true]
    intro j hj
    have h2 := hcnt j
    have h1 : 1 < (Finset.univ.filter fun i' : Fin n => j ∈ (h i').1).card := by omega
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp h1
    simp only [mem_filter, mem_univ, true_and] at ha hb
    by_cases hai : a = i
    · exact ⟨b, fun hbi => hab (hai.trans hbi.symm), hb⟩
    · exact ⟨a, hai, ha⟩
  have hiter : ∀ t : ℕ, (classicPeelStep h)^[t] Finset.univ = Finset.univ := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih => rw [Function.iterate_succ_apply', ih, hfix]
  intro hsucc
  rw [ClassicPeelSucceeds, classicPeel, hiter n] at hsucc
  have hmem : (⟨0, hn⟩ : Fin n) ∈ (∅ : Finset (Fin n)) := hsucc ▸ Finset.mem_univ _
  exact Finset.notMem_empty _ hmem

/-- If `k = 0` and `n ≥ 1`, peeling fails on every hash assignment. -/
theorem not_classicPeelSucceeds_of_k_eq_zero {n m : ℕ} (hn : 1 ≤ n)
    (h : ClassicIBLTHash n m 0) : ¬ ClassicPeelSucceeds h := by
  have hfix : classicPeelStep h Finset.univ = Finset.univ := by
    ext i
    simp only [classicPeelStep, mem_filter, mem_univ, true_and, iff_true]
    intro j hj
    have hempty : (h i).1 = ∅ := Finset.card_eq_zero.mp (h i).2
    rw [hempty] at hj
    exact absurd hj (Finset.notMem_empty j)
  have hiter : ∀ t : ℕ, (classicPeelStep h)^[t] Finset.univ = Finset.univ := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih => rw [Function.iterate_succ_apply', ih, hfix]
  intro hsucc
  rw [ClassicPeelSucceeds, classicPeel, hiter n] at hsucc
  have hmem : (⟨0, hn⟩ : Fin n) ∈ (∅ : Finset (Fin n)) := hsucc ▸ Finset.mem_univ _
  exact Finset.notMem_empty _ hmem

/-- If two distinct keys hash to the exact same `k`-subset of cells, neither can ever be peeled. -/
theorem not_classicPeelSucceeds_of_same_cells {n m k : ℕ} (h : ClassicIBLTHash n m k)
    {i₁ i₂ : Fin n} (hne : i₁ ≠ i₂) (heq : h i₁ = h i₂) : ¬ ClassicPeelSucceeds h := by
  have hinv : ∀ t : ℕ, i₁ ∈ (classicPeelStep h)^[t] Finset.univ ∧
      i₂ ∈ (classicPeelStep h)^[t] Finset.univ := by
    intro t
    induction t with
    | zero => exact ⟨Finset.mem_univ _, Finset.mem_univ _⟩
    | succ t ih =>
      rw [Function.iterate_succ_apply']
      obtain ⟨h1, h2⟩ := ih
      constructor
      · simp only [classicPeelStep, mem_filter]
        exact ⟨h1, fun j hj => ⟨i₂, h2, hne.symm, heq ▸ hj⟩⟩
      · simp only [classicPeelStep, mem_filter]
        exact ⟨h2, fun j hj => ⟨i₁, h1, hne, heq.symm ▸ hj⟩⟩
  intro hsucc
  have hmem := (hinv n).1
  rw [ClassicPeelSucceeds, classicPeel] at hsucc
  rw [hsucc] at hmem
  exact Finset.notMem_empty _ hmem

/-- By symmetry over `Fin m`, the number of `k`-subsets containing `j` satisfies
`#{s | j ∈ s} * m = k * m.choose k`. -/
private lemma card_cellSubset_mem_mul (m k : ℕ) (j : Fin m) :
    (Finset.univ.filter fun s : ClassicCellSubset m k => j ∈ s.1).card * m = k * m.choose k := by
  have hsym (j' : Fin m) :
      (Finset.univ.filter fun s : ClassicCellSubset m k => j' ∈ s.1).card =
      (Finset.univ.filter fun s : ClassicCellSubset m k => j ∈ s.1).card := by
    let σ := Equiv.swap j' j
    refine Finset.card_bij
      (fun s _ => ⟨s.1.map σ.toEmbedding, by rw [Finset.card_map, s.2]⟩) ?_ ?_ ?_
    · intro s hs
      simp only [mem_filter, mem_univ, true_and] at hs ⊢
      exact Finset.mem_map.mpr ⟨j', hs, by simp [σ]⟩
    · intro s₁ _ s₂ _ hEq
      have h1 := congrArg Subtype.val hEq
      dsimp only at h1
      ext x
      have hx := Finset.ext_iff.mp h1 (σ x)
      simp only [Finset.mem_map, Equiv.coe_toEmbedding] at hx
      constructor
      · intro hx1
        obtain ⟨y, hy2, hyx⟩ := hx.mp ⟨x, hx1, rfl⟩
        exact σ.injective hyx ▸ hy2
      · intro hx2
        obtain ⟨y, hy1, hyx⟩ := hx.mpr ⟨x, hx2, rfl⟩
        exact σ.injective hyx ▸ hy1
    · intro s hs
      simp only [mem_filter, mem_univ, true_and] at hs
      refine ⟨⟨s.1.map σ.toEmbedding, by rw [Finset.card_map, s.2]⟩, ?_, ?_⟩
      · simp only [mem_filter, mem_univ, true_and]
        exact Finset.mem_map.mpr ⟨j, hs, by simp [σ]⟩
      · apply Subtype.ext
        ext x
        simp only [Finset.mem_map, Equiv.coe_toEmbedding]
        constructor
        · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩
          simpa [σ] using hz
        · intro hx
          exact ⟨σ x, ⟨x, hx, rfl⟩, by simp [σ]⟩
  have hdouble :
      ∑ j' : Fin m, (Finset.univ.filter fun s : ClassicCellSubset m k => j' ∈ s.1).card =
      ∑ s : ClassicCellSubset m k, s.1.card := by
    simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext j'
    simp only [mem_filter, mem_univ, true_and]
  have h1 : ∑ j' : Fin m, (Finset.univ.filter fun s : ClassicCellSubset m k => j' ∈ s.1).card =
      (Finset.univ.filter fun s : ClassicCellSubset m k => j ∈ s.1).card * m := by
    simp_rw [hsym]
    simp [mul_comm]
  have h2 : ∑ s : ClassicCellSubset m k, s.1.card = k * m.choose k := by
    simp_rw [fun s : ClassicCellSubset m k => s.2]
    rw [Finset.sum_const, Finset.card_univ, card_classicCellSubset, smul_eq_mul, mul_comm]
  rw [← h1, hdouble, h2]

/-- Probability that two fixed distinct keys hash to the exact same `k`-subset is
`(m.choose k)⁻¹`. -/
theorem prob_same_cells_eq {n m k : ℕ} (hkm : k ≤ m) {i₁ i₂ : Fin n} (hne : i₁ ≠ i₂) :
    let _ := nonempty_classicIBLTHash (n := n) hkm
    ((uniformOfFintype (ClassicIBLTHash n m k)).toOuterMeasure
      {h | h i₁ = h i₂}).toReal = ((m.choose k : ℝ))⁻¹ := by
  classical
  dsimp only
  let _ := nonempty_classicCellSubset hkm
  let _ := nonempty_classicIBLTHash (n := n) hkm
  rw [toOuterMeasure_apply_toReal]
  have hcard_all : (Fintype.card (ClassicIBLTHash n m k) : ℝ) = (m.choose k : ℝ) ^ n := by
    rw [Fintype.card_fun, Fintype.card_fin, card_classicCellSubset, Nat.cast_pow]
  have hchoose_pos : (0 : ℝ) < (m.choose k : ℝ) := by
    exact_mod_cast Nat.choose_pos hkm
  have hcard_eq : (Finset.univ.filter fun h : ClassicIBLTHash n m k => h i₁ = h i₂).card *
      m.choose k = (m.choose k) ^ n := by
    have heq : (Finset.univ.filter fun h : ClassicIBLTHash n m k => h i₁ = h i₂).card =
        Fintype.card ({i : Fin n // i ≠ i₂} → ClassicCellSubset m k) := by
      rw [← Finset.card_univ]
      refine Finset.card_bij (fun h _ i => h i.1) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro h₁ hh₁ h₂ hh₂ hEq
        simp only [mem_filter, mem_univ, true_and] at hh₁ hh₂
        funext i
        by_cases hi : i = i₂
        · subst hi
          rw [← hh₁, ← hh₂]
          exact congrFun hEq ⟨i₁, hne⟩
        · exact congrFun hEq ⟨i, hi⟩
      · intro g _
        let h : ClassicIBLTHash n m k := fun i =>
          if hi : i = i₂ then g ⟨i₁, hne⟩ else g ⟨i, hi⟩
        refine ⟨h, ?_, ?_⟩
        · simp only [mem_filter, mem_univ, true_and, h, hne, ↓reduceDIte]
        · funext ⟨i, hi⟩
          simp [h, hi]
    rw [heq, Fintype.card_fun, card_classicCellSubset]
    have hsub : Fintype.card {i : Fin n // i ≠ i₂} = n - 1 := by
      rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
    rw [hsub]
    have hn1 : 1 ≤ n := by
      have := i₁.2; omega
    rw [← pow_succ, Nat.sub_add_cancel hn1]
  have hsum_eq :
      ∑ h : ClassicIBLTHash n m k,
        (if h i₁ = h i₂ then ((uniformOfFintype (ClassicIBLTHash n m k)) h).toReal else 0) =
      ((Finset.univ.filter fun h : ClassicIBLTHash n m k => h i₁ = h i₂).card : ℝ) /
        (Fintype.card (ClassicIBLTHash n m k) : ℝ) := by
    rw [← Finset.sum_filter]
    simp only [uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
  trans (∑ h : ClassicIBLTHash n m k,
      if h i₁ = h i₂ then ((uniformOfFintype (ClassicIBLTHash n m k)) h).toReal else 0)
  · refine Finset.sum_congr rfl fun h _ => ?_
    simp only [Set.mem_ofPred_eq]
    split_ifs <;> rfl
  rw [hsum_eq, hcard_all, div_eq_iff (pow_pos hchoose_pos n).ne', inv_mul_eq_div,
    eq_div_iff hchoose_pos.ne']
  exact_mod_cast hcard_eq

/-- **Step 1 of Section 4.3 (`main.tex:654-656`)**: if a classic `k`-hash IBLT of size `m` on
`n ≥ 2` keys succeeds with probability at least `1 - δ` (`0 < δ ≤ 1/2`), then `2 ≤ m`, `1 ≤ k`,
and `k * n < 24 * m * log₂ m`. -/
theorem classicIBLT_kn_lt_cm_log_m {n m k : ℕ} {δ : ℝ} (hn : 2 ≤ n) (hkm : k ≤ m)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2)
    (hsucc :
      let _ := nonempty_classicIBLTHash (n := n) hkm
      1 - δ ≤ ((uniformOfFintype (ClassicIBLTHash n m k)).toOuterMeasure
        {h | ClassicPeelSucceeds h}).toReal) :
    2 ≤ m ∧ 1 ≤ k ∧ ((k * n : ℕ) : ℝ) < 24 * (m : ℝ) * Real.logb 2 (m : ℝ) := by
  classical
  let _ := nonempty_classicCellSubset hkm
  let _ := nonempty_classicIBLTHash (n := n) hkm
  have hfail : ((uniformOfFintype (ClassicIBLTHash n m k)).toOuterMeasure
      {h | ¬ ClassicPeelSucceeds h}).toReal ≤ δ := by
    have hcomp := toOuterMeasure_toReal_add_compl (uniformOfFintype (ClassicIBLTHash n m k))
      {h | ClassicPeelSucceeds h}
    have hset : ({h : ClassicIBLTHash n m k | ClassicPeelSucceeds h})ᶜ =
        {h | ¬ ClassicPeelSucceeds h} := rfl
    rw [hset] at hcomp
    linarith
  have hkpos : 1 ≤ k := by
    by_contra hk0
    have hkeq : k = 0 := by omega
    subst hkeq
    have hall : {h : ClassicIBLTHash n m 0 | ¬ ClassicPeelSucceeds h} = Set.univ := by
      ext h; simp [not_classicPeelSucceeds_of_k_eq_zero (by omega : 1 ≤ n) h]
    have huniv :
        ((uniformOfFintype (ClassicIBLTHash n m 0)).toOuterMeasure Set.univ).toReal = 1 := by
      simp
    rw [hall, huniv] at hfail
    linarith
  have hm2 : 2 ≤ m := by
    by_contra hm
    have hmeq : m = 1 := by omega
    have hkeq : k = 1 := by omega
    subst hmeq; subst hkeq
    have h01 : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by simp
    have hsame : ∀ h : ClassicIBLTHash n 1 1, h ⟨0, by omega⟩ = h ⟨1, by omega⟩ := by
      intro h
      apply Subtype.ext
      have h1 := Finset.eq_univ_of_card (h ⟨0, by omega⟩).1 (by simp [(h ⟨0, by omega⟩).2])
      have h2 := Finset.eq_univ_of_card (h ⟨1, by omega⟩).1 (by simp [(h ⟨1, by omega⟩).2])
      exact h1.trans h2.symm
    have hall : {h : ClassicIBLTHash n 1 1 | ¬ ClassicPeelSucceeds h} = Set.univ := by
      ext h
      simp [not_classicPeelSucceeds_of_same_cells h h01 (hsame h)]
    have huniv :
        ((uniformOfFintype (ClassicIBLTHash n 1 1)).toOuterMeasure Set.univ).toReal = 1 := by
      simp
    rw [hall, huniv] at hfail
    linarith
  refine ⟨hm2, hkpos, ?_⟩
  by_contra hge
  push Not at hge
  let p : Fin n → PMF (ClassicCellSubset m k) := fun _ => uniformOfFintype _
  have hpi_eq : uniformOfFintype (ClassicIBLTHash n m k) = pi p :=
    (pi_uniformOfFintype (α := fun _ : Fin n => ClassicCellSubset m k)).symm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hm_ge2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
  have hlogm_ge1 : (1 : ℝ) ≤ Real.logb 2 (m : ℝ) := by
    rw [Real.le_logb_iff_rpow_le one_lt_two hm_pos, Real.rpow_one]
    exact hm_ge2
  set μ : ℝ := ((k * n : ℕ) : ℝ) / (m : ℝ)
  have hμ_ge : 24 * Real.logb 2 (m : ℝ) ≤ μ := by
    rw [le_div_iff₀ hm_pos]
    linarith
  have hcell_bound (j : Fin m) :
      ((pi p).toOuterMeasure
        {h | (Finset.univ.filter fun i : Fin n => j ∈ (h i).1).card ≤ 1}).toReal ≤
        ((m : ℝ) ^ 3)⁻¹ := by
    let score : Fin n → ClassicCellSubset m k → ℝ := fun _ s => if j ∈ s.1 then 1 else 0
    have hscore : ∀ i a, a ∈ (p i).support → score i a ∈ Set.Icc (0 : ℝ) 1 := by
      intro _ a _
      dsimp only [score]
      split_ifs <;> simp
    have hmean : ∑ i : Fin n, ∑ a : ClassicCellSubset m k, (p i a).toReal * score i a = μ := by
      have hcoord (i : Fin n) :
          ∑ a : ClassicCellSubset m k, (p i a).toReal * score i a = (k : ℝ) / (m : ℝ) := by
        have hsum_ite :
            ∑ a : ClassicCellSubset m k, (p i a).toReal * score i a =
            ((Finset.univ.filter fun s : ClassicCellSubset m k => j ∈ s.1).card : ℝ) /
              (m.choose k : ℝ) := by
          simp only [p, score, uniformOfFintype_apply, ENNReal.toReal_inv,
            ENNReal.toReal_natCast, card_classicCellSubset, mul_ite, mul_one, mul_zero,
            ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
        rw [hsum_ite]
        have hch_pos : (0 : ℝ) < (m.choose k : ℝ) := by exact_mod_cast Nat.choose_pos hkm
        rw [div_eq_div_iff hch_pos.ne' hm_pos.ne']
        exact_mod_cast card_cellSubset_mem_mul m k j
      simp_rw [hcoord, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      simp only [μ, Nat.cast_mul]
      ring
    have hcher := pi_sum_le_one_sub_mul p score hscore (μ := μ) (δ := 1 / 2) hmean.ge (by norm_num)
    have hsub : {h : ClassicIBLTHash n m k |
          (Finset.univ.filter fun i : Fin n => j ∈ (h i).1).card ≤ 1} ⊆
        {h | ∑ i : Fin n, score i (h i) ≤ (1 - 1 / 2) * μ} := by
      intro h hh
      simp only [Set.mem_ofPred_eq] at hh ⊢
      have hsum_eq : ∑ i : Fin n, score i (h i) =
          ((Finset.univ.filter fun i : Fin n => j ∈ (h i).1).card : ℝ) := by
        simp [score, Finset.sum_boole]
      rw [hsum_eq]
      have h1 : ((Finset.univ.filter fun i : Fin n => j ∈ (h i).1).card : ℝ) ≤ 1 := by
        exact_mod_cast hh
      linarith
    have hmono : ((pi p).toOuterMeasure
        {h | (Finset.univ.filter fun i : Fin n => j ∈ (h i).1).card ≤ 1}).toReal ≤
        ((pi p).toOuterMeasure {h | ∑ i : Fin n, score i (h i) ≤ (1 - 1 / 2) * μ}).toReal :=
      ENNReal.toReal_mono (toOuterMeasure_ne_top _ _) (MeasureTheory.measure_mono hsub)
    refine hmono.trans (hcher.trans ?_)
    have hln2_lt1 : Real.log 2 < 1 := by
      have := Real.exp_one_gt_two
      calc Real.log 2 < Real.log (Real.exp 1) := Real.log_lt_log two_pos this
        _ = 1 := Real.log_exp 1
    have hln2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hlogm_nn : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (by linarith)
    have h3log : 3 * Real.log (m : ℝ) ≤ (1 / 2 : ℝ) ^ 2 * μ / 2 := by
      have hdiv : Real.log (m : ℝ) ≤ Real.logb 2 (m : ℝ) := by
        rw [Real.logb, le_div_iff₀ hln2_pos]
        nlinarith
      linarith
    calc Real.exp (-((1 / 2 : ℝ) ^ 2 * μ / 2))
        ≤ Real.exp (-(3 * Real.log (m : ℝ))) := Real.exp_le_exp.mpr (neg_le_neg h3log)
      _ = (Real.exp (Real.log (m : ℝ)) ^ 3)⁻¹ := by
          rw [Real.exp_neg, ← Real.exp_nat_mul]; norm_num
      _ = ((m : ℝ) ^ 3)⁻¹ := by rw [Real.exp_log hm_pos]
  have hunion :
      ((pi p).toOuterMeasure
        (⋃ j ∈ (Finset.univ : Finset (Fin m)),
          {h : ClassicIBLTHash n m k |
            (Finset.univ.filter fun i : Fin n => j ∈ (h i).1).card ≤ 1})).toReal ≤ 1 / 4 := by
    calc ((pi p).toOuterMeasure _).toReal
        ≤ ∑ j : Fin m, ((pi p).toOuterMeasure
            {h | (Finset.univ.filter fun i : Fin n => j ∈ (h i).1).card ≤ 1}).toReal :=
          toOuterMeasure_toReal_biUnion_finset_le (pi p) Finset.univ _
      _ ≤ ∑ _j : Fin m, ((m : ℝ) ^ 3)⁻¹ := Finset.sum_le_sum fun j _ => hcell_bound j
      _ = (m : ℝ) * ((m : ℝ) ^ 3)⁻¹ := by simp
      _ = ((m : ℝ) ^ 2)⁻¹ := by field_simp [hm_pos.ne']
      _ ≤ (2 ^ 2 : ℝ)⁻¹ := inv_anti₀ (by positivity) (by nlinarith)
      _ = 1 / 4 := by norm_num
  have hsub_fail :
      (⋃ j ∈ (Finset.univ : Finset (Fin m)),
        {h : ClassicIBLTHash n m k |
          (Finset.univ.filter fun i : Fin n => j ∈ (h i).1).card ≤ 1})ᶜ ⊆
      {h : ClassicIBLTHash n m k | ¬ ClassicPeelSucceeds h} := by
    intro h hh
    simp only [Set.mem_compl_iff, Set.mem_iUnion, Finset.mem_univ, Set.mem_ofPred_eq,
      not_exists, not_le] at hh
    exact not_classicPeelSucceeds_of_all_count_ge_two (by omega) h fun j => by
      have := hh j trivial
      omega
  have hcomp_ge : 3 / 4 ≤ ((pi p).toOuterMeasure
      (⋃ j ∈ (Finset.univ : Finset (Fin m)),
        {h : ClassicIBLTHash n m k |
          (Finset.univ.filter fun i : Fin n => j ∈ (h i).1).card ≤ 1})ᶜ).toReal := by
    have hadd := toOuterMeasure_toReal_add_compl (pi p)
      (⋃ j ∈ (Finset.univ : Finset (Fin m)),
        {h : ClassicIBLTHash n m k |
          (Finset.univ.filter fun i : Fin n => j ∈ (h i).1).card ≤ 1})
    linarith
  have hfail_ge : 3 / 4 ≤ ((pi p).toOuterMeasure
      {h : ClassicIBLTHash n m k | ¬ ClassicPeelSucceeds h}).toReal :=
    hcomp_ge.trans (ENNReal.toReal_mono (toOuterMeasure_ne_top _ _)
      (MeasureTheory.measure_mono hsub_fail))
  rw [← hpi_eq] at hfail_ge
  linarith

/-- Elementary monotonicity lemma: `x ↦ (e * m / x) ^ x` is increasing on `(0, m]`. -/
private lemma rpow_exp_mul_div_mono {m a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hbm : b ≤ m) :
    (Real.exp 1 * m / a) ^ a ≤ (Real.exp 1 * m / b) ^ b := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have hm : 0 < m := lt_of_lt_of_le hb hbm
  have he : 0 < Real.exp 1 := Real.exp_pos 1
  have hba_pos : 0 < b / a := div_pos hb ha
  have hmb_ge1 : 1 ≤ m / b := (one_le_div hb).mpr hbm
  have hlog_ba : Real.log (b / a) ≤ b / a - 1 := Real.log_le_sub_one_of_pos hba_pos
  have ha_log_ba : a * Real.log (b / a) ≤ b - a := by
    have := mul_le_mul_of_nonneg_left hlog_ba ha.le
    have hmul : a * (b / a - 1) = b - a := by field_simp [ha.ne']
    linarith
  have hlog_mb : 0 ≤ Real.log (m / b) := Real.log_nonneg hmb_ge1
  have hdiff_nn : 0 ≤ (b - a) * Real.log (m / b) + ((b - a) - a * Real.log (b / a)) :=
    add_nonneg (mul_nonneg (sub_nonneg.mpr hab) hlog_mb) (sub_nonneg.mpr ha_log_ba)
  have hlog_eq (x : ℝ) (hx : 0 < x) :
      Real.log (Real.exp 1 * m / x) = 1 + Real.log m - Real.log x := by
    rw [Real.log_div (mul_pos he hm).ne' hx.ne', Real.log_mul he.ne' hm.ne', Real.log_exp]
  have hlog_le : a * Real.log (Real.exp 1 * m / a) ≤ b * Real.log (Real.exp 1 * m / b) := by
    rw [hlog_eq a ha, hlog_eq b hb]
    rw [Real.log_div hm.ne' hb.ne', Real.log_div hb.ne' ha.ne'] at hdiff_nn
    linarith
  rw [Real.rpow_def_of_pos (div_pos (mul_pos he hm) ha),
    Real.rpow_def_of_pos (div_pos (mul_pos he hm) hb)]
  exact Real.exp_le_exp.mpr (by linarith)

/-- **Step 2 of Section 4.3 (`main.tex:658-661`)**: under `k * n < 24 * m * log₂ m`,
`C(m, k)⁻¹ > n ^ (-(24 * m * log₂ m / n))`. -/
theorem inv_choose_gt_rpow {n m k : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m) (hk1 : 1 ≤ k) (hkm : k ≤ m)
    (hkn : ((k * n : ℕ) : ℝ) < 24 * (m : ℝ) * Real.logb 2 (m : ℝ)) :
    (n : ℝ) ^ (-(24 * (m : ℝ) * Real.logb 2 (m : ℝ) / (n : ℝ))) < ((m.choose k : ℝ))⁻¹ := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hch_pos : (0 : ℝ) < (m.choose k : ℝ) := by exact_mod_cast Nat.choose_pos hkm
  have hlogm_ge1 : (1 : ℝ) ≤ Real.logb 2 (m : ℝ) := by
    rw [Real.le_logb_iff_rpow_le one_lt_two hm_pos, Real.rpow_one]
    exact_mod_cast hm
  have hlogn_ge1 : (1 : ℝ) ≤ Real.logb 2 (n : ℝ) := by
    rw [Real.le_logb_iff_rpow_le one_lt_two hn_pos, Real.rpow_one]
    exact_mod_cast hn
  set b : ℝ := 24 * (m : ℝ) * Real.logb 2 (m : ℝ) / (n : ℝ)
  have hb_pos : 0 < b := by positivity
  have hkb : (k : ℝ) < b := by
    rw [lt_div_iff₀ hn_pos]
    simpa [Nat.cast_mul] using hkn
  rw [Real.rpow_neg hn_pos.le]
  refine inv_strictAnti₀ hch_pos ?_
  by_cases hbm : b ≤ (m : ℝ)
  · -- Case 1: `b ≤ m`: use `C(m, k) ≤ (e * m / k) ^ k ≤ (e * m / b) ^ b < n ^ b`.
    have hch_le : (m.choose k : ℝ) ≤ (Real.exp 1 * (m : ℝ) / (k : ℝ)) ^ k :=
      Nat.choose_le_exp_mul_div_pow m k
    have hrpow_k : (Real.exp 1 * (m : ℝ) / (k : ℝ)) ^ k =
        (Real.exp 1 * (m : ℝ) / (k : ℝ)) ^ (k : ℝ) := (Real.rpow_natCast _ k).symm
    have hmono := rpow_exp_mul_div_mono hk_pos hkb.le hbm
    have hbase_eq :
        Real.exp 1 * (m : ℝ) / b = Real.exp 1 * (n : ℝ) / (24 * Real.logb 2 (m : ℝ)) := by
      dsimp only [b]
      have hlog_ne : (24 * Real.logb 2 (m : ℝ)) ≠ 0 := by positivity
      field_simp [hm_pos.ne', hn_pos.ne', hlog_ne]
    have hbase_lt : Real.exp 1 * (m : ℝ) / b < (n : ℝ) := by
      rw [hbase_eq, div_lt_iff₀ (by positivity)]
      have he3 := Real.exp_one_lt_three
      nlinarith
    have hlt_n : (Real.exp 1 * (m : ℝ) / b) ^ b < (n : ℝ) ^ b :=
      Real.rpow_lt_rpow (by positivity) hbase_lt hb_pos
    exact (hch_le.trans (hrpow_k.le.trans hmono)).trans_lt hlt_n
  · -- Case 2: `m < b`: use `C(m, k) ≤ 2 ^ m < n ^ b`.
    push Not at hbm
    have hch_le : (m.choose k : ℝ) ≤ (2 : ℝ) ^ m := by
      have h1 : m.choose k ≤ ∑ i ∈ Finset.range (m + 1), m.choose i :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))
      rw [Nat.sum_range_choose] at h1
      exact_mod_cast h1
    have h2_le_n : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hpow_le : (2 : ℝ) ^ (m : ℝ) ≤ (n : ℝ) ^ (m : ℝ) :=
      Real.rpow_le_rpow (by positivity) h2_le_n (by positivity)
    have hpow_lt : (n : ℝ) ^ (m : ℝ) < (n : ℝ) ^ b :=
      Real.rpow_lt_rpow_of_exponent_lt (by linarith) hbm
    rw [← Real.rpow_natCast (2 : ℝ) m] at hch_le
    exact (hch_le.trans hpow_le).trans_lt hpow_lt

/-- **Lower Bound on the Size of Classic IBLTs (Section 4.3, `main.tex:646-680`)**:
for any `n ≥ 2`, `0 < δ ≤ 1/2`, and `k ≤ m`, if a classic `k`-hash IBLT of size `m` cells
recovers all `n` keys by peeling with probability at least `1 - δ`, then with `c = 24`:
`m > n * log₂(1/δ) / (c * log₂ n * log₂(n * log₂(1/δ))) ≥`
`n * log₂(1/δ) / (c * log₂(n * log₂(1/δ))²) ≥ n * log_n(1/δ) / (c * log₂(n * log₂(1/δ))²)`. -/
theorem classicIBLT_space_lower_bound {n m k : ℕ} {δ : ℝ} (hn : 2 ≤ n) (hkm : k ≤ m)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2)
    (hsucc :
      let _ := nonempty_classicIBLTHash (n := n) hkm
      1 - δ ≤ ((uniformOfFintype (ClassicIBLTHash n m k)).toOuterMeasure
        {h | ClassicPeelSucceeds h}).toReal) :
    (m : ℝ) >
        (n : ℝ) * Real.logb 2 (1 / δ) /
          (24 * Real.logb 2 (n : ℝ) * Real.logb 2 ((n : ℝ) * Real.logb 2 (1 / δ))) ∧
      (n : ℝ) * Real.logb 2 (1 / δ) /
          (24 * Real.logb 2 (n : ℝ) * Real.logb 2 ((n : ℝ) * Real.logb 2 (1 / δ))) ≥
        (n : ℝ) * Real.logb 2 (1 / δ) /
          (24 * (Real.logb 2 ((n : ℝ) * Real.logb 2 (1 / δ))) ^ 2) ∧
      (n : ℝ) * Real.logb 2 (1 / δ) /
          (24 * (Real.logb 2 ((n : ℝ) * Real.logb 2 (1 / δ))) ^ 2) ≥
        (n : ℝ) * Real.logb (n : ℝ) (1 / δ) /
          (24 * (Real.logb 2 ((n : ℝ) * Real.logb 2 (1 / δ))) ^ 2) := by
  classical
  let _ := nonempty_classicIBLTHash (n := n) hkm
  obtain ⟨hm2, hk1, hkn⟩ := classicIBLT_kn_lt_cm_log_m hn hkm hδ0 hδ1 hsucc
  have hfail : ((uniformOfFintype (ClassicIBLTHash n m k)).toOuterMeasure
      {h | ¬ ClassicPeelSucceeds h}).toReal ≤ δ := by
    have hcomp := toOuterMeasure_toReal_add_compl (uniformOfFintype (ClassicIBLTHash n m k))
      {h | ClassicPeelSucceeds h}
    have hset : ({h : ClassicIBLTHash n m k | ClassicPeelSucceeds h})ᶜ =
        {h | ¬ ClassicPeelSucceeds h} := rfl
    rw [hset] at hcomp
    linarith
  have h01 : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by simp
  have hcoll_le : ((m.choose k : ℝ))⁻¹ ≤ δ := by
    rw [← prob_same_cells_eq hkm h01]
    have hsub : {h : ClassicIBLTHash n m k | h ⟨0, by omega⟩ = h ⟨1, by omega⟩} ⊆
        {h | ¬ ClassicPeelSucceeds h} := fun h hh =>
      not_classicPeelSucceeds_of_same_cells h h01 hh
    exact (ENNReal.toReal_mono (toOuterMeasure_ne_top _ _)
      (MeasureTheory.measure_mono hsub)).trans hfail
  have hrpow_lt_δ : (n : ℝ) ^ (-(24 * (m : ℝ) * Real.logb 2 (m : ℝ) / (n : ℝ))) < δ :=
    (inv_choose_gt_rpow hn hm2 hk1 hkm hkn).trans_le hcoll_le
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hlogn_ge1 : (1 : ℝ) ≤ Real.logb 2 (n : ℝ) := by
    rw [Real.le_logb_iff_rpow_le one_lt_two hn_pos, Real.rpow_one]
    exact_mod_cast hn
  have hinvδ_ge2 : (2 : ℝ) ≤ 1 / δ := by
    rw [le_div_iff₀ hδ0]; linarith
  have hlogδ_ge1 : (1 : ℝ) ≤ Real.logb 2 (1 / δ) := by
    rw [Real.le_logb_iff_rpow_le one_lt_two (by positivity), Real.rpow_one]
    exact hinvδ_ge2
  have hB_ge2 : (2 : ℝ) ≤ (n : ℝ) * Real.logb 2 (1 / δ) := by
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    nlinarith
  have hlogB_ge1 : (1 : ℝ) ≤ Real.logb 2 ((n : ℝ) * Real.logb 2 (1 / δ)) := by
    rw [Real.le_logb_iff_rpow_le one_lt_two (by positivity), Real.rpow_one]
    exact hB_ge2
  have hinv_lt : 1 / δ < (n : ℝ) ^ (24 * (m : ℝ) * Real.logb 2 (m : ℝ) / (n : ℝ)) := by
    rw [Real.rpow_neg hn_pos.le] at hrpow_lt_δ
    have hpow_pos : 0 < (n : ℝ) ^ (24 * (m : ℝ) * Real.logb 2 (m : ℝ) / (n : ℝ)) := by positivity
    rw [one_div]
    exact (inv_lt_comm₀ hpow_pos hδ0).mp hrpow_lt_δ
  have hmlogm_gt : (n : ℝ) * Real.logb 2 (1 / δ) / (24 * Real.logb 2 (n : ℝ)) <
      (m : ℝ) * Real.logb 2 (m : ℝ) := by
    have hlog_lt : Real.logb 2 (1 / δ) <
        Real.logb 2 ((n : ℝ) ^ (24 * (m : ℝ) * Real.logb 2 (m : ℝ) / (n : ℝ))) :=
      Real.logb_lt_logb one_lt_two (by positivity) hinv_lt
    rw [Real.logb_rpow_eq_mul_logb_of_pos hn_pos] at hlog_lt
    rw [div_lt_iff₀ (by positivity)]
    have : Real.logb 2 (1 / δ) * (n : ℝ) <
        (24 * (m : ℝ) * Real.logb 2 (m : ℝ)) * Real.logb 2 (n : ℝ) := by
      have := (mul_lt_mul_iff_of_pos_right hn_pos).mpr hlog_lt
      have hcancel : 24 * (m : ℝ) * Real.logb 2 (m : ℝ) / (n : ℝ) * Real.logb 2 (n : ℝ) * (n : ℝ) =
          24 * (m : ℝ) * Real.logb 2 (m : ℝ) * Real.logb 2 (n : ℝ) := by
        field_simp [hn_pos.ne']
      linarith
    linarith
  -- Step 3 (lines 671-679): deduce `m > A / log₂ B`.
  refine ⟨?_, ?_, ?_⟩
  · by_cases hmB : (m : ℝ) ≤ (n : ℝ) * Real.logb 2 (1 / δ)
    · have hlog_le : Real.logb 2 (m : ℝ) ≤ Real.logb 2 ((n : ℝ) * Real.logb 2 (1 / δ)) :=
        Real.logb_le_logb_of_le one_lt_two hm_pos hmB
      have hmul : (n : ℝ) * Real.logb 2 (1 / δ) / (24 * Real.logb 2 (n : ℝ)) <
          (m : ℝ) * Real.logb 2 ((n : ℝ) * Real.logb 2 (1 / δ)) :=
        hmlogm_gt.trans_le (mul_le_mul_of_nonneg_left hlog_le hm_pos.le)
      rw [gt_iff_lt, div_lt_iff₀ (by positivity)]
      rw [div_lt_iff₀ (by positivity)] at hmul
      linarith
    · push Not at hmB
      have hden_ge1 : (1 : ℝ) ≤
          24 * Real.logb 2 (n : ℝ) * Real.logb 2 ((n : ℝ) * Real.logb 2 (1 / δ)) := by
        nlinarith
      have hle : (n : ℝ) * Real.logb 2 (1 / δ) /
            (24 * Real.logb 2 (n : ℝ) * Real.logb 2 ((n : ℝ) * Real.logb 2 (1 / δ))) ≤
          (n : ℝ) * Real.logb 2 (1 / δ) :=
        div_le_self (by positivity) hden_ge1
      exact hle.trans_lt hmB
  · -- `log₂ n ≤ log₂(n * log₂(1/δ))` since `log₂(1/δ) ≥ 1`.
    have hlog_le : Real.logb 2 (n : ℝ) ≤ Real.logb 2 ((n : ℝ) * Real.logb 2 (1 / δ)) := by
      refine Real.logb_le_logb_of_le one_lt_two hn_pos ?_
      exact le_mul_of_one_le_right hn_pos.le hlogδ_ge1
    refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
    nlinarith
  · -- `log_n(1/δ) = log₂(1/δ) / log₂ n ≤ log₂(1/δ)` since `log₂ n ≥ 1`.
    have hlogn_eq : Real.logb (n : ℝ) (1 / δ) = Real.logb 2 (1 / δ) / Real.logb 2 (n : ℝ) := by
      rw [Real.logb, Real.logb, Real.logb]
      have hln2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
      have hlnn : Real.log (n : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast hn)).ne'
      field_simp [hln2, hlnn]
    have hlog_le : Real.logb (n : ℝ) (1 / δ) ≤ Real.logb 2 (1 / δ) := by
      rw [hlogn_eq]
      exact div_le_self (by positivity) hlogn_ge1
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlog_le hn_pos.le) (by positivity)

end Papers.arxiv_2306_07583
