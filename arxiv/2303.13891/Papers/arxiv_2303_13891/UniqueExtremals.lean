module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Noam Berger, Diana Conache, Anders
   Johannson, Anders Öberg, "Doeblin measures: uniqueness and mixing properties",
   arXiv:2303.13891, https://arxiv.org/abs/2303.13891. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_13891.BHSGChainCoupling
public import Papers.arxiv_2303_13891.NonMixing
public import PaperLib.Dynamics.SymbolicDynamics.DoeblinNonuniqueness

import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Appendix Unique-Extremals Proof and Section 3 Main Theorems

Formalization of the Appendix proof of `\eqref{sole}` (`main.tex`,
lines 1158–1265), together with its Case-1 erratum disproof and sharp repair, and the closed
Section 3 theorems:

* **Case-1 erratum disproof (`disproof_appendixA_openings_intersect_interval`)**: under strictly
  standard Lean axioms, the literal Appendix event `A_N(k) = {O_k ≠ ∅} ∩ {O_k ∩ [-N, N] ≠ ∅}`
  (`main.tex:1216`) has limiting probability `0` under any `HasBHSBlockDecomposition` (refuting
  `\eqref{eq:pgood}`), and omitting `O_k ⊆ (-∞, -N)` / `j ≤ R_{k_0}` or conditioning on `j < j_0`
  and `X^{(1)}_{k_0} = X^{(1)}_{k_0}` falsifies literal Lemma 3.
* **Sharp repair & finite-horizon `M`-step Dobrushin coupling (`bhs_sole_of_witness`)**: under the
  repaired event `{O_k ≠ ∅} ∩ {O_k ⊆ (-∞, -N)} ∩ {N ≤ R_k}`, a deterministic finite-horizon
  `M`-step `dobrushinCoupling` proves `μ_1 = μ_2` for same-signature `g`-chains and yields
  `\mathcal{K}_g = \mathcal{M}_g = \mathrm{conv}\{\nu_+, \nu_-\}` (`\eqref{sole}`).
* **Closed Section 3 theorems (`thm_counter`, `thm_noptwise`, `thm_main2`)**: instantiates
  `BHSSystem BHSAlphabet` via `bhs_exists_block_tail_witness` (from the unconditionally proved
  `SymbolicDynamics.FullShift.bhs_l2_plus_eps_nonuniqueness`) and derives
  `\label{thm:counter}`, and `\label{thm:main2}`.

## Source correspondence

* `main.tex` (Appendix, `main.tex:1158-1265`):
  * Case-1 erratum disproof & sharp repair: `disproof_appendixA_openings_intersect_interval`,
    `appendixA_repaired_event_tendsto_one`, `majority_agreement_on_repaired_interval`.
  * Equal-signature uniqueness & `\eqref{sole}`: `bhs_eq_of_isGChain_tailSignature_eq`,
    `bhs_eq_of_isGChain_tailSignature`, `bhs_sole_of_witness` (using `isGChain_map_y` and
    `twoSidedGChainLaw_map_y` from `BHSYMarginal`).
* `main.tex` (Section 3):
  * Closed `BHSSystem`: `bhsSystem_of_witness`, `bhsSystem`.
  * Closed theorems: `thm_counter`, `thm_noptwise`, `thm_main2`.

## Formalization Notes

See `README.md#formalization-notes`: Appendix A (`main.tex:1216, 1230-1258`) defines
`A_N(k)` with `O_k ∩ [-N, N] ≠ ∅` instead of `O_k ⊆ (-∞, -N)` and `N ≤ R_k`, samples `j < j_0`
instead of `j ≤ j_0`, writes `X^{(1)}_{k_0} = X^{(1)}_{k_0}` instead of
`X^{(1)}_{k_0} = X^{(2)}_{k_0}`, and omits `j ≤ R_{k_0}` in Lemma 3.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal BigOperators Topology

namespace Papers.arxiv_2303_13891

open SymbolicDynamics.FullShift

/-! ### Case-1 Erratum Disproof and Sharp Repair for Appendix A (`main.tex:1216, 1230-1258`) -/

section AppendixErratum

private lemma measurableSet_finset_eq {α : Type*} [Countable α] {f : (ℤ → Bool) → Finset α}
    (hf : ∀ s : Finset α, MeasurableSet {y : ℤ → Bool | f y = s})
    (P : Finset α → Prop) :
    MeasurableSet {y : ℤ → Bool | P (f y)} := by
  classical
  have heq : {y : ℤ → Bool | P (f y)} = ⋃ s ∈ {s : Finset α | P s}, {y | f y = s} := by
    ext y; simp
  rw [heq]
  exact MeasurableSet.biUnion (Set.to_countable _) fun s _ ↦ hf s

/-- **Case-1 disproof of literal Appendix A (`main.tex:1216, 1230-1258`)** under strictly
standard Lean axioms:
1. Under any `HasBHSBlockDecomposition S O C R`, the literal event
   `A_N(k) = {O_k ≠ ∅} ∩ {O_k ∩ [-N, N] ≠ ∅}` (`main.tex:1216`) has limiting probability `0`
   (since `O_k ⊆ (-∞, -N)` with probability tending to `1`), contradicting `\eqref{eq:pgood}`.
2. There exists a concrete valid BHS rule (`emptyBHSRuleS`, `halfBHSBias`) with a block
   decomposition `(O, C, R)` satisfying `HasBHSBlockDecomposition` where at `N = 1`, `k₀ = 0`:
   the literal event `A_1(0)` holds with probability `1` (`j₀ = 0 ∈ [-1, 1]`, `R 0 y = 0 < 1`),
   and two spin sequences `x₁, x₂ : ℤ → Bool` satisfy the literal conditions
   `majoritySign x₁ (C 0 y) = majoritySign x₁ (C 0 y)` and step agreement for `j > j₀` up to
   `R 0 y`, yet `x₁ (-1) ≠ x₂ (-1)`, `x₁ 0 ≠ x₂ 0`, and `x₁ 1 ≠ x₂ 1` (`lem:inint` fails). -/
theorem disproof_appendixA_openings_intersect_interval :
    (∀ (S : (ℕ → Bool) → Finset ℕ) (O C : ℕ → (ℤ → Bool) → Finset ℤ)
      (R : ℕ → (ℤ → Bool) → ℤ) (_hblk : HasBHSBlockDecomposition S O C R) (N : ℕ),
      Tendsto (fun k : ℕ ↦ bernoulliHomMeasure ℤ fairCoinParam
        {y : ℤ → Bool | (O k y).Nonempty ∧ ∃ t ∈ O k y, -(N : ℤ) ≤ t ∧ t ≤ (N : ℤ)})
        atTop (nhds 0)) ∧
    (∃ (O C : ℕ → (ℤ → Bool) → Finset ℤ) (R : ℕ → (ℤ → Bool) → ℤ),
      IsBHSRule emptyBHSRuleS halfBHSBias ∧
      HasBHSBlockDecomposition emptyBHSRuleS O C R ∧
      bernoulliHomMeasure ℤ fairCoinParam
        {y : ℤ → Bool | (O 0 y).Nonempty ∧ ∃ t ∈ O 0 y, -(1 : ℤ) ≤ t ∧ t ≤ 1} = 1 ∧
      ∀ y : ℤ → Bool,
        let j₀ : ℤ := 0
        j₀ ∈ O 0 y ∧ (∀ t ∈ O 0 y, t ≤ j₀) ∧
        ∃ x₁ x₂ : ℤ → Bool,
          (∀ j : ℤ, j < j₀ → x₁ j = true) ∧ (∀ j : ℤ, j < j₀ → x₂ j = false) ∧
          majoritySign x₁ (C 0 y) = majoritySign x₁ (C 0 y) ∧
          (∀ j : ℤ, j₀ < j → j ≤ R 0 y →
            majoritySign x₁ (bhsDependencySet emptyBHSRuleS y j) =
              majoritySign x₂ (bhsDependencySet emptyBHSRuleS y j) → x₁ j = x₂ j) ∧
          (∃ j ∈ Set.Icc (-1 : ℤ) 1, x₁ j ≠ x₂ j)) := by
  refine ⟨fun S O C R hblk N ↦ ?_, ?_⟩
  · let good : ℕ → Set (ℤ → Bool) := fun k ↦
      {y | (O k y).Nonempty ∧ (∀ t ∈ O k y, t < -(N : ℤ)) ∧ (N : ℤ) ≤ R k y}
    let lit : ℕ → Set (ℤ → Bool) := fun k ↦
      {y | (O k y).Nonempty ∧ ∃ t ∈ O k y, -(N : ℤ) ≤ t ∧ t ≤ (N : ℤ)}
    have hgood_meas : ∀ k, MeasurableSet (good k) := fun k ↦
      (measurableSet_finset_eq (hblk.1 k) Finset.Nonempty).inter
        ((measurableSet_finset_eq (hblk.1 k) fun s ↦ ∀ t ∈ s, t < -(N : ℤ)).inter
          (hblk.2.2.1 k (measurableSet_Ici (a := (N : ℤ)))))
    have hsub : ∀ k, lit k ⊆ (good k)ᶜ := fun k y ⟨_, t, htO, hlo, _⟩ hgood ↦
      not_le.mpr (hgood.2.1 t htO) hlo
    have hcompl : Tendsto
        (fun k : ℕ ↦ bernoulliHomMeasure ℤ fairCoinParam (good k)ᶜ) atTop (nhds 0) := by
      have h1 : ∀ k : ℕ, bernoulliHomMeasure ℤ fairCoinParam (good k)ᶜ =
          1 - bernoulliHomMeasure ℤ fairCoinParam (good k) := fun k ↦
        prob_compl_eq_one_sub (hgood_meas k)
      simp_rw [h1]
      have hlim := ENNReal.Tendsto.sub tendsto_const_nhds (hblk.2.2.2.2.2 N)
        (Or.inl ENNReal.one_ne_top)
      simpa using hlim
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hcompl
      (fun _ ↦ bot_le) (fun k ↦ measure_mono (hsub k))
  · let O : ℕ → (ℤ → Bool) → Finset ℤ := fun k _ ↦ if k = 0 then {0} else {-((k : ℤ) + 1)}
    let C : ℕ → (ℤ → Bool) → Finset ℤ := fun k _ ↦ if k = 0 then {0} else {-((k : ℤ) + 1)}
    let R : ℕ → (ℤ → Bool) → ℤ := fun k _ ↦ if k = 0 then 0 else (k : ℤ)
    refine ⟨O, C, R, bhs_emptyRule_isBHSRule, ?_, ?_, ?_⟩
    · refine ⟨fun k s ↦ ?_, fun k s ↦ ?_, fun k ↦ measurable_const, ?_, ?_, ?_⟩
      · by_cases hs : O k (fun _ ↦ true) = s
        · have heq : {y : ℤ → Bool | O k y = s} = Set.univ := by
            ext y; simp only [mem_ofPred_eq, mem_univ, iff_true]; rw [← hs]
          rw [heq]; exact MeasurableSet.univ
        · have heq : {y : ℤ → Bool | O k y = s} = ∅ := by
            ext y; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
            exact fun hy ↦ hs (hy ▸ rfl)
          rw [heq]; exact MeasurableSet.empty
      · by_cases hs : C k (fun _ ↦ true) = s
        · have heq : {y : ℤ → Bool | C k y = s} = Set.univ := by
            ext y; simp only [mem_ofPred_eq, mem_univ, iff_true]; rw [← hs]
          rw [heq]; exact MeasurableSet.univ
        · have heq : {y : ℤ → Bool | C k y = s} = ∅ := by
            ext y; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
            exact fun hy ↦ hs (hy ▸ rfl)
          rw [heq]; exact MeasurableSet.empty
      · intro k y j₀ hj₀ _
        cases k with
        | zero =>
          simp only [O, ↓reduceIte, Finset.mem_singleton] at hj₀
          refine ⟨by simp [C], fun t ht ↦ ?_⟩
          simp only [C, ↓reduceIte, Finset.mem_singleton] at ht; omega
        | succ k =>
          simp only [O, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
            Finset.mem_singleton] at hj₀
          refine ⟨by simp [C], fun t ht ↦ ?_⟩
          simp only [C, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
            Finset.mem_singleton] at ht; omega
      · intro k y j₀ j _ _ _ _
        right; intro t ht; exfalso; simp [bhsDependencySet_def, emptyBHSRuleS_apply] at ht
      · intro N
        have hev : ∀ᶠ k : ℕ in atTop,
            bernoulliHomMeasure ℤ fairCoinParam
              {y | (O k y).Nonempty ∧ (∀ t ∈ O k y, t < -(N : ℤ)) ∧ (N : ℤ) ≤ R k y} = 1 := by
          filter_upwards [eventually_ge_atTop (N + 1)] with k hk
          have hk0 : k ≠ 0 := by omega
          have heq : {y : ℤ → Bool |
              (O k y).Nonempty ∧ (∀ t ∈ O k y, t < -(N : ℤ)) ∧ (N : ℤ) ≤ R k y} = Set.univ := by
            ext y
            simp only [mem_ofPred_eq, mem_univ, iff_true]
            refine ⟨⟨-((k : ℤ) + 1), by simp [O, hk0]⟩, fun t ht ↦ ?_, ?_⟩
            · simp only [O, hk0, ↓reduceIte, Finset.mem_singleton] at ht; omega
            · dsimp only [R]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hk0]
              exact_mod_cast (by omega : N ≤ k)
          rw [heq, measure_univ]
        exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
    · have huniv : {y : ℤ → Bool | (O 0 y).Nonempty ∧ ∃ t ∈ O 0 y, -(1 : ℤ) ≤ t ∧ t ≤ 1} =
          Set.univ := by
        ext y; simp [O]
      rw [huniv, measure_univ]
    · intro y
      refine ⟨by simp [O],
        fun t ht ↦ by simp only [O, ↓reduceIte, Finset.mem_singleton] at ht; omega,
        fun _ ↦ true, fun _ ↦ false, fun _ _ ↦ rfl, fun _ _ ↦ rfl, rfl,
        fun j hj hjR _ ↦ by dsimp [R] at hjR; omega,
        ⟨0, by simp, by decide⟩⟩

/-- **Sharp repair (`\eqref{eq:pgood}`)**: the repaired block-coverage event
`{O_k ≠ ∅} ∩ {O_k ⊆ (-∞, -N)} ∩ {N ≤ R_k}` has probability tending to `1` as `k → ∞`. -/
theorem appendixA_repaired_event_tendsto_one
    (S : (ℕ → Bool) → Finset ℕ) (O C : ℕ → (ℤ → Bool) → Finset ℤ)
    (R : ℕ → (ℤ → Bool) → ℤ) (hblk : HasBHSBlockDecomposition S O C R) (N : ℕ) :
    Tendsto (fun k : ℕ ↦ bernoulliHomMeasure ℤ fairCoinParam
      {y : ℤ → Bool | (O k y).Nonempty ∧ (∀ t ∈ O k y, t < -(N : ℤ)) ∧ (N : ℤ) ≤ R k y})
      atTop (nhds 1) :=
  hblk.2.2.2.2.2 N

private lemma majority_agreement_on_Icc
    {S : (ℕ → Bool) → Finset ℕ} {O C : ℕ → (ℤ → Bool) → Finset ℤ}
    {R : ℕ → (ℤ → Bool) → ℤ} (hblk : HasBHSBlockDecomposition S O C R)
    (k₀ N : ℕ) (U : ℤ) (hNU : -(N : ℤ) ≤ U)
    (y : ℤ → Bool) (hUR : U ≤ R k₀ y) (x₁ x₂ : ℤ → Bool)
    (hne : (O k₀ y).Nonempty)
    (hlt : ∀ t ∈ O k₀ y, t < -(N : ℤ))
    (hC₀ : majoritySign x₁ (C k₀ y) = majoritySign x₂ (C k₀ y))
    (hstep : ∀ j : ℤ, (O k₀ y).max' hne < j → j ≤ U →
      majoritySign x₁ (bhsDependencySet S y j) =
        majoritySign x₂ (bhsDependencySet S y j) →
      x₁ j = x₂ j) :
    ∀ j ∈ Set.Icc (-(N : ℤ)) U, x₁ j = x₂ j := by
  let j₀ : ℤ := (O k₀ y).max' hne
  have hj₀_mem : j₀ ∈ O k₀ y := Finset.max'_mem _ hne
  have hj₀_max : ∀ t ∈ O k₀ y, t ≤ j₀ := fun t ht ↦ Finset.le_max' _ t ht
  have hC_le : ∀ t ∈ C k₀ y, t ≤ U := fun t ht ↦ by
    have ht_le := (hblk.2.2.2.1 k₀ y j₀ hj₀_mem hj₀_max).2 t ht
    have hj₀_lt : j₀ < -(N : ℤ) := hlt j₀ hj₀_mem
    omega
  let S' : ℤ → Finset ℤ := fun j ↦ if j ≤ U then bhsDependencySet S y j else C k₀ y
  let x₁' : ℤ → Bool := fun j ↦ if j ≤ U then x₁ j else true
  let x₂' : ℤ → Bool := fun j ↦ if j ≤ U then x₂ j else true
  have hC₀' : majoritySign x₁' (C k₀ y) = majoritySign x₂' (C k₀ y) := by
    have he1 : majoritySign x₁' (C k₀ y) = majoritySign x₁ (C k₀ y) :=
      majoritySign_congr fun t ht ↦ ite_eq_left_iff.mpr fun h ↦ absurd (hC_le t ht) h
    have he2 : majoritySign x₂' (C k₀ y) = majoritySign x₂ (C k₀ y) :=
      majoritySign_congr fun t ht ↦ ite_eq_left_iff.mpr fun h ↦ absurd (hC_le t ht) h
    rw [he1, he2, hC₀]
  have hS' : ∀ j : ℤ, j₀ < j → S' j = C k₀ y ∨ ∀ t ∈ S' j, j₀ + 1 ≤ t ∧ t < j := by
    intro j hj
    by_cases hjU : j ≤ U
    · dsimp only [S']; rw [ite_eq_left_iff.mpr fun h ↦ absurd hjU h]
      exact hblk.2.2.2.2.1 k₀ y j₀ j hj₀_mem hj₀_max hj (hjU.trans hUR)
    · left; dsimp only [S']; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hjU]
  have hstep' : ∀ j : ℤ, j₀ < j →
      majoritySign x₁' (S' j) = majoritySign x₂' (S' j) → x₁' j = x₂' j := by
    intro j hj hmaj
    by_cases hjU : j ≤ U
    · dsimp only [x₁', x₂']
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hjU h, ite_eq_left_iff.mpr fun h ↦ absurd hjU h]
      refine hstep j hj hjU ?_
      dsimp only [S'] at hmaj; rw [ite_eq_left_iff.mpr fun h ↦ absurd hjU h] at hmaj
      have hdep_le : ∀ t ∈ bhsDependencySet S y j, t ≤ U := by
        rcases hblk.2.2.2.2.1 k₀ y j₀ j hj₀_mem hj₀_max hj (hjU.trans hUR) with hCeq | hsub
        · rw [hCeq]; exact hC_le
        · intro t ht; exact ((hsub t ht).2.le).trans hjU
      have he1 : majoritySign x₁ (bhsDependencySet S y j) =
          majoritySign x₁' (bhsDependencySet S y j) :=
        majoritySign_congr fun t ht ↦
          (ite_eq_left_iff.mpr fun h ↦ absurd (hdep_le t ht) h).symm
      have he2 : majoritySign x₂ (bhsDependencySet S y j) =
          majoritySign x₂' (bhsDependencySet S y j) :=
        majoritySign_congr fun t ht ↦
          (ite_eq_left_iff.mpr fun h ↦ absurd (hdep_le t ht) h).symm
      rw [he1, he2, hmaj]
    · dsimp only [x₁', x₂']
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hjU, ite_eq_right_iff.mpr fun h ↦ absurd h hjU]
  have hall := majority_agreement_induction j₀ (C k₀ y) S' x₁' x₂' hC₀' hS' hstep'
  intro j ⟨hjlo, hjhi⟩
  have hj₀_lt : j₀ < j := lt_of_lt_of_le (hlt j₀ hj₀_mem) hjlo
  have h_eq := hall j hj₀_lt
  dsimp only [x₁', x₂'] at h_eq
  rwa [ite_eq_left_iff.mpr fun h ↦ absurd hjhi h, ite_eq_left_iff.mpr fun h ↦ absurd hjhi h]
    at h_eq

/-- **Sharp repair**: on the repaired event `O_{k_0} ≠ ∅`,
`O_{k_0} ⊆ (-∞, -N)`, `N ≤ R_{k_0}`, with equal majority sign on `C_{k_0}` and maximal coupling
for `j ∈ (j_0, N]`, agreement `x^{(1)}_j = x^{(2)}_j` holds across the entire interval
`[-N, N]` (and in particular on `[-N, 0]`). -/
theorem majority_agreement_on_repaired_interval
    (S : (ℕ → Bool) → Finset ℕ) (O C : ℕ → (ℤ → Bool) → Finset ℤ)
    (R : ℕ → (ℤ → Bool) → ℤ) (hblk : HasBHSBlockDecomposition S O C R)
    (k₀ N : ℕ) (y : ℤ → Bool) (x₁ x₂ : ℤ → Bool)
    (hne : (O k₀ y).Nonempty)
    (hlt : ∀ t ∈ O k₀ y, t < -(N : ℤ))
    (hR : (N : ℤ) ≤ R k₀ y)
    (hC₀ : majoritySign x₁ (C k₀ y) = majoritySign x₂ (C k₀ y))
    (hstep : ∀ j : ℤ, (O k₀ y).max' hne < j → j ≤ (N : ℤ) →
      majoritySign x₁ (bhsDependencySet S y j) =
        majoritySign x₂ (bhsDependencySet S y j) →
      x₁ j = x₂ j) :
    ∀ j ∈ Set.Icc (-(N : ℤ)) (N : ℤ), x₁ j = x₂ j :=
  majority_agreement_on_Icc hblk k₀ N (N : ℤ) (by omega) y hR x₁ x₂ hne hlt hC₀ hstep

/-- **Sharp repair (`\label{lem:inint}`, nonpositive restriction)**: on the repaired event
`O_{k_0} ≠ ∅`, `O_{k_0} ⊆ (-∞, -N)`, `N ≤ R_{k_0}`, equal majority sign on `C_{k_0}` and
causal step agreement for `j ∈ (j_0, 0]` imply `x^{(1)}_j = x^{(2)}_j` for all `j ∈ [-N, 0]`. -/
theorem majority_agreement_on_nonpos_interval
    (S : (ℕ → Bool) → Finset ℕ) (O C : ℕ → (ℤ → Bool) → Finset ℤ)
    (R : ℕ → (ℤ → Bool) → ℤ) (hblk : HasBHSBlockDecomposition S O C R)
    (k₀ N : ℕ) (y : ℤ → Bool) (x₁ x₂ : ℤ → Bool)
    (hne : (O k₀ y).Nonempty)
    (hlt : ∀ t ∈ O k₀ y, t < -(N : ℤ))
    (hR : (N : ℤ) ≤ R k₀ y)
    (hC₀ : majoritySign x₁ (C k₀ y) = majoritySign x₂ (C k₀ y))
    (hstep : ∀ j : ℤ, (O k₀ y).max' hne < j → j ≤ 0 →
      majoritySign x₁ (bhsDependencySet S y j) =
        majoritySign x₂ (bhsDependencySet S y j) →
      x₁ j = x₂ j) :
    ∀ j ∈ Set.Icc (-(N : ℤ)) 0, x₁ j = x₂ j :=
  majority_agreement_on_Icc hblk k₀ N 0 (by omega) y (le_trans (Int.natCast_nonneg N) hR)
    x₁ x₂ hne hlt hC₀ hstep

end AppendixErratum

/-! ### Equal-Signature `g`-Chain Uniqueness (`main.tex:1192-1263`) -/

section UniqueExtremals

private def goodY (O : ℕ → (ℤ → Bool) → Finset ℤ) (R : ℕ → (ℤ → Bool) → ℤ) (k N : ℕ) :
    Set (ℤ → Bool) :=
  {y | (O k y).Nonempty ∧ (∀ t ∈ O k y, t < -(N : ℤ)) ∧ (N : ℤ) ≤ R k y}

private def boundedGoodY (O : ℕ → (ℤ → Bool) → Finset ℤ) (R : ℕ → (ℤ → Bool) → ℤ)
    (k N M : ℕ) : Set (ℤ → Bool) :=
  {y ∈ goodY O R k N | ∃ t ∈ O k y, -(M : ℤ) < t}

private lemma measurableSet_goodY {S : (ℕ → Bool) → Finset ℕ}
    {O C : ℕ → (ℤ → Bool) → Finset ℤ} {R : ℕ → (ℤ → Bool) → ℤ}
    (hblk : HasBHSBlockDecomposition S O C R) (k N : ℕ) :
    MeasurableSet (goodY O R k N) :=
  (measurableSet_finset_eq (hblk.1 k) Finset.Nonempty).inter
    ((measurableSet_finset_eq (hblk.1 k) fun s ↦ ∀ t ∈ s, t < -(N : ℤ)).inter
      (hblk.2.2.1 k measurableSet_Ici))

private lemma measurableSet_boundedGoodY {S : (ℕ → Bool) → Finset ℕ}
    {O C : ℕ → (ℤ → Bool) → Finset ℤ} {R : ℕ → (ℤ → Bool) → ℤ}
    (hblk : HasBHSBlockDecomposition S O C R) (k N M : ℕ) :
    MeasurableSet (boundedGoodY O R k N M) :=
  (measurableSet_goodY hblk k N).inter
    (measurableSet_finset_eq (hblk.1 k) fun s ↦ ∃ t ∈ s, -(M : ℤ) < t)

private lemma boundedGoodY_mono (O : ℕ → (ℤ → Bool) → Finset ℤ) (R : ℕ → (ℤ → Bool) → ℤ)
    (k N : ℕ) : Monotone (boundedGoodY O R k N) := by
  intro M₁ M₂ hM y ⟨hy, t, htO, htM⟩
  exact ⟨hy, t, htO, lt_of_le_of_lt (by omega) htM⟩

private lemma iUnion_boundedGoodY (O : ℕ → (ℤ → Bool) → Finset ℤ) (R : ℕ → (ℤ → Bool) → ℤ)
    (k N : ℕ) : (⋃ M : ℕ, boundedGoodY O R k N M) = goodY O R k N := by
  ext y
  simp only [mem_iUnion, boundedGoodY, mem_ofPred_eq]
  constructor
  · rintro ⟨_, hy, _⟩; exact hy
  · intro hy
    obtain ⟨t₀, ht₀⟩ := hy.1
    exact ⟨(-t₀).toNat + 1, hy, t₀, ht₀, by omega⟩

private lemma measurable_xOfBackward (t : ℤ) :
    Measurable (fun w : ℕ → BHSAlphabet ↦ xOfBackward w t) := by
  by_cases ht : t ≤ 0
  · have heq : (fun w : ℕ → BHSAlphabet ↦ xOfBackward w t) = fun w ↦ (w (-t).toNat).2 :=
      funext fun w ↦ xOfBackward_of_nonpos ht
    rw [heq]
    exact measurable_snd.comp (measurable_pi_apply (-t).toNat)
  · have heq : (fun w : ℕ → BHSAlphabet ↦ xOfBackward w t) = fun _ ↦ false :=
      funext fun w ↦ ite_eq_right_iff.mpr fun h ↦ absurd h ht
    rw [heq]
    exact measurable_const

private lemma measurable_majoritySign_xOfBackward (s : Finset ℤ) :
    Measurable (fun w : ℕ → BHSAlphabet ↦ majoritySign (xOfBackward w) s) := by
  have heq : (fun w : ℕ → BHSAlphabet ↦ majoritySign (xOfBackward w) s) =
      fun w ↦ Int.sign (∑ t ∈ s, if xOfBackward w t then (1 : ℤ) else -1) :=
    funext fun w ↦ by rw [majoritySign_def, spinSum_def]
  rw [heq]
  refine (Measurable.of_discrete (f := Int.sign)).comp (Finset.measurable_sum s fun t _ ↦ ?_)
  exact (Measurable.of_discrete (f := fun b : Bool ↦ if b then (1 : ℤ) else -1)).comp
    (measurable_xOfBackward t)

private lemma measurableSet_pair_goodY_majoritySign {S : (ℕ → Bool) → Finset ℕ}
    {O C : ℕ → (ℤ → Bool) → Finset ℤ} {R : ℕ → (ℤ → Bool) → ℤ}
    (hblk : HasBHSBlockDecomposition S O C R) (k N : ℕ) (c : ℤ) :
    MeasurableSet {p : (ℕ → BHSAlphabet) × (ℤ → Bool) |
      p.2 ∈ goodY O R k N ∧ majoritySign (xOfBackward p.1) (C k p.2) ≠ c} := by
  have heq : {p : (ℕ → BHSAlphabet) × (ℤ → Bool) |
        majoritySign (xOfBackward p.1) (C k p.2) ≠ c} =
      ⋃ s : Finset ℤ,
        {w : ℕ → BHSAlphabet | majoritySign (xOfBackward w) s ≠ c} ×ˢ
          {y : ℤ → Bool | C k y = s} := by
    ext ⟨w, y⟩
    simp only [mem_ofPred_eq, mem_iUnion, mem_prod]
    exact ⟨fun h ↦ ⟨C k y, by simpa using h, rfl⟩, fun ⟨s, hs, hCy⟩ ↦ by simpa [hCy] using hs⟩
  have hmaj : MeasurableSet {p : (ℕ → BHSAlphabet) × (ℤ → Bool) |
      majoritySign (xOfBackward p.1) (C k p.2) ≠ c} := by
    rw [heq]
    exact MeasurableSet.iUnion fun s ↦
      ((measurable_majoritySign_xOfBackward s) (measurableSet_singleton c).compl).prod
        (hblk.2.1 k s)
  exact ((measurableSet_goodY hblk k N).preimage measurable_snd).inter hmaj

private lemma measurableSet_twoSided_majoritySign_ne {S : (ℕ → Bool) → Finset ℕ}
    {O C : ℕ → (ℤ → Bool) → Finset ℤ} {R : ℕ → (ℤ → Bool) → ℤ}
    (hblk : HasBHSBlockDecomposition S O C R) (k : ℕ) (c : ℤ) :
    MeasurableSet {z : ℤ → BHSAlphabet |
      majoritySign (fun i ↦ (z i).2) (C k (fun i ↦ (z i).1)) ≠ c} := by
  have hm_y : Measurable (fun z : ℤ → BHSAlphabet ↦ fun i : ℤ ↦ (z i).1) :=
    measurable_pi_iff.mpr fun i ↦ measurable_fst.comp (measurable_pi_apply i)
  have hm_maj : ∀ s : Finset ℤ,
      Measurable (fun z : ℤ → BHSAlphabet ↦ majoritySign (fun i ↦ (z i).2) s) := fun s ↦ by
    have heq_m : (fun z : ℤ → BHSAlphabet ↦ majoritySign (fun i ↦ (z i).2) s) =
        fun z ↦ Int.sign (∑ t ∈ s, if (z t).2 then (1 : ℤ) else -1) :=
      funext fun z ↦ by rw [majoritySign_def, spinSum_def]
    rw [heq_m]
    refine (Measurable.of_discrete (f := Int.sign)).comp (Finset.measurable_sum s fun t _ ↦ ?_)
    exact (Measurable.of_discrete (f := fun b : Bool ↦ if b then (1 : ℤ) else -1)).comp
      (measurable_snd.comp (measurable_pi_apply t))
  have heq : {z : ℤ → BHSAlphabet |
        majoritySign (fun i ↦ (z i).2) (C k (fun i ↦ (z i).1)) ≠ c} =
      ⋃ s : Finset ℤ,
        {z | C k (fun i ↦ (z i).1) = s} ∩ {z | majoritySign (fun i ↦ (z i).2) s ≠ c} := by
    ext z
    simp only [mem_ofPred_eq, mem_iUnion, mem_inter_iff]
    exact ⟨fun h ↦ ⟨C k _, rfl, h⟩, fun ⟨s, hCs, hs⟩ ↦ by rwa [hCs]⟩
  rw [heq]
  exact MeasurableSet.iUnion fun s ↦
    ((hblk.2.1 k s).preimage hm_y).inter ((hm_maj s) (measurableSet_singleton c).compl)

private lemma xOfBackward_twoSidedBackwardProj_of_nonpos (z : ℤ → BHSAlphabet) {t : ℤ}
    (ht : t ≤ 0) : xOfBackward (twoSidedBackwardProj z) t = (z t).2 := by
  rw [xOfBackward_of_nonpos ht, twoSidedBackwardProj_apply]
  exact congrArg (fun u : ℤ ↦ (z u).2) (by omega)

private lemma preimage_pair_goodY_majoritySign {S : (ℕ → Bool) → Finset ℕ}
    {O C : ℕ → (ℤ → Bool) → Finset ℤ} {R : ℕ → (ℤ → Bool) → ℤ}
    (hblk : HasBHSBlockDecomposition S O C R) (k N : ℕ) (c : ℤ) :
    ((fun z : ℤ → BHSAlphabet ↦ (twoSidedBackwardProj z, fun j ↦ (z j).1)) ⁻¹'
      {p | p.2 ∈ goodY O R k N ∧ majoritySign (xOfBackward p.1) (C k p.2) ≠ c}) =
    {z : ℤ → BHSAlphabet | (fun j ↦ (z j).1) ∈ goodY O R k N ∧
      majoritySign (fun i ↦ (z i).2) (C k (fun j ↦ (z j).1)) ≠ c} := by
  ext z
  simp only [mem_preimage, mem_ofPred_eq]
  refine and_congr_right fun hy ↦ ?_
  obtain ⟨hne, hlt, _⟩ := hy
  let y := fun j : ℤ ↦ (z j).1
  let j₀ : ℤ := (O k y).max' hne
  have hj₀_mem : j₀ ∈ O k y := Finset.max'_mem _ hne
  have hj₀_max : ∀ t ∈ O k y, t ≤ j₀ := fun t ht ↦ Finset.le_max' _ t ht
  have hC_nonpos : ∀ t ∈ C k y, t ≤ 0 := fun t ht ↦
    le_trans ((hblk.2.2.2.1 k y j₀ hj₀_mem hj₀_max).2 t ht)
      (le_trans (hlt j₀ hj₀_mem).le (by omega))
  have hmaj_eq : majoritySign (xOfBackward (twoSidedBackwardProj z)) (C k y) =
      majoritySign (fun i ↦ (z i).2) (C k y) :=
    majoritySign_congr fun t ht ↦ xOfBackward_twoSidedBackwardProj_of_nonpos z (hC_nonpos t ht)
  rw [hmaj_eq]

private lemma tendsto_twoSided_majoritySign_ne_zero {S : (ℕ → Bool) → Finset ℕ}
    {ξ : (ℕ → Bool) → ℝ} (hrule : IsBHSRule S ξ)
    {O C : ℕ → (ℤ → Bool) → Finset ℤ} {R : ℕ → (ℤ → Bool) → ℤ}
    (hblk : HasBHSBlockDecomposition S O C R) {X : (ℕ → BHSAlphabet) → ℤ}
    (hX : IsBHSTailSignature (bhsTransitionFun S ξ) hrule.isDoeblinFunction C X)
    {μ : Measure (ℕ → BHSAlphabet)}
    (hμ : isGChain (bhsTransitionFun S ξ) hrule.isDoeblinFunction μ)
    (c : ℤ) (hc : μ {w | X w = c} = 1) :
    Tendsto (fun k : ℕ ↦
      twoSidedGChainLaw (bhsTransitionFun S ξ) hrule.isDoeblinFunction μ
        {z | majoritySign (fun i ↦ (z i).2) (C k (fun i ↦ (z i).1)) ≠ c})
      atTop (nhds 0) := by
  let g := bhsTransitionFun S ξ
  let hg := hrule.isDoeblinFunction
  let P₂ := twoSidedGChainLaw g hg μ
  have := hμ.1
  have := isProbabilityMeasure_twoSidedGChainLaw g hg μ
  let Sne : Set (ℕ → BHSAlphabet) := {w | X w ≠ c}
  have hSne_meas : MeasurableSet Sne := (hX.1 (measurableSet_singleton c)).compl
  have hc_compl : μ Sne = 0 := by
    have hmeas : MeasurableSet {w : ℕ → BHSAlphabet | X w = c} :=
      hX.1 (measurableSet_singleton c)
    have h1 : μ {w | X w = c}ᶜ = 1 - μ {w | X w = c} := prob_compl_eq_one_sub hmeas
    rw [hc, tsub_self] at h1
    exact h1
  have hae_c : ∀ᵐ z ∂P₂, X (twoSidedBackwardProj z) = c := by
    rw [ae_iff]
    have hpre : {z : ℤ → BHSAlphabet | ¬ X (twoSidedBackwardProj z) = c} =
        twoSidedBackwardProj ⁻¹' Sne := rfl
    rw [hpre, ← Measure.map_apply measurable_twoSidedBackwardProj hSne_meas,
      map_twoSidedBackwardProj_twoSidedGChainLaw]
    exact hc_compl
  let B : ℕ → Set (ℤ → BHSAlphabet) := fun k ↦
    {z | majoritySign (fun i ↦ (z i).2) (C k (fun i ↦ (z i).1)) ≠ c}
  have hB_meas : ∀ k : ℕ, MeasurableSet (B k) := fun k ↦
    measurableSet_twoSided_majoritySign_ne hblk k c
  let φ : ℕ → (ℤ → BHSAlphabet) → ℝ := fun k ↦ (B k).indicator 1
  have hae_lim : ∀ᵐ z ∂P₂, Tendsto (fun k : ℕ ↦ φ k z) atTop (nhds 0) := by
    refine ((hX.2.2.2 μ hμ).2.and hae_c).mono fun z ⟨hlim, hXc⟩ ↦ ?_
    rw [hXc, nhds_discrete, tendsto_pure] at hlim
    have hzero : ∀ᶠ k : ℕ in atTop, φ k z = 0 := hlim.mono fun k hk ↦ by
      simp [φ, B, hk]
    exact tendsto_const_nhds.congr' (hzero.mono fun _ h ↦ h.symm)
  have hbound : ∀ k : ℕ, ∀ᵐ z ∂P₂, ‖φ k z‖ ≤ (1 : ℝ) := fun k ↦ ae_of_all _ fun z ↦ by
    by_cases hz : z ∈ B k <;> simp [φ, hz]
  have hdct : Tendsto (fun k : ℕ ↦ ∫ z, φ k z ∂P₂) atTop (nhds (∫ z, (0 : ℝ) ∂P₂)) :=
    tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (fun k ↦ (measurable_one.indicator (hB_meas k)).aestronglyMeasurable)
      (integrable_const (1 : ℝ)) hbound hae_lim
  have hreal : Tendsto (fun k : ℕ ↦ (P₂ (B k)).toReal) atTop (nhds 0) := by
    simpa only [φ, integral_indicator_one (hB_meas _), Measure.real, integral_zero] using hdct
  have henn : Tendsto (fun k : ℕ ↦ ENNReal.ofReal (P₂ (B k)).toReal) atTop
      (nhds (ENNReal.ofReal 0)) :=
    ENNReal.tendsto_ofReal hreal
  simp_rw [ENNReal.ofReal_toReal (measure_ne_top P₂ _)] at henn
  simpa only [ENNReal.ofReal_zero] using henn

private lemma coupledHorizon_badSign_le {S : (ℕ → Bool) → Finset ℕ} {ξ : (ℕ → Bool) → ℝ}
    (hrule : IsBHSRule S ξ) {O C : ℕ → (ℤ → Bool) → Finset ℤ} {R : ℕ → (ℤ → Bool) → ℤ}
    (hblk : HasBHSBlockDecomposition S O C R) {μ₁ μ₂ : Measure (ℕ → BHSAlphabet)}
    (hμ₁ : isGChain (bhsTransitionFun S ξ) hrule.isDoeblinFunction μ₁)
    (hμ₂ : isGChain (bhsTransitionFun S ξ) hrule.isDoeblinFunction μ₂)
    (M k₀ N : ℕ) (c : ℤ) :
    coupledHorizonLaw hrule μ₁ μ₂ M
        {t | t.1 ∈ goodY O R k₀ N ∧ majoritySign (xOfBackward t.2.1) (C k₀ t.1) ≠ c} ≤
      twoSidedGChainLaw (bhsTransitionFun S ξ) hrule.isDoeblinFunction μ₁
        {z | majoritySign (fun i ↦ (z i).2) (C k₀ (fun i ↦ (z i).1)) ≠ c} ∧
    coupledHorizonLaw hrule μ₁ μ₂ M
        {t | t.1 ∈ goodY O R k₀ N ∧ majoritySign (xOfBackward t.2.2) (C k₀ t.1) ≠ c} ≤
      twoSidedGChainLaw (bhsTransitionFun S ξ) hrule.isDoeblinFunction μ₂
        {z | majoritySign (fun i ↦ (z i).2) (C k₀ (fun i ↦ (z i).1)) ≠ c} := by
  have := hμ₁.1
  have := hμ₂.1
  let Q : Set ((ℕ → BHSAlphabet) × (ℤ → Bool)) :=
    {p | p.2 ∈ goodY O R k₀ N ∧ majoritySign (xOfBackward p.1) (C k₀ p.2) ≠ c}
  have hQ_meas : MeasurableSet Q := measurableSet_pair_goodY_majoritySign hblk k₀ N c
  have hm1 : Measurable (fun t : (ℤ → Bool) × (ℕ → BHSAlphabet) × (ℕ → BHSAlphabet) ↦
      (t.2.1, t.1)) :=
    (measurable_fst.comp measurable_snd).prodMk measurable_fst
  have hm2 : Measurable (fun t : (ℤ → Bool) × (ℕ → BHSAlphabet) × (ℕ → BHSAlphabet) ↦
      (t.2.2, t.1)) :=
    (measurable_snd.comp measurable_snd).prodMk measurable_fst
  have hmz : Measurable (fun z : ℤ → BHSAlphabet ↦
      (twoSidedBackwardProj z, fun j : ℤ ↦ (z j).1)) :=
    measurable_twoSidedBackwardProj.prodMk
      (measurable_pi_iff.mpr fun j ↦ measurable_fst.comp (measurable_pi_apply j))
  refine ⟨?_, ?_⟩
  · have h1 := congrArg (fun ν : Measure ((ℕ → BHSAlphabet) × (ℤ → Bool)) ↦ ν Q)
      (map_w1_y_coupledHorizonLaw hrule (μ₂ := μ₂) hμ₁ M)
    rw [Measure.map_apply hm1 hQ_meas, Measure.map_apply hmz hQ_meas,
      preimage_pair_goodY_majoritySign hblk k₀ N c] at h1
    change coupledHorizonLaw hrule μ₁ μ₂ M
        {t | t.1 ∈ goodY O R k₀ N ∧ majoritySign (xOfBackward t.2.1) (C k₀ t.1) ≠ c} =
      twoSidedGChainLaw (bhsTransitionFun S ξ) hrule.isDoeblinFunction μ₁
        {z | (fun j ↦ (z j).1) ∈ goodY O R k₀ N ∧
          majoritySign (fun i ↦ (z i).2) (C k₀ (fun j ↦ (z j).1)) ≠ c} at h1
    rw [h1]
    exact measure_mono fun z hz ↦ hz.2
  · have h2 := congrArg (fun ν : Measure ((ℕ → BHSAlphabet) × (ℤ → Bool)) ↦ ν Q)
      (map_w2_y_coupledHorizonLaw hrule (μ₁ := μ₁) hμ₂ M)
    rw [Measure.map_apply hm2 hQ_meas, Measure.map_apply hmz hQ_meas,
      preimage_pair_goodY_majoritySign hblk k₀ N c] at h2
    change coupledHorizonLaw hrule μ₁ μ₂ M
        {t | t.1 ∈ goodY O R k₀ N ∧ majoritySign (xOfBackward t.2.2) (C k₀ t.1) ≠ c} =
      twoSidedGChainLaw (bhsTransitionFun S ξ) hrule.isDoeblinFunction μ₂
        {z | (fun j ↦ (z j).1) ∈ goodY O R k₀ N ∧
          majoritySign (fun i ↦ (z i).2) (C k₀ (fun j ↦ (z j).1)) ≠ c} at h2
    rw [h2]
    exact measure_mono fun z hz ↦ hz.2

private lemma prefixProj_measure_le_of_tailSignature {S : (ℕ → Bool) → Finset ℕ}
    {ξ : (ℕ → Bool) → ℝ} (hrule : IsBHSRule S ξ)
    {O C : ℕ → (ℤ → Bool) → Finset ℤ} {R : ℕ → (ℤ → Bool) → ℤ}
    (hblk : HasBHSBlockDecomposition S O C R) {X : (ℕ → BHSAlphabet) → ℤ}
    (hX : IsBHSTailSignature (bhsTransitionFun S ξ) hrule.isDoeblinFunction C X)
    {μ₁ μ₂ : Measure (ℕ → BHSAlphabet)}
    (hμ₁ : isGChain (bhsTransitionFun S ξ) hrule.isDoeblinFunction μ₁)
    (hμ₂ : isGChain (bhsTransitionFun S ξ) hrule.isDoeblinFunction μ₂)
    (c : ℤ) (hc₁ : μ₁ {w | X w = c} = 1) (hc₂ : μ₂ {w | X w = c} = 1)
    (N : ℕ) (p : Fin N → BHSAlphabet) :
    μ₁ {w | TauCeti.Probability.prefixProj BHSAlphabet N w = p} ≤
      μ₂ {w | TauCeti.Probability.prefixProj BHSAlphabet N w = p} := by
  have := hμ₁.1
  have := hμ₂.1
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  let δ₀ : ℝ≥0 := ε / 4
  have hδ₀_pos : (0 : ℝ≥0) < δ₀ := div_pos hε zero_lt_four
  have hδ_pos : (0 : ℝ≥0∞) < (δ₀ : ℝ≥0∞) := ENNReal.coe_pos.mpr hδ₀_pos
  have hgood_lim : Tendsto
      (fun k : ℕ ↦ bernoulliHomMeasure ℤ fairCoinParam (goodY O R k N)ᶜ) atTop (nhds 0) := by
    have h1 : ∀ k : ℕ, bernoulliHomMeasure ℤ fairCoinParam (goodY O R k N)ᶜ =
        1 - bernoulliHomMeasure ℤ fairCoinParam (goodY O R k N) := fun k ↦
      prob_compl_eq_one_sub (measurableSet_goodY hblk k N)
    simp_rw [h1]
    have hblkN : Tendsto
        (fun k : ℕ ↦ bernoulliHomMeasure ℤ fairCoinParam (goodY O R k N)) atTop (nhds 1) :=
      hblk.2.2.2.2.2 N
    simpa using ENNReal.Tendsto.sub tendsto_const_nhds hblkN (Or.inl ENNReal.one_ne_top)
  have hbad1_lim := tendsto_twoSided_majoritySign_ne_zero hrule hblk hX hμ₁ c hc₁
  have hbad2_lim := tendsto_twoSided_majoritySign_ne_zero hrule hblk hX hμ₂ c hc₂
  have hev_k : ∀ᶠ k : ℕ in atTop,
      bernoulliHomMeasure ℤ fairCoinParam (goodY O R k N)ᶜ < (δ₀ : ℝ≥0∞) ∧
      twoSidedGChainLaw (bhsTransitionFun S ξ) hrule.isDoeblinFunction μ₁
        {z | majoritySign (fun i ↦ (z i).2) (C k (fun i ↦ (z i).1)) ≠ c} < (δ₀ : ℝ≥0∞) ∧
      twoSidedGChainLaw (bhsTransitionFun S ξ) hrule.isDoeblinFunction μ₂
        {z | majoritySign (fun i ↦ (z i).2) (C k (fun i ↦ (z i).1)) ≠ c} < (δ₀ : ℝ≥0∞) :=
    (hgood_lim.eventually (Iio_mem_nhds hδ_pos)).and
      ((hbad1_lim.eventually (Iio_mem_nhds hδ_pos)).and
        (hbad2_lim.eventually (Iio_mem_nhds hδ_pos)))
  obtain ⟨k₀, hk₀_y, hk₀_1, hk₀_2⟩ := hev_k.exists
  have hM_good : Tendsto
      (fun M : ℕ ↦ bernoulliHomMeasure ℤ fairCoinParam (boundedGoodY O R k₀ N M))
      atTop (nhds (bernoulliHomMeasure ℤ fairCoinParam (goodY O R k₀ N))) := by
    have huni := tendsto_measure_iUnion_atTop (μ := bernoulliHomMeasure ℤ fairCoinParam)
      (boundedGoodY_mono O R k₀ N)
    rwa [iUnion_boundedGoodY] at huni
  have hM_compl : Tendsto
      (fun M : ℕ ↦ bernoulliHomMeasure ℤ fairCoinParam (boundedGoodY O R k₀ N M)ᶜ)
      atTop (nhds (bernoulliHomMeasure ℤ fairCoinParam (goodY O R k₀ N)ᶜ)) := by
    have h1 : ∀ M : ℕ, bernoulliHomMeasure ℤ fairCoinParam (boundedGoodY O R k₀ N M)ᶜ =
        1 - bernoulliHomMeasure ℤ fairCoinParam (boundedGoodY O R k₀ N M) := fun M ↦
      prob_compl_eq_one_sub (measurableSet_boundedGoodY hblk k₀ N M)
    have h2 : bernoulliHomMeasure ℤ fairCoinParam (goodY O R k₀ N)ᶜ =
        1 - bernoulliHomMeasure ℤ fairCoinParam (goodY O R k₀ N) :=
      prob_compl_eq_one_sub (measurableSet_goodY hblk k₀ N)
    simp_rw [h1, h2]
    exact ENNReal.Tendsto.sub tendsto_const_nhds hM_good (Or.inl ENNReal.one_ne_top)
  obtain ⟨M, hM_lt⟩ := (hM_compl.eventually (Iio_mem_nhds hk₀_y)).exists
  let P := coupledHorizonLaw hrule μ₁ μ₂ M
  let E : Set (ℕ → BHSAlphabet) := {w | TauCeti.Probability.prefixProj BHSAlphabet N w = p}
  let GoodT : Set ((ℤ → Bool) × (ℕ → BHSAlphabet) × (ℕ → BHSAlphabet)) :=
    {t | t.1 ∈ boundedGoodY O R k₀ N M ∧
      majoritySign (xOfBackward t.2.1) (C k₀ t.1) = c ∧
      majoritySign (xOfBackward t.2.2) (C k₀ t.1) = c}
  have hae_agree : ∀ᵐ t ∂P, t ∈ GoodT → (t.2.1 ∈ E ↔ t.2.2 ∈ E) := by
    refine ((ae_y_eq_backward_coupledHorizonLaw hrule hμ₁ hμ₂ M).and
      (ae_causal_agreement_coupledHorizonLaw hrule hμ₁ hμ₂ M)).mono fun ⟨y, w₁, w₂⟩
        ⟨hy_eq, hstep⟩ ⟨hy_bnd, hmaj₁, hmaj₂⟩ ↦ ?_
    obtain ⟨⟨hne, hlt, hR⟩, u, huO, huM⟩ := hy_bnd
    let j₀ : ℤ := (O k₀ y).max' hne
    have hj₀_M : -(M : ℤ) < j₀ := lt_of_lt_of_le huM (Finset.le_max' _ u huO)
    have hagree := majority_agreement_on_nonpos_interval S O C R hblk k₀ N y
      (xOfBackward w₁) (xOfBackward w₂) hne hlt hR (hmaj₁.trans hmaj₂.symm)
      fun j hj₀ hj0 ↦ hstep j (hj₀_M.trans hj₀) hj0
    have hw_eq : TauCeti.Probability.prefixProj BHSAlphabet N w₁ =
        TauCeti.Probability.prefixProj BHSAlphabet N w₂ := by
      funext i
      have hi : i.1 < N := i.isLt
      have hi_mem : -(i.1 : ℤ) ∈ Set.Icc (-(N : ℤ)) 0 := ⟨by omega, by omega⟩
      have hx := hagree (-(i.1 : ℤ)) hi_mem
      rw [xOfBackward_of_nonpos (by omega), xOfBackward_of_nonpos (by omega),
        show (-(-(i.1 : ℤ))).toNat = i.1 by omega] at hx
      exact Prod.ext ((hy_eq i.1).1.trans (hy_eq i.1).2.symm) hx
    simp [E, hw_eq]
  have hP_le : P {t | t.2.1 ∈ E} ≤ P {t | t.2.2 ∈ E} + P GoodTᶜ := by
    have hae_sub : ∀ᵐ t ∂P, t ∈ ({t | t.2.1 ∈ E} : Set _) →
        t ∈ ({t | t.2.2 ∈ E} ∪ GoodTᶜ) :=
      hae_agree.mono fun t ht ht1 ↦ by
        by_cases hgt : t ∈ GoodT
        · exact Or.inl ((ht hgt).mp ht1)
        · exact Or.inr hgt
    exact (measure_mono_ae hae_sub).trans (measure_union_le _ _)
  let B₀ : Set ((ℤ → Bool) × (ℕ → BHSAlphabet) × (ℕ → BHSAlphabet)) :=
    {t | t.1 ∉ boundedGoodY O R k₀ N M}
  let B₁ : Set ((ℤ → Bool) × (ℕ → BHSAlphabet) × (ℕ → BHSAlphabet)) :=
    {t | t.1 ∈ goodY O R k₀ N ∧ majoritySign (xOfBackward t.2.1) (C k₀ t.1) ≠ c}
  let B₂ : Set ((ℤ → Bool) × (ℕ → BHSAlphabet) × (ℕ → BHSAlphabet)) :=
    {t | t.1 ∈ goodY O R k₀ N ∧ majoritySign (xOfBackward t.2.2) (C k₀ t.1) ≠ c}
  have hcompl_sub : GoodTᶜ ⊆ B₀ ∪ (B₁ ∪ B₂) := by
    intro t ht
    by_cases hy : t.1 ∈ boundedGoodY O R k₀ N M
    · by_cases h1 : majoritySign (xOfBackward t.2.1) (C k₀ t.1) = c
      · refine Or.inr (Or.inr ⟨hy.1, fun h2 ↦ ht ⟨hy, h1, h2⟩⟩)
      · exact Or.inr (Or.inl ⟨hy.1, h1⟩)
    · exact Or.inl hy
  have hPB₀ : P B₀ = bernoulliHomMeasure ℤ fairCoinParam (boundedGoodY O R k₀ N M)ᶜ := by
    have hE_meas : MeasurableSet (boundedGoodY O R k₀ N M)ᶜ :=
      (measurableSet_boundedGoodY hblk k₀ N M).compl
    have h1 := congrArg (fun ν : Measure (ℤ → Bool) ↦ ν (boundedGoodY O R k₀ N M)ᶜ)
      (map_y_coupledHorizonLaw hrule μ₁ μ₂ M)
    rwa [Measure.map_apply measurable_fst hE_meas] at h1
  have hbad := coupledHorizon_badSign_le hrule hblk hμ₁ hμ₂ M k₀ N c
  have hGood_le : P GoodTᶜ ≤ (δ₀ : ℝ≥0∞) + (δ₀ : ℝ≥0∞) + (δ₀ : ℝ≥0∞) := by
    calc P GoodTᶜ
        ≤ P (B₀ ∪ (B₁ ∪ B₂)) := measure_mono hcompl_sub
      _ ≤ P B₀ + P (B₁ ∪ B₂) := measure_union_le _ _
      _ ≤ P B₀ + (P B₁ + P B₂) := add_le_add le_rfl (measure_union_le _ _)
      _ ≤ (δ₀ : ℝ≥0∞) + ((δ₀ : ℝ≥0∞) + (δ₀ : ℝ≥0∞)) :=
        add_le_add (hPB₀ ▸ hM_lt.le) (add_le_add (hbad.1.trans hk₀_1.le) (hbad.2.trans hk₀_2.le))
      _ = (δ₀ : ℝ≥0∞) + (δ₀ : ℝ≥0∞) + (δ₀ : ℝ≥0∞) := (add_assoc _ _ _).symm
  have hE_meas : MeasurableSet E :=
    (TauCeti.Probability.measurable_prefixProj N) (measurableSet_singleton p)
  have hPE₁ : P {t | t.2.1 ∈ E} = μ₁ E := by
    have h1 := congrArg (fun ν : Measure (ℕ → BHSAlphabet) ↦ ν E)
      (map_w1_coupledHorizonLaw hrule (μ₂ := μ₂) hμ₁ M)
    have hm1 : Measurable (fun t : (ℤ → Bool) × (ℕ → BHSAlphabet) × (ℕ → BHSAlphabet) ↦
        t.2.1) :=
      measurable_fst.comp measurable_snd
    rw [Measure.map_apply hm1 hE_meas] at h1
    exact h1
  have hPE₂ : P {t | t.2.2 ∈ E} = μ₂ E := by
    have h2 := congrArg (fun ν : Measure (ℕ → BHSAlphabet) ↦ ν E)
      (map_w2_coupledHorizonLaw hrule (μ₁ := μ₁) hμ₂ M)
    have hm2 : Measurable (fun t : (ℤ → Bool) × (ℕ → BHSAlphabet) × (ℕ → BHSAlphabet) ↦
        t.2.2) :=
      measurable_snd.comp measurable_snd
    rw [Measure.map_apply hm2 hE_meas] at h2
    exact h2
  have hsum_le : (δ₀ : ℝ≥0∞) + (δ₀ : ℝ≥0∞) + (δ₀ : ℝ≥0∞) ≤ (ε : ℝ≥0∞) := by
    have hnn : δ₀ + δ₀ + δ₀ ≤ ε := by
      rw [← NNReal.coe_le_coe]
      push_cast [δ₀]
      have hε0 : (0 : ℝ) ≤ (ε : ℝ) := ε.coe_nonneg
      linarith
    exact_mod_cast hnn
  calc μ₁ E = P {t | t.2.1 ∈ E} := hPE₁.symm
    _ ≤ P {t | t.2.2 ∈ E} + P GoodTᶜ := hP_le
    _ ≤ μ₂ E + ((δ₀ : ℝ≥0∞) + (δ₀ : ℝ≥0∞) + (δ₀ : ℝ≥0∞)) := add_le_add hPE₂.le hGood_le
    _ ≤ μ₂ E + (ε : ℝ≥0∞) := add_le_add le_rfl hsum_le

/-- Equal-signature `g`-chains on a BHS system with a block decomposition and tail signature are
equal (`main.tex:1192-1263`). -/
theorem bhs_eq_of_isGChain_tailSignature_eq {S : (ℕ → Bool) → Finset ℕ} {ξ : (ℕ → Bool) → ℝ}
    (hrule : IsBHSRule S ξ) {O C : ℕ → (ℤ → Bool) → Finset ℤ} {R : ℕ → (ℤ → Bool) → ℤ}
    (hblk : HasBHSBlockDecomposition S O C R) {X : (ℕ → BHSAlphabet) → ℤ}
    (hX : IsBHSTailSignature (bhsTransitionFun S ξ) hrule.isDoeblinFunction C X)
    {μ₁ μ₂ : Measure (ℕ → BHSAlphabet)}
    (hμ₁ : isGChain (bhsTransitionFun S ξ) hrule.isDoeblinFunction μ₁)
    (hμ₂ : isGChain (bhsTransitionFun S ξ) hrule.isDoeblinFunction μ₂)
    (c : ℤ) (hc₁ : μ₁ {w | X w = c} = 1) (hc₂ : μ₂ {w | X w = c} = 1) :
    μ₁ = μ₂ := by
  have := hμ₁.1
  have := hμ₂.1
  refine eq_of_map_prefixProj_eq (by rw [measure_univ, measure_univ]) fun N p ↦ le_antisymm
    (prefixProj_measure_le_of_tailSignature hrule hblk hX hμ₁ hμ₂ c hc₁ hc₂ N p)
    (prefixProj_measure_le_of_tailSignature hrule hblk hX hμ₂ hμ₁ c hc₂ hc₁ N p)

/-- Specialization of `bhs_eq_of_isGChain_tailSignature_eq` to signature value `+1`
(`\eqref{eq:mumu}`, `main.tex:1195-1197`). -/
theorem bhs_eq_of_isGChain_tailSignature {S : (ℕ → Bool) → Finset ℕ} {ξ : (ℕ → Bool) → ℝ}
    (hrule : IsBHSRule S ξ) {O C : ℕ → (ℤ → Bool) → Finset ℤ} {R : ℕ → (ℤ → Bool) → ℤ}
    (hblk : HasBHSBlockDecomposition S O C R) {X : (ℕ → BHSAlphabet) → ℤ}
    (hX : IsBHSTailSignature (bhsTransitionFun S ξ) hrule.isDoeblinFunction C X)
    {μ₁ μ₂ : Measure (ℕ → BHSAlphabet)}
    (hμ₁ : isGChain (bhsTransitionFun S ξ) hrule.isDoeblinFunction μ₁)
    (hμ₂ : isGChain (bhsTransitionFun S ξ) hrule.isDoeblinFunction μ₂)
    (h1 : μ₁ {w | X w = 1} = 1) (h2 : μ₂ {w | X w = 1} = 1) :
    μ₁ = μ₂ :=
  bhs_eq_of_isGChain_tailSignature_eq hrule hblk hX hμ₁ hμ₂ 1 h1 h2

end UniqueExtremals

/-! ### Complete Proof of `\eqref{sole}` from Any BHS Block-Tail Witness -/

section SoleTheorem

private lemma dualTransferOp_add {A : Type*} [Fintype A] [TopologicalSpace A]
    [MeasurableSpace A] [BorelSpace A] (g : (ℕ → A) → ℝ) (hg : IsDoeblinFunction g)
    (μ₁ μ₂ : Measure (ℕ → A)) :
    dualTransferOp g hg (μ₁ + μ₂) = dualTransferOp g hg μ₁ + dualTransferOp g hg μ₂ := by
  ext E hE
  rw [add_apply, ← lintegral_indicator_one hE, ← lintegral_indicator_one hE,
    ← lintegral_indicator_one hE,
    lintegral_dualTransferOp g hg (μ₁ + μ₂) (measurable_one.indicator hE),
    lintegral_dualTransferOp g hg μ₁ (measurable_one.indicator hE),
    lintegral_dualTransferOp g hg μ₂ (measurable_one.indicator hE),
    lintegral_add_measure]

/-- **Appendix Theorem (`\eqref{sole}`, `main.tex:1158-1265`)**: for any BHS witness
`(S, ξ, νPos, νNeg, O, C, R, X)`, the sets of `g`-chains and Doeblin measures coincide and equal
`conv{νPos, νNeg}`. -/
theorem bhs_sole_of_witness {S : (ℕ → Bool) → Finset ℕ} {ξ : (ℕ → Bool) → ℝ}
    (hrule : IsBHSRule S ξ) {νPos νNeg : Measure (ℕ → BHSAlphabet)}
    (hdoebPos : IsDoeblinMeasure (bhsTransitionFun S ξ) hrule.isDoeblinFunction νPos)
    (hdoebNeg : IsDoeblinMeasure (bhsTransitionFun S ξ) hrule.isDoeblinFunction νNeg)
    {O C : ℕ → (ℤ → Bool) → Finset ℤ} {R : ℕ → (ℤ → Bool) → ℤ}
    (hblk : HasBHSBlockDecomposition S O C R) {X : (ℕ → BHSAlphabet) → ℤ}
    (hX : IsBHSTailSignature (bhsTransitionFun S ξ) hrule.isDoeblinFunction C X)
    (hpos : νPos {w | X w = 1} = 1) (hneg : νNeg {w | X w = -1} = 1) :
    (∀ μ, isGChain (bhsTransitionFun S ξ) hrule.isDoeblinFunction μ ↔
      IsDoeblinMeasure (bhsTransitionFun S ξ) hrule.isDoeblinFunction μ) ∧
    (∀ μ, IsDoeblinMeasure (bhsTransitionFun S ξ) hrule.isDoeblinFunction μ ↔
      ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧
        μ = ENNReal.ofReal t • νPos + ENNReal.ofReal (1 - t) • νNeg) := by
  let g := bhsTransitionFun S ξ
  let hg := hrule.isDoeblinFunction
  have hconv_doeb : ∀ {μ : Measure (ℕ → BHSAlphabet)} {t : ℝ}, 0 ≤ t → t ≤ 1 →
      μ = ENNReal.ofReal t • νPos + ENNReal.ofReal (1 - t) • νNeg →
      IsDoeblinMeasure g hg μ := by
    intro μ t ht0 ht1 hμ_eq
    have := hdoebPos.1
    have := hdoebNeg.1
    have hprob : IsProbabilityMeasure μ := ⟨by
      rw [hμ_eq, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
        measure_univ, measure_univ, mul_one, mul_one,
        ← ENNReal.ofReal_add ht0 (sub_nonneg.mpr ht1)]
      norm_num⟩
    refine ⟨hprob, ?_⟩
    rw [hμ_eq, dualTransferOp_add, dualTransferOp_smul, dualTransferOp_smul,
      hdoebPos.2, hdoebNeg.2]
  have hchain_conv : ∀ μ : Measure (ℕ → BHSAlphabet), isGChain g hg μ →
      ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧
        μ = ENNReal.ofReal t • νPos + ENNReal.ofReal (1 - t) • νNeg := by
    intro μ hμ
    have := hμ.1
    let Spos : Set (ℕ → BHSAlphabet) := {w | X w = 1}
    let Sneg : Set (ℕ → BHSAlphabet) := {w | X w = -1}
    have hSpos_meas : MeasurableSet Spos := hX.1 (measurableSet_singleton 1)
    have hSneg_meas : MeasurableSet Sneg := hX.1 (measurableSet_singleton (-1))
    have hpre_pos : TauCeti.Probability.shift BHSAlphabet ⁻¹' Spos = Spos := by
      ext w; simp [Spos, hX.2.1 w]
    have hpre_neg : TauCeti.Probability.shift BHSAlphabet ⁻¹' Sneg = Sneg := by
      ext w; simp [Sneg, hX.2.1 w]
    have hdecomp : μ = μ.restrict Spos + μ.restrict Sneg := by
      have hae : ∀ᵐ w ∂μ, w ∈ Spos ∪ Sneg := (hX.2.2.2 μ hμ).1
      have hzero : μ (Sposᶜ ∩ Snegᶜ) = 0 := by
        have heq : Sposᶜ ∩ Snegᶜ = (Spos ∪ Sneg)ᶜ := (Set.compl_union Spos Sneg).symm
        rw [heq]
        change μ {w | ¬ w ∈ Spos ∪ Sneg} = 0
        rw [← ae_iff]
        exact hae
      have hsub : Sneg ⊆ Sposᶜ := fun w hw1 hw2 ↦ by
        simp only [Spos, Sneg, mem_ofPred_eq] at hw1 hw2
        omega
      ext E hE
      rw [add_apply, Measure.restrict_apply hE, Measure.restrict_apply hE]
      have h1 := measure_inter_add_sdiff (μ := μ) E hSpos_meas
      have h2 := measure_inter_add_sdiff (μ := μ) (E \ Spos) hSneg_meas
      have hdiff_zero : μ ((E \ Spos) \ Sneg) = 0 :=
        measure_mono_null (fun w hw ↦ show w ∈ Sposᶜ ∩ Snegᶜ from ⟨hw.1.2, hw.2⟩) hzero
      have hinter_eq : (E \ Spos) ∩ Sneg = E ∩ Sneg := by
        ext w; exact ⟨fun hw ↦ ⟨hw.1.1, hw.2⟩,
          fun hw ↦ ⟨⟨hw.1, hsub hw.2⟩, hw.2⟩⟩
      rw [hinter_eq, hdiff_zero, add_zero] at h2
      rw [h2, h1]
    have hsum_one : μ Spos + μ Sneg = 1 := by
      have h1 := congrArg (fun ν : Measure (ℕ → BHSAlphabet) ↦ ν Set.univ) hdecomp
      simpa only [measure_univ, add_apply, Measure.restrict_apply MeasurableSet.univ,
        Set.univ_inter] using h1.symm
    let t : ℝ := (μ Spos).toReal
    have ht0 : 0 ≤ t := ENNReal.toReal_nonneg
    have ht1 : t ≤ 1 := by
      have hle : μ Spos ≤ 1 := by
        simpa [measure_univ] using measure_mono (μ := μ) (Set.subset_univ Spos)
      simpa [t] using ENNReal.toReal_mono ENNReal.one_ne_top hle
    have hSpos_eq : ENNReal.ofReal t = μ Spos := ENNReal.ofReal_toReal (measure_ne_top μ Spos)
    have hSneg_eq : ENNReal.ofReal (1 - t) = μ Sneg := by
      have hsum_real := congrArg ENNReal.toReal hsum_one
      rw [ENNReal.toReal_add (measure_ne_top μ Spos) (measure_ne_top μ Sneg),
        ENNReal.toReal_one] at hsum_real
      have hsub : 1 - t = (μ Sneg).toReal := by dsimp only [t]; linarith
      rw [hsub, ENNReal.ofReal_toReal (measure_ne_top μ Sneg)]
    have hres_pos : μ.restrict Spos = ENNReal.ofReal t • νPos := by
      rw [hSpos_eq]
      by_cases h0 : μ Spos = 0
      · simp [h0, Measure.restrict_eq_zero.mpr h0]
      · have hcond := isGChain_cond_of_preimage_eq hg hμ hSpos_meas hpre_pos h0
        have hc_cond : (μ[|Spos]) Spos = 1 := cond_apply_self h0 (measure_ne_top μ Spos)
        have heq_pos : μ[|Spos] = νPos :=
          bhs_eq_of_isGChain_tailSignature_eq hrule hblk hX hcond hdoebPos.isGChain 1 hc_cond hpos
        rw [← heq_pos, ProbabilityTheory.cond, smul_smul,
          ENNReal.mul_inv_cancel h0 (measure_ne_top μ Spos), one_smul]
    have hres_neg : μ.restrict Sneg = ENNReal.ofReal (1 - t) • νNeg := by
      rw [hSneg_eq]
      by_cases h0 : μ Sneg = 0
      · simp [h0, Measure.restrict_eq_zero.mpr h0]
      · have hcond := isGChain_cond_of_preimage_eq hg hμ hSneg_meas hpre_neg h0
        have hc_cond : (μ[|Sneg]) Sneg = 1 := cond_apply_self h0 (measure_ne_top μ Sneg)
        have heq_neg : μ[|Sneg] = νNeg :=
          bhs_eq_of_isGChain_tailSignature_eq hrule hblk hX hcond hdoebNeg.isGChain
            (-1) hc_cond hneg
        rw [← heq_neg, ProbabilityTheory.cond, smul_smul,
          ENNReal.mul_inv_cancel h0 (measure_ne_top μ Sneg), one_smul]
    refine ⟨t, ht0, ht1, ?_⟩
    rw [hdecomp, hres_pos, hres_neg]
  refine ⟨fun μ ↦ ⟨fun hμ ↦ ?_, IsDoeblinMeasure.isGChain⟩, fun μ ↦ ⟨fun hμ ↦ ?_, ?_⟩⟩
  · obtain ⟨t, ht0, ht1, hμ_eq⟩ := hchain_conv μ hμ
    exact hconv_doeb ht0 ht1 hμ_eq
  · exact hchain_conv μ hμ.isGChain
  · rintro ⟨t, ht0, ht1, hμ_eq⟩
    exact hconv_doeb ht0 ht1 hμ_eq

end SoleTheorem

/-! ### Section 3 Theorems -/

section SectionThreeMainTheorems

/-- Package a BHS witness `(S, ξ, νPos, νNeg, O, C, R, X)` satisfying `\eqref{sole}` into a
`BHSSystem BHSAlphabet` (`main.tex:890-902, 951-990`). -/
noncomputable def bhsSystem_of_witness {S : (ℕ → Bool) → Finset ℕ} {ξ : (ℕ → Bool) → ℝ}
    (hrule : IsBHSRule S ξ) {νPos νNeg : Measure (ℕ → BHSAlphabet)}
    (hdoebPos : IsDoeblinMeasure (bhsTransitionFun S ξ) hrule.isDoeblinFunction νPos)
    (hdoebNeg : IsDoeblinMeasure (bhsTransitionFun S ξ) hrule.isDoeblinFunction νNeg)
    (hconj : νNeg = νPos.map bhsInvM) (hne : νPos ≠ νNeg)
    {O C : ℕ → (ℤ → Bool) → Finset ℤ} {R : ℕ → (ℤ → Bool) → ℤ}
    (hblk : HasBHSBlockDecomposition S O C R) {X : (ℕ → BHSAlphabet) → ℤ}
    (hX : IsBHSTailSignature (bhsTransitionFun S ξ) hrule.isDoeblinFunction C X)
    (hpos : νPos {w | X w = 1} = 1) (hneg : νNeg {w | X w = -1} = 1) :
    BHSSystem BHSAlphabet where
  g := bhsTransitionFun S ξ
  hg := hrule.isRegularDoeblinFunction
  M := bhsInvM
  F := bhsInvF
  νPos := νPos
  νNeg := νNeg
  hgM := bhsTransitionFun_bhsInvM S ξ
  hMT := bhsInvM_comp_shift
  hM2 := bhsInvM_comp_self
  hν_neg := hconj
  hν_ne := hne
  hF2 := bhsInvF_comp_self
  hFM_ne := bhsInvF_ne_bhsInvM
  hMF := bhsInvM_comp_bhsInvF
  hFT := bhsInvF_comp_shift
  hsole_eq := (bhs_sole_of_witness hrule hdoebPos hdoebNeg hblk hX hpos hneg).1
  hsole_conv := (bhs_sole_of_witness hrule hdoebPos hdoebNeg hblk hX hpos hneg).2

private noncomputable def bhsSystemWithErg :
    {sys : BHSSystem BHSAlphabet //
      Ergodic (TauCeti.Probability.shift BHSAlphabet) sys.νPos ∧
      Ergodic (TauCeti.Probability.shift BHSAlphabet) sys.νNeg} :=
  Classical.choice (by
    obtain ⟨S, ξ, hrule, νPos, νNeg, O, C, R, X, _, hdoebPos, hdoebNeg, hErgPos, hErgNeg,
      hconj, hblk, hX, hpos, hneg, hne⟩ := bhs_exists_block_tail_witness 1 zero_lt_one
    exact ⟨⟨bhsSystem_of_witness hrule hdoebPos hdoebNeg hconj hne hblk hX hpos hneg,
      hErgPos, hErgNeg⟩⟩)

/-- Canonical `BHSSystem BHSAlphabet` instantiated from Berger–Hoffman–Sidoravicius (2018) via
`bhs_exists_block_tail_witness` (`SymbolicDynamics.FullShift.bhs_l2_plus_eps_nonuniqueness`). -/
noncomputable def bhsSystem : BHSSystem BHSAlphabet := bhsSystemWithErg.1

theorem ergodic_bhsSystem_νPos :
    Ergodic (TauCeti.Probability.shift BHSAlphabet) bhsSystem.νPos :=
  bhsSystemWithErg.2.1

theorem ergodic_bhsSystem_νNeg :
    Ergodic (TauCeti.Probability.shift BHSAlphabet) bhsSystem.νNeg :=
  bhsSystemWithErg.2.2

/-- **Theorem (`\label{thm:counter}`, `main.tex:867-870`)**: there exists a regular Doeblin
function `g > 0` on `ℕ → BHSAlphabet` admitting a unique Doeblin measure while `\mathcal{M}_g
\subsetneq \mathcal{K}_g`. -/
theorem thm_counter :
    ∃ (g : (ℕ → BHSAlphabet) → ℝ) (hg : IsRegularDoeblinFunction g),
      (∃! μ : Measure (ℕ → BHSAlphabet), IsDoeblinMeasure g hg.isDoeblinFunction μ) ∧
      (∃ ν : Measure (ℕ → BHSAlphabet), isGChain g hg.isDoeblinFunction ν ∧
        ¬ IsDoeblinMeasure g hg.isDoeblinFunction ν) :=
  ⟨gTilde bhsSystem.g bhsSystem.F,
    isRegularDoeblinFunction_gTilde bhsSystem.hg bhsSystem.hM2 bhsSystem.hMF bhsSystem.hFT,
    counterexample_of_bhs_system bhsSystem⟩

/-- **Corollary (`\label{thm:noptwise}`, `main.tex:874-877`)**: there exists a Doeblin function
`g` on `ℕ → BHSAlphabet` with a unique Doeblin measure for which `(L_g^n f)(x)` fails to converge
pointwise for some continuous `f` and `x`. -/
theorem thm_noptwise :
    ∃ (g : (ℕ → BHSAlphabet) → ℝ) (hg : IsRegularDoeblinFunction g),
      (∃! μ : Measure (ℕ → BHSAlphabet), IsDoeblinMeasure g hg.isDoeblinFunction μ) ∧
      (∃ (f : C(ℕ → BHSAlphabet, ℝ)) (x : ℕ → BHSAlphabet),
        ¬ ∃ L : ℝ, Tendsto (fun n : ℕ ↦ (transferOp g)^[n] f x) atTop (nhds L)) :=
  ⟨gTilde bhsSystem.g bhsSystem.F,
    isRegularDoeblinFunction_gTilde bhsSystem.hg bhsSystem.hM2 bhsSystem.hMF bhsSystem.hFT,
    (counterexample_of_bhs_system bhsSystem).1,
    not_pointwise_convergent_transferOp_of_bhs_system bhsSystem⟩

/-- **Theorem 2 (`\label{thm:main2}`, `main.tex:411-413`)**: there exists a Doeblin function with
a unique Doeblin measure that is not weakly mixing. -/
theorem thm_main2 :
    ∃ (g : (ℕ → BHSAlphabet) → ℝ) (hg : IsRegularDoeblinFunction g)
      (μ : Measure (ℕ → BHSAlphabet)),
      IsDoeblinMeasure g hg.isDoeblinFunction μ ∧
      (∀ μ' : Measure (ℕ → BHSAlphabet), IsDoeblinMeasure g hg.isDoeblinFunction μ' → μ' = μ) ∧
      ¬ MeasureTheory.IsWeaklyMixing (TauCeti.Probability.shift BHSAlphabet) μ := by
  let hgTilde := isRegularDoeblinFunction_gTilde bhsSystem.hg bhsSystem.hM2 bhsSystem.hMF
    bhsSystem.hFT
  obtain ⟨hM, _⟩ := lem_commute bhsSystem hgTilde.isDoeblinFunction
  refine ⟨gTilde bhsSystem.g bhsSystem.F, hgTilde,
    (1 / 2 : ℝ≥0∞) • νTildePos bhsSystem.νPos bhsSystem.F +
      (1 / 2 : ℝ≥0∞) • νTildeNeg bhsSystem.νNeg bhsSystem.F,
    (hM _).mpr rfl, fun μ' hμ' ↦ (hM μ').mp hμ',
    not_weaklyMixing_of_bhs_system bhsSystem ergodic_bhsSystem_νPos ergodic_bhsSystem_νNeg⟩

end SectionThreeMainTheorems

end Papers.arxiv_2303_13891
