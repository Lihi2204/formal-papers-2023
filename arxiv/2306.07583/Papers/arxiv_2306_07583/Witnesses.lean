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

public import Papers.arxiv_2306_07583.ExpHash
public import Papers.arxiv_2306_07583.LowerBound
public import Papers.arxiv_2306_07583.PathGraphCount
public import Papers.arxiv_2306_07583.StackedIBLT
public import Papers.arxiv_2306_07583.SubtractionIBLT
public import Papers.arxiv_2306_07583.UniqueHashing
import CslibFrontier.Probability.PMF.Event
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Joint Non-Vacuity Witnesses

This module proves joint non-vacuity on concrete, non-degenerate intended-domain objects for every
headline theorem in `Papers.arxiv_2306_07583`:

* `Papers.arxiv_2306_07583.witness_repaired_lemma_count`: repaired Lemma 3 (`card_pathListSet_le`)
  at `n = 4, r = 3, q = 3, c = 1`.
* `Papers.arxiv_2306_07583.witness_uniqueHashing`: Theorem 2 (`uniqueHashing_of_kWiseIndependent`)
  at `n = 64, k = 1, C = 64, U = Fin 64, Y = Fin 4096`.
* `Papers.arxiv_2306_07583.witness_stackedIBLT_main`: Theorem 1 (`stackedIBLT_main`) on
  `K = ZMod 5, V = ℤ, n = 2, δ = 1/4`, `S = {(0, 10), (1, 20), (2, 30)}`, `S' = {(2, 30)}`.
* `Papers.arxiv_2306_07583.witness_repaired_lemma_helpful`: repaired Lemma 4
  (`prob_expHash_sum_eq_le`) at `p = 3, q = 17, ℓ = 2, k = ![0, 1], σ = ![1, -1]`.
* `Papers.arxiv_2306_07583.witness_subStackedIBLT_main`: Theorem 5 (`subStackedIBLT_main`) on
  `p = 3, V = ℤ, n = 2, δ = 1/4`, `S = {(0, 10), (1, 20)}`, `S' = {(1, 20), (2, 30)}`.
* `Papers.arxiv_2306_07583.witness_classicIBLT_space_lower_bound`: Section 4.3 lower bound
  (`classicIBLT_space_lower_bound`) at `n = 2, m = 4, k = 1, δ = 1/2`.
-/

public section

namespace Papers.arxiv_2306_07583

open Finset Cslib.Probability Cslib.Probability.PMF
open scoped BigOperators

/-- Joint non-vacuity witness for repaired Lemma 3 (`card_pathListSet_le`) at
`n = 4, r = 3, q = 3, c = 1`. -/
theorem witness_repaired_lemma_count :
    ((pathListSet 4 3 3 1).card : ℝ) ≤
      (2 : ℝ) ^ 3 * (4 * Real.exp 1 * (3 : ℝ) / (3 : ℝ)) ^ (3 - 1) *
        (3 : ℝ) ^ 3 * (4 : ℝ) ^ 3 * ((3 : ℝ) ^ (-(1 : ℤ))) :=
  card_pathListSet_le (n := 4) (r := 3) (q := 3) (c := 1) (by omega) (by omega) (by omega)

/-- Joint non-vacuity witness for Theorem 2 (`uniqueHashing_of_kWiseIndependent`) at
`n = 64, k = 1, C = 64, U = Fin 64, Y = Fin 4096` with the uniform hash family `id`, yielding a
strictly positive collision-free probability lower bound. -/
theorem witness_uniqueHashing :
    let H : (Fin 64 → Fin 4096) → Fin 64 → Fin 4096 := id
    (0 : ℝ) < 1 - 4 * (4 * Real.exp 1 / (64 : ℝ)) ^ (min (1 : ℝ) ((64 : ℝ) / 64)) ∧
    1 - 4 * (4 * Real.exp 1 / (64 : ℝ)) ^ (min (1 : ℝ) ((64 : ℝ) / 64)) ≤
      (Finset.dens {s : Fin 64 → Fin 4096 | 2 * collidingCount id (H s) ≤ 64} : ℝ) := by
  have he : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hC : 4 * Real.exp 1 ≤ (64 : ℝ) := by linarith
  have hY : (64 : ℝ) * (64 : ℝ) ≤ (Fintype.card (Fin 4096) : ℝ) := by norm_num
  have hh : IsKWiseIndependentHash (2 * 1) (id : (Fin 64 → Fin 4096) → Fin 64 → Fin 4096) :=
    isKWiseIndependentHash_id 2
  refine ⟨?_, by simpa using uniqueHashing_of_kWiseIndependent hC hY Function.injective_id hh⟩
  have hmin : min (1 : ℝ) ((64 : ℝ) / 64) = 1 := by norm_num
  rw [hmin, Real.rpow_one]
  linarith

/-- Joint non-vacuity witness for Theorem 1 (`stackedIBLT_main`) on `K = ZMod 5`, `V = ℤ`,
`n = 2`, `δ = 1/4`, `S = {(0, 10), (1, 20), (2, 30)}`, `S' = {(2, 30)}`. -/
theorem witness_stackedIBLT_main :
    let cfg := stackedConfig 2 (1 / 4 : ℝ)
    let Seed : ∀ t : Fin cfg.numLevels, Fin (cfg.rows t) → Type :=
      fun t _ => ZMod 5 → Fin (cfg.cols t)
    let _ : ∀ t, Nonempty (Fin (cfg.cols t)) :=
      fun t => Fin.pos_iff_nonempty.mp (stackedConfig_cols_pos 2 (1 / 4 : ℝ) t)
    let H : ∀ t : Fin cfg.numLevels, ∀ r : Fin (cfg.rows t),
        Seed t r → ZMod 5 → Fin (cfg.cols t) := fun _ _ => id
    let S : Finset (ZMod 5 × ℤ) := {((0 : ZMod 5), 10), ((1 : ZMod 5), 20), ((2 : ZMod 5), 30)}
    let S' : Finset (ZMod 5 × ℤ) := {((2 : ZMod 5), 30)}
    1 - (1 / 4 : ℝ) ≤ ((uniformOfFintype (StackedSeed cfg Seed)).toOuterMeasure
      {ω | let h := evalStackedHash H ω
           stackedListEntries (stackedDelete (stackedInsert stackedInit S h) S' h) h =
             S \ S'}).toReal ∧
    (cfg.totalCells : ℝ) ≤ (stackedSpaceConst : ℝ) *
      ((2 : ℝ) + Real.logb 2 (1 / (1 / 4 : ℝ)) * Real.logb 2 (Real.logb 2 (1 / (1 / 4 : ℝ)))) ∧
    (stackedIndependence 2 (1 / 4 : ℝ) : ℝ) ≤
      2 * Real.logb 2 (Real.logb 2 (2 : ℝ) / (1 / 4 : ℝ)) := by
  intro cfg Seed hne H S S'
  have hH : ∀ t r, IsKWiseIndependentHash (stackedIndependence 2 (1 / 4 : ℝ)) (H t r) :=
    fun t _ =>
      let _ := hne t
      isKWiseIndependentHash_id (stackedIndependence 2 (1 / 4 : ℝ))
  have huniq : UniqueKeys S := by
    rw [uniqueKeys_iff]
    intro a ha b hb hfst
    simp only [S, mem_insert, mem_singleton] at ha hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
      first | rfl | (exfalso; revert hfst; decide)
  have hsub : S' ⊆ S := by
    intro x hx
    simp only [S, S', mem_insert, mem_singleton] at hx ⊢
    exact Or.inr (Or.inr hx)
  have hcard : (S \ S').card ≤ 2 := by
    have hdiff : S \ S' = {((0 : ZMod 5), 10), ((1 : ZMod 5), 20)} := by decide
    rw [hdiff]
    decide
  exact stackedIBLT_main (n := 2) (δ := 1 / 4) (by omega) (by norm_num) (by norm_num)
    H hH huniq hsub hcard

/-- Joint non-vacuity witness for repaired Lemma 4 (`prob_expHash_sum_eq_le`) at
`p = 3, q = 17, ℓ = 2, k = ![0, 1], σ = ![1, -1]`. -/
theorem witness_repaired_lemma_helpful :
    let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
    let _ : Fact (Nat.Prime 17) := ⟨by decide⟩
    let k : Fin 2 → ZMod 3 := ![0, 1]
    let σ : Fin 2 → ℤ := ![1, -1]
    (Finset.dens {a : (ZMod 17)ˣ |
      expHash 17 a (∑ i : Fin 2, σ i * ((k i).val : ℤ)) =
        ∑ i : Fin 2, (σ i : ZMod 17) * expHash 17 a ((k i).val : ℤ)} : ℝ) ≤
      (2 * (2 : ℝ) * (3 : ℝ) + 1) / (17 : ℝ) := by
  have _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  have _ : Fact (Nat.Prime 17) := ⟨by decide⟩
  let k : Fin 2 → ZMod 3 := ![0, 1]
  let σ : Fin 2 → ℤ := ![1, -1]
  have hk : Function.Injective k := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; revert hij; decide)
  have hσ : ∀ i : Fin 2, σ i = 1 ∨ σ i = -1 := fun i => by fin_cases i <;> simp [σ]
  exact prob_expHash_sum_eq_le (p := 3) (q := 17) (ℓ := 2) (by omega) hk hσ (Or.inl (by omega))

/-- Joint non-vacuity witness for Theorem 5 (`subStackedIBLT_main`) on `p = 3`, `V = ℤ`,
`n = 2`, `δ = 1/4`, `S = {(0, 10), (1, 20)}`, `S' = {(1, 20), (2, 30)}`, choosing a prime `q`
above the threshold of Theorem 5 via `Nat.exists_infinite_primes`. -/
theorem witness_subStackedIBLT_main :
    ∃ (q : ℕ) (_ : Fact q.Prime),
      let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
      let cfg := stackedConfig 2 (1 / 4 : ℝ)
      let Seed : ∀ t : Fin cfg.numLevels, Fin (cfg.rows t) → Type :=
        fun t _ => ZMod 3 → Fin (cfg.cols t)
      let _ : ∀ t, Nonempty (Fin (cfg.cols t)) :=
        fun t => Fin.pos_iff_nonempty.mp (stackedConfig_cols_pos 2 (1 / 4 : ℝ) t)
      let H : ∀ t : Fin cfg.numLevels, ∀ r : Fin (cfg.rows t),
          Seed t r → ZMod 3 → Fin (cfg.cols t) := fun _ _ => id
      let S : Finset (ZMod 3 × ℤ) := {((0 : ZMod 3), 10), ((1 : ZMod 3), 20)}
      let S' : Finset (ZMod 3 × ℤ) := {((1 : ZMod 3), 20), ((2 : ZMod 3), 30)}
      1 - 2 * (1 / 4 : ℝ) ≤ ((uniformOfFintype (StackedSeed cfg Seed × (ZMod q)ˣ)).toOuterMeasure
        {ωa | let h := evalStackedHash H ωa.1
              let g := expHash q ωa.2
              subStackedListEntries
                (subStackedSub (subStackedInsert subStackedInit S h g)
                  (subStackedInsert subStackedInit S' h g)) h g = symmDiff S S'}).toReal := by
  have hp : Fact (Nat.Prime 3) := ⟨by decide⟩
  let B : ℝ := 2 * (subPrimeConst : ℝ) * (2 : ℝ) ^ 3 * Real.logb 2 (1 / (1 / 4 : ℝ)) *
    Real.logb 2 (Real.logb 2 (1 / (1 / 4 : ℝ))) * (3 : ℝ) / (1 / 4 : ℝ)
  obtain ⟨q, hq_ge, hq_prime⟩ := Nat.exists_infinite_primes (Nat.ceil B)
  have hq_fact : Fact q.Prime := ⟨hq_prime⟩
  refine ⟨q, hq_fact, ?_⟩
  intro _ cfg Seed hne H S S'
  have hH : ∀ t r, IsKWiseIndependentHash (stackedIndependence 2 (1 / 4 : ℝ)) (H t r) :=
    fun t _ =>
      let _ := hne t
      isKWiseIndependentHash_id (stackedIndependence 2 (1 / 4 : ℝ))
  have hq_bound : B ≤ (q : ℝ) := (Nat.le_ceil B).trans (by exact_mod_cast hq_ge)
  have huniq : UniqueKeys (S ∪ S') := by
    rw [uniqueKeys_iff]
    intro a ha b hb hfst
    simp only [S, S', mem_union, mem_insert, mem_singleton] at ha hb
    rcases ha with (rfl | rfl) | (rfl | rfl) <;>
      rcases hb with (rfl | rfl) | (rfl | rfl) <;>
      first | rfl | (exfalso; revert hfst; decide)
  have hcard : (symmDiff S S').card ≤ 2 := by
    have hsd : symmDiff S S' = {((0 : ZMod 3), 10), ((2 : ZMod 3), 30)} := by decide
    rw [hsd]
    decide
  exact subStackedIBLT_main (n := 2) (p := 3) (q := q) (δ := 1 / 4)
    (by omega) (by norm_num) (by norm_num) hq_bound H hH huniq hcard

/-- Joint non-vacuity witness for the Section 4.3 classic IBLT space lower bound
(`classicIBLT_space_lower_bound`) at `n = 2, m = 4, k = 1, δ = 1/2`, where peeling succeeds with
exact probability `3/4 ≥ 1 - 1/2`. -/
theorem witness_classicIBLT_space_lower_bound :
    ((4 : ℕ) : ℝ) >
        (2 : ℝ) * Real.logb 2 (1 / (1 / 2 : ℝ)) /
          (24 * Real.logb 2 (2 : ℝ) * Real.logb 2 ((2 : ℝ) * Real.logb 2 (1 / (1 / 2 : ℝ)))) ∧
      (2 : ℝ) * Real.logb 2 (1 / (1 / 2 : ℝ)) /
          (24 * Real.logb 2 (2 : ℝ) * Real.logb 2 ((2 : ℝ) * Real.logb 2 (1 / (1 / 2 : ℝ)))) ≥
        (2 : ℝ) * Real.logb 2 (1 / (1 / 2 : ℝ)) /
          (24 * (Real.logb 2 ((2 : ℝ) * Real.logb 2 (1 / (1 / 2 : ℝ)))) ^ 2) ∧
      (2 : ℝ) * Real.logb 2 (1 / (1 / 2 : ℝ)) /
          (24 * (Real.logb 2 ((2 : ℝ) * Real.logb 2 (1 / (1 / 2 : ℝ)))) ^ 2) ≥
        (2 : ℝ) * Real.logb (2 : ℝ) (1 / (1 / 2 : ℝ)) /
          (24 * (Real.logb 2 ((2 : ℝ) * Real.logb 2 (1 / (1 / 2 : ℝ)))) ^ 2) := by
  classical
  have hkm : (1 : ℕ) ≤ 4 := by omega
  have hsucc :
      let _ := nonempty_classicIBLTHash (n := 2) hkm
      1 - (1 / 2 : ℝ) ≤ ((uniformOfFintype (ClassicIBLTHash 2 4 1)).toOuterMeasure
        {h | ClassicPeelSucceeds h}).toReal := by
    let _ := nonempty_classicIBLTHash (n := 2) hkm
    -- Bijection `Fin 4 ≃ ClassicCellSubset 4 1` via singletons.
    have hcard_cell : Fintype.card (ClassicCellSubset 4 1) = 4 := by
      have hbij : Function.Bijective (fun j : Fin 4 =>
          (⟨{j}, Finset.card_singleton j⟩ : ClassicCellSubset 4 1)) := by
        refine ⟨fun a b h => Finset.singleton_injective (congrArg Subtype.val h), fun s => ?_⟩
        obtain ⟨j, hj⟩ := Finset.card_eq_one.mp s.2
        exact ⟨j, Subtype.ext hj.symm⟩
      exact (Fintype.card_of_bijective hbij).symm.trans (Fintype.card_fin 4)
    have hcard_hash : Fintype.card (ClassicIBLTHash 2 4 1) = 16 := by
      rw [Fintype.card_fun, hcard_cell, Fintype.card_fin]
      norm_num
    -- Every `h` with `h 0 ≠ h 1` peels in round 1.
    have hsub : {h : ClassicIBLTHash 2 4 1 | h 0 ≠ h 1} ⊆ {h | ClassicPeelSucceeds h} := by
      intro h hne
      refine classicPeelSucceeds_of_unique_cell (by omega) h fun i => ?_
      obtain ⟨j, hj⟩ := Finset.card_eq_one.mp (h i).2
      refine ⟨j, hj ▸ Finset.mem_singleton_self j, fun i' hi' hmem => ?_⟩
      obtain ⟨j', hj'⟩ := Finset.card_eq_one.mp (h i').2
      have hjj : j = j' := Finset.mem_singleton.mp (hj' ▸ hmem)
      have heq : h i = h i' := Subtype.ext (by rw [hj, hj', hjj])
      fin_cases i <;> fin_cases i'
      · exact absurd rfl hi'
      · exact hne heq
      · exact hne heq.symm
      · exact absurd rfl hi'
    -- `|{h | h 0 = h 1}| = 4`, hence `|{h | h 0 ≠ h 1}| = 12` and probability is `12/16 = 3/4`.
    have hcard_eq : (Finset.univ.filter fun h : ClassicIBLTHash 2 4 1 => h 0 = h 1).card = 4 := by
      rw [← hcard_cell, ← Finset.card_univ]
      refine Finset.card_bij (fun h _ => h 0) (fun _ _ => Finset.mem_univ _) ?_ ?_
      · intro h₁ h1 h₂ h2 h0
        have h1' : h₁ 0 = h₁ 1 := (Finset.mem_filter.mp h1).2
        have h2' : h₂ 0 = h₂ 1 := (Finset.mem_filter.mp h2).2
        funext i
        fin_cases i
        · exact h0
        · exact h1'.symm.trans (h0.trans h2')
      · intro s _
        refine ⟨fun _ => s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
    have hcard_ne : (Finset.univ.filter fun h : ClassicIBLTHash 2 4 1 => h 0 ≠ h 1).card = 12 := by
      have hdisj : Disjoint
          (Finset.univ.filter fun h : ClassicIBLTHash 2 4 1 => h 0 = h 1)
          (Finset.univ.filter fun h : ClassicIBLTHash 2 4 1 => h 0 ≠ h 1) := by
        rw [Finset.disjoint_left]
        intro h h1 h2
        exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
      have hunion :
          (Finset.univ.filter fun h : ClassicIBLTHash 2 4 1 => h 0 = h 1) ∪
          (Finset.univ.filter fun h : ClassicIBLTHash 2 4 1 => h 0 ≠ h 1) = Finset.univ := by
        ext h; simp only [mem_union, mem_filter, mem_univ, true_and, iff_true]; exact em _
      have hadd := Finset.card_union_of_disjoint hdisj
      rw [hunion, Finset.card_univ, hcard_hash, hcard_eq] at hadd
      omega
    have hprob_ne : ((uniformOfFintype (ClassicIBLTHash 2 4 1)).toOuterMeasure
        {h | h 0 ≠ h 1}).toReal = 3 / 4 := by
      rw [toOuterMeasure_toReal_eq_sum_ite]
      have hsum :
          (∑ a : ClassicIBLTHash 2 4 1,
            ((uniformOfFintype (ClassicIBLTHash 2 4 1)) a).toReal *
              if a ∈ ({h : ClassicIBLTHash 2 4 1 | h 0 ≠ h 1} : Set _) then 1 else 0) =
          ∑ _h ∈ Finset.univ.filter (fun h : ClassicIBLTHash 2 4 1 => h 0 ≠ h 1),
            ((16 : ℝ)⁻¹) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun h _ => ?_
        simp only [uniformOfFintype_apply, ENNReal.toReal_inv, hcard_hash, Set.mem_ofPred_eq,
          Nat.cast_ofNat, ENNReal.toReal_ofNat, mul_ite, mul_one, mul_zero]
      rw [hsum, Finset.sum_const, hcard_ne, nsmul_eq_mul]
      norm_num
    have hmono := ENNReal.toReal_mono
      (toOuterMeasure_ne_top (uniformOfFintype (ClassicIBLTHash 2 4 1)) _)
      (MeasureTheory.measure_mono hsub)
    linarith
  exact classicIBLT_space_lower_bound (n := 2) (m := 4) (k := 1) (δ := 1 / 2)
    (by omega) hkm (by norm_num) (by norm_num) hsucc

end Papers.arxiv_2306_07583
