module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tewodros Amdeberhan, George E. Andrews, Ken
   Ono, Ajit Singh, "Hook lengths in self-conjugate partitions", arXiv:2312.02933,
   https://arxiv.org/abs/2312.02933, DOI: https://doi.org/10.1090/bproc/220. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_02933.SelfConjugate

/-!
# Generating Series and Benchmark Values of Self-Conjugate Partitions

This module proves the ordinary generating series identity
$$
  \sum_{n \ge 0} sc(n) X^n = \sum_{n \ge 0} q^\star(n) X^n = \prod_{n \ge 0} (1 + X^{2n+1})
$$
in `R⟦X⟧` and verifies the benchmark coefficients $sc(0)$ through $sc(12)$ from Section 1 of
Amdeberhan–Andrews–Ono–Singh, *Hook lengths in self-conjugate partitions* (`arXiv:2312.02933`).

## Main declarations

- `Papers.arxiv_2312_02933.scSeries`, `Papers.arxiv_2312_02933.scSeries_def`,
  `Papers.arxiv_2312_02933.coeff_scSeries`, `Papers.arxiv_2312_02933.constantCoeff_scSeries`,
  `Papers.arxiv_2312_02933.map_scSeries`,
  `Papers.arxiv_2312_02933.scSeries_eq_oddDistinctsSeries`,
  `Papers.arxiv_2312_02933.hasProd_scSeries`, `Papers.arxiv_2312_02933.scSeries_eq_tprod`,
  `Papers.arxiv_2312_02933.isUnit_scSeries`: generating series and infinite product
  representation of $sc(n)$ and $q^\star(n)$.
- `Papers.arxiv_2312_02933.qStar_eq_card_powerset_filter`,
  `Papers.arxiv_2312_02933.sc_eq_card_powerset_filter`, `Papers.arxiv_2312_02933.sc_one`
  through `Papers.arxiv_2312_02933.sc_twelve`,
  `Papers.arxiv_2312_02933.selfConjugate_witnesses`: finite subset-sum evaluation, benchmark
  coefficients up to $n = 12$, and concrete witnesses.

## Source correspondence

Source file: `Self-ConjugatePartitions_revision.tex`
(`arXiv:2312.02933`):

- Equation `\label{scn}` and generating series of $sc(n)$ and $q^\star(n)$ (Section 1 example and
  Section 3): `scSeries`, `scSeries_eq_oddDistinctsSeries`, `hasProd_scSeries`, `scSeries_eq_tprod`,
  `isUnit_scSeries`.
- Section 1 benchmark expansion $1 + q + q^3 + q^4 + q^5 + q^6 + q^7 + 2q^8 + 2q^9 + 2q^{10}
  + 2q^{11} + 3q^{12} + \cdots$: `sc_one` through `sc_twelve`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2312_02933

open scoped BigOperators Finset PowerSeries PowerSeries.WithPiTopology

/-! ### Generating series of `sc(n)` and `q^\star(n)` -/

section GeneratingSeries

/-- Ordinary generating series `∑_{n ≥ 0} sc(n) X^n ∈ R⟦X⟧` of self-conjugate partitions. -/
noncomputable def scSeries (R : Type*) [Semiring R] : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ (sc n : R)

/-- Definitional formula for `scSeries`. -/
theorem scSeries_def (R : Type*) [Semiring R] :
    scSeries R = PowerSeries.mk fun n ↦ (sc n : R) :=
  rfl

@[simp, grind =]
theorem coeff_scSeries (R : Type*) [Semiring R] (n : ℕ) :
    (scSeries R).coeff n = (sc n : R) :=
  PowerSeries.coeff_mk n _

@[simp]
theorem constantCoeff_scSeries (R : Type*) [Semiring R] :
    (scSeries R).constantCoeff = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_scSeries, sc_zero, Nat.cast_one]

@[simp]
theorem map_scSeries {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S) :
    PowerSeries.map f (scSeries R) = scSeries S :=
  PowerSeries.ext fun _ ↦ by simp

/-- Generating-series form of Sylvester's identity: `scSeries R = oddDistinctsSeries R` over any
semiring `R`. -/
theorem scSeries_eq_oddDistinctsSeries (R : Type*) [Semiring R] :
    scSeries R = Nat.Partition.oddDistinctsSeries R := by
  ext n
  rw [coeff_scSeries, Nat.Partition.coeff_oddDistinctsSeries, sc_eq_qStar, qStar_def]

/-- Infinite product identity `∏_{n ≥ 0} (1 + X^{2n + 1}) = scSeries R` in
`PowerSeries.WithPiTopology` over any topological commutative semiring `R`. -/
theorem hasProd_scSeries (R : Type*) [CommSemiring R] [TopologicalSpace R] :
    HasProd (fun n : ℕ ↦ (1 + (PowerSeries.X : R⟦X⟧) ^ (2 * n + 1))) (scSeries R) := by
  rw [scSeries_eq_oddDistinctsSeries]
  exact Nat.Partition.hasProd_oddDistinctsSeries R

/-- Equality form `scSeries R = ∏' n, (1 + X^{2n + 1})` over any Hausdorff topological commutative
semiring `R`. -/
theorem scSeries_eq_tprod (R : Type*) [CommSemiring R] [TopologicalSpace R] [T2Space R] :
    scSeries R = ∏' n : ℕ, (1 + (PowerSeries.X : R⟦X⟧) ^ (2 * n + 1)) := by
  rw [scSeries_eq_oddDistinctsSeries]
  exact Nat.Partition.oddDistinctsSeries_eq_tprod R

/-- Over any commutative ring `R`, `scSeries R` is a unit in `R⟦X⟧`. -/
theorem isUnit_scSeries (R : Type*) [CommRing R] : IsUnit (scSeries R) :=
  PowerSeries.isUnit_iff_constantCoeff.mpr (by rw [constantCoeff_scSeries]; exact isUnit_one)

end GeneratingSeries

/-! ### Finite subset-sum evaluation, benchmark coefficients, and concrete witnesses -/

/-- Exact finite subset-sum formula for `qStar n`: subsets `A ⊆ {0, ..., ⌊(n + 1)/2⌋ - 1}` whose
odd numbers `2 * a + 1` sum to `n`. -/
theorem qStar_eq_card_powerset_filter (n : ℕ) :
    qStar n =
      ((Finset.range ((n + 1) / 2)).powerset.filter fun A ↦ ∑ a ∈ A, (2 * a + 1) = n).card := by
  rw [qStar_def, ← Fintype.card_coe, ← Fintype.card_coe]
  let e : {A : Finset ℕ // ∑ a ∈ A, (2 * a + 1) = n} ≃
      {A : Finset ℕ // A ∈ (Finset.range ((n + 1) / 2)).powerset.filter
        fun A ↦ ∑ a ∈ A, (2 * a + 1) = n} :=
    { toFun := fun A ↦ ⟨A.1, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr fun a ha ↦ by
        have hle : 2 * a + 1 ≤ n :=
          A.2 ▸ Finset.single_le_sum (f := fun a ↦ 2 * a + 1) (fun _ _ ↦ Nat.zero_le _) ha
        exact Finset.mem_range.mpr (by omega), A.2⟩⟩
      invFun := fun A ↦ ⟨A.1, (Finset.mem_filter.mp A.2).2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  exact Fintype.card_congr ((oddDistinctsEquivFinset n).trans e)

/-- Exact finite subset-sum formula for `sc n`, combining `sc_eq_qStar` with
`qStar_eq_card_powerset_filter`. -/
theorem sc_eq_card_powerset_filter (n : ℕ) :
    sc n =
      ((Finset.range ((n + 1) / 2)).powerset.filter fun A ↦ ∑ a ∈ A, (2 * a + 1) = n).card := by
  rw [sc_eq_qStar, qStar_eq_card_powerset_filter]

/-- Benchmark value `sc(1) = 1`. -/
theorem sc_one : sc 1 = 1 := by rw [sc_eq_card_powerset_filter]; decide

/-- Benchmark value `sc(2) = 0`. -/
theorem sc_two : sc 2 = 0 := by rw [sc_eq_card_powerset_filter]; decide

/-- Benchmark value `sc(3) = 1`. -/
theorem sc_three : sc 3 = 1 := by rw [sc_eq_card_powerset_filter]; decide

/-- Benchmark value `sc(4) = 1`. -/
theorem sc_four : sc 4 = 1 := by rw [sc_eq_card_powerset_filter]; decide

/-- Benchmark value `sc(5) = 1`. -/
theorem sc_five : sc 5 = 1 := by rw [sc_eq_card_powerset_filter]; decide

/-- Benchmark value `sc(6) = 1`. -/
theorem sc_six : sc 6 = 1 := by rw [sc_eq_card_powerset_filter]; decide

/-- Benchmark value `sc(7) = 1`. -/
theorem sc_seven : sc 7 = 1 := by rw [sc_eq_card_powerset_filter]; decide

/-- Benchmark value `sc(8) = 2`. -/
theorem sc_eight : sc 8 = 2 := by rw [sc_eq_card_powerset_filter]; decide

/-- Benchmark value `sc(9) = 2`. -/
theorem sc_nine : sc 9 = 2 := by rw [sc_eq_card_powerset_filter]; decide

/-- Benchmark value `sc(10) = 2`. -/
theorem sc_ten : sc 10 = 2 := by rw [sc_eq_card_powerset_filter]; decide

/-- Benchmark value `sc(11) = 2`. -/
theorem sc_eleven : sc 11 = 2 := by rw [sc_eq_card_powerset_filter]; decide

/-- Benchmark value `sc(12) = 3`. -/
theorem sc_twelve : sc 12 = 3 := by rw [sc_eq_card_powerset_filter]; decide

private theorem ofPartition_staircase_parts {n r : ℕ} (p : n.Partition) (hr : p.parts =
    ((YoungDiagram.staircase r).rowLens : Multiset ℕ)) :
    YoungDiagram.ofPartition p = YoungDiagram.staircase r := by
  have hcard : (YoungDiagram.staircase r).card = n := by
    rw [← YoungDiagram.sum_rowLens_eq_card, ← Multiset.sum_coe, ← hr, p.parts_sum]
  have hp : p = (YoungDiagram.staircase r).toPartition hcard := Nat.Partition.ext hr
  rw [hp, YoungDiagram.ofPartition_toPartition]

/-- Concrete self-conjugate and non-self-conjugate partition witnesses:
`(2, 1) ⊢ 3` and `(3, 2, 1) ⊢ 6` are self-conjugate `2`-core partitions (with explicit hook-length
counts and `aStar 1 3 = 2`, `aStar 2 3 = 0`, `aStar 3 3 = 1`, `asc 2 3 = 1`), whereas
`(2) ⊢ 2` is not self-conjugate. -/
theorem selfConjugate_witnesses :
    (∃ p : (3 : ℕ).Partition,
      p.parts = {2, 1} ∧ IsSelfConjugate p ∧ p.IsCore 2 ∧
        p.hookCount 1 = 2 ∧ p.hookCount 2 = 0 ∧ p.hookCount 3 = 1 ∧
        aStar 1 3 = 2 ∧ aStar 2 3 = 0 ∧ aStar 3 3 = 1 ∧ asc 2 3 = 1) ∧
    (∃ q : (6 : ℕ).Partition,
      q.parts = {3, 2, 1} ∧ IsSelfConjugate q ∧ q.IsCore 2 ∧
        q.hookCount 1 = 3 ∧ q.hookCount 2 = 0 ∧ q.hookCount 3 = 2 ∧
        q.hookCount 4 = 0 ∧ q.hookCount 5 = 1) ∧
    ¬ IsSelfConjugate (Nat.Partition.indiscrete 2) := by
  let p : (3 : ℕ).Partition :=
    { parts := {2, 1}
      parts_pos := by intro a ha; simp at ha; omega
      parts_sum := by decide }
  let q : (6 : ℕ).Partition :=
    { parts := {3, 2, 1}
      parts_pos := by intro a ha; simp at ha; omega
      parts_sum := by decide }
  have hp_diag : YoungDiagram.ofPartition p = YoungDiagram.staircase 2 := by
    refine ofPartition_staircase_parts p ?_
    have hrl : (YoungDiagram.staircase 2).rowLens = [2, 1] := by
      rw [YoungDiagram.rowLens, YoungDiagram.colLen_zero_staircase]
      simp [YoungDiagram.staircase_def, List.range_succ]
    rw [hrl]
    rfl
  have hq_diag : YoungDiagram.ofPartition q = YoungDiagram.staircase 3 := by
    refine ofPartition_staircase_parts q ?_
    have hrl : (YoungDiagram.staircase 3).rowLens = [3, 2, 1] := by
      rw [YoungDiagram.rowLens, YoungDiagram.colLen_zero_staircase]
      simp [YoungDiagram.staircase_def, List.range_succ]
    rw [hrl]
    rfl
  have hp_sc : IsSelfConjugate p :=
    isSelfConjugate_iff_ofPartition.mpr (hp_diag ▸ isSelfConjugateDiagram_staircase 2)
  have hq_sc : IsSelfConjugate q :=
    isSelfConjugate_iff_ofPartition.mpr (hq_diag ▸ isSelfConjugateDiagram_staircase 3)
  have hp_beta : p.betaSet = {3, 1} := by
    rw [Nat.Partition.betaSet_def, hp_diag, YoungDiagram.betaSet_def,
      YoungDiagram.colLen_zero_staircase, show Finset.range 2 = {0, 1} by decide,
      Finset.image_insert, Finset.image_singleton,
      YoungDiagram.firstColHook_eq_rowLen_add (by simp),
      YoungDiagram.firstColHook_eq_rowLen_add (by simp)]
    simp [YoungDiagram.staircase_def]
  have hq_beta : q.betaSet = {5, 3, 1} := by
    rw [Nat.Partition.betaSet_def, hq_diag, YoungDiagram.betaSet_def,
      YoungDiagram.colLen_zero_staircase, show Finset.range 3 = {0, 1, 2} by decide,
      Finset.image_insert, Finset.image_insert, Finset.image_singleton,
      YoungDiagram.firstColHook_eq_rowLen_add (by simp),
      YoungDiagram.firstColHook_eq_rowLen_add (by simp),
      YoungDiagram.firstColHook_eq_rowLen_add (by simp)]
    simp [YoungDiagram.staircase_def]
  have hp_core : p.IsCore 2 := by
    rw [Nat.Partition.isCore_iff, YoungDiagram.isCore_iff_betaSet (by decide),
      ← Nat.Partition.betaSet_def, hp_beta]
    decide
  have hq_core : q.IsCore 2 := by
    rw [Nat.Partition.isCore_iff, YoungDiagram.isCore_iff_betaSet (by decide),
      ← Nat.Partition.betaSet_def, hq_beta]
    decide
  have hp_h1 : p.hookCount 1 = 2 := by
    rw [Nat.Partition.hookCount_eq_card_betaSet_filter, hp_beta]; decide
  have hp_h2 : p.hookCount 2 = 0 := by
    rw [Nat.Partition.hookCount_eq_card_betaSet_filter, hp_beta]; decide
  have hp_h3 : p.hookCount 3 = 1 := by
    rw [Nat.Partition.hookCount_eq_card_betaSet_filter, hp_beta]; decide
  have hsc3_eq : selfConjugates 3 = {p} := by
    have hsub : ({p} : Finset (3 : ℕ).Partition) ⊆ selfConjugates 3 :=
      Finset.singleton_subset_iff.mpr (mem_selfConjugates.mpr hp_sc)
    exact (Finset.eq_of_subset_of_card_le hsub (by rw [← sc_def, sc_three]; rfl)).symm
  have ha1 : aStar 1 3 = 2 := by rw [aStar_def, hsc3_eq, Finset.sum_singleton, hp_h1]
  have ha2 : aStar 2 3 = 0 := by rw [aStar_def, hsc3_eq, Finset.sum_singleton, hp_h2]
  have ha3 : aStar 3 3 = 1 := by rw [aStar_def, hsc3_eq, Finset.sum_singleton, hp_h3]
  have hasc : asc 2 3 = 1 := by
    rw [asc_def, hsc3_eq, Finset.filter_singleton, ite_eq_left hp_core, Finset.card_singleton]
  have hnot : ¬ IsSelfConjugate (Nat.Partition.indiscrete 2) := fun h ↦ by
    have hmem : Nat.Partition.indiscrete 2 ∈ selfConjugates 2 := mem_selfConjugates.mpr h
    have hpos : 0 < sc 2 := Finset.card_pos.mpr ⟨_, hmem⟩
    rw [sc_two] at hpos
    exact Nat.lt_irrefl 0 hpos
  refine ⟨⟨p, rfl, hp_sc, hp_core, hp_h1, hp_h2, hp_h3, ha1, ha2, ha3, hasc⟩,
    ⟨q, rfl, hq_sc, hq_core, ?_, ?_, ?_, ?_, ?_⟩, hnot⟩ <;>
    (rw [Nat.Partition.hookCount_eq_card_betaSet_filter, hq_beta]; decide)

end Papers.arxiv_2312_02933

end
