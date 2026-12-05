module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jason Vander Woude, Peter Dixon, A. Pavan,
   Jamie Radcliffe, N. V. Vinodchandran, "Neighborhood Variants of the KKM Lemma, Lebesgue
   Covering Theorem, and Sperner's Lemma on the Cube", arXiv:2306.12593v1,
   https://arxiv.org/abs/2306.12593v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Data.ENat.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Set.Card
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.PSeries
import Mathlib.Basic.Countable.Small
import Mathlib.MeasureTheory.Measure.NullMeasurable
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Measure-Theoretic Multiplicity Bounds and Continuous Multi-Pigeonhole Principle

This module formalizes Appendix B (`99_appendix_measure_theory.tex`) and the Continuous
Multi-Pigeonhole Principle (`2_proof.tex:22-24`) from Vander Woude et al., *Neighborhood Variants of
the KKM Lemma, Lebesgue Covering Theorem, and Sperner's Lemma on the Cube* (`arXiv:2306.12593`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2306_12593

open MeasureTheory Set
open scoped ENNReal

private lemma measurableSet_biInter_finset {Ω ι : Type*} [MeasurableSpace Ω]
    {A : ι → Set Ω} (hAm : ∀ i, MeasurableSet (A i)) (F : Finset ι) :
    MeasurableSet (⋂ i ∈ F, A i) :=
  Finset.measurableSet_biInter F fun i _ => hAm i

private lemma natCast_le_encard_iff {α : Type*} {s : Set α} {k : ℕ} :
    (k : ℕ∞) ≤ s.encard ↔ ∃ t : Finset α, k ≤ t.card ∧ (t : Set α) ⊆ s := by
  constructor
  · intro hk
    obtain ⟨u, hus, hcard⟩ := Set.exists_subset_encard_eq hk
    have hu_fin : u.Finite := Set.finite_of_encard_eq_coe hcard
    refine ⟨hu_fin.toFinset, ?_, ?_⟩
    · have h_eq := hu_fin.encard_eq_coe_toFinset_card
      rw [hcard] at h_eq
      exact (Nat.cast_injective h_eq).le
    · intro x hx
      exact hus ((hu_fin.mem_toFinset).mp hx)
  · rintro ⟨t, hk, hts⟩
    calc
      (k : ℕ∞) ≤ (t.card : ℕ∞) := Nat.cast_le.mpr hk
      _ = (t : Set α).encard := (Set.encard_coe_eq_coe_finsetCard t).symm
      _ ≤ s.encard := Set.encard_mono hts

/-- **Fact (`interchange-of-countable-sums`, `99_appendix_measure_theory.tex:15-20`)**:
Interchange of double sums for nonnegative (`ℝ≥0∞`-valued) terms. In Lean, `tsum_comm`
holds for arbitrary index types, hence in particular for countable sets. -/
theorem interchange_of_countable_sums {I J : Type*} (a : I → J → ℝ≥0∞) :
    ∑' i, ∑' j, a i j = ∑' j, ∑' i, a i j :=
  tsum_comm

/-- **Lemma (Exact Measure of Multiplicity, `exact-measure-of-multiplicity`)**:
If `X` is measurable and `A : ι → Set Ω` is a countable family of measurable subsets of `X` such
that every `x ∈ X` belongs to `A i` for exactly `n` indices `i`, then
`∑' i, μ (A i) = n * μ X`. -/
theorem exact_measure_of_multiplicity {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [Countable ι] (n : ℕ) {X : Set Ω} (_hX : MeasurableSet X) {A : ι → Set Ω}
    (hAm : ∀ i, MeasurableSet (A i)) (hAX : ∀ i, A i ⊆ X)
    (hmult : ∀ x ∈ X, {i : ι | x ∈ A i}.encard = n) :
    ∑' i, μ (A i) = (n : ℝ≥0∞) * μ X := by
  cases n with
  | zero =>
    have h_empty : ∀ i, A i = ∅ := by
      intro i
      ext x
      simp only [mem_empty_iff_false, iff_false]
      intro hx
      have hx_mem : i ∈ {j : ι | x ∈ A j} := hx
      have hcard := hmult x (hAX i hx)
      have hpos : (0 : ℕ∞) < {j : ι | x ∈ A j}.encard :=
        Set.encard_pos.mpr ⟨i, hx_mem⟩
      simp [hcard] at hpos
    simp [h_empty]
  | succ m =>
    classical
    let n : ℕ := m + 1
    let idx := {F : Finset ι // F.card = n}
    let G : idx → Set Ω := fun F => ⋂ i ∈ F.1, A i
    have hGm : ∀ F : idx, MeasurableSet (G F) := fun F =>
      measurableSet_biInter_finset hAm F.1
    have hGX : ∀ F : idx, G F ⊆ X := by
      intro F x hx
      have hne : F.1.Nonempty := Finset.card_pos.mp (by rw [F.2]; exact Nat.succ_pos m)
      obtain ⟨i, hi⟩ := hne
      exact hAX i (mem_iInter₂.mp hx i hi)
    have hG_disj : Pairwise (fun F F' : idx => Disjoint (G F) (G F')) := by
      intro F F' hne
      rw [Set.disjoint_iff_inter_eq_empty]
      ext x
      simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
      intro hxF hxF'
      have hxX : x ∈ X := hGX F hxF
      have hsub : ((F.1 ∪ F'.1 : Finset ι) : Set ι) ⊆ {i : ι | x ∈ A i} := by
        intro i hi
        rw [Finset.mem_coe, Finset.mem_union] at hi
        rcases hi with hi | hi
        · exact mem_iInter₂.mp hxF i hi
        · exact mem_iInter₂.mp hxF' i hi
      have hcard_le : ((F.1 ∪ F'.1).card : ℕ∞) ≤ {i : ι | x ∈ A i}.encard := by
        calc
          ((F.1 ∪ F'.1).card : ℕ∞) = ((F.1 ∪ F'.1 : Finset ι) : Set ι).encard :=
            (Set.encard_coe_eq_coe_finsetCard (F.1 ∪ F'.1)).symm
          _ ≤ {i : ι | x ∈ A i}.encard := Set.encard_mono hsub
      rw [hmult x hxX, Nat.cast_le] at hcard_le
      have hne_fin : F.1 ≠ F'.1 := fun h => hne (Subtype.ext h)
      have hlt_card : n < (F.1 ∪ F'.1).card := by
        by_contra hle
        push Not at hle
        have hsub1 : F.1 ⊆ F.1 ∪ F'.1 := Finset.subset_union_left
        have hsub2 : F'.1 ⊆ F.1 ∪ F'.1 := Finset.subset_union_right
        have heq1 : F.1 = F.1 ∪ F'.1 := Finset.eq_of_subset_of_card_le hsub1 (hle.trans F.2.ge)
        have heq2 : F'.1 = F.1 ∪ F'.1 := Finset.eq_of_subset_of_card_le hsub2 (hle.trans F'.2.ge)
        exact hne_fin (heq1.trans heq2.symm)
      omega
    have hG_union : ⋃ F : idx, G F = X := by
      ext x
      constructor
      · intro hx
        rcases mem_iUnion.mp hx with ⟨F, hF⟩
        exact hGX F hF
      · intro hx
        have hcard := hmult x hx
        have hfin : {i : ι | x ∈ A i}.Finite := Set.finite_of_encard_eq_coe hcard
        let F0 : Finset ι := hfin.toFinset
        have hF0_card : F0.card = n := by
          have := hfin.encard_eq_coe_toFinset_card
          rw [hcard] at this
          exact Nat.cast_injective this.symm
        refine mem_iUnion.mpr ⟨⟨F0, hF0_card⟩, ?_⟩
        intro S hS
        rcases hS with ⟨i, rfl⟩
        intro T hT
        rcases hT with ⟨hi, rfl⟩
        exact (hfin.mem_toFinset).mp hi
    have hAG : ∀ (i : ι) (F : idx),
        A i ∩ G F = if i ∈ F.1 then G F else ∅ := by
      intro i F
      split_ifs with hi
      · exact Set.inter_eq_right.mpr (fun x hx => mem_iInter₂.mp hx i hi)
      · ext x
        simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
        intro hxA hxG
        have hxX : x ∈ X := hAX i hxA
        have hsub : ((insert i F.1 : Finset ι) : Set ι) ⊆ {j : ι | x ∈ A j} := by
          intro j hj
          simp only [Finset.coe_insert, mem_insert_iff, Finset.mem_coe] at hj
          rcases hj with rfl | hj
          · exact hxA
          · exact mem_iInter₂.mp hxG j hj
        have hcard_le : ((insert i F.1).card : ℕ∞) ≤ {j : ι | x ∈ A j}.encard := by
          calc
            ((insert i F.1).card : ℕ∞) = ((insert i F.1 : Finset ι) : Set ι).encard :=
              (Set.encard_coe_eq_coe_finsetCard (insert i F.1)).symm
            _ ≤ {j : ι | x ∈ A j}.encard := Set.encard_mono hsub
        rw [hmult x hxX, Nat.cast_le, Finset.card_insert_of_notMem hi, F.2] at hcard_le
        omega
    calc
      ∑' i, μ (A i) = ∑' i, μ (A i ∩ X) := by
        congr 1; ext i; rw [Set.inter_eq_left.mpr (hAX i)]
      _ = ∑' i, μ (A i ∩ ⋃ F : idx, G F) := by rw [hG_union]
      _ = ∑' i, μ (⋃ F : idx, A i ∩ G F) := by
        congr 1; ext i; rw [Set.inter_iUnion]
      _ = ∑' i, ∑' F : idx, μ (A i ∩ G F) := by
        congr 1; ext i
        refine MeasureTheory.measure_iUnion ?_ (fun F => (hAm i).inter (hGm F))
        intro F F' hne
        exact (hG_disj hne).mono Set.inter_subset_right Set.inter_subset_right
      _ = ∑' F : idx, ∑' i, μ (A i ∩ G F) := interchange_of_countable_sums _
      _ = ∑' F : idx, ∑' i, (if i ∈ F.1 then μ (G F) else 0) := by
        congr 1; ext F; congr 1; ext i
        rw [hAG i F]
        split_ifs <;> simp
      _ = ∑' F : idx, (n : ℝ≥0∞) * μ (G F) := by
        congr 1; ext F
        rw [tsum_eq_sum (s := F.1) (fun i hi => ite_eq_right_iff.mpr fun h => absurd h hi)]
        have hsum_const : ∑ i ∈ F.1, (if i ∈ F.1 then μ (G F) else 0) =
            ∑ _ ∈ F.1, μ (G F) := by
          refine Finset.sum_congr rfl fun i hi => ?_
          exact ite_eq_left_iff.mpr fun h => absurd hi h
        rw [hsum_const, Finset.sum_const, F.2, nsmul_eq_mul]
      _ = (n : ℝ≥0∞) * ∑' F : idx, μ (G F) := ENNReal.tsum_mul_left
      _ = (n : ℝ≥0∞) * μ (⋃ F : idx, G F) := by
        rw [MeasureTheory.measure_iUnion hG_disj hGm]
      _ = (n : ℝ≥0∞) * μ X := by rw [hG_union]

/-- **Lemma (Upper Bound Measure of Multiplicity, `upper-bound-measure-of-multiplicity`)**:
If `X` is measurable and `A : ι → Set Ω` is a countable family of measurable subsets of `X` such
that every `x ∈ X` belongs to `A i` for at most `n` indices `i`, then
`∑' i, μ (A i) ≤ n * μ X`. -/
theorem upper_bound_measure_of_multiplicity {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [Countable ι] (n : ℕ) {X : Set Ω} (hX : MeasurableSet X) {A : ι → Set Ω}
    (hAm : ∀ i, MeasurableSet (A i)) (hAX : ∀ i, A i ⊆ X)
    (hmult : ∀ x ∈ X, {i : ι | x ∈ A i}.encard ≤ n) :
    ∑' i, μ (A i) ≤ (n : ℝ≥0∞) * μ X := by
  let S : ℕ → Set Ω := fun k => {x ∈ X | {i : ι | x ∈ A i}.encard = k}
  let S' : ℕ → Set Ω := fun k => {x ∈ X | (k : ℕ∞) ≤ {i : ι | x ∈ A i}.encard}
  have hS'_meas : ∀ k : ℕ, MeasurableSet (S' k) := by
    intro k
    cases k with
    | zero =>
      have hS'0 : S' 0 = X := by
        ext x
        simp [S']
      rw [hS'0]
      exact hX
    | succ m =>
      let idx := {F : Finset ι // F.card = m + 1}
      have hS'_eq : S' (m + 1) = ⋃ F : idx, ⋂ i ∈ F.1, A i := by
        ext x
        constructor
        · rintro ⟨_, hk⟩
          obtain ⟨u, hus, hcard⟩ := Set.exists_subset_encard_eq hk
          have hu_fin : u.Finite := Set.finite_of_encard_eq_coe hcard
          have hF_card : hu_fin.toFinset.card = m + 1 := by
            have := hu_fin.encard_eq_coe_toFinset_card
            rw [hcard] at this
            exact Nat.cast_injective this.symm
          refine mem_iUnion.mpr ⟨⟨hu_fin.toFinset, hF_card⟩, ?_⟩
          exact mem_iInter₂.mpr fun i hi => hus ((hu_fin.mem_toFinset).mp hi)
        · intro hx
          rcases mem_iUnion.mp hx with ⟨F, hxF⟩
          have hne : F.1.Nonempty := Finset.card_pos.mp (by rw [F.2]; exact Nat.succ_pos m)
          obtain ⟨i0, hi0⟩ := hne
          have hxX : x ∈ X := hAX i0 (mem_iInter₂.mp hxF i0 hi0)
          refine ⟨hxX, ?_⟩
          have hsub : (F.1 : Set ι) ⊆ {i : ι | x ∈ A i} := fun i hi => mem_iInter₂.mp hxF i hi
          calc
            ((m + 1 : ℕ) : ℕ∞) = (F.1.card : ℕ∞) := by rw [F.2]
            _ = (F.1 : Set ι).encard := (Set.encard_coe_eq_coe_finsetCard F.1).symm
            _ ≤ {i : ι | x ∈ A i}.encard := Set.encard_mono hsub
      rw [hS'_eq]
      exact MeasurableSet.iUnion fun F => measurableSet_biInter_finset hAm F.1
  have hS_meas : ∀ k ≤ n, MeasurableSet (S k) := by
    intro k hk
    by_cases hkn : k = n
    · subst hkn
      have hSn : S k = S' k := by
        ext x
        constructor
        · rintro ⟨hxX, hcard⟩
          exact ⟨hxX, hcard.ge⟩
        · rintro ⟨hxX, hle⟩
          exact ⟨hxX, le_antisymm (hmult x hxX) hle⟩
      rw [hSn]
      exact hS'_meas k
    · have hSk : S k = S' k \ S' (k + 1) := by
        ext x
        simp only [S, S', mem_sdiff, mem_ofPred_eq]
        constructor
        · rintro ⟨hxX, hcard⟩
          refine ⟨⟨hxX, hcard.ge⟩, ?_⟩
          rintro ⟨_, hle⟩
          rw [hcard] at hle
          have hle_nat := Nat.cast_le.mp hle
          omega
        · rintro ⟨⟨hxX, hle⟩, hnot⟩
          refine ⟨hxX, ?_⟩
          by_contra hne
          have hlt : (k : ℕ∞) < {i : ι | x ∈ A i}.encard := lt_of_le_of_ne hle (Ne.symm hne)
          have hsucc : ((k + 1 : ℕ) : ℕ∞) ≤ {i : ι | x ∈ A i}.encard := by
            simpa [Nat.cast_add, Nat.cast_one] using Order.add_one_le_of_lt hlt
          exact hnot ⟨hxX, hsucc⟩
      rw [hSk]
      exact (hS'_meas k).diff (hS'_meas (k + 1))
  have hS_disj : Pairwise (fun j k : Fin (n + 1) => Disjoint (S j.1) (S k.1)) := by
    intro j k hne
    rw [Set.disjoint_iff_inter_eq_empty]
    ext x
    simp only [S, mem_inter_iff, mem_ofPred_eq, mem_empty_iff_false, iff_false]
    rintro ⟨⟨_, hj⟩, ⟨_, hk⟩⟩
    have hcard_eq : (j.1 : ℕ∞) = (k.1 : ℕ∞) := hj.symm.trans hk
    exact hne (Fin.ext (Nat.cast_injective hcard_eq))
  have hS_union : ⋃ k : Fin (n + 1), S k.1 = X := by
    ext x
    constructor
    · intro hx
      rcases mem_iUnion.mp hx with ⟨k, hk⟩
      exact hk.1
    · intro hxX
      have hle := hmult x hxX
      have hfin : {i : ι | x ∈ A i}.Finite :=
        Set.finite_of_encard_le_coe hle
      have hcard_coe : {i : ι | x ∈ A i}.encard = (hfin.toFinset.card : ℕ∞) :=
        hfin.encard_eq_coe_toFinset_card
      have hk_le : hfin.toFinset.card ≤ n := by
        rw [hcard_coe, Nat.cast_le] at hle
        exact hle
      exact mem_iUnion.mpr ⟨⟨hfin.toFinset.card, Nat.lt_succ_of_le hk_le⟩, ⟨hxX, hcard_coe⟩⟩
  have h_sum_Sk : ∀ k : Fin (n + 1),
      ∑' i, μ (A i ∩ S k.1) = (k.1 : ℝ≥0∞) * μ (S k.1) := by
    intro k
    refine exact_measure_of_multiplicity μ k.1 (hS_meas k.1 (Nat.lt_succ_iff.mp k.2))
      (fun i => (hAm i).inter (hS_meas k.1 (Nat.lt_succ_iff.mp k.2)))
      (fun i => Set.inter_subset_right) ?_
    intro x hx
    have h_eq : {i : ι | x ∈ A i ∩ S k.1} = {i : ι | x ∈ A i} := by
      ext i
      simp [hx]
    rw [h_eq]
    exact hx.2
  calc
    ∑' i, μ (A i) = ∑' i, μ (A i ∩ X) := by
      congr 1; ext i; rw [Set.inter_eq_left.mpr (hAX i)]
    _ = ∑' i, μ (A i ∩ ⋃ k : Fin (n + 1), S k.1) := by rw [hS_union]
    _ = ∑' i, μ (⋃ k : Fin (n + 1), A i ∩ S k.1) := by
      congr 1; ext i; rw [Set.inter_iUnion]
    _ = ∑' i, ∑' k : Fin (n + 1), μ (A i ∩ S k.1) := by
      congr 1; ext i
      refine MeasureTheory.measure_iUnion ?_ (fun k =>
        (hAm i).inter (hS_meas k.1 (Nat.lt_succ_iff.mp k.2)))
      intro j k hne
      exact (hS_disj hne).mono Set.inter_subset_right Set.inter_subset_right
    _ = ∑' k : Fin (n + 1), ∑' i, μ (A i ∩ S k.1) := interchange_of_countable_sums _
    _ = ∑' k : Fin (n + 1), (k.1 : ℝ≥0∞) * μ (S k.1) := by
      congr 1; ext k; exact h_sum_Sk k
    _ = ∑ k : Fin (n + 1), (k.1 : ℝ≥0∞) * μ (S k.1) := tsum_fintype _
    _ = ∑ k : Fin n, ((k.1 + 1 : ℕ) : ℝ≥0∞) * μ (S (k.1 + 1)) := by
      rw [Fin.sum_univ_succ]
      simp
    _ ≤ ∑ k : Fin n, (n : ℝ≥0∞) * μ (S (k.1 + 1)) := by
      refine Finset.sum_le_sum fun k _ => ?_
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.succ_le_of_lt k.2)) zero_le
    _ = (n : ℝ≥0∞) * ∑ k : Fin n, μ (S (k.1 + 1)) := by rw [← Finset.mul_sum]
    _ = (n : ℝ≥0∞) * ∑' k : Fin n, μ (S (k.1 + 1)) := by rw [tsum_fintype]
    _ = (n : ℝ≥0∞) * μ (⋃ k : Fin n, S (k.1 + 1)) := by
      congr 1
      refine (MeasureTheory.measure_iUnion ?_ (fun k : Fin n =>
        hS_meas (k.1 + 1) (Nat.succ_le_of_lt k.2))).symm
      intro j k hne
      exact hS_disj (Fin.succ_inj.ne.mpr hne)
    _ ≤ (n : ℝ≥0∞) * μ X := by
      refine mul_le_mul_of_nonneg_left (measure_mono ?_) zero_le
      exact iUnion_subset fun k _ hx => hx.1

/-- **Corollary (Lower Bound Cover Number, `lower-bound-cover-number`)**:
If `0 < μ X < ∞` and `A : ι → Set Ω` is a countable family of measurable subsets of `X` with
`∑' i, μ (A i) < ∞`, then some `x ∈ X` belongs to at least
`⌈(∑' i, μ (A i)).toReal / (μ X).toReal⌉₊` members of `A`. -/
theorem lower_bound_cover_number {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [Countable ι]
    {X : Set Ω} (hX : MeasurableSet X) (hX_pos : 0 < μ X) (hX_lt : μ X < ⊤) {A : ι → Set Ω}
    (hAm : ∀ i, MeasurableSet (A i)) (hAX : ∀ i, A i ⊆ X) (_hsum_lt : ∑' i, μ (A i) < ⊤) :
    ∃ x ∈ X, (Nat.ceil ((∑' i, μ (A i)).toReal / (μ X).toReal) : ℕ∞) ≤
      {i : ι | x ∈ A i}.encard := by
  set k : ℕ := Nat.ceil ((∑' i, μ (A i)).toReal / (μ X).toReal)
  by_cases hk0 : k = 0
  · rw [hk0]
    have hne : X.Nonempty := by
      by_contra h
      rw [Set.not_nonempty_iff_eq_empty.mp h, measure_empty] at hX_pos
      exact lt_irrefl 0 hX_pos
    obtain ⟨x, hx⟩ := hne
    exact ⟨x, hx, by simp⟩
  · by_contra h_all
    push Not at h_all
    have hk_pos : 0 < k := Nat.pos_of_ne_zero hk0
    set n : ℕ := k - 1
    have hkn : n + 1 = k := Nat.sub_add_cancel hk_pos
    have hmult : ∀ x ∈ X, {i : ι | x ∈ A i}.encard ≤ n := by
      intro x hx
      have hlt := h_all x hx
      rw [← hkn] at hlt
      exact Order.le_of_lt_add_one (by simpa [Nat.cast_add, Nat.cast_one] using hlt)
    have hle := upper_bound_measure_of_multiplicity μ n hX hAm hAX hmult
    have h_mul_ne_top : (n : ℝ≥0∞) * μ X ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.coe_ne_top hX_lt.ne
    have hle_real : (∑' i, μ (A i)).toReal ≤ ((n : ℝ≥0∞) * μ X).toReal :=
      ENNReal.toReal_mono h_mul_ne_top hle
    rw [ENNReal.toReal_mul, ENNReal.toReal_natCast] at hle_real
    have hX_real_pos : 0 < (μ X).toReal := ENNReal.toReal_pos hX_pos.ne' hX_lt.ne
    have hn_lt_k : n < k := Nat.sub_lt hk_pos Nat.one_pos
    have hn_lt_div : (n : ℝ) < (∑' i, μ (A i)).toReal / (μ X).toReal :=
      Nat.lt_ceil.mp hn_lt_k
    have hlt_real : (n : ℝ) * (μ X).toReal < (∑' i, μ (A i)).toReal :=
      (lt_div_iff₀ hX_real_pos).mp hn_lt_div
    linarith

/-- Finite-subset witness variant of `lower_bound_cover_number`. -/
theorem lower_bound_cover_number_finset {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [Countable ι] {X : Set Ω} (hX : MeasurableSet X) (hX_pos : 0 < μ X) (hX_lt : μ X < ⊤)
    {A : ι → Set Ω} (hAm : ∀ i, MeasurableSet (A i)) (hAX : ∀ i, A i ⊆ X)
    (hsum_lt : ∑' i, μ (A i) < ⊤) :
    ∃ x ∈ X, ∃ s : Finset ι,
      Nat.ceil ((∑' i, μ (A i)).toReal / (μ X).toReal) ≤ s.card ∧ ∀ i ∈ s, x ∈ A i := by
  obtain ⟨x, hx, hcard⟩ := lower_bound_cover_number μ hX hX_pos hX_lt hAm hAX hsum_lt
  obtain ⟨s, hs_le, hs_sub⟩ := natCast_le_encard_iff.mp hcard
  exact ⟨x, hx, s, hs_le, fun i hi => hs_sub hi⟩

/-- **Remark (`infinite-cover-case`, `99_appendix_measure_theory.tex:178-180`)**:
If `0 < μ X < ∞` and `∑' i, μ (A i) = ∞`, then for every `n : ℕ` there exists `x ∈ X` belonging
to at least `n` members of `A`. -/
theorem lower_bound_cover_number_infinite_sum {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [Countable ι] {X : Set Ω} (hX : MeasurableSet X) (hX_pos : 0 < μ X) (hX_lt : μ X < ⊤)
    {A : ι → Set Ω} (hAm : ∀ i, MeasurableSet (A i)) (hAX : ∀ i, A i ⊆ X)
    (hsum_top : ∑' i, μ (A i) = ⊤) :
    ∀ n : ℕ, ∃ x ∈ X, (n : ℕ∞) ≤ {i : ι | x ∈ A i}.encard := by
  intro n
  have h_lt_top : (n : ℝ≥0∞) * μ X < ⊤ :=
    ENNReal.mul_lt_top ENNReal.coe_lt_top hX_lt
  have h_sup : (n : ℝ≥0∞) * μ X < ⨆ t : Finset ι, ∑ i ∈ t, μ (A i) := by
    rw [← tsum_eq_iSup_sum, hsum_top]
    exact h_lt_top
  obtain ⟨t, ht⟩ := lt_iSup_iff.mp h_sup
  have hsum_t_eq : ∑' i : t, μ (A i.1) = ∑ i ∈ t, μ (A i) := by
    rw [tsum_fintype]
    exact Finset.sum_coe_sort t (fun i => μ (A i))
  have hsum_t_lt : ∑' i : t, μ (A i.1) < ⊤ := by
    rw [hsum_t_eq]
    exact ENNReal.sum_lt_top.mpr fun i _ => (measure_mono (hAX i)).trans_lt hX_lt
  obtain ⟨x, hx, hcard⟩ := lower_bound_cover_number μ hX hX_pos hX_lt
    (fun i : t => hAm i.1) (fun i : t => hAX i.1) hsum_t_lt
  have hn_lt_ceil : n ≤ Nat.ceil ((∑' i : t, μ (A i.1)).toReal / (μ X).toReal) := by
    have hX_real_pos : 0 < (μ X).toReal := ENNReal.toReal_pos hX_pos.ne' hX_lt.ne
    have h_lt_real : ((n : ℝ≥0∞) * μ X).toReal < (∑' i : t, μ (A i.1)).toReal := by
      refine ENNReal.toReal_strict_mono hsum_t_lt.ne ?_
      rw [hsum_t_eq]
      exact ht
    rw [ENNReal.toReal_mul, ENNReal.toReal_natCast] at h_lt_real
    have h_lt_div : (n : ℝ) < (∑' i : t, μ (A i.1)).toReal / (μ X).toReal :=
      (lt_div_iff₀ hX_real_pos).mpr h_lt_real
    exact (Nat.lt_ceil.mpr h_lt_div).le
  refine ⟨x, hx, ?_⟩
  calc
    (n : ℕ∞) ≤ (Nat.ceil ((∑' i : t, μ (A i.1)).toReal / (μ X).toReal) : ℕ∞) :=
      Nat.cast_le.mpr hn_lt_ceil
    _ ≤ {i : t | x ∈ A i.1}.encard := hcard
    _ ≤ {i : ι | x ∈ A i}.encard :=
      Set.encard_le_encard_of_injOn (f := Subtype.val) (fun _ hi => hi)
        (fun _ _ _ _ hab => Subtype.ext hab)

/-- Finite-subset witness variant of `lower_bound_cover_number_infinite_sum`. -/
theorem lower_bound_cover_number_infinite_sum_finset {Ω ι : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [Countable ι] {X : Set Ω} (hX : MeasurableSet X) (hX_pos : 0 < μ X)
    (hX_lt : μ X < ⊤) {A : ι → Set Ω} (hAm : ∀ i, MeasurableSet (A i)) (hAX : ∀ i, A i ⊆ X)
    (hsum_top : ∑' i, μ (A i) = ⊤) :
    ∀ n : ℕ, ∃ x ∈ X, ∃ s : Finset ι, n ≤ s.card ∧ ∀ i ∈ s, x ∈ A i := by
  intro n
  obtain ⟨x, hx, hcard⟩ :=
    lower_bound_cover_number_infinite_sum μ hX hX_pos hX_lt hAm hAX hsum_top n
  obtain ⟨s, hs_le, hs_sub⟩ := natCast_le_encard_iff.mp hcard
  exact ⟨x, hx, s, hs_le, fun i hi => hs_sub hi⟩

/-- **Example (`harmonic-cover-example`, `99_appendix_measure_theory.tex:182-186`)**:
For `X = (0, 1)` and `A i = (0, 1 / (i + 1))` (`i : ℕ`), the total Lebesgue measure is `∞`,
for every `n : ℕ` there exists `x ∈ X` covered by at least `n` sets (via `x = 1 / (n + 2)`),
and yet every `x ∈ X` belongs to only finitely many `A i`. -/
theorem harmonic_cover_counterexample :
    (∑' i : ℕ, volume (Set.Ioo (0 : ℝ) (1 / ((i : ℝ) + 1))) = ⊤) ∧
      (∀ n : ℕ, ∃ x ∈ Set.Ioo (0 : ℝ) 1,
        (n : ℕ∞) ≤ {i : ℕ | x ∈ Set.Ioo (0 : ℝ) (1 / ((i : ℝ) + 1))}.encard) ∧
      (∀ x ∈ Set.Ioo (0 : ℝ) 1,
        {i : ℕ | x ∈ Set.Ioo (0 : ℝ) (1 / ((i : ℝ) + 1))}.Finite) := by
  refine ⟨?_, ?_, ?_⟩
  · refine ENNReal.eq_top_of_forall_nnreal_le fun r => le_of_lt ?_
    have h_tend := Real.tendsto_sum_range_one_div_nat_succ_atTop
    rw [Filter.tendsto_atTop_atTop] at h_tend
    obtain ⟨N, hN⟩ := h_tend ((r : ℝ) + 1)
    have hr_lt : (r : ℝ) < ∑ i ∈ Finset.range N, (1 / ((i : ℝ) + 1)) := by
      have := hN N le_rfl
      linarith
    calc
      (r : ℝ≥0∞) = ENNReal.ofReal (r : ℝ) := by simp
      _ < ENNReal.ofReal (∑ i ∈ Finset.range N, (1 / ((i : ℝ) + 1))) :=
        (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)).mpr hr_lt
      _ = ∑ i ∈ Finset.range N, ENNReal.ofReal (1 / ((i : ℝ) + 1)) := by
        rw [ENNReal.ofReal_sum_of_nonneg]
        intro i _
        positivity
      _ = ∑ i ∈ Finset.range N, volume (Set.Ioo (0 : ℝ) (1 / ((i : ℝ) + 1))) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Real.volume_Ioo, sub_zero]
      _ ≤ ∑' i : ℕ, volume (Set.Ioo (0 : ℝ) (1 / ((i : ℝ) + 1))) :=
        sum_le_tsum (Finset.range N)
  · intro n
    refine ⟨1 / ((n : ℝ) + 2), ⟨by positivity, ?_⟩, ?_⟩
    · rw [div_lt_one (by positivity)]
      linarith
    · have hsub : (Finset.range n : Set ℕ) ⊆
          {i : ℕ | (1 / ((n : ℝ) + 2)) ∈ Set.Ioo (0 : ℝ) (1 / ((i : ℝ) + 1))} := by
        intro i hi
        rw [Finset.mem_coe, Finset.mem_range] at hi
        refine ⟨by positivity, ?_⟩
        refine one_div_lt_one_div_of_lt (by positivity) ?_
        have hi_real : (i : ℝ) < (n : ℝ) := Nat.cast_lt.mpr hi
        linarith
      calc
        (n : ℕ∞) = ((Finset.range n).card : ℕ∞) := by rw [Finset.card_range]
        _ = (Finset.range n : Set ℕ).encard :=
          (Set.encard_coe_eq_coe_finsetCard (Finset.range n)).symm
        _ ≤ {i : ℕ | (1 / ((n : ℝ) + 2)) ∈ Set.Ioo (0 : ℝ) (1 / ((i : ℝ) + 1))}.encard :=
          Set.encard_mono hsub
  · intro x hx
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hx.1
    refine (Finset.range N).finite_toSet.subset ?_
    intro i hi
    rw [Finset.mem_coe, Finset.mem_range]
    by_contra hge
    push Not at hge
    have hi_le : (N : ℝ) + 1 ≤ (i : ℝ) + 1 := by
      have : (N : ℝ) ≤ (i : ℝ) := Nat.cast_le.mpr hge
      linarith
    have hdiv : 1 / ((i : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) hi_le
    exact absurd hi.2 (not_lt.mpr (hdiv.trans hN.le))

/-- **Proposition (Continuous Multi-Pigeonhole Principle, `lower-bound-cover-number-Rd`)**,
finite-sum case: for a measurable set `S ⊆ ℝ^d` with `0 < volume S < ∞` and any family
`A : ι → Set (Fin d → ℝ)` (with arbitrary index type `ι`) of measurable subsets of `S` satisfying
`∑' i, volume (A i) < ∞`, there exists `p ∈ S` covered by at least
`⌈(∑' i, volume (A i)).toReal / (volume S).toReal⌉₊` members of `A`. -/
theorem continuous_multi_pigeonhole {d : ℕ} {ι : Type*} {S : Set (Fin d → ℝ)}
    (hS : MeasurableSet S) (hS_pos : 0 < volume S) (hS_lt : volume S < ⊤)
    {A : ι → Set (Fin d → ℝ)} (hAm : ∀ i, MeasurableSet (A i)) (hAS : ∀ i, A i ⊆ S)
    (hsum : ∑' i, volume (A i) < ⊤) :
    ∃ p ∈ S, ∃ s : Finset ι,
      Nat.ceil ((∑' i, volume (A i)).toReal / (volume S).toReal) ≤ s.card ∧
        ∀ i ∈ s, p ∈ A i := by
  let f : ι → ℝ≥0∞ := fun i => volume (A i)
  have hsupp_ct : f.support.Countable := Summable.countable_support_ennreal hsum.ne
  have : Countable f.support := hsupp_ct.to_subtype
  have hsum_eq : ∑' j : f.support, volume (A j.1) = ∑' i : ι, volume (A i) := by
    have h1 := tsum_subtype_eq_tsum_support (Set.univ : Set ι) f
    have h2 : ∑' x : (Set.univ : Set ι), f x = ∑' i : ι, f i := tsum_univ f
    have h3 : {x : ι | x ∈ (Set.univ : Set ι) ∧ f x ≠ 0} = f.support := by
      ext x
      simp [Function.mem_support]
    rw [h3] at h1
    exact h1.symm.trans h2
  have hsum_sub_lt : ∑' j : f.support, volume (A j.1) < ⊤ := by
    rw [hsum_eq]
    exact hsum
  obtain ⟨p, hpS, t, ht_card, ht_mem⟩ :=
    lower_bound_cover_number_finset (volume : Measure (Fin d → ℝ))
      hS hS_pos hS_lt (fun j : f.support => hAm j.1) (fun j : f.support => hAS j.1) hsum_sub_lt
  rw [hsum_eq] at ht_card
  refine ⟨p, hpS, t.map ⟨Subtype.val, Subtype.val_injective⟩, ?_, ?_⟩
  · simpa using ht_card
  · intro i hi
    rcases Finset.mem_map.mp hi with ⟨j, hj, rfl⟩
    exact ht_mem j hj

/-- Cardinality (`Set.encard`) variant of `continuous_multi_pigeonhole` (finite-sum case). -/
theorem continuous_multi_pigeonhole_encard {d : ℕ} {ι : Type*} {S : Set (Fin d → ℝ)}
    (hS : MeasurableSet S) (hS_pos : 0 < volume S) (hS_lt : volume S < ⊤)
    {A : ι → Set (Fin d → ℝ)} (hAm : ∀ i, MeasurableSet (A i)) (hAS : ∀ i, A i ⊆ S)
    (hsum : ∑' i, volume (A i) < ⊤) :
    ∃ p ∈ S,
      (Nat.ceil ((∑' i, volume (A i)).toReal / (volume S).toReal) : ℕ∞) ≤
        {i : ι | p ∈ A i}.encard := by
  obtain ⟨p, hpS, s, hs_card, hs_mem⟩ :=
    continuous_multi_pigeonhole hS hS_pos hS_lt hAm hAS hsum
  exact ⟨p, hpS, natCast_le_encard_iff.mpr ⟨s, hs_card, hs_mem⟩⟩

/-- **Proposition (Continuous Multi-Pigeonhole Principle, `lower-bound-cover-number-Rd`)**,
infinite-sum case: if `0 < volume S < ∞` and `∑' i, volume (A i) = ∞`, then for every `n : ℕ`
there exists `p ∈ S` belonging to at least `n` members of `A`. -/
theorem continuous_multi_pigeonhole_infinite {d : ℕ} {ι : Type*} {S : Set (Fin d → ℝ)}
    (hS : MeasurableSet S) (hS_pos : 0 < volume S) (hS_lt : volume S < ⊤)
    {A : ι → Set (Fin d → ℝ)} (hAm : ∀ i, MeasurableSet (A i)) (hAS : ∀ i, A i ⊆ S)
    (hsum : ∑' i, volume (A i) = ⊤) :
    ∀ n : ℕ, ∃ p ∈ S, ∃ s : Finset ι, n ≤ s.card ∧ ∀ i ∈ s, p ∈ A i := by
  intro n
  have h_lt_top : (n : ℝ≥0∞) * volume S < ⊤ :=
    ENNReal.mul_lt_top ENNReal.coe_lt_top hS_lt
  have h_sup : (n : ℝ≥0∞) * volume S < ⨆ t : Finset ι, ∑ i ∈ t, volume (A i) := by
    rw [← tsum_eq_iSup_sum, hsum]
    exact h_lt_top
  obtain ⟨t, ht⟩ := lt_iSup_iff.mp h_sup
  have hsum_t_eq : ∑' i : t, volume (A i.1) = ∑ i ∈ t, volume (A i) := by
    rw [tsum_fintype]
    exact Finset.sum_coe_sort t (fun i => volume (A i))
  have hsum_t_lt : ∑' i : t, volume (A i.1) < ⊤ := by
    rw [hsum_t_eq]
    exact ENNReal.sum_lt_top.mpr fun i _ => (measure_mono (hAS i)).trans_lt hS_lt
  obtain ⟨p, hpS, s, hs_card, hs_mem⟩ := continuous_multi_pigeonhole hS hS_pos hS_lt
    (fun i : t => hAm i.1) (fun i : t => hAS i.1) hsum_t_lt
  have hn_le_ceil : n ≤ Nat.ceil ((∑' i : t, volume (A i.1)).toReal / (volume S).toReal) := by
    have hS_real_pos : 0 < (volume S).toReal := ENNReal.toReal_pos hS_pos.ne' hS_lt.ne
    have h_lt_real : ((n : ℝ≥0∞) * volume S).toReal < (∑' i : t, volume (A i.1)).toReal := by
      refine ENNReal.toReal_strict_mono hsum_t_lt.ne ?_
      rw [hsum_t_eq]
      exact ht
    rw [ENNReal.toReal_mul, ENNReal.toReal_natCast] at h_lt_real
    have h_lt_div : (n : ℝ) < (∑' i : t, volume (A i.1)).toReal / (volume S).toReal :=
      (lt_div_iff₀ hS_real_pos).mpr h_lt_real
    exact (Nat.lt_ceil.mpr h_lt_div).le
  refine ⟨p, hpS, s.map ⟨Subtype.val, Subtype.val_injective⟩, ?_, ?_⟩
  · simpa using hn_le_ceil.trans hs_card
  · intro i hi
    rcases Finset.mem_map.mp hi with ⟨j, hj, rfl⟩
    exact hs_mem j hj

/-- Cardinality (`Set.encard`) variant of `continuous_multi_pigeonhole_infinite`. -/
theorem continuous_multi_pigeonhole_infinite_encard {d : ℕ} {ι : Type*} {S : Set (Fin d → ℝ)}
    (hS : MeasurableSet S) (hS_pos : 0 < volume S) (hS_lt : volume S < ⊤)
    {A : ι → Set (Fin d → ℝ)} (hAm : ∀ i, MeasurableSet (A i)) (hAS : ∀ i, A i ⊆ S)
    (hsum : ∑' i, volume (A i) = ⊤) :
    ∀ n : ℕ, ∃ p ∈ S, (n : ℕ∞) ≤ {i : ι | p ∈ A i}.encard := by
  intro n
  obtain ⟨p, hpS, s, hs_card, hs_mem⟩ :=
    continuous_multi_pigeonhole_infinite hS hS_pos hS_lt hAm hAS hsum n
  exact ⟨p, hpS, natCast_le_encard_iff.mpr ⟨s, hs_card, hs_mem⟩⟩

end Papers.arxiv_2306_12593
