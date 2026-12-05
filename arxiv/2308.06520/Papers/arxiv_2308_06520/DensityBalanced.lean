module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: François Sellier, "Parameterized
   Matroid-Constrained Maximum Coverage", arXiv:2308.06520, https://arxiv.org/abs/2308.06520.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.Matroid.Basic
public import Mathlib.Combinatorics.Matroid.Minor.Contract
public import Mathlib.Basic.ENNReal.Basic
public import Papers.arxiv_2308_06520.Defs

import Mathlib.Basic.ENNReal.Inv
import Mathlib.Basic.ENNReal.Operations
import Mathlib.Combinatorics.Matroid.Closure
import Mathlib.Combinatorics.Matroid.Constructions
import Mathlib.Combinatorics.Matroid.Loop
import Mathlib.Combinatorics.Matroid.Minor.Restrict
import Mathlib.Combinatorics.Matroid.Sum
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import PaperLib.Combinatorics.Matroid.Intersection

/-!
# Density-Balanced Subsets and Densest Subsets in Matroids

This module formalizes Section 2 (`sec:density`, `main.tex:206-359`) of François Sellier's
*Parameterized Matroid-Constrained Maximum Coverage* (`arXiv:2308.06520`):

- `edmonds_partition_iff`: Edmonds' matroid partition theorem (`thm:edm-partition`,
  `main.tex:245-247`), derived directly from `Matroid.exists_indep_iUnion_eq_ground_iff` and
  `Matroid.mulUnion_indep_iff_pairwiseDisjoint`,
- `isDBS_iff_exists_partition_indep` and `IsDBS.exists_partition_isBasis`: partition
  characterization of `ρ`-DBSes (`prop:dbs-partition`, `main.tex:249-257`),
- `exists_dbs_contract`: contraction recovery of a `ρ`-DBS preserving contracted rank
  (`prop:dbs-contraction`, `main.tex:286-296`),
- `density_contract_mono`: monotonicity of density under larger contractions
  (`prop:subset_increased_rho`, `main.tex:302-311`),
- `add_one_densest_counterexample_loop` and `density_insert_le_of_lt`: counterexample to the
  unqualified statement of `prop:add-one-densest` (`main.tex:315-317`) when `v` is a loop, and
  the sharp repaired proposition requiring `M.IsNonloop v`,
- `density_contract_ge_of_max_density`: `prop:largerdensity` (`main.tex:325-333`),
- `density_union_eq_of_max_density`: closure of densest subsets under union
  (`prop:unique-densest`, `main.tex:337-348`),
- `density_contract_lt_of_largest_densest`: strict density drop after contracting the largest
  densest subset (`prop:non-increasing`, `main.tex:350-358`),
- `maxDensity` and `largestDensestSubset`: canonical construction and uniqueness of the largest
  densest subset of a finite set `V' ⊆ M.E`.

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

open Function
open scoped ENNReal Matroid

namespace Papers.arxiv_2308_06520

section PartitionAndDBS

variable {α : Type*}

/-- **Theorem (`thm:edm-partition`, Theorem 1 in Edmonds 1965, `main.tex:245-247`)**: the ground
set of a finite matroid `M` can be partitioned into `ρ` pairwise disjoint independent sets if and
only if no subset `A ⊆ M.E` satisfies `|A| > ρ * rank_M(A)`. Directly combines
`Matroid.exists_indep_iUnion_eq_ground_iff` and `Matroid.mulUnion_indep_iff_pairwiseDisjoint`. -/
theorem edmonds_partition_iff (M : Matroid α) [M.Finite] (ρ : ℕ) :
    (∃ B : Fin ρ → Set α,
      (∀ i, M.Indep (B i)) ∧ (⋃ i, B i) = M.E ∧ Pairwise (Disjoint on B)) ↔
      ∀ A ⊆ M.E, A.ncard ≤ ρ * M.rk A := by
  have hpart :
      (∃ I : Fin ρ → Set α,
        (∀ i, M.Indep (I i)) ∧ (⋃ i, I i) = M.E ∧ Pairwise (Disjoint on I)) ↔
        (M.mulUnion ρ).Indep M.E := by
    rw [M.mulUnion_indep_iff_pairwiseDisjoint]
    exact ⟨fun ⟨I, hI, hcov, hdisj⟩ ↦ ⟨I, hI, hdisj, hcov.symm⟩,
      fun ⟨I, hI, hdisj, hcov⟩ ↦ ⟨I, hI, hcov.symm, hdisj⟩⟩
  have hcov :
      (M.mulUnion ρ).Indep M.E ↔
        ∃ I : Fin ρ → Set α, (∀ i, M.Indep (I i)) ∧ (⋃ i, I i) = M.E := by
    rw [M.mulUnion_indep_iff]
    exact ⟨fun ⟨I, hI, hcov⟩ ↦ ⟨I, hI, hcov.symm⟩, fun ⟨I, hI, hcov⟩ ↦ ⟨I, hI, hcov.symm⟩⟩
  exact hpart.trans (hcov.trans (M.exists_indep_iUnion_eq_ground_iff ρ))

/-- **Proposition (`prop:dbs-partition`, `main.tex:249-257`)**: for a subset `V' ⊆ M.E` of density
`ρ` (`ρ > 0`), `V'` is a `ρ`-DBS in `M` if and only if `V'` can be partitioned into `ρ` pairwise
disjoint independent sets of `M`. -/
theorem isDBS_iff_exists_partition_indep (M : Matroid α) [M.Finite] {ρ : ℕ}
    {V' : Set α} (hV' : V' ⊆ M.E) (hdens : density M V' = (ρ : ℝ≥0∞)) :
    IsDBS M ρ V' ↔
      ∃ B : Fin ρ → Set α,
        (∀ i, M.Indep (B i)) ∧ (⋃ i, B i) = V' ∧ Pairwise (Disjoint on B) := by
  have : (M ↾ V').Finite := ⟨by simpa using M.ground_finite.subset hV'⟩
  have hpart := edmonds_partition_iff (M ↾ V') ρ
  simp only [Matroid.restrict_ground_eq] at hpart
  constructor
  · intro hDBS
    have hbound : ∀ A ⊆ V', A.ncard ≤ ρ * (M ↾ V').rk A := fun A hA ↦ by
      rw [M.restrict_rk_eq hA]
      exact hDBS.ncard_subset_le hA
    obtain ⟨B, hBind, hBcov, hBdisj⟩ := hpart.mpr hbound
    exact ⟨B, fun i ↦ ((M.restrict_indep_iff).mp (hBind i)).1, hBcov, hBdisj⟩
  · rintro ⟨B, hBind, hBcov, hBdisj⟩
    have hBind' : ∀ i, (M ↾ V').Indep (B i) := fun i ↦ by
      rw [M.restrict_indep_iff]
      refine ⟨hBind i, ?_⟩
      rw [← hBcov]
      exact Set.subset_iUnion B i
    have hbound := hpart.mp ⟨B, hBind', hBcov, hBdisj⟩
    refine isDBS_iff.mpr ⟨hV', hdens, fun U hU ↦ ?_⟩
    rw [density_le_natCast_iff (M.ground_finite.subset (hU.trans hV')) ρ]
    simpa [M.restrict_rk_eq hU] using hbound U hU

/-- Covering converse of `prop:dbs-partition`: even without assuming disjointness, if `V' ⊆ M.E`
has density `ρ` and is covered by `ρ` independent sets of `M`, then `V'` is a `ρ`-DBS. -/
theorem isDBS_of_exists_iUnion_indep (M : Matroid α) [M.Finite] {ρ : ℕ}
    {V' : Set α} (hV' : V' ⊆ M.E) (hdens : density M V' = (ρ : ℝ≥0∞))
    (hcov : ∃ B : Fin ρ → Set α, (∀ i, M.Indep (B i)) ∧ (⋃ i, B i) = V') :
    IsDBS M ρ V' := by
  have : (M ↾ V').Finite := ⟨by simpa using M.ground_finite.subset hV'⟩
  obtain ⟨B, hBind, hBcov⟩ := hcov
  have hBind' : ∀ i, (M ↾ V').Indep (B i) := fun i ↦ by
    rw [M.restrict_indep_iff]
    exact ⟨hBind i, hBcov ▸ Set.subset_iUnion B i⟩
  have hbound := ((M ↾ V').exists_indep_iUnion_eq_ground_iff ρ).mp
    ⟨B, hBind', by simpa using hBcov⟩
  refine isDBS_iff.mpr ⟨hV', hdens, fun U hU ↦ ?_⟩
  rw [density_le_natCast_iff (M.ground_finite.subset (hU.trans hV')) ρ]
  simpa [M.restrict_rk_eq hU] using hbound U hU

/-- Every `ρ`-DBS `V'` (`ρ > 0`) partitions into `ρ` pairwise disjoint bases of `V'` in `M`
(used in `prop:random-sampling`, `prop:dbs-contraction`, and `prop:equiv-algo-kernel`). -/
theorem IsDBS.exists_partition_isBasis {M : Matroid α} [M.Finite] {ρ : ℕ} (hρ : 0 < ρ)
    {V' : Set α} (hDBS : IsDBS M ρ V') :
    ∃ B : Fin ρ → Set α,
      (∀ i, M.IsBasis (B i) V') ∧ (⋃ i, B i) = V' ∧ Pairwise (Disjoint on B) := by
  have : (M ↾ V').Finite := ⟨by simpa using hDBS.finite⟩
  have hbound : ∀ T ⊆ (M ↾ V').E, T.ncard ≤ ρ * (M ↾ V').rk T := fun T hT ↦ by
    rw [Matroid.restrict_ground_eq] at hT
    rw [M.restrict_rk_eq hT]
    exact hDBS.ncard_subset_le hT
  have hcard : (M ↾ V').E.ncard = ρ * (M ↾ V').rank := by
    rw [Matroid.restrict_ground_eq, ← Matroid.rk_ground, Matroid.restrict_ground_eq,
      M.restrict_rk_eq Set.Subset.rfl]
    exact hDBS.ncard_eq hρ
  obtain ⟨B, hBind, hBcov, hBdisj⟩ := (edmonds_partition_iff (M ↾ V') ρ).mpr hbound
  have hsum_eq : ∑ i : Fin ρ, (B i).ncard = ∑ _ : Fin ρ, (M ↾ V').rank := by
    rw [← finsum_eq_sum_of_fintype,
      ← Set.ncard_iUnion_of_finite (fun i ↦ (hBind i).finite) hBdisj, hBcov, hcard,
      Finset.sum_const, Finset.card_fin, smul_eq_mul]
  have hle : ∀ i ∈ (Finset.univ : Finset (Fin ρ)), (B i).ncard ≤ (M ↾ V').rank := fun i _ ↦
    (hBind i).rk_eq_ncard ▸ (M ↾ V').rk_le_rank (B i)
  have hcard_i : ∀ i : Fin ρ, (B i).ncard = (M ↾ V').rank := fun i ↦
    (Finset.sum_eq_sum_iff_of_le hle).mp hsum_eq i (Finset.mem_univ i)
  have hBbase : ∀ i, (M ↾ V').IsBase (B i) := fun i ↦ by
    obtain ⟨B', hB', hsub⟩ := (hBind i).exists_isBase_superset
    exact (Set.eq_of_subset_of_ncard_le hsub (by rw [hB'.ncard_eq_rank, hcard_i i]) hB'.finite) ▸
      hB'
  refine ⟨B, fun i ↦ ?_, by simpa using hBcov, hBdisj⟩
  exact (M.isBase_restrict_iff hDBS.subset_ground).mp (hBbase i)

/-- **Proposition (`prop:dbs-contraction`, `main.tex:286-296`)**: if `V'` is a `ρ`-DBS (`ρ > 0`)
in a finite matroid `M` and `A ⊆ M.E` does not span `V'`, then there exists `V'' ⊆ V'` that is a
`ρ`-DBS in `M / A` with `rank_{M/A}(V'') = rank_{M/A}(V' \ A)`. -/
theorem exists_dbs_contract (M : Matroid α) [M.Finite] {ρ : ℕ} (hρ : 0 < ρ)
    {V' A : Set α} (hV' : IsDBS M ρ V') (hnotspan : ¬ V' ⊆ M.closure A) :
    ∃ V'' ⊆ V', IsDBS (M ／ A) ρ V'' ∧ (M ／ A).rk V'' = (M ／ A).rk (V' \ A) := by
  classical
  have : (M ／ A).Finite := ⟨M.ground_finite.subset (M.contract_ground_subset_ground A)⟩
  obtain ⟨B, hBbasis, hBcov, hBdisj⟩ := hV'.exists_partition_isBasis hρ
  have hspan_i : ∀ i : Fin ρ, V' \ A ⊆ (M ／ A).closure (B i \ A) := fun i ↦ by
    rw [Matroid.contract_closure_eq]
    intro x hx
    refine ⟨?_, hx.2⟩
    have hxcl : x ∈ M.closure (B i) := (hBbasis i).subset_closure hx.1
    have hsub : B i ⊆ (B i \ A) ∪ A := by
      intro y hy
      by_cases hyA : y ∈ A
      · exact Or.inr hyA
      · exact Or.inl ⟨hy, hyA⟩
    exact M.closure_subset_closure hsub hxcl
  have hrk_i : ∀ i : Fin ρ, (M ／ A).rk (B i \ A) = (M ／ A).rk (V' \ A) := fun i ↦ by
    apply le_antisymm
    · exact (M ／ A).rk_mono (Set.sdiff_subset_sdiff_left (hBbasis i).subset)
    · calc (M ／ A).rk (V' \ A)
          ≤ (M ／ A).rk ((M ／ A).closure (B i \ A)) := (M ／ A).rk_mono (hspan_i i)
        _ = (M ／ A).rk (B i \ A) := (M ／ A).rk_closure_eq (B i \ A)
  have hex_i : ∀ i : Fin ρ,
      ∃ B' : Set α, (M ／ A).IsBasis B' (B i \ A) ∧ B' ⊆ B i \ A ∧
        B'.ncard = (M ／ A).rk (V' \ A) := fun i ↦ by
    have hsubE : B i \ A ⊆ (M ／ A).E := by
      rw [Matroid.contract_ground]
      exact Set.sdiff_subset_sdiff_left ((hBbasis i).subset.trans hV'.subset_ground)
    obtain ⟨B', hB'⟩ := (M ／ A).exists_isBasis (B i \ A) hsubE
    exact ⟨B', hB', hB'.subset, by rw [← hB'.rk_eq_ncard, hrk_i i]⟩
  choose B' hB'basis hB'sub hB'card using hex_i
  let V'' : Set α := ⋃ i, B' i
  have hB'disj : Pairwise (Disjoint on B') := fun i j hij ↦
    (hBdisj hij).mono ((hB'sub i).trans Set.sdiff_subset) ((hB'sub j).trans Set.sdiff_subset)
  have hV''sub_sdiff : V'' ⊆ V' \ A :=
    Set.iUnion_subset fun i ↦ (hB'sub i).trans (Set.sdiff_subset_sdiff_left (hBbasis i).subset)
  have hV''sub : V'' ⊆ V' := hV''sub_sdiff.trans Set.sdiff_subset
  have hV''E : V'' ⊆ (M ／ A).E := by
    rw [Matroid.contract_ground]
    exact hV''sub_sdiff.trans (Set.sdiff_subset_sdiff_left hV'.subset_ground)
  have hV''rk : (M ／ A).rk V'' = (M ／ A).rk (V' \ A) := by
    apply le_antisymm
    · exact (M ／ A).rk_mono hV''sub_sdiff
    · let i0 : Fin ρ := ⟨0, hρ⟩
      calc (M ／ A).rk (V' \ A) = (B' i0).ncard := (hB'card i0).symm
        _ = (M ／ A).rk (B' i0) := (hB'basis i0).indep.rk_eq_ncard.symm
        _ ≤ (M ／ A).rk V'' := (M ／ A).rk_mono (Set.subset_iUnion B' i0)
  have hrk_pos : 0 < (M ／ A).rk (V' \ A) := by
    obtain ⟨x, hxV', hxcl⟩ := Set.not_subset.mp hnotspan
    have hxE : x ∈ M.E := hV'.subset_ground hxV'
    have hxA : x ∉ A := fun hxA ↦ hxcl (M.mem_closure_of_mem' hxA hxE)
    have hxnloop : (M ／ A).IsNonloop x := by
      rw [Matroid.contract_isNonloop_iff]
      exact ⟨hxE, hxcl⟩
    have h1 : (M ／ A).rk {x} = 1 := by
      rw [hxnloop.indep.rk_eq_ncard, Set.ncard_singleton]
    have hxsub : ({x} : Set α) ⊆ V' \ A := Set.singleton_subset_iff.mpr ⟨hxV', hxA⟩
    calc 0 < 1 := Nat.one_pos
      _ = (M ／ A).rk {x} := h1.symm
      _ ≤ (M ／ A).rk (V' \ A) := (M ／ A).rk_mono hxsub
  have hV''card : V''.ncard = ρ * (M ／ A).rk V'' := by
    rw [Set.ncard_iUnion_of_finite (fun i ↦ (hB'basis i).indep.finite) hB'disj,
      finsum_eq_sum_of_fintype]
    simp [hB'card, hV''rk]
  have hV''ne : V''.Nonempty := by
    have hpos : 0 < V''.ncard := by
      rw [hV''card, hV''rk]
      exact Nat.mul_pos hρ hrk_pos
    exact (Set.ncard_pos ((M ／ A).ground_finite.subset hV''E)).mp hpos
  have hdens : density (M ／ A) V'' = (ρ : ℝ≥0∞) :=
    (density_eq_natCast_iff ((M ／ A).ground_finite.subset hV''E) hρ).mpr
      ⟨hV''ne, hV''rk ▸ hrk_pos, hV''card⟩
  have hDBS'' : IsDBS (M ／ A) ρ V'' :=
    (isDBS_iff_exists_partition_indep (M ／ A) hV''E hdens).mpr
      ⟨B', fun i ↦ (hB'basis i).indep, rfl, hB'disj⟩
  exact ⟨V'', hV''sub, hDBS'', hV''rk⟩

end PartitionAndDBS

section DensityProperties

variable {α : Type*}

/-- **Proposition (`prop:subset_increased_rho`, `main.tex:302-311`)**: if `A ⊆ B` and
`U ⊆ M.E \ B`, then `density (M / A) U ≤ density (M / B) U`. This strengthens the paper statement
by also covering infinite density in `ℝ≥0∞`. -/
theorem density_contract_mono (M : Matroid α) [M.Finite] {A B U : Set α}
    (hAB : A ⊆ B) (hU : U ⊆ M.E \ B) :
    density (M ／ A) U ≤ density (M ／ B) U := by
  have : (M ／ A).Finite := ⟨M.ground_finite.subset (M.contract_ground_subset_ground A)⟩
  have : (M ／ B).Finite := ⟨M.ground_finite.subset (M.contract_ground_subset_ground B)⟩
  have hrk : (M ／ B).rk U ≤ (M ／ A).rk U := by
    have hUE : U ⊆ (M ／ B).E := by simpa [Matroid.contract_ground] using hU
    obtain ⟨I, hI⟩ := (M ／ B).exists_isBasis U hUE
    have hBA : A ∪ (B \ A) = B := Set.union_sdiff_cancel hAB
    have hI' : ((M ／ A) ／ (B \ A)).Indep I := by
      rw [Matroid.contract_contract, hBA]
      exact hI.indep
    have hIA : (M ／ A).Indep I := hI'.of_contract
    calc (M ／ B).rk U = I.ncard := hI.rk_eq_ncard
      _ = (M ／ A).rk I := hIA.rk_eq_ncard.symm
      _ ≤ (M ／ A).rk U := (M ／ A).rk_mono hI.subset
  exact density_le_of_rk_le hrk

/-- **Counterexample to literal `prop:add-one-densest` (`main.tex:315-317`) without a nonloop
hypothesis on `v`**: on `Fin 2`, take `M` with ground set `Set.univ` where `0` is a nonloop and
`1` is a loop, `ρ = 2`, and `V' = {0}`. Every subset of `V'` has density `< 2`, yet `1 ∈ M.E \ V'`
and `{1} ⊆ insert 1 V'` has density `⊤ > 2`. -/
theorem add_one_densest_counterexample_loop :
    ∃ (M : Matroid (Fin 2)) (_ : M.Finite) (ρ : ℕ) (V' : Set (Fin 2)) (v : Fin 2),
      0 < ρ ∧ V' ⊆ M.E ∧ V'.Nonempty ∧ v ∈ M.E \ V' ∧
        (∀ U ⊆ V', density M U < (ρ : ℝ≥0∞)) ∧
        ∃ U ⊆ insert v V', (ρ : ℝ≥0∞) < density M U := by
  let M : Matroid (Fin 2) := (Matroid.freeOn ({(0 : Fin 2)} : Set (Fin 2))) ↾ Set.univ
  have hMfin : M.Finite := ⟨Set.finite_univ⟩
  refine ⟨M, hMfin, 2, {(0 : Fin 2)}, 1, by omega, Set.subset_univ _, Set.singleton_nonempty 0,
    ⟨Set.mem_univ 1, by simp⟩, ?_, {(1 : Fin 2)}, by simp, ?_⟩
  · intro U hU
    rcases Set.subset_singleton_iff_eq.mp hU with rfl | rfl
    · simp [density_empty]
    · have h0nl : M.IsNonloop (0 : Fin 2) := by
        rw [Matroid.isNonloop_iff]
        simp [M]
      rw [density_singleton_of_isNonloop h0nl]
      norm_num
  · have hrk1 : M.rk {(1 : Fin 2)} = 0 := by
      have hsub : ({(1 : Fin 2)} : Set (Fin 2)) ∩ {(0 : Fin 2)} = ∅ := by
        ext x; fin_cases x <;> simp
      have h1 : M.rk {(1 : Fin 2)} =
          (Matroid.freeOn ({(0 : Fin 2)} : Set (Fin 2))).rk {(1 : Fin 2)} := by
        simp [M, Matroid.restrict_rk_eq']
      rw [h1, ← Matroid.rk_inter_ground, Matroid.freeOn_ground, hsub, Matroid.rk_empty]
    rw [density_eq_top_of_rk_eq_zero (Set.finite_singleton 1) (Set.singleton_nonempty 1) hrk1]
    exact ENNReal.natCast_lt_top 2

/-- **Repaired Proposition (`prop:add-one-densest`, `main.tex:315-317`)**: if `ρ > 0`, every subset
of `V' ⊆ M.E` has density strictly less than `ρ`, and `v` is a **nonloop** of `M`, then every subset
of `insert v V'` has density at most `ρ`. -/
theorem density_insert_le_of_lt (M : Matroid α) [M.Finite] {ρ : ℕ} (hρ : 0 < ρ)
    {V' : Set α} (hV' : V' ⊆ M.E) (hlt : ∀ U ⊆ V', density M U < (ρ : ℝ≥0∞))
    {v : α} (hv : M.IsNonloop v) :
    ∀ U ⊆ insert v V', density M U ≤ (ρ : ℝ≥0∞) := by
  intro U hU
  have hUfin : U.Finite := M.ground_finite.subset (hU.trans (Set.insert_subset hv.mem_ground hV'))
  by_cases hvU : v ∈ U
  · let U' : Set α := U \ {v}
    have hU'sub : U' ⊆ V' := by
      intro x hx
      rcases hU hx.1 with rfl | hxV'
      · exact absurd rfl hx.2
      · exact hxV'
    have hU'fin : U'.Finite := hUfin.subset Set.sdiff_subset
    rw [density_le_natCast_iff hUfin ρ]
    by_cases hU'emp : U' = ∅
    · have hUeq : U = {v} := by
        ext x
        constructor
        · intro hx
          by_contra hxv
          have hxU' : x ∈ U' := ⟨hx, hxv⟩
          rw [hU'emp] at hxU'
          exact hxU'
        · intro hx
          rwa [Set.mem_singleton_iff.mp hx]
      rw [hUeq, Set.ncard_singleton, hv.indep.rk_eq_ncard, Set.ncard_singleton, mul_one]
      exact hρ
    · have hlt' := (density_lt_natCast_iff hU'fin hρ).mp (hlt U' hU'sub)
      rcases hlt' with h0 | ⟨_, hcard⟩
      · exact absurd h0 hU'emp
      · have hUeq : insert v U' = U := by
          ext x
          by_cases hxv : x = v
          · subst hxv; simp [hvU]
          · simp [U', hxv]
        have hvU' : v ∉ U' := by simp [U']
        have hncard : U.ncard = U'.ncard + 1 := by
          rw [← hUeq, Set.ncard_insert_of_notMem hvU' hU'fin]
        have hrk : M.rk U' ≤ M.rk U := M.rk_mono Set.sdiff_subset
        calc U.ncard = U'.ncard + 1 := hncard
          _ ≤ ρ * M.rk U' := hcard
          _ ≤ ρ * M.rk U := Nat.mul_le_mul_left ρ hrk
  · have hUV' : U ⊆ V' := fun x hx ↦ (hU hx).resolve_left fun hxv ↦ hvU (hxv ▸ hx)
    exact (hlt U hUV').le

/-- **Proposition (`prop:largerdensity`, `main.tex:325-333`)**: if `B ⊆ V' ⊆ M.E` attains the
maximum density `ρ* < ⊤` among subsets of `V'`, then for every proper subset `A ⊂ B`,
`density (M / A) (B \ A) ≥ density M B`. -/
theorem density_contract_ge_of_max_density (M : Matroid α) [M.Finite] {V' B A : Set α}
    (hV' : V' ⊆ M.E) (hBV' : B ⊆ V') (hfin_dens : density M B < ⊤)
    (hmax : ∀ U ⊆ V', density M U ≤ density M B) (hAB : A ⊂ B) :
    density M B ≤ density (M ／ A) (B \ A) := by
  have : (M ／ A).Finite := ⟨M.ground_finite.subset (M.contract_ground_subset_ground A)⟩
  set ρstar : ℝ≥0∞ := density M B
  have hBfin : B.Finite := M.ground_finite.subset (hBV'.trans hV')
  have hAfin : A.Finite := hBfin.subset hAB.1
  have hBAfin : (B \ A).Finite := hBfin.subset Set.sdiff_subset
  have hBAne : (B \ A).Nonempty := Set.nonempty_of_ssubset hAB
  by_cases hρ0 : ρstar = 0
  · simp [hρ0]
  · have hρpos : 0 < ρstar := pos_iff_ne_zero.mpr hρ0
    have hρtop : ρstar ≠ ⊤ := hfin_dens.ne
    have hBne : B.Nonempty := Set.nonempty_of_ssubset hAB |>.mono Set.sdiff_subset
    have hBrk : 0 < M.rk B :=
      ((density_lt_top_iff hBfin).mp hfin_dens).resolve_left hBne.ne_empty
    have hBmul : ρstar * (M.rk B : ℝ≥0∞) = (B.ncard : ℝ≥0∞) :=
      density_mul_rk_eq_ncard hBrk
    have hAmul : (A.ncard : ℝ≥0∞) ≤ ρstar * (M.rk A : ℝ≥0∞) :=
      mul_le_of_density_le hAfin hρtop (hmax A (hAB.1.trans hBV'))
    have hcard_add : (B.ncard : ℝ≥0∞) = (A.ncard : ℝ≥0∞) + ((B \ A).ncard : ℝ≥0∞) := by
      rw [← Nat.cast_add, add_comm, Set.ncard_sdiff_add_ncard_of_subset hAB.1 hBfin]
    have hrk_add : (M.rk B : ℝ≥0∞) = (M.rk A : ℝ≥0∞) + ((M ／ A).rk (B \ A) : ℝ≥0∞) := by
      rw [← Nat.cast_add, add_comm, rk_contract_sdiff_add_rk M hAB.1]
    have hsum :
        ρstar * (M.rk A : ℝ≥0∞) + ρstar * ((M ／ A).rk (B \ A) : ℝ≥0∞) ≤
          ρstar * (M.rk A : ℝ≥0∞) + ((B \ A).ncard : ℝ≥0∞) := by
      calc ρstar * (M.rk A : ℝ≥0∞) + ρstar * ((M ／ A).rk (B \ A) : ℝ≥0∞)
          = ρstar * ((M.rk A : ℝ≥0∞) + ((M ／ A).rk (B \ A) : ℝ≥0∞)) := (mul_add _ _ _).symm
        _ = ρstar * (M.rk B : ℝ≥0∞) := by rw [hrk_add]
        _ = (B.ncard : ℝ≥0∞) := hBmul
        _ = (A.ncard : ℝ≥0∞) + ((B \ A).ncard : ℝ≥0∞) := hcard_add
        _ ≤ ρstar * (M.rk A : ℝ≥0∞) + ((B \ A).ncard : ℝ≥0∞) := add_le_add_left hAmul _
    have hcancel : ρstar * ((M ／ A).rk (B \ A) : ℝ≥0∞) ≤ ((B \ A).ncard : ℝ≥0∞) :=
      (ENNReal.add_le_add_iff_left (ENNReal.mul_ne_top hρtop (ENNReal.natCast_ne_top _))).mp hsum
    exact (le_density_iff hBAfin hρpos).mpr ⟨hBAne, hcancel⟩

/-- **Proposition (`prop:unique-densest`, `main.tex:337-348`)**: if `ρ* < ⊤` is the maximum density
over subsets of `V' ⊆ M.E`, then the union of any two subsets of `V'` achieving density `ρ*` also
achieves density `ρ*`. -/
theorem density_union_eq_of_max_density (M : Matroid α) [M.Finite] {V' W₁ W₂ : Set α}
    (hV' : V' ⊆ M.E) {ρstar : ℝ≥0∞} (hfin : ρstar < ⊤)
    (hmax : ∀ U ⊆ V', density M U ≤ ρstar) (hW₁ : W₁ ⊆ V') (hW₂ : W₂ ⊆ V')
    (hd₁ : density M W₁ = ρstar) (hd₂ : density M W₂ = ρstar) :
    density M (W₁ ∪ W₂) = ρstar := by
  have : (M ／ W₂).Finite := ⟨M.ground_finite.subset (M.contract_ground_subset_ground W₂)⟩
  apply le_antisymm (hmax (W₁ ∪ W₂) (Set.union_subset hW₁ hW₂))
  by_cases hsub : W₁ ⊆ W₂
  · rw [Set.union_eq_self_of_subset_left hsub, hd₂]
  · have hsdiff_ne : (W₁ \ W₂).Nonempty := Set.sdiff_nonempty.mpr hsub
    have hssub : W₁ ∩ W₂ ⊂ W₁ := by
      refine ⟨Set.inter_subset_left, ?_⟩
      intro h
      exact hsub (h.trans Set.inter_subset_right)
    have hstep1 : ρstar ≤ density (M ／ (W₁ ∩ W₂)) (W₁ \ (W₁ ∩ W₂)) := by
      rw [← hd₁]
      exact density_contract_ge_of_max_density M hV' hW₁ (hd₁ ▸ hfin)
        (fun U hU ↦ hd₁ ▸ hmax U hU) hssub
    have hdiff_eq : W₁ \ (W₁ ∩ W₂) = W₁ \ W₂ := by
      ext x; simp
    rw [hdiff_eq] at hstep1
    have hstep2 : density (M ／ (W₁ ∩ W₂)) (W₁ \ W₂) ≤ density (M ／ W₂) (W₁ \ W₂) :=
      density_contract_mono M Set.inter_subset_right
        (fun x hx ↦ ⟨hV' (hW₁ hx.1), hx.2⟩)
    have hge : ρstar ≤ density (M ／ W₂) (W₁ \ W₂) := hstep1.trans hstep2
    by_cases hρ0 : ρstar = 0
    · simp [hρ0]
    · have hρpos : 0 < ρstar := pos_iff_ne_zero.mpr hρ0
      have hW₁fin : W₁.Finite := M.ground_finite.subset (hW₁.trans hV')
      have hW₂fin : W₂.Finite := M.ground_finite.subset (hW₂.trans hV')
      have hsdiff_fin : (W₁ \ W₂).Finite := hW₁fin.subset Set.sdiff_subset
      have hmul1 : ρstar * ((M ／ W₂).rk (W₁ \ W₂) : ℝ≥0∞) ≤ ((W₁ \ W₂).ncard : ℝ≥0∞) :=
        ((le_density_iff hsdiff_fin hρpos).mp hge).2
      have hmul2 : ρstar * (M.rk W₂ : ℝ≥0∞) ≤ (W₂.ncard : ℝ≥0∞) :=
        ((le_density_iff hW₂fin hρpos).mp hd₂.ge).2
      have hcard_union : ((W₁ ∪ W₂).ncard : ℝ≥0∞) =
          ((W₁ \ W₂).ncard : ℝ≥0∞) + (W₂.ncard : ℝ≥0∞) := by
        rw [← Nat.cast_add, ← Set.ncard_union_eq Set.disjoint_sdiff_left hsdiff_fin hW₂fin,
          Set.sdiff_union_self]
      have hrk_union : (M.rk (W₁ ∪ W₂) : ℝ≥0∞) =
          ((M ／ W₂).rk (W₁ \ W₂) : ℝ≥0∞) + (M.rk W₂ : ℝ≥0∞) := by
        rw [← Nat.cast_add, M.contract_rk_add_rk_eq W₂ (W₁ \ W₂), Set.sdiff_union_self]
      have hmul_union : ρstar * (M.rk (W₁ ∪ W₂) : ℝ≥0∞) ≤ ((W₁ ∪ W₂).ncard : ℝ≥0∞) := by
        rw [hrk_union, mul_add, hcard_union]
        exact add_le_add hmul1 hmul2
      exact (le_density_iff (hW₁fin.union hW₂fin) hρpos).mpr
        ⟨hsdiff_ne.mono (Set.sdiff_subset.trans Set.subset_union_left), hmul_union⟩

/-- Auxiliary union closure for density `⊤` (sets of rank `0`): the union of two nonempty sets of
density `⊤` also has density `⊤`. -/
theorem density_union_eq_top (M : Matroid α) [M.Finite] {W₁ W₂ : Set α}
    (hW₁fin : W₁.Finite) (hW₂fin : W₂.Finite)
    (hd₁ : density M W₁ = ⊤) (hd₂ : density M W₂ = ⊤) :
    density M (W₁ ∪ W₂) = ⊤ := by
  obtain ⟨hne₁, hrk₁⟩ := (density_eq_top_iff hW₁fin).mp hd₁
  obtain ⟨_, hrk₂⟩ := (density_eq_top_iff hW₂fin).mp hd₂
  have hsubmod := M.rk_submod W₁ W₂
  have hrkU : M.rk (W₁ ∪ W₂) = 0 := by omega
  exact density_eq_top_of_rk_eq_zero (hW₁fin.union hW₂fin) (hne₁.mono Set.subset_union_left) hrkU

/-- **Proposition (`prop:non-increasing`, `main.tex:350-358`)**: if `V' ⊆ M.E` is nonempty and `A`
is a maximum-cardinality densest subset of `V'`, then every `B ⊆ V' \ A` satisfies
`density (M / A) B < density M A`. -/
theorem density_contract_lt_of_largest_densest (M : Matroid α) [M.Finite] {V' A B : Set α}
    (hV' : V' ⊆ M.E) (hne : V'.Nonempty) (hAV' : A ⊆ V')
    (hmax : ∀ U ⊆ V', density M U ≤ density M A)
    (hlargest : ∀ U ⊆ V', density M U = density M A → U.ncard ≤ A.ncard)
    (hB : B ⊆ V' \ A) :
    density (M ／ A) B < density M A := by
  have : (M ／ A).Finite := ⟨M.ground_finite.subset (M.contract_ground_subset_ground A)⟩
  have hV'fin : V'.Finite := M.ground_finite.subset hV'
  have hAfin : A.Finite := hV'fin.subset hAV'
  have hBfin : B.Finite := hV'fin.subset (hB.trans Set.sdiff_subset)
  have h1le : (1 : ℝ≥0∞) ≤ density M A :=
    (one_le_density_of_nonempty hV'fin hne).trans (hmax V' Set.Subset.rfl)
  have hρpos : 0 < density M A := lt_of_lt_of_le zero_lt_one h1le
  by_cases hBemp : B = ∅
  · rwa [hBemp, density_empty]
  · have hBne : B.Nonempty := Set.nonempty_iff_ne_empty.mpr hBemp
    have hdisj : Disjoint A B := Set.disjoint_left.mpr fun x hxA hxB ↦ (hB hxB).2 hxA
    have hABsub : A ∪ B ⊆ V' := Set.union_subset hAV' (hB.trans Set.sdiff_subset)
    have hcard_lt : A.ncard < (A ∪ B).ncard := by
      rw [Set.ncard_union_eq hdisj hAfin hBfin]
      have hpos : 0 < B.ncard := (Set.ncard_pos hBfin).mpr hBne
      omega
    by_contra hnotlt
    push Not at hnotlt
    have hAB_ge : density M A ≤ density M (A ∪ B) := by
      by_cases htop : density M A = ⊤
      · have hBtop : density (M ／ A) B = ⊤ := top_unique (htop ▸ hnotlt)
        have hArk : M.rk A = 0 := ((density_eq_top_iff hAfin).mp htop).2
        have hBrk : (M ／ A).rk B = 0 := ((density_eq_top_iff hBfin).mp hBtop).2
        have hABrk : M.rk (A ∪ B) = 0 := by
          have h := M.contract_rk_add_rk_eq A B
          rw [Set.union_comm] at h
          omega
        rw [htop, density_eq_top_of_rk_eq_zero (hAfin.union hBfin)
          (hBne.mono Set.subset_union_right) hABrk]
      · have hmulA : density M A * (M.rk A : ℝ≥0∞) ≤ (A.ncard : ℝ≥0∞) :=
          ((le_density_iff hAfin hρpos).mp le_rfl).2
        have hmulB : density M A * ((M ／ A).rk B : ℝ≥0∞) ≤ (B.ncard : ℝ≥0∞) :=
          ((le_density_iff hBfin hρpos).mp hnotlt).2
        have hcard_eq : ((A ∪ B).ncard : ℝ≥0∞) = (A.ncard : ℝ≥0∞) + (B.ncard : ℝ≥0∞) := by
          rw [← Nat.cast_add, Set.ncard_union_eq hdisj hAfin hBfin]
        have hrk_eq : (M.rk (A ∪ B) : ℝ≥0∞) = (M.rk A : ℝ≥0∞) + ((M ／ A).rk B : ℝ≥0∞) := by
          rw [← Nat.cast_add, add_comm, Set.union_comm A B, M.contract_rk_add_rk_eq A B]
        refine (le_density_iff (hAfin.union hBfin) hρpos).mpr
          ⟨hBne.mono Set.subset_union_right, ?_⟩
        rw [hrk_eq, mul_add, hcard_eq]
        exact add_le_add hmulA hmulB
    have hAB_eq : density M (A ∪ B) = density M A := le_antisymm (hmax (A ∪ B) hABsub) hAB_ge
    exact not_le_of_gt hcard_lt (hlargest (A ∪ B) hABsub hAB_eq)

end DensityProperties

section LargestDensestSubset

variable {α : Type*}

/-- The maximum density `max_{U ⊆ V'} ρ_M(U)` over subsets of a finite set `V'`. -/
noncomputable def maxDensity (M : Matroid α) (V' : Finset α) : ℝ≥0∞ :=
  V'.powerset.sup fun U ↦ density M (U : Set α)

/-- Every subset of `V'` has density at most `maxDensity M V'`. -/
theorem density_le_maxDensity (M : Matroid α) {V' U : Finset α} (hU : U ⊆ V') :
    density M (U : Set α) ≤ maxDensity M V' :=
  Finset.le_sup (f := fun S : Finset α ↦ density M (S : Set α)) (Finset.mem_powerset.mpr hU)

/-- Every set-level subset `U ⊆ (V' : Set α)` has density at most `maxDensity M V'`. -/
theorem density_set_le_maxDensity (M : Matroid α) {V' : Finset α} {U : Set α}
    (hU : U ⊆ (V' : Set α)) :
    density M U ≤ maxDensity M V' := by
  classical
  have hUfin : U.Finite := V'.finite_toSet.subset hU
  have hsub : hUfin.toFinset ⊆ V' := fun x hx ↦ hU (hUfin.mem_toFinset.mp hx)
  simpa [hUfin.coe_toFinset] using density_le_maxDensity M hsub

/-- `maxDensity M V' ≤ r` iff every subset `U ⊆ V'` has `density M U ≤ r`. -/
theorem maxDensity_le_iff (M : Matroid α) {V' : Finset α} {r : ℝ≥0∞} :
    maxDensity M V' ≤ r ↔ ∀ U ⊆ V', density M (U : Set α) ≤ r := by
  simp [maxDensity]

/-- There exists a subset `U ⊆ V'` attaining `maxDensity M V'`. -/
theorem exists_subset_density_eq_maxDensity (M : Matroid α) (V' : Finset α) :
    ∃ U ⊆ V', density M (U : Set α) = maxDensity M V' := by
  have hne : V'.powerset.Nonempty := ⟨∅, Finset.mem_powerset.mpr (Finset.empty_subset V')⟩
  obtain ⟨U, hUmem, hUmax⟩ :=
    Finset.exists_mem_eq_sup V'.powerset hne (fun S : Finset α ↦ density M (S : Set α))
  exact ⟨U, Finset.mem_powerset.mp hUmem, hUmax.symm⟩

/-- The canonical largest densest subset of `V'`: the union of all subsets of `V'` achieving
`maxDensity M V'`. By `prop:unique-densest`, this union itself achieves `maxDensity M V'` and
uniquely maximizes cardinality among densest subsets (`main.tex:335-348`). -/
noncomputable def largestDensestSubset [DecidableEq α] (M : Matroid α) (V' : Finset α) :
    Finset α := by
  classical
  exact (V'.powerset.filter fun (U : Finset α) ↦ density M (U : Set α) = maxDensity M V').biUnion id

/-- `largestDensestSubset M V'` is a subset of `V'`. -/
theorem largestDensestSubset_subset [DecidableEq α] (M : Matroid α) (V' : Finset α) :
    largestDensestSubset M V' ⊆ V' := by
  classical
  intro x hx
  simp only [largestDensestSubset, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_powerset,
    id_eq] at hx
  obtain ⟨U, ⟨hUV', _⟩, hxU⟩ := hx
  exact hUV' hxU

/-- Every densest subset `U ⊆ V'` is contained in `largestDensestSubset M V'`. -/
theorem subset_largestDensestSubset_of_density_eq [DecidableEq α] (M : Matroid α)
    {V' U : Finset α} (hUV' : U ⊆ V') (hd : density M (U : Set α) = maxDensity M V') :
    U ⊆ largestDensestSubset M V' := by
  classical
  intro x hx
  simp only [largestDensestSubset, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_powerset,
    id_eq]
  exact ⟨U, ⟨hUV', hd⟩, hx⟩

/-- `largestDensestSubset M V'` attains `maxDensity M V'`. -/
theorem density_largestDensestSubset [DecidableEq α] (M : Matroid α) [M.Finite]
    {V' : Finset α} (hV' : (V' : Set α) ⊆ M.E) :
    density M (largestDensestSubset M V' : Set α) = maxDensity M V' := by
  classical
  let F : Finset (Finset α) :=
    V'.powerset.filter fun (U : Finset α) ↦ density M (U : Set α) = maxDensity M V'
  have hFne : F.Nonempty := by
    obtain ⟨U, hUV', hd⟩ := exists_subset_density_eq_maxDensity M V'
    exact ⟨U, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hUV', hd⟩⟩
  have hmain : ∀ G : Finset (Finset α), G.Nonempty → G ⊆ F →
      density M ((G.biUnion id : Finset α) : Set α) = maxDensity M V' := by
    intro G
    induction G using Finset.induction with
    | empty => intro hne; exact absurd hne Finset.not_nonempty_empty
    | @insert A s hAs ih =>
      intro _ hsub
      have hAF : A ∈ F := hsub (Finset.mem_insert_self A s)
      have hAV' : A ⊆ V' := Finset.mem_powerset.mp (Finset.mem_filter.mp hAF).1
      have hAd : density M (A : Set α) = maxDensity M V' := (Finset.mem_filter.mp hAF).2
      by_cases hs : s = ∅
      · subst hs
        simpa using hAd
      · have hsne : s.Nonempty := Finset.nonempty_iff_ne_empty.mpr hs
        have hssub : s ⊆ F := fun U hU ↦ hsub (Finset.mem_insert_of_mem hU)
        have hsd : density M ((s.biUnion id : Finset α) : Set α) = maxDensity M V' :=
          ih hsne hssub
        have hsubU : (s.biUnion id : Finset α) ⊆ V' := by
          intro x hx
          obtain ⟨U, hUs, hxU⟩ := Finset.mem_biUnion.mp hx
          exact Finset.mem_powerset.mp (Finset.mem_filter.mp (hssub hUs)).1 hxU
        have hcoe : (((insert A s).biUnion id : Finset α) : Set α) =
            (A : Set α) ∪ ((s.biUnion id : Finset α) : Set α) := by
          simp [Finset.biUnion_insert, Finset.coe_union]
        rw [hcoe]
        by_cases htop : maxDensity M V' = ⊤
        · rw [htop] at hAd hsd ⊢
          exact density_union_eq_top M A.finite_toSet (s.biUnion id).finite_toSet hAd hsd
        · exact density_union_eq_of_max_density M hV' (lt_top_iff_ne_top.mpr htop)
            (fun U hU ↦ density_set_le_maxDensity M hU)
            (Finset.coe_subset.mpr hAV') (Finset.coe_subset.mpr hsubU) hAd hsd
  exact hmain F hFne Finset.Subset.rfl

/-- Every set-level densest subset `U ⊆ V'` has cardinality at most
`(largestDensestSubset M V').card`. -/
theorem ncard_le_largestDensestSubset [DecidableEq α] (M : Matroid α)
    {V' : Finset α} {U : Set α} (hUV' : U ⊆ (V' : Set α))
    (hd : density M U = maxDensity M V') :
    U.ncard ≤ (largestDensestSubset M V' : Set α).ncard := by
  classical
  have hUfin : U.Finite := V'.finite_toSet.subset hUV'
  have hsub : hUfin.toFinset ⊆ V' := fun x hx ↦ hUV' (hUfin.mem_toFinset.mp hx)
  have hd' : density M (hUfin.toFinset : Set α) = maxDensity M V' := by
    simpa [hUfin.coe_toFinset] using hd
  have hsubL := subset_largestDensestSubset_of_density_eq M hsub hd'
  rw [← hUfin.coe_toFinset]
  exact Set.ncard_le_ncard (Finset.coe_subset.mpr hsubL) (largestDensestSubset M V').finite_toSet

/-- Uniqueness of the largest densest subset: any densest subset of `V'` with maximum cardinality
equals `largestDensestSubset M V'`. -/
theorem eq_largestDensestSubset_of_largest [DecidableEq α] (M : Matroid α) [M.Finite]
    {V' X : Finset α} (hV' : (V' : Set α) ⊆ M.E) (hXV' : X ⊆ V')
    (hXd : density M (X : Set α) = maxDensity M V')
    (hlargest : ∀ U ⊆ V', density M (U : Set α) = maxDensity M V' → U.card ≤ X.card) :
    X = largestDensestSubset M V' := by
  have hsub := subset_largestDensestSubset_of_density_eq M hXV' hXd
  have hle := hlargest (largestDensestSubset M V') (largestDensestSubset_subset M V')
    (density_largestDensestSubset M hV')
  exact Finset.eq_of_subset_of_card_le hsub hle

end LargestDensestSubset

end Papers.arxiv_2308_06520
