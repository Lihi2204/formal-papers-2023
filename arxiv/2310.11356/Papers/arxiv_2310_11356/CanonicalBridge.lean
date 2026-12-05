module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Karam, "The interplay between
   bounded ranks of tensors arising from partitions", arXiv:2310.11356,
   https://arxiv.org/abs/2310.11356v1, DOI: https://doi.org/10.1112/mtk.12277. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Additive.TensorPartitionRank
public import PaperLib.Combinatorics.Additive.PartitionRank.Defs
public import PaperLib.Combinatorics.Additive.SliceRank.Basic
public import Papers.arxiv_2310_11356.MainTheorems
public import Papers.arxiv_2310_11356.OnePartitionBoundedness

/-!
# Canonical Carrier Bridge for Partition-Induced Tensor Ranks

This module bridges the `Finset.univ`-indexed tensor rank definitions and main results of
`Papers.arxiv_2310_11356` (`arXiv:2310.11356v1`) directly to the canonical `PaperLib` carriers
`Combinatorics.partitionRank`, `Combinatorics.sliceRank`
(`PaperLib.Combinatorics.SliceRank.Basic`), `Function.partitionRank`,
`Function.modeFlatteningRank` (`PaperLib.Combinatorics.PartitionRank.Defs`), and
`TensorRank.tensorRank` (`PaperLib.Combinatorics.Additive.TensorPartitionRank`), under standard
Lean axioms.

## Main declarations

- **Carrier conversions**: `toUnivTensor`, `ofUnivTensor`, `ofUnivTensor_deltaPart_apply`.
- **Rank bridges**: `hasPartRankOne_univ_iff`, `hasRRankLe_univ_iff`,
  `rRank_univ_eq_combinatorics_partitionRank`, `tensorRank_univ_eq_tensorRank`,
  `sliceRank_univ_eq_combinatorics_sliceRank`, `partitionRank_univ_eq_combinatorics_partitionRank`,
  `partitionRank_univ_eq_function_partitionRank`,
  `partitionRank_univ_eq_function_partitionRank_general`,
  `flatteningRank_univ_eq_modeFlatteningRank`.
- **Canonical-carrier main results**:
  - `partitionRank_le_rRank_of_top_notMem_canonical` (Section 1.2),
  - `rRank_eq_one_of_top_mem_canonical` (Section 1.2),
  - `rRank_deltaPart_eq_one_of_le_canonical` (Section 1.2),
  - `rRank_deltaId_ge_canonical` (Section 1.2 / Example 3.1),
  - `partitionRank_deltaId_canonical` (Naslund's Lemma 11),
  - `naslund_order4_linear_lower_bound_canonical` (Section 1.2 order-4 linear lower bound),
  - `diagonal_bound_theorem_canonical` (Theorem 1.4),
  - `refinements_do_not_decrease_rank_canonical` (Proposition 1.5),
  - `diagonal_bound_corollary_canonical` (Corollary 1.6),
  - `boundedness_for_two_ranks_canonical` (Theorem 1.9),
  - `main_theorem_part1_canonical`, `main_theorem_part2_canonical`, `main_theorem_canonical`
    (Theorem 1.10),
  - `bounded_tensor_rank_corollary_canonical` (Corollary 1.11),
  - `example1_fragmentation_order3_canonical` (Example 2.1),
  - `example2_flattening_ranks_bound_tensorRank_canonical` (Example 2.2),
  - `example3_fragmentation_order4_canonical` (Example 2.3),
  - `example4_fragmentation_counterexample_canonical` (Example 2.4),
  - `example2_single_partition_lower_bound_canonical` (Example 3.2),
  - `example3_not_contained_part_lower_bound_canonical` (Example 3.3),
  - `one_partition_boundedness_canonical` (Proposition 4.1),
  - `nonvacuity_main_theorem_canonical` (order-4 canonical non-vacuity witness).
-/

namespace Papers.arxiv_2310_11356

open PaperLib

universe u

/-- Convert a dependent tensor on `∀ i : ι, X i` into a `Finset.univ`-indexed `Tensor`. -/
public abbrev toUnivTensor {ι : Type*} [Fintype ι] {X : ι → Type*} {F : Type*}
    (T : (∀ i : ι, X i) → F) : Tensor X F Finset.univ :=
  fun x => T (fun i => x ⟨i, Finset.mem_univ i⟩)

/-- Convert a `Finset.univ`-indexed `Tensor` back into a dependent tensor on `∀ i : ι, X i`. -/
public abbrev ofUnivTensor {ι : Type*} [Fintype ι] {X : ι → Type*} {F : Type*}
    (T : Tensor X F Finset.univ) : (∀ i : ι, X i) → F :=
  fun x => T (fun i => x i.1)

public section

section CarrierBridge

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {X : ι → Type*} {F : Type*}

/-- Pointwise evaluation of `ofUnivTensor (deltaPart F P)` as a product of partwise diagonal
indicators. -/
theorem ofUnivTensor_deltaPart_apply (F : Type*) [CommMonoidWithZero F] {α : Type*} [DecidableEq α]
    (P : Finpartition (Finset.univ : Finset ι)) (x : ι → α) :
    ofUnivTensor (deltaPart F (α := α) P) x =
      ∏ J : P.parts, if ∀ i j : J.1, x i.1 = x j.1 then (1 : F) else 0 := by
  simp only [ofUnivTensor, deltaPart_apply, deltaSet_apply, restrict_apply]

/-- Rank-one relative to a partition `P` of `Finset.univ` agrees with
`Combinatorics.HasPartRankOne`. -/
theorem hasPartRankOne_univ_iff [CommSemiring F]
    (P : Finpartition (Finset.univ : Finset ι)) (T : (∀ i : ι, X i) → F) :
    HasPartRankOne P (toUnivTensor T) ↔ Combinatorics.HasPartRankOne P T := by
  rw [hasPartRankOne_def, Combinatorics.hasPartRankOne_iff]
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨fun J hJ => a ⟨J, hJ⟩, fun x => ?_⟩
    have hx := ha (fun i => x i.1); dsimp only [toUnivTensor] at hx
    rw [hx]; exact Finset.prod_congr rfl fun J _ => congrArg (a J)
      (funext fun j => restrict_apply _ _ _)
  · rintro ⟨a, ha⟩
    refine ⟨fun J => a J.1 J.2, fun x => ?_⟩
    have hx := ha (fun i => x ⟨i, Finset.mem_univ i⟩); dsimp only [toUnivTensor]
    rw [hx]; exact Finset.prod_congr rfl fun J _ => congrArg (a J.1 J.2)
      (funext fun j => by rw [restrict_apply])

/-- Bounded `R`-rank on `Finset.univ` agrees with `Combinatorics.HasPartitionRankLe`. -/
theorem hasRRankLe_univ_iff [CommSemiring F]
    (R : Finset (Finpartition (Finset.univ : Finset ι))) (k : ℕ) (T : (∀ i : ι, X i) → F) :
    HasRRankLe R k (toUnivTensor T) ↔
      Combinatorics.HasPartitionRankLe (R : Set (Finpartition (Finset.univ : Finset ι))) T k := by
  rw [hasRRankLe_def, Combinatorics.hasPartitionRankLe_iff]
  constructor
  · rintro ⟨f, hf, hsum⟩
    choose P hPR hPf using fun r : Fin k => (hasRRankOne_def R (f r)).mp (hf r)
    refine ⟨P, fun r => ofUnivTensor (f r), fun r => Finset.mem_coe.mpr (hPR r),
      fun r => (hasPartRankOne_univ_iff (P r) (ofUnivTensor (f r))).mp (hPf r), fun x => ?_⟩
    simpa only [toUnivTensor, ofUnivTensor, Finset.sum_apply] using congrFun hsum (fun i => x i.1)
  · rintro ⟨P, U, hPR, hPU, hsum⟩
    refine ⟨fun r => toUnivTensor (U r), fun r => (hasRRankOne_def R _).mpr
      ⟨P r, Finset.mem_coe.mp (hPR r), (hasPartRankOne_univ_iff (P r) (U r)).mpr (hPU r)⟩, ?_⟩
    funext x; rw [Finset.sum_apply]; exact hsum (fun i => x ⟨i, Finset.mem_univ i⟩)

/-- The `R`-rank on `Finset.univ` equals `Combinatorics.partitionRank`. -/
theorem rRank_univ_eq_combinatorics_partitionRank [CommSemiring F]
    (R : Finset (Finpartition (Finset.univ : Finset ι))) (T : (∀ i : ι, X i) → F) :
    rRank R (toUnivTensor T) =
      Combinatorics.partitionRank (R : Set (Finpartition (Finset.univ : Finset ι))) T := by
  rw [rRank_def, Combinatorics.partitionRank_def]; congr 1; ext k; exact hasRRankLe_univ_iff R k T

private theorem mem_parts_bot_univ {d : ℕ} (i : Fin d) :
    ({i} : Finset (Fin d)) ∈ (⊥ : Finpartition (Finset.univ : Finset (Fin d))).parts := by
  simp [Finpartition.parts_bot]

private theorem hasPartRankOne_bot_iff_isTensorRankOne [CommSemiring F] {d : ℕ}
    {Y : Fin d → Type*} (T : (∀ i : Fin d, Y i) → F) :
    HasPartRankOne (⊥ : Finpartition (Finset.univ : Finset (Fin d))) (toUnivTensor T) ↔
      TensorRank.IsTensorRankOne T := by
  rw [hasPartRankOne_def, TensorRank.isTensorRankOne_iff]
  have hbij : ∀ (g : Fin d → F)
      (h : (⊥ : Finpartition (Finset.univ : Finset (Fin d))).parts → F),
      (∀ i, g i = h ⟨{i}, mem_parts_bot_univ i⟩) →
      (∏ i : Fin d, g i) = ∏ J : (⊥ : Finpartition (Finset.univ : Finset (Fin d))).parts, h J := by
    intro g h hgh
    refine Finset.prod_bij (fun (i : Fin d) _ => (⟨{i}, mem_parts_bot_univ i⟩ :
        (⊥ : Finpartition (Finset.univ : Finset (Fin d))).parts))
      (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ heq => Finset.singleton_injective (congrArg Subtype.val heq))
      (fun ⟨K, hK⟩ _ => by
        rw [Finpartition.parts_bot] at hK
        rcases Finset.mem_map.mp hK with ⟨i, _, rfl⟩
        exact ⟨i, Finset.mem_univ i, rfl⟩)
      (fun i _ => hgh i)
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨fun i u =>
      a ⟨{i}, mem_parts_bot_univ i⟩
        (fun k => cast (congrArg Y (Finset.mem_singleton.mp k.2).symm) u),
      fun x => ?_⟩
    have hx := ha (fun i => x i.1); dsimp only [toUnivTensor] at hx; rw [hx]
    refine (hbij _ _ fun i => ?_).symm
    have harg :
        (fun k : ({i} : Finset (Fin d)) =>
          cast (congrArg Y (Finset.mem_singleton.mp k.2).symm) (x i)) =
        restrict ((⊥ : Finpartition (Finset.univ : Finset (Fin d))).subset
          (mem_parts_bot_univ i)) (fun j : (Finset.univ : Finset (Fin d)) => x j.1) := by
      funext ⟨k, hk⟩
      obtain rfl : k = i := Finset.mem_singleton.mp hk
      rw [restrict_apply]
      rfl
    exact congrArg (a ⟨{i}, mem_parts_bot_univ i⟩) harg
  · rintro ⟨a, ha⟩
    have hex : ∀ J : (⊥ : Finpartition (Finset.univ : Finset (Fin d))).parts,
        ∃ i : Fin d, ({i} : Finset (Fin d)) = J.1 := fun ⟨K, hK⟩ => by
      rw [Finpartition.parts_bot] at hK
      rcases Finset.mem_map.mp hK with ⟨i, _, rfl⟩; exact ⟨i, rfl⟩
    choose idx hidx using hex
    refine ⟨fun J z => a (idx J) (z ⟨idx J, by rw [← hidx J]; exact Finset.mem_singleton_self _⟩),
      fun x => ?_⟩
    dsimp only [toUnivTensor]; rw [ha (fun i => x ⟨i, Finset.mem_univ i⟩)]
    refine hbij _ _ fun i => ?_
    dsimp only; rw [restrict_apply]
    have hi : idx ⟨{i}, mem_parts_bot_univ i⟩ = i :=
      Finset.singleton_injective (hidx ⟨{i}, mem_parts_bot_univ i⟩)
    have heval : ∀ (j : Fin d) (_ : j = i) (hj : j ∈ Finset.univ),
        a i (x ⟨i, Finset.mem_univ i⟩) = a j (x ⟨j, hj⟩) := by rintro j rfl _; rfl
    exact heval (idx ⟨{i}, mem_parts_bot_univ i⟩) hi _

/-- Tensor rank on `Finset.univ : Finset (Fin d)` equals `TensorRank.tensorRank`. -/
theorem tensorRank_univ_eq_tensorRank [CommSemiring F] {d : ℕ} {Y : Fin d → Type*}
    (T : (∀ i : Fin d, Y i) → F) :
    tensorRank (toUnivTensor T) = TensorRank.tensorRank T := by
  rw [tensorRank_def, rRank_def, TensorRank.tensorRank_def]; congr 1; ext k
  simp only [Set.mem_ofPred_eq, hasRRankLe_def, TensorRank.hasTensorRankLe_iff]
  constructor
  · rintro ⟨f, hf, hsum⟩
    refine ⟨fun r => ofUnivTensor (f r), fun r => ?_, funext fun x => ?_⟩
    · rcases (hasRRankOne_def _ _).mp (hf r) with ⟨P, hP, hPf⟩
      rw [mem_R_tr] at hP; subst hP
      exact (hasPartRankOne_bot_iff_isTensorRankOne (ofUnivTensor (f r))).mp hPf
    · simpa only [toUnivTensor, ofUnivTensor, Finset.sum_apply] using congrFun hsum (fun i => x i.1)
  · rintro ⟨f, hf, hsum⟩
    refine ⟨fun r => toUnivTensor (f r), fun r => (hasRRankOne_def _ _).mpr
      ⟨⊥, mem_R_tr.mpr rfl, (hasPartRankOne_bot_iff_isTensorRankOne (f r)).mpr (hf r)⟩,
      funext fun x => ?_⟩
    rw [Finset.sum_apply]
    simpa only [toUnivTensor, Finset.sum_apply] using
      congrFun hsum (fun i => x ⟨i, Finset.mem_univ i⟩)

private theorem coe_R_sr_univ_eq_slicePartitions :
    (R_sr (Finset.univ : Finset ι) : Set (Finpartition (Finset.univ : Finset ι))) =
      Combinatorics.slicePartitions ι := by
  ext P; rw [Finset.mem_coe, mem_R_sr, Combinatorics.mem_slicePartitions_iff]
  constructor
  · rintro ⟨hcard, j, _, hjmem⟩
    rcases Finset.card_eq_one.mp (by rw [Finset.card_erase_of_mem hjmem, hcard] :
      (P.parts.erase ({j} : Finset ι)).card = 1) with ⟨K, hKeq⟩
    have hparts : P.parts = {{j}, K} := by rw [← Finset.insert_erase hjmem, hKeq]
    have hKmem : K ∈ P.parts := hparts ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self K)
    have hne : ({j} : Finset ι) ≠ K := fun heq => Finset.notMem_erase ({j} : Finset ι) P.parts
      (by rw [hKeq, heq]; exact Finset.mem_singleton_self K)
    have hjnotK : j ∉ K :=
      Finset.disjoint_left.mp (P.disjoint hjmem hKmem hne) (Finset.mem_singleton_self j)
    have hunion : ({j} : Finset ι) ∪ K = Finset.univ := by
      have hsup := P.sup_parts; rwa [hparts, Finset.sup_insert, Finset.sup_singleton] at hsup
    have hKcompl : K = ({j} : Finset ι)ᶜ := by
      ext x; rw [Finset.mem_compl, Finset.mem_singleton]
      refine ⟨fun hx h => hjnotK (h ▸ hx), fun hxj => ?_⟩
      exact (Finset.mem_union.mp (hunion.symm ▸ Finset.mem_univ x)).resolve_left
        (by simpa using hxj)
    exact ⟨j, by rw [hparts, hKcompl]⟩
  · rintro ⟨j, hP⟩
    have hne : ({j} : Finset ι) ≠ ({j} : Finset ι)ᶜ := fun h =>
      Finset.notMem_singleton.mp (Finset.mem_compl.mp (h ▸ Finset.mem_singleton_self j)) rfl
    exact ⟨by rw [hP, Finset.card_pair hne], j, Finset.mem_univ j, hP ▸ Finset.mem_insert_self _ _⟩

/-- Slice rank on `Finset.univ` equals `Combinatorics.sliceRank` (in particular whenever
`2 ≤ Fintype.card ι`). -/
theorem sliceRank_univ_eq_combinatorics_sliceRank [CommSemiring F] (T : (∀ i : ι, X i) → F) :
    sliceRank (toUnivTensor T) = Combinatorics.sliceRank T := by
  rw [sliceRank_def, rRank_univ_eq_combinatorics_partitionRank, coe_R_sr_univ_eq_slicePartitions,
    Combinatorics.sliceRank_def]

/-- Partition rank on `Finset.univ` equals `Combinatorics.partitionRank` for the bipartition
family `R_pr Finset.univ`. -/
theorem partitionRank_univ_eq_combinatorics_partitionRank [CommSemiring F]
    (T : (∀ i : ι, X i) → F) :
    partitionRank (toUnivTensor T) =
      Combinatorics.partitionRank
        (R_pr (Finset.univ : Finset ι) : Set (Finpartition (Finset.univ : Finset ι))) T := by
  rw [partitionRank_def, rRank_univ_eq_combinatorics_partitionRank]

end CarrierBridge

section RankEquivalences

private theorem parts_top_eq_singleton_bridge {ι : Type*} [DecidableEq ι] {s : Finset ι}
    (hs : s.Nonempty) :
    (⊤ : Finpartition s).parts = {s} := by
  apply Finset.Subset.antisymm (Finpartition.parts_top_subset s)
  rcases (⊤ : Finpartition s).parts_nonempty hs.ne_empty with ⟨J, hJ⟩
  have hJs : J = s := Finset.mem_singleton.mp (Finpartition.parts_top_subset s hJ)
  exact Finset.singleton_subset_iff.mpr (hJs ▸ hJ)

private theorem extendBipartition_top_top_parts {ι : Type*} [Fintype ι] [DecidableEq ι]
    {I : Finset ι} (hIne : I.Nonempty) (hIc : (Finset.univ \ I).Nonempty) :
    (extendBipartition (Finset.subset_univ I)
      (⊤ : Finpartition (Finset.univ \ I)) (⊤ : Finpartition I)).parts =
        {Finset.univ \ I, I} := by
  rw [parts_extendBipartition, parts_top_eq_singleton_bridge hIc,
    parts_top_eq_singleton_bridge hIne]
  ext L
  simp [Finset.mem_insert, Finset.mem_singleton, or_comm]

private theorem extendBipartition_top_top_mem_R_pr_univ {ι : Type*} [Fintype ι] [DecidableEq ι]
    {I : Finset ι} (hIne : I.Nonempty) (hIc : (Finset.univ \ I).Nonempty) :
    extendBipartition (Finset.subset_univ I)
      (⊤ : Finpartition (Finset.univ \ I)) (⊤ : Finpartition I) ∈
        R_pr (Finset.univ : Finset ι) := by
  have hne : Finset.univ \ I ≠ I := by
    intro h
    rcases hIne with ⟨i, hi⟩
    have hi' : i ∈ Finset.univ \ I := by rw [h]; exact hi
    exact (Finset.mem_sdiff.mp hi').2 hi
  rw [mem_R_pr, extendBipartition_top_top_parts hIne hIc, Finset.card_pair hne]

private theorem R_pr_univ_nonempty {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hcard : 2 ≤ Fintype.card ι) :
    (R_pr (Finset.univ : Finset ι)).Nonempty := by
  have hpos : 0 < Fintype.card ι := by omega
  obtain ⟨i₀⟩ := Fintype.card_pos_iff.mp hpos
  obtain ⟨i₁, hi₁⟩ := Fintype.exists_ne_of_one_lt_card (by omega : 1 < Fintype.card ι) i₀
  exact ⟨_, extendBipartition_top_top_mem_R_pr_univ (Finset.singleton_nonempty i₀)
    ⟨i₁, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i₁, by simpa using hi₁⟩⟩⟩

private theorem R_flat_univ_nonempty {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hcard : 2 ≤ Fintype.card ι) (j : ι) :
    (R_flat (Finset.univ : Finset ι) j).Nonempty := by
  obtain ⟨j₁, hj₁⟩ := Fintype.exists_ne_of_one_lt_card (by omega : 1 < Fintype.card ι) j
  have hI : ({j} : Finset ι).Nonempty := Finset.singleton_nonempty j
  have hIc : (Finset.univ \ ({j} : Finset ι)).Nonempty :=
    ⟨j₁, Finset.mem_sdiff.mpr ⟨Finset.mem_univ j₁, by simpa using hj₁⟩⟩
  refine ⟨_, mem_R_flat.mpr ⟨mem_R_pr.mp (extendBipartition_top_top_mem_R_pr_univ hI hIc), ?_⟩⟩
  rw [extendBipartition_top_top_parts hI hIc]
  exact Finset.mem_insert_of_mem (Finset.mem_singleton_self {j})

private theorem hasRRankOne_R_pr_fin_iff {d : ℕ} {Y : Fin d → Type*} {F : Type*}
    [CommSemiring F] (U : (∀ i : Fin d, Y i) → F) :
    HasRRankOne (R_pr (Finset.univ : Finset (Fin d))) (toUnivTensor U) ↔
      Function.IsPartitionRankOne U := by
  rw [hasRRankOne_def, TensorRank.isPartitionRankOne_fin_iff]
  constructor
  · rintro ⟨P, hPR, hP⟩
    rw [mem_R_pr] at hPR
    rw [hasPartRankOne_def] at hP
    rcases hP with ⟨c, hc⟩
    rcases Finset.card_pos.mp (by omega : 0 < P.parts.card) with ⟨I, hI⟩
    have herase : (P.parts.erase I).card = 1 := by
      rw [Finset.card_erase_of_mem hI, hPR]
    rcases Finset.card_eq_one.mp herase with ⟨K, hKerase⟩
    have hK : K ∈ P.parts :=
      Finset.mem_of_mem_erase (hKerase ▸ Finset.mem_singleton_self K)
    have hIK : I ≠ K := fun h =>
      Finset.notMem_erase I P.parts (hKerase ▸ h ▸ Finset.mem_singleton_self K)
    have hparts : P.parts = {I, K} := by rw [← Finset.insert_erase hI, hKerase]
    have hdisj : Disjoint I K := P.disjoint hI hK hIK
    have hunion : I ∪ K = Finset.univ := by
      have hsup := P.sup_parts
      rwa [hparts, Finset.sup_insert, Finset.sup_singleton] at hsup
    have hKcompl : K = Iᶜ := by
      ext j
      rw [Finset.mem_compl]
      refine ⟨fun hj h => Finset.disjoint_left.mp hdisj h hj, fun hj => ?_⟩
      exact (Finset.mem_union.mp (hunion.symm ▸ Finset.mem_univ j)).resolve_left hj
    have hIne : I.Nonempty := P.nonempty_of_mem_parts hI
    have hKne : K.Nonempty := P.nonempty_of_mem_parts hK
    have hIuniv : I ≠ Finset.univ := by
      intro h
      rcases hKne with ⟨j, hj⟩
      have hj' := hKcompl ▸ hj
      simp [h] at hj'
    let pI : P.parts := ⟨I, hI⟩
    let pK : P.parts := ⟨K, hK⟩
    have hpne : pI ≠ pK := fun h => hIK (congrArg Subtype.val h)
    have huniv : (Finset.univ : Finset P.parts) = {pI, pK} := by
      ext L
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      have hL : L.1 ∈ ({I, K} : Finset (Finset (Fin d))) := hparts ▸ L.2
      rcases Finset.mem_insert.mp hL with hL1 | hL2
      · exact Or.inl (Subtype.ext hL1)
      · exact Or.inr (Subtype.ext (Finset.mem_singleton.mp hL2))
    refine ⟨I, hIne, hIuniv, c pI, fun z => c pK (fun j => z ⟨j.1, hKcompl ▸ j.2⟩), fun x => ?_⟩
    have hx := hc (fun i => x i.1)
    dsimp only [toUnivTensor] at hx
    rw [hx, huniv, Finset.prod_pair hpne]
    congr 1
    · congr 1; funext j; rw [restrict_apply]
    · congr 1; funext j; rw [restrict_apply]
  · rintro ⟨I, hIne, hIuniv, a, b, hU⟩
    have hIc : (Finset.univ \ I).Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hemp
      exact hIuniv (Finset.Subset.antisymm (Finset.subset_univ I) hemp)
    let b' : Tensor Y F (Finset.univ \ I) := fun z =>
      b (fun j => z ⟨j.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ j.1, Finset.mem_compl.mp j.2⟩⟩)
    refine ⟨_, extendBipartition_top_top_mem_R_pr_univ hIne hIc, ?_⟩
    have hmul : toUnivTensor U = mulSplit (Finset.subset_univ I) b' a := by
      funext x
      rw [mulSplit_apply, toUnivTensor, hU (fun i => x ⟨i, Finset.mem_univ i⟩), mul_comm]
      simp only [b', restrict_apply]
      congr 1
      congr 1
      funext j
      rw [restrict_apply]
    rw [hmul]
    exact hasPartRankOne_extendBipartition (Finset.subset_univ I)
      (hasPartRankOne_top hIc b') (hasPartRankOne_top hIne a)

/-- Partition rank on `Finset.univ : Finset (Fin d)` equals `Function.partitionRank` for
`2 ≤ d`. -/
theorem partitionRank_univ_eq_function_partitionRank {d : ℕ} (hd : 2 ≤ d)
    {Y : Fin d → Type*} [∀ j, Finite (Y j)] {F : Type*} [CommSemiring F]
    (T : (∀ i : Fin d, Y i) → F) :
    partitionRank (toUnivTensor T) = Function.partitionRank T := by
  have hs : (Finset.univ : Finset (Fin d)).Nonempty :=
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have hcard : 2 ≤ Fintype.card (Fin d) := by simpa using hd
  have hR : (R_pr (Finset.univ : Finset (Fin d))).Nonempty := R_pr_univ_nonempty hcard
  have hle_iff : ∀ k : ℕ, partitionRank (toUnivTensor T) ≤ k ↔ Function.partitionRank T ≤ k := by
    intro k
    rw [partitionRank_def, rRank_le_iff hs hR, Function.partitionRank_le_iff hcard,
      hasRRankLe_def, TensorRank.hasPartitionRankLe_fin_iff hd]
    constructor
    · rintro ⟨f, hf, hsum⟩
      refine ⟨fun r => ofUnivTensor (f r), fun r => ?_, funext fun x => ?_⟩
      · exact (hasRRankOne_R_pr_fin_iff (ofUnivTensor (f r))).mp (hf r)
      · simpa only [toUnivTensor, ofUnivTensor, Finset.sum_apply] using
          congrFun hsum (fun i => x i.1)
    · rintro ⟨f, hf, hsum⟩
      refine ⟨fun r => toUnivTensor (f r), fun r => ?_, funext fun x => ?_⟩
      · exact (hasRRankOne_R_pr_fin_iff (f r)).mpr (hf r)
      · rw [Finset.sum_apply]
        simpa only [toUnivTensor, Finset.sum_apply] using
          congrFun hsum (fun i => x ⟨i, Finset.mem_univ i⟩)
  exact le_antisymm ((hle_iff _).mpr le_rfl) ((hle_iff _).mp le_rfl)

private theorem hasPartRankOne_flat_bipartition {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X : ι → Type*} {F : Type*} [CommSemiring F] (j : ι)
    (hcard : 2 ≤ Fintype.card ι) (f : X j → F)
    (g : ((i : {i : ι // i ≠ j}) → X i.1) → F) :
    HasRRankOne (R_flat (Finset.univ : Finset ι) j)
      (fun x => f (x ⟨j, Finset.mem_univ j⟩) *
        g (fun i => x ⟨i.1, Finset.mem_univ i.1⟩)) := by
  obtain ⟨j₁, hj₁⟩ := Fintype.exists_ne_of_one_lt_card (by omega : 1 < Fintype.card ι) j
  let I : Finset ι := {j}
  have hI : I.Nonempty := Finset.singleton_nonempty j
  have hIc : (Finset.univ \ I).Nonempty :=
    ⟨j₁, Finset.mem_sdiff.mpr ⟨Finset.mem_univ j₁, by simpa [I] using hj₁⟩⟩
  have hPR : extendBipartition (Finset.subset_univ I) ⊤ ⊤ ∈ R_flat (Finset.univ : Finset ι) j := by
    refine mem_R_flat.mpr ⟨mem_R_pr.mp (extendBipartition_top_top_mem_R_pr_univ hI hIc), ?_⟩
    rw [extendBipartition_top_top_parts hI hIc]
    exact Finset.mem_insert_of_mem (Finset.mem_singleton_self I)
  let a : Tensor X F I := fun z => f (z ⟨j, Finset.mem_singleton_self j⟩)
  let b : Tensor X F (Finset.univ \ I) := fun z =>
    g (fun i => z ⟨i.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i.1, by simpa [I] using i.2⟩⟩)
  refine (hasRRankOne_def _ _).mpr ⟨_, hPR, ?_⟩
  have hmul :
      (fun x : ∀ k : (Finset.univ : Finset ι), X k =>
        f (x ⟨j, Finset.mem_univ j⟩) * g (fun i => x ⟨i.1, Finset.mem_univ i.1⟩)) =
      mulSplit (Finset.subset_univ I) b a := by
    funext x
    rw [mulSplit_apply, mul_comm]
    simp only [a, b, restrict_apply]
  rw [hmul]
  exact hasPartRankOne_extendBipartition (Finset.subset_univ I)
    (hasPartRankOne_top hIc b) (hasPartRankOne_top hI a)

/-- `j`-flattening rank on `Finset.univ` equals `Function.modeFlatteningRank` whenever
`2 ≤ Fintype.card ι`. -/
theorem flatteningRank_univ_eq_modeFlatteningRank {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hcard : 2 ≤ Fintype.card ι) {X : ι → Type*} [∀ j, Finite (X j)]
    {F : Type*} [Field F] (j : ι) (T : (∀ i : ι, X i) → F) :
    let _ : ∀ k, Fintype (X k) := fun k => Fintype.ofFinite (X k)
    flatteningRank j (toUnivTensor T) = Function.modeFlatteningRank j T := by
  let _ : ∀ k, Fintype (X k) := fun k => Fintype.ofFinite (X k)
  have hs : (Finset.univ : Finset ι).Nonempty := by
    have hpos : 0 < Fintype.card ι := by omega
    obtain ⟨i₀⟩ := Fintype.card_pos_iff.mp hpos
    exact ⟨i₀, Finset.mem_univ i₀⟩
  have hR : (R_flat (Finset.univ : Finset ι) j).Nonempty := R_flat_univ_nonempty hcard j
  have hle_left : ∀ {r : ℕ},
      flatteningRank j (toUnivTensor T) ≤ r → Function.modeFlatteningRank j T ≤ r := by
    intro r hr
    rw [flatteningRank_def, rRank_le_iff hs hR, hasRRankLe_def] at hr
    rcases hr with ⟨S, hS, hsum⟩
    have hpart : ∀ s : Fin r, ∃ (f : X j → F) (g : ((i : {i : ι // i ≠ j}) → X i.1) → F),
        ∀ x : ∀ i : ι, X i,
          S s (fun i => x i.1) = f (x j) * g (fun i => x i.1) := by
      intro s
      rcases (hasRRankOne_def _ _).mp (hS s) with ⟨P, hPR, hP⟩
      rcases mem_R_flat.mp hPR with ⟨hPcard, hjP⟩
      have herase : (P.parts.erase {j}).card = 1 := by
        rw [Finset.card_erase_of_mem hjP, hPcard]
      rcases Finset.card_eq_one.mp herase with ⟨K, hKerase⟩
      have hK : K ∈ P.parts :=
        Finset.mem_of_mem_erase (hKerase ▸ Finset.mem_singleton_self K)
      have hjK : ({j} : Finset ι) ≠ K := fun h =>
        Finset.notMem_erase ({j} : Finset ι) P.parts
          (hKerase ▸ h ▸ Finset.mem_singleton_self K)
      have hparts : P.parts = {{j}, K} := by rw [← Finset.insert_erase hjP, hKerase]
      have hdisj : Disjoint ({j} : Finset ι) K := P.disjoint hjP hK hjK
      have hunion : ({j} : Finset ι) ∪ K = Finset.univ := by
        have hsup := P.sup_parts
        rwa [hparts, Finset.sup_insert, Finset.sup_singleton] at hsup
      have hKcompl : ∀ i : {i : ι // i ≠ j}, i.1 ∈ K := fun i =>
        (Finset.mem_union.mp (hunion.symm ▸ Finset.mem_univ i.1)).resolve_left
          (by simpa using i.2)
      rcases (hasPartRankOne_def P (S s)).mp hP with ⟨a, ha⟩
      let pj : P.parts := ⟨{j}, hjP⟩
      let pK : P.parts := ⟨K, hK⟩
      have hpne : pj ≠ pK := fun h => hjK (congrArg Subtype.val h)
      have huniv : (Finset.univ : Finset P.parts) = {pj, pK} := by
        ext L
        simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
        have hL : L.1 ∈ ({({j} : Finset ι), K} : Finset (Finset ι)) := hparts ▸ L.2
        rcases Finset.mem_insert.mp hL with hL1 | hL2
        · exact Or.inl (Subtype.ext hL1)
        · exact Or.inr (Subtype.ext (Finset.mem_singleton.mp hL2))
      refine ⟨fun xi => a pj (fun l =>
          cast (congrArg X (Finset.mem_singleton.mp l.2).symm) xi),
        fun xrest => a pK (fun i => xrest ⟨i.1, fun h =>
          Finset.disjoint_right.mp hdisj i.2 (by simp [h])⟩),
        fun x => ?_⟩
      rw [ha (fun i => x i.1), huniv, Finset.prod_pair hpne]
      congr 1
      · congr 1
        funext l
        rcases l with ⟨lval, hlmem⟩
        obtain rfl : lval = j := Finset.mem_singleton.mp hlmem
        rw [restrict_apply]
        rfl
      · congr 1
        funext l
        rw [restrict_apply]
    choose f g hfg using hpart
    rw [Function.modeFlatteningRank_le_iff_exists_sum_mul]
    refine ⟨r, f, g, le_rfl, fun x => ?_⟩
    have hx := congrFun hsum (fun i => x i.1)
    dsimp only [toUnivTensor] at hx
    rw [hx, Finset.sum_apply]
    exact Finset.sum_congr rfl fun s _ => hfg s x
  have hle_right : ∀ {r : ℕ},
      Function.modeFlatteningRank j T ≤ r → flatteningRank j (toUnivTensor T) ≤ r := by
    intro r hr
    rw [Function.modeFlatteningRank_le_iff_exists_sum_mul] at hr
    rcases hr with ⟨m, f, g, hm, hsum⟩
    rw [flatteningRank_def]
    refine (rRank_le_of_hasRRankLe ?_).trans hm
    rw [hasRRankLe_def]
    refine ⟨fun s x => f s (x ⟨j, Finset.mem_univ j⟩) *
        g s (fun i => x ⟨i.1, Finset.mem_univ i.1⟩),
      fun s => hasPartRankOne_flat_bipartition j hcard (f s) (g s),
      funext fun x => ?_⟩
    rw [Finset.sum_apply]
    exact hsum (fun i => x ⟨i, Finset.mem_univ i⟩)
  exact le_antisymm (hle_right le_rfl) (hle_left le_rfl)

private theorem hasRRankOne_R_pr_univ_iff_isPartitionRankOne
    {ι : Type*} [Fintype ι] [DecidableEq ι] {X : ι → Type*} {F : Type*} [CommSemiring F]
    (U : (∀ i : ι, X i) → F) :
    HasRRankOne (R_pr (Finset.univ : Finset ι)) (toUnivTensor U) ↔
      Function.IsPartitionRankOne U := by
  rw [hasRRankOne_def, Function.isPartitionRankOne_iff_bipartition]
  constructor
  · rintro ⟨P, hPR, hP⟩
    rw [mem_R_pr] at hPR
    rw [hasPartRankOne_def] at hP
    rcases hP with ⟨c, hc⟩
    rcases Finset.card_pos.mp (by omega : 0 < P.parts.card) with ⟨I, hI⟩
    have herase : (P.parts.erase I).card = 1 := by
      rw [Finset.card_erase_of_mem hI, hPR]
    rcases Finset.card_eq_one.mp herase with ⟨K, hKerase⟩
    have hK : K ∈ P.parts :=
      Finset.mem_of_mem_erase (hKerase ▸ Finset.mem_singleton_self K)
    have hIK : I ≠ K := fun h =>
      Finset.notMem_erase I P.parts (hKerase ▸ h ▸ Finset.mem_singleton_self K)
    have hparts : P.parts = {I, K} := by rw [← Finset.insert_erase hI, hKerase]
    have hdisj : Disjoint I K := P.disjoint hI hK hIK
    have hunion : I ∪ K = Finset.univ := by
      have hsup := P.sup_parts
      rwa [hparts, Finset.sup_insert, Finset.sup_singleton] at hsup
    have hKcompl : ∀ j : ι, j ∈ K ↔ j ∈ (I : Set ι)ᶜ := fun j => by
      rw [Set.mem_compl_iff, Finset.mem_coe]
      refine ⟨fun hj h => Finset.disjoint_left.mp hdisj h hj, fun hj => ?_⟩
      exact (Finset.mem_union.mp (hunion.symm ▸ Finset.mem_univ j)).resolve_left hj
    rcases P.nonempty_of_mem_parts hI with ⟨i₀, hi₀⟩
    rcases P.nonempty_of_mem_parts hK with ⟨k₀, hk₀⟩
    let pI : P.parts := ⟨I, hI⟩
    let pK : P.parts := ⟨K, hK⟩
    have hpne : pI ≠ pK := fun h => hIK (congrArg Subtype.val h)
    have huniv : (Finset.univ : Finset P.parts) = {pI, pK} := by
      ext L
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      have hL : L.1 ∈ ({I, K} : Finset (Finset ι)) := hparts ▸ L.2
      rcases Finset.mem_insert.mp hL with hL1 | hL2
      · exact Or.inl (Subtype.ext hL1)
      · exact Or.inr (Subtype.ext (Finset.mem_singleton.mp hL2))
    refine ⟨(I : Set ι), ⟨i₀, hi₀⟩, ⟨k₀, (hKcompl k₀).mp hk₀⟩,
      fun y => c pI (fun j => y ⟨j.1, j.2⟩),
      fun z => c pK (fun j => z ⟨j.1, (hKcompl j.1).mp j.2⟩),
      fun x => ?_⟩
    have hx := hc (fun i => x i.1)
    dsimp only [toUnivTensor] at hx
    rw [hx, huniv, Finset.prod_pair hpne]
    congr 1
    · congr 1; funext j; rw [restrict_apply]
    · congr 1; funext j; rw [restrict_apply]
  · rintro ⟨A, ⟨i₀, hi₀⟩, ⟨k₀, hk₀⟩, f, g, hU⟩
    classical
    let I : Finset ι := A.toFinset
    let K : Finset ι := Finset.univ \ I
    have hIne : I.Nonempty := ⟨i₀, A.mem_toFinset.mpr hi₀⟩
    have hKmem0 : k₀ ∈ K := Finset.mem_sdiff.mpr ⟨Finset.mem_univ k₀, by simpa [I] using hk₀⟩
    have hKne : K.Nonempty := ⟨k₀, hKmem0⟩
    have hne : K ≠ I := fun h =>
      (Finset.mem_sdiff.mp (by rw [h]; exact hKmem0)).2 hKmem0
    let P : Finpartition (Finset.univ : Finset ι) :=
      extendBipartition (Finset.subset_univ I) ⊤ ⊤
    have hparts : P.parts = {K, I} := by
      rw [parts_extendBipartition, parts_top_eq_singleton_bridge hKne,
        parts_top_eq_singleton_bridge hIne]
      ext L
      simp [K, Finset.mem_insert, Finset.mem_singleton, or_comm]
    refine ⟨P, mem_R_pr.mpr (by rw [hparts, Finset.card_pair hne]), ?_⟩
    rw [hasPartRankOne_def]
    have hKmem : K ∈ P.parts := hparts ▸ Finset.mem_insert_self K {I}
    have hImem : I ∈ P.parts := hparts ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self I)
    let pI : P.parts := ⟨I, hImem⟩
    let pK : P.parts := ⟨K, hKmem⟩
    have hpne : pI ≠ pK := fun h => hne.symm (congrArg Subtype.val h)
    have huniv : (Finset.univ : Finset P.parts) = {pI, pK} := by
      ext L
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      have hL : L.1 ∈ ({K, I} : Finset (Finset ι)) := hparts ▸ L.2
      rcases Finset.mem_insert.mp hL with hL1 | hL2
      · exact Or.inr (Subtype.ext hL1)
      · exact Or.inl (Subtype.ext (Finset.mem_singleton.mp hL2))
    let c : ∀ L : P.parts, Tensor X F L.1 := fun L z =>
      if hL : L.1 = I then f (fun j => z ⟨j.1, hL.symm ▸ A.mem_toFinset.mpr j.2⟩)
      else g (fun j => z ⟨j.1, by
        have hLK : L.1 = K := by
          have hmem : L.1 ∈ ({K, I} : Finset (Finset ι)) := hparts ▸ L.2
          rcases Finset.mem_insert.mp hmem with h1 | h2
          · exact h1
          · exact absurd (Finset.mem_singleton.mp h2) hL
        rw [hLK]
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ j.1, fun h => j.2 (A.mem_toFinset.mp h)⟩⟩)
    refine ⟨c, fun x => ?_⟩
    dsimp only [toUnivTensor]
    rw [hU (fun i => x ⟨i, Finset.mem_univ i⟩), huniv, Finset.prod_pair hpne]
    congr 1
    · simp only [c, pI, ↓reduceDIte]; congr 1; funext j; rw [restrict_apply]
    · simp only [c, pK, hne, ↓reduceDIte]; congr 1; funext j; rw [restrict_apply]

/-- Partition rank on `Finset.univ : Finset ι` equals `Function.partitionRank` for any finite
index type `ι` with `2 ≤ Fintype.card ι`. -/
theorem partitionRank_univ_eq_function_partitionRank_general
    {ι : Type*} [Fintype ι] [DecidableEq ι] (hcard : 2 ≤ Fintype.card ι)
    {X : ι → Type*} [∀ j, Finite (X j)] {F : Type*} [CommSemiring F]
    (T : (∀ i : ι, X i) → F) :
    partitionRank (toUnivTensor T) = Function.partitionRank T := by
  have hpos : 0 < Fintype.card ι := by omega
  obtain ⟨i₀⟩ := Fintype.card_pos_iff.mp hpos
  have hs : (Finset.univ : Finset ι).Nonempty := ⟨i₀, Finset.mem_univ i₀⟩
  have hR : (R_pr (Finset.univ : Finset ι)).Nonempty := R_pr_univ_nonempty hcard
  have hle_left : ∀ {k : ℕ},
      Function.partitionRank T ≤ k → partitionRank (toUnivTensor T) ≤ k := by
    intro k hk
    rw [Function.partitionRank_le_iff hcard] at hk
    rcases hk with ⟨m, S, hm, hS, hsum⟩
    rw [partitionRank_def]
    refine (rRank_le_of_hasRRankLe ?_).trans hm
    rw [hasRRankLe_def]
    refine ⟨fun r => toUnivTensor (S r), fun r => ?_, funext fun x => ?_⟩
    · exact (hasRRankOne_R_pr_univ_iff_isPartitionRankOne (S r)).mpr (hS r)
    · rw [Finset.sum_apply]
      simpa only [toUnivTensor, Finset.sum_apply] using
        congrFun hsum (fun i => x ⟨i, Finset.mem_univ i⟩)
  have hle_right : ∀ {k : ℕ},
      partitionRank (toUnivTensor T) ≤ k → Function.partitionRank T ≤ k := by
    intro k hk
    rw [partitionRank_def, rRank_le_iff hs hR, hasRRankLe_def] at hk
    rcases hk with ⟨f, hf, hsum⟩
    rw [Function.partitionRank_le_iff hcard]
    refine ⟨k, fun r => ofUnivTensor (f r), le_rfl, fun r => ?_, funext fun x => ?_⟩
    · exact (hasRRankOne_R_pr_univ_iff_isPartitionRankOne (ofUnivTensor (f r))).mp (hf r)
    · simpa only [toUnivTensor, ofUnivTensor, Finset.sum_apply] using
        congrFun hsum (fun i => x i.1)
  exact le_antisymm (hle_left le_rfl) (hle_right le_rfl)

end RankEquivalences

section CanonicalMainResults

/-- Diagonal bound theorem stated directly on the canonical carrier `Combinatorics.partitionRank`.
For `d ≥ 2`, `n ≥ 1`, a partition `P` of `Fin d`, and a nonempty family `R` of partitions of
`Fin d` with `¬(P ≤ Q)` for every `Q ∈ R`, the diagonal tensor `ofUnivTensor (deltaPart F P)`
satisfies `n ^ cExp d ≤ Combinatorics.partitionRank (R : Set _) (ofUnivTensor (deltaPart F P))`.
-/
theorem diagonal_bound_theorem_canonical
    {d n : ℕ} (hd : 2 ≤ d) (hn : 1 ≤ n)
    (P : Finpartition (Finset.univ : Finset (Fin d)))
    {R : Finset (Finpartition (Finset.univ : Finset (Fin d)))} (hR : R.Nonempty)
    (hNotLe : ∀ Q ∈ R, ¬(P ≤ Q))
    {F : Type*} [Field F] :
    (n : ℝ) ^ cExp d ≤
      (Combinatorics.partitionRank (R : Set (Finpartition (Finset.univ : Finset (Fin d))))
        (ofUnivTensor (deltaPart F (α := Fin n) P)) : ℝ) := by
  rw [← rRank_univ_eq_combinatorics_partitionRank]
  exact diagonal_bound_theorem hd hn P hR hNotLe

/-- Refinement monotonicity stated directly on the canonical carrier
`Combinatorics.partitionRank`. -/
theorem refinements_do_not_decrease_rank_canonical
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {X : ι → Type*} [∀ j, Finite (X j)] {F : Type*} [CommSemiring F]
    {R₁ R₂ : Finset (Finpartition (Finset.univ : Finset ι))}
    (hR₂ : R₂.Nonempty) (hRef : FamilyRefines R₂ R₁)
    (T : (∀ j : ι, X j) → F) :
    Combinatorics.partitionRank (R₁ : Set (Finpartition (Finset.univ : Finset ι))) T ≤
      Combinatorics.partitionRank (R₂ : Set (Finpartition (Finset.univ : Finset ι))) T := by
  rw [← rRank_univ_eq_combinatorics_partitionRank, ← rRank_univ_eq_combinatorics_partitionRank]
  exact refinements_do_not_decrease_rank Finset.univ_nonempty hR₂ hRef (toUnivTensor T)

/-- Separation corollary of the diagonal bound theorem stated directly on
`(Fin d → Fin n) → F` via `Combinatorics.partitionRank`. -/
theorem diagonal_bound_corollary_canonical
    {d n : ℕ} (hd : 2 ≤ d) (hn : 1 ≤ n)
    {R₁ R₂ : Finset (Finpartition (Finset.univ : Finset (Fin d)))}
    (hR₁ : R₁.Nonempty) (hNotRef : ¬ FamilyRefines R₂ R₁)
    {F : Type*} [Field F] :
    ∃ T : (Fin d → Fin n) → F,
      Combinatorics.partitionRank (R₂ : Set (Finpartition (Finset.univ : Finset (Fin d)))) T = 1 ∧
      (n : ℝ) ^ cExp d ≤
        (Combinatorics.partitionRank
          (R₁ : Set (Finpartition (Finset.univ : Finset (Fin d)))) T : ℝ) := by
  rcases diagonal_bound_corollary hd hn hR₁ hNotRef (F := F) with ⟨T, h1, h2⟩
  refine ⟨ofUnivTensor T, ?_, ?_⟩
  · rw [← rRank_univ_eq_combinatorics_partitionRank]
    exact h1
  · rw [← rRank_univ_eq_combinatorics_partitionRank]
    exact h2

/-- Uniform boundedness for two partition ranks stated directly on
`(∀ j : Fin d, Fin (n j)) → F` via `Combinatorics.partitionRank`. -/
theorem boundedness_for_two_ranks_canonical {d : ℕ} (hd : 2 ≤ d)
    (R₁ R₂ : Finset (Finpartition (Finset.univ : Finset (Fin d))))
    (hR₁ : R₁.Nonempty) (hR₂ : R₂.Nonempty) (k₁ k₂ : ℕ) :
    ∃ C : ℕ, ∀ {F : Type u} [Field F] {n : Fin d → ℕ}
      (T : (∀ j : Fin d, Fin (n j)) → F),
      Combinatorics.partitionRank
        (R₁ : Set (Finpartition (Finset.univ : Finset (Fin d)))) T ≤ k₁ →
      Combinatorics.partitionRank
        (R₂ : Set (Finpartition (Finset.univ : Finset (Fin d)))) T ≤ k₂ →
      Combinatorics.partitionRank
        (familyInf R₁ R₂ : Set (Finpartition (Finset.univ : Finset (Fin d)))) T ≤ C := by
  rcases boundedness_for_two_ranks.{u} hd R₁ R₂ hR₁ hR₂ k₁ k₂ with ⟨C, hC⟩
  refine ⟨C, fun {F} _ {n} T h₁ h₂ => ?_⟩
  rw [← rRank_univ_eq_combinatorics_partitionRank] at h₁ h₂ ⊢
  exact hC (toUnivTensor T) h₁ h₂

/-- Negative direction of the main qualitative dichotomy stated directly on
`(Fin d → Fin n) → F` via `Combinatorics.partitionRank`. -/
theorem main_theorem_part1_canonical {d h n : ℕ} (hd : 2 ≤ d) (hh : 1 ≤ h) (hn : 1 ≤ n)
    (R_fam : Fin h → Finset (Finpartition (Finset.univ : Finset (Fin d))))
    (R : Finset (Finpartition (Finset.univ : Finset (Fin d))))
    (hR : R.Nonempty)
    (hNotRef : ¬ FamilyRefines (familyInfFin R_fam) R)
    {F : Type*} [Field F] :
    ∃ T : (Fin d → Fin n) → F,
      (∀ i, Combinatorics.partitionRank
        (R_fam i : Set (Finpartition (Finset.univ : Finset (Fin d)))) T = 1) ∧
      (n : ℝ) ^ cExp d ≤
        (Combinatorics.partitionRank
          (R : Set (Finpartition (Finset.univ : Finset (Fin d)))) T : ℝ) := by
  rcases main_theorem_part1 hd hh hn R_fam R hR hNotRef (F := F) with ⟨T, h1, h2⟩
  refine ⟨ofUnivTensor T, fun i => ?_, ?_⟩
  · rw [← rRank_univ_eq_combinatorics_partitionRank]
    exact h1 i
  · rw [← rRank_univ_eq_combinatorics_partitionRank]
    exact h2

/-- Positive direction of the main qualitative dichotomy stated directly on
`(∀ j : Fin d, Fin (n j)) → F` via `Combinatorics.partitionRank`. -/
theorem main_theorem_part2_canonical {d h : ℕ} (hd : 2 ≤ d) (hh : 1 ≤ h)
    (R_fam : Fin h → Finset (Finpartition (Finset.univ : Finset (Fin d))))
    (hR_fam : ∀ i, (R_fam i).Nonempty)
    (R : Finset (Finpartition (Finset.univ : Finset (Fin d))))
    (hRef : FamilyRefines (familyInfFin R_fam) R)
    (k : Fin h → ℕ) :
    ∃ C : ℕ, ∀ {F : Type u} [Field F] {n : Fin d → ℕ}
      (T : (∀ j : Fin d, Fin (n j)) → F),
      (∀ i, Combinatorics.partitionRank
        (R_fam i : Set (Finpartition (Finset.univ : Finset (Fin d)))) T ≤ k i) →
      Combinatorics.partitionRank
        (R : Set (Finpartition (Finset.univ : Finset (Fin d)))) T ≤ C := by
  rcases main_theorem_part2.{u} hd hh R_fam hR_fam R hRef k with ⟨C, hC⟩
  refine ⟨C, fun {F} _ {n} T hT => ?_⟩
  rw [← rRank_univ_eq_combinatorics_partitionRank]
  refine hC (toUnivTensor T) fun i => ?_
  rw [rRank_univ_eq_combinatorics_partitionRank]
  exact hT i

/-- Complete qualitative dichotomy characterizing when bounded `R_i`-ranks imply bounded
`R`-rank, stated directly on canonical `Combinatorics.partitionRank` carriers. -/
theorem main_theorem_canonical {d h : ℕ} (hd : 2 ≤ d) (hh : 1 ≤ h)
    (R_fam : Fin h → Finset (Finpartition (Finset.univ : Finset (Fin d))))
    (hR_fam : ∀ i, (R_fam i).Nonempty)
    (R : Finset (Finpartition (Finset.univ : Finset (Fin d))))
    (hR : R.Nonempty) :
    (¬ FamilyRefines (familyInfFin R_fam) R →
      ∀ {n : ℕ} (_hn : 1 ≤ n) {F : Type u} [Field F],
        ∃ T : (Fin d → Fin n) → F,
          (∀ i, Combinatorics.partitionRank
            (R_fam i : Set (Finpartition (Finset.univ : Finset (Fin d)))) T = 1) ∧
          (n : ℝ) ^ cExp d ≤
            (Combinatorics.partitionRank
              (R : Set (Finpartition (Finset.univ : Finset (Fin d)))) T : ℝ)) ∧
    (FamilyRefines (familyInfFin R_fam) R →
      ∀ k : Fin h → ℕ, ∃ C : ℕ, ∀ {F : Type u} [Field F] {n : Fin d → ℕ}
        (T : (∀ j : Fin d, Fin (n j)) → F),
        (∀ i, Combinatorics.partitionRank
          (R_fam i : Set (Finpartition (Finset.univ : Finset (Fin d)))) T ≤ k i) →
        Combinatorics.partitionRank
          (R : Set (Finpartition (Finset.univ : Finset (Fin d)))) T ≤ C) :=
  ⟨fun hNotRef {_n} hn {_F} _ => main_theorem_part1_canonical hd hh hn R_fam R hR hNotRef,
    fun hRef k => main_theorem_part2_canonical.{u} hd hh R_fam hR_fam R hRef k⟩

/-- Bounded tensor rank corollary stated directly on `(∀ j : Fin d, Fin (n j)) → F` using
`Combinatorics.partitionRank` and `TensorRank.tensorRank`. -/
theorem bounded_tensor_rank_corollary_canonical {d h : ℕ} (hd : 2 ≤ d) (hh : 1 ≤ h)
    (R_fam : Fin h → Finset (Finpartition (Finset.univ : Finset (Fin d))))
    (hR_fam : ∀ i, (R_fam i).Nonempty)
    (hDisc : ∀ P : Fin h → Finpartition (Finset.univ : Finset (Fin d)),
      (∀ i, P i ∈ R_fam i) → Finset.univ.inf P = ⊥)
    (k : Fin h → ℕ) :
    ∃ C : ℕ, ∀ {F : Type u} [Field F] {n : Fin d → ℕ}
      (T : (∀ j : Fin d, Fin (n j)) → F),
      (∀ i, Combinatorics.partitionRank
        (R_fam i : Set (Finpartition (Finset.univ : Finset (Fin d)))) T ≤ k i) →
      TensorRank.tensorRank T ≤ C := by
  rcases bounded_tensor_rank_corollary.{u} hd hh R_fam hR_fam hDisc k with ⟨C, hC⟩
  refine ⟨C, fun {F} _ {n} T hT => ?_⟩
  rw [← tensorRank_univ_eq_tensorRank]
  refine hC (toUnivTensor T) fun i => ?_
  rw [rRank_univ_eq_combinatorics_partitionRank]
  exact hT i

private theorem coe_familyInf_singleton {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P Q : Finpartition (Finset.univ : Finset ι)) :
    (familyInf {P} {Q} : Set (Finpartition (Finset.univ : Finset ι))) = {P ⊓ Q} := by
  ext R
  simp only [Finset.mem_coe, mem_familyInf, Finset.mem_singleton, Set.mem_singleton_iff]
  constructor
  · rintro ⟨P₁, rfl, P₂, rfl, rfl⟩
    rfl
  · rintro rfl
    exact ⟨P, rfl, Q, rfl, rfl⟩

/-- Quantitative single-partition boundedness stated directly on canonical
`Combinatorics.partitionRank` carriers. -/
theorem one_partition_boundedness_canonical
    {ι : Type*} [Fintype ι] [DecidableEq ι] (hcard : 2 ≤ Fintype.card ι)
    {X : ι → Type*} [∀ j, Finite (X j)] {F : Type*} [Field F]
    (P Q : Finpartition (Finset.univ : Finset ι)) {r s' : ℕ} {T : (∀ j : ι, X j) → F}
    (hP : Combinatorics.partitionRank ({P} : Set (Finpartition (Finset.univ : Finset ι))) T = r)
    (hQ : Combinatorics.partitionRank ({Q} : Set (Finpartition (Finset.univ : Finset ι))) T = s') :
    Combinatorics.partitionRank
        ({P ⊓ Q} : Set (Finpartition (Finset.univ : Finset ι))) T ≤ (r * s') ^ P.parts.card ∧
      (r * s') ^ P.parts.card ≤ (r * s') ^ Fintype.card ι := by
  have hs : 2 ≤ (Finset.univ : Finset ι).card := by simpa using hcard
  have hP' : rRank ({P} : Finset (Finpartition (Finset.univ : Finset ι))) (toUnivTensor T) = r := by
    rw [rRank_univ_eq_combinatorics_partitionRank, Finset.coe_singleton]
    exact hP
  have hQ' :
      rRank ({Q} : Finset (Finpartition (Finset.univ : Finset ι))) (toUnivTensor T) = s' := by
    rw [rRank_univ_eq_combinatorics_partitionRank, Finset.coe_singleton]
    exact hQ
  have hres := one_partition_boundedness hs P Q hP' hQ'
  rw [rRank_univ_eq_combinatorics_partitionRank, coe_familyInf_singleton, Finset.card_univ] at hres
  exact hres

/-- Naslund's Lemma 11 stated directly on the canonical carriers
`Combinatorics.partitionRank (R_pr Finset.univ : Set _)` and `Function.partitionRank`. -/
theorem partitionRank_deltaId_canonical
    {ι : Type*} [Fintype ι] [DecidableEq ι] (hcard : 2 ≤ Fintype.card ι)
    {F : Type*} [Field F] {α : Type*} [Fintype α] [DecidableEq α] :
    Combinatorics.partitionRank
        (R_pr (Finset.univ : Finset ι) : Set (Finpartition (Finset.univ : Finset ι)))
        (ofUnivTensor (deltaId F (α := α) (Finset.univ : Finset ι))) = Fintype.card α ∧
      Function.partitionRank
        (ofUnivTensor (deltaId F (α := α) (Finset.univ : Finset ι))) = Fintype.card α := by
  have hs : 2 ≤ (Finset.univ : Finset ι).card := by simpa using hcard
  have hbase : partitionRank (deltaId (F := F) (α := α) (Finset.univ : Finset ι)) =
      Fintype.card α := partitionRank_deltaId hs
  refine ⟨?_, ?_⟩
  · rw [← partitionRank_univ_eq_combinatorics_partitionRank]
    exact hbase
  · rw [← partitionRank_univ_eq_function_partitionRank_general hcard]
    exact hbase

/-- Section 1.2 order-4 linear lower bound stated directly on the canonical carrier
`Combinatorics.partitionRank`. -/
theorem naslund_order4_linear_lower_bound_canonical {F : Type*} [Field F] (n : ℕ) :
    n ≤ Combinatorics.partitionRank
      ({part01_23, part02_13} : Set (Finpartition (Finset.univ : Finset (Fin 4))))
      (ofUnivTensor (naslundOrder4Tensor F n)) := by
  rw [← Finset.coe_singleton, ← Finset.coe_insert,
    ← rRank_univ_eq_combinatorics_partitionRank]
  exact naslund_order4_linear_lower_bound (F := F) n

/-- Example 2.2 stated directly on the canonical carriers `Function.modeFlatteningRank` and
`TensorRank.tensorRank`. -/
theorem example2_flattening_ranks_bound_tensorRank_canonical
    {F : Type*} [Field F] {d : ℕ} (hd : 3 ≤ d)
    {X : Fin d → Type*} [∀ j, Finite (X j)] (k : Fin d → ℕ)
    (T : (∀ i : Fin d, X i) → F)
    (hflat : ∀ j : Fin d, j.val + 1 < d →
      let _ : ∀ l, Fintype (X l) := fun l => Fintype.ofFinite (X l)
      Function.modeFlatteningRank j T ≤ k j) :
    TensorRank.tensorRank T ≤ ∏ j : Fin (d - 1), k ⟨j.val, by omega⟩ := by
  rw [← tensorRank_univ_eq_tensorRank]
  refine example2_flattening_ranks_bound_tensorRank hd k (toUnivTensor T) fun j hj => ?_
  have hcard : 2 ≤ Fintype.card (Fin d) := by simpa using (by omega : 2 ≤ d)
  rw [flatteningRank_univ_eq_modeFlatteningRank hcard j T]
  exact hflat j hj

/-- Example 2.4 counterexample stated directly on the canonical carriers
`Combinatorics.partitionRank` and `TensorRank.tensorRank`. -/
theorem example4_fragmentation_counterexample_canonical {F : Type*} [Field F] (n : ℕ) :
    Combinatorics.partitionRank
        ({part01_23} : Set (Finpartition (Finset.univ : Finset (Fin 4))))
        (ofUnivTensor (example4Tensor F n)) ≤ 1 ∧
      Combinatorics.partitionRank
        ({part0_123} : Set (Finpartition (Finset.univ : Finset (Fin 4))))
        (ofUnivTensor (example4Tensor F n)) ≤ 1 ∧
      n ≤ TensorRank.tensorRank (ofUnivTensor (example4Tensor F n)) := by
  rcases example4_fragmentation_counterexample (F := F) n with ⟨h1, h2, h3⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [← Finset.coe_singleton, ← rRank_univ_eq_combinatorics_partitionRank]
    exact h1
  · rw [← Finset.coe_singleton, ← rRank_univ_eq_combinatorics_partitionRank]
    exact h2
  · rw [← tensorRank_univ_eq_tensorRank]
    exact h3

/-- Section 1.2 of `arXiv:2310.11356v1`: whenever `2 ≤ Fintype.card ι` and `R` is a nonempty
partition family excluding `⊤`, both `Function.partitionRank T` and
`Combinatorics.partitionRank (R_pr Finset.univ : Set _) T` are at most
`Combinatorics.partitionRank (R : Set _) T`. -/
theorem partitionRank_le_rRank_of_top_notMem_canonical
    {ι : Type*} [Fintype ι] [DecidableEq ι] (hcard : 2 ≤ Fintype.card ι)
    {X : ι → Type*} [∀ j, Finite (X j)] {F : Type*} [CommSemiring F]
    {R : Finset (Finpartition (Finset.univ : Finset ι))}
    (hR : R.Nonempty) (hTop : (⊤ : Finpartition (Finset.univ : Finset ι)) ∉ R)
    (T : (∀ i : ι, X i) → F) :
    Function.partitionRank T ≤
        Combinatorics.partitionRank (R : Set (Finpartition (Finset.univ : Finset ι))) T ∧
      Combinatorics.partitionRank
          (R_pr (Finset.univ : Finset ι) : Set (Finpartition (Finset.univ : Finset ι))) T ≤
        Combinatorics.partitionRank (R : Set (Finpartition (Finset.univ : Finset ι))) T := by
  have hs : 2 ≤ (Finset.univ : Finset ι).card := by simpa using hcard
  have hbase := partitionRank_le_rRank_of_top_notMem hs hR hTop (toUnivTensor T)
  refine ⟨?_, ?_⟩
  · rw [← partitionRank_univ_eq_function_partitionRank_general hcard,
      ← rRank_univ_eq_combinatorics_partitionRank]
    exact hbase
  · rw [← partitionRank_univ_eq_combinatorics_partitionRank,
      ← rRank_univ_eq_combinatorics_partitionRank]
    exact hbase

/-- Section 1.2 of `arXiv:2310.11356v1`: if the trivial partition `⊤` belongs to `R` and
`T ≠ 0`, then `Combinatorics.partitionRank (R : Set _) T = 1`. -/
theorem rRank_eq_one_of_top_mem_canonical
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {X : ι → Type*} {F : Type*} [CommSemiring F]
    {R : Finset (Finpartition (Finset.univ : Finset ι))}
    (hTop : (⊤ : Finpartition (Finset.univ : Finset ι)) ∈ R)
    {T : (∀ i : ι, X i) → F} (hT : T ≠ 0) :
    Combinatorics.partitionRank (R : Set (Finpartition (Finset.univ : Finset ι))) T = 1 := by
  rw [← rRank_univ_eq_combinatorics_partitionRank]
  have hT' : toUnivTensor T ≠ 0 := fun h => hT (funext fun x => congrFun h (fun i => x i.1))
  exact rRank_eq_one_of_top_mem Finset.univ_nonempty hTop hT'

/-- Section 1.2 of `arXiv:2310.11356v1`: if `P ≤ P₀` for some `P₀ ∈ R`, then the diagonal
tensor `ofUnivTensor (deltaPart F P)` satisfies
`Combinatorics.partitionRank (R : Set _) (ofUnivTensor (deltaPart F P)) = 1`. -/
theorem rRank_deltaPart_eq_one_of_le_canonical
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {F : Type*} [CommSemiring F] [Nontrivial F]
    {α : Type*} [DecidableEq α] [Nonempty α]
    {R : Finset (Finpartition (Finset.univ : Finset ι))}
    {P P₀ : Finpartition (Finset.univ : Finset ι)}
    (hP₀ : P₀ ∈ R) (hle : P ≤ P₀) :
    Combinatorics.partitionRank (R : Set (Finpartition (Finset.univ : Finset ι)))
      (ofUnivTensor (deltaPart F (α := α) P)) = 1 := by
  rw [← rRank_univ_eq_combinatorics_partitionRank]
  exact rRank_deltaPart_eq_one_of_le hP₀ hle

/-- Section 1.2 / Example 3.1 of `arXiv:2310.11356v1`: for `2 ≤ Fintype.card ι` and a nonempty
partition family `R` excluding `⊤`, the identity tensor `ofUnivTensor (deltaId F Finset.univ)`
satisfies `Fintype.card α ≤ Combinatorics.partitionRank (R : Set _) _`. -/
theorem rRank_deltaId_ge_canonical
    {ι : Type*} [Fintype ι] [DecidableEq ι] (hcard : 2 ≤ Fintype.card ι)
    {R : Finset (Finpartition (Finset.univ : Finset ι))}
    (hR : R.Nonempty) (htop : (⊤ : Finpartition (Finset.univ : Finset ι)) ∉ R)
    {F : Type*} [Field F] {α : Type*} [Fintype α] [DecidableEq α] :
    Fintype.card α ≤
      Combinatorics.partitionRank (R : Set (Finpartition (Finset.univ : Finset ι)))
        (ofUnivTensor (deltaId F (α := α) (Finset.univ : Finset ι))) := by
  have hs : 2 ≤ (Finset.univ : Finset ι).card := by simpa using hcard
  rw [← rRank_univ_eq_combinatorics_partitionRank]
  exact rRank_deltaId_ge hs hR htop

/-- Example 2.1 of `arXiv:2310.11356v1` stated directly on `TensorRank.tensorRank`: if an
order-3 tensor `T` admits two decompositions `∑ i, a i (x 0) * b i (x 1) (x 2)` and
`∑ j, c j (x 1) * d j (x 0) (x 2)` with `a` linearly independent, then
`TensorRank.tensorRank T ≤ r * s`. -/
theorem example1_fragmentation_order3_canonical
    {X : Fin 3 → Type*} [∀ j, Finite (X j)] {F : Type*} [Field F] {r s : ℕ}
    (a : Fin r → X 0 → F) (b : Fin r → X 1 → X 2 → F)
    (c : Fin s → X 1 → F) (d : Fin s → X 0 → X 2 → F)
    (T : (∀ i : Fin 3, X i) → F)
    (hT₁ : ∀ x, T x = ∑ i : Fin r, a i (x 0) * b i (x 1) (x 2))
    (hT₂ : ∀ x, T x = ∑ j : Fin s, c j (x 1) * d j (x 0) (x 2))
    (ha : LinearIndependent F a) :
    TensorRank.tensorRank T ≤ r * s := by
  rw [← tensorRank_univ_eq_tensorRank]
  exact example1_fragmentation_order3 a b c d (toUnivTensor T)
    (fun x => hT₁ (fun i => x ⟨i, Finset.mem_univ i⟩))
    (fun x => hT₂ (fun i => x ⟨i, Finset.mem_univ i⟩))
    ha

/-- Example 2.3 of `arXiv:2310.11356v1` stated directly on `TensorRank.tensorRank`: if an
order-4 tensor `T` admits two decompositions `∑ i, a i (x 0, x 1) * b i (x 2, x 3)` and
`∑ j, c j (x 1, x 2) * d j (x 0, x 3)` with `a` linearly independent, then
`TensorRank.tensorRank T ≤ r ^ 2 * s ^ 2`. -/
theorem example3_fragmentation_order4_canonical
    {X : Fin 4 → Type*} [∀ j, Finite (X j)] {F : Type*} [Field F] {r s : ℕ}
    (a : Fin r → X 0 × X 1 → F) (b : Fin r → X 2 × X 3 → F)
    (c : Fin s → X 1 × X 2 → F) (d : Fin s → X 0 × X 3 → F)
    (T : (∀ i : Fin 4, X i) → F)
    (hT₁ : ∀ x, T x = ∑ i : Fin r, a i (x 0, x 1) * b i (x 2, x 3))
    (hT₂ : ∀ x, T x = ∑ j : Fin s, c j (x 1, x 2) * d j (x 0, x 3))
    (ha : LinearIndependent F a) :
    TensorRank.tensorRank T ≤ r ^ 2 * s ^ 2 := by
  rw [← tensorRank_univ_eq_tensorRank]
  exact example3_fragmentation_order4 a b c d (toUnivTensor T)
    (fun x => hT₁ (fun i => x ⟨i, Finset.mem_univ i⟩))
    (fun x => hT₂ (fun i => x ⟨i, Finset.mem_univ i⟩))
    ha

/-- Example 3.2 of `arXiv:2310.11356v1` stated directly on `Combinatorics.partitionRank`: if
`¬(P ≤ Q)`, then `Fintype.card α ≤ Combinatorics.partitionRank {Q} (ofUnivTensor (deltaPart F P))`.
-/
theorem example2_single_partition_lower_bound_canonical
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P Q : Finpartition (Finset.univ : Finset ι)}
    (hNotLe : ¬(P ≤ Q))
    {F : Type*} [Field F] {α : Type*} [Fintype α] [Nonempty α] [DecidableEq α] :
    Fintype.card α ≤
      Combinatorics.partitionRank ({Q} : Set (Finpartition (Finset.univ : Finset ι)))
        (ofUnivTensor (deltaPart F (α := α) P)) := by
  rw [← Finset.coe_singleton, ← rRank_univ_eq_combinatorics_partitionRank]
  exact example2_single_partition_lower_bound hNotLe

/-- Example 3.3 of `arXiv:2310.11356v1` stated directly on `Combinatorics.partitionRank`: if `P`
has a part `J₀` contained in no part of any partition in the nonempty family `R`, then
`Fintype.card α ≤ Combinatorics.partitionRank (R : Set _) (ofUnivTensor (deltaPart F P))`. -/
theorem example3_not_contained_part_lower_bound_canonical
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Finpartition (Finset.univ : Finset ι)}
    {R : Finset (Finpartition (Finset.univ : Finset ι))} (hR : R.Nonempty)
    {J₀ : Finset ι} (hJ₀ : J₀ ∈ P.parts)
    (hNotSub : ∀ Q ∈ R, ∀ J ∈ Q.parts, ¬(J₀ ⊆ J))
    {F : Type*} [Field F] {α : Type*} [Fintype α] [Nonempty α] [DecidableEq α] :
    Fintype.card α ≤
      Combinatorics.partitionRank (R : Set (Finpartition (Finset.univ : Finset ι)))
        (ofUnivTensor (deltaPart F (α := α) P)) := by
  rw [← rRank_univ_eq_combinatorics_partitionRank]
  exact example3_not_contained_part_lower_bound hR hJ₀ hNotSub

/-- Non-degenerate order-4 canonical witness on `(Fin 4 → Fin 2) → ℚ` instantiating
`main_theorem_canonical`, `diagonal_bound_theorem_canonical`, and
`bounded_tensor_rank_corollary_canonical` directly on `Combinatorics.partitionRank` and
`TensorRank.tensorRank`. -/
theorem nonvacuity_main_theorem_canonical :
    (∃ T : (Fin 4 → Fin 2) → ℚ,
      Combinatorics.partitionRank
          ({part0_123} : Set (Finpartition (Finset.univ : Finset (Fin 4)))) T = 1 ∧
      (2 : ℝ) ^ cExp 4 ≤
        (Combinatorics.partitionRank
          ({part01_23, part02_13} : Set (Finpartition (Finset.univ : Finset (Fin 4))))
          T : ℝ)) ∧
    ((2 : ℝ) ^ cExp 4 ≤
      (Combinatorics.partitionRank
        ({part01_23, part02_13} : Set (Finpartition (Finset.univ : Finset (Fin 4))))
        (ofUnivTensor (deltaPart ℚ (α := Fin 2) part0_123)) : ℝ)) ∧
    (∃ C : ℕ, ∀ T : (Fin 4 → Fin 2) → ℚ,
      Combinatorics.partitionRank
          ({part01_23} : Set (Finpartition (Finset.univ : Finset (Fin 4)))) T ≤ 1 →
      Combinatorics.partitionRank
          ({part02_13} : Set (Finpartition (Finset.univ : Finset (Fin 4)))) T ≤ 1 →
      Combinatorics.partitionRank
          (R_tr (Finset.univ : Finset (Fin 4)) :
            Set (Finpartition (Finset.univ : Finset (Fin 4)))) T ≤ C ∧
        TensorRank.tensorRank T ≤ C) := by
  have h12 :
      part01_23 ⊓ part02_13 = (⊥ : Finpartition (Finset.univ : Finset (Fin 4))) :=
    nonvacuity_order4_naslund.1
  have hNotRef0 :
      ¬ FamilyRefines ({part0_123} : Finset (Finpartition (Finset.univ : Finset (Fin 4))))
          {part01_23, part02_13} :=
    nonvacuity_order4_naslund.2
  have hBranch1 :
      ∃ T : (Fin 4 → Fin 2) → ℚ,
        Combinatorics.partitionRank
            ({part0_123} : Set (Finpartition (Finset.univ : Finset (Fin 4)))) T = 1 ∧
        (2 : ℝ) ^ cExp 4 ≤
          (Combinatorics.partitionRank
            ({part01_23, part02_13} : Set (Finpartition (Finset.univ : Finset (Fin 4))))
            T : ℝ) := by
    let R_fam1 : Fin 1 → Finset (Finpartition (Finset.univ : Finset (Fin 4))) :=
      fun _ => {part0_123}
    have hR_fam1 : ∀ i, (R_fam1 i).Nonempty := fun _ => Finset.singleton_nonempty _
    have hR1 : ({part01_23, part02_13} :
        Finset (Finpartition (Finset.univ : Finset (Fin 4)))).Nonempty :=
      ⟨part01_23, Finset.mem_insert_self _ _⟩
    have hNotRef1 : ¬ FamilyRefines (familyInfFin R_fam1) {part01_23, part02_13} := by
      simpa [R_fam1, familyInfFin_one] using hNotRef0
    rcases (main_theorem_canonical.{0} (by omega : 2 ≤ 4) (by omega : 1 ≤ 1)
        R_fam1 hR_fam1 {part01_23, part02_13} hR1).1 hNotRef1 (by omega : 1 ≤ 2) (F := ℚ) with
      ⟨T, hT1, hT2⟩
    refine ⟨T, ?_, ?_⟩
    · have h0 := hT1 0
      simpa [R_fam1] using h0
    · simpa [Finset.coe_insert, Finset.coe_singleton] using hT2
  have hDiag :
      (2 : ℝ) ^ cExp 4 ≤
        (Combinatorics.partitionRank
          ({part01_23, part02_13} : Set (Finpartition (Finset.univ : Finset (Fin 4))))
          (ofUnivTensor (deltaPart ℚ (α := Fin 2) part0_123)) : ℝ) := by
    have hR1 : ({part01_23, part02_13} :
        Finset (Finpartition (Finset.univ : Finset (Fin 4)))).Nonempty :=
      ⟨part01_23, Finset.mem_insert_self _ _⟩
    have hNotLe : ∀ Q ∈ ({part01_23, part02_13} :
        Finset (Finpartition (Finset.univ : Finset (Fin 4)))), ¬(part0_123 ≤ Q) := by
      intro Q hQ hle
      apply hNotRef0
      rw [familyRefines_def]
      intro P hP
      rw [Finset.mem_singleton.mp hP]
      exact ⟨Q, hQ, hle⟩
    have hd := diagonal_bound_theorem_canonical (by omega : 2 ≤ 4) (by omega : 1 ≤ 2)
      part0_123 hR1 hNotLe (F := ℚ)
    simpa [Finset.coe_insert, Finset.coe_singleton] using hd
  have hBranch2 :
      ∃ C : ℕ, ∀ T : (Fin 4 → Fin 2) → ℚ,
        Combinatorics.partitionRank
            ({part01_23} : Set (Finpartition (Finset.univ : Finset (Fin 4)))) T ≤ 1 →
        Combinatorics.partitionRank
            ({part02_13} : Set (Finpartition (Finset.univ : Finset (Fin 4)))) T ≤ 1 →
        Combinatorics.partitionRank
            (R_tr (Finset.univ : Finset (Fin 4)) :
              Set (Finpartition (Finset.univ : Finset (Fin 4)))) T ≤ C ∧
          TensorRank.tensorRank T ≤ C := by
    let R_fam2 : Fin 2 → Finset (Finpartition (Finset.univ : Finset (Fin 4))) :=
      fun i => if i = 0 then {part01_23} else {part02_13}
    have hR_fam2 : ∀ i, (R_fam2 i).Nonempty := by
      intro i
      fin_cases i <;> simp [R_fam2]
    have hDisc : ∀ P : Fin 2 → Finpartition (Finset.univ : Finset (Fin 4)),
        (∀ i, P i ∈ R_fam2 i) → Finset.univ.inf P = ⊥ := by
      intro P hP
      have hP0 : P 0 = part01_23 := by simpa [R_fam2] using hP 0
      have hP1 : P 1 = part02_13 := by simpa [R_fam2] using hP 1
      have huniv : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
      rw [huniv, Finset.inf_insert, Finset.inf_singleton, hP0, hP1]
      exact h12
    have hRef2 : FamilyRefines (familyInfFin R_fam2) (R_tr (Finset.univ : Finset (Fin 4))) := by
      rw [familyRefines_def]
      intro P hP
      rcases (mem_familyInfFin (by omega : 1 ≤ 2) R_fam2).mp hP with ⟨Q, hQ, rfl⟩
      refine ⟨⊥, mem_R_tr.mpr rfl, ?_⟩
      rw [hDisc Q hQ]
    have hRtr : (R_tr (Finset.univ : Finset (Fin 4))).Nonempty := ⟨⊥, mem_R_tr.mpr rfl⟩
    let k : Fin 2 → ℕ := fun _ => 1
    rcases (main_theorem_canonical.{0} (by omega : 2 ≤ 4) (by omega : 1 ≤ 2)
        R_fam2 hR_fam2 (R_tr Finset.univ) hRtr).2 hRef2 k with ⟨C₁, hC₁⟩
    rcases bounded_tensor_rank_corollary_canonical.{0} (by omega : 2 ≤ 4) (by omega : 1 ≤ 2)
        R_fam2 hR_fam2 hDisc k with ⟨C₂, hC₂⟩
    refine ⟨max C₁ C₂, fun T hT0 hT1 => ?_⟩
    have hT : ∀ i : Fin 2, Combinatorics.partitionRank
        (R_fam2 i : Set (Finpartition (Finset.univ : Finset (Fin 4)))) T ≤ k i := by
      intro i
      fin_cases i
      · simpa [R_fam2, k] using hT0
      · simpa [R_fam2, k] using hT1
    exact ⟨(hC₁ (F := ℚ) (n := fun _ => 2) T hT).trans (le_max_left _ _),
      (hC₂ (F := ℚ) (n := fun _ => 2) T hT).trans (le_max_right _ _)⟩
  exact ⟨hBranch1, hDiag, hBranch2⟩

end CanonicalMainResults

end

end Papers.arxiv_2310_11356
