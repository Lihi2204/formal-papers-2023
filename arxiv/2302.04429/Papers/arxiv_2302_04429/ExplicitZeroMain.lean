module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masahiro Watanabe, "On the calculation of
   the ramified Siegel series", arXiv:2302.04429 (v2), https://arxiv.org/abs/2302.04429, DOI:
   https://doi.org/10.1007/s40993-026-00708-3. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_04429.ExplicitZero
import PaperLib.NumberTheory.LocalField.WeilConstant

/-!
# Explicit $t = 0$ Ramified Siegel Series Formulas (Theorems 1.1, 4.1, and 4.2)

This module completes the reindexing of the $t = 0$ contributing orbit sum over ordered
$\sigma$-stable partitions and proves the explicit combinatorial formulas for $S_0(B, s)^\chi$
(the $t = 0$ specialization of `v2` Theorems 1.1 and 4.1, corresponding to `v1` Theorems 1.1 and
4.1) and $S_0(B, s)^{\mathbf{1}}$ (`v2` Theorem 4.2) of Masahiro Watanabe, *On the calculation of
the ramified Siegel series* (`arXiv:2302.04429v2`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2302_04429.siegelSeries_zero_reindexed`: general-character reindexing of
  $S_0(B, s)^\omega$ into involutions $\sigma$, ordered $\sigma$-stable partitions $L$, step
  vectors $\nu$, and fixed-point column sums over $\{1, \delta\}$.
- `Papers.arxiv_2302_04429.siegelSeries_zero_chi_explicit_diag`,
  `Papers.arxiv_2302_04429.siegelSeries_zero_chi_explicit`,
  `Papers.arxiv_2302_04429.siegelSeries_zero_chi_exists_explicit`: **$t = 0$ specialization of
  `v2` Theorems 1.1 and 4.1** (`v1` Theorems 1.1 and 4.1) giving
  $S_0(B, s)^\chi = \text{explicitSiegelZeroChi}$ for diagonal, congruent, and arbitrary integral
  nondegenerate $B \in \mathrm{Sym}_n(\mathfrak{o}_F) \cap S_n(F)$.
- `Papers.arxiv_2302_04429.siegelSeries_zero_triv_explicit_diag`,
  `Papers.arxiv_2302_04429.siegelSeries_zero_triv_explicit_diag_of_conductor_zero`,
  `Papers.arxiv_2302_04429.siegelSeries_zero_triv_explicit`,
  `Papers.arxiv_2302_04429.siegelSeries_zero_triv_exists_explicit`: **`v2` Theorem 4.2** giving
  $S_0(B, s)^{\mathbf{1}} = \text{explicitSiegelZeroTriv}$ for diagonal, congruent, and
  arbitrary integral nondegenerate $B \in \mathrm{Sym}_n(\mathfrak{o}_F) \cap S_n(F)$.

## Source correspondence

- `On_the_calculation_of_the_ramified_Siegel_series_250901.tex`
  lines 218–237 (`v2` Theorem 1.1 for $S_t(B, s)^\chi$, specialized to $t = 0$), lines 871–893
  (`v2` Theorem 4.1 `\label{mainthm}` for $S_t(B, s)^\chi$, specialized to $t = 0$), lines
  895–1232 (reindexing over $(\sigma, I, \{\nu\})$ at lines 896–992, exponent recombination at
  lines 949–959 and 1222–1231, and proof of Theorem 4.1), and lines 1261–1330 (`v2` Theorem 4.2
  for $S_0(B, s)^{\mathbf{1}}$ at lines 1261–1297 and proof with $\omega = \mathbf{1}$ fixed-point
  column sum evaluation at lines 1298–1330).
-/

public section

namespace Papers.arxiv_2302_04429

open IsLocalRing IsNonarchimedeanLocalField Matrix MeasureTheory TauCeti
open scoped ValuativeRel

section ReindexingHelpers

private lemma tailTriangular_eq_cast_local (m : ℕ) :
    ((m * (m + 1) / 2 : ℕ) : ℂ) = (1 / 2 : ℂ) * (m : ℂ) * ((m : ℂ) + 1) := by
  have heven : 2 ∣ m * (m + 1) := (Nat.even_mul_succ_self m).two_dvd
  have hnat : ((m * (m + 1) / 2 : ℕ) : ℂ) * 2 = ((m * (m + 1) : ℕ) : ℂ) := by
    exact_mod_cast Nat.div_mul_cancel heven
  push_cast at hnat
  linear_combination hnat / 2

private lemma strictMono_partialSum_nu {k : ℕ} {ν : Fin k → ℤ}
    (hpos : ∀ l : Fin k, 1 ≤ l.val → 0 < ν l) :
    StrictMono (fun l : Fin k ↦ ∑ m ∈ Finset.univ.filter (· ≤ l), ν m) := by
  intro l₁ l₂ hlt
  have hsub : Finset.univ.filter (· ≤ l₁) ⊆ Finset.univ.filter (· ≤ l₂) := fun m hm ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hm).2.trans hlt.le⟩
  rw [← sub_pos, ← Finset.sum_sdiff_eq_sub hsub]
  refine Finset.sum_pos (fun m hm ↦ ?_) ⟨l₂, Finset.mem_sdiff.mpr ?_⟩
  · have hm' := Finset.mem_sdiff.mp hm
    have hm_lt : l₁ < m :=
      not_le.mp (fun hle ↦ hm'.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩))
    exact hpos m (by omega)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, le_refl, not_le, hlt, and_self]

private lemma biUnion_blocks_eq_univ_local {n : ℕ} {σ : Equiv.Perm (Fin n)}
    {L : List (Finset (Fin n))} (hL : IsSigmaPartition σ L) :
    (Finset.univ : Finset (Fin L.length)).biUnion (fun l ↦ L[l]) = Finset.univ := by
  ext i
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
  rw [← mem_foldr_union_iff, ((isSigmaPartition_def σ L).mp hL).2.2.2]
  exact Finset.mem_univ i

private lemma pairwiseDisjoint_blocks_local {n : ℕ} {σ : Equiv.Perm (Fin n)}
    {L : List (Finset (Fin n))} (hL : IsSigmaPartition σ L) :
    Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin L.length)))
      (fun l : Fin L.length ↦ L[l]) := by
  have hdisj := List.pairwise_iff_getElem.mp ((isSigmaPartition_def σ L).mp hL).2.1
  intro l₁ _ l₂ _ hne
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
  · exact hdisj l₁.val l₂.val l₁.isLt l₂.isLt hlt
  · exact (hdisj l₂.val l₁.val l₂.isLt l₁.isLt hgt).symm

private lemma iwahoriTailPart_lnToH_card {n : ℕ} {σ : Equiv.Perm (Fin n)}
    {e : Fin n → ℤ} {L : List (Finset (Fin n))} (hL : IsSigmaPartition σ L)
    {ν : Fin L.length → ℤ} (hν : ν ∈ nuIndexSet σ L L.length e)
    (hcard : (Finset.univ.image (lnToH L ν)).card = L.length)
    (hval : ∀ l : Fin L.length,
      iwahoriSortedValues (lnToH L ν) (l.cast hcard.symm) =
        ∑ m ∈ Finset.univ.filter (· ≤ l), ν m)
    (l : Fin L.length) :
    (iwahoriTailPart (lnToH L ν) (l.cast hcard.symm)).card = tailCount L l.val := by
  have hlam_strict := strictMono_partialSum_nu (mem_nuIndexSet_iff.mp hν).1
  have hcov (i : Fin n) : ∃ m : Fin L.length, i ∈ L[m] := by
    rw [← mem_foldr_union_iff, ((isSigmaPartition_def σ L).mp hL).2.2.2]
    exact Finset.mem_univ i
  have htail : iwahoriTailPart (lnToH L ν) (l.cast hcard.symm) =
      (Finset.univ.filter (fun m : Fin L.length ↦ l.val ≤ m.val)).biUnion (fun m ↦ L[m]) := by
    ext i
    rw [mem_iwahoriTailPart_iff, hval l, Finset.mem_biUnion]
    constructor
    · intro hi
      obtain ⟨m, hm⟩ := hcov i
      rw [lnToH_of_mem hL ν hm] at hi
      exact ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlam_strict.le_iff_le.mp hi⟩, hm⟩
    · rintro ⟨m, hm, him⟩
      rw [lnToH_of_mem hL ν him]
      exact hlam_strict.monotone (Fin.le_def.mpr (Finset.mem_filter.mp hm).2)
  rw [htail, Finset.card_biUnion (fun a _ b _ hab ↦
    pairwiseDisjoint_blocks_local hL (Finset.mem_coe.mpr (Finset.mem_univ a))
      (Finset.mem_coe.mpr (Finset.mem_univ b)) hab)]
  rw [Finset.sum_filter, tailCount_def, sum_map_drop_eq]

private lemma iwahoriLevelStep_lnToH_eq {n : ℕ} {L : List (Finset (Fin n))}
    (ν : Fin L.length → ℤ) (hcard : (Finset.univ.image (lnToH L ν)).card = L.length)
    (hval : ∀ l : Fin L.length,
      iwahoriSortedValues (lnToH L ν) (l.cast hcard.symm) =
        ∑ m ∈ Finset.univ.filter (· ≤ l), ν m)
    (l : Fin L.length) :
    iwahoriLevelStep (lnToH L ν) (l.cast hcard.symm) = ν l := by
  rw [iwahoriLevelStep_def]
  by_cases hl0 : (l.cast hcard.symm).val = 0
  · rw [ite_eq_left_iff.mpr fun hne ↦ absurd hl0 hne, hval l]
    have hlz : l.val = 0 := hl0
    rw [Finset.sum_eq_single l]
    · intro b hb hne; exfalso
      have hle : b.val ≤ 0 := hlz ▸ (Finset.mem_filter.mp hb).2
      exact hne (Fin.ext (by omega))
    · intro hnot
      exact (hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩)).elim
  · rw [ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hl0]
    have hl_pos : 1 ≤ l.val := by have hne : l.val ≠ 0 := hl0; omega
    let l' : Fin L.length := ⟨l.val - 1, by omega⟩
    have h_prev : (⟨(l.cast hcard.symm).val - 1, by
        have := (l.cast hcard.symm).isLt; omega⟩ :
        Fin (Finset.univ.image (lnToH L ν)).card) = l'.cast hcard.symm := rfl
    rw [h_prev, hval l, hval l']
    have hsub : Finset.univ.filter (· ≤ l') ⊆ Finset.univ.filter (· ≤ l) := fun m hm ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        Fin.le_def.mpr (by
          have hm_le : m.val ≤ l'.val := (Finset.mem_filter.mp hm).2
          dsimp [l'] at hm_le; change m.val ≤ l.val; omega)⟩
    rw [← Finset.sum_sdiff_eq_sub hsub]
    have hsdiff : Finset.univ.filter (· ≤ l) \ Finset.univ.filter (· ≤ l') = {l} := by
      ext m
      simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_singleton, Fin.le_def, Fin.ext_iff, l']
      omega
    rw [hsdiff, Finset.sum_singleton]

private lemma sum_lnToH_eq_sum_nu_mul_tailCount {n : ℕ} {σ : Equiv.Perm (Fin n)}
    {L : List (Finset (Fin n))} (hL : IsSigmaPartition σ L) (ν : Fin L.length → ℤ) :
    ∑ i : Fin n, lnToH L ν i = ∑ l : Fin L.length, ν l * (tailCount L l.val : ℤ) := by
  rw [← biUnion_blocks_eq_univ_local hL, Finset.sum_biUnion (pairwiseDisjoint_blocks_local hL)]
  have hblock (m : Fin L.length) :
      (∑ i ∈ L[m], lnToH L ν i) =
        ∑ l : Fin L.length, if l.val ≤ m.val then ν l * (L[m].card : ℤ) else 0 := by
    rw [Finset.sum_congr rfl fun i hi ↦ lnToH_of_mem hL ν hi, Finset.sum_const, nsmul_eq_mul,
      Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    by_cases hlm : l ≤ m
    · have hlm' : l.val ≤ m.val := hlm
      rw [ite_eq_left hlm, ite_eq_left hlm', mul_comm]
    · have hlm' : ¬ l.val ≤ m.val := hlm
      rw [ite_eq_right hlm, ite_eq_right hlm', mul_zero]
  simp_rw [hblock]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have htc : (tailCount L l.val : ℤ) =
      ∑ m : Fin L.length, if l.val ≤ m.val then (L[m].card : ℤ) else 0 := by
    rw [tailCount_def, sum_map_drop_eq, Nat.cast_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    split_ifs <;> simp
  rw [htc, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  split_ifs <;> ring

private lemma sum_expInv_lnToH_eq {n : ℕ} {L : List (Finset (Fin n))} (ν : Fin L.length → ℤ)
    (hcard : (Finset.univ.image (lnToH L ν)).card = L.length)
    (hpart_eq : ∀ l : Fin L.length, iwahoriLevelPart (lnToH L ν) (l.cast hcard.symm) = L[l]) :
    (∑ l : Fin (Finset.univ.image (lnToH L ν)).card,
      ((iwahoriLevelPart (lnToH L ν) l ×ˢ
        (Finset.univ.filter fun j : Fin n ↦
          ∃ k < l, j ∈ iwahoriLevelPart (lnToH L ν) k)).filter
          fun p : Fin n × Fin n ↦ p.2 < p.1).card) =
      partitionInversion L := by
  let eL : Fin L.length ≃ Fin (Finset.univ.image (lnToH L ν)).card :=
    (Fin.castOrderIso hcard.symm).toEquiv
  refine (Fintype.sum_equiv eL.symm _ (fun l ↦
    (((L.getD l.val ∅) ×ˢ ((L.take l.val).foldr (· ∪ ·) ∅)).filter
      fun p : Fin n × Fin n ↦ p.2 < p.1).card) fun l' ↦ ?_).trans
    (by
      rw [Fin.sum_univ_eq_sum_range (fun k : ℕ ↦
        (((L.getD k ∅) ×ˢ ((L.take k).foldr (· ∪ ·) ∅)).filter
          fun p : Fin n × Fin n ↦ p.2 < p.1).card) L.length,
        partitionInversion_def])
  have h1 : iwahoriLevelPart (lnToH L ν) l' = L.getD (eL.symm l').val ∅ := by
    rw [List.getD_eq_getElem _ _ (eL.symm l').isLt,
      show L[(eL.symm l').val] = L[eL.symm l'] from rfl, ← hpart_eq (eL.symm l')]
    congr 1
  have h2 : (Finset.univ.filter fun j : Fin n ↦
      ∃ k < l', j ∈ iwahoriLevelPart (lnToH L ν) k) =
      (L.take (eL.symm l').val).foldr (· ∪ ·) ∅ := by
    ext j
    rw [Finset.mem_filter, mem_foldr_take_iff]
    simp only [Finset.mem_univ, true_and]
    constructor
    · rintro ⟨k, hk, hjk⟩
      refine ⟨eL.symm k, hk, ?_⟩
      rw [← hpart_eq (eL.symm k), show (eL.symm k).cast hcard.symm = k from eL.apply_symm_apply k]
      exact hjk
    · rintro ⟨k, hk, hjk⟩
      refine ⟨eL k, hk, ?_⟩
      rw [← hpart_eq k] at hjk; exact hjk
  rw [h1, h2]

private lemma sum_permInv_lnToH_eq {n : ℕ} (σ : Equiv.Perm (Fin n))
    {L : List (Finset (Fin n))} (ν : Fin L.length → ℤ)
    (hcard : (Finset.univ.image (lnToH L ν)).card = L.length)
    (hpart_eq : ∀ l : Fin L.length, iwahoriLevelPart (lnToH L ν) (l.cast hcard.symm) = L[l]) :
    (∑ l : Fin (Finset.univ.image (lnToH L ν)).card,
      ((iwahoriLevelPart (lnToH L ν) l ×ˢ iwahoriLevelPart (lnToH L ν) l).filter
        fun p : Fin n × Fin n ↦ p.1 < p.2 ∧ p.2 < σ p.1 ∧ σ p.2 < σ p.1).card) =
      sigmaCrossing σ L := by
  let eL : Fin L.length ≃ Fin (Finset.univ.image (lnToH L ν)).card :=
    (Fin.castOrderIso hcard.symm).toEquiv
  refine (Fintype.sum_equiv eL.symm _ (fun l ↦
    (((L.getD l.val ∅) ×ˢ (L.getD l.val ∅)).filter
      fun p : Fin n × Fin n ↦ p.1 < p.2 ∧ p.2 < σ p.1 ∧ σ p.2 < σ p.1).card) fun l' ↦ ?_).trans
    (by
      rw [Fin.sum_univ_eq_sum_range (fun k : ℕ ↦
        (((L.getD k ∅) ×ˢ (L.getD k ∅)).filter
          fun p : Fin n × Fin n ↦ p.1 < p.2 ∧ p.2 < σ p.1 ∧ σ p.2 < σ p.1).card) L.length,
        sigmaCrossing_def])
  have h1 : iwahoriLevelPart (lnToH L ν) l' = L.getD (eL.symm l').val ∅ := by
    rw [List.getD_eq_getElem _ _ (eL.symm l').isLt,
      show L[(eL.symm l').val] = L[eL.symm l'] from rfl, ← hpart_eq (eL.symm l')]
    congr 1
  rw [h1]

private lemma prod_fixed_blocks_eq {n : ℕ} (σ : Equiv.Perm (Fin n))
    {L : List (Finset (Fin n))} (hL : IsSigmaPartition σ L) (f : Fin n → ℂ) :
    (∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ σ i = i), f i) =
      ∏ l : Fin L.length, ∏ i ∈ (L.getD l.val ∅).filter (fun i ↦ σ i = i), f i := by
  have hfilt : Finset.univ.filter (fun i : Fin n ↦ σ i = i) =
      (Finset.univ : Finset (Fin L.length)).biUnion (fun l ↦ L[l].filter (fun i ↦ σ i = i)) := by
    rw [← biUnion_blocks_eq_univ_local hL, Finset.filter_biUnion]
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin L.length)))
      (fun l : Fin L.length ↦ L[l].filter (fun i ↦ σ i = i)) :=
    fun l₁ hl₁ l₂ hl₂ hne ↦
      (pairwiseDisjoint_blocks_local hL hl₁ hl₂ hne).mono
        (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  rw [hfilt, Finset.prod_biUnion hdisj]
  refine Finset.prod_congr rfl fun l _ ↦ ?_
  rw [List.getD_eq_getElem _ _ l.isLt]; rfl

private lemma sum_card_fixed_blocks_eq {n : ℕ} (σ : Equiv.Perm (Fin n))
    {L : List (Finset (Fin n))} (hL : IsSigmaPartition σ L) :
    (∑ l : Fin L.length, ((L.getD l.val ∅).filter (fun i ↦ σ i = i)).card) = fixedCount σ := by
  have hfilt : Finset.univ.filter (fun i : Fin n ↦ σ i = i) =
      (Finset.univ : Finset (Fin L.length)).biUnion (fun l ↦ L[l].filter (fun i ↦ σ i = i)) := by
    rw [← biUnion_blocks_eq_univ_local hL, Finset.filter_biUnion]
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin L.length)))
      (fun l : Fin L.length ↦ L[l].filter (fun i ↦ σ i = i)) :=
    fun l₁ hl₁ l₂ hl₂ hne ↦
      (pairwiseDisjoint_blocks_local hL hl₁ hl₂ hne).mono
        (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  rw [fixedCount_def, hfilt, Finset.card_biUnion hdisj]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [List.getD_eq_getElem _ _ l.isLt]; rfl

private lemma prod_cpow_eq_cpow_sum_local {ι : Type*} (S : Finset ι) {z : ℂ} (hz : z ≠ 0)
    (f : ι → ℂ) : (∏ k ∈ S, z ^ f k) = z ^ (∑ k ∈ S, f k) := by
  induction S using Finset.cons_induction with
  | empty => simp
  | cons a s _ ih => rw [Finset.prod_cons, Finset.sum_cons, ih, ← Complex.cpow_add _ _ hz]

private lemma prod_zpow_eq_zpow_sum_local {ι : Type*} (S : Finset ι) {z : ℂ} (hz : z ≠ 0)
    (f : ι → ℤ) : (∏ k ∈ S, z ^ f k) = z ^ (∑ k ∈ S, f k) := by
  induction S using Finset.cons_induction with
  | empty => simp
  | cons a s _ ih => rw [Finset.prod_cons, Finset.sum_cons, ih, ← zpow_add₀ hz]

private lemma cpow_twoCycleExp_add_fixed_eq_rhoTildeTwo {n : ℕ} {σ : Equiv.Perm (Fin n)}
    (hσ : σ ∈ involutionSet n) {L : List (Finset (Fin n))} (hL : IsSigmaPartition σ L)
    {e : Fin n → ℤ} {ν : Fin L.length → ℤ} (hν : ν ∈ nuIndexSet σ L L.length e)
    {q : ℂ} (hq_ne : q ≠ 0) (s : ℂ) :
    let lam : Fin L.length → ℤ := fun l ↦ ∑ m ∈ Finset.univ.filter (· ≤ l), ν m
    q ^ (twoCycleExp σ (lnToH L ν) e : ℂ) *
      (∏ l : Fin L.length,
        q ^ ((1 / 2 : ℂ) * (ν l : ℂ) * (tailCount L l.val : ℂ) *
            (2 * s - 1 - (tailCount L l.val : ℂ)))) *
      (∏ l : Fin L.length,
        q ^ (∑ i ∈ (L.getD l.val ∅).filter (fun i ↦ σ i = i),
          (((fixedOffDiagExpTwo e i (lam l) + min (e i + lam l) 0 : ℤ) : ℂ) / 2))) =
      ∏ l : Fin L.length,
        q ^ ((1 / 2 : ℂ) * (ν l : ℂ) * (tailCount L l.val : ℂ) *
            (2 * s - 1 - (tailCount L l.val : ℂ)) +
          (rhoTildeTwo σ (L.getD l.val ∅) e (lam l) : ℂ) / 2) := by
  intro lam
  have hh : ∀ (l : Fin L.length) (i : Fin n), i ∈ L[l] → lnToH L ν i = lam l :=
    fun l i hi ↦ lnToH_of_mem hL ν hi
  have hb : ∀ l : Fin L.length, -blockLowerBound σ L[l] e ≤ lam l := fun l ↦ by
    have h1 := ((mem_nuIndexSet_iff.mp hν).2 l).1
    rwa [List.getD_eq_getElem _ _ l.isLt] at h1
  have hrecomb := two_mul_twoCycleExp_add_fixed_eq_sum_rhoTildeTwo hσ hL e lam
    (lnToH L ν) hh hb
  have hrho_exp :
      (twoCycleExp σ (lnToH L ν) e : ℂ) +
        ∑ l : Fin L.length, ∑ i ∈ (L.getD l.val ∅).filter (fun i ↦ σ i = i),
          (((fixedOffDiagExpTwo e i (lam l) + min (e i + lam l) 0 : ℤ) : ℂ) / 2) =
        ∑ l : Fin L.length, (rhoTildeTwo σ (L.getD l.val ∅) e (lam l) : ℂ) / 2 := by
    have hrecomb_c : (2 : ℂ) * (twoCycleExp σ (lnToH L ν) e : ℂ) +
        ∑ l : Fin L.length, ∑ i ∈ (L.getD l.val ∅).filter (fun i ↦ σ i = i),
          ((fixedOffDiagExpTwo e i (lam l) + min (e i + lam l) 0 : ℤ) : ℂ) =
        ∑ l : Fin L.length, (rhoTildeTwo σ (L.getD l.val ∅) e (lam l) : ℂ) := by
      have hc := Int.cast_inj (α := ℂ).mpr hrecomb
      push_cast at hc
      refine (Eq.trans ?_ hc).trans ?_
      · congr 1; refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [List.getD_eq_getElem _ _ l.isLt]
        exact Finset.sum_congr rfl fun i _ ↦ Int.cast_add _ _
      · refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [List.getD_eq_getElem _ _ l.isLt]; rfl
    rw [← Finset.sum_div]
    simp_rw [← Finset.sum_div]
    linear_combination hrecomb_c / 2
  rw [prod_cpow_eq_cpow_sum_local Finset.univ hq_ne,
    prod_cpow_eq_cpow_sum_local Finset.univ hq_ne,
    prod_cpow_eq_cpow_sum_local Finset.univ hq_ne,
    ← Complex.cpow_add _ _ hq_ne, ← Complex.cpow_add _ _ hq_ne]
  congr 1
  rw [Finset.sum_add_distrib, ← hrho_exp]
  ring

private lemma sum_nuIndexSet_recombine {F : Type*} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [MeasurableSpace F] [BorelSpace F] [DecidableEq 𝒪[F]ˣ]
    {δ : 𝒪[F]ˣ} {ϖ : Fˣ} {n : ℕ} {ψ : AddChar F ℂ}
    {σ : Equiv.Perm (Fin n)} (hσ : σ ∈ involutionSet n)
    {L : List (Finset (Fin n))} (hL : L ∈ sigmaPartitions n σ)
    (α : Fin n → 𝒪[F]ˣ) (e : Fin n → ℤ) (s : ℂ)
    (w : 𝒪[F]ˣ → ℂ) (w_varpi c : ℂ) (ξ : Fin n → ℤ → ℂ)
    (hcol_eval : ∀ (i : Fin n) (lam : ℤ),
      (∑ x ∈ ({1, δ} : Finset 𝒪[F]ˣ), fixedColumnTerm ψ ϖ α e i lam w x) =
        c * (Nat.card 𝓀[F] : ℂ) ^
            (((fixedOffDiagExpTwo e i lam + min (e i + lam) 0 : ℤ) : ℂ) / 2) *
          ξ i lam) :
    let q : ℕ := Nat.card 𝓀[F]
    (∑ ν ∈ nuIndexSet σ L L.length e,
      (q : ℂ) ^ (twoCycleExp σ (lnToH L ν) e : ℂ) *
      ∏ l : Fin L.length,
        let lam : ℤ := ∑ m ∈ Finset.univ.filter (· ≤ l), ν m
        w_varpi ^ (ν l * (tailCount L l.val : ℤ)) *
        (q : ℂ) ^ ((1 / 2 : ℂ) * (ν l : ℂ) * (tailCount L l.val : ℂ) *
            (2 * s - 1 - (tailCount L l.val : ℂ))) *
        ∏ i ∈ (L.getD l.val ∅).filter (fun i ↦ σ i = i),
          ∑ x ∈ ({1, δ} : Finset 𝒪[F]ˣ), fixedColumnTerm ψ ϖ α e i lam w x) =
      c ^ fixedCount σ *
      ∑ ν ∈ nuIndexSet σ L L.length e,
        ∏ l : Fin L.length,
          let lam : ℤ := ∑ m ∈ Finset.univ.filter (· ≤ l), ν m
          w_varpi ^ (ν l * (tailCount L l.val : ℤ)) *
          (q : ℂ) ^ ((1 / 2 : ℂ) * (ν l : ℂ) * (tailCount L l.val : ℂ) *
              (2 * s - 1 - (tailCount L l.val : ℂ)) +
            (rhoTildeTwo σ (L.getD l.val ∅) e lam : ℂ) / 2) *
          ∏ i ∈ (L.getD l.val ∅).filter (fun i ↦ σ i = i), ξ i lam := by
  intro q
  have hq_ne : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.card_pos (α := 𝓀[F])).ne'
  have hpart : IsSigmaPartition σ L := mem_sigmaPartitions_iff.mp hL
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun ν hν ↦ ?_
  dsimp only
  have hcol (l : Fin L.length) :
      (∏ i ∈ (L.getD l.val ∅).filter (fun i ↦ σ i = i),
        ∑ x ∈ ({1, δ} : Finset 𝒪[F]ˣ),
          fixedColumnTerm ψ ϖ α e i (∑ m ∈ Finset.univ.filter (· ≤ l), ν m) w x) =
        c ^ ((L.getD l.val ∅).filter (fun i ↦ σ i = i)).card *
          (q : ℂ) ^ (∑ i ∈ (L.getD l.val ∅).filter (fun i ↦ σ i = i),
            (((fixedOffDiagExpTwo e i (∑ m ∈ Finset.univ.filter (· ≤ l), ν m) +
              min (e i + ∑ m ∈ Finset.univ.filter (· ≤ l), ν m) 0 : ℤ) : ℂ) / 2)) *
          ∏ i ∈ (L.getD l.val ∅).filter (fun i ↦ σ i = i),
            ξ i (∑ m ∈ Finset.univ.filter (· ≤ l), ν m) := by
    rw [Finset.prod_congr rfl fun i _ ↦ hcol_eval i _, Finset.prod_mul_distrib,
      Finset.prod_mul_distrib, Finset.prod_const, prod_cpow_eq_cpow_sum_local _ hq_ne]
  have hconst_prod :
      (∏ l : Fin L.length, c ^ ((L.getD l.val ∅).filter (fun i ↦ σ i = i)).card) =
        c ^ fixedCount σ := by
    rw [Finset.prod_pow_eq_pow_sum, sum_card_fixed_blocks_eq σ hpart]
  have hq_merge := cpow_twoCycleExp_add_fixed_eq_rhoTildeTwo hσ hpart hν hq_ne s
  simp_rw [hcol]
  symm
  calc c ^ fixedCount σ *
        ∏ l : Fin L.length,
          w_varpi ^ (ν l * (tailCount L l.val : ℤ)) *
          (q : ℂ) ^ ((1 / 2 : ℂ) * (ν l : ℂ) * (tailCount L l.val : ℂ) *
              (2 * s - 1 - (tailCount L l.val : ℂ)) +
            (rhoTildeTwo σ (L.getD l.val ∅) e
              (∑ m ∈ Finset.univ.filter (· ≤ l), ν m) : ℂ) / 2) *
          ∏ i ∈ (L.getD l.val ∅).filter (fun i ↦ σ i = i),
            ξ i (∑ m ∈ Finset.univ.filter (· ≤ l), ν m)
      = (∏ l : Fin L.length, c ^ ((L.getD l.val ∅).filter (fun i ↦ σ i = i)).card) *
          ((∏ l : Fin L.length, w_varpi ^ (ν l * (tailCount L l.val : ℤ))) *
            (∏ l : Fin L.length,
              (q : ℂ) ^ ((1 / 2 : ℂ) * (ν l : ℂ) * (tailCount L l.val : ℂ) *
                  (2 * s - 1 - (tailCount L l.val : ℂ)) +
                (rhoTildeTwo σ (L.getD l.val ∅) e
                  (∑ m ∈ Finset.univ.filter (· ≤ l), ν m) : ℂ) / 2)) *
            (∏ l : Fin L.length, ∏ i ∈ (L.getD l.val ∅).filter (fun i ↦ σ i = i),
              ξ i (∑ m ∈ Finset.univ.filter (· ≤ l), ν m))) := by
          rw [hconst_prod, Finset.prod_mul_distrib, Finset.prod_mul_distrib]
    _ = _ := by
          rw [← hq_merge]
          simp only [Finset.prod_mul_distrib]
          ring

end ReindexingHelpers

section MainTheorems

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- General-character reindexing of the $t = 0$ ramified Siegel series $S_0(B, s)^\omega$ over
involutions $\sigma$, ordered $\sigma$-stable partitions $L$, step vectors $\nu$, and
fixed-point column sums over $\{1, \delta\}$
(`On_the_calculation_of_the_ramified_Siegel_series_250901.tex:896-992, 1298-1319`). -/
theorem siegelSeries_zero_reindexed [MeasurableSpace F] [BorelSpace F] [DecidableEq 𝒪[F]ˣ]
    (h2u : IsUnit (2 : 𝒪[F])) {δ : 𝒪[F]ˣ} (hδ : ¬ IsSquare δ)
    {ϖ : Fˣ} (hϖ : TauCeti.normalizedValuation F ϖ = .ofAdd 1)
    {n : ℕ} {ψ : AddChar F ℂ} (hψ0 : IsOrderZeroAddChar ψ)
    (ω : Fˣ →* ℂˣ) (hω : ∀ x : Fˣ, ω x ^ 2 = 1)
    (α : Fin n → 𝒪[F]ˣ) (e : Fin n → ℤ) (s : ℂ) :
    let q : ℕ := Nat.card 𝓀[F]
    let B : symSubmodule F n := symDiagonal fun i ↦ ((α i : 𝒪[F]) : F) * (ϖ : F) ^ (e i)
    let w : 𝒪[F]ˣ → ℂ := fun u ↦ (ω (Units.map (Subring.subtype 𝒪[F]).toMonoidHom u) : ℂ)
    siegelSeries h2u ψ ω hω ⟨0, Nat.zero_lt_succ n⟩ B s =
      ∑ σ ∈ involutionSet n,
        (ω (-1) : ℂ) ^ twoCycleCount σ * ((2 : ℂ) ^ fixedCount σ)⁻¹ *
        (1 - (q : ℂ)⁻¹) ^ twoCycleCount σ *
        ∑ L ∈ sigmaPartitions n σ,
          (q : ℂ) ^ (-((twoCycleCount σ + partitionInversion L + sigmaCrossing σ L : ℕ) : ℤ)) *
          ∑ ν ∈ nuIndexSet σ L L.length e,
            (q : ℂ) ^ (twoCycleExp σ (lnToH L ν) e : ℂ) *
            ∏ l : Fin L.length,
              let lam : ℤ := ∑ m ∈ Finset.univ.filter (· ≤ l), ν m
              (ω ϖ : ℂ) ^ (ν l * (tailCount L l.val : ℤ)) *
              (q : ℂ) ^ ((1 / 2 : ℂ) * (ν l : ℂ) * (tailCount L l.val : ℂ) *
                  (2 * s - 1 - (tailCount L l.val : ℂ))) *
              ∏ i ∈ (L.getD l.val ∅).filter (fun i ↦ σ i = i),
                ∑ x ∈ ({1, δ} : Finset 𝒪[F]ˣ), fixedColumnTerm ψ ϖ α e i lam w x := by
  classical
  intro q B w
  have hq_gt : 1 < q := Finite.one_lt_card
  have hq_ne : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h1q_ne : 1 - (q : ℂ)⁻¹ ≠ 0 := by
    intro h0
    have hq1 : ((q : ℂ))⁻¹ = 1 := (sub_eq_zero.mp h0).symm
    have hq1' : (q : ℂ) = 1 := inv_eq_one.mp hq1
    have hq1_n : q = 1 := by exact_mod_cast hq1'
    omega
  rw [siegelSeries_zero_eq_sum h2u hδ hϖ hψ0 ω hω α e s,
    sum_contribZeroFinset_eq δ e (fun σ h ε ↦ orbitTerm ϖ ψ ω B σ h ε s)]
  refine Finset.sum_congr rfl fun σ hσ ↦ ?_
  have hσ_inv : σ * σ = 1 := mem_involutionSet_iff.mp hσ
  have hsum_h :
      (∑ h ∈ HSet σ e, ∑ ε ∈ EpsSet δ σ, orbitTerm ϖ ψ ω B σ h ε s) =
        ∑ h ∈ HSet σ e,
          (ω (-1) : ℂ) ^ twoCycleCount σ * ((2 : ℂ) ^ fixedCount σ)⁻¹ *
          (1 - (q : ℂ)⁻¹) ^ twoCycleCount σ *
          (ω ϖ : ℂ) ^ (∑ i : Fin n, h i) *
          (q : ℂ) ^ (s * ((∑ i : Fin n, h i : ℤ) : ℂ)) *
          (q : ℂ) ^ (-((twoCycleCount σ : ℤ) +
            (∑ l : Fin (Finset.univ.image h).card,
              ((iwahoriLevelPart h l ×ˢ
                (Finset.univ.filter fun j : Fin n ↦
                  ∃ k < l, j ∈ iwahoriLevelPart h k)).filter
                  fun p : Fin n × Fin n ↦ p.2 < p.1).card : ℤ) +
            (∑ l : Fin (Finset.univ.image h).card,
              ((iwahoriLevelPart h l ×ˢ iwahoriLevelPart h l).filter
                fun p : Fin n × Fin n ↦ p.1 < p.2 ∧ p.2 < σ p.1 ∧ σ p.2 < σ p.1).card : ℤ))) *
          (q : ℂ) ^ (twoCycleExp σ h e -
            ∑ l : Fin (Finset.univ.image h).card,
              iwahoriLevelStep h l * (iwahoriTailTriangular h l : ℤ)) *
          ∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ σ i = i),
            ∑ x ∈ ({1, δ} : Finset 𝒪[F]ˣ), fixedColumnTerm ψ ϖ α e i (h i) w x := by
    refine Finset.sum_congr rfl fun h hh ↦ ?_
    obtain ⟨hle1, hσh, hle⟩ := mem_HSet_iff.mp hh
    have hfilt_neg : Finset.univ.filter (fun i : Fin n ↦ h i < 0) = Finset.univ := by
      ext i; simp [show h i < 0 by have := hle1 i; omega]
    have hc2 : c2Neg σ h = twoCycleCount σ := by
      rw [c2Neg_def, twoCycleCount_def]; congr 2; ext i
      simp [show h i < 0 by have := hle1 i; omega]
    have hterm_eps : ∀ ε ∈ EpsSet δ σ,
        orbitTerm ϖ ψ ω B σ h ε s =
          (ω (-1) : ℂ) ^ twoCycleCount σ * ((2 : ℂ) ^ fixedCount σ)⁻¹ *
          (1 - (q : ℂ)⁻¹) ^ twoCycleCount σ *
          (ω ϖ : ℂ) ^ (∑ i : Fin n, h i) *
          (q : ℂ) ^ (s * ((∑ i : Fin n, h i : ℤ) : ℂ)) *
          (q : ℂ) ^ (-((twoCycleCount σ : ℤ) +
            (∑ l : Fin (Finset.univ.image h).card,
              ((iwahoriLevelPart h l ×ˢ
                (Finset.univ.filter fun j : Fin n ↦
                  ∃ k < l, j ∈ iwahoriLevelPart h k)).filter
                  fun p : Fin n × Fin n ↦ p.2 < p.1).card : ℤ) +
            (∑ l : Fin (Finset.univ.image h).card,
              ((iwahoriLevelPart h l ×ˢ iwahoriLevelPart h l).filter
                fun p : Fin n × Fin n ↦ p.1 < p.2 ∧ p.2 < σ p.1 ∧ σ p.2 < σ p.1).card : ℤ))) *
          (q : ℂ) ^ (twoCycleExp σ h e -
            ∑ l : Fin (Finset.univ.image h).card,
              iwahoriLevelStep h l * (iwahoriTailTriangular h l : ℤ)) *
          ∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ σ i = i),
            fixedColumnTerm ψ ϖ α e i (h i) w (ε i) := by
      intro ε hε
      obtain ⟨h1δ, hne⟩ := mem_EpsSet_iff.mp hε
      have h_idx : IsIwahoriRepIndex δ σ h ε := isIwahoriRepIndex_iff.mpr ⟨hσ_inv, hσh, h1δ, hne⟩
      rw [orbitTerm_def, hfilt_neg, hc2]
      have hsymm : (iwahoriRepMat ϖ σ h ε).IsSymm := isSymm_iwahoriRepMat ϖ h_idx
      rw [dite_eq_left hsymm, ← iwahoriRepSym_def ϖ h_idx]
      have hB : (B : Matrix (Fin n) (Fin n) F) =
          Matrix.diagonal fun k : Fin n ↦ ((α k : 𝒪[F]) : F) * (ϖ : F) ^ (e k) := by
        dsimp only [B]; rw [coe_symDiagonal]
      rw [hB, iwahoriGaussIntegral_iwahoriRepMat h2u hψ0 hϖ h_idx α e hle,
        iwahoriLocalDensity_iwahoriRepSym_level h2u hϖ h_idx]
      have hprod_w : (∏ i : Fin n, w (ε i)) =
          ∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ σ i = i), w (ε i) := by
        rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin n ↦ σ i = i)]
        have h1 : (∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ ¬ σ i = i), w (ε i)) = 1 :=
          Finset.prod_eq_one fun i hi ↦ by
            have hne_i : σ i ≠ i := (Finset.mem_filter.mp hi).2
            dsimp only [w]; rw [hne i hne_i, map_one, map_one, Units.val_one]
        rw [h1, mul_one]
      have hprod_w_coe : (∏ i : Fin n,
          (ω (Units.map (Subring.subtype 𝒪[F]).toMonoidHom (ε i)) : ℂ)) =
          ∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ σ i = i), w (ε i) := hprod_w
      rw [hprod_w_coe]
      have hfixed_prod :
          (∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ σ i = i), w (ε i)) *
            (∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ σ i = i),
              (unitQuadGaussIntegral ψ
                  (-((ε i : 𝒪[F]) : F) * ((α i : 𝒪[F]) : F) * (ϖ : F) ^ (h i + e i)) *
                (∏ k ∈ Finset.univ.filter (fun k : Fin n ↦ k < i),
                  localQuadGaussIntegral ψ
                    (-((ε i : 𝒪[F]) : F) * ((α k : 𝒪[F]) : F) * (ϖ : F) ^ (h i + e k))) *
                (∏ k ∈ Finset.univ.filter (fun k : Fin n ↦ i < k),
                  localQuadGaussIntegral ψ
                    (-((ε i : 𝒪[F]) : F) * ((α k : 𝒪[F]) : F) * (ϖ : F) ^ (h i + e k + 2))))) =
          ∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ σ i = i),
            fixedColumnTerm ψ ϖ α e i (h i) w (ε i) := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        rw [fixedColumnTerm_def]
        have hadd1 : h i + e i = e i + h i := add_comm _ _
        have hadd2 : ∀ k : Fin n, h i + e k = e k + h i := fun k ↦ add_comm _ _
        simp_rw [hadd1, hadd2]
        ring
      have hfc : iwahoriFixedCount σ = fixedCount σ := by
        rw [iwahoriFixedCount_def, fixedCount_def]
      have hpc : iwahoriPairCount σ = twoCycleCount σ := by
        rw [iwahoriPairCount_def, twoCycleCount_def]
      have hcard_lt : (Finset.univ.filter fun i : Fin n ↦ i < σ i).card = twoCycleCount σ := by
        rw [← iwahoriPairCount_eq_card_lt hσ_inv, hpc]
      have h2ce : iwahoriGaussTwoCycleExp σ h e = twoCycleExp σ h e := by
        rw [iwahoriGaussTwoCycleExp_def, twoCycleExp_def]
      have hcast_dens :
          (((2 : ℝ) ^ iwahoriFixedCount σ * (1 - (Nat.card 𝓀[F] : ℝ)⁻¹) ^ iwahoriPairCount σ *
              (Nat.card 𝓀[F] : ℝ) ^
                (-((n * (n - 1) / 2 : ℕ) : ℤ) +
                  (∑ l : Fin (Finset.univ.image h).card,
                    ((iwahoriLevelPart h l ×ˢ
                      (Finset.univ.filter fun j : Fin n ↦
                        ∃ k < l, j ∈ iwahoriLevelPart h k)).filter
                        fun p : Fin n × Fin n ↦ p.2 < p.1).card : ℤ) +
                  (∑ l : Fin (Finset.univ.image h).card,
                    ((iwahoriLevelPart h l ×ˢ iwahoriLevelPart h l).filter
                      fun p : Fin n × Fin n ↦ p.1 < p.2 ∧ p.2 < σ p.1 ∧ σ p.2 < σ p.1).card : ℤ) +
                  (iwahoriPairCount σ : ℤ) +
                  ∑ l : Fin (Finset.univ.image h).card,
                    iwahoriLevelStep h l * (iwahoriTailTriangular h l : ℤ)) : ℝ) : ℂ)⁻¹ =
            ((2 : ℂ) ^ fixedCount σ)⁻¹ * ((1 - (q : ℂ)⁻¹) ^ twoCycleCount σ)⁻¹ *
              (q : ℂ) ^ (-(-((n * (n - 1) / 2 : ℕ) : ℤ) +
                (∑ l : Fin (Finset.univ.image h).card,
                  ((iwahoriLevelPart h l ×ˢ
                    (Finset.univ.filter fun j : Fin n ↦
                      ∃ k < l, j ∈ iwahoriLevelPart h k)).filter
                      fun p : Fin n × Fin n ↦ p.2 < p.1).card : ℤ) +
                (∑ l : Fin (Finset.univ.image h).card,
                  ((iwahoriLevelPart h l ×ˢ iwahoriLevelPart h l).filter
                    fun p : Fin n × Fin n ↦ p.1 < p.2 ∧ p.2 < σ p.1 ∧ σ p.2 < σ p.1).card : ℤ) +
                (twoCycleCount σ : ℤ) +
                ∑ l : Fin (Finset.univ.image h).card,
                  iwahoriLevelStep h l * (iwahoriTailTriangular h l : ℤ))) := by
        rw [hfc, hpc]
        dsimp only [q]
        push_cast
        rw [mul_inv, mul_inv, _root_.zpow_neg]
      have h1q_cancel :
          (1 - (q : ℂ)⁻¹) ^ (2 * twoCycleCount σ) * ((1 - (q : ℂ)⁻¹) ^ twoCycleCount σ)⁻¹ =
            (1 - (q : ℂ)⁻¹) ^ twoCycleCount σ := by
        rw [two_mul, pow_add, mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ h1q_ne), mul_one]
      have hq_cancel :
          (q : ℂ) ^ (-(↑(n * (n - 1) / 2) : ℤ) + twoCycleExp σ h e) *
            (q : ℂ) ^ (-(-((n * (n - 1) / 2 : ℕ) : ℤ) +
              (∑ l : Fin (Finset.univ.image h).card,
                ((iwahoriLevelPart h l ×ˢ
                  (Finset.univ.filter fun j : Fin n ↦
                    ∃ k < l, j ∈ iwahoriLevelPart h k)).filter
                    fun p : Fin n × Fin n ↦ p.2 < p.1).card : ℤ) +
              (∑ l : Fin (Finset.univ.image h).card,
                ((iwahoriLevelPart h l ×ˢ iwahoriLevelPart h l).filter
                  fun p : Fin n × Fin n ↦ p.1 < p.2 ∧ p.2 < σ p.1 ∧ σ p.2 < σ p.1).card : ℤ) +
              (twoCycleCount σ : ℤ) +
              ∑ l : Fin (Finset.univ.image h).card,
                iwahoriLevelStep h l * (iwahoriTailTriangular h l : ℤ))) =
            (q : ℂ) ^ (-((twoCycleCount σ : ℤ) +
              (∑ l : Fin (Finset.univ.image h).card,
                ((iwahoriLevelPart h l ×ˢ
                  (Finset.univ.filter fun j : Fin n ↦
                    ∃ k < l, j ∈ iwahoriLevelPart h k)).filter
                    fun p : Fin n × Fin n ↦ p.2 < p.1).card : ℤ) +
              (∑ l : Fin (Finset.univ.image h).card,
                ((iwahoriLevelPart h l ×ˢ iwahoriLevelPart h l).filter
                  fun p : Fin n × Fin n ↦ p.1 < p.2 ∧ p.2 < σ p.1 ∧ σ p.2 < σ p.1).card : ℤ))) *
              (q : ℂ) ^ (twoCycleExp σ h e -
                ∑ l : Fin (Finset.univ.image h).card,
                  iwahoriLevelStep h l * (iwahoriTailTriangular h l : ℤ)) := by
        rw [← zpow_add₀ hq_ne, ← zpow_add₀ hq_ne]
        congr 1; ring
      rw [hcard_lt, h2ce, hcast_dens]
      calc (ω (-1) : ℂ) ^ twoCycleCount σ * (ω ϖ : ℂ) ^ (∑ i : Fin n, h i) *
            (∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ σ i = i), w (ε i)) *
            (q : ℂ) ^ (s * ((∑ i : Fin n, h i : ℤ) : ℂ)) *
            ((1 - (q : ℂ)⁻¹) ^ (2 * twoCycleCount σ) *
              (q : ℂ) ^ (-(↑(n * (n - 1) / 2) : ℤ) + twoCycleExp σ h e) *
              (∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ σ i = i),
                (unitQuadGaussIntegral ψ
                    (-((ε i : 𝒪[F]) : F) * ((α i : 𝒪[F]) : F) * (ϖ : F) ^ (h i + e i)) *
                  (∏ k ∈ Finset.univ.filter (fun k : Fin n ↦ k < i),
                    localQuadGaussIntegral ψ
                      (-((ε i : 𝒪[F]) : F) * ((α k : 𝒪[F]) : F) * (ϖ : F) ^ (h i + e k))) *
                  (∏ k ∈ Finset.univ.filter (fun k : Fin n ↦ i < k),
                    localQuadGaussIntegral ψ
                      (-((ε i : 𝒪[F]) : F) * ((α k : 𝒪[F]) : F) *
                        (ϖ : F) ^ (h i + e k + 2))))) *
              (((2 : ℂ) ^ fixedCount σ)⁻¹ * ((1 - (q : ℂ)⁻¹) ^ twoCycleCount σ)⁻¹ *
                (q : ℂ) ^ (-(-((n * (n - 1) / 2 : ℕ) : ℤ) +
                  (∑ l : Fin (Finset.univ.image h).card,
                    ((iwahoriLevelPart h l ×ˢ
                      (Finset.univ.filter fun j : Fin n ↦
                        ∃ k < l, j ∈ iwahoriLevelPart h k)).filter
                        fun p : Fin n × Fin n ↦ p.2 < p.1).card : ℤ) +
                  (∑ l : Fin (Finset.univ.image h).card,
                    ((iwahoriLevelPart h l ×ˢ iwahoriLevelPart h l).filter
                      fun p : Fin n × Fin n ↦
                        p.1 < p.2 ∧ p.2 < σ p.1 ∧ σ p.2 < σ p.1).card : ℤ) +
                  (twoCycleCount σ : ℤ) +
                  ∑ l : Fin (Finset.univ.image h).card,
                    iwahoriLevelStep h l * (iwahoriTailTriangular h l : ℤ)))))
          = (ω (-1) : ℂ) ^ twoCycleCount σ * ((2 : ℂ) ^ fixedCount σ)⁻¹ *
              ((1 - (q : ℂ)⁻¹) ^ (2 * twoCycleCount σ) * ((1 - (q : ℂ)⁻¹) ^ twoCycleCount σ)⁻¹) *
              (ω ϖ : ℂ) ^ (∑ i : Fin n, h i) *
              (q : ℂ) ^ (s * ((∑ i : Fin n, h i : ℤ) : ℂ)) *
              ((q : ℂ) ^ (-(↑(n * (n - 1) / 2) : ℤ) + twoCycleExp σ h e) *
                (q : ℂ) ^ (-(-((n * (n - 1) / 2 : ℕ) : ℤ) +
                  (∑ l : Fin (Finset.univ.image h).card,
                    ((iwahoriLevelPart h l ×ˢ
                      (Finset.univ.filter fun j : Fin n ↦
                        ∃ k < l, j ∈ iwahoriLevelPart h k)).filter
                        fun p : Fin n × Fin n ↦ p.2 < p.1).card : ℤ) +
                  (∑ l : Fin (Finset.univ.image h).card,
                    ((iwahoriLevelPart h l ×ˢ iwahoriLevelPart h l).filter
                      fun p : Fin n × Fin n ↦
                        p.1 < p.2 ∧ p.2 < σ p.1 ∧ σ p.2 < σ p.1).card : ℤ) +
                  (twoCycleCount σ : ℤ) +
                  ∑ l : Fin (Finset.univ.image h).card,
                    iwahoriLevelStep h l * (iwahoriTailTriangular h l : ℤ)))) *
              ((∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ σ i = i), w (ε i)) *
                (∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ σ i = i),
                  (unitQuadGaussIntegral ψ
                      (-((ε i : 𝒪[F]) : F) * ((α i : 𝒪[F]) : F) * (ϖ : F) ^ (h i + e i)) *
                    (∏ k ∈ Finset.univ.filter (fun k : Fin n ↦ k < i),
                      localQuadGaussIntegral ψ
                        (-((ε i : 𝒪[F]) : F) * ((α k : 𝒪[F]) : F) * (ϖ : F) ^ (h i + e k))) *
                    (∏ k ∈ Finset.univ.filter (fun k : Fin n ↦ i < k),
                      localQuadGaussIntegral ψ
                        (-((ε i : 𝒪[F]) : F) * ((α k : 𝒪[F]) : F) *
                          (ϖ : F) ^ (h i + e k + 2)))))) := by ring
        _ = _ := by rw [h1q_cancel, hq_cancel, hfixed_prod]; simp only [mul_assoc]
    rw [Finset.sum_congr rfl hterm_eps, ← Finset.mul_sum]
    congr 1
    let G : Fin n → 𝒪[F]ˣ → ℂ :=
      fun i x ↦ if σ i = i then fixedColumnTerm ψ ϖ α e i (h i) w x else 1
    have hprod_G : ∀ ε : Fin n → 𝒪[F]ˣ,
        (∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ σ i = i),
          fixedColumnTerm ψ ϖ α e i (h i) w (ε i)) = ∏ i : Fin n, G i (ε i) := fun ε ↦ by
      rw [Finset.prod_filter]
    rw [Finset.sum_congr rfl fun ε _ ↦ hprod_G ε, EpsSet_eq_piFinset δ σ,
      sum_piFinset_prod_eq, Finset.prod_filter]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    by_cases hsi : σ i = i
    · simp only [G, hsi, ↓reduceIte]
    · simp only [G, hsi, ↓reduceIte, Finset.sum_singleton]
  rw [hsum_h]
  conv_rhs =>
    rw [Finset.mul_sum]
    arg 2; ext L
    rw [← mul_assoc, Finset.mul_sum]
  rw [Finset.sum_sigma']
  refine Finset.sum_bij' (fun h _ ↦ hToLN h) (fun p _ ↦ lnToH p.1 p.2) ?_ ?_ ?_ ?_ ?_
  · intro h hh
    exact Finset.mem_sigma.mpr (hToLN_mem hσ hh)
  · intro ⟨L, ν⟩ hp
    rw [Finset.mem_sigma] at hp
    exact lnToH_mem hσ hp.1 hp.2
  · intro h hh; exact lnToH_hToLN hσ hh
  · intro ⟨L, ν⟩ hp
    rw [Finset.mem_sigma] at hp
    exact (hToLN_props hσ hp.1 hp.2).2.2.2
  · intro h hh
    let L := (hToLN h).1
    let ν := (hToLN h).2
    have hmem := hToLN_mem hσ hh
    have hL : IsSigmaPartition σ L := mem_sigmaPartitions_iff.mp hmem.1
    obtain ⟨hcard, hval, hpart_eq, _⟩ := hToLN_props hσ hmem.1 hmem.2
    have hln : lnToH L ν = h := lnToH_hToLN hσ hh
    have hexp_inv := sum_expInv_lnToH_eq ν hcard hpart_eq
    have hperm_inv := sum_permInv_lnToH_eq σ ν hcard hpart_eq
    have hsum_h : (∑ i : Fin n, h i) = ∑ l : Fin L.length, ν l * (tailCount L l.val : ℤ) := by
      rw [← hln]; exact sum_lnToH_eq_sum_nu_mul_tailCount hL ν
    have htri_sum :
        (∑ l : Fin (Finset.univ.image h).card,
          iwahoriLevelStep h l * (iwahoriTailTriangular h l : ℤ)) =
          ∑ l : Fin L.length, ν l * (tailTriangular L l.val : ℤ) := by
      let eL : Fin L.length ≃ Fin (Finset.univ.image (lnToH L ν)).card :=
        (Fin.castOrderIso hcard.symm).toEquiv
      have hcard' : (Finset.univ.image (lnToH L ν)).card = L.length := hcard
      have htri_congr : ∀ h₁ h₂ : Fin n → ℤ, h₁ = h₂ →
          (∑ l : Fin (Finset.univ.image h₁).card,
            iwahoriLevelStep h₁ l * (iwahoriTailTriangular h₁ l : ℤ)) =
          ∑ l : Fin (Finset.univ.image h₂).card,
            iwahoriLevelStep h₂ l * (iwahoriTailTriangular h₂ l : ℤ) := by
        rintro _ _ rfl; rfl
      rw [htri_congr h (lnToH L ν) hln.symm]
      refine Fintype.sum_equiv eL.symm _ _ fun l' ↦ ?_
      have hcast' : ((eL.symm l').cast hcard.symm : Fin (Finset.univ.image (lnToH L ν)).card) =
          l' := eL.apply_symm_apply l'
      have hs1 : iwahoriLevelStep (lnToH L ν) l' = ν (eL.symm l') := by
        rw [← hcast']
        exact iwahoriLevelStep_lnToH_eq ν hcard' hval (eL.symm l')
      have hs2 : iwahoriTailTriangular (lnToH L ν) l' = tailTriangular L (eL.symm l').val := by
        rw [iwahoriTailTriangular_def, tailTriangular_def, ← hcast',
          iwahoriTailPart_lnToH_card hL hmem.2 hcard' hval (eL.symm l')]
        simp only [hcast']
      rw [hs1, hs2]
    have hexp_inv' :
        (∑ l : Fin (Finset.univ.image h).card,
          ((iwahoriLevelPart h l ×ˢ
            (Finset.univ.filter fun j : Fin n ↦ ∃ k < l, j ∈ iwahoriLevelPart h k)).filter
              fun p : Fin n × Fin n ↦ p.2 < p.1).card) =
          partitionInversion L := by
      have hexp_congr : ∀ h₁ h₂ : Fin n → ℤ, h₁ = h₂ →
          (∑ l : Fin (Finset.univ.image h₁).card,
            ((iwahoriLevelPart h₁ l ×ˢ
              (Finset.univ.filter fun j : Fin n ↦ ∃ k < l, j ∈ iwahoriLevelPart h₁ k)).filter
                fun p : Fin n × Fin n ↦ p.2 < p.1).card) =
          ∑ l : Fin (Finset.univ.image h₂).card,
            ((iwahoriLevelPart h₂ l ×ˢ
              (Finset.univ.filter fun j : Fin n ↦ ∃ k < l, j ∈ iwahoriLevelPart h₂ k)).filter
                fun p : Fin n × Fin n ↦ p.2 < p.1).card := by
        rintro _ _ rfl; rfl
      rw [hexp_congr h (lnToH L ν) hln.symm]
      exact hexp_inv
    have hperm_inv' :
        (∑ l : Fin (Finset.univ.image h).card,
          ((iwahoriLevelPart h l ×ˢ iwahoriLevelPart h l).filter
            fun p : Fin n × Fin n ↦ p.1 < p.2 ∧ p.2 < σ p.1 ∧ σ p.2 < σ p.1).card) =
          sigmaCrossing σ L := by
      have hperm_congr : ∀ h₁ h₂ : Fin n → ℤ, h₁ = h₂ →
          (∑ l : Fin (Finset.univ.image h₁).card,
            ((iwahoriLevelPart h₁ l ×ˢ iwahoriLevelPart h₁ l).filter
              fun p : Fin n × Fin n ↦ p.1 < p.2 ∧ p.2 < σ p.1 ∧ σ p.2 < σ p.1).card) =
          ∑ l : Fin (Finset.univ.image h₂).card,
            ((iwahoriLevelPart h₂ l ×ˢ iwahoriLevelPart h₂ l).filter
              fun p : Fin n × Fin n ↦ p.1 < p.2 ∧ p.2 < σ p.1 ∧ σ p.2 < σ p.1).card := by
        rintro _ _ rfl; rfl
      rw [hperm_congr h (lnToH L ν) hln.symm]
      exact hperm_inv
    have hω_ne : (ω ϖ : ℂ) ≠ 0 := Units.ne_zero _
    have hω_pow : (ω ϖ : ℂ) ^ (∑ i : Fin n, h i) =
        ∏ l : Fin L.length, (ω ϖ : ℂ) ^ (ν l * (tailCount L l.val : ℤ)) := by
      rw [hsum_h, ← prod_zpow_eq_zpow_sum_local Finset.univ hω_ne]
    have hq_exp :
        (q : ℂ) ^ (s * ((∑ i : Fin n, h i : ℤ) : ℂ)) *
          (q : ℂ) ^ (twoCycleExp σ h e -
            ∑ l : Fin (Finset.univ.image h).card,
              iwahoriLevelStep h l * (iwahoriTailTriangular h l : ℤ)) =
          (q : ℂ) ^ (twoCycleExp σ h e : ℂ) *
            ∏ l : Fin L.length,
              (q : ℂ) ^ ((1 / 2 : ℂ) * (ν l : ℂ) * (tailCount L l.val : ℂ) *
                (2 * s - 1 - (tailCount L l.val : ℂ))) := by
      rw [hsum_h, htri_sum, ← Complex.cpow_intCast, ← Complex.cpow_add _ _ hq_ne,
        prod_cpow_eq_cpow_sum_local Finset.univ hq_ne, ← Complex.cpow_add _ _ hq_ne]
      congr 1
      push_cast
      rw [Finset.mul_sum]
      calc (∑ x : Fin L.length, s * ((ν x : ℂ) * (tailCount L x.val : ℂ))) +
            ((twoCycleExp σ h e : ℂ) -
              ∑ x : Fin L.length, (ν x : ℂ) * (tailTriangular L x.val : ℂ))
          = (twoCycleExp σ h e : ℂ) +
              ∑ x : Fin L.length, (s * ((ν x : ℂ) * (tailCount L x.val : ℂ)) -
                (ν x : ℂ) * (tailTriangular L x.val : ℂ)) := by
            rw [Finset.sum_sub_distrib]; ring
        _ = _ := by
            congr 1
            refine Finset.sum_congr rfl fun l _ ↦ ?_
            rw [tailTriangular_def, tailTriangular_eq_cast_local (tailCount L l.val)]
            ring
    have hprod_fix :
        (∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ σ i = i),
          ∑ x ∈ ({1, δ} : Finset 𝒪[F]ˣ), fixedColumnTerm ψ ϖ α e i (h i) w x) =
          ∏ l : Fin L.length,
            ∏ i ∈ (L.getD l.val ∅).filter (fun i ↦ σ i = i),
              ∑ x ∈ ({1, δ} : Finset 𝒪[F]ˣ),
                fixedColumnTerm ψ ϖ α e i (∑ m ∈ Finset.univ.filter (· ≤ l), ν m) w x := by
      rw [prod_fixed_blocks_eq σ hL]
      refine Finset.prod_congr rfl fun l _ ↦ Finset.prod_congr rfl fun i hi ↦ ?_
      have hil : i ∈ L[l] := by
        change i ∈ L[l.val]
        rw [← List.getD_eq_getElem _ _ l.isLt]
        exact (Finset.mem_filter.mp hi).1
      have hhi : h i = ∑ m ∈ Finset.univ.filter (· ≤ l), ν m := by
        rw [← hln]; exact lnToH_of_mem hL ν hil
      rw [hhi]
    have hsum_nat : (twoCycleCount σ : ℤ) + (partitionInversion L : ℤ) +
        (sigmaCrossing σ L : ℤ) =
        ((twoCycleCount σ + partitionInversion L + sigmaCrossing σ L : ℕ) : ℤ) := by
      push_cast; ring
    rw [← Nat.cast_sum, ← Nat.cast_sum, hexp_inv', hperm_inv', hω_pow, hsum_nat]
    calc (ω (-1) : ℂ) ^ twoCycleCount σ * ((2 : ℂ) ^ fixedCount σ)⁻¹ *
          (1 - (q : ℂ)⁻¹) ^ twoCycleCount σ *
          (∏ l : Fin L.length, (ω ϖ : ℂ) ^ (ν l * (tailCount L l.val : ℤ))) *
          (q : ℂ) ^ (s * ((∑ i : Fin n, h i : ℤ) : ℂ)) *
          (q : ℂ) ^ (-((twoCycleCount σ + partitionInversion L + sigmaCrossing σ L : ℕ) : ℤ)) *
          (q : ℂ) ^ (twoCycleExp σ h e -
            ∑ l : Fin (Finset.univ.image h).card,
              iwahoriLevelStep h l * (iwahoriTailTriangular h l : ℤ)) *
          (∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ σ i = i),
            ∑ x ∈ ({1, δ} : Finset 𝒪[F]ˣ), fixedColumnTerm ψ ϖ α e i (h i) w x)
        = (ω (-1) : ℂ) ^ twoCycleCount σ * ((2 : ℂ) ^ fixedCount σ)⁻¹ *
            (1 - (q : ℂ)⁻¹) ^ twoCycleCount σ *
            (q : ℂ) ^ (-((twoCycleCount σ + partitionInversion L + sigmaCrossing σ L : ℕ) : ℤ)) *
            ((q : ℂ) ^ (s * ((∑ i : Fin n, h i : ℤ) : ℂ)) *
              (q : ℂ) ^ (twoCycleExp σ h e -
                ∑ l : Fin (Finset.univ.image h).card,
                  iwahoriLevelStep h l * (iwahoriTailTriangular h l : ℤ))) *
            (∏ l : Fin L.length, (ω ϖ : ℂ) ^ (ν l * (tailCount L l.val : ℤ))) *
            (∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ σ i = i),
              ∑ x ∈ ({1, δ} : Finset 𝒪[F]ˣ), fixedColumnTerm ψ ϖ α e i (h i) w x) := by ring
      _ = (ω (-1) : ℂ) ^ twoCycleCount σ * ((2 : ℂ) ^ fixedCount σ)⁻¹ *
            (1 - (q : ℂ)⁻¹) ^ twoCycleCount σ *
            (q : ℂ) ^ (-((twoCycleCount σ + partitionInversion L + sigmaCrossing σ L : ℕ) : ℤ)) *
            (q : ℂ) ^ (twoCycleExp σ h e : ℂ) *
            ((∏ l : Fin L.length, (ω ϖ : ℂ) ^ (ν l * (tailCount L l.val : ℤ))) *
              (∏ l : Fin L.length,
                (q : ℂ) ^ ((1 / 2 : ℂ) * (ν l : ℂ) * (tailCount L l.val : ℂ) *
                  (2 * s - 1 - (tailCount L l.val : ℂ)))) *
              (∏ l : Fin L.length,
                ∏ i ∈ (L.getD l.val ∅).filter (fun i ↦ σ i = i),
                  ∑ x ∈ ({1, δ} : Finset 𝒪[F]ˣ),
                    fixedColumnTerm ψ ϖ α e i
                      (∑ m ∈ Finset.univ.filter (· ≤ l), ν m) w x)) := by
            rw [hq_exp, hprod_fix]; ring
      _ = _ := by
            rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib, hln]
            simp_rw [mul_assoc]
            rfl

/-- **$t = 0$ specialization of `v2` Theorems 1.1 and 4.1** (`v1` Theorems 1.1 and 4.1;
`On_the_calculation_of_the_ramified_Siegel_series_250901.tex:218-237, 871-893`) for diagonal
matrices $B = \mathrm{diag}(\alpha_1 \pi^{e_1}, \dots, \alpha_n \pi^{e_n})$: explicit formula
for $S_0(B, s)^\chi$. -/
theorem siegelSeries_zero_chi_explicit_diag [MeasurableSpace F] [BorelSpace F]
    (h2u : IsUnit (2 : 𝒪[F])) {ψ : AddChar F ℂ} (hψ : IsSmoothUnitaryAddChar ψ)
    (hc : addCharConductor hψ = 0) {ϖ : Fˣ} (hϖ : TauCeti.normalizedValuation F ϖ = .ofAdd 1)
    {n : ℕ} (α : Fin n → 𝒪[F]ˣ) (e : Fin n → ℤ) (s : ℂ) :
    let B : symSubmodule F n := symDiagonal fun i ↦ ((α i : 𝒪[F]) : F) * (ϖ : F) ^ (e i)
    siegelSeries h2u ψ (ramifiedQuadChar h2u ϖ) (ramifiedQuadChar_sq h2u ϖ)
        ⟨0, Nat.zero_lt_succ n⟩ B s =
      explicitSiegelZeroChi h2u hψ ϖ α e s := by
  classical
  dsimp only
  obtain ⟨δ, hδ⟩ := exists_nonsquare_unit h2u
  have hψ0 : IsOrderZeroAddChar ψ := (isOrderZeroAddChar_def ψ).mpr ⟨hψ, hc⟩
  set q : ℕ := Nat.card 𝓀[F]
  rw [siegelSeries_zero_reindexed h2u hδ hϖ hψ0 (ramifiedQuadChar h2u ϖ)
      (ramifiedQuadChar_sq h2u ϖ) α e s,
    explicitSiegelZeroChi_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ hσ ↦ ?_
  have hσ_inv : σ ∈ involutionSet n := hσ
  have hαsq : weilConstant hψ (two_ne_zero_of_isUnit_two h2u) ϖ ^ 2 = chiNegOne h2u ϖ := by
    rw [weilConstant_sq_uniformizer hψ hc h2u hϖ, chiNegOne_def, ramifiedQuadChar_apply]; rfl
  let w : 𝒪[F]ˣ → ℂ := fun u ↦
    (ramifiedQuadChar h2u ϖ (Units.map (Subring.subtype 𝒪[F]).toMonoidHom u) : ℂ)
  have hw_eq : w = chiUnit h2u ϖ := by
    ext u; dsimp only [w]; rw [chiUnit_def]
  have hω_varpi : (ramifiedQuadChar h2u ϖ ϖ : ℂ) = chiNegOne h2u ϖ := by
    rw [ramifiedQuadChar_self, chiNegOne_def]
  have hcol_eval : ∀ (i : Fin n) (lam : ℤ),
      (∑ x ∈ ({1, δ} : Finset 𝒪[F]ˣ), fixedColumnTerm ψ ϖ α e i lam w x) =
        (2 * weilConstant hψ (two_ne_zero_of_isUnit_two h2u) ϖ) *
          (q : ℂ) ^ (((fixedOffDiagExpTwo e i lam + min (e i + lam) 0 : ℤ) : ℂ) / 2) *
          xiFactorChi q (chiUnit h2u ϖ) (chiNegOne h2u ϖ) α e i lam := fun i lam ↦ by
    rw [hw_eq, ← fixedColumnFactorChi_def]
    exact fixedColumnFactorChi_eq h2u hψ hc hϖ hδ α e i lam
  let C : ℂ := (2 * weilConstant hψ (two_ne_zero_of_isUnit_two h2u) ϖ) ^ fixedCount σ
  have hpref :
      (ramifiedQuadChar h2u ϖ (-1) : ℂ) ^ twoCycleCount σ * ((2 : ℂ) ^ fixedCount σ)⁻¹ * C =
        weilConstant hψ (two_ne_zero_of_isUnit_two h2u) ϖ ^ n := by
    have h2pow : ((2 : ℂ) ^ fixedCount σ)⁻¹ * (2 : ℂ) ^ fixedCount σ = 1 :=
      inv_mul_cancel₀ (pow_ne_zero _ (by norm_num))
    calc (ramifiedQuadChar h2u ϖ (-1) : ℂ) ^ twoCycleCount σ *
          ((2 : ℂ) ^ fixedCount σ)⁻¹ * C
        = (chiNegOne h2u ϖ ^ twoCycleCount σ *
            weilConstant hψ (two_ne_zero_of_isUnit_two h2u) ϖ ^ fixedCount σ) *
            (((2 : ℂ) ^ fixedCount σ)⁻¹ * (2 : ℂ) ^ fixedCount σ) := by
          dsimp only [C]; rw [chiNegOne_def, mul_pow]; ring
      _ = (weilConstant hψ (two_ne_zero_of_isUnit_two h2u) ϖ ^ 2) ^ twoCycleCount σ *
            weilConstant hψ (two_ne_zero_of_isUnit_two h2u) ϖ ^ fixedCount σ := by
          rw [h2pow, mul_one, hαsq]
      _ = weilConstant hψ (two_ne_zero_of_isUnit_two h2u) ϖ ^
            (fixedCount σ + 2 * twoCycleCount σ) := by
          rw [← pow_mul, ← pow_add, add_comm]
      _ = weilConstant hψ (two_ne_zero_of_isUnit_two h2u) ϖ ^ n := by
          rw [fixedCount_add_two_mul_twoCycleCount hσ_inv]
  let S_rhs : ℂ := ∑ L ∈ sigmaPartitions n σ,
    (q : ℂ) ^ (-((twoCycleCount σ + partitionInversion L + sigmaCrossing σ L : ℕ) : ℤ)) *
    ∑ ν ∈ nuIndexSet σ L L.length e,
      ∏ l : Fin L.length,
        let lam : ℤ := ∑ m ∈ Finset.univ.filter (· ≤ l), ν m
        chiNegOne h2u ϖ ^ (ν l * (tailCount L l.val : ℤ)) *
        (q : ℂ) ^ ((1 / 2 : ℂ) * (ν l : ℂ) * (tailCount L l.val : ℂ) *
            (2 * s - 1 - (tailCount L l.val : ℂ)) +
          (rhoTildeTwo σ (L.getD l.val ∅) e lam : ℂ) / 2) *
        ∏ i ∈ (L.getD l.val ∅).filter (fun i ↦ σ i = i),
          xiFactorChi q (chiUnit h2u ϖ) (chiNegOne h2u ϖ) α e i lam
  simp_rw [hω_varpi]
  trans ((ramifiedQuadChar h2u ϖ (-1) : ℂ) ^ twoCycleCount σ * ((2 : ℂ) ^ fixedCount σ)⁻¹ *
      (1 - (q : ℂ)⁻¹) ^ twoCycleCount σ * (C * S_rhs))
  · congr 1
    dsimp only [S_rhs]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun L hL ↦ ?_
    rw [sum_nuIndexSet_recombine hσ_inv hL α e s w (chiNegOne h2u ϖ)
      (2 * weilConstant hψ (two_ne_zero_of_isUnit_two h2u) ϖ)
      (xiFactorChi q (chiUnit h2u ϖ) (chiNegOne h2u ϖ) α e) hcol_eval, mul_left_comm C]
  · calc (ramifiedQuadChar h2u ϖ (-1) : ℂ) ^ twoCycleCount σ * ((2 : ℂ) ^ fixedCount σ)⁻¹ *
          (1 - (q : ℂ)⁻¹) ^ twoCycleCount σ * (C * S_rhs)
        = ((ramifiedQuadChar h2u ϖ (-1) : ℂ) ^ twoCycleCount σ *
            ((2 : ℂ) ^ fixedCount σ)⁻¹ * C) *
            ((1 - (q : ℂ)⁻¹) ^ twoCycleCount σ * S_rhs) := by ring
      _ = _ := by rw [hpref]

/-- **$t = 0$ specialization of `v2` Theorems 1.1 and 4.1** (`v1` Theorems 1.1 and 4.1;
`On_the_calculation_of_the_ramified_Siegel_series_250901.tex:218-237, 871-893`) for any
$\mathrm{GL}_n(\mathfrak{o}_F)$-congruent Jordan splitting
$B = {}^{\mathrm{T}}U\,\mathrm{diag}(\alpha_i \pi^{e_i})\,U$. -/
theorem siegelSeries_zero_chi_explicit [MeasurableSpace F] [BorelSpace F]
    (h2u : IsUnit (2 : 𝒪[F])) {ψ : AddChar F ℂ} (hψ : IsSmoothUnitaryAddChar ψ)
    (hc : addCharConductor hψ = 0) {ϖ : Fˣ} (hϖ : TauCeti.normalizedValuation F ϖ = .ofAdd 1)
    {n : ℕ} (U : GL (Fin n) 𝒪[F]) (α : Fin n → 𝒪[F]ˣ) (e : Fin n → ℤ) (s : ℂ) :
    let B : symSubmodule F n := symCongrTranspose (U.val.map (algebraMap 𝒪[F] F))
      (symDiagonal fun i ↦ ((α i : 𝒪[F]) : F) * (ϖ : F) ^ (e i))
    siegelSeries h2u ψ (ramifiedQuadChar h2u ϖ) (ramifiedQuadChar_sq h2u ϖ)
        ⟨0, Nat.zero_lt_succ n⟩ B s =
      explicitSiegelZeroChi h2u hψ ϖ α e s := by
  intro B
  rw [show B = symCongrTranspose (U.val.map (algebraMap 𝒪[F] F))
      (symDiagonal fun i ↦ ((α i : 𝒪[F]) : F) * (ϖ : F) ^ (e i)) from rfl,
    siegelSeries_symCongrTranspose]
  exact siegelSeries_zero_chi_explicit_diag h2u hψ hc hϖ α e s

/-- **$t = 0$ specialization of `v2` Theorems 1.1 and 4.1** (`v1` Theorems 1.1 and 4.1;
`On_the_calculation_of_the_ramified_Siegel_series_250901.tex:218-237, 871-893`) for arbitrary
integral nondegenerate symmetric matrices
$B \in \mathrm{Sym}_n(\mathfrak{o}_F) \cap S_n(F)$ via Jordan splitting. -/
theorem siegelSeries_zero_chi_exists_explicit [MeasurableSpace F] [BorelSpace F]
    (h2u : IsUnit (2 : 𝒪[F])) {ψ : AddChar F ℂ} (hψ : IsSmoothUnitaryAddChar ψ)
    (hc : addCharConductor hψ = 0) {ϖ : Fˣ} (hϖ : TauCeti.normalizedValuation F ϖ = .ofAdd 1)
    {n : ℕ} {B : symSubmodule F n} (hB : B ∈ symLattice F n 0 ∩ nondegSymSet F n) :
    ∃ (α : Fin n → 𝒪[F]ˣ) (e : Fin n → ℤ),
      Monotone e ∧ (∀ i, 0 ≤ e i) ∧
        (∃ U : GL (Fin n) 𝒪[F],
          B = symCongrTranspose (U.val.map (algebraMap 𝒪[F] F))
            (symDiagonal fun i ↦ ((α i : 𝒪[F]) : F) * (ϖ : F) ^ (e i))) ∧
        ∀ s : ℂ,
          siegelSeries h2u ψ (ramifiedQuadChar h2u ϖ) (ramifiedQuadChar_sq h2u ϖ)
            ⟨0, Nat.zero_lt_succ n⟩ B s =
            explicitSiegelZeroChi h2u hψ ϖ α e s := by
  obtain ⟨U, α, e, hmono, hnn, hBeq⟩ := integral_jordan_splitting h2u hϖ hB
  refine ⟨α, e, hmono, hnn, ⟨U, hBeq⟩, fun s ↦ ?_⟩
  rw [hBeq]
  exact siegelSeries_zero_chi_explicit h2u hψ hc hϖ U α e s

/-- **`v2` Theorem 4.2**
(`On_the_calculation_of_the_ramified_Siegel_series_250901.tex:1261-1297`) for diagonal matrices
$B = \mathrm{diag}(\alpha_1 \pi^{e_1}, \dots, \alpha_n \pi^{e_n})$: explicit formula for
$S_0(B, s)^{\mathbf{1}}$. -/
theorem siegelSeries_zero_triv_explicit_diag [MeasurableSpace F] [BorelSpace F]
    (h2u : IsUnit (2 : 𝒪[F])) {ψ : AddChar F ℂ} (hψ0 : IsOrderZeroAddChar ψ)
    {ϖ : Fˣ} (hϖ : TauCeti.normalizedValuation F ϖ = .ofAdd 1)
    {n : ℕ} (α : Fin n → 𝒪[F]ˣ) (e : Fin n → ℤ) (s : ℂ) :
    let B : symSubmodule F n := symDiagonal fun i ↦ ((α i : 𝒪[F]) : F) * (ϖ : F) ^ (e i)
    siegelSeries h2u ψ 1 (fun _ ↦ one_pow 2) ⟨0, Nat.zero_lt_succ n⟩ B s =
      explicitSiegelZeroTriv h2u ϖ α e s := by
  classical
  dsimp only
  obtain ⟨hψ, hc⟩ := (isOrderZeroAddChar_def ψ).mp hψ0
  obtain ⟨δ, hδ⟩ := exists_nonsquare_unit h2u
  set q : ℕ := Nat.card 𝓀[F]
  rw [siegelSeries_zero_reindexed h2u hδ hϖ hψ0 1 (fun _ ↦ one_pow 2) α e s,
    explicitSiegelZeroTriv_def]
  refine Finset.sum_congr rfl fun σ hσ ↦ ?_
  have hσ_inv : σ ∈ involutionSet n := hσ
  have h1_neg1 : ((1 : Fˣ →* ℂˣ) (-1) : ℂ) = 1 := by simp
  have h1_varpi : ((1 : Fˣ →* ℂˣ) ϖ : ℂ) = 1 := by simp
  let w : 𝒪[F]ˣ → ℂ := fun u ↦
    ((1 : Fˣ →* ℂˣ) (Units.map (Subring.subtype 𝒪[F]).toMonoidHom u) : ℂ)
  have h1_w : w = fun _ ↦ 1 := by
    ext u; dsimp only [w]; simp
  have hcol_eval : ∀ (i : Fin n) (lam : ℤ),
      (∑ x ∈ ({1, δ} : Finset 𝒪[F]ˣ), fixedColumnTerm ψ ϖ α e i lam w x) =
        2 * (q : ℂ) ^ (((fixedOffDiagExpTwo e i lam + min (e i + lam) 0 : ℤ) : ℂ) / 2) *
          xiFactorTriv q (chiUnit h2u ϖ) (chiNegOne h2u ϖ) α e i lam := fun i lam ↦ by
    rw [h1_w, ← fixedColumnFactorTriv_def]
    exact fixedColumnFactorTriv_eq h2u hψ hc hϖ hδ α e i lam
  have h2pow : ((2 : ℂ) ^ fixedCount σ)⁻¹ * (2 : ℂ) ^ fixedCount σ = 1 :=
    inv_mul_cancel₀ (pow_ne_zero _ (by norm_num))
  let S_rhs : ℂ := ∑ L ∈ sigmaPartitions n σ,
    (q : ℂ) ^ (-((twoCycleCount σ + partitionInversion L + sigmaCrossing σ L : ℕ) : ℤ)) *
    ∑ ν ∈ nuIndexSet σ L L.length e,
      ∏ l : Fin L.length,
        let lam : ℤ := ∑ m ∈ Finset.univ.filter (· ≤ l), ν m
        (q : ℂ) ^ ((1 / 2 : ℂ) * (ν l : ℂ) * (tailCount L l.val : ℂ) *
            (2 * s - 1 - (tailCount L l.val : ℂ)) +
          (rhoTildeTwo σ (L.getD l.val ∅) e lam : ℂ) / 2) *
        ∏ i ∈ (L.getD l.val ∅).filter (fun i ↦ σ i = i),
          xiFactorTriv q (chiUnit h2u ϖ) (chiNegOne h2u ϖ) α e i lam
  rw [h1_neg1, one_pow, one_mul, h1_varpi]
  trans (((2 : ℂ) ^ fixedCount σ)⁻¹ * (1 - (q : ℂ)⁻¹) ^ twoCycleCount σ *
      ((2 : ℂ) ^ fixedCount σ * S_rhs))
  · congr 1
    dsimp only [S_rhs]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun L hL ↦ ?_
    rw [sum_nuIndexSet_recombine hσ_inv hL α e s w 1 2
      (xiFactorTriv q (chiUnit h2u ϖ) (chiNegOne h2u ϖ) α e) hcol_eval,
      mul_left_comm ((2 : ℂ) ^ fixedCount σ)]
    simp only [_root_.one_zpow, one_mul]
    rfl
  · calc ((2 : ℂ) ^ fixedCount σ)⁻¹ * (1 - (q : ℂ)⁻¹) ^ twoCycleCount σ *
          ((2 : ℂ) ^ fixedCount σ * S_rhs)
        = (((2 : ℂ) ^ fixedCount σ)⁻¹ * (2 : ℂ) ^ fixedCount σ) *
            ((1 - (q : ℂ)⁻¹) ^ twoCycleCount σ * S_rhs) := by ring
      _ = _ := by rw [h2pow, one_mul]

/-- **`v2` Theorem 4.2**
(`On_the_calculation_of_the_ramified_Siegel_series_250901.tex:1261-1297`) for diagonal matrices
when $\psi$ is given as a smooth unitary character of conductor $0$. -/
theorem siegelSeries_zero_triv_explicit_diag_of_conductor_zero [MeasurableSpace F] [BorelSpace F]
    (h2u : IsUnit (2 : 𝒪[F])) {ψ : AddChar F ℂ} (hψ : IsSmoothUnitaryAddChar ψ)
    (hc : addCharConductor hψ = 0) {ϖ : Fˣ} (hϖ : TauCeti.normalizedValuation F ϖ = .ofAdd 1)
    {n : ℕ} (α : Fin n → 𝒪[F]ˣ) (e : Fin n → ℤ) (s : ℂ) :
    let B : symSubmodule F n := symDiagonal fun i ↦ ((α i : 𝒪[F]) : F) * (ϖ : F) ^ (e i)
    siegelSeries h2u ψ 1 (fun _ ↦ one_pow 2) ⟨0, Nat.zero_lt_succ n⟩ B s =
      explicitSiegelZeroTriv h2u ϖ α e s :=
  siegelSeries_zero_triv_explicit_diag h2u ((isOrderZeroAddChar_def ψ).mpr ⟨hψ, hc⟩) hϖ α e s

/-- **`v2` Theorem 4.2**
(`On_the_calculation_of_the_ramified_Siegel_series_250901.tex:1261-1297`) for any
$\mathrm{GL}_n(\mathfrak{o}_F)$-congruent Jordan splitting
$B = {}^{\mathrm{T}}U\,\mathrm{diag}(\alpha_i \pi^{e_i})\,U$. -/
theorem siegelSeries_zero_triv_explicit [MeasurableSpace F] [BorelSpace F]
    (h2u : IsUnit (2 : 𝒪[F])) {ψ : AddChar F ℂ} (hψ0 : IsOrderZeroAddChar ψ)
    {ϖ : Fˣ} (hϖ : TauCeti.normalizedValuation F ϖ = .ofAdd 1)
    {n : ℕ} (U : GL (Fin n) 𝒪[F]) (α : Fin n → 𝒪[F]ˣ) (e : Fin n → ℤ) (s : ℂ) :
    let B : symSubmodule F n := symCongrTranspose (U.val.map (algebraMap 𝒪[F] F))
      (symDiagonal fun i ↦ ((α i : 𝒪[F]) : F) * (ϖ : F) ^ (e i))
    siegelSeries h2u ψ 1 (fun _ ↦ one_pow 2) ⟨0, Nat.zero_lt_succ n⟩ B s =
      explicitSiegelZeroTriv h2u ϖ α e s := by
  intro B
  rw [show B = symCongrTranspose (U.val.map (algebraMap 𝒪[F] F))
      (symDiagonal fun i ↦ ((α i : 𝒪[F]) : F) * (ϖ : F) ^ (e i)) from rfl,
    siegelSeries_symCongrTranspose]
  exact siegelSeries_zero_triv_explicit_diag h2u hψ0 hϖ α e s

/-- **`v2` Theorem 4.2**
(`On_the_calculation_of_the_ramified_Siegel_series_250901.tex:1261-1297`) for arbitrary integral
nondegenerate symmetric matrices $B \in \mathrm{Sym}_n(\mathfrak{o}_F) \cap S_n(F)$ via Jordan
splitting. -/
theorem siegelSeries_zero_triv_exists_explicit [MeasurableSpace F] [BorelSpace F]
    (h2u : IsUnit (2 : 𝒪[F])) {ψ : AddChar F ℂ} (hψ0 : IsOrderZeroAddChar ψ)
    {ϖ : Fˣ} (hϖ : TauCeti.normalizedValuation F ϖ = .ofAdd 1)
    {n : ℕ} {B : symSubmodule F n} (hB : B ∈ symLattice F n 0 ∩ nondegSymSet F n) :
    ∃ (α : Fin n → 𝒪[F]ˣ) (e : Fin n → ℤ),
      Monotone e ∧ (∀ i, 0 ≤ e i) ∧
        (∃ U : GL (Fin n) 𝒪[F],
          B = symCongrTranspose (U.val.map (algebraMap 𝒪[F] F))
            (symDiagonal fun i ↦ ((α i : 𝒪[F]) : F) * (ϖ : F) ^ (e i))) ∧
        ∀ s : ℂ,
          siegelSeries h2u ψ 1 (fun _ ↦ one_pow 2) ⟨0, Nat.zero_lt_succ n⟩ B s =
            explicitSiegelZeroTriv h2u ϖ α e s := by
  obtain ⟨U, α, e, hmono, hnn, hBeq⟩ := integral_jordan_splitting h2u hϖ hB
  refine ⟨α, e, hmono, hnn, ⟨U, hBeq⟩, fun s ↦ ?_⟩
  rw [hBeq]
  exact siegelSeries_zero_triv_explicit h2u hψ0 hϖ U α e s

end MainTheorems

end Papers.arxiv_2302_04429
