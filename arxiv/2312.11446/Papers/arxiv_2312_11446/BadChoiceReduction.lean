module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wallace Peaslee, Attila Sali, Jun Yan, "An
   intermediate case of exponential multivalued forbidden matrix configuration",
   arXiv:2312.11446, https://arxiv.org/abs/2312.11446. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_11446.ClosureDigraph
public import Papers.arxiv_2312_11446.GoodChoiceReduction

import Mathlib.Data.Finset.Max
import Mathlib.Tactic

/-!
# Special Blocks, Bad-Choice Reduction, and Proof of Theorem 1.5

This module formalizes the second half of Section 3.2 (special blocks, Proposition 3.9, and
Theorem 3.4) together with the full bilateral statement of Theorem 1.5 of Wallace Peaslee, Attila
Sali, and Jun Yan, *An intermediate case of exponential multivalued forbidden matrix configuration*
(`arXiv:2312.11446v1`), under standard Lean axioms:

- **Special blocks (`IsSpecialBlock`, `specialBlockCount`)**: canonical order-independent predicate
  for special blocks on `X`, equivalence `isSpecialBlock_iff_of_isBlockOrdering` with block
  orderings, and `specialBlockCount_le_nonSingletonBlockCount`.
- **Strengthened block bound (`valid01Count_add_special_le`)**: Proposition 3.9 proving
  `c(B, X) + s(B, X) ≤ |X| + b(B, X) + 1` (and `c(B, X) ≤ |X| + b(B, X) - s(B, X) + 1`) via the
  four-case replacement of colliding threshold columns.
- **Bad-choice reduction (`exists_goodChoice_nonSingleton_le`, `forbChoice_le_maxTCMWeight`,
  `max_forbChoice_isBad_le`)**: Theorem 3.4 replacing `I` and `I^c` triples along a linear order
  extending the original block order on `[m]` so every non-special block of size `≥ 2` on `X`
  contains a non-edge of `D_{B'}(X)`.
- **Main reduction theorem (`forb_targetM_sub_le_maxTCMWeight`, `forb_targetM_bounds`)**:
  Theorem 1.5 bounding `forb(m, r, M) - (r - 1)^m - m(r - 1)^{m - 1}` between
  `H_2(m, (r - 1)/(r - 2)) (r - 2)^{m - 2}` and `H(m, (r - 1)/(r - 2)) (r - 2)^{m - 2}` for all
  `m ≥ 0` and `r ≥ 3`.

## Source correspondence

From `mainr_3.tex` (`arXiv:2312.11446v1`):

- Proposition 3.9: `IsSpecialBlock`, `specialBlockCount`,
  `valid01Count_add_special_le`, `valid01Count_le_card_add_blocks_sub_special`.
- Theorem 3.4: `exists_goodChoice_nonSingleton_le`,
  `forbChoice_le_maxTCMWeight`, `max_forbChoice_isBad_le`.
- Theorem 1.5: `forb_targetM_sub_le_maxTCMWeight`, `forb_targetM_bounds`.

## Formalization Notes

None.
-/

public section

open Finset Function

namespace Papers.arxiv_2312_11446

section SpecialBlocksAndProp39

private lemma triple_rot_left {α : Type*} [DecidableEq α] (a b c : α) :
    ({a, b, c} : Finset α) = {b, c, a} := by
  ext w; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

private lemma triple_rot_right {α : Type*} [DecidableEq α] (a b c : α) :
    ({a, b, c} : Finset α) = {c, a, b} := by
  ext w; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

/-- A block `D₀` on `X` is *special* if there exist distinct `i, j ∈ D₀` and `k ∈ X \ D₀` such
that either `k → i` in `closureDigraph B X` with `B_{k,i,j} = I`, or `i → k` in
`closureDigraph B X` with `B_{i,j,k} = I^c`. -/
@[expose] def IsSpecialBlock {m : ℕ} (B : Choice (Fin m)) (X : Finset (Fin m))
    (D₀ : Finset ↥X) : Prop :=
  D₀ ∈ blockSet B X ∧
    ∃ (i j : ↥X) (hij : i ≠ j), i ∈ D₀ ∧ j ∈ D₀ ∧
      ∃ (k : ↥X) (hik : i ≠ k) (hjk : j ≠ k), k ∉ D₀ ∧
        (((closureDigraph B X).Adj k i ∧
            (B.restrict X).matrixOfTriple k i j hik.symm hjk.symm hij = matI) ∨
         ((closureDigraph B X).Adj i k ∧
            (B.restrict X).matrixOfTriple i j k hij hik hjk = matIc))

theorem isSpecialBlock_def {m : ℕ} (B : Choice (Fin m)) (X : Finset (Fin m))
    (D₀ : Finset ↥X) :
    IsSpecialBlock B X D₀ =
      (D₀ ∈ blockSet B X ∧
        ∃ (i j : ↥X) (hij : i ≠ j), i ∈ D₀ ∧ j ∈ D₀ ∧
          ∃ (k : ↥X) (hik : i ≠ k) (hjk : j ≠ k), k ∉ D₀ ∧
            (((closureDigraph B X).Adj k i ∧
                (B.restrict X).matrixOfTriple k i j hik.symm hjk.symm hij = matI) ∨
             ((closureDigraph B X).Adj i k ∧
                (B.restrict X).matrixOfTriple i j k hij hik hjk = matIc))) := rfl

theorem two_le_card_of_isSpecialBlock {m : ℕ} {B : Choice (Fin m)} {X : Finset (Fin m)}
    {D₀ : Finset ↥X} (h : IsSpecialBlock B X D₀) : 2 ≤ D₀.card := by
  obtain ⟨_, i, j, hij, hi, hj, _⟩ := h
  have hsub : {i, j} ⊆ D₀ := Finset.insert_subset_iff.2 ⟨hi, Finset.singleton_subset_iff.2 hj⟩
  simpa [Finset.card_pair hij] using Finset.card_le_card hsub

/-- Characterization of `IsSpecialBlock` in terms of any topological block ordering `D`. -/
theorem isSpecialBlock_iff_of_isBlockOrdering {m t : ℕ} {B : Choice (Fin m)}
    {X : Finset (Fin m)} {D : Fin t ≃ ↥(blockSet B X)} (hD : IsBlockOrdering B X D)
    (γ : Fin t) :
    IsSpecialBlock B X (D γ).1 ↔
      ∃ (i j : ↥X) (hij : i ≠ j), i ∈ (D γ).1 ∧ j ∈ (D γ).1 ∧
        ((∃ (β : Fin t) (k : ↥X) (hki : k ≠ i) (hkj : k ≠ j),
            β < γ ∧ k ∈ (D β).1 ∧
            (B.restrict X).matrixOfTriple k i j hki hkj hij = matI) ∨
         (∃ (β : Fin t) (k : ↥X) (hik : i ≠ k) (hjk : j ≠ k),
            γ < β ∧ k ∈ (D β).1 ∧
            (B.restrict X).matrixOfTriple i j k hij hik hjk = matIc)) := by
  constructor
  · rintro ⟨_, i, j, hij, hi, hj, k, hik, hjk, hk_not, hcases⟩
    refine ⟨i, j, hij, hi, hj, ?_⟩
    let β := blockIdx D k
    have hkβ : k ∈ (D β).1 := (mem_block_iff_blockIdx_eq D k β).2 rfl
    have hβne : β ≠ γ := fun heq ↦ hk_not (heq ▸ hkβ)
    rcases hcases with ⟨hadj_ki, hI⟩ | ⟨hadj_ik, hIc⟩
    · left
      have hβlt : β < γ := (lt_or_gt_of_ne hβne).resolve_right fun hgt ↦
        (indepRel_of_mem_blockSet (D γ).2 hj hi).1
          (closureDigraph_adj_trans_of_ne hij.symm (hD hgt hj hkβ) hadj_ki)
      exact ⟨β, k, hik.symm, hjk.symm, hβlt, hkβ, hI⟩
    · right
      have hγlt : γ < β := (lt_or_gt_of_ne hβne).resolve_left fun hlt ↦
        (indepRel_of_mem_blockSet (D γ).2 hi hj).1
          (closureDigraph_adj_trans_of_ne hij hadj_ik (hD hlt hkβ hj))
      exact ⟨β, k, hik, hjk, hγlt, hkβ, hIc⟩
  · rintro ⟨i, j, hij, hi, hj, ⟨β, k, hki, hkj, hlt, hk, hI⟩ | ⟨β, k, hik, hjk, hlt, hk, hIc⟩⟩
    · have hk_not : k ∉ (D γ).1 := fun hm ↦
        hlt.ne (((mem_block_iff_blockIdx_eq D k β).1 hk).symm.trans
          ((mem_block_iff_blockIdx_eq D k γ).1 hm))
      exact ⟨(D γ).2, i, j, hij, hi, hj, k, hki.symm, hkj.symm, hk_not,
        Or.inl ⟨hD hlt hk hi, hI⟩⟩
    · have hk_not : k ∉ (D γ).1 := fun hm ↦
        hlt.ne' (((mem_block_iff_blockIdx_eq D k β).1 hk).symm.trans
          ((mem_block_iff_blockIdx_eq D k γ).1 hm))
      exact ⟨(D γ).2, i, j, hij, hi, hj, k, hik, hjk, hk_not,
        Or.inr ⟨hD hlt hi hk, hIc⟩⟩

/-- The number `s(B, X)` of special blocks on `X`. -/
@[expose] noncomputable def specialBlockCount {m : ℕ} (B : Choice (Fin m))
    (X : Finset (Fin m)) : ℕ := by
  classical exact ((blockSet B X).filter (IsSpecialBlock B X)).card

theorem specialBlockCount_eq_card_filter {m : ℕ} (B : Choice (Fin m)) (X : Finset (Fin m))
    [DecidablePred (IsSpecialBlock B X)] :
    specialBlockCount B X = ((blockSet B X).filter (IsSpecialBlock B X)).card := by
  rw [specialBlockCount]; congr 1; ext D; simp

theorem specialBlockCount_le_nonSingletonBlockCount {m : ℕ} (B : Choice (Fin m))
    (X : Finset (Fin m)) :
    specialBlockCount B X ≤ nonSingletonBlockCount B X := by
  classical
  rw [specialBlockCount_eq_card_filter, nonSingletonBlockCount_def]
  exact Finset.card_le_card fun D hD ↦ Finset.mem_filter.2
    ⟨(Finset.mem_filter.1 hD).1, two_le_card_of_isSpecialBlock (Finset.mem_filter.1 hD).2⟩

private def isNonConstOnBlock {m t : ℕ} {B : Choice (Fin m)} {X : Finset (Fin m)}
    (D : Fin t ≃ ↥(blockSet B X)) (γ : Fin t) (c : ↥X → Fin 2) : Prop :=
  (∃ x ∈ (D γ).1, c x = 0) ∧ (∃ y ∈ (D γ).1, c y = 1)

private lemma colSingleZero_nonConst {m t : ℕ} {B : Choice (Fin m)} {X : Finset (Fin m)}
    (D : Fin t ≃ ↥(blockSet B X)) {γ : Fin t} {u v : ↥X}
    (hu : u ∈ (D γ).1) (hv : v ∈ (D γ).1) (huv : u ≠ v) :
    isNonConstOnBlock D γ (colSingleZero D γ u) := by
  have hu_idx : blockIdx D u = γ := (mem_block_iff_blockIdx_eq D u γ).1 hu
  have hv_idx : blockIdx D v = γ := (mem_block_iff_blockIdx_eq D v γ).1 hv
  exact ⟨⟨u, hu, by simp [colSingleZero_apply, hu_idx]⟩,
    ⟨v, hv, by simp [colSingleZero_apply, hv_idx, huv.symm]⟩⟩

private lemma colSingleOne_nonConst {m t : ℕ} {B : Choice (Fin m)} {X : Finset (Fin m)}
    (D : Fin t ≃ ↥(blockSet B X)) {γ : Fin t} {u v : ↥X}
    (hu : u ∈ (D γ).1) (hv : v ∈ (D γ).1) (huv : u ≠ v) :
    isNonConstOnBlock D γ (colSingleOne D γ u) := by
  have hu_idx : blockIdx D u = γ := (mem_block_iff_blockIdx_eq D u γ).1 hu
  have hv_idx : blockIdx D v = γ := (mem_block_iff_blockIdx_eq D v γ).1 hv
  exact ⟨⟨v, hv, by simp [colSingleOne_apply, hv_idx, huv.symm]⟩,
    ⟨u, hu, by simp [colSingleOne_apply, hu_idx]⟩⟩

private lemma blockUpperSet_const_other {m t : ℕ} {B : Choice (Fin m)} {X : Finset (Fin m)}
    (D : Fin t ≃ ↥(blockSet B X)) {γ δ : Fin t} (hne : δ ≠ γ)
    {c : ↥X → Fin 2} (hc : c ∈ blockUpperSet B X D γ) :
    ¬ isNonConstOnBlock D δ c := by
  rintro ⟨⟨x, hx, hcx0⟩, ⟨y, hy, hcy1⟩⟩
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have h1 := blockUpperSet_const_one_before D hlt hc hx
    rw [hcx0] at h1; exact absurd h1 (by decide)
  · have h0 := blockUpperSet_const_zero_after D hgt hc hy
    rw [hcy1] at h0; exact absurd h0 (by decide)

private lemma threshCol_not_nonConst {m t : ℕ} {B : Choice (Fin m)} {X : Finset (Fin m)}
    (D : Fin t ≃ ↥(blockSet B X)) (cut δ : Fin t) :
    ¬ isNonConstOnBlock D δ (threshCol D cut) := by
  rintro ⟨⟨x, hx, hcx0⟩, ⟨y, hy, hcy1⟩⟩
  have hx_idx : blockIdx D x = δ := (mem_block_iff_blockIdx_eq D x δ).1 hx
  have hy_idx : blockIdx D y = δ := (mem_block_iff_blockIdx_eq D y δ).1 hy
  simp only [threshCol_apply, hx_idx, hy_idx] at hcx0 hcy1
  by_cases hlt : δ < cut
  · simp [hlt] at hcx0
  · simp [hlt] at hcy1

private lemma threshCol_injective {m t : ℕ} {B : Choice (Fin m)} {X : Finset (Fin m)}
    (D : Fin t ≃ ↥(blockSet B X)) {cut₁ cut₂ : Fin t}
    (heq : threshCol D cut₁ = threshCol D cut₂) : cut₁ = cut₂ := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · obtain ⟨x, hx⟩ := nonempty_of_mem_blockSet (D cut₁).2
    have hx_idx : blockIdx D x = cut₁ := (mem_block_iff_blockIdx_eq D x cut₁).1 hx
    have hval := congrFun heq x
    simp [threshCol_apply, hx_idx, hlt] at hval
  · obtain ⟨x, hx⟩ := nonempty_of_mem_blockSet (D cut₂).2
    have hx_idx : blockIdx D x = cut₂ := (mem_block_iff_blockIdx_eq D x cut₂).1 hx
    have hval := congrFun heq x
    simp [threshCol_apply, hx_idx, hgt] at hval

/-- For every choice `B` on `Fin m` and `X ⊆ [m]`, `c(B, X) + s(B, X) ≤ |X| + b(B, X) + 1`. -/
theorem valid01Count_add_special_le {m : ℕ} (B : Choice (Fin m)) (X : Finset (Fin m)) :
    valid01Count B X + specialBlockCount B X ≤ X.card + nonSingletonBlockCount B X + 1 := by
  classical
  obtain ⟨t, D, hD⟩ := exists_block_ordering B X
  let S : Finset (Fin t) := Finset.univ.filter fun γ ↦ IsSpecialBlock B X (D γ).1
  let S' : Finset (Fin t) := S.filter fun γ ↦ IsCase1Block B X D γ
  let Tset : Finset (Fin t) := S \ S'
  have hS_card : S.card = specialBlockCount B X := by
    rw [specialBlockCount_eq_card_filter]
    exact Finset.card_bij (fun γ _ ↦ (D γ).1)
      (fun γ hγ ↦ Finset.mem_filter.2 ⟨(D γ).2, (Finset.mem_filter.1 hγ).2⟩)
      (fun _ _ _ _ h ↦ D.injective (Subtype.ext h))
      (fun A hA ↦ ⟨D.symm ⟨A, (Finset.mem_filter.1 hA).1⟩,
        Finset.mem_filter.2 ⟨Finset.mem_univ _, by simpa using (Finset.mem_filter.1 hA).2⟩,
        by simp⟩)
  have hSS'_sum : Tset.card + S'.card = specialBlockCount B X := by
    rw [← hS_card]; exact Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ S)
  let U : Finset (↥X → Fin 2) :=
    insert (fun _ : ↥X ↦ (1 : Fin 2)) (Finset.univ.biUnion (blockUpperSet B X D))
  have hU_card : U.card = 1 + ∑ γ : Fin t, (blockUpperSet B X D γ).card := by
    rw [Finset.card_insert_of_notMem (allOne_notMem_biUnion_blockUpperSet B X D),
      Finset.card_biUnion (pairwiseDisjoint_blockUpperSet B X D), add_comm]
  have hb_eq : nonSingletonBlockCount B X =
      ∑ x : Fin t, if 2 ≤ (D x).1.card then 1 else 0 := by
    rw [← Finset.card_filter, nonSingletonBlockCount_def]
    exact (Finset.card_bij (fun γ _ ↦ (D γ).1)
      (fun γ hγ ↦ Finset.mem_filter.2 ⟨(D γ).2, (Finset.mem_filter.1 hγ).2⟩)
      (fun _ _ _ _ h ↦ D.injective (Subtype.ext h))
      (fun A hA ↦ ⟨D.symm ⟨A, (Finset.mem_filter.1 hA).1⟩,
        Finset.mem_filter.2 ⟨Finset.mem_univ _, by simpa using (Finset.mem_filter.1 hA).2⟩,
        by simp⟩)).symm
  have hS'_eq : S'.card = ∑ x : Fin t, if x ∈ S' then 1 else 0 := by
    rw [← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  have hU_S'_le : U.card + S'.card ≤ X.card + nonSingletonBlockCount B X + 1 := by
    rw [hU_card, hb_eq, hS'_eq, add_assoc, ← Finset.sum_add_distrib,
      ← sum_card_of_equiv_blockSet D, ← Finset.sum_add_distrib]
    suffices hsum : ∑ x : Fin t, ((blockUpperSet B X D x).card + if x ∈ S' then 1 else 0) ≤
        ∑ x : Fin t, ((D x).1.card + if 2 ≤ (D x).1.card then 1 else 0) by omega
    refine Finset.sum_le_sum fun γ _ ↦ ?_
    by_cases hS' : γ ∈ S'
    · have hc1 : IsCase1Block B X D γ := (Finset.mem_filter.1 hS').2
      have h2 : 2 ≤ (D γ).1.card := by have := hc1.1; omega
      simp only [hS', h2, ↓reduceIte]
      exact Nat.add_le_add_right (card_blockUpperSet_le_of_isCase1Block D hc1) 1
    · simp only [hS', ↓reduceIte, add_zero]
      by_cases h2 : 2 ≤ (D γ).1.card
      · simp only [h2, ↓reduceIte]; exact card_blockUpperSet_le_succ D γ
      · simp only [h2, ↓reduceIte, add_zero]; exact card_blockUpperSet_le_of_lt_two D (not_le.1 h2)
  let HasBeforeI : Fin t → Prop := fun γ ↦
    ∃ (i' j' : ↥X) (hij' : i' ≠ j'), i' ∈ (D γ).1 ∧ j' ∈ (D γ).1 ∧
      ∃ (β : Fin t) (k' : ↥X) (hk'i' : k' ≠ i') (hk'j' : k' ≠ j'),
        β < γ ∧ k' ∈ (D β).1 ∧
        (B.restrict X).matrixOfTriple k' i' j' hk'i' hk'j' hij' = matI
  let HasAfterIc : Fin t → Prop := fun γ ↦
    ∃ (i j : ↥X) (hij : i ≠ j), i ∈ (D γ).1 ∧ j ∈ (D γ).1 ∧
      ∃ (β : Fin t) (k : ↥X) (hik : i ≠ k) (hjk : j ≠ k),
        γ < β ∧ k ∈ (D β).1 ∧
        (B.restrict X).matrixOfTriple i j k hij hik hjk = matIc
  have hSpec_or : ∀ γ ∈ S, HasBeforeI γ ∨ HasAfterIc γ := fun γ hγ ↦ by
    obtain ⟨i, j, hij, hi, hj, h1 | h2⟩ :=
      (isSpecialBlock_iff_of_isBlockOrdering hD γ).1 (Finset.mem_filter.1 hγ).2
    · exact Or.inl ⟨i, j, hij, hi, hj, h1⟩
    · exact Or.inr ⟨i, j, hij, hi, hj, h2⟩
  let Collide : Fin t → Prop := fun γ ↦
    HasBeforeI γ ∧ ∃ prev ∈ Tset, prev.1 + 1 = γ.1 ∧ ¬ HasBeforeI prev
  have hex_col : ∀ γ : ↥Tset, ∃ c : ↥X → Fin 2,
      c ∈ U ∧ c ∉ valid01Set B X ∧
      (if Collide γ.1 then
         isNonConstOnBlock D γ.1 c ∧ ∀ δ : Fin t, δ ≠ γ.1 → ¬ isNonConstOnBlock D δ c
       else
         ∃ cut : Fin t, c = threshCol D cut ∧
           cut.1 = if HasBeforeI γ.1 then γ.1.1 else γ.1.1 + 1) := by
    rintro ⟨γ, hγT⟩
    obtain ⟨hγS, hγ_notS'⟩ := Finset.mem_sdiff.1 hγT
    have hnot_c1 : ¬ IsCase1Block B X D γ := fun hc1 ↦
      hγ_notS' (Finset.mem_filter.2 ⟨hγS, hc1⟩)
    have hcard2 : 2 ≤ (D γ).1.card :=
      two_le_card_of_isSpecialBlock (Finset.mem_filter.1 hγS).2
    have hmemU : ∀ δ : Fin t, ∀ c ∈ blockUpperSet B X D δ, c ∈ U :=
      fun δ _ hc ↦ Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ⟨δ, Finset.mem_univ _, hc⟩)
    by_cases hcol : Collide γ
    · simp only [hcol, ↓reduceIte]
      obtain ⟨hbef, prev, hprevT, hprev_succ, hprev_nbef⟩ := hcol
      have hprevS : prev ∈ S := (Finset.mem_sdiff.1 hprevT).1
      have haft : HasAfterIc prev := (hSpec_or prev hprevS).resolve_left hprev_nbef
      obtain ⟨i', j', hij', hi'D, hj'D, β', k', hk'i', hk'j', _, hk'D, hI⟩ := hbef
      obtain ⟨i, j, hij, hiD, hjD, β, k, hik, hjk, hprev_lt_β, hkD, hIc⟩ := haft
      have hprev_lt_γ : prev < γ := Fin.lt_def.2 (by omega)
      have hγ_le_β : γ ≤ β := Fin.le_def.2 (by have := Fin.lt_def.1 hprev_lt_β; omega)
      have hi_idx : blockIdx D i < γ := by
        rwa [(mem_block_iff_blockIdx_eq D i prev).1 hiD]
      have hj_idx : blockIdx D j < γ := by
        rwa [(mem_block_iff_blockIdx_eq D j prev).1 hjD]
      have hk'_idx : blockIdx D k' < γ := by
        rwa [(mem_block_iff_blockIdx_eq D k' β').1 hk'D]
      have hdich := singleZero_or_singleOne_mem_blockUpperSet D hcard2 hnot_c1
      by_cases hγ_lt_β : γ < β
      · have hk_idx_gt : γ < blockIdx D k := by
          rwa [(mem_block_iff_blockIdx_eq D k β).1 hkD]
        rcases hdich with hZ | hO
        · let c := colSingleZero D γ j'
          have hcB := hZ j' hj'D
          have hinv : c ∉ valid01Set B X := not_mem_valid01Set_of_matIc hij hik hjk hIc
            (by simp [c, colSingleZero_apply, hi_idx])
            (by simp [c, colSingleZero_apply, hj_idx])
            (by simp [c, colSingleZero_apply, not_lt_of_gt hk_idx_gt, hk_idx_gt.ne'])
          exact ⟨c, hmemU γ c hcB, hinv, colSingleZero_nonConst D hj'D hi'D hij'.symm,
            fun δ hne ↦ blockUpperSet_const_other D hne hcB⟩
        · let c := colSingleOne D γ j'
          have hcB := hO j' hj'D
          have hinv : c ∉ valid01Set B X := not_mem_valid01Set_of_matIc hij hik hjk hIc
            (by simp [c, colSingleOne_apply, hi_idx])
            (by simp [c, colSingleOne_apply, hj_idx])
            (by simp [c, colSingleOne_apply, not_lt_of_gt hk_idx_gt, hk_idx_gt.ne'])
          exact ⟨c, hmemU γ c hcB, hinv, colSingleOne_nonConst D hj'D hi'D hij'.symm,
            fun δ hne ↦ blockUpperSet_const_other D hne hcB⟩
      · have hβ_eq : β = γ := le_antisymm (not_lt.1 hγ_lt_β) hγ_le_β
        have hkDγ : k ∈ (D γ).1 := hβ_eq ▸ hkD
        have hk_idx : blockIdx D k = γ := (mem_block_iff_blockIdx_eq D k γ).1 hkDγ
        have hi'_idx : blockIdx D i' = γ := (mem_block_iff_blockIdx_eq D i' γ).1 hi'D
        have hj'_idx : blockIdx D j' = γ := (mem_block_iff_blockIdx_eq D j' γ).1 hj'D
        by_cases hk_in_pair : k = i' ∨ k = j'
        · have hk_ne_other : ∃ w ∈ (D γ).1, k ≠ w := by
            rcases hk_in_pair with rfl | rfl
            exacts [⟨j', hj'D, hij'⟩, ⟨i', hi'D, hij'.symm⟩]
          obtain ⟨w₀, hw₀D, hkw₀⟩ := hk_ne_other
          by_cases hc2 : (D γ).1.card = 2
          · let c := colSingleZero D γ k
            have hcB := colSingleZero_mem_blockUpperSet_of_card_eq_two D hc2 hkDγ
            have hinv : c ∉ valid01Set B X := not_mem_valid01Set_of_matIc hij hik hjk hIc
              (by simp [c, colSingleZero_apply, hi_idx])
              (by simp [c, colSingleZero_apply, hj_idx])
              (by simp [c, colSingleZero_apply, hk_idx])
            exact ⟨c, hmemU γ c hcB, hinv, colSingleZero_nonConst D hkDγ hw₀D hkw₀,
              fun δ hne ↦ blockUpperSet_const_other D hne hcB⟩
          · have hc3 : 3 ≤ (D γ).1.card := by omega
            have hsub_pair : {i', j'} ⊆ (D γ).1 :=
              Finset.insert_subset_iff.2 ⟨hi'D, Finset.singleton_subset_iff.2 hj'D⟩
            have hrem_pos : 0 < ((D γ).1 \ {i', j'}).card := by
              rw [Finset.card_sdiff_of_subset hsub_pair, Finset.card_pair hij']; omega
            obtain ⟨ℓ, hℓ_mem⟩ := Finset.card_pos.1 hrem_pos
            obtain ⟨hℓD, hℓ_not⟩ := Finset.mem_sdiff.1 hℓ_mem
            have hℓ_ne_k : ℓ ≠ k := fun heq ↦ hℓ_not (by
              rcases hk_in_pair with rfl | rfl <;> simp [heq])
            rcases hdich with hZ | hO
            · let c := colSingleZero D γ k
              have hcB := hZ k hkDγ
              have hinv : c ∉ valid01Set B X := not_mem_valid01Set_of_matIc hij hik hjk hIc
                (by simp [c, colSingleZero_apply, hi_idx])
                (by simp [c, colSingleZero_apply, hj_idx])
                (by simp [c, colSingleZero_apply, hk_idx])
              exact ⟨c, hmemU γ c hcB, hinv, colSingleZero_nonConst D hkDγ hw₀D hkw₀,
                fun δ hne ↦ blockUpperSet_const_other D hne hcB⟩
            · let c := colSingleOne D γ ℓ
              have hcB := hO ℓ hℓD
              have hinv : c ∉ valid01Set B X := not_mem_valid01Set_of_matIc hij hik hjk hIc
                (by simp [c, colSingleOne_apply, hi_idx])
                (by simp [c, colSingleOne_apply, hj_idx])
                (by simp [c, colSingleOne_apply, hk_idx, hℓ_ne_k.symm])
              exact ⟨c, hmemU γ c hcB, hinv, colSingleOne_nonConst D hℓD hkDγ hℓ_ne_k,
                fun δ hne ↦ blockUpperSet_const_other D hne hcB⟩
        · push Not at hk_in_pair
          obtain ⟨hki', hkj'⟩ := hk_in_pair
          rcases hdich with hZ | hO
          · let c := colSingleZero D γ k
            have hcB := hZ k hkDγ
            have hinv : c ∉ valid01Set B X := not_mem_valid01Set_of_matIc hij hik hjk hIc
              (by simp [c, colSingleZero_apply, hi_idx])
              (by simp [c, colSingleZero_apply, hj_idx])
              (by simp [c, colSingleZero_apply, hk_idx])
            exact ⟨c, hmemU γ c hcB, hinv, colSingleZero_nonConst D hkDγ hi'D hki',
              fun δ hne ↦ blockUpperSet_const_other D hne hcB⟩
          · let c := colSingleOne D γ k
            have hcB := hO k hkDγ
            have hI' : (B.restrict X).matrixOfTriple i' j' k' hij' hk'i'.symm hk'j'.symm = matI :=
              (matrixOfTriple_eq_matI_of_set_eq (B.restrict X) hk'i' hk'j' hij'
                hij' hk'i'.symm hk'j'.symm (triple_rot_left k' i' j')).1 hI
            have hinv : c ∉ valid01Set B X :=
              not_mem_valid01Set_of_matI hij' hk'i'.symm hk'j'.symm hI'
                (by simp [c, colSingleOne_apply, hi'_idx, hki'.symm])
                (by simp [c, colSingleOne_apply, hj'_idx, hkj'.symm])
                (by simp [c, colSingleOne_apply, hk'_idx])
            exact ⟨c, hmemU γ c hcB, hinv, colSingleOne_nonConst D hkDγ hi'D hki',
              fun δ hne ↦ blockUpperSet_const_other D hne hcB⟩
    · simp only [hcol, ↓reduceIte]
      by_cases hbef : HasBeforeI γ
      · have ⟨i', j', hij', hi'D, hj'D, β', k', hk'i', hk'j', _, hk'D, hI⟩ := hbef
        let c := threshCol D γ
        have hk'_idx : blockIdx D k' < γ := by
          rwa [(mem_block_iff_blockIdx_eq D k' β').1 hk'D]
        have hi'_idx : blockIdx D i' = γ := (mem_block_iff_blockIdx_eq D i' γ).1 hi'D
        have hj'_idx : blockIdx D j' = γ := (mem_block_iff_blockIdx_eq D j' γ).1 hj'D
        have hI' := (matrixOfTriple_eq_matI_of_set_eq (B.restrict X) hk'i' hk'j' hij'
          hij' hk'i'.symm hk'j'.symm (triple_rot_left k' i' j')).1 hI
        have hinv : c ∉ valid01Set B X :=
          not_mem_valid01Set_of_matI hij' hk'i'.symm hk'j'.symm hI'
            (by simp [c, threshCol_apply, hi'_idx])
            (by simp [c, threshCol_apply, hj'_idx])
            (by simp [c, threshCol_apply, hk'_idx])
        exact ⟨c, hmemU γ c (threshCol_mem_blockUpperSet B X D γ), hinv,
          γ, rfl, by simp [hbef]⟩
      · have haft : HasAfterIc γ := (hSpec_or γ hγS).resolve_left hbef
        obtain ⟨i, j, hij, hiD, hjD, β, k, hik, hjk, hγltβ, hkD, hIc⟩ := haft
        let γ_next : Fin t := ⟨γ.1 + 1, by have := Fin.lt_def.1 hγltβ; have := β.2; omega⟩
        let c := threshCol D γ_next
        have hi_lt : blockIdx D i < γ_next := by
          rw [(mem_block_iff_blockIdx_eq D i γ).1 hiD]
          exact Fin.lt_def.2 (by dsimp [γ_next]; omega)
        have hj_lt : blockIdx D j < γ_next := by
          rw [(mem_block_iff_blockIdx_eq D j γ).1 hjD]
          exact Fin.lt_def.2 (by dsimp [γ_next]; omega)
        have hk_nlt : ¬ blockIdx D k < γ_next := by
          rw [(mem_block_iff_blockIdx_eq D k β).1 hkD]
          intro hlt
          have h1 := Fin.lt_def.1 hlt
          have h2 := Fin.lt_def.1 hγltβ
          dsimp [γ_next] at h1
          omega
        have hinv : c ∉ valid01Set B X := not_mem_valid01Set_of_matIc hij hik hjk hIc
          (by simp [c, threshCol_apply, hi_lt])
          (by simp [c, threshCol_apply, hj_lt])
          (by simp [c, threshCol_apply, hk_nlt])
        exact ⟨c, hmemU γ_next c (threshCol_mem_blockUpperSet B X D γ_next), hinv,
          γ_next, rfl, by simp [hbef, γ_next]⟩
  let colOf : ↥Tset → ↥X → Fin 2 := fun γ ↦ (hex_col γ).choose
  have hT_le_sdiff : Tset.card ≤ (U \ valid01Set B X).card := by
    nth_rw 1 [← Finset.card_attach]
    refine Finset.card_le_card_of_injOn colOf
      (fun γ _ ↦ Finset.mem_coe.2 (Finset.mem_sdiff.2
        ⟨(hex_col γ).choose_spec.1, (hex_col γ).choose_spec.2.1⟩))
      (fun γ₁ _ γ₂ _ heq ↦ ?_)
    by_contra hne
    have hne_val : γ₁.1 ≠ γ₂.1 := Subtype.coe_ne_coe.2 hne
    have hp₁ := (hex_col γ₁).choose_spec.2.2
    have hp₂ := (hex_col γ₂).choose_spec.2.2
    change (if Collide γ₁.1 then
        isNonConstOnBlock D γ₁.1 (colOf γ₁) ∧
          ∀ δ : Fin t, δ ≠ γ₁.1 → ¬ isNonConstOnBlock D δ (colOf γ₁)
      else ∃ cut : Fin t, colOf γ₁ = threshCol D cut ∧
        cut.1 = if HasBeforeI γ₁.1 then γ₁.1.1 else γ₁.1.1 + 1) at hp₁
    change (if Collide γ₂.1 then
        isNonConstOnBlock D γ₂.1 (colOf γ₂) ∧
          ∀ δ : Fin t, δ ≠ γ₂.1 → ¬ isNonConstOnBlock D δ (colOf γ₂)
      else ∃ cut : Fin t, colOf γ₂ = threshCol D cut ∧
        cut.1 = if HasBeforeI γ₂.1 then γ₂.1.1 else γ₂.1.1 + 1) at hp₂
    by_cases hc₁ : Collide γ₁.1 <;> by_cases hc₂ : Collide γ₂.1
    · simp only [hc₁, ↓reduceIte] at hp₁
      simp only [hc₂, ↓reduceIte] at hp₂
      exact hp₂.2 γ₁.1 hne_val (heq ▸ hp₁.1)
    · simp only [hc₁, ↓reduceIte] at hp₁
      simp only [hc₂, ↓reduceIte] at hp₂
      obtain ⟨cut₂, hcut₂_eq, _⟩ := hp₂
      exact threshCol_not_nonConst D cut₂ γ₁.1 (hcut₂_eq ▸ heq ▸ hp₁.1)
    · simp only [hc₁, ↓reduceIte] at hp₁
      simp only [hc₂, ↓reduceIte] at hp₂
      obtain ⟨cut₁, hcut₁_eq, _⟩ := hp₁
      exact threshCol_not_nonConst D cut₁ γ₂.1 (hcut₁_eq ▸ heq.symm ▸ hp₂.1)
    · simp only [hc₁, ↓reduceIte] at hp₁
      simp only [hc₂, ↓reduceIte] at hp₂
      obtain ⟨cut₁, hcut₁_eq, hval₁⟩ := hp₁
      obtain ⟨cut₂, hcut₂_eq, hval₂⟩ := hp₂
      have hcut_eq : cut₁ = cut₂ :=
        threshCol_injective D (hcut₁_eq.symm.trans (heq.trans hcut₂_eq))
      have hv_eq : (if HasBeforeI γ₁.1 then γ₁.1.1 else γ₁.1.1 + 1) =
          (if HasBeforeI γ₂.1 then γ₂.1.1 else γ₂.1.1 + 1) :=
        hval₁.symm.trans ((congrArg Fin.val hcut_eq).trans hval₂)
      rcases lt_or_gt_of_ne hne_val with hlt | hgt
      · have hlt_v : γ₁.1.1 < γ₂.1.1 := Fin.lt_def.1 hlt
        have hnb₁ : ¬ HasBeforeI γ₁.1 := fun hb₁ ↦ by
          rw [ite_eq_left_iff.2 fun h ↦ (h hb₁).elim] at hv_eq
          by_cases hb₂ : HasBeforeI γ₂.1 <;> simp [hb₂] at hv_eq <;> omega
        have hb₂ : HasBeforeI γ₂.1 := by
          by_contra hnb₂; simp [hnb₁, hnb₂] at hv_eq; omega
        simp only [hnb₁, hb₂, ↓reduceIte] at hv_eq
        exact hc₂ ⟨hb₂, γ₁.1, γ₁.2, hv_eq, hnb₁⟩
      · have hgt_v : γ₂.1.1 < γ₁.1.1 := Fin.lt_def.1 hgt
        have hnb₂ : ¬ HasBeforeI γ₂.1 := fun hb₂ ↦ by
          rw [ite_eq_left_iff.2 fun h ↦ (h hb₂).elim] at hv_eq
          by_cases hb₁ : HasBeforeI γ₁.1 <;> simp [hb₁] at hv_eq <;> omega
        have hb₁ : HasBeforeI γ₁.1 := by
          by_contra hnb₁; simp [hnb₁, hnb₂] at hv_eq; omega
        simp only [hb₁, hnb₂, ↓reduceIte] at hv_eq
        exact hc₁ ⟨hb₁, γ₂.1, γ₂.2, hv_eq.symm, hnb₂⟩
  have hval_sub : valid01Set B X ⊆ U := valid01Set_subset_insert_biUnion_blockUpperSet hD
  have hsdiff_add : (U \ valid01Set B X).card + valid01Count B X = U.card :=
    Finset.card_sdiff_add_card_eq_card hval_sub
  omega

/-- For every choice `B` on `Fin m` and `X ⊆ [m]`,
`c(B, X) ≤ |X| + b(B, X) - s(B, X) + 1`. -/
theorem valid01Count_le_card_add_blocks_sub_special {m : ℕ} (B : Choice (Fin m))
    (X : Finset (Fin m)) :
    valid01Count B X ≤ X.card + nonSingletonBlockCount B X - specialBlockCount B X + 1 := by
  have h1 := valid01Count_add_special_le B X
  have h2 := specialBlockCount_le_nonSingletonBlockCount B X
  omega

end SpecialBlocksAndProp39

section BadChoiceReductionAndMain

private lemma card_triple_bad {V : Type*} [DecidableEq V] {i j k : V}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) : ({i, j, k} : Finset V).card = 3 :=
  Finset.card_eq_three.mpr ⟨i, j, k, hij, hik, hjk, rfl⟩

private lemma sum_powerset_sub_eq_bad (m a : ℕ) :
    ∑ X : Finset (Fin m), a ^ (m - X.card) = (a + 1) ^ m := by
  simpa [add_comm 1 a] using Fintype.sum_pow_mul_eq_add_pow (Fin m) 1 a

private lemma sum_powerset_card_mul_sub_eq_bad (m a : ℕ) :
    ∑ X : Finset (Fin m), X.card * a ^ (m - X.card) = m * (a + 1) ^ (m - 1) := by
  rcases m with _ | m
  · simp only [Nat.zero_mul, Finset.sum_eq_zero_iff, Finset.mem_univ, forall_true_left]
    intro X; rw [Finset.eq_empty_of_isEmpty X]; simp
  · have hpart : (Finset.univ : Finset (Finset (Fin (m + 1)))) =
        (Finset.range (m + 2)).biUnion fun k ↦ Finset.powersetCard k Finset.univ := by
      ext X
      simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_range, Finset.mem_powersetCard,
        true_iff]
      exact ⟨X.card, Nat.lt_succ_of_le (by simpa using Finset.card_le_univ X),
        Finset.subset_univ X, rfl⟩
    have hdisj :
        (Finset.range (m + 2) : Set ℕ).PairwiseDisjoint
          fun k ↦ Finset.powersetCard k (Finset.univ : Finset (Fin (m + 1))) :=
      fun _ _ _ _ hij ↦ Finset.disjoint_left.2 fun _ hi hj ↦
        hij ((Finset.mem_powersetCard.1 hi).2.symm.trans (Finset.mem_powersetCard.1 hj).2)
    rw [hpart, Finset.sum_biUnion hdisj]
    calc
      ∑ x ∈ Finset.range (m + 2),
          ∑ X ∈ Finset.powersetCard x Finset.univ, X.card * a ^ (m + 1 - X.card)
          = ∑ x ∈ Finset.range (m + 2),
              ∑ _X ∈ Finset.powersetCard x Finset.univ, x * a ^ (m + 1 - x) :=
        Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun X hX ↦ by
          rw [(Finset.mem_powersetCard.1 hX).2]
      _ = ∑ x ∈ Finset.range (m + 2), (m + 1).choose x * (x * a ^ (m + 1 - x)) := by
        simp [Finset.sum_const, Finset.card_powersetCard]
      _ = ∑ k ∈ Finset.range (m + 1),
            (m + 1).choose (k + 1) * ((k + 1) * a ^ (m + 1 - (k + 1))) := by
        rw [Finset.sum_range_succ']; simp
      _ = ∑ k ∈ Finset.range (m + 1), (m + 1) * (m.choose k * a ^ (m - k)) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Nat.succ_sub_succ_eq_sub, ← mul_assoc, ← Nat.add_one_mul_choose_eq m k,
          mul_assoc, mul_comm (m.choose k)]
      _ = (m + 1) * ∑ k ∈ Finset.range (m + 1), m.choose k * a ^ (m - k) := by
        rw [← Finset.mul_sum]
      _ = (m + 1) * (a + 1) ^ m := by
        have hbin := add_pow 1 a m
        simp only [one_pow, one_mul] at hbin
        rw [add_comm a 1, hbin]; congr 1
        exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _

private lemma zeroImpDigraph_adj_iff_exists_bad {m : ℕ} (B : Choice (Fin m)) (X : Finset (Fin m))
    (i j : ↥X) :
    (zeroImpDigraph B X).Adj i j ↔
      ∃ k : ↥X, ∃ (hij : i.1 ≠ j.1) (hik : i.1 ≠ k.1) (hjk : j.1 ≠ k.1),
        let s : Finset (Fin m) := {i.1, j.1, k.1}
        let hs : s.card = 3 := card_triple_bad hij hik hjk
        B.forbidsZeroAt s hs ⟨i.1, by simp [s]⟩ = true ∧
        B.forbidsZeroAt s hs ⟨j.1, by simp [s]⟩ = false := by
  classical
  rw [zeroImpDigraph_adj]
  change 0 < (Finset.univ.filter _).card ↔ _
  rw [Finset.card_pos]
  simp only [Finset.Nonempty, Finset.mem_filter, Finset.mem_univ, true_and]

private def isGoodTripleBool {m : ℕ} (B : Choice (Fin m)) (s : Finset (Fin m))
    (hs : s.card = 3) : Bool :=
  decide ((∃ u ∈ s.attach, B.forbidsZeroAt s hs u = true) ∧
    (∃ v ∈ s.attach, B.forbidsZeroAt s hs v = false))

private lemma restrict_matI_or_matIc_of_not_both {m : ℕ} (B : Choice (Fin m))
    {X : Finset (Fin m)} {a b c : ↥X} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hnot : isGoodTripleBool B {a.1, b.1, c.1}
      (card_triple_bad (Subtype.coe_ne_coe.2 hab) (Subtype.coe_ne_coe.2 hac)
        (Subtype.coe_ne_coe.2 hbc)) = false) :
    (B.restrict X).matrixOfTriple a b c hab hac hbc = matI ∨
      (B.restrict X).matrixOfTriple a b c hab hac hbc = matIc := by
  have hab_v : a.1 ≠ b.1 := Subtype.coe_ne_coe.2 hab
  have hac_v : a.1 ≠ c.1 := Subtype.coe_ne_coe.2 hac
  have hbc_v : b.1 ≠ c.1 := Subtype.coe_ne_coe.2 hbc
  let s : Finset (Fin m) := {a.1, b.1, c.1}
  let hs : s.card = 3 := card_triple_bad hab_v hac_v hbc_v
  have hmap : ({a, b, c} : Finset ↥X).map ⟨Subtype.val, Subtype.val_injective⟩ = s := by
    ext x; simp [s]
  have hnot_and := decide_eq_false_iff_not.1 hnot
  by_cases hex_t : ∃ u ∈ s.attach, B.forbidsZeroAt s hs u = true
  · right
    have hno_f : ¬ ∃ v ∈ s.attach, B.forbidsZeroAt s hs v = false :=
      fun hex_f ↦ hnot_and ⟨hex_t, hex_f⟩
    rw [(B.restrict X).matrixOfTriple_eq_matIc_iff hab hac hbc]
    intro u
    rw [Choice.restrict_forbidsZeroAt]
    have hu_mem : u.1.1 ∈ s := hmap ▸ Finset.mem_map.2 ⟨u.1, u.2, rfl⟩
    have htrue : B.forbidsZeroAt s hs ⟨u.1.1, hu_mem⟩ = true := by
      cases hb : B.forbidsZeroAt s hs ⟨u.1.1, hu_mem⟩
      · exact (hno_f ⟨⟨u.1.1, hu_mem⟩, Finset.mem_attach _ _, hb⟩).elim
      · rfl
    exact (B.forbidsZeroAt_congr hmap _ hs rfl).trans htrue
  · left
    rw [(B.restrict X).matrixOfTriple_eq_matI_iff hab hac hbc]
    intro u
    rw [Choice.restrict_forbidsZeroAt]
    have hu_mem : u.1.1 ∈ s := hmap ▸ Finset.mem_map.2 ⟨u.1, u.2, rfl⟩
    have hfalse : B.forbidsZeroAt s hs ⟨u.1.1, hu_mem⟩ = false := by
      cases hb : B.forbidsZeroAt s hs ⟨u.1.1, hu_mem⟩
      · rfl
      · exact (hex_t ⟨⟨u.1.1, hu_mem⟩, Finset.mem_attach _ _, hb⟩).elim
    exact (B.forbidsZeroAt_congr hmap _ hs rfl).trans hfalse

/-- For every choice `B` on `Fin m`, there exists a good choice `B'` on `Fin m` (obtained by
replacing `I` and `I^c` triples with `A_2` along a linear order compatible with the original
blocks on `[m]`) such that for every `X ⊆ [m]`,
`nonSingletonBlockCount B X ≤ nonEdgeCount B' X + specialBlockCount B X`, and consequently
`valid01Count B X ≤ nonEdgeCount B' X + X.card + 1`. -/
theorem exists_goodChoice_nonSingleton_le {m : ℕ} (B : Choice (Fin m)) :
    ∃ B' : Choice (Fin m), B'.IsGood ∧
      ∀ X : Finset (Fin m),
        nonSingletonBlockCount B X ≤ nonEdgeCount B' X + specialBlockCount B X ∧
        valid01Count B X ≤ nonEdgeCount B' X + X.card + 1 := by
  classical
  obtain ⟨t₀, D₀, _⟩ := exists_block_ordering B Finset.univ
  let key : Fin m → ℕ := fun x ↦ (blockIdx D₀ ⟨x, Finset.mem_univ x⟩).1 * (m + 1) + x.1
  have hkey_inj : Function.Injective key := fun x y hxy ↦ by
    dsimp only [key] at hxy
    have hx := x.2
    have hy := y.2
    let b₁ := (blockIdx D₀ ⟨x, Finset.mem_univ x⟩).1
    let b₂ := (blockIdx D₀ ⟨y, Finset.mem_univ y⟩).1
    change b₁ * (m + 1) + x.1 = b₂ * (m + 1) + y.1 at hxy
    rcases lt_trichotomy b₁ b₂ with hlt | heq | hgt
    · have hle : (b₁ + 1) * (m + 1) ≤ b₂ * (m + 1) := Nat.mul_le_mul_right (m + 1) hlt
      rw [Nat.add_mul, one_mul] at hle
      omega
    · rw [heq] at hxy; exact Fin.ext (by omega)
    · have hle : (b₂ + 1) * (m + 1) ≤ b₁ * (m + 1) := Nat.mul_le_mul_right (m + 1) hgt
      rw [Nat.add_mul, one_mul] at hle
      omega
  let B' : Choice (Fin m) :=
    { forbidsZeroAt := fun s hs u ↦
        if isGoodTripleBool B s hs then
          B.forbidsZeroAt s hs u
        else
          decide (key u.1 < (s.image key).max'
            ((Finset.card_pos.1 (by omega : 0 < s.card)).image key)) }
  have hB'_good : B'.IsGood := fun s hs ↦ by
    by_cases hg : isGoodTripleBool B s hs = true
    · simp only [B', hg, ↓reduceIte]
      obtain ⟨⟨u, _, hu⟩, ⟨v, _, hv⟩⟩ := decide_eq_true_iff.1 hg
      exact ⟨⟨u, hu⟩, ⟨v, hv⟩⟩
    · have hgf : isGoodTripleBool B s hs = false := Bool.eq_false_of_not_eq_true hg
      simp only [B', hgf, Bool.false_eq_true, ↓reduceIte]
      have hne_img : (s.image key).Nonempty :=
        (Finset.card_pos.1 (by omega : 0 < s.card)).image key
      let M := (s.image key).max' hne_img
      obtain ⟨w, hws, hkw⟩ := Finset.mem_image.1 (Finset.max'_mem _ hne_img)
      have herase_ne : (s.erase w).Nonempty :=
        Finset.card_pos.1 (by rw [Finset.card_erase_of_mem hws]; omega)
      obtain ⟨z, hzs⟩ := herase_ne
      obtain ⟨hzw, hzs'⟩ := Finset.mem_erase.1 hzs
      have hkz_le : key z ≤ M := Finset.le_max' _ _ (Finset.mem_image_of_mem key hzs')
      have hkz_ne : key z ≠ M := fun heq ↦ hzw (hkey_inj (heq.trans hkw.symm))
      have hkz_lt : key z < M := lt_of_le_of_ne hkz_le hkz_ne
      exact ⟨⟨⟨z, hzs'⟩, decide_eq_true hkz_lt⟩, ⟨⟨w, hws⟩, by simp [hkw]⟩⟩
  refine ⟨B', hB'_good, fun X ↦ ?_⟩
  suffices hb_le : nonSingletonBlockCount B X ≤ nonEdgeCount B' X + specialBlockCount B X by
    refine ⟨hb_le, ?_⟩
    have hp := valid01Count_add_special_le B X
    omega
  obtain ⟨t, D, hD⟩ := exists_block_ordering B X
  let NS : Finset (Finset ↥X) :=
    (blockSet B X).filter fun A ↦ 2 ≤ A.card ∧ ¬ IsSpecialBlock B X A
  have hNS_sum : NS.card + specialBlockCount B X = nonSingletonBlockCount B X := by
    rw [specialBlockCount_eq_card_filter, nonSingletonBlockCount_def]
    have hsub : (blockSet B X).filter (IsSpecialBlock B X) ⊆
        (blockSet B X).filter (fun A ↦ 2 ≤ A.card) := fun A hA ↦
      Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hA).1,
        two_le_card_of_isSpecialBlock (Finset.mem_filter.1 hA).2⟩
    have hsdiff_eq : ((blockSet B X).filter (fun A ↦ 2 ≤ A.card)) \
        ((blockSet B X).filter (IsSpecialBlock B X)) = NS := by
      ext A; simp only [NS, Finset.mem_sdiff, Finset.mem_filter]; tauto
    rw [← hsdiff_eq]
    exact Finset.card_sdiff_add_card_eq_card hsub
  suffices hNS_le : NS.card ≤ nonEdgeCount B' X by omega
  let EX : Finset (Sym2 ↥X) := Finset.univ.filter fun e ↦
    ¬ e.IsDiag ∧ ∀ u v : ↥X, e = s(u, v) →
      ¬ (zeroImpDigraph B' X).Adj u v ∧ ¬ (zeroImpDigraph B' X).Adj v u
  have hEX_card : nonEdgeCount B' X = EX.card := by
    rw [nonEdgeCount_def]
    have hset : {e : Sym2 ↥X | ¬ e.IsDiag ∧ ∀ u v : ↥X, e = s(u, v) →
        ¬ (zeroImpDigraph B' X).Adj u v ∧ ¬ (zeroImpDigraph B' X).Adj v u} =
        (EX : Set (Sym2 ↥X)) := by ext e; simp [EX]
    rw [hset, Set.ncard_coe_finset]
  rw [hEX_card]
  have hex_pair : ∀ A : ↥NS, ∃ e ∈ EX, ∀ w ∈ e, w ∈ A.1 := by
    rintro ⟨A, hA_NS⟩
    obtain ⟨hA_mem, hA_card, hA_nspec⟩ := Finset.mem_filter.1 hA_NS
    have hA_ne : A.Nonempty := Finset.card_pos.1 (by omega)
    obtain ⟨i, hiA, hki⟩ := Finset.mem_image.1 (Finset.min'_mem _
      (hA_ne.image fun x : ↥X ↦ key x.1))
    have hi_min : ∀ x ∈ A, key i.1 ≤ key x.1 := fun x hx ↦ by
      rw [hki]; exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ hx)
    have hA_er_ne : (A.erase i).Nonempty :=
      Finset.card_pos.1 (by rw [Finset.card_erase_of_mem hiA]; omega)
    obtain ⟨j, hj_er, hkj⟩ := Finset.mem_image.1 (Finset.min'_mem _
      (hA_er_ne.image fun x : ↥X ↦ key x.1))
    obtain ⟨hji, hjA⟩ := Finset.mem_erase.1 hj_er
    have hij : i ≠ j := hji.symm
    have hj_min : ∀ x ∈ A, x ≠ i → key j.1 ≤ key x.1 := fun x hx hxi ↦ by
      rw [hkj]
      exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_erase.2 ⟨hxi, hx⟩))
    have hno_dir : ∀ u v : ↥X, u ∈ A → v ∈ A → u ≠ v →
        (∀ k ∈ A, k ≠ u → k ≠ v → key u.1 < key k.1 ∧ key v.1 < key k.1) →
        ¬ (zeroImpDigraph B' X).Adj u v := by
      intro u v huA hvA huv hk_gt hadj
      obtain ⟨k, huv_v, huk_v, hvk_v, htr, hfl⟩ :=
        (zeroImpDigraph_adj_iff_exists_bad B' X u v).1 hadj
      have huk : u ≠ k := fun h ↦ huk_v (congrArg Subtype.val h)
      have hvk : v ≠ k := fun h ↦ hvk_v (congrArg Subtype.val h)
      let s : Finset (Fin m) := {u.1, v.1, k.1}
      let hs : s.card = 3 := card_triple_bad huv_v huk_v hvk_v
      dsimp only [B'] at htr hfl
      by_cases hg : isGoodTripleBool B s hs = true
      · rw [ite_eq_left_iff.2 fun h ↦ (h hg).elim] at htr hfl
        have hadjB : (zeroImpDigraph B X).Adj u v :=
          (zeroImpDigraph_adj_iff_exists_bad B X u v).2 ⟨k, huv_v, huk_v, hvk_v, htr, hfl⟩
        exact (indepRel_of_mem_blockSet hA_mem huA hvA).1
          (zeroImpDigraph_le_closureDigraph B X hadjB)
      · have hgf : isGoodTripleBool B s hs = false := Bool.eq_false_of_not_eq_true hg
        by_cases hkA : k ∈ A
        · obtain ⟨_, hvk_lt⟩ := hk_gt k hkA huk.symm hvk.symm
          rw [ite_eq_right_iff.2 fun h ↦ (hg h).elim, decide_eq_false_iff_not] at hfl
          have hne_img : (s.image key).Nonempty :=
            (Finset.card_pos.1 (by omega : 0 < s.card)).image key
          have hkk_le : key k.1 ≤ (s.image key).max' hne_img :=
            Finset.le_max' _ _ (Finset.mem_image_of_mem key (by simp [s]))
          exact hfl (lt_of_lt_of_le hvk_lt hkk_le)
        · have hmat := restrict_matI_or_matIc_of_not_both B huv huk hvk hgf
          let γ : Fin t := D.symm ⟨A, hA_mem⟩
          have hDγ : (D γ).1 = A := by simp [γ]
          let β : Fin t := blockIdx D k
          have hkβ : k ∈ (D β).1 := (mem_block_iff_blockIdx_eq D k β).2 rfl
          have hβne : β ≠ γ := fun heq ↦ hkA (hDγ ▸ heq ▸ hkβ)
          have huD : u ∈ (D γ).1 := hDγ.symm ▸ huA
          have hvD : v ∈ (D γ).1 := hDγ.symm ▸ hvA
          rcases lt_or_gt_of_ne hβne with hβlt | hγlt
          · rcases hmat with hI | hIc
            · have hI' := (matrixOfTriple_eq_matI_of_set_eq (B.restrict X) huv huk hvk
                huk.symm hvk.symm huv (triple_rot_right u v k)).1 hI
              exact hA_nspec (hDγ ▸ (isSpecialBlock_iff_of_isBlockOrdering hD γ).2
                ⟨u, v, huv, huD, hvD, Or.inl ⟨β, k, huk.symm, hvk.symm, hβlt, hkβ, hI'⟩⟩)
            · have hIc' := (matrixOfTriple_eq_matIc_of_set_eq (B.restrict X) huv huk hvk
                huk.symm hvk.symm huv (triple_rot_right u v k)).1 hIc
              exact block_not_matIc_before hD hβlt hkβ huD hvD huv huk.symm hvk.symm hIc'
          · rcases hmat with hI | hIc
            · exact block_not_matI_after hD hγlt huD hvD hkβ huv huk hvk hI
            · exact hA_nspec (hDγ ▸ (isSpecialBlock_iff_of_isBlockOrdering hD γ).2
                ⟨u, v, huv, huD, hvD, Or.inr ⟨β, k, huk, hvk, hγlt, hkβ, hIc⟩⟩)
    have hgt_ij : ∀ k ∈ A, k ≠ i → k ≠ j → key i.1 < key k.1 ∧ key j.1 < key k.1 := by
      intro k hkA hki' hkj'
      have hj_le : key j.1 ≤ key k.1 := hj_min k hkA hki'
      have hj_ne : key j.1 ≠ key k.1 := fun heq ↦ hkj' (Subtype.ext (hkey_inj heq)).symm
      have hj_lt : key j.1 < key k.1 := lt_of_le_of_ne hj_le hj_ne
      exact ⟨lt_of_le_of_lt (hi_min j hjA) hj_lt, hj_lt⟩
    have hgt_ji : ∀ k ∈ A, k ≠ j → k ≠ i → key j.1 < key k.1 ∧ key i.1 < key k.1 :=
      fun k hkA hkj' hki' ↦ (hgt_ij k hkA hki' hkj').symm
    refine ⟨s(i, j), Finset.mem_filter.2 ⟨Finset.mem_univ _, Sym2.mk_isDiag_iff.not.2 hij,
      fun u v huv_eq ↦ ?_⟩, fun w hw ↦ ?_⟩
    · rcases Sym2.eq_iff.1 huv_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨hno_dir i j hiA hjA hij hgt_ij, hno_dir j i hjA hiA hij.symm hgt_ji⟩
      · exact ⟨hno_dir j i hjA hiA hij.symm hgt_ji, hno_dir i j hiA hjA hij hgt_ij⟩
    · rcases Sym2.mem_iff.1 hw with rfl | rfl <;> assumption
  nth_rw 1 [← Finset.card_attach]
  refine Finset.card_le_card_of_injOn (fun A ↦ (hex_pair A).choose)
    (fun A _ ↦ Finset.mem_coe.2 (hex_pair A).choose_spec.1)
    (fun A₁ _ A₂ _ heq ↦ ?_)
  dsimp only at heq
  induction hsym : (hex_pair A₁).choose using Sym2.ind with | _ u v =>
    have hu₁ : u ∈ A₁.1 := (hex_pair A₁).choose_spec.2 u (hsym ▸ Sym2.mem_mk_left u v)
    have hu₂ : u ∈ A₂.1 := (hex_pair A₂).choose_spec.2 u (heq ▸ hsym ▸ Sym2.mem_mk_left u v)
    have hmem₁ : A₁.1 ∈ blockSet B X := (Finset.mem_filter.1 A₁.2).1
    have hmem₂ : A₂.1 ∈ blockSet B X := (Finset.mem_filter.1 A₂.2).1
    exact Subtype.ext
      ((eq_blockOf_of_mem_blockSet hmem₁ hu₁).trans (eq_blockOf_of_mem_blockSet hmem₂ hu₂).symm)

/-- **Choice-level upper bound**: for every `m : ℕ`, `3 ≤ r`, and *every* choice `B` on `Fin m`
(whether good or bad),
`forb(m, r, B) ≤ (r - 1)^m + m(r - 1)^{m - 1} + H(m, (r - 1)/(r - 2)) (r - 2)^{m - 2}`. -/
theorem forbChoice_le_maxTCMWeight {m r : ℕ} (hr : 3 ≤ r) (B : Choice (Fin m)) :
    (forbChoice m r B : ℝ) ≤
      ((r : ℝ) - 1) ^ m + (m : ℝ) * ((r : ℝ) - 1) ^ (m - 1) +
        maxTCMWeight m (((r : ℝ) - 1) / ((r : ℝ) - 2)) * ((r : ℝ) - 2) ^ (m - 2) := by
  obtain ⟨B', hB', hbound⟩ := exists_goodChoice_nonSingleton_le B
  have hnat : forbChoice m r B ≤
      (r - 1) ^ m + m * (r - 1) ^ (m - 1) +
        ∑ X : Finset (Fin m), nonEdgeCount B' X * (r - 2) ^ (m - X.card) := by
    rw [forbChoice_eq_sum_mul (by omega : 2 ≤ r) B]
    calc
      ∑ X : Finset (Fin m), valid01Count B X * (r - 2) ^ (m - X.card)
          ≤ ∑ X : Finset (Fin m),
              (nonEdgeCount B' X + X.card + 1) * (r - 2) ^ (m - X.card) :=
        Finset.sum_le_sum fun X _ ↦ Nat.mul_le_mul_right _ (hbound X).2
      _ = (∑ X : Finset (Fin m), nonEdgeCount B' X * (r - 2) ^ (m - X.card)) +
          (∑ X : Finset (Fin m), X.card * (r - 2) ^ (m - X.card)) +
          (∑ X : Finset (Fin m), (r - 2) ^ (m - X.card)) := by
        simp_rw [Nat.add_mul, one_mul, Finset.sum_add_distrib]
      _ = (r - 1) ^ m + m * (r - 1) ^ (m - 1) +
          ∑ X : Finset (Fin m), nonEdgeCount B' X * (r - 2) ^ (m - X.card) := by
        rw [sum_powerset_card_mul_sub_eq_bad, sum_powerset_sub_eq_bad,
          show r - 2 + 1 = r - 1 by omega]
        ring
  have hreal : (forbChoice m r B : ℝ) ≤
      (((r - 1) ^ m + m * (r - 1) ^ (m - 1) +
        ∑ X : Finset (Fin m), nonEdgeCount B' X * (r - 2) ^ (m - X.card) : ℕ) : ℝ) := by
    exact_mod_cast hnat
  have hr1 : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hr2 : ((r - 2 : ℕ) : ℝ) = (r : ℝ) - 2 := by rw [Nat.cast_sub (by omega)]; norm_num
  push_cast at hreal
  rw [hr1, hr2, sum_nonEdgeCount_mul_pow hr hB'] at hreal
  have hw_le := tcmWeight_le_maxTCMWeight (B'.toTCM hB') (((r : ℝ) - 1) / ((r : ℝ) - 2))
  have hr_real : (3 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hpow_nonneg : 0 ≤ ((r : ℝ) - 2) ^ (m - 2) := pow_nonneg (by linarith) _
  nlinarith

/-- Decidability of `Choice.IsGood` on a finite vertex type. -/
instance instDecidableChoiceIsGood {V : Type*} [Fintype V] (B : Choice V) :
    Decidable B.IsGood :=
  decidable_of_iff
    (∀ s : {s : Finset V // s.card = 3},
      (∃ u ∈ s.1.attach, B.forbidsZeroAt s.1 s.2 u = true) ∧
      (∃ v ∈ s.1.attach, B.forbidsZeroAt s.1 s.2 v = false))
    ⟨fun h s hs ↦ ⟨by obtain ⟨u, _, hu⟩ := (h ⟨s, hs⟩).1; exact ⟨u, hu⟩,
        by obtain ⟨v, _, hv⟩ := (h ⟨s, hs⟩).2; exact ⟨v, hv⟩⟩,
     fun h ⟨s, hs⟩ ↦ ⟨by obtain ⟨u, hu⟩ := (h s hs).1; exact ⟨u, Finset.mem_attach _ u, hu⟩,
        by obtain ⟨v, hv⟩ := (h s hs).2; exact ⟨v, Finset.mem_attach _ v, hv⟩⟩⟩

/-- Decidability of `Choice.IsBad` on a finite vertex type. -/
instance instDecidableChoiceIsBad {V : Type*} [Fintype V] (B : Choice V) :
    Decidable B.IsBad :=
  inferInstanceAs (Decidable (¬ B.IsGood))

/-- Non-vacuity of the bad-choice domain: whenever `3 ≤ m`, there exists a bad choice on `Fin m`. -/
theorem nonempty_filter_isBad {m : ℕ} (hm : 3 ≤ m) :
    ((Finset.univ : Finset (Choice (Fin m))).filter fun B ↦ B.IsBad).Nonempty := by
  let B₀ : Choice (Fin m) := ⟨fun _ _ _ ↦ false⟩
  refine ⟨B₀, Finset.mem_filter.2 ⟨Finset.mem_univ B₀, fun hgood ↦ ?_⟩⟩
  let i₀ : Fin m := ⟨0, by omega⟩
  let i₁ : Fin m := ⟨1, by omega⟩
  let i₂ : Fin m := ⟨2, by omega⟩
  have h01 : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
  have h02 : i₀ ≠ i₂ := by simp [i₀, i₂, Fin.ext_iff]
  have h12 : i₁ ≠ i₂ := by simp [i₁, i₂, Fin.ext_iff]
  obtain ⟨⟨_, hu⟩, _⟩ := hgood {i₀, i₁, i₂} (card_triple_bad h01 h02 h12)
  exact Bool.noConfusion hu

/-- For every `m : ℕ` and `3 ≤ r`,
`max {forb(m, r, B) : B is a bad choice} - (r - 1)^m - m(r - 1)^{m - 1} ≤
H(m, (r - 1)/(r - 2)) (r - 2)^{m - 2}`. -/
theorem max_forbChoice_isBad_le {m r : ℕ} (hr : 3 ≤ r) :
    (((Finset.univ.filter fun B : Choice (Fin m) ↦ B.IsBad).sup (forbChoice m r) : ℕ) : ℝ) -
        ((r : ℝ) - 1) ^ m - (m : ℝ) * ((r : ℝ) - 1) ^ (m - 1) ≤
      maxTCMWeight m (((r : ℝ) - 1) / ((r : ℝ) - 2)) * ((r : ℝ) - 2) ^ (m - 2) := by
  let Sbad := (Finset.univ : Finset (Choice (Fin m))).filter fun B ↦ B.IsBad
  change ((Sbad.sup (forbChoice m r) : ℕ) : ℝ) - _ - _ ≤ _
  by_cases hne : Sbad.Nonempty
  · obtain ⟨B₀, _, hsup⟩ := Finset.exists_mem_eq_sup Sbad hne (forbChoice m r)
    rw [hsup]
    linarith [forbChoice_le_maxTCMWeight hr B₀]
  · rw [Finset.not_nonempty_iff_eq_empty.1 hne, Finset.sup_empty, Nat.bot_eq_zero, Nat.cast_zero]
    have hr_real : (3 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    have hα_nonneg : 0 ≤ ((r : ℝ) - 1) / ((r : ℝ) - 2) := div_nonneg (by linarith) (by linarith)
    obtain ⟨G₀⟩ := TCM.instNonempty (Fin m)
    have hH_nonneg : 0 ≤ maxTCMWeight m (((r : ℝ) - 1) / ((r : ℝ) - 2)) :=
      (G₀.tcmWeight_nonneg hα_nonneg).trans
        (tcmWeight_le_maxTCMWeight G₀ (((r : ℝ) - 1) / ((r : ℝ) - 2)))
    have hrhs_nonneg :
        0 ≤ maxTCMWeight m (((r : ℝ) - 1) / ((r : ℝ) - 2)) * ((r : ℝ) - 2) ^ (m - 2) :=
      mul_nonneg hH_nonneg (pow_nonneg (by linarith) _)
    have hp1 : 0 ≤ ((r : ℝ) - 1) ^ m := pow_nonneg (by linarith) _
    have hp2 : 0 ≤ (m : ℝ) * ((r : ℝ) - 1) ^ (m - 1) :=
      mul_nonneg (Nat.cast_nonneg m) (pow_nonneg (by linarith) _)
    linarith

/-- For every `m : ℕ` and `3 ≤ r`,
`forb(m, r, M) - (r - 1)^m - m(r - 1)^{m - 1} ≤ H(m, (r - 1)/(r - 2)) (r - 2)^{m - 2}`. -/
theorem forb_targetM_sub_le_maxTCMWeight {m r : ℕ} (hr : 3 ≤ r) :
    (forb m r (targetMR r (by omega)) : ℝ) - ((r : ℝ) - 1) ^ m -
        (m : ℝ) * ((r : ℝ) - 1) ^ (m - 1) ≤
      maxTCMWeight m (((r : ℝ) - 1) / ((r : ℝ) - 2)) * ((r : ℝ) - 2) ^ (m - 2) := by
  have hmax := forb_targetM_eq_max_forbChoice (m := m) (by omega : 2 ≤ r)
  obtain ⟨B₀, _, hB₀⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Choice (Fin m)))
    Finset.univ_nonempty (forbChoice m r)
  have heq : forb m r (targetMR r (by omega)) = forbChoice m r B₀ := hmax.trans hB₀
  rw [heq]
  linarith [forbChoice_le_maxTCMWeight hr B₀]

/-- For every `m : ℕ` and `3 ≤ r`,
`H_2(m, (r - 1)/(r - 2)) (r - 2)^{m - 2} ≤ forb(m, r, M) - (r - 1)^m - m(r - 1)^{m - 1} ≤
H(m, (r - 1)/(r - 2)) (r - 2)^{m - 2}`. -/
theorem forb_targetM_bounds {m r : ℕ} (hr : 3 ≤ r) :
    maxTwoRecWeight m (((r : ℝ) - 1) / ((r : ℝ) - 2)) * ((r : ℝ) - 2) ^ (m - 2) ≤
        (forb m r (targetMR r (by omega)) : ℝ) - ((r : ℝ) - 1) ^ m -
          (m : ℝ) * ((r : ℝ) - 1) ^ (m - 1) ∧
      (forb m r (targetMR r (by omega)) : ℝ) - ((r : ℝ) - 1) ^ m -
          (m : ℝ) * ((r : ℝ) - 1) ^ (m - 1) ≤
        maxTCMWeight m (((r : ℝ) - 1) / ((r : ℝ) - 2)) * ((r : ℝ) - 2) ^ (m - 2) :=
  ⟨forb_targetM_ge_maxTwoRecWeight hr, forb_targetM_sub_le_maxTCMWeight hr⟩

end BadChoiceReductionAndMain

end Papers.arxiv_2312_11446
