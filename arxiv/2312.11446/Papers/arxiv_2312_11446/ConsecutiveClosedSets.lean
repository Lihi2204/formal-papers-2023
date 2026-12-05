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

public import Papers.arxiv_2312_11446.ExtremalSwaps

import Mathlib.Data.Finset.Max
import Mathlib.Tactic

/-!
# Consecutive Closed Sets and Lemma 4.5

This module formalizes Lemma 4.5 (`mainr_3.tex:632`) of Peaslee, Sali, and Yan,
`arXiv:2312.11446v1`, generalized to real bases `1 < α`, together with the 7-vertex counterexample
to the Case-1 swap sequence written in `mainr_3.tex:650` and the uncovered-vertex shrinking theorem
for closed-pair cloning, under standard Lean axioms.

## Main declarations

- `TCM.consecutive_closedSets_ncard_eq_two`: Lemma 4.5 (first part) — consecutive multiplicities
  `m - 3, ..., m - (t - 1)` into distinct closed sets force each closed set to have size 2 and fix
  the triple choices on `{x, y_i, z}`.
- `TCM.exists_lt_tcmWeight_consecutive_of_four_le`,
  `TCM.exists_lt_tcmWeight_consecutive_case2_notMem`,
  `TCM.exists_lt_tcmWeight_consecutive_of_five_le_three`,
  `TCM.exists_lt_tcmWeight_consecutive_four_three`,
  `TCM.consecutive_closedSets_exists_lt_tcmWeight`: weight-increasing swap cases (all cases of
  Lemma 4.5 for `4 ≤ t ≤ |V|` and `1 < α`) proved via `cloneClosedPair`, `doubleSwap`, and
  1-or-2 choice swaps.
- `TCM.exampleLemma45ProofCounterexample`, `TCM.exampleLemma45PaperSwapped_weight_lt`,
  `TCM.exampleLemma45Clone_weight_gt`: 7-vertex counterexample on which the swap sequence in
  `mainr_3.tex:650` strictly decreases `w(G, 2)` from `148` to `144`, whereas cloning increases it.
- `TCM.uncoveredVertices`, `TCM.isExtremal_and_uncoveredVertices_cloneClosedPair`: exact shrinking
  of the uncovered vertex set `S(G)` under `cloneClosedPair`.

## Source correspondence

- Lemma 4.5 (`mainr_3.tex:632`): `TCM.consecutive_closedSets_ncard_eq_two`,
  `TCM.exists_lt_tcmWeight_consecutive_of_four_le`,
  `TCM.exists_lt_tcmWeight_consecutive_case2_notMem`,
  `TCM.exists_lt_tcmWeight_consecutive_of_five_le_three`,
  `TCM.exists_lt_tcmWeight_consecutive_four_three`,
  `TCM.consecutive_closedSets_exists_lt_tcmWeight`,
  `TCM.exampleLemma45ProofCounterexample`.
-/

public section

open Set Finset

namespace Papers.arxiv_2312_11446

namespace TCM

section HelperLemmas

variable {V : Type*}

private lemma card_triple_insert [DecidableEq V] {x y z : V}
    (hxy : x ≠ y) (hzx : z ≠ x) (hzy : z ≠ y) : ({x, y, z} : Finset V).card = 3 :=
  Finset.card_eq_three.mpr ⟨x, y, z, hxy, hzx.symm, hzy.symm, rfl⟩

private lemma choice_eq_of_eq (G : TCM V) {T₁ T₂ : Finset V}
    (h₁ : T₁.card = 3) (h₂ : T₂.card = 3) (heq : T₁ = T₂) :
    G.choice T₁ h₁ = G.choice T₂ h₂ := by
  subst heq; rfl

private lemma choice_triple_cases [DecidableEq V] (G : TCM V) {x y z : V}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (hT : ({x, y, z} : Finset V).card = 3) :
    G.choice {x, y, z} hT = s(x, y) ∨ G.choice {x, y, z} hT = s(x, z) ∨
      G.choice {x, y, z} hT = s(y, z) := by
  have hmem := G.choice_mem {x, y, z} hT
  have hnd := G.not_isDiag {x, y, z} hT
  generalize G.choice {x, y, z} hT = e at hmem hnd
  induction e using Sym2.ind with | _ a b =>
    have hab : a ≠ b := Sym2.mk_isDiag_iff.not.mp hnd
    have ha := hmem a (Sym2.mem_mk_left a b)
    have hb := hmem b (Sym2.mem_mk_right a b)
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
    · exact absurd rfl hab
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl Sym2.eq_swap
    · exact absurd rfl hab
    · exact Or.inr (Or.inr rfl)
    · exact Or.inr (Or.inl Sym2.eq_swap)
    · exact Or.inr (Or.inr Sym2.eq_swap)
    · exact absurd rfl hab

end HelperLemmas

/-! ### Lemma 4.5 (first part) and direct weight-increasing swaps -/

section ConsecutiveClosedSets

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Lemma 4.5 (first part, `mainr_3.tex:632`): if `x` has consecutive edge multiplicities
`m_{x y_i} = |V| - i` for `3 ≤ i < t` into distinct closed sets `Y_i` of size `≥ 2` not containing
`x`, then every `Y_i` has size 2, the `Y_i` are pairwise disjoint, and `{x, y_i, z}` chooses
`s(x, y_i)` iff `z ∉ {y_3, ..., y_{i-1}} ∪ Y_i`. -/
theorem consecutive_closedSets_ncard_eq_two (G : TCM V) {t : ℕ}
    (ht_le : t ≤ Fintype.card V) {x : V} {y : ℕ → V} {Y : ℕ → Set V}
    (hy_inj : ∀ i ∈ Finset.Ico 3 t, ∀ j ∈ Finset.Ico 3 t, y i = y j → i = j)
    (hy_ne_x : ∀ i ∈ Finset.Ico 3 t, y i ≠ x)
    (hm : ∀ i ∈ Finset.Ico 3 t, G.edgeMult x (y i) = Fintype.card V - i)
    (hY_closed : ∀ i ∈ Finset.Ico 3 t, G.IsClosedSet (Y i))
    (hY_card : ∀ i ∈ Finset.Ico 3 t, 2 ≤ (Y i).ncard)
    (hy_mem : ∀ i ∈ Finset.Ico 3 t, y i ∈ Y i)
    (hY_ne : ∀ i ∈ Finset.Ico 3 t, ∀ j ∈ Finset.Ico 3 t, i ≠ j → Y i ≠ Y j)
    (hx_notMem : ∀ i ∈ Finset.Ico 3 t, x ∉ Y i) :
    (∀ i ∈ Finset.Ico 3 t, (Y i).ncard = 2) ∧
    (∀ i ∈ Finset.Ico 3 t, ∀ j ∈ Finset.Ico 3 t, i ≠ j → Disjoint (Y i) (Y j)) ∧
    (∀ i ∈ Finset.Ico 3 t, ∀ z : V, z ≠ x → z ≠ y i →
      ∀ hT : ({x, y i, z} : Finset V).card = 3,
        G.choice {x, y i, z} hT = s(x, y i) ↔
          z ∉ (Finset.Ico 3 i).image y ∧ z ∉ Y i) := by
  classical
  let P : ℕ → Prop := fun i ↦
    (Y i).ncard = 2 ∧
      ∀ z : V, z ≠ x → z ≠ y i → ∀ hT : ({x, y i, z} : Finset V).card = 3,
        G.choice {x, y i, z} hT = s(x, y i) ↔
          z ∉ (Finset.Ico 3 i).image y ∧ z ∉ Y i
  have hP : ∀ i, i ∈ Finset.Ico 3 t → P i := by
    intro i
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      intro hi
      have hi3 : 3 ≤ i := (Finset.mem_Ico.mp hi).1
      have hit : i < t := (Finset.mem_Ico.mp hi).2
      have hPrev : ∀ j ∈ Finset.Ico 3 i, P j :=
        fun j hj ↦ ih j (Finset.mem_Ico.mp hj).2
          (Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hj).1, lt_trans (Finset.mem_Ico.mp hj).2 hit⟩)
      have hdisj_lt : ∀ j ∈ Finset.Ico 3 i, Disjoint (Y j) (Y i) := by
        by_contra hnot
        push Not at hnot
        let bad := (Finset.Ico 3 i).filter fun j ↦ ¬ Disjoint (Y j) (Y i)
        have hbad_ne : bad.Nonempty := by
          obtain ⟨j, hj, hnd⟩ := hnot
          exact ⟨j, Finset.mem_filter.mpr ⟨hj, hnd⟩⟩
        let k₀ := bad.min' hbad_ne
        have hk₀_mem : k₀ ∈ bad := Finset.min'_mem bad hbad_ne
        have hk₀_Ico : k₀ ∈ Finset.Ico 3 i := (Finset.mem_filter.mp hk₀_mem).1
        have hk₀_t : k₀ ∈ Finset.Ico 3 t :=
          Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hk₀_Ico).1,
            lt_trans (Finset.mem_Ico.mp hk₀_Ico).2 hit⟩
        have hk₀_inter : (Y k₀ ∩ Y i).Nonempty :=
          Set.not_disjoint_iff_nonempty_inter.mp (Finset.mem_filter.mp hk₀_mem).2
        have hPk₀ := hPrev k₀ hk₀_Ico
        have hsub : Y k₀ ⊂ Y i := by
          rcases closedSet_subset_or_subset (hY_closed k₀ hk₀_t) (hY_closed i hi) hk₀_inter with
            hsub | hsub
          · exact lt_of_le_of_ne hsub (hY_ne k₀ hk₀_t i hi (Finset.mem_Ico.mp hk₀_Ico).2.ne)
          · exfalso
            have hYi2 := hY_card i hi
            have hcard_le : (Y i).ncard ≤ (Y k₀).ncard :=
              Set.ncard_le_ncard hsub (Set.toFinite _)
            have heq := Set.eq_of_subset_of_ncard_le hsub (by omega : (Y k₀).ncard ≤ (Y i).ncard)
            exact hY_ne k₀ hk₀_t i hi (Finset.mem_Ico.mp hk₀_Ico).2.ne heq.symm
        obtain ⟨z, hzYi, hzYk₀⟩ := Set.exists_of_ssubset hsub
        have hzx : z ≠ x := fun h ↦ hx_notMem i hi (h ▸ hzYi)
        have hzyk₀ : z ≠ y k₀ := fun h ↦ hzYk₀ (h ▸ hy_mem k₀ hk₀_t)
        have hzk₀_not_img : z ∉ (Finset.Ico 3 k₀).image y := by
          intro hmem
          obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hmem
          have hr_i : r ∈ Finset.Ico 3 i :=
            Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hr).1,
              lt_trans (Finset.mem_Ico.mp hr).2 (Finset.mem_Ico.mp hk₀_Ico).2⟩
          have hr_t : r ∈ Finset.Ico 3 t :=
            Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hr).1,
              lt_trans (Finset.mem_Ico.mp hr_i).2 hit⟩
          have hr_bad : r ∈ bad := Finset.mem_filter.mpr ⟨hr_i,
            Set.not_disjoint_iff_nonempty_inter.mpr ⟨y r, hy_mem r hr_t, hzYi⟩⟩
          have hle := Finset.min'_le bad r hr_bad
          have hrlt : r < k₀ := (Finset.mem_Ico.mp hr).2
          omega
        have h3 := card_triple_insert (hy_ne_x k₀ hk₀_t).symm hzx hzyk₀
        have hch1 : G.choice {x, y k₀, z} h3 = s(x, y k₀) :=
          (hPk₀.2 z hzx hzyk₀ h3).mpr ⟨hzk₀_not_img, hzYk₀⟩
        have hch2 : G.choice {x, y k₀, z} h3 = s(y k₀, z) :=
          hY_closed i hi {x, y k₀, z} h3 (y k₀) z x (by simp) (by simp) (by simp)
            (hsub.subset (hy_mem k₀ hk₀_t)) hzYi (hx_notMem i hi) hzyk₀.symm
        rcases Sym2.eq_iff.mp (hch1.symm.trans hch2) with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact (hy_ne_x k₀ hk₀_t).symm h1
        · exact hzx h1.symm
      let Prev := (Finset.Ico 3 i).image y
      let Excl := Prev ∪ ((Y i).toFinset.erase (y i))
      have hPrev_disj_Yi : Disjoint Prev (Y i).toFinset := by
        rw [Finset.disjoint_left]
        intro v hv1 hv2
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hv1
        have hj_t : j ∈ Finset.Ico 3 t :=
          Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hj).1, lt_trans (Finset.mem_Ico.mp hj).2 hit⟩
        exact (hdisj_lt j hj).notMem_of_mem_left (hy_mem j hj_t) (Set.mem_toFinset.mp hv2)
      have hPrev_card : Prev.card = i - 3 := by
        rw [Finset.card_image_of_injOn]
        · simp
        · intro a ha b hb hab
          exact hy_inj a (Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp ha).1,
            lt_trans (Finset.mem_Ico.mp ha).2 hit⟩) b
            (Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hb).1,
              lt_trans (Finset.mem_Ico.mp hb).2 hit⟩) hab
      have hExcl_disj : Disjoint Prev ((Y i).toFinset.erase (y i)) :=
        hPrev_disj_Yi.mono_right (Finset.erase_subset _ _)
      have hExcl_sub : Excl ⊆ Finset.univ \ {x, y i} := by
        intro z hz
        simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
          not_or, true_and]
        rcases Finset.mem_union.mp hz with hz1 | hz2
        · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hz1
          have hj_t : j ∈ Finset.Ico 3 t :=
            Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hj).1, lt_trans (Finset.mem_Ico.mp hj).2 hit⟩
          exact ⟨hy_ne_x j hj_t, fun h ↦ (Finset.mem_Ico.mp hj).2.ne (hy_inj j hj_t i hi h)⟩
        · have hz_er := Finset.mem_erase.mp hz2
          exact ⟨fun h ↦ hx_notMem i hi (h ▸ Set.mem_toFinset.mp hz_er.2), hz_er.1⟩
      let Ch := (Finset.univ \ {x, y i}).filter fun z ↦
        if h : ({x, y i, z} : Finset V).card = 3 then G.choice {x, y i, z} h = s(x, y i) else False
      have hCh_card : Ch.card = Fintype.card V - i := by
        rw [← G.edgeMult_eq_card_third (hy_ne_x i hi).symm, hm i hi]
      have hCh_sub : Ch ⊆ (Finset.univ \ {x, y i}) \ Excl := by
        intro z hz
        rw [Finset.mem_sdiff]
        have hz_sdiff := (Finset.mem_filter.mp hz).1
        have hz_ch := (Finset.mem_filter.mp hz).2
        simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
          not_or, true_and] at hz_sdiff
        have hzx : z ≠ x := hz_sdiff.1
        have hzyi : z ≠ y i := hz_sdiff.2
        have h3 := card_triple_insert (hy_ne_x i hi).symm hzx hzyi
        simp only [h3, ↓reduceDIte] at hz_ch
        refine ⟨(Finset.mem_filter.mp hz).1, fun hzE ↦ ?_⟩
        rcases Finset.mem_union.mp hzE with hzP | hzY
        · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hzP
          have hj_t : j ∈ Finset.Ico 3 t :=
            Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hj).1, lt_trans (Finset.mem_Ico.mp hj).2 hit⟩
          have hPj := hPrev j hj
          have hyi_not_img : y i ∉ (Finset.Ico 3 j).image y := by
            intro hmem
            obtain ⟨r, hr, hr_eq⟩ := Finset.mem_image.mp hmem
            have hr_t : r ∈ Finset.Ico 3 t :=
              Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hr).1,
                lt_trans (lt_trans (Finset.mem_Ico.mp hr).2 (Finset.mem_Ico.mp hj).2) hit⟩
            have hri := hy_inj r hr_t i hi hr_eq
            have hlt_r : r < i := lt_trans (Finset.mem_Ico.mp hr).2 (Finset.mem_Ico.mp hj).2
            omega
          have hyi_not_Yj : y i ∉ Y j :=
            (hdisj_lt j hj).notMem_of_mem_right (hy_mem i hi)
          have h3j := card_triple_insert (hy_ne_x j hj_t).symm (hy_ne_x i hi) hzyi.symm
          have hchj : G.choice {x, y j, y i} h3j = s(x, y j) :=
            (hPj.2 (y i) (hy_ne_x i hi) hzyi.symm h3j).mpr ⟨hyi_not_img, hyi_not_Yj⟩
          have heqT : ({x, y i, y j} : Finset V) = {x, y j, y i} :=
            congrArg (insert x) (Finset.pair_comm (y i) (y j))
          rw [G.choice_eq_of_eq h3 h3j heqT, hchj] at hz_ch
          rcases Sym2.eq_iff.mp hz_ch with ⟨_, h2⟩ | ⟨_, h2⟩
          · exact hzyi h2
          · exact (hy_ne_x j hj_t) h2
        · have hz_er := Finset.mem_erase.mp hzY
          have hzYi : z ∈ Y i := Set.mem_toFinset.mp hz_er.2
          have hchY : G.choice {x, y i, z} h3 = s(y i, z) :=
            hY_closed i hi {x, y i, z} h3 (y i) z x (by simp) (by simp) (by simp)
              (hy_mem i hi) hzYi (hx_notMem i hi) hz_er.1.symm
          rw [hchY] at hz_ch
          rcases Sym2.eq_iff.mp hz_ch with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact (hy_ne_x i hi) h1
          · exact hzx h2
      have hExcl_card : Excl.card = (i - 3) + ((Y i).ncard - 1) := by
        rw [Finset.card_union_of_disjoint hExcl_disj, hPrev_card,
          Finset.card_erase_of_mem (Set.mem_toFinset.mpr (hy_mem i hi)),
          ← Set.ncard_eq_toFinset_card' (Y i)]
      have hRest_card : ((Finset.univ \ {x, y i}) \ Excl).card =
          (Fintype.card V - 2) - Excl.card := by
        rw [Finset.card_sdiff_of_subset hExcl_sub,
          Finset.card_sdiff_of_subset (Finset.subset_univ _),
          Finset.card_univ, Finset.card_pair (hy_ne_x i hi).symm]
      have hcard_le : Ch.card ≤ ((Finset.univ \ {x, y i}) \ Excl).card :=
        Finset.card_le_card hCh_sub
      have hYi2 := hY_card i hi
      have hYi_eq : (Y i).ncard = 2 := by omega
      have hCh_eq : Ch = (Finset.univ \ {x, y i}) \ Excl :=
        Finset.eq_of_subset_of_card_le hCh_sub (by omega)
      refine ⟨hYi_eq, fun z hzx hzy hT ↦ ?_⟩
      have hz_mem_iff : z ∈ Ch ↔ z ∈ (Finset.univ \ {x, y i}) \ Excl := by rw [hCh_eq]
      simp only [Ch, Excl, Prev, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ,
        Finset.mem_insert, Finset.mem_singleton, Finset.mem_union, Finset.mem_erase,
        Set.mem_toFinset, not_or, true_and, hzx, hzy, not_false_eq_true, and_self, hT,
        ↓reduceDIte] at hz_mem_iff
      rw [hz_mem_iff]
      simp [hzy]
  refine ⟨fun i hi ↦ (hP i hi).1, fun i hi j hj hij ↦ ?_, fun i hi ↦ (hP i hi).2⟩
  rcases disjoint_or_subset_or_subset_of_isClosedSet (hY_closed i hi) (hY_closed j hj) with
    hd | hsub | hsub
  · exact hd
  · exfalso
    have heq := Set.eq_of_subset_of_ncard_le hsub (by rw [(hP i hi).1, (hP j hj).1])
    exact hY_ne i hi j hj hij heq
  · exfalso
    have heq := Set.eq_of_subset_of_ncard_le hsub (by rw [(hP i hi).1, (hP j hj).1])
    exact hY_ne i hi j hj hij heq.symm

/-- Lemma 4.5 (Case 1 for `i ≥ 4`, `mainr_3.tex:641`): when `4 ≤ i < t ≤ |V|` and `y_t ∈ Y_i`
satisfies `m_{x y_t} = |V| - t`, either cloning on the closed pair `Y_i = {y_i, y_t}` strictly
increases `w(G, α)`, or a `doubleSwap` on the clone `G_{y_i}` at `{x, y_{i-1}, y_i}` and
`{x, y_{i-1}, y_t}` strictly increases `w(G, α)`. Holds for all `1 < α`. -/
theorem exists_lt_tcmWeight_consecutive_of_four_le (G : TCM V) {t i : ℕ}
    (hi4 : 4 ≤ i) (hit : i < t) (ht_le : t ≤ Fintype.card V)
    {x : V} {y : ℕ → V} {Y : ℕ → Set V} {y_t : V}
    (hy_inj : ∀ r ∈ Finset.Ico 3 t, ∀ s ∈ Finset.Ico 3 t, y r = y s → r = s)
    (hy_ne_x : ∀ r ∈ Finset.Ico 3 t, y r ≠ x)
    (hm : ∀ r ∈ Finset.Ico 3 t, G.edgeMult x (y r) = Fintype.card V - r)
    (hY_closed : ∀ r ∈ Finset.Ico 3 t, G.IsClosedSet (Y r))
    (hY_card : ∀ r ∈ Finset.Ico 3 t, 2 ≤ (Y r).ncard)
    (hy_mem : ∀ r ∈ Finset.Ico 3 t, y r ∈ Y r)
    (hY_ne : ∀ r ∈ Finset.Ico 3 t, ∀ s ∈ Finset.Ico 3 t, r ≠ s → Y r ≠ Y s)
    (hx_notMem : ∀ r ∈ Finset.Ico 3 t, x ∉ Y r)
    (hyt_mem : y_t ∈ Y i) (hyt_mult : G.edgeMult x y_t = Fintype.card V - t)
    {α : ℝ} (hα : 1 < α) :
    ∃ G' : TCM V, G.SwapReachable G' ∧ G.tcmWeight α < G'.tcmWeight α := by
  have hi_Ico : i ∈ Finset.Ico 3 t := Finset.mem_Ico.mpr ⟨by omega, hit⟩
  have him1_Ico : i - 1 ∈ Finset.Ico 3 t := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
  obtain ⟨hnc2, hdisj, hch⟩ := G.consecutive_closedSets_ncard_eq_two ht_le hy_inj hy_ne_x hm
    hY_closed hY_card hy_mem hY_ne hx_notMem
  have hne_yt_yi : y i ≠ y_t := by
    intro h; rw [← h, hm i hi_Ico] at hyt_mult; omega
  have hYi_eq : Y i = ({y i, y_t} : Set V) := by
    have hsub : ({y i, y_t} : Set V) ⊆ Y i := by
      intro v hv; rcases hv with rfl | rfl
      · exact hy_mem i hi_Ico
      · exact hyt_mem
    exact (Set.eq_of_subset_of_ncard_le hsub (by rw [Set.ncard_pair hne_yt_yi, hnc2 i hi_Ico])).symm
  have hS : G.IsClosedSet ({y i, y_t} : Set V) := hYi_eq ▸ hY_closed i hi_Ico
  let Ga := G.cloneClosedPair (y i) y_t hne_yt_yi
  let Gb := G.cloneClosedPair y_t (y i) hne_yt_yi.symm
  by_cases hgt_a : G.tcmWeight α < Ga.tcmWeight α
  · exact ⟨Ga, SwapReachable.of_finite G Ga, hgt_a⟩
  · by_cases hgt_b : G.tcmWeight α < Gb.tcmWeight α
    · exact ⟨Gb, SwapReachable.of_finite G Gb, hgt_b⟩
    · push Not at hgt_a hgt_b
      obtain ⟨heq_a, _, hmult_other⟩ :=
        eq_and_edgeMult_of_cloneClosedPair_le hne_yt_yi hS hα hgt_a hgt_b
      have hxa : x ≠ y i := (hy_ne_x i hi_Ico).symm
      have hxb : x ≠ y_t := fun h ↦ hx_notMem i hi_Ico (h ▸ hyt_mem)
      have hxim1 : x ≠ y (i - 1) := (hy_ne_x (i - 1) him1_Ico).symm
      have him1_ne_a : y (i - 1) ≠ y i :=
        fun h ↦ (by omega : i - 1 ≠ i) (hy_inj (i - 1) him1_Ico i hi_Ico h)
      have him1_ne_b : y (i - 1) ≠ y_t := fun h ↦
        (hdisj (i - 1) him1_Ico i hi_Ico (by omega)).notMem_of_mem_left
          (hy_mem (i - 1) him1_Ico) (h ▸ hyt_mem)
      have hm_x_im1 : Ga.edgeMult x (y (i - 1)) = Fintype.card V - (i - 1) := by
        rw [hmult_other x (y (i - 1)) hxa hxb him1_ne_a him1_ne_b hxim1, hm (i - 1) him1_Ico]
      have hm_x_a : Ga.edgeMult x (y i) = Fintype.card V - i := by
        rw [Ga.edgeMult_comm, edgeMult_cloneClosedPair_left hne_yt_yi hS hxa hxb,
          G.edgeMult_comm, hm i hi_Ico]
      have hm_x_b : Ga.edgeMult x y_t = Fintype.card V - i := by
        rw [Ga.edgeMult_comm, edgeMult_cloneClosedPair_right hne_yt_yi hS hxa hxb,
          G.edgeMult_comm, hm i hi_Ico]
      have h3a := card_triple_insert hxim1 hxa.symm him1_ne_a.symm
      have h3b := card_triple_insert hxim1 hxb.symm him1_ne_b.symm
      have hyi_not_img : y i ∉ (Finset.Ico 3 (i - 1)).image y := by
        intro hmem
        obtain ⟨r, hr, hr_eq⟩ := Finset.mem_image.mp hmem
        have hr_lt : r < i - 1 := (Finset.mem_Ico.mp hr).2
        have hr_t : r ∈ Finset.Ico 3 t :=
          Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hr).1, by omega⟩
        have hri := hy_inj r hr_t i hi_Ico hr_eq
        omega
      have hyi_not_Yim1 : y i ∉ Y (i - 1) :=
        (hdisj (i - 1) him1_Ico i hi_Ico (by omega)).notMem_of_mem_right (hy_mem i hi_Ico)
      have hch_G_a : G.choice {x, y (i - 1), y i} h3a = s(x, y (i - 1)) :=
        (hch (i - 1) him1_Ico (y i) hxa.symm him1_ne_a.symm h3a).mpr ⟨hyi_not_img, hyi_not_Yim1⟩
      have hch_Ga_a : Ga.choice {x, y (i - 1), y i} h3a = s(x, y (i - 1)) := by
        rw [G.cloneClosedPair_choice_of_notMem hne_yt_yi h3a
          (by simp [hxb.symm, him1_ne_b.symm, hne_yt_yi.symm])]
        exact hch_G_a
      have hch_Ga_b : Ga.choice {x, y (i - 1), y_t} h3b = s(x, y (i - 1)) := by
        have h3b' := card_triple_insert hxb.symm him1_ne_b hxim1.symm
        have h3a' := card_triple_insert hxa.symm him1_ne_a hxim1.symm
        have heqb : ({x, y (i - 1), y_t} : Finset V) = {y_t, x, y (i - 1)} := by
          rw [Finset.pair_comm (y (i - 1)) y_t, Finset.insert_comm x y_t]
        have heqa : ({y i, x, y (i - 1)} : Finset V) = {x, y (i - 1), y i} := by
          rw [Finset.insert_comm (y i) x, Finset.pair_comm (y i) (y (i - 1))]
        rw [Ga.choice_eq_of_eq h3b h3b' heqb]
        exact (G.cloneClosedPair_choice_eq_pair_iff hne_yt_yi hxa hxb him1_ne_a him1_ne_b
          h3b' h3a').mpr ((G.choice_eq_of_eq h3a' h3a heqa).trans hch_G_a)
      have hlt := Ga.tcmWeight_lt_doubleSwap hxim1 hxa hxb him1_ne_a him1_ne_b
        hne_yt_yi h3a h3b hch_Ga_a hch_Ga_b (by omega) (by omega) hα
      rw [heq_a] at hlt
      exact ⟨Ga.doubleSwap x (y (i - 1)) (y i) y_t hxa hxb, SwapReachable.of_finite G _, hlt⟩

/-- Lemma 4.5 (Case 2, `mainr_3.tex:642`, when `y_t, y'_t ∉ Y_{t-1}`): if distinct vertices
`y_t ≠ y'_t` outside `Y_{t-1}` both satisfy `m_{x y_t} = m_{x y'_t} = |V| - t`, then `doubleSwap`
on `{x, y_{t-1}, y_t}` and `{x, y_{t-1}, y'_t}` strictly increases `w(G, α)` for all `1 < α`. -/
theorem exists_lt_tcmWeight_consecutive_case2_notMem (G : TCM V) {t : ℕ}
    (ht4 : 4 ≤ t) (ht_le : t ≤ Fintype.card V)
    {x : V} {y : ℕ → V} {Y : ℕ → Set V} {y_t y'_t : V}
    (hy_inj : ∀ r ∈ Finset.Ico 3 t, ∀ s ∈ Finset.Ico 3 t, y r = y s → r = s)
    (hy_ne_x : ∀ r ∈ Finset.Ico 3 t, y r ≠ x)
    (hm : ∀ r ∈ Finset.Ico 3 t, G.edgeMult x (y r) = Fintype.card V - r)
    (hY_closed : ∀ r ∈ Finset.Ico 3 t, G.IsClosedSet (Y r))
    (hY_card : ∀ r ∈ Finset.Ico 3 t, 2 ≤ (Y r).ncard)
    (hy_mem : ∀ r ∈ Finset.Ico 3 t, y r ∈ Y r)
    (hY_ne : ∀ r ∈ Finset.Ico 3 t, ∀ s ∈ Finset.Ico 3 t, r ≠ s → Y r ≠ Y s)
    (hx_notMem : ∀ r ∈ Finset.Ico 3 t, x ∉ Y r)
    (hyt_ne : y_t ≠ y'_t) (hyt_notMem : y_t ∉ Y (t - 1)) (hyt'_notMem : y'_t ∉ Y (t - 1))
    (hyt_x : y_t ≠ x) (hyt'_x : y'_t ≠ x)
    (hyt_m : G.edgeMult x y_t = Fintype.card V - t)
    (hyt'_m : G.edgeMult x y'_t = Fintype.card V - t)
    {α : ℝ} (hα : 1 < α) :
    ∃ G' : TCM V, G.SwapReachable G' ∧ G.tcmWeight α < G'.tcmWeight α := by
  have htm1_Ico : t - 1 ∈ Finset.Ico 3 t := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
  obtain ⟨_, _, hch⟩ := G.consecutive_closedSets_ncard_eq_two ht_le hy_inj hy_ne_x hm
    hY_closed hY_card hy_mem hY_ne hx_notMem
  have hyt_ne_tm1 : y_t ≠ y (t - 1) := fun h ↦ hyt_notMem (h ▸ hy_mem (t - 1) htm1_Ico)
  have hyt'_ne_tm1 : y'_t ≠ y (t - 1) := fun h ↦ hyt'_notMem (h ▸ hy_mem (t - 1) htm1_Ico)
  have hyt_not_img : y_t ∉ (Finset.Ico 3 (t - 1)).image y := by
    intro hmem
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hmem
    have hr_lt : r < t - 1 := (Finset.mem_Ico.mp hr).2
    have hr_t : r ∈ Finset.Ico 3 t := Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hr).1, by omega⟩
    have hm_r := hm r hr_t
    omega
  have hyt'_not_img : y'_t ∉ (Finset.Ico 3 (t - 1)).image y := by
    intro hmem
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hmem
    have hr_lt : r < t - 1 := (Finset.mem_Ico.mp hr).2
    have hr_t : r ∈ Finset.Ico 3 t := Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hr).1, by omega⟩
    have hm_r := hm r hr_t
    omega
  have h3a := card_triple_insert (hy_ne_x (t - 1) htm1_Ico).symm hyt_x hyt_ne_tm1
  have h3b := card_triple_insert (hy_ne_x (t - 1) htm1_Ico).symm hyt'_x hyt'_ne_tm1
  have hc1 : G.choice {x, y (t - 1), y_t} h3a = s(x, y (t - 1)) :=
    (hch (t - 1) htm1_Ico y_t hyt_x hyt_ne_tm1 h3a).mpr ⟨hyt_not_img, hyt_notMem⟩
  have hc2 : G.choice {x, y (t - 1), y'_t} h3b = s(x, y (t - 1)) :=
    (hch (t - 1) htm1_Ico y'_t hyt'_x hyt'_ne_tm1 h3b).mpr ⟨hyt'_not_img, hyt'_notMem⟩
  have hmtm1 := hm (t - 1) htm1_Ico
  have hlt := G.tcmWeight_lt_doubleSwap (hy_ne_x (t - 1) htm1_Ico).symm hyt_x.symm hyt'_x.symm
    hyt_ne_tm1.symm hyt'_ne_tm1.symm hyt_ne h3a h3b hc1 hc2 (by omega) (by omega) hα
  exact ⟨G.doubleSwap x (y (t - 1)) y_t y'_t hyt_x.symm hyt'_x.symm,
    SwapReachable.of_finite G _, hlt⟩

/-- Lemma 4.5 (Case 1 for `i = 3` and `5 ≤ t ≤ |V|`, `mainr_3.tex:641`): when `y_t ∈ Y_3`
satisfies `m_{x y_t} = |V| - t`, either cloning on `Y_3 = {y_3, y_t}` strictly increases `w(G, α)`,
or `doubleSwap` on the clone `G_{y_t}` at `{x, y_{t-1}, y_3}` and `{x, y_{t-1}, y_t}` strictly
increases `w(G, α)`. Holds for all `1 < α`. -/
theorem exists_lt_tcmWeight_consecutive_of_five_le_three (G : TCM V) {t : ℕ}
    (ht5 : 5 ≤ t) (ht_le : t ≤ Fintype.card V)
    {x : V} {y : ℕ → V} {Y : ℕ → Set V} {y_t : V}
    (hy_inj : ∀ r ∈ Finset.Ico 3 t, ∀ s ∈ Finset.Ico 3 t, y r = y s → r = s)
    (hy_ne_x : ∀ r ∈ Finset.Ico 3 t, y r ≠ x)
    (hm : ∀ r ∈ Finset.Ico 3 t, G.edgeMult x (y r) = Fintype.card V - r)
    (hY_closed : ∀ r ∈ Finset.Ico 3 t, G.IsClosedSet (Y r))
    (hY_card : ∀ r ∈ Finset.Ico 3 t, 2 ≤ (Y r).ncard)
    (hy_mem : ∀ r ∈ Finset.Ico 3 t, y r ∈ Y r)
    (hY_ne : ∀ r ∈ Finset.Ico 3 t, ∀ s ∈ Finset.Ico 3 t, r ≠ s → Y r ≠ Y s)
    (hx_notMem : ∀ r ∈ Finset.Ico 3 t, x ∉ Y r)
    (hyt_mem : y_t ∈ Y 3) (hyt_mult : G.edgeMult x y_t = Fintype.card V - t)
    {α : ℝ} (hα : 1 < α) :
    ∃ G' : TCM V, G.SwapReachable G' ∧ G.tcmWeight α < G'.tcmWeight α := by
  have h3_Ico : 3 ∈ Finset.Ico 3 t := Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩
  have htm1_Ico : t - 1 ∈ Finset.Ico 3 t := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
  obtain ⟨hnc2, hdisj, hch⟩ := G.consecutive_closedSets_ncard_eq_two ht_le hy_inj hy_ne_x hm
    hY_closed hY_card hy_mem hY_ne hx_notMem
  have hne_yt_y3 : y_t ≠ y 3 := by
    intro h; rw [h, hm 3 h3_Ico] at hyt_mult; omega
  have hY3_eq : Y 3 = ({y_t, y 3} : Set V) := by
    have hsub : ({y_t, y 3} : Set V) ⊆ Y 3 := by
      intro v hv; rcases hv with rfl | rfl
      · exact hyt_mem
      · exact hy_mem 3 h3_Ico
    exact (Set.eq_of_subset_of_ncard_le hsub (by rw [Set.ncard_pair hne_yt_y3, hnc2 3 h3_Ico])).symm
  have hS : G.IsClosedSet ({y_t, y 3} : Set V) := hY3_eq ▸ hY_closed 3 h3_Ico
  let Gb := G.cloneClosedPair y_t (y 3) hne_yt_y3
  let Ga := G.cloneClosedPair (y 3) y_t hne_yt_y3.symm
  by_cases hgt_b : G.tcmWeight α < Gb.tcmWeight α
  · exact ⟨Gb, SwapReachable.of_finite G Gb, hgt_b⟩
  · by_cases hgt_a : G.tcmWeight α < Ga.tcmWeight α
    · exact ⟨Ga, SwapReachable.of_finite G Ga, hgt_a⟩
    · push Not at hgt_b hgt_a
      obtain ⟨heq_b, _, hmult_other⟩ :=
        eq_and_edgeMult_of_cloneClosedPair_le hne_yt_y3 hS hα hgt_b hgt_a
      have hx_yt : x ≠ y_t := fun h ↦ hx_notMem 3 h3_Ico (h ▸ hyt_mem)
      have hx_y3 : x ≠ y 3 := (hy_ne_x 3 h3_Ico).symm
      have hx_tm1 : x ≠ y (t - 1) := (hy_ne_x (t - 1) htm1_Ico).symm
      have htm1_ne_yt : y (t - 1) ≠ y_t := fun h ↦
        (hdisj 3 h3_Ico (t - 1) htm1_Ico (by omega)).notMem_of_mem_left
          hyt_mem (h ▸ hy_mem (t - 1) htm1_Ico)
      have htm1_ne_y3 : y (t - 1) ≠ y 3 :=
        fun h ↦ (by omega : t - 1 ≠ 3) (hy_inj (t - 1) htm1_Ico 3 h3_Ico h)
      have hm_x_tm1 : Gb.edgeMult x (y (t - 1)) = Fintype.card V - (t - 1) := by
        rw [hmult_other x (y (t - 1)) hx_yt hx_y3 htm1_ne_yt htm1_ne_y3 hx_tm1, hm (t - 1) htm1_Ico]
      have hm_x_yt : Gb.edgeMult x y_t = Fintype.card V - t := by
        rw [Gb.edgeMult_comm, edgeMult_cloneClosedPair_left hne_yt_y3 hS hx_yt hx_y3,
          G.edgeMult_comm, hyt_mult]
      have hm_x_y3 : Gb.edgeMult x (y 3) = Fintype.card V - t := by
        rw [Gb.edgeMult_comm, edgeMult_cloneClosedPair_right hne_yt_y3 hS hx_yt hx_y3,
          G.edgeMult_comm, hyt_mult]
      have hyt_not_img : y_t ∉ (Finset.Ico 3 (t - 1)).image y := by
        intro hmem
        obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hmem
        have hr_lt : r < t - 1 := (Finset.mem_Ico.mp hr).2
        have hr_t : r ∈ Finset.Ico 3 t := Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hr).1, by omega⟩
        have hm_r := hm r hr_t
        omega
      have hyt_not_Ytm1 : y_t ∉ Y (t - 1) :=
        (hdisj 3 h3_Ico (t - 1) htm1_Ico (by omega)).notMem_of_mem_left hyt_mem
      have h3yt := card_triple_insert hx_tm1 hx_yt.symm htm1_ne_yt.symm
      have h3y3 := card_triple_insert hx_tm1 hx_y3.symm htm1_ne_y3.symm
      have hch_G_yt : G.choice {x, y (t - 1), y_t} h3yt = s(x, y (t - 1)) :=
        (hch (t - 1) htm1_Ico y_t hx_yt.symm htm1_ne_yt.symm h3yt).mpr
          ⟨hyt_not_img, hyt_not_Ytm1⟩
      have hch_Gb_yt : Gb.choice {x, y (t - 1), y_t} h3yt = s(x, y (t - 1)) := by
        rw [G.cloneClosedPair_choice_of_notMem hne_yt_y3 h3yt
          (by simp [hx_y3.symm, htm1_ne_y3.symm, hne_yt_y3.symm])]
        exact hch_G_yt
      have hch_Gb_y3 : Gb.choice {x, y (t - 1), y 3} h3y3 = s(x, y (t - 1)) := by
        have h3y3' := card_triple_insert hx_y3.symm htm1_ne_y3 hx_tm1.symm
        have h3yt' := card_triple_insert hx_yt.symm htm1_ne_yt hx_tm1.symm
        have heq3 : ({x, y (t - 1), y 3} : Finset V) = {y 3, x, y (t - 1)} := by
          rw [Finset.pair_comm (y (t - 1)) (y 3), Finset.insert_comm x (y 3)]
        have heqt : ({y_t, x, y (t - 1)} : Finset V) = {x, y (t - 1), y_t} := by
          rw [Finset.insert_comm y_t x, Finset.pair_comm y_t (y (t - 1))]
        rw [Gb.choice_eq_of_eq h3y3 h3y3' heq3]
        exact (G.cloneClosedPair_choice_eq_pair_iff hne_yt_y3 hx_yt hx_y3 htm1_ne_yt htm1_ne_y3
          h3y3' h3yt').mpr ((G.choice_eq_of_eq h3yt' h3yt heqt).trans hch_G_yt)
      have hlt := Gb.tcmWeight_lt_doubleSwap hx_tm1 hx_yt hx_y3 htm1_ne_yt htm1_ne_y3
        hne_yt_y3 h3yt h3y3 hch_Gb_yt hch_Gb_y3 (by omega) (by omega) hα
      rw [heq_b] at hlt
      exact ⟨Gb.doubleSwap x (y (t - 1)) y_t (y 3) hx_yt hx_y3, SwapReachable.of_finite G _, hlt⟩

/-- Lemma 4.5 (Case 1 for `t = 4, i = 3`, `mainr_3.tex:641`): when `4 ≤ |V|`, `x ∉ Y_3`, `Y_3` is a
closed set of size `≥ 2` containing `y_3` and `y_4`, `m_{x y_3} = |V| - 3`, and
`m_{x y_4} = |V| - 4`, one or two single-triple choice swaps strictly increase `w(G, α)` for all
`1 < α`. -/
theorem exists_lt_tcmWeight_consecutive_four_three (G : TCM V)
    (hV : 4 ≤ Fintype.card V) {x y_3 y_4 : V} {Y_3 : Set V}
    (hx_notMem : x ∉ Y_3) (hy3_mem : y_3 ∈ Y_3) (hy4_mem : y_4 ∈ Y_3)
    (hY3_closed : G.IsClosedSet Y_3) (hY3_card : 2 ≤ Y_3.ncard)
    (hm3 : G.edgeMult x y_3 = Fintype.card V - 3)
    (hm4 : G.edgeMult x y_4 = Fintype.card V - 4)
    {α : ℝ} (hα : 1 < α) :
    ∃ G' : TCM V, G.SwapReachable G' ∧ G.tcmWeight α < G'.tcmWeight α := by
  have hx3 : x ≠ y_3 := fun h ↦ hx_notMem (h ▸ hy3_mem)
  have hx4 : x ≠ y_4 := fun h ↦ hx_notMem (h ▸ hy4_mem)
  have hy34 : y_3 ≠ y_4 := fun h ↦ by rw [h, hm4] at hm3; omega
  have h3_Ico : 3 ∈ Finset.Ico 3 4 := by decide
  obtain ⟨hnc2, _, hch3⟩ := G.consecutive_closedSets_ncard_eq_two (t := 4) hV
    (x := x) (y := fun _ ↦ y_3) (Y := fun _ ↦ Y_3)
    (fun r hr s hs _ ↦ by simp only [Finset.mem_Ico] at hr hs; omega)
    (fun _ _ ↦ hx3.symm)
    (fun r hr ↦ by
      have : r = 3 := by simp only [Finset.mem_Ico] at hr; omega
      subst this; exact hm3)
    (fun _ _ ↦ hY3_closed)
    (fun _ _ ↦ hY3_card)
    (fun _ _ ↦ hy3_mem)
    (fun r hr s hs hrs ↦ absurd (by simp only [Finset.mem_Ico] at hr hs; omega) hrs)
    (fun _ _ ↦ hx_notMem)
  have hY3_eq : Y_3 = ({y_3, y_4} : Set V) := by
    have hsub : ({y_3, y_4} : Set V) ⊆ Y_3 := by
      intro v hv; rcases hv with rfl | rfl <;> assumption
    exact (Set.eq_of_subset_of_ncard_le hsub
      (by rw [Set.ncard_pair hy34, hnc2 3 h3_Ico])).symm
  have hS34 : G.IsClosedSet ({y_3, y_4} : Set V) := hY3_eq ▸ hY3_closed
  have hex_z : ∃ z : V, z ≠ x ∧ z ≠ y_3 ∧ z ≠ y_4 ∧
      ∀ h3 : ({x, y_4, z} : Finset V).card = 3, G.choice {x, y_4, z} h3 ≠ s(x, y_4) := by
    by_contra h_all
    push Not at h_all
    let Ch4 := (Finset.univ \ {x, y_4}).filter fun w ↦
      if h : ({x, y_4, w} : Finset V).card = 3 then G.choice {x, y_4, w} h = s(x, y_4) else False
    have hCh4_card : Ch4.card = Fintype.card V - 4 := by
      rw [← G.edgeMult_eq_card_third hx4, hm4]
    have hsub : Finset.univ \ ({x, y_3, y_4} : Finset V) ⊆ Ch4 := by
      intro w hw
      simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
        not_or, true_and] at hw
      have h3w := card_triple_insert hx4 hw.1 hw.2.2
      obtain ⟨_, hchw⟩ := h_all w hw.1 hw.2.1 hw.2.2
      have hchw' : G.choice {x, y_4, w} h3w = s(x, y_4) := hchw
      simp [Ch4, hw.1, hw.2.2, h3w, hchw']
    have hle_card := Finset.card_le_card hsub
    rw [hCh4_card, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      card_triple_insert hx3 hx4.symm hy34.symm] at hle_card
    omega
  obtain ⟨z, hzx, hzy3, hzy4, hz_not_xy4⟩ := hex_z
  have h3_xy4z : ({x, y_4, z} : Finset V).card = 3 := card_triple_insert hx4 hzx hzy4
  have hne_xy4 : G.choice {x, y_4, z} h3_xy4z ≠ s(x, y_4) := hz_not_xy4 h3_xy4z
  rcases G.choice_triple_cases hx4 hzx.symm hzy4.symm h3_xy4z with hch | hch | hch
  · exact absurd hch hne_xy4
  · by_cases hmz : G.edgeMult x z ≤ Fintype.card V - 4
    · have hlt := G.tcmWeight_lt_replaceChoice_triple hx4 hzx.symm hzy4.symm h3_xy4z hch hα
        (by omega)
      exact ⟨_, SwapReachable.of_finite G _, hlt⟩
    · have h3_xy3z : ({x, y_3, z} : Finset V).card = 3 := card_triple_insert hx3 hzx hzy3
      have hch_xy3z : G.choice {x, y_3, z} h3_xy3z = s(x, y_3) :=
        (hch3 3 h3_Ico z hzx hzy3 h3_xy3z).mpr ⟨by simp, by simp [hY3_eq, hzy3, hzy4]⟩
      have hne_xz : (s(x, z) : Sym2 V) ≠ G.choice {x, y_3, z} h3_xy3z := by
        rw [hch_xy3z]; intro heq
        rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨_, h2⟩
        · exact hzy3 h2
        · exact hzx h2
      have hlt := G.tcmWeight_lt_replaceChoice h3_xy3z (e := s(x, z))
        (fun v hv ↦ by rcases Sym2.mem_iff.mp hv with rfl | rfl <;> simp)
        (Sym2.mk_isDiag_iff.not.mpr hzx.symm) hne_xz hα
        (by rw [hch_xy3z, ← edgeMult_def, ← edgeMult_def]; omega)
      exact ⟨_, SwapReachable.of_finite G _, hlt⟩
  · by_cases hmz : G.edgeMult y_4 z ≤ Fintype.card V - 4
    · have hlt := G.tcmWeight_lt_replaceChoice h3_xy4z (e := s(x, y_4))
        (fun v hv ↦ by rcases Sym2.mem_iff.mp hv with rfl | rfl <;> simp)
        (Sym2.mk_isDiag_iff.not.mpr hx4) hne_xy4.symm hα
        (by rw [hch, ← edgeMult_def, ← edgeMult_def]; omega)
      exact ⟨_, SwapReachable.of_finite G _, hlt⟩
    · have hm_le : G.edgeMult y_4 z ≤ Fintype.card V - 3 := by
        have h := edgeMult_cross_le_of_isClosedSet hS34
          (by simp : y_4 ∈ ({y_3, y_4} : Set V))
          (by simp [hzy3, hzy4] : z ∉ ({y_3, y_4} : Set V))
        rw [Set.ncard_pair hy34] at h
        omega
      have hm_y4z : G.edgeMult y_4 z = Fintype.card V - 3 := by omega
      have hm_y34 : G.edgeMult y_3 y_4 = Fintype.card V - 2 :=
        (G.isClosedSet_pair_iff hy34).mp hS34
      have h3_T₁ : ({y_3, y_4, z} : Finset V).card = 3 := card_triple_insert hy34 hzy3 hzy4
      have hc_T₁ : G.choice {y_3, y_4, z} h3_T₁ = s(y_3, y_4) :=
        hS34.choice_triple (by simp) (by simp) (by simp [hzy3, hzy4]) hy34 h3_T₁
      have h3_T₂ : ({x, y_3, y_4} : Finset V).card = 3 :=
        card_triple_insert hx3 hx4.symm hy34.symm
      have hc_T₂ : G.choice {x, y_3, y_4} h3_T₂ = s(y_3, y_4) :=
        hS34 {x, y_3, y_4} h3_T₂ y_3 y_4 x (by simp) (by simp) (by simp)
          (by simp) (by simp) (by simp [hx3, hx4]) hy34
      have hm_e₁ : ∀ v ∈ (s(y_4, z) : Sym2 V), v ∈ ({y_3, y_4, z} : Finset V) :=
        fun v hv ↦ by rcases Sym2.mem_iff.mp hv with rfl | rfl <;> simp
      have hd_e₁ : ¬ (s(y_4, z) : Sym2 V).IsDiag := Sym2.mk_isDiag_iff.not.mpr hzy4.symm
      let G₁ := G.replaceChoice {y_3, y_4, z} s(y_4, z) hm_e₁ hd_e₁
      have hw₁ : G₁.tcmWeight α = G.tcmWeight α :=
        G.tcmWeight_eq_replaceChoice h3_T₁ hm_e₁ hd_e₁
          (by rw [hc_T₁, ← edgeMult_def, ← edgeMult_def]; omega) α
      have hne₁ : (s(y_4, z) : Sym2 V) ≠ G.choice {y_3, y_4, z} h3_T₁ := by
        rw [hc_T₁]; intro heq
        rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact hy34 h1.symm
        · exact hzy3 h2
      have hm_G₁_y34 : G₁.sym2Mult s(y_3, y_4) = Fintype.card V - 3 := by
        have h := G.sym2Mult_replaceChoice_self h3_T₁ hm_e₁ hd_e₁ hne₁
        change G₁.sym2Mult (G.choice {y_3, y_4, z} h3_T₁) + 1 =
          G.sym2Mult (G.choice {y_3, y_4, z} h3_T₁) at h
        rw [hc_T₁, ← G.edgeMult_def, hm_y34] at h
        omega
      have hf₁ : (s(x, y_3) : Sym2 V) ≠ s(y_4, z) := by
        intro heq; rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact hx4 h1
        · exact hy34 h2
      have hf₀ : (s(x, y_3) : Sym2 V) ≠ G.choice {y_3, y_4, z} h3_T₁ := by
        rw [hc_T₁]; intro heq
        rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact hx3 h1
        · exact hx4 h1
      have hm_G₁_xy3 : G₁.sym2Mult s(x, y_3) = Fintype.card V - 3 := by
        have h := G.sym2Mult_replaceChoice_ne h3_T₁ hm_e₁ hd_e₁ hf₁ hf₀
        change G₁.sym2Mult s(x, y_3) = G.sym2Mult s(x, y_3) at h
        rw [h, ← edgeMult_def, hm3]
      have hT_ne : ({x, y_3, y_4} : Finset V) ≠ {y_3, y_4, z} := by
        intro heq
        have hx_mem : x ∈ ({y_3, y_4, z} : Finset V) := heq ▸ by simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx_mem
        rcases hx_mem with rfl | rfl | rfl
        · exact hx3 rfl
        · exact hx4 rfl
        · exact hzx rfl
      have hc_G₁_T₂ : G₁.choice {x, y_3, y_4} h3_T₂ = s(y_3, y_4) :=
        (G.replaceChoice_choice_of_ne h3_T₂ s(y_4, z) hm_e₁ hd_e₁ hT_ne).trans hc_T₂
      have hm_e₂ : ∀ v ∈ (s(x, y_3) : Sym2 V), v ∈ ({x, y_3, y_4} : Finset V) :=
        fun v hv ↦ by rcases Sym2.mem_iff.mp hv with rfl | rfl <;> simp
      have hd_e₂ : ¬ (s(x, y_3) : Sym2 V).IsDiag := Sym2.mk_isDiag_iff.not.mpr hx3
      have hne₂ : (s(x, y_3) : Sym2 V) ≠ G₁.choice {x, y_3, y_4} h3_T₂ := by
        rw [hc_G₁_T₂]; intro heq
        rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact hx3 h1
        · exact hx4 h1
      have hlt := G₁.tcmWeight_lt_replaceChoice h3_T₂ hm_e₂ hd_e₂ hne₂ hα
        (by rw [hc_G₁_T₂, hm_G₁_y34, hm_G₁_xy3])
      rw [hw₁] at hlt
      exact ⟨_, SwapReachable.of_finite G _, hlt⟩

/-- Full Lemma 4.5 (second part, `mainr_3.tex:639`, for all `4 ≤ t ≤ |V|` and `1 < α`): under the
consecutive closed-set hypotheses, if either (1) some `y_t ∈ Y_i` (`3 ≤ i < t`) has
`m_{x y_t} = |V| - t`, or (2) two distinct vertices `y_t, y'_t ≠ x` both have
`m_{x y_t} = m_{x y'_t} = |V| - t`, then some swap sequence strictly increases `w(G, α)`. -/
theorem consecutive_closedSets_exists_lt_tcmWeight (G : TCM V) {t : ℕ}
    (ht4 : 4 ≤ t) (ht_le : t ≤ Fintype.card V)
    {x : V} {y : ℕ → V} {Y : ℕ → Set V}
    (hy_inj : ∀ r ∈ Finset.Ico 3 t, ∀ s ∈ Finset.Ico 3 t, y r = y s → r = s)
    (hy_ne_x : ∀ r ∈ Finset.Ico 3 t, y r ≠ x)
    (hm : ∀ r ∈ Finset.Ico 3 t, G.edgeMult x (y r) = Fintype.card V - r)
    (hY_closed : ∀ r ∈ Finset.Ico 3 t, G.IsClosedSet (Y r))
    (hY_card : ∀ r ∈ Finset.Ico 3 t, 2 ≤ (Y r).ncard)
    (hy_mem : ∀ r ∈ Finset.Ico 3 t, y r ∈ Y r)
    (hY_ne : ∀ r ∈ Finset.Ico 3 t, ∀ s ∈ Finset.Ico 3 t, r ≠ s → Y r ≠ Y s)
    (hx_notMem : ∀ r ∈ Finset.Ico 3 t, x ∉ Y r)
    (hcase : (∃ i ∈ Finset.Ico 3 t, ∃ y_t ∈ Y i, G.edgeMult x y_t = Fintype.card V - t) ∨
      (∃ y_t y'_t : V, y_t ≠ y'_t ∧ y_t ≠ x ∧ y'_t ≠ x ∧
        G.edgeMult x y_t = Fintype.card V - t ∧ G.edgeMult x y'_t = Fintype.card V - t))
    {α : ℝ} (hα : 1 < α) :
    ∃ G' : TCM V, G.SwapReachable G' ∧ G.tcmWeight α < G'.tcmWeight α := by
  have hcase1 : ∀ i ∈ Finset.Ico 3 t, ∀ y_t ∈ Y i, G.edgeMult x y_t = Fintype.card V - t →
      ∃ G' : TCM V, G.SwapReachable G' ∧ G.tcmWeight α < G'.tcmWeight α := by
    intro i hi y_t hyt_mem hyt_m
    have hi3 : 3 ≤ i := (Finset.mem_Ico.mp hi).1
    have hit : i < t := (Finset.mem_Ico.mp hi).2
    by_cases hi_eq3 : i = 3
    · subst hi_eq3
      by_cases ht_eq4 : t = 4
      · subst ht_eq4
        exact G.exists_lt_tcmWeight_consecutive_four_three ht_le (hx_notMem 3 hi)
          (hy_mem 3 hi) hyt_mem (hY_closed 3 hi) (hY_card 3 hi) (hm 3 hi) hyt_m hα
      · exact G.exists_lt_tcmWeight_consecutive_of_five_le_three (by omega) ht_le hy_inj hy_ne_x hm
          hY_closed hY_card hy_mem hY_ne hx_notMem hyt_mem hyt_m hα
    · exact G.exists_lt_tcmWeight_consecutive_of_four_le (by omega) hit ht_le hy_inj hy_ne_x hm
        hY_closed hY_card hy_mem hY_ne hx_notMem hyt_mem hyt_m hα
  rcases hcase with ⟨i, hi, y_t, hyt_mem, hyt_m⟩ | ⟨y_t, y'_t, hne, hx1, hx2, hm1, hm2⟩
  · exact hcase1 i hi y_t hyt_mem hyt_m
  · have htm1 : t - 1 ∈ Finset.Ico 3 t := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    by_cases hm1_Y : y_t ∈ Y (t - 1)
    · exact hcase1 (t - 1) htm1 y_t hm1_Y hm1
    · by_cases hm2_Y : y'_t ∈ Y (t - 1)
      · exact hcase1 (t - 1) htm1 y'_t hm2_Y hm2
      · exact G.exists_lt_tcmWeight_consecutive_case2_notMem ht4 ht_le hy_inj hy_ne_x hm
          hY_closed hY_card hy_mem hY_ne hx_notMem hne hm1_Y hm2_Y hx1 hx2 hm1 hm2 hα

end ConsecutiveClosedSets

/-! ### Counterexample to the Case-1 swap sequence in the proof of Lemma 4.5 -/

section CounterexampleLemma45Proof

private def lemma45CounterChoice (T : Finset (Fin 7)) : Sym2 (Fin 7) :=
  if (1 : Fin 7) ∈ T ∧ (2 : Fin 7) ∈ T then s(1, 2)
  else if (3 : Fin 7) ∈ T ∧ (4 : Fin 7) ∈ T then s(3, 4)
  else if (0 : Fin 7) ∈ T ∧ (1 : Fin 7) ∈ T then s(0, 1)
  else if (0 : Fin 7) ∈ T ∧ (3 : Fin 7) ∈ T then s(0, 3)
  else if (0 : Fin 7) ∈ T ∧ (4 : Fin 7) ∈ T ∧ (5 : Fin 7) ∉ T then s(0, 4)
  else if (4 : Fin 7) ∈ T ∧ (5 : Fin 7) ∈ T then s(4, 5)
  else if (2 : Fin 7) ∈ T ∧ (5 : Fin 7) ∈ T then s(2, 5)
  else if (5 : Fin 7) ∈ T ∧ (6 : Fin 7) ∈ T then s(5, 6)
  else if (3 : Fin 7) ∈ T ∧ (5 : Fin 7) ∈ T then s(3, 5)
  else if (1 : Fin 7) ∈ T ∧ (6 : Fin 7) ∈ T then s(1, 6)
  else if (2 : Fin 7) ∈ T ∧ (6 : Fin 7) ∈ T then s(2, 6)
  else if (1 : Fin 7) ∈ T ∧ (3 : Fin 7) ∈ T then s(1, 3)
  else if (2 : Fin 7) ∈ T ∧ (4 : Fin 7) ∈ T then s(2, 4)
  else s(0, 6)

private lemma lemma45CounterChoice_valid (T : Finset (Fin 7)) (hT : T.card = 3) :
    (∀ v ∈ lemma45CounterChoice T, v ∈ T) ∧ ¬ (lemma45CounterChoice T).IsDiag := by
  have pairOk {a b : Fin 7} (ha : a ∈ T) (hb : b ∈ T) (hab : a ≠ b) :
      (∀ v ∈ (s(a, b) : Sym2 (Fin 7)), v ∈ T) ∧ ¬ (s(a, b) : Sym2 (Fin 7)).IsDiag :=
    ⟨fun v hv ↦ (Sym2.mem_iff.mp hv).elim (· ▸ ha) (· ▸ hb), Sym2.mk_isDiag_iff.not.mpr hab⟩
  dsimp only [lemma45CounterChoice]
  by_cases h1 : (1 : Fin 7) ∈ T ∧ (2 : Fin 7) ∈ T
  · simp only [h1, and_self, ↓reduceIte]; exact pairOk h1.1 h1.2 (by decide)
  simp only [h1, ↓reduceIte]
  by_cases h2 : (3 : Fin 7) ∈ T ∧ (4 : Fin 7) ∈ T
  · simp only [h2, and_self, ↓reduceIte]; exact pairOk h2.1 h2.2 (by decide)
  simp only [h2, ↓reduceIte]
  by_cases h3 : (0 : Fin 7) ∈ T ∧ (1 : Fin 7) ∈ T
  · simp only [h3, and_self, ↓reduceIte]; exact pairOk h3.1 h3.2 (by decide)
  simp only [h3, ↓reduceIte]
  by_cases h4 : (0 : Fin 7) ∈ T ∧ (3 : Fin 7) ∈ T
  · simp only [h4, and_self, ↓reduceIte]; exact pairOk h4.1 h4.2 (by decide)
  simp only [h4, ↓reduceIte]
  by_cases h5 : (0 : Fin 7) ∈ T ∧ (4 : Fin 7) ∈ T ∧ (5 : Fin 7) ∉ T
  · simp [h5]
  simp only [h5, ↓reduceIte]
  by_cases h6 : (4 : Fin 7) ∈ T ∧ (5 : Fin 7) ∈ T
  · simp only [h6, and_self, ↓reduceIte]; exact pairOk h6.1 h6.2 (by decide)
  simp only [h6, ↓reduceIte]
  by_cases h7 : (2 : Fin 7) ∈ T ∧ (5 : Fin 7) ∈ T
  · simp only [h7, and_self, ↓reduceIte]; exact pairOk h7.1 h7.2 (by decide)
  simp only [h7, ↓reduceIte]
  by_cases h8 : (5 : Fin 7) ∈ T ∧ (6 : Fin 7) ∈ T
  · simp only [h8, and_self, ↓reduceIte]; exact pairOk h8.1 h8.2 (by decide)
  simp only [h8, ↓reduceIte]
  by_cases h9 : (3 : Fin 7) ∈ T ∧ (5 : Fin 7) ∈ T
  · simp only [h9, and_self, ↓reduceIte]; exact pairOk h9.1 h9.2 (by decide)
  simp only [h9, ↓reduceIte]
  by_cases h10 : (1 : Fin 7) ∈ T ∧ (6 : Fin 7) ∈ T
  · simp only [h10, and_self, ↓reduceIte]; exact pairOk h10.1 h10.2 (by decide)
  simp only [h10, ↓reduceIte]
  by_cases h11 : (2 : Fin 7) ∈ T ∧ (6 : Fin 7) ∈ T
  · simp only [h11, and_self, ↓reduceIte]; exact pairOk h11.1 h11.2 (by decide)
  simp only [h11, ↓reduceIte]
  by_cases h12 : (1 : Fin 7) ∈ T ∧ (3 : Fin 7) ∈ T
  · simp only [h12, and_self, ↓reduceIte]; exact pairOk h12.1 h12.2 (by decide)
  simp only [h12, ↓reduceIte]
  by_cases h13 : (2 : Fin 7) ∈ T ∧ (4 : Fin 7) ∈ T
  · simp only [h13, and_self, ↓reduceIte]; exact pairOk h13.1 h13.2 (by decide)
  simp only [h13, ↓reduceIte]
  exfalso
  have hsum : ∑ x : Fin 7, (if x ∈ T then (1 : ℕ) else 0) = 3 := by simpa using hT
  rw [Fin.sum_univ_seven] at hsum
  have h01 : (if (0 : Fin 7) ∈ T then 1 else 0) + (if (1 : Fin 7) ∈ T then 1 else 0) ≤ 1 := by
    split_ifs <;> [exact absurd ⟨‹_›, ‹_›⟩ h3; omega; omega; omega]
  have h12' : (if (1 : Fin 7) ∈ T then 1 else 0) + (if (2 : Fin 7) ∈ T then 1 else 0) ≤ 1 := by
    split_ifs <;> [exact absurd ⟨‹_›, ‹_›⟩ h1; omega; omega; omega]
  have h34 : (if (3 : Fin 7) ∈ T then 1 else 0) + (if (4 : Fin 7) ∈ T then 1 else 0) ≤ 1 := by
    split_ifs <;> [exact absurd ⟨‹_›, ‹_›⟩ h2; omega; omega; omega]
  have h03 : (if (0 : Fin 7) ∈ T then 1 else 0) + (if (3 : Fin 7) ∈ T then 1 else 0) ≤ 1 := by
    split_ifs <;> [exact absurd ⟨‹_›, ‹_›⟩ h4; omega; omega; omega]
  have h45 : (if (4 : Fin 7) ∈ T then 1 else 0) + (if (5 : Fin 7) ∈ T then 1 else 0) ≤ 1 := by
    split_ifs <;> [exact absurd ⟨‹_›, ‹_›⟩ h6; omega; omega; omega]
  have h25 : (if (2 : Fin 7) ∈ T then 1 else 0) + (if (5 : Fin 7) ∈ T then 1 else 0) ≤ 1 := by
    split_ifs <;> [exact absurd ⟨‹_›, ‹_›⟩ h7; omega; omega; omega]
  have h56 : (if (5 : Fin 7) ∈ T then 1 else 0) + (if (6 : Fin 7) ∈ T then 1 else 0) ≤ 1 := by
    split_ifs <;> [exact absurd ⟨‹_›, ‹_›⟩ h8; omega; omega; omega]
  have h35 : (if (3 : Fin 7) ∈ T then 1 else 0) + (if (5 : Fin 7) ∈ T then 1 else 0) ≤ 1 := by
    split_ifs <;> [exact absurd ⟨‹_›, ‹_›⟩ h9; omega; omega; omega]
  have h16 : (if (1 : Fin 7) ∈ T then 1 else 0) + (if (6 : Fin 7) ∈ T then 1 else 0) ≤ 1 := by
    split_ifs <;> [exact absurd ⟨‹_›, ‹_›⟩ h10; omega; omega; omega]
  have h26 : (if (2 : Fin 7) ∈ T then 1 else 0) + (if (6 : Fin 7) ∈ T then 1 else 0) ≤ 1 := by
    split_ifs <;> [exact absurd ⟨‹_›, ‹_›⟩ h11; omega; omega; omega]
  have h13' : (if (1 : Fin 7) ∈ T then 1 else 0) + (if (3 : Fin 7) ∈ T then 1 else 0) ≤ 1 := by
    split_ifs <;> [exact absurd ⟨‹_›, ‹_›⟩ h12; omega; omega; omega]
  have h24 : (if (2 : Fin 7) ∈ T then 1 else 0) + (if (4 : Fin 7) ∈ T then 1 else 0) ≤ 1 := by
    split_ifs <;> [exact absurd ⟨‹_›, ‹_›⟩ h13; omega; omega; omega]
  have h045 : (if (0 : Fin 7) ∈ T then 1 else 0) + (if (4 : Fin 7) ∈ T then 1 else 0) ≤
      1 + (if (5 : Fin 7) ∈ T then 1 else 0) := by
    split_ifs <;> first | omega | exact absurd ⟨‹_›, ‹_›, ‹_›⟩ h5
  omega

/-- A 7-vertex TCM satisfying every hypothesis of Lemma 4.5 Case 1 (`mainr_3.tex:632`, with `m = 7`,
`t = 5`, `x = 0`, `y_3 = 1`, `Y_3 = {1, 2}`, `y_4 = 3`, `Y_4 = {3, 4}`, `y_5 = 4 ∈ Y_4`, and
`z = 5` with `G.choice {0, 4, 5} = s(4, 5)`, `m_{4, 5} = 4 = m - 3`), on which the swap sequence
written in `mainr_3.tex:650` strictly decreases `w(G, 2)` from `148` to `144`, whereas cloning on
`{3, 4}` strictly increases `w(G, 2)`. -/
def exampleLemma45ProofCounterexample : TCM (Fin 7) where
  choice T _ := lemma45CounterChoice T
  choice_mem T hT := (lemma45CounterChoice_valid T hT).1
  not_isDiag T hT := (lemma45CounterChoice_valid T hT).2

/-- The TCM obtained from `exampleLemma45ProofCounterexample` by applying the three swaps prescribed
in `mainr_3.tex:650` (`{0, 4, 3} ↦ s(0, 4)`, `{0, 4, 1} ↦ s(0, 4)`, `{0, 4, 5} ↦ s(0, 4)`). -/
def exampleLemma45PaperSwapped : TCM (Fin 7) :=
  exampleLemma45ProofCounterexample.consolidatePair 0 4 (by decide) {3, 1, 5}

theorem exampleLemma45ProofCounterexample_hypotheses :
    exampleLemma45ProofCounterexample.edgeMult 0 1 = 4 ∧
    exampleLemma45ProofCounterexample.edgeMult 0 3 = 3 ∧
    exampleLemma45ProofCounterexample.edgeMult 0 4 = 2 ∧
    exampleLemma45ProofCounterexample.edgeMult 4 5 = 4 ∧
    exampleLemma45ProofCounterexample.IsClosedSet ({1, 2} : Set (Fin 7)) ∧
    exampleLemma45ProofCounterexample.IsClosedSet ({3, 4} : Set (Fin 7)) ∧
    (∀ v : Fin 7, v ≠ 0 → exampleLemma45ProofCounterexample.edgeMult 0 v ≤ 4) ∧
    exampleLemma45ProofCounterexample.choice {0, 4, 5} (by decide) = s(4, 5) := by
  rw [exampleLemma45ProofCounterexample.isClosedSet_pair_iff (by decide : (1 : Fin 7) ≠ 2),
    exampleLemma45ProofCounterexample.isClosedSet_pair_iff (by decide : (3 : Fin 7) ≠ 4)]
  simp_rw [edgeMult_eq_card_filter]
  decide

theorem exampleLemma45PaperSwapped_weight_lt :
    exampleLemma45PaperSwapped.tcmWeight 2 < exampleLemma45ProofCounterexample.tcmWeight 2 := by
  have hw1 : exampleLemma45PaperSwapped.tcmWeight ((2 : ℕ) : ℝ) = ((144 : ℕ) : ℝ) := by
    rw [exampleLemma45PaperSwapped.tcmWeight_natCast 2]
    exact_mod_cast (by decide : _ = 144)
  have hw2 : exampleLemma45ProofCounterexample.tcmWeight ((2 : ℕ) : ℝ) = ((148 : ℕ) : ℝ) := by
    rw [exampleLemma45ProofCounterexample.tcmWeight_natCast 2]
    exact_mod_cast (by decide : _ = 148)
  norm_num at hw1 hw2
  linarith

theorem exampleLemma45Clone_weight_gt :
    ∃ G' : TCM (Fin 7), exampleLemma45ProofCounterexample.SwapReachable G' ∧
      exampleLemma45ProofCounterexample.tcmWeight 2 < G'.tcmWeight 2 := by
  have hhyps := exampleLemma45ProofCounterexample_hypotheses
  let y : ℕ → Fin 7 := fun i ↦ if i = 3 then 1 else 3
  let Y : ℕ → Set (Fin 7) := fun i ↦ if i = 3 then {1, 2} else {3, 4}
  refine exampleLemma45ProofCounterexample.exists_lt_tcmWeight_consecutive_of_four_le
    (t := 5) (i := 4) (by omega) (by omega) (by decide) (x := 0) (y := y) (Y := Y) (y_t := 4)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (by norm_num : (1 : ℝ) < 2)
  · intro r hr s hs heq
    have hr' : r = 3 ∨ r = 4 := by simp only [Finset.mem_Ico] at hr; omega
    have hs' : s = 3 ∨ s = 4 := by simp only [Finset.mem_Ico] at hs; omega
    rcases hr' with rfl | rfl <;> rcases hs' with rfl | rfl <;> simp [y] at heq ⊢
  · intro r hr
    have hr' : r = 3 ∨ r = 4 := by simp only [Finset.mem_Ico] at hr; omega
    rcases hr' with rfl | rfl <;> decide
  · intro r hr
    have hr' : r = 3 ∨ r = 4 := by simp only [Finset.mem_Ico] at hr; omega
    rcases hr' with rfl | rfl
    · simpa [y] using hhyps.1
    · simpa [y] using hhyps.2.1
  · intro r hr
    have hr' : r = 3 ∨ r = 4 := by simp only [Finset.mem_Ico] at hr; omega
    rcases hr' with rfl | rfl
    · simpa [Y] using hhyps.2.2.2.2.1
    · simpa [Y] using hhyps.2.2.2.2.2.1
  · intro r hr
    have hr' : r = 3 ∨ r = 4 := by simp only [Finset.mem_Ico] at hr; omega
    rcases hr' with rfl | rfl
    · simp [Y, Set.ncard_pair (by decide : (1 : Fin 7) ≠ 2)]
    · simp [Y, Set.ncard_pair (by decide : (3 : Fin 7) ≠ 4)]
  · intro r hr
    have hr' : r = 3 ∨ r = 4 := by simp only [Finset.mem_Ico] at hr; omega
    rcases hr' with rfl | rfl <;> simp [y, Y]
  · intro r hr s hs hrs heq
    have hr' : r = 3 ∨ r = 4 := by simp only [Finset.mem_Ico] at hr; omega
    have hs' : s = 3 ∨ s = 4 := by simp only [Finset.mem_Ico] at hs; omega
    rcases hr' with rfl | rfl <;> rcases hs' with rfl | rfl
    · exact hrs rfl
    · have : (1 : Fin 7) ∈ ({3, 4} : Set (Fin 7)) := by
        simpa [Y] using congrArg ((1 : Fin 7) ∈ ·) heq
      rcases this with h | h <;> exact absurd h (by decide)
    · have : (3 : Fin 7) ∈ ({1, 2} : Set (Fin 7)) := by
        simpa [Y] using congrArg ((3 : Fin 7) ∈ ·) heq
      rcases this with h | h <;> exact absurd h (by decide)
    · exact hrs rfl
  · intro r hr
    have hr' : r = 3 ∨ r = 4 := by simp only [Finset.mem_Ico] at hr; omega
    rcases hr' with rfl | rfl <;> simp [Y]
  · simp [Y]
  · simpa using hhyps.2.2.1

end CounterexampleLemma45Proof

/-! ### Uncovered vertices and exact shrinking under closed-pair cloning -/

section UncoveredVertices

variable {V : Type*} [Fintype V]

/-- The set `S(G)` of vertices of `G` that do not belong to any closed set of size 2 or 3. -/
noncomputable def uncoveredVertices (G : TCM V) : Finset V := by
  classical
  exact Finset.univ.filter fun x ↦
    ¬ ∃ C : Set V, G.IsClosedSet C ∧ (C.ncard = 2 ∨ C.ncard = 3) ∧ x ∈ C

@[simp]
theorem mem_uncoveredVertices_iff (G : TCM V) (x : V) :
    x ∈ G.uncoveredVertices ↔
      ∀ C : Set V, G.IsClosedSet C → (C.ncard = 2 ∨ C.ncard = 3) → x ∉ C := by
  classical
  change x ∈ Finset.univ.filter (fun y ↦
    ¬ ∃ C : Set V, G.IsClosedSet C ∧ (C.ncard = 2 ∨ C.ncard = 3) ∧ y ∈ C) ↔ _
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_exists, not_and]

/-- If `G` is extremal (`1 < α`), `x ∈ S(G)`, `{a, b}` (`a ≠ b`) is closed in `G`, and
`m_{xa} = |V| - 3`, then cloning `a` onto `b` produces an extremal TCM `G_a` in which `{x, a, b}`
is a closed set of size 3 and `S(G_a) = S(G).erase x`. -/
theorem isExtremal_and_uncoveredVertices_cloneClosedPair [DecidableEq V] {G : TCM V} {α : ℝ}
    (hα : 1 < α) (hG : G.IsExtremal α) {x a b : V}
    (hx : x ∈ G.uncoveredVertices) (hab : a ≠ b) (hS : G.IsClosedSet ({a, b} : Set V))
    (hxa_m : G.edgeMult x a = Fintype.card V - 3) :
    (G.cloneClosedPair a b hab).IsExtremal α ∧
      (G.cloneClosedPair a b hab).IsClosedSet ({x, a, b} : Set V) ∧
      (G.cloneClosedPair a b hab).uncoveredVertices = G.uncoveredVertices.erase x := by
  have hxa : x ≠ a := fun h ↦ by
    subst h
    exact (G.mem_uncoveredVertices_iff x).mp hx {x, b} hS (Or.inl (Set.ncard_pair hab)) (by simp)
  have hxb : x ≠ b := fun h ↦ by
    subst h
    exact (G.mem_uncoveredVertices_iff x).mp hx {a, x} hS (Or.inl (Set.ncard_pair hab)) (by simp)
  have hV3 : 3 ≤ Fintype.card V := by
    have h3 := card_triple_insert hxa hxb.symm hab.symm
    calc 3 = ({x, a, b} : Finset V).card := h3.symm
      _ ≤ Finset.univ.card := Finset.card_le_univ _
      _ = Fintype.card V := Finset.card_univ
  let Ga := G.cloneClosedPair a b hab
  have hmax := (G.isExtremal_iff_le α).mp hG
  obtain ⟨heq_a, _, hmult_other⟩ := eq_and_edgeMult_of_cloneClosedPair_le hab hS hα
    (hmax Ga) (hmax (G.cloneClosedPair b a hab.symm))
  have hGa_ext : Ga.IsExtremal α := by
    rw [isExtremal_iff_le]; intro H; rw [heq_a]; exact hmax H
  have hm_ab : Ga.edgeMult a b = Fintype.card V - 2 := G.edgeMult_cloneClosedPair_pair hab
  have hm_xa : Ga.edgeMult x a = Fintype.card V - 3 := by
    rw [Ga.edgeMult_comm, edgeMult_cloneClosedPair_left hab hS hxa hxb, G.edgeMult_comm, hxa_m]
  have hm_xb : Ga.edgeMult x b = Fintype.card V - 3 := by
    rw [Ga.edgeMult_comm, edgeMult_cloneClosedPair_right hab hS hxa hxb, G.edgeMult_comm, hxa_m]
  have hcl_xab : Ga.IsClosedSet ({x, a, b} : Set V) :=
    (Ga.isClosedSet_triple_iff hxa hxb hab).mpr (Or.inr (Or.inr ⟨hm_ab, hm_xa, hm_xb⟩))
  refine ⟨hGa_ext, hcl_xab, ?_⟩
  ext v
  simp only [Finset.mem_erase, mem_uncoveredVertices_iff]
  constructor
  · intro hvGa
    have hvx : v ≠ x := fun h ↦ by
      subst h
      have hnc3 : ({v, a, b} : Set V).ncard = 3 := by
        rw [Set.ncard_insert_of_notMem (by simp [hxa, hxb]), Set.ncard_pair hab]
      exact hvGa {v, a, b} hcl_xab (Or.inr hnc3) (by simp)
    refine ⟨hvx, fun C hC hC23 hvC ↦ ?_⟩
    rcases disjoint_or_subset_or_subset_of_isClosedSet hC hS with hdisj | hsub | hsub
    · exact hvGa C (isClosedSet_cloneClosedPair_of_disjoint hab hC hdisj) hC23 hvC
    · have hC_eq : C = ({a, b} : Set V) :=
        Set.eq_of_subset_of_ncard_le hsub (by rw [Set.ncard_pair hab]; omega)
      subst hC_eq
      exact hvGa {a, b} (G.isClosedSet_pair_cloneClosedPair hab) hC23 hvC
    · rcases hC23 with hC2 | hC3
      · have hC_eq : C = ({a, b} : Set V) :=
          (Set.eq_of_subset_of_ncard_le hsub (by rw [Set.ncard_pair hab, hC2])).symm
        subst hC_eq
        exact hvGa {a, b} (G.isClosedSet_pair_cloneClosedPair hab) (Or.inl hC2) hvC
      · obtain ⟨w, hwC, hwab⟩ := Set.exists_of_ssubset (lt_of_le_of_ne hsub (fun heq ↦ by
          have := congrArg Set.ncard heq
          rw [Set.ncard_pair hab, hC3] at this; omega))
        have hwa : w ≠ a := fun h ↦ hwab (by simp [h])
        have hwb : w ≠ b := fun h ↦ hwab (by simp [h])
        have hC_eq : C = ({a, b, w} : Set V) := by
          have hs' : ({a, b, w} : Set V) ⊆ C := by
            intro u hu; rcases hu with rfl | rfl | rfl
            · exact hsub (by simp)
            · exact hsub (by simp)
            · exact hwC
          have hnc' : ({a, b, w} : Set V).ncard = 3 := by
            rw [Set.ncard_insert_of_notMem (by simp [hab, hwa.symm]), Set.ncard_pair hwb.symm]
          exact (Set.eq_of_subset_of_ncard_le hs' (by omega)).symm
        have htr := (G.isClosedSet_triple_iff hab hwa.symm hwb.symm).mp (hC_eq ▸ hC)
        have hm_aw_le : G.edgeMult a w ≤ Fintype.card V - 3 := by
          have h := edgeMult_cross_le_of_isClosedSet hS (by simp : a ∈ ({a, b} : Set V)) hwab
          rw [Set.ncard_pair hab] at h; omega
        have hm_aw : G.edgeMult a w = Fintype.card V - 3 := by
          rcases htr with ⟨_, h2, _⟩ | ⟨h1, _, _⟩ | ⟨_, h2, _⟩ <;> omega
        have hm_aw_Ga : Ga.edgeMult a w = Fintype.card V - 3 := by
          rw [edgeMult_cloneClosedPair_left hab hS hwa hwb, hm_aw]
        have hm_bw_Ga : Ga.edgeMult b w = Fintype.card V - 3 := by
          rw [edgeMult_cloneClosedPair_right hab hS hwa hwb, hm_aw]
        have hC_Ga : Ga.IsClosedSet C :=
          hC_eq.symm ▸ (Ga.isClosedSet_triple_iff hab hwa.symm hwb.symm).mpr
            (Or.inl ⟨hm_ab, hm_aw_Ga, hm_bw_Ga⟩)
        exact hvGa C hC_Ga (Or.inr hC3) hvC
  · rintro ⟨hvx, hvG⟩ D hD hD23 hvD
    have hva : v ≠ a := fun h ↦ by
      subst h; exact hvG {v, b} hS (Or.inl (Set.ncard_pair hab)) (by simp)
    have hvb : v ≠ b := fun h ↦ by
      subst h; exact hvG {a, v} hS (Or.inl (Set.ncard_pair hab)) (by simp)
    have hv_not_xab : v ∉ ({x, a, b} : Set V) := by simp [hvx, hva, hvb]
    have hnc_xab : ({x, a, b} : Set V).ncard = 3 := by
      rw [Set.ncard_insert_of_notMem (by simp [hxa, hxb]), Set.ncard_pair hab]
    have hdisj_xab : Disjoint D ({x, a, b} : Set V) := by
      rcases disjoint_or_subset_or_subset_of_isClosedSet hD hcl_xab with hd | hsub | hsub
      · exact hd
      · exact absurd (hsub hvD) hv_not_xab
      · have hle : ({x, a, b} : Set V).ncard ≤ D.ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
        have hDeq : D = ({x, a, b} : Set V) :=
          (Set.eq_of_subset_of_ncard_le hsub (by omega)).symm
        exact absurd (hDeq ▸ hvD) hv_not_xab
    have ha_notD : a ∉ D := fun ha ↦ hdisj_xab.notMem_of_mem_left ha (by simp)
    have hb_notD : b ∉ D := fun hb ↦ hdisj_xab.notMem_of_mem_left hb (by simp)
    rcases hD23 with hD2 | hD3
    · obtain ⟨u, w, huw, rfl⟩ := Set.ncard_eq_two.mp hD2
      have hua : u ≠ a := fun h ↦ ha_notD (by simp [h])
      have hub : u ≠ b := fun h ↦ hb_notD (by simp [h])
      have hwa : w ≠ a := fun h ↦ ha_notD (by simp [h])
      have hwb : w ≠ b := fun h ↦ hb_notD (by simp [h])
      have hmuw := (Ga.isClosedSet_pair_iff huw).mp hD
      rw [hmult_other u w hua hub hwa hwb huw] at hmuw
      exact hvG {u, w} ((G.isClosedSet_pair_iff huw).mpr hmuw) (Or.inl (Set.ncard_pair huw)) hvD
    · obtain ⟨u, w, z, huw, huz, hwz, rfl⟩ := Set.ncard_eq_three.mp hD3
      have hua : u ≠ a := fun h ↦ ha_notD (by simp [h])
      have hub : u ≠ b := fun h ↦ hb_notD (by simp [h])
      have hwa : w ≠ a := fun h ↦ ha_notD (by simp [h])
      have hwb : w ≠ b := fun h ↦ hb_notD (by simp [h])
      have hza : z ≠ a := fun h ↦ ha_notD (by simp [h])
      have hzb : z ≠ b := fun h ↦ hb_notD (by simp [h])
      have htr := (Ga.isClosedSet_triple_iff huw huz hwz).mp hD
      rw [hmult_other u w hua hub hwa hwb huw, hmult_other u z hua hub hza hzb huz,
        hmult_other w z hwa hwb hza hzb hwz] at htr
      have hnc3 : ({u, w, z} : Set V).ncard = 3 := by
        rw [Set.ncard_insert_of_notMem (by simp [huw, huz]), Set.ncard_pair hwz]
      exact hvG {u, w, z} ((G.isClosedSet_triple_iff huw huz hwz).mpr htr) (Or.inr hnc3) hvD

end UncoveredVertices

end TCM

end Papers.arxiv_2312_11446
