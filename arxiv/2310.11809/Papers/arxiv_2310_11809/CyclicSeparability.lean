module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ramesh Prasad Panda, "Characterizations of
   $p$-groups whose power graphs satisfy certain connectivity conditions", arXiv:2310.11809,
   https://arxiv.org/abs/2310.11809. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_11809.Defs

/-!
# Cyclic Separability of Power Graphs of Finite $p$-Groups

This module formalizes the characterization of finite $p$-groups whose power graphs (and enhanced
power graphs) are cyclically separable from Ramesh Prasad Panda, *"Characterizations of $p$-groups
whose power graphs satisfy certain connectivity conditions"* (`arXiv:2310.11809`), in Lean with
standard axioms:

1. **Difference-number sufficiency on arbitrary finite groups**: proves that for any finite group
   `G`, `3 ≤ differenceNumber G` implies `IsCyclicallySeparable (Group.powerGraph G)` by
   exhibiting triangles in each side of the symmetric difference `M ∆ N` of two maximal cyclic
   subgroups `M, N` attaining `3 ≤ subgroupDiffCard M N`.
2. **Maximal-cyclic-subgroup sufficiency on finite $p$-groups**: proves that for any prime `p` and
   finite `p`-group `G`, the structural maximal-cyclic-subgroup conditions imply
   `3 ≤ differenceNumber G`.
3. **Characterization of cyclically separable power graphs of finite $p$-groups**: proves the
   three-way equivalence (`List.TFAE` and pairwise `↔` theorems) between cyclic separability of
   `Group.powerGraph G`, the inequality `3 ≤ differenceNumber G`, and the maximal-cyclic-subgroup
   conditions for `p > 3`, `p = 3`, and `p = 2`.
4. **Enhanced power graph consequence**: transfers the cyclic separability characterization to
   `Group.enhancedPowerGraph G` for any finite `p`-group `G`.

## Main declarations

- `Papers.arxiv_2310_11809.isCyclicallySeparable_powerGraph_of_three_le_differenceNumber`
- `Papers.arxiv_2310_11809.three_le_differenceNumber_of_maxCyclic_conditions`
- `Papers.arxiv_2310_11809.maxCyclic_conditions_of_isCyclicallySeparable_powerGraph`
- `Papers.arxiv_2310_11809.isCyclicallySeparable_powerGraph_tfae`
- `Papers.arxiv_2310_11809.isCyclicallySeparable_powerGraph_iff_three_le_differenceNumber`
- `Papers.arxiv_2310_11809.isCyclicallySeparable_powerGraph_iff`
- `Papers.arxiv_2310_11809.isCyclicallySeparable_enhancedPowerGraph_tfae`
- `Papers.arxiv_2310_11809.isCyclicallySeparable_enhancedPowerGraph_iff_three_le_differenceNumber`
- `Papers.arxiv_2310_11809.isCyclicallySeparable_enhancedPowerGraph_iff`

## Source correspondence

- Section 2, `main.tex` lines 148–157 (Lemma 2.3 `\label{lemma1}`):
  `isCyclicallySeparable_powerGraph_of_three_le_differenceNumber`.
- Section 2, `main.tex` lines 170–193 (Lemma 2.4 `\label{lemma2}`):
  `three_le_differenceNumber_of_maxCyclic_conditions`.
- Section 1, `main.tex` lines 88–101, and Section 2, `main.tex` lines 197–246 (Theorem 1.1
  `\label{mainthm}`): `maxCyclic_conditions_of_isCyclicallySeparable_powerGraph`,
  `isCyclicallySeparable_powerGraph_tfae`,
  `isCyclicallySeparable_powerGraph_iff_three_le_differenceNumber`,
  `isCyclicallySeparable_powerGraph_iff`.
- Section 1, `main.tex` lines 114–116 (Remark 1.3, first part):
  `isCyclicallySeparable_enhancedPowerGraph_tfae`,
  `isCyclicallySeparable_enhancedPowerGraph_iff_three_le_differenceNumber`,
  `isCyclicallySeparable_enhancedPowerGraph_iff`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2310_11809

/-! ### 1. Sufficiency of `3 ≤ differenceNumber G` for Cyclic Separability -/

section DifferenceNumberSufficiency

private lemma exists_triangle_in_sdiff {G : Type*} [Group G] [Finite G] {M N : Subgroup G}
    (hM : M ∈ Group.maximalCyclicSubgroups G) (hN : N ∈ Group.maximalCyclicSubgroups G)
    (h3 : 3 ≤ ((M : Set G) \ N).ncard) (T : Set G) (hsub : (M : Set G) \ N ⊆ T) :
    ∃ x ∈ (M : Set G) \ N, ∃ hx : x ∈ T,
      ∃ c : ((Group.powerGraph G).induce T).Walk ⟨x, hx⟩ ⟨x, hx⟩, c.IsCycle := by
  have hMN : M ≠ N := by
    rintro rfl
    simp at h3
  obtain ⟨x, rfl⟩ :=
    M.isCyclic_iff_exists_zpowers_eq.mp (Group.mem_maximalCyclicSubgroups_iff.mp hM).isCyclic
  have hord4 : 4 ≤ orderOf x := by
    rw [ncard_sdiff_subgroup, Nat.card_zpowers] at h3
    have hpos : 0 < Nat.card ↥(Subgroup.zpowers x ⊓ N) := Nat.card_pos
    omega
  have hx_ne_inv : x ≠ x⁻¹ := by
    intro heq
    have hsq : x ^ 2 = 1 := by
      calc
        x ^ 2 = x * x := sq x
        _ = x * x⁻¹ := congrArg (x * ·) heq
        _ = 1 := mul_inv_cancel x
    have hle2 : orderOf x ≤ 2 := orderOf_le_of_pow_eq_one (by omega) hsq
    omega
  have hx_gen : x ∈ generatorSet x := self_mem_generatorSet x
  have hxinv_gen : x⁻¹ ∈ generatorSet x := by
    rw [mem_generatorSet_iff, Subgroup.zpowers_inv]
  have hgen_sub : generatorSet x ⊆ (Subgroup.zpowers x : Set G) \ N :=
    generatorSet_subset_sdiff_of_ne hM hN hMN
  have hx_mem : x ∈ (Subgroup.zpowers x : Set G) \ N := hgen_sub hx_gen
  have hxinv_mem : x⁻¹ ∈ (Subgroup.zpowers x : Set G) \ N := hgen_sub hxinv_gen
  have hpair_card : ({x, x⁻¹} : Set G).ncard = 2 := Set.ncard_pair hx_ne_inv
  have hsdiff_nonempty : (((Subgroup.zpowers x : Set G) \ N) \ {x, x⁻¹}).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hemp
    have hle := Set.ncard_le_ncard hemp (Set.toFinite _)
    omega
  obtain ⟨z, hz_mem, hz_not_pair⟩ := hsdiff_nonempty
  have hzx : z ≠ x := fun h ↦ hz_not_pair (by simp [h])
  have hzxinv : z ≠ x⁻¹ := fun h ↦ hz_not_pair (by simp [h])
  have hxT : x ∈ T := hsub hx_mem
  have hxinvT : x⁻¹ ∈ T := hsub hxinv_mem
  have hzT : z ∈ T := hsub hz_mem
  have hadj_xxinv : (Group.powerGraph G).Adj x x⁻¹ :=
    Group.powerGraph_adj.mpr ⟨hx_ne_inv, Or.inr (inv_mem (Subgroup.mem_zpowers x))⟩
  have hadj_xinvz : (Group.powerGraph G).Adj x⁻¹ z := by
    refine Group.powerGraph_adj.mpr ⟨hzxinv.symm, Or.inr ?_⟩
    rw [Subgroup.zpowers_inv]
    exact hz_mem.1
  have hadj_zx : (Group.powerGraph G).Adj z x :=
    Group.powerGraph_adj.mpr ⟨hzx, Or.inl hz_mem.1⟩
  obtain ⟨c, hc⟩ :=
    exists_isCycle_induce_of_triangle hxT hxinvT hzT hadj_xxinv hadj_xinvz hadj_zx
  exact ⟨x, hx_mem, hxT, c, hc⟩

private lemma not_reachable_induce_of_subset_union {G : Type*} [Group G] {M N : Subgroup G}
    {U : Set G} (hU : U ⊆ ((M : Set G) \ N) ∪ ((N : Set G) \ M)) {u v : ↑U}
    (hu : u.1 ∈ (M : Set G) \ N) (hv : v.1 ∈ (N : Set G) \ M) :
    ¬ ((Group.powerGraph G).induce U).Reachable u v := by
  rintro ⟨p⟩
  induction p with
  | nil => exact hu.2 hv.1
  | @cons a b c hadj rest ih =>
    rcases hU b.2 with hbM | hbN
    · exact ih hbM hv
    · exact not_powerGraph_adj_of_mem_sdiff hu hbN hadj

/-- For any finite group `G`, if `3 ≤ differenceNumber G`, then `Group.powerGraph G` is cyclically
separable. -/
theorem isCyclicallySeparable_powerGraph_of_three_le_differenceNumber
    {G : Type*} [Group G] [Finite G] (h : 3 ≤ differenceNumber G) :
    IsCyclicallySeparable (Group.powerGraph G) := by
  obtain ⟨M, hM, N, hN, h3⟩ := le_differenceNumber_iff.mp h
  rw [subgroupDiffCard_def, le_min_iff] at h3
  obtain ⟨h3M, h3N⟩ := h3
  let T : Set G := ((M : Set G) \ N) ∪ ((N : Set G) \ M)
  let S : Set G := Tᶜ
  have hSc : Sᶜ = T := compl_compl T
  rw [isCyclicallySeparable_iff]
  refine ⟨S, ?_⟩
  rw [isCyclicVertexCutset_iff_exists_cycles]
  obtain ⟨x₁, hx₁M, hx₁S, c₁, hc₁⟩ :=
    exists_triangle_in_sdiff hM hN h3M Sᶜ (hSc ▸ Set.subset_union_left)
  obtain ⟨x₂, hx₂N, hx₂S, c₂, hc₂⟩ :=
    exists_triangle_in_sdiff hN hM h3N Sᶜ (hSc ▸ Set.subset_union_right)
  exact ⟨⟨x₁, hx₁S⟩, ⟨x₂, hx₂S⟩,
    not_reachable_induce_of_subset_union hSc.le hx₁M hx₂N, ⟨c₁, hc₁⟩, ⟨c₂, hc₂⟩⟩

end DifferenceNumberSufficiency

/-! ### 2. Sufficiency of Maximal-Cyclic-Subgroup Conditions on Finite $p$-Groups -/

section MaxCyclicSufficiency

private lemma card_subgroup_eq_pow {G : Type*} [Group G] [Finite G] {p : ℕ} (hp : p.Prime)
    (hG : IsPGroup p G) (H : Subgroup G) :
    ∃ a : ℕ, Nat.card H = p ^ a := by
  have : Fact p.Prime := ⟨hp⟩
  exact IsPGroup.iff_card.mp (hG.to_subgroup H)

private lemma one_lt_card_of_mem_maximalCyclicSubgroups {G : Type*} [Group G] [Finite G]
    [Nontrivial G] {M : Subgroup G} (hM : M ∈ Group.maximalCyclicSubgroups G) :
    1 < Nat.card M := by
  by_contra! hle1
  have hpos : 0 < Nat.card M := Nat.card_pos
  have h1 : Nat.card M = 1 := by omega
  have hbot : M = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    have hsub : Subsingleton M := (Nat.card_eq_one_iff_unique.mp h1).1
    exact Subgroup.mem_bot.mpr
      (congrArg Subtype.val (@Subsingleton.elim M hsub ⟨x, hx⟩ ⟨1, M.one_mem⟩))
  exact Group.not_isMaximalCyclicSubgroup_bot
    (hbot ▸ Group.mem_maximalCyclicSubgroups_iff.mp hM)

private lemma two_le_exp_of_two_lt_two_pow {a : ℕ} (h : 2 < 2 ^ a) : 2 ≤ a := by
  by_contra! ha1
  interval_cases a <;> norm_num at h

private lemma three_le_exp_of_four_lt_two_pow {a : ℕ} (h : 4 < 2 ^ a) : 3 ≤ a := by
  by_contra! ha2
  interval_cases a <;> norm_num at h

private lemma four_le_ncard_sdiff_of_prime_pow {G : Type*} [Group G] [Finite G] {p : ℕ}
    (hp : p.Prime) (hG : IsPGroup p G) {M N : Subgroup G}
    (hM : M ∈ Group.maximalCyclicSubgroups G) (hN : N ∈ Group.maximalCyclicSubgroups G)
    (hne : M ≠ N) (hbound : (3 < p ∧ 1 < Nat.card M) ∨ (p = 3 ∧ 3 < Nat.card M) ∨
      (p = 2 ∧ 4 < Nat.card M)) :
    4 ≤ ((M : Set G) \ N).ncard := by
  obtain ⟨a, ha⟩ := card_subgroup_eq_pow hp hG M
  obtain ⟨b, hb⟩ := card_subgroup_eq_pow hp hG (M ⊓ N)
  have hba : b < a := by
    by_contra! hab
    have hcard_le : (M : Set G).ncard ≤ ((M ⊓ N : Subgroup G) : Set G).ncard := by
      rw [← Nat.card_coe_set_eq (M : Set G), ← Nat.card_coe_set_eq ((M ⊓ N : Subgroup G) : Set G)]
      change Nat.card M ≤ Nat.card ↥(M ⊓ N)
      rw [ha, hb]
      exact Nat.pow_le_pow_right hp.pos hab
    have heq : (M ⊓ N : Subgroup G) = M := SetLike.coe_injective
      (Set.eq_of_subset_of_ncard_le (show ((M ⊓ N : Subgroup G) : Set G) ⊆ M from inf_le_left)
        hcard_le (Set.toFinite _))
    have hML : M ≤ N := heq ▸ inf_le_right
    exact hne ((Group.mem_maximalCyclicSubgroups_iff.mp hM).eq_of_le
      (Group.mem_maximalCyclicSubgroups_iff.mp hN).isCyclic hML)
  have hb_le : p ^ b ≤ p ^ (a - 1) := Nat.pow_le_pow_right hp.pos (by omega)
  have hpow_split : p ^ a = p ^ (a - 1) * p := by
    conv_lhs => rw [show a = (a - 1) + 1 by omega, pow_succ]
  rw [ncard_sdiff_subgroup, ha, hb]
  rcases hbound with ⟨hp3, _⟩ | ⟨rfl, hM3⟩ | ⟨rfl, hM4⟩
  · have hp5 : 5 ≤ p := by
      by_cases hp4 : p = 4
      · exfalso
        have hnot4 : ¬ Nat.Prime 4 := by decide
        exact hnot4 (hp4 ▸ hp)
      · omega
    have hpow1 : 1 ≤ p ^ (a - 1) := Nat.one_le_pow _ _ hp.pos
    have h5 : p ^ (a - 1) + 4 ≤ p ^ (a - 1) * p := by
      calc
        p ^ (a - 1) + 4 ≤ p ^ (a - 1) + 4 * p ^ (a - 1) := by omega
        _ = p ^ (a - 1) * 5 := by ring
        _ ≤ p ^ (a - 1) * p := Nat.mul_le_mul_left _ hp5
    omega
  · have ha2 : 2 ≤ a := by
      by_contra! ha1
      have ha_eq : a = 1 := by omega
      rw [ha_eq, pow_one] at ha
      omega
    have hpow3 : 3 ≤ 3 ^ (a - 1) := by
      calc
        3 = 3 ^ 1 := (pow_one 3).symm
        _ ≤ 3 ^ (a - 1) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  · have ha3 : 3 ≤ a := three_le_exp_of_four_lt_two_pow (ha ▸ hM4)
    have hpow4 : 4 ≤ 2 ^ (a - 1) := by
      calc
        4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ (a - 1) := Nat.pow_le_pow_right (by omega) (by omega)
    omega

/-- For any prime `p` and finite `p`-group `G`, the structural maximal-cyclic-subgroup conditions
imply `3 ≤ differenceNumber G`. -/
theorem three_le_differenceNumber_of_maxCyclic_conditions
    {G : Type*} [Group G] [Finite G] {p : ℕ} (hp : p.Prime) (hG : IsPGroup p G)
    (hcond :
      (3 < p ∧ ¬ IsCyclic G) ∨
      (p = 3 ∧ ∃ M ∈ Group.maximalCyclicSubgroups G,
        ∃ N ∈ Group.maximalCyclicSubgroups G, M ≠ N ∧ 3 < Nat.card M ∧ 3 < Nat.card N) ∨
      (p = 2 ∧
        ((∃ M ∈ Group.maximalCyclicSubgroups G,
            ∃ N ∈ Group.maximalCyclicSubgroups G, M ≠ N ∧ 4 < Nat.card M ∧ 4 < Nat.card N) ∨
         (∃ M ∈ Group.maximalCyclicSubgroups G,
            ∃ N ∈ Group.maximalCyclicSubgroups G,
              M ⊓ N = ⊥ ∧ 2 < Nat.card M ∧ 2 < Nat.card N)))) :
    3 ≤ differenceNumber G := by
  rw [le_differenceNumber_iff]
  rcases hcond with ⟨hp3, hncyc⟩ | ⟨hp3, M, hM, N, hN, hne, hM3, hN3⟩ |
    ⟨hp2, ⟨M, hM, N, hN, hne, hM4, hN4⟩ | ⟨M, hM, N, hN, hinf, hM2, hN2⟩⟩
  · obtain ⟨M, hM, N, hN, h1⟩ := le_differenceNumber_iff.mp (one_le_differenceNumber_iff.mpr hncyc)
    have hne : M ≠ N := by
      rintro rfl
      rw [subgroupDiffCard_self] at h1
      omega
    have hnt : Nontrivial G := by
      by_contra hsub
      rw [not_nontrivial_iff_subsingleton] at hsub
      exact hncyc isCyclic_of_subsingleton
    have hM1 := one_lt_card_of_mem_maximalCyclicSubgroups hM
    have hN1 := one_lt_card_of_mem_maximalCyclicSubgroups hN
    have h4M := four_le_ncard_sdiff_of_prime_pow hp hG hM hN hne (Or.inl ⟨hp3, hM1⟩)
    have h4N := four_le_ncard_sdiff_of_prime_pow hp hG hN hM hne.symm (Or.inl ⟨hp3, hN1⟩)
    exact ⟨M, hM, N, hN, by rw [subgroupDiffCard_def, le_min_iff]; omega⟩
  · have h4M := four_le_ncard_sdiff_of_prime_pow hp hG hM hN hne (Or.inr (Or.inl ⟨hp3, hM3⟩))
    have h4N := four_le_ncard_sdiff_of_prime_pow hp hG hN hM hne.symm (Or.inr (Or.inl ⟨hp3, hN3⟩))
    exact ⟨M, hM, N, hN, by rw [subgroupDiffCard_def, le_min_iff]; omega⟩
  · have h4M := four_le_ncard_sdiff_of_prime_pow hp hG hM hN hne (Or.inr (Or.inr ⟨hp2, hM4⟩))
    have h4N := four_le_ncard_sdiff_of_prime_pow hp hG hN hM hne.symm (Or.inr (Or.inr ⟨hp2, hN4⟩))
    exact ⟨M, hM, N, hN, by rw [subgroupDiffCard_def, le_min_iff]; omega⟩
  · subst hp2
    obtain ⟨a, ha⟩ := card_subgroup_eq_pow hp hG M
    obtain ⟨b, hb⟩ := card_subgroup_eq_pow hp hG N
    have hM4 : 4 ≤ Nat.card M := by
      have ha2 : 2 ≤ a := two_le_exp_of_two_lt_two_pow (ha ▸ hM2)
      calc
        4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ a := Nat.pow_le_pow_right (by omega) ha2
        _ = Nat.card M := ha.symm
    have hN4 : 4 ≤ Nat.card N := by
      have hb2 : 2 ≤ b := two_le_exp_of_two_lt_two_pow (hb ▸ hN2)
      calc
        4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ b := Nat.pow_le_pow_right (by omega) hb2
        _ = Nat.card N := hb.symm
    have hinf_symm : N ⊓ M = ⊥ := inf_comm N M ▸ hinf
    refine ⟨M, hM, N, hN, ?_⟩
    rw [subgroupDiffCard_def, le_min_iff, ncard_sdiff_subgroup, ncard_sdiff_subgroup, hinf,
      hinf_symm, Subgroup.card_bot]
    omega

end MaxCyclicSufficiency

/-! ### 3. Necessity on Finite $p$-Groups and Main Characterization -/

section MainCharacterization

private lemma isClique_powerGraph_of_isCyclic_isPGroup {G : Type*} [Group G] {p : ℕ}
    (hp : p.Prime) (hG : IsPGroup p G) {M : Subgroup G} (hM : IsCyclic M) :
    (Group.powerGraph G).IsClique (M : Set G) := by
  rw [← Group.enhancedPowerGraph_eq_powerGraph_of_isPGroup hp hG]
  exact Group.isClique_enhancedPowerGraph_of_isCyclic hM

private lemma eq_connectedComponent_of_mem_clique {G : Type*} [Group G] {p : ℕ}
    (hp : p.Prime) (hG : IsPGroup p G) {S : Set G} {M : Subgroup G} (hM : IsCyclic M)
    {C₁ C₂ : ((Group.powerGraph G).induce Sᶜ).ConnectedComponent}
    {u₁ u₂ : ↑(Sᶜ : Set G)} (hu₁C : u₁ ∈ C₁) (hu₂C : u₂ ∈ C₂)
    (hu₁M : u₁.1 ∈ M) (hu₂M : u₂.1 ∈ M) :
    C₁ = C₂ := by
  have heq₁ : ((Group.powerGraph G).induce Sᶜ).connectedComponentMk u₁ = C₁ := hu₁C
  have heq₂ : ((Group.powerGraph G).induce Sᶜ).connectedComponentMk u₂ = C₂ := hu₂C
  rw [← heq₁, ← heq₂]
  by_cases huv : u₁ = u₂
  · rw [huv]
  · refine SimpleGraph.ConnectedComponent.sound (SimpleGraph.Adj.reachable ?_)
    exact isClique_powerGraph_of_isCyclic_isPGroup hp hG hM hu₁M hu₂M
      (Subtype.coe_ne_coe.mpr huv)

private lemma mem_maxCyclic_of_adj_generator {G : Type*} [Group G] [Finite G] {M : Subgroup G}
    (hM : M ∈ Group.maximalCyclicSubgroups G) {u v : G}
    (hgen : orderOf u = Nat.card M) (huM : u ∈ M) (hadj : (Group.powerGraph G).Adj u v) :
    v ∈ M := by
  have hsub : (Subgroup.zpowers u : Set G) ⊆ M := Subgroup.zpowers_le.mpr huM
  have hcard : (M : Set G).ncard ≤ (Subgroup.zpowers u : Set G).ncard := by
    rw [← Nat.card_coe_set_eq (M : Set G), ← Nat.card_coe_set_eq (Subgroup.zpowers u : Set G)]
    change Nat.card M ≤ Nat.card (Subgroup.zpowers u)
    rw [Nat.card_zpowers, hgen]
  have hzpow : Subgroup.zpowers u = M :=
    SetLike.coe_injective (Set.eq_of_subset_of_ncard_le hsub hcard (Set.toFinite _))
  have hmax : Group.IsMaximalCyclicSubgroup (Subgroup.zpowers u) :=
    hzpow.symm ▸ Group.mem_maximalCyclicSubgroups_iff.mp hM
  rw [← hzpow]
  exact Group.mem_zpowers_of_isMaximalCyclicSubgroup_of_enhancedPowerGraph_adj hmax
    (Group.powerGraph_le_enhancedPowerGraph G hadj)

private lemma reachable_confined_to_generators {G : Type*} [Group G] [Finite G]
    {M : Subgroup G} (hM : M ∈ Group.maximalCyclicSubgroups G) {S K : Set G}
    (hKS : K ⊆ S) (hgen : ∀ w ∈ (M : Set G) \ K, orderOf w = Nat.card M)
    {u v : ↑(Sᶜ : Set G)} (huM : u.1 ∈ M)
    (hr : ((Group.powerGraph G).induce Sᶜ).Reachable u v) :
    v.1 ∈ (M : Set G) \ K := by
  obtain ⟨q⟩ := hr
  induction q with
  | @nil a => exact ⟨huM, fun haK ↦ a.2 (hKS haK)⟩
  | @cons a b c hadj rest ih =>
    have haMK : a.1 ∈ (M : Set G) \ K := ⟨huM, fun haK ↦ a.2 (hKS haK)⟩
    have hbM : b.1 ∈ M := mem_maxCyclic_of_adj_generator hM (hgen a.1 haMK) huM hadj
    exact ih hbM

private lemma not_mem_confined_maxCyclic_of_not_isAcyclic {G : Type*} [Group G] [Finite G]
    {M : Subgroup G} (hM : M ∈ Group.maximalCyclicSubgroups G) {S K : Set G}
    (hKS : K ⊆ S) (hgen : ∀ w ∈ (M : Set G) \ K, orderOf w = Nat.card M)
    (hcard_le : ((M : Set G) \ K).ncard ≤ 2)
    {C : ((Group.powerGraph G).induce Sᶜ).ConnectedComponent}
    (hC : ¬ C.toSimpleGraph.IsAcyclic) {u : ↑(Sᶜ : Set G)} (huC : u ∈ C) :
    u.1 ∉ M := by
  intro huM
  have h3 : 3 ≤ C.supp.ncard := three_le_ncard_supp_of_not_isAcyclic hC
  have himg_sub : Subtype.val '' C.supp ⊆ (M : Set G) \ K := by
    rintro w ⟨v, hvC, rfl⟩
    have heq_u : ((Group.powerGraph G).induce Sᶜ).connectedComponentMk u = C := huC
    have heq_v : ((Group.powerGraph G).induce Sᶜ).connectedComponentMk v = C := hvC
    have hr : ((Group.powerGraph G).induce Sᶜ).Reachable u v :=
      SimpleGraph.ConnectedComponent.exact (heq_u.trans heq_v.symm)
    exact reachable_confined_to_generators hM hKS hgen huM hr
  have hC_le : C.supp.ncard ≤ 2 := by
    calc
      C.supp.ncard = (Subtype.val '' C.supp).ncard :=
        (Set.ncard_image_of_injective C.supp Subtype.val_injective).symm
      _ ≤ ((M : Set G) \ K).ncard := Set.ncard_le_ncard himg_sub (Set.toFinite _)
      _ ≤ 2 := hcard_le
  omega

private lemma exists_maxCyclic_gt_prime_of_mem_cyclic_component {G : Type*} [Group G] [Finite G]
    {p : ℕ} (hp : p.Prime) (hG : IsPGroup p G) (hp_le : p ≤ 3) {S : Set G}
    (h1S : (1 : G) ∈ S) {C : ((Group.powerGraph G).induce Sᶜ).ConnectedComponent}
    (hC : ¬ C.toSimpleGraph.IsAcyclic) {u : ↑(Sᶜ : Set G)} (huC : u ∈ C) :
    ∃ M ∈ Group.maximalCyclicSubgroups G, p < Nat.card M ∧ u.1 ∈ M := by
  obtain ⟨z, hz_max, hu_mem⟩ := Group.exists_isMaximalCyclicSubgroup_mem_zpowers u.1
  let M : Subgroup G := Subgroup.zpowers z
  have hM : M ∈ Group.maximalCyclicSubgroups G := Group.mem_maximalCyclicSubgroups_iff.mpr hz_max
  obtain ⟨a, ha⟩ := card_subgroup_eq_pow hp hG M
  have hu_ne_one : u.1 ≠ 1 := fun h1 ↦ u.2 (h1 ▸ h1S)
  have ha_pos : 1 ≤ a := by
    by_contra! ha0
    have ha_eq : a = 0 := by omega
    rw [ha_eq, pow_zero] at ha
    have hsub : Subsingleton M := (Nat.card_eq_one_iff_unique.mp ha).1
    exact hu_ne_one (congrArg Subtype.val (@Subsingleton.elim M hsub ⟨u.1, hu_mem⟩ ⟨1, M.one_mem⟩))
  by_cases ha1 : a = 1
  · exfalso
    rw [ha1, pow_one] at ha
    have hKS : ({(1 : G)} : Set G) ⊆ S := Set.singleton_subset_iff.mpr h1S
    have hKM : ({(1 : G)} : Set G) ⊆ M := Set.singleton_subset_iff.mpr M.one_mem
    have hgen : ∀ w ∈ (M : Set G) \ {1}, orderOf w = Nat.card M := by
      intro w ⟨hwM, hw1⟩
      have hdvd : orderOf w ∣ p := by
        let wM : M := ⟨w, hwM⟩
        have hdvdM : orderOf wM ∣ Nat.card M := orderOf_dvd_natCard wM
        rwa [← Subgroup.orderOf_coe wM, ha] at hdvdM
      rcases hp.eq_one_or_self_of_dvd _ hdvd with h1 | hp_eq
      · exact (hw1 (Set.mem_singleton_iff.mpr (orderOf_eq_one_iff.mp h1))).elim
      · exact hp_eq.trans ha.symm
    have hcard_le : ((M : Set G) \ {1}).ncard ≤ 2 := by
      rw [Set.ncard_sdiff hKM (Set.toFinite _), ← Nat.card_coe_set_eq (M : Set G)]
      change Nat.card M - ({(1 : G)} : Set G).ncard ≤ 2
      rw [ha, Set.ncard_singleton]
      omega
    exact not_mem_confined_maxCyclic_of_not_isAcyclic hM hKS hgen hcard_le hC huC hu_mem
  · refine ⟨M, hM, ?_, hu_mem⟩
    have ha2 : 2 ≤ a := by omega
    calc
      p = p ^ 1 := (pow_one p).symm
      _ < p ^ a := Nat.pow_lt_pow_right hp.one_lt ha2
      _ = Nat.card M := ha.symm

private lemma unique_involution_in_cyclic_two_group {G : Type*} [Group G] [Finite G]
    (hG : IsPGroup 2 G) {M : Subgroup G} (hM : IsCyclic M) (hM2 : 2 < Nat.card M) :
    ∃ x ∈ M, orderOf x = 2 ∧ ∀ y ∈ M, orderOf y = 2 → y = x := by
  obtain ⟨z, rfl⟩ := M.isCyclic_iff_exists_zpowers_eq.mp hM
  obtain ⟨a, ha⟩ := card_subgroup_eq_pow Nat.prime_two hG (Subgroup.zpowers z)
  have ha2 : 2 ≤ a := two_le_exp_of_two_lt_two_pow (ha ▸ hM2)
  have hord_z : orderOf z = 2 ^ a := (Nat.card_zpowers z).symm.trans ha
  let x : G := z ^ (2 ^ (a - 1))
  have hx_mem : x ∈ Subgroup.zpowers z := Subgroup.npow_mem_zpowers z (2 ^ (a - 1))
  have hx_sq : x ^ 2 = 1 := by
    dsimp only [x]
    rw [← pow_mul, show 2 ^ (a - 1) * 2 = 2 ^ a by
      conv_rhs => rw [show a = (a - 1) + 1 by omega, pow_succ], ← hord_z, pow_orderOf_eq_one]
  have hx_ne_one : x ≠ 1 := by
    intro hx1
    have hle := orderOf_le_of_pow_eq_one (Nat.pow_pos (by omega)) hx1
    have hlt : 2 ^ (a - 1) < 2 ^ a := Nat.pow_lt_pow_right (by omega) (by omega)
    omega
  have hx_ord : orderOf x = 2 := orderOf_eq_prime hx_sq hx_ne_one
  refine ⟨x, hx_mem, hx_ord, ?_⟩
  intro y hyM hy_ord
  let M₀ := Subgroup.zpowers z
  let xM : M₀ := ⟨x, hx_mem⟩
  let yM : M₀ := ⟨y, hyM⟩
  have hxM_ord : orderOf xM = 2 := (Subgroup.orderOf_coe xM).symm.trans hx_ord
  have hyM_ord : orderOf yM = 2 := (Subgroup.orderOf_coe yM).symm.trans hy_ord
  have hle_xy : Subgroup.zpowers yM ≤ Subgroup.zpowers xM := by
    rw [IsCyclic.subgroup_le_iff_card_dvd, Nat.card_zpowers, Nat.card_zpowers, hyM_ord, hxM_ord]
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (hle_xy (Subgroup.mem_zpowers yM))
  have hval : x ^ k = y := congrArg Subtype.val hk
  rw [← zpow_mod_orderOf x k, hx_ord] at hval
  have h0 : 0 ≤ k % (2 : ℤ) := Int.emod_nonneg k (by norm_num)
  have hlt2 : k % (2 : ℤ) < 2 := Int.emod_lt_of_pos k (by norm_num)
  have hcases : k % (2 : ℤ) = 0 ∨ k % (2 : ℤ) = 1 := by omega
  rcases hcases with hk0 | hk1
  · exfalso
    rw [show k % ((2 : ℕ) : ℤ) = 0 from hk0, zpow_zero] at hval
    rw [← hval, orderOf_one] at hy_ord
    omega
  · rw [show k % ((2 : ℕ) : ℤ) = 1 from hk1, zpow_one] at hval
    exact hval.symm

/-- For any prime `p` and finite `p`-group `G`, if `Group.powerGraph G` is cyclically separable,
then `G` satisfies the corresponding structural maximal-cyclic-subgroup condition. -/
theorem maxCyclic_conditions_of_isCyclicallySeparable_powerGraph
    {G : Type*} [Group G] [Finite G] {p : ℕ} (hp : p.Prime) (hG : IsPGroup p G)
    (hsep : IsCyclicallySeparable (Group.powerGraph G)) :
    (3 < p ∧ ¬ IsCyclic G) ∨
    (p = 3 ∧ ∃ M ∈ Group.maximalCyclicSubgroups G,
      ∃ N ∈ Group.maximalCyclicSubgroups G, M ≠ N ∧ 3 < Nat.card M ∧ 3 < Nat.card N) ∨
    (p = 2 ∧
      ((∃ M ∈ Group.maximalCyclicSubgroups G,
          ∃ N ∈ Group.maximalCyclicSubgroups G, M ≠ N ∧ 4 < Nat.card M ∧ 4 < Nat.card N) ∨
       (∃ M ∈ Group.maximalCyclicSubgroups G,
          ∃ N ∈ Group.maximalCyclicSubgroups G,
            M ⊓ N = ⊥ ∧ 2 < Nat.card M ∧ 2 < Nat.card N))) := by
  have hntop : Group.powerGraph G ≠ ⊤ := fun htop ↦
    not_isCyclicallySeparable_top (htop ▸ hsep)
  have hncyc : ¬ IsCyclic G := fun hcyc ↦ hntop <| by
    have : Fact p.Prime := ⟨hp⟩
    obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp hG
    exact powerGraph_eq_top_iff_isCyclic_and_card_eq_prime_pow.mpr ⟨hcyc, p, k, hp, hk⟩
  have hp_cases : p = 2 ∨ p = 3 ∨ 3 < p := by
    have h2 : 2 ≤ p := hp.two_le
    omega
  rcases hp_cases with rfl | rfl | hp3
  · -- Case `p = 2`
    right; right; refine ⟨rfl, ?_⟩
    obtain ⟨S, hS⟩ := isCyclicallySeparable_iff.mp hsep
    have h1S : (1 : G) ∈ S := one_mem_of_isCyclicVertexCutset_powerGraph hS
    obtain ⟨C₁, C₂, hCne, hC₁, hC₂⟩ := isCyclicVertexCutset_iff_exists_components.mp hS
    obtain ⟨u₁, hu₁⟩ := C₁.nonempty_supp
    obtain ⟨u₂, hu₂⟩ := C₂.nonempty_supp
    rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hu₁ hu₂
    obtain ⟨N₁, hN₁, hN₁2, hu₁N₁⟩ :=
      exists_maxCyclic_gt_prime_of_mem_cyclic_component hp hG (by omega) h1S hC₁ hu₁
    obtain ⟨N₂, hN₂, hN₂2, hu₂N₂⟩ :=
      exists_maxCyclic_gt_prime_of_mem_cyclic_component hp hG (by omega) h1S hC₂ hu₂
    by_contra! hnot
    obtain ⟨hno_gt4, hno_bot⟩ := hnot
    have hex_M₁ : ∃ M₁ ∈ Group.maximalCyclicSubgroups G, 2 < Nat.card M₁ ∧
        ∀ M ∈ Group.maximalCyclicSubgroups G, 4 < Nat.card M → M = M₁ := by
      by_cases hex4 : ∃ M₀ ∈ Group.maximalCyclicSubgroups G, 4 < Nat.card M₀
      · obtain ⟨M₀, hM₀, hM₀4⟩ := hex4
        refine ⟨M₀, hM₀, by omega, fun M hM hM4 ↦ ?_⟩
        by_contra hne
        have hle4 := hno_gt4 M hM M₀ hM₀ hne hM4
        omega
      · push Not at hex4
        exact ⟨N₁, hN₁, hN₁2, fun M hM hM4 ↦ absurd hM4 (not_lt_of_ge (hex4 M hM))⟩
    obtain ⟨M₁, hM₁, hM₁2, hM₁_unique⟩ := hex_M₁
    obtain ⟨x, hxM₁, hx_ord, hx_uniq⟩ := unique_involution_in_cyclic_two_group hG
      (Group.mem_maximalCyclicSubgroups_iff.mp hM₁).isCyclic hM₁2
    have hx_mem_all : ∀ M ∈ Group.maximalCyclicSubgroups G, 2 < Nat.card M → x ∈ M := by
      intro M hM hM2
      have hinf_ne : M₁ ⊓ M ≠ ⊥ := fun hbot ↦ not_lt_of_ge (hno_bot M₁ hM₁ M hM hbot hM₁2) hM2
      have hnt_inf : Nontrivial ↥(M₁ ⊓ M) :=
        Subgroup.bot_or_nontrivial (M₁ ⊓ M) |>.resolve_left hinf_ne
      obtain ⟨a, ha⟩ := card_subgroup_eq_pow hp hG (M₁ ⊓ M)
      have ha_pos : 1 ≤ a := by
        have hgt1 : 1 < Nat.card ↥(M₁ ⊓ M) := Finite.one_lt_card
        by_contra! ha0
        have ha_eq : a = 0 := by omega
        rw [ha_eq, pow_zero] at ha; omega
      have hdvd2 : 2 ∣ Nat.card ↥(M₁ ⊓ M) := by
        rw [ha]
        exact dvd_pow_self 2 (by omega)
      have : Fact (Nat.Prime 2) := ⟨hp⟩
      obtain ⟨y₀, hy₀_ord⟩ := exists_prime_orderOf_dvd_card' (G := ↥(M₁ ⊓ M)) 2 hdvd2
      have hy_ord : orderOf (y₀ : G) = 2 := (Subgroup.orderOf_coe y₀).trans hy₀_ord
      have hy_eq_x : (y₀ : G) = x := hx_uniq y₀.1 y₀.2.1 hy_ord
      exact hy_eq_x ▸ y₀.2.2
    by_cases hxS : x ∈ S
    · -- Subcase `x ∈ S`: every `M` of order `4` has `(M \ {1, x}).ncard ≤ 2` and consists of
      -- generators, so both `u₁` and `u₂` must lie in a subgroup of order `> 4`, hence `M₁`.
      have hcard_gt4 : ∀ {C : ((Group.powerGraph G).induce Sᶜ).ConnectedComponent}
          (hC : ¬ C.toSimpleGraph.IsAcyclic) {u : ↑(Sᶜ : Set G)} (huC : u ∈ C)
          {M : Subgroup G} (hM : M ∈ Group.maximalCyclicSubgroups G)
          (hM2 : 2 < Nat.card M) (huM : u.1 ∈ M), 4 < Nat.card M := by
        intro C hC u huC M hM hM2 huM
        obtain ⟨a, ha⟩ := card_subgroup_eq_pow hp hG M
        have ha2 : 2 ≤ a := two_le_exp_of_two_lt_two_pow (ha ▸ hM2)
        by_cases ha_eq2 : a = 2
        · exfalso
          have hM4 : Nat.card M = 4 := by rw [ha, ha_eq2]; norm_num
          have hxM : x ∈ M := hx_mem_all M hM hM2
          have hx_ne_one : x ≠ 1 := by
            rintro rfl; rw [orderOf_one] at hx_ord; omega
          let K : Set G := {(1 : G), x}
          have hKS : K ⊆ S := Set.pair_subset h1S hxS
          have hKM : K ⊆ M := Set.pair_subset M.one_mem hxM
          have hgen : ∀ w ∈ (M : Set G) \ K, orderOf w = Nat.card M := by
            intro w ⟨hwM, hwK⟩
            have hdvd : orderOf w ∣ 4 := by
              let wM : M := ⟨w, hwM⟩
              have hdvdM : orderOf wM ∣ Nat.card M := orderOf_dvd_natCard wM
              rwa [← Subgroup.orderOf_coe wM, hM4] at hdvdM
            have hw_pos : 0 < orderOf w := orderOf_pos w
            have hw_le : orderOf w ≤ 4 := Nat.le_of_dvd (by omega) hdvd
            interval_cases hord_w : orderOf w
            · exfalso; exact hwK (by simp [K, orderOf_eq_one_iff.mp hord_w])
            · exfalso
              obtain ⟨x', -, hx'_ord, hx'_uniq⟩ := unique_involution_in_cyclic_two_group hG
                (Group.mem_maximalCyclicSubgroups_iff.mp hM).isCyclic hM2
              have hx_eq : x = x' := hx'_uniq x hxM hx_ord
              have hw_eq : w = x' := hx'_uniq w hwM hord_w
              exact hwK (by simp [K, hw_eq.trans hx_eq.symm])
            · omega
            · exact hM4.symm
          have hcard_le : ((M : Set G) \ K).ncard ≤ 2 := by
            rw [Set.ncard_sdiff hKM (Set.toFinite _), ← Nat.card_coe_set_eq (M : Set G)]
            change Nat.card M - K.ncard ≤ 2
            rw [hM4, Set.ncard_pair hx_ne_one.symm]
          exact not_mem_confined_maxCyclic_of_not_isAcyclic hM hKS hgen hcard_le hC huC huM
        · have ha3 : 3 ≤ a := by omega
          calc
            4 < 2 ^ 3 := by norm_num
            _ ≤ 2 ^ a := Nat.pow_le_pow_right (by omega) ha3
            _ = Nat.card M := ha.symm
      have hN₁_eq : N₁ = M₁ := hM₁_unique N₁ hN₁ (hcard_gt4 hC₁ hu₁ hN₁ hN₁2 hu₁N₁)
      have hN₂_eq : N₂ = M₁ := hM₁_unique N₂ hN₂ (hcard_gt4 hC₂ hu₂ hN₂ hN₂2 hu₂N₂)
      have hu₁M₁ : u₁.1 ∈ M₁ := hN₁_eq ▸ hu₁N₁
      have hu₂M₁ : u₂.1 ∈ M₁ := hN₂_eq ▸ hu₂N₂
      exact hCne (eq_connectedComponent_of_mem_clique hp hG
        (Group.mem_maximalCyclicSubgroups_iff.mp hM₁).isCyclic hu₁ hu₂ hu₁M₁ hu₂M₁)
    · -- Subcase `x ∉ S`: `⟨x, hxS⟩` lies in `N₁ \ S` and `N₂ \ S`, connecting `C₁` and `C₂`.
      let vx : ↑(Sᶜ : Set G) := ⟨x, hxS⟩
      let Cₓ := ((Group.powerGraph G).induce Sᶜ).connectedComponentMk vx
      have hxN₁ : x ∈ N₁ := hx_mem_all N₁ hN₁ hN₁2
      have hxN₂ : x ∈ N₂ := hx_mem_all N₂ hN₂ hN₂2
      have hC₁x : C₁ = Cₓ := eq_connectedComponent_of_mem_clique hp hG
        (Group.mem_maximalCyclicSubgroups_iff.mp hN₁).isCyclic hu₁ rfl hu₁N₁ hxN₁
      have hC₂x : C₂ = Cₓ := eq_connectedComponent_of_mem_clique hp hG
        (Group.mem_maximalCyclicSubgroups_iff.mp hN₂).isCyclic hu₂ rfl hu₂N₂ hxN₂
      exact hCne (hC₁x.trans hC₂x.symm)
  · -- Case `p = 3`
    right; left; refine ⟨rfl, ?_⟩
    obtain ⟨S, hS⟩ := isCyclicallySeparable_iff.mp hsep
    have h1S : (1 : G) ∈ S := one_mem_of_isCyclicVertexCutset_powerGraph hS
    obtain ⟨C₁, C₂, hCne, hC₁, hC₂⟩ := isCyclicVertexCutset_iff_exists_components.mp hS
    obtain ⟨u₁, hu₁⟩ := C₁.nonempty_supp
    obtain ⟨u₂, hu₂⟩ := C₂.nonempty_supp
    rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hu₁ hu₂
    obtain ⟨M₁, hM₁, hM₁3, hu₁M₁⟩ :=
      exists_maxCyclic_gt_prime_of_mem_cyclic_component hp hG (by omega) h1S hC₁ hu₁
    obtain ⟨M₂, hM₂, hM₂3, hu₂M₂⟩ :=
      exists_maxCyclic_gt_prime_of_mem_cyclic_component hp hG (by omega) h1S hC₂ hu₂
    refine ⟨M₁, hM₁, M₂, hM₂, ?_, hM₁3, hM₂3⟩
    rintro rfl
    exact hCne (eq_connectedComponent_of_mem_clique hp hG
      (Group.mem_maximalCyclicSubgroups_iff.mp hM₁).isCyclic hu₁ hu₂ hu₁M₁ hu₂M₂)
  · -- Case `3 < p`
    exact Or.inl ⟨hp3, hncyc⟩

/-- Equivalence (`List.TFAE`) of cyclic separability of `Group.powerGraph G`, the difference-number
bound `3 ≤ differenceNumber G`, and the maximal-cyclic-subgroup conditions for any finite
`p`-group `G`. -/
theorem isCyclicallySeparable_powerGraph_tfae
    {G : Type*} [Group G] [Finite G] {p : ℕ} (hp : p.Prime) (hG : IsPGroup p G) :
    List.TFAE [
      IsCyclicallySeparable (Group.powerGraph G),
      3 ≤ differenceNumber G,
      (3 < p ∧ ¬ IsCyclic G) ∨
      (p = 3 ∧ ∃ M ∈ Group.maximalCyclicSubgroups G,
        ∃ N ∈ Group.maximalCyclicSubgroups G, M ≠ N ∧ 3 < Nat.card M ∧ 3 < Nat.card N) ∨
      (p = 2 ∧
        ((∃ M ∈ Group.maximalCyclicSubgroups G,
            ∃ N ∈ Group.maximalCyclicSubgroups G, M ≠ N ∧ 4 < Nat.card M ∧ 4 < Nat.card N) ∨
         (∃ M ∈ Group.maximalCyclicSubgroups G,
            ∃ N ∈ Group.maximalCyclicSubgroups G,
              M ⊓ N = ⊥ ∧ 2 < Nat.card M ∧ 2 < Nat.card N)))] := by
  tfae_have 1 → 3 := maxCyclic_conditions_of_isCyclicallySeparable_powerGraph hp hG
  tfae_have 3 → 2 := three_le_differenceNumber_of_maxCyclic_conditions hp hG
  tfae_have 2 → 1 := isCyclicallySeparable_powerGraph_of_three_le_differenceNumber
  tfae_finish

/-- For any prime `p` and finite `p`-group `G`, `Group.powerGraph G` is cyclically separable if and
only if `3 ≤ differenceNumber G`. -/
theorem isCyclicallySeparable_powerGraph_iff_three_le_differenceNumber
    {G : Type*} [Group G] [Finite G] {p : ℕ} (hp : p.Prime) (hG : IsPGroup p G) :
    IsCyclicallySeparable (Group.powerGraph G) ↔ 3 ≤ differenceNumber G :=
  ⟨fun h ↦ three_le_differenceNumber_of_maxCyclic_conditions hp hG
    (maxCyclic_conditions_of_isCyclicallySeparable_powerGraph hp hG h),
   isCyclicallySeparable_powerGraph_of_three_le_differenceNumber⟩

/-- For any prime `p` and finite `p`-group `G`, `Group.powerGraph G` is cyclically separable if and
only if `G` satisfies the corresponding structural maximal-cyclic-subgroup condition. -/
theorem isCyclicallySeparable_powerGraph_iff
    {G : Type*} [Group G] [Finite G] {p : ℕ} (hp : p.Prime) (hG : IsPGroup p G) :
    IsCyclicallySeparable (Group.powerGraph G) ↔
      ((3 < p ∧ ¬ IsCyclic G) ∨
       (p = 3 ∧ ∃ M ∈ Group.maximalCyclicSubgroups G,
         ∃ N ∈ Group.maximalCyclicSubgroups G, M ≠ N ∧ 3 < Nat.card M ∧ 3 < Nat.card N) ∨
       (p = 2 ∧
         ((∃ M ∈ Group.maximalCyclicSubgroups G,
             ∃ N ∈ Group.maximalCyclicSubgroups G, M ≠ N ∧ 4 < Nat.card M ∧ 4 < Nat.card N) ∨
          (∃ M ∈ Group.maximalCyclicSubgroups G,
             ∃ N ∈ Group.maximalCyclicSubgroups G,
               M ⊓ N = ⊥ ∧ 2 < Nat.card M ∧ 2 < Nat.card N)))) :=
  ⟨maxCyclic_conditions_of_isCyclicallySeparable_powerGraph hp hG,
   fun h ↦ isCyclicallySeparable_powerGraph_of_three_le_differenceNumber
     (three_le_differenceNumber_of_maxCyclic_conditions hp hG h)⟩

end MainCharacterization

/-! ### 4. Enhanced Power Graph Characterization on Finite $p$-Groups -/

section EnhancedPowerGraph

/-- Equivalence (`List.TFAE`) of cyclic separability of `Group.enhancedPowerGraph G`, the
difference-number bound `3 ≤ differenceNumber G`, and the maximal-cyclic-subgroup conditions for
any finite `p`-group `G`. -/
theorem isCyclicallySeparable_enhancedPowerGraph_tfae
    {G : Type*} [Group G] [Finite G] {p : ℕ} (hp : p.Prime) (hG : IsPGroup p G) :
    List.TFAE [
      IsCyclicallySeparable (Group.enhancedPowerGraph G),
      3 ≤ differenceNumber G,
      (3 < p ∧ ¬ IsCyclic G) ∨
      (p = 3 ∧ ∃ M ∈ Group.maximalCyclicSubgroups G,
        ∃ N ∈ Group.maximalCyclicSubgroups G, M ≠ N ∧ 3 < Nat.card M ∧ 3 < Nat.card N) ∨
      (p = 2 ∧
        ((∃ M ∈ Group.maximalCyclicSubgroups G,
            ∃ N ∈ Group.maximalCyclicSubgroups G, M ≠ N ∧ 4 < Nat.card M ∧ 4 < Nat.card N) ∨
         (∃ M ∈ Group.maximalCyclicSubgroups G,
            ∃ N ∈ Group.maximalCyclicSubgroups G,
              M ⊓ N = ⊥ ∧ 2 < Nat.card M ∧ 2 < Nat.card N)))] := by
  rw [Group.enhancedPowerGraph_eq_powerGraph_of_isPGroup hp hG]
  exact isCyclicallySeparable_powerGraph_tfae hp hG

/-- For any prime `p` and finite `p`-group `G`, `Group.enhancedPowerGraph G` is cyclically
separable if and only if `3 ≤ differenceNumber G`. -/
theorem isCyclicallySeparable_enhancedPowerGraph_iff_three_le_differenceNumber
    {G : Type*} [Group G] [Finite G] {p : ℕ} (hp : p.Prime) (hG : IsPGroup p G) :
    IsCyclicallySeparable (Group.enhancedPowerGraph G) ↔ 3 ≤ differenceNumber G := by
  rw [Group.enhancedPowerGraph_eq_powerGraph_of_isPGroup hp hG]
  exact isCyclicallySeparable_powerGraph_iff_three_le_differenceNumber hp hG

/-- For any prime `p` and finite `p`-group `G`, `Group.enhancedPowerGraph G` is cyclically
separable if and only if `G` satisfies the corresponding structural maximal-cyclic-subgroup
condition. -/
theorem isCyclicallySeparable_enhancedPowerGraph_iff
    {G : Type*} [Group G] [Finite G] {p : ℕ} (hp : p.Prime) (hG : IsPGroup p G) :
    IsCyclicallySeparable (Group.enhancedPowerGraph G) ↔
      ((3 < p ∧ ¬ IsCyclic G) ∨
       (p = 3 ∧ ∃ M ∈ Group.maximalCyclicSubgroups G,
         ∃ N ∈ Group.maximalCyclicSubgroups G, M ≠ N ∧ 3 < Nat.card M ∧ 3 < Nat.card N) ∨
       (p = 2 ∧
         ((∃ M ∈ Group.maximalCyclicSubgroups G,
             ∃ N ∈ Group.maximalCyclicSubgroups G, M ≠ N ∧ 4 < Nat.card M ∧ 4 < Nat.card N) ∨
          (∃ M ∈ Group.maximalCyclicSubgroups G,
             ∃ N ∈ Group.maximalCyclicSubgroups G,
               M ⊓ N = ⊥ ∧ 2 < Nat.card M ∧ 2 < Nat.card N)))) := by
  rw [Group.enhancedPowerGraph_eq_powerGraph_of_isPGroup hp hG]
  exact isCyclicallySeparable_powerGraph_iff hp hG

end EnhancedPowerGraph

end Papers.arxiv_2310_11809
