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

public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Papers.arxiv_2310_11809.Defs
public import TauCeti.GroupTheory.SpecificGroups.Dihedral.Basic

import PaperLib.GroupTheory.SpecificGroups.DihedralSubgroup

/-!
# Dihedral Power Graph Examples, Difference Numbers, and Finite $2$-Group Witnesses

This module formalizes the dihedral group maximal-cyclic-subgroup classification and difference
number, the explicit $D_{40}$ (`DihedralGroup 20`) counterexample showing that a finite
non-$p$-group can have a cyclically separable power graph while satisfying $\partial(G) < 3$, and
exact finite $2$-group evaluations and counterexample witnesses for the Section 1 remark on
$\partial(G) \ge 2$ from Ramesh Prasad Panda, *"Characterizations of $p$-groups whose power graphs
satisfy certain connectivity conditions"* (`arXiv:2310.11809`), under standard Lean axioms:

1. **Maximal cyclic subgroups and difference number of finite dihedral groups**: for every
   $n \ge 2$, the maximal cyclic subgroups of `DihedralGroup n` (of order $2n$) are precisely the
   rotation subgroup `TauCeti.dihedralRotations n` (of order $n$) together with the $n$ reflection
   subgroups `Subgroup.zpowers (DihedralGroup.sr i)` (of order $2$), giving $(n + 1)$ maximal
   cyclic subgroups in total, pairwise `subgroupDiffCard` equal to $1$, and
   `differenceNumber (DihedralGroup n) = 1`.
2. **Cyclic separability of $\mathcal{P}(D_{40})$**: in `DihedralGroup 20` (of order $40$), the
   cyclic rotation subgroups $H_4 = \langle r_5 \rangle$ of order $4$ and
   $H_5 = \langle r_4 \rangle$ of order $5$ satisfy $H_4 \cap H_5 = \{1\}$ and induce
   vertex-disjoint cliques of sizes $3$ and $4$ on $H_4 \setminus \{1\}$ and $H_5 \setminus \{1\}$
   with no edges between them in `Group.powerGraph (DihedralGroup 20)`. Consequently
   `dihedralFortyCutset` is a cyclic vertex cutset, `Group.powerGraph (DihedralGroup 20)` is
   cyclically separable, and `differenceNumber (DihedralGroup 20) = 1 < 3`.
3. **Exact finite $2$-group evaluations and sharp witnesses**: maximal-cyclic-subgroup
   characterization, order-$2$ property, and count (`7`) for $\mathbb{Z}_2^3$, together with exact
   evaluations `differenceNumber (Multiplicative (ZMod 4 × ZMod 2)) = 2`,
   `differenceNumber (Multiplicative (ZMod 8)) = 0`, and
   `differenceNumber (DihedralGroup 4) = 1` on finite $2$-groups of order $8$, and
   non-existence/existence proofs for order-$2$ maximal (`IsCoatom`) and maximal cyclic subgroups.

## Main declarations

In `namespace Papers.arxiv_2310_11809`:

- `mem_maximalCyclicSubgroups_dihedralGroup_iff`, `ncard_maximalCyclicSubgroups_dihedralGroup`,
  `subgroupDiffCard_dihedralRotations_zpowers_sr`, `subgroupDiffCard_zpowers_sr_ne`,
  `differenceNumber_dihedralGroup`, `natCard_dihedralGroup_twenty`,
  `differenceNumber_dihedralGroup_twenty`.
- `natCard_zpowers_r_five_dihedralGroup_twenty`, `natCard_zpowers_r_four_dihedralGroup_twenty`,
  `zpowers_r_five_inf_zpowers_r_four_dihedralGroup_twenty`, `dihedralFortyCutset`,
  `isCyclicVertexCutset_dihedralFortyCutset`,
  `isCyclicallySeparable_powerGraph_dihedralGroup_twenty`,
  `exists_finite_group_isCyclicallySeparable_powerGraph_and_differenceNumber_lt_three`.
- `mem_maximalCyclicSubgroups_elementaryAbelian_two_three_iff`,
  `natCard_eq_two_of_mem_maximalCyclicSubgroups_elementaryAbelian_two_three`,
  `ncard_maximalCyclicSubgroups_elementaryAbelian_two_three`,
  `isPGroup_two_zmod_four_prod_zmod_two`, `differenceNumber_zmod_four_prod_zmod_two`,
  `not_exists_isCoatom_card_two_zmod_four_prod_zmod_two`, `isPGroup_two_zmod_eight`,
  `differenceNumber_zmod_eight`, `not_exists_maximalCyclicSubgroup_card_two_zmod_eight`,
  `not_exists_isCoatom_card_two_zmod_eight`, `isPGroup_two_dihedralGroup_four`,
  `differenceNumber_dihedralGroup_four`, `not_exists_isCoatom_card_two_dihedralGroup_four`,
  `exists_maximalCyclicSubgroup_card_two_dihedralGroup_four`.

## Source correspondence

- Section 2, `main.tex` lines 159–164 (counterexample to the converse of Lemma 2.3 `\label{lemma1}`
  on $D_{40}$): `mem_maximalCyclicSubgroups_dihedralGroup_iff`,
  `ncard_maximalCyclicSubgroups_dihedralGroup`, `subgroupDiffCard_dihedralRotations_zpowers_sr`,
  `subgroupDiffCard_zpowers_sr_ne`, `differenceNumber_dihedralGroup`,
  `natCard_dihedralGroup_twenty`, `differenceNumber_dihedralGroup_twenty`,
  `natCard_zpowers_r_five_dihedralGroup_twenty`, `natCard_zpowers_r_four_dihedralGroup_twenty`,
  `zpowers_r_five_inf_zpowers_r_four_dihedralGroup_twenty`, `dihedralFortyCutset`,
  `isCyclicVertexCutset_dihedralFortyCutset`,
  `isCyclicallySeparable_powerGraph_dihedralGroup_twenty`, and the existential converse witness
  `exists_finite_group_isCyclicallySeparable_powerGraph_and_differenceNumber_lt_three`.
- Section 1, `main.tex` lines 82, 84: `mem_maximalCyclicSubgroups_elementaryAbelian_two_three_iff`,
  `natCard_eq_two_of_mem_maximalCyclicSubgroups_elementaryAbelian_two_three`,
  `ncard_maximalCyclicSubgroups_elementaryAbelian_two_three`,
  `differenceNumber_zmod_four_prod_zmod_two`,
  `not_exists_isCoatom_card_two_zmod_four_prod_zmod_two`, `differenceNumber_zmod_eight`,
  `not_exists_maximalCyclicSubgroup_card_two_zmod_eight`, `not_exists_isCoatom_card_two_zmod_eight`,
  `differenceNumber_dihedralGroup_four`, `not_exists_isCoatom_card_two_dihedralGroup_four`,
  `exists_maximalCyclicSubgroup_card_two_dihedralGroup_four`.

## Formalization Notes

- In Section 1 (`main.tex`, line 84, `arXiv:2310.11809`), an inline remark states that
  $\partial(G) \ge 2$ holds if and only if $G$ has no maximal subgroup of order $2$. Even among
  finite $2$-groups of order $8$:
  - Under the literal maximal-subgroup reading (`IsCoatom H ∧ Nat.card H = 2`), the cyclic
    $2$-group $\mathbb{Z}_8$ (`differenceNumber_zmod_eight`,
    `not_exists_isCoatom_card_two_zmod_eight`) and the non-abelian dihedral $2$-group $D_8$
    (`differenceNumber_dihedralGroup_four`, `not_exists_isCoatom_card_two_dihedralGroup_four`) both
    have no maximal subgroup of order $2$, yet satisfy $\partial(\mathbb{Z}_8) = 0$ and
    $\partial(D_8) = 1$.
  - Under the maximal-cyclic-subgroup reading
    (`M ∈ Group.maximalCyclicSubgroups G ∧ Nat.card M = 2`), $\mathbb{Z}_4 \times \mathbb{Z}_2$
    satisfies $\partial(\mathbb{Z}_4 \times \mathbb{Z}_2) = 2$
    (`differenceNumber_zmod_four_prod_zmod_two`) while possessing a maximal cyclic subgroup of
    order $2$ (`exists_maximalCyclicSubgroup_card_two_zmod_four_prod_zmod_two`), whereas
    $\mathbb{Z}_8$ has no maximal cyclic subgroup of order $2$
    (`not_exists_maximalCyclicSubgroup_card_two_zmod_eight`) yet satisfies
    $\partial(\mathbb{Z}_8) = 0$.
-/

public section

namespace Papers.arxiv_2310_11809

/-! ### 1. Maximal Cyclic Subgroups and Difference Number of Finite Dihedral Groups -/

section DihedralDifferenceNumber

private lemma le_rotations_or_eq_zpowers_sr_of_isCyclic {n : ℕ} (hn : 0 < n)
    {K : Subgroup (DihedralGroup n)} (hK : IsCyclic K) :
    K ≤ TauCeti.dihedralRotations n ∨ ∃ i : ZMod n, K = Subgroup.zpowers (DihedralGroup.sr i) := by
  have : NeZero n := ⟨hn.ne'⟩
  by_cases hle : K ≤ TauCeti.dihedralRotations n
  · exact Or.inl hle
  · obtain ⟨hd, j, hj, hKeq⟩ := DihedralGroup.subgroup_closure_r_sr hn hle
    rw [← DihedralGroup.dihedralSubgroup_def] at hKeq
    let d := Nat.card ↥(K ⊓ TauCeti.dihedralRotations n)
    let e : K ≃* DihedralGroup d :=
      (MulEquiv.subgroupCongr hKeq).trans (DihedralGroup.dihedralSubgroupMulEquiv hn hd j)
    have hcyc_d : IsCyclic (DihedralGroup d) := isCyclic_of_surjective _ e.surjective
    have hd1 : d = 1 := DihedralGroup.isCyclic_iff.mp hcyc_d
    have hcardK : Nat.card K = 2 := by
      rw [Nat.card_congr e.toEquiv, DihedralGroup.nat_card, hd1]
    have hsub : (Subgroup.zpowers (DihedralGroup.sr j) : Set (DihedralGroup n)) ⊆
        (K : Set (DihedralGroup n)) :=
      Subgroup.zpowers_le.mpr hj
    have hncard : (K : Set (DihedralGroup n)).ncard ≤
        (Subgroup.zpowers (DihedralGroup.sr j) : Set (DihedralGroup n)).ncard := by
      rw [← Nat.card_coe_set_eq (K : Set (DihedralGroup n)),
        ← Nat.card_coe_set_eq (Subgroup.zpowers (DihedralGroup.sr j) : Set (DihedralGroup n))]
      change Nat.card K ≤ Nat.card (Subgroup.zpowers (DihedralGroup.sr j))
      rw [hcardK, Nat.card_zpowers, DihedralGroup.orderOf_sr]
    exact Or.inr ⟨j,
      (SetLike.coe_injective (Set.eq_of_subset_of_ncard_le hsub hncard (Set.toFinite _))).symm⟩

private lemma zpowers_sr_injective {n : ℕ} :
    Function.Injective (fun i : ZMod n ↦ Subgroup.zpowers (DihedralGroup.sr i)) := by
  intro i j hij
  have hij' : Subgroup.zpowers (DihedralGroup.sr i) = Subgroup.zpowers (DihedralGroup.sr j) := hij
  have hmem : DihedralGroup.sr i ∈ Subgroup.zpowers (DihedralGroup.sr j) :=
    hij' ▸ Subgroup.mem_zpowers (DihedralGroup.sr i)
  rcases TauCeti.mem_zpowers_dihedralSr_iff.mp hmem with hone | heq
  · exact (TauCeti.dihedralSr_ne_one i hone).elim
  · exact DihedralGroup.sr.inj heq

private lemma dihedralRotations_inf_zpowers_sr {n : ℕ} (i : ZMod n) :
    TauCeti.dihedralRotations n ⊓ Subgroup.zpowers (DihedralGroup.sr i) = ⊥ := by
  rw [eq_bot_iff]
  intro g hg
  exact Subgroup.mem_bot.mpr (TauCeti.eq_one_of_mem_dihedralRotations_of_mem_zpowers_sr hg.1 hg.2)

private lemma zpowers_sr_inf_zpowers_sr_of_ne {n : ℕ} {i j : ZMod n} (hij : i ≠ j) :
    Subgroup.zpowers (DihedralGroup.sr i) ⊓ Subgroup.zpowers (DihedralGroup.sr j) = ⊥ := by
  rw [eq_bot_iff]
  intro g hg
  rcases TauCeti.mem_zpowers_dihedralSr_iff.mp hg.1 with rfl | rfl
  · exact Subgroup.mem_bot.mpr rfl
  · rcases TauCeti.mem_zpowers_dihedralSr_iff.mp hg.2 with hone | heq
    · exact (TauCeti.dihedralSr_ne_one i hone).elim
    · exact (hij (DihedralGroup.sr.inj heq)).elim

/-- For every integer `n ≥ 2`, the maximal cyclic subgroups of `DihedralGroup n` are precisely the
cyclic rotation subgroup `TauCeti.dihedralRotations n` and the `n` order-`2` reflection subgroups
`Subgroup.zpowers (DihedralGroup.sr i)` (`i : ZMod n`). -/
theorem mem_maximalCyclicSubgroups_dihedralGroup_iff {n : ℕ} (hn : 2 ≤ n)
    {M : Subgroup (DihedralGroup n)} :
    M ∈ Group.maximalCyclicSubgroups (DihedralGroup n) ↔
      M = TauCeti.dihedralRotations n ∨
        ∃ i : ZMod n, M = Subgroup.zpowers (DihedralGroup.sr i) := by
  have hn0 : 0 < n := by omega
  refine ⟨fun hM ↦ ?_, ?_⟩
  · have hMmax := Group.mem_maximalCyclicSubgroups_iff.mp hM
    rcases le_rotations_or_eq_zpowers_sr_of_isCyclic hn0 hMmax.isCyclic with hle | hex
    · exact Or.inl (hMmax.eq_of_le (TauCeti.isCyclic_dihedralRotations n) hle)
    · exact Or.inr hex
  · rintro (rfl | ⟨i, rfl⟩)
    · rw [Group.mem_maximalCyclicSubgroups_iff, Group.isMaximalCyclicSubgroup_iff]
      refine ⟨TauCeti.isCyclic_dihedralRotations n, fun K hK hle ↦ ?_⟩
      rcases le_rotations_or_eq_zpowers_sr_of_isCyclic hn0 hK with hKle | ⟨i, rfl⟩
      · exact le_antisymm hle hKle
      · exfalso
        have hr1 : DihedralGroup.r (1 : ZMod n) = 1 :=
          TauCeti.eq_one_of_mem_dihedralRotations_of_mem_zpowers_sr
            (TauCeti.r_mem_dihedralRotations 1) (hle (TauCeti.r_mem_dihedralRotations 1))
        have hord1 : orderOf (DihedralGroup.r (1 : ZMod n)) = 1 := orderOf_eq_one_iff.mpr hr1
        rw [DihedralGroup.orderOf_r_one] at hord1
        omega
    · rw [Group.mem_maximalCyclicSubgroups_iff, Group.isMaximalCyclicSubgroup_iff]
      refine ⟨Subgroup.isCyclic_zpowers _, fun K hK hle ↦ ?_⟩
      have hsrK : DihedralGroup.sr i ∈ K := hle (Subgroup.mem_zpowers _)
      rcases le_rotations_or_eq_zpowers_sr_of_isCyclic hn0 hK with hKle | ⟨j, rfl⟩
      · exact (TauCeti.sr_notMem_dihedralRotations i (hKle hsrK)).elim
      · rcases TauCeti.mem_zpowers_dihedralSr_iff.mp hsrK with hone | heq
        · exact (TauCeti.dihedralSr_ne_one i hone).elim
        · rw [heq]

/-- For every integer `n ≥ 2`, `DihedralGroup n` has exactly `n + 1` maximal cyclic subgroups. -/
theorem ncard_maximalCyclicSubgroups_dihedralGroup {n : ℕ} (hn : 2 ≤ n) :
    (Group.maximalCyclicSubgroups (DihedralGroup n)).ncard = n + 1 := by
  have : NeZero n := ⟨by omega⟩
  let f : ZMod n → Subgroup (DihedralGroup n) := fun i ↦ Subgroup.zpowers (DihedralGroup.sr i)
  have heq : Group.maximalCyclicSubgroups (DihedralGroup n) =
      insert (TauCeti.dihedralRotations n) (f '' Set.univ) := by
    ext M
    rw [mem_maximalCyclicSubgroups_dihedralGroup_iff hn, Set.mem_insert_iff, Set.mem_image]
    simp only [Set.mem_univ, true_and, f, eq_comm]
  have hnotMem : TauCeti.dihedralRotations n ∉ f '' Set.univ := by
    rintro ⟨i, -, hi⟩
    exact TauCeti.sr_notMem_dihedralRotations i
      (hi ▸ Subgroup.mem_zpowers (DihedralGroup.sr i))
  rw [heq, Set.ncard_insert_of_notMem hnotMem (Set.toFinite _),
    Set.ncard_image_of_injective Set.univ zpowers_sr_injective, Set.ncard_univ, Nat.card_zmod]

/-- For every integer `n ≥ 2` and `i : ZMod n`, the minimum set-difference cardinality
$\mathrm{d}(\langle r_1 \rangle, \langle sr_i \rangle)$ in `DihedralGroup n` equals `1`. -/
theorem subgroupDiffCard_dihedralRotations_zpowers_sr {n : ℕ} (hn : 2 ≤ n) (i : ZMod n) :
    subgroupDiffCard (TauCeti.dihedralRotations n) (Subgroup.zpowers (DihedralGroup.sr i)) = 1 := by
  have : NeZero n := ⟨by omega⟩
  have hinf₁ := dihedralRotations_inf_zpowers_sr i
  have hinf₂ : Subgroup.zpowers (DihedralGroup.sr i) ⊓ TauCeti.dihedralRotations n = ⊥ := by
    rw [inf_comm, hinf₁]
  rw [subgroupDiffCard_def, ncard_sdiff_subgroup, ncard_sdiff_subgroup, hinf₁, hinf₂,
    TauCeti.card_dihedralRotations, Nat.card_zpowers, DihedralGroup.orderOf_sr, Subgroup.card_bot]
  omega

/-- For every integer `n ≥ 2` and distinct `i, j : ZMod n`, the minimum set-difference cardinality
$\mathrm{d}(\langle sr_i \rangle, \langle sr_j \rangle)$ in `DihedralGroup n` equals `1`. -/
theorem subgroupDiffCard_zpowers_sr_ne {n : ℕ} (hn : 2 ≤ n) {i j : ZMod n} (hij : i ≠ j) :
    subgroupDiffCard (Subgroup.zpowers (DihedralGroup.sr i))
      (Subgroup.zpowers (DihedralGroup.sr j)) = 1 := by
  have : NeZero n := ⟨by omega⟩
  rw [subgroupDiffCard_def, ncard_sdiff_subgroup, ncard_sdiff_subgroup,
    zpowers_sr_inf_zpowers_sr_of_ne hij, zpowers_sr_inf_zpowers_sr_of_ne hij.symm,
    Nat.card_zpowers, Nat.card_zpowers, DihedralGroup.orderOf_sr, DihedralGroup.orderOf_sr,
    Subgroup.card_bot]
  omega

/-- Every finite dihedral group `DihedralGroup n` with `n ≥ 2` has difference number `1`. -/
theorem differenceNumber_dihedralGroup {n : ℕ} (hn : 2 ≤ n) :
    differenceNumber (DihedralGroup n) = 1 := by
  have : NeZero n := ⟨by omega⟩
  refine le_antisymm ?_ (one_le_differenceNumber_iff.mpr (DihedralGroup.not_isCyclic_of_two_le hn))
  obtain ⟨M, hM, N, hN, heq⟩ :=
    exists_mem_maximalCyclicSubgroups_subgroupDiffCard_eq (G := DihedralGroup n)
  rw [← heq]
  rcases (mem_maximalCyclicSubgroups_dihedralGroup_iff hn).mp hM with rfl | ⟨i, rfl⟩ <;>
    rcases (mem_maximalCyclicSubgroups_dihedralGroup_iff hn).mp hN with rfl | ⟨j, rfl⟩
  · rw [subgroupDiffCard_self]; omega
  · rw [subgroupDiffCard_dihedralRotations_zpowers_sr hn j]
  · rw [subgroupDiffCard_comm, subgroupDiffCard_dihedralRotations_zpowers_sr hn i]
  · by_cases hij : i = j
    · rw [hij, subgroupDiffCard_self]; omega
    · rw [subgroupDiffCard_zpowers_sr_ne hn hij]

/-- The dihedral group `DihedralGroup 20` ($D_{40}$) has cardinality `40`. -/
theorem natCard_dihedralGroup_twenty : Nat.card (DihedralGroup 20) = 40 := by
  rw [DihedralGroup.nat_card]

/-- The dihedral group `DihedralGroup 20` ($D_{40}$) has difference number `1`. -/
theorem differenceNumber_dihedralGroup_twenty : differenceNumber (DihedralGroup 20) = 1 :=
  differenceNumber_dihedralGroup (by omega)

end DihedralDifferenceNumber

/-! ### 2. Cyclic Separability of $\mathcal{P}(D_{40})$ and Non-$p$-Group Converse Counterexample -/

section DihedralFortyPowerGraph

private lemma inf_eq_bot_of_coprime_natCard {G : Type*} [Group G] [Finite G] {H K : Subgroup G}
    (hcop : Nat.Coprime (Nat.card H) (Nat.card K)) : H ⊓ K = ⊥ := by
  have hdvdH : Nat.card ↥(H ⊓ K) ∣ Nat.card H := by
    have hequiv : ↥(H ⊓ K) ≃ ↥(K.subgroupOf H) :=
      ⟨fun x ↦ ⟨⟨x.1, x.2.1⟩, x.2.2⟩, fun y ↦ ⟨y.1.1, y.1.2, y.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
    rw [Nat.card_congr hequiv]
    exact Subgroup.card_subgroup_dvd_card (K.subgroupOf H)
  have hdvdK : Nat.card ↥(H ⊓ K) ∣ Nat.card K := by
    have hequiv : ↥(H ⊓ K) ≃ ↥(H.subgroupOf K) :=
      ⟨fun x ↦ ⟨⟨x.1, x.2.2⟩, x.2.1⟩, fun y ↦ ⟨y.1.1, y.2, y.1.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
    rw [Nat.card_congr hequiv]
    exact Subgroup.card_subgroup_dvd_card (H.subgroupOf K)
  have h1 : Nat.card ↥(H ⊓ K) = 1 :=
    Nat.eq_one_of_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hdvdH hdvdK)
  rw [eq_bot_iff]
  intro x hx
  rw [Subgroup.mem_bot]
  by_contra hne
  have hnt : Nontrivial ↥(H ⊓ K) := ⟨⟨⟨x, hx⟩, 1, fun h ↦ hne (congrArg Subtype.val h)⟩⟩
  have hlt : 1 < Nat.card ↥(H ⊓ K) := Finite.one_lt_card
  omega

private lemma not_reachable_induce_of_forall_not_adj {V : Type*} {Γ : SimpleGraph V}
    {S A B : Set V} (hcov : Sᶜ ⊆ A ∪ B) (hno : ∀ a ∈ A, ∀ b ∈ B, ¬ Γ.Adj a b)
    {u v : ↑(Sᶜ : Set V)} (hu : u.1 ∈ A) (hv : v.1 ∉ A) :
    ¬ (Γ.induce Sᶜ).Reachable u v := by
  rintro ⟨p⟩
  have hmem : ∀ {x y : ↑(Sᶜ : Set V)}, (Γ.induce Sᶜ).Walk x y → x.1 ∈ A → y.1 ∈ A := by
    intro x y q hx
    induction q with
    | nil => exact hx
    | @cons x z y hadj rest ih =>
      refine ih ?_
      rcases hcov z.2 with hzA | hzB
      · exact hzA
      · exact (hno x.1 hx z.1 hzB hadj).elim
  exact hv (hmem p hu)

/-- In `DihedralGroup 20`, the rotation subgroup $\langle r_5 \rangle$ has cardinality `4`. -/
theorem natCard_zpowers_r_five_dihedralGroup_twenty :
    Nat.card (Subgroup.zpowers (DihedralGroup.r (5 : ZMod 20))) = 4 := by
  rw [Nat.card_zpowers, DihedralGroup.orderOf_r]
  decide

/-- In `DihedralGroup 20`, the rotation subgroup $\langle r_4 \rangle$ has cardinality `5`. -/
theorem natCard_zpowers_r_four_dihedralGroup_twenty :
    Nat.card (Subgroup.zpowers (DihedralGroup.r (4 : ZMod 20))) = 5 := by
  rw [Nat.card_zpowers, DihedralGroup.orderOf_r]
  decide

/-- In `DihedralGroup 20`, the rotation subgroups $\langle r_5 \rangle$ and $\langle r_4 \rangle$
have trivial intersection. -/
theorem zpowers_r_five_inf_zpowers_r_four_dihedralGroup_twenty :
    Subgroup.zpowers (DihedralGroup.r (5 : ZMod 20)) ⊓
      Subgroup.zpowers (DihedralGroup.r (4 : ZMod 20)) = ⊥ := by
  refine inf_eq_bot_of_coprime_natCard ?_
  rw [natCard_zpowers_r_five_dihedralGroup_twenty, natCard_zpowers_r_four_dihedralGroup_twenty]
  decide

/-- Explicit cyclic vertex cutset $D_{40} \setminus (\langle r_5 \rangle^* \cup
\langle r_4 \rangle^*)$ of the power graph of `DihedralGroup 20`. -/
def dihedralFortyCutset : Set (DihedralGroup 20) :=
  (((Subgroup.zpowers (DihedralGroup.r (5 : ZMod 20)) : Set (DihedralGroup 20)) \ {1}) ∪
    ((Subgroup.zpowers (DihedralGroup.r (4 : ZMod 20)) : Set (DihedralGroup 20)) \ {1}))ᶜ

lemma dihedralFortyCutset_def :
    dihedralFortyCutset =
      (((Subgroup.zpowers (DihedralGroup.r (5 : ZMod 20)) : Set (DihedralGroup 20)) \ {1}) ∪
        ((Subgroup.zpowers (DihedralGroup.r (4 : ZMod 20)) : Set (DihedralGroup 20)) \ {1}))ᶜ := by
  rfl

@[simp, grind =]
theorem mem_dihedralFortyCutset_iff {g : DihedralGroup 20} :
    g ∈ dihedralFortyCutset ↔
      g ∉ ((Subgroup.zpowers (DihedralGroup.r (5 : ZMod 20)) : Set (DihedralGroup 20)) \ {1}) ∪
        ((Subgroup.zpowers (DihedralGroup.r (4 : ZMod 20)) : Set (DihedralGroup 20)) \ {1}) := by
  rfl

/-- The vertex set `dihedralFortyCutset` is a cyclic vertex cutset of
`Group.powerGraph (DihedralGroup 20)`: its complement decomposes into the non-identity elements of
$\langle r_5 \rangle$ (containing the triangle $\{r_5, r_{10}, r_{15}\}$) and of
$\langle r_4 \rangle$ (containing the triangle $\{r_4, r_8, r_{12}\}$), with no edges between
them. -/
theorem isCyclicVertexCutset_dihedralFortyCutset :
    IsCyclicVertexCutset (Group.powerGraph (DihedralGroup 20)) dihedralFortyCutset := by
  let H₄ : Subgroup (DihedralGroup 20) := Subgroup.zpowers (DihedralGroup.r (5 : ZMod 20))
  let H₅ : Subgroup (DihedralGroup 20) := Subgroup.zpowers (DihedralGroup.r (4 : ZMod 20))
  let A : Set (DihedralGroup 20) := (H₄ : Set (DihedralGroup 20)) \ {1}
  let B : Set (DihedralGroup 20) := (H₅ : Set (DihedralGroup 20)) \ {1}
  have hcompl : dihedralFortyCutsetᶜ = A ∪ B := by
    rw [dihedralFortyCutset_def, compl_compl]
  have hr5A : DihedralGroup.r (5 : ZMod 20) ∈ A :=
    ⟨Subgroup.mem_zpowers _, by decide⟩
  have hr10A : DihedralGroup.r (10 : ZMod 20) ∈ A :=
    ⟨Subgroup.mem_zpowers_iff.mpr ⟨2, by decide⟩, by decide⟩
  have hr15A : DihedralGroup.r (15 : ZMod 20) ∈ A :=
    ⟨Subgroup.mem_zpowers_iff.mpr ⟨3, by decide⟩, by decide⟩
  have hr4B : DihedralGroup.r (4 : ZMod 20) ∈ B :=
    ⟨Subgroup.mem_zpowers _, by decide⟩
  have hr8B : DihedralGroup.r (8 : ZMod 20) ∈ B :=
    ⟨Subgroup.mem_zpowers_iff.mpr ⟨2, by decide⟩, by decide⟩
  have hr12B : DihedralGroup.r (12 : ZMod 20) ∈ B :=
    ⟨Subgroup.mem_zpowers_iff.mpr ⟨3, by decide⟩, by decide⟩
  have hr5 : DihedralGroup.r (5 : ZMod 20) ∈ dihedralFortyCutsetᶜ := hcompl ▸ Or.inl hr5A
  have hr10 : DihedralGroup.r (10 : ZMod 20) ∈ dihedralFortyCutsetᶜ := hcompl ▸ Or.inl hr10A
  have hr15 : DihedralGroup.r (15 : ZMod 20) ∈ dihedralFortyCutsetᶜ := hcompl ▸ Or.inl hr15A
  have hr4 : DihedralGroup.r (4 : ZMod 20) ∈ dihedralFortyCutsetᶜ := hcompl ▸ Or.inr hr4B
  have hr8 : DihedralGroup.r (8 : ZMod 20) ∈ dihedralFortyCutsetᶜ := hcompl ▸ Or.inr hr8B
  have hr12 : DihedralGroup.r (12 : ZMod 20) ∈ dihedralFortyCutsetᶜ := hcompl ▸ Or.inr hr12B
  have hadj_5_10 : (Group.powerGraph (DihedralGroup 20)).Adj
      (DihedralGroup.r 5) (DihedralGroup.r 10) :=
    Group.powerGraph_adj.mpr ⟨by decide, Or.inr (Subgroup.mem_zpowers_iff.mpr ⟨2, by decide⟩)⟩
  have hadj_10_15 : (Group.powerGraph (DihedralGroup 20)).Adj
      (DihedralGroup.r 10) (DihedralGroup.r 15) :=
    Group.powerGraph_adj.mpr ⟨by decide, Or.inl (Subgroup.mem_zpowers_iff.mpr ⟨2, by decide⟩)⟩
  have hadj_15_5 : (Group.powerGraph (DihedralGroup 20)).Adj
      (DihedralGroup.r 15) (DihedralGroup.r 5) :=
    Group.powerGraph_adj.mpr ⟨by decide, Or.inl (Subgroup.mem_zpowers_iff.mpr ⟨3, by decide⟩)⟩
  have hadj_4_8 : (Group.powerGraph (DihedralGroup 20)).Adj
      (DihedralGroup.r 4) (DihedralGroup.r 8) :=
    Group.powerGraph_adj.mpr ⟨by decide, Or.inr (Subgroup.mem_zpowers_iff.mpr ⟨2, by decide⟩)⟩
  have hadj_8_12 : (Group.powerGraph (DihedralGroup 20)).Adj
      (DihedralGroup.r 8) (DihedralGroup.r 12) :=
    Group.powerGraph_adj.mpr ⟨by decide, Or.inr (Subgroup.mem_zpowers_iff.mpr ⟨4, by decide⟩)⟩
  have hadj_12_4 : (Group.powerGraph (DihedralGroup 20)).Adj
      (DihedralGroup.r 12) (DihedralGroup.r 4) :=
    Group.powerGraph_adj.mpr ⟨by decide, Or.inl (Subgroup.mem_zpowers_iff.mpr ⟨3, by decide⟩)⟩
  have hr4_not_A : DihedralGroup.r (4 : ZMod 20) ∉ A := fun h4A ↦ by
    have hbot : DihedralGroup.r (4 : ZMod 20) ∈ (⊥ : Subgroup (DihedralGroup 20)) :=
      zpowers_r_five_inf_zpowers_r_four_dihedralGroup_twenty ▸ ⟨h4A.1, hr4B.1⟩
    exact hr4B.2 (Set.mem_singleton_iff.mpr (Subgroup.mem_bot.mp hbot))
  rw [isCyclicVertexCutset_iff_exists_cycles]
  refine ⟨⟨DihedralGroup.r 5, hr5⟩, ⟨DihedralGroup.r 4, hr4⟩, ?_,
    exists_isCycle_induce_of_triangle hr5 hr10 hr15 hadj_5_10 hadj_10_15 hadj_15_5,
    exists_isCycle_induce_of_triangle hr4 hr8 hr12 hadj_4_8 hadj_8_12 hadj_12_4⟩
  exact not_reachable_induce_of_forall_not_adj hcompl.le
    (fun _ ha _ hb ↦
      not_powerGraph_adj_of_inf_eq_bot zpowers_r_five_inf_zpowers_r_four_dihedralGroup_twenty ha hb)
    hr5A hr4_not_A

/-- The power graph of `DihedralGroup 20` ($D_{40}$) is cyclically separable. -/
theorem isCyclicallySeparable_powerGraph_dihedralGroup_twenty :
    IsCyclicallySeparable (Group.powerGraph (DihedralGroup 20)) :=
  isCyclicallySeparable_iff.mpr ⟨dihedralFortyCutset, isCyclicVertexCutset_dihedralFortyCutset⟩

/-- There exists a finite group `G` (namely `DihedralGroup 20`, of order `40`) whose power graph is
cyclically separable while `differenceNumber G < 3`, showing that cyclic separability of
`Group.powerGraph G` does not imply `3 ≤ differenceNumber G` for arbitrary finite groups outside
the class of $p$-groups. -/
theorem exists_finite_group_isCyclicallySeparable_powerGraph_and_differenceNumber_lt_three :
    ∃ (G : Type) (_ : Group G) (_ : Finite G),
      IsCyclicallySeparable (Group.powerGraph G) ∧ differenceNumber G < 3 :=
  ⟨DihedralGroup 20, inferInstance, inferInstance,
    isCyclicallySeparable_powerGraph_dihedralGroup_twenty,
    by rw [differenceNumber_dihedralGroup_twenty]; omega⟩

end DihedralFortyPowerGraph

/-! ### 3. Exact Finite $2$-Group Evaluations and Sharp Counterexample Witnesses -/

section FiniteTwoGroupWitnesses

private lemma false_of_isCoatom_of_intermediate {G : Type*} [Group G]
    (hG : 4 < Nat.card G) {H : Subgroup G} (hcoatom : IsCoatom H) (hcardH : Nat.card H = 2)
    {K : Subgroup G} (hHK : H ≤ K) (hcardK : Nat.card K = 4) : False := by
  have hHK_lt : H < K := lt_of_le_of_ne hHK fun heq ↦ by rw [heq, hcardK] at hcardH; omega
  have hKtop : K = ⊤ := hcoatom.2 K hHK_lt
  rw [hKtop, Subgroup.card_top] at hcardK
  omega

private lemma sq_eq_one_of_mem_of_card_eq_two {G : Type*} [Group G] {H : Subgroup G}
    (hcard : Nat.card H = 2) {g : G} (hg : g ∈ H) : g ^ 2 = 1 := by
  have hdvd : orderOf (⟨g, hg⟩ : H) ∣ 2 := hcard ▸ orderOf_dvd_natCard (⟨g, hg⟩ : H)
  have hpow : (⟨g, hg⟩ : H) ^ 2 = 1 := orderOf_dvd_iff_pow_eq_one.mp hdvd
  exact congrArg Subtype.val hpow

private lemma elemAbelianTwoThree_sq_eq_one
    (g : Multiplicative (ZMod 2 × ZMod 2 × ZMod 2)) : g ^ 2 = 1 := by
  apply Multiplicative.toAdd.injective
  rw [toAdd_pow, toAdd_one]
  obtain ⟨a, b, c⟩ := Multiplicative.toAdd g
  fin_cases a <;> fin_cases b <;> fin_cases c <;> decide

private lemma natCard_elemAbelianTwoThree :
    Nat.card (Multiplicative (ZMod 2 × ZMod 2 × ZMod 2)) = 8 := by
  rw [Nat.card_congr Multiplicative.toAdd]
  simp

private lemma mem_zpowers_elemAbelianTwoThree_iff
    {g x : Multiplicative (ZMod 2 × ZMod 2 × ZMod 2)} :
    x ∈ Subgroup.zpowers g ↔ x = 1 ∨ x = g := by
  refine ⟨fun hx ↦ ?_, ?_⟩
  · obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
    have hk : k = 2 * (k / 2) + k % 2 := by omega
    have hg2 : g ^ (2 : ℤ) = 1 := by exact_mod_cast elemAbelianTwoThree_sq_eq_one g
    rw [hk, zpow_add, zpow_mul, hg2, one_zpow, one_mul]
    rcases (by omega : k % 2 = 0 ∨ k % 2 = 1) with h0 | h1
    · exact Or.inl (by rw [h0, zpow_zero])
    · exact Or.inr (by rw [h1, zpow_one])
  · rintro (rfl | rfl)
    · exact Subgroup.one_mem _
    · exact Subgroup.mem_zpowers _

/-- The maximal cyclic subgroups of the elementary abelian $2$-group $\mathbb{Z}_2^3$ are precisely
the cyclic subgroups `Subgroup.zpowers g` generated by non-identity elements `g ≠ 1`. -/
theorem mem_maximalCyclicSubgroups_elementaryAbelian_two_three_iff
    {M : Subgroup (Multiplicative (ZMod 2 × ZMod 2 × ZMod 2))} :
    M ∈ Group.maximalCyclicSubgroups (Multiplicative (ZMod 2 × ZMod 2 × ZMod 2)) ↔
      ∃ g : Multiplicative (ZMod 2 × ZMod 2 × ZMod 2), g ≠ 1 ∧ M = Subgroup.zpowers g := by
  let E := Multiplicative (ZMod 2 × ZMod 2 × ZMod 2)
  refine ⟨fun hM ↦ ?_, ?_⟩
  · have hMmax := Group.mem_maximalCyclicSubgroups_iff.mp hM
    obtain ⟨g, rfl⟩ := M.isCyclic_iff_exists_zpowers_eq.mp hMmax.isCyclic
    refine ⟨g, fun hg1 ↦ ?_, rfl⟩
    rw [hg1, Subgroup.zpowers_one_eq_bot] at hMmax
    let u : E := Multiplicative.ofAdd (0, 0, 1)
    have hbot : (⊥ : Subgroup E) = Subgroup.zpowers u :=
      hMmax.eq_of_le (Subgroup.isCyclic_zpowers u) bot_le
    have hu1 : u = 1 := Subgroup.mem_bot.mp (hbot.symm ▸ Subgroup.mem_zpowers u)
    exact absurd hu1 (by decide)
  · rintro ⟨g, hg, rfl⟩
    rw [Group.mem_maximalCyclicSubgroups_iff, Group.isMaximalCyclicSubgroup_iff]
    refine ⟨Subgroup.isCyclic_zpowers g, fun K hK hle ↦ ?_⟩
    obtain ⟨w, rfl⟩ := K.isCyclic_iff_exists_zpowers_eq.mp hK
    rcases mem_zpowers_elemAbelianTwoThree_iff.mp (hle (Subgroup.mem_zpowers g)) with rfl | rfl
    · exact (hg rfl).elim
    · rfl

/-- Every maximal cyclic subgroup of the elementary abelian $2$-group $\mathbb{Z}_2^3$ has order
`2`. -/
theorem natCard_eq_two_of_mem_maximalCyclicSubgroups_elementaryAbelian_two_three
    {M : Subgroup (Multiplicative (ZMod 2 × ZMod 2 × ZMod 2))}
    (hM : M ∈ Group.maximalCyclicSubgroups (Multiplicative (ZMod 2 × ZMod 2 × ZMod 2))) :
    Nat.card M = 2 := by
  obtain ⟨g, hg, rfl⟩ := mem_maximalCyclicSubgroups_elementaryAbelian_two_three_iff.mp hM
  rw [Nat.card_zpowers, orderOf_eq_prime (elemAbelianTwoThree_sq_eq_one g) hg]

/-- The elementary abelian $2$-group $\mathbb{Z}_2^3$ has exactly `7` maximal cyclic subgroups
(one generated by each of its `7` non-identity elements). -/
theorem ncard_maximalCyclicSubgroups_elementaryAbelian_two_three :
    (Group.maximalCyclicSubgroups (Multiplicative (ZMod 2 × ZMod 2 × ZMod 2))).ncard = 7 := by
  let E := Multiplicative (ZMod 2 × ZMod 2 × ZMod 2)
  let f : ↑({1}ᶜ : Set E) → Subgroup E := fun u ↦ Subgroup.zpowers u.1
  have heq : Group.maximalCyclicSubgroups E = f '' Set.univ := by
    ext M
    rw [mem_maximalCyclicSubgroups_elementaryAbelian_two_three_iff, Set.mem_image]
    simp only [Set.mem_univ, true_and, Subtype.exists, Set.mem_compl_iff, Set.mem_singleton_iff,
      f, eq_comm, ne_eq]
    exact ⟨fun ⟨g, hg, hM⟩ ↦ ⟨g, hg, hM⟩, fun ⟨g, hg, hM⟩ ↦ ⟨g, hg, hM⟩⟩
  have hf_inj : Function.Injective f := by
    intro u₁ u₂ h12
    have h12' : Subgroup.zpowers u₁.1 = Subgroup.zpowers u₂.1 := h12
    have hmem : u₁.1 ∈ Subgroup.zpowers u₂.1 := h12' ▸ Subgroup.mem_zpowers u₁.1
    rcases mem_zpowers_elemAbelianTwoThree_iff.mp hmem with h1 | heq12
    · exact (Set.mem_compl_singleton_iff.mp u₁.2 h1).elim
    · exact Subtype.ext heq12
  rw [heq, Set.ncard_image_of_injective Set.univ hf_inj, Set.ncard_univ,
    Nat.card_coe_set_eq ({1}ᶜ : Set E), Set.compl_eq_univ_sdiff,
    Set.ncard_sdiff (Set.subset_univ ({1} : Set E)) (Set.toFinite _),
    Set.ncard_univ, Set.ncard_singleton, natCard_elemAbelianTwoThree]

private lemma orderOf_eq_four_of_sq_ne_one {G : Type*} [Group G] [Finite G] {g : G}
    (h4 : g ^ 4 = 1) (h2 : g ^ 2 ≠ 1) : orderOf g = 4 := by
  have hdvd : orderOf g ∣ 4 := orderOf_dvd_of_pow_eq_one h4
  have hpos : 0 < orderOf g := orderOf_pos g
  have hle : orderOf g ≤ 4 := Nat.le_of_dvd (by omega) hdvd
  interval_cases h : orderOf g
  · exact (h2 (by rw [orderOf_eq_one_iff.mp h, one_pow])).elim
  · exact (h2 (h ▸ pow_orderOf_eq_one g)).elim
  · omega
  · rfl

private lemma zmodFourProdTwo_pow_four' (g : Multiplicative (ZMod 4 × ZMod 2)) : g ^ 4 = 1 := by
  apply Multiplicative.toAdd.injective
  rw [toAdd_pow, toAdd_one]
  obtain ⟨a, b⟩ := Multiplicative.toAdd g
  fin_cases a <;> fin_cases b <;> decide

private lemma zmodFourProdTwo_sq_cases (g : Multiplicative (ZMod 4 × ZMod 2)) :
    g ^ 2 = 1 ∨ g ^ 2 = Multiplicative.ofAdd (2, 0) := by
  have hg : g = Multiplicative.ofAdd g.toAdd := rfl
  rw [hg]
  rcases g.toAdd with ⟨a, b⟩
  fin_cases a <;> fin_cases b <;> decide

private lemma natCard_zmodFourProdTwo :
    Nat.card (Multiplicative (ZMod 4 × ZMod 2)) = 8 := by
  rw [Nat.card_congr Multiplicative.toAdd]
  simp

/-- The group `Multiplicative (ZMod 4 × ZMod 2)` is a finite $2$-group (of order `8`). -/
theorem isPGroup_two_zmod_four_prod_zmod_two :
    IsPGroup 2 (Multiplicative (ZMod 4 × ZMod 2)) := by
  have hcard : Nat.card (Multiplicative (ZMod 4 × ZMod 2)) = 2 ^ 3 := natCard_zmodFourProdTwo
  exact IsPGroup.of_card hcard

/-- The finite $2$-group $\mathbb{Z}_4 \times \mathbb{Z}_2$ has exact difference number `2`. -/
theorem differenceNumber_zmod_four_prod_zmod_two :
    differenceNumber (Multiplicative (ZMod 4 × ZMod 2)) = 2 := by
  let G := Multiplicative (ZMod 4 × ZMod 2)
  refine le_antisymm ?_ two_le_differenceNumber_zmod_four_prod_zmod_two
  obtain ⟨M, hM, N, hN, heq⟩ := exists_mem_maximalCyclicSubgroups_subgroupDiffCard_eq (G := G)
  rw [← heq, subgroupDiffCard_def]
  obtain ⟨x, rfl⟩ :=
    M.isCyclic_iff_exists_zpowers_eq.mp (Group.mem_maximalCyclicSubgroups_iff.mp hM).isCyclic
  obtain ⟨y, rfl⟩ :=
    N.isCyclic_iff_exists_zpowers_eq.mp (Group.mem_maximalCyclicSubgroups_iff.mp hN).isCyclic
  have hx_le : orderOf x ≤ 4 := orderOf_le_of_pow_eq_one (by omega) (zmodFourProdTwo_pow_four' x)
  have hy_le : orderOf y ≤ 4 := orderOf_le_of_pow_eq_one (by omega) (zmodFourProdTwo_pow_four' y)
  by_cases hx3 : orderOf x ≤ 3
  · refine (min_le_left _ _).trans ?_
    rw [ncard_sdiff_subgroup, Nat.card_zpowers]
    have hpos : 0 < Nat.card ↥(Subgroup.zpowers x ⊓ Subgroup.zpowers y) := Nat.card_pos
    omega
  · by_cases hy3 : orderOf y ≤ 3
    · refine (min_le_right _ _).trans ?_
      rw [ncard_sdiff_subgroup, Nat.card_zpowers]
      have hpos : 0 < Nat.card ↥(Subgroup.zpowers y ⊓ Subgroup.zpowers x) := Nat.card_pos
      omega
    · have hx4 : orderOf x = 4 := by omega
      have hy4 : orderOf y = 4 := by omega
      have hx2_ne : x ^ 2 ≠ 1 := fun h2 ↦ by
        have hle2 := orderOf_le_of_pow_eq_one (by omega) h2; omega
      have hy2_ne : y ^ 2 ≠ 1 := fun h2 ↦ by
        have hle2 := orderOf_le_of_pow_eq_one (by omega) h2; omega
      have hx2 : x ^ 2 = Multiplicative.ofAdd (2, 0) :=
        (zmodFourProdTwo_sq_cases x).resolve_left hx2_ne
      have hy2 : y ^ 2 = Multiplicative.ofAdd (2, 0) :=
        (zmodFourProdTwo_sq_cases y).resolve_left hy2_ne
      let c : G := Multiplicative.ofAdd (2, 0)
      have hc_mem : c ∈ Subgroup.zpowers x ⊓ Subgroup.zpowers y :=
        ⟨by change Multiplicative.ofAdd (2, 0) ∈ Subgroup.zpowers x
            rw [← hx2]; exact pow_mem (Subgroup.mem_zpowers x) 2,
         by change Multiplicative.ofAdd (2, 0) ∈ Subgroup.zpowers y
            rw [← hy2]; exact pow_mem (Subgroup.mem_zpowers y) 2⟩
      have hc_ne : (⟨c, hc_mem⟩ : ↥(Subgroup.zpowers x ⊓ Subgroup.zpowers y)) ≠ 1 :=
        fun h ↦ by
          have hc1 : c = 1 := congrArg Subtype.val h
          exact absurd hc1 (by decide)
      have hnt : Nontrivial ↥(Subgroup.zpowers x ⊓ Subgroup.zpowers y) := ⟨⟨_, _, hc_ne⟩⟩
      have hcard_inf : 2 ≤ Nat.card ↥(Subgroup.zpowers x ⊓ Subgroup.zpowers y) :=
        Finite.one_lt_card
      refine (min_le_left _ _).trans ?_
      rw [ncard_sdiff_subgroup, Nat.card_zpowers, hx4]
      omega

/-- No maximal subgroup (`IsCoatom`) of $\mathbb{Z}_4 \times \mathbb{Z}_2$ has order `2`. -/
theorem not_exists_isCoatom_card_two_zmod_four_prod_zmod_two :
    ¬ ∃ H : Subgroup (Multiplicative (ZMod 4 × ZMod 2)), IsCoatom H ∧ Nat.card H = 2 := by
  let G := Multiplicative (ZMod 4 × ZMod 2)
  rintro ⟨H, hcoatom, hcardH⟩
  let K : Subgroup G := (powMonoidHom 2 : G →* G).ker
  have hHK : H ≤ K := fun g hg ↦ sq_eq_one_of_mem_of_card_eq_two hcardH hg
  have hcardK : Nat.card K = 4 := by
    rw [Nat.card_eq_fintype_card]
    decide
  exact false_of_isCoatom_of_intermediate (by rw [natCard_zmodFourProdTwo]; omega)
    hcoatom hcardH hHK hcardK

private lemma natCard_zmodEight : Nat.card (Multiplicative (ZMod 8)) = 8 := by
  rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]

private lemma isCyclic_zmodEight : IsCyclic (Multiplicative (ZMod 8)) := by
  refine isCyclic_iff_exists_zpowers_eq_top.mpr ⟨Multiplicative.ofAdd 1, ?_⟩
  rw [Subgroup.eq_top_iff']
  intro g
  have hga : g = Multiplicative.ofAdd g.toAdd := rfl
  rw [hga]
  generalize g.toAdd = a
  fin_cases a
  · exact Subgroup.mem_zpowers_iff.mpr ⟨0, by decide⟩
  · exact Subgroup.mem_zpowers_iff.mpr ⟨1, by decide⟩
  · exact Subgroup.mem_zpowers_iff.mpr ⟨2, by decide⟩
  · exact Subgroup.mem_zpowers_iff.mpr ⟨3, by decide⟩
  · exact Subgroup.mem_zpowers_iff.mpr ⟨4, by decide⟩
  · exact Subgroup.mem_zpowers_iff.mpr ⟨5, by decide⟩
  · exact Subgroup.mem_zpowers_iff.mpr ⟨6, by decide⟩
  · exact Subgroup.mem_zpowers_iff.mpr ⟨7, by decide⟩

/-- The cyclic group `Multiplicative (ZMod 8)` is a finite $2$-group (of order `8`). -/
theorem isPGroup_two_zmod_eight : IsPGroup 2 (Multiplicative (ZMod 8)) := by
  have hcard : Nat.card (Multiplicative (ZMod 8)) = 2 ^ 3 := natCard_zmodEight
  exact IsPGroup.of_card hcard

/-- The cyclic $2$-group $\mathbb{Z}_8$ has difference number `0`. -/
theorem differenceNumber_zmod_eight : differenceNumber (Multiplicative (ZMod 8)) = 0 :=
  differenceNumber_eq_zero_iff.mpr isCyclic_zmodEight

/-- The cyclic $2$-group $\mathbb{Z}_8$ has no maximal cyclic subgroup of order `2` (its unique
maximal cyclic subgroup is the whole group of order `8`). -/
theorem not_exists_maximalCyclicSubgroup_card_two_zmod_eight :
    ¬ ∃ M ∈ Group.maximalCyclicSubgroups (Multiplicative (ZMod 8)), Nat.card M = 2 := by
  have : IsCyclic (Multiplicative (ZMod 8)) := isCyclic_zmodEight
  rintro ⟨M, hM, hcardM⟩
  have htop : M = ⊤ := Group.isMaximalCyclicSubgroup_iff_eq_top_of_isCyclic.mp
    (Group.mem_maximalCyclicSubgroups_iff.mp hM)
  rw [htop, Subgroup.card_top, natCard_zmodEight] at hcardM
  omega

/-- No maximal subgroup (`IsCoatom`) of $\mathbb{Z}_8$ has order `2`. -/
theorem not_exists_isCoatom_card_two_zmod_eight :
    ¬ ∃ H : Subgroup (Multiplicative (ZMod 8)), IsCoatom H ∧ Nat.card H = 2 := by
  let G := Multiplicative (ZMod 8)
  rintro ⟨H, hcoatom, hcardH⟩
  let K : Subgroup G := Subgroup.zpowers (Multiplicative.ofAdd (2 : ZMod 8))
  have hHK : H ≤ K := by
    intro g hg
    have hsq : g ^ 2 = 1 := sq_eq_one_of_mem_of_card_eq_two hcardH hg
    have hga : g = Multiplicative.ofAdd g.toAdd := rfl
    rw [hga] at hsq ⊢
    generalize g.toAdd = a at hsq ⊢
    fin_cases a
    · exact Subgroup.mem_zpowers_iff.mpr ⟨0, by decide⟩
    · exact absurd hsq (by decide)
    · exact absurd hsq (by decide)
    · exact absurd hsq (by decide)
    · exact Subgroup.mem_zpowers_iff.mpr ⟨2, by decide⟩
    · exact absurd hsq (by decide)
    · exact absurd hsq (by decide)
    · exact absurd hsq (by decide)
  have hcardK : Nat.card K = 4 := by
    rw [Nat.card_zpowers]
    exact orderOf_eq_four_of_sq_ne_one (by decide) (by decide)
  exact false_of_isCoatom_of_intermediate (by rw [natCard_zmodEight]; omega)
    hcoatom hcardH hHK hcardK

/-- The dihedral group `DihedralGroup 4` ($D_8$) is a finite $2$-group (of order `8`). -/
theorem isPGroup_two_dihedralGroup_four : IsPGroup 2 (DihedralGroup 4) := by
  have hcard : Nat.card (DihedralGroup 4) = 2 ^ 3 := by rw [DihedralGroup.nat_card]; rfl
  exact IsPGroup.of_card hcard

/-- The non-abelian dihedral $2$-group `DihedralGroup 4` ($D_8$) has difference number `1`. -/
theorem differenceNumber_dihedralGroup_four : differenceNumber (DihedralGroup 4) = 1 :=
  differenceNumber_dihedralGroup (by omega)

/-- No maximal subgroup (`IsCoatom`) of `DihedralGroup 4` ($D_8$) has order `2`. -/
theorem not_exists_isCoatom_card_two_dihedralGroup_four :
    ¬ ∃ H : Subgroup (DihedralGroup 4), IsCoatom H ∧ Nat.card H = 2 := by
  rintro ⟨H, hcoatom, hcardH⟩
  have hG8 : 4 < Nat.card (DihedralGroup 4) := by rw [DihedralGroup.nat_card]; omega
  by_cases hle : H ≤ TauCeti.dihedralRotations 4
  · exact false_of_isCoatom_of_intermediate hG8 hcoatom hcardH hle
      (TauCeti.card_dihedralRotations 4)
  · obtain ⟨-, j, hj, -⟩ := DihedralGroup.subgroup_closure_r_sr (by omega) hle
    have hsub : (Subgroup.zpowers (DihedralGroup.sr j) : Set (DihedralGroup 4)) ⊆
        (H : Set (DihedralGroup 4)) :=
      Subgroup.zpowers_le.mpr hj
    have hncard : (H : Set (DihedralGroup 4)).ncard ≤
        (Subgroup.zpowers (DihedralGroup.sr j) : Set (DihedralGroup 4)).ncard := by
      rw [← Nat.card_coe_set_eq (H : Set (DihedralGroup 4)),
        ← Nat.card_coe_set_eq (Subgroup.zpowers (DihedralGroup.sr j) : Set (DihedralGroup 4))]
      change Nat.card H ≤ Nat.card (Subgroup.zpowers (DihedralGroup.sr j))
      rw [hcardH, Nat.card_zpowers, DihedralGroup.orderOf_sr]
    have hHeq : Subgroup.zpowers (DihedralGroup.sr j) = H :=
      SetLike.coe_injective (Set.eq_of_subset_of_ncard_le hsub hncard (Set.toFinite _))
    let K : Subgroup (DihedralGroup 4) := DihedralGroup.dihedralSubgroup 4 2 j
    have hHK : H ≤ K :=
      hHeq ▸ Subgroup.zpowers_le.mpr (DihedralGroup.sr_mem_dihedralSubgroup 4 2 j)
    have hcardK : Nat.card K = 4 :=
      DihedralGroup.natCard_dihedralSubgroup (by omega) (by omega) j
    exact false_of_isCoatom_of_intermediate hG8 hcoatom hcardH hHK hcardK

/-- The dihedral $2$-group `DihedralGroup 4` ($D_8$) possesses a maximal cyclic subgroup of order
`2` (for instance $\langle sr_0 \rangle$). -/
theorem exists_maximalCyclicSubgroup_card_two_dihedralGroup_four :
    ∃ M ∈ Group.maximalCyclicSubgroups (DihedralGroup 4), Nat.card M = 2 :=
  ⟨Subgroup.zpowers (DihedralGroup.sr 0),
    (mem_maximalCyclicSubgroups_dihedralGroup_iff (by omega)).mpr (Or.inr ⟨0, rfl⟩),
    by rw [Nat.card_zpowers, DihedralGroup.orderOf_sr]⟩

end FiniteTwoGroupWitnesses

end Papers.arxiv_2310_11809
