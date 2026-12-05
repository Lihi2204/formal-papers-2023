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

public import Papers.arxiv_2310_11809.CyclicSeparability
public import Papers.arxiv_2310_11809.ProperPowerGraph

/-!
# Equality of Vertex Connectivity and Cyclic Vertex Connectivity of Power Graphs of $p$-Groups

This module formalizes the characterization of finite $p$-groups whose power graphs (and enhanced
power graphs) have equal vertex connectivity and cyclic vertex connectivity, together with
intended-domain witnesses separating all prime regimes, from Ramesh Prasad Panda,
*"Characterizations of $p$-groups whose power graphs satisfy certain connectivity conditions"*
(`arXiv:2310.11809`), under standard Lean axioms:

1. **Equality of vertex connectivity and cyclic vertex connectivity on finite $p$-groups**: proves
   the six-way equivalence (`List.TFAE` and pairwise `↔` theorems) connecting
   `(Group.powerGraph G).vertexConnectivity = cyclicVertexConnectivity (Group.powerGraph G)`,
   both connectivities equaling `1`,
   `cyclicVertexConnectivity (Group.powerGraph G) = 1`,
   `IsCyclicVertexCutset (Group.powerGraph G) {1}`, the existence of two maximal cyclic subgroups
   of order at least `4` with trivial intersection, and the prime-split characterization for
   `3 < p` versus `p = 2 ∨ p = 3`.
2. **Coincidence with cyclic separability for primes $p > 3$**: shows that when `3 < p`, equality
   of vertex connectivity and cyclic vertex connectivity of `Group.powerGraph G` is equivalent to
   cyclic separability of `Group.powerGraph G` (both reducing to `¬ IsCyclic G`).
3. **Enhanced power graph consequence**: transfers the equality characterization, unit cyclic
   vertex connectivity characterization, singleton-identity cyclic cutset characterization, and
   `List.TFAE` equivalence to `Group.enhancedPowerGraph G` for any finite $p$-group `G`.
4. **Intended-domain witnesses across all prime regimes**: exhibits concrete non-degenerate finite
   $p$-groups realizing every regime:
   - $p = 5 > 3$: `Multiplicative (ZMod 5 × ZMod 5)` (order `25`) has equal connectivities;
   - $p = 3$: `Multiplicative (ZMod 9 × ZMod 9)` (order `81`) has equal connectivities, whereas
     `Multiplicative (ZMod 9 × ZMod 3)` (order `27`) has a cyclically separable power graph with
     strictly unequal vertex and cyclic vertex connectivities;
   - $p = 2$: `Multiplicative (ZMod 4 × ZMod 4)` (order `16`) has equal connectivities, whereas
     `Multiplicative (ZMod 8 × ZMod 2)` (order `16`) has a cyclically separable power graph with
     strictly unequal vertex and cyclic vertex connectivities.

## Main declarations

In `namespace Papers.arxiv_2310_11809`:

- `isCyclicVertexCutset_singleton_one_powerGraph_iff_exists_four_le`,
  `isCyclicVertexCutset_singleton_one_powerGraph_iff`,
  `cyclicVertexConnectivity_powerGraph_eq_one_iff`,
  `vertexConnectivity_powerGraph_eq_cyclicVertexConnectivity_iff`,
  `vertexConnectivity_powerGraph_eq_cyclicVertexConnectivity_tfae`,
  `vertexConnectivity_powerGraph_eq_cyclicVertexConnectivity_iff_of_three_lt`.
- `isCyclicVertexCutset_singleton_one_enhancedPowerGraph_iff`,
  `cyclicVertexConnectivity_enhancedPowerGraph_eq_one_iff`,
  `vertexConnectivity_enhancedPowerGraph_eq_cyclicVertexConnectivity_iff`,
  `vertexConnectivity_enhancedPowerGraph_eq_cyclicVertexConnectivity_tfae`.
- `isPGroup_five_zmod_five_prod_zmod_five`, `not_isCyclic_zmod_five_prod_zmod_five`,
  `vertexConnectivity_powerGraph_eq_cyclicVertexConnectivity_zmod_five_prod_zmod_five`.
- `isPGroup_three_zmod_nine_prod_zmod_nine`,
  `vertexConnectivity_powerGraph_eq_cyclicVertexConnectivity_zmod_nine_prod_zmod_nine`,
  `isPGroup_three_zmod_nine_prod_zmod_three`,
  `isCyclicallySeparable_powerGraph_zmod_nine_prod_zmod_three`,
  `vertexConnectivity_powerGraph_ne_cyclicVertexConnectivity_zmod_nine_prod_zmod_three`,
  `exists_isPGroup_three_isCyclicallySeparable_and_vertexConnectivity_ne`.
- `isPGroup_two_zmod_four_prod_zmod_four`,
  `vertexConnectivity_powerGraph_eq_cyclicVertexConnectivity_zmod_four_prod_zmod_four`,
  `isPGroup_two_zmod_eight_prod_zmod_two`,
  `isCyclicallySeparable_powerGraph_zmod_eight_prod_zmod_two`,
  `vertexConnectivity_powerGraph_ne_cyclicVertexConnectivity_zmod_eight_prod_zmod_two`,
  `exists_isPGroup_two_isCyclicallySeparable_and_vertexConnectivity_ne`.

## Source correspondence

- Section 1, `main.tex` lines 102–110, and Section 2, `main.tex` lines 268–294 (Theorem 1.2
  `\label{mainthm2}`): `isCyclicVertexCutset_singleton_one_powerGraph_iff_exists_four_le`,
  `isCyclicVertexCutset_singleton_one_powerGraph_iff`,
  `cyclicVertexConnectivity_powerGraph_eq_one_iff`,
  `vertexConnectivity_powerGraph_eq_cyclicVertexConnectivity_iff`,
  `vertexConnectivity_powerGraph_eq_cyclicVertexConnectivity_tfae`.
- Section 1, `main.tex` lines 114–116 (Remark 1.3, second part):
  `isCyclicVertexCutset_singleton_one_enhancedPowerGraph_iff`,
  `cyclicVertexConnectivity_enhancedPowerGraph_eq_one_iff`,
  `vertexConnectivity_enhancedPowerGraph_eq_cyclicVertexConnectivity_iff`,
  `vertexConnectivity_enhancedPowerGraph_eq_cyclicVertexConnectivity_tfae`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2310_11809

/-! ### 1. Structural Helpers for Singleton Cyclic Cutsets and Disjoint Maximal Cyclic Subgroups -/

section StructuralHelpers

private lemma card_subgroup_eq_prime_pow {G : Type*} [Group G] [Finite G] {p : ℕ} (hp : p.Prime)
    (hG : IsPGroup p G) (H : Subgroup G) : ∃ a : ℕ, Nat.card H = p ^ a := by
  have : Fact p.Prime := ⟨hp⟩
  exact IsPGroup.iff_card.mp (hG.to_subgroup H)

private lemma subgroup_eq_of_card_eq_in_cyclic {G : Type*} [Group G] [Finite G]
    {M H K : Subgroup G} (hM : IsCyclic M) (hHM : H ≤ M) (hKM : K ≤ M)
    (hcard : Nat.card H = Nat.card K) : H = K := by
  have : IsCyclic ↥M := hM
  have hHM_card : Nat.card ↥(H.subgroupOf M) = Nat.card H :=
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe hHM).toEquiv
  have hKM_card : Nat.card ↥(K.subgroupOf M) = Nat.card K :=
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe hKM).toEquiv
  have hsub : H.subgroupOf M = K.subgroupOf M :=
    IsCyclic.subgroup_eq_iff_card_eq.mpr (hHM_card.trans (hcard.trans hKM_card.symm))
  calc
    H = (H.subgroupOf M).map M.subtype := (Subgroup.map_subgroupOf_eq_of_le hHM).symm
    _ = (K.subgroupOf M).map M.subtype := congrArg (Subgroup.map M.subtype) hsub
    _ = K := Subgroup.map_subgroupOf_eq_of_le hKM

private lemma exists_subgroup_card_eq_prime_of_nontrivial {G : Type*} [Group G] [Finite G]
    {p : ℕ} (hp : p.Prime) (hG : IsPGroup p G) {L : Subgroup G} (hL : L ≠ ⊥) :
    ∃ H : Subgroup G, Nat.card H = p ∧ H ≤ L := by
  have : Fact p.Prime := ⟨hp⟩
  have hnt : Nontrivial ↥L := (Subgroup.bot_or_nontrivial L).resolve_left hL
  obtain ⟨a, ha⟩ := card_subgroup_eq_prime_pow hp hG L
  have ha_pos : 1 ≤ a := by
    have hgt : 1 < Nat.card L := Finite.one_lt_card
    by_contra! ha0
    have ha_eq : a = 0 := by omega
    rw [ha_eq, pow_zero] at ha
    omega
  have hdvd : p ∣ Nat.card L := by
    rw [ha]
    exact dvd_pow_self p (by omega)
  obtain ⟨x, hx_ord⟩ := exists_prime_orderOf_dvd_card' (G := ↥L) p hdvd
  have hxG_ord : orderOf (x : G) = p := (Subgroup.orderOf_coe x).trans hx_ord
  exact ⟨Subgroup.zpowers (x : G), (Nat.card_zpowers (x : G)).trans hxG_ord,
    Subgroup.zpowers_le.mpr x.2⟩

private lemma prime_order_subgroup_le_zpowers_of_mem_cyclic {G : Type*} [Group G] [Finite G]
    {p : ℕ} (hp : p.Prime) (hG : IsPGroup p G) {M H : Subgroup G} (hM : IsCyclic M)
    (hHcard : Nat.card H = p) (hHM : H ≤ M) {u : G} (huM : u ∈ M) (hu1 : u ≠ 1) :
    H ≤ Subgroup.zpowers u := by
  have hz_ne_bot : Subgroup.zpowers u ≠ ⊥ := fun hbot ↦
    hu1 (Subgroup.mem_bot.mp (hbot ▸ Subgroup.mem_zpowers u))
  obtain ⟨K, hKcard, hKu⟩ := exists_subgroup_card_eq_prime_of_nontrivial hp hG hz_ne_bot
  have hKM : K ≤ M := hKu.trans (Subgroup.zpowers_le.mpr huM)
  have hHK : H = K := subgroup_eq_of_card_eq_in_cyclic hM hHM hKM (hHcard.trans hKcard.symm)
  exact hHK ▸ hKu

private lemma walk_properPowerGraph_mem_of_card_prime {G : Type*} [Group G] [Finite G]
    {M : Subgroup G} (hM : M ∈ Group.maximalCyclicSubgroups G)
    (hprime : (Nat.card M).Prime) {u v : ({1}ᶜ : Set G)} (huM : u.1 ∈ M)
    (q : (properPowerGraph G).Walk u v) : v.1 ∈ (M : Set G) \ {1} := by
  induction q with
  | @nil a => exact ⟨huM, Set.mem_singleton_iff.not.mpr (Set.mem_compl_singleton_iff.mp a.2)⟩
  | @cons a b c hadj rest ih =>
    have ha1 : a.1 ≠ 1 := Set.mem_compl_singleton_iff.mp a.2
    have hdvd : orderOf a.1 ∣ Nat.card M := by
      let aM : M := ⟨a.1, huM⟩
      have hdvdM : orderOf aM ∣ Nat.card M := orderOf_dvd_natCard aM
      rwa [← Subgroup.orderOf_coe aM] at hdvdM
    have hord : orderOf a.1 = Nat.card M :=
      (hprime.eq_one_or_self_of_dvd _ hdvd).resolve_left (mt orderOf_eq_one_iff.mp ha1)
    have hzpow : Subgroup.zpowers a.1 = M :=
      Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr huM)
        (by rw [Nat.card_zpowers, hord])
    have hmax : Group.IsMaximalCyclicSubgroup (Subgroup.zpowers a.1) :=
      hzpow.symm ▸ Group.mem_maximalCyclicSubgroups_iff.mp hM
    have hbM : b.1 ∈ M := by
      rw [← hzpow]
      exact Group.mem_zpowers_of_isMaximalCyclicSubgroup_of_enhancedPowerGraph_adj hmax
        (Group.powerGraph_le_enhancedPowerGraph G (properPowerGraph_adj.mp hadj))
    exact ih hbM

private lemma four_le_card_of_mem_nonAcyclic_component {G : Type*} [Group G] [Finite G]
    {C : (properPowerGraph G).ConnectedComponent} (hC : ¬ C.toSimpleGraph.IsAcyclic)
    {u : ({1}ᶜ : Set G)} (huC : u ∈ C) {M : Subgroup G}
    (hM : M ∈ Group.maximalCyclicSubgroups G) (huM : u.1 ∈ M) : 4 ≤ Nat.card M := by
  by_contra! hlt
  have hu1 : u.1 ≠ 1 := Set.mem_compl_singleton_iff.mp u.2
  have hntM : Nontrivial ↥M :=
    ⟨⟨⟨u.1, huM⟩, 1, fun h ↦ hu1 (congrArg Subtype.val h)⟩⟩
  have h2 : 2 ≤ Nat.card M := Finite.one_lt_card
  have hprime : (Nat.card M).Prime := by
    have hcases : Nat.card M = 2 ∨ Nat.card M = 3 := by omega
    rcases hcases with h | h <;> rw [h] <;> decide
  have himg_sub : Subtype.val '' C.supp ⊆ (M : Set G) \ {1} := by
    rintro w ⟨v, hvC, rfl⟩
    have heq_u : (properPowerGraph G).connectedComponentMk u = C := huC
    have heq_v : (properPowerGraph G).connectedComponentMk v = C := hvC
    obtain ⟨q⟩ := SimpleGraph.ConnectedComponent.exact (heq_u.trans heq_v.symm)
    exact walk_properPowerGraph_mem_of_card_prime hM hprime huM q
  have h3 : 3 ≤ C.supp.ncard := three_le_ncard_supp_of_not_isAcyclic hC
  have hle2 : C.supp.ncard ≤ 2 := by
    calc
      C.supp.ncard = (Subtype.val '' C.supp).ncard :=
        (Set.ncard_image_of_injective C.supp Subtype.val_injective).symm
      _ ≤ ((M : Set G) \ {1}).ncard := Set.ncard_le_ncard himg_sub (Set.toFinite _)
      _ = Nat.card M - 1 := by
        rw [Set.ncard_sdiff (Set.singleton_subset_iff.mpr M.one_mem) (Set.toFinite _),
          ← Nat.card_coe_set_eq (M : Set G), Set.ncard_singleton]
        rfl
      _ ≤ 2 := by omega
  omega

private lemma exists_four_le_of_isCyclicVertexCutset_singleton_one
    {G : Type*} [Group G] [Finite G] {p : ℕ} (hp : p.Prime) (hG : IsPGroup p G)
    (hcut : IsCyclicVertexCutset (Group.powerGraph G) {1}) :
    ∃ M ∈ Group.maximalCyclicSubgroups G,
      ∃ N ∈ Group.maximalCyclicSubgroups G,
        M ⊓ N = ⊥ ∧ 4 ≤ Nat.card M ∧ 4 ≤ Nat.card N := by
  rw [isCyclicVertexCutset_iff_exists_components, ← properPowerGraph_def] at hcut
  obtain ⟨C₁, C₂, hCne, hC₁, hC₂⟩ := hcut
  obtain ⟨u₁, hu₁⟩ := C₁.nonempty_supp
  obtain ⟨u₂, hu₂⟩ := C₂.nonempty_supp
  rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hu₁ hu₂
  obtain ⟨z₁, hz₁, hu₁M₁⟩ := Group.exists_isMaximalCyclicSubgroup_mem_zpowers u₁.1
  obtain ⟨z₂, hz₂, hu₂M₂⟩ := Group.exists_isMaximalCyclicSubgroup_mem_zpowers u₂.1
  let M₁ : Subgroup G := Subgroup.zpowers z₁
  let M₂ : Subgroup G := Subgroup.zpowers z₂
  have hM₁ : M₁ ∈ Group.maximalCyclicSubgroups G := Group.mem_maximalCyclicSubgroups_iff.mpr hz₁
  have hM₂ : M₂ ∈ Group.maximalCyclicSubgroups G := Group.mem_maximalCyclicSubgroups_iff.mpr hz₂
  have hcard₁ : 4 ≤ Nat.card M₁ := four_le_card_of_mem_nonAcyclic_component hC₁ hu₁ hM₁ hu₁M₁
  have hcard₂ : 4 ≤ Nat.card M₂ := four_le_card_of_mem_nonAcyclic_component hC₂ hu₂ hM₂ hu₂M₂
  refine ⟨M₁, hM₁, M₂, hM₂, ?_, hcard₁, hcard₂⟩
  by_contra hinf_ne
  obtain ⟨H, hHcard, hHinf⟩ := exists_subgroup_card_eq_prime_of_nontrivial hp hG hinf_ne
  have hHu₁ : H ≤ Subgroup.zpowers u₁.1 :=
    prime_order_subgroup_le_zpowers_of_mem_cyclic hp hG hz₁.isCyclic hHcard
      (hHinf.trans inf_le_left) hu₁M₁ (Set.mem_compl_singleton_iff.mp u₁.2)
  have hHu₂ : H ≤ Subgroup.zpowers u₂.1 :=
    prime_order_subgroup_le_zpowers_of_mem_cyclic hp hG hz₂.isCyclic hHcard
      (hHinf.trans inf_le_right) hu₂M₂ (Set.mem_compl_singleton_iff.mp u₂.2)
  have hr : (properPowerGraph G).Reachable u₁ u₂ :=
    (reachable_properPowerGraph_iff_exists_subgroup_card_eq_prime hp hG).mpr
      ⟨H, hHcard, hHu₁, hHu₂⟩
  have heq₁ : (properPowerGraph G).connectedComponentMk u₁ = C₁ := hu₁
  have heq₂ : (properPowerGraph G).connectedComponentMk u₂ = C₂ := hu₂
  exact hCne (heq₁.symm.trans ((SimpleGraph.ConnectedComponent.sound hr).trans heq₂))

private lemma exists_cycle_in_properPowerGraph_of_four_le_orderOf {G : Type*} [Group G]
    {g : G} (hg4 : 4 ≤ orderOf g) :
    ∃ hg1 : g ∈ ({1}ᶜ : Set G),
      ∃ c : ((Group.powerGraph G).induce ({1}ᶜ : Set G)).Walk ⟨g, hg1⟩ ⟨g, hg1⟩, c.IsCycle := by
  have hg_ne_one : g ≠ 1 := fun h ↦ by rw [h, orderOf_one] at hg4; omega
  have hg2_ne_one : g ^ 2 ≠ 1 := fun h ↦ by
    have hle := orderOf_le_of_pow_eq_one (by omega) h; omega
  have hginv_ne_one : g⁻¹ ≠ 1 := inv_ne_one.mpr hg_ne_one
  have hg_ne_g2 : g ≠ g ^ 2 := fun h ↦ hg_ne_one <| by
    calc
      g = g ^ 2 * g⁻¹ := by rw [sq, mul_inv_cancel_right]
      _ = g * g⁻¹ := by rw [← h]
      _ = 1 := mul_inv_cancel g
  have hg2_ne_ginv : g ^ 2 ≠ g⁻¹ := fun h ↦ by
    have h3 : g ^ 3 = 1 := by
      calc
        g ^ 3 = g ^ 2 * g := pow_succ g 2
        _ = g⁻¹ * g := by rw [h]
        _ = 1 := inv_mul_cancel g
    have hle := orderOf_le_of_pow_eq_one (by omega) h3
    omega
  have hginv_ne_g : g⁻¹ ≠ g := fun h ↦ hg2_ne_one <| by
    calc
      g ^ 2 = g * g := sq g
      _ = g * g⁻¹ := congrArg (g * ·) h.symm
      _ = 1 := mul_inv_cancel g
  have hgT : g ∈ ({1}ᶜ : Set G) := Set.mem_compl_singleton_iff.mpr hg_ne_one
  have hg2T : g ^ 2 ∈ ({1}ᶜ : Set G) := Set.mem_compl_singleton_iff.mpr hg2_ne_one
  have hginvT : g⁻¹ ∈ ({1}ᶜ : Set G) := Set.mem_compl_singleton_iff.mpr hginv_ne_one
  have hadj1 : (Group.powerGraph G).Adj g (g ^ 2) :=
    Group.powerGraph_adj.mpr ⟨hg_ne_g2, Or.inr (pow_mem (Subgroup.mem_zpowers g) 2)⟩
  have hadj2 : (Group.powerGraph G).Adj (g ^ 2) g⁻¹ := by
    refine Group.powerGraph_adj.mpr ⟨hg2_ne_ginv, Or.inl ?_⟩
    rw [Subgroup.zpowers_inv]
    exact pow_mem (Subgroup.mem_zpowers g) 2
  have hadj3 : (Group.powerGraph G).Adj g⁻¹ g :=
    Group.powerGraph_adj.mpr ⟨hginv_ne_g, Or.inl (inv_mem (Subgroup.mem_zpowers g))⟩
  exact ⟨hgT, exists_isCycle_induce_of_triangle hgT hg2T hginvT hadj1 hadj2 hadj3⟩

private lemma isCyclicVertexCutset_singleton_one_of_exists_four_le
    {G : Type*} [Group G] [Finite G] {p : ℕ} (hp : p.Prime) (hG : IsPGroup p G)
    (hex : ∃ M ∈ Group.maximalCyclicSubgroups G,
      ∃ N ∈ Group.maximalCyclicSubgroups G,
        M ⊓ N = ⊥ ∧ 4 ≤ Nat.card M ∧ 4 ≤ Nat.card N) :
    IsCyclicVertexCutset (Group.powerGraph G) {1} := by
  obtain ⟨M, hM, N, hN, hinf, hM4, hN4⟩ := hex
  obtain ⟨g₁, rfl⟩ :=
    M.isCyclic_iff_exists_zpowers_eq.mp (Group.mem_maximalCyclicSubgroups_iff.mp hM).isCyclic
  obtain ⟨g₂, rfl⟩ :=
    N.isCyclic_iff_exists_zpowers_eq.mp (Group.mem_maximalCyclicSubgroups_iff.mp hN).isCyclic
  rw [Nat.card_zpowers] at hM4 hN4
  obtain ⟨hg₁, c₁, hc₁⟩ := exists_cycle_in_properPowerGraph_of_four_le_orderOf hM4
  obtain ⟨hg₂, c₂, hc₂⟩ := exists_cycle_in_properPowerGraph_of_four_le_orderOf hN4
  rw [isCyclicVertexCutset_iff_exists_cycles]
  refine ⟨⟨g₁, hg₁⟩, ⟨g₂, hg₂⟩, ?_, ⟨c₁, hc₁⟩, ⟨c₂, hc₂⟩⟩
  rw [← properPowerGraph_def]
  exact not_reachable_properPowerGraph_of_inf_eq_bot hp hG hinf
    (Subgroup.mem_zpowers g₁) (Subgroup.mem_zpowers g₂)

private lemma prime_split_of_exists_four_le {G : Type*} [Group G] {p : ℕ}
    (hp : p.Prime)
    (hex : ∃ M ∈ Group.maximalCyclicSubgroups G,
      ∃ N ∈ Group.maximalCyclicSubgroups G,
        M ⊓ N = ⊥ ∧ 4 ≤ Nat.card M ∧ 4 ≤ Nat.card N) :
    (3 < p ∧ ¬ IsCyclic G) ∨
    ((p = 2 ∨ p = 3) ∧
      ∃ M ∈ Group.maximalCyclicSubgroups G,
        ∃ N ∈ Group.maximalCyclicSubgroups G,
          M ⊓ N = ⊥ ∧ p < Nat.card M ∧ p < Nat.card N) := by
  obtain ⟨M, hM, N, hN, hinf, hM4, hN4⟩ := hex
  have hMN : M ≠ N := by
    rintro rfl
    rw [inf_idem] at hinf
    rw [hinf, Subgroup.card_bot] at hM4
    omega
  have hncyc : ¬ IsCyclic G := fun hcyc ↦ by
    have : IsCyclic G := hcyc
    have hMtop : M = ⊤ := Group.isMaximalCyclicSubgroup_iff_eq_top_of_isCyclic.mp
      (Group.mem_maximalCyclicSubgroups_iff.mp hM)
    have hNtop : N = ⊤ := Group.isMaximalCyclicSubgroup_iff_eq_top_of_isCyclic.mp
      (Group.mem_maximalCyclicSubgroups_iff.mp hN)
    exact hMN (hMtop.trans hNtop.symm)
  have hp_cases : p = 2 ∨ p = 3 ∨ 3 < p := by
    have h2 : 2 ≤ p := hp.two_le
    omega
  rcases hp_cases with rfl | rfl | hp3
  · exact Or.inr ⟨Or.inl rfl, M, hM, N, hN, hinf, by omega, by omega⟩
  · exact Or.inr ⟨Or.inr rfl, M, hM, N, hN, hinf, by omega, by omega⟩
  · exact Or.inl ⟨hp3, hncyc⟩

private lemma exists_four_le_of_prime_split {G : Type*} [Group G] [Finite G] {p : ℕ}
    (hp : p.Prime) (hG : IsPGroup p G)
    (hcond : (3 < p ∧ ¬ IsCyclic G) ∨
      ((p = 2 ∨ p = 3) ∧
        ∃ M ∈ Group.maximalCyclicSubgroups G,
          ∃ N ∈ Group.maximalCyclicSubgroups G,
            M ⊓ N = ⊥ ∧ p < Nat.card M ∧ p < Nat.card N)) :
    ∃ M ∈ Group.maximalCyclicSubgroups G,
      ∃ N ∈ Group.maximalCyclicSubgroups G,
        M ⊓ N = ⊥ ∧ 4 ≤ Nat.card M ∧ 4 ≤ Nat.card N := by
  rcases hcond with ⟨hp3, hncyc⟩ | ⟨hp23, M, hM, N, hN, hinf, hMp, hNp⟩
  · have hp5 : 5 ≤ p := by
      by_cases hp4 : p = 4
      · exact absurd (hp4 ▸ hp) (by decide)
      · omega
    have hnt : Nontrivial G := not_subsingleton_iff_nontrivial.mp fun hsub ↦
      hncyc (@isCyclic_of_subsingleton G _ hsub)
    have hnquat : ¬ IsGeneralizedQuaternionGroup G :=
      not_isGeneralizedQuaternionGroup_of_isPGroup_of_ne_two hp hG (by omega)
    have hnuniq : ¬ ∃! H : Subgroup G, Nat.card H = p := by
      rw [existsUnique_subgroup_card_eq_prime_iff_isCyclic_or_isGeneralizedQuaternionGroup hp hG]
      exact not_or.mpr ⟨hncyc, hnquat⟩
    have htop_ne_bot : (⊤ : Subgroup G) ≠ ⊥ := top_ne_bot
    obtain ⟨K₁, hK₁_card, -⟩ := exists_subgroup_card_eq_prime_of_nontrivial hp hG htop_ne_bot
    have hex_K₂ : ∃ K₂ : Subgroup G, Nat.card K₂ = p ∧ K₂ ≠ K₁ := by
      by_contra! hall
      exact hnuniq ⟨K₁, hK₁_card, hall⟩
    obtain ⟨K₂, hK₂_card, hK₂_ne⟩ := hex_K₂
    have : Fact p.Prime := ⟨hp⟩
    have hK₁_cyc : IsCyclic K₁ := isCyclic_of_prime_card hK₁_card
    have hK₂_cyc : IsCyclic K₂ := isCyclic_of_prime_card hK₂_card
    obtain ⟨M₁, hM₁_max, hK₁M₁⟩ := Group.exists_isMaximalCyclicSubgroup_le hK₁_cyc
    obtain ⟨M₂, hM₂_max, hK₂M₂⟩ := Group.exists_isMaximalCyclicSubgroup_le hK₂_cyc
    have hM₁_card : 4 ≤ Nat.card M₁ := by
      have hle : Nat.card K₁ ≤ Nat.card M₁ := Subgroup.card_le_of_le hK₁M₁
      omega
    have hM₂_card : 4 ≤ Nat.card M₂ := by
      have hle : Nat.card K₂ ≤ Nat.card M₂ := Subgroup.card_le_of_le hK₂M₂
      omega
    refine ⟨M₁, Group.mem_maximalCyclicSubgroups_iff.mpr hM₁_max,
      M₂, Group.mem_maximalCyclicSubgroups_iff.mpr hM₂_max, ?_, hM₁_card, hM₂_card⟩
    by_contra hinf_ne
    obtain ⟨K, hK_card, hK_inf⟩ := exists_subgroup_card_eq_prime_of_nontrivial hp hG hinf_ne
    have hKK₁ : K = K₁ := subgroup_eq_of_card_eq_in_cyclic hM₁_max.isCyclic
      (hK_inf.trans inf_le_left) hK₁M₁ (hK_card.trans hK₁_card.symm)
    have hKK₂ : K = K₂ := subgroup_eq_of_card_eq_in_cyclic hM₂_max.isCyclic
      (hK_inf.trans inf_le_right) hK₂M₂ (hK_card.trans hK₂_card.symm)
    exact hK₂_ne (hKK₂.symm.trans hKK₁)
  · rcases hp23 with rfl | rfl
    · obtain ⟨a, ha⟩ := card_subgroup_eq_prime_pow hp hG M
      obtain ⟨b, hb⟩ := card_subgroup_eq_prime_pow hp hG N
      have hM4 : 4 ≤ Nat.card M := by
        have ha2 : 2 ≤ a := by
          by_contra! ha1
          interval_cases a <;> rw [ha] at hMp <;> norm_num at hMp
        calc
          4 = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ a := Nat.pow_le_pow_right (by omega) ha2
          _ = Nat.card M := ha.symm
      have hN4 : 4 ≤ Nat.card N := by
        have hb2 : 2 ≤ b := by
          by_contra! hb1
          interval_cases b <;> rw [hb] at hNp <;> norm_num at hNp
        calc
          4 = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ b := Nat.pow_le_pow_right (by omega) hb2
          _ = Nat.card N := hb.symm
      exact ⟨M, hM, N, hN, hinf, hM4, hN4⟩
    · exact ⟨M, hM, N, hN, hinf, by omega, by omega⟩

end StructuralHelpers

/-! ### 2. Main Characterizations of Equal Vertex and Cyclic Vertex Connectivities -/

section EqualConnectivities

/-- For any prime `p` and finite `p`-group `G`, `{1}` is a cyclic vertex cutset of
`Group.powerGraph G` if and only if `G` possesses two maximal cyclic subgroups of order at least
`4` with trivial intersection. -/
theorem isCyclicVertexCutset_singleton_one_powerGraph_iff_exists_four_le
    {G : Type*} [Group G] [Finite G] {p : ℕ} (hp : p.Prime) (hG : IsPGroup p G) :
    IsCyclicVertexCutset (Group.powerGraph G) {1} ↔
      ∃ M ∈ Group.maximalCyclicSubgroups G,
        ∃ N ∈ Group.maximalCyclicSubgroups G,
          M ⊓ N = ⊥ ∧ 4 ≤ Nat.card M ∧ 4 ≤ Nat.card N :=
  ⟨exists_four_le_of_isCyclicVertexCutset_singleton_one hp hG,
   isCyclicVertexCutset_singleton_one_of_exists_four_le hp hG⟩

/-- For any prime `p` and finite `p`-group `G`, `{1}` is a cyclic vertex cutset of
`Group.powerGraph G` if and only if either `3 < p` and `G` is non-cyclic, or `p ∈ {2, 3}` and `G`
possesses at least two maximal cyclic subgroups of order strictly greater than `p` with trivial
intersection. -/
theorem isCyclicVertexCutset_singleton_one_powerGraph_iff
    {G : Type*} [Group G] [Finite G] {p : ℕ} (hp : p.Prime) (hG : IsPGroup p G) :
    IsCyclicVertexCutset (Group.powerGraph G) {1} ↔
      (3 < p ∧ ¬ IsCyclic G) ∨
      ((p = 2 ∨ p = 3) ∧
        ∃ M ∈ Group.maximalCyclicSubgroups G,
          ∃ N ∈ Group.maximalCyclicSubgroups G,
            M ⊓ N = ⊥ ∧ p < Nat.card M ∧ p < Nat.card N) := by
  rw [isCyclicVertexCutset_singleton_one_powerGraph_iff_exists_four_le hp hG]
  exact ⟨prime_split_of_exists_four_le hp, exists_four_le_of_prime_split hp hG⟩

/-- Equivalence (`List.TFAE`) on a finite `p`-group `G` between equality of vertex connectivity and
cyclic vertex connectivity of `Group.powerGraph G`, both connectivities equaling `1`, unit cyclic
vertex connectivity, `{1}` being a cyclic vertex cutset, existence of two maximal cyclic subgroups
of order at least `4` with trivial intersection, and the prime-split maximal-cyclic-subgroup
characterization. -/
theorem vertexConnectivity_powerGraph_eq_cyclicVertexConnectivity_tfae
    {G : Type*} [Group G] [Finite G] {p : ℕ} (hp : p.Prime) (hG : IsPGroup p G) :
    List.TFAE [
      (Group.powerGraph G).vertexConnectivity =
        cyclicVertexConnectivity (Group.powerGraph G),
      (Group.powerGraph G).vertexConnectivity = 1 ∧
        cyclicVertexConnectivity (Group.powerGraph G) = 1,
      cyclicVertexConnectivity (Group.powerGraph G) = 1,
      IsCyclicVertexCutset (Group.powerGraph G) {1},
      ∃ M ∈ Group.maximalCyclicSubgroups G,
        ∃ N ∈ Group.maximalCyclicSubgroups G,
          M ⊓ N = ⊥ ∧ 4 ≤ Nat.card M ∧ 4 ≤ Nat.card N,
      (3 < p ∧ ¬ IsCyclic G) ∨
      ((p = 2 ∨ p = 3) ∧
        ∃ M ∈ Group.maximalCyclicSubgroups G,
          ∃ N ∈ Group.maximalCyclicSubgroups G,
            M ⊓ N = ⊥ ∧ p < Nat.card M ∧ p < Nat.card N)] := by
  tfae_have 1 → 3 := fun heq ↦ by
    have hc_ne_top : cyclicVertexConnectivity (Group.powerGraph G) ≠ ⊤ :=
      heq ▸ (Group.powerGraph G).vertexConnectivity_ne_top
    have hsep : IsCyclicallySeparable (Group.powerGraph G) :=
      cyclicVertexConnectivity_ne_top_iff.mp hc_ne_top
    have h3 : 3 ≤ differenceNumber G :=
      (isCyclicallySeparable_powerGraph_iff_three_le_differenceNumber hp hG).mp hsep
    have hncyc : ¬ IsCyclic G := one_le_differenceNumber_iff.mp (by omega)
    have hnquat : ¬ IsGeneralizedQuaternionGroup G := fun hQ ↦ by
      have h2 := hQ.differenceNumber_eq_two
      omega
    have hvc1 : (Group.powerGraph G).vertexConnectivity = 1 :=
      vertexConnectivity_powerGraph_eq_one_of_not_isCyclic_not_isGeneralizedQuaternionGroup
        hp hG hncyc hnquat
    exact heq.symm.trans hvc1
  tfae_have 3 → 4 := fun hc1 ↦ by
    have hc_ne_top : cyclicVertexConnectivity (Group.powerGraph G) ≠ ⊤ := by simp [hc1]
    obtain ⟨S, hS, hSenc⟩ :=
      exists_isCyclicVertexCutset_encard_eq (cyclicVertexConnectivity_ne_top_iff.mp hc_ne_top)
    have h1S : (1 : G) ∈ S := one_mem_of_isCyclicVertexCutset_powerGraph hS
    have hsub : S.Subsingleton :=
      Set.encard_le_one_iff_subsingleton.mp (hSenc.trans hc1).le
    have hSeq : S = {1} :=
      Set.ext fun x ↦ ⟨fun hx ↦ Set.mem_singleton_iff.mpr (hsub hx h1S),
        fun hx ↦ Set.mem_singleton_iff.mp hx ▸ h1S⟩
    exact hSeq ▸ hS
  tfae_have 4 → 5 := exists_four_le_of_isCyclicVertexCutset_singleton_one hp hG
  tfae_have 5 → 6 := prime_split_of_exists_four_le hp
  tfae_have 6 → 5 := exists_four_le_of_prime_split hp hG
  tfae_have 5 → 4 := isCyclicVertexCutset_singleton_one_of_exists_four_le hp hG
  tfae_have 4 → 2 := fun hcut ↦ by
    obtain ⟨⟨x, hx⟩, -⟩ := isVertexCutset_iff_nonempty_and_not_connected.mp hcut.isVertexCutset
    have hnt : Nontrivial G := ⟨⟨x, 1, Set.mem_compl_singleton_iff.mp hx⟩⟩
    have hvc_conn : (Group.powerGraph G).IsVertexConnected ((1 : ℕ) : ℕ∞) := by
      rw [Nat.cast_one, SimpleGraph.isVertexConnected_one]
      exact ⟨Group.connected_powerGraph G, hnt⟩
    have h1_le_vc : (1 : ℕ∞) ≤ (Group.powerGraph G).vertexConnectivity := by
      simpa using (SimpleGraph.isVertexConnected_iff_le_vertexConnectivity 1).mp hvc_conn
    have hvc_le_cvc :
        (Group.powerGraph G).vertexConnectivity ≤ cyclicVertexConnectivity (Group.powerGraph G) :=
      vertexConnectivity_le_cyclicVertexConnectivity (Group.powerGraph G)
    have hcvc_le_1 : cyclicVertexConnectivity (Group.powerGraph G) ≤ 1 :=
      (cyclicVertexConnectivity_le_encard_of_isCyclicVertexCutset hcut).trans_eq
        (Set.encard_singleton (1 : G))
    exact ⟨le_antisymm (hvc_le_cvc.trans hcvc_le_1) h1_le_vc,
      le_antisymm hcvc_le_1 (h1_le_vc.trans hvc_le_cvc)⟩
  tfae_have 2 → 1 := fun ⟨h1, h2⟩ ↦ h1.trans h2.symm
  tfae_finish

/-- For any prime `p` and finite `p`-group `G`, `cyclicVertexConnectivity (Group.powerGraph G) = 1`
holds if and only if either `3 < p` and `G` is non-cyclic, or `p ∈ {2, 3}` and `G` possesses at
least two maximal cyclic subgroups of order strictly greater than `p` with trivial intersection. -/
theorem cyclicVertexConnectivity_powerGraph_eq_one_iff
    {G : Type*} [Group G] [Finite G] {p : ℕ} (hp : p.Prime) (hG : IsPGroup p G) :
    cyclicVertexConnectivity (Group.powerGraph G) = 1 ↔
      (3 < p ∧ ¬ IsCyclic G) ∨
      ((p = 2 ∨ p = 3) ∧
        ∃ M ∈ Group.maximalCyclicSubgroups G,
          ∃ N ∈ Group.maximalCyclicSubgroups G,
            M ⊓ N = ⊥ ∧ p < Nat.card M ∧ p < Nat.card N) :=
  (vertexConnectivity_powerGraph_eq_cyclicVertexConnectivity_tfae hp hG).out 3 6

/-- For any prime `p` and finite `p`-group `G`, the vertex connectivity and cyclic vertex
connectivity of `Group.powerGraph G` are equal if and only if either `3 < p` and `G` is non-cyclic,
or `p ∈ {2, 3}` and `G` possesses at least two maximal cyclic subgroups of order strictly greater
than `p` with trivial intersection. -/
theorem vertexConnectivity_powerGraph_eq_cyclicVertexConnectivity_iff
    {G : Type*} [Group G] [Finite G] {p : ℕ} (hp : p.Prime) (hG : IsPGroup p G) :
    (Group.powerGraph G).vertexConnectivity =
        cyclicVertexConnectivity (Group.powerGraph G) ↔
      (3 < p ∧ ¬ IsCyclic G) ∨
      ((p = 2 ∨ p = 3) ∧
        ∃ M ∈ Group.maximalCyclicSubgroups G,
          ∃ N ∈ Group.maximalCyclicSubgroups G,
            M ⊓ N = ⊥ ∧ p < Nat.card M ∧ p < Nat.card N) :=
  (vertexConnectivity_powerGraph_eq_cyclicVertexConnectivity_tfae hp hG).out 1 6

/-- For any prime `p > 3` and finite `p`-group `G`, equality of vertex connectivity and cyclic
vertex connectivity of `Group.powerGraph G` is equivalent to cyclic separability of
`Group.powerGraph G`. -/
theorem vertexConnectivity_powerGraph_eq_cyclicVertexConnectivity_iff_of_three_lt
    {G : Type*} [Group G] [Finite G] {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) (hG : IsPGroup p G) :
    (Group.powerGraph G).vertexConnectivity =
        cyclicVertexConnectivity (Group.powerGraph G) ↔
      IsCyclicallySeparable (Group.powerGraph G) := by
  rw [vertexConnectivity_powerGraph_eq_cyclicVertexConnectivity_iff hp hG,
    isCyclicallySeparable_powerGraph_iff hp hG]
  have hp2 : p ≠ 2 := by omega
  have hp_ne3 : p ≠ 3 := by omega
  simp [hp3, hp2, hp_ne3]

end EqualConnectivities

/-! ### 3. Enhanced Power Graph Characterizations on Finite $p$-Groups -/

section EnhancedPowerGraph

/-- For any prime `p` and finite `p`-group `G`, `{1}` is a cyclic vertex cutset of
`Group.enhancedPowerGraph G` if and only if either `3 < p` and `G` is non-cyclic, or `p ∈ {2, 3}`
and `G` possesses at least two maximal cyclic subgroups of order strictly greater than `p` with
trivial intersection. -/
theorem isCyclicVertexCutset_singleton_one_enhancedPowerGraph_iff
    {G : Type*} [Group G] [Finite G] {p : ℕ} (hp : p.Prime) (hG : IsPGroup p G) :
    IsCyclicVertexCutset (Group.enhancedPowerGraph G) {1} ↔
      (3 < p ∧ ¬ IsCyclic G) ∨
      ((p = 2 ∨ p = 3) ∧
        ∃ M ∈ Group.maximalCyclicSubgroups G,
          ∃ N ∈ Group.maximalCyclicSubgroups G,
            M ⊓ N = ⊥ ∧ p < Nat.card M ∧ p < Nat.card N) := by
  rw [Group.enhancedPowerGraph_eq_powerGraph_of_isPGroup hp hG]
  exact isCyclicVertexCutset_singleton_one_powerGraph_iff hp hG

/-- For any prime `p` and finite `p`-group `G`,
`cyclicVertexConnectivity (Group.enhancedPowerGraph G) = 1` holds if and only if either `3 < p` and
`G` is non-cyclic, or `p ∈ {2, 3}` and `G` possesses at least two maximal cyclic subgroups of order
strictly greater than `p` with trivial intersection. -/
theorem cyclicVertexConnectivity_enhancedPowerGraph_eq_one_iff
    {G : Type*} [Group G] [Finite G] {p : ℕ} (hp : p.Prime) (hG : IsPGroup p G) :
    cyclicVertexConnectivity (Group.enhancedPowerGraph G) = 1 ↔
      (3 < p ∧ ¬ IsCyclic G) ∨
      ((p = 2 ∨ p = 3) ∧
        ∃ M ∈ Group.maximalCyclicSubgroups G,
          ∃ N ∈ Group.maximalCyclicSubgroups G,
            M ⊓ N = ⊥ ∧ p < Nat.card M ∧ p < Nat.card N) := by
  rw [Group.enhancedPowerGraph_eq_powerGraph_of_isPGroup hp hG]
  exact cyclicVertexConnectivity_powerGraph_eq_one_iff hp hG

/-- For any prime `p` and finite `p`-group `G`, the vertex connectivity and cyclic vertex
connectivity of `Group.enhancedPowerGraph G` are equal if and only if either `3 < p` and `G` is
non-cyclic, or `p ∈ {2, 3}` and `G` possesses at least two maximal cyclic subgroups of order
strictly greater than `p` with trivial intersection. -/
theorem vertexConnectivity_enhancedPowerGraph_eq_cyclicVertexConnectivity_iff
    {G : Type*} [Group G] [Finite G] {p : ℕ} (hp : p.Prime) (hG : IsPGroup p G) :
    (Group.enhancedPowerGraph G).vertexConnectivity =
        cyclicVertexConnectivity (Group.enhancedPowerGraph G) ↔
      (3 < p ∧ ¬ IsCyclic G) ∨
      ((p = 2 ∨ p = 3) ∧
        ∃ M ∈ Group.maximalCyclicSubgroups G,
          ∃ N ∈ Group.maximalCyclicSubgroups G,
            M ⊓ N = ⊥ ∧ p < Nat.card M ∧ p < Nat.card N) := by
  rw [Group.enhancedPowerGraph_eq_powerGraph_of_isPGroup hp hG]
  exact vertexConnectivity_powerGraph_eq_cyclicVertexConnectivity_iff hp hG

/-- Equivalence (`List.TFAE`) on a finite `p`-group `G` between equality of vertex connectivity and
cyclic vertex connectivity of `Group.enhancedPowerGraph G`, both connectivities equaling `1`, unit
cyclic vertex connectivity, `{1}` being a cyclic vertex cutset, existence of two maximal cyclic
subgroups of order at least `4` with trivial intersection, and the prime-split
maximal-cyclic-subgroup characterization. -/
theorem vertexConnectivity_enhancedPowerGraph_eq_cyclicVertexConnectivity_tfae
    {G : Type*} [Group G] [Finite G] {p : ℕ} (hp : p.Prime) (hG : IsPGroup p G) :
    List.TFAE [
      (Group.enhancedPowerGraph G).vertexConnectivity =
        cyclicVertexConnectivity (Group.enhancedPowerGraph G),
      (Group.enhancedPowerGraph G).vertexConnectivity = 1 ∧
        cyclicVertexConnectivity (Group.enhancedPowerGraph G) = 1,
      cyclicVertexConnectivity (Group.enhancedPowerGraph G) = 1,
      IsCyclicVertexCutset (Group.enhancedPowerGraph G) {1},
      ∃ M ∈ Group.maximalCyclicSubgroups G,
        ∃ N ∈ Group.maximalCyclicSubgroups G,
          M ⊓ N = ⊥ ∧ 4 ≤ Nat.card M ∧ 4 ≤ Nat.card N,
      (3 < p ∧ ¬ IsCyclic G) ∨
      ((p = 2 ∨ p = 3) ∧
        ∃ M ∈ Group.maximalCyclicSubgroups G,
          ∃ N ∈ Group.maximalCyclicSubgroups G,
            M ⊓ N = ⊥ ∧ p < Nat.card M ∧ p < Nat.card N)] := by
  rw [Group.enhancedPowerGraph_eq_powerGraph_of_isPGroup hp hG]
  exact vertexConnectivity_powerGraph_eq_cyclicVertexConnectivity_tfae hp hG

end EnhancedPowerGraph

/-! ### 4. Intended-Domain Non-Vacuity and Prime-Regime Separation Witnesses -/

section IntendedDomainWitnesses

private lemma natCard_zmod_prod (m n : ℕ) :
    Nat.card (Multiplicative (ZMod m × ZMod n)) = m * n := by
  rw [Nat.card_congr Multiplicative.toAdd, Nat.card_prod, Nat.card_zmod, Nat.card_zmod]

private lemma zmod_prod_pow_eq_one_of_dvd {m n : ℕ} (hdvd : n ∣ m)
    (g : Multiplicative (ZMod m × ZMod n)) : g ^ m = 1 := by
  apply Multiplicative.toAdd.injective
  rw [toAdd_pow, toAdd_one]
  obtain ⟨a, b⟩ := g.toAdd
  have hm_zmod : (m : ZMod n) = 0 := (ZMod.natCast_eq_zero_iff m n).mpr hdvd
  ext
  · change m • a = 0
    rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  · change m • b = 0
    rw [nsmul_eq_mul, hm_zmod, zero_mul]

private lemma orderOf_le_of_zmod_prod_dvd {m n : ℕ} (hm : 0 < m) (hdvd : n ∣ m)
    (g : Multiplicative (ZMod m × ZMod n)) : orderOf g ≤ m :=
  orderOf_le_of_pow_eq_one hm (zmod_prod_pow_eq_one_of_dvd hdvd g)

private lemma mem_maximalCyclicSubgroups_zmod_prod_of_orderOf_eq {m n : ℕ} [NeZero m] [NeZero n]
    (hm : 0 < m) (hdvd : n ∣ m) {g : Multiplicative (ZMod m × ZMod n)} (hg : orderOf g = m) :
    Subgroup.zpowers g ∈ Group.maximalCyclicSubgroups (Multiplicative (ZMod m × ZMod n)) := by
  rw [Group.mem_maximalCyclicSubgroups_iff, Group.isMaximalCyclicSubgroup_iff]
  refine ⟨Subgroup.isCyclic_zpowers g, fun K hK hle ↦ ?_⟩
  obtain ⟨w, rfl⟩ := K.isCyclic_iff_exists_zpowers_eq.mp hK
  exact Subgroup.eq_of_le_of_card_ge hle
    (by rw [Nat.card_zpowers, Nat.card_zpowers, hg]; exact orderOf_le_of_zmod_prod_dvd hm hdvd w)

private lemma orderOf_eq_prime_pow_of_pow_ne_one {G : Type*} [Group G] {p k : ℕ} (hp : p.Prime)
    (hk : 1 ≤ k) {g : G} (hpow : g ^ (p ^ k) = 1) (hprev : g ^ (p ^ (k - 1)) ≠ 1) :
    orderOf g = p ^ k := by
  have hdvd : orderOf g ∣ p ^ k := orderOf_dvd_of_pow_eq_one hpow
  obtain ⟨j, hj_le, hj_eq⟩ := (Nat.dvd_prime_pow hp).mp hdvd
  by_cases hj_lt : j < k
  · exfalso
    have hj_dvd : orderOf g ∣ p ^ (k - 1) := by
      rw [hj_eq]
      exact Nat.pow_dvd_pow p (by omega)
    exact hprev (orderOf_dvd_iff_pow_eq_one.mp hj_dvd)
  · have hj_k : j = k := by omega
    exact hj_eq.trans (congrArg (p ^ ·) hj_k)

private lemma zpowers_fst_inf_zpowers_snd_eq_bot (m n : ℕ) :
    Subgroup.zpowers (Multiplicative.ofAdd ((1 : ZMod m), (0 : ZMod n))) ⊓
      Subgroup.zpowers (Multiplicative.ofAdd ((0 : ZMod m), (1 : ZMod n))) = ⊥ := by
  rw [eq_bot_iff]
  intro x ⟨hx1, hx2⟩
  rw [Subgroup.mem_bot]
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx1
  obtain ⟨l, hl⟩ := Subgroup.mem_zpowers_iff.mp hx2
  apply Multiplicative.toAdd.injective
  have h1 : ((Multiplicative.ofAdd ((1 : ZMod m), (0 : ZMod n))) ^ k).toAdd.2 = 0 := by
    rw [toAdd_zpow]; simp
  have h2 : ((Multiplicative.ofAdd ((1 : ZMod m), (0 : ZMod n))) ^ k).toAdd.1 = 0 := by
    rw [← hl, toAdd_zpow]; simp
  ext
  · exact h2
  · exact h1

private lemma zpowers_one_zero_ne_zpowers_one_one (m n : ℕ) [Fact (1 < n)] :
    Subgroup.zpowers (Multiplicative.ofAdd ((1 : ZMod m), (0 : ZMod n))) ≠
      Subgroup.zpowers (Multiplicative.ofAdd ((1 : ZMod m), (1 : ZMod n))) := by
  intro heq
  have hmem : Multiplicative.ofAdd ((1 : ZMod m), (1 : ZMod n)) ∈
      Subgroup.zpowers (Multiplicative.ofAdd ((1 : ZMod m), (0 : ZMod n))) :=
    heq ▸ Subgroup.mem_zpowers _
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hmem
  have hsnd : ((Multiplicative.ofAdd ((1 : ZMod m), (0 : ZMod n))) ^ k).toAdd.2 = 0 := by
    rw [toAdd_zpow]; simp
  rw [hk] at hsnd
  exact one_ne_zero hsnd

/-! #### 4.1 Regime $p = 5 > 3$: `Multiplicative (ZMod 5 × ZMod 5)` (order `25`) -/

/-- The group `Multiplicative (ZMod 5 × ZMod 5)` is a finite $5$-group (of order `25`). -/
theorem isPGroup_five_zmod_five_prod_zmod_five :
    IsPGroup 5 (Multiplicative (ZMod 5 × ZMod 5)) := by
  have hcard : Nat.card (Multiplicative (ZMod 5 × ZMod 5)) = 5 ^ 2 := natCard_zmod_prod 5 5
  exact IsPGroup.of_card hcard

/-- The finite $5$-group `Multiplicative (ZMod 5 × ZMod 5)` is non-cyclic. -/
theorem not_isCyclic_zmod_five_prod_zmod_five :
    ¬ IsCyclic (Multiplicative (ZMod 5 × ZMod 5)) := by
  intro hcyc
  obtain ⟨g, hg⟩ := isCyclic_iff_exists_orderOf_eq_natCard.mp hcyc
  have hle : orderOf g ≤ 5 := orderOf_le_of_zmod_prod_dvd (by decide) ( dvd_refl 5 ) g
  rw [natCard_zmod_prod 5 5] at hg
  omega

/-- Positive witness for $p = 5 > 3$: the non-cyclic finite $5$-group
`Multiplicative (ZMod 5 × ZMod 5)` has equal vertex connectivity and cyclic vertex connectivity on
its power graph. -/
theorem vertexConnectivity_powerGraph_eq_cyclicVertexConnectivity_zmod_five_prod_zmod_five :
    (Group.powerGraph (Multiplicative (ZMod 5 × ZMod 5))).vertexConnectivity =
      cyclicVertexConnectivity (Group.powerGraph (Multiplicative (ZMod 5 × ZMod 5))) :=
  (vertexConnectivity_powerGraph_eq_cyclicVertexConnectivity_iff (by decide : Nat.Prime 5)
    isPGroup_five_zmod_five_prod_zmod_five).mpr
    (Or.inl ⟨by decide, not_isCyclic_zmod_five_prod_zmod_five⟩)

/-! #### 4.2 Regime $p = 3$: Equal Connectivities on $\mathbb{Z}_9^2$ vs Separation on
$\mathbb{Z}_9 \times \mathbb{Z}_3$ -/

/-- The group `Multiplicative (ZMod 9 × ZMod 9)` is a finite $3$-group (of order `81`). -/
theorem isPGroup_three_zmod_nine_prod_zmod_nine :
    IsPGroup 3 (Multiplicative (ZMod 9 × ZMod 9)) := by
  have hcard : Nat.card (Multiplicative (ZMod 9 × ZMod 9)) = 3 ^ 4 := natCard_zmod_prod 9 9
  exact IsPGroup.of_card hcard

/-- Positive witness for $p = 3$: the finite $3$-group `Multiplicative (ZMod 9 × ZMod 9)` (of order
`81`) has equal vertex connectivity and cyclic vertex connectivity on its power graph. -/
theorem vertexConnectivity_powerGraph_eq_cyclicVertexConnectivity_zmod_nine_prod_zmod_nine :
    (Group.powerGraph (Multiplicative (ZMod 9 × ZMod 9))).vertexConnectivity =
      cyclicVertexConnectivity (Group.powerGraph (Multiplicative (ZMod 9 × ZMod 9))) := by
  let G := Multiplicative (ZMod 9 × ZMod 9)
  let g₁ : G := Multiplicative.ofAdd (1, 0)
  let g₂ : G := Multiplicative.ofAdd (0, 1)
  have hg₁_ord : orderOf g₁ = 9 :=
    orderOf_eq_prime_pow_of_pow_ne_one (p := 3) (k := 2) (by decide) (by decide)
      (zmod_prod_pow_eq_one_of_dvd (dvd_refl 9) g₁) (by decide)
  have hg₂_ord : orderOf g₂ = 9 :=
    orderOf_eq_prime_pow_of_pow_ne_one (p := 3) (k := 2) (by decide) (by decide)
      (zmod_prod_pow_eq_one_of_dvd (dvd_refl 9) g₂) (by decide)
  have hM₁ : Subgroup.zpowers g₁ ∈ Group.maximalCyclicSubgroups G :=
    mem_maximalCyclicSubgroups_zmod_prod_of_orderOf_eq (by decide) (dvd_refl 9) hg₁_ord
  have hM₂ : Subgroup.zpowers g₂ ∈ Group.maximalCyclicSubgroups G :=
    mem_maximalCyclicSubgroups_zmod_prod_of_orderOf_eq (by decide) (dvd_refl 9) hg₂_ord
  exact (vertexConnectivity_powerGraph_eq_cyclicVertexConnectivity_iff (by decide : Nat.Prime 3)
    isPGroup_three_zmod_nine_prod_zmod_nine).mpr
    (Or.inr ⟨Or.inr rfl, Subgroup.zpowers g₁, hM₁, Subgroup.zpowers g₂, hM₂,
      zpowers_fst_inf_zpowers_snd_eq_bot 9 9,
      by rw [Nat.card_zpowers, hg₁_ord]; omega,
      by rw [Nat.card_zpowers, hg₂_ord]; omega⟩)

/-- The group `Multiplicative (ZMod 9 × ZMod 3)` is a finite $3$-group (of order `27`). -/
theorem isPGroup_three_zmod_nine_prod_zmod_three :
    IsPGroup 3 (Multiplicative (ZMod 9 × ZMod 3)) := by
  have hcard : Nat.card (Multiplicative (ZMod 9 × ZMod 3)) = 3 ^ 3 := natCard_zmod_prod 9 3
  exact IsPGroup.of_card hcard

/-- The power graph of the finite $3$-group `Multiplicative (ZMod 9 × ZMod 3)` (of order `27`) is
cyclically separable. -/
theorem isCyclicallySeparable_powerGraph_zmod_nine_prod_zmod_three :
    IsCyclicallySeparable (Group.powerGraph (Multiplicative (ZMod 9 × ZMod 3))) := by
  let G := Multiplicative (ZMod 9 × ZMod 3)
  let g₁ : G := Multiplicative.ofAdd (1, 0)
  let g₂ : G := Multiplicative.ofAdd (1, 1)
  have hdvd : (3 : ℕ) ∣ 9 := by decide
  have hg₁_ord : orderOf g₁ = 9 :=
    orderOf_eq_prime_pow_of_pow_ne_one (p := 3) (k := 2) (by decide) (by decide)
      (zmod_prod_pow_eq_one_of_dvd hdvd g₁) (by decide)
  have hg₂_ord : orderOf g₂ = 9 :=
    orderOf_eq_prime_pow_of_pow_ne_one (p := 3) (k := 2) (by decide) (by decide)
      (zmod_prod_pow_eq_one_of_dvd hdvd g₂) (by decide)
  have hM₁ : Subgroup.zpowers g₁ ∈ Group.maximalCyclicSubgroups G :=
    mem_maximalCyclicSubgroups_zmod_prod_of_orderOf_eq (by decide) hdvd hg₁_ord
  have hM₂ : Subgroup.zpowers g₂ ∈ Group.maximalCyclicSubgroups G :=
    mem_maximalCyclicSubgroups_zmod_prod_of_orderOf_eq (by decide) hdvd hg₂_ord
  have : Fact (1 < 3) := ⟨by decide⟩
  exact (isCyclicallySeparable_powerGraph_iff (by decide : Nat.Prime 3)
    isPGroup_three_zmod_nine_prod_zmod_three).mpr
    (Or.inr (Or.inl ⟨rfl, Subgroup.zpowers g₁, hM₁, Subgroup.zpowers g₂, hM₂,
      zpowers_one_zero_ne_zpowers_one_one 9 3,
      by rw [Nat.card_zpowers, hg₁_ord]; omega,
      by rw [Nat.card_zpowers, hg₂_ord]; omega⟩))

private lemma three_zero_mem_of_three_lt_card_zmod_nine_prod_three
    {K : Subgroup (Multiplicative (ZMod 9 × ZMod 3))} (hK : IsCyclic K) (hcard : 3 < Nat.card K) :
    Multiplicative.ofAdd ((3 : ZMod 9), (0 : ZMod 3)) ∈ K := by
  obtain ⟨x, rfl⟩ := K.isCyclic_iff_exists_zpowers_eq.mp hK
  rw [Nat.card_zpowers] at hcard
  have hx3_ne : x ^ 3 ≠ 1 := fun h3 ↦ by
    have hle := orderOf_le_of_pow_eq_one (by decide) h3; omega
  have hpow3 : x ^ 3 = Multiplicative.ofAdd (3 • x.toAdd.1, 0) := by
    apply Multiplicative.toAdd.injective
    rw [toAdd_pow, toAdd_ofAdd]
    obtain ⟨a, b⟩ := x.toAdd
    ext
    · rfl
    · change 3 • b = 0
      rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  have hpow6 : x ^ 6 = Multiplicative.ofAdd (6 • x.toAdd.1, 0) := by
    apply Multiplicative.toAdd.injective
    rw [toAdd_pow, toAdd_ofAdd]
    obtain ⟨a, b⟩ := x.toAdd
    ext
    · rfl
    · change 6 • b = 0
      have h6 : ((6 : ℕ) : ZMod 3) = 0 := by decide
      rw [nsmul_eq_mul, h6, zero_mul]
  have ha3_ne : 3 • x.toAdd.1 ≠ 0 := fun h0 ↦ hx3_ne <| by
    rw [hpow3, h0]; rfl
  generalize x.toAdd.1 = a at ha3_ne hpow3 hpow6
  fin_cases a
  · exact absurd rfl ha3_ne
  · rw [show (Multiplicative.ofAdd ((3 : ZMod 9), (0 : ZMod 3))) = x ^ 3 from hpow3.symm]
    exact pow_mem (Subgroup.mem_zpowers x) 3
  · rw [show (Multiplicative.ofAdd ((3 : ZMod 9), (0 : ZMod 3))) = x ^ 6 from hpow6.symm]
    exact pow_mem (Subgroup.mem_zpowers x) 6
  · exact absurd (by decide) ha3_ne
  · rw [show (Multiplicative.ofAdd ((3 : ZMod 9), (0 : ZMod 3))) = x ^ 3 from hpow3.symm]
    exact pow_mem (Subgroup.mem_zpowers x) 3
  · rw [show (Multiplicative.ofAdd ((3 : ZMod 9), (0 : ZMod 3))) = x ^ 6 from hpow6.symm]
    exact pow_mem (Subgroup.mem_zpowers x) 6
  · exact absurd (by decide) ha3_ne
  · rw [show (Multiplicative.ofAdd ((3 : ZMod 9), (0 : ZMod 3))) = x ^ 3 from hpow3.symm]
    exact pow_mem (Subgroup.mem_zpowers x) 3
  · rw [show (Multiplicative.ofAdd ((3 : ZMod 9), (0 : ZMod 3))) = x ^ 6 from hpow6.symm]
    exact pow_mem (Subgroup.mem_zpowers x) 6

/-- Separation witness for $p = 3$: in `Multiplicative (ZMod 9 × ZMod 3)`, every cyclic subgroup of
order greater than `3` contains `Multiplicative.ofAdd (3, 0)`, so the vertex connectivity and
cyclic vertex connectivity of its power graph are unequal despite cyclic separability. -/
theorem vertexConnectivity_powerGraph_ne_cyclicVertexConnectivity_zmod_nine_prod_zmod_three :
    (Group.powerGraph (Multiplicative (ZMod 9 × ZMod 3))).vertexConnectivity ≠
      cyclicVertexConnectivity (Group.powerGraph (Multiplicative (ZMod 9 × ZMod 3))) := by
  intro heq
  rcases (vertexConnectivity_powerGraph_eq_cyclicVertexConnectivity_iff (by decide : Nat.Prime 3)
      isPGroup_three_zmod_nine_prod_zmod_three).mp heq with
    ⟨h3, -⟩ | ⟨-, M, hM, N, hN, hinf, hM3, hN3⟩
  · omega
  · let z₀ : Multiplicative (ZMod 9 × ZMod 3) := Multiplicative.ofAdd (3, 0)
    have hzM : z₀ ∈ M := three_zero_mem_of_three_lt_card_zmod_nine_prod_three
      (Group.mem_maximalCyclicSubgroups_iff.mp hM).isCyclic hM3
    have hzN : z₀ ∈ N := three_zero_mem_of_three_lt_card_zmod_nine_prod_three
      (Group.mem_maximalCyclicSubgroups_iff.mp hN).isCyclic hN3
    have hz1 : z₀ = 1 := Subgroup.mem_bot.mp (hinf ▸ ⟨hzM, hzN⟩)
    exact absurd hz1 (by decide)

/-- There exists a finite $3$-group whose power graph is cyclically separable yet has strictly
unequal vertex connectivity and cyclic vertex connectivity. -/
theorem exists_isPGroup_three_isCyclicallySeparable_and_vertexConnectivity_ne :
    ∃ (G : Type) (_ : Group G) (_ : Finite G),
      IsPGroup 3 G ∧ IsCyclicallySeparable (Group.powerGraph G) ∧
        (Group.powerGraph G).vertexConnectivity ≠
          cyclicVertexConnectivity (Group.powerGraph G) :=
  ⟨Multiplicative (ZMod 9 × ZMod 3), inferInstance, inferInstance,
    isPGroup_three_zmod_nine_prod_zmod_three,
    isCyclicallySeparable_powerGraph_zmod_nine_prod_zmod_three,
    vertexConnectivity_powerGraph_ne_cyclicVertexConnectivity_zmod_nine_prod_zmod_three⟩

/-! #### 4.3 Regime $p = 2$: Equal Connectivities on $\mathbb{Z}_4^2$ vs Separation on
$\mathbb{Z}_8 \times \mathbb{Z}_2$ -/

/-- The group `Multiplicative (ZMod 4 × ZMod 4)` is a finite $2$-group (of order `16`). -/
theorem isPGroup_two_zmod_four_prod_zmod_four :
    IsPGroup 2 (Multiplicative (ZMod 4 × ZMod 4)) := by
  have hcard : Nat.card (Multiplicative (ZMod 4 × ZMod 4)) = 2 ^ 4 := natCard_zmod_prod 4 4
  exact IsPGroup.of_card hcard

/-- Positive witness for $p = 2$: the finite $2$-group `Multiplicative (ZMod 4 × ZMod 4)` (of order
`16`) has equal vertex connectivity and cyclic vertex connectivity on its power graph. -/
theorem vertexConnectivity_powerGraph_eq_cyclicVertexConnectivity_zmod_four_prod_zmod_four :
    (Group.powerGraph (Multiplicative (ZMod 4 × ZMod 4))).vertexConnectivity =
      cyclicVertexConnectivity (Group.powerGraph (Multiplicative (ZMod 4 × ZMod 4))) := by
  let G := Multiplicative (ZMod 4 × ZMod 4)
  let g₁ : G := Multiplicative.ofAdd (1, 0)
  let g₂ : G := Multiplicative.ofAdd (0, 1)
  have hg₁_ord : orderOf g₁ = 4 :=
    orderOf_eq_prime_pow_of_pow_ne_one (p := 2) (k := 2) (by decide) (by decide)
      (zmod_prod_pow_eq_one_of_dvd (dvd_refl 4) g₁) (by decide)
  have hg₂_ord : orderOf g₂ = 4 :=
    orderOf_eq_prime_pow_of_pow_ne_one (p := 2) (k := 2) (by decide) (by decide)
      (zmod_prod_pow_eq_one_of_dvd (dvd_refl 4) g₂) (by decide)
  have hM₁ : Subgroup.zpowers g₁ ∈ Group.maximalCyclicSubgroups G :=
    mem_maximalCyclicSubgroups_zmod_prod_of_orderOf_eq (by decide) (dvd_refl 4) hg₁_ord
  have hM₂ : Subgroup.zpowers g₂ ∈ Group.maximalCyclicSubgroups G :=
    mem_maximalCyclicSubgroups_zmod_prod_of_orderOf_eq (by decide) (dvd_refl 4) hg₂_ord
  exact (vertexConnectivity_powerGraph_eq_cyclicVertexConnectivity_iff Nat.prime_two
    isPGroup_two_zmod_four_prod_zmod_four).mpr
    (Or.inr ⟨Or.inl rfl, Subgroup.zpowers g₁, hM₁, Subgroup.zpowers g₂, hM₂,
      zpowers_fst_inf_zpowers_snd_eq_bot 4 4,
      by rw [Nat.card_zpowers, hg₁_ord]; omega,
      by rw [Nat.card_zpowers, hg₂_ord]; omega⟩)

/-- The group `Multiplicative (ZMod 8 × ZMod 2)` is a finite $2$-group (of order `16`). -/
theorem isPGroup_two_zmod_eight_prod_zmod_two :
    IsPGroup 2 (Multiplicative (ZMod 8 × ZMod 2)) := by
  have hcard : Nat.card (Multiplicative (ZMod 8 × ZMod 2)) = 2 ^ 4 := natCard_zmod_prod 8 2
  exact IsPGroup.of_card hcard

/-- The power graph of the finite $2$-group `Multiplicative (ZMod 8 × ZMod 2)` (of order `16`) is
cyclically separable. -/
theorem isCyclicallySeparable_powerGraph_zmod_eight_prod_zmod_two :
    IsCyclicallySeparable (Group.powerGraph (Multiplicative (ZMod 8 × ZMod 2))) := by
  let G := Multiplicative (ZMod 8 × ZMod 2)
  let g₁ : G := Multiplicative.ofAdd (1, 0)
  let g₂ : G := Multiplicative.ofAdd (1, 1)
  have hdvd : (2 : ℕ) ∣ 8 := by decide
  have hg₁_ord : orderOf g₁ = 8 :=
    orderOf_eq_prime_pow_of_pow_ne_one (p := 2) (k := 3) (by decide) (by decide)
      (zmod_prod_pow_eq_one_of_dvd hdvd g₁) (by decide)
  have hg₂_ord : orderOf g₂ = 8 :=
    orderOf_eq_prime_pow_of_pow_ne_one (p := 2) (k := 3) (by decide) (by decide)
      (zmod_prod_pow_eq_one_of_dvd hdvd g₂) (by decide)
  have hM₁ : Subgroup.zpowers g₁ ∈ Group.maximalCyclicSubgroups G :=
    mem_maximalCyclicSubgroups_zmod_prod_of_orderOf_eq (by decide) hdvd hg₁_ord
  have hM₂ : Subgroup.zpowers g₂ ∈ Group.maximalCyclicSubgroups G :=
    mem_maximalCyclicSubgroups_zmod_prod_of_orderOf_eq (by decide) hdvd hg₂_ord
  have : Fact (1 < 2) := ⟨by decide⟩
  exact (isCyclicallySeparable_powerGraph_iff Nat.prime_two
    isPGroup_two_zmod_eight_prod_zmod_two).mpr
    (Or.inr (Or.inr ⟨rfl, Or.inl ⟨Subgroup.zpowers g₁, hM₁, Subgroup.zpowers g₂, hM₂,
      zpowers_one_zero_ne_zpowers_one_one 8 2,
      by rw [Nat.card_zpowers, hg₁_ord]; omega,
      by rw [Nat.card_zpowers, hg₂_ord]; omega⟩⟩))

private lemma four_zero_mem_of_two_lt_card_zmod_eight_prod_two
    {K : Subgroup (Multiplicative (ZMod 8 × ZMod 2))} (hK : IsCyclic K) (hcard : 2 < Nat.card K) :
    Multiplicative.ofAdd ((4 : ZMod 8), (0 : ZMod 2)) ∈ K := by
  obtain ⟨x, rfl⟩ := K.isCyclic_iff_exists_zpowers_eq.mp hK
  rw [Nat.card_zpowers] at hcard
  have hx2_ne : x ^ 2 ≠ 1 := fun h2 ↦ by
    have hle := orderOf_le_of_pow_eq_one (by decide) h2; omega
  have hpow2 : x ^ 2 = Multiplicative.ofAdd (2 • x.toAdd.1, 0) := by
    apply Multiplicative.toAdd.injective
    rw [toAdd_pow, toAdd_ofAdd]
    obtain ⟨a, b⟩ := x.toAdd
    ext
    · rfl
    · change 2 • b = 0
      rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  have hpow4 : x ^ 4 = Multiplicative.ofAdd (4 • x.toAdd.1, 0) := by
    apply Multiplicative.toAdd.injective
    rw [toAdd_pow, toAdd_ofAdd]
    obtain ⟨a, b⟩ := x.toAdd
    ext
    · rfl
    · change 4 • b = 0
      have h4 : ((4 : ℕ) : ZMod 2) = 0 := by decide
      rw [nsmul_eq_mul, h4, zero_mul]
  have ha2_ne : 2 • x.toAdd.1 ≠ 0 := fun h0 ↦ hx2_ne <| by
    rw [hpow2, h0]; rfl
  generalize x.toAdd.1 = a at ha2_ne hpow2 hpow4
  fin_cases a
  · exact absurd rfl ha2_ne
  · rw [show (Multiplicative.ofAdd ((4 : ZMod 8), (0 : ZMod 2))) = x ^ 4 from hpow4.symm]
    exact pow_mem (Subgroup.mem_zpowers x) 4
  · rw [show (Multiplicative.ofAdd ((4 : ZMod 8), (0 : ZMod 2))) = x ^ 2 from hpow2.symm]
    exact pow_mem (Subgroup.mem_zpowers x) 2
  · rw [show (Multiplicative.ofAdd ((4 : ZMod 8), (0 : ZMod 2))) = x ^ 4 from hpow4.symm]
    exact pow_mem (Subgroup.mem_zpowers x) 4
  · exact absurd (by decide) ha2_ne
  · rw [show (Multiplicative.ofAdd ((4 : ZMod 8), (0 : ZMod 2))) = x ^ 4 from hpow4.symm]
    exact pow_mem (Subgroup.mem_zpowers x) 4
  · rw [show (Multiplicative.ofAdd ((4 : ZMod 8), (0 : ZMod 2))) = x ^ 2 from hpow2.symm]
    exact pow_mem (Subgroup.mem_zpowers x) 2
  · rw [show (Multiplicative.ofAdd ((4 : ZMod 8), (0 : ZMod 2))) = x ^ 4 from hpow4.symm]
    exact pow_mem (Subgroup.mem_zpowers x) 4

/-- Separation witness for $p = 2$: in `Multiplicative (ZMod 8 × ZMod 2)`, every cyclic subgroup of
order greater than `2` contains `Multiplicative.ofAdd (4, 0)`, so the vertex connectivity and
cyclic vertex connectivity of its power graph are unequal despite cyclic separability. -/
theorem vertexConnectivity_powerGraph_ne_cyclicVertexConnectivity_zmod_eight_prod_zmod_two :
    (Group.powerGraph (Multiplicative (ZMod 8 × ZMod 2))).vertexConnectivity ≠
      cyclicVertexConnectivity (Group.powerGraph (Multiplicative (ZMod 8 × ZMod 2))) := by
  intro heq
  rcases (vertexConnectivity_powerGraph_eq_cyclicVertexConnectivity_iff Nat.prime_two
      isPGroup_two_zmod_eight_prod_zmod_two).mp heq with
    ⟨h3, -⟩ | ⟨-, M, hM, N, hN, hinf, hM2, hN2⟩
  · omega
  · let z₀ : Multiplicative (ZMod 8 × ZMod 2) := Multiplicative.ofAdd (4, 0)
    have hzM : z₀ ∈ M := four_zero_mem_of_two_lt_card_zmod_eight_prod_two
      (Group.mem_maximalCyclicSubgroups_iff.mp hM).isCyclic hM2
    have hzN : z₀ ∈ N := four_zero_mem_of_two_lt_card_zmod_eight_prod_two
      (Group.mem_maximalCyclicSubgroups_iff.mp hN).isCyclic hN2
    have hz1 : z₀ = 1 := Subgroup.mem_bot.mp (hinf ▸ ⟨hzM, hzN⟩)
    exact absurd hz1 (by decide)

/-- There exists a finite $2$-group whose power graph is cyclically separable yet has strictly
unequal vertex connectivity and cyclic vertex connectivity. -/
theorem exists_isPGroup_two_isCyclicallySeparable_and_vertexConnectivity_ne :
    ∃ (G : Type) (_ : Group G) (_ : Finite G),
      IsPGroup 2 G ∧ IsCyclicallySeparable (Group.powerGraph G) ∧
        (Group.powerGraph G).vertexConnectivity ≠
          cyclicVertexConnectivity (Group.powerGraph G) :=
  ⟨Multiplicative (ZMod 8 × ZMod 2), inferInstance, inferInstance,
    isPGroup_two_zmod_eight_prod_zmod_two,
    isCyclicallySeparable_powerGraph_zmod_eight_prod_zmod_two,
    vertexConnectivity_powerGraph_ne_cyclicVertexConnectivity_zmod_eight_prod_zmod_two⟩

end IntendedDomainWitnesses

end Papers.arxiv_2310_11809
