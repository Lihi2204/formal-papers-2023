module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liao Qianfen, Liu Weijun, Zhang Pengli,
   "Some properties of generalized Cayley graphs", arXiv:2310.19370,
   https://arxiv.org/abs/2310.19370. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_19370.ConnectedWalks

/-!
# Connectedness and Connected-Bipartiteness Criteria for Generalized Cayley Graphs

This module establishes the right-coset and subgroup-closure characterizations of connectedness for
generalized Cayley graphs `genCayleyGraph α S` (`GC(G, S, α)`), the three-way characterization of
bipartiteness for connected generalized Cayley graphs, and the simplified connectedness criterion
on finite commutative groups.

## Main declarations

* **Right-coset and subgroup-closure criteria for connectedness**:
  `Papers.«arxiv-2310.19370».IsGenCayleySet.connected_genCayleyGraph_iff_coset`,
  `Papers.«arxiv-2310.19370».IsGenCayleySet.connected_genCayleyGraph_iff`.
* **Bipartiteness criteria for connected generalized Cayley graphs**:
  `Papers.«arxiv-2310.19370».IsGenCayleySet.tfae_isBipartite_of_connected`,
  `Papers.«arxiv-2310.19370».IsGenCayleySet.isBipartite_iff_two_mul_natCard_eq`,
  `Papers.«arxiv-2310.19370».IsGenCayleySet.isBipartite_iff_index_eq_two`,
  `Papers.«arxiv-2310.19370».IsGenCayleySet.isBipartite_iff_disjoint_closure`.
* **Commutative-group simplification**:
  `Papers.«arxiv-2310.19370».IsGenCayleySet.map_closure_mul_inv_eq_self`,
  `Papers.«arxiv-2310.19370».IsGenCayleySet.connected_genCayleyGraph_comm_iff`.

## Source correspondence

Corresponds to Q. Liao, W. Liu, and P.-L. Zhang, *Some properties of generalized Cayley graphs*,
`arXiv:2310.19370v2`, Section 3:

* Section 3, Theorem 3.5 (`\label{thm3.3}`):
  `IsGenCayleySet.connected_genCayleyGraph_iff_coset`.
* Section 3, Theorem 3.6 (`\label{thm3.4}`):
  `IsGenCayleySet.connected_genCayleyGraph_iff`.
* Section 3, Theorem 3.7 (bipartiteness of connected generalized Cayley graphs):
  `IsGenCayleySet.tfae_isBipartite_of_connected`,
  `IsGenCayleySet.isBipartite_iff_two_mul_natCard_eq`,
  `IsGenCayleySet.isBipartite_iff_index_eq_two`,
  `IsGenCayleySet.isBipartite_iff_disjoint_closure`.
* Section 3, Remark (abelian connectedness simplification):
  `IsGenCayleySet.map_closure_mul_inv_eq_self`,
  `IsGenCayleySet.connected_genCayleyGraph_comm_iff`.
-/

public section

namespace Papers.arxiv_2310_19370

open SimpleGraph
open scoped Pointwise

/-! ### 1. Right-Coset, Closure, and Bipartiteness Characterizations of Connectedness -/

section ConnectedCriteria

variable {G : Type*} [Group G]

private lemma subset_closure_mul_inv_mul_singleton {S : Set G} {s : G} (hs : s ∈ S) :
    S ⊆ (Subgroup.closure (S * S⁻¹) : Set G) * {s} := by
  intro t ht
  have hmem : t * s⁻¹ ∈ Subgroup.closure (S * S⁻¹) :=
    Subgroup.subset_closure (Set.mul_mem_mul ht (Set.inv_mem_inv.mpr hs))
  exact ⟨t * s⁻¹, hmem, s, rfl, by group⟩

private lemma closure_mul_inv_le_of_subset_coset {S : Set G} {H : Subgroup G} {g : G}
    (hsub : S ⊆ (H : Set G) * {g}) : Subgroup.closure (S * S⁻¹) ≤ H := by
  refine (Subgroup.closure_le H).mpr ?_
  rintro _ ⟨a, ha, b, hb, rfl⟩
  obtain ⟨h₁, hh₁, c₁, hc₁, rfl⟩ := hsub ha
  rw [Set.mem_singleton_iff] at hc₁
  have hb_inv : b⁻¹ ∈ S := Set.mem_inv.mp hb
  obtain ⟨h₃, hh₃, c₃, hc₃, hb_eq⟩ := hsub hb_inv
  rw [Set.mem_singleton_iff] at hc₃
  have hcalc : (h₁ * c₁) * b = h₁ * h₃⁻¹ := by
    calc (h₁ * c₁) * b = (h₁ * g) * (b⁻¹)⁻¹ := by rw [hc₁, inv_inv]
      _ = (h₁ * g) * (h₃ * g)⁻¹ := by rw [← hb_eq, hc₃]
      _ = h₁ * h₃⁻¹ := by group
  dsimp only
  rw [hcalc]
  exact H.mul_mem hh₁ (H.inv_mem hh₃)

private lemma closure_inv_mul_eq_of_index_eq_two {α : MulAut G} {S : Set G}
    (hS : IsGenCayleySet α S) (hidx : (Subgroup.closure (S * S⁻¹)).index = 2) :
    Subgroup.closure (S⁻¹ * S) = Subgroup.closure (S * S⁻¹) := by
  have hLK : Subgroup.closure (S⁻¹ * S) ≤ Subgroup.closure (S * S⁻¹) := by
    refine (Subgroup.closure_le _).mpr ?_
    rintro _ ⟨u, hu, b, hb, rfl⟩
    have ha : u⁻¹ ∈ S := Set.mem_inv.mp hu
    have hab : u⁻¹ * b⁻¹ ∈ Subgroup.closure (S * S⁻¹) :=
      Subgroup.subset_closure (Set.mul_mem_mul ha (Set.inv_mem_inv.mpr hb))
    have hiff₁ : u⁻¹ ∈ Subgroup.closure (S * S⁻¹) ↔ b⁻¹ ∈ Subgroup.closure (S * S⁻¹) :=
      (Subgroup.mul_mem_iff_of_index_two hidx).mp hab
    have hiff₂ : u ∈ Subgroup.closure (S * S⁻¹) ↔ b ∈ Subgroup.closure (S * S⁻¹) := by
      simpa [inv_mem_iff] using hiff₁
    exact (Subgroup.mul_mem_iff_of_index_two hidx).mpr hiff₂
  have hL_idx : (Subgroup.closure (S⁻¹ * S)).index = 2 := by
    have heq : ((Subgroup.closure (S⁻¹ * S)).map α.toMonoidHom).index =
        (Subgroup.closure (S⁻¹ * S)).index :=
      Subgroup.index_map_equiv (Subgroup.closure (S⁻¹ * S)) α
    rw [hS.map_closure_inv_mul, hidx] at heq
    exact heq.symm
  have hrel : (Subgroup.closure (S⁻¹ * S)).relIndex (Subgroup.closure (S * S⁻¹)) = 1 := by
    have hmul := Subgroup.relIndex_mul_index hLK
    rw [hidx, hL_idx] at hmul
    omega
  exact le_antisymm hLK (Subgroup.relIndex_eq_one.mp hrel)

private lemma coset_union_eq_univ_of_index_eq_two {H : Subgroup G} (hidx : H.index = 2) {s : G}
    (hs : s ∉ H) : (H : Set G) ∪ (H : Set G) * {s} = Set.univ := by
  ext x
  simp only [Set.mem_union, SetLike.mem_coe, Set.mem_univ, iff_true]
  by_cases hx : x ∈ H
  · exact Or.inl hx
  · right
    have hs_inv : s⁻¹ ∉ H := fun hmem ↦ hs (inv_mem_iff.mp hmem)
    have hxs : x * s⁻¹ ∈ H :=
      (Subgroup.mul_mem_iff_of_index_two hidx).mpr (iff_of_false hx hs_inv)
    exact ⟨x * s⁻¹, hxs, s, rfl, by group⟩

private lemma nontrivial_of_three_le_natCard (hcard : 3 ≤ Nat.card G) :
    Nontrivial G := by
  by_contra h
  rw [not_nontrivial_iff_subsingleton] at h
  have hcard1 : Nat.card G = 1 := @Nat.card_unique G ⟨1⟩ h
  omega

/-- Right-coset characterization of connectedness for `genCayleyGraph α S` on a finite group `G`
induced by an involutory automorphism `α`: `genCayleyGraph α S` is connected if and only if either
(i) `S` is not contained in any right coset of any proper subgroup of `G`, or
(ii) `H = Subgroup.closure (S * S⁻¹)` is a proper `α`-invariant subgroup of index `2` and `S` is
contained in a nontrivial right coset `H * {g}` (`g ∉ H`). -/
theorem IsGenCayleySet.connected_genCayleyGraph_iff_coset [Finite G] {α : MulAut G} {S : Set G}
    (hα : IsInvolutory α) (hS : IsGenCayleySet α S) :
    (genCayleyGraph α S).Connected ↔
      (∀ H : Subgroup G, H ≠ ⊤ → ∀ g : G, ¬ S ⊆ (H : Set G) * {g}) ∨
        (Subgroup.closure (S * S⁻¹) ≠ ⊤ ∧
          (Subgroup.closure (S * S⁻¹)).index = 2 ∧
          (Subgroup.closure (S * S⁻¹)).map α.toMonoidHom = Subgroup.closure (S * S⁻¹) ∧
          ∃ g ∉ Subgroup.closure (S * S⁻¹), S ⊆ (Subgroup.closure (S * S⁻¹) : Set G) * {g}) := by
  have hcard3 : 3 ≤ Nat.card G := hα.three_le_natCard
  have hNontriv : Nontrivial G := nontrivial_of_three_le_natCard hcard3
  let K : Subgroup G := Subgroup.closure (S * S⁻¹)
  let L : Subgroup G := Subgroup.closure (S⁻¹ * S)
  constructor
  · intro hConn
    have hSne : S.Nonempty := by
      by_contra hEmpty
      rw [Set.not_nonempty_iff_eq_empty] at hEmpty
      subst hEmpty
      exact not_connected_bot (by simpa using hConn)
    obtain ⟨s, hs⟩ := hSne
    have hL_le : L.index ≤ 2 := hS.index_closure_inv_mul_le_two hConn
    have hK_idx_eq : K.index = L.index := by
      have hmap : L.map (α : G →* G) = K := hS.map_closure_inv_mul
      rw [← hmap]
      exact Subgroup.index_map_equiv L α
    have hK_pos : K.index ≠ 0 := Subgroup.index_ne_zero_of_finite
    have hK_cases : K.index = 1 ∨ K.index = 2 := by omega
    rcases hK_cases with hK1 | hK2
    · left
      have hK_top : K = ⊤ := Subgroup.index_eq_one.mp hK1
      intro H hH g hsub
      apply hH
      exact top_unique (hK_top ▸ closure_mul_inv_le_of_subset_coset hsub)
    · right
      have hK_ne_top : K ≠ ⊤ := fun htop ↦ by simp [htop] at hK2
      have hLK_eq : L = K := closure_inv_mul_eq_of_index_eq_two hS hK2
      have hK_map : K.map α.toMonoidHom = K := hS.map_closure_mul_inv.trans hLK_eq
      have hs_notMem : s ∉ K := by
        intro hsK
        apply hK_ne_top
        rw [Subgroup.eq_top_iff']
        intro x
        have hreach : x ∈ {y : G | (genCayleyGraph α S).Reachable 1 y} := hConn 1 x
        rw [hS.setOf_reachable_one_eq hs] at hreach
        change x ∈ (L : Set G) ∪ (K : Set G) * {s} at hreach
        rw [hLK_eq] at hreach
        rcases hreach with hxK | ⟨k, hk, c, hc, rfl⟩
        · exact hxK
        · rw [Set.mem_singleton_iff] at hc
          subst hc
          exact K.mul_mem hk hsK
      exact ⟨hK_ne_top, hK2, hK_map, s, hs_notMem, subset_closure_mul_inv_mul_singleton hs⟩
  · rintro (hi | ⟨_, hK2, hK_map, g, hg_notMem, hsub⟩)
    · have hSne : S.Nonempty := by
        by_contra hEmpty
        rw [Set.not_nonempty_iff_eq_empty] at hEmpty
        subst hEmpty
        exact hi ⊥ bot_ne_top 1 (Set.empty_subset _)
      obtain ⟨s, hs⟩ := hSne
      have hK_top : K = ⊤ := by
        by_contra hK_ne
        exact hi K hK_ne s (subset_closure_mul_inv_mul_singleton hs)
      have hL_top : L = ⊤ := by
        have hmap : K.map α.toMonoidHom = L := hS.map_closure_mul_inv
        rw [← hmap, hK_top]
        exact Subgroup.map_top_of_surjective α.toMonoidHom α.surjective
      refine (genCayleyGraph α S).connected_iff_exists_forall_reachable.mpr ⟨1, fun x ↦ ?_⟩
      change x ∈ {y : G | (genCayleyGraph α S).Reachable 1 y}
      rw [hS.setOf_reachable_one_eq hs]
      change x ∈ (L : Set G) ∪ (K : Set G) * {s}
      simp [hL_top]
    · have hSne : S.Nonempty := by
        by_contra hEmpty
        rw [Set.not_nonempty_iff_eq_empty] at hEmpty
        subst hEmpty
        have hbot : Subgroup.closure ((∅ : Set G) * (∅ : Set G)⁻¹) = ⊥ := by simp
        change (Subgroup.closure ((∅ : Set G) * (∅ : Set G)⁻¹)).index = 2 at hK2
        rw [hbot, Subgroup.index_bot] at hK2
        omega
      obtain ⟨s, hs⟩ := hSne
      obtain ⟨k₀, hk₀, c₀, hc₀, hs_eq⟩ := hsub hs
      dsimp only at hs_eq
      rw [Set.mem_singleton_iff] at hc₀
      have hs_notMem : s ∉ K := fun hsK ↦ hg_notMem (by
        have hmul : k₀⁻¹ * (k₀ * g) = g := by group
        rw [← hmul, ← hc₀, hs_eq]
        exact K.mul_mem (K.inv_mem hk₀) hsK)
      have hLK_eq : L = K := hS.map_closure_mul_inv.symm.trans hK_map
      refine (genCayleyGraph α S).connected_iff_exists_forall_reachable.mpr ⟨1, fun x ↦ ?_⟩
      change x ∈ {y : G | (genCayleyGraph α S).Reachable 1 y}
      rw [hS.setOf_reachable_one_eq hs]
      change x ∈ (L : Set G) ∪ (K : Set G) * {s}
      rw [hLK_eq, coset_union_eq_univ_of_index_eq_two hK2 hs_notMem]
      trivial

/-- Subgroup-closure characterization of connectedness for `genCayleyGraph α S` on any finite group
`G`: `genCayleyGraph α S` is connected if and only if `Subgroup.closure S = ⊤`,
`(Subgroup.closure (S * S⁻¹)).index ≤ 2`, and `Subgroup.closure (S * S⁻¹)` is `α`-invariant. -/
theorem IsGenCayleySet.connected_genCayleyGraph_iff [Finite G] {α : MulAut G} {S : Set G}
    (hS : IsGenCayleySet α S) :
    (genCayleyGraph α S).Connected ↔
      Subgroup.closure S = ⊤ ∧
        (Subgroup.closure (S * S⁻¹)).index ≤ 2 ∧
        (Subgroup.closure (S * S⁻¹)).map α.toMonoidHom = Subgroup.closure (S * S⁻¹) := by
  by_cases hSub : Subsingleton G
  · have htop : ∀ H : Subgroup G, H = ⊤ := fun H ↦
      (Subgroup.eq_top_iff' H).mpr fun x ↦ Subsingleton.elim x 1 ▸ H.one_mem
    refine ⟨fun _ ↦ ⟨htop _, ?_, (htop _).trans (htop _).symm⟩, fun _ ↦ Connected.of_subsingleton⟩
    rw [htop (Subgroup.closure (S * S⁻¹)), Subgroup.index_top]
    omega
  · have hNontriv : Nontrivial G := not_subsingleton_iff_nontrivial.mp hSub
    by_cases hEmpty : S = ∅
    · subst hEmpty
      simp [not_connected_bot, Subgroup.closure_empty, bot_ne_top]
    · obtain ⟨s, hs⟩ := Set.nonempty_iff_ne_empty.mpr hEmpty
      constructor
      · intro hConn
        have hgen : Subgroup.closure S = ⊤ := by
          have hL_sub : Subgroup.closure (S⁻¹ * S) ≤ Subgroup.closure S := by
            refine (Subgroup.closure_le _).mpr ?_
            rintro _ ⟨u, hu, b, hb, rfl⟩
            have hu_mem : u ∈ Subgroup.closure S :=
              inv_inv u ▸ Subgroup.inv_mem _ (Subgroup.subset_closure (Set.mem_inv.mp hu))
            exact Subgroup.mul_mem _ hu_mem (Subgroup.subset_closure hb)
          have hK_sub : Subgroup.closure (S * S⁻¹) ≤ Subgroup.closure S := by
            refine (Subgroup.closure_le _).mpr ?_
            rintro _ ⟨a, ha, v, hv, rfl⟩
            have hv_mem : v ∈ Subgroup.closure S :=
              inv_inv v ▸ Subgroup.inv_mem _ (Subgroup.subset_closure (Set.mem_inv.mp hv))
            exact Subgroup.mul_mem _ (Subgroup.subset_closure ha) hv_mem
          rw [Subgroup.eq_top_iff']
          intro x
          have hreach : x ∈ {y : G | (genCayleyGraph α S).Reachable 1 y} := hConn 1 x
          rw [hS.setOf_reachable_one_eq hs] at hreach
          rcases hreach with hxL | ⟨k, hk, c, hc, rfl⟩
          · exact hL_sub hxL
          · rw [Set.mem_singleton_iff] at hc
            rw [hc]
            exact Subgroup.mul_mem _ (hK_sub hk) (Subgroup.subset_closure hs)
        have hL_le : (Subgroup.closure (S⁻¹ * S)).index ≤ 2 :=
          hS.index_closure_inv_mul_le_two hConn
        have hK_idx : (Subgroup.closure (S * S⁻¹)).index = (Subgroup.closure (S⁻¹ * S)).index := by
          rw [← hS.map_closure_inv_mul]
          exact Subgroup.index_map_equiv (Subgroup.closure (S⁻¹ * S)) α
        have hK_le : (Subgroup.closure (S * S⁻¹)).index ≤ 2 := by omega
        have hK_pos : (Subgroup.closure (S * S⁻¹)).index ≠ 0 := Subgroup.index_ne_zero_of_finite
        have hK_cases :
            (Subgroup.closure (S * S⁻¹)).index = 1 ∨ (Subgroup.closure (S * S⁻¹)).index = 2 := by
          omega
        have hK_map :
            (Subgroup.closure (S * S⁻¹)).map α.toMonoidHom = Subgroup.closure (S * S⁻¹) := by
          rcases hK_cases with hK1 | hK2
          · have hK_top : Subgroup.closure (S * S⁻¹) = ⊤ := Subgroup.index_eq_one.mp hK1
            rw [hK_top]
            exact Subgroup.map_top_of_surjective α.toMonoidHom α.surjective
          · exact hS.map_closure_mul_inv.trans (closure_inv_mul_eq_of_index_eq_two hS hK2)
        exact ⟨hgen, hK_le, hK_map⟩
      · rintro ⟨hgen, hK_le, hK_map⟩
        have hLK_eq : Subgroup.closure (S⁻¹ * S) = Subgroup.closure (S * S⁻¹) :=
          hS.map_closure_mul_inv.symm.trans hK_map
        have hK_pos : (Subgroup.closure (S * S⁻¹)).index ≠ 0 := Subgroup.index_ne_zero_of_finite
        have hK_cases :
            (Subgroup.closure (S * S⁻¹)).index = 1 ∨ (Subgroup.closure (S * S⁻¹)).index = 2 := by
          omega
        refine (genCayleyGraph α S).connected_iff_exists_forall_reachable.mpr ⟨1, fun x ↦ ?_⟩
        change x ∈ {y : G | (genCayleyGraph α S).Reachable 1 y}
        rw [hS.setOf_reachable_one_eq hs, hLK_eq]
        rcases hK_cases with hK1 | hK2
        · have hK_top : Subgroup.closure (S * S⁻¹) = ⊤ := Subgroup.index_eq_one.mp hK1
          simp [hK_top]
        · have hs_notMem : s ∉ Subgroup.closure (S * S⁻¹) := by
            intro hsK
            have hS_sub : S ⊆ (Subgroup.closure (S * S⁻¹) : Set G) := by
              intro t ht
              obtain ⟨k, hk, c, hc, rfl⟩ := subset_closure_mul_inv_mul_singleton hs ht
              rw [Set.mem_singleton_iff] at hc
              rw [hc]
              exact (Subgroup.closure (S * S⁻¹)).mul_mem hk hsK
            have htop : (⊤ : Subgroup G) ≤ Subgroup.closure (S * S⁻¹) :=
              hgen ▸ (Subgroup.closure_le _).mpr hS_sub
            have hK_top : Subgroup.closure (S * S⁻¹) = ⊤ := top_unique htop
            simp [hK_top] at hK2
          rw [coset_union_eq_univ_of_index_eq_two hK2 hs_notMem]
          trivial

private lemma coloring_fin_two_walk_parity {V : Type*} {Γ : SimpleGraph V}
    (c : Γ.Coloring (Fin 2)) {u v : V} (w : Γ.Walk u v) :
    (Even w.length → c u = c v) ∧ (Odd w.length → c u ≠ c v) := by
  induction w with
  | nil =>
    refine ⟨fun _ ↦ rfl, fun hodd ↦ ?_⟩
    simp at hodd
  | @cons u z v hadj w' ih =>
    have huz : c u ≠ c z := c.valid hadj
    constructor
    · intro heven
      have hodd' : Odd w'.length := by
        rw [Walk.length_cons, Nat.even_add_one, Nat.not_even_iff_odd] at heven
        exact heven
      have hzv : c z ≠ c v := ih.2 hodd'
      have hlt₁ := (c u).isLt
      have hlt₂ := (c z).isLt
      have hlt₃ := (c v).isLt
      simp only [ne_eq, Fin.ext_iff] at huz hzv ⊢
      omega
    · intro hodd
      have heven' : Even w'.length := by
        rw [Walk.length_cons] at hodd
        rcases Nat.even_or_odd w'.length with he | ho
        · exact he
        · exact absurd hodd (Nat.not_odd_iff_even.mpr ho.add_one)
      have hzv : c z = c v := ih.1 heven'
      exact hzv ▸ huz

/-- For a connected generalized Cayley graph `genCayleyGraph α S` on a finite group `G` induced by
an involutory automorphism `α`, the following three conditions are equivalent:
1. `genCayleyGraph α S` is bipartite;
2. `2 * Nat.card (Subgroup.closure (S * S⁻¹)) = Nat.card G`;
3. `S` is disjoint from `Subgroup.closure (S * S⁻¹)`. -/
theorem IsGenCayleySet.tfae_isBipartite_of_connected [Finite G] {α : MulAut G} {S : Set G}
    (hα : IsInvolutory α) (hS : IsGenCayleySet α S) (hConn : (genCayleyGraph α S).Connected) :
    List.TFAE
      [(genCayleyGraph α S).IsBipartite,
        2 * Nat.card (Subgroup.closure (S * S⁻¹)) = Nat.card G,
        Disjoint S (Subgroup.closure (S * S⁻¹) : Set G)] := by
  have hcard3 : 3 ≤ Nat.card G := hα.three_le_natCard
  have hNontriv : Nontrivial G := nontrivial_of_three_le_natCard hcard3
  have hSne : S.Nonempty := by
    by_contra hEmpty
    rw [Set.not_nonempty_iff_eq_empty] at hEmpty
    subst hEmpty
    exact not_connected_bot (by simpa using hConn)
  obtain ⟨s₀, hs₀⟩ := hSne
  obtain ⟨hgen, hK_le, hK_map⟩ := hS.connected_genCayleyGraph_iff.mp hConn
  have hLK_eq : Subgroup.closure (S⁻¹ * S) = Subgroup.closure (S * S⁻¹) :=
    hS.map_closure_mul_inv.symm.trans hK_map
  have hK_pos_idx : (Subgroup.closure (S * S⁻¹)).index ≠ 0 := Subgroup.index_ne_zero_of_finite
  have hK_card_pos : 0 < Nat.card (Subgroup.closure (S * S⁻¹)) := Nat.card_pos
  tfae_have 1 → 2 := by
    rintro ⟨c⟩
    have hs₀_notMem : s₀ ∉ Subgroup.closure (S * S⁻¹) := by
      intro hs₀K
      have hs₀_even : s₀ ∈ genCayleyEvenClassOne α S := by
        rw [hS.genCayleyEvenClassOne_eq_closure, hLK_eq]
        exact hs₀K
      rw [mem_genCayleyEvenClassOne, genCayleyEvenWalkRel_iff] at hs₀_even
      obtain ⟨w, heven⟩ := hs₀_even
      have heq : c 1 = c s₀ := (coloring_fin_two_walk_parity c w).1 heven
      have hadj : (genCayleyGraph α S).Adj 1 s₀ :=
        hS.genCayleyGraph_adj_iff_exists.mpr ⟨s₀, hs₀, by simp⟩
      exact c.valid hadj heq
    have hK_ne_top : Subgroup.closure (S * S⁻¹) ≠ ⊤ :=
      fun htop ↦ hs₀_notMem (htop ▸ Subgroup.mem_top s₀)
    have hK_ne_one : (Subgroup.closure (S * S⁻¹)).index ≠ 1 :=
      mt Subgroup.index_eq_one.mp hK_ne_top
    have hK2 : (Subgroup.closure (S * S⁻¹)).index = 2 := by omega
    calc 2 * Nat.card (Subgroup.closure (S * S⁻¹))
        = (Subgroup.closure (S * S⁻¹)).index *
            Nat.card (Subgroup.closure (S * S⁻¹)) := by rw [hK2]
      _ = Nat.card G := (Subgroup.closure (S * S⁻¹)).index_mul_card
  tfae_have 2 → 3 := by
    intro h2card
    have hK2 : (Subgroup.closure (S * S⁻¹)).index = 2 := by
      have hmul := (Subgroup.closure (S * S⁻¹)).index_mul_card.trans h2card.symm
      exact Nat.eq_of_mul_eq_mul_right hK_card_pos hmul
    have hK_ne_top : Subgroup.closure (S * S⁻¹) ≠ ⊤ := fun htop ↦ by simp [htop] at hK2
    refine Set.disjoint_left.mpr fun a haS haK ↦ hK_ne_top ?_
    have hS_sub : S ⊆ (Subgroup.closure (S * S⁻¹) : Set G) := by
      intro b hbS
      obtain ⟨k, hk, c, hc, rfl⟩ := subset_closure_mul_inv_mul_singleton haS hbS
      rw [Set.mem_singleton_iff] at hc
      rw [hc]
      exact (Subgroup.closure (S * S⁻¹)).mul_mem hk haK
    exact top_unique (hgen ▸ (Subgroup.closure_le _).mpr hS_sub)
  tfae_have 3 → 1 := by
    intro hDisj
    have hK_ne_top : Subgroup.closure (S * S⁻¹) ≠ ⊤ := fun htop ↦ by
      rw [htop] at hDisj
      exact Set.disjoint_left.mp hDisj hs₀ (Subgroup.mem_top s₀)
    have hK_ne_one : (Subgroup.closure (S * S⁻¹)).index ≠ 1 :=
      mt Subgroup.index_eq_one.mp hK_ne_top
    have hK2 : (Subgroup.closure (S * S⁻¹)).index = 2 := by omega
    have hα_mem : ∀ x : G, α x ∈ Subgroup.closure (S * S⁻¹) ↔ x ∈ Subgroup.closure (S * S⁻¹) := by
      intro x
      constructor
      · intro hαx
        have hmem : α.toMonoidHom (α x) ∈ (Subgroup.closure (S * S⁻¹)).map α.toMonoidHom :=
          Subgroup.mem_map_of_mem _ hαx
        rw [hK_map] at hmem
        simpa [hS.apply_apply] using hmem
      · intro hx
        have hmem : α.toMonoidHom x ∈ (Subgroup.closure (S * S⁻¹)).map α.toMonoidHom :=
          Subgroup.mem_map_of_mem _ hx
        rwa [hK_map] at hmem
    refine IsBipartiteWith.isBipartite
      (s := (Subgroup.closure (S * S⁻¹) : Set G)) (t := (Subgroup.closure (S * S⁻¹) : Set G)ᶜ)
      ⟨disjoint_compl_right, fun x y hadj ↦ ?_⟩
    obtain ⟨s, hs, rfl⟩ := hS.genCayleyGraph_adj_iff_exists.mp hadj
    have hs_notMem : s ∉ Subgroup.closure (S * S⁻¹) := Set.disjoint_left.mp hDisj hs
    have hy_iff : α x * s ∈ Subgroup.closure (S * S⁻¹) ↔ x ∉ Subgroup.closure (S * S⁻¹) := by
      rw [Subgroup.mul_mem_iff_of_index_two hK2, hα_mem]
      exact ⟨fun hiff hx ↦ hs_notMem (hiff.mp hx), fun hx ↦ iff_of_false hx hs_notMem⟩
    by_cases hx : x ∈ Subgroup.closure (S * S⁻¹)
    · exact Or.inl ⟨hx, fun hy ↦ (hy_iff.mp hy) hx⟩
    · exact Or.inr ⟨hx, hy_iff.mpr hx⟩
  tfae_finish

/-- A connected generalized Cayley graph `genCayleyGraph α S` on a finite group `G` induced by an
involutory automorphism `α` is bipartite if and only if
`2 * Nat.card (Subgroup.closure (S * S⁻¹)) = Nat.card G`. -/
theorem IsGenCayleySet.isBipartite_iff_two_mul_natCard_eq [Finite G] {α : MulAut G} {S : Set G}
    (hα : IsInvolutory α) (hS : IsGenCayleySet α S) (hConn : (genCayleyGraph α S).Connected) :
    (genCayleyGraph α S).IsBipartite ↔
      2 * Nat.card (Subgroup.closure (S * S⁻¹)) = Nat.card G :=
  (hS.tfae_isBipartite_of_connected hα hConn).out 1 2

/-- A connected generalized Cayley graph `genCayleyGraph α S` on a finite group `G` induced by an
involutory automorphism `α` is bipartite if and only if
`(Subgroup.closure (S * S⁻¹)).index = 2`. -/
theorem IsGenCayleySet.isBipartite_iff_index_eq_two [Finite G] {α : MulAut G} {S : Set G}
    (hα : IsInvolutory α) (hS : IsGenCayleySet α S) (hConn : (genCayleyGraph α S).Connected) :
    (genCayleyGraph α S).IsBipartite ↔ (Subgroup.closure (S * S⁻¹)).index = 2 := by
  rw [hS.isBipartite_iff_two_mul_natCard_eq hα hConn]
  set K : Subgroup G := Subgroup.closure (S * S⁻¹)
  have hpos : 0 < Nat.card K := Nat.card_pos
  constructor
  · intro h2
    have hmul : K.index * Nat.card K = 2 * Nat.card K := K.index_mul_card.trans h2.symm
    exact Nat.eq_of_mul_eq_mul_right hpos hmul
  · intro hidx
    calc 2 * Nat.card K = K.index * Nat.card K := by rw [hidx]
      _ = Nat.card G := K.index_mul_card

/-- A connected generalized Cayley graph `genCayleyGraph α S` on a finite group `G` induced by an
involutory automorphism `α` is bipartite if and only if `S` is disjoint from
`Subgroup.closure (S * S⁻¹)`. -/
theorem IsGenCayleySet.isBipartite_iff_disjoint_closure [Finite G] {α : MulAut G} {S : Set G}
    (hα : IsInvolutory α) (hS : IsGenCayleySet α S) (hConn : (genCayleyGraph α S).Connected) :
    (genCayleyGraph α S).IsBipartite ↔ Disjoint S (Subgroup.closure (S * S⁻¹) : Set G) :=
  (hS.tfae_isBipartite_of_connected hα hConn).out 1 3

end ConnectedCriteria

/-! ### 2. Connectedness on Commutative Groups -/

section CommGroupConnected

variable {G : Type*} [CommGroup G]

/-- On a commutative group `G`, `Subgroup.closure (S * S⁻¹)` is automatically invariant under `α`
for every generalized Cayley subset `S` induced by `α`. -/
theorem IsGenCayleySet.map_closure_mul_inv_eq_self {α : MulAut G} {S : Set G}
    (hS : IsGenCayleySet α S) :
    (Subgroup.closure (S * S⁻¹)).map α.toMonoidHom = Subgroup.closure (S * S⁻¹) := by
  rw [hS.map_closure_mul_inv, mul_comm]

/-- On a finite commutative group `G`, `genCayleyGraph α S` is connected if and only if
`Subgroup.closure S = ⊤` and `(Subgroup.closure (S * S⁻¹)).index ≤ 2`. -/
theorem IsGenCayleySet.connected_genCayleyGraph_comm_iff [Finite G] {α : MulAut G} {S : Set G}
    (hS : IsGenCayleySet α S) :
    (genCayleyGraph α S).Connected ↔
      Subgroup.closure S = ⊤ ∧ (Subgroup.closure (S * S⁻¹)).index ≤ 2 := by
  rw [hS.connected_genCayleyGraph_iff]
  exact and_congr_right fun _ ↦ and_iff_left hS.map_closure_mul_inv_eq_self

end CommGroupConnected

end Papers.arxiv_2310_19370
