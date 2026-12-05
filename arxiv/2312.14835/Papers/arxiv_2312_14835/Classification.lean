module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amir Hosseini, Mehdi Alaeiyan,
   Zohreh Aliannejadi, "Classification of 3-GNDB Graphs", arXiv:2312.14835,
   https://arxiv.org/abs/2312.14835. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs formalized in Lean 4; no endorsement
   by the original authors is implied. See README.md. -/

public import Papers.arxiv_2312_14835.Structure
public import Mathlib.Tactic.NormNum

/-!
# Classification of `3`-GNDB Graphs with `γ_Γ ∈ {1, 2}` and Concrete Witnesses (Section 2)

This module formalizes the complete classification results of Section 2 (lines 153–245) of
Hosseini, Alaeiyan, and Aliannejadi (`arXiv:2312.14835`), together with unconditional concrete
joint witnesses:

* `isKGNDB_one_iff` and `isThreeGNDB_one_iff` (Section 2, lines 153–158): a finite graph `G` is
  `3`-GNDB with `γ_Γ = 1` if and only if `G ≃g K_{1, 3}` (and more generally `K_{1, k}` for any
  `k ≥ 2`), with diameter `d = 2` (ruling out `d = 1` and `d = 3`).
* `isThreeGNDB_two_iff` (**Theorem 2.5**): a finite graph `G` is `3`-GNDB with
  `γ_Γ = 2` if and only if `G ≃g K_{2, 6}`, together with
  `not_isThreeGNDB_two_of_diam_three_to_six` ruling out `3 ≤ d ≤ 6`.
* `isThreeGNDB_one_or_two_iff` and `exists_isThreeGNDB_mem_one_two_iff`: combined classification
  for `γ_Γ ∈ {1, 2}`.
* `threeGNDB_concrete_joint_witnesses`: unconditional concrete joint witnesses simultaneously
  instantiating `K_{1, 3}`, `K_{2, 6}`, their non-isomorphism, and the infinite family
  `K_{n, 3n}` (`n ≥ 1`).
-/

@[expose] public section

namespace Papers.arxiv_2312_14835

open SimpleGraph

section DegreeAndConnectivityHelpers

variable {V : Type*}

theorem eq_univ_of_connected_of_adj_closed {G : SimpleGraph V} (hconn : G.Connected)
    {C : Set V} {u₀ : V} (hu₀ : u₀ ∈ C)
    (hclosed : ∀ ⦃x y : V⦄, x ∈ C → G.Adj x y → y ∈ C) :
    C = Set.univ := by
  ext x
  simp only [Set.mem_univ, iff_true]
  obtain ⟨p⟩ := hconn u₀ x
  induction p with
  | nil =>
    exact hu₀
  | @cons a b c hab _ ih =>
    exact ih (hclosed hu₀ hab)

theorem closerSet_eq_singleton_of_neighborSet_eq_singleton {G : SimpleGraph V}
    (hconn : G.Connected) {v u : V} (hvu : G.Adj v u) (hnb : G.neighborSet v = {u}) :
    closerSet G v u = {v} := by
  ext x
  simp only [mem_closerSet, Set.mem_singleton_iff]
  constructor
  · intro hlt
    by_contra hxv
    obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist v x
    rw [dist_comm] at hp
    cases p with
    | nil =>
      exact hxv rfl
    | @cons _ w _ hvw rest =>
      have hw_mem : w ∈ G.neighborSet v := hvw
      rw [hnb, Set.mem_singleton_iff] at hw_mem
      simp only [Walk.length_cons] at hp
      have hdu : G.dist x u ≤ rest.length := by
        rw [← hw_mem, dist_comm]
        exact dist_le rest
      omega
  · rintro rfl
    exact self_mem_closerSet_of_adj hvu

theorem neighborSet_eq_singleton_of_closerSet_ncard_eq_one [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) (hbip : G.IsBipartite) {y x : V} (hyx : G.Adj y x)
    (hcard : (closerSet G y x).ncard = 1) :
    G.neighborSet y = {x} := by
  have hy_mem : y ∈ closerSet G y x := self_mem_closerSet_of_adj hyx
  have hcl_eq : closerSet G y x = {y} := by
    have hsub : ({y} : Set V) ⊆ closerSet G y x := Set.singleton_subset_iff.mpr hy_mem
    refine (Set.eq_of_subset_of_ncard_le hsub ?_).symm
    rw [hcard, Set.ncard_singleton]
  ext z
  simp only [mem_neighborSet, Set.mem_singleton_iff]
  constructor
  · intro hyz
    by_contra hzx
    have hz_nb : z ∈ G.neighborSet y := hyz
    rw [neighborSet_eq_insert_distLayer_one_two hconn hbip hyx] at hz_nb
    rcases hz_nb with rfl | ⟨hd1, hd2⟩
    · exact hzx rfl
    · have hz_cl : z ∈ closerSet G y x := by
        rw [mem_closerSet, hd1, hd2]
        exact Nat.one_lt_two
      rw [hcl_eq, Set.mem_singleton_iff] at hz_cl
      subst hz_cl
      exact hyz.ne rfl
  · rintro rfl
    exact hyx

theorem one_le_neighborSet_ncard_of_connected_ne_bot [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) (hne : G ≠ ⊥) (v : V) :
    1 ≤ (G.neighborSet v).ncard := by
  have hnt : Nontrivial V := nontrivial_of_ne_bot hne
  obtain ⟨y, hyv⟩ := exists_ne v
  obtain ⟨p⟩ := hconn v y
  cases p with
  | nil =>
    exact False.elim (hyv rfl)
  | @cons _ w _ hvw _ =>
    have hsub : ({w} : Set V) ⊆ G.neighborSet v := Set.singleton_subset_iff.mpr hvw
    have hle := Set.ncard_le_ncard hsub
    rwa [Set.ncard_singleton] at hle

theorem two_le_neighborSet_ncard_of_isKGNDB [Finite V] {G : SimpleGraph V} {k γ : ℕ}
    (hG : IsKGNDB G k γ) (hk : 2 ≤ k) (hγ : 2 ≤ γ) (v : V) :
    2 ≤ (G.neighborSet v).ncard := by
  have hge1 := one_le_neighborSet_ncard_of_connected_ne_bot hG.1 hG.2.1 v
  by_contra hlt2
  have heq1 : (G.neighborSet v).ncard = 1 := by omega
  obtain ⟨u, hu⟩ := Set.ncard_eq_one.mp heq1
  have hvu : G.Adj v u := by
    have humem : u ∈ G.neighborSet v := by
      rw [hu]
      exact Set.mem_singleton u
    exact humem
  have hcl : closerSet G v u = {v} :=
    closerSet_eq_singleton_of_neighborSet_eq_singleton hG.1 hvu hu
  have hcl_card : (closerSet G v u).ncard = 1 := by
    rw [hcl, Set.ncard_singleton]
  have hkγ : 4 ≤ k * γ := Nat.mul_le_mul hk hγ
  rcases hG.2.2.2.2 hvu with ⟨ha, _⟩ | ⟨_, ha⟩
  · omega
  · omega

end DegreeAndConnectivityHelpers

section GammaOneClassification

variable {V : Type*}

/-- General `γ_Γ = 1` classification for `k ≥ 2`: A finite graph `G` is `k`-GNDB with `γ = 1`
if and only if `G` is isomorphic to the star graph `K_{1, k}`. -/
theorem isKGNDB_one_iff [Finite V] {G : SimpleGraph V} {k : ℕ} (hk : 2 ≤ k) :
    IsKGNDB G k 1 ↔ Nonempty (G ≃g completeBipartiteGraph (Fin 1) (Fin k)) := by
  constructor
  · intro hG
    have hbip := hG.isBipartite hk
    have hcardV : Nat.card V = k + 1 := by
      simpa using hG.natCard_vertices_eq hk
    obtain ⟨u₀, v₀, huv₀⟩ := exists_adj_of_ne_bot hG.2.1
    obtain ⟨a₀, b₀, hab₀, hcl_b₀⟩ :
        ∃ a₀ b₀ : V, G.Adj a₀ b₀ ∧ (closerSet G b₀ a₀).ncard = 1 := by
      rcases hG.2.2.2.2 huv₀ with ⟨_, hb⟩ | ⟨_, ha⟩
      · exact ⟨u₀, v₀, huv₀, hb⟩
      · exact ⟨v₀, u₀, huv₀.symm, ha⟩
    have hnb_b₀ : G.neighborSet b₀ = {a₀} :=
      neighborSet_eq_singleton_of_closerSet_ncard_eq_one hG.1 hbip hab₀.symm hcl_b₀
    have ha₀_deg_ge2 : 2 ≤ (G.neighborSet a₀).ncard := by
      have hge1 := one_le_neighborSet_ncard_of_connected_ne_bot hG.1 hG.2.1 a₀
      by_contra hlt2
      have heq1 : (G.neighborSet a₀).ncard = 1 := by omega
      have hsub_b₀ : ({b₀} : Set V) ⊆ G.neighborSet a₀ := Set.singleton_subset_iff.mpr hab₀
      have hnb_a₀ : G.neighborSet a₀ = {b₀} :=
        (Set.eq_of_subset_of_ncard_le hsub_b₀ (by simp [heq1])).symm
      let C : Set V := {a₀, b₀}
      have hC_univ : C = Set.univ := by
        refine eq_univ_of_connected_of_adj_closed hG.1 (Or.inl rfl) ?_
        intro x y hx hxy
        rcases hx with hxa | hxb
        · rw [hxa] at hxy
          have hy : y ∈ G.neighborSet a₀ := hxy
          rw [hnb_a₀, Set.mem_singleton_iff] at hy
          exact Or.inr hy
        · rw [hxb] at hxy
          have hy : y ∈ G.neighborSet b₀ := hxy
          rw [hnb_b₀, Set.mem_singleton_iff] at hy
          exact Or.inl hy
      have hC_le : C.ncard ≤ 2 := by
        have hpair : C = {a₀} ∪ {b₀} := rfl
        rw [hpair]
        exact (Set.ncard_union_le {a₀} {b₀}).trans (by simp)
      rw [hC_univ, Set.ncard_univ, hcardV] at hC_le
      omega
    have hleaf_of_nb : ∀ y ∈ G.neighborSet a₀, G.neighborSet y = {a₀} := by
      intro y hay
      rcases hG.2.2.2.2 hay with ⟨_, hcy⟩ | ⟨_, hca⟩
      · exact neighborSet_eq_singleton_of_closerSet_ncard_eq_one hG.1 hbip hay.symm hcy
      · have hnb_a₀ : G.neighborSet a₀ = {y} :=
          neighborSet_eq_singleton_of_closerSet_ncard_eq_one hG.1 hbip hay hca
        have hc1 : (G.neighborSet a₀).ncard = 1 := by
          rw [hnb_a₀, Set.ncard_singleton]
        omega
    let S : Set V := {a₀}
    let T : Set V := G.neighborSet a₀
    have hdisj : Disjoint S T := by
      rw [Set.disjoint_singleton_left, mem_neighborSet]
      exact G.loopless.irrefl a₀
    have hunion : S ∪ T = Set.univ := by
      refine eq_univ_of_connected_of_adj_closed hG.1 (Or.inl rfl) ?_
      intro x y hx hxy
      rcases hx with hxa | hxT
      · rw [Set.mem_singleton_iff.mp hxa] at hxy
        exact Or.inr hxy
      · have hnb_x := hleaf_of_nb x hxT
        have hy : y ∈ G.neighborSet x := hxy
        rw [hnb_x, Set.mem_singleton_iff] at hy
        exact Or.inl hy
    have hS_card : S.ncard = 1 := Set.ncard_singleton a₀
    have hT_card : T.ncard = k := by
      have hsum : (S ∪ T).ncard = S.ncard + T.ncard := Set.ncard_union_eq hdisj
      rw [hunion, Set.ncard_univ, hcardV, hS_card] at hsum
      omega
    have hindS : ∀ ⦃u v : V⦄, u ∈ S → v ∈ S → ¬ G.Adj u v := by
      intro u v hu hv
      rw [Set.mem_singleton_iff.mp hu, Set.mem_singleton_iff.mp hv]
      exact G.loopless.irrefl a₀
    have hindT : ∀ ⦃u v : V⦄, u ∈ T → v ∈ T → ¬ G.Adj u v := by
      intro u v hu hv huv
      have hv_nb : v ∈ G.neighborSet u := huv
      rw [hleaf_of_nb u hu, Set.mem_singleton_iff] at hv_nb
      rw [hv_nb] at hv
      exact G.loopless.irrefl a₀ hv
    have hcomp : ∀ ⦃u v : V⦄, u ∈ S → v ∈ T → G.Adj u v := by
      intro u v hu hv
      rw [Set.mem_singleton_iff.mp hu]
      exact hv
    exact iso_completeBipartiteGraph_of_bipartition hdisj hunion hS_card hT_card hindS hindT hcomp
  · rintro ⟨e⟩
    have hk_pos : 0 < k := by omega
    have hK₁ := isKGNDB_completeBipartiteGraph hk_pos Nat.zero_lt_one
    let eR : completeBipartiteGraph (Fin 1) (Fin k) ≃g
        completeBipartiteGraph (Fin 1) (Fin (k * 1)) :=
      { toEquiv := Equiv.sumCongr (Equiv.refl (Fin 1)) (finCongr (Nat.mul_one k).symm)
        map_rel_iff' := by
          intro x y
          rcases x with a | b
          · rcases y with a' | b'
            · simp
            · simp
          · rcases y with a' | b'
            · simp
            · simp }
    exact (iso_isKGNDB_iff (e.trans eR)).mpr hK₁

/-- Section 2 classification for `γ_Γ = 1` (`JART.tex`, lines 153–158): A finite graph `G` is
`3`-GNDB with `γ_Γ = 1` if and only if `G` is isomorphic to `K_{1, 3}`. -/
theorem isThreeGNDB_one_iff [Finite V] {G : SimpleGraph V} :
    IsThreeGNDB G 1 ↔ Nonempty (G ≃g completeBipartiteGraph (Fin 1) (Fin 3)) :=
  isKGNDB_one_iff (by decide)

/-- Every `3`-GNDB graph with `γ_Γ = 1` has diameter `2` (in particular, neither `d = 1` nor
`d = 3` occurs; cf. `JART.tex`, lines 154–157). -/
theorem IsThreeGNDB.diam_eq_two_of_one [Finite V] {G : SimpleGraph V}
    (hG : IsThreeGNDB G 1) :
    G.diam = 2 := by
  obtain ⟨e⟩ := isThreeGNDB_one_iff.mp hG
  have hdK := diam_completeBipartiteGraph_eq_two (k := 3) (n := 1) (by decide) (by decide)
  exact (iso_diam_eq e).trans hdK

theorem not_isThreeGNDB_one_of_diam_ne_two [Finite V] {G : SimpleGraph V}
    (hd : G.diam ≠ 2) :
    ¬ IsThreeGNDB G 1 :=
  fun hG ↦ hd hG.diam_eq_two_of_one

end GammaOneClassification

section TheoremTwoFive

variable {V : Type*}

/-- **Theorem 2.5** (`\label{th2.5}` in `JART.tex`): A finite graph `G` is `3`-GNDB with
`γ_Γ = 2` if and only if `G` is isomorphic to `K_{2, 6}`
(`completeBipartiteGraph (Fin 2) (Fin 6)`). -/
theorem isThreeGNDB_two_iff [Finite V] {G : SimpleGraph V} :
    IsThreeGNDB G 2 ↔ Nonempty (G ≃g completeBipartiteGraph (Fin 2) (Fin 6)) := by
  constructor
  · intro hG
    classical
    let _ : Fintype V := Fintype.ofFinite V
    have hbip : G.IsBipartite := hG.isBipartite
    obtain ⟨c⟩ := hG.isBipartite
    have hcardV : Nat.card V = 8 := by
      simpa using hG.natCard_vertices_eq
    have hdeg2 : ∀ x : V, 2 ≤ (G.neighborSet x).ncard :=
      two_le_neighborSet_ncard_of_isKGNDB hG (by decide) (by decide)
    have hne_univ : (Finset.univ : Finset V).Nonempty := by
      have : Nonempty V := hG.1.nonempty
      exact Finset.univ_nonempty
    obtain ⟨u₀, _, hu₀_min⟩ := Finset.exists_min_image Finset.univ (wienerTransmission G) hne_univ
    -- Step 1: For every neighbor `v` of `u₀`, `|W_{v, u₀}| = 2`.
    have hcl_two : ∀ v ∈ G.neighborSet u₀, (closerSet G v u₀).ncard = 2 := by
      intro v huv
      have hmin_v : wienerTransmission G u₀ ≤ wienerTransmission G v :=
        hu₀_min v (Finset.mem_univ v)
      have hstep := hG.wienerTransmission_step huv
      have hdiff_eq : wienerTransmission G v - wienerTransmission G u₀ = 4 := by
        rcases hstep with hpos | hneg
        · norm_num at hpos
          exact hpos
        · norm_num at hneg
          omega
      rw [wienerTransmission_sub_eq hG.1 huv] at hdiff_eq
      have hsum_cl := bipartite_closerSet_ncard_add hG.1 hbip huv
      rw [hcardV] at hsum_cl
      omega
    -- Step 2: Every neighbor `v` of `u₀` has degree `2`, with unique other neighbor `w` and
    -- `W_{v, u₀} = {v, w}`.
    have hnb_v_struct : ∀ v ∈ G.neighborSet u₀,
        ∃ w : V, w ≠ u₀ ∧ G.neighborSet v = {u₀, w} ∧ closerSet G v u₀ = {v, w} := by
      intro v huv
      let R : Set V := G.neighborSet v \ {u₀}
      have hu₀_in_nb : u₀ ∈ G.neighborSet v := huv.symm
      have hnb_split : G.neighborSet v = {u₀} ∪ R := by
        ext z
        simp only [R, Set.mem_union, Set.mem_singleton_iff, Set.mem_sdiff]
        by_cases hzu : z = u₀
        · subst hzu
          simp [hu₀_in_nb]
        · simp [hzu]
      have hdisj_u₀_R : Disjoint ({u₀} : Set V) R := by
        rw [Set.disjoint_singleton_left]
        simp [R]
      have hR_ge1 : 1 ≤ R.ncard := by
        have hnb_ge2 := hdeg2 v
        rw [hnb_split, Set.ncard_union_eq hdisj_u₀_R, Set.ncard_singleton] at hnb_ge2
        omega
      have hvR_sub : {v} ∪ R ⊆ closerSet G v u₀ := by
        intro z hz
        rcases hz with rfl | ⟨hz_nb, hz_ne⟩
        · exact self_mem_closerSet_of_adj huv.symm
        · rw [neighborSet_eq_insert_distLayer_one_two hG.1 hbip huv.symm] at hz_nb
          rcases hz_nb with rfl | ⟨hd1, hd2⟩
          · exact False.elim (hz_ne rfl)
          · rw [mem_closerSet, hd1, hd2]
            exact Nat.one_lt_two
      have hdisj_v_R : Disjoint ({v} : Set V) R := by
        rw [Set.disjoint_singleton_left]
        rintro ⟨hvv, _⟩
        exact G.loopless.irrefl v hvv
      have hvR_le2 : ({v} ∪ R).ncard ≤ 2 := by
        rw [← hcl_two v huv]
        exact Set.ncard_le_ncard hvR_sub
      rw [Set.ncard_union_eq hdisj_v_R, Set.ncard_singleton] at hvR_le2
      have hR_eq1 : R.ncard = 1 := by omega
      obtain ⟨w, hwR⟩ := Set.ncard_eq_one.mp hR_eq1
      have hw_mem_R : w ∈ R := by
        rw [hwR]
        exact Set.mem_singleton w
      have hw_ne_u₀ : w ≠ u₀ := hw_mem_R.2
      have hnb_eq : G.neighborSet v = {u₀, w} := by
        rw [hnb_split, hwR]
        rfl
      have hcl_eq : closerSet G v u₀ = {v, w} := by
        have hcard_vw : ({v} ∪ R).ncard = (closerSet G v u₀).ncard := by
          rw [Set.ncard_union_eq hdisj_v_R, Set.ncard_singleton, hR_eq1, hcl_two v huv]
        have heq := (Set.eq_of_subset_of_ncard_le hvR_sub (by omega)).symm
        rw [hwR] at heq
        exact heq
      exact ⟨w, hw_ne_u₀, hnb_eq, hcl_eq⟩
    -- Step 3: For every `v ∈ N(u₀)` with other neighbor `w`, `N(w) ⊆ N(u₀)`.
    have hnb_w_sub : ∀ v ∈ G.neighborSet u₀, ∀ w : V,
        w ≠ u₀ → G.neighborSet v = {u₀, w} → closerSet G v u₀ = {v, w} →
        G.neighborSet w ⊆ G.neighborSet u₀ := by
      intro v huv w hw_ne hnb_v hcl_v z hzw
      by_cases hzv : z = v
      · subst hzv
        exact huv
      · have hvw : G.Adj v w := by
          have hw_in : w ∈ G.neighborSet v := by
            rw [hnb_v]
            exact Or.inr rfl
          exact hw_in
        have hdz_v : G.dist z v ≤ 2 :=
          dist_le (Walk.cons hzw.symm (Walk.cons hvw.symm Walk.nil))
        let w3 : G.Walk z u₀ :=
          Walk.cons hzw.symm (Walk.cons hvw.symm (Walk.cons huv.symm Walk.nil))
        have hw3_len : w3.length = 3 := rfl
        have hc_ne : c z ≠ c u₀ := by
          intro hceq
          have hev := (coloring_fin2_eq_iff_even_walk c w3).mp hceq
          rw [hw3_len] at hev
          exact absurd hev (by decide)
        have hdist_odd : ¬ Even (G.dist z u₀) := by
          rw [← coloring_fin2_eq_iff_even_dist hG.1 c z u₀]
          exact hc_ne
        by_contra hz_not_nb
        have hd_ne1 : G.dist z u₀ ≠ 1 := by
          rw [Ne, dist_eq_one_iff_adj, adj_comm]
          exact hz_not_nb
        rw [Nat.not_even_iff_odd] at hdist_odd
        obtain ⟨t, ht⟩ := hdist_odd
        have hzu_ne : z ≠ u₀ := fun h ↦ by
          subst h
          exact hc_ne rfl
        have hd_pos : 0 < G.dist z u₀ := hG.1.pos_dist_of_ne hzu_ne
        have hd_ge3 : 3 ≤ G.dist z u₀ := by omega
        have hz_in_cl : z ∈ closerSet G v u₀ := by
          rw [mem_closerSet]
          omega
        rw [hcl_v] at hz_in_cl
        rcases hz_in_cl with rfl | rfl
        · exact hzv rfl
        · exact G.loopless.irrefl z hzw
    -- Step 4: For every `v ∈ N(u₀)` with other neighbor `w`, every `z ∈ N(w)` has `N(z) = {u₀, w}`.
    have hnb_z_eq : ∀ v ∈ G.neighborSet u₀, ∀ w : V,
        w ≠ u₀ → G.neighborSet v = {u₀, w} → closerSet G v u₀ = {v, w} →
        ∀ z ∈ G.neighborSet w, G.neighborSet z = {u₀, w} := by
      intro v huv w hw_ne hnb_v hcl_v z hzw
      have hz_u₀ : z ∈ G.neighborSet u₀ := hnb_w_sub v huv w hw_ne hnb_v hcl_v hzw
      obtain ⟨w', _, hnb_z, _⟩ := hnb_v_struct z hz_u₀
      have hw_in_z : w ∈ G.neighborSet z := hzw.symm
      rw [hnb_z] at hw_in_z
      rcases hw_in_z with hwu | hww'
      · exact False.elim (hw_ne hwu)
      · rw [← hww'] at hnb_z
        exact hnb_z
    -- Step 5: For every `v ∈ N(u₀)` with other neighbor `w`, `W_{w, v} = {w} ∪ (N(w) \ {v})`,
    -- hence `(G.neighborSet w).ncard ∈ {2, 6}`.
    have hdeg_w_two_or_six : ∀ v ∈ G.neighborSet u₀, ∀ w : V,
        w ≠ u₀ → G.neighborSet v = {u₀, w} → closerSet G v u₀ = {v, w} →
        (G.neighborSet w).ncard = 2 ∨ (G.neighborSet w).ncard = 6 := by
      intro v huv w hw_ne hnb_v hcl_v
      have hvw : G.Adj v w := by
        have hw_in : w ∈ G.neighborSet v := by
          rw [hnb_v]
          exact Or.inr rfl
        exact hw_in
      have hcl_wv : closerSet G w v = {w} ∪ (G.neighborSet w \ {v}) := by
        ext x
        simp only [mem_closerSet, Set.mem_union, Set.mem_singleton_iff, Set.mem_sdiff,
          mem_neighborSet]
        constructor
        · intro hlt
          by_cases hxw : x = w
          · exact Or.inl hxw
          · right
            obtain ⟨p, hp⟩ := hG.1.exists_walk_length_eq_dist w x
            rw [dist_comm] at hp
            cases p with
            | nil =>
              exact False.elim (hxw rfl)
            | @cons _ p₁ _ hwp₁ q =>
              by_cases hp₁v : p₁ = v
              · subst hp₁v
                simp only [Walk.length_cons] at hp
                have hdxv : G.dist x p₁ ≤ q.length := by
                  rw [dist_comm]
                  exact dist_le q
                omega
              · have hp₁_nb : G.neighborSet p₁ = {u₀, w} :=
                  hnb_z_eq v huv w hw_ne hnb_v hcl_v p₁ hwp₁
                cases q with
                | nil =>
                  exact ⟨hwp₁, hp₁v⟩
                | @cons _ p₂ _ hp₁p₂ q' =>
                  simp only [Walk.length_cons] at hp
                  have hp₂_in : p₂ ∈ G.neighborSet p₁ := hp₁p₂
                  rw [hp₁_nb] at hp₂_in
                  rcases hp₂_in with hp₂u | hp₂w
                  · let q'' : G.Walk u₀ x := q'.copy hp₂u rfl
                    have hdxv : G.dist x v ≤ (Walk.cons huv.symm q'').length := by
                      rw [dist_comm]
                      exact dist_le (Walk.cons huv.symm q'')
                    simp only [Walk.length_cons, q'', Walk.length_copy] at hdxv
                    omega
                  · let q'' : G.Walk w x := q'.copy hp₂w rfl
                    have hdxw : G.dist x w ≤ q''.length := by
                      rw [dist_comm]
                      exact dist_le q''
                    have hlen_copy : q''.length = q'.length := Walk.length_copy q' hp₂w rfl
                    omega
        · rintro (rfl | ⟨hwx, hxv⟩)
          · exact self_mem_closerSet_of_adj hvw.symm
          · have hx_nb : x ∈ G.neighborSet w := hwx
            rw [neighborSet_eq_insert_distLayer_one_two hG.1 hbip hvw.symm] at hx_nb
            rcases hx_nb with rfl | ⟨hd1, hd2⟩
            · exact False.elim (hxv rfl)
            · omega
      have hdisj_w : Disjoint ({w} : Set V) (G.neighborSet w \ {v}) := by
        rw [Set.disjoint_singleton_left]
        rintro ⟨hww, _⟩
        exact G.loopless.irrefl w hww
      have hv_in_nb_w : v ∈ G.neighborSet w := hvw.symm
      have hsplit_nb_w : G.neighborSet w = {v} ∪ (G.neighborSet w \ {v}) := by
        ext z
        simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_sdiff]
        by_cases hzv : z = v
        · subst hzv
          simp [hv_in_nb_w]
        · simp [hzv]
      have hdisj_v_w : Disjoint ({v} : Set V) (G.neighborSet w \ {v}) := by
        rw [Set.disjoint_singleton_left]
        simp
      have hcard_cl_wv : (closerSet G w v).ncard = (G.neighborSet w).ncard := by
        have h₁ : (closerSet G w v).ncard = 1 + (G.neighborSet w \ {v}).ncard := by
          rw [hcl_wv, Set.ncard_union_eq hdisj_w, Set.ncard_singleton]
        have h₂ : (G.neighborSet w).ncard = 1 + (G.neighborSet w \ {v}).ncard := by
          calc
            (G.neighborSet w).ncard = ({v} ∪ (G.neighborSet w \ {v})).ncard :=
              congrArg Set.ncard hsplit_nb_w
            _ = 1 + (G.neighborSet w \ {v}).ncard := by
              rw [Set.ncard_union_eq hdisj_v_w, Set.ncard_singleton]
        omega
      rcases hG.2.2.2.2 hvw.symm with ⟨ha, _⟩ | ⟨_, ha⟩
      · right
        omega
      · left
        omega
    -- Step 6: Either some `w` has `|N(w)| = 6` (yielding `K_{2, 6}`), or all `w` have `|N(w)| = 2`
    -- (impossible since `8 = 1 + 3 * |W*|`).
    by_cases hex6 : ∃ v ∈ G.neighborSet u₀, ∃ w : V,
        w ≠ u₀ ∧ G.neighborSet v = {u₀, w} ∧ closerSet G v u₀ = {v, w} ∧
          (G.neighborSet w).ncard = 6
    · obtain ⟨v₀, hv₀, w₀, hw₀_ne, hnb_v₀, hcl_v₀, hw₀_card6⟩ := hex6
      let S : Set V := {u₀, w₀}
      let T : Set V := G.neighborSet w₀
      have hT_sub_u₀ : T ⊆ G.neighborSet u₀ :=
        hnb_w_sub v₀ hv₀ w₀ hw₀_ne hnb_v₀ hcl_v₀
      have hdisj : Disjoint S T := by
        rw [Set.disjoint_left]
        intro x hxS hxT
        rcases hxS with rfl | rfl
        · exact G.loopless.irrefl x (hT_sub_u₀ hxT)
        · exact G.loopless.irrefl x hxT
      have hS_card : S.ncard = 2 := Set.ncard_pair hw₀_ne.symm
      have hunion_card : (S ∪ T).ncard = 8 := by
        rw [Set.ncard_union_eq hdisj, hS_card, hw₀_card6]
      have hunion : S ∪ T = Set.univ := by
        refine Set.eq_of_subset_of_ncard_le (Set.subset_univ _) ?_
        rw [Set.ncard_univ, hcardV, hunion_card]
      have hindS : ∀ ⦃x y : V⦄, x ∈ S → y ∈ S → ¬ G.Adj x y := by
        intro x y hx hy hxy
        have hv₀w₀ : G.Adj v₀ w₀ := by
          have hw_in : w₀ ∈ G.neighborSet v₀ := by
            rw [hnb_v₀]
            exact Or.inr rfl
          exact hw_in
        have hc_eq : c u₀ = c w₀ := by
          let p2 : G.Walk u₀ w₀ := Walk.cons hv₀ (Walk.cons hv₀w₀ Walk.nil)
          exact (coloring_fin2_eq_iff_even_walk c p2).mpr ⟨1, rfl⟩
        simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
        rcases hx with hxu | hxw
        · rcases hy with hyu | hyw
          · rw [hxu, hyu] at hxy
            exact G.loopless.irrefl u₀ hxy
          · rw [hxu, hyw] at hxy
            exact c.valid hxy hc_eq
        · rcases hy with hyu | hyw
          · rw [hxw, hyu] at hxy
            exact c.valid hxy hc_eq.symm
          · rw [hxw, hyw] at hxy
            exact G.loopless.irrefl w₀ hxy
      have hindT : ∀ ⦃x y : V⦄, x ∈ T → y ∈ T → ¬ G.Adj x y := by
        intro x y hx hy hxy
        have hnb_x := hnb_z_eq v₀ hv₀ w₀ hw₀_ne hnb_v₀ hcl_v₀ x hx
        have hy_in_S : y ∈ S := by
          have hy_nb : y ∈ G.neighborSet x := hxy
          rwa [hnb_x] at hy_nb
        exact Set.disjoint_left.mp hdisj hy_in_S hy
      have hcomp : ∀ ⦃x y : V⦄, x ∈ S → y ∈ T → G.Adj x y := by
        intro x y hx hy
        rcases hx with rfl | rfl
        · exact hT_sub_u₀ hy
        · exact hy
      exact iso_completeBipartiteGraph_of_bipartition hdisj hunion hS_card hw₀_card6 hindS hindT
        hcomp
    · push Not at hex6
      let Wstar : Set V :=
        {w : V | ∃ v ∈ G.neighborSet u₀, w ≠ u₀ ∧ G.neighborSet v = {u₀, w} ∧
          closerSet G v u₀ = {v, w}}
      have hW_deg2 : ∀ w ∈ Wstar, (G.neighborSet w).ncard = 2 := by
        rintro w ⟨v, hv, hw_ne, hnb_v, hcl_v⟩
        have h26 := hdeg_w_two_or_six v hv w hw_ne hnb_v hcl_v
        have hne6 := hex6 v hv w hw_ne hnb_v hcl_v
        omega
      have hW_sub : ∀ w ∈ Wstar, G.neighborSet w ⊆ G.neighborSet u₀ := by
        rintro w ⟨v, hv, hw_ne, hnb_v, hcl_v⟩
        exact hnb_w_sub v hv w hw_ne hnb_v hcl_v
      have hW_pw : Wstar.PairwiseDisjoint (fun w ↦ G.neighborSet w) := by
        intro w₁ hw₁ w₂ hw₂ hne
        change Disjoint (G.neighborSet w₁) (G.neighborSet w₂)
        rw [Set.disjoint_left]
        intro z hz₁ hz₂
        rcases hw₁ with ⟨v₁, hv₁, hw₁_ne, hnb_v₁, hcl_v₁⟩
        rcases hw₂ with ⟨_, _, hw₂_ne, _, _⟩
        have hnb_z := hnb_z_eq v₁ hv₁ w₁ hw₁_ne hnb_v₁ hcl_v₁ z hz₁
        have hw₂_in : w₂ ∈ G.neighborSet z := hz₂.symm
        rw [hnb_z] at hw₂_in
        rcases hw₂_in with h1 | h2
        · exact hw₂_ne h1
        · exact hne h2.symm
      have hnb_u₀_cover : G.neighborSet u₀ = ⋃ w ∈ Wstar, G.neighborSet w := by
        ext v
        simp only [Set.mem_iUnion]
        constructor
        · intro hv
          obtain ⟨w, hw_ne, hnb_v, hcl_v⟩ := hnb_v_struct v hv
          have hvw : v ∈ G.neighborSet w := by
            have hw_in : w ∈ G.neighborSet v := by
              rw [hnb_v]
              exact Or.inr rfl
            exact SimpleGraph.Adj.symm hw_in
          exact ⟨w, ⟨v, hv, hw_ne, hnb_v, hcl_v⟩, hvw⟩
        · rintro ⟨w, hw, hvw⟩
          exact hW_sub w hw hvw
      have hnb_u₀_ncard : (G.neighborSet u₀).ncard = 2 * Wstar.ncard := by
        let fW : Finset V := Finset.univ.filter (· ∈ Wstar)
        let g : V → Finset V := fun w ↦ Finset.univ.filter (· ∈ G.neighborSet w)
        have hg_disj : (fW : Set V).PairwiseDisjoint g := by
          intro w₁ hw₁ w₂ hw₂ hne
          change Disjoint (g w₁) (g w₂)
          rw [Finset.disjoint_left]
          intro z hz₁ hz₂
          simp only [fW, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hw₁ hw₂
          simp only [g, Finset.mem_filter, Finset.mem_univ, true_and] at hz₁ hz₂
          exact Set.disjoint_left.mp (hW_pw hw₁ hw₂ hne) hz₁ hz₂
        let B : Finset V := fW.biUnion g
        have hB_coe : (B : Set V) = G.neighborSet u₀ := by
          ext z
          rw [hnb_u₀_cover]
          simp [B, fW, g]
        have hW_card : Wstar.ncard = fW.card := by
          have hc : (fW : Set V) = Wstar := by
            ext z
            simp [fW]
          rw [← hc, Set.ncard_coe_finset]
        rw [← hB_coe, Set.ncard_coe_finset, Finset.card_biUnion hg_disj, hW_card]
        have hsum_two : ∑ w ∈ fW, (g w).card = ∑ _w ∈ fW, 2 := by
          refine Finset.sum_congr rfl fun w hw ↦ ?_
          simp only [fW, Finset.mem_filter, Finset.mem_univ, true_and] at hw
          have hgw_coe : (g w : Set V) = G.neighborSet w := by
            ext z
            simp [g]
          rw [← Set.ncard_coe_finset, hgw_coe]
          exact hW_deg2 w hw
        rw [hsum_two, Finset.sum_const, smul_eq_mul, mul_comm]
      let C : Set V := ({u₀} ∪ G.neighborSet u₀) ∪ Wstar
      have hC_univ : C = Set.univ := by
        refine eq_univ_of_connected_of_adj_closed hG.1 (Or.inl (Or.inl rfl)) ?_
        intro x y hx hxy
        rcases hx with (hxu | hx_nb) | hxW
        · rw [Set.mem_singleton_iff.mp hxu] at hxy
          exact Or.inl (Or.inr hxy)
        · obtain ⟨w, hw_ne, hnb_x, hcl_x⟩ := hnb_v_struct x hx_nb
          have hy_in : y ∈ G.neighborSet x := hxy
          rw [hnb_x] at hy_in
          rcases hy_in with hyu | hyw
          · exact Or.inl (Or.inl hyu)
          · rw [hyw]
            exact Or.inr ⟨x, hx_nb, hw_ne, hnb_x, hcl_x⟩
        · exact Or.inl (Or.inr (hW_sub x hxW hxy))
      have hdisj_1 : Disjoint ({u₀} : Set V) (G.neighborSet u₀) := by
        rw [Set.disjoint_singleton_left]
        exact G.loopless.irrefl u₀
      have hdisj_2 : Disjoint ({u₀} ∪ G.neighborSet u₀) Wstar := by
        rw [Set.disjoint_left]
        intro x hx1 hxW
        rcases hxW with ⟨v, hv, hx_ne, hnb_v, _⟩
        rcases hx1 with rfl | hx_nb
        · exact hx_ne rfl
        · have hvx : G.Adj v x := by
            have hx_in : x ∈ G.neighborSet v := by
              rw [hnb_v]
              exact Or.inr rfl
            exact hx_in
          let p3 : G.Walk u₀ u₀ :=
            Walk.cons hv (Walk.cons hvx (Walk.cons hx_nb.symm Walk.nil))
          have hp3_odd : Odd p3.length := ⟨1, rfl⟩
          exact hG.not_odd_closed_walk (by decide) u₀ p3 hp3_odd
      have hC_card : C.ncard = 1 + (G.neighborSet u₀).ncard + Wstar.ncard := by
        change (({u₀} ∪ G.neighborSet u₀) ∪ Wstar).ncard = _
        rw [Set.ncard_union_eq hdisj_2, Set.ncard_union_eq hdisj_1, Set.ncard_singleton]
      rw [hC_univ, Set.ncard_univ, hcardV, hnb_u₀_ncard] at hC_card
      omega
  · rintro ⟨e⟩
    have hK := isThreeGNDB_completeBipartiteGraph (n := 2) (by decide)
    exact (iso_isKGNDB_iff e).mpr hK

/-- Every `3`-GNDB graph with `γ_Γ = 2` has diameter `2`. -/
theorem IsThreeGNDB.diam_eq_two_of_two [Finite V] {G : SimpleGraph V}
    (hG : IsThreeGNDB G 2) :
    G.diam = 2 := by
  obtain ⟨e⟩ := isThreeGNDB_two_iff.mp hG
  have hdK := diam_completeBipartiteGraph_eq_two (k := 3) (n := 2) (by decide) (by decide)
  exact (iso_diam_eq e).trans hdK

/-- Explicit non-existence corollary from the proof of Theorem 2.5 (`JART.tex`, lines 167–244):
no finite graph of diameter `3 ≤ d ≤ 6` (nor `d = 1`) is `3`-GNDB with `γ_Γ = 2`. -/
theorem not_isThreeGNDB_two_of_diam_three_to_six [Finite V] {G : SimpleGraph V}
    (hd_low : 3 ≤ G.diam) (hd_high : G.diam ≤ 6) :
    ¬ IsThreeGNDB G 2 := by
  intro hG
  have hd2 := hG.diam_eq_two_of_two
  omega

end TheoremTwoFive

section CombinedClassificationAndWitnesses

variable {V : Type*}

/-- Combined main classification of `JART.tex` (Abstract, Section 1, and Section 2): For
`γ ∈ {1, 2}`, a finite graph `G` is `3`-GNDB with parameter `γ` if and only if either `γ = 1`
and `G ≃g K_{1, 3}`, or `γ = 2` and `G ≃g K_{2, 6}`. -/
theorem isThreeGNDB_one_or_two_iff [Finite V] {G : SimpleGraph V} {γ : ℕ}
    (hγ : γ = 1 ∨ γ = 2) :
    IsThreeGNDB G γ ↔
      (γ = 1 ∧ Nonempty (G ≃g completeBipartiteGraph (Fin 1) (Fin 3))) ∨
        (γ = 2 ∧ Nonempty (G ≃g completeBipartiteGraph (Fin 2) (Fin 6))) := by
  rcases hγ with rfl | rfl
  · simp [isThreeGNDB_one_iff]
  · simp [isThreeGNDB_two_iff]

/-- Existential main classification for `γ_Γ ∈ {1, 2}`: A finite graph `G` is `3`-GNDB with some
parameter `γ ∈ {1, 2}` if and only if `G ≃g K_{1, 3}` or `G ≃g K_{2, 6}`. -/
theorem exists_isThreeGNDB_mem_one_two_iff [Finite V] {G : SimpleGraph V} :
    (∃ γ ∈ ({1, 2} : Set ℕ), IsThreeGNDB G γ) ↔
      Nonempty (G ≃g completeBipartiteGraph (Fin 1) (Fin 3)) ∨
        Nonempty (G ≃g completeBipartiteGraph (Fin 2) (Fin 6)) := by
  constructor
  · rintro ⟨γ, hmem, hG⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
    rcases (isThreeGNDB_one_or_two_iff (G := G) hmem).mp hG with ⟨_, h13⟩ | ⟨_, h26⟩
    · exact Or.inl h13
    · exact Or.inr h26
  · rintro (h13 | h26)
    · exact ⟨1, by simp, isThreeGNDB_one_iff.mpr h13⟩
    · exact ⟨2, by simp, isThreeGNDB_two_iff.mpr h26⟩

/-- `K_{1, 3}` and `K_{2, 6}` are non-isomorphic (`|V(K_{1, 3})| = 4 ≠ 8 = |V(K_{2, 6})|`). -/
theorem not_nonempty_iso_K13_K26 :
    ¬ Nonempty (completeBipartiteGraph (Fin 1) (Fin 3) ≃g
        completeBipartiteGraph (Fin 2) (Fin 6)) := by
  rintro ⟨e⟩
  have hcard : Fintype.card (Fin 1 ⊕ Fin 3) = Fintype.card (Fin 2 ⊕ Fin 6) :=
    Fintype.card_congr e.toEquiv
  norm_num at hcard

/-- Unconditional concrete joint witness theorem simultaneously instantiating all classified
`3`-GNDB graph families in `arXiv:2312.14835`:
1. `K_{1, 3}` (`γ = 1`, `4` vertices, diameter `2`, bipartite, `3`-GDB, `3`-GNDB);
2. `K_{2, 6}` (`γ = 2`, `8` vertices, diameter `2`, bipartite, `3`-GDB, `3`-GNDB);
3. Non-isomorphism `K_{1, 3} ≄g K_{2, 6}` separating the `γ = 1` and `γ = 2` classes;
4. Infinite diameter-`2` family `K_{n, 3n}` for every `n ≥ 1`. -/
theorem threeGNDB_concrete_joint_witnesses :
    IsThreeGNDB (completeBipartiteGraph (Fin 1) (Fin 3)) 1 ∧
      IsThreeGDB (completeBipartiteGraph (Fin 1) (Fin 3)) ∧
      (completeBipartiteGraph (Fin 1) (Fin 3)).IsBipartite ∧
      (completeBipartiteGraph (Fin 1) (Fin 3)).diam = 2 ∧
      IsThreeGNDB (completeBipartiteGraph (Fin 2) (Fin 6)) 2 ∧
      IsThreeGDB (completeBipartiteGraph (Fin 2) (Fin 6)) ∧
      (completeBipartiteGraph (Fin 2) (Fin 6)).IsBipartite ∧
      (completeBipartiteGraph (Fin 2) (Fin 6)).diam = 2 ∧
      ¬ Nonempty (completeBipartiteGraph (Fin 1) (Fin 3) ≃g
          completeBipartiteGraph (Fin 2) (Fin 6)) ∧
      ∀ n : ℕ, 0 < n →
        IsThreeGNDB (completeBipartiteGraph (Fin n) (Fin (3 * n))) n ∧
          (completeBipartiteGraph (Fin n) (Fin (3 * n))).diam = 2 := by
  have h13 : IsThreeGNDB (completeBipartiteGraph (Fin 1) (Fin 3)) 1 :=
    isThreeGNDB_completeBipartiteGraph (n := 1) (by decide)
  have h26 : IsThreeGNDB (completeBipartiteGraph (Fin 2) (Fin 6)) 2 :=
    isThreeGNDB_completeBipartiteGraph (n := 2) (by decide)
  refine ⟨h13, h13.isKGDB, h13.isBipartite,
    diam_completeBipartiteGraph_eq_two (k := 3) (n := 1) (by decide) (by decide),
    h26, h26.isKGDB, h26.isBipartite,
    diam_completeBipartiteGraph_eq_two (k := 3) (n := 2) (by decide) (by decide),
    not_nonempty_iso_K13_K26,
    fun n hn ↦ ⟨isThreeGNDB_completeBipartiteGraph hn,
      diam_completeBipartiteGraph_eq_two (k := 3) (by decide) hn⟩⟩

end CombinedClassificationAndWitnesses

end Papers.arxiv_2312_14835
