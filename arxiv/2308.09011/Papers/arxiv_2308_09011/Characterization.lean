module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Blas Fernández, Marija Maksimović, Sanja
   Rukavina, "Characterizing bipartite distance-regularized graphs with vertices of eccentricity
   4", arXiv:2308.09011, https://arxiv.org/abs/2308.09011. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2308_09011.BlockHomogeneity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Characterization of Bipartite Distance-Regularized Graphs with Vertices of Eccentricity 4

This module formalizes Section 5 of Fernández, Maksimović, and Rukavina (`arXiv:2308.09011`),
together with explicit non-vacuity witnesses for the complete bipartite subdivision family
$K_{n,n}$:

1. **Bipartite incidence carrier (`BipartitePart`, `IsBipartitePartition.leviGraphIso`)**:
   packages the two color partitions `(Y, Y')` of a bipartite graph `G` as point and block types
   whose incidence graph `Configuration.leviGraph (BipartitePart Y) (BipartitePart Y')` is
   isomorphic to `G` preserving `Y` and `Y'`.
2. **Distance-semiregular graphs with `D = 4` (`Lemma \ref{lemma20}` & Theorem on line 638)**:
   `isDistanceSemiregular_to_isSPBIBD` and `dsg_eccentLeft_four_iff_spbibd_leviGraph`.
3. **Bipartite distance-regularized graphs with `D = D' = 4` (`Lemma \ref{lemma2bis}` &
   `Theorem \ref{correspondence}`)**:
   `isBipartiteDistanceRegularized_to_quasiSymmetric_spbibd` and
   `bipartiteDistanceRegularized_eccent_four_iff_quasiSymmetric_spbibd`.
4. **Main characterization (`Theorem` on line 672)**:
   `isTwoYHomogeneous_eccentLeft_four_cRight_two_iff_subdivision_knn` and the explicit non-vacuity
   witnesses for $K_{n,n}$ (`n ≥ 2`) are proved in `Papers.arxiv_2308_09011.MainTheorem` on top
   of the characterizations above.

All declarations live inside `namespace Papers.arxiv_2308_09011`.
-/

@[expose] public section

namespace Papers.arxiv_2308_09011

open SimpleGraph Finset

section BipartiteIncidence

/-- Vertices of a bipartite graph lying in a fixed color partition `Y : Set V`. -/
@[ext]
structure BipartitePart {V : Type*} (Y : Set V) where
  /-- The underlying vertex in `V`. -/
  val : V
  /-- Membership of `val` in the color class `Y`. -/
  property : val ∈ Y

instance {V : Type*} (Y : Set V) [Finite V] : Finite (BipartitePart Y) :=
  Finite.of_injective BipartitePart.val fun _ _ h ↦ BipartitePart.ext h

/-- Incidence between points in `Y` and blocks in `Y'` induced by adjacency in `G`. -/
@[instance_reducible]
def bipartitePartMembership {V : Type*} (G : SimpleGraph V) (Y Y' : Set V) :
    Membership (BipartitePart Y) (BipartitePart Y') where
  mem B p := G.Adj p.val B.val

@[scoped simp]
lemma mem_bipartitePart_iff {V : Type*} {G : SimpleGraph V} {Y Y' : Set V}
    (p : BipartitePart Y) (B : BipartitePart Y') :
    let _ := bipartitePartMembership G Y Y'
    p ∈ B ↔ G.Adj p.val B.val := Iff.rfl

/-- A `(Y, Y')`-bipartite graph `G` is canonically isomorphic to the incidence graph
`Configuration.leviGraph (BipartitePart Y) (BipartitePart Y')`. -/
noncomputable def IsBipartitePartition.leviGraphIso {V : Type*} {G : SimpleGraph V} {Y Y' : Set V}
    (h : IsBipartitePartition G Y Y') :
    let _ := bipartitePartMembership G Y Y'
    Configuration.leviGraph (BipartitePart Y) (BipartitePart Y') ≃g G := by
  let _ := bipartitePartMembership G Y Y'
  classical
  exact
    { toFun := fun u ↦ match u with
        | Sum.inl p => p.val
        | Sum.inr B => B.val
      invFun := fun x ↦ if hx : x ∈ Y then Sum.inl ⟨x, hx⟩ else
        Sum.inr ⟨x, (h.mem_or_mem x).resolve_left hx⟩
      left_inv := fun u ↦ by
        cases u with
        | inl p => simp [p.property]
        | inr B =>
          have hnotY : B.val ∉ Y := h.notMem_left_of_mem_right B.property
          simp [hnotY]
      right_inv := fun x ↦ by
        dsimp only
        split_ifs <;> rfl
      map_rel_iff' := fun {u v} ↦ by
        cases u with
        | inl p₁ =>
          cases v with
          | inl p₂ =>
            simp only [Configuration.not_leviGraph_adj_inl_inl, iff_false]
            exact fun hadj ↦ h.notMem_right_of_mem_left p₂.property
              (h.mem_right_of_mem_left_of_adj p₁.property hadj)
          | inr B =>
            simp [Configuration.leviGraph_adj_inl_inr]
        | inr B =>
          cases v with
          | inl p₂ =>
            simp [adj_comm]
          | inr B₂ =>
            simp only [Configuration.not_leviGraph_adj_inr_inr, iff_false]
            exact fun hadj ↦ h.notMem_left_of_mem_right B₂.property
              (h.mem_left_of_mem_right_of_adj B.property hadj) }

lemma IsBipartitePartition.leviGraphIso_image_inl {V : Type*} {G : SimpleGraph V} {Y Y' : Set V}
    (h : IsBipartitePartition G Y Y') :
    h.leviGraphIso '' Set.range (Sum.inl : BipartitePart Y →
      BipartitePart Y ⊕ BipartitePart Y') = Y := by
  ext x
  simp only [Set.mem_image, Set.mem_range, exists_exists_eq_and,
    IsBipartitePartition.leviGraphIso, RelIso.coe_fn_mk, Equiv.coe_fn_mk]
  exact ⟨fun ⟨p, hp⟩ ↦ hp ▸ p.property, fun hx ↦ ⟨⟨x, hx⟩, rfl⟩⟩

lemma IsBipartitePartition.leviGraphIso_image_inr {V : Type*} {G : SimpleGraph V} {Y Y' : Set V}
    (h : IsBipartitePartition G Y Y') :
    h.leviGraphIso '' Set.range (Sum.inr : BipartitePart Y' →
      BipartitePart Y ⊕ BipartitePart Y') = Y' := by
  ext x
  simp only [Set.mem_image, Set.mem_range, exists_exists_eq_and,
    IsBipartitePartition.leviGraphIso, RelIso.coe_fn_mk, Equiv.coe_fn_mk]
  exact ⟨fun ⟨B, hB⟩ ↦ hB ▸ B.property, fun hx ↦ ⟨⟨x, hx⟩, rfl⟩⟩

end BipartiteIncidence

section SectionFive

/-- **Lemma `\ref{lemma20}`**: Let `G` be a `(Y, Y')`-distance-semiregular graph with respect to
`Y` in which every vertex in `Y` has eccentricity `D = 4`, with intersection numbers
`b_i = bLeft G Y Y' i` and `c_i = cLeft G Y Y' i`. Then `(BipartitePart Y, BipartitePart Y')`
is a `(1 + b₀b₁/c₂ + b₀b₁b₂b₃/(c₂c₃c₄), b₀ + b₀b₁b₂/(c₂c₃), b₀, b₁ + 1, c₂, 0)` SPBIBD of type
`(b₁, c₃)`, with `0 < c₃ < b₁ + 1` and `b₀ < b₀ + b₀b₁b₂/(c₂c₃)`. -/
theorem isDistanceSemiregular_to_isSPBIBD {V : Type*} [Finite V]
    {G : SimpleGraph V} {Y Y' : Set V}
    (hG : IsDistanceSemiregular G Y Y') (hD : eccentLeft G Y Y' = 4) :
    let _ := bipartitePartMembership G Y Y'
    let b0 := bLeft G Y Y' 0
    let b1 := bLeft G Y Y' 1
    let b2 := bLeft G Y Y' 2
    let b3 := bLeft G Y Y' 3
    let c2 := cLeft G Y Y' 2
    let c3 := cLeft G Y Y' 3
    let c4 := cLeft G Y Y' 4
    let b0' := b1 + 1
    let v := 1 + b0 * b1 / c2 + b0 * b1 * b2 * b3 / (c2 * c3 * c4)
    let b := b0 + b0 * b1 * b2 / (c2 * c3)
    IsSPBIBD (BipartitePart Y) (BipartitePart Y') v b b0 b0' c2 0 b1 c3 ∧
      0 < c3 ∧ c3 < b0' ∧ b0 < b := by
  let _ := bipartitePartMembership G Y Y'
  have := Fintype.ofFinite V
  classical
  dsimp only
  set b0 := bLeft G Y Y' 0
  set b1 := bLeft G Y Y' 1
  set b2 := bLeft G Y Y' 2
  set b3 := bLeft G Y Y' 3
  set c2 := cLeft G Y Y' 2
  set c3 := cLeft G Y Y' 3
  set c4 := cLeft G Y Y' 4
  set b0' := b1 + 1
  obtain ⟨x₀, hx₀⟩ := hG.2.1.2.2.1
  have hx₀_reg : IsDistanceRegularizedAt G x₀ := hG.2.2.1 x₀ hx₀
  have hecc_x₀ : eccentVal G x₀ = 4 := by rw [← hG.eccentLeft_eq hx₀, hD]
  have hb0_pos : 0 < b0 := by
    rw [show b0 = bParam G x₀ 0 from hG.bLeft_eq hx₀ 0]
    exact hx₀_reg.pos_bParam (by omega)
  have hb1_pos : 0 < b1 := by
    rw [show b1 = bParam G x₀ 1 from hG.bLeft_eq hx₀ 1]
    exact hx₀_reg.pos_bParam (by omega)
  have hb2_pos : 0 < b2 := by
    rw [show b2 = bParam G x₀ 2 from hG.bLeft_eq hx₀ 2]
    exact hx₀_reg.pos_bParam (by omega)
  have hb3_pos : 0 < b3 := by
    rw [show b3 = bParam G x₀ 3 from hG.bLeft_eq hx₀ 3]
    exact hx₀_reg.pos_bParam (by omega)
  have hc1_eq : cLeft G Y Y' 1 = 1 := by
    rw [hG.cLeft_eq hx₀ 1]; exact hx₀_reg.cParam_one (by omega)
  have hc2_pos : 0 < c2 := by
    rw [show c2 = cParam G x₀ 2 from hG.cLeft_eq hx₀ 2]
    exact hx₀_reg.pos_cParam (by decide) (by omega)
  have hc3_pos : 0 < c3 := by
    rw [show c3 = cParam G x₀ 3 from hG.cLeft_eq hx₀ 3]
    exact hx₀_reg.pos_cParam (by decide) (by omega)
  have hc4_pos : 0 < c4 := by
    rw [show c4 = cParam G x₀ 4 from hG.cLeft_eq hx₀ 4]
    exact hx₀_reg.pos_cParam (by decide) (by omega)
  have hs0 : (G.distSphere x₀ 0).ncard = 1 := by
    rw [distSphere_zero, Set.ncard_singleton]
  have hs1 : (G.distSphere x₀ 1).ncard = b0 := by
    rw [distSphere_one, ← hx₀_reg.bParam_zero, ← hG.bLeft_eq hx₀ 0]
  have hs2_mul : (G.distSphere x₀ 2).ncard * c2 = b0 * b1 := by
    have h := hx₀_reg.ncard_distSphere_succ_mul_cParam (i := 1) (by omega)
    rw [hs1, ← hG.bLeft_eq hx₀ 1, ← hG.cLeft_eq hx₀ 2] at h
    exact h
  have hs2 : (G.distSphere x₀ 2).ncard = b0 * b1 / c2 :=
    Nat.eq_div_of_mul_eq_left hc2_pos.ne' hs2_mul
  have hs3_mul_c3 : (G.distSphere x₀ 3).ncard * c3 = (G.distSphere x₀ 2).ncard * b2 := by
    have h := hx₀_reg.ncard_distSphere_succ_mul_cParam (i := 2) (by omega)
    rw [← hG.bLeft_eq hx₀ 2, ← hG.cLeft_eq hx₀ 3] at h
    exact h
  have hs3_mul : (G.distSphere x₀ 3).ncard * (c2 * c3) = b0 * b1 * b2 := by
    calc (G.distSphere x₀ 3).ncard * (c2 * c3)
        = ((G.distSphere x₀ 3).ncard * c3) * c2 := by ring
      _ = ((G.distSphere x₀ 2).ncard * b2) * c2 := by rw [hs3_mul_c3]
      _ = ((G.distSphere x₀ 2).ncard * c2) * b2 := by ring
      _ = b0 * b1 * b2 := by rw [hs2_mul]
  have hs3 : (G.distSphere x₀ 3).ncard = b0 * b1 * b2 / (c2 * c3) :=
    Nat.eq_div_of_mul_eq_left (Nat.mul_pos hc2_pos hc3_pos).ne' hs3_mul
  have hs4_mul_c4 : (G.distSphere x₀ 4).ncard * c4 = (G.distSphere x₀ 3).ncard * b3 := by
    have h := hx₀_reg.ncard_distSphere_succ_mul_cParam (i := 3) (by omega)
    rw [← hG.bLeft_eq hx₀ 3, ← hG.cLeft_eq hx₀ 4] at h
    exact h
  have hs4_mul : (G.distSphere x₀ 4).ncard * (c2 * c3 * c4) = b0 * b1 * b2 * b3 := by
    calc (G.distSphere x₀ 4).ncard * (c2 * c3 * c4)
        = ((G.distSphere x₀ 4).ncard * c4) * (c2 * c3) := by ring
      _ = ((G.distSphere x₀ 3).ncard * b3) * (c2 * c3) := by rw [hs4_mul_c4]
      _ = ((G.distSphere x₀ 3).ncard * (c2 * c3)) * b3 := by ring
      _ = b0 * b1 * b2 * b3 := by rw [hs3_mul]
  have hs4 : (G.distSphere x₀ 4).ncard = b0 * b1 * b2 * b3 / (c2 * c3 * c4) :=
    Nat.eq_div_of_mul_eq_left (Nat.mul_pos (Nat.mul_pos hc2_pos hc3_pos) hc4_pos).ne' hs4_mul
  have hs3_pos : 0 < (G.distSphere x₀ 3).ncard := by
    obtain ⟨z3, hz3⟩ := hx₀_reg.exists_dist_eq (i := 3) (by omega)
    exact (Set.ncard_pos (Set.toFinite _)).mpr ⟨z3, hz3⟩
  have hY_eq : Y = G.distSphere x₀ 0 ∪ G.distSphere x₀ 2 ∪ G.distSphere x₀ 4 := by
    ext u
    simp only [Set.mem_union, hG.1.mem_distSphere_iff]
    have hx_iff : u ∈ Y ↔ Even (G.dist x₀ u) := by
      rw [hG.2.1.even_dist_iff hG.1 x₀ u]
      simp only [hx₀, true_iff]
    rw [hx_iff]
    have hle : G.dist x₀ u ≤ 4 := hecc_x₀ ▸ hx₀_reg.dist_le_eccentVal u
    constructor
    · intro hev
      obtain ⟨k, hk⟩ := hev
      omega
    · rintro ((h0 | h2) | h4)
      · rw [h0]; decide
      · rw [h2]; decide
      · rw [h4]; decide
  have hY'_eq : Y' = G.distSphere x₀ 1 ∪ G.distSphere x₀ 3 := by
    ext u
    simp only [Set.mem_union, hG.1.mem_distSphere_iff]
    have hor := hG.2.1.mem_or_mem u
    have hdisj := hG.2.1.1.disjoint
    have hev := (hG.2.1.even_dist_iff hG.1 x₀ u).mp
    have hle : G.dist x₀ u ≤ 4 := hecc_x₀ ▸ hx₀_reg.dist_le_eccentVal u
    constructor
    · intro huY'
      have hnotY : u ∉ Y := Set.disjoint_right.mp hdisj huY'
      have hne_ev : ¬ Even (G.dist x₀ u) := fun h ↦ hnotY ((hev h).mp hx₀)
      interval_cases hd : G.dist x₀ u
      · exact False.elim (hne_ev (by decide))
      · exact Or.inl rfl
      · exact False.elim (hne_ev (by decide))
      · exact Or.inr rfl
      · exact False.elim (hne_ev (by decide))
    · rintro (h1 | h3)
      · rcases hor with huY | huY'
        · have he : Even (G.dist x₀ u) :=
            (hG.2.1.even_dist_iff hG.1 x₀ u).mpr ⟨fun _ ↦ huY, fun _ ↦ hx₀⟩
          simp [h1] at he
        · exact huY'
      · rcases hor with huY | huY'
        · have he : Even (G.dist x₀ u) :=
            (hG.2.1.even_dist_iff hG.1 x₀ u).mpr ⟨fun _ ↦ huY, fun _ ↦ hx₀⟩
          simp only [h3] at he
          exact absurd he (by decide)
        · exact huY'
  have hdisj_sph : ∀ i j : ℕ, i ≠ j → Disjoint (G.distSphere x₀ i) (G.distSphere x₀ j) := by
    intro i j hij
    rw [Set.disjoint_left]
    intro u hui huj
    rw [hG.1.mem_distSphere_iff] at hui huj
    exact hij (hui.symm.trans huj)
  have hY_ncard : Y.ncard =
      1 + b0 * b1 / c2 + b0 * b1 * b2 * b3 / (c2 * c3 * c4) := by
    rw [hY_eq,
      Set.ncard_union_eq (Set.disjoint_union_left.mpr
        ⟨hdisj_sph 0 4 (by omega), hdisj_sph 2 4 (by omega)⟩)
        (Set.toFinite _) (Set.toFinite _),
      Set.ncard_union_eq (hdisj_sph 0 2 (by omega)) (Set.toFinite _) (Set.toFinite _),
      hs0, hs2, hs4]
  have hY'_ncard : Y'.ncard = b0 + b0 * b1 * b2 / (c2 * c3) := by
    rw [hY'_eq, Set.ncard_union_eq (hdisj_sph 1 3 (by omega)) (Set.toFinite _) (Set.toFinite _),
      hs1, hs3]
  have hcard_P : Nat.card (BipartitePart Y) =
      1 + b0 * b1 / c2 + b0 * b1 * b2 * b3 / (c2 * c3 * c4) := by
    rw [← hY_ncard, Set.ncard_def]
    exact Nat.card_congr
      ⟨fun p ↦ ⟨p.val, p.property⟩, fun p ↦ ⟨p.1, p.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hcard_L : Nat.card (BipartitePart Y') = b0 + b0 * b1 * b2 / (c2 * c3) := by
    rw [← hY'_ncard, Set.ncard_def]
    exact Nat.card_congr
      ⟨fun B ↦ ⟨B.val, B.property⟩, fun B ↦ ⟨B.1, B.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  have htac : Configuration.IsTactical (BipartitePart Y) (BipartitePart Y') b0 b0' :=
    { pointCount_eq := fun B ↦ by
        have hB_dist : G.dist x₀ B.val = 1 ∨ G.dist x₀ B.val = 3 := by
          have hmem : B.val ∈ G.distSphere x₀ 1 ∪ G.distSphere x₀ 3 := hY'_eq ▸ B.property
          simpa [hG.1.mem_distSphere_iff] using hmem
        have hex_adj : ∃ p ∈ Y, G.Adj p B.val := by
          obtain ⟨w_walk, hw_len⟩ := hG.1.exists_walk_length_eq_dist x₀ B.val
          let w := w_walk.getVert (G.dist x₀ B.val - 1)
          have hw_dist : G.dist x₀ w = G.dist x₀ B.val - 1 := by
            have hsub := length_eq_dist_of_subwalk hw_len
              (w_walk.isSubwalk_take (G.dist x₀ B.val - 1))
            rw [Walk.take_length, hw_len, Nat.min_eq_left (Nat.sub_le _ 1)] at hsub
            exact hsub.symm
          have hwb : G.Adj w B.val := by
            have hadj := w_walk.adj_getVert_succ (i := G.dist x₀ B.val - 1) (by omega)
            have hidx : G.dist x₀ B.val - 1 + 1 = G.dist x₀ B.val := by omega
            have hlast : w_walk.getVert (G.dist x₀ B.val - 1 + 1) = B.val := by
              rw [hidx, ← hw_len, Walk.getVert_length]
            rwa [hlast] at hadj
          have hwY : w ∈ Y := by
            rw [hY_eq]
            rcases hB_dist with h1 | h3
            · exact Or.inl (Or.inl (hG.1.mem_distSphere_iff.mpr (by omega)))
            · exact Or.inl (Or.inr (hG.1.mem_distSphere_iff.mpr (by omega)))
          exact ⟨w, hwY, hwb⟩
        obtain ⟨p, hpY, hpB⟩ := hex_adj
        have hp_reg : IsDistanceRegularizedAt G p := hG.2.2.1 p hpY
        have hecc_p : eccentVal G p = 4 := by rw [← hG.eccentLeft_eq hpY, hD]
        have hB_sph1 : B.val ∈ G.distSphere p 1 := distSphere_one G p ▸ hpB
        have hdegB : (G.neighborSet B.val).ncard = b0' := by
          rw [hG.2.1.ncard_neighborSet_eq_cParam_add_bParam hp_reg (i := 1) (by omega) (by omega)
              hB_sph1,
            ← hG.cLeft_eq hpY 1, ← hG.bLeft_eq hpY 1, hc1_eq]
          dsimp only [b0']
          omega
        rw [Configuration.pointCount, ← hdegB, Set.ncard_def]
        refine Nat.card_congr
          { toFun := fun q ↦ ⟨q.1.val, q.2.symm⟩
            invFun := fun q ↦ ⟨⟨q.1, hG.2.1.mem_left_of_mem_right_of_adj B.property q.2⟩, q.2.symm⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl }
      lineCount_eq := fun p ↦ by
        have hp_reg : IsDistanceRegularizedAt G p.val := hG.2.2.1 p.val p.property
        have hdegp : (G.neighborSet p.val).ncard = b0 := by
          rw [← hp_reg.bParam_zero, ← hG.bLeft_eq p.property 0]
        rw [Configuration.lineCount, ← hdegp, Set.ncard_def]
        refine Nat.card_congr
          { toFun := fun B ↦ ⟨B.1.val, B.2⟩
            invFun := fun B ↦ ⟨⟨B.1, hG.2.1.mem_right_of_mem_left_of_adj p.property B.2⟩, B.2⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl } }
  have hpair_dist : ∀ p q : BipartitePart Y, p ≠ q →
      (G.dist p.val q.val = 2 ∧ Configuration.pairLineCount (BipartitePart Y') p q = c2) ∨
      (G.dist p.val q.val = 4 ∧ Configuration.pairLineCount (BipartitePart Y') p q = 0) := by
    intro p q hpq
    have hp_reg : IsDistanceRegularizedAt G p.val := hG.2.2.1 p.val p.property
    have hecc_p : eccentVal G p.val = 4 := by rw [← hG.eccentLeft_eq p.property, hD]
    have hle : G.dist p.val q.val ≤ 4 := hecc_p ▸ hp_reg.dist_le_eccentVal q.val
    have hne0 : G.dist p.val q.val ≠ 0 := fun h0 ↦
      hpq (BipartitePart.ext (hG.1.dist_eq_zero_iff.mp h0))
    have hev : Even (G.dist p.val q.val) :=
      (hG.2.1.even_dist_iff hG.1 p.val q.val).mpr ⟨fun _ ↦ q.property, fun _ ↦ p.property⟩
    have h24 : G.dist p.val q.val = 2 ∨ G.dist p.val q.val = 4 := by
      obtain ⟨k, hk⟩ := hev
      omega
    rcases h24 with hd2 | hd4
    · left
      refine ⟨hd2, ?_⟩
      have hc2_p : (G.neighborSet q.val ∩ G.distSphere p.val 1).ncard = c2 := by
        rw [← neighborSphereCount_def,
          ← hp_reg.cParam_eq (i := 2) (by omega) (hG.1.mem_distSphere_iff.mpr hd2),
          ← hG.cLeft_eq p.property 2]
      rw [Configuration.pairLineCount_def, ← hc2_p, Set.ncard_def]
      refine Nat.card_congr
        { toFun := fun B ↦ ⟨B.1.val, B.2.2, by rw [distSphere_one]; exact B.2.1⟩
          invFun := fun w ↦ by
            have hwp : G.Adj p.val w.1 :=
              (Set.ext_iff.mp (distSphere_one G p.val) w.1).mp w.2.2
            exact ⟨⟨w.1, hG.2.1.mem_right_of_mem_left_of_adj p.property hwp⟩, hwp, w.2.1⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
    · right
      refine ⟨hd4, ?_⟩
      rw [Configuration.pairLineCount_def, Nat.card_eq_zero]
      left
      refine ⟨fun ⟨B, hpB, hqB⟩ ↦ ?_⟩
      have h1 : G.dist p.val B.val = 1 := dist_eq_one_iff_adj.mpr hpB
      have h2 : G.dist B.val q.val = 1 := dist_eq_one_iff_adj.mpr hqB.symm
      have htri := hG.1.dist_triangle (u := p.val) (v := B.val) (w := q.val)
      omega
  have hc3_lt : c3 < b0' := by
    obtain ⟨z3, hz3⟩ := hx₀_reg.exists_dist_eq (i := 3) (by omega)
    have hz3_d : G.dist x₀ z3 = 3 := hG.1.mem_distSphere_iff.mp hz3
    have hz3Y' : z3 ∈ Y' := by
      rw [hY'_eq]; exact Or.inr hz3
    have hdeg3 : (G.neighborSet z3).ncard = c3 + b3 := by
      rw [hG.2.1.ncard_neighborSet_eq_cParam_add_bParam hx₀_reg (i := 3) (by omega) (by omega) hz3,
        ← hG.cLeft_eq hx₀ 3, ← hG.bLeft_eq hx₀ 3]
    have hdeg_b0' : Configuration.pointCount (BipartitePart Y)
        (⟨z3, hz3Y'⟩ : BipartitePart Y') = b0' :=
      htac.pointCount_eq ⟨z3, hz3Y'⟩
    have hdeg_eq : (G.neighborSet z3).ncard = b0' := by
      rw [← hdeg_b0', Configuration.pointCount, Set.ncard_def]
      exact Nat.card_congr
        ⟨fun q ↦ ⟨⟨q.1, hG.2.1.mem_left_of_mem_right_of_adj hz3Y' q.2⟩, q.2.symm⟩,
         fun q ↦ ⟨q.1.val, q.2.symm⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
    omega
  refine
    ⟨{ card_points := hcard_P
       card_lines := hcard_L
       isTactical := htac
       pair_count_mem := fun {p q} hpq ↦ by
         rcases hpair_dist p q hpq with ⟨_, h2⟩ | ⟨_, h4⟩
         · exact Or.inl h2
         · exact Or.inr h4
       flag_assoc_count := fun {p B} hpB ↦ by
         have hp_reg : IsDistanceRegularizedAt G p.val := hG.2.2.1 p.val p.property
         have hecc_p : eccentVal G p.val = 4 := by rw [← hG.eccentLeft_eq p.property, hD]
         have hB_sph1 : B.val ∈ G.distSphere p.val 1 := distSphere_one G p.val ▸ hpB
         have hb1_p : (G.neighborSet B.val ∩ G.distSphere p.val 2).ncard = b1 := by
           rw [← neighborSphereCount_def,
             ← hp_reg.bParam_eq (i := 1) (by omega) hB_sph1,
             ← hG.bLeft_eq p.property 1]
         rw [← hb1_p, Set.ncard_def]
         refine Nat.card_congr
           { toFun := fun q ↦ ⟨q.1.val, q.2.1.symm, by
               rw [hG.1.mem_distSphere_iff]
               rcases hpair_dist p q.1 q.2.2.1.symm with ⟨hd2, _⟩ | ⟨_, h0⟩
               · exact hd2
               · exfalso
                 have hq := q.2.2.2
                 rw [h0] at hq
                 exact hc2_pos.ne hq⟩
             invFun := fun w ↦ by
               have hwY : w.1 ∈ Y := hG.2.1.mem_left_of_mem_right_of_adj B.property w.2.1
               have hwp : (⟨w.1, hwY⟩ : BipartitePart Y) ≠ p := fun h ↦ by
                 have hval : w.1 = p.val := congrArg BipartitePart.val h
                 have hd0 : G.dist p.val w.1 = 0 := by rw [hval, dist_self]
                 have hd2 : G.dist p.val w.1 = 2 := hG.1.mem_distSphere_iff.mp w.2.2
                 exact absurd (hd0.symm.trans hd2) (by decide)
               refine ⟨⟨w.1, hwY⟩, w.2.1.symm, hwp, ?_⟩
               rcases hpair_dist p ⟨w.1, hwY⟩ hwp.symm with ⟨_, hc2_eq⟩ | ⟨hd4, _⟩
               · exact hc2_eq
               · have hd2 : G.dist p.val w.1 = 2 := hG.1.mem_distSphere_iff.mp w.2.2
                 exact absurd (hd2.symm.trans hd4) (by decide)
             left_inv := fun _ ↦ rfl
             right_inv := fun _ ↦ rfl }
       nonflag_assoc_count := fun {p B} hpB ↦ by
         have hp_reg : IsDistanceRegularizedAt G p.val := hG.2.2.1 p.val p.property
         have hecc_p : eccentVal G p.val = 4 := by rw [← hG.eccentLeft_eq p.property, hD]
         have hB_dist3 : G.dist p.val B.val = 3 := by
           have hle : G.dist p.val B.val ≤ 4 := hecc_p ▸ hp_reg.dist_le_eccentVal B.val
           have hne1 : G.dist p.val B.val ≠ 1 := fun h1 ↦ hpB (dist_eq_one_iff_adj.mp h1)
           have hnot_ev : ¬ Even (G.dist p.val B.val) := fun hev ↦
             Set.disjoint_right.mp hG.2.1.1.disjoint B.property
               ((hG.2.1.even_dist_iff hG.1 p.val B.val).mp hev |>.mp p.property)
           interval_cases hd : G.dist p.val B.val
           · exact False.elim (hnot_ev (by decide))
           · exact False.elim (hne1 rfl)
           · exact False.elim (hnot_ev (by decide))
           · rfl
           · exact False.elim (hnot_ev (by decide))
         have hc3_p : (G.neighborSet B.val ∩ G.distSphere p.val 2).ncard = c3 := by
           rw [← neighborSphereCount_def,
             ← hp_reg.cParam_eq (i := 3) (by omega) (hG.1.mem_distSphere_iff.mpr hB_dist3),
             ← hG.cLeft_eq p.property 3]
         rw [← hc3_p, Set.ncard_def]
         refine Nat.card_congr
           { toFun := fun q ↦ ⟨q.1.val, q.2.1.symm, by
               rw [hG.1.mem_distSphere_iff]
               rcases hpair_dist p q.1 q.2.2.1.symm with ⟨hd2, _⟩ | ⟨_, h0⟩
               · exact hd2
               · exfalso
                 have hq := q.2.2.2
                 rw [h0] at hq
                 exact hc2_pos.ne hq⟩
             invFun := fun w ↦ by
               have hwY : w.1 ∈ Y := hG.2.1.mem_left_of_mem_right_of_adj B.property w.2.1
               have hwp : (⟨w.1, hwY⟩ : BipartitePart Y) ≠ p := fun h ↦ by
                 have hval : w.1 = p.val := congrArg BipartitePart.val h
                 have hd0 : G.dist p.val w.1 = 0 := by rw [hval, dist_self]
                 have hd2 : G.dist p.val w.1 = 2 := hG.1.mem_distSphere_iff.mp w.2.2
                 exact absurd (hd0.symm.trans hd2) (by decide)
               refine ⟨⟨w.1, hwY⟩, w.2.1.symm, hwp, ?_⟩
               rcases hpair_dist p ⟨w.1, hwY⟩ hwp.symm with ⟨_, hc2_eq⟩ | ⟨hd4, _⟩
               · exact hc2_eq
               · have hd2 : G.dist p.val w.1 = 2 := hG.1.mem_distSphere_iff.mp w.2.2
                 exact absurd (hd2.symm.trans hd4) (by decide)
             left_inv := fun _ ↦ rfl
             right_inv := fun _ ↦ rfl } },
     hc3_pos, hc3_lt, by omega⟩

section Universe

universe u

private lemma isSPBIBD_of_sub_one {P L : Type*} [Membership P L]
    {v b r k lam₁ t : ℕ} (h : IsSPBIBD P L v b r (k + 1) lam₁ 0 k t) :
    IsSPBIBD P L v b r (k + 1) lam₁ 0 ((k + 1) - 1) t := by
  simpa only [Nat.add_sub_cancel] using h

/-- **Theorem (Section 5, line 638)**: A `(Y, Y')`-bipartite graph `G` is distance-semiregular
with respect to `Y` with every vertex in `Y` having eccentricity `4` if and only if `G` is
isomorphic (preserving the bipartition) to the incidence graph of a `(v, b, r, k, λ₁, 0)` SPBIBD
of type `(k - 1, t)` with `0 < t < k` and `r < b`. -/
theorem dsg_eccentLeft_four_iff_spbibd_leviGraph {V : Type u} [Finite V]
    (G : SimpleGraph V) (Y Y' : Set V) :
    (IsDistanceSemiregular G Y Y' ∧ eccentLeft G Y Y' = 4) ↔
      ∃ (P L : Type u) (_ : Membership P L) (_ : Finite P) (_ : Finite L)
        (v b r k lam₁ t : ℕ),
        IsSPBIBD P L v b r k lam₁ 0 (k - 1) t ∧ 0 < t ∧ t < k ∧ r < b ∧
        ∃ e : Configuration.leviGraph P L ≃g G,
          e '' Set.range Sum.inl = Y ∧ e '' Set.range Sum.inr = Y' := by
  constructor
  · rintro ⟨hG, hD⟩
    let _ := bipartitePartMembership G Y Y'
    obtain ⟨hsp, ht_pos, ht_lt, hr_lt⟩ := isDistanceSemiregular_to_isSPBIBD hG hD
    exact ⟨BipartitePart Y, BipartitePart Y', bipartitePartMembership G Y Y',
      inferInstance, inferInstance, _, _, _, _, _, _,
      isSPBIBD_of_sub_one hsp, ht_pos, ht_lt, hr_lt, hG.2.1.leviGraphIso,
      hG.2.1.leviGraphIso_image_inl, hG.2.1.leviGraphIso_image_inr⟩
  · rintro ⟨P, L, _, _, _, v, b, r, k, lam₁, t, hD, ht_pos, ht_lt, hrb, e, heY, heY'⟩
    have := Fintype.ofFinite P
    have := Fintype.ofFinite L
    have hP_ne : Nonempty P := by
      by_contra hempty
      rw [not_nonempty_iff] at hempty
      have hv0 : v = 0 := by rw [← hD.card_points, Nat.card_eq_zero.mpr (Or.inl hempty)]
      have hmul := hD.toIsOneDesign.card_points_mul_eq
      rw [hv0, zero_mul] at hmul
      have hb0 : b = 0 := by
        rcases mul_eq_zero.mp hmul.symm with h | h
        · exact h
        · omega
      omega
    have hL_ne : Nonempty L := by
      by_contra hempty
      rw [not_nonempty_iff] at hempty
      have hb0 : b = 0 := by rw [← hD.card_lines, Nat.card_eq_zero.mpr (Or.inl hempty)]
      omega
    have hsemi := isDistanceSemiregular_leviGraph_inl hD ht_pos ht_lt hrb
    have hecc := eccentVal_leviGraph_inl_eq_four hD ht_pos ht_lt hrb
    obtain ⟨p₀⟩ := hP_ne
    have hsemi' : IsDistanceSemiregular G Y Y' := by
      rw [← heY, ← heY']
      refine ⟨e.connected_iff.mp hsemi.1.1,
        ⟨⟨Set.disjoint_image_of_injective e.injective hsemi.1.2.1.1.1, ?_⟩, ?_,
          hsemi.1.2.1.2.2.1.image e, hsemi.1.2.1.2.2.2.image e⟩, ?_, ?_, ?_⟩
      · intro u v hadj
        have hadj' : (Configuration.leviGraph P L).Adj (e.symm u) (e.symm v) := by
          simpa using e.symm.map_rel_iff.mpr hadj
        rcases hsemi.1.2.1.1.2 hadj' with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨⟨e.symm u, h1, e.apply_symm_apply u⟩,
            ⟨e.symm v, h2, e.apply_symm_apply v⟩⟩
        · exact Or.inr ⟨⟨e.symm u, h1, e.apply_symm_apply u⟩,
            ⟨e.symm v, h2, e.apply_symm_apply v⟩⟩
      · ext u
        simp only [Set.mem_union, Set.mem_image, Set.mem_univ, iff_true]
        rcases Set.eq_univ_iff_forall.mp hsemi.1.2.1.2.1 (e.symm u) with h1 | h2
        · exact Or.inl ⟨e.symm u, h1, e.apply_symm_apply u⟩
        · exact Or.inr ⟨e.symm u, h2, e.apply_symm_apply u⟩
      · intro u hu
        obtain ⟨x, hx, rfl⟩ := hu
        exact Iso.isDistanceRegularizedAt e (hsemi.1.2.2.1 x hx)
      · rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
        exact (Iso.eccentVal_eq e x).trans
          ((hsemi.1.2.2.2.1 hx hy).trans (Iso.eccentVal_eq e y).symm)
      · rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩ i
        have hregx := hsemi.1.2.2.1 x hx
        have hregy := hsemi.1.2.2.1 y hy
        have hxy := hsemi.1.2.2.2.2 hx hy i
        by_cases hi : i ≤ eccentVal (Configuration.leviGraph P L) x
        · have hiy : i ≤ eccentVal (Configuration.leviGraph P L) y := by
            rwa [← hsemi.1.2.2.2.1 hx hy]
          exact ⟨(Iso.bParam_eq e hregx hi).trans ((hxy.1).trans (Iso.bParam_eq e hregy hiy).symm),
            (Iso.cParam_eq e hregx hi).trans ((hxy.2).trans (Iso.cParam_eq e hregy hiy).symm)⟩
        · push Not at hi
          have hiy : eccentVal (Configuration.leviGraph P L) y < i := by
            rwa [← hsemi.1.2.2.2.1 hx hy]
          have hix' : eccentVal G (e x) < i := by rwa [Iso.eccentVal_eq e x]
          have hiy' : eccentVal G (e y) < i := by rwa [Iso.eccentVal_eq e y]
          exact ⟨(Iso.isDistanceRegularizedAt e hregx |>.bParam_eq_zero_of_lt hix').trans
              (Iso.isDistanceRegularizedAt e hregy |>.bParam_eq_zero_of_lt hiy').symm,
            (Iso.isDistanceRegularizedAt e hregx |>.cParam_eq_zero_of_lt hix').trans
              (Iso.isDistanceRegularizedAt e hregy |>.cParam_eq_zero_of_lt hiy').symm⟩
    refine ⟨hsemi', ?_⟩
    have hp₀Y : e (Sum.inl p₀) ∈ Y := heY ▸ ⟨Sum.inl p₀, ⟨p₀, rfl⟩, rfl⟩
    have h1 := Iso.eccentVal_eq e (Sum.inl p₀)
    rw [hsemi'.eccentLeft_eq hp₀Y, h1, hecc p₀]

/-- **Lemma `\ref{lemma2bis}`**: Let `G` be a `(Y, Y')`-bipartite distance-regularized graph in
which every vertex in `Y` and `Y'` has eccentricity `4`. Then `(BipartitePart Y, BipartitePart Y')`
is a quasi-symmetric `(1 + b₀b₁/c₂ + b₀b₁b₂b₃/(c₂c₃c₄), b₀ + b₀b₁b₂/(c₂c₃), b₀, b₁ + 1, c₂, 0)`
SPBIBD of type `(b₁, c₃)` with intersection numbers `x = 0` and `y = c'_2`, satisfying
`0 < c'_2 ≤ c₃ < b₁ + 1` and `b₀ < b₀ + b₀b₁b₂/(c₂c₃)`. -/
theorem isBipartiteDistanceRegularized_to_quasiSymmetric_spbibd {V : Type*} [Finite V]
    {G : SimpleGraph V} {Y Y' : Set V}
    (hG : IsBipartiteDistanceRegularized G Y Y')
    (hD : eccentLeft G Y Y' = 4) (hD' : eccentRight G Y Y' = 4) :
    let _ := bipartitePartMembership G Y Y'
    let b0 := bLeft G Y Y' 0
    let b1 := bLeft G Y Y' 1
    let b2 := bLeft G Y Y' 2
    let b3 := bLeft G Y Y' 3
    let c2 := cLeft G Y Y' 2
    let c3 := cLeft G Y Y' 3
    let c4 := cLeft G Y Y' 4
    let c2' := cRight G Y Y' 2
    let b0' := b1 + 1
    let v := 1 + b0 * b1 / c2 + b0 * b1 * b2 * b3 / (c2 * c3 * c4)
    let b := b0 + b0 * b1 * b2 / (c2 * c3)
    IsSPBIBD (BipartitePart Y) (BipartitePart Y') v b b0 b0' c2 0 b1 c3 ∧
      IsQuasiSymmetricDesign (BipartitePart Y) (BipartitePart Y') 0 c2' ∧
      0 < c2' ∧ c2' ≤ c3 ∧ c3 < b0' ∧ b0 < b := by
  let _ := bipartitePartMembership G Y Y'
  have := Fintype.ofFinite V
  classical
  dsimp only
  obtain ⟨hsp, hc3_pos, hc3_lt, hb_gt⟩ :=
    isDistanceSemiregular_to_isSPBIBD hG.isDistanceSemiregular hD
  have hc2'_pos : 0 < cRight G Y Y' 2 := hG.pos_cRight (by decide) (by omega)
  have hQS : IsQuasiSymmetricDesign (BipartitePart Y) (BipartitePart Y') 0 (cRight G Y Y' 2) := by
    refine
      { lt := hc2'_pos
        inter_count_mem := fun {B₁ B₂} hne ↦ by
          have hB₁_reg : IsDistanceRegularizedAt G B₁.val := hG.2.2 B₁.val
          have hecc_B₁ : eccentVal G B₁.val = 4 := by rw [← hG.eccentRight_eq B₁.property, hD']
          have hle : G.dist B₁.val B₂.val ≤ 4 := hecc_B₁ ▸ hB₁_reg.dist_le_eccentVal B₂.val
          have hne0 : G.dist B₁.val B₂.val ≠ 0 := fun h0 ↦
            hne (BipartitePart.ext (hG.2.1.dist_eq_zero_iff.mp h0))
          have hev : Even (G.dist B₁.val B₂.val) :=
            (hG.symm.1.even_dist_iff hG.2.1 B₁.val B₂.val).mpr
              ⟨fun _ ↦ B₂.property, fun _ ↦ B₁.property⟩
          have h24 : G.dist B₁.val B₂.val = 2 ∨ G.dist B₁.val B₂.val = 4 := by
            obtain ⟨k, hk⟩ := hev
            omega
          rcases h24 with hd2 | hd4
          · right
            have hc2'_B₁ : (G.neighborSet B₂.val ∩ G.distSphere B₁.val 1).ncard =
                cRight G Y Y' 2 := by
              rw [← neighborSphereCount_def,
                ← hB₁_reg.cParam_eq (i := 2) (by omega) (hG.2.1.mem_distSphere_iff.mpr hd2),
                ← hG.cRight_eq B₁.property 2]
            rw [Configuration.blockInterCount_def, ← hc2'_B₁, Set.ncard_def]
            refine Nat.card_congr
              { toFun := fun p ↦ ⟨p.1.val, p.2.2.symm, by rw [distSphere_one]; exact p.2.1.symm⟩
                invFun := fun w ↦ by
                  have hwB₁ : G.Adj B₁.val w.1 :=
                    (Set.ext_iff.mp (distSphere_one G B₁.val) w.1).mp w.2.2
                  exact ⟨⟨w.1, hG.1.mem_left_of_mem_right_of_adj B₁.property hwB₁⟩,
                    hwB₁.symm, w.2.1.symm⟩
                left_inv := fun _ ↦ rfl
                right_inv := fun _ ↦ rfl }
          · left
            rw [Configuration.blockInterCount_def, Nat.card_eq_zero]
            left
            refine ⟨fun ⟨p, hpB₁, hpB₂⟩ ↦ ?_⟩
            have h1 : G.dist B₁.val p.val = 1 := dist_eq_one_iff_adj.mpr hpB₁.symm
            have h2 : G.dist p.val B₂.val = 1 := dist_eq_one_iff_adj.mpr hpB₂
            have htri := hG.2.1.dist_triangle (u := B₁.val) (v := p.val) (w := B₂.val)
            omega
        exists_inter_eq_left := by
          obtain ⟨B₀, hB₀⟩ := hG.symm.1.2.2.1
          have hB₀_reg : IsDistanceRegularizedAt G B₀ := hG.2.2 B₀
          have hecc_B₀ : eccentVal G B₀ = 4 := by rw [← hG.eccentRight_eq hB₀, hD']
          obtain ⟨z4, hz4⟩ := hB₀_reg.exists_dist_eq (i := 4) (by omega)
          have hd4 : G.dist B₀ z4 = 4 := hG.2.1.mem_distSphere_iff.mp hz4
          have hz4Y' : z4 ∈ Y' := ((hG.symm.1.even_dist_iff hG.2.1 B₀ z4).mp
            (hd4.symm ▸ (by decide : Even 4))).mp hB₀
          have hne04 : (⟨B₀, hB₀⟩ : BipartitePart Y') ≠ ⟨z4, hz4Y'⟩ := fun h ↦ by
            have := congrArg BipartitePart.val h
            subst this; simp at hd4
          refine ⟨⟨B₀, hB₀⟩, ⟨z4, hz4Y'⟩, hne04, ?_⟩
          rw [Configuration.blockInterCount_def, Nat.card_eq_zero]
          left
          refine ⟨fun ⟨p, hp1, hp2⟩ ↦ ?_⟩
          have h1 : G.dist B₀ p.val = 1 := dist_eq_one_iff_adj.mpr hp1.symm
          have h2 : G.dist p.val z4 = 1 := dist_eq_one_iff_adj.mpr hp2
          have htri := hG.2.1.dist_triangle (u := B₀) (v := p.val) (w := z4)
          omega
        exists_inter_eq_right := by
          obtain ⟨B₀, hB₀⟩ := hG.symm.1.2.2.1
          have hB₀_reg : IsDistanceRegularizedAt G B₀ := hG.2.2 B₀
          have hecc_B₀ : eccentVal G B₀ = 4 := by rw [← hG.eccentRight_eq hB₀, hD']
          obtain ⟨z2, hz2⟩ := hB₀_reg.exists_dist_eq (i := 2) (by omega)
          have hd2 : G.dist B₀ z2 = 2 := hG.2.1.mem_distSphere_iff.mp hz2
          have hz2Y' : z2 ∈ Y' := ((hG.symm.1.even_dist_iff hG.2.1 B₀ z2).mp
            (hd2.symm ▸ (by decide : Even 2))).mp hB₀
          have hne02 : (⟨B₀, hB₀⟩ : BipartitePart Y') ≠ ⟨z2, hz2Y'⟩ := fun h ↦ by
            have := congrArg BipartitePart.val h
            subst this; simp at hd2
          refine ⟨⟨B₀, hB₀⟩, ⟨z2, hz2Y'⟩, hne02, ?_⟩
          have hc2'_B₀ : (G.neighborSet z2 ∩ G.distSphere B₀ 1).ncard =
              cRight G Y Y' 2 := by
            rw [← neighborSphereCount_def, ← hB₀_reg.cParam_eq (i := 2) (by omega) hz2,
              ← hG.cRight_eq hB₀ 2]
          rw [Configuration.blockInterCount_def, ← hc2'_B₀, Set.ncard_def]
          refine Nat.card_congr
            { toFun := fun p ↦ ⟨p.1.val, p.2.2.symm, by rw [distSphere_one]; exact p.2.1.symm⟩
              invFun := fun w ↦ by
                have hwB₀ : G.Adj B₀ w.1 :=
                  (Set.ext_iff.mp (distSphere_one G B₀) w.1).mp w.2.2
                exact ⟨⟨w.1, hG.1.mem_left_of_mem_right_of_adj hB₀ hwB₀⟩,
                  hwB₀.symm, w.2.1.symm⟩
              left_inv := fun _ ↦ rfl
              right_inv := fun _ ↦ rfl } }
  have hc2'_lt_b0' : cRight G Y Y' 2 < bLeft G Y Y' 1 + 1 := by
    rw [eccentRight_eq_eccentLeft_swap] at hD'
    have heven := hG.symm.cLeft_add_bLeft_eq_bLeft_zero (by rw [hD']; omega : 2 ≤ eccentLeft G Y' Y)
      (by decide : Even 2)
    have hb2'_pos : 0 < bRight G Y Y' 2 :=
      hG.pos_bRight (by rw [eccentRight_eq_eccentLeft_swap, hD']; omega)
    have hb0'_eq : bRight G Y Y' 0 = bLeft G Y Y' 1 + 1 := by
      have hodd := hG.cLeft_add_bLeft_eq_bRight_zero (by rw [hD]; omega : 1 ≤ eccentLeft G Y Y')
        (by decide : Odd 1)
      rw [hG.cLeft_one (by rw [hD]; omega : 1 ≤ eccentLeft G Y Y')] at hodd
      omega
    rw [← cRight_eq_cLeft_swap, ← bRight_eq_bLeft_swap, ← bRight_eq_bLeft_swap] at heven
    omega
  have hcases := cases_spbibd (isSPBIBD_of_sub_one hsp) hQS hc2'_pos hc2'_lt_b0' hc3_lt.ne
  exact ⟨hsp, hQS, hc2'_pos, hcases.1, hc3_lt, hb_gt⟩

/-- **Theorem `\ref{correspondence}`**: A `(Y, Y')`-bipartite graph `G` is bipartite
distance-regularized with every vertex in `Y` and `Y'` having eccentricity `4` if and only if `G`
is isomorphic (preserving the bipartition) to the incidence graph of a quasi-symmetric
`(v, b, r, k, λ₁, 0)` SPBIBD of type `(k - 1, t)` with intersection numbers `x = 0` and `y > 0`,
where `0 < y ≤ t < k` and `r < b`. -/
theorem bipartiteDistanceRegularized_eccent_four_iff_quasiSymmetric_spbibd
    {V : Type u} [Finite V] (G : SimpleGraph V) (Y Y' : Set V) :
    (IsBipartiteDistanceRegularized G Y Y' ∧ eccentLeft G Y Y' = 4 ∧ eccentRight G Y Y' = 4) ↔
      ∃ (P L : Type u) (_ : Membership P L) (_ : Finite P) (_ : Finite L)
        (v b r k lam₁ t y : ℕ),
        IsSPBIBD P L v b r k lam₁ 0 (k - 1) t ∧ IsQuasiSymmetricDesign P L 0 y ∧
        0 < y ∧ y ≤ t ∧ t < k ∧ r < b ∧
        ∃ e : Configuration.leviGraph P L ≃g G,
          e '' Set.range Sum.inl = Y ∧ e '' Set.range Sum.inr = Y' := by
  constructor
  · rintro ⟨hG, hD, hD'⟩
    let _ := bipartitePartMembership G Y Y'
    obtain ⟨hsp, hQS, hy_pos, hy_le_t, ht_lt, hr_lt⟩ :=
      isBipartiteDistanceRegularized_to_quasiSymmetric_spbibd hG hD hD'
    exact ⟨BipartitePart Y, BipartitePart Y',
      bipartitePartMembership G Y Y', inferInstance, inferInstance, _, _, _, _, _, _, _,
      isSPBIBD_of_sub_one hsp, hQS, hy_pos, hy_le_t, ht_lt, hr_lt, hG.1.leviGraphIso,
      hG.1.leviGraphIso_image_inl, hG.1.leviGraphIso_image_inr⟩
  · rintro ⟨P, L, _, _, _, v, b, r, k, lam₁, t, y, hD, hQS, hy_pos, _, ht_lt, _, e, heY, heY'⟩
    have := Fintype.ofFinite P
    have := Fintype.ofFinite L
    obtain ⟨_, hv_pos, _, hb_ge2, _, _⟩ := quasiSymmetric_spbibd_pos_params hD hQS hy_pos (by omega)
    have hP_ne : Nonempty P := Fintype.card_pos_iff.mp (by
      rw [← Nat.card_eq_fintype_card, hD.card_points]; exact hv_pos)
    have hL_ne : Nonempty L := Fintype.card_pos_iff.mp (by
      rw [← Nat.card_eq_fintype_card, hD.card_lines]; omega)
    obtain ⟨p₀⟩ := hP_ne
    obtain ⟨B₀⟩ := hL_ne
    obtain ⟨hbip, hp_params, hB_params⟩ :=
      isBipartiteDistanceRegularized_leviGraph hD hQS hy_pos (by omega) (by omega)
    have hbip' : IsBipartiteDistanceRegularized G Y Y' := by
      rw [← heY, ← heY']
      refine ⟨⟨⟨Set.disjoint_image_of_injective e.injective hbip.1.1.1, ?_⟩, ?_,
          hbip.1.2.2.1.image e, hbip.1.2.2.2.image e⟩,
        e.connected_iff.mp hbip.2.1, fun u ↦ ?_⟩
      · intro u v hadj
        have hadj' : (Configuration.leviGraph P L).Adj (e.symm u) (e.symm v) := by
          simpa using e.symm.map_rel_iff.mpr hadj
        rcases hbip.1.1.2 hadj' with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨⟨e.symm u, h1, e.apply_symm_apply u⟩,
            ⟨e.symm v, h2, e.apply_symm_apply v⟩⟩
        · exact Or.inr ⟨⟨e.symm u, h1, e.apply_symm_apply u⟩,
            ⟨e.symm v, h2, e.apply_symm_apply v⟩⟩
      · ext u
        simp only [Set.mem_union, Set.mem_image, Set.mem_univ, iff_true]
        rcases Set.eq_univ_iff_forall.mp hbip.1.2.1 (e.symm u) with h1 | h2
        · exact Or.inl ⟨e.symm u, h1, e.apply_symm_apply u⟩
        · exact Or.inr ⟨e.symm u, h2, e.apply_symm_apply u⟩
      · simpa [e.apply_symm_apply] using Iso.isDistanceRegularizedAt e (hbip.2.2 (e.symm u))
    have hp₀Y : e (Sum.inl p₀) ∈ Y := heY ▸ ⟨Sum.inl p₀, ⟨p₀, rfl⟩, rfl⟩
    have hB₀Y' : e (Sum.inr B₀) ∈ Y' := heY' ▸ ⟨Sum.inr B₀, ⟨B₀, rfl⟩, rfl⟩
    refine ⟨hbip', ?_, ?_⟩
    · have h1 := Iso.eccentVal_eq e (Sum.inl p₀)
      rw [hbip'.eccentLeft_eq hp₀Y, h1, (hp_params p₀).1]
    · have h1 := Iso.eccentVal_eq e (Sum.inr B₀)
      rw [hbip'.eccentRight_eq hB₀Y', h1, (hB_params B₀).1]

end Universe

end SectionFive

end Papers.arxiv_2308_09011
