module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anton A. Klyachko, Mikhail S. Terekhov,
   "Invariant systems of weighted representatives", arXiv:2306.11883 (v3),
   https://arxiv.org/abs/2306.11883, DOI: https://doi.org/10.1007/s10801-025-01400-y. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_11883.GraphAPI
public import Papers.arxiv_2306_11883.TadpoleStructure
import Papers.arxiv_2306_11883.WeightedRepresentatives

/-!
# Tadpole Graph Step 1 Decomposition (`Section 2`)

Formalizes Step 1 of the two-step structural decomposition in Section 2 of Klyachko–Terekhov
(`DOR-PR-E.TEX`, lines 343–444) for finite connected tadpole
graphs `IsTadpoleGraph K` (`v₀` unique degree-`1` vertex, `K₀ = K.induce ({v₀}ᶜ)`
vertex-transitive):

Using `symmetrizeWeightedRep_spec` on `{0, 1/2, 1}` pair weights over overlapping
`K₀`-subgraphs `(K', K'')` together with Mader's `1`-edge-deletion connectivity
(`IsTadpoleGraph.connected_deleteEdges_singleton_induce_compl`) and tail extension
(`IsTadpoleGraph.exists_iso_extend_edge`), `tadpole_step1` constructs a finite
`(Aut Γ)`-invariant edge set `Y'` with `Y'.ncard ≤ (X ∩ Y').ncard * (K.edgeSet.ncard - 1)` such
that any two `K₀`-subgraphs in `Γ.deleteEdges Y'` have either equal or disjoint vertex sets.

## Main declarations

- `Papers.«arxiv-2306.11883».tadpole_step1`

## Source correspondence

- `DOR-PR-E.TEX`:
  - Step 1 separation of overlapping `K₀`-copies (lines 343–444):
    `Papers.«arxiv-2306.11883».tadpole_step1`.
-/

public section

namespace Papers.arxiv_2306_11883

open SimpleGraph
open scoped BigOperators

/-! ### 1. Subgraph, Walk, and Isomorphism Transport Helpers -/

section Helpers

private def liftSubgraphDeleteEdges {V : Type*} {Γ : SimpleGraph V} {Y' : Set (Sym2 V)}
    (S : (Γ.deleteEdges Y').Subgraph) : Γ.Subgraph where
  verts := S.verts
  Adj := S.Adj
  adj_sub h := (Γ.deleteEdges_le Y') (S.adj_sub h)
  edge_vert h := S.edge_vert h
  symm := ⟨fun _ _ h ↦ S.adj_symm h⟩

private def liftSubgraphIsoCoe {V : Type*} {Γ : SimpleGraph V} {Y' : Set (Sym2 V)}
    (S : (Γ.deleteEdges Y').Subgraph) : (liftSubgraphDeleteEdges S).coe ≃g S.coe where
  toEquiv := Equiv.refl S.verts
  map_rel_iff' := Iff.rfl

private def isoMapSubgraph {V : Type*} {G : SimpleGraph V} (φ : G ≃g G) (S : G.Subgraph) :
    (S.map φ.toHom).coe ≃g S.coe where
  toEquiv :=
    { toFun := fun ⟨y, hy⟩ ↦ ⟨φ.symm y, by
        obtain ⟨x, hx, hxy⟩ := hy
        simpa [← hxy] using hx⟩
      invFun := fun ⟨x, hx⟩ ↦ ⟨φ x, x, hx, rfl⟩
      left_inv := fun ⟨y, _⟩ ↦ Subtype.ext (φ.apply_symm_apply y)
      right_inv := fun ⟨x, _⟩ ↦ Subtype.ext (φ.symm_apply_apply x) }
  map_rel_iff' := by
    rintro ⟨y₁, hy₁⟩ ⟨y₂, hy₂⟩
    change S.Adj (φ.symm y₁) (φ.symm y₂) ↔ (S.map φ.toHom).Adj y₁ y₂
    simp only [Subgraph.map, Relation.Map]
    exact ⟨fun hadj ↦ ⟨φ.symm y₁, φ.symm y₂, hadj,
        φ.apply_symm_apply y₁, φ.apply_symm_apply y₂⟩,
      fun ⟨_, _, hadj, ha, hb⟩ ↦ by simpa [← ha, ← hb] using hadj⟩

private def isoDeleteEdgesSingleton {A B : Type*} {GA : SimpleGraph A} {GB : SimpleGraph B}
    (e : GA ≃g GB) (ed : Sym2 A) :
    (GA.deleteEdges {ed}) ≃g (GB.deleteEdges {Sym2.map e ed}) where
  toEquiv := e.toEquiv
  map_rel_iff' {u v} := by
    simp only [deleteEdges_adj, Set.mem_singleton_iff, RelIso.coe_fn_toEquiv, e.map_rel_iff]
    refine and_congr_right fun _ ↦ not_congr ?_
    change Sym2.map e s(u, v) = Sym2.map e ed ↔ s(u, v) = ed
    exact (Sym2.map.injective e.injective).eq_iff

private lemma walk_exists_crossing {A : Type*} {H : SimpleGraph A} (p_pred : A → Prop)
    {x y : A} (p : H.Walk x y) (hx : p_pred x) (hy : ¬ p_pred y) :
    ∃ u w : A, H.Adj u w ∧ p_pred u ∧ ¬ p_pred w := by
  induction p with
  | nil => exact (hy hx).elim
  | @cons a c b hac r ih =>
    by_cases hc : p_pred c
    · exact ih hc hy
    · exact ⟨a, c, hac, hx, hc⟩

private lemma subgraph_verts_ncard_eq_of_iso {V W : Type*} {Γ : SimpleGraph V}
    {K₀ : SimpleGraph W} [Finite W] {S : Γ.Subgraph} (e : S.coe ≃g K₀) :
    S.verts.Finite ∧ S.verts.ncard = Nat.card W := by
  have hfin : S.verts.Finite := Set.finite_coe_iff.mp (Finite.of_equiv W e.toEquiv.symm)
  refine ⟨hfin, ?_⟩
  rw [← Nat.card_coe_set_eq, Nat.card_congr e.toEquiv]

private lemma subgraph_edgeSet_ncard_eq_of_iso {V W : Type*} {Γ : SimpleGraph V}
    {K₀ : SimpleGraph W} [Finite W] {S : Γ.Subgraph} (e : S.coe ≃g K₀) :
    S.edgeSet.Finite ∧ S.edgeSet.ncard = K₀.edgeSet.ncard := by
  have _ : Finite S.verts := Finite.of_equiv W e.toEquiv.symm
  have himg : Sym2.map (Subtype.val : S.verts → V) '' S.coe.edgeSet = S.edgeSet :=
    S.image_coe_edgeSet_coe
  refine ⟨himg ▸ (Set.toFinite S.coe.edgeSet).image _, ?_⟩
  rw [← himg, Set.ncard_image_of_injective _ (Sym2.map.injective Subtype.val_injective),
    ← Nat.card_coe_set_eq S.coe.edgeSet, ← Nat.card_coe_set_eq K₀.edgeSet]
  exact Nat.card_congr e.mapEdgeSet

end Helpers

/-! ### 2. Step 1: Separating Overlapping Core Subgraphs -/

section StepOne

private lemma step1_contradiction {V W : Type*} {K : SimpleGraph W} (hK : IsTadpoleGraph K)
    {v₀ : W} (hv₀ : (K.neighborSet v₀).ncard = 1) {Γ : SimpleGraph V} {X : Set (Sym2 V)}
    (hX_trans : IsEdgeTransversal K Γ X) {A_sub B_sub : Γ.Subgraph}
    (eA : A_sub.coe ≃g K.induce ({v₀}ᶜ : Set W))
    (eB : B_sub.coe ≃g K.induce ({v₀}ᶜ : Set W))
    {z u_out : V} (hzA : z ∈ A_sub.verts) (hzB : z ∈ B_sub.verts)
    (huA : u_out ∈ A_sub.verts) (huB : u_out ∉ B_sub.verts)
    (e_avoid : Sym2 V) (hXB : X ∩ B_sub.edgeSet = ∅)
    (hXA : X ∩ A_sub.edgeSet ⊆ {e_avoid}) : False := by
  classical
  let zA : A_sub.verts := ⟨z, hzA⟩
  let uA : A_sub.verts := ⟨u_out, huA⟩
  let hex : Prop := ∃ a b : A_sub.verts, s(a.1, b.1) = e_avoid
  let e_lift : Sym2 A_sub.verts :=
    if h : hex then s(Classical.choose h, Classical.choose (Classical.choose_spec h))
    else s(zA, zA)
  have he_lift_eq : hex → Sym2.map Subtype.val e_lift = e_avoid := fun h ↦ by
    simp only [e_lift, h, ↓reduceDIte, Sym2.map_mk]
    exact Classical.choose_spec (Classical.choose_spec h)
  have hK₀_del : ((K.induce ({v₀}ᶜ : Set W)).deleteEdges {Sym2.map eA e_lift}).Connected :=
    hK.connected_deleteEdges_singleton_induce_compl hv₀ (Sym2.map eA e_lift)
  have hiso_del : (A_sub.coe.deleteEdges {e_lift}) ≃g
      ((K.induce ({v₀}ᶜ : Set W)).deleteEdges {Sym2.map eA e_lift}) :=
    isoDeleteEdgesSingleton eA e_lift
  obtain ⟨p⟩ := (hiso_del.symm.connected_iff.mp hK₀_del).preconnected zA uA
  obtain ⟨u, w, hadj_del, hu_in, hw_out⟩ :=
    walk_exists_crossing (fun x : A_sub.verts ↦ x.1 ∈ B_sub.verts) p hzB huB
  have hadj_A : A_sub.Adj u.1 w.1 := (deleteEdges_adj.mp hadj_del).1
  have hne_lift : s(u, w) ≠ e_lift := (deleteEdges_adj.mp hadj_del).2
  have huw_A : s(u.1, w.1) ∈ A_sub.edgeSet := hadj_A
  have hne_avoid : s(u.1, w.1) ≠ e_avoid := by
    intro heq
    have hmap : Sym2.map (Subtype.val : A_sub.verts → V) s(u, w) =
        Sym2.map (Subtype.val : A_sub.verts → V) e_lift := by
      rw [Sym2.map_mk, heq, (he_lift_eq ⟨u, w, heq⟩).symm]
    exact hne_lift (Sym2.map.injective Subtype.val_injective hmap)
  obtain ⟨S', hS', hS'_edge, _⟩ :=
    hK.exists_iso_extend_edge hv₀ ⟨eB⟩ hu_in hw_out (A_sub.edgeSet_subset huw_A)
  obtain ⟨e, heX, heS'⟩ := (isEdgeTransversal_iff.mp hX_trans).2 S' hS'
  rw [hS'_edge, Set.mem_insert_iff] at heS'
  rcases heS' with rfl | heB
  · exact hne_avoid (Set.mem_singleton_iff.mp (hXA ⟨heX, huw_A⟩))
  · exact Set.notMem_empty e (hXB ▸ ⟨heX, heB⟩)

private noncomputable def step1PairWeight {V : Type*} {Γ : SimpleGraph V}
    (K' K'' : Γ.Subgraph) (e : Γ.edgeSet) : ℚ := by
  classical
  exact (if e.1 ∈ K'.edgeSet then (1 / 2 : ℚ) else 0) +
    (if e.1 ∈ K''.edgeSet then (1 / 2 : ℚ) else 0)

private lemma step1PairWeight_totalWeight {V W : Type*} {Γ : SimpleGraph V}
    {K₀ : SimpleGraph W} [Finite W] {K' K'' : Γ.Subgraph}
    (e' : K'.coe ≃g K₀) (e'' : K''.coe ≃g K₀) :
    (Function.support (step1PairWeight K' K'')).Finite ∧
      totalWeight (step1PairWeight K' K'') ≤ (K₀.edgeSet.ncard : ℚ) := by
  classical
  have hfin' := (subgraph_edgeSet_ncard_eq_of_iso e').1
  have hfin'' := (subgraph_edgeSet_ncard_eq_of_iso e'').1
  have hsub : Function.support (step1PairWeight K' K'') ⊆
      Subtype.val ⁻¹' (K'.edgeSet ∪ K''.edgeSet) := by
    intro e he
    rw [Function.mem_support] at he
    by_contra hnot
    rw [Set.mem_preimage, Set.mem_union, not_or] at hnot
    exact he (by dsimp [step1PairWeight]; split_ifs <;> simp_all)
  have hpre' : (Subtype.val ⁻¹' K'.edgeSet : Set Γ.edgeSet).Finite :=
    hfin'.preimage Subtype.val_injective.injOn
  have hpre'' : (Subtype.val ⁻¹' K''.edgeSet : Set Γ.edgeSet).Finite :=
    hfin''.preimage Subtype.val_injective.injOn
  have hsupp_fin : (Function.support (step1PairWeight K' K'')).Finite :=
    (hpre'.union hpre'').subset hsub
  refine ⟨hsupp_fin, ?_⟩
  have hfin_U := hsupp_fin.union (hpre'.union hpre'')
  let Ufin : Finset Γ.edgeSet := hfin_U.toFinset
  have hcard_pre : ∀ (S : Γ.Subgraph) (eS : S.coe ≃g K₀),
      (Subtype.val ⁻¹' S.edgeSet : Set Γ.edgeSet).ncard = K₀.edgeSet.ncard := fun S eS ↦ by
    have himg : (Subtype.val : Γ.edgeSet → Sym2 V) '' (Subtype.val ⁻¹' S.edgeSet) =
        S.edgeSet := by
      rw [Set.image_preimage_eq_iff, Subtype.range_coe]; exact S.edgeSet_subset
    rw [← Set.ncard_image_of_injective _ Subtype.val_injective, himg]
    exact (subgraph_edgeSet_ncard_eq_of_iso eS).2
  have hsum_half : ∀ (S : Γ.Subgraph) (eS : S.coe ≃g K₀)
      (hSfin : (Subtype.val ⁻¹' S.edgeSet : Set Γ.edgeSet).Finite)
      (_ : Subtype.val ⁻¹' S.edgeSet ⊆ (Ufin : Set Γ.edgeSet)),
      ∑ e ∈ Ufin, (if e.1 ∈ S.edgeSet then (1 / 2 : ℚ) else 0) =
        (K₀.edgeSet.ncard : ℚ) / 2 := fun S eS hSfin hsubS ↦ by
    have hsub_fin : hSfin.toFinset ⊆ Ufin := fun e he ↦
      Finset.mem_coe.mp (hsubS (hSfin.mem_toFinset.mp he))
    rw [← Finset.sum_filter_add_sum_filter_not Ufin (fun e ↦ e.1 ∈ S.edgeSet)]
    have h0 : ∑ e ∈ Ufin.filter (fun e ↦ e.1 ∉ S.edgeSet),
        (if e.1 ∈ S.edgeSet then (1 / 2 : ℚ) else 0) = 0 :=
      Finset.sum_eq_zero fun e he ↦ by simp only [(Finset.mem_filter.mp he).2, ↓reduceIte]
    have hfilt : Ufin.filter (fun e ↦ e.1 ∈ S.edgeSet) = hSfin.toFinset := by
      ext e
      simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_preimage]
      exact ⟨fun ⟨_, he⟩ ↦ he, fun he ↦ ⟨hsub_fin (hSfin.mem_toFinset.mpr he), he⟩⟩
    rw [h0, add_zero, hfilt]
    have hconst : ∑ e ∈ hSfin.toFinset, (if e.1 ∈ S.edgeSet then (1 / 2 : ℚ) else 0) =
        ∑ _e ∈ hSfin.toFinset, (1 / 2 : ℚ) :=
      Finset.sum_congr rfl fun e he ↦ by
        have he' : e.1 ∈ S.edgeSet := hSfin.mem_toFinset.mp he
        simp only [he', ↓reduceIte]
    rw [hconst, Finset.sum_const, nsmul_eq_mul, ← Set.ncard_coe_finset, hSfin.coe_toFinset,
      hcard_pre S eS]
    ring
  rw [totalWeight_def, finsum_eq_sum_of_support_subset _ fun x hx ↦
    hfin_U.mem_toFinset.mpr (Or.inl hx)]
  have hsplit : ∑ e ∈ Ufin, step1PairWeight K' K'' e =
      (∑ e ∈ Ufin, if e.1 ∈ K'.edgeSet then (1 / 2 : ℚ) else 0) +
        (∑ e ∈ Ufin, if e.1 ∈ K''.edgeSet then (1 / 2 : ℚ) else 0) := by
    simp only [step1PairWeight, Finset.sum_add_distrib]
  rw [hsplit, hsum_half K' e' hpre' (fun _ h ↦ hfin_U.mem_toFinset.mpr (Or.inr (Or.inl h))),
    hsum_half K'' e'' hpre'' (fun _ h ↦ hfin_U.mem_toFinset.mpr (Or.inr (Or.inr h)))]
  ring_nf; exact le_rfl

private lemma step1PairWeight_isWeightedRep {V W : Type*} {K : SimpleGraph W}
    (hK : IsTadpoleGraph K) {v₀ : W} (hv₀ : (K.neighborSet v₀).ncard = 1) {Γ : SimpleGraph V}
    {X : Set (Sym2 V)} (hX_fin : X.Finite) (hX_trans : IsEdgeTransversal K Γ X)
    {K' K'' : Γ.Subgraph} (e' : K'.coe ≃g K.induce ({v₀}ᶜ : Set W))
    (e'' : K''.coe ≃g K.induce ({v₀}ᶜ : Set W)) (hne : K'.verts ≠ K''.verts)
    {z : V} (hz' : z ∈ K'.verts) (hz'' : z ∈ K''.verts) :
    1 ≤ ∑ᶠ e : Γ.edgeSet, (Subtype.val ⁻¹' X).indicator (step1PairWeight K' K'') e := by
  classical
  have _ : Finite W := hK.finite
  let Xedge : Set Γ.edgeSet := Subtype.val ⁻¹' X
  have hXedge_fin : Xedge.Finite := hX_fin.preimage Subtype.val_injective.injOn
  have hsub_supp : Function.support (Xedge.indicator (step1PairWeight K' K'')) ⊆
      hXedge_fin.toFinset := fun e he ↦ by
    rw [Function.mem_support] at he
    exact hXedge_fin.mem_toFinset.mpr (Set.mem_of_indicator_ne_zero he)
  rw [finsum_eq_sum_of_support_subset _ hsub_supp]
  have hsum_eq : ∑ e ∈ hXedge_fin.toFinset, Xedge.indicator (step1PairWeight K' K'') e =
      ∑ e ∈ hXedge_fin.toFinset, step1PairWeight K' K'' e :=
    Finset.sum_congr rfl fun e he ↦ Set.indicator_of_mem (hXedge_fin.mem_toFinset.mp he) _
  rw [hsum_eq]
  by_contra hlt
  push Not at hlt
  have hno_inter : ∀ e ∈ hXedge_fin.toFinset, ¬ (e.1 ∈ K'.edgeSet ∧ e.1 ∈ K''.edgeSet) := by
    intro e he ⟨h1, h2⟩
    have hge1 : (1 : ℚ) ≤ step1PairWeight K' K'' e := by
      dsimp [step1PairWeight]; split_ifs; norm_num
    have hle_sum : step1PairWeight K' K'' e ≤
        ∑ x ∈ hXedge_fin.toFinset, step1PairWeight K' K'' x :=
      Finset.single_le_sum (fun x _ ↦ by dsimp [step1PairWeight]; split_ifs <;> norm_num) he
    exact hlt.not_ge (hge1.trans hle_sum)
  let Shit := hXedge_fin.toFinset.filter fun e : Γ.edgeSet ↦
    e.1 ∈ K'.edgeSet ∪ K''.edgeSet
  have hShit_sum : (Shit.card : ℚ) * (1 / 2 : ℚ) ≤
      ∑ e ∈ hXedge_fin.toFinset, step1PairWeight K' K'' e := by
    calc (Shit.card : ℚ) * (1 / 2 : ℚ)
        = ∑ _e ∈ Shit, (1 / 2 : ℚ) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ e ∈ Shit, step1PairWeight K' K'' e := Finset.sum_le_sum fun e he ↦ by
          rcases (Finset.mem_filter.mp he).2 with h1 | h2 <;>
            dsimp [step1PairWeight] <;> split_ifs <;> norm_num
      _ ≤ ∑ e ∈ hXedge_fin.toFinset, step1PairWeight K' K'' e :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun e _ _ ↦ by dsimp [step1PairWeight]; split_ifs <;> norm_num
  have hcard_lt2 : Shit.card < 2 := by
    by_contra hge2
    have hq : (2 : ℚ) ≤ (Shit.card : ℚ) := by exact_mod_cast (not_lt.mp hge2)
    have hhalf : (1 : ℚ) ≤ (Shit.card : ℚ) * (1 / 2 : ℚ) := by
      calc (1 : ℚ) = 2 * (1 / 2 : ℚ) := by norm_num
        _ ≤ (Shit.card : ℚ) * (1 / 2 : ℚ) := mul_le_mul_of_nonneg_right hq (by norm_num)
    exact hlt.not_ge (hhalf.trans hShit_sum)
  have hvc' := (subgraph_verts_ncard_eq_of_iso e').2
  have hvc'' := (subgraph_verts_ncard_eq_of_iso e'').2
  have hfin' := (subgraph_verts_ncard_eq_of_iso e').1
  have hfin'' := (subgraph_verts_ncard_eq_of_iso e'').1
  have hu₁_ex : ∃ u₁ ∈ K'.verts, u₁ ∉ K''.verts := by
    by_contra hsub; push Not at hsub
    exact hne (Set.eq_of_subset_of_ncard_le hsub (hvc''.trans hvc'.symm).le hfin'')
  have hu₂_ex : ∃ u₂ ∈ K''.verts, u₂ ∉ K'.verts := by
    by_contra hsub; push Not at hsub
    exact hne (Set.eq_of_subset_of_ncard_le hsub (hvc'.trans hvc''.symm).le hfin').symm
  obtain ⟨u₁, hu₁', hu₁''⟩ := hu₁_ex
  obtain ⟨u₂, hu₂'', hu₂'⟩ := hu₂_ex
  have hShit_le1 : Shit.card = 0 ∨ Shit.card = 1 := by omega
  rcases hShit_le1 with h0 | h1
  · rw [Finset.card_eq_zero] at h0
    have hdisj_all : ∀ S ∈ ({K', K''} : Set Γ.Subgraph), X ∩ S.edgeSet = ∅ := by
      intro S hS; ext e
      simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]
      rintro ⟨heX, heS⟩
      have he_mem : ⟨e, S.edgeSet_subset heS⟩ ∈ Shit := Finset.mem_filter.mpr
        ⟨hXedge_fin.mem_toFinset.mpr heX,
          by rcases hS with rfl | rfl <;> [exact Or.inl heS; exact Or.inr heS]⟩
      rw [h0] at he_mem
      exact Finset.notMem_empty _ he_mem
    exact step1_contradiction hK hv₀ hX_trans e' e'' hz' hz'' hu₁' hu₁'' s(z, z)
      (hdisj_all K'' (Or.inr rfl))
      (by rw [hdisj_all K' (Or.inl rfl)]; exact Set.empty_subset _)
  · obtain ⟨e₀, he₀⟩ := Finset.card_eq_one.mp h1
    have he₀_X : e₀ ∈ hXedge_fin.toFinset :=
      (Finset.mem_filter.mp (he₀ ▸ Finset.mem_singleton_self e₀)).1
    have hnot_both := hno_inter e₀ he₀_X
    have hsub_single : ∀ {S : Γ.Subgraph}, S = K' ∨ S = K'' → X ∩ S.edgeSet ⊆ {e₀.1} := by
      intro S hS e ⟨heX, heS⟩
      have he_mem : ⟨e, S.edgeSet_subset heS⟩ ∈ Shit := Finset.mem_filter.mpr
        ⟨hXedge_fin.mem_toFinset.mpr heX,
          by rcases hS with rfl | rfl <;> [exact Or.inl heS; exact Or.inr heS]⟩
      rw [he₀, Finset.mem_singleton] at he_mem
      exact Set.mem_singleton_iff.mpr (congrArg Subtype.val he_mem)
    have hnot_mem : ∀ {S : Γ.Subgraph}, S = K' ∨ S = K'' → e₀.1 ∉ S.edgeSet →
        X ∩ S.edgeSet = ∅ := fun hS hneS ↦ by
      ext e
      simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]
      intro he
      exact hneS ((Set.mem_singleton_iff.mp (hsub_single hS he)) ▸ he.2)
    by_cases he₀'' : e₀.1 ∈ K''.edgeSet
    · exact step1_contradiction hK hv₀ hX_trans e'' e' hz'' hz' hu₂'' hu₂' e₀.1
        (hnot_mem (Or.inl rfl) fun h ↦ hnot_both ⟨h, he₀''⟩) (hsub_single (Or.inr rfl))
    · exact step1_contradiction hK hv₀ hX_trans e' e'' hz' hz'' hu₁' hu₁'' e₀.1
        (hnot_mem (Or.inr rfl) he₀'') (hsub_single (Or.inl rfl))

/-- **Step 1 of the tadpole theorem (`DOR-PR-E.TEX` lines 343–444)**:
given a finite connected tadpole graph `K` with unique degree-`1` vertex `v₀`, any graph `Γ`,
and a finite edge transversal `X` of `K` in `Γ`, there exists a finite `(Aut Γ)`-invariant edge
set `Y'` with `Y'.ncard ≤ (X ∩ Y').ncard * (K.edgeSet.ncard - 1)` such that any two
`(K.induce {v₀}ᶜ)`-subgraphs in `Γ.deleteEdges Y'` have equal or disjoint vertex sets. -/
theorem tadpole_step1 {V W : Type*} {K : SimpleGraph W} (hK : IsTadpoleGraph K)
    {v₀ : W} (hv₀ : (K.neighborSet v₀).ncard = 1) (Γ : SimpleGraph V)
    {X : Set (Sym2 V)} (hX_fin : X.Finite) (hX_trans : IsEdgeTransversal K Γ X) :
    ∃ Y' : Set (Sym2 V), Y'.Finite ∧ IsAutInvariantEdges Γ Y' ∧
      Y'.ncard ≤ (X ∩ Y').ncard * (K.edgeSet.ncard - 1) ∧
      ∀ S₁ S₂ : (Γ.deleteEdges Y').Subgraph,
        Nonempty (S₁.coe ≃g K.induce ({v₀}ᶜ : Set W)) →
        Nonempty (S₂.coe ≃g K.induce ({v₀}ᶜ : Set W)) →
        S₁.verts = S₂.verts ∨ Disjoint S₁.verts S₂.verts := by
  classical
  have _ : Finite W := hK.finite
  let K₀ := K.induce ({v₀}ᶜ : Set W)
  have hK₀_card : K₀.edgeSet.ncard = K.edgeSet.ncard - 1 := by
    have hK_edge := hK.ncard_edgeSet_eq hv₀
    change K.edgeSet.ncard = K₀.edgeSet.ncard + 1 at hK_edge
    omega
  let _ : MulAction (Γ ≃g Γ) Γ.edgeSet := autEdgeAction Γ
  let Wset : Set ℚ := {0, (1 / 2 : ℚ), 1}
  let ℱ' : Set (Γ.edgeSet → ℚ) :=
    {F : Γ.edgeSet → ℚ | ∃ K' K'' : Γ.Subgraph,
      Nonempty (K'.coe ≃g K₀) ∧ Nonempty (K''.coe ≃g K₀) ∧
        K'.verts ≠ K''.verts ∧ (K'.verts ∩ K''.verts).Nonempty ∧
        F = step1PairWeight K' K''}
  have hℱ'_inv : IsWeightFamilyInvariant (Γ ≃g Γ) ℱ' := by
    rw [isWeightFamilyInvariant_iff]
    rintro φ _ ⟨K', K'', ⟨e'⟩, ⟨e''⟩, hne, ⟨z, hz', hz''⟩, rfl⟩
    let K'₁ := K'.map φ.symm.toHom
    let K''₁ := K''.map φ.symm.toHom
    have hne₁ : K'₁.verts ≠ K''₁.verts := fun h ↦ by
      rw [Subgraph.map_verts, Subgraph.map_verts] at h
      exact hne (φ.symm.injective.image_injective h)
    refine ⟨K'₁, K''₁, ⟨(isoMapSubgraph φ.symm K').trans e'⟩,
      ⟨(isoMapSubgraph φ.symm K'').trans e''⟩, hne₁, ⟨φ.symm z, ⟨z, hz', rfl⟩, ⟨z, hz'', rfl⟩⟩,
      funext fun e ↦ ?_⟩
    have hmem_map : ∀ (S : Γ.Subgraph),
        (e.1 ∈ (S.map φ.symm.toHom).edgeSet ↔ (φ • e).1 ∈ S.edgeSet) := fun S ↦ by
      rw [Subgraph.edgeSet_map]
      change e.1 ∈ Sym2.map φ.symm '' S.edgeSet ↔ Sym2.map φ e.1 ∈ S.edgeSet
      constructor
      · rintro ⟨a, ha, hae⟩
        have heq : Sym2.map φ e.1 = a := by
          rw [← hae, Sym2.map_map]
          have hc : (⇑φ ∘ ⇑φ.symm : V → V) = id := funext φ.apply_symm_apply
          rw [hc, Sym2.map_id]; rfl
        exact heq ▸ ha
      · intro hfe
        refine ⟨Sym2.map φ e.1, hfe, ?_⟩
        rw [Sym2.map_map]
        have hc : (⇑φ.symm ∘ ⇑φ : V → V) = id := funext φ.symm_apply_apply
        rw [hc, Sym2.map_id]; rfl
    dsimp only [step1PairWeight]
    rw [hmem_map K', hmem_map K'']
  have hℱ'_wt : ∀ F ∈ ℱ', (Function.support F).Finite ∧ ∀ e, 0 ≤ F e ∧ F e ∈ Wset := by
    rintro _ ⟨K', K'', ⟨e'⟩, ⟨e''⟩, _, _, rfl⟩
    refine ⟨(step1PairWeight_totalWeight e' e'').1, fun e ↦ ?_⟩
    dsimp [step1PairWeight]; split_ifs <;> norm_num [Wset]
  have hM : ∀ F ∈ ℱ', totalWeight F ≤ (K₀.edgeSet.ncard : ℚ) := by
    rintro _ ⟨K', K'', ⟨e'⟩, ⟨e''⟩, _, _, rfl⟩
    exact (step1PairWeight_totalWeight e' e'').2
  let Xedge : Set Γ.edgeSet := Subtype.val ⁻¹' X
  have hXedge_fin : Xedge.Finite := hX_fin.preimage Subtype.val_injective.injOn
  have hXedge_rep : IsWeightedRepSystem ℱ' Xedge := by
    rw [isWeightedRepSystem_iff]
    rintro _ ⟨K', K'', ⟨e'⟩, ⟨e''⟩, hne, ⟨_, hz', hz''⟩, rfl⟩
    exact step1PairWeight_isWeightedRep hK hv₀ hX_fin hX_trans e' e'' hne hz' hz''
  let Y'edge := symmetrizeWeightedRep (Γ ≃g Γ) (K₀.edgeSet.ncard : ℚ) Xedge
  obtain ⟨hY'e_fin, hY'e_inv, hY'e_hit, hY'e_le, _⟩ :=
    symmetrizeWeightedRep_spec (Set.toFinite Wset) hℱ'_inv hℱ'_wt
      (Nat.cast_nonneg _) hM hXedge_fin hXedge_rep
  let Y' : Set (Sym2 V) := Subtype.val '' Y'edge
  have hY'_aut : IsAutInvariantEdges Γ Y' := by
    rw [isAutInvariantEdges_iff_forall_mem]
    refine ⟨fun _ ⟨e, _, heq⟩ ↦ heq ▸ e.2, fun φ _ ⟨e, he, heq⟩ ↦ ?_⟩
    subst heq
    exact ⟨φ • e, (isInvariantSet_iff_forall_mem.mp hY'e_inv) φ e he, rfl⟩
  have hXY'_card : (Xedge ∩ Y'edge).ncard = (X ∩ Y').ncard := by
    have himg : (Subtype.val : Γ.edgeSet → Sym2 V) '' (Xedge ∩ Y'edge) = X ∩ Y' := by
      ext e
      simp only [Set.mem_image, Set.mem_inter_iff, Set.mem_preimage, Xedge, Y', Subtype.exists]
      exact ⟨fun ⟨a, haΓ, ⟨haX, haY'⟩, hae⟩ ↦ ⟨hae ▸ haX, ⟨a, haΓ, haY', hae⟩⟩,
        fun ⟨heX, ⟨a, haΓ, haY', hae⟩⟩ ↦ ⟨a, haΓ, ⟨hae ▸ heX, haY'⟩, hae⟩⟩
    rw [← himg, Set.ncard_image_of_injective _ Subtype.val_injective]
  have hY'_bound : Y'.ncard ≤ (X ∩ Y').ncard * (K.edgeSet.ncard - 1) := by
    rw [Set.ncard_image_of_injective _ Subtype.val_injective, ← hXY'_card, ← hK₀_card]
    exact_mod_cast hY'e_le
  refine ⟨Y', hY'e_fin.image Subtype.val, hY'_aut, hY'_bound, fun S₁ S₂ ⟨e₁⟩ ⟨e₂⟩ ↦ ?_⟩
  by_contra hnot
  rw [not_or, Set.not_disjoint_iff] at hnot
  obtain ⟨hne_verts, hinter⟩ := hnot
  let K' := liftSubgraphDeleteEdges S₁
  let K'' := liftSubgraphDeleteEdges S₂
  obtain ⟨e, heY', he_pos⟩ :=
    (isSupportHittingRepSystem_iff.mp hY'e_hit) (step1PairWeight K' K'')
      ⟨K', K'', ⟨(liftSubgraphIsoCoe S₁).trans e₁⟩, ⟨(liftSubgraphIsoCoe S₂).trans e₂⟩,
        hne_verts, hinter, rfl⟩
  have he_in_del : e.1 ∈ K'.edgeSet ∪ K''.edgeSet := by
    by_contra hnot_mem
    rw [Set.mem_union, not_or] at hnot_mem
    dsimp [step1PairWeight] at he_pos
    split_ifs at he_pos <;> simp_all
  rcases he_in_del with he1 | he2
  · exact ((edgeSet_deleteEdges Y').subset (S₁.edgeSet_subset he1)).2 ⟨e, heY', rfl⟩
  · exact ((edgeSet_deleteEdges Y').subset (S₂.edgeSet_subset he2)).2 ⟨e, heY', rfl⟩

end StepOne

end Papers.arxiv_2306_11883
