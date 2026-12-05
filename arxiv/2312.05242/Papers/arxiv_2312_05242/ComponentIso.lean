module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hiep Trinh, Trevor M. Wilson, "The infinite
   Fibonacci cube and its generalizations", arXiv:2312.05242 (v1),
   https://arxiv.org/abs/2312.05242v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_05242.VertexMap

/-!
# Isomorphisms Between Connected Components of Generalized Fibonacci Cubes

This module completes Section 2 of Hiep Trinh and Trevor M. Wilson, *The infinite Fibonacci cube
and its generalizations* (`arXiv:2312.05242v1`): affine-shift representation of a component
isomorphism `g : Γ_S(s) ≃g Γ_T(t)`, hypergraph-isomorphism reconstruction `S.Iso T`, and the
vanishing of the shift `c` when no vertex is isolated.

## Main declarations

- `map_eq_symmDiff_const`, `map_eq_symmDiff_of_map_eq`: for every `r ∈ Γ_S(s)`,
  `g(r) = f[r] ∆ c` where `c = f[s] ∆ g(s)` (and `c = f[s] ∆ t` under the normalization
  `g(s) = t`).
- `hypergraphIso_of_finite_indep_iff`, `inducedHypergraphIso`: the induced vertex bijection `f` is
  a hypergraph isomorphism `S.Iso T`.
- `nonempty_hypergraphIso_of_componentIso`, `exists_hypergraphIso_mapSet_eq_of_componentIso`,
  `iso_and_mapSet_of_componentIso`: any component isomorphism `Γ_S(s) ≃g Γ_T(t)` forces `S.Iso T`,
  and when `S` (equivalently `S` and `T`) has no isolated vertices, `g(r) = f[r]` for all
  `r ∈ Γ_S(s)`.

## Source correspondence

- Theorem 1 (`main.tex`, lines 51–58, 251–301):
  `nonempty_hypergraphIso_of_componentIso`, `exists_hypergraphIso_mapSet_eq_of_componentIso`,
  `iso_and_mapSet_of_componentIso`.
- Third lemma of Section 2 (`main.tex`, lines 130–155):
  `map_eq_symmDiff_const`, `map_eq_symmDiff_of_map_eq`.
- Fourth lemma of Section 2 (`main.tex`, lines 162–200):
  `hypergraphIso_of_finite_indep_iff`, `inducedHypergraphIso`.

## Formalization Notes

None.
-/

public section

open scoped Hypergraph symmDiff

namespace Papers.arxiv_2312_05242

section AffineRepresentationAndIso

variable {α β : Type*}

/-- Affine-shift representation of a component isomorphism: for every `r ∈ Γ_S(s)`,
`g(r) = f[r] ∆ c` where `f = inducedVertexEquiv` and `c = f[s] ∆ g(s)`. -/
theorem map_eq_symmDiff_const {S : Hypergraph α} {T : Hypergraph β}
    (hS_fin : IsFinitary S) (hS_simp : IsSimple S) (hS_lf : IsLocallyFinite S)
    (hT_fin : IsFinitary T) (hT_simp : IsSimple T) (hT_lf : IsLocallyFinite T)
    {s : IndepSubset S} {t : IndepSubset T}
    (g : ((fibCube S).connectedComponentMk s).toSimpleGraph ≃g
      ((fibCube T).connectedComponentMk t).toSimpleGraph)
    (r : (fibCube S).connectedComponentMk s) :
    let f := inducedVertexEquiv hS_fin hS_simp hS_lf hT_fin hT_simp hT_lf g
    let s₀ : (fibCube S).connectedComponentMk s :=
      ⟨s, SimpleGraph.ConnectedComponent.connectedComponentMk_mem⟩
    let c := Hypergraph.mapSet f s.1 ∆ (g s₀).1.1
    (g r).1.1 = Hypergraph.mapSet f r.1.1 ∆ c := by
  intro f s₀ c
  have hfin : (s.1 ∆ r.1.1).Finite := mem_connectedComponentMk_fibCube_iff.mp r.2
  obtain ⟨n, x, hx0, hxn, hadj, -⟩ := exists_removeAdd_chain hfin
  have hx_mem : ∀ i : Fin (n + 1), x i ∈ (fibCube S).connectedComponentMk s := by
    intro i
    obtain ⟨k, hk⟩ := i
    induction k with
    | zero =>
      have h0 : (⟨0, hk⟩ : Fin (n + 1)) = 0 := rfl
      rw [h0, hx0]
      exact s₀.2
    | succ k ih =>
      have hk' : k < n := Nat.lt_of_succ_lt_succ hk
      have hprev := ih (Nat.lt_trans hk' (Nat.lt_succ_self n))
      exact SimpleGraph.ConnectedComponent.mem_supp_of_adj_mem_supp
        ((fibCube S).connectedComponentMk s) hprev (hadj ⟨k, hk'⟩)
  let xC : Fin (n + 1) → (fibCube S).connectedComponentMk s := fun i ↦ ⟨x i, hx_mem i⟩
  have hind : ∀ k : ℕ, (hk : k ≤ n) →
      (g (xC ⟨k, Nat.lt_succ_of_le hk⟩)).1.1 =
        Hypergraph.mapSet f (x ⟨k, Nat.lt_succ_of_le hk⟩).1 ∆ c := by
    intro k
    induction k with
    | zero =>
      intro hk
      have hxC0 : xC ⟨0, Nat.lt_succ_of_le hk⟩ = s₀ := Subtype.ext hx0
      rw [hxC0]
      change (g s₀).1.1 = Hypergraph.mapSet f (x 0).1 ∆ (Hypergraph.mapSet f s.1 ∆ (g s₀).1.1)
      rw [hx0, symmDiff_symmDiff_cancel_left]
    | succ k ih =>
      intro hk
      have hk_lt : k < n := Nat.lt_of_succ_le hk
      let idx : Fin n := ⟨k, hk_lt⟩
      have hprev : (g (xC idx.castSucc)).1.1 = Hypergraph.mapSet f (x idx.castSucc).1 ∆ c :=
        ih (Nat.le_of_lt hk_lt)
      obtain ⟨v, hv⟩ := fibCube_adj_iff.mp (hadj idx)
      have hvS : v ∈ V(S) := mem_vertexSet_of_symmDiff_eq_singleton hv
      have hstep := symmDiff_map_of_symmDiff_eq_singleton hS_fin hS_simp hS_lf g
        (a := xC idx.castSucc) (b := xC idx.succ) (v := ⟨v, hvS⟩) hv
      have hfv : {(inducedVertexFun hS_fin hS_simp hS_lf g ⟨v, hvS⟩).1} =
          Hypergraph.mapSet f (x idx.castSucc).1 ∆ Hypergraph.mapSet f (x idx.succ).1 := by
        rw [← mapSet_symmDiff f, hv, mapSet_singleton f ⟨v, hvS⟩]
        simp [f]
      calc (g (xC idx.succ)).1.1
          = (g (xC idx.castSucc)).1.1 ∆
              ((g (xC idx.castSucc)).1.1 ∆ (g (xC idx.succ)).1.1) :=
            (symmDiff_symmDiff_cancel_left _ _).symm
        _ = (Hypergraph.mapSet f (x idx.castSucc).1 ∆ c) ∆
              (Hypergraph.mapSet f (x idx.castSucc).1 ∆ Hypergraph.mapSet f (x idx.succ).1) := by
            rw [hstep, hprev, hfv]
        _ = Hypergraph.mapSet f (x idx.succ).1 ∆ c := by
            rw [symmDiff_comm (Hypergraph.mapSet f (x idx.castSucc).1) c, symmDiff_assoc,
              symmDiff_symmDiff_cancel_left, symmDiff_comm]
  have hxCn : xC ⟨n, Nat.lt_succ_self n⟩ = r := Subtype.ext hxn
  have hx_last : x ⟨n, Nat.lt_succ_self n⟩ = r.1 := hxn
  have hres := hind n le_rfl
  rw [hxCn, hx_last] at hres
  exact hres

/-- Normalized affine-shift representation: when `g(s) = t`, every `r ∈ Γ_S(s)` satisfies
`g(r) = f[r] ∆ (f[s] ∆ t)`. -/
theorem map_eq_symmDiff_of_map_eq {S : Hypergraph α} {T : Hypergraph β}
    (hS_fin : IsFinitary S) (hS_simp : IsSimple S) (hS_lf : IsLocallyFinite S)
    (hT_fin : IsFinitary T) (hT_simp : IsSimple T) (hT_lf : IsLocallyFinite T)
    {s : IndepSubset S} {t : IndepSubset T}
    (g : ((fibCube S).connectedComponentMk s).toSimpleGraph ≃g
      ((fibCube T).connectedComponentMk t).toSimpleGraph)
    (hgs : (g ⟨s, SimpleGraph.ConnectedComponent.connectedComponentMk_mem⟩).1 = t)
    (r : (fibCube S).connectedComponentMk s) :
    let f := inducedVertexEquiv hS_fin hS_simp hS_lf hT_fin hT_simp hT_lf g
    (g r).1.1 = Hypergraph.mapSet f r.1.1 ∆ (Hypergraph.mapSet f s.1 ∆ t.1) := by
  simpa [hgs] using map_eq_symmDiff_const hS_fin hS_simp hS_lf hT_fin hT_simp hT_lf g r

/-- Set identity `Y ∆ (X \ Y) = X ∪ Y`. -/
private lemma symmDiff_sdiff_eq_union (X Y : Set β) : Y ∆ (X \ Y) = X ∪ Y := by
  ext z
  simp only [Set.mem_symmDiff, Set.mem_sdiff, Set.mem_union]
  tauto

/-- For every finite independent subset `a ⊆ V(S)`, its image `f[a]` under `inducedVertexEquiv` is
independent in `T`. -/
private lemma isStrongIndep_mapSet_of_finite {S : Hypergraph α} {T : Hypergraph β}
    (hS_fin : IsFinitary S) (hS_simp : IsSimple S) (hS_lf : IsLocallyFinite S)
    (hT_fin : IsFinitary T) (hT_simp : IsSimple T) (hT_lf : IsLocallyFinite T)
    {s : IndepSubset S} {t : IndepSubset T}
    (g : ((fibCube S).connectedComponentMk s).toSimpleGraph ≃g
      ((fibCube T).connectedComponentMk t).toSimpleGraph)
    {a : Set α} (ha_sub : a ⊆ V(S)) (ha_fin : a.Finite) (ha_ind : S.IsStrongIndep a) :
    T.IsStrongIndep
      (Hypergraph.mapSet (inducedVertexEquiv hS_fin hS_simp hS_lf hT_fin hT_simp hT_lf g) a) := by
  let f := inducedVertexEquiv hS_fin hS_simp hS_lf hT_fin hT_simp hT_lf g
  let s₀ : (fibCube S).connectedComponentMk s :=
    ⟨s, SimpleGraph.ConnectedComponent.connectedComponentMk_mem⟩
  let c : Set β := Hypergraph.mapSet f s.1 ∆ (g s₀).1.1
  have hc_sub : c ⊆ V(T) := by
    intro y hy
    rcases hy with ⟨hy1, -⟩ | ⟨hy2, -⟩
    · exact Hypergraph.mapSet_subset_vertexSet f s.1 hy1
    · exact (g s₀).1.2.1 hy2
  let N : Set α := a ∪ ⋃ v ∈ a, S.neighborSet v
  have hN_fin : N.Finite :=
    ha_fin.union
      (ha_fin.biUnion fun v _ ↦ finite_neighborSet_of_finitary_locallyFinite hS_fin hS_lf v)
  let r₀ : Set α := s.1 \ N
  have hr₀_sub_s : r₀ ⊆ s.1 := Set.sdiff_subset
  let a' : Set α := a \ (Hypergraph.mapSet f.symm c ∆ r₀)
  have ha'_sub : a' ⊆ a := Set.sdiff_subset
  have ha'_fin : a'.Finite := ha_fin.subset ha'_sub
  have hr₀_disj_a' : Disjoint r₀ a' := by
    rw [Set.disjoint_left]
    intro x hxr hxa'
    exact hxr.2 (Or.inl (ha'_sub hxa'))
  have hr₀_symm_a' : r₀ ∆ a' = r₀ ∪ a' := hr₀_disj_a'.symmDiff_eq_sup
  have hcomb_sub : r₀ ∆ a' ⊆ V(S) := by
    rw [hr₀_symm_a']
    exact Set.union_subset (hr₀_sub_s.trans s.2.1) (ha'_sub.trans ha_sub)
  have hcomb_ind : S.IsStrongIndep (r₀ ∆ a') := by
    rw [hr₀_symm_a']
    intro e he hesub
    by_cases hmeet : (e ∩ a').Nonempty
    · obtain ⟨u, hue, hua'⟩ := hmeet
      have hua : u ∈ a := ha'_sub hua'
      refine ha_ind e he fun w hwe ↦ ?_
      rcases hesub hwe with hwr₀ | hwa'
      · exfalso
        by_cases hwu : w = u
        · subst hwu
          exact hwr₀.2 (Or.inl hua)
        · have hw_nb : w ∈ S.neighborSet u := ⟨hwu, e, he, hue, hwe⟩
          exact hwr₀.2 (Or.inr (Set.mem_biUnion hua hw_nb))
      · exact ha'_sub hwa'
    · rw [Set.not_nonempty_iff_eq_empty] at hmeet
      refine s.2.2 e he fun w hwe ↦ ?_
      rcases hesub hwe with hwr₀ | hwa'
      · exact hr₀_sub_s hwr₀
      · exfalso
        have : w ∈ (∅ : Set α) := hmeet ▸ ⟨hwe, hwa'⟩
        exact this
  have hcomb_fin : (s.1 ∆ (r₀ ∆ a')).Finite := by
    refine (hN_fin.union ha'_fin).subset ?_
    intro x hx
    rw [hr₀_symm_a'] at hx
    simp only [r₀, Set.mem_symmDiff, Set.mem_union, Set.mem_sdiff] at hx ⊢
    tauto
  let rC : (fibCube S).connectedComponentMk s :=
    ⟨⟨r₀ ∆ a', hcomb_sub, hcomb_ind⟩, mem_connectedComponentMk_fibCube_iff.mpr hcomb_fin⟩
  have hg_ind : T.IsStrongIndep (g rC).1.1 := (g rC).1.2.2
  have hg_eq : (g rC).1.1 = Hypergraph.mapSet f (r₀ ∆ a') ∆ c :=
    map_eq_symmDiff_const hS_fin hS_simp hS_lf hT_fin hT_simp hT_lf g rC
  have hfa' : Hypergraph.mapSet f a' = Hypergraph.mapSet f a \ (c ∆ Hypergraph.mapSet f r₀) := by
    simp only [a']
    rw [mapSet_diff f, mapSet_symmDiff f, Hypergraph.mapSet_mapSet_symm f hc_sub]
  have hcalc : Hypergraph.mapSet f (r₀ ∆ a') ∆ c =
      Hypergraph.mapSet f a ∪ (c ∆ Hypergraph.mapSet f r₀) := by
    rw [mapSet_symmDiff f, hfa']
    calc (Hypergraph.mapSet f r₀ ∆ (Hypergraph.mapSet f a \ (c ∆ Hypergraph.mapSet f r₀))) ∆ c
        = (c ∆ Hypergraph.mapSet f r₀) ∆
            (Hypergraph.mapSet f a \ (c ∆ Hypergraph.mapSet f r₀)) := by
          rw [symmDiff_comm _ c, ← symmDiff_assoc]
      _ = Hypergraph.mapSet f a ∪ (c ∆ Hypergraph.mapSet f r₀) :=
          symmDiff_sdiff_eq_union _ _
  rw [hg_eq, hcalc] at hg_ind
  exact hg_ind.anti Set.subset_union_left

/-- Any bijection `V(S) ≃ V(T)` between finitary, simple hypergraphs that preserves and reflects
independence of finite subsets is a hypergraph isomorphism. -/
def hypergraphIso_of_finite_indep_iff {S : Hypergraph α} {T : Hypergraph β}
    (hS_fin : IsFinitary S) (hS_simp : IsSimple S)
    (hT_fin : IsFinitary T) (hT_simp : IsSimple T)
    (f : V(S) ≃ V(T))
    (hiff : ∀ a : Set α, a ⊆ V(S) → a.Finite →
      (S.IsStrongIndep a ↔ T.IsStrongIndep (Hypergraph.mapSet f a))) :
    S.Iso T := by
  refine Hypergraph.Iso.ofBijectiveEdges f ?_ ?_
  · intro e he
    have he_sub : e ⊆ V(S) := S.subset_vertexSet_of_mem_edgeSet he
    have he_fin : e.Finite := hS_fin.finite_of_mem he
    have hnot_ind_e : ¬ S.IsStrongIndep e := fun h ↦ h e he Set.Subset.rfl
    have hnot_ind_fe : ¬ T.IsStrongIndep (Hypergraph.mapSet f e) :=
      fun h ↦ hnot_ind_e ((hiff e he_sub he_fin).mpr h)
    rw [Hypergraph.isStrongIndep_iff] at hnot_ind_fe
    push Not at hnot_ind_fe
    obtain ⟨e', he', he'_sub⟩ := hnot_ind_fe
    have he'_sub_V : e' ⊆ V(T) := T.subset_vertexSet_of_mem_edgeSet he'
    have hinv_sub_e : Hypergraph.mapSet f.symm e' ⊆ e := by
      have h1 := mapSet_mono f.symm he'_sub
      rwa [Hypergraph.mapSet_symm_mapSet f he_sub] at h1
    have hinv_fin : (Hypergraph.mapSet f.symm e').Finite :=
      (Hypergraph.finite_mapSet_iff f.symm he'_sub_V).mpr (hT_fin.finite_of_mem he')
    have hnot_ind_inv : ¬ S.IsStrongIndep (Hypergraph.mapSet f.symm e') := by
      intro hind
      have hind' := (hiff _ (Hypergraph.mapSet_subset_vertexSet f.symm e') hinv_fin).mp hind
      rw [Hypergraph.mapSet_mapSet_symm f he'_sub_V] at hind'
      exact hind' e' he' Set.Subset.rfl
    rw [Hypergraph.isStrongIndep_iff] at hnot_ind_inv
    push Not at hnot_ind_inv
    obtain ⟨e'', he'', he''_sub⟩ := hnot_ind_inv
    have he''_eq_e : e'' = e := hS_simp.eq_of_subset he'' he (he''_sub.trans hinv_sub_e)
    have hinv_eq_e : Hypergraph.mapSet f.symm e' = e :=
      Set.Subset.antisymm hinv_sub_e (he''_eq_e ▸ he''_sub)
    have hfe_eq : Hypergraph.mapSet f e = e' := by
      rw [← hinv_eq_e, Hypergraph.mapSet_mapSet_symm f he'_sub_V]
    rw [hfe_eq]
    exact he'
  · intro e' he'
    have he'_sub : e' ⊆ V(T) := T.subset_vertexSet_of_mem_edgeSet he'
    have he'_fin : e'.Finite := hT_fin.finite_of_mem he'
    have hinv_sub : Hypergraph.mapSet f.symm e' ⊆ V(S) :=
      Hypergraph.mapSet_subset_vertexSet f.symm e'
    have hinv_fin : (Hypergraph.mapSet f.symm e').Finite :=
      (Hypergraph.finite_mapSet_iff f.symm he'_sub).mpr he'_fin
    have hnot_ind_inv : ¬ S.IsStrongIndep (Hypergraph.mapSet f.symm e') := by
      intro hind
      have hind' := (hiff _ hinv_sub hinv_fin).mp hind
      rw [Hypergraph.mapSet_mapSet_symm f he'_sub] at hind'
      exact hind' e' he' Set.Subset.rfl
    rw [Hypergraph.isStrongIndep_iff] at hnot_ind_inv
    push Not at hnot_ind_inv
    obtain ⟨e, he, he_sub_inv⟩ := hnot_ind_inv
    have he_sub_V : e ⊆ V(S) := S.subset_vertexSet_of_mem_edgeSet he
    have hfe_sub_e' : Hypergraph.mapSet f e ⊆ e' := by
      have h1 := mapSet_mono f he_sub_inv
      rwa [Hypergraph.mapSet_mapSet_symm f he'_sub] at h1
    have hnot_ind_fe : ¬ T.IsStrongIndep (Hypergraph.mapSet f e) := by
      intro hind
      have hind' := (hiff e he_sub_V (hS_fin.finite_of_mem he)).mpr hind
      exact hind' e he Set.Subset.rfl
    rw [Hypergraph.isStrongIndep_iff] at hnot_ind_fe
    push Not at hnot_ind_fe
    obtain ⟨e'', he'', he''_sub⟩ := hnot_ind_fe
    have he''_eq_e' : e'' = e' := hT_simp.eq_of_subset he'' he' (he''_sub.trans hfe_sub_e')
    have hfe_eq_e' : Hypergraph.mapSet f e = e' :=
      Set.Subset.antisymm hfe_sub_e' (he''_eq_e' ▸ he''_sub)
    have hinv_eq_e : Hypergraph.mapSet f.symm e' = e := by
      rw [← hfe_eq_e', Hypergraph.mapSet_symm_mapSet f he_sub_V]
    rw [hinv_eq_e]
    exact he

/-- The induced vertex bijection `inducedVertexEquiv : V(S) ≃ V(T)` is a hypergraph isomorphism
`S.Iso T`. -/
noncomputable def inducedHypergraphIso {S : Hypergraph α} {T : Hypergraph β}
    (hS_fin : IsFinitary S) (hS_simp : IsSimple S) (hS_lf : IsLocallyFinite S)
    (hT_fin : IsFinitary T) (hT_simp : IsSimple T) (hT_lf : IsLocallyFinite T)
    {s : IndepSubset S} {t : IndepSubset T}
    (g : ((fibCube S).connectedComponentMk s).toSimpleGraph ≃g
      ((fibCube T).connectedComponentMk t).toSimpleGraph) :
    S.Iso T :=
  hypergraphIso_of_finite_indep_iff hS_fin hS_simp hT_fin hT_simp
    (inducedVertexEquiv hS_fin hS_simp hS_lf hT_fin hT_simp hT_lf g)
    fun a ha_sub ha_fin ↦ by
      constructor
      · intro ha_ind
        exact isStrongIndep_mapSet_of_finite hS_fin hS_simp hS_lf hT_fin hT_simp hT_lf g
          ha_sub ha_fin ha_ind
      · intro hfa_ind
        let f := inducedVertexEquiv hS_fin hS_simp hS_lf hT_fin hT_simp hT_lf g
        have hfa_sub : Hypergraph.mapSet f a ⊆ V(T) := Hypergraph.mapSet_subset_vertexSet f a
        have hfa_fin : (Hypergraph.mapSet f a).Finite :=
          (Hypergraph.finite_mapSet_iff f ha_sub).mpr ha_fin
        have hback := isStrongIndep_mapSet_of_finite hT_fin hT_simp hT_lf hS_fin hS_simp hS_lf
          g.symm hfa_sub hfa_fin hfa_ind
        rw [← inducedVertexEquiv_symm hS_fin hS_simp hS_lf hT_fin hT_simp hT_lf g,
          Hypergraph.mapSet_symm_mapSet f ha_sub] at hback
        exact hback

/-- The underlying vertex bijection of `inducedHypergraphIso` is `inducedVertexEquiv`. -/
@[simp]
theorem inducedHypergraphIso_toEquiv {S : Hypergraph α} {T : Hypergraph β}
    (hS_fin : IsFinitary S) (hS_simp : IsSimple S) (hS_lf : IsLocallyFinite S)
    (hT_fin : IsFinitary T) (hT_simp : IsSimple T) (hT_lf : IsLocallyFinite T)
    {s : IndepSubset S} {t : IndepSubset T}
    (g : ((fibCube S).connectedComponentMk s).toSimpleGraph ≃g
      ((fibCube T).connectedComponentMk t).toSimpleGraph) :
    (inducedHypergraphIso hS_fin hS_simp hS_lf hT_fin hT_simp hT_lf g).toEquiv =
      inducedVertexEquiv hS_fin hS_simp hS_lf hT_fin hT_simp hT_lf g := by rfl

end AffineRepresentationAndIso

section MainTheorem

variable {α β : Type*}

/-- If `S` and `T` are finitary, simple, locally finite hypergraphs and some connected component
`Γ_S(s)` is isomorphic to some connected component `Γ_T(t)`, then `S` and `T` are isomorphic as
hypergraphs. -/
theorem nonempty_hypergraphIso_of_componentIso {S : Hypergraph α} {T : Hypergraph β}
    (hS_fin : IsFinitary S) (hS_simp : IsSimple S) (hS_lf : IsLocallyFinite S)
    (hT_fin : IsFinitary T) (hT_simp : IsSimple T) (hT_lf : IsLocallyFinite T)
    {s : IndepSubset S} {t : IndepSubset T}
    (g : ((fibCube S).connectedComponentMk s).toSimpleGraph ≃g
      ((fibCube T).connectedComponentMk t).toSimpleGraph) :
    Nonempty (S.Iso T) :=
  ⟨inducedHypergraphIso hS_fin hS_simp hS_lf hT_fin hT_simp hT_lf g⟩

/-- If `S` and `T` are finitary, simple, locally finite hypergraphs, `S` has no isolated vertices
(which automatically implies `T` has no isolated vertices by `hasNoIsolated_iff_of_iso`),
and `g : Γ_S(s) ≃g Γ_T(t)` is a graph isomorphism, then there is a hypergraph isomorphism
`f : S.Iso T` such that `g(r) = f[r]` for every vertex `r ∈ Γ_S(s)`. -/
theorem exists_hypergraphIso_mapSet_eq_of_componentIso {S : Hypergraph α} {T : Hypergraph β}
    (hS_fin : IsFinitary S) (hS_simp : IsSimple S) (hS_lf : IsLocallyFinite S)
    (hT_fin : IsFinitary T) (hT_simp : IsSimple T) (hT_lf : IsLocallyFinite T)
    (hS_noIso : S.HasNoIsolated)
    {s : IndepSubset S} {t : IndepSubset T}
    (g : ((fibCube S).connectedComponentMk s).toSimpleGraph ≃g
      ((fibCube T).connectedComponentMk t).toSimpleGraph) :
    ∃ f : S.Iso T, ∀ r : (fibCube S).connectedComponentMk s, (g r).1.1 = f.mapSet r.1.1 := by
  let f : S.Iso T := inducedHypergraphIso hS_fin hS_simp hS_lf hT_fin hT_simp hT_lf g
  let s₀ : (fibCube S).connectedComponentMk s :=
    ⟨s, SimpleGraph.ConnectedComponent.connectedComponentMk_mem⟩
  let c : Set β := f.mapSet s.1 ∆ (g s₀).1.1
  have hmap : ∀ r : (fibCube S).connectedComponentMk s, (g r).1.1 = f.mapSet r.1.1 ∆ c := by
    intro r
    have h := map_eq_symmDiff_const hS_fin hS_simp hS_lf hT_fin hT_simp hT_lf g r
    simpa only [f, c, Hypergraph.Iso.mapSet_def, inducedHypergraphIso_toEquiv] using h
  have hc_sub : c ⊆ V(T) := by
    intro y hy
    rcases hy with ⟨hy1, -⟩ | ⟨hy2, -⟩
    · exact f.mapSet_subset_vertexSet s.1 hy1
    · exact (g s₀).1.2.1 hy2
  refine ⟨f, fun r ↦ ?_⟩
  suffices hc_empty : c = ∅ by
    rw [hmap r, hc_empty]
    simp
  by_contra hc_ne
  let h : ((fibCube S).connectedComponentMk s).toSimpleGraph ≃g
      ((fibCube S).connectedComponentMk (mapIndepSubset f.symm t)).toSimpleGraph :=
    g.trans (componentIsoOfHypergraphIso f.symm t)
  let b : Set α := f.symm.mapSet c
  have hb_sub : b ⊆ V(S) := f.symm.mapSet_subset_vertexSet c
  have hh_apply : ∀ r : (fibCube S).connectedComponentMk s, (h r).1.1 = r.1.1 ∆ b := by
    intro r
    have h1 : (h r).1.1 = f.symm.mapSet (g r).1.1 := by
      simp only [h, RelIso.trans_apply, componentIsoOfHypergraphIso_apply]
    rw [h1, hmap r, Hypergraph.Iso.mapSet_def, Hypergraph.Iso.symm_toEquiv,
      mapSet_symmDiff f.toEquiv.symm, ← Hypergraph.Iso.symm_toEquiv, ← Hypergraph.Iso.mapSet_def,
      f.symm_mapSet_mapSet r.1.2.1, ← Hypergraph.Iso.mapSet_def]
  have hb_ne : b.Nonempty := by
    obtain ⟨w, hw⟩ := Set.nonempty_iff_ne_empty.mpr hc_ne
    refine ⟨(f.toEquiv.symm ⟨w, hc_sub hw⟩).1, ?_⟩
    exact f.symm.apply_mem_mapSet_iff.mpr hw
  obtain ⟨v, hvb⟩ := hb_ne
  obtain ⟨e, he, hve⟩ := @Hypergraph.HasNoIsolated.exists_mem_edgeSet _ _ hS_noIso _ (hb_sub hvb)
  have he_fin : e.Finite := hS_fin.finite_of_mem he
  let N : Set α := e ∪ ⋃ u ∈ e, S.neighborSet u
  have hN_fin : N.Finite :=
    he_fin.union
      (he_fin.biUnion fun u _ ↦ finite_neighborSet_of_finitary_locallyFinite hS_fin hS_lf u)
  let s' : Set α := s.1 \ N
  have hs'_sub_s : s' ⊆ s.1 := Set.sdiff_subset
  let rSet : Set α := s' ∪ (e \ b)
  have hr_sub : rSet ⊆ V(S) :=
    Set.union_subset (hs'_sub_s.trans s.2.1)
      (Set.sdiff_subset.trans (S.subset_vertexSet_of_mem_edgeSet he))
  have hr_ind : S.IsStrongIndep rSet := by
    intro e' he' he'sub
    by_cases hmeet : (e' ∩ (e \ b)).Nonempty
    · obtain ⟨u, hue', hueb⟩ := hmeet
      have he'_sub_eb : e' ⊆ e \ b := by
        intro w hwe'
        rcases he'sub hwe' with hws' | hweb
        · exfalso
          by_cases hwu : w = u
          · subst hwu
            exact hws'.2 (Or.inl hueb.1)
          · have hw_nb : w ∈ S.neighborSet u := ⟨hwu, e', he', hue', hwe'⟩
            exact hws'.2 (Or.inr (Set.mem_biUnion hueb.1 hw_nb))
        · exact hweb
      have he'_eq_e : e' = e := hS_simp.eq_of_subset he' he (he'_sub_eb.trans Set.sdiff_subset)
      exact (he'_sub_eb (he'_eq_e ▸ hve)).2 hvb
    · rw [Set.not_nonempty_iff_eq_empty] at hmeet
      refine s.2.2 e' he' fun w hwe' ↦ ?_
      rcases he'sub hwe' with hws' | hweb
      · exact hs'_sub_s hws'
      · exfalso
        have : w ∈ (∅ : Set α) := hmeet ▸ ⟨hwe', hweb⟩
        exact this
  have hr_fin : (s.1 ∆ rSet).Finite := by
    refine (hN_fin.union he_fin).subset ?_
    intro x hx
    simp only [rSet, s', Set.mem_symmDiff, Set.mem_union, Set.mem_sdiff] at hx ⊢
    tauto
  let rC : (fibCube S).connectedComponentMk s :=
    ⟨⟨rSet, hr_sub, hr_ind⟩, mem_connectedComponentMk_fibCube_iff.mpr hr_fin⟩
  have hrb_ind : S.IsStrongIndep (rSet ∆ b) := by
    have := (h rC).1.2.2
    rwa [hh_apply rC] at this
  refine hrb_ind e he fun u hue ↦ ?_
  have hu_not_s' : u ∉ s' := fun h ↦ h.2 (Or.inl hue)
  by_cases hub : u ∈ b
  · right
    refine ⟨hub, fun hur ↦ ?_⟩
    rcases hur with hus' | hueb
    · exact hu_not_s' hus'
    · exact hueb.2 hub
  · left
    exact ⟨Or.inr ⟨hue, hub⟩, hub⟩

/-- Combined reconstruction and rigidity theorem for connected components of generalized Fibonacci
cubes: given finitary, simple, locally finite hypergraphs `S` and `T` and an isomorphism
`g : Γ_S(s) ≃g Γ_T(t)` between connected components of their generalized Fibonacci cubes,
1. `S` is isomorphic to `T`, and
2. if `S` has no isolated vertices (equivalently, neither `S` nor `T` has isolated vertices), then
   there exists `f : S.Iso T` such that `g(r) = f[r]` for every `r ∈ Γ_S(s)`. -/
theorem iso_and_mapSet_of_componentIso {S : Hypergraph α} {T : Hypergraph β}
    (hS_fin : IsFinitary S) (hS_simp : IsSimple S) (hS_lf : IsLocallyFinite S)
    (hT_fin : IsFinitary T) (hT_simp : IsSimple T) (hT_lf : IsLocallyFinite T)
    {s : IndepSubset S} {t : IndepSubset T}
    (g : ((fibCube S).connectedComponentMk s).toSimpleGraph ≃g
      ((fibCube T).connectedComponentMk t).toSimpleGraph) :
    Nonempty (S.Iso T) ∧
      (S.HasNoIsolated →
        ∃ f : S.Iso T, ∀ r : (fibCube S).connectedComponentMk s, (g r).1.1 = f.mapSet r.1.1) :=
  ⟨nonempty_hypergraphIso_of_componentIso hS_fin hS_simp hS_lf hT_fin hT_simp hT_lf g,
    fun hS_noIso ↦
      exists_hypergraphIso_mapSet_eq_of_componentIso
        hS_fin hS_simp hS_lf hT_fin hT_simp hT_lf hS_noIso g⟩

end MainTheorem

end Papers.arxiv_2312_05242
