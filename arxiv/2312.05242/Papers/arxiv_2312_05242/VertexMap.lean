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

public import Papers.arxiv_2312_05242.Defs

/-!
# Induced Vertex Bijection from a Fibonacci-Cube Component Isomorphism

This module constructs the vertex bijection `f : V(S) ≃ V(T)` induced by a graph isomorphism
`g : Γ_S(s) ≃g Γ_T(t)` between connected components of the generalized Fibonacci cubes of
finitary, simple, locally finite hypergraphs `S` and `T`, following Section 2 of Hiep Trinh and
Trevor M. Wilson, *The infinite Fibonacci cube and its generalizations* (`arXiv:2312.05242v1`).

## Main declarations

- `xVertexSet`, `xVertex`, `yVertex`: for a vertex `v ∈ V(S)` in a finitary, simple, locally
  finite hypergraph `S`, the adjacent vertices `x_s(v)` and `y_s(v) = x_s(v) ∪ {v}` in `Γ_S(s)`.
- `inducedVertexFun`, `symmDiff_map_xVertex_yVertex`: the map `f : V(S) → V(T)` determined by
  `g(x_s(v)) ∆ g(y_s(v)) = {f(v)}`.
- `symmDiff_map_of_symmDiff_eq_singleton`: edge-label consistency across the entire component
  `Γ_S(s)`: if `a ∆ b = {v}`, then `g(a) ∆ g(b) = {f(v)}`.
- `injective_inducedVertexFun`, `surjective_inducedVertexFun`, `bijective_inducedVertexFun`,
  `inducedVertexEquiv`, `inducedVertexEquiv_symm`: bijectivity of `f : V(S) → V(T)` and
  functoriality under inversion `g.symm`.

## Source correspondence

- Construction of `x_s(v)`, `y_s(v)`, and `f` (`main.tex`,
  lines 65–68): `xVertexSet`, `xVertex`, `yVertex`, `inducedVertexFun`,
  `symmDiff_map_xVertex_yVertex`.
- First lemma of Section 2 (`main.tex`, lines 73–105):
  `symmDiff_map_of_symmDiff_eq_singleton`.
- Second lemma of Section 2 (`main.tex`, lines 112–127):
  `injective_inducedVertexFun`, `surjective_inducedVertexFun`, `bijective_inducedVertexFun`,
  `inducedVertexEquiv`.

## Formalization Notes

None.
-/

public section

open scoped Hypergraph symmDiff

namespace Papers.arxiv_2312_05242

section NeighborRemoval

variable {α : Type*}

/-- The vertex set `x_s(v)` obtained by removing `v` and all neighbors of `v` from `s`. -/
def xVertexSet (S : Hypergraph α) (s : IndepSubset S) (v : V(S)) : Set α :=
  s.1 \ insert v.1 (S.neighborSet v.1)

/-- Definitional unfolding of `xVertexSet`. -/
lemma xVertexSet_def (S : Hypergraph α) (s : IndepSubset S) (v : V(S)) :
    xVertexSet S s v = s.1 \ insert v.1 (S.neighborSet v.1) := by rfl

/-- `x_s(v)` is contained in `s`. -/
theorem xVertexSet_subset (S : Hypergraph α) (s : IndepSubset S) (v : V(S)) :
    xVertexSet S s v ⊆ s.1 :=
  Set.sdiff_subset

/-- `v` does not belong to `x_s(v)`. -/
theorem notMem_xVertexSet (S : Hypergraph α) (s : IndepSubset S) (v : V(S)) :
    v.1 ∉ xVertexSet S s v := by
  simp [xVertexSet_def]

/-- No tail of `v` is contained in `x_s(v)` when `S` is simple. -/
theorem not_subset_xVertexSet_of_isTail {S : Hypergraph α} (hS_simp : IsSimple S)
    (s : IndepSubset S) (v : V(S)) {A : Set α} (hA : IsTail S v.1 A) :
    ¬ A ⊆ xVertexSet S s v := by
  intro hsub
  obtain ⟨w, hwA⟩ := hA.nonempty hS_simp
  have hw_nb : w ∈ S.neighborSet v.1 := hA.subset_neighborSet hwA
  exact (hsub hwA).2 (Set.mem_insert_of_mem v.1 hw_nb)

/-- `x_s(v)` as a vertex of the connected component `Γ_S(s)` for a finitary, locally finite
hypergraph `S`. -/
def xVertex {S : Hypergraph α} (hS_fin : IsFinitary S) (hS_lf : IsLocallyFinite S)
    (s : IndepSubset S) (v : V(S)) : (fibCube S).connectedComponentMk s :=
  ⟨⟨xVertexSet S s v,
      (xVertexSet_subset S s v).trans s.2.1,
      s.2.2.anti (xVertexSet_subset S s v)⟩, by
    rw [mem_connectedComponentMk_fibCube_iff]
    have hfin : (insert v.1 (S.neighborSet v.1)).Finite :=
      (finite_neighborSet_of_finitary_locallyFinite hS_fin hS_lf v.1).insert v.1
    refine hfin.subset ?_
    intro w hw
    simp only [xVertexSet_def, Set.mem_symmDiff, Set.mem_sdiff] at hw
    by_contra hnot
    rcases hw with ⟨hws, hns⟩ | ⟨⟨hws, _⟩, hns⟩
    · exact hns ⟨hws, hnot⟩
    · exact hns hws⟩

/-- Underlying set of `xVertex`. -/
@[simp]
theorem xVertex_val {S : Hypergraph α} (hS_fin : IsFinitary S) (hS_lf : IsLocallyFinite S)
    (s : IndepSubset S) (v : V(S)) :
    (xVertex hS_fin hS_lf s v).1.1 = xVertexSet S s v := by rfl

/-- `y_s(v) = x_s(v) ∪ {v}` as a vertex of the connected component `Γ_S(s)` for a finitary,
simple, locally finite hypergraph `S`. -/
def yVertex {S : Hypergraph α} (hS_fin : IsFinitary S) (hS_simp : IsSimple S)
    (hS_lf : IsLocallyFinite S) (s : IndepSubset S) (v : V(S)) :
    (fibCube S).connectedComponentMk s :=
  ⟨⟨insert v.1 (xVertexSet S s v),
      Set.insert_subset v.2 ((xVertexSet_subset S s v).trans s.2.1),
      isStrongIndep_insert_of_no_tail (s.2.2.anti (xVertexSet_subset S s v))
        (fun _ hA ↦ not_subset_xVertexSet_of_isTail hS_simp s v hA)⟩, by
    have hadj : (fibCube S).Adj (xVertex hS_fin hS_lf s v).1
        ⟨insert v.1 (xVertexSet S s v),
          Set.insert_subset v.2 ((xVertexSet_subset S s v).trans s.2.1),
          isStrongIndep_insert_of_no_tail (s.2.2.anti (xVertexSet_subset S s v))
            (fun _ hA ↦ not_subset_xVertexSet_of_isTail hS_simp s v hA)⟩ :=
      fibCube_adj_iff.mpr ⟨v.1, symmDiff_insert_of_notMem (notMem_xVertexSet S s v)⟩
    exact SimpleGraph.ConnectedComponent.mem_supp_of_adj_mem_supp
      ((fibCube S).connectedComponentMk s) (xVertex hS_fin hS_lf s v).2 hadj⟩

/-- Underlying set of `yVertex`. -/
@[simp]
theorem yVertex_val {S : Hypergraph α} (hS_fin : IsFinitary S) (hS_simp : IsSimple S)
    (hS_lf : IsLocallyFinite S) (s : IndepSubset S) (v : V(S)) :
    (yVertex hS_fin hS_simp hS_lf s v).1.1 = insert v.1 (xVertexSet S s v) := by rfl

/-- The symmetric difference of `x_s(v)` and `y_s(v)` is `{v}`. -/
theorem symmDiff_xVertex_yVertex {S : Hypergraph α} (hS_fin : IsFinitary S) (hS_simp : IsSimple S)
    (hS_lf : IsLocallyFinite S) (s : IndepSubset S) (v : V(S)) :
    (xVertex hS_fin hS_lf s v).1.1 ∆ (yVertex hS_fin hS_simp hS_lf s v).1.1 = {v.1} :=
  symmDiff_insert_of_notMem (notMem_xVertexSet S s v)

/-- `x_s(v)` and `y_s(v)` are adjacent in `Γ_S(s)`. -/
theorem adj_xVertex_yVertex {S : Hypergraph α} (hS_fin : IsFinitary S) (hS_simp : IsSimple S)
    (hS_lf : IsLocallyFinite S) (s : IndepSubset S) (v : V(S)) :
    ((fibCube S).connectedComponentMk s).toSimpleGraph.Adj
      (xVertex hS_fin hS_lf s v) (yVertex hS_fin hS_simp hS_lf s v) :=
  fibCube_adj_iff.mpr ⟨v.1, symmDiff_xVertex_yVertex hS_fin hS_simp hS_lf s v⟩

end NeighborRemoval

section InducedVertexBijection

variable {α β : Type*}

/-- Elementary 4-cycle identity for symmetric differences of sets: if `A ≠ C`, `B ≠ D`, and
consecutive sets around the 4-cycle `A - B - C - D - A` differ by singletons `{w}`, `{p}`, `{q}`,
`{r}`, then opposite edges agree: `q = w` and `p = r`. -/
private lemma symmDiff_four_cycle {A B C D : Set β} {w p q r : β}
    (hAC : A ≠ C) (hBD : B ≠ D)
    (hAB : A ∆ B = {w}) (hBC : B ∆ C = {p}) (hCD : C ∆ D = {q}) (hDA : D ∆ A = {r}) :
    q = w ∧ p = r := by
  have hpw : p ≠ w := by
    intro h
    apply hAC
    have h1 : A ∆ (A ∆ B) = B := symmDiff_symmDiff_cancel_left A B
    have h2 : B ∆ (B ∆ C) = C := symmDiff_symmDiff_cancel_left B C
    rw [hAB] at h1
    rw [hBC, h] at h2
    calc A = A ∆ {w} ∆ {w} := by rw [symmDiff_symmDiff_cancel_right]
      _ = B ∆ {w} := by rw [h1]
      _ = C := h2
  have hrw : r ≠ w := by
    intro h
    apply hBD
    have h1 : B ∆ (A ∆ B) = A := by rw [symmDiff_comm A B]; exact symmDiff_symmDiff_cancel_left B A
    have h2 : (D ∆ A) ∆ A = D := symmDiff_symmDiff_cancel_right A D
    rw [hAB] at h1
    rw [hDA, h] at h2
    calc B = (B ∆ {w}) ∆ {w} := by rw [symmDiff_symmDiff_cancel_right]
      _ = A ∆ {w} := by rw [h1]
      _ = {w} ∆ A := symmDiff_comm A {w}
      _ = D := h2
  have hqw : q = w := by
    have hwAB : w ∈ A ∆ B := by rw [hAB]; exact Set.mem_singleton w
    have hwBC : w ∉ B ∆ C := by rw [hBC]; exact fun h ↦ hpw (Set.mem_singleton_iff.mp h).symm
    have hwDA : w ∉ D ∆ A := by rw [hDA]; exact fun h ↦ hrw (Set.mem_singleton_iff.mp h).symm
    have hwCD : w ∈ C ∆ D := by
      simp only [Set.mem_symmDiff] at hwAB hwBC hwDA ⊢
      tauto
    rw [hCD] at hwCD
    exact (Set.mem_singleton_iff.mp hwCD).symm
  refine ⟨hqw, ?_⟩
  have hpBC : p ∈ B ∆ C := by rw [hBC]; exact Set.mem_singleton p
  have hpAB : p ∉ A ∆ B := by rw [hAB]; exact fun h ↦ hpw (Set.mem_singleton_iff.mp h)
  have hpCD : p ∉ C ∆ D := by rw [hCD, hqw]; exact fun h ↦ hpw (Set.mem_singleton_iff.mp h)
  have hpDA : p ∈ D ∆ A := by
    simp only [Set.mem_symmDiff] at hpBC hpAB hpCD ⊢
    tauto
  rw [hDA] at hpDA
  exact Set.mem_singleton_iff.mp hpDA

/-- The vertex map `f : V(S) → V(T)` induced by a component isomorphism
`g : Γ_S(s) ≃g Γ_T(t)`, defined by `g(x_s(v)) ∆ g(y_s(v)) = {f(v)}`. -/
noncomputable def inducedVertexFun {S : Hypergraph α} {T : Hypergraph β}
    (hS_fin : IsFinitary S) (hS_simp : IsSimple S) (hS_lf : IsLocallyFinite S)
    {s : IndepSubset S} {t : IndepSubset T}
    (g : ((fibCube S).connectedComponentMk s).toSimpleGraph ≃g
      ((fibCube T).connectedComponentMk t).toSimpleGraph)
    (v : V(S)) : V(T) :=
  let hadj : ∃ w : β,
      (g (xVertex hS_fin hS_lf s v)).1.1 ∆ (g (yVertex hS_fin hS_simp hS_lf s v)).1.1 = {w} :=
    fibCube_adj_iff.mp (g.map_rel_iff.mpr (adj_xVertex_yVertex hS_fin hS_simp hS_lf s v))
  ⟨Classical.choose hadj, mem_vertexSet_of_symmDiff_eq_singleton (Classical.choose_spec hadj)⟩

/-- Defining property of `inducedVertexFun`: `g(x_s(v)) ∆ g(y_s(v)) = {f(v)}`. -/
theorem symmDiff_map_xVertex_yVertex {S : Hypergraph α} {T : Hypergraph β}
    (hS_fin : IsFinitary S) (hS_simp : IsSimple S) (hS_lf : IsLocallyFinite S)
    {s : IndepSubset S} {t : IndepSubset T}
    (g : ((fibCube S).connectedComponentMk s).toSimpleGraph ≃g
      ((fibCube T).connectedComponentMk t).toSimpleGraph)
    (v : V(S)) :
    (g (xVertex hS_fin hS_lf s v)).1.1 ∆ (g (yVertex hS_fin hS_simp hS_lf s v)).1.1 =
      {(inducedVertexFun hS_fin hS_simp hS_lf g v).1} := by
  exact Classical.choose_spec
    (fibCube_adj_iff.mp (g.map_rel_iff.mpr (adj_xVertex_yVertex hS_fin hS_simp hS_lf s v)))

/-- Auxiliary oriented edge-label consistency when `v ∉ a` and `b = a ∪ {v}`. -/
private lemma symmDiff_map_of_insert {S : Hypergraph α} {T : Hypergraph β}
    (hS_fin : IsFinitary S) (hS_simp : IsSimple S) (hS_lf : IsLocallyFinite S)
    {s : IndepSubset S} {t : IndepSubset T}
    (g : ((fibCube S).connectedComponentMk s).toSimpleGraph ≃g
      ((fibCube T).connectedComponentMk t).toSimpleGraph)
    {a b : (fibCube S).connectedComponentMk s} {v : V(S)}
    (hv : v.1 ∉ a.1.1) (hb : b.1.1 = insert v.1 a.1.1) :
    (g a).1.1 ∆ (g b).1.1 = {(inducedVertexFun hS_fin hS_simp hS_lf g v).1} := by
  let x₀ := xVertex hS_fin hS_lf s v
  have hfin_xa : (x₀.1.1 ∆ a.1.1).Finite := by
    have h1 := mem_connectedComponentMk_fibCube_iff.mp x₀.2
    have h2 := mem_connectedComponentMk_fibCube_iff.mp a.2
    refine (h1.union h2).subset ?_
    intro z hz
    simp only [Set.mem_union, Set.mem_symmDiff] at hz ⊢
    tauto
  obtain ⟨n, x, hx0, hxn, hadj, hinc⟩ := exists_removeAdd_chain hfin_xa
  have hx_mem : ∀ i : Fin (n + 1), x i ∈ (fibCube S).connectedComponentMk s := by
    intro i
    obtain ⟨k, hk⟩ := i
    induction k with
    | zero =>
      have h0 : (⟨0, hk⟩ : Fin (n + 1)) = 0 := rfl
      rw [h0, hx0]
      exact x₀.2
    | succ k ih =>
      have hk' : k < n := Nat.lt_of_succ_lt_succ hk
      have hprev := ih (Nat.lt_trans hk' (Nat.lt_succ_self n))
      exact SimpleGraph.ConnectedComponent.mem_supp_of_adj_mem_supp
        ((fibCube S).connectedComponentMk s) hprev (hadj ⟨k, hk'⟩)
  have hx_notMem_v : ∀ i : Fin (n + 1), v.1 ∉ (x i).1 := by
    intro i hvi
    rcases hinc i with hsub | hsub
    · exact notMem_xVertexSet S s v (hsub hvi)
    · exact hv (hsub hvi)
  have hx_no_tail : ∀ i : Fin (n + 1), ∀ A, IsTail S v.1 A → ¬ A ⊆ (x i).1 := by
    intro i A hA hsub
    rcases hinc i with hsub' | hsub'
    · exact not_subset_xVertexSet_of_isTail hS_simp s v hA (hsub.trans hsub')
    · have hb_ind : S.IsStrongIndep (insert v.1 a.1.1) := hb ▸ b.1.2.2
      exact not_subset_of_isTail_of_isStrongIndep_insert hb_ind hA (hsub.trans hsub')
  let xC : Fin (n + 1) → (fibCube S).connectedComponentMk s := fun i ↦ ⟨x i, hx_mem i⟩
  let ySet : Fin (n + 1) → IndepSubset S := fun i ↦
    ⟨insert v.1 (x i).1,
      Set.insert_subset v.2 (x i).2.1,
      isStrongIndep_insert_of_no_tail (x i).2.2 (hx_no_tail i)⟩
  have hxy_symm : ∀ i : Fin (n + 1), (x i).1 ∆ (ySet i).1 = {v.1} :=
    fun i ↦ symmDiff_insert_of_notMem (hx_notMem_v i)
  have hy_mem : ∀ i : Fin (n + 1), ySet i ∈ (fibCube S).connectedComponentMk s := fun i ↦
    SimpleGraph.ConnectedComponent.mem_supp_of_adj_mem_supp
      ((fibCube S).connectedComponentMk s) (hx_mem i) (fibCube_adj_iff.mpr ⟨v.1, hxy_symm i⟩)
  let yC : Fin (n + 1) → (fibCube S).connectedComponentMk s := fun i ↦ ⟨ySet i, hy_mem i⟩
  have hy_adj : ∀ i : Fin n,
      ((fibCube S).connectedComponentMk s).toSimpleGraph.Adj (yC i.castSucc) (yC i.succ) := by
    intro i
    obtain ⟨u, hu⟩ := fibCube_adj_iff.mp (hadj i)
    refine fibCube_adj_iff.mpr ⟨u, ?_⟩
    change (ySet i.castSucc).1 ∆ (ySet i.succ).1 = {u}
    have hv1 := hx_notMem_v i.castSucc
    have hv2 := hx_notMem_v i.succ
    have heq : (ySet i.castSucc).1 ∆ (ySet i.succ).1 = (x i.castSucc).1 ∆ (x i.succ).1 := by
      ext z
      simp only [ySet, Set.mem_symmDiff, Set.mem_insert_iff]
      by_cases hzv : z = v.1
      · subst hzv; simp [hv1, hv2]
      · simp [hzv]
    rw [heq, hu]
  have hind : ∀ k : ℕ, (hk : k ≤ n) →
      (g (xC ⟨k, Nat.lt_succ_of_le hk⟩)).1.1 ∆ (g (yC ⟨k, Nat.lt_succ_of_le hk⟩)).1.1 =
        {(inducedVertexFun hS_fin hS_simp hS_lf g v).1} := by
    intro k
    induction k with
    | zero =>
      intro hk
      have hxC0 : xC ⟨0, Nat.lt_succ_of_le hk⟩ = xVertex hS_fin hS_lf s v :=
        Subtype.ext hx0
      have hyC0 : yC ⟨0, Nat.lt_succ_of_le hk⟩ = yVertex hS_fin hS_simp hS_lf s v := by
        apply Subtype.ext
        apply Subtype.ext
        change insert v.1 (x 0).1 = insert v.1 (xVertexSet S s v)
        rw [hx0]
        rfl
      rw [hxC0, hyC0]
      exact symmDiff_map_xVertex_yVertex hS_fin hS_simp hS_lf g v
    | succ k ih =>
      intro hk
      have hk_lt : k < n := Nat.lt_of_succ_le hk
      let idx : Fin n := ⟨k, hk_lt⟩
      have hAB := ih (Nat.le_of_lt hk_lt)
      obtain ⟨p, hBC⟩ := fibCube_adj_iff.mp (g.map_rel_iff.mpr (hy_adj idx))
      obtain ⟨q, hCD⟩ := fibCube_adj_iff.mp (g.map_rel_iff.mpr
        (show ((fibCube S).connectedComponentMk s).toSimpleGraph.Adj (yC idx.succ) (xC idx.succ)
          from fibCube_adj_iff.mpr ⟨v.1, by rw [symmDiff_comm]; exact hxy_symm idx.succ⟩))
      obtain ⟨r, hDA⟩ := fibCube_adj_iff.mp (g.map_rel_iff.mpr
        (show ((fibCube S).connectedComponentMk s).toSimpleGraph.Adj (xC idx.succ) (xC idx.castSucc)
          from (hadj idx).symm))
      have hAC : (g (xC idx.castSucc)).1.1 ≠ (g (yC idx.succ)).1.1 := by
        intro heq
        have hEqC : xC idx.castSucc = yC idx.succ := g.injective (Subtype.ext (Subtype.ext heq))
        have hv_in : v.1 ∈ (x idx.castSucc).1 := by
          have := congrArg (fun z : (fibCube S).connectedComponentMk s ↦ z.1.1) hEqC
          change (x idx.castSucc).1 = insert v.1 (x idx.succ).1 at this
          rw [this]
          exact Set.mem_insert v.1 _
        exact hx_notMem_v idx.castSucc hv_in
      have hBD : (g (yC idx.castSucc)).1.1 ≠ (g (xC idx.succ)).1.1 := by
        intro heq
        have hEqC : yC idx.castSucc = xC idx.succ := g.injective (Subtype.ext (Subtype.ext heq))
        have hv_in : v.1 ∈ (x idx.succ).1 := by
          have := congrArg (fun z : (fibCube S).connectedComponentMk s ↦ z.1.1) hEqC
          change insert v.1 (x idx.castSucc).1 = (x idx.succ).1 at this
          rw [← this]
          exact Set.mem_insert v.1 _
        exact hx_notMem_v idx.succ hv_in
      have hqw := (symmDiff_four_cycle hAC hBD hAB hBC hCD hDA).1
      have hCD' : (g (yC ⟨k + 1, Nat.lt_succ_of_le hk⟩)).1.1 ∆
          (g (xC ⟨k + 1, Nat.lt_succ_of_le hk⟩)).1.1 = {q} := hCD
      rw [symmDiff_comm, hCD', hqw]
  have hxCn : xC ⟨n, Nat.lt_succ_self n⟩ = a := Subtype.ext hxn
  have hyCn : yC ⟨n, Nat.lt_succ_self n⟩ = b := by
    apply Subtype.ext
    apply Subtype.ext
    change insert v.1 (x (Fin.last n)).1 = b.1.1
    rw [hxn, hb]
  simpa [hxCn, hyCn] using hind n le_rfl

/-- Edge-label consistency across `Γ_S(s)`: for all `a, b ∈ Γ_S(s)` with `a ∆ b = {v}`,
the images satisfy `g(a) ∆ g(b) = {f(v)}`, where `f = inducedVertexFun`. -/
theorem symmDiff_map_of_symmDiff_eq_singleton {S : Hypergraph α} {T : Hypergraph β}
    (hS_fin : IsFinitary S) (hS_simp : IsSimple S) (hS_lf : IsLocallyFinite S)
    {s : IndepSubset S} {t : IndepSubset T}
    (g : ((fibCube S).connectedComponentMk s).toSimpleGraph ≃g
      ((fibCube T).connectedComponentMk t).toSimpleGraph)
    {a b : (fibCube S).connectedComponentMk s} {v : V(S)}
    (hab : a.1.1 ∆ b.1.1 = {v.1}) :
    (g a).1.1 ∆ (g b).1.1 = {(inducedVertexFun hS_fin hS_simp hS_lf g v).1} := by
  rcases symmDiff_eq_singleton_cases hab with ⟨hv, hb⟩ | ⟨hv, ha⟩
  · exact symmDiff_map_of_insert hS_fin hS_simp hS_lf g hv hb
  · rw [symmDiff_comm]
    exact symmDiff_map_of_insert hS_fin hS_simp hS_lf g hv ha

/-- Injectivity of the induced vertex map `inducedVertexFun : V(S) → V(T)`. -/
theorem injective_inducedVertexFun {S : Hypergraph α} {T : Hypergraph β}
    (hS_fin : IsFinitary S) (hS_simp : IsSimple S) (hS_lf : IsLocallyFinite S)
    {s : IndepSubset S} {t : IndepSubset T}
    (g : ((fibCube S).connectedComponentMk s).toSimpleGraph ≃g
      ((fibCube T).connectedComponentMk t).toSimpleGraph) :
    Function.Injective (inducedVertexFun hS_fin hS_simp hS_lf g) := by
  intro v v' heq
  let x₂Set : Set α := xVertexSet S s v ∩ xVertexSet S s v'
  have hx₂_sub_v : x₂Set ⊆ xVertexSet S s v := Set.inter_subset_left
  have hx₂_sub_v' : x₂Set ⊆ xVertexSet S s v' := Set.inter_subset_right
  have hx₂_sub_s : x₂Set ⊆ s.1 := hx₂_sub_v.trans (xVertexSet_subset S s v)
  have hx₂_fin : (s.1 ∆ x₂Set).Finite := by
    have h1 := mem_connectedComponentMk_fibCube_iff.mp (xVertex hS_fin hS_lf s v).2
    have h2 := mem_connectedComponentMk_fibCube_iff.mp (xVertex hS_fin hS_lf s v').2
    refine (h1.union h2).subset ?_
    intro w hw
    simp only [x₂Set, xVertex_val, Set.mem_union, Set.mem_symmDiff, Set.mem_inter_iff] at hw ⊢
    have hv_sub := xVertexSet_subset S s v
    by_cases hws : w ∈ s.1
    · by_cases hwv : w ∈ xVertexSet S s v
      · right; left
        exact ⟨hws, fun hwv' ↦ hw.elim (fun h ↦ h.2 ⟨hwv, hwv'⟩) (fun h ↦ h.2 hws)⟩
      · left; left; exact ⟨hws, hwv⟩
    · exfalso
      rcases hw with ⟨h, -⟩ | ⟨h, -⟩
      · exact hws h
      · exact hws (hv_sub h.1)
  let x₂ : (fibCube S).connectedComponentMk s :=
    ⟨⟨x₂Set, hx₂_sub_s.trans s.2.1, s.2.2.anti hx₂_sub_s⟩,
      mem_connectedComponentMk_fibCube_iff.mpr hx₂_fin⟩
  have hv_notMem : v.1 ∉ x₂Set := fun h ↦ notMem_xVertexSet S s v h.1
  have hv'_notMem : v'.1 ∉ x₂Set := fun h ↦ notMem_xVertexSet S s v' h.2
  have hins_v_ind : S.IsStrongIndep (insert v.1 x₂Set) :=
    isStrongIndep_insert_of_no_tail (s.2.2.anti hx₂_sub_s)
      (fun _ hA hsub ↦ not_subset_xVertexSet_of_isTail hS_simp s v hA (hsub.trans hx₂_sub_v))
  have hins_v'_ind : S.IsStrongIndep (insert v'.1 x₂Set) :=
    isStrongIndep_insert_of_no_tail (s.2.2.anti hx₂_sub_s)
      (fun _ hA hsub ↦ not_subset_xVertexSet_of_isTail hS_simp s v' hA (hsub.trans hx₂_sub_v'))
  let insV : (fibCube S).connectedComponentMk s :=
    ⟨⟨insert v.1 x₂Set, Set.insert_subset v.2 (hx₂_sub_s.trans s.2.1), hins_v_ind⟩,
      SimpleGraph.ConnectedComponent.mem_supp_of_adj_mem_supp
        ((fibCube S).connectedComponentMk s) x₂.2
        (fibCube_adj_iff.mpr ⟨v.1, symmDiff_insert_of_notMem hv_notMem⟩)⟩
  let insV' : (fibCube S).connectedComponentMk s :=
    ⟨⟨insert v'.1 x₂Set, Set.insert_subset v'.2 (hx₂_sub_s.trans s.2.1), hins_v'_ind⟩,
      SimpleGraph.ConnectedComponent.mem_supp_of_adj_mem_supp
        ((fibCube S).connectedComponentMk s) x₂.2
        (fibCube_adj_iff.mpr ⟨v'.1, symmDiff_insert_of_notMem hv'_notMem⟩)⟩
  have h1 := symmDiff_map_of_symmDiff_eq_singleton hS_fin hS_simp hS_lf g
    (a := x₂) (b := insV) (v := v) (symmDiff_insert_of_notMem hv_notMem)
  have h2 := symmDiff_map_of_symmDiff_eq_singleton hS_fin hS_simp hS_lf g
    (a := x₂) (b := insV') (v := v') (symmDiff_insert_of_notMem hv'_notMem)
  have hg_eq : (g insV).1.1 = (g insV').1.1 := by
    calc (g insV).1.1
        = (g x₂).1.1 ∆ ((g x₂).1.1 ∆ (g insV).1.1) := (symmDiff_symmDiff_cancel_left _ _).symm
      _ = (g x₂).1.1 ∆ {(inducedVertexFun hS_fin hS_simp hS_lf g v).1} := by rw [h1]
      _ = (g x₂).1.1 ∆ {(inducedVertexFun hS_fin hS_simp hS_lf g v').1} := by rw [heq]
      _ = (g x₂).1.1 ∆ ((g x₂).1.1 ∆ (g insV').1.1) := by rw [h2]
      _ = (g insV').1.1 := symmDiff_symmDiff_cancel_left _ _
  have hins_eq : insV = insV' := g.injective (Subtype.ext (Subtype.ext hg_eq))
  have hset_eq : insert v.1 x₂Set = insert v'.1 x₂Set :=
    congrArg (fun z : (fibCube S).connectedComponentMk s ↦ z.1.1) hins_eq
  have hv_in : v.1 ∈ insert v'.1 x₂Set := hset_eq ▸ Set.mem_insert v.1 x₂Set
  rcases Set.mem_insert_iff.mp hv_in with hvv' | hcontra
  · exact Subtype.ext hvv'
  · exact (hv_notMem hcontra).elim

/-- Surjectivity of `inducedVertexFun : V(S) → V(T)` when `T` is finitary, simple, and locally
finite. -/
theorem surjective_inducedVertexFun {S : Hypergraph α} {T : Hypergraph β}
    (hS_fin : IsFinitary S) (hS_simp : IsSimple S) (hS_lf : IsLocallyFinite S)
    (hT_fin : IsFinitary T) (hT_simp : IsSimple T) (hT_lf : IsLocallyFinite T)
    {s : IndepSubset S} {t : IndepSubset T}
    (g : ((fibCube S).connectedComponentMk s).toSimpleGraph ≃g
      ((fibCube T).connectedComponentMk t).toSimpleGraph) :
    Function.Surjective (inducedVertexFun hS_fin hS_simp hS_lf g) := by
  intro w
  let xt := xVertex hT_fin hT_lf t w
  let yt := yVertex hT_fin hT_simp hT_lf t w
  let a := g.symm xt
  let b := g.symm yt
  have hab_adj : ((fibCube S).connectedComponentMk s).toSimpleGraph.Adj a b :=
    g.symm.map_rel_iff.mpr (adj_xVertex_yVertex hT_fin hT_simp hT_lf t w)
  obtain ⟨v, hv⟩ := fibCube_adj_iff.mp hab_adj
  have hvS : v ∈ V(S) := mem_vertexSet_of_symmDiff_eq_singleton hv
  refine ⟨⟨v, hvS⟩, ?_⟩
  have hmap := symmDiff_map_of_symmDiff_eq_singleton hS_fin hS_simp hS_lf g
    (a := a) (b := b) (v := ⟨v, hvS⟩) hv
  have hga : g a = xt := g.apply_symm_apply xt
  have hgb : g b = yt := g.apply_symm_apply yt
  rw [hga, hgb, symmDiff_xVertex_yVertex hT_fin hT_simp hT_lf t w] at hmap
  exact Subtype.ext (Set.singleton_eq_singleton_iff.mp hmap.symm)

/-- Bijectivity of `inducedVertexFun : V(S) → V(T)` for finitary, simple, locally finite
hypergraphs `S` and `T`. -/
theorem bijective_inducedVertexFun {S : Hypergraph α} {T : Hypergraph β}
    (hS_fin : IsFinitary S) (hS_simp : IsSimple S) (hS_lf : IsLocallyFinite S)
    (hT_fin : IsFinitary T) (hT_simp : IsSimple T) (hT_lf : IsLocallyFinite T)
    {s : IndepSubset S} {t : IndepSubset T}
    (g : ((fibCube S).connectedComponentMk s).toSimpleGraph ≃g
      ((fibCube T).connectedComponentMk t).toSimpleGraph) :
    Function.Bijective (inducedVertexFun hS_fin hS_simp hS_lf g) :=
  ⟨injective_inducedVertexFun hS_fin hS_simp hS_lf g,
    surjective_inducedVertexFun hS_fin hS_simp hS_lf hT_fin hT_simp hT_lf g⟩

/-- The induced vertex bijection `V(S) ≃ V(T)` associated to a component isomorphism
`g : Γ_S(s) ≃g Γ_T(t)`. -/
noncomputable def inducedVertexEquiv {S : Hypergraph α} {T : Hypergraph β}
    (hS_fin : IsFinitary S) (hS_simp : IsSimple S) (hS_lf : IsLocallyFinite S)
    (hT_fin : IsFinitary T) (hT_simp : IsSimple T) (hT_lf : IsLocallyFinite T)
    {s : IndepSubset S} {t : IndepSubset T}
    (g : ((fibCube S).connectedComponentMk s).toSimpleGraph ≃g
      ((fibCube T).connectedComponentMk t).toSimpleGraph) :
    V(S) ≃ V(T) :=
  Equiv.ofBijective (inducedVertexFun hS_fin hS_simp hS_lf g)
    (bijective_inducedVertexFun hS_fin hS_simp hS_lf hT_fin hT_simp hT_lf g)

/-- Evaluation of `inducedVertexEquiv`. -/
@[simp]
theorem inducedVertexEquiv_apply {S : Hypergraph α} {T : Hypergraph β}
    (hS_fin : IsFinitary S) (hS_simp : IsSimple S) (hS_lf : IsLocallyFinite S)
    (hT_fin : IsFinitary T) (hT_simp : IsSimple T) (hT_lf : IsLocallyFinite T)
    {s : IndepSubset S} {t : IndepSubset T}
    (g : ((fibCube S).connectedComponentMk s).toSimpleGraph ≃g
      ((fibCube T).connectedComponentMk t).toSimpleGraph)
    (v : V(S)) :
    inducedVertexEquiv hS_fin hS_simp hS_lf hT_fin hT_simp hT_lf g v =
      inducedVertexFun hS_fin hS_simp hS_lf g v := by rfl

/-- The induced vertex bijection of `g.symm` is the inverse of the induced vertex bijection of
`g`. -/
theorem inducedVertexEquiv_symm {S : Hypergraph α} {T : Hypergraph β}
    (hS_fin : IsFinitary S) (hS_simp : IsSimple S) (hS_lf : IsLocallyFinite S)
    (hT_fin : IsFinitary T) (hT_simp : IsSimple T) (hT_lf : IsLocallyFinite T)
    {s : IndepSubset S} {t : IndepSubset T}
    (g : ((fibCube S).connectedComponentMk s).toSimpleGraph ≃g
      ((fibCube T).connectedComponentMk t).toSimpleGraph) :
    (inducedVertexEquiv hS_fin hS_simp hS_lf hT_fin hT_simp hT_lf g).symm =
      inducedVertexEquiv hT_fin hT_simp hT_lf hS_fin hS_simp hS_lf g.symm := by
  ext w
  apply congrArg Subtype.val
  apply (inducedVertexEquiv hS_fin hS_simp hS_lf hT_fin hT_simp hT_lf g).injective
  rw [Equiv.apply_symm_apply]
  let v := inducedVertexEquiv hT_fin hT_simp hT_lf hS_fin hS_simp hS_lf g.symm w
  have hinv := symmDiff_map_xVertex_yVertex hT_fin hT_simp hT_lf g.symm w
  have hfwd := symmDiff_map_of_symmDiff_eq_singleton hS_fin hS_simp hS_lf g
    (a := g.symm (xVertex hT_fin hT_lf t w))
    (b := g.symm (yVertex hT_fin hT_simp hT_lf t w))
    (v := v) hinv
  rw [g.apply_symm_apply, g.apply_symm_apply,
    symmDiff_xVertex_yVertex hT_fin hT_simp hT_lf t w] at hfwd
  exact Subtype.ext (Set.singleton_eq_singleton_iff.mp hfwd)

end InducedVertexBijection

end Papers.arxiv_2312_05242
