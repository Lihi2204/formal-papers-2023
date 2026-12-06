module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roberto Cominetti, Valerio Dose, Marco
   Scarsini, "Monotonicity of Equilibria in Nonatomic Congestion Games", arXiv:2308.00434 (v2),
   https://arxiv.org/abs/2308.00434, DOI: https://doi.org/10.1016/j.ejor.2024.01.050. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_00434.SeriesParallelBypass

/-!
# Series-Parallel Walk Decomposition and Routing Conditions for Theorem 27

This module establishes the series-parallel directed walk decomposition API, the routing conditions
(ii) and (iii) of Theorem 27, and the path-splicing equivalence of Remark 29 from Section 5 of
Roberto Cominetti, Valerio Dose, and Marco Scarsini,
*"Monotonicity of Equilibria in Nonatomic Congestion Games"* (`arXiv:2308.00434v2`).

## Main declarations

- `Papers.arxiv_2308_00434.IsSeriesParallelSubgraph.series_split_walk`,
  `Papers.arxiv_2308_00434.IsSeriesParallelSubgraph.parallelComp_split_walk`,
  `Papers.arxiv_2308_00434.IsSeriesParallelSubgraph.walkVertices_nodup`,
  `Papers.arxiv_2308_00434.IsSeriesParallelSubgraph.walk_nodup`,
  `Papers.arxiv_2308_00434.IsSeriesParallelSubgraph.walk_injOn_toFinset`:
  unique splitting and acyclicity of directed walks on two-terminal series-parallel subgraphs.
- `Papers.arxiv_2308_00434.ConstrainedRoutingGame.HasFixedVertexSequence`,
  `Papers.arxiv_2308_00434.ConstrainedRoutingGame.HasEdgeExchangeClosure`,
  `Papers.arxiv_2308_00434.ConstrainedRoutingGame.HasPathSplicingClosure`,
  `ConstrainedRoutingGame.hasPathSplicingClosure_iff_hasEdgeExchangeClosure`:
  the routing conditions (ii) and (iii) of Theorem 27 and their path-splicing equivalence
  (Remark 29).

## Source correspondence

- Section 5: Theorem 27 conditions (i)–(iii) and Remark 29 (path-splicing characterization).
-/

public section

namespace Papers.arxiv_2308_00434

open scoped BigOperators
open CongestionGame
attribute [local instance] Classical.propDecidable
universe u v

/-! ### Series-Parallel Routing Conditions (ii) and (iii) of Theorem 27 -/

section SeriesParallelWalks

variable {V E : Type*}

/-- Every directed walk in a series-parallel subgraph `(verts, edges, O, D)` uses only vertices
in `verts` and edges in `edges` (assuming `u ∈ verts`). -/
theorem IsSeriesParallelSubgraph.walk_mem {G : DirectedMultigraph V E}
    {verts : Set V} {edges : Set E} {O D : V}
    (hSP : IsSeriesParallelSubgraph G verts edges O D) {u w : V} {p : List E}
    (hu : u ∈ verts) (hed : ∀ e ∈ p, e ∈ edges) (hw : IsDirectedWalk G u w p) :
    (∀ v ∈ walkVertices G u p, v ∈ verts) ∧ w ∈ verts := by
  induction hw with
  | nil v =>
    refine ⟨fun x hx ↦ ?_, hu⟩
    simp only [walkVertices_nil, List.mem_singleton] at hx
    exact hx ▸ hu
  | @cons a b c e p hsrc hdst _ ih =>
    have he : e ∈ edges := hed e List.mem_cons_self
    have hb : b ∈ verts := by rw [← hdst]; exact (hSP.edge_endpoints he).2.1
    have ih' := ih hb (fun e' he' ↦ hed e' (List.mem_cons_of_mem e he'))
    refine ⟨fun x hx ↦ ?_, ih'.2⟩
    rw [walkVertices_cons, hdst, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact hu
    · exact ih'.1 x hx

private theorem series_split_walk_aux {G : DirectedMultigraph V E}
    {verts₁ verts₂ : Set V} {edges₁ edges₂ : Set E} {O M D : V}
    (h₁ : IsSeriesParallelSubgraph G verts₁ edges₁ O M)
    (h₂ : IsSeriesParallelSubgraph G verts₂ edges₂ M D)
    (hV : verts₁ ∩ verts₂ = {M}) :
    ∀ {u : V} {q : List E}, u ∈ verts₁ →
      IsDirectedWalk G u D q → (∀ e ∈ q, e ∈ edges₁ ∪ edges₂) →
      ∃ q₁ q₂ : List E, q = q₁ ++ q₂ ∧
        IsDirectedWalk G u M q₁ ∧ (∀ e ∈ q₁, e ∈ edges₁) ∧
        IsDirectedWalk G M D q₂ ∧ (∀ e ∈ q₂, e ∈ edges₂) := by
  intro u q
  induction q generalizing u with
  | nil =>
    intro hu hwalk _
    cases hwalk with
    | nil _ =>
      have hv₂ : D ∈ verts₂ := h₂.terminals_mem_and_ne.2.1
      have hv_inter : D ∈ verts₁ ∩ verts₂ := ⟨hu, hv₂⟩
      rw [hV, Set.mem_singleton_iff] at hv_inter
      subst hv_inter
      exact ⟨[], [], rfl, IsDirectedWalk.nil _, fun _ h ↦ False.elim (List.not_mem_nil h),
        IsDirectedWalk.nil _, fun _ h ↦ False.elim (List.not_mem_nil h)⟩
  | cons e q ih =>
    intro hu hwalk hqed
    cases hwalk with
    | @cons _ b _ _ _ hsrc hdst hrest =>
      have he : e ∈ edges₁ ∪ edges₂ := hqed e List.mem_cons_self
      have hq' : ∀ e' ∈ q, e' ∈ edges₁ ∪ edges₂ :=
        fun e' he' ↦ hqed e' (List.mem_cons_of_mem e he')
      rcases he with he₁ | he₂
      · have hb : b ∈ verts₁ := by rw [← hdst]; exact (h₁.edge_endpoints he₁).2.1
        obtain ⟨q₁, q₂, hqeq, hw₁, hed₁, hw₂, hed₂⟩ := ih hb hrest hq'
        refine ⟨e :: q₁, q₂, by simp [hqeq], IsDirectedWalk.cons e q₁ hsrc hdst hw₁, ?_, hw₂, hed₂⟩
        intro e' he'; rcases List.mem_cons.mp he' with rfl | he''
        · exact he₁
        · exact hed₁ e' he''
      · have ha₂ : u ∈ verts₂ := by rw [← hsrc]; exact (h₂.edge_endpoints he₂).1
        have ha_inter : u ∈ verts₁ ∩ verts₂ := ⟨hu, ha₂⟩
        rw [hV, Set.mem_singleton_iff] at ha_inter
        subst ha_inter
        have hall₂ : ∀ e' ∈ e :: q, e' ∈ edges₂ := by
          have step : ∀ {v c : V} {r : List E}, IsDirectedWalk G v c r →
              v ∈ verts₂ → v ≠ u → (∀ e' ∈ r, e' ∈ edges₁ ∪ edges₂) →
              ∀ e' ∈ r, e' ∈ edges₂ := by
            intro v c r hrw
            induction hrw with
            | nil _ => intro _ _ _ _ h; exact False.elim (List.not_mem_nil h)
            | @cons x y z e' r hxsrc hydst _ ihr =>
              intro hv₂ hvM hred
              have he' := hred e' List.mem_cons_self
              rcases he' with he'₁ | he'₂
              · exfalso
                have hx₁ : x ∈ verts₁ := by rw [← hxsrc]; exact (h₁.edge_endpoints he'₁).1
                have hx_inter : x ∈ verts₁ ∩ verts₂ := ⟨hx₁, hv₂⟩
                rw [hV, Set.mem_singleton_iff] at hx_inter
                exact hvM hx_inter
              · have hy₂ : y ∈ verts₂ := by rw [← hydst]; exact (h₂.edge_endpoints he'₂).2.1
                have hyM : y ≠ u := by
                  rw [← hydst]; exact (h₂.edge_endpoints he'₂).2.2.2
                intro e'' he''; rcases List.mem_cons.mp he'' with rfl | he'''
                · exact he'₂
                · exact ihr hy₂ hyM (fun e₃ he₃ ↦ hred e₃ (List.mem_cons_of_mem e' he₃)) e'' he'''
          intro e' he'
          rcases List.mem_cons.mp he' with rfl | he''
          · exact he₂
          · have hb₂ : b ∈ verts₂ := by rw [← hdst]; exact (h₂.edge_endpoints he₂).2.1
            have hbM : b ≠ u := by rw [← hdst]; exact (h₂.edge_endpoints he₂).2.2.2
            exact step hrest hb₂ hbM hq' e' he''
        exact ⟨[], e :: q, rfl, IsDirectedWalk.nil u, fun _ h ↦ False.elim (List.not_mem_nil h),
          IsDirectedWalk.cons e q hsrc hdst hrest, hall₂⟩

/-- Every path from `O` to `D` inside `G` whose vertices stay in `verts₁ ∪ verts₂` and whose edges
stay in `edges₁ ∪ edges₂` in a series composition `series h₁ h₂ hV hE` splits uniquely at `M` into
a prefix path in `(verts₁, edges₁, O, M)` and a suffix path in `(verts₂, edges₂, M, D)`. -/
theorem IsSeriesParallelSubgraph.series_split_walk {G : DirectedMultigraph V E}
    {verts₁ verts₂ : Set V} {edges₁ edges₂ : Set E} {O M D : V}
    (h₁ : IsSeriesParallelSubgraph G verts₁ edges₁ O M)
    (h₂ : IsSeriesParallelSubgraph G verts₂ edges₂ M D)
    (hV : verts₁ ∩ verts₂ = {M}) (_hE : Disjoint edges₁ edges₂)
    {p : List E} (hp : IsDirectedWalk G O D p)
    (hed : ∀ e ∈ p, e ∈ edges₁ ∪ edges₂) :
    ∃ p₁ p₂ : List E, p = p₁ ++ p₂ ∧
      IsDirectedWalk G O M p₁ ∧ (∀ e ∈ p₁, e ∈ edges₁) ∧
      IsDirectedWalk G M D p₂ ∧ (∀ e ∈ p₂, e ∈ edges₂) :=
  series_split_walk_aux h₁ h₂ hV h₁.terminals_mem_and_ne.1 hp hed

private theorem parallelComp_split_walk_aux {G : DirectedMultigraph V E}
    {verts₁ verts₂ : Set V} {edges₁ edges₂ : Set E} {O D : V}
    (h₁ : IsSeriesParallelSubgraph G verts₁ edges₁ O D)
    (h₂ : IsSeriesParallelSubgraph G verts₂ edges₂ O D)
    (hV : verts₁ ∩ verts₂ = {O, D}) :
    ∀ {u : V} {r : List E}, u ∈ verts₁ → u ≠ O → u ≠ D →
      IsDirectedWalk G u D r → (∀ e ∈ r, e ∈ edges₁ ∪ edges₂) →
      ∀ e ∈ r, e ∈ edges₁ := by
  intro u r
  induction r generalizing u with
  | nil =>
    intro _ _ huD hw _
    cases hw with
    | nil _ => exact False.elim (huD rfl)
  | cons e q ih =>
    intro hu huO huD hw hed
    cases hw with
    | @cons _ b _ _ _ hsrc hdst hrest =>
      have he : e ∈ edges₁ ∪ edges₂ := hed e List.mem_cons_self
      rcases he with he₁ | he₂
      · have hb : b ∈ verts₁ := by rw [← hdst]; exact (h₁.edge_endpoints he₁).2.1
        have hbO : b ≠ O := by rw [← hdst]; exact (h₁.edge_endpoints he₁).2.2.2
        intro e' he'
        rcases List.mem_cons.mp he' with rfl | heq
        · exact he₁
        · by_cases hbD : b = D
          · subst hbD
            exfalso
            cases hrest with
            | nil _ => exact List.not_mem_nil heq
            | @cons _ _ _ e'' _ hs'' _ _ =>
              have he'' : e'' ∈ edges₁ ∪ edges₂ :=
                hed e'' (List.mem_cons_of_mem e List.mem_cons_self)
              rcases he'' with h''₁ | h''₂
              · exact (h₁.edge_endpoints h''₁).2.2.1 hs''
              · exact (h₂.edge_endpoints h''₂).2.2.1 hs''
          · exact ih hb hbO hbD hrest (fun e'' he'' ↦ hed e'' (List.mem_cons_of_mem e he'')) e' heq
      · exfalso
        have ha₂ : u ∈ verts₂ := by rw [← hsrc]; exact (h₂.edge_endpoints he₂).1
        have ha_inter : u ∈ verts₁ ∩ verts₂ := ⟨hu, ha₂⟩
        rw [hV] at ha_inter
        rcases ha_inter with rfl | rfl
        · exact huO rfl
        · exact huD rfl

/-- Every directed walk from `O` to `D` in a parallel composition `parallelComp h₁ h₂ hV hE` lies
entirely in `edges₁` or entirely in `edges₂`. -/
theorem IsSeriesParallelSubgraph.parallelComp_split_walk {G : DirectedMultigraph V E}
    {verts₁ verts₂ : Set V} {edges₁ edges₂ : Set E} {O D : V}
    (h₁ : IsSeriesParallelSubgraph G verts₁ edges₁ O D)
    (h₂ : IsSeriesParallelSubgraph G verts₂ edges₂ O D)
    (hV : verts₁ ∩ verts₂ = {O, D})
    {p : List E} (hp : IsDirectedWalk G O D p)
    (hed : ∀ e ∈ p, e ∈ edges₁ ∪ edges₂) :
    (∀ e ∈ p, e ∈ edges₁) ∨ (∀ e ∈ p, e ∈ edges₂) := by
  have hOD : O ≠ D := h₁.terminals_mem_and_ne.2.2.1
  cases hp with
  | nil _ => exact False.elim (hOD rfl)
  | @cons _ b _ e q hsrc hdst hrest =>
    have he : e ∈ edges₁ ∪ edges₂ := hed e List.mem_cons_self
    have hq : ∀ e' ∈ q, e' ∈ edges₁ ∪ edges₂ := fun e' he' ↦ hed e' (List.mem_cons_of_mem e he')
    rcases he with he₁ | he₂
    · left
      intro e' he'
      rcases List.mem_cons.mp he' with rfl | heq
      · exact he₁
      · by_cases hbD : b = D
        · subst hbD
          exfalso
          cases hrest with
          | nil _ => exact List.not_mem_nil heq
          | @cons _ _ _ e'' _ hs'' _ _ =>
            have he'' := hq e'' List.mem_cons_self
            rcases he'' with h''₁ | h''₂
            · exact (h₁.edge_endpoints h''₁).2.2.1 hs''
            · exact (h₂.edge_endpoints h''₂).2.2.1 hs''
        · exact parallelComp_split_walk_aux h₁ h₂ hV
            (by rw [← hdst]; exact (h₁.edge_endpoints he₁).2.1)
            (by rw [← hdst]; exact (h₁.edge_endpoints he₁).2.2.2) hbD hrest hq e' heq
    · right
      intro e' he'
      rcases List.mem_cons.mp he' with rfl | heq
      · exact he₂
      · by_cases hbD : b = D
        · subst hbD
          exfalso
          cases hrest with
          | nil _ => exact List.not_mem_nil heq
          | @cons _ _ _ e'' _ hs'' _ _ =>
            have he'' := hq e'' List.mem_cons_self
            rcases he'' with h''₁ | h''₂
            · exact (h₁.edge_endpoints h''₁).2.2.1 hs''
            · exact (h₂.edge_endpoints h''₂).2.2.1 hs''
        · exact parallelComp_split_walk_aux h₂ h₁ (by rw [Set.inter_comm]; exact hV)
            (by rw [← hdst]; exact (h₂.edge_endpoints he₂).2.1)
            (by rw [← hdst]; exact (h₂.edge_endpoints he₂).2.2.2) hbD hrest
            (fun e'' he'' ↦ (hq e'' he'').symm) e' heq

private theorem walk_end_mem_walkVertices {G : DirectedMultigraph V E} {u v : V} {p : List E}
    (hw : IsDirectedWalk G u v p) : v ∈ walkVertices G u p := by
  induction hw with
  | nil u => simp
  | cons _ _ _ hd _ ih =>
    rw [walkVertices_cons, List.mem_cons]
    right; rw [hd]; exact ih

/-- In a series-parallel subgraph `(verts, edges, O, D)`, no walk from `O` to `D` with edges in
`edges` can visit any vertex twice (`(walkVertices G O p).Nodup`), so every such walk is
automatically edge-nodup. -/
theorem IsSeriesParallelSubgraph.walkVertices_nodup {G : DirectedMultigraph V E}
    {verts : Set V} {edges : Set E} {O D : V}
    (hSP : IsSeriesParallelSubgraph G verts edges O D) {p : List E}
    (hed : ∀ e ∈ p, e ∈ edges) (hw : IsDirectedWalk G O D p) :
    (walkVertices G O p).Nodup := by
  induction hSP generalizing p with
  | @parallel O D edges hne _ hsrc hdst =>
    cases hw with
    | nil _ => exact False.elim (hne rfl)
    | @cons _ b _ e q hs hd hrest =>
      have he : e ∈ edges := hed e List.mem_cons_self
      have hbD : b = D := hd.symm.trans (hdst e he)
      subst hbD
      cases hrest with
      | nil _ => simp [walkVertices_cons, hd, hne]
      | @cons _ _ _ e' _ hs' _ _ =>
        have he' : e' ∈ edges := hed e' (List.mem_cons_of_mem e List.mem_cons_self)
        exact False.elim (hne ((hsrc e' he').symm.trans hs'))
  | @series verts₁ verts₂ edges₁ edges₂ O M D h₁ h₂ hV hE ih₁ ih₂ =>
    obtain ⟨p₁, p₂, rfl, hw₁, hed₁, hw₂, hed₂⟩ := h₁.series_split_walk h₂ hV hE hw hed
    have hnd₁ := ih₁ hed₁ hw₁
    have hnd₂ := ih₂ hed₂ hw₂
    have hM_mem : M ∈ walkVertices G O p₁ := walk_end_mem_walkVertices hw₁
    have hdisj : List.Disjoint (walkVertices G O p₁) (p₂.map G.tgt) := by
      intro v hv₁ hv₂
      have hv₁_verts : v ∈ verts₁ := (h₁.walk_mem h₁.terminals_mem_and_ne.1 hed₁ hw₁).1 v hv₁
      have hv₂_verts : v ∈ verts₂ := by
        have hmem_wv : v ∈ walkVertices G M p₂ := by
          rw [walkVertices_def]; exact List.mem_cons_of_mem M hv₂
        exact (h₂.walk_mem h₂.terminals_mem_and_ne.1 hed₂ hw₂).1 v hmem_wv
      have hvM : v = M := Set.mem_singleton_iff.mp (hV ▸ ⟨hv₁_verts, hv₂_verts⟩ : v ∈ ({M} : Set V))
      subst hvM
      rw [walkVertices_def, List.nodup_cons] at hnd₂
      exact hnd₂.1 hv₂
    rw [walkVertices_append]
    have hnd₂_tail : (p₂.map G.tgt).Nodup := by
      rw [walkVertices_def, List.nodup_cons] at hnd₂
      exact hnd₂.2
    exact hnd₁.append hnd₂_tail hdisj
  | @parallelComp verts₁ verts₂ edges₁ edges₂ O D h₁ h₂ hV _ ih₁ ih₂ =>
    rcases h₁.parallelComp_split_walk h₂ hV hw hed with hp₁ | hp₂
    · exact ih₁ hp₁ hw
    · exact ih₂ hp₂ hw

/-- Every directed walk from `O` to `D` in a series-parallel subgraph has no repeated edges. -/
theorem IsSeriesParallelSubgraph.walk_nodup {G : DirectedMultigraph V E}
    {verts : Set V} {edges : Set E} {O D : V}
    (hSP : IsSeriesParallelSubgraph G verts edges O D) {p : List E}
    (hed : ∀ e ∈ p, e ∈ edges) (hw : IsDirectedWalk G O D p) :
    p.Nodup := by
  have hnd := hSP.walkVertices_nodup hed hw
  rw [walkVertices_def, List.nodup_cons] at hnd
  exact List.Nodup.of_map G.tgt hnd.2

/-- Every directed walk from `O` to `D` in a series-parallel subgraph is determined uniquely by
its underlying finset of edges. -/
theorem IsSeriesParallelSubgraph.walk_injOn_toFinset [DecidableEq E]
    {G : DirectedMultigraph V E} {verts : Set V} {edges : Set E} {O D : V}
    (hSP : IsSeriesParallelSubgraph G verts edges O D) :
    Set.InjOn List.toFinset {p : List E | IsDirectedWalk G O D p ∧ ∀ e ∈ p, e ∈ edges} := by
  induction hSP with
  | @parallel O D edges hne _ hsrc hdst =>
    rintro p₁ ⟨hw₁, hed₁⟩ p₂ ⟨hw₂, hed₂⟩ hfin
    cases hw₁ with
    | nil _ => exact False.elim (hne rfl)
    | @cons _ b₁ _ e₁ q₁ _ hd₁ hrest₁ =>
      have he₁ : e₁ ∈ edges := hed₁ e₁ List.mem_cons_self
      have hb₁ : b₁ = D := hd₁.symm.trans (hdst e₁ he₁)
      subst hb₁
      cases hrest₁ with
      | nil _ =>
        cases hw₂ with
        | nil _ => exact False.elim (hne rfl)
        | @cons _ b₂ _ e₂ q₂ _ hd₂ hrest₂ =>
          have he₂ : e₂ ∈ edges := hed₂ e₂ List.mem_cons_self
          have hb₂ : b₂ = b₁ := hd₂.symm.trans (hdst e₂ he₂)
          subst hb₂
          cases hrest₂ with
          | nil _ =>
            have hm₁ : e₁ ∈ ([e₂] : List E) := by
              rw [← List.mem_toFinset, ← hfin, List.mem_toFinset]
              exact List.mem_cons_self
            simp only [List.mem_singleton] at hm₁
            rw [hm₁]
          | @cons _ _ _ e₂' _ hs₂' _ _ =>
            have he₂' := hed₂ e₂' (List.mem_cons_of_mem e₂ List.mem_cons_self)
            exact False.elim (hne ((hsrc e₂' he₂').symm.trans hs₂'))
      | @cons _ _ _ e₁' _ hs₁' _ _ =>
        have he₁' := hed₁ e₁' (List.mem_cons_of_mem e₁ List.mem_cons_self)
        exact False.elim (hne ((hsrc e₁' he₁').symm.trans hs₁'))
  | @series verts₁ verts₂ edges₁ edges₂ O M D h₁ h₂ hV hE ih₁ ih₂ =>
    rintro p₁ ⟨hw₁, hed₁⟩ p₂ ⟨hw₂, hed₂⟩ hfin
    obtain ⟨p₁₁, p₁₂, rfl, hw₁₁, hed₁₁, hw₁₂, hed₁₂⟩ := h₁.series_split_walk h₂ hV hE hw₁ hed₁
    obtain ⟨p₂₁, p₂₂, rfl, hw₂₁, hed₂₁, hw₂₂, hed₂₂⟩ := h₁.series_split_walk h₂ hV hE hw₂ hed₂
    have hfin₁ : p₁₁.toFinset = p₂₁.toFinset := by
      ext e
      simp only [List.mem_toFinset]
      constructor
      · intro he
        have he_mem : e ∈ (p₁₁ ++ p₁₂).toFinset := by simp [he]
        rw [hfin, List.mem_toFinset, List.mem_append] at he_mem
        rcases he_mem with h | h
        · exact h
        · exact False.elim (Set.disjoint_left.mp hE (hed₁₁ e he) (hed₂₂ e h))
      · intro he
        have he_mem : e ∈ (p₂₁ ++ p₂₂).toFinset := by simp [he]
        rw [← hfin, List.mem_toFinset, List.mem_append] at he_mem
        rcases he_mem with h | h
        · exact h
        · exact False.elim (Set.disjoint_left.mp hE (hed₂₁ e he) (hed₁₂ e h))
    have hfin₂ : p₁₂.toFinset = p₂₂.toFinset := by
      ext e
      simp only [List.mem_toFinset]
      constructor
      · intro he
        have he_mem : e ∈ (p₁₁ ++ p₁₂).toFinset := by simp [he]
        rw [hfin, List.mem_toFinset, List.mem_append] at he_mem
        rcases he_mem with h | h
        · exact False.elim (Set.disjoint_left.mp hE (hed₂₁ e h) (hed₁₂ e he))
        · exact h
      · intro he
        have he_mem : e ∈ (p₂₁ ++ p₂₂).toFinset := by simp [he]
        rw [← hfin, List.mem_toFinset, List.mem_append] at he_mem
        rcases he_mem with h | h
        · exact False.elim (Set.disjoint_left.mp hE (hed₁₁ e h) (hed₂₂ e he))
        · exact h
    rw [ih₁ ⟨hw₁₁, hed₁₁⟩ ⟨hw₂₁, hed₂₁⟩ hfin₁, ih₂ ⟨hw₁₂, hed₁₂⟩ ⟨hw₂₂, hed₂₂⟩ hfin₂]
  | @parallelComp verts₁ verts₂ edges₁ edges₂ O D h₁ h₂ hV hE ih₁ ih₂ =>
    rintro p₁ ⟨hw₁, hed₁⟩ p₂ ⟨hw₂, hed₂⟩ hfin
    rcases h₁.parallelComp_split_walk h₂ hV hw₁ hed₁ with hp₁₁ | hp₁₂
    · rcases h₁.parallelComp_split_walk h₂ hV hw₂ hed₂ with hp₂₁ | hp₂₂
      · exact ih₁ ⟨hw₁, hp₁₁⟩ ⟨hw₂, hp₂₁⟩ hfin
      · exfalso
        cases hw₁ with
        | nil _ => exact h₁.terminals_mem_and_ne.2.2.1 rfl
        | cons e₁ _ _ _ _ =>
          have hm : e₁ ∈ p₂.toFinset := by rw [← hfin]; simp
          exact Set.disjoint_left.mp hE (hp₁₁ e₁ List.mem_cons_self)
            (hp₂₂ e₁ (List.mem_toFinset.mp hm))
    · rcases h₁.parallelComp_split_walk h₂ hV hw₂ hed₂ with hp₂₁ | hp₂₂
      · exfalso
        cases hw₂ with
        | nil _ => exact h₁.terminals_mem_and_ne.2.2.1 rfl
        | cons e₂ _ _ _ _ =>
          have hm : e₂ ∈ p₁.toFinset := by rw [hfin]; simp
          exact Set.disjoint_left.mp hE (hp₂₁ e₂ List.mem_cons_self)
            (hp₁₂ e₂ (List.mem_toFinset.mp hm))
      · exact ih₂ ⟨hw₁, hp₁₂⟩ ⟨hw₂, hp₂₂⟩ hfin

end SeriesParallelWalks

namespace ConstrainedRoutingGame

variable {V E H : Type*}

/-- Theorem 27, condition (ii): for every commodity `h`, all feasible routes in `R.routes h`
visit the same sequence of vertices `walkVertices R.graph (R.origin h) p`. -/
def HasFixedVertexSequence [DecidableEq E] (R : ConstrainedRoutingGame V E H) : Prop :=
  ∀ h : H, ∀ p₁ ∈ R.routes h, ∀ p₂ ∈ R.routes h,
    walkVertices R.graph (R.origin h) p₁ = walkVertices R.graph (R.origin h) p₂

theorem hasFixedVertexSequence_def [DecidableEq E] (R : ConstrainedRoutingGame V E H) :
    R.HasFixedVertexSequence ↔
      ∀ h : H, ∀ p₁ ∈ R.routes h, ∀ p₂ ∈ R.routes h,
        walkVertices R.graph (R.origin h) p₁ = walkVertices R.graph (R.origin h) p₂ := by rfl

/-- Theorem 27, condition (iii): for every commodity `h`, two feasible routes `p₁, p₂ ∈ R.routes h`,
and edges `e₁` (at index `i` of `p₁`) and `e₂` (at index `j` of `p₂`) connecting the same
ordered vertex pair `(u, v)`, replacing `e₁` by `e₂` in `p₁` yields a route in `R.routes h`. -/
def HasEdgeExchangeClosure [DecidableEq E] (R : ConstrainedRoutingGame V E H) : Prop :=
  ∀ h : H, ∀ p₁ ∈ R.routes h, ∀ p₂ ∈ R.routes h,
    ∀ (i : Fin p₁.length) (j : Fin p₂.length),
      R.graph.src p₁[i] = R.graph.src p₂[j] →
      R.graph.tgt p₁[i] = R.graph.tgt p₂[j] →
      p₁.set i.1 p₂[j] ∈ R.routes h

theorem hasEdgeExchangeClosure_def [DecidableEq E] (R : ConstrainedRoutingGame V E H) :
    R.HasEdgeExchangeClosure ↔
      ∀ h : H, ∀ p₁ ∈ R.routes h, ∀ p₂ ∈ R.routes h,
        ∀ (i : Fin p₁.length) (j : Fin p₂.length),
          R.graph.src p₁[i] = R.graph.src p₂[j] →
          R.graph.tgt p₁[i] = R.graph.tgt p₂[j] →
          p₁.set i.1 p₂[j] ∈ R.routes h := by rfl

/-- Remark 29 splicing condition: for every commodity `h` and any two feasible routes
`p₁, p₂ ∈ R.routes h`, if `p₁ = a₁ ++ b₁` and `p₂ = a₂ ++ b₂` share an intermediate vertex `v`
at the split (`a₁` ends at `v` and `a₂` ends at `v`), then the spliced path `a₁ ++ b₂` also belongs
to `R.routes h`. -/
def HasPathSplicingClosure [DecidableEq E] (R : ConstrainedRoutingGame V E H) : Prop :=
  ∀ h : H, ∀ p₁ ∈ R.routes h, ∀ p₂ ∈ R.routes h,
    ∀ (a₁ b₁ a₂ b₂ : List E) (v : V),
      p₁ = a₁ ++ b₁ → p₂ = a₂ ++ b₂ →
      IsDirectedWalk R.graph (R.origin h) v a₁ →
      IsDirectedWalk R.graph v (R.destination h) b₁ →
      IsDirectedWalk R.graph (R.origin h) v a₂ →
      IsDirectedWalk R.graph v (R.destination h) b₂ →
      a₁ ++ b₂ ∈ R.routes h

theorem hasPathSplicingClosure_def [DecidableEq E] (R : ConstrainedRoutingGame V E H) :
    R.HasPathSplicingClosure ↔
      ∀ h : H, ∀ p₁ ∈ R.routes h, ∀ p₂ ∈ R.routes h,
        ∀ (a₁ b₁ a₂ b₂ : List E) (v : V),
          p₁ = a₁ ++ b₁ → p₂ = a₂ ++ b₂ →
          IsDirectedWalk R.graph (R.origin h) v a₁ →
          IsDirectedWalk R.graph v (R.destination h) b₁ →
          IsDirectedWalk R.graph (R.origin h) v a₂ →
          IsDirectedWalk R.graph v (R.destination h) b₂ →
          a₁ ++ b₂ ∈ R.routes h := by rfl

private theorem walk_dst_at {G : DirectedMultigraph V E} {O D : V} {p : List E}
    (hw : IsDirectedWalk G O D p) (k : ℕ) (hk : k ≤ p.length) :
    IsDirectedWalk G O ((walkVertices G O p)[k]'(by simp; omega)) (p.take k) ∧
      IsDirectedWalk G ((walkVertices G O p)[k]'(by simp; omega)) D (p.drop k) := by
  induction hw generalizing k with
  | nil u =>
    obtain rfl : k = 0 := by simpa using hk
    simp only [List.take_nil, List.drop_nil, head_walkVertices]
    exact ⟨IsDirectedWalk.nil u, IsDirectedWalk.nil u⟩
  | @cons u v w e q hs hd hrest ih =>
    cases k with
    | zero =>
      simp only [List.take_zero, List.drop_zero, head_walkVertices]
      exact ⟨IsDirectedWalk.nil u, IsDirectedWalk.cons e q hs hd hrest⟩
    | succ k' =>
      have hk' : k' ≤ q.length := by simpa using hk
      obtain ⟨ha, hb⟩ := ih k' hk'
      simp only [getElem_walkVertices_succ, hd, List.take_succ_cons, List.drop_succ_cons]
      exact ⟨IsDirectedWalk.cons e (q.take k') hs hd ha, hb⟩

private theorem walk_prefix_vertex_at {G : DirectedMultigraph V E} {O v : V}
    {a b : List E} (ha : IsDirectedWalk G O v a) :
    (walkVertices G O (a ++ b))[a.length]'(by simp) = v := by
  induction ha with
  | nil u => simp
  | cons e t _ hd _ ih =>
    simpa [hd] using ih

private theorem walk_same_prefix_len_of_walkVertices_eq {G : DirectedMultigraph V E}
    {O v : V} {a₁ b₁ a₂ b₂ : List E}
    (hnd₁ : (walkVertices G O (a₁ ++ b₁)).Nodup)
    (ha₁ : IsDirectedWalk G O v a₁) (ha₂ : IsDirectedWalk G O v a₂)
    (hWV : walkVertices G O (a₁ ++ b₁) = walkVertices G O (a₂ ++ b₂)) :
    a₁.length = a₂.length := by
  have hlen_wv : (walkVertices G O (a₁ ++ b₁)).length =
      (walkVertices G O (a₂ ++ b₂)).length := congrArg List.length hWV
  have hlen_eq : (a₁ ++ b₁).length = (a₂ ++ b₂).length := by simpa using hlen_wv
  have hk₁ : a₁.length < (walkVertices G O (a₁ ++ b₁)).length := by simp
  have hk₂' : a₂.length < (walkVertices G O (a₁ ++ b₁)).length := by rw [hWV]; simp
  have hv₁ : (walkVertices G O (a₁ ++ b₁))[a₁.length]'hk₁ = v := walk_prefix_vertex_at ha₁
  have hv₂ : (walkVertices G O (a₁ ++ b₁))[a₂.length]'hk₂' = v := by
    have h2 : (walkVertices G O (a₂ ++ b₂))[a₂.length]'(by simp) = v := walk_prefix_vertex_at ha₂
    rw [← h2]
    exact List.getElem_of_eq hWV (by simp at hlen_eq ⊢; omega)
  exact hnd₁.getElem_inj_iff.mp (hv₁.trans hv₂.symm)

private theorem set_eq_take_cons_drop {α : Type*} (l : List α) (i : ℕ) (x : α)
    (hi : i < l.length) :
    l.set i x = l.take i ++ x :: l.drop (i + 1) := by
  induction l generalizing i with
  | nil => simp at hi
  | cons a t ih =>
    cases i with
    | zero => simp
    | succ i' =>
      simp only [List.length_cons, Nat.add_lt_add_iff_right] at hi
      simp [List.set_cons_succ, List.take_succ_cons, List.drop_succ_cons, ih i' hi]

private theorem walk_elem_src_dst {G : DirectedMultigraph V E} {O D : V} {p : List E}
    (hw : IsDirectedWalk G O D p) {i : ℕ} (hi : i < p.length) :
    G.src p[i] = (walkVertices G O p)[i]'(by simp; omega) ∧
      G.tgt p[i] = (walkVertices G O p)[i + 1]'(by simp; omega) := by
  induction hw generalizing i with
  | nil _ => simp at hi
  | @cons u v w e q hs hd hrest ih =>
    cases i with
    | zero => simp [hs, hd]
    | succ i' =>
      have hi' : i' < q.length := by simpa using hi
      obtain ⟨hs', hd'⟩ := ih hi'
      simp only [List.getElem_cons_succ, getElem_walkVertices_succ, hd]
      exact ⟨hs', hd'⟩

private theorem set_mem_routes_of_splicing [DecidableEq E]
    (R : ConstrainedRoutingGame V E H) {O D : V}
    (hOD : R.IsCommonOD O D)
    (hii : R.HasFixedVertexSequence) (hsplic : R.HasPathSplicingClosure)
    {h : H} {p₁ p₂ : List E} (hp₁ : p₁ ∈ R.routes h) (hp₂ : p₂ ∈ R.routes h)
    {i : ℕ} (hi : i < p₁.length) (hj : i < p₂.length) :
    p₁.set i p₂[i] ∈ R.routes h := by
  have hO : R.origin h = O := hOD.origin_eq h
  have hD : R.destination h = D := hOD.destination_eq h
  have hw₁ : IsDirectedWalk R.graph O D p₁ := hO ▸ hD ▸ (R.routes_isDirectedPath h p₁ hp₁).walk
  have hw₂ : IsDirectedWalk R.graph O D p₂ := hO ▸ hD ▸ (R.routes_isDirectedPath h p₂ hp₂).walk
  have hWV : walkVertices R.graph O p₁ = walkVertices R.graph O p₂ := by
    simpa [hO] using hii h p₁ hp₁ p₂ hp₂
  obtain ⟨ha₁, hb₁⟩ := walk_dst_at hw₁ i hi.le
  obtain ⟨ha₂, hb₂⟩ := walk_dst_at hw₂ i hj.le
  let v₀ : V := (walkVertices R.graph O p₁)[i]'(by simp; omega)
  have hvᵢ : v₀ = (walkVertices R.graph O p₂)[i]'(by simp; omega) :=
    List.getElem_of_eq hWV (by simp; omega)
  have ha₁' : IsDirectedWalk R.graph (R.origin h) v₀ (p₁.take i) := by rw [hO]; exact ha₁
  have hb₁' : IsDirectedWalk R.graph v₀ (R.destination h) (p₁.drop i) := by rw [hD]; exact hb₁
  have ha₂' : IsDirectedWalk R.graph (R.origin h) v₀ (p₂.take i) := by rw [hO, hvᵢ]; exact ha₂
  have hb₂' : IsDirectedWalk R.graph v₀ (R.destination h) (p₂.drop i) := by rw [hD, hvᵢ]; exact hb₂
  have hstep₁ : p₁.take i ++ p₂.drop i ∈ R.routes h :=
    hsplic h p₁ hp₁ p₂ hp₂ (p₁.take i) (p₁.drop i) (p₂.take i) (p₂.drop i) v₀
      (List.take_append_drop i p₁).symm (List.take_append_drop i p₂).symm
      ha₁' hb₁' ha₂' hb₂'
  let q := p₁.take i ++ p₂.drop i
  have hq_eq : q = p₁.take i ++ (p₂[i] :: p₂.drop (i + 1)) := by
    dsimp [q]; rw [List.drop_eq_getElem_cons hj]
  have hwq : IsDirectedWalk R.graph O D q := by
    rw [hq_eq]
    have hdrop2 : IsDirectedWalk R.graph v₀ D (p₂[i] :: p₂.drop (i + 1)) := by
      rw [hvᵢ, ← List.drop_eq_getElem_cons hj]
      exact hb₂
    exact ha₁.append hdrop2
  have hWV₁q : walkVertices R.graph O p₁ = walkVertices R.graph O q := by
    simpa [hO] using hii h p₁ hp₁ q hstep₁
  have hq_len : i + 1 ≤ q.length := by simp [q]; omega
  have hp₁_len : i + 1 ≤ p₁.length := hi
  obtain ⟨ha_q, hb_q⟩ := walk_dst_at hwq (i + 1) hq_len
  obtain ⟨ha_p₁, hb_p₁⟩ := walk_dst_at hw₁ (i + 1) hp₁_len
  let v₁ : V := (walkVertices R.graph O q)[i + 1]'(by simp; omega)
  have hvᵢ₁ : v₁ = (walkVertices R.graph O p₁)[i + 1]'(by simp; omega) :=
    List.getElem_of_eq hWV₁q.symm (by simp; omega)
  have ha_q' : IsDirectedWalk R.graph (R.origin h) v₁ (q.take (i + 1)) := by rw [hO]; exact ha_q
  have hb_q' : IsDirectedWalk R.graph v₁ (R.destination h) (q.drop (i + 1)) := by
    rw [hD]; exact hb_q
  have ha_p₁' : IsDirectedWalk R.graph (R.origin h) v₁ (p₁.take (i + 1)) := by
    rw [hO, hvᵢ₁]; exact ha_p₁
  have hb_p₁' : IsDirectedWalk R.graph v₁ (R.destination h) (p₁.drop (i + 1)) := by
    rw [hD, hvᵢ₁]; exact hb_p₁
  have htake_q : q.take (i + 1) = p₁.take i ++ [p₂[i]] := by
    have hi_take : (p₁.take i).length = i := List.length_take_of_le hi.le
    rw [hq_eq, List.take_append, hi_take, Nat.add_sub_cancel_left,
      List.take_of_length_le (by rw [hi_take]; omega), List.take_succ_cons, List.take_zero]
  have hres : q.take (i + 1) ++ p₁.drop (i + 1) ∈ R.routes h :=
    hsplic h q hstep₁ p₁ hp₁ (q.take (i + 1)) (q.drop (i + 1))
      (p₁.take (i + 1)) (p₁.drop (i + 1)) v₁
      (List.take_append_drop (i + 1) q).symm (List.take_append_drop (i + 1) p₁).symm
      ha_q' hb_q' ha_p₁' hb_p₁'
  rw [set_eq_take_cons_drop p₁ i p₂[i] hi]
  simpa [htake_q, List.append_assoc] using hres

private theorem splice_suffix_of_exchange [DecidableEq E]
    (R : ConstrainedRoutingGame V E H) {O D : V}
    (hOD : R.IsCommonOD O D) (hii : R.HasFixedVertexSequence)
    (hexch : R.HasEdgeExchangeClosure) :
    ∀ {h : H} {k : ℕ} {p₁ p₂ : List E},
      p₁ ∈ R.routes h → p₂ ∈ R.routes h →
      p₁.length = p₂.length →
      ∀ n, n ≤ k →
        p₁.take (p₁.length - n) ++ p₂.drop (p₁.length - n) ∈ R.routes h := by
  intro h k
  induction k with
  | zero =>
    intro p₁ p₂ hp₁ _ hlen n hn0
    obtain rfl : n = 0 := Nat.le_zero.mp hn0
    rw [Nat.sub_zero, List.take_length, hlen, List.drop_length, List.append_nil]
    exact hp₁
  | succ k ih =>
    intro p₁ p₂ hp₁ hp₂ hlen n hnk
    rcases eq_or_lt_of_le hnk with rfl | hlt
    · by_cases hm : k + 1 ≤ p₁.length
      · let idx := p₁.length - (k + 1)
        have hidx_lt₁ : idx < p₁.length := by omega
        have hidx_lt₂ : idx < p₂.length := by omega
        have hsucc_eq : idx + 1 = p₁.length - k := by omega
        let q := p₁.take (idx + 1) ++ p₂.drop (idx + 1)
        have hq_mem : q ∈ R.routes h := by
          dsimp [q]; rw [hsucc_eq]; exact ih hp₁ hp₂ hlen k le_rfl
        have hq_eq : q = p₁.take idx ++ (p₁[idx] :: p₂.drop (idx + 1)) := by
          dsimp [q]
          rw [List.take_add_one, List.getElem?_eq_getElem hidx_lt₁, Option.toList_some,
            List.append_assoc]
          rfl
        have hq_len : q.length = p₁.length := by
          dsimp [q]; simp [hlen]; omega
        have hidx_lt_q : idx < q.length := by omega
        have hO : R.origin h = O := hOD.origin_eq h
        have hD : R.destination h = D := hOD.destination_eq h
        have hwq := hO ▸ hD ▸ (R.routes_isDirectedPath h q hq_mem).walk
        have hw₂ := hO ▸ hD ▸ (R.routes_isDirectedPath h p₂ hp₂).walk
        have hWVq₂ : walkVertices R.graph O q = walkVertices R.graph O p₂ := by
          simpa [hO] using hii h q hq_mem p₂ hp₂
        have hsd_q := walk_elem_src_dst hwq hidx_lt_q
        have hsd_₂ := walk_elem_src_dst hw₂ hidx_lt₂
        have hsrc : R.graph.src q[idx] = R.graph.src p₂[idx] := by
          rw [hsd_q.1, hsd_₂.1]
          exact List.getElem_of_eq hWVq₂ (by simp; omega)
        have hdst : R.graph.tgt q[idx] = R.graph.tgt p₂[idx] := by
          rw [hsd_q.2, hsd_₂.2]
          exact List.getElem_of_eq hWVq₂ (by simp; omega)
        have hset : q.set idx p₂[idx] ∈ R.routes h :=
          hexch h q hq_mem p₂ hp₂ ⟨idx, hidx_lt_q⟩ ⟨idx, hidx_lt₂⟩ hsrc hdst
        have hset_eq : q.set idx p₂[idx] = p₁.take idx ++ p₂.drop idx := by
          rw [set_eq_take_cons_drop q idx p₂[idx] hidx_lt_q]
          have htake_q : q.take idx = p₁.take idx := by
            rw [hq_eq, List.take_append_of_le_length (by simp; omega)]
            simp [List.take_take]
          have hdrop_q : q.drop (idx + 1) = p₂.drop (idx + 1) := by
            dsimp [q]
            have hl : (p₁.take (idx + 1)).length = idx + 1 :=
              List.length_take_of_le (by omega)
            rw [List.drop_append, hl, Nat.sub_self, List.drop_eq_nil_of_le hl.le, List.nil_append,
              List.drop_zero]
          rw [htake_q, hdrop_q, ← List.drop_eq_getElem_cons hidx_lt₂]
        simpa [idx, hset_eq] using hset
      · have h0 : p₁.length - (k + 1) = 0 := by omega
        rw [h0]; simpa using hp₂
    · exact ih hp₁ hp₂ hlen n (Nat.lt_succ_iff.mp hlt)

/-- Remark 29: On a series-parallel constrained routing game satisfying condition (ii)
(`HasFixedVertexSequence`), condition (iii) (`HasEdgeExchangeClosure`) is equivalent to path
splicing closure (`HasPathSplicingClosure`). -/
theorem hasPathSplicingClosure_iff_hasEdgeExchangeClosure [DecidableEq E]
    (R : ConstrainedRoutingGame V E H) {O D : V}
    (hOD : R.IsCommonOD O D) (hSP : IsSeriesParallelGraph R.graph O D)
    (hii : R.HasFixedVertexSequence) :
    R.HasPathSplicingClosure ↔ R.HasEdgeExchangeClosure := by
  rw [isSeriesParallelGraph_def] at hSP
  constructor
  · intro hsplic h p₁ hp₁ p₂ hp₂ i j hsrc hdst
    have hO : R.origin h = O := hOD.origin_eq h
    have hD : R.destination h = D := hOD.destination_eq h
    have hw₁ : IsDirectedWalk R.graph O D p₁ := hO ▸ hD ▸ (R.routes_isDirectedPath h p₁ hp₁).walk
    have hw₂ : IsDirectedWalk R.graph O D p₂ := hO ▸ hD ▸ (R.routes_isDirectedPath h p₂ hp₂).walk
    have hWV : walkVertices R.graph O p₁ = walkVertices R.graph O p₂ := by
      simpa [hO] using hii h p₁ hp₁ p₂ hp₂
    have hnd₁ : (walkVertices R.graph O p₁).Nodup :=
      hSP.walkVertices_nodup (fun _ _ ↦ Set.mem_univ _) hw₁
    have hlen : p₁.length = p₂.length := by
      have h' := congrArg List.length hWV
      simpa using h'
    have hsd₁ := walk_elem_src_dst hw₁ i.2
    have hsd₂ := walk_elem_src_dst hw₂ j.2
    have hi_wv : i.1 < (walkVertices R.graph O p₁).length := by simp
    have hj_wv₂ : j.1 < (walkVertices R.graph O p₂).length := by simp
    have hj_wv₁ : j.1 < (walkVertices R.graph O p₁).length := by simp [hlen]
    have hij_src : (walkVertices R.graph O p₁)[i.1]'hi_wv =
        (walkVertices R.graph O p₁)[j.1]'hj_wv₁ := by
      calc
        (walkVertices R.graph O p₁)[i.1]'hi_wv
          = R.graph.src p₁[i.1] := hsd₁.1.symm
        _ = R.graph.src p₂[j.1] := hsrc
        _ = (walkVertices R.graph O p₂)[j.1]'hj_wv₂ := hsd₂.1
        _ = (walkVertices R.graph O p₁)[j.1]'hj_wv₁ :=
            List.getElem_of_eq hWV.symm hj_wv₂
    have hij : i.1 = j.1 := hnd₁.getElem_inj_iff.mp hij_src
    have hj_lt : i.1 < p₂.length := hij ▸ j.2
    have hset : p₁.set i.1 p₂[i.1] ∈ R.routes h :=
      set_mem_routes_of_splicing R hOD hii hsplic hp₁ hp₂ i.2 hj_lt
    simpa [hij] using hset
  · intro hexch h p₁ hp₁ p₂ hp₂ a₁ b₁ a₂ b₂ v hp₁_eq hp₂_eq ha₁ _ ha₂ _
    have hO : R.origin h = O := hOD.origin_eq h
    have hD : R.destination h = D := hOD.destination_eq h
    have hw₁ : IsDirectedWalk R.graph O D p₁ := hO ▸ hD ▸ (R.routes_isDirectedPath h p₁ hp₁).walk
    have hWV : walkVertices R.graph O p₁ = walkVertices R.graph O p₂ := by
      simpa [hO] using hii h p₁ hp₁ p₂ hp₂
    have hnd₁ : (walkVertices R.graph O p₁).Nodup :=
      hSP.walkVertices_nodup (fun _ _ ↦ Set.mem_univ _) hw₁
    have ha_len : a₁.length = a₂.length :=
      walk_same_prefix_len_of_walkVertices_eq (hp₁_eq ▸ hnd₁)
        (hO ▸ ha₁) (hO ▸ ha₂) (hp₁_eq ▸ hp₂_eq ▸ hWV)
    have hp_len : p₁.length = p₂.length := by
      have := congrArg List.length hWV
      simpa using this
    have hmain := splice_suffix_of_exchange R hOD hii hexch (k := b₁.length)
      hp₁ hp₂ hp_len b₁.length le_rfl
    have hlen_sub : p₁.length - b₁.length = a₁.length := by
      rw [hp₁_eq, List.length_append]; omega
    rw [hlen_sub] at hmain
    have htake₁ : p₁.take a₁.length = a₁ := by
      rw [hp₁_eq]; exact List.take_left' rfl
    have hdrop₂ : p₂.drop a₁.length = b₂ := by
      rw [hp₂_eq, ha_len]; exact List.drop_left' rfl
    simpa [htake₁, hdrop₂] using hmain

end ConstrainedRoutingGame

attribute [nolint defsWithUnderscore] ConstrainedRoutingGame.HasFixedVertexSequence
  ConstrainedRoutingGame.HasEdgeExchangeClosure ConstrainedRoutingGame.HasPathSplicingClosure

end Papers.arxiv_2308_00434

