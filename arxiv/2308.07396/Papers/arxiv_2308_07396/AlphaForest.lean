module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: René Brandenberg, Paul Stursberg, "Extremal
   solutions for Network Flow with Differential Constraints -- A Generalization of Spanning
   Trees", arXiv:2308.07396v1, https://arxiv.org/abs/2308.07396v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2308_07396.AlphaForestDefs

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Existence of Conforming Alpha-Trees for Extremal Differential Flows

Formalization of the main alpha-tree existence theorem from Section 2 of Brandenberg and Stursberg,
*Extremal solutions for Network Flow with Differential Constraints -- A Generalization of Spanning
Trees* (`arXiv:2308.07396v1`), building on `Papers.arxiv_2308_07396.AlphaForestDefs`.

## Main declarations

- `Papers.arxiv_2308_07396.nodalAdmittanceMatrix_apply_of_ne`,
  `Papers.arxiv_2308_07396.nodalAdmittanceMatrix_apply_lt_zero_iff`: off-diagonal sign and
  adjacency characterization of the nodal admittance matrix `A * Bᵀ`.
- `Papers.arxiv_2308_07396.acyclic_edgeInducedGraph_of_linearIndependent_rows`,
  `Papers.arxiv_2308_07396.lem_at_matrix`: component-admittance matrix construction and sign
  structure from a full-rank active constraint system.
- `Papers.arxiv_2308_07396.bipartiteEdgesGraph`,
  `Papers.arxiv_2308_07396.bipartiteNeighborSet`,
  `Papers.arxiv_2308_07396.lem_at_graph`: bipartite graph augmentation lemma yielding a spanning
  tree on components and active vertices.
- `Papers.arxiv_2308_07396.exists_isAlphaTree_conformsWith_of_mem_extremePoints`: existence of a
  conforming alpha-tree for every extreme point of `Q_f(G)`.
- Concrete benchmark witnesses on `k2Network` and `wheatstoneNetwork`.

## Source correspondence

Section 2 of `Paper-Flows.tex`:
- `lem:at-matrix`: `lem_at_matrix`.
- `lem:at-graph`: `lem_at_graph`.
- `thm:alpha-tree-ex`: `exists_isAlphaTree_conformsWith_of_mem_extremePoints`.
- Benchmark witnesses: instantiations on `k2Network` and `wheatstoneNetwork`.

## Formalization notes

None (`lem:at-graph` takes the tacit `W'.Nonempty` condition on `W' ⊆ W` directly in its
signature).
-/

@[expose] public section

open Matrix

namespace Papers.arxiv_2308_07396

/-! ### 1. The Component-Admittance Matrix Lemma -/

section AtMatrix

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

private lemma row_rank_eq_card_implies_linearIndependent {m n : Type*} [Fintype m] [Fintype n]
    (M : Matrix m n ℝ) (h : M.rank = Fintype.card m) : LinearIndependent ℝ M.row := by
  rw [Matrix.rank_eq_finrank_span_row] at h
  exact linearIndependent_iff_card_eq_finrank_span.mpr (by rw [Set.finrank, h])

private lemma sum_lt_zero_of_nonpos_of_neg {ι : Type*} (s : Finset ι)
    (f : ι → ℝ) (hle : ∀ i ∈ s, f i ≤ 0) {j : ι} (hj : j ∈ s) (hneg : f j < 0) :
    ∑ i ∈ s, f i < 0 := by
  classical
  rw [← Finset.add_sum_erase _ _ hj]
  have hrest : ∑ i ∈ s.erase j, f i ≤ 0 :=
    Finset.sum_nonpos fun i hi ↦ hle i (Finset.mem_erase.mp hi).2
  linarith

private noncomputable def walkRowCoeff (G : Network V E) (S : Finset E) :
    ∀ {u v : V}, (edgeInducedGraph G S).Walk u v → S → ℝ
  | _, _, .nil, _ => 0
  | a, _, .cons hadj p, e =>
    let e₀ : E := Classical.choose hadj.2
    let he₀ : e₀ ∈ S := (Classical.choose_spec hadj.2).1
    let sgn : ℝ := if G.src e₀ = a then 1 else -1
    (Pi.single (⟨e₀, he₀⟩ : S) (sgn / G.b e₀) : S → ℝ) e + walkRowCoeff G S p e

private lemma walkRowCoeff_sum_row (G : Network V E) (S : Finset E) {u v : V}
    (p : (edgeInducedGraph G S).Walk u v) :
    ∑ e : S, walkRowCoeff G S p e • (G.elasticityMatrixᵀ).row e.1 =
      fun x : V ↦ (if x = v then (1 : ℝ) else 0) - (if x = u then 1 else 0) := by
  induction p with
  | nil =>
    ext x
    simp [walkRowCoeff]
  | @cons a b c hadj p ih =>
    let e₀ : E := Classical.choose hadj.2
    have hspec := Classical.choose_spec hadj.2
    have he₀ : e₀ ∈ S := hspec.1
    let sgn : ℝ := if G.src e₀ = a then 1 else -1
    have hstep : (sgn / G.b e₀) • (G.elasticityMatrixᵀ).row e₀ =
        fun x : V ↦ (if x = b then (1 : ℝ) else 0) - (if x = a then 1 else 0) := by
      ext x
      have hb0 : G.b e₀ ≠ 0 := (G.hb e₀).ne'
      simp only [Pi.smul_apply, Matrix.row_apply, Matrix.transpose_apply,
        G.elasticityMatrix_apply, smul_eq_mul]
      rcases hspec.2 with ⟨hs, hd⟩ | ⟨hs, hd⟩
      · have hsgn : sgn = 1 := ite_eq_left_iff.mpr fun h ↦ absurd hs h
        rw [hsgn, hs, hd]
        by_cases hxb : x = b <;> by_cases hxa : x = a
        · exact absurd (hxa.symm.trans hxb) hadj.ne
        · simp [hxb, hadj.ne.symm, hb0]
        · simp [hxa, hadj.ne, hb0]
        · simp [hxb, hxa]
      · have hne : G.src e₀ ≠ a := by rw [hs]; exact hadj.ne.symm
        have hsgn : sgn = -1 := ite_eq_right_iff.mpr fun h ↦ absurd h hne
        rw [hsgn, hs, hd]
        by_cases hxb : x = b <;> by_cases hxa : x = a
        · exact absurd (hxa.symm.trans hxb) hadj.ne
        · simp [hxb, hadj.ne.symm, hb0]
        · simp [hxa, hadj.ne, hb0]
        · simp [hxb, hxa]
    ext x
    have hdecomp : ∀ e : S, walkRowCoeff G S (.cons hadj p) e • (G.elasticityMatrixᵀ).row e.1 =
        (Pi.single (⟨e₀, he₀⟩ : S) (sgn / G.b e₀) : S → ℝ) e • (G.elasticityMatrixᵀ).row e.1 +
        walkRowCoeff G S p e • (G.elasticityMatrixᵀ).row e.1 := fun e ↦ by
      simp only [walkRowCoeff]; exact add_smul _ _ _
    have hsing : (∑ e : S, (Pi.single (⟨e₀, he₀⟩ : S) (sgn / G.b e₀) : S → ℝ) e •
        (G.elasticityMatrixᵀ).row e.1) x = ((sgn / G.b e₀) • (G.elasticityMatrixᵀ).row e₀) x := by
      rw [Finset.sum_apply, Finset.sum_eq_single (⟨e₀, he₀⟩ : S)]
      · simp
      · intro e _ hne; simp [Pi.single_eq_of_ne hne]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    simp_rw [hdecomp, Finset.sum_add_distrib, Pi.add_apply, hsing, hstep, ih]
    ring

private lemma walkRowCoeff_eq_zero_of_notMem_edges (G : Network V E) (S : Finset E) {u v : V}
    (p : (edgeInducedGraph G S).Walk u v) {e : S}
    (hnot : s(G.src e.1, G.dst e.1) ∉ p.edges) : walkRowCoeff G S p e = 0 := by
  induction p with
  | nil => simp [walkRowCoeff]
  | @cons a b c hadj p ih =>
    simp only [SimpleGraph.Walk.edges_cons, List.mem_cons, not_or] at hnot
    let e₀ : E := Classical.choose hadj.2
    have hspec := Classical.choose_spec hadj.2
    have he₀_eq : s(G.src e₀, G.dst e₀) = s(a, b) := by
      rw [Sym2.eq_iff]
      rcases hspec.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> [exact Or.inl ⟨h1, h2⟩; exact Or.inr ⟨h1, h2⟩]
    have hne : (⟨e₀, hspec.1⟩ : S) ≠ e := fun h ↦ hnot.1 (by
      have hval : e₀ = e.1 := congrArg Subtype.val h
      rw [← hval, he₀_eq])
    change (Pi.single (⟨e₀, hspec.1⟩ : S) _ : S → ℝ) e + walkRowCoeff G S p e = 0
    rw [Pi.single_eq_of_ne hne.symm, zero_add]
    exact ih hnot.2

/-- Linear independence of the active rows `(Bᵀ)_{S}` implies `edgeInducedGraph G S` is acyclic. -/
theorem acyclic_edgeInducedGraph_of_linearIndependent_rows (G : Network V E) (S : Finset E)
    (hli : LinearIndependent ℝ ((G.elasticityMatrixᵀ).submatrix (fun e : S ↦ e.1) id).row) :
    (edgeInducedGraph G S).IsAcyclic := by
  intro v c hc
  cases c with
  | nil => exact hc.not_nil .nil
  | @cons _ w _ hadj p =>
    have hsum : ∑ e : S, walkRowCoeff G S (.cons hadj p) e •
        ((G.elasticityMatrixᵀ).submatrix (fun e : S ↦ e.1) id).row e = 0 := by
      ext x
      have hx := congrFun (walkRowCoeff_sum_row G S (.cons hadj p)) x
      simpa [sub_self] using hx
    have hcoeff0 := (Fintype.linearIndependent_iff.mp hli) (walkRowCoeff G S (.cons hadj p)) hsum
    let e₀ : E := Classical.choose hadj.2
    have hspec := Classical.choose_spec hadj.2
    have hnodup := hc.isTrail.edges_nodup
    simp only [SimpleGraph.Walk.edges_cons, List.nodup_cons] at hnodup
    have he₀_edge : s(G.src e₀, G.dst e₀) = s(v, w) := by
      rw [Sym2.eq_iff]
      rcases hspec.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> [exact Or.inl ⟨h1, h2⟩; exact Or.inr ⟨h1, h2⟩]
    have hp0 := walkRowCoeff_eq_zero_of_notMem_edges G S p (e := ⟨e₀, hspec.1⟩)
      (he₀_edge ▸ hnodup.1)
    have hval := hcoeff0 ⟨e₀, hspec.1⟩
    change (Pi.single (⟨e₀, hspec.1⟩ : S) _ : S → ℝ) ⟨e₀, hspec.1⟩ +
        walkRowCoeff G S p ⟨e₀, hspec.1⟩ = 0 at hval
    rw [Pi.single_eq_same, hp0, add_zero] at hval
    have hsgn : (if G.src e₀ = v then (1 : ℝ) else -1) ≠ 0 := by split_ifs <;> norm_num
    exact div_ne_zero hsgn (G.hb e₀).ne' hval

/-- Off-diagonal entries of `A * Bᵀ`: `-b_e` when `u` and `w` are joined by `e`, else `0`. -/
theorem nodalAdmittanceMatrix_apply_of_ne (G : Network V E) {u w : V} (hne : u ≠ w) :
    G.nodalAdmittanceMatrix u w =
      ∑ e : E, if (G.src e = u ∧ G.dst e = w) ∨ (G.src e = w ∧ G.dst e = u)
        then -G.b e else 0 := by
  rw [Network.nodalAdmittanceMatrix_def, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  simp only [Network.incidenceMatrix_apply, Matrix.transpose_apply, Network.elasticityMatrix_apply]
  by_cases hsu : G.src e = u
  · by_cases hdw : G.dst e = w
    · have hud : u ≠ G.dst e := by rw [← hsu]; exact G.noLoop e
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hud,
        ite_eq_left_iff.mpr fun h ↦ absurd hsu.symm h,
        ite_eq_left_iff.mpr fun h ↦ absurd hdw.symm h,
        ite_eq_left_iff.mpr fun h ↦ absurd (Or.inl ⟨hsu, hdw⟩) h]
      ring
    · by_cases hsw : G.src e = w
      · exact absurd (hsu.symm.trans hsw) hne
      · have hnone : ¬((G.src e = u ∧ G.dst e = w) ∨ (G.src e = w ∧ G.dst e = u)) := by
          rintro (⟨_, hd⟩ | ⟨hs, _⟩) <;> [exact hdw hd; exact hsw hs]
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h (ne_comm.mp hdw),
          ite_eq_right_iff.mpr fun h ↦ absurd h (ne_comm.mp hsw),
          ite_eq_right_iff.mpr fun h ↦ absurd h hnone]
        ring
  · by_cases hdu : G.dst e = u
    · by_cases hsw : G.src e = w
      · have hwd : w ≠ G.dst e := by rw [hdu]; exact hne.symm
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hdu.symm h,
          ite_eq_right_iff.mpr fun h ↦ absurd h (ne_comm.mp hsu),
          ite_eq_right_iff.mpr fun h ↦ absurd h hwd,
          ite_eq_left_iff.mpr fun h ↦ absurd hsw.symm h,
          ite_eq_left_iff.mpr fun h ↦ absurd (Or.inr ⟨hsw, hdu⟩) h]
        ring
      · have hwd : w ≠ G.dst e := by rw [hdu]; exact hne.symm
        have hnone : ¬((G.src e = u ∧ G.dst e = w) ∨ (G.src e = w ∧ G.dst e = u)) := by
          rintro (⟨hs, _⟩ | ⟨hs, _⟩) <;> [exact hsu hs; exact hsw hs]
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hwd,
          ite_eq_right_iff.mpr fun h ↦ absurd h (ne_comm.mp hsw),
          ite_eq_right_iff.mpr fun h ↦ absurd h hnone]
        ring
    · have hnone : ¬((G.src e = u ∧ G.dst e = w) ∨ (G.src e = w ∧ G.dst e = u)) := by
        rintro (⟨hs, _⟩ | ⟨_, hd⟩) <;> [exact hsu hs; exact hdu hd]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h (ne_comm.mp hdu),
        ite_eq_right_iff.mpr fun h ↦ absurd h (ne_comm.mp hsu),
        ite_eq_right_iff.mpr fun h ↦ absurd h hnone]
      ring

/-- Sign characterization of off-diagonal entries of `A * Bᵀ`. -/
theorem nodalAdmittanceMatrix_apply_lt_zero_iff (G : Network V E) {u w : V} (hne : u ≠ w) :
    G.nodalAdmittanceMatrix u w < 0 ↔ (underlyingSimpleGraph G.src G.dst).Adj u w := by
  rw [nodalAdmittanceMatrix_apply_of_ne G hne, underlyingSimpleGraph_adj]
  constructor
  · intro hlt
    refine ⟨hne, ?_⟩
    by_contra hnone
    push Not at hnone
    have hzero : (∑ e : E, if (G.src e = u ∧ G.dst e = w) ∨ (G.src e = w ∧ G.dst e = u)
        then -G.b e else 0) = 0 :=
      Finset.sum_eq_zero fun e _ ↦ ite_eq_right_iff.mpr fun h ↦ by
        exfalso
        rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact (hnone e).1 h1 h2
        · exact (hnone e).2 h1 h2
    linarith
  · rintro ⟨_, e, he⟩
    rw [Finset.sum_eq_single e]
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd he h]; exact neg_lt_zero.mpr (G.hb e)
    · intro e' _ hne'
      refine ite_eq_right_iff.mpr fun he' ↦ absurd ?_ hne'
      rcases he with ⟨hs, hd⟩ | ⟨hs, hd⟩ <;> rcases he' with ⟨hs', hd'⟩ | ⟨hs', hd'⟩
      · exact G.antiSymm e' e (Or.inl ⟨hs'.trans hs.symm, hd'.trans hd.symm⟩)
      · exact G.antiSymm e' e (Or.inr ⟨hs'.trans hd.symm, hd'.trans hs.symm⟩)
      · exact G.antiSymm e' e (Or.inr ⟨hs'.trans hd.symm, hd'.trans hs.symm⟩)
      · exact G.antiSymm e' e (Or.inl ⟨hs'.trans hs.symm, hd'.trans hd.symm⟩)
    · intro hmem; exact absurd (Finset.mem_univ e) hmem

/-- Every off-diagonal entry of `A * Bᵀ` is nonpositive. -/
theorem nodalAdmittanceMatrix_apply_nonpos_of_ne (G : Network V E) {u w : V} (hne : u ≠ w) :
    G.nodalAdmittanceMatrix u w ≤ 0 := by
  rw [nodalAdmittanceMatrix_apply_of_ne G hne]
  exact Finset.sum_nonpos fun e _ ↦ by
    split_ifs <;> [exact neg_nonpos.mpr (G.hb e).le; exact le_rfl]

/-- Row sums of `A * Bᵀ` vanish. -/
theorem sum_nodalAdmittanceMatrix_row (G : Network V E) (u : V) :
    ∑ w : V, G.nodalAdmittanceMatrix u w = 0 := by
  rw [Network.nodalAdmittanceMatrix_def, G.nodalAdmittanceMatrix_eq_busSusceptance]
  exact ElectricalNetwork.sum_busSusceptanceMatrix_row G.src G.dst G.b u

/-- Component-admittance matrix lemma (`lem:at-matrix`): if `E*` and `V*` have total size
`|V| - 1` and full rank `|V| - 1`, then `(V, E*)` is acyclic with `|V*| + 1` connected components
and admits a `V* × ConnectedComponent` matrix `C` with `C *ᵥ 1 = 0`, `rank C = |V*|`, and exact
sign entries determined by component membership and graph adjacency. -/
theorem lem_at_matrix (G : Network V E) (V_star : Finset V) (E_star : Finset E)
    (hcard : E_star.card + V_star.card = Fintype.card V - 1)
    (hrank : (activeConstraintMatrix G E_star V_star).rank = Fintype.card V - 1) :
    (edgeInducedGraph G E_star).IsAcyclic ∧
      Fintype.card (edgeInducedGraph G E_star).ConnectedComponent = V_star.card + 1 ∧
      ∃ C : Matrix V_star (edgeInducedGraph G E_star).ConnectedComponent ℝ,
        C *ᵥ (fun _ ↦ 1) = 0 ∧
        C.rank = V_star.card ∧
        ∀ (v : V_star) (S : (edgeInducedGraph G E_star).ConnectedComponent),
          (0 < C v S ↔ v.1 ∈ S) ∧
          (C v S < 0 ↔ v.1 ∉ S ∧ ∃ u ∈ S, (underlyingSimpleGraph G.src G.dst).Adj v.1 u) ∧
          (C v S = 0 ↔ v.1 ∉ S ∧ ¬∃ u ∈ S, (underlyingSimpleGraph G.src G.dst).Adj v.1 u) := by
  classical
  have : Nonempty V := G.nonempty_vertex
  let M := activeConstraintMatrix G E_star V_star
  have hrow_card : Fintype.card (E_star ⊕ V_star) = Fintype.card V - 1 := by
    simp only [Fintype.card_sum, Fintype.card_coe]; exact hcard
  have hli_all : LinearIndependent ℝ M.row :=
    row_rank_eq_card_implies_linearIndependent M (hrank.trans hrow_card.symm)
  have hli_edges :
      LinearIndependent ℝ ((G.elasticityMatrixᵀ).submatrix (fun e : E_star ↦ e.1) id).row := by
    have hrow_eq : ((G.elasticityMatrixᵀ).submatrix (fun e : E_star ↦ e.1) id).row =
        M.row ∘ Sum.inl := by ext e x; rfl
    rw [hrow_eq]
    exact hli_all.comp Sum.inl Sum.inl_injective
  have hacyc : (edgeInducedGraph G E_star).IsAcyclic :=
    acyclic_edgeInducedGraph_of_linearIndependent_rows G E_star hli_edges
  have hcomp_card :
      Fintype.card (edgeInducedGraph G E_star).ConnectedComponent = V_star.card + 1 := by
    have hc := card_add_card_connectedComponent_of_isAcyclic G hacyc
    have hV : 1 ≤ Fintype.card V := Fintype.card_pos
    omega
  let G_star := edgeInducedGraph G E_star
  let C : Matrix V_star G_star.ConnectedComponent ℝ :=
    Matrix.of fun v S ↦ ∑ w : V, if w ∈ S then G.nodalAdmittanceMatrix v.1 w else 0
  have hC_one : C *ᵥ (fun _ ↦ 1) = 0 := by
    ext v
    simp only [mulVec, dotProduct, mul_one, Pi.zero_apply, C, Matrix.of_apply]
    have hpart : ∀ w : V, (∑ S : G_star.ConnectedComponent,
        if w ∈ S then G.nodalAdmittanceMatrix v.1 w else 0) = G.nodalAdmittanceMatrix v.1 w := by
      intro w
      rw [Finset.sum_eq_single (G_star.connectedComponentMk w)]
      · exact ite_eq_left_iff.mpr fun h ↦
          absurd SimpleGraph.ConnectedComponent.connectedComponentMk_mem h
      · intro S _ hne
        exact ite_eq_right_iff.mpr fun hw ↦
          absurd ((SimpleGraph.ConnectedComponent.mem_supp_iff S w).mp hw).symm hne
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    rw [Finset.sum_comm]
    simp_rw [hpart]
    exact sum_nodalAdmittanceMatrix_row G v.1
  have hC_ker : ∀ y : G_star.ConnectedComponent → ℝ, C *ᵥ y = 0 → ∃ c : ℝ, y = fun _ ↦ c := by
    intro y hy
    let ψ : V → ℝ := fun w ↦ y (G_star.connectedComponentMk w)
    have hMψ : M *ᵥ ψ = 0 := by
      rw [show M = activeConstraintMatrix G E_star V_star from rfl,
        activeConstraintMatrix_def, Matrix.fromRows_mulVec]
      ext x
      rcases x with e | v
      · change (G.elasticityMatrixᵀ *ᵥ ψ) e.1 = 0
        rw [G.elasticityMatrix_transpose_mulVec_apply]
        have hmk : G_star.connectedComponentMk (G.dst e.1) =
            G_star.connectedComponentMk (G.src e.1) :=
          SimpleGraph.ConnectedComponent.sound (edgeInducedGraph_adj_of_mem G e.2).symm.reachable
        simp [ψ, hmk]
      · change (G.nodalAdmittanceMatrix *ᵥ ψ) v.1 = 0
        have hrow : (∑ S : G_star.ConnectedComponent,
            (∑ w : V, if w ∈ S then G.nodalAdmittanceMatrix v.1 w else 0) * y S) = 0 := by
          simpa [C, mulVec, dotProduct] using congrFun hy v
        rw [← hrow]
        simp only [Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun w _ ↦ ?_
        rw [Finset.sum_eq_single (G_star.connectedComponentMk w)]
        · rw [ite_eq_left_iff.mpr fun h ↦
            absurd SimpleGraph.ConnectedComponent.connectedComponentMk_mem h]
        · intro S _ hne
          have hnot : w ∉ S := fun hw ↦
            hne ((SimpleGraph.ConnectedComponent.mem_supp_iff S w).mp hw).symm
          have hite : (if w ∈ S then G.nodalAdmittanceMatrix v.1 w else 0) = 0 :=
            ite_eq_right_iff.mpr fun hw ↦ absurd hw hnot
          rw [hite, zero_mul]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
    have hBψ := ((activeConstraintMatrix_rank_eq_iff_ker_const G E_star V_star).mp hrank) ψ hMψ
    obtain ⟨c, hc⟩ := ((G.kernel_equivalence ψ).out 2 4).mp hBψ
    exact ⟨c, funext fun S ↦ by rcases S.exists_rep with ⟨w, rfl⟩; exact congrFun hc w⟩
  have hC_rank : C.rank = V_star.card := by
    have : Nonempty G_star.ConnectedComponent :=
      SimpleGraph.nonempty_connectedComponent_iff.mpr G.nonempty_vertex
    have h1 := (rank_le_and_eq_iff_ker_const C (fun c ↦ by
      have hsm : (fun _ : G_star.ConnectedComponent ↦ c) = c • (fun _ ↦ 1) := by ext; simp
      rw [hsm, Matrix.mulVec_smul, hC_one, smul_zero]) ‹_›).2.mpr hC_ker
    rw [hcomp_card] at h1
    omega
  have hC_li : LinearIndependent ℝ C.row :=
    row_rank_eq_card_implies_linearIndependent C (by simpa using hC_rank)
  have hneg_imp : ∀ (v : V_star) (S : G_star.ConnectedComponent),
      v.1 ∉ S → (∃ u ∈ S, (underlyingSimpleGraph G.src G.dst).Adj v.1 u) → C v S < 0 := by
    intro v S hv ⟨u, hu, hadj⟩
    refine sum_lt_zero_of_nonpos_of_neg Finset.univ _ (fun w _ ↦ ?_) (Finset.mem_univ u) ?_
    · split_ifs with hw
      · exact nodalAdmittanceMatrix_apply_nonpos_of_ne G (fun heq ↦ hv (heq ▸ hw))
      · exact le_rfl
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hu h]
      exact (nodalAdmittanceMatrix_apply_lt_zero_iff G hadj.ne).mpr hadj
  have hzero_imp : ∀ (v : V_star) (S : G_star.ConnectedComponent),
      v.1 ∉ S → (¬∃ u ∈ S, (underlyingSimpleGraph G.src G.dst).Adj v.1 u) → C v S = 0 := by
    intro v S hv hnone
    refine Finset.sum_eq_zero fun w _ ↦ ?_
    split_ifs with hw
    · have hne : v.1 ≠ w := fun heq ↦ hv (heq ▸ hw)
      have hnadj : ¬(underlyingSimpleGraph G.src G.dst).Adj v.1 w := fun h ↦ hnone ⟨w, hw, h⟩
      exact le_antisymm (nodalAdmittanceMatrix_apply_nonpos_of_ne G hne)
        (not_lt.mp ((nodalAdmittanceMatrix_apply_lt_zero_iff G hne).not.mpr hnadj))
    · rfl
  have hpos_imp : ∀ (v : V_star) (S : G_star.ConnectedComponent), v.1 ∈ S → 0 < C v S := by
    intro v S hv
    have hsum0 : ∑ T : G_star.ConnectedComponent, C v T = 0 := by
      simpa [mulVec, dotProduct] using congrFun hC_one v
    have hother : ∀ T : G_star.ConnectedComponent, T ≠ S → C v T ≤ 0 := fun T hne ↦ by
      have hvT : v.1 ∉ T :=
        fun hv' ↦ hne (SimpleGraph.ConnectedComponent.eq_of_common_vertex hv' hv)
      by_cases hadj : ∃ u ∈ T, (underlyingSimpleGraph G.src G.dst).Adj v.1 u
      · exact (hneg_imp v T hvT hadj).le
      · exact (hzero_imp v T hvT hadj).le
    have hne0 : ∃ T : G_star.ConnectedComponent, C v T ≠ 0 := by
      by_contra h0; push Not at h0; exact hC_li.ne_zero v (funext h0)
    rcases hne0 with ⟨T, hT⟩
    by_cases hTS : T = S
    · subst hTS
      rcases lt_or_gt_of_ne hT with hlt | hgt
      · exfalso
        have hle_sum : ∑ T' : G_star.ConnectedComponent, C v T' ≤ C v T := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ T)]
          have hrest : ∑ T' ∈ Finset.univ.erase T, C v T' ≤ 0 :=
            Finset.sum_nonpos fun T' hT' ↦ hother T' (Finset.mem_erase.mp hT').1
          linarith
        linarith
      · exact hgt
    · have hsplit := Finset.add_sum_erase Finset.univ (fun T' ↦ C v T') (Finset.mem_univ S)
      have hrest := sum_lt_zero_of_nonpos_of_neg (Finset.univ.erase S) (fun T' ↦ C v T')
        (fun T' hT' ↦ hother T' (Finset.mem_erase.mp hT').1)
        (Finset.mem_erase.mpr ⟨hTS, Finset.mem_univ T⟩) (lt_of_le_of_ne (hother T hTS) hT)
      linarith
  refine ⟨hacyc, hcomp_card, C, hC_one, hC_rank, fun v S ↦ ⟨⟨fun hgt ↦ ?_, hpos_imp v S⟩,
    ⟨fun hlt ↦ ?_, fun ⟨hv, hadj⟩ ↦ hneg_imp v S hv hadj⟩,
    ⟨fun heq ↦ ?_, fun ⟨hv, hnone⟩ ↦ hzero_imp v S hv hnone⟩⟩⟩
  · by_contra hv
    by_cases hadj : ∃ u ∈ S, (underlyingSimpleGraph G.src G.dst).Adj v.1 u
    · exact absurd (hneg_imp v S hv hadj) (not_lt_of_gt hgt)
    · exact absurd (hzero_imp v S hv hadj) hgt.ne'
  · by_cases hv : v.1 ∈ S
    · exact absurd (hpos_imp v S hv) (not_lt_of_gt hlt)
    · refine ⟨hv, ?_⟩
      by_contra hnone
      exact absurd (hzero_imp v S hv hnone) hlt.ne
  · by_cases hv : v.1 ∈ S
    · exact absurd heq (hpos_imp v S hv).ne'
    · refine ⟨hv, ?_⟩
      intro hadj
      exact absurd heq (hneg_imp v S hv hadj).ne

end AtMatrix

/-! ### 2. The Bipartite Augmentation Lemma -/

section AtGraph

/-- Undirected bipartite simple graph on `W ⊕ S` determined by edge pairs `A : Finset (W × S)`. -/
def bipartiteEdgesGraph {W S : Type*} (A : Finset (W × S)) : SimpleGraph (W ⊕ S) where
  Adj x y := ∃ p ∈ A, (x = Sum.inl p.1 ∧ y = Sum.inr p.2) ∨ (x = Sum.inr p.2 ∧ y = Sum.inl p.1)
  symm := ⟨fun _ _ ⟨p, hp, h⟩ ↦ ⟨p, hp, by rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto⟩⟩
  loopless := ⟨fun _ ⟨_, _, h⟩ ↦ by rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> cases h⟩

theorem bipartiteEdgesGraph_def {W S : Type*} (A : Finset (W × S)) :
    bipartiteEdgesGraph A =
      { Adj := fun x y ↦
          ∃ p ∈ A, (x = Sum.inl p.1 ∧ y = Sum.inr p.2) ∨ (x = Sum.inr p.2 ∧ y = Sum.inl p.1)
        symm := ⟨fun _ _ ⟨p, hp, h⟩ ↦ ⟨p, hp, by rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto⟩⟩
        loopless := ⟨fun _ ⟨_, _, h⟩ ↦ by rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> cases h⟩ } := rfl

@[simp, grind =]
theorem bipartiteEdgesGraph_adj {W S : Type*} (A : Finset (W × S)) (x y : W ⊕ S) :
    (bipartiteEdgesGraph A).Adj x y ↔
      ∃ p ∈ A, (x = Sum.inl p.1 ∧ y = Sum.inr p.2) ∨ (x = Sum.inr p.2 ∧ y = Sum.inl p.1) :=
  Iff.rfl

instance instDecidableRelBipartiteEdgesGraphAdj {W S : Type*} [DecidableEq W] [DecidableEq S]
    (A : Finset (W × S)) : DecidableRel (bipartiteEdgesGraph A).Adj :=
  fun x y ↦ inferInstanceAs
    (Decidable (∃ p ∈ A, (x = Sum.inl p.1 ∧ y = Sum.inr p.2) ∨ (x = Sum.inr p.2 ∧ y = Sum.inl p.1)))

/-- Right-hand neighborhood `N_A(W') ⊆ S` of a vertex subset `W' : Finset W`. -/
def bipartiteNeighborSet {W S : Type*} [Fintype S] [DecidableEq W] [DecidableEq S]
    (A : Finset (W × S)) (W' : Finset W) : Finset S :=
  Finset.univ.filter fun s ↦ ∃ w ∈ W', (w, s) ∈ A

theorem bipartiteNeighborSet_def {W S : Type*} [Fintype S] [DecidableEq W] [DecidableEq S]
    (A : Finset (W × S)) (W' : Finset W) :
    bipartiteNeighborSet A W' = Finset.univ.filter fun s ↦ ∃ w ∈ W', (w, s) ∈ A := rfl

@[simp, grind =]
theorem mem_bipartiteNeighborSet {W S : Type*} [Fintype S] [DecidableEq W] [DecidableEq S]
    (A : Finset (W × S)) (W' : Finset W) (s : S) :
    s ∈ bipartiteNeighborSet A W' ↔ ∃ w ∈ W', (w, s) ∈ A := by
  rw [bipartiteNeighborSet_def, Finset.mem_filter]; exact and_iff_right (Finset.mem_univ s)

private lemma bipartiteNeighborSet_mono_left {W S : Type*} [Fintype S] [DecidableEq W]
    [DecidableEq S] (A : Finset (W × S)) {W₁ W₂ : Finset W} (hW : W₁ ⊆ W₂) :
    bipartiteNeighborSet A W₁ ⊆ bipartiteNeighborSet A W₂ := by
  intro s hs; rw [mem_bipartiteNeighborSet] at hs ⊢
  rcases hs with ⟨w, hw, hmem⟩; exact ⟨w, hW hw, hmem⟩

private lemma bipartiteNeighborSet_union_left {W S : Type*} [Fintype S] [DecidableEq W]
    [DecidableEq S] (A : Finset (W × S)) (W₁ W₂ : Finset W) :
    bipartiteNeighborSet A (W₁ ∪ W₂) = bipartiteNeighborSet A W₁ ∪ bipartiteNeighborSet A W₂ := by
  ext s
  simp only [mem_bipartiteNeighborSet, Finset.mem_union]
  constructor
  · rintro ⟨w, hw | hw, hm⟩
    · exact Or.inl ⟨w, hw, hm⟩
    · exact Or.inr ⟨w, hw, hm⟩
  · rintro (⟨w, hw, hm⟩ | ⟨w, hw, hm⟩)
    · exact ⟨w, Or.inl hw, hm⟩
    · exact ⟨w, Or.inr hw, hm⟩

private lemma ncard_edgeSet_bipartiteEdgesGraph {W S : Type*} (A : Finset (W × S)) :
    (bipartiteEdgesGraph A).edgeSet.ncard = A.card := by
  have hinj : Function.Injective (fun p : W × S ↦ s(Sum.inl p.1, Sum.inr p.2)) := fun p₁ p₂ h ↦ by
    rw [Sym2.eq_iff] at h
    rcases h with ⟨h1, h2⟩ | ⟨h1, _⟩
    · exact Prod.ext (Sum.inl.inj h1) (Sum.inr.inj h2)
    · cases h1
  have heq : (bipartiteEdgesGraph A).edgeSet =
      (fun p : W × S ↦ s(Sum.inl p.1, Sum.inr p.2)) '' (A : Set (W × S)) := by
    ext x
    induction x using Sym2.ind with
    | _ u v =>
      simp only [SimpleGraph.mem_edgeSet, bipartiteEdgesGraph_adj, Set.mem_image, Finset.mem_coe]
      constructor
      · rintro ⟨p, hp, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
        · exact ⟨p, hp, rfl⟩
        · exact ⟨p, hp, Sym2.eq_swap⟩
      · rintro ⟨p, hp, h⟩
        rw [Sym2.eq_iff] at h
        rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨p, hp, Or.inl ⟨h1.symm, h2.symm⟩⟩
        · exact ⟨p, hp, Or.inr ⟨h2.symm, h1.symm⟩⟩
  rw [heq, Set.ncard_image_of_injective _ hinj, Set.ncard_coe_finset]

private lemma card_unique_fiber_eq {W S : Type*} [Fintype W] {A : Finset (W × S)}
    (hA : ∀ v : W, ∃! s : S, (v, s) ∈ A) : A.card = Fintype.card W := by
  classical
  choose f hf huniq using hA
  refine Finset.card_bij (fun p _ ↦ p.1) (fun _ _ ↦ Finset.mem_univ _) ?_
    (fun v _ ↦ ⟨(v, f v), hf v, rfl⟩)
  rintro ⟨v₁, s₁⟩ h1 ⟨v₂, s₂⟩ h2 heq
  dsimp only at heq; subst heq
  rw [huniq v₁ s₁ h1, huniq v₁ s₂ h2]

private lemma at_graph_erase_step {W S : Type*} [Fintype S] [DecidableEq W] [DecidableEq S]
    {R U₀ : Finset (W × S)} (hdisj₀ : Disjoint R U₀) (hR : ∀ v : W, ∃! s : S, (v, s) ∈ R)
    (hN₀ : ∀ W' : Finset W, W'.Nonempty → W'.card + 1 ≤ (bipartiteNeighborSet (R ∪ U₀) W').card)
    {v : W} {s_i s_other : S} (hsne : s_i ≠ s_other) (_hei : (v, s_i) ∈ U₀)
    (heo : (v, s_other) ∈ U₀) {W_i : Finset W} (hWine : W_i.Nonempty)
    (hlt : (bipartiteNeighborSet (R ∪ U₀.erase (v, s_i)) W_i).card < W_i.card + 1) :
    v ∈ W_i ∧ (bipartiteNeighborSet (R ∪ U₀.erase (v, s_i)) W_i).card = W_i.card ∧
      bipartiteNeighborSet (R ∪ U₀) (W_i.erase v) =
        bipartiteNeighborSet (R ∪ U₀.erase (v, s_i)) W_i := by
  let U_i := U₀.erase (v, s_i)
  have hvWi : v ∈ W_i := by
    by_contra hv_not
    have heq : bipartiteNeighborSet (R ∪ U_i) W_i = bipartiteNeighborSet (R ∪ U₀) W_i := by
      ext s
      simp only [mem_bipartiteNeighborSet, Finset.mem_union]
      refine exists_congr fun w ↦ and_congr_right fun hw ↦ ?_
      have hne_w : w ≠ v := fun heq ↦ hv_not (heq ▸ hw)
      simp only [U_i, Finset.mem_erase, Prod.mk.injEq, ne_eq, not_and]
      constructor
      · rintro (hr | ⟨_, hu⟩)
        · exact Or.inl hr
        · exact Or.inr hu
      · rintro (hr | hu)
        · exact Or.inl hr
        · exact Or.inr ⟨fun h1 ↦ absurd h1 hne_w, hu⟩
    have hge := hN₀ W_i hWine
    exact absurd hge (not_le_of_gt (by rwa [← heq]))
  have hsub_ins :
      bipartiteNeighborSet (R ∪ U₀) W_i ⊆ insert s_i (bipartiteNeighborSet (R ∪ U_i) W_i) := by
    intro s hs
    rcases (mem_bipartiteNeighborSet _ _ _).mp hs with ⟨w, hw, hmem⟩
    by_cases hss : s = s_i
    · exact Finset.mem_insert.mpr (Or.inl hss)
    · refine Finset.mem_insert_of_mem ((mem_bipartiteNeighborSet _ _ _).mpr ⟨w, hw, ?_⟩)
      rcases Finset.mem_union.mp hmem with hmr | hmu
      · exact Finset.mem_union_left _ hmr
      · exact Finset.mem_union_right _
          (Finset.mem_erase.mpr ⟨fun h ↦ hss (congrArg Prod.snd h), hmu⟩)
  have hge_0 := hN₀ W_i hWine
  have hle_0 := (Finset.card_le_card hsub_ins).trans (Finset.card_insert_le _ _)
  have hcard_i : (bipartiteNeighborSet (R ∪ U_i) W_i).card = W_i.card := by
    have hlt' : (bipartiteNeighborSet (R ∪ U_i) W_i).card < W_i.card + 1 := hlt
    omega
  have hW_erase_ne : (W_i.erase v).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hW_sing : W_i = {v} := Finset.eq_singleton_iff_unique_mem.mpr
      ⟨hvWi, fun w hw ↦ by_contra fun hne ↦ by
        have := Finset.mem_erase.mpr ⟨hne, hw⟩; rw [hemp] at this; simp at this⟩
    obtain ⟨r, hrR, _⟩ := hR v
    have heso_Ui : (v, s_other) ∈ U_i :=
      Finset.mem_erase.mpr ⟨fun h ↦ hsne (congrArg Prod.snd h).symm, heo⟩
    have hr_ne_so : r ≠ s_other := fun heq ↦
      Finset.disjoint_left.mp hdisj₀ (heq ▸ hrR) heo
    have hsub2 : ({r, s_other} : Finset S) ⊆ bipartiteNeighborSet (R ∪ U_i) W_i := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact (mem_bipartiteNeighborSet _ _ _).mpr ⟨v, hvWi, Finset.mem_union_left _ hrR⟩
      · rw [Finset.mem_singleton.mp hx]
        exact (mem_bipartiteNeighborSet _ _ _).mpr ⟨v, hvWi, Finset.mem_union_right _ heso_Ui⟩
    have h2le : 2 ≤ (bipartiteNeighborSet (R ∪ U_i) W_i).card :=
      (Finset.card_pair hr_ne_so).symm.le.trans (Finset.card_le_card hsub2)
    rw [hcard_i, hW_sing, Finset.card_singleton] at h2le
    omega
  have herase_sub :
      bipartiteNeighborSet (R ∪ U₀) (W_i.erase v) ⊆ bipartiteNeighborSet (R ∪ U_i) W_i := by
    intro s hs
    rcases (mem_bipartiteNeighborSet _ _ _).mp hs with ⟨w, hw, hmem⟩
    rcases Finset.mem_erase.mp hw with ⟨hwv, hwW⟩
    refine (mem_bipartiteNeighborSet _ _ _).mpr ⟨w, hwW, ?_⟩
    rcases Finset.mem_union.mp hmem with hmr | hmu
    · exact Finset.mem_union_left _ hmr
    · exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨fun h ↦ hwv (congrArg Prod.fst h), hmu⟩)
  have herase_card := hN₀ _ hW_erase_ne
  rw [Finset.card_erase_of_mem hvWi] at herase_card
  have hW_pos : 1 ≤ W_i.card := Finset.card_pos.mpr hWine
  have hcard_le : (bipartiteNeighborSet (R ∪ U_i) W_i).card ≤
      (bipartiteNeighborSet (R ∪ U₀) (W_i.erase v)).card := by
    rw [hcard_i]; omega
  exact ⟨hvWi, hcard_i, Finset.eq_of_subset_of_card_le herase_sub hcard_le⟩

/-- Bipartite graph augmentation lemma (`lem:at-graph`): given a bipartite graph on `W ⊕ S` with
`|S| = |W| + 1`, disjoint edge sets `R` and `U` such that every `v : W` has a unique `R`-neighbor
in `S`, and `|N_{R ∪ U}(W')| ≥ |W'| + 1` for every nonempty `W' ⊆ W`, there exists `U* ⊆ U`
selecting one `U`-edge per `v : W` such that `(W ⊕ S, R ∪ U*)` is a spanning tree. -/
theorem lem_at_graph {W S : Type*} [Fintype W] [Fintype S] [DecidableEq W] [DecidableEq S]
    (hcard : Fintype.card S = Fintype.card W + 1) (R U : Finset (W × S)) (hdisj : Disjoint R U)
    (hR : ∀ v : W, ∃! s : S, (v, s) ∈ R)
    (hN : ∀ W' : Finset W, W'.Nonempty → W'.card + 1 ≤ (bipartiteNeighborSet (R ∪ U) W').card) :
    ∃ U_star ⊆ U, (∀ v : W, ∃! s : S, (v, s) ∈ U_star) ∧
      (bipartiteEdgesGraph (R ∪ U_star)).IsTree := by
  suffices h : ∀ k : ℕ, ∀ U₀ : Finset (W × S), U₀.card = k → Disjoint R U₀ →
      (∀ W' : Finset W, W'.Nonempty → W'.card + 1 ≤ (bipartiteNeighborSet (R ∪ U₀) W').card) →
      ∃ U_star ⊆ U₀, (∀ v : W, ∃! s : S, (v, s) ∈ U_star) ∧
        (bipartiteEdgesGraph (R ∪ U_star)).IsTree from h U.card U rfl hdisj hN
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro U₀ hk hdisj₀ hN₀
    have hdeg_pos : ∀ v : W, ∃ s : S, (v, s) ∈ U₀ := by
      intro v
      have h2 := hN₀ {v} ⟨v, Finset.mem_singleton_self v⟩
      rw [Finset.card_singleton] at h2
      obtain ⟨r, _, hrU⟩ := hR v
      by_contra hnone; push Not at hnone
      have hsub : bipartiteNeighborSet (R ∪ U₀) {v} ⊆ {r} := fun s hs ↦ by
        rcases (mem_bipartiteNeighborSet _ _ _).mp hs with ⟨w, hw, hmem⟩
        have hwv : w = v := Finset.mem_singleton.mp hw
        subst hwv
        rcases Finset.mem_union.mp hmem with hmr | hmu
        · exact Finset.mem_singleton.mpr (hrU s hmr)
        · exact absurd hmu (hnone s)
      have hle := (Finset.card_le_card hsub).trans (Finset.card_singleton r).le
      omega
    by_cases hmult : ∃ (v : W) (s₁ s₂ : S), s₁ ≠ s₂ ∧ (v, s₁) ∈ U₀ ∧ (v, s₂) ∈ U₀
    · rcases hmult with ⟨v, s₁, s₂, hs12, he₁, he₂⟩
      let U₁ := U₀.erase (v, s₁)
      let U₂ := U₀.erase (v, s₂)
      have hex_good :
          (∀ W' : Finset W, W'.Nonempty →
            W'.card + 1 ≤ (bipartiteNeighborSet (R ∪ U₁) W').card) ∨
          (∀ W' : Finset W, W'.Nonempty →
            W'.card + 1 ≤ (bipartiteNeighborSet (R ∪ U₂) W').card) := by
        by_contra hboth; push Not at hboth
        rcases hboth with ⟨⟨W₁, hW₁ne, hW₁⟩, ⟨W₂, hW₂ne, hW₂⟩⟩
        obtain ⟨hv1, hc1, heq1⟩ := at_graph_erase_step hdisj₀ hR hN₀ hs12 he₁ he₂ hW₁ne hW₁
        obtain ⟨hv2, hc2, heq2⟩ := at_graph_erase_step hdisj₀ hR hN₀ hs12.symm he₂ he₁ hW₂ne hW₂
        let A := bipartiteNeighborSet (R ∪ U₀) (W₁.erase v)
        let B := bipartiteNeighborSet (R ∪ U₀) (W₂.erase v)
        have hA_card : A.card = W₁.card := (congrArg Finset.card heq1).trans hc1
        have hB_card : B.card = W₂.card := (congrArg Finset.card heq2).trans hc2
        have hv_sub : bipartiteNeighborSet (R ∪ U₀) {v} ⊆ A ∪ B := fun s hs ↦ by
          rw [Finset.mem_union]
          rcases (mem_bipartiteNeighborSet _ _ _).mp hs with ⟨w, hw, hmem⟩
          have hwv : w = v := Finset.mem_singleton.mp hw
          subst hwv
          by_cases hs1 : s = s₁
          · refine Or.inr ?_
            rw [show B = bipartiteNeighborSet (R ∪ U₂) W₂ from heq2]
            refine (mem_bipartiteNeighborSet _ _ _).mpr ⟨w, hv2, ?_⟩
            rcases Finset.mem_union.mp hmem with hmr | hmu
            · exact Finset.mem_union_left _ hmr
            · exact Finset.mem_union_right _ (Finset.mem_erase.mpr
                ⟨fun h ↦ hs12 (hs1 ▸ congrArg Prod.snd h), hmu⟩)
          · refine Or.inl ?_
            rw [show A = bipartiteNeighborSet (R ∪ U₁) W₁ from heq1]
            refine (mem_bipartiteNeighborSet _ _ _).mpr ⟨w, hv1, ?_⟩
            rcases Finset.mem_union.mp hmem with hmr | hmu
            · exact Finset.mem_union_left _ hmr
            · exact Finset.mem_union_right _ (Finset.mem_erase.mpr
                ⟨fun h ↦ hs1 (congrArg Prod.snd h), hmu⟩)
        have hN_union : bipartiteNeighborSet (R ∪ U₀) (W₁ ∪ W₂) = A ∪ B := by
          have hW_eq : W₁ ∪ W₂ = {v} ∪ (W₁.erase v ∪ W₂.erase v) := by
            ext w; simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_erase]
            by_cases hwv : w = v
            · subst hwv; simp [hv1]
            · simp [hwv]
          rw [hW_eq, bipartiteNeighborSet_union_left, bipartiteNeighborSet_union_left]
          exact Finset.union_eq_right.mpr hv_sub
        let W₁₂ := W₁.erase v ∩ W₂.erase v
        have hinter_card : W₁₂.card + 1 ≤ (A ∩ B).card := by
          by_cases hW12_ne : W₁₂.Nonempty
          · exact (hN₀ W₁₂ hW12_ne).trans (Finset.card_le_card (Finset.subset_inter
              (bipartiteNeighborSet_mono_left _ Finset.inter_subset_left)
              (bipartiteNeighborSet_mono_left _ Finset.inter_subset_right)))
          · rw [Finset.not_nonempty_iff_eq_empty] at hW12_ne
            rw [hW12_ne, Finset.card_empty, zero_add]
            obtain ⟨r, hrR, _⟩ := hR v
            have hrA : r ∈ A := by
              rw [show A = bipartiteNeighborSet (R ∪ U₁) W₁ from heq1]
              exact (mem_bipartiteNeighborSet _ _ _).mpr ⟨v, hv1, Finset.mem_union_left _ hrR⟩
            have hrB : r ∈ B := by
              rw [show B = bipartiteNeighborSet (R ∪ U₂) W₂ from heq2]
              exact (mem_bipartiteNeighborSet _ _ _).mpr ⟨v, hv2, Finset.mem_union_left _ hrR⟩
            exact Finset.card_pos.mpr ⟨r, Finset.mem_inter.mpr ⟨hrA, hrB⟩⟩
        have hAB_sum := Finset.card_union_add_card_inter A B
        have hW_sum : (W₁ ∪ W₂).card + W₁₂.card + 1 = W₁.card + W₂.card := by
          have hu_sub := Finset.card_union_add_card_inter (W₁.erase v) (W₂.erase v)
          have hu_eq : W₁ ∪ W₂ = insert v (W₁.erase v ∪ W₂.erase v) := by
            ext w; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_erase]
            by_cases hwv : w = v
            · subst hwv; simp [hv1]
            · simp [hwv]
          have hW₁e : (W₁.erase v).card + 1 = W₁.card := Finset.card_erase_add_one hv1
          have hW₂e : (W₂.erase v).card + 1 = W₂.card := Finset.card_erase_add_one hv2
          rw [hu_eq, Finset.card_insert_of_notMem (by simp)]
          have : (W₁.erase v ∪ W₂.erase v).card + 1 + W₁₂.card + 1 = W₁.card + W₂.card := by
            change _ + 1 + (W₁.erase v ∩ W₂.erase v).card + 1 = _
            omega
          exact this
        have hcontra := hN₀ (W₁ ∪ W₂) ⟨v, Finset.mem_union_left _ hv1⟩
        rw [hN_union] at hcontra
        omega
      rcases hex_good with hgood₁ | hgood₂
      · obtain ⟨U_star, hsub₁, huniq₁, htree₁⟩ := ih U₁.card (hk ▸ Finset.card_erase_lt_of_mem he₁)
          U₁ rfl (hdisj₀.mono_right (Finset.erase_subset _ _)) hgood₁
        exact ⟨U_star, hsub₁.trans (Finset.erase_subset _ _), huniq₁, htree₁⟩
      · obtain ⟨U_star, hsub₂, huniq₂, htree₂⟩ := ih U₂.card (hk ▸ Finset.card_erase_lt_of_mem he₂)
          U₂ rfl (hdisj₀.mono_right (Finset.erase_subset _ _)) hgood₂
        exact ⟨U_star, hsub₂.trans (Finset.erase_subset _ _), huniq₂, htree₂⟩
    · push Not at hmult
      have hU_uniq : ∀ v : W, ∃! s : S, (v, s) ∈ U₀ := fun v ↦ by
        obtain ⟨s, hs⟩ := hdeg_pos v
        exact ⟨s, hs, fun s' hs' ↦ by by_contra hne; exact hmult v s' s hne hs' hs⟩
      refine ⟨U₀, Finset.Subset.rfl, hU_uniq, ?_⟩
      let H := bipartiteEdgesGraph (R ∪ U₀)
      have hconn : H.Connected := by
        by_cases hW : IsEmpty W
        · have : Subsingleton (W ⊕ S) := by
            rw [← Fintype.card_le_one_iff_subsingleton, Fintype.card_sum, Fintype.card_eq_zero,
              hcard, Fintype.card_eq_zero]
          have : Nonempty (W ⊕ S) := by
            rw [← Fintype.card_pos_iff, Fintype.card_sum, hcard]; omega
          exact SimpleGraph.Connected.of_subsingleton
        · rw [not_isEmpty_iff] at hW
          by_contra hnot
          have : Nonempty (W ⊕ S) := ⟨Sum.inl hW.some⟩
          have hnot_pre : ¬H.Preconnected := fun hp ↦ hnot ⟨hp⟩
          simp only [SimpleGraph.Preconnected, not_forall] at hnot_pre
          rcases hnot_pre with ⟨x₀, y₀, hxy₀⟩
          let C := H.connectedComponentMk x₀
          let W_C : Finset W := Finset.univ.filter fun w ↦ (Sum.inl w : W ⊕ S) ∈ C.supp
          have hS_hit : ∀ s : S, ∃ w : W, (w, s) ∈ R ∪ U₀ := fun s ↦ by
            have hall := hN₀ Finset.univ Finset.univ_nonempty
            have hle := Finset.card_le_univ (bipartiteNeighborSet (R ∪ U₀) Finset.univ)
            have hfull : bipartiteNeighborSet (R ∪ U₀) Finset.univ = Finset.univ :=
              Finset.eq_univ_of_card _ (by
                have hWpos : 0 < Fintype.card W := Fintype.card_pos_iff.mpr hW
                rw [Finset.card_univ] at hall; omega)
            rcases (mem_bipartiteNeighborSet _ _ _).mp (hfull ▸ Finset.mem_univ s) with ⟨w, _, hw⟩
            exact ⟨w, hw⟩
          have hW_C_ne : W_C.Nonempty := by
            rcases x₀ with w₀ | s₀
            · exact ⟨w₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                SimpleGraph.ConnectedComponent.connectedComponentMk_mem⟩⟩
            · obtain ⟨w₀, hw₀⟩ := hS_hit s₀
              have hadj : H.Adj (Sum.inr s₀) (Sum.inl w₀) := ⟨(w₀, s₀), hw₀, Or.inr ⟨rfl, rfl⟩⟩
              have hmem : (Sum.inl w₀ : W ⊕ S) ∈ C.supp :=
                (SimpleGraph.ConnectedComponent.mem_supp_congr_adj C hadj).mp
                  SimpleGraph.ConnectedComponent.connectedComponentMk_mem
              exact ⟨w₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩⟩
          have hW_C_comp_ne : (Finset.univ \ W_C).Nonempty := by
            by_contra hemp
            rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hemp
            have hW_all : ∀ w : W, (Sum.inl w : W ⊕ S) ∈ C.supp := fun w ↦
              (Finset.mem_filter.mp (hemp (Finset.mem_univ w))).2
            have hy₀ : y₀ ∈ C.supp := by
              rcases y₀ with w | s
              · exact hW_all w
              · obtain ⟨w, hw⟩ := hS_hit s
                exact (SimpleGraph.ConnectedComponent.mem_supp_congr_adj C
                  ⟨(w, s), hw, Or.inl ⟨rfl, rfl⟩⟩).mp (hW_all w)
            exact hxy₀ (SimpleGraph.ConnectedComponent.exact hy₀.symm)
          have hdisj_N : Disjoint (bipartiteNeighborSet (R ∪ U₀) W_C)
              (bipartiteNeighborSet (R ∪ U₀) (Finset.univ \ W_C)) := by
            rw [Finset.disjoint_left]
            intro s hs1 hs2
            rcases (mem_bipartiteNeighborSet _ _ _).mp hs1 with ⟨w₁, hw₁, hm₁⟩
            rcases (mem_bipartiteNeighborSet _ _ _).mp hs2 with ⟨w₂, hw₂, hm₂⟩
            have hw₁_mem : (Sum.inl w₁ : W ⊕ S) ∈ C.supp := (Finset.mem_filter.mp hw₁).2
            have hsC := (SimpleGraph.ConnectedComponent.mem_supp_congr_adj C
              ⟨(w₁, s), hm₁, Or.inl ⟨rfl, rfl⟩⟩).mp hw₁_mem
            have hw₂C := (SimpleGraph.ConnectedComponent.mem_supp_congr_adj C
              ⟨(w₂, s), hm₂, Or.inr ⟨rfl, rfl⟩⟩).mp hsC
            exact (Finset.mem_sdiff.mp hw₂).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw₂C⟩)
          have h1 := hN₀ W_C hW_C_ne
          have h2 := hN₀ (Finset.univ \ W_C) hW_C_comp_ne
          have hsum_N : (bipartiteNeighborSet (R ∪ U₀) W_C).card +
              (bipartiteNeighborSet (R ∪ U₀) (Finset.univ \ W_C)).card ≤ Fintype.card S := by
            rw [← Finset.card_union_of_disjoint hdisj_N]; exact Finset.card_le_univ _
          have hsum_W : W_C.card + (Finset.univ \ W_C).card = Fintype.card W := by
            rw [add_comm, Finset.card_sdiff_add_card_eq_card (Finset.subset_univ W_C),
              Finset.card_univ]
          omega
      rw [SimpleGraph.isTree_iff_connected_and_card]
      refine ⟨hconn, ?_⟩
      change (bipartiteEdgesGraph (R ∪ U₀)).edgeSet.ncard + 1 = Nat.card (W ⊕ S)
      rw [ncard_edgeSet_bipartiteEdgesGraph, Finset.card_union_of_disjoint hdisj₀,
        card_unique_fiber_eq hR, card_unique_fiber_eq hU_uniq, Nat.card_eq_fintype_card,
        Fintype.card_sum, hcard]
      omega

end AtGraph

/-! ### 3. Existence of Conforming Alpha-Trees for Extreme Points -/

section AlphaTreeExistence

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-- Every extreme point `f` of the differential flow polytope `Q_f(G)` admits an alpha-tree `F`
in `G` that conforms with `f` (`thm:alpha-tree-ex`). -/
theorem exists_isAlphaTree_conformsWith_of_mem_extremePoints (G : Network V E) {f : E → ℝ}
    (hf : f ∈ Set.extremePoints ℝ G.diffFlowPolytope) :
    ∃ F : AlphaForest V E, IsAlphaTree G F ∧ ConformsWith G F f := by
  classical
  have hf_mem : f ∈ G.diffFlowPolytope := extremePoints_subset hf
  obtain ⟨E_star, hEsub, V_star, hVsub, hcard, hrank⟩ :=
    (mem_extremePoints_diffFlowPolytope_iff_active_rank G hf_mem).mp hf
  obtain ⟨hacyc, hcomp_card, C, hC_one, hC_rank, hC_sign⟩ :=
    lem_at_matrix G V_star E_star hcard hrank
  let G_star := edgeInducedGraph G E_star
  let S_type := G_star.ConnectedComponent
  have hS_card : Fintype.card S_type = Fintype.card V_star + 1 := by
    simpa [Fintype.card_coe] using hcomp_card
  let R : Finset (V_star × S_type) := Finset.univ.filter fun p ↦ 0 < C p.1 p.2
  let U : Finset (V_star × S_type) := Finset.univ.filter fun p ↦ C p.1 p.2 < 0
  have hdisj : Disjoint R U := Finset.disjoint_left.mpr fun p hpR hpU ↦ by
    simp only [R, U, Finset.mem_filter, Finset.mem_univ, true_and] at hpR hpU; linarith
  have hR_uniq : ∀ v : V_star, ∃! s : S_type, (v, s) ∈ R := fun v ↦
    ⟨G_star.connectedComponentMk v.1,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hC_sign v _).1.mpr rfl⟩,
      fun s hs ↦ ((hC_sign v s).1.mp (Finset.mem_filter.mp hs).2).symm⟩
  have hC_li : LinearIndependent ℝ C.row :=
    row_rank_eq_card_implies_linearIndependent C (by simpa [Fintype.card_coe] using hC_rank)
  have hN_cond : ∀ W' : Finset V_star, W'.Nonempty →
      W'.card + 1 ≤ (bipartiteNeighborSet (R ∪ U) W').card := by
    intro W' hW'ne
    by_contra hnot; push Not at hnot
    set N := bipartiteNeighborSet (R ∪ U) W'
    have hC_zero_outside : ∀ v ∈ W', ∀ s : S_type, s ∉ N → C v s = 0 := fun v hv s hs ↦ by
      by_contra hne0
      apply hs
      rw [mem_bipartiteNeighborSet]
      refine ⟨v, hv, Finset.mem_union.mpr ?_⟩
      rcases lt_or_gt_of_ne hne0 with hlt | hgt
      · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
      · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩)
    let sumLin : (N → ℝ) →ₗ[ℝ] ℝ :=
      { toFun := fun x ↦ ∑ s : N, x s
        map_add' := fun _ _ ↦ Finset.sum_add_distrib
        map_smul' := fun _ _ ↦ by simp [Finset.mul_sum] }
    have hker_lt : Module.finrank ℝ (LinearMap.ker sumLin) < Fintype.card W' := by
      rw [Fintype.card_coe]
      by_cases hN_ne : N.Nonempty
      · have hsurj : LinearMap.range sumLin = ⊤ :=
          LinearMap.range_eq_top.mpr fun r ↦ ⟨Pi.single ⟨hN_ne.choose, hN_ne.choose_spec⟩ r,
            by simp [sumLin]⟩
        have hrn := sumLin.finrank_range_add_finrank_ker
        rw [hsurj, finrank_top, Module.finrank_fintype_fun_eq_card ℝ, Fintype.card_coe,
          Module.finrank_self] at hrn
        omega
      · rw [Finset.not_nonempty_iff_eq_empty] at hN_ne
        have : IsEmpty N := ⟨fun s ↦
          Finset.notMem_empty s.1 (hN_ne ▸ s.2)⟩
        have hker0 : Module.finrank ℝ (LinearMap.ker sumLin) = 0 := by
          have : Subsingleton (N → ℝ) :=
            ⟨fun f₁ f₂ ↦ funext fun s ↦ False.elim (‹IsEmpty N›.false s)⟩
          exact Module.finrank_zero_of_subsingleton
        have hW'_pos : 0 < W'.card := Finset.card_pos.mpr hW'ne
        omega
    let restrictVec : W' → LinearMap.ker sumLin := fun v ↦
      ⟨fun s : N ↦ C v.1 s.1, by
        change ∑ s : N, C v.1 s.1 = 0
        have hsum0 : ∑ s : S_type, C v.1 s = 0 := by
          simpa [mulVec, dotProduct] using congrFun hC_one v.1
        rw [← Finset.sum_subtype N (fun _ ↦ Iff.rfl) (fun s ↦ C v.1 s), ← hsum0]
        exact Finset.sum_subset (Finset.subset_univ N) fun s _ hsN ↦ hC_zero_outside v.1 v.2 s hsN⟩
    have hnot_li : ¬LinearIndependent ℝ restrictVec := fun hli ↦ by
      have hle' : Fintype.card W' ≤ Module.finrank ℝ (LinearMap.ker sumLin) :=
        (finrank_span_eq_card hli).symm ▸ Submodule.finrank_le _
      omega
    rw [Fintype.not_linearIndependent_iff] at hnot_li
    rcases hnot_li with ⟨c, hc_sum, w₀, hw₀⟩
    let cFull : V_star → ℝ := fun v ↦ if hv : v ∈ W' then c ⟨v, hv⟩ else 0
    have hfull_sum : ∑ v : V_star, cFull v • C.row v = 0 := by
      ext s
      simp only [Finset.sum_apply, Pi.smul_apply, Matrix.row_apply, smul_eq_mul, Pi.zero_apply]
      by_cases hs : s ∈ N
      · have hval := congrFun (congrArg Subtype.val hc_sum) ⟨s, hs⟩
        simp only [Submodule.coe_sum, Finset.sum_apply, SetLike.val_smul, Pi.smul_apply,
          smul_eq_mul, ZeroMemClass.coe_zero, Pi.zero_apply, restrictVec] at hval
        have hsub1 : (∑ x : W', c x * C x.1 s) = ∑ v ∈ W', cFull v * C v s := by
          rw [← Finset.sum_coe_sort W']
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          simp [cFull, x.2]
        have hsub2 : ∑ v : V_star, cFull v * C v s = ∑ v ∈ W', cFull v * C v s := by
          refine (Finset.sum_subset (Finset.subset_univ W') fun v _ hvW ↦ ?_).symm
          simp [cFull, hvW]
        rw [hsub2, ← hsub1]
        exact hval
      · refine Finset.sum_eq_zero fun v _ ↦ ?_
        by_cases hv : v ∈ W'
        · rw [hC_zero_outside v hv s hs, mul_zero]
        · simp [cFull, hv]
    have hcoeff0 := Fintype.linearIndependent_iff.mp hC_li cFull hfull_sum w₀.1
    simp [cFull, w₀.2, hw₀] at hcoeff0
  obtain ⟨U_star, hU_sub, hU_uniq, htree⟩ := lem_at_graph hS_card R U hdisj hR_uniq hN_cond
  have hedge_of_U : ∀ v : V_star,
      ∃ s : S_type, (v, s) ∈ U_star ∧
        ∃ (u : V) (e : E), u ∈ s ∧
          ((G.src e = v.1 ∧ G.dst e = u) ∨ (G.src e = u ∧ G.dst e = v.1)) := fun v ↦ by
    obtain ⟨s, hsU_star, _⟩ := hU_uniq v
    have hsU : (v, s) ∈ U := hU_sub hsU_star
    simp only [U, Finset.mem_filter, Finset.mem_univ, true_and] at hsU
    obtain ⟨_, u, hu, hadj⟩ := (hC_sign v s).2.1.mp hsU
    obtain ⟨_, e, he⟩ := (underlyingSimpleGraph_adj G.src G.dst v.1 u).mp hadj
    exact ⟨s, hsU_star, u, e, hu, he⟩
  choose s_of hs_mem u_of e_of hu_mem he_ends using hedge_of_U
  let α : V_star → E := e_of
  have hα_not_mem : ∀ v : V_star, α v ∉ E_star := fun v hev ↦ by
    have hne : v.1 ≠ u_of v := by
      rcases he_ends v with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact h1 ▸ h2 ▸ G.noLoop _
      · exact h1 ▸ h2 ▸ (G.noLoop _).symm
    have hadj : G_star.Adj v.1 (u_of v) := ⟨hne, α v, hev, he_ends v⟩
    have hmk : G_star.connectedComponentMk v.1 = G_star.connectedComponentMk (u_of v) :=
      SimpleGraph.ConnectedComponent.sound hadj.reachable
    have hvs : v.1 ∈ s_of v := by
      change G_star.connectedComponentMk v.1 = s_of v
      rw [hmk]; exact (SimpleGraph.ConnectedComponent.mem_supp_iff (s_of v) (u_of v)).mp (hu_mem v)
    have hsU : (v, s_of v) ∈ U := hU_sub (hs_mem v)
    simp only [U, Finset.mem_filter, Finset.mem_univ, true_and] at hsU
    exact ((hC_sign v (s_of v)).2.1.mp hsU).1 hvs
  have hα_inc : ∀ v : V_star, G.src (α v) = v.1 ∨ G.dst (α v) = v.1 := fun v ↦ by
    rcases he_ends v with ⟨h, _⟩ | ⟨_, h⟩ <;> [exact Or.inl h; exact Or.inr h]
  have hα_inj : Function.Injective α := fun v₁ v₂ heq ↦ by
    by_contra hne
    have hv12 : v₁.1 ≠ v₂.1 := fun h ↦ hne (Subtype.ext h)
    dsimp only [α] at heq
    have h_u1 : u_of v₁ = v₂.1 := by
      rcases he_ends v₁ with ⟨hs1, hd1⟩ | ⟨hs1, hd1⟩ <;>
        rcases he_ends v₂ with ⟨hs2, hd2⟩ | ⟨hs2, hd2⟩
      · exact absurd (hs1.symm.trans (heq ▸ hs2)) hv12
      · exact hd1.symm.trans (heq ▸ hd2)
      · exact hs1.symm.trans (heq ▸ hs2)
      · exact absurd (hd1.symm.trans (heq ▸ hd2)) hv12
    have h_u2 : u_of v₂ = v₁.1 := by
      rcases he_ends v₁ with ⟨hs1, hd1⟩ | ⟨hs1, hd1⟩ <;>
        rcases he_ends v₂ with ⟨hs2, hd2⟩ | ⟨hs2, hd2⟩
      · exact absurd (hs1.symm.trans (heq ▸ hs2)) hv12
      · exact hs2.symm.trans (heq ▸ hs1)
      · exact hd2.symm.trans (heq ▸ hd1)
      · exact absurd (hd1.symm.trans (heq ▸ hd2)) hv12
    have hs_ne : s_of v₁ ≠ s_of v₂ := fun hseq ↦ by
      have hsU2 : (v₂, s_of v₂) ∈ U := hU_sub (hs_mem v₂)
      simp only [U, Finset.mem_filter, Finset.mem_univ, true_and] at hsU2
      exact ((hC_sign v₂ (s_of v₂)).2.1.mp hsU2).1 (hseq ▸ h_u1 ▸ hu_mem v₁)
    have hv2_R1 : (v₂, s_of v₁) ∈ R :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hC_sign v₂ (s_of v₁)).1.mpr (h_u1 ▸ hu_mem v₁)⟩
    have hv1_R2 : (v₁, s_of v₂) ∈ R :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hC_sign v₁ (s_of v₂)).1.mpr (h_u2 ▸ hu_mem v₂)⟩
    let H := bipartiteEdgesGraph (R ∪ U_star)
    have ha1 : H.Adj (Sum.inl v₁) (Sum.inr (s_of v₁)) :=
      ⟨(v₁, s_of v₁), Finset.mem_union_right _ (hs_mem v₁), Or.inl ⟨rfl, rfl⟩⟩
    have ha2 : H.Adj (Sum.inr (s_of v₁)) (Sum.inl v₂) :=
      ⟨(v₂, s_of v₁), Finset.mem_union_left _ hv2_R1, Or.inr ⟨rfl, rfl⟩⟩
    have ha3 : H.Adj (Sum.inl v₂) (Sum.inr (s_of v₂)) :=
      ⟨(v₂, s_of v₂), Finset.mem_union_right _ (hs_mem v₂), Or.inl ⟨rfl, rfl⟩⟩
    have ha4 : H.Adj (Sum.inr (s_of v₂)) (Sum.inl v₁) :=
      ⟨(v₁, s_of v₂), Finset.mem_union_left _ hv1_R2, Or.inr ⟨rfl, rfl⟩⟩
    let cyc : H.Walk (Sum.inl v₁) (Sum.inl v₁) := .cons ha1 (.cons ha2 (.cons ha3 (.cons ha4 .nil)))
    have hcyc : cyc.IsCycle := by
      rw [SimpleGraph.Walk.isCycle_iff_isPath_tail_and_le_length]
      refine ⟨?_, by simp [cyc]⟩
      rw [SimpleGraph.Walk.isPath_def]
      simp [cyc, Ne.symm hne, hs_ne]
    exact htree.isAcyclic cyc hcyc
  let F : AlphaForest V E := ⟨E_star, V_star⟩
  have hG_F_conn : (edgeInducedGraph G (E_star ∪ Finset.univ.image α)).Connected := by
    let G_F := edgeInducedGraph G (E_star ∪ Finset.univ.image α)
    have : Nonempty V := G.nonempty_vertex
    let φ : V_star ⊕ S_type → V := Sum.elim Subtype.val (fun s ↦ s.exists_rep.choose)
    have hφ_rep : ∀ s : S_type, (s.exists_rep.choose : V) ∈ s := fun s ↦ s.exists_rep.choose_spec
    have hstep : ∀ x y : V_star ⊕ S_type, (bipartiteEdgesGraph (R ∪ U_star)).Adj x y →
        G_F.Reachable (φ x) (φ y) := by
      have hadj_aux : ∀ v : V_star, ∀ s : S_type, (v, s) ∈ R ∪ U_star →
          G_F.Reachable v.1 (φ (Sum.inr s)) := by
        intro v s hmem
        rcases Finset.mem_union.mp hmem with hR_m | hU_m
        · have hv_in : v.1 ∈ s := (hC_sign v s).1.mp (Finset.mem_filter.mp hR_m).2
          exact (s.reachable_of_mem_supp hv_in (hφ_rep s)).mono
            (edgeInducedGraph_mono G Finset.subset_union_left)
        · have hs_eq : s = s_of v := (hU_uniq v).unique hU_m (hs_mem v)
          subst hs_eq
          have hadj_v : G_F.Adj v.1 (u_of v) := by
            refine ⟨?_, α v, Finset.mem_union_right _
              (Finset.mem_image_of_mem _ (Finset.mem_univ v)), he_ends v⟩
            rcases he_ends v with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
              [exact h1 ▸ h2 ▸ G.noLoop _; exact h1 ▸ h2 ▸ (G.noLoop _).symm]
          exact hadj_v.reachable.trans
            (((s_of v).reachable_of_mem_supp (hu_mem v) (hφ_rep (s_of v))).mono
              (edgeInducedGraph_mono G Finset.subset_union_left))
      rintro x y ⟨⟨v, s⟩, hmem, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · exact hadj_aux v s hmem
      · exact (hadj_aux v s hmem).symm
    have hwalk : ∀ x y : V_star ⊕ S_type, (bipartiteEdgesGraph (R ∪ U_star)).Reachable x y →
        G_F.Reachable (φ x) (φ y) := by
      intro x y ⟨p⟩
      induction p with
      | nil => exact SimpleGraph.Reachable.rfl
      | cons hadj _ ih => exact (hstep _ _ hadj).trans ih
    refine SimpleGraph.Connected.mk fun u w ↦ ?_
    let s_u : S_type := G_star.connectedComponentMk u
    let s_w : S_type := G_star.connectedComponentMk w
    exact ((s_u.reachable_of_mem_supp rfl (hφ_rep s_u)).mono
      (edgeInducedGraph_mono G Finset.subset_union_left) |>.trans
      (hwalk (Sum.inr s_u) (Sum.inr s_w) (htree.connected _ _))).trans
      ((s_w.reachable_of_mem_supp (hφ_rep s_w) rfl).mono
        (edgeInducedGraph_mono G Finset.subset_union_left))
  have hG_F_tree : (edgeInducedGraph G (E_star ∪ Finset.univ.image α)).IsTree := by
    have : Nonempty V := G.nonempty_vertex
    rw [SimpleGraph.isTree_iff_connected_and_card]
    refine ⟨hG_F_conn, ?_⟩
    change (edgeInducedGraph G (E_star ∪ Finset.univ.image α)).edgeSet.ncard + 1 = Nat.card V
    rw [ncard_edgeSet_edgeInducedGraph, Nat.card_eq_fintype_card]
    have hcard_un : (E_star ∪ Finset.univ.image α).card = F.size :=
      card_union_image_eq_size (F := F) hα_inj hα_not_mem
    rw [hcard_un]
    change F.size + 1 = Fintype.card V
    have hV : 1 ≤ Fintype.card V := Fintype.card_pos
    have hsz : F.size = Fintype.card V - 1 := hcard
    omega
  exact ⟨F, (isAlphaTree_iff_size_eq G F).mpr ⟨⟨α, hα_inj, fun v ↦ ⟨hα_not_mem v, hα_inc v⟩,
    hG_F_tree.isAcyclic⟩, hcard⟩, (conformsWith_iff_subset_active G F f).mpr ⟨hEsub, hVsub⟩⟩

end AlphaTreeExistence

/-! ### 4. Concrete Benchmark Instantiations -/

section Examples

/-- On `k2Network`, `f ≡ -2` is an extreme point of `k2Network.diffFlowPolytope` conforming with
the edge-active alpha-tree `⟨{0}, ∅⟩`. -/
theorem k2Network_extremePoint_conformsWith :
    let f : Fin 1 → ℝ := fun _ ↦ -2
    let F : AlphaForest (Fin 2) (Fin 1) := ⟨{0}, ∅⟩
    f ∈ Set.extremePoints ℝ k2Network.diffFlowPolytope ∧
      IsAlphaTree k2Network F ∧ ConformsWith k2Network F f := by
  intro f F
  let φ : Fin 2 → ℝ := ![0, -1]
  have hf_mem : f ∈ k2Network.diffFlowPolytope := by
    refine ⟨⟨φ, by ext e; fin_cases e; rw [k2Network_def]; simp [φ, f]⟩, fun v ↦ ?_, fun e ↦ ?_⟩
    · fin_cases v
      · have hv : -(k2Network.incidenceMatrix *ᵥ f) 0 = -2 := by
          rw [k2Network_def]; simp [mulVec, dotProduct, f]
        change (k2Network.pLower 0 : EReal) ≤ ((-(k2Network.incidenceMatrix *ᵥ f) 0 : ℝ) : EReal) ∧
          ((-(k2Network.incidenceMatrix *ᵥ f) 0 : ℝ) : EReal) ≤ (k2Network.pUpper 0 : EReal)
        rw [hv, k2Network_def]; simp; norm_num
      · have hv : -(k2Network.incidenceMatrix *ᵥ f) 1 = 2 := by
          rw [k2Network_def]; simp [mulVec, dotProduct, f]
        change (k2Network.pLower 1 : EReal) ≤ ((-(k2Network.incidenceMatrix *ᵥ f) 1 : ℝ) : EReal) ∧
          ((-(k2Network.incidenceMatrix *ᵥ f) 1 : ℝ) : EReal) ≤ (k2Network.pUpper 1 : EReal)
        rw [hv, k2Network_def]; simp; norm_num
    · fin_cases e
      rw [k2Network_def]
      simp only [mkK2Network_fLower, mkK2Network_fUpper, f, withBotToEReal_coe,
        withTopToEReal_coe, EReal.coe_le_coe_iff]
      norm_num
  have hext : f ∈ Set.extremePoints ℝ k2Network.diffFlowPolytope := by
    rw [mem_extremePoints_diffFlowPolytope_iff_not_exists_perturbation k2Network hf_mem]
    rintro ⟨g, hg0, _, hplus, hminus⟩
    have h0 : g 0 = 0 := by
      rw [Network.mem_diffFlowPolytope_iff] at hplus hminus
      have hlo := (hplus.2.2 0).1
      have hlo' := (hminus.2.2 0).1
      rw [k2Network_def] at hlo hlo'
      simp only [Pi.add_apply, Pi.sub_apply, mkK2Network_fLower, f, withBotToEReal_coe,
        EReal.coe_le_coe_iff] at hlo hlo'
      linarith
    exact hg0 (funext fun e ↦ by fin_cases e; exact h0)
  have hF_tree : IsAlphaTree k2Network F := by
    rw [isAlphaTree_iff_size_eq]
    refine ⟨⟨fun v ↦ (Finset.notMem_empty v.1 v.2).elim,
      fun v ↦ (Finset.notMem_empty v.1 v.2).elim,
      fun v ↦ (Finset.notMem_empty v.1 v.2).elim,
      SimpleGraph.IsAcyclic.of_card_le_two (by simp)⟩, by simp [F, AlphaForest.size_def]⟩
  refine ⟨hext, hF_tree, ⟨fun e he ↦ ?_, fun v hv ↦ by simp [F] at hv⟩⟩
  rw [Finset.mem_singleton.mp he]; left; rw [k2Network_def]; simp [f]

/-- On `k2Network`, the vertex-active pair `⟨∅, {0}⟩` is also an alpha-tree (with `α(0) = 0`). -/
theorem k2Network_vertexActive_isAlphaTree :
    IsAlphaTree k2Network ⟨∅, {0}⟩ := by
  rw [isAlphaTree_iff_size_eq]
  refine ⟨⟨fun _ ↦ 0, fun v₁ v₂ _ ↦ ?_, fun ⟨v, hv⟩ ↦ ?_,
    SimpleGraph.IsAcyclic.of_card_le_two (by simp)⟩, by simp [AlphaForest.size_def]⟩
  · ext; rw [Finset.mem_singleton.mp v₁.2, Finset.mem_singleton.mp v₂.2]
  · simp only [Finset.mem_singleton] at hv
    exact ⟨by simp, Or.inl (by rw [k2Network_def]; simp [hv])⟩

/-- On the balanced `wheatstoneNetwork`, `F := ⟨{0}, {0, 1}⟩` is an alpha-tree conforming with `0`,
even though `0` is not an extreme point of `wheatstoneNetwork.diffFlowPolytope`. -/
theorem wheatstoneNetwork_alphaTree_conformsWith :
    let F : AlphaForest (Fin 4) (Fin 5) := ⟨{0}, {0, 1}⟩
    IsAlphaTree wheatstoneNetwork F ∧ ConformsWith wheatstoneNetwork F 0 ∧
      (0 : Fin 5 → ℝ) ∉ Set.extremePoints ℝ wheatstoneNetwork.diffFlowPolytope := by
  intro F
  let α : F.vertexSet → Fin 5 := fun v ↦ if v.1 = 0 then 1 else 4
  have hα_inj : Function.Injective α := fun ⟨v₁, hv₁⟩ ⟨v₂, hv₂⟩ h ↦ by
    simp only [F, Finset.mem_insert, Finset.mem_singleton] at hv₁ hv₂
    rcases hv₁ with rfl | rfl <;> rcases hv₂ with rfl | rfl <;> first | rfl | simp [α] at h
  have hα_inc : ∀ v : F.vertexSet, α v ∉ F.edgeSet ∧
      (wheatstoneNetwork.src (α v) = v.1 ∨ wheatstoneNetwork.dst (α v) = v.1) := by
    intro ⟨v, hv⟩
    simp only [F, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl
    · exact ⟨by simp [F, α], Or.inl (by rw [wheatstoneNetwork_def]; simp [α])⟩
    · exact ⟨by simp [F, α], Or.inl (by rw [wheatstoneNetwork_def]; simp [α])⟩
  have hacyc :
      (edgeInducedGraph wheatstoneNetwork (F.edgeSet ∪ Finset.univ.image α)).IsAcyclic := by
    let S : Finset (Fin 5) := {0, 1, 4}
    have hS_eq : F.edgeSet ∪ Finset.univ.image α = S := by
      ext e
      simp only [F, S, Finset.mem_union, Finset.mem_singleton, Finset.mem_image, Finset.mem_univ,
        true_and, Finset.mem_insert, α]
      constructor
      · rintro (rfl | ⟨⟨v, hv⟩, rfl⟩)
        · exact Or.inl rfl
        · rcases Finset.mem_insert.mp hv with rfl | hv'
          · exact Or.inr (Or.inl rfl)
          · have h1 : v = 1 := Finset.mem_singleton.mp hv'
            simp [h1]
      · rintro (rfl | rfl | rfl)
        · exact Or.inl rfl
        · exact Or.inr ⟨⟨0, by simp⟩, rfl⟩
        · exact Or.inr ⟨⟨1, by simp⟩, rfl⟩
    rw [hS_eq]
    have hconn : (edgeInducedGraph wheatstoneNetwork S).Connected := by
      rw [SimpleGraph.connected_iff_exists_forall_reachable]
      refine ⟨0, fun v ↦ ?_⟩
      have h01 : (edgeInducedGraph wheatstoneNetwork S).Adj 0 1 :=
        ⟨by decide, 0, by simp [S], Or.inl ⟨by decide, by decide⟩⟩
      have h02 : (edgeInducedGraph wheatstoneNetwork S).Adj 0 2 :=
        ⟨by decide, 1, by simp [S], Or.inl ⟨by decide, by decide⟩⟩
      have h13 : (edgeInducedGraph wheatstoneNetwork S).Adj 1 3 :=
        ⟨by decide, 4, by simp [S], Or.inl ⟨by decide, by decide⟩⟩
      fin_cases v
      · exact SimpleGraph.Reachable.rfl
      · exact h01.reachable
      · exact h02.reachable
      · exact h01.reachable.trans h13.reachable
    have hcard_S :
        Nat.card (edgeInducedGraph wheatstoneNetwork S).edgeSet + 1 = Nat.card (Fin 4) := by
      change (edgeInducedGraph wheatstoneNetwork S).edgeSet.ncard + 1 = Nat.card (Fin 4)
      rw [ncard_edgeSet_edgeInducedGraph, Nat.card_eq_fintype_card, Fintype.card_fin]; decide
    exact (SimpleGraph.isTree_iff_connected_and_card.mpr ⟨hconn, hcard_S⟩).isAcyclic
  have hF_tree : IsAlphaTree wheatstoneNetwork F :=
    (isAlphaTree_iff_size_eq wheatstoneNetwork F).mpr ⟨⟨α, hα_inj, hα_inc, hacyc⟩, by
      simp [F, AlphaForest.size_def]⟩
  have hF_conf : ConformsWith wheatstoneNetwork F 0 := by
    refine ⟨fun e he ↦ ?_, fun v hv ↦ ?_⟩
    · rw [Finset.mem_singleton.mp he]; left; rw [wheatstoneNetwork_def]; simp
    · simp only [F, Finset.mem_insert, Finset.mem_singleton] at hv
      have h0v : (-(wheatstoneNetwork.incidenceMatrix *ᵥ (0 : Fin 5 → ℝ)) v) = 0 := by
        rw [Matrix.mulVec_zero]; simp
      rw [h0v]
      rcases hv with rfl | rfl <;> [left; left] <;> rw [wheatstoneNetwork_def] <;> simp
  have hnot_ext : (0 : Fin 5 → ℝ) ∉ Set.extremePoints ℝ wheatstoneNetwork.diffFlowPolytope := by
    rw [not_mem_extremePoints_diffFlowPolytope_iff_exists_perturbation wheatstoneNetwork
      wheatstoneNetwork_zero_mem_diffFlowPolytope]
    obtain ⟨hm1, hm2, hne⟩ := wheatstoneNetwork_flow_mem_diffFlowPolytope
    let g : Fin 5 → ℝ := ![0, 1, 2, -1, -2]
    let φ : Fin 4 → ℝ := ![0, 0, 1, -1]
    have hdiff : wheatstoneNetwork.IsDiffFlow g := by
      rw [Network.isDiffFlow_iff_exists_elasticity_mulVec]
      exact ⟨φ, by ext e; rw [wheatstoneNetwork_def]; fin_cases e <;> simp [φ, g]⟩
    refine ⟨g, hne, hdiff, ?_, ?_⟩
    · simpa [zero_add] using hm1
    · have hmg : -g = ![0, -1, -2, 1, 2] := by
        ext i; fin_cases i <;> norm_num [g]
      simpa [zero_sub, hmg] using hm2
  exact ⟨hF_tree, hF_conf, hnot_ext⟩

end Examples

end Papers.arxiv_2308_07396

end
