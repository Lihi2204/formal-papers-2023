module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xueyi Huang, Kinkar Chandra Das, Shunlai
   Zhu, "Toughness and normalized Laplacian eigenvalues of graphs", arXiv:2301.02981,
   https://arxiv.org/abs/2301.02981v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SpectralGraph.AlgebraicConnectivity.VertexDeletion
public import PaperLib.Combinatorics.SimpleGraph.Fragment
public import PaperLib.Combinatorics.SimpleGraph.Spectrum
public import PaperLib.Combinatorics.SimpleGraph.Toughness.Basic
public import PaperLib.Combinatorics.SpectralGraph.NormalizedCheeger
public import PaperLib.Combinatorics.SpectralGraph.RatioIndependence
public import Mathlib.Data.EReal.Basic

import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Toughness, Normalized Laplacian Spectral Shift, and Subset-Sum Foundations

Core graph-theoretic and spectral definitions, structural APIs, Laplacian eigenvalue inequalities,
bipartite cut-subgraph degrees, and the subset-sum lemma underlying `arXiv:2301.02981` under
standard Lean axioms:

1. **Component counts, vertex sets, and disconnecting cuts (`compCount`, `compVerts`,
   `IsDisconnectCut`)**: connected component counts $\omega_{G - S}$ and vertex sets of $G - S$,
   disconnectedness equivalence when $|S| + 2 \le |V|$, cut existence iff $G \ne \top$,
   $\omega_{G - S} \le \alpha_G$, and comparison with `SimpleGraph.vertexConnectivity`.
2. **Graph toughness (`SimpleGraph.toughness`, `realToughness`, `tauRatio`)**: bridging lemmas
   between canonical `G.toughness : EReal` ($\tau_{K_n} = \top$),
   `realToughness G = G.toughness.toReal`, cut attainment, positivity on connected non-complete
   graphs, isomorphism invariance, and the continuous rational map $t \mapsto t / (t + 1)$ extended
   by $1$ at $\top$.
3. **Normalized and combinatorial Laplacian spectra (`normLapEigenvalues`,
   `normLapSecondEigenvalue`, `normLapSpectralShift`)**: descending normalized
   Laplacian eigenvalues $\xi_1^G \ge \dots \ge \xi_n^G = 0$, duality with
   `SimpleGraph.normAdjEigenvalue`, spectral shift $\xi = \max\{|1 - \xi_1^G|, |1 - \xi_{n-1}^G|\}$,
   strict inequality $\xi_1^G > 1$ on nontrivial connected graphs, and combinatorial Laplacian
   bounds $\delta_G < \Delta_G + 1 \le \mu_1^G$ and $\mu_{n-1}^G \le \delta_G < \mu_1^G$.
4. **Bipartite cut subgraph (`bipartiteCutGraph`)**: spanning bipartite subgraph of edges between
   $I$ and $V \setminus I$, with exact degree identities on $I$ and $V \setminus I$.
5. **Subset-sum lemma (`exists_subset_sum_eq`, `exists_subset_sum_eq_fin`)**: every
   $0 \le \ell \le \sum_{i=1}^p n_i$ is a subset sum when $n_i \ge 1$ and $\sum_{i=1}^p n_i \le 2p -
   1$.

## Source correspondence

Corresponds to `main.tex`:
- Section 1 (lines 109–160): $\omega_{G - S}$, $\tau_G$, $\xi_1^G \ge \dots \ge \xi_n^G = 0$,
  $\xi = \max\{|1 - \xi_1^G|, |1 - \xi_{n-1}^G|\}$, and $\tau_G / (\tau_G + 1)$.
- Section 2, Lemmas 2.1 and 2.5:
  `exists_subset_sum_eq`, `exists_subset_sum_eq_fin`, and `bipartiteCutGraph`.
- Section 3 (lines 250–252): `exists_isNIndepSet_compCount`, `compCount_le_indepNum`, `compVerts`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2301_02981

open Finset Matrix SimpleGraph
open scoped BigOperators

/-- The second smallest normalized Laplacian eigenvalue $\xi_{n-1}^G$ (or `0` when `|V| < 2`). -/
@[nolint defsWithUnderscore]
noncomputable def normLapSecondEigenvalue {V : Type*} [Fintype V] (G : SimpleGraph V) : ℝ :=
  let _ := Classical.decEq V
  let _ := Classical.decRel G.Adj
  if h : 2 ≤ Fintype.card V then
    G.isHermitian_normLapMatrix.eigenvalues₀ ⟨Fintype.card V - 2, by omega⟩
  else 0

/-- Definitional unfolding of `normLapSecondEigenvalue`. -/
theorem normLapSecondEigenvalue_def {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    normLapSecondEigenvalue G =
      if h : 2 ≤ Fintype.card V then
        G.isHermitian_normLapMatrix.eigenvalues₀ ⟨Fintype.card V - 2, by omega⟩
      else 0 := by
  unfold normLapSecondEigenvalue
  congr!

/-- `normLapSecondEigenvalue` is always nonnegative. -/
theorem normLapSecondEigenvalue_nonneg {V : Type*} [Fintype V] (G : SimpleGraph V) :
    0 ≤ normLapSecondEigenvalue G := by
  classical
  rw [normLapSecondEigenvalue_def]
  split_ifs with h
  · exact G.eigenvalues₀_normLapMatrix_nonneg ⟨Fintype.card V - 2, by omega⟩
  · exact le_rfl

/-- `normLapSecondEigenvalue` is always at most `2`. -/
theorem normLapSecondEigenvalue_le_two {V : Type*} [Fintype V] (G : SimpleGraph V) :
    normLapSecondEigenvalue G ≤ 2 := by
  classical
  rw [normLapSecondEigenvalue_def]
  split_ifs with h
  · exact G.eigenvalues₀_normLapMatrix_le_two ⟨Fintype.card V - 2, by omega⟩
  · norm_num

/-- Graph isomorphisms preserve `normLapSecondEigenvalue`. -/
theorem Iso.normLapSecondEigenvalue_eq {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    normLapSecondEigenvalue G = normLapSecondEigenvalue H := by
  classical
  have hcard : Fintype.card V = Fintype.card W := Fintype.card_congr e.toEquiv
  rw [normLapSecondEigenvalue_def, normLapSecondEigenvalue_def]
  by_cases hV : 2 ≤ Fintype.card V
  · have hW : 2 ≤ Fintype.card W := hcard ▸ hV
    simp only [hV, hW, ↓reduceDIte]
    have heig := congr_fun e.eigenvalues₀_normLapMatrix_eq ⟨Fintype.card W - 2, by omega⟩
    refine Eq.trans ?_ heig.symm
    congr 1
    ext
    simp [hcard]
  · have hW : ¬ 2 ≤ Fintype.card W := hcard ▸ hV
    simp only [hV, hW, ↓reduceDIte]

/-- Descending real eigenvalues of the combinatorial Laplacian `G.lapMatrix ℝ`. -/
@[nolint defsWithUnderscore]
noncomputable def lapMatrixEigenvalues {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    Fin (Fintype.card V) → ℝ :=
  (G.isHermitian_lapMatrix ℝ).eigenvalues₀

/-- Definitional unfolding of `lapMatrixEigenvalues`. -/
theorem lapMatrixEigenvalues_def {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    lapMatrixEigenvalues G = (G.isHermitian_lapMatrix ℝ).eigenvalues₀ := by
  rfl

/-- `lapMatrixEigenvalues G` is antitone (nonincreasing). -/
theorem lapMatrixEigenvalues_antitone {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    Antitone (lapMatrixEigenvalues G) := by
  exact (G.isHermitian_lapMatrix ℝ).eigenvalues₀_antitone

/-- Every combinatorial Laplacian eigenvalue is nonnegative. -/
theorem lapMatrixEigenvalues_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (i : Fin (Fintype.card V)) : 0 ≤ lapMatrixEigenvalues G i := by
  exact Matrix.PosSemidef.eigenvalues₀_nonneg (G.posSemidef_lapMatrix ℝ) i

/-- Graph isomorphisms preserve `lapMatrixEigenvalues` up to `finCongr`. -/
theorem Iso.lapMatrixEigenvalues_eq {V W : Type*} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) :
    lapMatrixEigenvalues G =
      lapMatrixEigenvalues H ∘ finCongr (Fintype.card_congr e.toEquiv) := by
  have hreindex : H.lapMatrix ℝ = (G.lapMatrix ℝ).reindex e e := by
    ext u v
    rw [Matrix.reindex_apply, Matrix.submatrix_apply]
    let u' : V := (e : V ≃ W).symm u
    let v' : V := (e : V ≃ W).symm v
    have hu' : e u' = u := (e : V ≃ W).apply_symm_apply u
    have hv' : e v' = v := (e : V ≃ W).apply_symm_apply v
    have hdeg : H.degree u = G.degree u' := by
      rw [← hu', ← H.card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree]
      exact Finset.card_nbij (fun w ↦ e.symm w)
        (fun w hw ↦ by
          simp only [Finset.mem_coe, G.mem_neighborFinset]
          have hadj : H.Adj (e u') w := (H.mem_neighborFinset _ _).mp (Finset.mem_coe.mp hw)
          have : G.Adj (e.symm (e u')) (e.symm w) := e.symm.map_rel_iff.mpr hadj
          simpa using this)
        (fun _ _ _ _ h ↦ e.symm.injective h)
        (fun x hx ↦ ⟨e x, by
          simp only [Finset.mem_coe, H.mem_neighborFinset]
          exact e.map_rel_iff.mpr ((G.mem_neighborFinset _ _).mp (Finset.mem_coe.mp hx)), by simp⟩)
    change H.lapMatrix ℝ u v = G.lapMatrix ℝ u' v'
    simp only [SimpleGraph.lapMatrix, Matrix.sub_apply, SimpleGraph.degMatrix,
      Matrix.diagonal_apply, SimpleGraph.adjMatrix_apply]
    have huv : (u = v) ↔ (u' = v') := by
      constructor
      · intro h; apply e.injective; rw [hu', hv', h]
      · intro h; rw [← hu', ← hv', h]
    have hadj : H.Adj u v ↔ G.Adj u' v' := by
      rw [← hu', ← hv', e.map_rel_iff]
    simp only [huv, hadj, hdeg]
  have hchar : (G.lapMatrix ℝ).charpoly = (H.lapMatrix ℝ).charpoly := by
    rw [hreindex, Matrix.charpoly_reindex]
  have hlist :
      List.ofFn (G.isHermitian_lapMatrix ℝ).eigenvalues₀ =
        List.ofFn (H.isHermitian_lapMatrix ℝ).eigenvalues₀ := by
    rw [← (G.isHermitian_lapMatrix ℝ).sort_roots_charpoly_eq_eigenvalues₀,
      ← (H.isHermitian_lapMatrix ℝ).sort_roots_charpoly_eq_eigenvalues₀, hchar]
  rw [lapMatrixEigenvalues_def, lapMatrixEigenvalues_def]
  funext i
  have hget := congrArg (fun l : List ℝ ↦ l[i.val]?) hlist
  have hiW : i.val < Fintype.card W := (Fintype.card_congr e.toEquiv) ▸ i.isLt
  simp only [List.getElem?_ofFn, i.isLt, hiW, ↓reduceDIte, Option.some.injEq] at hget
  exact hget.trans (congrArg (H.isHermitian_lapMatrix ℝ).eigenvalues₀ (Fin.ext rfl))

/-! ### 1. Component Counts and Disconnecting Vertex Cuts -/

/-- The number of connected components $\omega_{G - S}$ of the induced subgraph of `G` obtained by
deleting the vertex finset `S`. -/
@[nolint defsWithUnderscore]
noncomputable def compCount {V : Type*} [Fintype V] (G : SimpleGraph V) (S : Finset V) : ℕ :=
  let _ := Classical.decEq V
  let _ := Classical.decRel G.Adj
  Fintype.card (G.induce ((S : Set V)ᶜ)).ConnectedComponent

/-- `compCount` equals `Nat.card` of the connected components of `G - S`. -/
theorem compCount_def {V : Type*} [Fintype V] (G : SimpleGraph V) (S : Finset V) :
    compCount G S = Nat.card (G.induce ((S : Set V)ᶜ)).ConnectedComponent := by
  classical
  simp [compCount]

/-- `compCount` agrees with `Fintype.card` whenever a `Fintype` instance on the connected
components of `G - S` is available. -/
theorem compCount_eq_fintype_card {V : Type*} [Fintype V] (G : SimpleGraph V) (S : Finset V)
    [Fintype (G.induce ((S : Set V)ᶜ)).ConnectedComponent] :
    compCount G S = Fintype.card (G.induce ((S : Set V)ᶜ)).ConnectedComponent := by
  rw [compCount_def, Nat.card_eq_fintype_card]

/-- A vertex finset `S` is a disconnecting cut of `G` if deleting `S` leaves at least two
connected components ($\omega_{G - S} \ge 2$). -/
@[nolint defsWithUnderscore]
def IsDisconnectCut {V : Type*} [Fintype V] (G : SimpleGraph V) (S : Finset V) : Prop :=
  2 ≤ compCount G S

/-- Definitional expansion of `IsDisconnectCut`. -/
theorem isDisconnectCut_def {V : Type*} [Fintype V] (G : SimpleGraph V) (S : Finset V) :
    IsDisconnectCut G S ↔ 2 ≤ compCount G S := by
  rfl

/-- Characterization of `IsDisconnectCut` as `2 ≤ compCount G S`. -/
@[simp, grind =]
theorem isDisconnectCut_iff {V : Type*} [Fintype V] {G : SimpleGraph V} {S : Finset V} :
    IsDisconnectCut G S ↔ 2 ≤ compCount G S := by
  rfl

/-- Every disconnecting cut leaves a positive number of connected components. -/
theorem IsDisconnectCut.compCount_pos {V : Type*} [Fintype V] {G : SimpleGraph V} {S : Finset V}
    (hS : IsDisconnectCut G S) : 0 < compCount G S :=
  Nat.zero_lt_of_lt hS

private def isoInduceComplFinset {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (S : Finset V) :
    G.induce ((S : Set V)ᶜ) ≃g H.induce (((S.map e.toEquiv.toEmbedding : Finset W) : Set W)ᶜ) where
  toFun x := ⟨e x.1, fun h ↦ by
    obtain ⟨z, hz, hze⟩ := Finset.mem_map.mp (Finset.mem_coe.mp h)
    exact x.2 (e.injective hze ▸ hz)⟩
  invFun y := ⟨e.symm y.1, fun h ↦ y.2 (Finset.mem_map.mpr ⟨e.symm y.1, h, e.apply_symm_apply y.1⟩)⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.1)
  right_inv y := Subtype.ext (e.apply_symm_apply y.1)
  map_rel_iff' := e.map_adj_iff

/-- Graph isomorphisms preserve `compCount` along mapped vertex subsets. -/
theorem Iso.compCount_eq {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (S : Finset V) :
    compCount H (S.map e.toEquiv.toEmbedding) = compCount G S := by
  rw [compCount_def, compCount_def]
  exact Nat.card_congr (isoInduceComplFinset e S).symm.connectedComponentEquiv

/-- Graph isomorphisms preserve `IsDisconnectCut` along mapped vertex subsets. -/
theorem Iso.isDisconnectCut_iff {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (S : Finset V) :
    IsDisconnectCut H (S.map e.toEquiv.toEmbedding) ↔ IsDisconnectCut G S := by
  rw [isDisconnectCut_def, isDisconnectCut_def, Iso.compCount_eq]

private lemma card_subtype_compl_finset {V : Type*} [Fintype V] [DecidableEq V] (S : Finset V) :
    Fintype.card ↑((S : Set V)ᶜ) = Fintype.card V - S.card := by
  have heq : Fintype.card ↑((S : Set V)ᶜ) = Fintype.card {x : V // x ∉ S} :=
    Fintype.card_congr (Equiv.refl _)
  rw [heq, Fintype.card_subtype_compl]; simp

/-- Every disconnecting cut `S` leaves at least two vertices outside `S`, so
`S.card + 2 ≤ Fintype.card V`. -/
theorem IsDisconnectCut.card_add_two_le {V : Type*} [Fintype V] {G : SimpleGraph V} {S : Finset V}
    (hS : IsDisconnectCut G S) : S.card + 2 ≤ Fintype.card V := by
  classical
  have hle : compCount G S ≤ Fintype.card ↑((S : Set V)ᶜ) := by
    rw [compCount_eq_fintype_card]
    exact Fintype.card_le_of_surjective _ (ConnectedComponent.ind fun v ↦ ⟨v, rfl⟩)
  have := card_subtype_compl_finset S; have := S.card_le_univ; have : 2 ≤ compCount G S := hS
  omega

/-- Every disconnecting cut `S` has complement finset of cardinality at least `2`. -/
theorem IsDisconnectCut.two_le_card_compl {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {S : Finset V} (hS : IsDisconnectCut G S) :
    2 ≤ (Sᶜ : Finset V).card := by
  have := hS.card_add_two_le; rw [Finset.card_compl]; omega

/-- Deleting a disconnecting cut `S` destroys preconnectedness of the remaining induced subgraph. -/
theorem IsDisconnectCut.not_preconnected_induce_compl {V : Type*} [Fintype V]
    {G : SimpleGraph V} {S : Finset V} (hS : IsDisconnectCut G S) :
    ¬ (G.induce ((S : Set V)ᶜ)).Preconnected := by
  classical
  intro hpre
  have := hpre.subsingleton_connectedComponent
  have hle : compCount G S ≤ 1 := by
    rw [compCount_eq_fintype_card]; exact Fintype.card_le_one_iff_subsingleton.mpr inferInstance
  have : 2 ≤ compCount G S := hS; omega

/-- Deleting a disconnecting cut `S` disconnects the remaining induced subgraph. -/
theorem IsDisconnectCut.not_connected_induce_compl {V : Type*} [Fintype V]
    {G : SimpleGraph V} {S : Finset V} (hS : IsDisconnectCut G S) :
    ¬ (G.induce ((S : Set V)ᶜ)).Connected :=
  fun hconn ↦ hS.not_preconnected_induce_compl hconn.preconnected

/-- Every disconnecting cut of a connected graph is nonempty (`0 < S.card`). -/
theorem IsDisconnectCut.card_pos_of_connected {V : Type*} [Fintype V]
    {G : SimpleGraph V} {S : Finset V} (hconn : G.Connected) (hS : IsDisconnectCut G S) :
    0 < S.card := by
  by_contra h0
  have hSe : S = ∅ := Finset.card_eq_zero.mp (by omega)
  subst hSe
  let φ : G ≃g G.induce (((∅ : Finset V) : Set V)ᶜ) :=
    { toFun := fun v ↦ ⟨v, by simp⟩, invFun := fun x ↦ x.1,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ Subtype.ext rfl, map_rel_iff' := Iff.rfl }
  exact hS.not_connected_induce_compl (φ.connected_iff.mp hconn)

/-- When at least two vertices lie outside `S` (`S.card + 2 ≤ Fintype.card V`), `S` is a
disconnecting cut if and only if `G.induce ((S : Set V)ᶜ)` is not connected. -/
theorem isDisconnectCut_iff_not_connected_induce_compl {V : Type*} [Fintype V]
    {G : SimpleGraph V} {S : Finset V} (hcard : S.card + 2 ≤ Fintype.card V) :
    IsDisconnectCut G S ↔ ¬ (G.induce ((S : Set V)ᶜ)).Connected := by
  refine ⟨IsDisconnectCut.not_connected_induce_compl, fun hnot ↦ ?_⟩
  classical
  let H := G.induce ((S : Set V)ᶜ)
  have := card_subtype_compl_finset S
  have : Nonempty ↑((S : Set V)ᶜ) := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨x, y, hnreach⟩ : ∃ x y : ↑((S : Set V)ᶜ), ¬ H.Reachable x y := by
    by_contra hall; push Not at hall; exact hnot ⟨hall⟩
  have : Nontrivial H.ConnectedComponent :=
    ⟨⟨_, _, fun heq ↦ hnreach (ConnectedComponent.exact heq)⟩⟩
  rw [isDisconnectCut_def, compCount_eq_fintype_card]; exact Fintype.one_lt_card

/-- Complete graphs admit no disconnecting vertex cuts. -/
theorem not_isDisconnectCut_top {V : Type*} [Fintype V] (S : Finset V) :
    ¬ IsDisconnectCut (⊤ : SimpleGraph V) S := by
  intro hS
  refine hS.not_preconnected_induce_compl fun x y ↦ ?_
  by_cases hxy : x = y
  · subst hxy; exact Reachable.refl x
  · exact Adj.reachable (Subtype.coe_ne_coe.mpr hxy)

/-- Every non-complete finite simple graph possesses a disconnecting vertex cut. -/
theorem exists_isDisconnectCut_of_ne_top {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G ≠ ⊤) : ∃ S : Finset V, IsDisconnectCut G S := by
  classical
  obtain ⟨u, v, huv, hnadj⟩ : ∃ u v : V, u ≠ v ∧ ¬ G.Adj u v := by
    by_contra hall; push Not at hall; apply hG; ext a b; exact ⟨fun h ↦ h.ne, fun h ↦ hall a b h⟩
  let S : Finset V := (Finset.univ.erase u).erase v
  have hS_card : S.card + 2 ≤ Fintype.card V := by
    have h1 : S.card + 1 = (Finset.univ.erase u).card :=
      Finset.card_erase_add_one (Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩)
    have h2 : (Finset.univ.erase u).card + 1 = Fintype.card V := by
      simpa using Finset.card_erase_add_one (Finset.mem_univ u)
    omega
  refine ⟨S, (isDisconnectCut_iff_not_connected_induce_compl hS_card).mpr fun hconn ↦ ?_⟩
  obtain ⟨w⟩ := hconn ⟨u, by simp [S, huv]⟩ ⟨v, by simp [S]⟩
  have hstay : ∀ {a b : ↑((S : Set V)ᶜ)},
      (G.induce ((S : Set V)ᶜ)).Walk a b → a.1 = u → b.1 = u := by
    intro a b p; induction p with
    | nil => exact id
    | @cons x y z hxy _ ih =>
        intro hx
        have hy : y.1 = u ∨ y.1 = v := by
          have hyS : y.1 ∉ S := y.2
          simp only [S, Finset.mem_erase, Finset.mem_univ, and_true, not_and, not_not] at hyS
          by_cases hv : y.1 = v
          · exact Or.inr hv
          · exact Or.inl (hyS hv)
        rcases hy with hyu | hyv
        · exact ih hyu
        · exact False.elim (hnadj (hx ▸ hyv ▸ hxy))
  exact huv (hstay w rfl).symm

/-- A finite simple graph admits a disconnecting vertex cut if and only if it is non-complete. -/
theorem exists_isDisconnectCut_iff_ne_top {V : Type*} [Fintype V] {G : SimpleGraph V} :
    (∃ S : Finset V, IsDisconnectCut G S) ↔ G ≠ ⊤ :=
  ⟨fun ⟨S, hS⟩ htop ↦ not_isDisconnectCut_top S (htop ▸ hS), exists_isDisconnectCut_of_ne_top⟩

/-- Selecting one representative vertex from each connected component of `G - S` produces an
independent vertex finset `I` disjoint from `S` of cardinality `compCount G S`. -/
theorem exists_isNIndepSet_compCount {V : Type*} [Fintype V] (G : SimpleGraph V) (S : Finset V) :
    ∃ I : Finset V, Disjoint I S ∧ G.IsIndepSet (I : Set V) ∧ I.card = compCount G S := by
  classical
  let H := G.induce ((S : Set V)ᶜ)
  have hsurj : ∀ c : H.ConnectedComponent, ∃ v : ↑((S : Set V)ᶜ), H.connectedComponentMk v = c :=
    ConnectedComponent.ind fun v ↦ ⟨v, rfl⟩
  let rep : H.ConnectedComponent → ↑((S : Set V)ᶜ) := fun c ↦ (hsurj c).choose
  have hrep_mk : ∀ c : H.ConnectedComponent, H.connectedComponentMk (rep c) = c :=
    fun c ↦ (hsurj c).choose_spec
  let emb : H.ConnectedComponent ↪ V := ⟨fun c ↦ (rep c).1, fun c₁ c₂ heq ↦ by
    rw [← hrep_mk c₁, ← hrep_mk c₂, Subtype.ext heq]⟩
  refine ⟨Finset.univ.map emb, Finset.disjoint_left.mpr fun v hvI hvS ↦ ?_,
    fun u hu v hv huv hadj ↦ ?_, ?_⟩
  · obtain ⟨c, _, rfl⟩ := Finset.mem_map.mp hvI; exact (rep c).2 hvS
  · obtain ⟨c₁, _, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hu)
    obtain ⟨c₂, _, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hv)
    have hreach : H.Reachable (rep c₁) (rep c₂) := Adj.reachable hadj
    exact huv (congrArg emb
      ((hrep_mk c₁).symm.trans ((ConnectedComponent.sound hreach).trans (hrep_mk c₂))))
  · rw [Finset.card_map, Finset.card_univ, compCount_eq_fintype_card]

/-- The number of connected components of `G - S` never exceeds the independence number
`G.indepNum`. -/
theorem compCount_le_indepNum {V : Type*} [Fintype V] (G : SimpleGraph V) (S : Finset V) :
    compCount G S ≤ G.indepNum := by
  obtain ⟨I, _, hI, hcard⟩ := exists_isNIndepSet_compCount G S
  rw [← hcard]; exact hI.card_le_indepNum

/-- If `G` admits a disconnecting vertex cut `S`, its independence number is at least `2`. -/
theorem IsDisconnectCut.two_le_indepNum {V : Type*} [Fintype V] {G : SimpleGraph V} {S : Finset V}
    (hS : IsDisconnectCut G S) : 2 ≤ G.indepNum :=
  le_trans hS (compCount_le_indepNum G S)

/-- Every disconnecting vertex cut `S` upper-bounds the vertex connectivity:
`G.vertexConnectivity ≤ S.card`. -/
theorem IsDisconnectCut.vertexConnectivity_le {V : Type*} [Fintype V]
    {G : SimpleGraph V} {S : Finset V} (hS : IsDisconnectCut G S) :
    G.vertexConnectivity ≤ (S.card : ℕ∞) := by
  have hcut : G.IsVertexCut (S : Set V) :=
    (G.isVertexCut_def (S : Set V)).mpr (Or.inl hS.not_connected_induce_compl)
  simpa [Set.encard_coe_eq_coe_finsetCard] using hcut.vertexConnectivity_le

/-- The vertex finset in `V` of a connected component `c` of the induced subgraph `G - S`. -/
@[nolint defsWithUnderscore]
noncomputable def compVerts {V : Type*} [Fintype V] (G : SimpleGraph V) (S : Finset V)
    (c : (G.induce ((S : Set V)ᶜ)).ConnectedComponent) : Finset V :=
  let _ := Classical.decEq V
  let _ := Classical.decRel G.Adj
  let _ : DecidableEq (G.induce ((S : Set V)ᶜ)).ConnectedComponent := Classical.decEq _
  (Finset.univ.filter fun x : ↑((S : Set V)ᶜ) ↦
    (G.induce ((S : Set V)ᶜ)).connectedComponentMk x = c).map (Function.Embedding.subtype _)

/-- Definitional expansion of `compVerts`. -/
theorem compVerts_def {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (S : Finset V)
    (c : (G.induce ((S : Set V)ᶜ)).ConnectedComponent)
    [DecidableEq (G.induce ((S : Set V)ᶜ)).ConnectedComponent] :
    compVerts G S c =
      (Finset.univ.filter fun x : ↑((S : Set V)ᶜ) ↦
        (G.induce ((S : Set V)ᶜ)).connectedComponentMk x = c).map
        (Function.Embedding.subtype _) := by
  unfold compVerts; congr!

/-- Membership characterization for `compVerts G S c`. -/
@[simp, grind =]
theorem mem_compVerts_iff {V : Type*} [Fintype V] {G : SimpleGraph V} {S : Finset V}
    {c : (G.induce ((S : Set V)ᶜ)).ConnectedComponent} {v : V} :
    v ∈ compVerts G S c ↔
      ∃ hv : v ∉ S, (G.induce ((S : Set V)ᶜ)).connectedComponentMk ⟨v, hv⟩ = c := by
  let _ := Classical.decEq V
  let _ : DecidableEq (G.induce ((S : Set V)ᶜ)).ConnectedComponent := Classical.decEq _
  rw [compVerts_def]
  simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
    Function.Embedding.coe_subtype, Subtype.exists, Set.mem_compl_iff, Finset.mem_coe]
  exact ⟨fun ⟨w, hw, hc, hwv⟩ ↦ ⟨hwv ▸ hw, hwv ▸ hc⟩, fun ⟨hv, hc⟩ ↦ ⟨v, hv, hc, rfl⟩⟩

/-- Every vertex in `compVerts G S c` lies outside `S`. -/
theorem notMem_of_mem_compVerts {V : Type*} [Fintype V] {G : SimpleGraph V} {S : Finset V}
    {c : (G.induce ((S : Set V)ᶜ)).ConnectedComponent} {v : V} (hv : v ∈ compVerts G S c) :
    v ∉ S :=
  (mem_compVerts_iff.mp hv).1

/-- `compVerts G S c` is contained in the complement finset `Sᶜ`. -/
theorem compVerts_subset_compl {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (S : Finset V) (c : (G.induce ((S : Set V)ᶜ)).ConnectedComponent) :
    compVerts G S c ⊆ Sᶜ :=
  fun _ hv ↦ Finset.mem_compl.mpr (notMem_of_mem_compVerts hv)

/-- Every connected component of `G - S` has a nonempty vertex finset. -/
theorem compVerts_nonempty {V : Type*} [Fintype V] (G : SimpleGraph V) (S : Finset V)
    (c : (G.induce ((S : Set V)ᶜ)).ConnectedComponent) :
    (compVerts G S c).Nonempty :=
  ConnectedComponent.ind (fun x ↦ ⟨x.1, mem_compVerts_iff.mpr ⟨x.2, rfl⟩⟩) c

/-- Every connected component of `G - S` has positive cardinality. -/
theorem card_compVerts_pos {V : Type*} [Fintype V] (G : SimpleGraph V) (S : Finset V)
    (c : (G.induce ((S : Set V)ᶜ)).ConnectedComponent) :
    0 < (compVerts G S c).card :=
  (compVerts_nonempty G S c).card_pos

/-- Distinct connected components of `G - S` have disjoint vertex finsets. -/
theorem disjoint_compVerts_of_ne {V : Type*} [Fintype V] {G : SimpleGraph V} {S : Finset V}
    {c₁ c₂ : (G.induce ((S : Set V)ᶜ)).ConnectedComponent} (hne : c₁ ≠ c₂) :
    Disjoint (compVerts G S c₁) (compVerts G S c₂) := by
  let _ := Classical.decEq V
  refine Finset.disjoint_left.mpr fun v hv₁ hv₂ ↦ hne ?_
  exact (mem_compVerts_iff.mp hv₁).2.symm.trans (mem_compVerts_iff.mp hv₂).2

/-- Two adjacent vertices outside `S` belong to the same connected component of `G - S`. -/
private lemma compVerts_eq_of_adj {V : Type*} [Fintype V] {G : SimpleGraph V} {S : Finset V}
    {u v : V} {c : (G.induce ((S : Set V)ᶜ)).ConnectedComponent}
    (hu : u ∈ compVerts G S c) (hv : v ∉ S) (hadj : G.Adj u v) :
    v ∈ compVerts G S c := by
  obtain ⟨huS, huc⟩ := mem_compVerts_iff.mp hu
  have hreach : (G.induce ((S : Set V)ᶜ)).Reachable ⟨v, hv⟩ ⟨u, huS⟩ := Adj.reachable hadj.symm
  exact mem_compVerts_iff.mpr ⟨hv, (ConnectedComponent.sound hreach).trans huc⟩

/-- Distinct connected components of `G - S` have zero interedges between them. -/
theorem interedges_compVerts_eq_empty_of_ne {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    {c₁ c₂ : (G.induce ((S : Set V)ᶜ)).ConnectedComponent} (hne : c₁ ≠ c₂) :
    G.interedges (compVerts G S c₁) (compVerts G S c₂) = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro p hp
  obtain ⟨hu, hv, hadj⟩ := G.mem_interedges_iff.mp hp
  have hv₁ := compVerts_eq_of_adj hu (notMem_of_mem_compVerts hv) hadj
  exact hne ((mem_compVerts_iff.mp hv₁).2.symm.trans (mem_compVerts_iff.mp hv).2)

/-- A singleton connected component of `G - S` has zero interedges to the entire complement `Sᶜ`. -/
theorem interedges_compVerts_compl_eq_empty_of_card_eq_one {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    {c : (G.induce ((S : Set V)ᶜ)).ConnectedComponent} (hc : (compVerts G S c).card = 1) :
    G.interedges (compVerts G S c) Sᶜ = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro p hp
  obtain ⟨hu, hv, hadj⟩ := G.mem_interedges_iff.mp hp
  have hv_mem := compVerts_eq_of_adj hu (Finset.mem_compl.mp hv) hadj
  obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hc
  rw [hw] at hu hv_mem
  exact G.ne_of_adj hadj ((Finset.mem_singleton.mp hu).trans (Finset.mem_singleton.mp hv_mem).symm)

/-- The disjoint union of `compVerts G S c` over all connected components `c` equals `Sᶜ`. -/
theorem biUnion_compVerts_eq_compl {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (S : Finset V)
    [Fintype (G.induce ((S : Set V)ᶜ)).ConnectedComponent] :
    Finset.univ.biUnion (compVerts G S) = Sᶜ := by
  ext v
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, mem_compVerts_iff, Finset.mem_compl]
  exact ⟨fun ⟨_, hv, _⟩ ↦ hv, fun hv ↦ ⟨_, hv, rfl⟩⟩

/-- Cardinality of a `Finset.biUnion` of `compVerts G S` over a finset of components `I`. -/
theorem card_biUnion_compVerts {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (S : Finset V)
    (I : Finset (G.induce ((S : Set V)ᶜ)).ConnectedComponent) :
    (I.biUnion (compVerts G S)).card = ∑ c ∈ I, (compVerts G S c).card :=
  Finset.card_biUnion fun _ _ _ _ hne ↦ disjoint_compVerts_of_ne hne

/-- The sum of `(compVerts G S c).card` over all components `c` of `G - S` equals `(Sᶜ).card`. -/
theorem sum_card_compVerts_eq_card_compl {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (S : Finset V)
    [Fintype (G.induce ((S : Set V)ᶜ)).ConnectedComponent] :
    ∑ c : (G.induce ((S : Set V)ᶜ)).ConnectedComponent, (compVerts G S c).card =
      (Sᶜ : Finset V).card := by
  rw [← card_biUnion_compVerts, biUnion_compVerts_eq_compl]

/-- The number of connected components of `G - S` never exceeds `(Sᶜ : Finset V).card`. -/
theorem compCount_le_card_compl {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (S : Finset V) :
    compCount G S ≤ (Sᶜ : Finset V).card := by
  classical
  rw [compCount_eq_fintype_card, ← sum_card_compVerts_eq_card_compl G S]
  calc Fintype.card (G.induce ((S : Set V)ᶜ)).ConnectedComponent
      = ∑ _c : (G.induce ((S : Set V)ᶜ)).ConnectedComponent, 1 := by simp
    _ ≤ ∑ c : (G.induce ((S : Set V)ᶜ)).ConnectedComponent, (compVerts G S c).card :=
        Finset.sum_le_sum fun c _ ↦ card_compVerts_pos G S c

/-! ### 2. Graph Toughness and the Continuous Toughness Ratio -/

/-- Real-valued toughness of a simple graph `G`, defined as `G.toughness.toReal` (taking
finite infimum value on non-complete finite graphs and `0` on complete graphs). -/
@[nolint defsWithUnderscore]
noncomputable def realToughness {V : Type*} (G : SimpleGraph V) : ℝ :=
  G.toughness.toReal

/-- Definitional expansion of `realToughness`. -/
theorem realToughness_def {V : Type*} (G : SimpleGraph V) :
    realToughness G = G.toughness.toReal := by
  rw [realToughness]

/-- Continuous extension of $t \mapsto t / (t + 1)$ to `EReal`, mapping `⊤` to `1` and finite `r`
to `r / (r + 1)`. -/
@[nolint defsWithUnderscore]
noncomputable def tauRatio (t : EReal) : ℝ :=
  if t = ⊤ then 1 else t.toReal / (t.toReal + 1)

/-- Definitional expansion of `tauRatio`. -/
theorem tauRatio_def (t : EReal) :
    tauRatio t = if t = ⊤ then 1 else t.toReal / (t.toReal + 1) := by
  rfl

/-- Evaluation of `tauRatio` at `⊤`. -/
@[simp, grind =]
theorem tauRatio_top : tauRatio ⊤ = 1 := by simp [tauRatio]

/-- Evaluation of `tauRatio` on coerced real numbers. -/
@[simp, grind =]
theorem tauRatio_coe (r : ℝ) : tauRatio (r : EReal) = r / (r + 1) := by simp [tauRatio]

/-- For every nonnegative finite real `r`, `tauRatio (r : EReal) < 1`. -/
theorem tauRatio_coe_lt_one {r : ℝ} (hr : 0 ≤ r) : tauRatio (r : EReal) < 1 := by
  rw [tauRatio_coe, div_lt_one (by linarith)]; linarith

/-- Monotonicity of `tauRatio` on nonnegative extended reals `0 ≤ a ≤ b`. -/
theorem tauRatio_mono {a b : EReal} (ha : 0 ≤ a) (hab : a ≤ b) :
    tauRatio a ≤ tauRatio b := by
  induction a using EReal.rec with
  | bot => exact absurd ha (by simp)
  | top => rw [top_le_iff.mp hab]
  | coe r =>
      have hr : 0 ≤ r := EReal.coe_nonneg.mp ha
      induction b using EReal.rec with
      | bot => exact absurd (ha.trans hab) (by simp)
      | top => rw [tauRatio_top]; exact (tauRatio_coe_lt_one hr).le
      | coe s =>
          have hrs : r ≤ s := EReal.coe_le_coe_iff.mp hab
          rw [tauRatio_coe, tauRatio_coe, div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith

/-- The toughness of a complete graph is `⊤`. -/
theorem toughness_top {V : Type*} [Finite V] : (⊤ : SimpleGraph V).toughness = ⊤ :=
  SimpleGraph.toughness_eq_top_iff.mpr rfl

/-- `G.toughness` is always nonnegative. -/
theorem toughness_nonneg {V : Type*} (G : SimpleGraph V) : 0 ≤ G.toughness :=
  SimpleGraph.zero_le_toughness G

/-- Lower-bound characterization of `G.toughness` in terms of disconnecting vertex cuts `S`. -/
theorem coe_le_toughness_iff_forall_isDisconnectCut {V : Type*} [Fintype V]
    {G : SimpleGraph V} {c : ℝ} :
    (c : EReal) ≤ G.toughness ↔
      ∀ S : Finset V, IsDisconnectCut G S → c ≤ (S.card : ℝ) / (compCount G S : ℝ) := by
  rw [SimpleGraph.coe_le_toughness_iff, SimpleGraph.isTough_iff_finset]
  refine ⟨fun h S hS ↦ ?_, fun h S hS ↦ ?_⟩
  · have hmul := h S (by rwa [← compCount_def])
    rw [← compCount_def] at hmul
    exact (le_div_iff₀ (Nat.cast_pos.mpr hS.compCount_pos)).mpr hmul
  · have hS' : IsDisconnectCut G S := by rwa [isDisconnectCut_def, compCount_def]
    rw [← compCount_def]
    exact (le_div_iff₀ (Nat.cast_pos.mpr hS'.compCount_pos)).mp (h S hS')

/-- Every disconnecting vertex cut `S` gives an upper bound on `G.toughness`. -/
theorem toughness_le_of_isDisconnectCut {V : Type*} [Fintype V] {G : SimpleGraph V} {S : Finset V}
    (hS : IsDisconnectCut G S) :
    G.toughness ≤ ((S.card : ℝ) / (compCount G S : ℝ) : EReal) := by
  have hS' : 2 ≤ Nat.card (G.induce (S : Set V)ᶜ).ConnectedComponent := by
    rwa [← compCount_def]
  have hne : (compCount G S : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hS.compCount_pos.ne'
  refine SimpleGraph.toughness_le_of_cut hS' ?_
  rw [Set.ncard_coe_finset, ← compCount_def, inv_mul_cancel_right₀ hne]

/-- `realToughness` of a complete graph is `0`. -/
@[simp, grind =]
theorem realToughness_top {V : Type*} [Finite V] : realToughness (⊤ : SimpleGraph V) = 0 := by
  rw [realToughness_def, toughness_top, EReal.toReal_top]

/-- `realToughness G` is always nonnegative. -/
theorem realToughness_nonneg {V : Type*} (G : SimpleGraph V) : 0 ≤ realToughness G := by
  rw [realToughness_def]; exact EReal.toReal_nonneg (SimpleGraph.zero_le_toughness G)

/-- Every non-complete finite simple graph `G` possesses a disconnecting vertex cut `S` attaining
`realToughness G = S.card / compCount G S`. -/
theorem exists_isDisconnectCut_eq_realToughness {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G ≠ ⊤) :
    ∃ S : Finset V, IsDisconnectCut G S ∧
      realToughness G = (S.card : ℝ) / (compCount G S : ℝ) := by
  classical
  obtain ⟨S₀, hS₀_comp, hS₀_eq⟩ := SimpleGraph.exists_cut_toughness_eq_div hG
  let S : Finset V := S₀.toFinset
  have hS_coe : (S : Set V) = S₀ := Set.coe_toFinset S₀
  refine ⟨S, by rw [isDisconnectCut_def, compCount_def, hS_coe]; exact hS₀_comp, ?_⟩
  rw [realToughness_def, hS₀_eq, EReal.toReal_coe, compCount_def, ← hS_coe, Set.ncard_coe_finset]

/-- Every non-complete finite simple graph `G` satisfies `G.toughness = (realToughness G : EReal)`.
-/
theorem toughness_eq_coe_realToughness {V : Type*} [Finite V] {G : SimpleGraph V} (hG : G ≠ ⊤) :
    G.toughness = (realToughness G : EReal) := by
  have hne_top : G.toughness ≠ ⊤ := mt SimpleGraph.toughness_eq_top_iff.mp hG
  have hne_bot : G.toughness ≠ ⊥ :=
    ne_of_gt (lt_of_lt_of_le (by simp) (SimpleGraph.zero_le_toughness G))
  exact (EReal.coe_toReal hne_top hne_bot).symm

/-- Every non-complete finite simple graph `G` possesses a disconnecting vertex cut `S` attaining
both `realToughness G` and `G.toughness`. -/
theorem exists_isDisconnectCut_eq_toughness {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G ≠ ⊤) :
    ∃ S : Finset V, IsDisconnectCut G S ∧
      realToughness G = (S.card : ℝ) / (compCount G S : ℝ) ∧
      G.toughness = ((S.card : ℝ) / (compCount G S : ℝ) : EReal) := by
  obtain ⟨S, hS, hreal⟩ := exists_isDisconnectCut_eq_realToughness hG
  exact ⟨S, hS, hreal, by rw [toughness_eq_coe_realToughness hG, hreal, EReal.coe_div]⟩

/-- Infimum formula for `G.toughness` over all disconnecting vertex cuts `S`. -/
theorem toughness_eq_sInf_isDisconnectCut {V : Type*} [Fintype V] (G : SimpleGraph V) :
    G.toughness =
      sInf {((S.card : ℝ) / (compCount G S : ℝ) : EReal) |
        (S : Finset V) (_ : IsDisconnectCut G S)} := by
  refine le_antisymm (le_sInf fun _ ⟨S, hS, h⟩ ↦ h ▸ toughness_le_of_isDisconnectCut hS) ?_
  by_cases hG : G = ⊤
  · subst hG; rw [toughness_top]; exact le_top
  · obtain ⟨S, hS, _, hG_eq⟩ := exists_isDisconnectCut_eq_toughness hG
    rw [hG_eq]; exact sInf_le ⟨S, hS, rfl⟩

/-- Every disconnecting vertex cut `S` gives an upper bound on `realToughness G`. -/
theorem realToughness_le_of_isDisconnectCut {V : Type*} [Fintype V]
    {G : SimpleGraph V} {S : Finset V} (hS : IsDisconnectCut G S) :
    realToughness G ≤ (S.card : ℝ) / (compCount G S : ℝ) := by
  have hne : G ≠ ⊤ := exists_isDisconnectCut_iff_ne_top.mp ⟨S, hS⟩
  have hle := toughness_le_of_isDisconnectCut hS
  rwa [toughness_eq_coe_realToughness hne, ← EReal.coe_div, EReal.coe_le_coe_iff] at hle

/-- Lower-bound characterization of `realToughness G` on non-complete graphs. -/
theorem le_realToughness_iff {V : Type*} [Fintype V] {G : SimpleGraph V} (hG : G ≠ ⊤) {c : ℝ} :
    c ≤ realToughness G ↔
      ∀ S : Finset V, IsDisconnectCut G S → c ≤ (S.card : ℝ) / (compCount G S : ℝ) := by
  rw [← coe_le_toughness_iff_forall_isDisconnectCut, toughness_eq_coe_realToughness hG,
    EReal.coe_le_coe_iff]

/-- Every connected non-complete finite simple graph has strictly positive `realToughness`. -/
theorem realToughness_pos {V : Type*} [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) (hG : G ≠ ⊤) : 0 < realToughness G := by
  let _ := Fintype.ofFinite V
  obtain ⟨S, hS, heq⟩ := exists_isDisconnectCut_eq_realToughness hG
  rw [heq]
  exact div_pos (Nat.cast_pos.mpr (hS.card_pos_of_connected hconn))
    (Nat.cast_pos.mpr hS.compCount_pos)

/-- Graph isomorphisms preserve `realToughness`. -/
theorem Iso.realToughness_eq {V W : Type*}
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    realToughness G = realToughness H := by
  rw [realToughness_def, realToughness_def, e.toughness_eq]

/-! ### 3. Normalized Laplacian Spectrum, Spectral Shift, and Laplacian Strict Bounds -/

/-- Descending real normalized Laplacian eigenvalues $\xi_1^G \ge \xi_2^G \ge \dots \ge \xi_n^G$ of
a finite simple graph `G`, indexed by `Fin (Fintype.card V)`. -/
@[nolint defsWithUnderscore]
noncomputable def normLapEigenvalues {V : Type*} [Fintype V] (G : SimpleGraph V) :
    Fin (Fintype.card V) → ℝ :=
  let _ := Classical.decEq V
  let _ := Classical.decRel G.Adj
  G.isHermitian_normLapMatrix.eigenvalues₀

/-- Definitional unfolding of `normLapEigenvalues`. -/
theorem normLapEigenvalues_def {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    normLapEigenvalues G = G.isHermitian_normLapMatrix.eigenvalues₀ := by
  unfold normLapEigenvalues; congr!

/-- The normalized Laplacian spectral shift $\xi = \max\{|1 - \xi_1^G|, |1 - \xi_{n-1}^G|\}$. -/
@[nolint defsWithUnderscore]
noncomputable def normLapSpectralShift {V : Type*} [Fintype V] (G : SimpleGraph V) : ℝ :=
  max |1 - G.maxNormLapEigenvalue| |1 - normLapSecondEigenvalue G|

/-- Definitional expansion of `normLapSpectralShift`. -/
theorem normLapSpectralShift_def {V : Type*} [Fintype V] (G : SimpleGraph V) :
    normLapSpectralShift G =
      max |1 - G.maxNormLapEigenvalue| |1 - normLapSecondEigenvalue G| := by
  rw [normLapSpectralShift]

/-- `normLapEigenvalues G` is antitone (nonincreasing). -/
theorem normLapEigenvalues_antitone {V : Type*} [Fintype V] (G : SimpleGraph V) :
    Antitone (normLapEigenvalues G) := by
  classical
  rw [normLapEigenvalues_def]
  exact G.isHermitian_normLapMatrix.eigenvalues₀_antitone

/-- Every normalized Laplacian eigenvalue is nonnegative. -/
theorem normLapEigenvalues_nonneg {V : Type*} [Fintype V] (G : SimpleGraph V)
    (i : Fin (Fintype.card V)) : 0 ≤ normLapEigenvalues G i := by
  classical
  rw [normLapEigenvalues_def]
  exact G.eigenvalues₀_normLapMatrix_nonneg i

/-- Every normalized Laplacian eigenvalue is at most `2`. -/
theorem normLapEigenvalues_le_two {V : Type*} [Fintype V] (G : SimpleGraph V)
    (i : Fin (Fintype.card V)) : normLapEigenvalues G i ≤ 2 := by
  classical
  rw [normLapEigenvalues_def]
  exact G.eigenvalues₀_normLapMatrix_le_two i

/-- On any nonempty vertex type, the index-`0` entry of `normLapEigenvalues G` equals
`G.maxNormLapEigenvalue`. -/
theorem normLapEigenvalues_zero_eq_maxNormLapEigenvalue {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) :
    normLapEigenvalues G ⟨0, Fintype.card_pos⟩ = G.maxNormLapEigenvalue := by
  classical
  rw [normLapEigenvalues_def, G.maxNormLapEigenvalue_def,
    dite_eq_left_of_eq_true (eq_true Fintype.card_pos)]

/-- Exact spectral duality `1 - normLapEigenvalues G i = G.normAdjEigenvalue (Fin.rev i)`. -/
theorem one_sub_normLapEigenvalues_eq_normAdjEigenvalue {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (i : Fin (Fintype.card V)) :
    1 - normLapEigenvalues G i = G.normAdjEigenvalue (Fin.rev i) := by
  rw [normLapEigenvalues_def, G.normAdjEigenvalue_eq_one_sub_normLapMatrix, Fin.rev_rev]

/-- On any nonempty vertex type, the smallest normalized Laplacian eigenvalue $\xi_n^G$ equals `0`.
-/
theorem normLapEigenvalues_last_eq_zero {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V) :
    normLapEigenvalues G ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos zero_lt_one⟩ = 0 := by
  classical
  let lastIdx : Fin (Fintype.card V) :=
    ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos zero_lt_one⟩
  have hrev : Fin.rev lastIdx = ⟨0, Fintype.card_pos⟩ := by
    ext; simp [lastIdx, Fin.rev]; omega
  have h1 := one_sub_normLapEigenvalues_eq_normAdjEigenvalue G lastIdx
  rw [hrev, G.normAdjEigenvalue_zero_eq_one] at h1; linarith

/-- Duality between `1 - G.maxNormLapEigenvalue` and the smallest normalized adjacency eigenvalue
`G.normAdjEigenvalue ⟨Fintype.card V - 1, _⟩`. -/
theorem one_sub_maxNormLapEigenvalue_eq_normAdjEigenvalue_last {V : Type*} [Fintype V] [Nonempty V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    1 - G.maxNormLapEigenvalue =
      G.normAdjEigenvalue ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos zero_lt_one⟩ := by
  rw [← normLapEigenvalues_zero_eq_maxNormLapEigenvalue,
    one_sub_normLapEigenvalues_eq_normAdjEigenvalue]
  congr 1

private lemma normLapSecondEigenvalue_eq_of_two_le_card {V : Type*} [Fintype V]
    (G : SimpleGraph V) (h : 2 ≤ Fintype.card V) :
    normLapSecondEigenvalue G = normLapEigenvalues G ⟨Fintype.card V - 2, by omega⟩ := by
  classical
  rw [normLapSecondEigenvalue_def, normLapEigenvalues_def,
    dite_eq_left_of_eq_true (eq_true h)]

/-- Duality between `1 - normLapSecondEigenvalue G` and the second largest normalized adjacency
eigenvalue `G.normAdjEigenvalue ⟨1, h⟩` when `2 ≤ Fintype.card V`. -/
theorem one_sub_normLapSecondEigenvalue_eq_normAdjEigenvalue_one {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (h : 2 ≤ Fintype.card V) :
    1 - normLapSecondEigenvalue G = G.normAdjEigenvalue ⟨1, h⟩ := by
  rw [normLapSecondEigenvalue_eq_of_two_le_card G h,
    one_sub_normLapEigenvalues_eq_normAdjEigenvalue]
  congr 1; ext; simp [Fin.rev]; omega

/-- Every normalized Laplacian eigenvalue $\xi_i^G$ except the trivial last eigenvalue $\xi_n^G = 0$
satisfies $|1 - \xi_i^G| \le \xi$. -/
theorem abs_one_sub_normLapEigenvalues_le_normLapSpectralShift {V : Type*} [Fintype V]
    (G : SimpleGraph V) {i : Fin (Fintype.card V)} (hi : (i : ℕ) + 1 < Fintype.card V) :
    |1 - normLapEigenvalues G i| ≤ normLapSpectralShift G := by
  have h2 : 2 ≤ Fintype.card V := by omega
  have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hmax : normLapEigenvalues G i ≤ G.maxNormLapEigenvalue := by
    rw [← normLapEigenvalues_zero_eq_maxNormLapEigenvalue]
    exact normLapEigenvalues_antitone G (Fin.mk_le_mk.mpr (Nat.zero_le _))
  have hmin : normLapSecondEigenvalue G ≤ normLapEigenvalues G i := by
    rw [normLapSecondEigenvalue_eq_of_two_le_card G h2]
    exact normLapEigenvalues_antitone G (Fin.mk_le_mk.mpr (by omega))
  rw [normLapSpectralShift_def, abs_le]
  refine ⟨?_, ?_⟩
  · have := neg_abs_le (1 - G.maxNormLapEigenvalue)
    have := neg_le_neg (le_max_left |1 - G.maxNormLapEigenvalue| |1 - normLapSecondEigenvalue G|)
    linarith
  · exact (by linarith : 1 - normLapEigenvalues G i ≤ 1 - normLapSecondEigenvalue G).trans
      ((le_abs_self _).trans (le_max_right _ _))

/-- Every non-leading normalized adjacency eigenvalue `G.normAdjEigenvalue j` (`0 < j`) is bounded
in absolute value by `normLapSpectralShift G`. -/
theorem abs_normAdjEigenvalue_le_normLapSpectralShift {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {j : Fin (Fintype.card V)} (hj : 0 < (j : ℕ)) :
    |G.normAdjEigenvalue j| ≤ normLapSpectralShift G := by
  have hrev_lt : ((Fin.rev j : Fin (Fintype.card V)) : ℕ) + 1 < Fintype.card V := by
    simp only [Fin.val_rev]; omega
  have heq := one_sub_normLapEigenvalues_eq_normAdjEigenvalue G (Fin.rev j)
  rw [Fin.rev_rev] at heq; rw [← heq]
  exact abs_one_sub_normLapEigenvalues_le_normLapSpectralShift G hrev_lt

/-- Graph isomorphisms preserve `normLapEigenvalues` up to `finCongr`. -/
theorem Iso.normLapEigenvalues_eq {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    normLapEigenvalues H =
      normLapEigenvalues G ∘ finCongr (Fintype.card_congr e.toEquiv).symm := by
  classical
  rw [normLapEigenvalues_def, normLapEigenvalues_def]
  exact SimpleGraph.Iso.eigenvalues₀_normLapMatrix_eq e

/-- Graph isomorphisms preserve `SimpleGraph.maxNormLapEigenvalue`. -/
theorem Iso.maxNormLapEigenvalue_eq {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.maxNormLapEigenvalue = H.maxNormLapEigenvalue := by
  by_cases hne : Nonempty V
  · have : Nonempty W := ⟨e hne.some⟩
    rw [← normLapEigenvalues_zero_eq_maxNormLapEigenvalue G,
      ← normLapEigenvalues_zero_eq_maxNormLapEigenvalue H, Iso.normLapEigenvalues_eq e]; rfl
  · have : IsEmpty V := not_nonempty_iff.mp hne
    have : IsEmpty W := e.toEquiv.symm.isEmpty
    rw [G.maxNormLapEigenvalue_isEmpty, H.maxNormLapEigenvalue_isEmpty]

/-- Graph isomorphisms preserve `normLapSpectralShift`. -/
theorem Iso.normLapSpectralShift_eq {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    normLapSpectralShift G = normLapSpectralShift H := by
  rw [normLapSpectralShift_def, normLapSpectralShift_def, Iso.maxNormLapEigenvalue_eq e,
    Iso.normLapSecondEigenvalue_eq e]

/-- `normLapSpectralShift G` is always nonnegative. -/
theorem normLapSpectralShift_nonneg {V : Type*} [Fintype V] (G : SimpleGraph V) :
    0 ≤ normLapSpectralShift G :=
  (abs_nonneg _).trans (le_max_left _ _)

/-- `normLapSpectralShift G` never exceeds `1`. -/
theorem normLapSpectralShift_le_one {V : Type*} [Fintype V] (G : SimpleGraph V) :
    normLapSpectralShift G ≤ 1 := by
  rw [normLapSpectralShift_def]
  exact max_le (abs_le.mpr ⟨by linarith [G.maxNormLapEigenvalue_le_two],
    by linarith [G.maxNormLapEigenvalue_nonneg]⟩)
    (abs_le.mpr ⟨by linarith [normLapSecondEigenvalue_le_two G],
      by linarith [normLapSecondEigenvalue_nonneg G]⟩)

/-- On a nontrivial connected graph `G`, the largest normalized Laplacian eigenvalue satisfies
`1 < G.maxNormLapEigenvalue` (in fact `n / (n - 1) ≤ G.maxNormLapEigenvalue`). -/
theorem one_lt_maxNormLapEigenvalue {V : Type*} [Fintype V] [Nontrivial V] {G : SimpleGraph V}
    (hconn : G.Connected) : 1 < G.maxNormLapEigenvalue := by
  classical
  have h2 : 2 ≤ Fintype.card V := Fintype.one_lt_card
  have hdeg_pos : ∀ v : V, 0 < G.degree v := by
    intro v
    obtain ⟨w, hw⟩ := exists_ne v
    obtain ⟨p⟩ := hconn v w
    cases p with
    | nil => exact absurd rfl hw
    | @cons _ u _ hadj _ =>
        rw [← G.card_neighborFinset_eq_degree]
        exact Finset.card_pos.mpr ⟨u, (G.mem_neighborFinset v u).mpr hadj⟩
  let hH := G.isHermitian_normLapMatrix
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
  have htr : G.normLapMatrix.trace = (Fintype.card V : ℝ) := by
    rw [G.trace_normLapMatrix]; simp [fun v ↦ (hdeg_pos v).ne']
  have hsum_eig : ∑ i : Fin (Fintype.card V), normLapEigenvalues G i = (Fintype.card V : ℝ) := by
    have htr_eig : G.normLapMatrix.trace = ∑ v : V, hH.eigenvalues v := by
      simpa only [RCLike.ofReal_real_eq_id, id_eq] using hH.trace_eq_sum_eigenvalues
    have heq : ∑ i : Fin (Fintype.card V), normLapEigenvalues G i =
        ∑ v : V, hH.eigenvalues v := by
      rw [normLapEigenvalues_def]
      exact Fintype.sum_equiv e _ _ fun i ↦ by simp [Matrix.IsHermitian.eigenvalues, e]
    rw [heq, ← htr_eig, htr]
  let lastIdx : Fin (Fintype.card V) :=
    ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos zero_lt_one⟩
  have herase : ∑ i ∈ Finset.univ.erase lastIdx, normLapEigenvalues G i = (Fintype.card V : ℝ) := by
    have hadd := Finset.sum_erase_add Finset.univ (normLapEigenvalues G) (Finset.mem_univ lastIdx)
    rw [normLapEigenvalues_last_eq_zero, add_zero, hsum_eig] at hadd; exact hadd
  have hle : (Fintype.card V : ℝ) ≤ ((Fintype.card V - 1 : ℕ) : ℝ) * G.maxNormLapEigenvalue := by
    rw [← herase]
    calc ∑ i ∈ Finset.univ.erase lastIdx, normLapEigenvalues G i
        ≤ ∑ _i ∈ Finset.univ.erase lastIdx, G.maxNormLapEigenvalue :=
          Finset.sum_le_sum fun i _ ↦ (normLapEigenvalues_zero_eq_maxNormLapEigenvalue G) ▸
            normLapEigenvalues_antitone G (Fin.mk_le_mk.mpr (Nat.zero_le _))
      _ = ((Fintype.card V - 1 : ℕ) : ℝ) * G.maxNormLapEigenvalue := by
          rw [Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ lastIdx),
            Finset.card_univ, Fintype.card_fin]
  rw [Nat.cast_sub (by omega : 1 ≤ Fintype.card V), Nat.cast_one] at hle
  have hn_gt : (1 : ℝ) < Fintype.card V := by exact_mod_cast h2
  nlinarith

/-- On a nontrivial connected graph `G`, `0 < normLapSpectralShift G`. -/
theorem normLapSpectralShift_pos {V : Type*} [Fintype V] [Nontrivial V] {G : SimpleGraph V}
    (hconn : G.Connected) : 0 < normLapSpectralShift G := by
  have hlt : 1 < G.maxNormLapEigenvalue := one_lt_maxNormLapEigenvalue hconn
  exact (abs_pos.mpr (by linarith)).trans_le (le_max_left _ _)

/-- **Grone–Merris lower bound**: every finite simple graph `G ≠ ⊥` with at least one edge satisfies
`(G.maxDegree : ℝ) + 1 ≤ G.maxLapEigenvalue`. -/
theorem maxDegree_add_one_le_maxLapEigenvalue {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G ≠ ⊥) :
    (G.maxDegree : ℝ) + 1 ≤ G.maxLapEigenvalue := by
  classical
  obtain ⟨u₀, v₀, hadj₀⟩ : ∃ u₀ v₀ : V, G.Adj u₀ v₀ := by
    by_contra hall
    push Not at hall
    apply hG
    ext a b
    exact ⟨fun h ↦ False.elim (hall a b h), False.elim⟩
  have : Nonempty V := ⟨u₀⟩
  obtain ⟨u, hu_deg⟩ := G.exists_maximal_degree_vertex
  let d : ℕ := G.degree u
  have hd_pos : 0 < d := by
    have h0 : 0 < G.degree u₀ := G.card_neighborFinset_eq_degree u₀ ▸
      Finset.card_pos.mpr ⟨v₀, (G.mem_neighborFinset u₀ v₀).mpr hadj₀⟩
    have hle : G.degree u₀ ≤ d := by dsimp [d]; rw [← hu_deg]; exact G.degree_le_maxDegree u₀
    exact h0.trans_le hle
  let x : V → ℝ := fun w ↦ if w = u then (d : ℝ) else if G.Adj u w then -1 else 0
  have hxx : x ⬝ᵥ x = (d : ℝ) * ((d : ℝ) + 1) := by
    have hpt : ∀ w : V, x w * x w = (if w = u then (d : ℝ) ^ 2 else 0) +
        (if w ∈ G.neighborFinset u then (1 : ℝ) else 0) := fun w ↦ by
      by_cases hwu : w = u
      · subst hwu; simp [x, sq]
      · by_cases hadj : G.Adj u w <;> simp [x, hwu, hadj, G.mem_neighborFinset]
    simp only [dotProduct, hpt, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one,
      G.card_neighborFinset_eq_degree]
    dsimp [d]; ring
  have hxLx : ((d : ℝ) + 1) * (x ⬝ᵥ x) ≤ x ⬝ᵥ (G.lapMatrix ℝ *ᵥ x) := by
    rw [G.dotProduct_lapMatrix_mulVec_eq_half_sum]
    let c : ℝ := ((d : ℝ) + 1) ^ 2
    let g : V → V → ℝ := fun a b ↦
      (if a = u ∧ b ∈ G.neighborFinset u then c else 0) +
        (if b = u ∧ a ∈ G.neighborFinset u then c else 0)
    have hle_pt : ∀ a b : V, g a b ≤ if G.Adj a b then (x a - x b) ^ 2 else 0 := by
      intro a b
      by_cases h1 : a = u ∧ b ∈ G.neighborFinset u
      · obtain ⟨rfl, hb⟩ := h1
        have hadj : G.Adj a b := (G.mem_neighborFinset a b).mp hb
        have hba : b ≠ a := hadj.ne'
        have hgb : g a b = c := by
          simp only [g, hb, hba, true_and, false_and, ↓reduceIte, add_zero]
        rw [hgb, ite_eq_left_iff.mpr fun h ↦ absurd hadj h]
        simp only [x, ↓reduceIte, hba, hadj, c]
        exact le_of_eq (by ring)
      · by_cases h2 : b = u ∧ a ∈ G.neighborFinset u
        · obtain ⟨rfl, ha⟩ := h2
          have hadj : G.Adj b a := (G.mem_neighborFinset b a).mp ha
          have hab : a ≠ b := hadj.ne'
          have hgb : g a b = c := by
            simp only [g, ha, hab, true_and, false_and, ↓reduceIte, zero_add]
          rw [hgb, ite_eq_left_iff.mpr fun h ↦ absurd hadj.symm h]
          simp only [x, ↓reduceIte, hab, hadj, c]
          exact le_of_eq (by ring)
        · have hg0 : g a b = 0 := by simp only [g, h1, h2, ↓reduceIte, add_zero]
          rw [hg0]; split_ifs
          · exact sq_nonneg _
          · exact le_rfl
    have h1 : ∑ a : V, ∑ b : V, (if a = u ∧ b ∈ G.neighborFinset u then c else 0) =
        (d : ℝ) * c := by
      have hinner : ∀ a : V, (∑ b : V, if a = u ∧ b ∈ G.neighborFinset u then c else 0) =
          if a = u then (d : ℝ) * c else 0 := fun a ↦ by
        by_cases ha : a = u
        · subst ha
          simp only [true_and, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
            nsmul_eq_mul, ↓reduceIte, G.card_neighborFinset_eq_degree, d]
        · simp only [ha, false_and, ↓reduceIte, Finset.sum_const_zero]
      simp_rw [hinner]; simp
    have hsum_g : ∑ a : V, ∑ b : V, g a b = 2 * (d : ℝ) * c := by
      have h2 : ∑ a : V, ∑ b : V, (if b = u ∧ a ∈ G.neighborFinset u then c else 0) =
          (d : ℝ) * c := by rw [Finset.sum_comm]; exact h1
      simp only [g, Finset.sum_add_distrib, h1, h2]; ring
    have hsum_le : ∑ a : V, ∑ b : V, g a b ≤
        ∑ a : V, ∑ b : V, if G.Adj a b then (x a - x b) ^ 2 else 0 :=
      Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦ hle_pt a b
    rw [hsum_g] at hsum_le; rw [hxx]; dsimp [c] at hsum_le; linarith
  have hxx_pos : 0 < x ⬝ᵥ x := by
    rw [hxx]; have : (0 : ℝ) < d := Nat.cast_pos.mpr hd_pos; positivity
  have hbound : (d : ℝ) + 1 ≤ G.maxLapEigenvalue :=
    le_of_mul_le_mul_right
      (hxLx.trans (G.dotProduct_lapMatrix_mulVec_le_maxLapEigenvalue x)) hxx_pos
  simpa [d, ← hu_deg] using hbound

/-- Every finite simple graph `G ≠ ⊥` with at least one edge satisfies the strict inequality
`(G.minDegree : ℝ) < G.maxLapEigenvalue`. -/
theorem minDegree_lt_maxLapEigenvalue {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G ≠ ⊥) :
    (G.minDegree : ℝ) < G.maxLapEigenvalue := by
  have h1 : (G.minDegree : ℝ) ≤ (G.maxDegree : ℝ) := Nat.cast_le.mpr G.minDegree_le_maxDegree
  linarith [maxDegree_add_one_le_maxLapEigenvalue hG]

/-- **Fiedler's minimum-degree bound**: every non-complete finite simple graph `G ≠ ⊤` satisfies
`G.algebraicConnectivity ≤ G.minDegree`. -/
theorem algebraicConnectivity_le_minDegree {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G ≠ ⊤) :
    G.algebraicConnectivity ≤ (G.minDegree : ℝ) := by
  classical
  have hne_V : Nonempty V := by
    by_contra hempty
    have : IsEmpty V := not_nonempty_iff.mp hempty
    apply hG; ext a _; exact IsEmpty.elim ‹IsEmpty V› a
  obtain ⟨u, hu_min⟩ := G.exists_minimal_degree_vertex
  have hdeg_lt : G.degree u + 2 ≤ Fintype.card V := by
    have hlt_univ := G.degree_lt_card_verts u
    by_contra hbig
    apply hG; ext a b
    refine ⟨fun h ↦ h.ne, fun hab ↦ ?_⟩
    have ha_ge : Fintype.card V - 1 ≤ G.degree a := by
      have hmin := G.minDegree_le_degree a; omega
    have ha_lt := G.degree_lt_card_verts a
    have heq_nb : G.neighborFinset a = Finset.univ.erase a :=
      Finset.eq_of_subset_of_card_le
        (fun z hz ↦ Finset.mem_erase.mpr ⟨((G.mem_neighborFinset a z).mp hz).ne',
          Finset.mem_univ z⟩)
        (by rw [G.card_neighborFinset_eq_degree, Finset.card_erase_of_mem (Finset.mem_univ a),
          Finset.card_univ]; omega)
    rw [← G.mem_neighborFinset, heq_nb]
    exact Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩
  let U : Finset V := G.neighborFinset u
  have hU_card : U.card + 2 ≤ Fintype.card V := by rwa [G.card_neighborFinset_eq_degree]
  have hdisc : ¬ (G.induce ((U : Set V)ᶜ)).Connected := by
    intro hconn
    have huU : u ∈ ((U : Set V)ᶜ) := by simp [U]
    have hcompl_card : 2 ≤ (Uᶜ : Finset V).card := by rw [Finset.card_compl]; omega
    have herase_pos : 0 < ((Uᶜ : Finset V).erase u).card := by
      rw [Finset.card_erase_of_mem (Finset.mem_compl.mpr huU)]; omega
    obtain ⟨w, hw⟩ := Finset.card_pos.mp herase_pos
    obtain ⟨p⟩ := hconn ⟨u, huU⟩
      ⟨w, Finset.mem_compl.mp (Finset.mem_of_mem_erase hw)⟩
    cases p with
    | nil => exact Finset.ne_of_mem_erase hw rfl
    | @cons _ y _ hadj _ => exact y.2 ((G.mem_neighborFinset u y.1).mpr hadj)
  have hle :=
    PaperLib.SimpleGraph.algebraicConnectivity_le_card_of_not_connected_induce_compl G U hU_card
      hdisc
  simpa [U, G.card_neighborFinset_eq_degree, ← hu_min] using hle

/-- Every nontrivial connected non-complete graph satisfies the strict spectral gap
`G.algebraicConnectivity < G.maxLapEigenvalue`. -/
theorem algebraicConnectivity_lt_maxLapEigenvalue {V : Type*} [Fintype V] [Nontrivial V]
    {G : SimpleGraph V} (hconn : G.Connected) (hG : G ≠ ⊤) :
    G.algebraicConnectivity < G.maxLapEigenvalue := by
  classical
  have hbot : G ≠ ⊥ := by
    intro hb
    obtain ⟨u, v, huv⟩ := exists_pair_ne V
    obtain ⟨p⟩ := hconn u v
    cases p with
    | nil => exact huv rfl
    | @cons _ w _ hadj _ => rw [hb] at hadj; exact hadj
  exact (algebraicConnectivity_le_minDegree hG).trans_lt (minDegree_lt_maxLapEigenvalue hbot)

/-! ### 4. Induced Bipartite Cut Subgraph -/

/-- The spanning bipartite subgraph of `G` retaining precisely the edges with one endpoint in `I`
and the other in `V \ I`. -/
@[nolint defsWithUnderscore]
def bipartiteCutGraph {V : Type*} (G : SimpleGraph V) (I : Set V) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ ((u ∈ I ∧ v ∉ I) ∨ (u ∉ I ∧ v ∈ I))
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.elim (fun ⟨hu, hv⟩ ↦ Or.inr ⟨hv, hu⟩)
    (fun ⟨hu, hv⟩ ↦ Or.inl ⟨hv, hu⟩)⟩⟩
  loopless := ⟨fun _ h ↦ G.loopless.irrefl _ h.1⟩

/-- Definitional expansion of the adjacency relation of `bipartiteCutGraph`. -/
theorem bipartiteCutGraph_def {V : Type*} (G : SimpleGraph V) (I : Set V) :
    (bipartiteCutGraph G I).Adj =
      fun u v ↦ G.Adj u v ∧ ((u ∈ I ∧ v ∉ I) ∨ (u ∉ I ∧ v ∈ I)) := by
  rfl

/-- Adjacency characterization in `bipartiteCutGraph G I`. -/
@[simp, grind =]
theorem bipartiteCutGraph_adj {V : Type*} {G : SimpleGraph V} {I : Set V} {u v : V} :
    (bipartiteCutGraph G I).Adj u v ↔ G.Adj u v ∧ ((u ∈ I ∧ v ∉ I) ∨ (u ∉ I ∧ v ∈ I)) := by
  rfl

/-- Decidable adjacency instance for `bipartiteCutGraph G I`. -/
@[nolint defsWithUnderscore]
instance instDecidableRelBipartiteCutGraphAdj {V : Type*} (G : SimpleGraph V) (I : Set V)
    [DecidableRel G.Adj] [DecidablePred (· ∈ I)] : DecidableRel (bipartiteCutGraph G I).Adj :=
  fun u v ↦ inferInstanceAs (Decidable (G.Adj u v ∧ ((u ∈ I ∧ v ∉ I) ∨ (u ∉ I ∧ v ∈ I))))

/-- `bipartiteCutGraph G I` is a spanning subgraph of `G`. -/
theorem bipartiteCutGraph_le {V : Type*} (G : SimpleGraph V) (I : Set V) :
    bipartiteCutGraph G I ≤ G := fun _ _ h ↦ h.1

/-- `bipartiteCutGraph G I` is bipartite with bipartition `(I, Iᶜ)`. -/
theorem bipartiteCutGraph_isBipartiteWith {V : Type*} (G : SimpleGraph V) (I : Set V) :
    (bipartiteCutGraph G I).IsBipartiteWith I Iᶜ :=
  ⟨disjoint_compl_right, fun _ _ h ↦ h.2⟩

/-- `bipartiteCutGraph G I` is a bipartite simple graph. -/
theorem bipartiteCutGraph_isBipartite {V : Type*} (G : SimpleGraph V) (I : Set V) :
    (bipartiteCutGraph G I).IsBipartite := by
  classical
  refine ⟨Coloring.mk (fun v ↦ if v ∈ I then (0 : Fin 2) else 1) fun {u v} hadj ↦ ?_⟩
  rcases hadj.2 with ⟨hu, hv⟩ | ⟨hu, hv⟩ <;> simp [hu, hv]

/-- For a vertex `u` in an independent finset `I`, the neighborhood of `u` in
`bipartiteCutGraph G (I : Set V)` equals `G.neighborFinset u`. -/
theorem bipartiteCutGraph_neighborFinset_of_mem {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {I : Finset V}
    (hI : G.IsIndepSet (I : Set V)) {u : V} (hu : u ∈ I) :
    (bipartiteCutGraph G (I : Set V)).neighborFinset u = G.neighborFinset u := by
  ext v
  simp only [mem_neighborFinset, bipartiteCutGraph_adj, Finset.mem_coe, hu, true_and,
    not_true_eq_false, false_and, or_false]
  exact ⟨fun h ↦ h.1, fun hadj ↦ ⟨hadj, fun hv ↦ hI hu hv hadj.ne hadj⟩⟩

/-- If `I` is an independent finset of `G` and `u ∈ I`, the degree of `u` in
`bipartiteCutGraph G (I : Set V)` equals `G.degree u`. -/
theorem bipartiteCutGraph_degree_of_mem {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {I : Finset V}
    (hI : G.IsIndepSet (I : Set V)) {u : V} (hu : u ∈ I) :
    (bipartiteCutGraph G (I : Set V)).degree u = G.degree u := by
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree,
    bipartiteCutGraph_neighborFinset_of_mem hI hu]

/-- For a vertex `w ∉ I`, the neighborhood of `w` in `bipartiteCutGraph G (I : Set V)` equals
`G.neighborFinset w ∩ I`. -/
theorem bipartiteCutGraph_neighborFinset_of_notMem {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (I : Finset V) {w : V} (hw : w ∉ I) :
    (bipartiteCutGraph G (I : Set V)).neighborFinset w = G.neighborFinset w ∩ I := by
  ext v; simp [mem_neighborFinset, hw]

/-- For a vertex `w ∉ I`, the degree of `w` in `bipartiteCutGraph G (I : Set V)` equals the number
of neighbors of `w` lying in `I`. -/
theorem bipartiteCutGraph_degree_of_notMem {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (I : Finset V) {w : V} (hw : w ∉ I) :
    (bipartiteCutGraph G (I : Set V)).degree w = (G.neighborFinset w ∩ I).card := by
  rw [← card_neighborFinset_eq_degree, bipartiteCutGraph_neighborFinset_of_notMem G I hw]

/-! ### 5. Subset-Sum Lemma -/

private lemma exists_subset_sum_eq_aux {ι : Type*} :
    ∀ (m : ℕ) (s : Finset ι) {n : ι → ℕ}, s.card = m → (∀ i ∈ s, 0 < n i) →
      ∑ i ∈ s, n i < 2 * s.card → ∀ {ℓ : ℕ}, ℓ ≤ ∑ i ∈ s, n i → ∃ I ⊆ s, ∑ i ∈ I, n i = ℓ
  | 0, s, _, hm, _, hsum, _, _ => by rw [hm] at hsum; omega
  | m + 1, s, n, hm, hpos, hsum, ℓ, hℓ => by
      classical
      by_cases hall1 : ∀ i ∈ s, n i = 1
      · have hsum_eq : ∑ i ∈ s, n i = s.card := by simp [Finset.sum_congr rfl hall1]
        obtain ⟨I, hIs, hIcard⟩ := Finset.exists_subset_card_eq (hsum_eq ▸ hℓ)
        exact ⟨I, hIs, by simp [Finset.sum_congr rfl fun i hi ↦ hall1 i (hIs hi), hIcard]⟩
      · push Not at hall1
        obtain ⟨k, hk_mem, hk_ne1⟩ := hall1
        have hk_ge2 : 2 ≤ n k := by have := hpos k hk_mem; omega
        have hs'_card : (s.erase k).card = m := by have := Finset.card_erase_add_one hk_mem; omega
        have hs'_add : ∑ i ∈ s.erase k, n i + n k = ∑ i ∈ s, n i := Finset.sum_erase_add s n hk_mem
        have hs'_ge : m ≤ ∑ i ∈ s.erase k, n i := by
          calc m = ∑ _i ∈ s.erase k, 1 := by simp [hs'_card]
            _ ≤ ∑ i ∈ s.erase k, n i :=
              Finset.sum_le_sum fun i hi ↦ hpos i (Finset.mem_of_mem_erase hi)
        have hs'_lt : ∑ i ∈ s.erase k, n i < 2 * (s.erase k).card := by omega
        have hs'_pos : ∀ i ∈ s.erase k, 0 < n i := fun i hi ↦ hpos i (Finset.mem_of_mem_erase hi)
        by_cases hℓ_le : ℓ ≤ ∑ i ∈ s.erase k, n i
        · obtain ⟨I, hIs', hI⟩ :=
            exists_subset_sum_eq_aux m (s.erase k) hs'_card hs'_pos hs'_lt hℓ_le
          exact ⟨I, hIs'.trans (Finset.erase_subset k s), hI⟩
        · have hnk_le_ℓ : n k ≤ ℓ := by omega
          have hsub_le : ℓ - n k ≤ ∑ i ∈ s.erase k, n i := by omega
          obtain ⟨I', hI's', hI'⟩ :=
            exists_subset_sum_eq_aux m (s.erase k) hs'_card hs'_pos hs'_lt hsub_le
          refine ⟨insert k I',
            Finset.insert_subset hk_mem (hI's'.trans (Finset.erase_subset k s)), ?_⟩
          rw [Finset.sum_insert (fun hkI' ↦ (Finset.notMem_erase k s) (hI's' hkI')), hI']; omega

/-- **Subset-sum lemma**: if `n : ι → ℕ` consists of positive integers whose sum is strictly less
than `2 * Fintype.card ι`, then every integer `ℓ ≤ ∑ i, n i` equals `∑ i ∈ I, n i` for some subset
`I : Finset ι`. -/
theorem exists_subset_sum_eq {ι : Type*} [Fintype ι] {n : ι → ℕ} (hpos : ∀ i, 0 < n i)
    (hsum : ∑ i, n i < 2 * Fintype.card ι) {ℓ : ℕ} (hℓ : ℓ ≤ ∑ i, n i) :
    ∃ I : Finset ι, ∑ i ∈ I, n i = ℓ := by
  classical
  obtain ⟨I, _, hI⟩ := exists_subset_sum_eq_aux (Fintype.card ι) Finset.univ Finset.card_univ
    (fun i _ ↦ hpos i) (by simpa using hsum) hℓ
  exact ⟨I, hI⟩

/-- `Fin p`-indexed formulation of the subset-sum lemma: if `1 ≤ p`, `0 < n i` for all
`i : Fin p`, and `∑ i, n i ≤ 2 * p - 1`, then every integer `ℓ ≤ ∑ i, n i` is a subset sum. -/
theorem exists_subset_sum_eq_fin {p : ℕ} (hp : 1 ≤ p) {n : Fin p → ℕ} (hpos : ∀ i, 0 < n i)
    (hsum : ∑ i, n i ≤ 2 * p - 1) {ℓ : ℕ} (hℓ : ℓ ≤ ∑ i, n i) :
    ∃ I : Finset (Fin p), ∑ i ∈ I, n i = ℓ :=
  exists_subset_sum_eq hpos (by rw [Fintype.card_fin]; omega) hℓ

end Papers.arxiv_2301_02981
