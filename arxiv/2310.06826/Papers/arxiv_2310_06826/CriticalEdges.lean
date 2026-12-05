module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Endre Csóka, András Pongrácz, "Finding
   cliques and dense subgraphs using edge queries", arXiv:2310.06826,
   https://arxiv.org/abs/2310.06826, DOI: https://doi.org/10.1016/j.disc.2026.115226. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_06826.Defs

import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Set.Card
import Mathlib.Data.Sym.Card
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Order.LiminfLimsup

/-!
# Critical Edges, Switching Operations, Infinite-Label Asymptotics, and Weighted Partition Bounds

Combinatorial results proved under standard Lean axioms for Section 2 of
Endre Csóka and András Pongrácz, *Finding cliques and dense subgraphs using edge queries*
(`ECs_AP_cliques.tex`, `arXiv:2310.06826`), covering matchings,
switching operations, structural properties of `γ(ℓ)` and `γ'(ℓ)`, the infinite-round
critical-edge ratios `γ'(∞) = γ(∞) = 1 / 2`, and the weighted label-class partition bound.

## Main declarations

- `Papers.arxiv_2310_06826.exists_isMatching_card_eq`,
  `Papers.arxiv_2310_06826.isPerfectMatching_iff_isMatching_card`,
  `Papers.arxiv_2310_06826.exists_matching_outward_switch`,
  `Papers.arxiv_2310_06826.exists_matching_cycle_switch`.
- `Papers.arxiv_2310_06826.exists_matching_no_outward_critical_card_le`,
  `Papers.arxiv_2310_06826.gamma_le_half`, `Papers.arxiv_2310_06826.gammaPrime_le_gamma`,
  `Papers.arxiv_2310_06826.gamma_mono`, `Papers.arxiv_2310_06826.gammaPrime_mono`.
- `Papers.arxiv_2310_06826.prop_linfty_gammaPrime`,
  `Papers.arxiv_2310_06826.prop_linfty_gamma`,
  `Papers.arxiv_2310_06826.quadratic_weights_bound`, `Papers.arxiv_2310_06826.lem_weights`,
  `Papers.arxiv_2310_06826.gamma_le_of_weights`.

## Source correspondence

- Section 2, lines 347–445, 596–626: Questions `\label{que:labpri}` and
  `\label{que:lab}`, Proposition `\label{prop:linfty}`, and Lemma `\label{lem:weights}`.
-/

public section

namespace Papers.arxiv_2310_06826

open SimpleGraph Filter

/-! ### Matchings, Perfect Matchings, Matched Neighbors, and Switching in `K_N` -/

/-- The number of unordered distinct vertex pairs in `Fin N` equals `N.choose 2`. -/
theorem card_vertexPair (N : ℕ) : Fintype.card (VertexPair N) = N.choose 2 := by
  simpa using Sym2.card_subtype_not_diag (α := Fin N)
private theorem two_mul_choose_two (M : ℕ) : (2 * M).choose 2 = M * (2 * M - 1) := by
  rw [Nat.choose_two_right, Nat.mul_assoc, Nat.mul_div_cancel_left _ (by omega : 0 < 2)]
private theorem cast_two_mul_choose_two (M : ℕ) :
    (((2 * M).choose 2 : ℕ) : ℝ) = 2 * (M : ℝ) ^ 2 - (M : ℝ) := by
  rcases M with _ | M
  · simp
  · rw [two_mul_choose_two, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ 2 * (M + 1))]
    push_cast; ring

private theorem not_isDiag_of_mem_subgraph {N : ℕ} {μ : (⊤ : SimpleGraph (Fin N)).Subgraph}
    {e : Sym2 (Fin N)} (he : e ∈ μ.edgeSet) : ¬ e.IsDiag := by
  induction e using Sym2.ind with | _ u v => exact Sym2.mk_isDiag_iff.not.mpr (μ.adj_sub he)
/-- Bijection cardinality between `{m : VertexPair N | ↑m ∈ μ.edgeSet}` and `μ.edgeSet`. -/
theorem ncard_vertexPair_mem_edgeSet {N : ℕ} (μ : (⊤ : SimpleGraph (Fin N)).Subgraph) :
    {m : VertexPair N | (m : Sym2 (Fin N)) ∈ μ.edgeSet}.ncard = μ.edgeSet.ncard :=
  Set.ncard_congr (fun e _ ↦ (e : Sym2 (Fin N))) (fun _ he ↦ he) (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun s hs ↦ ⟨⟨s, not_isDiag_of_mem_subgraph hs⟩, hs, rfl⟩)

private def subgraphFromEdges {N : ℕ} (E : Set (Sym2 (Fin N)))
    (hE : ∀ e ∈ E, ¬ e.IsDiag) : (⊤ : SimpleGraph (Fin N)).Subgraph where
  verts := {v : Fin N | ∃ e ∈ E, v ∈ e}
  Adj u v := s(u, v) ∈ E
  adj_sub h := by rintro rfl; exact hE _ h (Sym2.mk_isDiag_iff.mpr rfl)
  edge_vert {u v} h := ⟨s(u, v), h, Sym2.mem_mk_left u v⟩
  symm := ⟨fun _ _ h ↦ by rwa [Sym2.eq_swap]⟩
private theorem subgraphFromEdges_edgeSet {N : ℕ} (E : Set (Sym2 (Fin N)))
    (hE : ∀ e ∈ E, ¬ e.IsDiag) : (subgraphFromEdges E hE).edgeSet = E := by
  ext e; induction e using Sym2.ind; rfl
private theorem subgraphFromEdges_isMatching {N : ℕ} (E : Set (Sym2 (Fin N)))
    (hE : ∀ e ∈ E, ¬ e.IsDiag)
    (hdisj : ∀ e₁ ∈ E, ∀ e₂ ∈ E, e₁ ≠ e₂ → ∀ v : Fin N, v ∈ e₁ → v ∉ e₂) :
    (subgraphFromEdges E hE).IsMatching := by
  have aux : ∀ v w : Fin N, s(v, w) ∈ E → ∃! y, s(v, y) ∈ E := fun v w hvw ↦
    ⟨w, hvw, fun y hy ↦ by
      by_contra hyw; have hvwNe : v ≠ w := Sym2.mk_isDiag_iff.not.mpr (hE _ hvw)
      have hne : s(v, y) ≠ s(v, w) := fun h ↦
        (Sym2.eq_iff.mp h).elim (fun ⟨_, rfl⟩ ↦ hyw rfl) (fun ⟨rfl, rfl⟩ ↦ hvwNe rfl)
      exact hdisj _ hy _ hvw hne v (Sym2.mem_mk_left _ _) (Sym2.mem_mk_left _ _)⟩
  rintro v ⟨e, heE, hve⟩; induction e using Sym2.ind with | _ a b =>
    rcases Sym2.mem_iff.mp hve with rfl | rfl
    · exact aux v b heE
    · exact aux v a (Sym2.eq_swap ▸ heE)

/-- In `K_N`, there exists a matching of size `M` whenever `2 * M ≤ N`. -/
theorem exists_isMatching_card_eq {M N : ℕ} (hMN : 2 * M ≤ N) :
    ∃ μ : (⊤ : SimpleGraph (Fin N)).Subgraph, μ.IsMatching ∧ μ.edgeSet.ncard = M := by
  let f : Fin M → Sym2 (Fin N) := fun i ↦ s(⟨2 * i.val, by omega⟩, ⟨2 * i.val + 1, by omega⟩)
  have hfInj : Function.Injective f := fun i j hij ↦ Fin.ext <| by
    rcases Sym2.eq_iff.mp hij with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
      (have hv := congrArg Fin.val h1; dsimp at hv; omega)
  have hdiag : ∀ e ∈ Set.range f, ¬ e.IsDiag := by
    rintro _ ⟨i, rfl⟩ h; have hv := congrArg Fin.val (Sym2.mk_isDiag_iff.mp h); dsimp at hv; omega
  refine ⟨subgraphFromEdges (Set.range f) hdiag, subgraphFromEdges_isMatching _ _ ?_, ?_⟩
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hne v hv1 hv2
    refine hne (congrArg f (Fin.ext ?_)); simp only [f, Sym2.mem_iff] at hv1 hv2
    rcases hv1 with rfl | rfl <;> rcases hv2 with h | h <;>
      (have hv := congrArg Fin.val h; dsimp at hv; omega)
  · rw [subgraphFromEdges_edgeSet, Set.ncard_range_of_injective hfInj, Nat.card_fin]
/-- For any matching `μ` in `K_N`, the number of covered vertices equals twice the edge count. -/
theorem ncard_verts_of_isMatching {N : ℕ} {μ : (⊤ : SimpleGraph (Fin N)).Subgraph}
    (hμ : μ.IsMatching) : μ.verts.ncard = 2 * μ.edgeSet.ncard := by
  classical
  have hsum := Finset.card_eq_sum_card_fiberwise (f := hμ.toEdge)
    (s := (Finset.univ : Finset μ.verts)) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)
  have hfib : ∀ e : μ.edgeSet,
      (Finset.univ.filter fun v : μ.verts ↦ hμ.toEdge v = e).card = 2 := by
    rintro ⟨e, he⟩; induction e using Sym2.ind with | _ u v =>
      have huv : μ.Adj u v := he
      rw [show (Finset.univ.filter fun w : μ.verts ↦ hμ.toEdge w = ⟨s(u, v), he⟩) =
        {⟨u, huv.fst_mem⟩, ⟨v, huv.snd_mem⟩} by
          ext w; simpa using Set.ext_iff.mp (hμ.toEdge_preimage_singleton huv) w,
        Finset.card_pair fun h ↦ (μ.adj_sub huv) (congrArg Subtype.val h)]
  have hcard : Fintype.card μ.verts = 2 * Fintype.card μ.edgeSet := by
    simpa [Finset.card_univ, hfib, mul_comm] using hsum
  simpa only [Set.ncard_eq_toFinset_card', Set.toFinset_card] using hcard
/-- A subgraph of `K_{2M}` is a perfect matching if and only if it is a matching of size `M`. -/
theorem isPerfectMatching_iff_isMatching_card {M : ℕ}
    (μ : (⊤ : SimpleGraph (Fin (2 * M))).Subgraph) :
    μ.IsPerfectMatching ↔ μ.IsMatching ∧ μ.edgeSet.ncard = M := by
  refine ⟨fun ⟨hμ, hspan⟩ ↦ ⟨hμ, ?_⟩, fun ⟨hμ, hcard⟩ ↦ ⟨hμ, fun v ↦ ?_⟩⟩
  · have h1 : μ.verts.ncard = 2 * M := by rw [hspan.verts_eq_univ, Set.ncard_univ, Nat.card_fin]
    have h2 := ncard_verts_of_isMatching hμ; omega
  · have hverts := Set.eq_of_subset_of_ncard_le (Set.subset_univ μ.verts)
      (by rw [Set.ncard_univ, Nat.card_fin, ncard_verts_of_isMatching hμ, hcard])
    simp [hverts]

/-- The unique `μ`-neighbor of `u ∈ μ.verts` under a matching `μ`. -/
noncomputable def matchedNeighbor {N : ℕ} {μ : (⊤ : SimpleGraph (Fin N)).Subgraph}
    (hμ : μ.IsMatching) {u : Fin N} (hu : u ∈ μ.verts) : Fin N := (hμ hu).choose
theorem matchedNeighbor_adj {N : ℕ} {μ : (⊤ : SimpleGraph (Fin N)).Subgraph}
    (hμ : μ.IsMatching) {u : Fin N} (hu : u ∈ μ.verts) : μ.Adj u (matchedNeighbor hμ hu) :=
  (hμ hu).choose_spec.1
theorem eq_matchedNeighbor_of_adj {N : ℕ} {μ : (⊤ : SimpleGraph (Fin N)).Subgraph}
    (hμ : μ.IsMatching) {u w : Fin N} (hu : u ∈ μ.verts) (huw : μ.Adj u w) :
    w = matchedNeighbor hμ hu := (hμ hu).choose_spec.2 w huw
theorem matchedNeighbor_mem_verts {N : ℕ} {μ : (⊤ : SimpleGraph (Fin N)).Subgraph}
    (hμ : μ.IsMatching) {u : Fin N} (hu : u ∈ μ.verts) :
    matchedNeighbor hμ hu ∈ μ.verts := (matchedNeighbor_adj hμ hu).snd_mem
@[simp] theorem matchedNeighbor_involutive {N : ℕ} {μ : (⊤ : SimpleGraph (Fin N)).Subgraph}
    (hμ : μ.IsMatching) {u : Fin N} (hu : u ∈ μ.verts) :
    matchedNeighbor hμ (matchedNeighbor_mem_verts hμ hu) = u :=
  (eq_matchedNeighbor_of_adj hμ (matchedNeighbor_mem_verts hμ hu)
    (matchedNeighbor_adj hμ hu).symm).symm
/-- The unique edge of `μ` covering `u ∈ μ.verts`. -/
noncomputable def matchedPairEdge {N : ℕ} {μ : (⊤ : SimpleGraph (Fin N)).Subgraph}
    (hμ : μ.IsMatching) {u : Fin N} (hu : u ∈ μ.verts) : VertexPair N :=
  mkVertexPair u (matchedNeighbor hμ hu) (μ.adj_sub (matchedNeighbor_adj hμ hu))
@[simp] theorem coe_matchedPairEdge {N : ℕ} {μ : (⊤ : SimpleGraph (Fin N)).Subgraph}
    (hμ : μ.IsMatching) {u : Fin N} (hu : u ∈ μ.verts) :
    (matchedPairEdge hμ hu : Sym2 (Fin N)) = s(u, matchedNeighbor hμ hu) := coe_mkVertexPair _ _ _
theorem matchedPairEdge_mem_edgeSet {N : ℕ} {μ : (⊤ : SimpleGraph (Fin N)).Subgraph}
    (hμ : μ.IsMatching) {u : Fin N} (hu : u ∈ μ.verts) :
    (matchedPairEdge hμ hu : Sym2 (Fin N)) ∈ μ.edgeSet := by simp [matchedNeighbor_adj]
theorem eq_matchedPairEdge_of_mem {N : ℕ} {μ : (⊤ : SimpleGraph (Fin N)).Subgraph}
    (hμ : μ.IsMatching) {u : Fin N} (hu : u ∈ μ.verts) {m : VertexPair N}
    (hm : (m : Sym2 (Fin N)) ∈ μ.edgeSet) (hum : u ∈ (m : Sym2 (Fin N))) :
    m = matchedPairEdge hμ hu := by
  apply Subtype.ext; rcases m with ⟨s, _⟩; induction s using Sym2.ind with | _ a b =>
    change s(a, b) = _; rw [coe_matchedPairEdge]
    rcases Sym2.mem_iff.mp hum with rfl | rfl
    · rw [← eq_matchedNeighbor_of_adj hμ hu hm]
    · rw [← eq_matchedNeighbor_of_adj hμ hu (Subgraph.mem_edgeSet.mp hm).symm, Sym2.eq_swap]
@[simp] theorem matchedPairEdge_matchedNeighbor {N : ℕ} {μ : (⊤ : SimpleGraph (Fin N)).Subgraph}
    (hμ : μ.IsMatching) {u : Fin N} (hu : u ∈ μ.verts) :
    matchedPairEdge hμ (matchedNeighbor_mem_verts hμ hu) = matchedPairEdge hμ hu :=
  (eq_matchedPairEdge_of_mem hμ (matchedNeighbor_mem_verts hμ hu)
    (matchedPairEdge_mem_edgeSet hμ hu) (by simp)).symm
private theorem eq_of_mem_edgeSet_of_mem {N : ℕ} {μ : (⊤ : SimpleGraph (Fin N)).Subgraph}
    (hμ : μ.IsMatching) {e₁ e₂ : Sym2 (Fin N)} (h₁ : e₁ ∈ μ.edgeSet) (h₂ : e₂ ∈ μ.edgeSet)
    {v : Fin N} (hv₁ : v ∈ e₁) (hv₂ : v ∈ e₂) : e₁ = e₂ :=
  congrArg Subtype.val ((eq_matchedPairEdge_of_mem hμ (μ.mem_verts_of_mem_edge h₁ hv₁)
    (m := ⟨e₁, not_isDiag_of_mem_subgraph h₁⟩) h₁ hv₁).trans
    (eq_matchedPairEdge_of_mem hμ (μ.mem_verts_of_mem_edge h₁ hv₁)
      (m := ⟨e₂, not_isDiag_of_mem_subgraph h₂⟩) h₂ hv₂).symm)
/-- The unique edge of a perfect matching `μ` in `K_N` covering vertex `u`. -/
noncomputable def matchedEdge {N : ℕ} {μ : (⊤ : SimpleGraph (Fin N)).Subgraph}
    (hμ : μ.IsPerfectMatching) (u : Fin N) : VertexPair N := matchedPairEdge hμ.1 (hμ.2 u)
@[simp] theorem coe_matchedEdge {N : ℕ} {μ : (⊤ : SimpleGraph (Fin N)).Subgraph}
    (hμ : μ.IsPerfectMatching) (u : Fin N) :
    (matchedEdge hμ u : Sym2 (Fin N)) = s(u, matchedNeighbor hμ.1 (hμ.2 u)) :=
  coe_matchedPairEdge hμ.1 (hμ.2 u)
theorem matchedEdge_mem_edgeSet {N : ℕ} {μ : (⊤ : SimpleGraph (Fin N)).Subgraph}
    (hμ : μ.IsPerfectMatching) (u : Fin N) :
    (matchedEdge hμ u : Sym2 (Fin N)) ∈ μ.edgeSet := matchedPairEdge_mem_edgeSet hμ.1 (hμ.2 u)
theorem eq_matchedEdge_of_mem {N : ℕ} {μ : (⊤ : SimpleGraph (Fin N)).Subgraph}
    (hμ : μ.IsPerfectMatching) (u : Fin N) {m : VertexPair N}
    (hm : (m : Sym2 (Fin N)) ∈ μ.edgeSet) (hum : u ∈ (m : Sym2 (Fin N))) :
    m = matchedEdge hμ u := eq_matchedPairEdge_of_mem hμ.1 (hμ.2 u) hm hum

/-- No edge belonging to a matching `μ` is critical relative to `μ`. -/
theorem not_isCriticalEdge_of_mem_edgeSet {N : ℕ} (lam : VertexPair N → ℕ)
    {μ : (⊤ : SimpleGraph (Fin N)).Subgraph} (hμ : μ.IsMatching) {e : VertexPair N}
    (he : (e : Sym2 (Fin N)) ∈ μ.edgeSet) : ¬ IsCriticalEdge lam μ e := by
  rw [isCriticalEdge_iff]; rintro ⟨m, hm, ⟨v, hve, hvm⟩, hlt⟩
  exact lt_irrefl _ (Subtype.ext (eq_of_mem_edgeSet_of_mem hμ he hm hve hvm) ▸ hlt)
/-- On a perfect matching `μ` of `K_N`, an edge `mkVertexPair u v huv` is critical if and only
if its label is strictly less than `max (lam (matchedEdge hμ u)) (lam (matchedEdge hμ v))`. -/
theorem isCriticalEdge_iff_lt_max_of_isPerfectMatching {N : ℕ} (lam : VertexPair N → ℕ)
    {μ : (⊤ : SimpleGraph (Fin N)).Subgraph} (hμ : μ.IsPerfectMatching)
    {u v : Fin N} (huv : u ≠ v) :
    IsCriticalEdge lam μ (mkVertexPair u v huv) ↔
      lam (mkVertexPair u v huv) < max (lam (matchedEdge hμ u)) (lam (matchedEdge hμ v)) := by
  rw [isCriticalEdge_iff, lt_max_iff]; refine ⟨?_, ?_⟩
  · rintro ⟨m, hm, ⟨w, hw1, hw2⟩, hlt⟩; rw [coe_mkVertexPair] at hw1
    rcases Sym2.mem_iff.mp hw1 with rfl | rfl
    · exact .inl (eq_matchedEdge_of_mem hμ w hm hw2 ▸ hlt)
    · exact .inr (eq_matchedEdge_of_mem hμ w hm hw2 ▸ hlt)
  · rintro (hlt | hlt)
    · exact ⟨matchedEdge hμ u, matchedEdge_mem_edgeSet hμ u, ⟨u, by simp, by simp⟩, hlt⟩
    · exact ⟨matchedEdge hμ v, matchedEdge_mem_edgeSet hμ v, ⟨v, by simp, by simp⟩, hlt⟩

/-- Total vertex involution swapping matched vertices along `μ` and fixing unmatched vertices. -/
noncomputable def matchedInvolution {N : ℕ} {μ : (⊤ : SimpleGraph (Fin N)).Subgraph}
    (hμ : μ.IsMatching) (v : Fin N) : Fin N := by
  classical exact if hv : v ∈ μ.verts then matchedNeighbor hμ hv else v
theorem matchedInvolution_of_mem {N : ℕ} {μ : (⊤ : SimpleGraph (Fin N)).Subgraph}
    (hμ : μ.IsMatching) {v : Fin N} (hv : v ∈ μ.verts) :
    matchedInvolution hμ v = matchedNeighbor hμ hv := by classical simp [matchedInvolution, hv]
theorem matchedInvolution_of_notMem {N : ℕ} {μ : (⊤ : SimpleGraph (Fin N)).Subgraph}
    (hμ : μ.IsMatching) {v : Fin N} (hv : v ∉ μ.verts) :
    matchedInvolution hμ v = v := by classical simp [matchedInvolution, hv]
@[simp] theorem matchedInvolution_involutive {N : ℕ} {μ : (⊤ : SimpleGraph (Fin N)).Subgraph}
    (hμ : μ.IsMatching) (v : Fin N) :
    matchedInvolution hμ (matchedInvolution hμ v) = v := by
  classical by_cases hv : v ∈ μ.verts <;> simp [matchedInvolution, hv, matchedNeighbor_mem_verts]
/-- The `μ`-pair involution on `VertexPair N` induced by `matchedInvolution hμ`. -/
noncomputable def matchingPair {N : ℕ} {μ : (⊤ : SimpleGraph (Fin N)).Subgraph}
    (hμ : μ.IsMatching) (e : VertexPair N) : VertexPair N :=
  ⟨Sym2.map (matchedInvolution hμ) (e : Sym2 (Fin N)), by
    rcases e with ⟨s, hs⟩; induction s using Sym2.ind with | _ u v =>
      simp only [Sym2.map_mk, Sym2.mk_isDiag_iff] at hs ⊢
      exact (Function.Involutive.injective (matchedInvolution_involutive hμ)).ne hs⟩
@[simp] theorem coe_matchingPair {N : ℕ} {μ : (⊤ : SimpleGraph (Fin N)).Subgraph}
    (hμ : μ.IsMatching) (e : VertexPair N) :
    (matchingPair hμ e : Sym2 (Fin N)) =
      Sym2.map (matchedInvolution hμ) (e : Sym2 (Fin N)) := by rfl
@[simp] theorem matchingPair_involutive {N : ℕ} {μ : (⊤ : SimpleGraph (Fin N)).Subgraph}
    (hμ : μ.IsMatching) (e : VertexPair N) :
    matchingPair hμ (matchingPair hμ e) = e := by
  apply Subtype.ext; rcases e with ⟨s, _⟩; induction s using Sym2.ind; simp
private theorem matchingPair_preserves_covered_nonMatching {N : ℕ}
    {μ : (⊤ : SimpleGraph (Fin N)).Subgraph} (hμ : μ.IsMatching) {e : VertexPair N}
    (hv : ∀ v ∈ (e : Sym2 (Fin N)), v ∈ μ.verts) (hne : (e : Sym2 (Fin N)) ∉ μ.edgeSet) :
    (∀ v ∈ (matchingPair hμ e : Sym2 (Fin N)), v ∈ μ.verts) ∧
      (matchingPair hμ e : Sym2 (Fin N)) ∉ μ.edgeSet := by
  refine ⟨fun v hvp ↦ ?_, fun hmem ↦ hne ?_⟩
  · rw [coe_matchingPair, Sym2.mem_map] at hvp; rcases hvp with ⟨w, hw, rfl⟩
    rw [matchedInvolution_of_mem hμ (hv w hw)]; exact matchedNeighbor_mem_verts hμ (hv w hw)
  · rcases e with ⟨s, _⟩; induction s using Sym2.ind with | _ a b =>
      have ha := hv a (Sym2.mem_mk_left _ _); have hb := hv b (Sym2.mem_mk_right _ _)
      rw [coe_matchingPair, Sym2.map_mk, matchedInvolution_of_mem hμ ha,
        matchedInvolution_of_mem hμ hb, Subgraph.mem_edgeSet] at hmem
      have h1 : matchedNeighbor hμ hb = a := (eq_matchedNeighbor_of_adj hμ
        (matchedNeighbor_mem_verts hμ ha) hmem).trans (matchedNeighbor_involutive hμ ha)
      exact Subgraph.mem_edgeSet.mpr (h1 ▸ (matchedNeighbor_adj hμ hb).symm)
private theorem two_mul_ncard_le_of_involution {α : Type*} [Finite α] {S T : Set α}
    (hST : S ⊆ T) (f : α → α) (hinv : ∀ x ∈ T, f x ∈ T ∧ f (f x) = x)
    (hdisj : ∀ x ∈ S, f x ∉ S) : 2 * S.ncard ≤ T.ncard := by
  have hle := Set.ncard_le_ncard_of_injOn (s := S) (t := T \ S) f
    (fun x hx ↦ ⟨(hinv x (hST hx)).1, hdisj x hx⟩)
    (fun x hx y hy hxy ↦ by rw [← (hinv x (hST hx)).2, ← (hinv y (hST hy)).2, hxy])
    (Set.toFinite _)
  have hunion : S.ncard + (T \ S).ncard = T.ncard := by
    rw [← Set.ncard_union_eq disjoint_sdiff_self_right (Set.toFinite _) (Set.toFinite _),
      Set.union_sdiff_cancel hST]
  omega

/-- Outward edge switch: replacing an edge `m ∈ μ.edgeSet` covering `u` by `s(u, v)` for an
unmatched vertex `v ∉ μ.verts` yields a matching of the same size. -/
theorem exists_matching_outward_switch {N : ℕ} {μ : (⊤ : SimpleGraph (Fin N)).Subgraph}
    (hμ : μ.IsMatching) {m : Sym2 (Fin N)} (hm : m ∈ μ.edgeSet) {u v : Fin N} (hu : u ∈ m)
    (hv : v ∉ μ.verts) :
    ∃ μ' : (⊤ : SimpleGraph (Fin N)).Subgraph, μ'.IsMatching ∧
      μ'.edgeSet = (μ.edgeSet \ {m}) ∪ {s(u, v)} ∧ μ'.edgeSet.ncard = μ.edgeSet.ncard := by
  have hum : u ∈ μ.verts := μ.mem_verts_of_mem_edge hm hu
  let E' : Set (Sym2 (Fin N)) := (μ.edgeSet \ {m}) ∪ {s(u, v)}
  have hdiag : ∀ e ∈ E', ¬ e.IsDiag := by
    rintro e (⟨he, _⟩ | rfl)
    · exact not_isDiag_of_mem_subgraph he
    · exact Sym2.mk_isDiag_iff.not.mpr fun h ↦ hv (h ▸ hum)
  have hdisj : ∀ e ∈ μ.edgeSet \ {m}, ∀ w ∈ e, w ∉ s(u, v) := by
    rintro e ⟨he, hnem⟩ w hwe hwuv; rcases Sym2.mem_iff.mp hwuv with rfl | rfl
    · exact hnem (eq_of_mem_edgeSet_of_mem hμ he hm hwe hu)
    · exact hv (μ.mem_verts_of_mem_edge he hwe)
  refine ⟨subgraphFromEdges E' hdiag, subgraphFromEdges_isMatching _ _ ?_,
    subgraphFromEdges_edgeSet E' hdiag, ?_⟩
  · rintro e₁ he₁ e₂ he₂ hne w hw₁ hw₂
    rcases he₁ with ⟨he₁, hne₁⟩ | rfl <;> rcases he₂ with ⟨he₂, hne₂⟩ | rfl
    · exact hne (eq_of_mem_edgeSet_of_mem hμ he₁ he₂ hw₁ hw₂)
    · exact hdisj e₁ ⟨he₁, hne₁⟩ w hw₁ hw₂
    · exact hdisj e₂ ⟨he₂, hne₂⟩ w hw₂ hw₁
    · exact hne rfl
  · rw [subgraphFromEdges_edgeSet]
    have hnot : s(u, v) ∉ μ.edgeSet \ {m} := fun ⟨hmem, _⟩ ↦
      hv (μ.mem_verts_of_mem_edge hmem (Sym2.mem_mk_right u v))
    change ((μ.edgeSet \ {m}) ∪ {s(u, v)}).ncard = μ.edgeSet.ncard
    rw [Set.union_comm, ← Set.insert_eq, Set.ncard_insert_of_notMem hnot (Set.toFinite _),
      Set.ncard_sdiff_singleton_add_one hm (Set.toFinite _)]

/-- Alternating-cycle switch: given `2 * k` (`1 ≤ k`) pairwise distinct vertices
`u, v : Fin k → Fin N` with `s(u i, v i) ∈ μ.edgeSet`, replacing those `k` edges by
`{s(v i, u ((i + 1) mod k)) | i}` yields a matching `μ'` on the same vertex set and of the
same size. -/
theorem exists_matching_cycle_switch {N k : ℕ} (hk : 1 ≤ k)
    {μ : (⊤ : SimpleGraph (Fin N)).Subgraph} (hμ : μ.IsMatching)
    (u v : Fin k → Fin N) (hinj : Function.Injective (Sum.elim u v))
    (hmem : ∀ i : Fin k, s(u i, v i) ∈ μ.edgeSet) :
    ∃ μ' : (⊤ : SimpleGraph (Fin N)).Subgraph, μ'.IsMatching ∧ μ'.verts = μ.verts ∧
      μ'.edgeSet = (μ.edgeSet \ Set.range (fun i : Fin k ↦ s(u i, v i))) ∪
        Set.range (fun i : Fin k ↦ s(v i, u ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩)) ∧
      μ'.edgeSet.ncard = μ.edgeSet.ncard := by
  let nxt : Fin k → Fin k := fun i ↦ ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩
  have hnxtInj : Function.Injective nxt := fun i j hij ↦ Fin.ext <| by
    have hval : (i.val + 1) % k = (j.val + 1) % k := congrArg Fin.val hij
    have hi := i.isLt; have hj := j.isLt
    by_cases hi1 : i.val + 1 = k <;> by_cases hj1 : j.val + 1 = k
    · omega
    · rw [hi1, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hval; omega
    · rw [hj1, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hval; omega
    · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hval; omega
  have hnxtSurj : Function.Surjective nxt := Finite.injective_iff_surjective.mp hnxtInj
  have huInj : Function.Injective u := fun i j h ↦
    Sum.inl.inj (hinj (by simpa using h : Sum.elim u v (.inl i) = Sum.elim u v (.inl j)))
  have hvInj : Function.Injective v := fun i j h ↦
    Sum.inr.inj (hinj (by simpa using h : Sum.elim u v (.inr i) = Sum.elim u v (.inr j)))
  have huvNe : ∀ i j : Fin k, u i ≠ v j := fun i j h ↦ by
    cases hinj (by simpa using h : Sum.elim u v (.inl i) = Sum.elim u v (.inr j))
  let oldSet := Set.range fun i : Fin k ↦ s(u i, v i)
  let newSet := Set.range fun i : Fin k ↦ s(v i, u (nxt i))
  let E' : Set (Sym2 (Fin N)) := (μ.edgeSet \ oldSet) ∪ newSet
  have hdiag : ∀ e ∈ E', ¬ e.IsDiag := by
    rintro e (⟨he, _⟩ | ⟨i, rfl⟩)
    · exact not_isDiag_of_mem_subgraph he
    · exact Sym2.mk_isDiag_iff.not.mpr (huvNe (nxt i) i).symm
  have hcoverOld : ∀ e ∈ μ.edgeSet, ∀ i : Fin k, (u i ∈ e ∨ v i ∈ e) → e ∈ oldSet := by
    rintro e he i (hui | hvi)
    · exact ⟨i, (eq_of_mem_edgeSet_of_mem hμ he (hmem i) hui (Sym2.mem_mk_left _ _)).symm⟩
    · exact ⟨i, (eq_of_mem_edgeSet_of_mem hμ he (hmem i) hvi (Sym2.mem_mk_right _ _)).symm⟩
  have hdisjCross : ∀ e ∈ μ.edgeSet \ oldSet, ∀ i : Fin k, ∀ w ∈ e, w ∉ s(v i, u (nxt i)) := by
    rintro e ⟨he, hnot⟩ i w hwe hw2; rcases Sym2.mem_iff.mp hw2 with rfl | rfl
    · exact hnot (hcoverOld e he i (.inr hwe))
    · exact hnot (hcoverOld e he (nxt i) (.inl hwe))
  refine ⟨subgraphFromEdges E' hdiag, subgraphFromEdges_isMatching _ _ ?_, ?_,
    subgraphFromEdges_edgeSet E' hdiag, ?_⟩
  · rintro e₁ he₁ e₂ he₂ hne w hw₁ hw₂
    rcases he₁ with ⟨he₁, hnot₁⟩ | ⟨i, rfl⟩ <;> rcases he₂ with ⟨he₂, hnot₂⟩ | ⟨j, rfl⟩
    · exact hne (eq_of_mem_edgeSet_of_mem hμ he₁ he₂ hw₁ hw₂)
    · exact hdisjCross e₁ ⟨he₁, hnot₁⟩ j w hw₁ hw₂
    · exact hdisjCross e₂ ⟨he₂, hnot₂⟩ i w hw₂ hw₁
    · refine hne (congrArg (fun idx ↦ s(v idx, u (nxt idx))) ?_)
      rcases Sym2.mem_iff.mp hw₁ with rfl | rfl <;> rcases Sym2.mem_iff.mp hw₂ with h | h
      · exact hvInj h
      · exact (huvNe (nxt j) i h.symm).elim
      · exact (huvNe (nxt i) j h).elim
      · exact hnxtInj (huInj h)
  · rw [show (subgraphFromEdges E' hdiag).verts = {w | ∃ e ∈ E', w ∈ e} from rfl,
      hμ.verts_eq_biUnion_edgeSet]
    ext w; simp only [Set.mem_iUnion, SetLike.mem_coe]; refine ⟨?_, ?_⟩
    · rintro ⟨e, (⟨he, _⟩ | ⟨i, rfl⟩), hwe⟩
      · exact ⟨e, he, hwe⟩
      · rcases Sym2.mem_iff.mp hwe with rfl | rfl
        · exact ⟨s(u i, v i), hmem i, Sym2.mem_mk_right _ _⟩
        · exact ⟨s(u (nxt i), v (nxt i)), hmem (nxt i), Sym2.mem_mk_left _ _⟩
    · rintro ⟨e, he, hwe⟩; by_cases hold : e ∈ oldSet
      · rcases hold with ⟨i, rfl⟩; rcases Sym2.mem_iff.mp hwe with rfl | rfl
        · obtain ⟨j, hj⟩ := hnxtSurj i
          exact ⟨s(v j, u (nxt j)), .inr ⟨j, rfl⟩, hj ▸ Sym2.mem_mk_right _ _⟩
        · exact ⟨s(v i, u (nxt i)), .inr ⟨i, rfl⟩, Sym2.mem_mk_left _ _⟩
      · exact ⟨e, .inl ⟨he, hold⟩, hwe⟩
  · rw [subgraphFromEdges_edgeSet]
    have holdSub : oldSet ⊆ μ.edgeSet := by rintro _ ⟨i, rfl⟩; exact hmem i
    have holdInj : Function.Injective (fun i : Fin k ↦ s(u i, v i)) := fun i j hij ↦
      (Sym2.eq_iff.mp hij).elim (fun ⟨h1, _⟩ ↦ huInj h1) (fun ⟨h1, _⟩ ↦ (huvNe i j h1).elim)
    have hnewInj : Function.Injective (fun i : Fin k ↦ s(v i, u (nxt i))) := fun i j hij ↦
      (Sym2.eq_iff.mp hij).elim (fun ⟨h1, _⟩ ↦ hvInj h1)
        (fun ⟨h1, _⟩ ↦ (huvNe (nxt j) i h1.symm).elim)
    have hdisj : Disjoint (μ.edgeSet \ oldSet) newSet := by
      rw [Set.disjoint_left]; rintro _ ⟨he, hnot⟩ ⟨i, rfl⟩
      exact hnot (hcoverOld _ he i (.inr (Sym2.mem_mk_left _ _)))
    have h1 : E'.ncard = (μ.edgeSet \ oldSet).ncard + newSet.ncard :=
      Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _)
    have h2 : (μ.edgeSet \ oldSet).ncard + oldSet.ncard = μ.edgeSet.ncard := by
      rw [← Set.ncard_union_eq disjoint_sdiff_self_left (Set.toFinite _) (Set.toFinite _),
        Set.sdiff_union_of_subset holdSub]
    rw [Set.ncard_range_of_injective holdInj, Nat.card_fin] at h2
    rw [Set.ncard_range_of_injective hnewInj, Nat.card_fin] at h1
    change E'.ncard = μ.edgeSet.ncard; omega

/-! ### Anti-Lexicographic Upper Bound, Boundedness, and Structural Properties (`γ`, `γ'`) -/

/-- Monotone linear-order rank refinement: any labeling `lam : VertexPair N → ℕ` admits an
injective `rk : VertexPair N → ℕ` bounded by `N.choose 2` preserving strict `<`. -/
theorem exists_injective_rank_refinement {N : ℕ} (lam : VertexPair N → ℕ) :
    ∃ rk : VertexPair N → ℕ, Function.Injective rk ∧ (∀ e : VertexPair N, rk e < N.choose 2) ∧
      (∀ e₁ e₂ : VertexPair N, lam e₁ < lam e₂ → rk e₁ < rk e₂) := by
  let e0 : VertexPair N ≃ Fin (Fintype.card (VertexPair N)) := Fintype.equivFin (VertexPair N)
  let K : ℕ := Fintype.card (VertexPair N) + 1
  let key : VertexPair N → ℕ := fun e ↦ lam e * K + (e0 e).val
  have hkeyLt : ∀ e₁ e₂ : VertexPair N, lam e₁ < lam e₂ → key e₁ < key e₂ := fun e₁ e₂ hlt ↦ by
    have h1 : (e0 e₁).val < K := by have := (e0 e₁).isLt; omega
    calc lam e₁ * K + (e0 e₁).val < lam e₁ * K + K := by omega
      _ = (lam e₁ + 1) * K := by ring
      _ ≤ lam e₂ * K + (e0 e₂).val := le_trans (Nat.mul_le_mul_right K hlt) (Nat.le_add_right _ _)
  have hkeyInj : Function.Injective key := fun e₁ e₂ heq ↦ by
    rcases lt_trichotomy (lam e₁) (lam e₂) with hlt | heqlam | hgt
    · exact (ne_of_lt (hkeyLt e₁ e₂ hlt) heq).elim
    · simp only [key, heqlam] at heq; exact e0.injective (Fin.ext (by omega))
    · exact (ne_of_gt (hkeyLt e₂ e₁ hgt) heq).elim
  classical
  let rk : VertexPair N → ℕ := fun e ↦ (Finset.univ.filter fun d ↦ key d < key e).card
  have hrkMono : ∀ e₁ e₂ : VertexPair N, key e₁ < key e₂ → rk e₁ < rk e₂ := fun e₁ e₂ hlt ↦
    Finset.card_lt_card ((Finset.ssubset_iff_of_subset (fun d hd ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd ⊢
      exact lt_trans hd hlt)).mpr ⟨e₁, by simp [hlt], by simp⟩)
  refine ⟨rk, fun e₁ e₂ heq ↦ ?_, fun e ↦ ?_, fun e₁ e₂ hlt ↦ hrkMono e₁ e₂ (hkeyLt e₁ e₂ hlt)⟩
  · by_contra hne; exact (lt_or_gt_of_ne (hkeyInj.ne hne)).elim
      (fun h ↦ ne_of_lt (hrkMono e₁ e₂ h) heq) (fun h ↦ ne_of_gt (hrkMono e₂ e₁ h) heq)
  · rw [← card_vertexPair N, ← Finset.card_univ]
    exact Finset.card_lt_card ((Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)).mpr
      ⟨e, Finset.mem_univ e, by simp⟩)
private theorem ncard_covered_nonMatching {M N : ℕ} {μ : (⊤ : SimpleGraph (Fin N)).Subgraph}
    (hμ : μ.IsMatching) (hcard : μ.edgeSet.ncard = M) :
    {e : VertexPair N |
      (∀ v ∈ (e : Sym2 (Fin N)), v ∈ μ.verts) ∧ (e : Sym2 (Fin N)) ∉ μ.edgeSet}.ncard =
      (2 * M).choose 2 - M := by
  classical
  let U : Set (VertexPair N) := {e : VertexPair N | ∀ v ∈ (e : Sym2 (Fin N)), v ∈ μ.verts}
  let Mset : Set (VertexPair N) := {e : VertexPair N | (e : Sym2 (Fin N)) ∈ μ.edgeSet}
  have hsub : Mset ⊆ U := fun _ he _ hv ↦ μ.mem_verts_of_mem_edge he hv
  have hMcard : Mset.ncard = M := (ncard_vertexPair_mem_edgeSet μ).trans hcard
  have hUimg : Subtype.val '' U =
      ((μ.verts.toFinset.offDiag.image Sym2.mk.uncurry : Finset (Sym2 (Fin N))) :
        Set (Sym2 (Fin N))) := by
    ext s; induction s using Sym2.ind with | _ a b =>
      simp only [Set.mem_image, Subtype.exists, Finset.coe_image,
        Finset.coe_offDiag, Set.mem_offDiag, Set.coe_toFinset]
      refine ⟨fun ⟨_, hs, h, heq⟩ ↦ ?_, fun ⟨⟨x, y⟩, ⟨hx, hy, hxy⟩, heq⟩ ↦ ?_⟩
      · subst heq; exact ⟨(a, b), ⟨h a (Sym2.mem_mk_left _ _), h b (Sym2.mem_mk_right _ _),
          Sym2.mk_isDiag_iff.not.mp hs⟩, rfl⟩
      · refine ⟨s(x, y), Sym2.mk_isDiag_iff.not.mpr hxy, fun v hv ↦ ?_, heq⟩
        rcases Sym2.mem_iff.mp hv with rfl | rfl <;> assumption
  have hUcard : U.ncard = (2 * M).choose 2 := by
    rw [← Set.ncard_image_of_injective U Subtype.val_injective, hUimg, Set.ncard_coe_finset,
      Sym2.card_image_offDiag]
    have hv := ncard_verts_of_isMatching hμ
    rw [hcard, Set.ncard_eq_toFinset_card'] at hv; rw [hv]
  have hdiff : (U \ Mset).ncard + Mset.ncard = U.ncard := by
    rw [← Set.ncard_union_eq disjoint_sdiff_self_left (Set.toFinite _) (Set.toFinite _),
      Set.sdiff_union_of_subset hsub]
  change (U \ Mset).ncard = (2 * M).choose 2 - M; omega

private noncomputable def edgeWeightSum {N : ℕ} (f : VertexPair N → ℕ)
    (E : Set (Sym2 (Fin N))) : ℕ := by
  classical exact ∑ d : VertexPair N, if (d : Sym2 (Fin N)) ∈ E then f d else 0
private theorem edgeWeightSum_sdiff_singleton {N : ℕ} (f : VertexPair N → ℕ)
    {E : Set (Sym2 (Fin N))} {m : VertexPair N} (hm : (m : Sym2 (Fin N)) ∈ E) :
    edgeWeightSum f (E \ {(m : Sym2 (Fin N))}) + f m = edgeWeightSum f E := by
  classical
  rw [edgeWeightSum, edgeWeightSum,
    show f m = ∑ d : VertexPair N, if d = m then f d else 0 by simp, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  by_cases h : d = m
  · subst h; simp [hm]
  · simp [h, Subtype.val_injective.ne h]
private theorem edgeWeightSum_union_singleton {N : ℕ} (f : VertexPair N → ℕ)
    {E : Set (Sym2 (Fin N))} {e : VertexPair N} (he : (e : Sym2 (Fin N)) ∉ E) :
    edgeWeightSum f (E ∪ {(e : Sym2 (Fin N))}) = edgeWeightSum f E + f e := by
  classical
  rw [edgeWeightSum, edgeWeightSum,
    show f e = ∑ d : VertexPair N, if d = e then f d else 0 by simp, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  by_cases h : d = e
  · subst h; simp [he]
  · simp [h, Subtype.val_injective.ne h]

/-- Anti-lexicographic upper bound: for every `2 * M ≤ N` and `lam : VertexPair N → ℕ`, there
exists a matching `μ` of size `M` in `K_N` with no outward critical edges, no critical
`μ`-pairs inside `μ.verts`, and at most `((2 * M).choose 2 - M) / 2` critical edges. -/
theorem exists_matching_no_outward_critical_card_le {M N : ℕ} (hMN : 2 * M ≤ N)
    (lam : VertexPair N → ℕ) :
    ∃ μ : (⊤ : SimpleGraph (Fin N)).Subgraph, ∃ hμ : μ.IsMatching, μ.edgeSet.ncard = M ∧
      (∀ e : VertexPair N, ¬ IsOutwardCriticalEdge lam μ e) ∧
      (∀ e : VertexPair N, (∀ v ∈ (e : Sym2 (Fin N)), v ∈ μ.verts) →
        (e : Sym2 (Fin N)) ∉ μ.edgeSet →
        ¬ (IsCriticalEdge lam μ e ∧ IsCriticalEdge lam μ (matchingPair hμ e))) ∧
      {e : VertexPair N | IsCriticalEdge lam μ e}.ncard ≤ ((2 * M).choose 2 - M) / 2 := by
  obtain ⟨rk, _, _, hrkMono⟩ := exists_injective_rank_refinement lam
  let f : VertexPair N → ℕ := fun d ↦ (3 : ℕ) ^ rk d
  let wt : (⊤ : SimpleGraph (Fin N)).Subgraph → ℕ := fun μ ↦ edgeWeightSum f μ.edgeSet
  obtain ⟨μ₀, hμ₀M, hμ₀C⟩ := exists_isMatching_card_eq hMN
  obtain ⟨_, ⟨μ, ⟨hμ, hcard⟩, rfl⟩, hμMin⟩ := Nat.lt_wfRel.wf.has_min
    (wt '' {μ | μ.IsMatching ∧ μ.edgeSet.ncard = M}) ⟨wt μ₀, μ₀, ⟨hμ₀M, hμ₀C⟩, rfl⟩
  have hnoOut : ∀ e : VertexPair N, ¬ IsOutwardCriticalEdge lam μ e := by
    rintro ⟨s, hs⟩ hout
    induction s using Sym2.ind with | _ a b =>
      let e : VertexPair N := ⟨s(a, b), hs⟩
      rcases (isOutwardCriticalEdge_iff lam μ e).mp hout with ⟨hcrit, hnotAll⟩
      rcases (isCriticalEdge_iff lam μ e).mp hcrit with ⟨m, hm, ⟨u, hue, hum⟩, hlt⟩
      obtain ⟨v, heval⟩ : ∃ v : Fin N, s(a, b) = s(u, v) :=
        (Sym2.mem_iff.mp hue).elim (fun h ↦ ⟨b, h ▸ rfl⟩) (fun h ↦ ⟨a, h ▸ Sym2.eq_swap⟩)
      have hvNot : v ∉ μ.verts := fun hvV ↦ hnotAll fun w hw ↦ by
        change w ∈ s(a, b) at hw; rw [heval] at hw
        exact (Sym2.mem_iff.mp hw).elim (fun h ↦ h ▸ μ.mem_verts_of_mem_edge hm hum)
          (fun h ↦ h ▸ hvV)
      have heNot : (e : Sym2 (Fin N)) ∉ μ.edgeSet \ {(m : Sym2 (Fin N))} := fun ⟨hmem, _⟩ ↦
        hvNot (μ.mem_verts_of_mem_edge hmem (by
          change v ∈ s(a, b); rw [heval]; exact Sym2.mem_mk_right u v))
      obtain ⟨μ', hμ'M, hμ'E, hμ'C⟩ := exists_matching_outward_switch hμ hm hum hvNot
      have hnotlt : ¬ wt μ' < wt μ := hμMin (wt μ') ⟨μ', ⟨hμ'M, hμ'C.trans hcard⟩, rfl⟩
      have h1 : wt μ' = edgeWeightSum f (μ.edgeSet \ {(m : Sym2 (Fin N))}) + f e := by
        dsimp [wt]; rw [hμ'E, ← heval]; exact edgeWeightSum_union_singleton f heNot
      have h2 := edgeWeightSum_sdiff_singleton f hm
      have hpow : f e < f m := Nat.pow_lt_pow_right (by omega : 1 < 3) (hrkMono e m hlt)
      change _ + f m = wt μ at h2; omega
  have hnoPair : ∀ e : VertexPair N, (∀ v ∈ (e : Sym2 (Fin N)), v ∈ μ.verts) →
      (e : Sym2 (Fin N)) ∉ μ.edgeSet →
      ¬ (IsCriticalEdge lam μ e ∧ IsCriticalEdge lam μ (matchingPair hμ e)) := by
    rintro ⟨s, hs⟩ hverts hnot ⟨hcrit1, hcrit2⟩
    induction s using Sym2.ind with | _ v₀ u₁ =>
      let e : VertexPair N := ⟨s(v₀, u₁), hs⟩
      have hv₀ := hverts v₀ (Sym2.mem_mk_left _ _); have hu₁ := hverts u₁ (Sym2.mem_mk_right _ _)
      have hv₀u₁ : v₀ ≠ u₁ := Sym2.mk_isDiag_iff.not.mp hs
      let u₀ := matchedNeighbor hμ hv₀; let v₁ := matchedNeighbor hμ hu₁
      have hu₀v₀ : μ.Adj u₀ v₀ := (matchedNeighbor_adj hμ hv₀).symm
      have hu₁v₁ : μ.Adj u₁ v₁ := matchedNeighbor_adj hμ hu₁
      have hu₁ne : u₁ ≠ u₀ := fun h ↦
        hnot (Subgraph.mem_edgeSet.mpr (h ▸ matchedNeighbor_adj hμ hv₀))
      have hv₀ne : v₀ ≠ v₁ := fun h ↦ hu₁ne <|
        (eq_matchedNeighbor_of_adj hμ hv₀ (h ▸ hu₁v₁.symm)).trans
          (eq_matchedNeighbor_of_adj hμ hv₀ hu₀v₀.symm).symm
      have hu₀v₁ : u₀ ≠ v₁ := fun h ↦ hv₀u₁ <|
        (eq_matchedNeighbor_of_adj hμ hu₁v₁.snd_mem (h ▸ hu₀v₀)).trans
          (eq_matchedNeighbor_of_adj hμ hu₁v₁.snd_mem hu₁v₁.symm).symm
      let uFn : Fin 2 → Fin N := fun i ↦ if i = 0 then u₀ else u₁
      let vFn : Fin 2 → Fin N := fun i ↦ if i = 0 then v₀ else v₁
      have h10 : (1 : Fin 2) ≠ 0 := by decide
      have hinj : Function.Injective (Sum.elim uFn vFn) := by
        rintro (i | i) (j | j) <;> revert i j <;>
          refine Fin.forall_fin_two.mpr ⟨Fin.forall_fin_two.mpr ⟨?_, ?_⟩,
            Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩ <;>
          simp only [Fin.isValue, Sum.elim_inl, Sum.elim_inr, Sum.inl.injEq, Sum.inr.injEq,
            reduceCtorEq, zero_ne_one, one_ne_zero, imp_false, imp_self]
        exacts [hu₁ne.symm, hu₁ne, μ.adj_sub hu₀v₀, hu₀v₁, hv₀u₁.symm, μ.adj_sub hu₁v₁,
          (μ.adj_sub hu₀v₀).symm, hv₀u₁, hu₀v₁.symm, (μ.adj_sub hu₁v₁).symm, hv₀ne, hv₀ne.symm]
      obtain ⟨μ', hμ'M, _, hμ'E, hμ'C⟩ := exists_matching_cycle_switch (by omega) hμ uFn vFn hinj
        (Fin.forall_fin_two.mpr ⟨hu₀v₀, by simp [uFn, vFn, h10, hu₁v₁]⟩)
      have hnotlt : ¬ wt μ' < wt μ := hμMin (wt μ') ⟨μ', ⟨hμ'M, hμ'C.trans hcard⟩, rfl⟩
      let m₀ : VertexPair N := mkVertexPair u₀ v₀ (μ.adj_sub hu₀v₀)
      let m₁ : VertexPair N := mkVertexPair u₁ v₁ (μ.adj_sub hu₁v₁)
      have hm₀c : (m₀ : Sym2 (Fin N)) = s(u₀, v₀) := coe_mkVertexPair _ _ _
      have hm₁c : (m₁ : Sym2 (Fin N)) = s(u₁, v₁) := coe_mkVertexPair _ _ _
      have hm₀Mem : (m₀ : Sym2 (Fin N)) ∈ μ.edgeSet := hm₀c ▸ hu₀v₀
      have hm₁Mem : (m₁ : Sym2 (Fin N)) ∈ μ.edgeSet := hm₁c ▸ hu₁v₁
      have hm₀₁ : (m₀ : Sym2 (Fin N)) ≠ (m₁ : Sym2 (Fin N)) := by
        rw [hm₀c, hm₁c]; intro hv
        exact (Sym2.eq_iff.mp hv).elim (fun ⟨h1, _⟩ ↦ hu₁ne h1.symm) (fun ⟨_, h2⟩ ↦ hv₀u₁ h2)
      let e' : VertexPair N := matchingPair hμ e
      have hpairEq : (e' : Sym2 (Fin N)) = s(u₀, v₁) := by
        rw [coe_matchingPair]; change Sym2.map _ s(v₀, u₁) = _
        rw [Sym2.map_mk, matchedInvolution_of_mem hμ hv₀, matchedInvolution_of_mem hμ hu₁]
      have hpnot : (e' : Sym2 (Fin N)) ∉ μ.edgeSet :=
        (matchingPair_preserves_covered_nonMatching hμ hverts hnot).2
      have heNe : (e : Sym2 (Fin N)) ≠ (e' : Sym2 (Fin N)) := by
        rw [hpairEq]; intro hv
        exact (Sym2.eq_iff.mp hv).elim (fun ⟨h1, _⟩ ↦ μ.adj_sub hu₀v₀ h1.symm)
          (fun ⟨h1, _⟩ ↦ hv₀ne h1)
      have hrOld : Set.range (fun i : Fin 2 ↦ s(uFn i, vFn i)) =
          {(m₀ : Sym2 (Fin N)), (m₁ : Sym2 (Fin N))} := by
        ext x; rw [hm₀c, hm₁c, Set.mem_range, Fin.exists_fin_two]; simp [uFn, vFn, h10, eq_comm]
      have hrNew : Set.range (fun i : Fin 2 ↦
          s(vFn i, uFn ⟨(i.val + 1) % 2, Nat.mod_lt _ (by omega)⟩)) =
          {(e : Sym2 (Fin N)), (e' : Sym2 (Fin N))} := by
        ext x; rw [hpairEq, Set.mem_range, Fin.exists_fin_two]
        rw [show (⟨((0 : Fin 2).val + 1) % 2, Nat.mod_lt _ (by omega)⟩ : Fin 2) = 1 from rfl,
          show (⟨((1 : Fin 2).val + 1) % 2, Nat.mod_lt _ (by omega)⟩ : Fin 2) = 0 from rfl]
        simp [uFn, vFn, e, h10, Sym2.eq_swap, eq_comm]
      let base := (μ.edgeSet \ {(m₀ : Sym2 (Fin N))}) \ {(m₁ : Sym2 (Fin N))}
      have hsetEq : (μ.edgeSet \ {(m₀ : Sym2 (Fin N)), (m₁ : Sym2 (Fin N))}) ∪
          {(e : Sym2 (Fin N)), (e' : Sym2 (Fin N))} =
          (base ∪ {(e : Sym2 (Fin N))}) ∪ {(e' : Sym2 (Fin N))} := by ext x; simp [base]; tauto
      have hsum1 : wt μ' = edgeWeightSum f base + f e + f e' := by
        dsimp [wt]; rw [hμ'E, hrOld, hrNew, hsetEq,
          edgeWeightSum_union_singleton f (E := base ∪ {(e : Sym2 (Fin N))})
            (fun h ↦ h.elim (fun h1 ↦ hpnot h1.1.1)
              (fun h2 ↦ heNe (Set.mem_singleton_iff.mp h2).symm)),
          edgeWeightSum_union_singleton f (E := base) (fun h ↦ hnot h.1.1)]
      have hsum2 : edgeWeightSum f base + f m₁ + f m₀ = wt μ := by
        dsimp [base, wt]
        rw [edgeWeightSum_sdiff_singleton f (E := μ.edgeSet \ {(m₀ : Sym2 (Fin N))})
            ⟨hm₁Mem, hm₀₁.symm⟩, edgeWeightSum_sdiff_singleton f hm₀Mem]
      have hcov : ∀ d : VertexPair N, (d : Sym2 (Fin N)) = s(v₀, u₁) ∨
          (d : Sym2 (Fin N)) = s(u₀, v₁) → IsCriticalEdge lam μ d →
          rk d < max (rk m₀) (rk m₁) := fun d hd hcd ↦ by
        rcases (isCriticalEdge_iff lam μ d).mp hcd with ⟨m, hm, ⟨w, hwd, hwm⟩, hlt⟩
        have hmEq : m = m₀ ∨ m = m₁ := by
          rcases hd with h1 | h1 <;> rw [h1] at hwd <;> rcases Sym2.mem_iff.mp hwd with rfl | rfl
          · exact .inl (Subtype.ext (eq_of_mem_edgeSet_of_mem hμ hm hm₀Mem hwm
              (hm₀c ▸ Sym2.mem_mk_right _ _)))
          · exact .inr (Subtype.ext (eq_of_mem_edgeSet_of_mem hμ hm hm₁Mem hwm
              (hm₁c ▸ Sym2.mem_mk_left _ _)))
          · exact .inl (Subtype.ext (eq_of_mem_edgeSet_of_mem hμ hm hm₀Mem hwm
              (hm₀c ▸ Sym2.mem_mk_left _ _)))
          · exact .inr (Subtype.ext (eq_of_mem_edgeSet_of_mem hμ hm hm₁Mem hwm
              (hm₁c ▸ Sym2.mem_mk_right _ _)))
        exact hmEq.elim (fun h ↦ lt_of_lt_of_le (hrkMono d m hlt) (h ▸ le_max_left _ _))
          (fun h ↦ lt_of_lt_of_le (hrkMono d m hlt) (h ▸ le_max_right _ _))
      let r := max (rk m₀) (rk m₁)
      have hr1 : rk e < r := hcov e (.inl rfl) hcrit1
      have hr2 : rk e' < r := hcov e' (.inr hpairEq) hcrit2
      have hp1 : f e ≤ (3 : ℕ) ^ (r - 1) := Nat.pow_le_pow_right (by omega) (by omega)
      have hp2 : f e' ≤ (3 : ℕ) ^ (r - 1) := Nat.pow_le_pow_right (by omega) (by omega)
      have hpPos : 0 < (3 : ℕ) ^ (r - 1) := by positivity
      have hpMax : 3 * (3 : ℕ) ^ (r - 1) ≤ f m₀ + f m₁ := by
        rw [← pow_succ', show r - 1 + 1 = r by omega]
        rcases max_choice (rk m₀) (rk m₁) with hm | hm
        · exact (congrArg (3 ^ ·) hm).trans_le (Nat.le_add_right _ _)
        · exact (congrArg (3 ^ ·) hm).trans_le (Nat.le_add_left _ _)
      omega
  refine ⟨μ, hμ, hcard, hnoOut, hnoPair, ?_⟩
  let T := {e : VertexPair N |
    (∀ v ∈ (e : Sym2 (Fin N)), v ∈ μ.verts) ∧ (e : Sym2 (Fin N)) ∉ μ.edgeSet}
  let Crit := {e : VertexPair N | IsCriticalEdge lam μ e}
  have hsub : Crit ⊆ T := fun e he ↦ ⟨by
    by_contra hnotAll; exact hnoOut e ((isOutwardCriticalEdge_iff lam μ e).mpr ⟨he, hnotAll⟩),
    fun hmem ↦ not_isCriticalEdge_of_mem_edgeSet lam hμ hmem he⟩
  have h2le : 2 * Crit.ncard ≤ T.ncard := two_mul_ncard_le_of_involution hsub (matchingPair hμ)
    (fun e ⟨h1, h2⟩ ↦ ⟨matchingPair_preserves_covered_nonMatching hμ h1 h2,
      matchingPair_involutive hμ e⟩)
    (fun e he hp ↦ hnoPair e (hsub he).1 (hsub he).2 ⟨he, hp⟩)
  rw [ncard_covered_nonMatching hμ hcard] at h2le
  exact (Nat.le_div_iff_mul_le (by omega)).mpr (by dsimp [Crit] at h2le; omega)

/-- On `K_{2M}`, `minCriticalRatioPrime (2 * M) lam = minCriticalRatio M (2 * M) lam`. -/
theorem minCriticalRatioPrime_two_mul_eq (M : ℕ) (lam : VertexPair (2 * M) → ℕ) :
    minCriticalRatioPrime (2 * M) lam = minCriticalRatio M (2 * M) lam := by
  rw [minCriticalRatioPrime_def, minCriticalRatio_def]; congr 1; ext x
  simp [criticalRatioPrime_apply, criticalRatio_apply, isPerfectMatching_iff_isMatching_card]
/-- For all `ℓ` and `M`, `gammaPrimeAt ℓ M = maxMinCriticalRatio ℓ M (2 * M)`. -/
theorem gammaPrimeAt_eq_maxMinCriticalRatio (ℓ : ℕ∞) (M : ℕ) :
    gammaPrimeAt ℓ M = maxMinCriticalRatio ℓ M (2 * M) := by
  rw [gammaPrimeAt_def, maxMinCriticalRatio_def]; congr 1; ext x
  simp [minCriticalRatioPrime_two_mul_eq]

private theorem ratio_bound_eq_sub_div {M : ℕ} (hM : 1 ≤ M) :
    (((2 * M).choose 2 - M : ℕ) : ℝ) / (((2 * M).choose 2 : ℕ) : ℝ) / 2 =
      ((M : ℝ) - 1) / (2 * (M : ℝ) - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hM
  have hc : (2 * (m + 1)).choose 2 = (m + 1) * (2 * m + 1) := by
    simpa [Nat.mul_add] using two_mul_choose_two (m + 1)
  have hs : (2 * (m + 1)).choose 2 - (m + 1) = 2 * (m + 1) * m := by rw [hc]; ring_nf; omega
  rw [hs, hc]; push_cast
  have h1 : ((m : ℝ) + 1) ≠ 0 := by positivity
  have h2 : 2 * (m : ℝ) + 1 ≠ 0 := by positivity
  rw [show 2 * ((m : ℝ) + 1) - 1 = 2 * (m : ℝ) + 1 by ring]; field_simp; ring
private theorem minCriticalRatio_bounds {M N : ℕ} (hMN : 2 * M ≤ N) (lam : VertexPair N → ℕ) :
    0 ≤ minCriticalRatio M N lam ∧
    minCriticalRatio M N lam ≤
      (((2 * M).choose 2 - M : ℕ) : ℝ) / (((2 * M).choose 2 : ℕ) : ℝ) / 2 ∧
    minCriticalRatio M N lam ≤ 1 / 2 := by
  have hbdd : BddBelow (criticalRatio M N lam ''
      {μ : (⊤ : SimpleGraph (Fin N)).Subgraph | μ.IsMatching ∧ μ.edgeSet.ncard = M}) :=
    ⟨0, by rintro _ ⟨μ, _, rfl⟩; rw [criticalRatio_apply]; positivity⟩
  obtain ⟨μ, hμ, hcard, _, _, hcrit⟩ := exists_matching_no_outward_critical_card_le hMN lam
  have hnn : 0 ≤ minCriticalRatio M N lam := by
    rw [minCriticalRatio_def]; refine le_csInf ⟨_, μ, ⟨hμ, hcard⟩, rfl⟩ ?_
    rintro _ ⟨_, _, rfl⟩; rw [criticalRatio_apply]; positivity
  have hle : minCriticalRatio M N lam ≤
      (((2 * M).choose 2 - M : ℕ) : ℝ) / (((2 * M).choose 2 : ℕ) : ℝ) / 2 := by
    rw [minCriticalRatio_def]; refine csInf_le_of_le hbdd ⟨μ, ⟨hμ, hcard⟩, rfl⟩ ?_
    rw [criticalRatio_apply, div_right_comm]; gcongr
    have h2 : (2 : ℝ) * ({e : VertexPair N | IsCriticalEdge lam μ e}.ncard : ℝ) ≤
        (((2 * M).choose 2 - M : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 * _ ≤ _)
    linarith
  have hhalf : (((2 * M).choose 2 - M : ℕ) : ℝ) / (((2 * M).choose 2 : ℕ) : ℝ) / 2 ≤ 1 / 2 := by
    rcases eq_or_ne M 0 with rfl | hM0
    · norm_num
    · rw [ratio_bound_eq_sub_div (Nat.pos_of_ne_zero hM0)]
      have hpos : (0 : ℝ) < 2 * (M : ℝ) - 1 := by
        linarith [show (1 : ℝ) ≤ (M : ℝ) by exact_mod_cast Nat.pos_of_ne_zero hM0]
      rw [div_le_div_iff₀ hpos (by norm_num)]; linarith
  exact ⟨hnn, hle, hle.trans hhalf⟩
private theorem maxMinCriticalRatio_bounds (ℓ : ℕ∞) {M N : ℕ} (hMN : 2 * M ≤ N) :
    0 ≤ maxMinCriticalRatio ℓ M N ∧
    maxMinCriticalRatio ℓ M N ≤
      (((2 * M).choose 2 - M : ℕ) : ℝ) / (((2 * M).choose 2 : ℕ) : ℝ) / 2 ∧
    maxMinCriticalRatio ℓ M N ≤ 1 / 2 := by
  rw [maxMinCriticalRatio_def]
  set S := minCriticalRatio M N '' {lam : VertexPair N → ℕ | ∀ e, (lam e : ℕ∞) < ℓ}
  rcases S.eq_empty_or_nonempty with hE | hNe
  · rw [hE, Real.sSup_empty]; exact ⟨le_rfl, by positivity, by norm_num⟩
  · have hb : BddAbove S :=
      ⟨1 / 2, by rintro _ ⟨lam, _, rfl⟩; exact (minCriticalRatio_bounds hMN lam).2.2⟩
    refine ⟨?_, csSup_le hNe ?_, csSup_le hNe ?_⟩
    · rcases hNe with ⟨_, lam₀, hlam₀, rfl⟩
      exact (minCriticalRatio_bounds hMN lam₀).1.trans (le_csSup hb ⟨lam₀, hlam₀, rfl⟩)
    · rintro _ ⟨lam, _, rfl⟩; exact (minCriticalRatio_bounds hMN lam).2.1
    · rintro _ ⟨lam, _, rfl⟩; exact (minCriticalRatio_bounds hMN lam).2.2
private theorem bddAbove_maxMinCriticalRatio_image (ℓ : ℕ∞) (M : ℕ) :
    BddAbove (maxMinCriticalRatio ℓ M '' {N : ℕ | 2 * M ≤ N}) :=
  ⟨1 / 2, by rintro _ ⟨N, hN, rfl⟩; exact (maxMinCriticalRatio_bounds ℓ hN).2.2⟩

/-- `gammaAt ℓ M` is nonnegative for all `ℓ` and `M`. -/
theorem gammaAt_nonneg (ℓ : ℕ∞) (M : ℕ) : 0 ≤ gammaAt ℓ M := by
  rw [gammaAt_def]; exact (maxMinCriticalRatio_bounds ℓ (le_rfl : 2 * M ≤ 2 * M)).1.trans
    (le_csSup (bddAbove_maxMinCriticalRatio_image ℓ M)
      (Set.mem_image_of_mem _ (le_rfl : 2 * M ≤ 2 * M)))
/-- `gammaPrimeAt ℓ M` is nonnegative for all `ℓ` and `M`. -/
theorem gammaPrimeAt_nonneg (ℓ : ℕ∞) (M : ℕ) : 0 ≤ gammaPrimeAt ℓ M := by
  rw [gammaPrimeAt_eq_maxMinCriticalRatio]
  exact (maxMinCriticalRatio_bounds ℓ (le_rfl : 2 * M ≤ 2 * M)).1
/-- Pointwise inequality `gammaPrimeAt ℓ M ≤ gammaAt ℓ M` for all `ℓ` and `M`. -/
theorem gammaPrimeAt_le_gammaAt (ℓ : ℕ∞) (M : ℕ) : gammaPrimeAt ℓ M ≤ gammaAt ℓ M := by
  rw [gammaPrimeAt_eq_maxMinCriticalRatio, gammaAt_def]
  exact le_csSup (bddAbove_maxMinCriticalRatio_image ℓ M)
    (Set.mem_image_of_mem _ (le_rfl : 2 * M ≤ 2 * M))
/-- Finite-`M` anti-lexicographic upper bound on `gammaAt ℓ M` for `1 ≤ M`. -/
theorem gammaAt_le_of_one_le (ℓ : ℕ∞) {M : ℕ} (hM : 1 ≤ M) :
    gammaAt ℓ M ≤ ((M : ℝ) - 1) / (2 * (M : ℝ) - 1) := by
  rw [gammaAt_def, ← ratio_bound_eq_sub_div hM]
  refine csSup_le ⟨_, Set.mem_image_of_mem _ (le_rfl : 2 * M ≤ 2 * M)⟩ ?_
  rintro _ ⟨N, hN, rfl⟩; exact (maxMinCriticalRatio_bounds ℓ hN).2.1
/-- Finite-`M` upper bound `gammaAt ℓ M ≤ 1 / 2` for all `ℓ` and `M`. -/
theorem gammaAt_le_half (ℓ : ℕ∞) (M : ℕ) : gammaAt ℓ M ≤ 1 / 2 := by
  rw [gammaAt_def]; refine csSup_le ⟨_, Set.mem_image_of_mem _ (le_rfl : 2 * M ≤ 2 * M)⟩ ?_
  rintro _ ⟨N, hN, rfl⟩; exact (maxMinCriticalRatio_bounds ℓ hN).2.2
/-- Finite-`M` upper bound `gammaPrimeAt ℓ M ≤ 1 / 2` for all `ℓ` and `M`. -/
theorem gammaPrimeAt_le_half (ℓ : ℕ∞) (M : ℕ) : gammaPrimeAt ℓ M ≤ 1 / 2 :=
  (gammaPrimeAt_le_gammaAt ℓ M).trans (gammaAt_le_half ℓ M)
theorem isBoundedUnder_le_gammaAt (ℓ : ℕ∞) : IsBoundedUnder (· ≤ ·) atTop (gammaAt ℓ) :=
  isBoundedUnder_of ⟨1 / 2, gammaAt_le_half ℓ⟩
theorem isCoboundedUnder_le_gammaAt (ℓ : ℕ∞) : IsCoboundedUnder (· ≤ ·) atTop (gammaAt ℓ) :=
  isCoboundedUnder_le_of_eventually_le atTop (Filter.Eventually.of_forall (gammaAt_nonneg ℓ))
theorem isBoundedUnder_le_gammaPrimeAt (ℓ : ℕ∞) : IsBoundedUnder (· ≤ ·) atTop (gammaPrimeAt ℓ) :=
  isBoundedUnder_of ⟨1 / 2, gammaPrimeAt_le_half ℓ⟩
theorem isCoboundedUnder_le_gammaPrimeAt (ℓ : ℕ∞) :
    IsCoboundedUnder (· ≤ ·) atTop (gammaPrimeAt ℓ) :=
  isCoboundedUnder_le_of_eventually_le atTop (Filter.Eventually.of_forall (gammaPrimeAt_nonneg ℓ))
/-- `gamma ℓ` is nonnegative for all `ℓ : ℕ∞`. -/
theorem gamma_nonneg (ℓ : ℕ∞) : 0 ≤ gamma ℓ := by
  rw [gamma_def]; split_ifs
  · exact le_limsup_of_frequently_le (Filter.Eventually.frequently
      (Filter.Eventually.of_forall (gammaAt_nonneg ℓ))) (isBoundedUnder_le_gammaAt ℓ)
  · exact le_rfl
/-- `gammaPrime ℓ` is nonnegative for all `ℓ : ℕ∞`. -/
theorem gammaPrime_nonneg (ℓ : ℕ∞) : 0 ≤ gammaPrime ℓ := by
  rw [gammaPrime_def]; split_ifs
  · exact le_limsup_of_frequently_le (Filter.Eventually.frequently
      (Filter.Eventually.of_forall (gammaPrimeAt_nonneg ℓ))) (isBoundedUnder_le_gammaPrimeAt ℓ)
  · exact le_rfl
/-- Universal upper bound `gamma ℓ ≤ 1 / 2` for all `ℓ : ℕ∞`. -/
theorem gamma_le_half (ℓ : ℕ∞) : gamma ℓ ≤ 1 / 2 := by
  rw [gamma_def]; split_ifs
  · exact limsup_le_of_le (isCoboundedUnder_le_gammaAt ℓ)
      (Filter.Eventually.of_forall (gammaAt_le_half ℓ))
  · norm_num
/-- Universal upper bound `gammaPrime ℓ ≤ 1 / 2` for all `ℓ : ℕ∞`. -/
theorem gammaPrime_le_half (ℓ : ℕ∞) : gammaPrime ℓ ≤ 1 / 2 := by
  rw [gammaPrime_def]; split_ifs
  · exact limsup_le_of_le (isCoboundedUnder_le_gammaPrimeAt ℓ)
      (Filter.Eventually.of_forall (gammaPrimeAt_le_half ℓ))
  · norm_num
/-- For all `ℓ : ℕ∞`, `gammaPrime ℓ ≤ gamma ℓ`. -/
theorem gammaPrime_le_gamma (ℓ : ℕ∞) : gammaPrime ℓ ≤ gamma ℓ := by
  rw [gammaPrime_def, gamma_def]; split_ifs
  · exact limsup_le_limsup (Filter.Eventually.of_forall (gammaPrimeAt_le_gammaAt ℓ))
      (isCoboundedUnder_le_gammaPrimeAt ℓ) (isBoundedUnder_le_gammaAt ℓ)
  · exact le_rfl

private theorem maxMinCriticalRatio_mono {ℓ₁ ℓ₂ : ℕ∞} (h1 : 1 ≤ ℓ₁) (h12 : ℓ₁ ≤ ℓ₂)
    {M N : ℕ} (hN : 2 * M ≤ N) :
    maxMinCriticalRatio ℓ₁ M N ≤ maxMinCriticalRatio ℓ₂ M N := by
  rw [maxMinCriticalRatio_def, maxMinCriticalRatio_def]
  have h0 : (fun _ : VertexPair N ↦ 0) ∈ {lam : VertexPair N → ℕ | ∀ e, (lam e : ℕ∞) < ℓ₁} :=
    fun _ ↦ lt_of_lt_of_le (by simp) h1
  refine csSup_le ⟨_, Set.mem_image_of_mem _ h0⟩ ?_; rintro _ ⟨lam, hlam, rfl⟩
  exact le_csSup ⟨1 / 2, by rintro _ ⟨lam', _, rfl⟩; exact (minCriticalRatio_bounds hN lam').2.2⟩
    ⟨lam, fun e ↦ lt_of_lt_of_le (hlam e) h12, rfl⟩

/-- `gamma` is monotone with respect to the number of rounds `ℓ : ℕ∞`. -/
theorem gamma_mono : Monotone gamma := by
  intro ℓ₁ ℓ₂ h12; rw [gamma_def, gamma_def]; split_ifs with h1 h2 h2
  · refine limsup_le_limsup (Filter.Eventually.of_forall fun M ↦ ?_)
      (isCoboundedUnder_le_gammaAt ℓ₁) (isBoundedUnder_le_gammaAt ℓ₂)
    rw [gammaAt_def, gammaAt_def]
    refine csSup_le ⟨_, Set.mem_image_of_mem _ (le_rfl : 2 * M ≤ 2 * M)⟩ ?_; rintro _ ⟨N, hN, rfl⟩
    exact (maxMinCriticalRatio_mono h1 h12 hN).trans
      (le_csSup (bddAbove_maxMinCriticalRatio_image ℓ₂ M) (Set.mem_image_of_mem _ hN))
  · exact (h2 (h1.trans h12)).elim
  · rw [← gamma_of_one_le h2]; exact gamma_nonneg ℓ₂
  · exact le_rfl
/-- `gammaPrime` is monotone with respect to the number of rounds `ℓ : ℕ∞`. -/
theorem gammaPrime_mono : Monotone gammaPrime := by
  intro ℓ₁ ℓ₂ h12; rw [gammaPrime_def, gammaPrime_def]; split_ifs with h1 h2 h2
  · refine limsup_le_limsup (Filter.Eventually.of_forall fun M ↦ ?_)
      (isCoboundedUnder_le_gammaPrimeAt ℓ₁) (isBoundedUnder_le_gammaPrimeAt ℓ₂)
    rw [gammaPrimeAt_eq_maxMinCriticalRatio, gammaPrimeAt_eq_maxMinCriticalRatio]
    exact maxMinCriticalRatio_mono h1 h12 le_rfl
  · exact (h2 (h1.trans h12)).elim
  · rw [← gammaPrime_of_one_le h2]; exact gammaPrime_nonneg ℓ₂
  · exact le_rfl
@[simp] theorem gamma_zero : gamma 0 = 0 := by simp [gamma_def]
@[simp] theorem gammaPrime_zero : gammaPrime 0 = 0 := by simp [gammaPrime_def]

/-- Reduction lemma for finite-`M` upper bounds on `gammaAt ℓ M` (`1 ≤ ℓ`). -/
theorem gammaAt_le_of_forall_matching {ℓ : ℕ∞} (hℓ : 1 ≤ ℓ) {M : ℕ} {b : ℝ}
    (h : ∀ N : ℕ, 2 * M ≤ N → ∀ lam : VertexPair N → ℕ, (∀ e, (lam e : ℕ∞) < ℓ) →
      ∃ μ : (⊤ : SimpleGraph (Fin N)).Subgraph,
        μ.IsMatching ∧ μ.edgeSet.ncard = M ∧ criticalRatio M N lam μ ≤ b) :
    gammaAt ℓ M ≤ b := by
  rw [gammaAt_def]
  refine csSup_le ⟨_, Set.mem_image_of_mem _ (le_rfl : 2 * M ≤ 2 * M)⟩ ?_
  rintro _ ⟨N, hN, rfl⟩; rw [maxMinCriticalRatio_def]
  have h0 : (fun _ : VertexPair N ↦ 0) ∈ {lam : VertexPair N → ℕ | ∀ e, (lam e : ℕ∞) < ℓ} :=
    fun _ ↦ lt_of_lt_of_le (by simp) hℓ
  refine csSup_le ⟨_, Set.mem_image_of_mem _ h0⟩ ?_
  rintro _ ⟨lam, hlam, rfl⟩; obtain ⟨μ, hμ, hcard, hle⟩ := h N hN lam hlam
  rw [minCriticalRatio_def]
  exact csInf_le_of_le ⟨0, by rintro _ ⟨_, _, rfl⟩; rw [criticalRatio_apply]; positivity⟩
    ⟨μ, ⟨hμ, hcard⟩, rfl⟩ hle
/-- Asymptotic upper-bound reduction for `gamma ℓ` (`1 ≤ ℓ`). -/
private theorem gamma_le_of_forall_matching {ℓ : ℕ∞} (hℓ : 1 ≤ ℓ) {M₀ : ℕ} {b : ℕ → ℝ} {B : ℝ}
    (hbBdd : IsBoundedUnder (· ≤ ·) atTop b) (hbLim : limsup b atTop ≤ B)
    (h : ∀ M : ℕ, M₀ ≤ M → ∀ N : ℕ, 2 * M ≤ N →
      ∀ lam : VertexPair N → ℕ, (∀ e, (lam e : ℕ∞) < ℓ) →
        ∃ μ : (⊤ : SimpleGraph (Fin N)).Subgraph,
          μ.IsMatching ∧ μ.edgeSet.ncard = M ∧ criticalRatio M N lam μ ≤ b M) :
    gamma ℓ ≤ B := by
  rw [gamma_of_one_le hℓ]
  refine (limsup_le_limsup ?_ (isCoboundedUnder_le_gammaAt ℓ) hbBdd).trans hbLim
  exact eventually_atTop.mpr ⟨M₀, fun M hM ↦ gammaAt_le_of_forall_matching hℓ (h M hM)⟩

/-- With a single label (`ℓ = 1`), `gammaAt 1 M = 0` for every `M`. -/
@[simp] theorem gammaAt_one (M : ℕ) : gammaAt 1 M = 0 := by
  apply le_antisymm (gammaAt_le_of_forall_matching le_rfl fun N hN lam hlam ↦ ?_)
    (gammaAt_nonneg 1 M)
  obtain ⟨μ, hμ, hcard⟩ := exists_isMatching_card_eq hN; refine ⟨μ, hμ, hcard, ?_⟩
  have hempty : {e : VertexPair N | IsCriticalEdge lam μ e} = ∅ := by
    ext e; simp only [Set.mem_empty_iff_false, iff_false]; intro hc
    rcases (isCriticalEdge_iff lam μ e).mp hc with ⟨m, _, _, hlt⟩
    have he0 : lam e < 1 := ENat.natCast_lt_natCast.mp (show (lam e : ℕ∞) < (1 : ℕ) from hlam e)
    have hm0 : lam m < 1 := ENat.natCast_lt_natCast.mp (show (lam m : ℕ∞) < (1 : ℕ) from hlam m)
    omega
  rw [criticalRatio_apply, hempty, Set.ncard_empty, Nat.cast_zero, zero_div]
@[simp] theorem gammaPrimeAt_one (M : ℕ) : gammaPrimeAt 1 M = 0 :=
  le_antisymm ((gammaPrimeAt_le_gammaAt 1 M).trans (by rw [gammaAt_one]))
    (gammaPrimeAt_nonneg 1 M)
/-- With a single label (`ℓ = 1`), no edge is critical, so `gamma 1 = 0`. -/
theorem gamma_one : gamma 1 = 0 := by
  rw [gamma_of_one_le le_rfl, show gammaAt 1 = fun _ ↦ 0 from funext gammaAt_one, limsup_const]
/-- With a single label (`ℓ = 1`), `gammaPrime 1 = 0`. -/
theorem gammaPrime_one : gammaPrime 1 = 0 := by
  rw [gammaPrime_of_one_le le_rfl, show gammaPrimeAt 1 = fun _ ↦ 0 from funext gammaPrimeAt_one,
    limsup_const]

/-- Linear-order equivalence at `ℓ = ⊤` over bijective edge orderings on `K_N` (`2 * M ≤ N`). -/
theorem maxMinCriticalRatio_top_eq_sSup_injective {M N : ℕ} (hMN : 2 * M ≤ N) :
    maxMinCriticalRatio ⊤ M N = sSup (minCriticalRatio M N ''
      {lam : VertexPair N → ℕ | Function.Injective lam ∧ ∀ e, lam e < N.choose 2}) := by
  rw [maxMinCriticalRatio_def]
  obtain ⟨rk₀, hrk₀Inj, hrk₀Lt, _⟩ := exists_injective_rank_refinement (fun _ : VertexPair N ↦ 0)
  have hBddAll : BddAbove (minCriticalRatio M N ''
      {lam : VertexPair N → ℕ | ∀ e, (lam e : ℕ∞) < ⊤}) :=
    ⟨1 / 2, by rintro _ ⟨lam, _, rfl⟩; exact (minCriticalRatio_bounds hMN lam).2.2⟩
  have hsubSet : {lam : VertexPair N → ℕ | Function.Injective lam ∧ ∀ e, lam e < N.choose 2} ⊆
      {lam : VertexPair N → ℕ | ∀ e, (lam e : ℕ∞) < ⊤} := fun _ _ _ ↦ ENat.natCast_lt_top _
  have hBddInj := hBddAll.mono (Set.image_mono hsubSet)
  apply le_antisymm
  · refine csSup_le ⟨_, Set.mem_image_of_mem _ (fun _ ↦ ENat.natCast_lt_top _ :
      (fun _ : VertexPair N ↦ 0) ∈ {lam | ∀ e, (lam e : ℕ∞) < ⊤})⟩ ?_
    rintro _ ⟨lam, _, rfl⟩
    obtain ⟨rk, hrkInj, hrkLt, hrkMono⟩ := exists_injective_rank_refinement lam
    refine le_trans ?_ (le_csSup hBddInj ⟨rk, ⟨hrkInj, hrkLt⟩, rfl⟩)
    rw [minCriticalRatio_def, minCriticalRatio_def]
    obtain ⟨μ₀, hμ₀, hcard₀⟩ := exists_isMatching_card_eq hMN
    refine le_csInf ⟨_, μ₀, ⟨hμ₀, hcard₀⟩, rfl⟩ ?_; rintro _ ⟨μ, hμMem, rfl⟩
    refine csInf_le_of_le ⟨0, by rintro _ ⟨_, _, rfl⟩; rw [criticalRatio_apply]; positivity⟩
      ⟨μ, hμMem, rfl⟩ ?_
    rw [criticalRatio_apply, criticalRatio_apply]
    refine div_le_div_of_nonneg_right (Nat.cast_le.mpr <| Set.ncard_le_ncard
      (s := {e : VertexPair N | IsCriticalEdge lam μ e})
      (t := {e : VertexPair N | IsCriticalEdge rk μ e}) fun e he ↦ ?_) (by positivity)
    rcases (isCriticalEdge_iff lam μ e).mp he with ⟨m, hm, hw, hlt⟩
    exact (isCriticalEdge_iff rk μ e).mpr ⟨m, hm, hw, hrkMono e m hlt⟩
  · refine csSup_le ⟨_, rk₀, ⟨hrk₀Inj, hrk₀Lt⟩, rfl⟩ ?_
    rintro _ ⟨lam, hlam, rfl⟩; exact le_csSup hBddAll ⟨lam, hsubSet hlam, rfl⟩

/-! ### Infinite-Label Asymptotics `γ'(∞) = γ(∞) = 1 / 2` -/

/-- Lexicographic edge labeling on `K_{2M}` sending `s(u, v)` to `min u v * (2 * M) + max u v`. -/
def lexEdgeLabel (M : ℕ) (e : VertexPair (2 * M)) : ℕ :=
  Sym2.lift ⟨fun u v : Fin (2 * M) ↦ min u.val v.val * (2 * M) + max u.val v.val,
    fun u v ↦ by simp [min_comm, max_comm]⟩ (e : Sym2 (Fin (2 * M)))
theorem lexEdgeLabel_def (M : ℕ) :
    lexEdgeLabel M = fun e : VertexPair (2 * M) ↦
      Sym2.lift ⟨fun u v : Fin (2 * M) ↦ min u.val v.val * (2 * M) + max u.val v.val,
        fun u v ↦ by simp [min_comm, max_comm]⟩ (e : Sym2 (Fin (2 * M))) := by rfl
@[simp] theorem lexEdgeLabel_mkVertexPair (M : ℕ) {u v : Fin (2 * M)} (huv : u ≠ v) :
    lexEdgeLabel M (mkVertexPair u v huv) = min u.val v.val * (2 * M) + max u.val v.val := by
  change Sym2.lift _ (mkVertexPair u v huv : Sym2 (Fin (2 * M))) = _; rw [coe_mkVertexPair]; rfl
private theorem sum_fin_val_two_mul (M : ℕ) :
    ∑ x : Fin (2 * M), x.val = M * (2 * M - 1) := by
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ i) (2 * M), Finset.sum_range_id,
    ← Nat.choose_two_right, two_mul_choose_two]

/-- Every perfect matching `μ` of `K_{2M}` (`1 ≤ M`) produces at least `M * (M - 1)` critical
edges under `lexEdgeLabel M`. -/
theorem ncard_criticalEdges_lexEdgeLabel_ge {M : ℕ} (hM : 1 ≤ M)
    {μ : (⊤ : SimpleGraph (Fin (2 * M))).Subgraph} (hμ : μ.IsPerfectMatching) :
    M * (M - 1) ≤ {e : VertexPair (2 * M) | IsCriticalEdge (lexEdgeLabel M) μ e}.ncard := by
  classical
  let P : VertexPair (2 * M) → VertexPair (2 * M) → Prop := fun e m ↦
    (m : Sym2 (Fin (2 * M))) ∈ μ.edgeSet ∧
    (∃ w : Fin (2 * M), w ∈ (e : Sym2 (Fin (2 * M))) ∧ w ∈ (m : Sym2 (Fin (2 * M)))) ∧
    lexEdgeLabel M e < lexEdgeLabel M m
  let MF := Finset.univ.filter fun m : VertexPair (2 * M) ↦ (m : Sym2 (Fin (2 * M))) ∈ μ.edgeSet
  let CritF := Finset.univ.filter fun e : VertexPair (2 * M) ↦ IsCriticalEdge (lexEdgeLabel M) μ e
  have hMFcard : MF.card = M := by
    have hset : (MF : Set (VertexPair (2 * M))).ncard = μ.edgeSet.ncard := by
      convert ncard_vertexPair_mem_edgeSet μ using 2; ext m; simp [MF]
    rw [Set.ncard_coe_finset] at hset
    exact hset.trans (((isPerfectMatching_iff_isMatching_card μ).mp hμ).2)
  have hUpper : (∑ e : VertexPair (2 * M), (MF.filter (P e)).card) ≤ 2 * CritF.card := by
    have hsub : ∀ e : VertexPair (2 * M), e ∉ CritF → (MF.filter (P e)).card = 0 := fun e he ↦
      Finset.card_eq_zero.mpr <| Finset.filter_eq_empty_iff.mpr fun m _ hp ↦
        he (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (isCriticalEdge_iff _ _ _).mpr ⟨m, hp⟩⟩)
    rw [← Finset.sum_subset (Finset.subset_univ CritF) (fun e _ he ↦ hsub e he)]
    refine (Finset.sum_le_sum fun ⟨s, hs⟩ _ ↦ ?_).trans
      (by rw [Finset.sum_const, smul_eq_mul, mul_comm])
    induction s using Sym2.ind with | _ a b =>
      refine (Finset.card_le_card (t := {matchedEdge hμ a, matchedEdge hμ b}) fun m hm ↦ ?_).trans
        Finset.card_le_two
      rcases (Finset.mem_filter.mp hm).2 with ⟨hmE, ⟨w, hwe, hwm⟩, _⟩
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases Sym2.mem_iff.mp hwe with rfl | rfl
      · exact .inl (eq_matchedEdge_of_mem hμ w hmE hwm)
      · exact .inr (eq_matchedEdge_of_mem hμ w hmE hwm)
  let endSum : VertexPair (2 * M) → ℕ := fun m ↦ Sym2.lift
    ⟨fun x y : Fin (2 * M) ↦ x.val + y.val, fun _ _ ↦ add_comm _ _⟩ (m : Sym2 (Fin (2 * M)))
  have hendPos : ∀ m : VertexPair (2 * M), 1 ≤ endSum m := by
    rintro ⟨s, hs⟩; induction s using Sym2.ind with | _ x y =>
      have : x.val ≠ y.val := fun h ↦ hs (Sym2.mk_isDiag_iff.mpr (Fin.ext h))
      change 1 ≤ x.val + y.val; omega
  have hfibLower : ∀ m ∈ MF, endSum m - 1 ≤ (Finset.univ.filter fun e ↦ P e m).card := by
    suffices haux : ∀ x y : Fin (2 * M), x < y → (hnd : ¬ s(x, y).IsDiag) → s(x, y) ∈ μ.edgeSet →
        x.val + y.val - 1 ≤ (Finset.univ.filter fun e ↦ P e ⟨s(x, y), hnd⟩).card by
      rintro ⟨s, hs⟩ hmF; have hm : s ∈ μ.edgeSet := (Finset.mem_filter.mp hmF).2
      induction s using Sym2.ind with | _ a b =>
        have hab : a ≠ b := Sym2.mk_isDiag_iff.not.mp hs
        rcases lt_or_gt_of_ne hab with hlt | hlt
        · exact haux a b hlt hs hm
        · rw [show (⟨s(a, b), hs⟩ : VertexPair (2 * M)) =
            ⟨s(b, a), Sym2.mk_isDiag_iff.not.mpr hab.symm⟩ from Subtype.ext Sym2.eq_swap]
          simpa [endSum, add_comm] using haux b a hlt
            (Sym2.mk_isDiag_iff.not.mpr hab.symm) (Sym2.eq_swap ▸ hm)
    intro x y hxy hnd hmxy
    let m : VertexPair (2 * M) := ⟨s(x, y), hnd⟩; have hxyV : x.val < y.val := hxy
    have hlm : lexEdgeLabel M m = x.val * (2 * M) + y.val := by
      change min x.val y.val * (2 * M) + max x.val y.val = _
      rw [min_eq_left hxyV.le, max_eq_right hxyV.le]
    let g₁ : {i : Fin (2 * M) // i < x} → VertexPair (2 * M) :=
      fun i ↦ mkVertexPair i.1 y (ne_of_lt (i.2.trans hxy))
    let g₂ : {j : Fin (2 * M) // j ∈ (Finset.Iio y).erase x} → VertexPair (2 * M) :=
      fun j ↦ mkVertexPair x j.1 (Finset.ne_of_mem_erase j.2).symm
    have hg₁Inj : Function.Injective g₁ := fun ⟨i₁, hi₁⟩ ⟨i₂, _⟩ h ↦ Subtype.ext <| by
      have hv : s(i₁, y) = s(i₂, y) := (coe_mkVertexPair _ _ _).symm.trans
        ((congrArg Subtype.val h).trans (coe_mkVertexPair _ _ _))
      exact (Sym2.eq_iff.mp hv).elim And.left fun ⟨h1, _⟩ ↦ (lt_asymm (h1 ▸ hi₁) hxy).elim
    have hg₂Inj : Function.Injective g₂ := fun ⟨j₁, _⟩ ⟨j₂, hj₂⟩ h ↦ Subtype.ext <| by
      have hv : s(x, j₁) = s(x, j₂) := (coe_mkVertexPair _ _ _).symm.trans
        ((congrArg Subtype.val h).trans (coe_mkVertexPair _ _ _))
      exact (Sym2.eq_iff.mp hv).elim And.right fun ⟨h1, _⟩ ↦
        (Finset.ne_of_mem_erase hj₂ h1.symm).elim
    have hdisjG : Disjoint (Set.range g₁) (Set.range g₂) := Set.disjoint_left.mpr <| by
      rintro _ ⟨⟨i, _⟩, rfl⟩ ⟨⟨j, hj⟩, heq⟩
      have hv : s(x, j) = s(i, y) := (coe_mkVertexPair _ _ _).symm.trans
        ((congrArg Subtype.val heq).trans (coe_mkVertexPair _ _ _))
      have hjy : j < y := Finset.mem_Iio.mp (Finset.mem_of_mem_erase hj)
      exact (Sym2.eq_iff.mp hv).elim (fun ⟨_, h2⟩ ↦ ne_of_lt hjy h2)
        (fun ⟨h1, _⟩ ↦ ne_of_lt hxy h1)
    have hsubP : Set.range g₁ ∪ Set.range g₂ ⊆ {e | P e m} := by
      rintro e (⟨⟨i, hi⟩, rfl⟩ | ⟨⟨j, hj⟩, rfl⟩)
      · have hltV : i.val < x.val := hi; have hiyV : i.val < y.val := hltV.trans hxyV
        refine ⟨hmxy, ⟨y, by simp [g₁], Sym2.mem_mk_right _ _⟩, ?_⟩
        rw [lexEdgeLabel_mkVertexPair, hlm, min_eq_left hiyV.le, max_eq_right hiyV.le]
        have := Nat.mul_lt_mul_of_pos_right hltV (by omega : 0 < 2 * M); omega
      · have hjne : j ≠ x := Finset.ne_of_mem_erase hj
        have hjyV : j.val < y.val := (Finset.mem_Iio.mp (Finset.mem_of_mem_erase hj) : j < y)
        refine ⟨hmxy, ⟨x, by simp [g₂], Sym2.mem_mk_left _ _⟩, ?_⟩
        rw [lexEdgeLabel_mkVertexPair, hlm]
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hjne) with hlt | hgt
        · rw [min_eq_right hlt.le, max_eq_left hlt.le]
          have h1 := Nat.mul_le_mul_right (2 * M) hlt; have h2 := x.isLt; nlinarith
        · rw [min_eq_left hgt.le, max_eq_right hgt.le]; omega
    have hnc := Set.ncard_le_ncard hsubP
    rw [Set.ncard_union_eq hdisjG (Set.toFinite _) (Set.toFinite _),
      Set.ncard_range_of_injective hg₁Inj, Set.ncard_range_of_injective hg₂Inj] at hnc
    have hc1 : Nat.card {i : Fin (2 * M) // i < x} = x.val := by
      rw [Nat.card_eq_fintype_card, ← Fin.card_Iio x, ← Fintype.card_coe]
      exact Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦ Finset.mem_Iio.symm)
    have hc2 : Nat.card {j : Fin (2 * M) // j ∈ (Finset.Iio y).erase x} = y.val - 1 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_coe,
        Finset.card_erase_of_mem (Finset.mem_Iio.mpr hxy), Fin.card_Iio]
    have hcP : {e : VertexPair (2 * M) | P e m}.ncard =
        (Finset.univ.filter fun e ↦ P e m).card := by
      rw [← Set.ncard_coe_finset]; congr 1; ext e; simp
    rw [hc1, hc2, hcP] at hnc; dsimp only [m] at hnc; omega
  have hEndTotal : ∑ m ∈ MF, endSum m = M * (2 * M - 1) := by
    rw [← sum_fin_val_two_mul M]; symm
    rw [← Finset.sum_fiberwise_of_maps_to (g := matchedEdge hμ) (t := MF) (fun x _ ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, matchedEdge_mem_edgeSet hμ x⟩)]
    refine Finset.sum_congr rfl fun ⟨s, hs⟩ hmF ↦ ?_
    have hm : s ∈ μ.edgeSet := (Finset.mem_filter.mp hmF).2
    induction s using Sym2.ind with | _ a b =>
      have hab : a ≠ b := Sym2.mk_isDiag_iff.not.mp hs
      have hfibEq : (Finset.univ.filter fun x : Fin (2 * M) ↦
          matchedEdge hμ x = ⟨s(a, b), hs⟩) = {a, b} := by
        ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        refine ⟨fun hx ↦ ?_, ?_⟩
        · have hmem : x ∈ (matchedEdge hμ x : Sym2 (Fin (2 * M))) := by simp
          rw [hx] at hmem; exact Sym2.mem_iff.mp hmem
        · rintro (rfl | rfl)
          · exact (eq_matchedEdge_of_mem hμ x (m := ⟨s(x, b), hs⟩) hm (Sym2.mem_mk_left _ _)).symm
          · exact (eq_matchedEdge_of_mem hμ x (m := ⟨s(a, x), hs⟩) hm
              (Sym2.mem_mk_right _ _)).symm
      rw [hfibEq, Finset.sum_pair hab]; rfl
  have hSwap : (∑ m ∈ MF, (Finset.univ.filter fun e ↦ P e m).card) =
      ∑ e : VertexPair (2 * M), (MF.filter (P e)).card := by
    simp_rw [Finset.card_filter]; exact Finset.sum_comm
  have hLower : 2 * M * (M - 1) ≤ ∑ m ∈ MF, (Finset.univ.filter fun e ↦ P e m).card := by
    have hsum1 := Finset.sum_le_sum hfibLower
    have hsum2 : (∑ m ∈ MF, (endSum m - 1)) + MF.card = ∑ m ∈ MF, endSum m := by
      rw [Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun m _ ↦ Nat.sub_add_cancel (hendPos m)
    rw [hMFcard, hEndTotal] at hsum2; obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hM
    have h3 : (k + 1) * (2 * (k + 1) - 1) - (k + 1) = 2 * (k + 1) * (k + 1 - 1) := by
      rw [show 2 * (k + 1) - 1 = 2 * k + 1 by omega, show k + 1 - 1 = k by omega]; ring_nf; omega
    omega
  rw [show {e : VertexPair (2 * M) | IsCriticalEdge (lexEdgeLabel M) μ e}.ncard = CritF.card by
    rw [← Set.ncard_coe_finset]; congr 1; ext e; simp [CritF]]
  have hdiv : 2 * (M * (M - 1)) ≤ 2 * CritF.card := by linarith
  omega

/-- Exact finite-`M` formula `gammaPrimeAt ⊤ M = (M - 1) / (2 * M - 1)` for `1 ≤ M`. -/
theorem gammaPrimeAt_top_eq {M : ℕ} (hM : 1 ≤ M) :
    gammaPrimeAt ⊤ M = ((M : ℝ) - 1) / (2 * (M : ℝ) - 1) := by
  apply le_antisymm ((gammaPrimeAt_le_gammaAt ⊤ M).trans (gammaAt_le_of_one_le ⊤ hM))
  rw [gammaPrimeAt_def]
  have hle : ((M : ℝ) - 1) / (2 * (M : ℝ) - 1) ≤
      minCriticalRatioPrime (2 * M) (lexEdgeLabel M) := by
    rw [minCriticalRatioPrime_def]
    obtain ⟨μ₀, hμ₀, hcard₀⟩ := exists_isMatching_card_eq (le_rfl : 2 * M ≤ 2 * M)
    refine le_csInf ⟨_, μ₀, (isPerfectMatching_iff_isMatching_card μ₀).mpr ⟨hμ₀, hcard₀⟩, rfl⟩ ?_
    rintro _ ⟨μ, hμ, rfl⟩; rw [criticalRatioPrime_apply, two_mul_choose_two]
    have hge : ((M * (M - 1) : ℕ) : ℝ) ≤
        ({e : VertexPair (2 * M) | IsCriticalEdge (lexEdgeLabel M) μ e}.ncard : ℝ) := by
      exact_mod_cast ncard_criticalEdges_lexEdgeLabel_ge hM hμ
    have hMpos : (0 : ℝ) < (M : ℝ) := by positivity
    have h2Mpos : (0 : ℝ) < 2 * (M : ℝ) - 1 := by
      linarith [show (1 : ℝ) ≤ (M : ℝ) by exact_mod_cast hM]
    rw [← show ((M * (M - 1) : ℕ) : ℝ) / ((M * (2 * M - 1) : ℕ) : ℝ) =
        ((M : ℝ) - 1) / (2 * (M : ℝ) - 1) by
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hM, Nat.cast_sub (by omega : 1 ≤ 2 * M)]
      push_cast; field_simp]
    gcongr
  refine hle.trans (le_csSup ⟨1 / 2, ?_⟩ ⟨lexEdgeLabel M, fun _ ↦ ENat.natCast_lt_top _, rfl⟩)
  rintro _ ⟨lam, _, rfl⟩
  rw [minCriticalRatioPrime_two_mul_eq]; exact (minCriticalRatio_bounds le_rfl lam).2.2

/-- Exact finite-`M` formula `gammaAt ⊤ M = (M - 1) / (2 * M - 1)` for `1 ≤ M`. -/
theorem gammaAt_top_eq {M : ℕ} (hM : 1 ≤ M) :
    gammaAt ⊤ M = ((M : ℝ) - 1) / (2 * (M : ℝ) - 1) :=
  le_antisymm (gammaAt_le_of_one_le ⊤ hM)
    ((gammaPrimeAt_top_eq hM).symm.trans_le (gammaPrimeAt_le_gammaAt ⊤ M))
private theorem tendsto_sub_one_div_two_mul_sub_one :
    Tendsto (fun M : ℕ ↦ ((M : ℝ) - 1) / (2 * (M : ℝ) - 1)) atTop (nhds (1 / 2)) := by
  have hlin : Tendsto (fun M : ℕ ↦ 2 * (M : ℝ) - 1) atTop atTop :=
    (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 2)).atTop_add
      tendsto_const_nhds
  have hinv : Tendsto (fun M : ℕ ↦ 1 / 2 - (1 / 2 : ℝ) * (2 * (M : ℝ) - 1)⁻¹) atTop
      (nhds (1 / 2 - (1 / 2 : ℝ) * 0)) :=
    tendsto_const_nhds.sub (tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp hlin))
  rw [mul_zero, sub_zero] at hinv
  refine hinv.congr' (eventually_atTop.mpr ⟨1, fun M hM ↦ ?_⟩)
  have hne : 2 * (M : ℝ) - 1 ≠ 0 := by linarith [show (1 : ℝ) ≤ (M : ℝ) by exact_mod_cast hM]
  field_simp; ring
/-- `gammaPrimeAt ⊤ M` converges to `1 / 2` as `M → ∞`. -/
theorem tendsto_gammaPrimeAt_top : Tendsto (gammaPrimeAt ⊤) atTop (nhds (1 / 2)) :=
  tendsto_sub_one_div_two_mul_sub_one.congr'
    (eventually_atTop.mpr ⟨1, fun _ hM ↦ (gammaPrimeAt_top_eq hM).symm⟩)
/-- `gammaAt ⊤ M` converges to `1 / 2` as `M → ∞`. -/
theorem tendsto_gammaAt_top : Tendsto (gammaAt ⊤) atTop (nhds (1 / 2)) :=
  tendsto_sub_one_div_two_mul_sub_one.congr'
    (eventually_atTop.mpr ⟨1, fun _ hM ↦ (gammaAt_top_eq hM).symm⟩)
/-- With unboundedly many labels (`ℓ = ⊤`), `gammaPrime ⊤ = 1 / 2`. -/
theorem prop_linfty_gammaPrime : gammaPrime ⊤ = 1 / 2 := by
  rw [gammaPrime_of_one_le le_top]; exact tendsto_gammaPrimeAt_top.limsup_eq
/-- With unboundedly many labels (`ℓ = ⊤`), `gamma ⊤ = 1 / 2`. -/
theorem prop_linfty_gamma : gamma ⊤ = 1 / 2 := by
  rw [gamma_of_one_le le_top]; exact tendsto_gammaAt_top.limsup_eq

/-! ### Weighted Label-Class Partition Bound -/

/-- Conditional quadratic optimization bound: for positive weights `k : Fin ℓ → ℝ` with sum
`S = ∑ t, k t > 0` and real variables `x : Fin ℓ → ℝ` summing to `M`,
`∑_{i < j} 2 x_i x_j + ∑_t (1 - 1 / k_t) x_t^2 ≤ (1 - 1 / S) M^2`. -/
theorem quadratic_weights_bound {ℓ : ℕ} {k x : Fin ℓ → ℝ} {M : ℝ}
    (hk : ∀ t : Fin ℓ, 0 < k t) (hS : 0 < ∑ t : Fin ℓ, k t) (hx : ∑ t : Fin ℓ, x t = M) :
    ∑ i : Fin ℓ, ∑ j ∈ Finset.univ.filter (fun j ↦ i < j), 2 * x i * x j +
      ∑ t : Fin ℓ, (1 - 1 / k t) * (x t) ^ 2 ≤ (1 - 1 / (∑ t : Fin ℓ, k t)) * M ^ 2 := by
  classical
  set S : ℝ := ∑ t : Fin ℓ, k t; have hSne : S ≠ 0 := ne_of_gt hS
  have hsq : ∑ i : Fin ℓ, ∑ j ∈ Finset.univ.filter (fun j ↦ i < j), 2 * x i * x j +
      ∑ t : Fin ℓ, (x t) ^ 2 = M ^ 2 := by
    have hpt : ∀ i j : Fin ℓ, x i * x j = (if i < j then x i * x j else 0) +
        (if j < i then x i * x j else 0) + (if i = j then x i * x j else 0) := fun i j ↦ by
      rcases lt_trichotomy i j with h | rfl | h
      · simp [h, lt_asymm h, ne_of_lt h]
      · simp
      · simp [h, lt_asymm h, ne_of_gt h]
    have hexp : M ^ 2 = ∑ i : Fin ℓ, ∑ j : Fin ℓ, ((if i < j then x i * x j else 0) +
        (if j < i then x i * x j else 0) + (if i = j then x i * x j else 0)) := by
      rw [← hx, sq, Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ hpt i j
    simp_rw [Finset.sum_add_distrib] at hexp
    have hsymm : (∑ i : Fin ℓ, ∑ j : Fin ℓ, if j < i then x i * x j else 0) =
        ∑ i : Fin ℓ, ∑ j : Fin ℓ, if i < j then x i * x j else 0 := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring
    have hdiag : (∑ i : Fin ℓ, ∑ j : Fin ℓ, if i = j then x i * x j else 0) =
        ∑ t : Fin ℓ, (x t) ^ 2 :=
      Finset.sum_congr rfl fun i _ ↦ by rw [Finset.sum_ite_eq]; simp [sq]
    have hltSum : (∑ i : Fin ℓ, ∑ j ∈ Finset.univ.filter (fun j ↦ i < j), 2 * x i * x j) =
        2 * ∑ i : Fin ℓ, ∑ j : Fin ℓ, if i < j then x i * x j else 0 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_filter, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring
    linarith
  have hcs : M ^ 2 / S ≤ ∑ t : Fin ℓ, (x t) ^ 2 / k t := by
    have hnn : 0 ≤ ∑ t : Fin ℓ, k t * (x t / k t - M / S) ^ 2 :=
      Finset.sum_nonneg fun t _ ↦ mul_nonneg (le_of_lt (hk t)) (sq_nonneg _)
    have hexp : ∑ t : Fin ℓ, k t * (x t / k t - M / S) ^ 2 =
        (∑ t : Fin ℓ, (x t) ^ 2 / k t) - M ^ 2 / S := by
      have hterm : ∀ t : Fin ℓ, k t * (x t / k t - M / S) ^ 2 =
          (x t) ^ 2 / k t - (2 * M / S) * x t + (M / S) ^ 2 * k t := fun t ↦ by
        have hkt : k t ≠ 0 := ne_of_gt (hk t); field_simp; ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hx]
      change (∑ t : Fin ℓ, (x t) ^ 2 / k t) - 2 * M / S * M + (M / S) ^ 2 * S = _
      field_simp; ring
    linarith
  have hlhs : ∑ i : Fin ℓ, ∑ j ∈ Finset.univ.filter (fun j ↦ i < j), 2 * x i * x j +
      ∑ t : Fin ℓ, (1 - 1 / k t) * (x t) ^ 2 = M ^ 2 - ∑ t : Fin ℓ, (x t) ^ 2 / k t := by
    simp_rw [show ∀ t : Fin ℓ, (1 - 1 / k t) * (x t) ^ 2 = (x t) ^ 2 - (x t) ^ 2 / k t from
      fun _ ↦ by ring, Finset.sum_sub_distrib]; linarith
  linarith [show (1 - 1 / S) * M ^ 2 = M ^ 2 - M ^ 2 / S by ring]

/-- Matching edges of `μ` having label `t` under `lam`. -/
def labelEdges {N : ℕ} (lam : VertexPair N → ℕ)
    (μ : (⊤ : SimpleGraph (Fin N)).Subgraph) (t : ℕ) : Set (VertexPair N) :=
  {m : VertexPair N | (m : Sym2 (Fin N)) ∈ μ.edgeSet ∧ lam m = t}
@[simp] theorem mem_labelEdges_iff {N : ℕ} (lam : VertexPair N → ℕ)
    (μ : (⊤ : SimpleGraph (Fin N)).Subgraph) (t : ℕ) (m : VertexPair N) :
    m ∈ labelEdges lam μ t ↔ (m : Sym2 (Fin N)) ∈ μ.edgeSet ∧ lam m = t := by rfl
/-- Number of matching edges of `μ` having label `t` under `lam`. -/
noncomputable def labelEdgeCount {N : ℕ} (lam : VertexPair N → ℕ)
    (μ : (⊤ : SimpleGraph (Fin N)).Subgraph) (t : ℕ) : ℕ := (labelEdges lam μ t).ncard
theorem labelEdgeCount_def {N : ℕ} (lam : VertexPair N → ℕ)
    (μ : (⊤ : SimpleGraph (Fin N)).Subgraph) :
    labelEdgeCount lam μ = fun t ↦ (labelEdges lam μ t).ncard := by rfl
@[simp] theorem labelEdgeCount_apply {N : ℕ} (lam : VertexPair N → ℕ)
    (μ : (⊤ : SimpleGraph (Fin N)).Subgraph) (t : ℕ) :
    labelEdgeCount lam μ t = (labelEdges lam μ t).ncard := by rfl
/-- Covered vertices `X_t` of `μ` belonging to a matching edge of label `t`. -/
def labelVerts {N : ℕ} (lam : VertexPair N → ℕ)
    (μ : (⊤ : SimpleGraph (Fin N)).Subgraph) (t : ℕ) : Set (Fin N) :=
  {v ∈ μ.verts | ∃ m : VertexPair N,
    (m : Sym2 (Fin N)) ∈ μ.edgeSet ∧ v ∈ (m : Sym2 (Fin N)) ∧ lam m = t}
theorem mem_labelVerts_def {N : ℕ} (lam : VertexPair N → ℕ)
    (μ : (⊤ : SimpleGraph (Fin N)).Subgraph) (t : ℕ) (v : Fin N) :
    v ∈ labelVerts lam μ t ↔ v ∈ μ.verts ∧ ∃ m : VertexPair N,
      (m : Sym2 (Fin N)) ∈ μ.edgeSet ∧ v ∈ (m : Sym2 (Fin N)) ∧ lam m = t := by rfl
/-- Critical edges with one endpoint in `A` and the other in `B`. -/
def criticalEdgesBetween {N : ℕ} (lam : VertexPair N → ℕ)
    (μ : (⊤ : SimpleGraph (Fin N)).Subgraph) (A B : Set (Fin N)) : Set (VertexPair N) :=
  {e : VertexPair N | IsCriticalEdge lam μ e ∧ ∃ u ∈ A, ∃ v ∈ B, (e : Sym2 (Fin N)) = s(u, v)}
@[simp] theorem mem_criticalEdgesBetween_iff {N : ℕ} (lam : VertexPair N → ℕ)
    (μ : (⊤ : SimpleGraph (Fin N)).Subgraph) (A B : Set (Fin N)) (e : VertexPair N) :
    e ∈ criticalEdgesBetween lam μ A B ↔
      IsCriticalEdge lam μ e ∧ ∃ u ∈ A, ∃ v ∈ B, (e : Sym2 (Fin N)) = s(u, v) := by rfl
/-- Critical edges with both endpoints in `A`. -/
def criticalEdgesWithin {N : ℕ} (lam : VertexPair N → ℕ)
    (μ : (⊤ : SimpleGraph (Fin N)).Subgraph) (A : Set (Fin N)) : Set (VertexPair N) :=
  {e : VertexPair N | IsCriticalEdge lam μ e ∧ ∀ v ∈ (e : Sym2 (Fin N)), v ∈ A}
@[simp] theorem mem_criticalEdgesWithin_iff {N : ℕ} (lam : VertexPair N → ℕ)
    (μ : (⊤ : SimpleGraph (Fin N)).Subgraph) (A : Set (Fin N)) (e : VertexPair N) :
    e ∈ criticalEdgesWithin lam μ A ↔
      IsCriticalEdge lam μ e ∧ ∀ v ∈ (e : Sym2 (Fin N)), v ∈ A := by rfl

theorem mem_labelVerts_iff {N : ℕ} (lam : VertexPair N → ℕ)
    {μ : (⊤ : SimpleGraph (Fin N)).Subgraph} (hμ : μ.IsMatching) {t : ℕ} {v : Fin N} :
    v ∈ labelVerts lam μ t ↔ ∃ hv : v ∈ μ.verts, lam (matchedPairEdge hμ hv) = t := by
  rw [mem_labelVerts_def]; exact
    ⟨fun ⟨hv, m, hm, hvm, ht⟩ ↦ ⟨hv, eq_matchedPairEdge_of_mem hμ hv hm hvm ▸ ht⟩,
      fun ⟨hv, ht⟩ ↦ ⟨hv, matchedPairEdge hμ hv, matchedPairEdge_mem_edgeSet hμ hv, by simp, ht⟩⟩
/-- Inside `labelVerts lam μ t`, an edge is critical if and only if its label is `< t`. -/
theorem mem_criticalEdgesWithin_labelVerts_iff {N : ℕ} (lam : VertexPair N → ℕ)
    {μ : (⊤ : SimpleGraph (Fin N)).Subgraph} (hμ : μ.IsMatching) {t : ℕ} {e : VertexPair N} :
    e ∈ criticalEdgesWithin lam μ (labelVerts lam μ t) ↔
      lam e < t ∧ ∀ v ∈ (e : Sym2 (Fin N)), v ∈ labelVerts lam μ t := by
  rw [mem_criticalEdgesWithin_iff]
  refine ⟨fun ⟨hc, hall⟩ ↦ ⟨?_, hall⟩, fun ⟨hlt, hall⟩ ↦ ⟨?_, hall⟩⟩
  · rcases (isCriticalEdge_iff lam μ e).mp hc with ⟨m, hm, ⟨v, hve, hvm⟩, hlt⟩
    rcases (mem_labelVerts_iff lam hμ).mp (hall v hve) with ⟨hvM, ht⟩
    rwa [eq_matchedPairEdge_of_mem hμ hvM hm hvm, ht] at hlt
  · rcases e with ⟨s, hs⟩; induction s using Sym2.ind with | _ u v =>
      rcases (mem_labelVerts_iff lam hμ).mp (hall u (Sym2.mem_mk_left _ _)) with ⟨huM, ht⟩
      exact (isCriticalEdge_iff lam μ ⟨s(u, v), hs⟩).mpr ⟨matchedPairEdge hμ huM,
        matchedPairEdge_mem_edgeSet hμ huM, ⟨u, Sym2.mem_mk_left _ _, by simp⟩, ht.symm ▸ hlt⟩
theorem disjoint_labelVerts {N : ℕ} (lam : VertexPair N → ℕ)
    {μ : (⊤ : SimpleGraph (Fin N)).Subgraph} (hμ : μ.IsMatching) {i j : ℕ} (hij : i ≠ j) :
    Disjoint (labelVerts lam μ i) (labelVerts lam μ j) :=
  Set.disjoint_left.mpr fun _ hvi hvj ↦ hij
    (((mem_labelVerts_iff lam hμ).mp hvi).2.symm.trans ((mem_labelVerts_iff lam hμ).mp hvj).2)

/-- For any matching `μ`, `(labelVerts lam μ t).ncard = 2 * labelEdgeCount lam μ t`. -/
theorem ncard_labelVerts {N : ℕ} (lam : VertexPair N → ℕ)
    {μ : (⊤ : SimpleGraph (Fin N)).Subgraph} (hμ : μ.IsMatching) (t : ℕ) :
    (labelVerts lam μ t).ncard = 2 * labelEdgeCount lam μ t := by
  classical
  rw [Set.ncard_eq_toFinset_card', labelEdgeCount_apply, Set.ncard_eq_toFinset_card']
  have hvM : ∀ {u : Fin N}, u ∈ labelVerts lam μ t → u ∈ μ.verts :=
    fun h ↦ ((mem_labelVerts_iff lam hμ).mp h).1
  let φ : labelVerts lam μ t → labelEdges lam μ t := fun v ↦
    ⟨matchedPairEdge hμ (hvM v.2), (mem_labelEdges_iff lam μ t _).mpr
      ⟨matchedPairEdge_mem_edgeSet hμ (hvM v.2), ((mem_labelVerts_iff lam hμ).mp v.2).2⟩⟩
  have hsum := Finset.card_eq_sum_card_fiberwise (f := φ)
    (s := (Finset.univ : Finset (labelVerts lam μ t))) (t := Finset.univ)
    (fun _ _ ↦ Finset.mem_univ _)
  have hfib : ∀ m : labelEdges lam μ t,
      (Finset.univ.filter fun v : labelVerts lam μ t ↦ φ v = m).card = 2 := by
    rintro ⟨⟨s, hs⟩, hmL⟩; rcases (mem_labelEdges_iff lam μ t _).mp hmL with ⟨hm, hlt⟩
    induction s using Sym2.ind with | _ a b =>
      have hab : a ≠ b := Sym2.mk_isDiag_iff.not.mp hs
      have haV : a ∈ labelVerts lam μ t := ⟨μ.mem_verts_of_mem_edge hm (Sym2.mem_mk_left _ _),
        ⟨s(a, b), hs⟩, hm, Sym2.mem_mk_left _ _, hlt⟩
      have hbV : b ∈ labelVerts lam μ t := ⟨μ.mem_verts_of_mem_edge hm (Sym2.mem_mk_right _ _),
        ⟨s(a, b), hs⟩, hm, Sym2.mem_mk_right _ _, hlt⟩
      have hset : (Finset.univ.filter fun v : labelVerts lam μ t ↦
          φ v = ⟨⟨s(a, b), hs⟩, hmL⟩) = {⟨a, haV⟩, ⟨b, hbV⟩} := by
        ext ⟨w, hw⟩; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff, φ]
        refine ⟨fun h ↦ ?_, ?_⟩
        · have hmem : w ∈ (matchedPairEdge hμ (hvM hw) : Sym2 (Fin N)) := by simp
          rw [h] at hmem; exact Sym2.mem_iff.mp hmem
        · rintro (rfl | rfl)
          · exact congrArg Subtype.val ((eq_matchedPairEdge_of_mem hμ (hvM haV)
              (m := ⟨s(w, b), hs⟩) hm (Sym2.mem_mk_left _ _)).symm)
          · exact congrArg Subtype.val ((eq_matchedPairEdge_of_mem hμ (hvM hbV)
              (m := ⟨s(a, w), hs⟩) hm (Sym2.mem_mk_right _ _)).symm)
      rw [hset, Finset.card_pair fun h ↦ hab (congrArg Subtype.val h)]
  have hcard : Fintype.card (labelVerts lam μ t) = 2 * Fintype.card (labelEdges lam μ t) := by
    simpa [Finset.card_univ, hfib, mul_comm] using hsum
  simpa only [Set.toFinset_card] using hcard

/-- Under an `ℓ`-labeling (`∀ e, lam e < ℓ`), `labelEdgeCount` sums to `μ.edgeSet.ncard`. -/
theorem sum_labelEdgeCount {ℓ N : ℕ} {lam : VertexPair N → ℕ} (hlam : ∀ e, lam e < ℓ)
    (μ : (⊤ : SimpleGraph (Fin N)).Subgraph) :
    ∑ t : Fin ℓ, labelEdgeCount lam μ t.val = μ.edgeSet.ncard := by
  classical
  let Mset : Finset (VertexPair N) := Finset.univ.filter fun m ↦ (m : Sym2 (Fin N)) ∈ μ.edgeSet
  have hMcard : Mset.card = μ.edgeSet.ncard := by
    rw [← Set.ncard_coe_finset, ← ncard_vertexPair_mem_edgeSet μ]; congr 1; ext m; simp [Mset]
  rw [← hMcard, Finset.card_eq_sum_card_fiberwise
    (f := fun m : VertexPair N ↦ (⟨lam m, hlam m⟩ : Fin ℓ)) (t := Finset.univ)
    fun _ _ ↦ Finset.mem_univ _]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [labelEdgeCount_apply, Set.ncard_eq_toFinset_card']
  congr 1; ext m; simp [Mset, Set.mem_toFinset, Fin.ext_iff]

/-- If no `μ`-pair between `i ≠ j` has both edges critical, at most `2 x_i x_j` are critical. -/
theorem ncard_criticalEdgesBetween_le_of_no_critical_pair {N : ℕ} (lam : VertexPair N → ℕ)
    {μ : (⊤ : SimpleGraph (Fin N)).Subgraph} (hμ : μ.IsMatching) {i j : ℕ} (hij : i ≠ j)
    (hnoPair : ∀ e : VertexPair N,
      (∃ u ∈ labelVerts lam μ i, ∃ v ∈ labelVerts lam μ j, (e : Sym2 (Fin N)) = s(u, v)) →
      ¬ (IsCriticalEdge lam μ e ∧ IsCriticalEdge lam μ (matchingPair hμ e))) :
    (criticalEdgesBetween lam μ (labelVerts lam μ i) (labelVerts lam μ j)).ncard ≤
      2 * labelEdgeCount lam μ i * labelEdgeCount lam μ j := by
  let A := labelVerts lam μ i; let B := labelVerts lam μ j
  have hdisjAB : Disjoint A B := disjoint_labelVerts lam hμ hij
  let T := {e : VertexPair N | ∃ u ∈ A, ∃ v ∈ B, (e : Sym2 (Fin N)) = s(u, v)}
  have hTcard : T.ncard = A.ncard * B.ncard := by
    rw [← Set.ncard_prod]; symm
    refine Set.ncard_congr (fun p hp ↦ mkVertexPair p.1 p.2 (hdisjAB.ne_of_mem hp.1 hp.2))
      (fun p hp ↦ ⟨p.1, hp.1, p.2, hp.2, coe_mkVertexPair _ _ _⟩) (fun p₁ p₂ hp₁ hp₂ h ↦ ?_)
      (fun e ⟨u, hu, v, hv, he⟩ ↦ ⟨(u, v), ⟨hu, hv⟩,
        Subtype.ext ((coe_mkVertexPair _ _ _).trans he.symm)⟩)
    have hval := (coe_mkVertexPair _ _ _).symm.trans
      ((congrArg Subtype.val h).trans (coe_mkVertexPair _ _ _))
    exact (Sym2.eq_iff.mp hval).elim (fun ⟨h1, h2⟩ ↦ Prod.ext h1 h2)
      (fun ⟨h1, _⟩ ↦ (hdisjAB.ne_of_mem hp₁.1 (h1 ▸ hp₂.2) rfl).elim)
  have hsub : criticalEdgesBetween lam μ A B ⊆ T :=
    fun _ h ↦ ((mem_criticalEdgesBetween_iff _ _ _ _ _).mp h).2
  have hmapVert : ∀ {t : ℕ} {u : Fin N}, u ∈ labelVerts lam μ t →
      matchedInvolution hμ u ∈ labelVerts lam μ t := fun {t u} hu ↦ by
    rcases (mem_labelVerts_iff lam hμ).mp hu with ⟨huM, ht⟩; rw [matchedInvolution_of_mem hμ huM]
    exact (mem_labelVerts_iff lam hμ).mpr ⟨matchedNeighbor_mem_verts hμ huM, by simp [ht]⟩
  have h2le : 2 * (criticalEdgesBetween lam μ A B).ncard ≤ T.ncard :=
    two_mul_ncard_le_of_involution hsub (matchingPair hμ)
      (fun e ⟨u, hu, v, hv, he⟩ ↦ ⟨⟨matchedInvolution hμ u, hmapVert hu, matchedInvolution hμ v,
        hmapVert hv, by rw [coe_matchingPair, he, Sym2.map_mk]⟩, matchingPair_involutive hμ e⟩)
      (fun e he hp ↦ hnoPair e ((mem_criticalEdgesBetween_iff _ _ _ _ _).mp he).2
        ⟨((mem_criticalEdgesBetween_iff _ _ _ _ _).mp he).1,
         ((mem_criticalEdgesBetween_iff _ _ _ _ _).mp hp).1⟩)
  rw [hTcard, ncard_labelVerts lam hμ i, ncard_labelVerts lam hμ j] at h2le
  rw [show 2 * labelEdgeCount lam μ i * (2 * labelEdgeCount lam μ j) =
    2 * (2 * labelEdgeCount lam μ i * labelEdgeCount lam μ j) by ring] at h2le
  exact Nat.le_of_mul_le_mul_left h2le (by omega : 0 < 2)

private theorem ncard_biUnion_finset_le {ι α : Type*} (s : Finset ι) (t : ι → Set α) :
    (⋃ i ∈ s, t i).ncard ≤ ∑ i ∈ s, (t i).ncard := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    exact (Set.ncard_union_le _ _).trans (Nat.add_le_add_left ih _)

/-- Weighted label-partition critical-edge bound across `X_t = labelVerts lam μ t`. -/
theorem lem_weights {ℓ M N : ℕ} (hℓ : 1 ≤ ℓ) {lam : VertexPair N → ℕ}
    (hlam : ∀ e : VertexPair N, lam e < ℓ) {μ : (⊤ : SimpleGraph (Fin N)).Subgraph}
    (hμ : μ.IsMatching) (hcard : μ.edgeSet.ncard = M) (k : Fin ℓ → ℕ)
    (hk : ∀ t : Fin ℓ, 1 ≤ k t) (C : ℝ)
    (hnoOut : ∀ e : VertexPair N, ¬ IsOutwardCriticalEdge lam μ e)
    (hbetween : ∀ i j : Fin ℓ, i < j →
      (criticalEdgesBetween lam μ (labelVerts lam μ i.val) (labelVerts lam μ j.val)).ncard ≤
        2 * labelEdgeCount lam μ i.val * labelEdgeCount lam μ j.val)
    (hwithin : ∀ t : Fin ℓ,
      ((criticalEdgesWithin lam μ (labelVerts lam μ t.val)).ncard : ℝ) ≤
        (1 - 1 / (k t : ℝ)) * (labelEdgeCount lam μ t.val : ℝ) ^ 2 +
          C * (labelEdgeCount lam μ t.val : ℝ)) :
    ({e : VertexPair N | IsCriticalEdge lam μ e}.ncard : ℝ) ≤
      (1 / 2 - 1 / (2 * ((∑ t : Fin ℓ, k t : ℕ) : ℝ))) * (((2 * M).choose 2 : ℕ) : ℝ) +
        (C + 1) * (M : ℝ) := by
  classical
  let Crit := {e : VertexPair N | IsCriticalEdge lam μ e}
  have hcover : Crit ⊆
      (⋃ i ∈ (Finset.univ : Finset (Fin ℓ)), ⋃ j ∈ Finset.univ.filter (fun j : Fin ℓ ↦ i < j),
        criticalEdgesBetween lam μ (labelVerts lam μ i.val) (labelVerts lam μ j.val)) ∪
      (⋃ t ∈ (Finset.univ : Finset (Fin ℓ)),
        criticalEdgesWithin lam μ (labelVerts lam μ t.val)) := by
    intro ⟨s, hs⟩ hc
    have hall : ∀ v ∈ s, v ∈ μ.verts := fun v hv ↦ by
      by_contra hnot; exact hnoOut ⟨s, hs⟩
        ((isOutwardCriticalEdge_iff lam μ ⟨s, hs⟩).mpr ⟨hc, fun h ↦ hnot (h v hv)⟩)
    induction s using Sym2.ind with | _ u v =>
      have huM := hall u (Sym2.mem_mk_left _ _); have hvM := hall v (Sym2.mem_mk_right _ _)
      let ti : Fin ℓ := ⟨lam (matchedPairEdge hμ huM), hlam _⟩
      let tj : Fin ℓ := ⟨lam (matchedPairEdge hμ hvM), hlam _⟩
      have huT : u ∈ labelVerts lam μ ti.val := (mem_labelVerts_iff lam hμ).mpr ⟨huM, rfl⟩
      have hvT : v ∈ labelVerts lam μ tj.val := (mem_labelVerts_iff lam hμ).mpr ⟨hvM, rfl⟩
      rcases lt_trichotomy ti tj with hlt | heq | hgt
      · exact .inl (Set.mem_iUnion₂.mpr ⟨ti, Finset.mem_univ _, Set.mem_iUnion₂.mpr
          ⟨tj, by simp [hlt], (mem_criticalEdgesBetween_iff _ _ _ _ _).mpr
            ⟨hc, u, huT, v, hvT, rfl⟩⟩⟩)
      · refine .inr (Set.mem_iUnion₂.mpr ⟨ti, Finset.mem_univ _,
          (mem_criticalEdgesWithin_iff _ _ _ _).mpr ⟨hc, fun w hw ↦ ?_⟩⟩)
        rcases Sym2.mem_iff.mp hw with rfl | rfl
        · exact huT
        · simpa [← heq] using hvT
      · exact .inl (Set.mem_iUnion₂.mpr ⟨tj, Finset.mem_univ _, Set.mem_iUnion₂.mpr
          ⟨ti, by simp [hgt], (mem_criticalEdgesBetween_iff _ _ _ _ _).mpr
            ⟨hc, v, hvT, u, huT, Sym2.eq_swap⟩⟩⟩)
  have hncardUnion : Crit.ncard ≤
      (∑ i : Fin ℓ, ∑ j ∈ Finset.univ.filter (fun j : Fin ℓ ↦ i < j),
        (criticalEdgesBetween lam μ (labelVerts lam μ i.val) (labelVerts lam μ j.val)).ncard) +
      ∑ t : Fin ℓ, (criticalEdgesWithin lam μ (labelVerts lam μ t.val)).ncard :=
    (Set.ncard_le_ncard hcover).trans ((Set.ncard_union_le _ _).trans
      (Nat.add_le_add ((ncard_biUnion_finset_le _ _).trans
        (Finset.sum_le_sum fun _ _ ↦ ncard_biUnion_finset_le _ _))
        (ncard_biUnion_finset_le _ _)))
  let x : Fin ℓ → ℝ := fun t ↦ (labelEdgeCount lam μ t.val : ℝ)
  let kR : Fin ℓ → ℝ := fun t ↦ (k t : ℝ)
  have hxSum : ∑ t : Fin ℓ, x t = (M : ℝ) := by
    simpa [x] using congrArg (Nat.cast : ℕ → ℝ) ((sum_labelEdgeCount hlam μ).trans hcard)
  have hSge1 : (1 : ℝ) ≤ ((∑ t : Fin ℓ, k t : ℕ) : ℝ) := by
    exact_mod_cast (hk ⟨0, hℓ⟩).trans
      (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ _))
  have hSpos : 0 < ∑ t : Fin ℓ, kR t := by
    rw [show ∑ t : Fin ℓ, kR t = ((∑ t : Fin ℓ, k t : ℕ) : ℝ) by simp [kR]]; linarith
  have hstep1 : (Crit.ncard : ℝ) ≤
      (∑ i : Fin ℓ, ∑ j ∈ Finset.univ.filter (fun j : Fin ℓ ↦ i < j), 2 * x i * x j) +
      ∑ t : Fin ℓ, ((1 - 1 / kR t) * (x t) ^ 2 + C * x t) := by
    refine (Nat.cast_le.mpr hncardUnion).trans ?_; rw [Nat.cast_add, Nat.cast_sum, Nat.cast_sum]
    refine add_le_add (Finset.sum_le_sum fun i _ ↦ ?_) (Finset.sum_le_sum fun t _ ↦ hwithin t)
    rw [Nat.cast_sum]; refine Finset.sum_le_sum fun j hj ↦ ?_
    simpa [x, Nat.cast_mul] using
      Nat.cast_le (α := ℝ).mpr (hbetween i j (Finset.mem_filter.mp hj).2)
  have hstep2 : (Crit.ncard : ℝ) ≤
      (1 - 1 / ((∑ t : Fin ℓ, k t : ℕ) : ℝ)) * (M : ℝ) ^ 2 + C * (M : ℝ) := by
    have hq := quadratic_weights_bound (fun t ↦ Nat.cast_pos.mpr (hk t)) hSpos hxSum
    rw [show ∑ t : Fin ℓ, kR t = ((∑ t : Fin ℓ, k t : ℕ) : ℝ) by simp [kR]] at hq
    have hsplit : ∑ t : Fin ℓ, ((1 - 1 / kR t) * (x t) ^ 2 + C * x t) =
        (∑ t : Fin ℓ, (1 - 1 / kR t) * (x t) ^ 2) + C * (M : ℝ) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, hxSum]
    linarith
  set S : ℝ := ((∑ t : Fin ℓ, k t : ℕ) : ℝ); have hSne : S ≠ 0 := by linarith
  have halg : (1 - 1 / S) * (M : ℝ) ^ 2 + C * (M : ℝ) = (1 / 2 - 1 / (2 * S)) *
      (((2 * M).choose 2 : ℕ) : ℝ) + (C + (1 / 2 - 1 / (2 * S))) * (M : ℝ) := by
    rw [cast_two_mul_choose_two]; field_simp; ring
  have hSinv : 0 ≤ 1 / (2 * S) := by positivity
  linarith [mul_le_mul_of_nonneg_right (by linarith : C + (1 / 2 - 1 / (2 * S)) ≤ C + 1)
    (Nat.cast_nonneg (α := ℝ) M)]

/-- Asymptotic weighted partition bound on `gamma (ℓ : ℕ∞)`. -/
theorem gamma_le_of_weights {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (k : Fin ℓ → ℕ) (hk : ∀ t : Fin ℓ, 1 ≤ k t)
    (C : ℝ) (h : ∀ M : ℕ, 1 ≤ M → ∀ N : ℕ, 2 * M ≤ N →
      ∀ lam : VertexPair N → ℕ, (∀ e, lam e < ℓ) →
        ∃ μ : (⊤ : SimpleGraph (Fin N)).Subgraph, μ.IsMatching ∧ μ.edgeSet.ncard = M ∧
          (∀ e : VertexPair N, ¬ IsOutwardCriticalEdge lam μ e) ∧
          (∀ i j : Fin ℓ, i < j →
            (criticalEdgesBetween lam μ (labelVerts lam μ i.val)
              (labelVerts lam μ j.val)).ncard ≤
              2 * labelEdgeCount lam μ i.val * labelEdgeCount lam μ j.val) ∧
          (∀ t : Fin ℓ, ((criticalEdgesWithin lam μ (labelVerts lam μ t.val)).ncard : ℝ) ≤
            (1 - 1 / (k t : ℝ)) * (labelEdgeCount lam μ t.val : ℝ) ^ 2 +
              C * (labelEdgeCount lam μ t.val : ℝ))) :
    gamma (ℓ : ℕ∞) ≤ 1 / 2 - 1 / (2 * ((∑ t : Fin ℓ, k t : ℕ) : ℝ)) := by
  set B : ℝ := 1 / 2 - 1 / (2 * ((∑ t : Fin ℓ, k t : ℕ) : ℝ))
  let b : ℕ → ℝ := fun M ↦ B + (C + 1) / (2 * (M : ℝ) - 1)
  have hlin : Tendsto (fun M : ℕ ↦ 2 * (M : ℝ) - 1) atTop atTop :=
    (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 2)).atTop_add
      tendsto_const_nhds
  have hbtend : Tendsto b atTop (nhds B) := by
    simpa [b, div_eq_mul_inv] using
      tendsto_const_nhds.add (tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp hlin))
  refine gamma_le_of_forall_matching (M₀ := 1) (b := b) (by exact_mod_cast hℓ)
    hbtend.isBoundedUnder_le hbtend.limsup_eq.le fun M hM1 N hN lam hlam ↦ ?_
  have hlamNat : ∀ e : VertexPair N, lam e < ℓ := fun e ↦ ENat.natCast_lt_natCast.mp (hlam e)
  obtain ⟨μ, hμ, hcard, hnoOut, hbet, hwith⟩ := h M hM1 N hN lam hlamNat
  refine ⟨μ, hμ, hcard, ?_⟩
  have hw := lem_weights hℓ hlamNat hμ hcard k hk C hnoOut hbet hwith
  have hchoosePos : (0 : ℝ) < (((2 * M).choose 2 : ℕ) : ℝ) := by
    rw [two_mul_choose_two]; exact_mod_cast Nat.mul_pos hM1 (by omega)
  rw [criticalRatio_apply]; refine (div_le_div_of_nonneg_right hw hchoosePos.le).trans ?_
  have hchooseEq : (((2 * M).choose 2 : ℕ) : ℝ) = (M : ℝ) * (2 * (M : ℝ) - 1) := by
    rw [two_mul_choose_two, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ 2 * M)]; push_cast; rfl
  have hMne : (M : ℝ) ≠ 0 := by positivity
  have h2Mne : 2 * (M : ℝ) - 1 ≠ 0 := by linarith [show (1 : ℝ) ≤ (M : ℝ) by exact_mod_cast hM1]
  have heq : (B * (((2 * M).choose 2 : ℕ) : ℝ) + (C + 1) * (M : ℝ)) /
      (((2 * M).choose 2 : ℕ) : ℝ) = b M := by
    dsimp only [b]; rw [hchooseEq, div_eq_iff (mul_ne_zero hMne h2Mne)]
    calc B * ((M : ℝ) * (2 * (M : ℝ) - 1)) + (C + 1) * (M : ℝ)
        = B * ((M : ℝ) * (2 * (M : ℝ) - 1)) +
            ((C + 1) / (2 * (M : ℝ) - 1) * (2 * (M : ℝ) - 1)) * (M : ℝ) := by
          rw [div_mul_cancel₀ _ h2Mne]
      _ = (B + (C + 1) / (2 * (M : ℝ) - 1)) * ((M : ℝ) * (2 * (M : ℝ) - 1)) := by ring
  exact heq.le

end Papers.arxiv_2310_06826
