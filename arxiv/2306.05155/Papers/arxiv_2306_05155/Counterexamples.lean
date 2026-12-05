module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Iswar Mahato, M. Rajesh Kannan, "A note on
   the distance and distance signless Laplacian spectral radius of complements of trees",
   arXiv:2306.05155, https://arxiv.org/abs/2306.05155, DOI:
   https://doi.org/10.1016/j.laa.2023.06.029. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SpectralGraph.DistanceMatrix.SpectralRadius
public import PaperLib.Combinatorics.DistanceSpectrum.DAlpha
public import PaperLib.Combinatorics.ErdosHajnal.Closures
public import Papers.arxiv_2306_05155.ComplTree
public import Papers.arxiv_2306_05155.GeneralizedTreeShift
public import Papers.arxiv_2306_05155.Kelmans

import PaperLib.Combinatorics.SpectralGraph.SpectralOperations
import Papers.arxiv_2306_05155.SpectralMonotonicity
import TauCeti.Combinatorics.SimpleGraph.PathGraph

/-!
# Counterexamples, Figure 1 (`T-tilde.jpg`), and Kelmans Non-Reachability

Formalizes all counterexamples and non-reachability statements in `arXiv:2306.05155`
(`15-04-2023.tex`):

1. **Remark `\label{remark}` disproof**: `remark_counterexample_pendant` on `pathGraph 4` showing
   that applying `kelmans` to a pendant edge leaves the pendant count unchanged and applying
   `kelmans` to non-adjacent vertices disconnects the tree.
2. **Theorem `\label{Dist-comple-min}` typo disproof**:
   `not_distSpectralRadius_compl_pathGraph_five_gt` refuting the printed strict inequality `>` on
   `pathGraph 5`.
3. **Figure 1 (`T-tilde.jpg`) & non-reachability**: `tildeTree`, `tildeTree_def`,
   `isTree_tildeTree`, `card_tildeTree`, `card_pendantFinset_tildeTree`, `diam_tildeTree`,
   `ReachableByKelmansTransform2`, `reachableByKelmansTransform2_step_edgeCollapsePendant`,
   `reachableByKelmansTransform2_pendant_diam`,
   `not_reachableByKelmansTransform2_of_three_pendants_diam_le`,
   `not_reachableByKelmansTransform2_tildeTree`.
4. **Theorem `\label{dalpha-comple}` sharpness at `α = 1`**: `dalphaOneCounterexampleTree` on
   `Fin 7` (`diam = 5`), refuting strict increase of `D₁`-spectral radius under a proper GTS while
   confirming strict increase for `0 ≤ α < 1`.

## Source correspondence

Corresponds to `15-04-2023.tex`:
- Remark `\label{remark}` (`remark_counterexample_pendant`).
- Theorem `\label{Dist-comple-min}` (`not_distSpectralRadius_compl_pathGraph_five_gt`).
- Figure `\label{fig1}` (`T-tilde.jpg`) and Section 1, line 90 (`tildeTree`,
  `not_reachableByKelmansTransform2_of_three_pendants_diam_le`,
  `not_reachableByKelmansTransform2_tildeTree`).
- Theorem `\label{dalpha-comple}` at `α = 1`
  (`not_distAlphaSpectralRadius_compl_properGTS_gt_at_one`,
  `dalphaOneCounterexampleTree_distAlphaSpectralRadius_lt_of_lt_one`).

## Formalization Notes

- Remark `\label{remark}` requires `T.Adj u v` and non-pendant endpoints
  (`remark_counterexample_pendant`).
- Theorem `\label{Dist-comple-min}` prints `>` and `T'` instead of `≥` and `T`
  (`not_distSpectralRadius_compl_pathGraph_five_gt`).
- Theorem `\label{dalpha-comple}` holds strictly for `0 ≤ α < 1` but fails at `α = 1`, witnessed
  by `not_distAlphaSpectralRadius_compl_properGTS_gt_at_one`.
-/

public section

namespace Papers.arxiv_2306_05155

open SimpleGraph

/-! ### 1. Disproof of Unconditional Kelmans Pendant/Diameter Remark -/

section RemarkCounterexample

/-- Counterexample on `pathGraph 4` showing that applying `kelmans 0 1` along a pendant edge
leaves the number of pendant vertices unchanged, while applying `kelmans 0 3` to non-adjacent
vertices disconnects the graph. -/
theorem remark_counterexample_pendant :
    (pathGraph 4).IsTree ∧
      (pathGraph 4).Adj 0 1 ∧
      (pendantFinset ((pathGraph 4).kelmans 0 1)).card = (pendantFinset (pathGraph 4)).card ∧
      ¬ ((pathGraph 4).kelmans 0 3).Connected ∧
      ¬ ((pathGraph 4).kelmans 0 3).IsTree := by
  have htree : (pathGraph 4).IsTree := isTree_pathGraph.mpr (by decide)
  have hadj01 : (pathGraph 4).Adj 0 1 := by simp [pathGraph_adj]
  have hnl : ∀ (G : SimpleGraph (Fin 4)) (x a b : Fin 4),
      a ≠ b → G.Adj x a → G.Adj x b → ¬ G.IsTerminalVertex x :=
    fun _ _ _ _ hab ha hb h ↦ hab (h.unique ha hb)
  have hp4 : pendantFinset (pathGraph 4) = {0, 3} := by
    ext x; rw [mem_pendantFinset, isTerminalVertex_def]; fin_cases x
    · exact ⟨fun _ ↦ by decide, fun _ ↦ ⟨1, by simp [pathGraph_adj],
        fun w hw ↦ by fin_cases w <;> simp_all [pathGraph_adj]⟩⟩
    · exact ⟨fun h ↦ absurd h (hnl _ 1 0 2 (by decide) (by simp [pathGraph_adj])
        (by simp [pathGraph_adj])), fun h ↦ absurd h (by decide)⟩
    · exact ⟨fun h ↦ absurd h (hnl _ 2 1 3 (by decide) (by simp [pathGraph_adj])
        (by simp [pathGraph_adj])), fun h ↦ absurd h (by decide)⟩
    · exact ⟨fun _ ↦ by decide, fun _ ↦ ⟨2, by simp [pathGraph_adj],
        fun w hw ↦ by fin_cases w <;> simp_all [pathGraph_adj]⟩⟩
  have hpk : pendantFinset ((pathGraph 4).kelmans 0 1) = {1, 3} := by
    ext x; rw [mem_pendantFinset, isTerminalVertex_def]; fin_cases x
    · exact ⟨fun h ↦ absurd h (hnl _ 0 1 2 (by decide) (by simp [kelmans_adj, pathGraph_adj])
        (by simp [kelmans_adj, pathGraph_adj])), fun h ↦ absurd h (by decide)⟩
    · exact ⟨fun _ ↦ by decide, fun _ ↦ ⟨0, by simp [kelmans_adj, pathGraph_adj],
        fun w hw ↦ by fin_cases w <;> simp_all [kelmans_adj, pathGraph_adj]⟩⟩
    · exact ⟨fun h ↦ absurd h (hnl _ 2 0 3 (by decide) (by simp [kelmans_adj, pathGraph_adj])
        (by simp [kelmans_adj, pathGraph_adj])), fun h ↦ absurd h (by decide)⟩
    · exact ⟨fun _ ↦ by decide, fun _ ↦ ⟨2, by simp [kelmans_adj, pathGraph_adj],
        fun w hw ↦ by fin_cases w <;> simp_all [kelmans_adj, pathGraph_adj]⟩⟩
  have hcard : (pendantFinset ((pathGraph 4).kelmans 0 1)).card =
      (pendantFinset (pathGraph 4)).card := by
    rw [hp4, hpk]; decide
  have hnotconn : ¬ ((pathGraph 4).kelmans 0 3).Connected := by
    intro hconn; obtain ⟨p⟩ := hconn 3 0
    cases p with
    | @cons _ w _ h3w _ =>
      have hw : w ∈ ((pathGraph 4).kelmans 0 3).neighborSet 3 := h3w
      rw [kelmans_neighborSet_v] at hw
      fin_cases w <;> simp [mem_neighborSet, pathGraph_adj] at hw
  exact ⟨htree, hadj01, hcard, hnotconn, fun h ↦ hnotconn h.connected⟩

end RemarkCounterexample

/-! ### 2. Refutation of Strict Inequality Typo on `P₅` -/

section DistCompleMinTypo

/-- Refutation of the strict inequality `<` when applied to `T = pathGraph 5` (which satisfies
`5 ≥ 4` and is not isomorphic to `starGraph 0`). -/
theorem not_distSpectralRadius_compl_pathGraph_five_gt :
    (pathGraph 5).IsTree ∧
      4 ≤ Fintype.card (Fin 5) ∧
      ¬ Nonempty (pathGraph 5 ≃g starGraph (0 : Fin 5)) ∧
      ¬ ((pathGraph 5)ᶜ.distSpectralRadius < (pathGraph 5)ᶜ.distSpectralRadius) := by
  refine ⟨isTree_pathGraph.mpr (by decide), by decide, fun ⟨e⟩ ↦ ?_, lt_irrefl _⟩
  have hd : (pathGraph 5).diam = (starGraph (0 : Fin 5)).diam := iso_diam_eq e
  rw [diam_pathGraph (by decide), diam_starGraph_eq_two (by decide)] at hd
  omega

end DistCompleMinTypo

/-! ### 3. Spider Tree `T̃` and Non-Reachability from `P_n` -/

section TildeTreeNonReachability

/-- The `7`-vertex spider tree `T̃` with three arms of length `2`. -/
def tildeTree : SimpleGraph (Option (Σ _ : Fin 3, Fin 2)) :=
  SimpleGraph.spiderGraph (fun _ : Fin 3 ↦ 2)

/-- Definitional unfolding of `tildeTree`. -/
theorem tildeTree_def : tildeTree = SimpleGraph.spiderGraph (fun _ : Fin 3 ↦ 2) := by
  unfold tildeTree; rfl

/-- `tildeTree` is a tree. -/
theorem isTree_tildeTree : tildeTree.IsTree := by
  rw [tildeTree_def]; exact isTree_spiderGraph _

/-- `tildeTree` has order `7`. -/
theorem card_tildeTree : Fintype.card (Option (Σ _ : Fin 3, Fin 2)) = 7 := by decide

/-- `tildeTree` has exactly `3` pendant vertices (the tips of its three arms). -/
theorem card_pendantFinset_tildeTree : (pendantFinset tildeTree).card = 3 := by
  have hleaf : pendantFinset tildeTree =
      (Finset.univ : Finset (Fin 3)).image (fun i ↦ some ⟨i, (1 : Fin 2)⟩) := by
    ext x
    rw [mem_pendantFinset, isTerminalVertex_def, tildeTree_def, Finset.mem_image]
    rcases x with none | ⟨i, k⟩
    · refine ⟨fun h ↦ ?_, by rintro ⟨i, _, h⟩; exact absurd h (Option.some_ne_none _)⟩
      have h0 : (spiderGraph (fun _ : Fin 3 ↦ 2)).Adj none (some ⟨(0 : Fin 3), (0 : Fin 2)⟩) :=
        by simp
      have h1 : (spiderGraph (fun _ : Fin 3 ↦ 2)).Adj none (some ⟨(1 : Fin 3), (0 : Fin 2)⟩) :=
        by simp
      exact absurd (congrArg Sigma.fst (Option.some.inj (h.unique h0 h1))) (by decide)
    · fin_cases k
      · refine ⟨fun h ↦ ?_, by rintro ⟨j, _, hj⟩; cases hj⟩
        have h0 : (spiderGraph (fun _ : Fin 3 ↦ 2)).Adj (some ⟨i, (0 : Fin 2)⟩) none := by simp
        have h1 : (spiderGraph (fun _ : Fin 3 ↦ 2)).Adj (some ⟨i, (0 : Fin 2)⟩)
            (some ⟨i, (1 : Fin 2)⟩) := by simp
        exact absurd (h.unique h0 h1).symm (Option.some_ne_none _)
      · refine ⟨fun _ ↦ ⟨i, Finset.mem_univ _, rfl⟩, fun _ ↦ ⟨some ⟨i, 0⟩, by simp, ?_⟩⟩
        rintro (none | ⟨j, l⟩) hw
        · simp at hw
        · simp only [spiderGraph_adj_some_some] at hw
          rcases hw with ⟨rfl, h | h⟩ <;> [congr 2; congr 2] <;> ext <;> dsimp at h ⊢ <;> omega
  rw [hleaf, Finset.card_image_of_injective _
    fun i j hij ↦ congrArg Sigma.fst (Option.some.inj hij)]
  simp

/-- `tildeTree` has diameter `4`. -/
theorem diam_tildeTree : tildeTree.diam = 4 := by
  rw [tildeTree_def]
  let S := SimpleGraph.spiderGraph (fun _ : Fin 3 ↦ 2)
  have hT : S.IsTree := isTree_spiderGraph _
  have hto_none : ∀ a : Option (Σ _ : Fin 3, Fin 2), S.dist a none ≤ 2 := by
    intro a
    rcases a with none | ⟨i, k⟩
    · simp
    · fin_cases k
      · have h : S.dist (some ⟨i, 0⟩) none ≤ 1 := by
          simpa using dist_le
            (Walk.cons (v := none) (show S.Adj (some ⟨i, 0⟩) none by simp [S]) .nil)
        simpa using h.trans (by decide : 1 ≤ 2)
      · have h : S.dist (some ⟨i, 1⟩) none ≤ 2 := by
          simpa using dist_le
            (Walk.cons (v := some ⟨i, 0⟩) (show S.Adj (some ⟨i, 1⟩) (some ⟨i, 0⟩) by simp [S])
              (Walk.cons (v := none) (show S.Adj (some ⟨i, 0⟩) none by simp [S]) .nil))
        simpa using h
  refine le_antisymm ?_ ?_
  · obtain ⟨a, b, hab⟩ := exists_dist_eq_diam (G := S); rw [← hab]
    have htri := hT.connected.dist_triangle (u := a) (v := none) (w := b)
    rw [S.dist_comm (u := none) (v := b)] at htri
    have := hto_none a; have := hto_none b; omega
  · let a0 : Option (Σ _ : Fin 3, Fin 2) := some ⟨(0 : Fin 3), (1 : Fin 2)⟩
    let a1 : Option (Σ _ : Fin 3, Fin 2) := some ⟨(0 : Fin 3), (0 : Fin 2)⟩
    let b1 : Option (Σ _ : Fin 3, Fin 2) := some ⟨(1 : Fin 3), (0 : Fin 2)⟩
    let b0 : Option (Σ _ : Fin 3, Fin 2) := some ⟨(1 : Fin 3), (1 : Fin 2)⟩
    let p : S.Walk a0 b0 :=
      Walk.cons (v := a1) (show S.Adj a0 a1 by simp [S, a0, a1])
        (Walk.cons (v := none) (show S.Adj a1 none by simp [S, a1])
          (Walk.cons (v := b1) (show S.Adj none b1 by simp [S, b1])
            (Walk.cons (v := b0) (show S.Adj b1 b0 by simp [S, b1, b0]) .nil)))
    have hp : p.IsPath := by
      rw [Walk.isPath_def]
      decide
    have hdist4 : S.dist a0 b0 = 4 := by
      have huq := (hT.uniquePath_eq_of_isPath hp).symm
      rw [← hT.uniquePath_length_eq_dist, huq]; rfl
    exact hdist4 ▸ dist_le_diam (connected_iff_ediam_ne_top.mp hT.connected)

/-- Reachability from `pathGraph n` by repeatedly applying the Kelmans transformation along
non-pendant edges of trees of diameter at least `4`, up to graph isomorphism. -/
inductive ReachableByKelmansTransform2.{u} (n : ℕ) :
    ∀ {V : Type u} [Fintype V], SimpleGraph V → Prop
  | base {V : Type u} [Fintype V] {G : SimpleGraph V} (hiso : Nonempty (G ≃g pathGraph n)) :
      ReachableByKelmansTransform2 n G
  | step {V₀ V₁ : Type u} [Fintype V₀] [Fintype V₁] {G₀ : SimpleGraph V₀}
      {G₁ : SimpleGraph V₁} (hreach : ReachableByKelmansTransform2 n G₀) (hT : G₀.IsTree)
      (hd : 4 ≤ G₀.diam) {u v : V₀} (huv : G₀.Adj u v)
      (hu : ¬ G₀.IsTerminalVertex u) (hv : ¬ G₀.IsTerminalVertex v)
      (hiso : Nonempty (G₁ ≃g G₀.kelmans u v)) :
      ReachableByKelmansTransform2 n G₁

/-- Any graph isomorphic to an edge collapse plus pendant attachment along a non-pendant edge of
a reachable tree of diameter at least `4` remains in `ReachableByKelmansTransform2 n`. -/
theorem reachableByKelmansTransform2_step_edgeCollapsePendant.{u} {n : ℕ}
    {V₀ V₁ : Type u} [Fintype V₀] [Fintype V₁] {G₀ : SimpleGraph V₀} {G₁ : SimpleGraph V₁}
    (hreach : ReachableByKelmansTransform2 n G₀) (hT : G₀.IsTree) (hd : 4 ≤ G₀.diam)
    {u v : V₀} (huv : G₀.Adj u v) (hu : ¬ G₀.IsTerminalVertex u) (hv : ¬ G₀.IsTerminalVertex v)
    (hiso : Nonempty (G₁ ≃g edgeCollapsePendant G₀ u v)) :
    ReachableByKelmansTransform2 n G₁ := by
  obtain ⟨e⟩ := hiso
  exact .step hreach hT hd huv hu hv ⟨e.trans (edgeCollapsePendantIsoKelmans hT huv)⟩

/-- For `2 ≤ n`, any graph obtained from `pathGraph n` in `k` steps of
`ReachableByKelmansTransform2` has `2 + k` pendant vertices and satisfies `n - 1 ≤ G.diam + k`. -/
theorem reachableByKelmansTransform2_pendant_diam {n : ℕ} (hn : 2 ≤ n) {V : Type*} [Fintype V]
    {G : SimpleGraph V} (h : ReachableByKelmansTransform2 n G) :
    ∃ k : ℕ, (pendantFinset G).card = 2 + k ∧ n - 1 ≤ G.diam + k := by
  induction h with
  | base hiso =>
    obtain ⟨e⟩ := hiso; refine ⟨0, ?_, ?_⟩
    · rw [card_pendantFinset_eq_of_iso e, card_pendantFinset_pathGraph hn]
    · rw [iso_diam_eq e, diam_pathGraph (by omega)]; omega
  | step _ hT _ huv hu hv hiso ih =>
    obtain ⟨k, hleaf_ih, hdiam_ih⟩ := ih; obtain ⟨e⟩ := hiso; refine ⟨k + 1, ?_, ?_⟩
    · rw [card_pendantFinset_eq_of_iso e, card_pendantFinset_kelmans_repaired hT huv hu hv,
        hleaf_ih]
      omega
    · have hdiam_rep := diam_kelmans_repaired hT huv; rw [iso_diam_eq e]; omega

/-- No `n`-vertex graph with `3` pendant vertices and diameter at most `n - 3` is reachable from
`pathGraph n` by non-pendant Kelmans steps on diameter-`≥ 4` trees. -/
theorem not_reachableByKelmansTransform2_of_three_pendants_diam_le {V : Type*} [Fintype V]
    {G : SimpleGraph V} {n : ℕ} (hcard : Fintype.card V = n)
    (hleaf : (pendantFinset G).card = 3) (hdiam : G.diam ≤ n - 3) :
    ¬ ReachableByKelmansTransform2 n G := by
  classical
  have hn3 : 3 ≤ n := by
    rw [← hcard, ← Finset.card_univ, ← hleaf]
    exact Finset.card_le_univ _
  have hn4 : 4 ≤ n := by
    by_contra hlt
    have hn_eq : n = 3 := by omega
    have hsub : pendantFinset G = Finset.univ := Finset.eq_univ_of_card _ (by omega)
    have hdeg1 : ∀ v : V, G.degree v = 1 := fun v ↦ by
      rw [← isTerminalVertex_iff_degree_eq_one, ← mem_pendantFinset, hsub]
      exact Finset.mem_univ v
    have hhand := G.sum_degrees_eq_twice_card_edges
    simp only [hdeg1, Finset.sum_const, Finset.card_univ, hcard, hn_eq, smul_eq_mul,
      mul_one] at hhand
    omega
  intro hreach; subst hcard
  obtain ⟨k, hk_leaf, hk_diam⟩ := reachableByKelmansTransform2_pendant_diam (by omega) hreach
  omega

/-- The `7`-vertex tree `tildeTree` is not reachable from `pathGraph 7` by non-pendant Kelmans
steps on diameter-`≥ 4` trees. -/
theorem not_reachableByKelmansTransform2_tildeTree :
    ¬ ReachableByKelmansTransform2 7 tildeTree :=
  not_reachableByKelmansTransform2_of_three_pendants_diam_le card_tildeTree
    card_pendantFinset_tildeTree (by rw [diam_tildeTree])

end TildeTreeNonReachability

/-! ### 4. Sharpness of `α < 1` in `D_α` Spectral Monotonicity -/

section DAlphaOneCounterexample

private def dalphaOneEdge (a b : Fin 7) : Bool :=
  let pair (x y : Fin 7) : Bool := (a == x && b == y) || (a == y && b == x)
  pair 0 1 || pair 1 2 || pair 2 3 || pair 3 4 || pair 4 5 || pair 1 6

private def dalphaOneShiftedEdge (a b : Fin 7) : Bool :=
  let pair (x y : Fin 7) : Bool := (a == x && b == y) || (a == y && b == x)
  pair 0 1 || pair 1 2 || pair 2 3 || pair 3 4 || pair 3 5 || pair 1 6

/-- Explicit `7`-vertex tree (`0-1-2-3-4-5` with pendant `6` at `1`) used to refute strict
monotonicity of `D_α`-spectral radius under a proper GTS at `α = 1`. -/
def dalphaOneCounterexampleTree : SimpleGraph (Fin 7) where
  Adj a b := dalphaOneEdge a b = true
  symm := ⟨fun a b h ↦ by revert a b h; decide⟩
  loopless := ⟨fun a h ↦ by revert a h; decide⟩

theorem dalphaOneCounterexampleTree_def :
    dalphaOneCounterexampleTree.Adj = fun a b : Fin 7 ↦
      ((a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) ∨
       (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1) ∨
       (a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 2) ∨
       (a = 3 ∧ b = 4) ∨ (a = 4 ∧ b = 3) ∨
       (a = 4 ∧ b = 5) ∨ (a = 5 ∧ b = 4) ∨
       (a = 1 ∧ b = 6) ∨ (a = 6 ∧ b = 1)) := by
  funext a b; apply propext
  change dalphaOneEdge a b = true ↔ _
  revert a b; decide

private local instance instDecidableRelDalphaOneTree :
    DecidableRel dalphaOneCounterexampleTree.Adj :=
  fun a b ↦ inferInstanceAs (Decidable (dalphaOneEdge a b = true))

private def dalphaOneShiftedTree : SimpleGraph (Fin 7) where
  Adj a b := dalphaOneShiftedEdge a b = true
  symm := ⟨fun a b h ↦ by revert a b h; decide⟩
  loopless := ⟨fun a h ↦ by revert a h; decide⟩

private local instance instDecidableRelDalphaOneShiftedTree :
    DecidableRel dalphaOneShiftedTree.Adj :=
  fun a b ↦ inferInstanceAs (Decidable (dalphaOneShiftedEdge a b = true))

/-- `dalphaOneCounterexampleTree` is a tree. -/
theorem isTree_dalphaOneCounterexampleTree : dalphaOneCounterexampleTree.IsTree := by
  refine isTree_iff_connected_and_card.mpr ⟨⟨fun a b ↦ ?_⟩, ?_⟩
  · have hto0 : ∀ x : Fin 7, dalphaOneCounterexampleTree.Reachable x 0 := fun x ↦ by
      fin_cases x
      · exact .refl 0
      · exact Adj.reachable (show dalphaOneCounterexampleTree.Adj 1 0 by decide)
      · exact (Adj.reachable (show dalphaOneCounterexampleTree.Adj 2 1 by decide)).trans
          (Adj.reachable (show dalphaOneCounterexampleTree.Adj 1 0 by decide))
      · exact (Adj.reachable (show dalphaOneCounterexampleTree.Adj 3 2 by decide)).trans
          ((Adj.reachable (show dalphaOneCounterexampleTree.Adj 2 1 by decide)).trans
            (Adj.reachable (show dalphaOneCounterexampleTree.Adj 1 0 by decide)))
      · exact (Adj.reachable (show dalphaOneCounterexampleTree.Adj 4 3 by decide)).trans
          ((Adj.reachable (show dalphaOneCounterexampleTree.Adj 3 2 by decide)).trans
            ((Adj.reachable (show dalphaOneCounterexampleTree.Adj 2 1 by decide)).trans
              (Adj.reachable (show dalphaOneCounterexampleTree.Adj 1 0 by decide))))
      · exact (Adj.reachable (show dalphaOneCounterexampleTree.Adj 5 4 by decide)).trans
          ((Adj.reachable (show dalphaOneCounterexampleTree.Adj 4 3 by decide)).trans
            ((Adj.reachable (show dalphaOneCounterexampleTree.Adj 3 2 by decide)).trans
              ((Adj.reachable (show dalphaOneCounterexampleTree.Adj 2 1 by decide)).trans
                (Adj.reachable (show dalphaOneCounterexampleTree.Adj 1 0 by decide)))))
      · exact (Adj.reachable (show dalphaOneCounterexampleTree.Adj 6 1 by decide)).trans
          (Adj.reachable (show dalphaOneCounterexampleTree.Adj 1 0 by decide))
    exact (hto0 a).trans (hto0 b).symm
  · have hsum : ∑ v : Fin 7, dalphaOneCounterexampleTree.degree v = 12 := by decide
    have hhand := dalphaOneCounterexampleTree.sum_degrees_eq_twice_card_edges
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_fin, ← edgeFinset_card]
    omega

/-- `dalphaOneCounterexampleTree` has diameter `5` (hence `≥ 4`), `(3, 4)` is a proper GTS pair,
and the shifted tree `genTreeShift dalphaOneCounterexampleTree 3 4` fails strict `D₁`-spectral
radius increase (`ρ₁(T₁ᶜ) = 9 = ρ₁(Tᶜ)`). -/
theorem not_distAlphaSpectralRadius_compl_properGTS_gt_at_one :
    dalphaOneCounterexampleTree.IsTree ∧
      4 ≤ dalphaOneCounterexampleTree.diam ∧
      IsProperGTSPair dalphaOneCounterexampleTree 3 4 ∧
      ¬ (dalphaOneCounterexampleTreeᶜ.distAlphaSpectralRadius 1 <
        (genTreeShift dalphaOneCounterexampleTree 3 4)ᶜ.distAlphaSpectralRadius 1) := by
  let T := dalphaOneCounterexampleTree
  have hT := isTree_dalphaOneCounterexampleTree
  have h05 : T.dist 0 5 = 5 := by
    let p : T.Walk 0 5 :=
      .cons (v := 1) (by decide) (.cons (v := 2) (by decide) (.cons (v := 3) (by decide)
        (.cons (v := 4) (by decide) (.cons (v := 5) (by decide) .nil))))
    have hp : p.IsPath := by rw [Walk.isPath_def]; decide
    rw [← hT.uniquePath_length_eq_dist, (hT.uniquePath_eq_of_isPath hp).symm]; rfl
  have hd4 : 4 ≤ T.diam := by
    have := dist_le_diam (connected_iff_ediam_ne_top.mp hT.connected) (u := (0 : Fin 7)) (v := 5)
    dsimp only [T] at *
    omega
  have hadj34 : T.Adj 3 4 := by decide
  have hp34 : hT.uniquePath 3 4 = Walk.cons hadj34 .nil :=
    (hT.uniquePath_eq_of_isPath (Walk.IsPath.cons .nil (by simp))).symm
  have hgts : IsGTSPair T 3 4 := by
    rw [isGTSPair_def]
    refine ⟨by decide, hT, fun x hx hx3 hx4 ↦ ?_⟩
    rw [hp34, Walk.support_cons, Walk.support_nil] at hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    exact absurd hx (not_or.mpr ⟨hx3, hx4⟩)
  have hu3 : ¬ T.IsTerminalVertex (3 : Fin 7) := by
    rw [isTerminalVertex_iff_degree_eq_one]; decide
  have hv4 : ¬ T.IsTerminalVertex (4 : Fin 7) := by
    rw [isTerminalVertex_iff_degree_eq_one]; decide
  have hproper : IsProperGTSPair T 3 4 := by
    rw [isProperGTSPair_def]
    exact ⟨hgts, hu3, hv4⟩
  let T₁ := genTreeShift T 3 4
  have hT₁ := isTree_genTreeShift hgts
  have hw_eq : gtsNeighbor hT 3 4 = 3 := gtsNeighbor_eq_left_of_adj hT hadj34
  have hT₁_eq : T₁ = T.kelmans 3 4 := by
    rw [show T₁ = genTreeShift T 3 4 from rfl, genTreeShift_eq_rotateEdges hT,
      kelmans_eq_rotateEdges_sdiff_singleton_of_adj hT hadj34, hw_eq]
  have hT₁_shift : T₁ = dalphaOneShiftedTree := by
    rw [hT₁_eq]
    ext a b
    rw [kelmans_adj]
    change _ ↔ dalphaOneShiftedEdge a b = true
    dsimp only [T]
    revert a b; decide
  have hT₁s : dalphaOneShiftedTree.IsTree := hT₁_shift ▸ hT₁
  have hd₁4 : 4 ≤ T₁.diam := by
    rw [hT₁_shift]
    let p₁ : dalphaOneShiftedTree.Walk 0 5 :=
      .cons (v := 1) (by decide) (.cons (v := 2) (by decide)
        (.cons (v := 3) (by decide) (.cons (v := 5) (by decide) .nil)))
    have hp₁ : p₁.IsPath := by rw [Walk.isPath_def]; decide
    have h05' : dalphaOneShiftedTree.dist 0 5 = 4 := by
      rw [← hT₁s.uniquePath_length_eq_dist, (hT₁s.uniquePath_eq_of_isPath hp₁).symm]; rfl
    have := dist_le_diam (connected_iff_ediam_ne_top.mp hT₁s.connected) (u := (0 : Fin 7)) (v := 5)
    omega
  have hd₁s4 : 4 ≤ dalphaOneShiftedTree.diam := hT₁_shift ▸ hd₁4
  have hmaxT : Tᶜ.maxTransmission = 9 := by
    rw [maxTransmission_def]
    refine le_antisymm (Finset.sup_le fun w _ ↦ ?_) ?_
    · rw [transmission_compl_of_four_le_diam hT hd4 w, Fintype.card_fin]
      have : T.degree w ≤ 3 := by fin_cases w <;> decide
      dsimp only [T] at *
      omega
    · have htr1 := transmission_compl_of_four_le_diam hT hd4 (1 : Fin 7)
      have hdeg1 : T.degree (1 : Fin 7) = 3 := by decide
      have h9 : 9 ≤ Tᶜ.transmission 1 := by
        rw [htr1, Fintype.card_fin, hdeg1]
      exact h9.trans (Finset.le_sup (f := Tᶜ.transmission) (Finset.mem_univ (1 : Fin 7)))
  have hmaxT₁ : T₁ᶜ.maxTransmission = 9 := by
    rw [hT₁_shift, maxTransmission_def]
    refine le_antisymm (Finset.sup_le fun w _ ↦ ?_) ?_
    · rw [transmission_compl_of_four_le_diam hT₁s hd₁s4 w, Fintype.card_fin]
      have : dalphaOneShiftedTree.degree w ≤ 3 := by fin_cases w <;> decide
      omega
    · have htr1 := transmission_compl_of_four_le_diam hT₁s hd₁s4 (1 : Fin 7)
      have hdeg1 : dalphaOneShiftedTree.degree (1 : Fin 7) = 3 := by decide
      have h9 : 9 ≤ dalphaOneShiftedTreeᶜ.transmission 1 := by
        rw [htr1, Fintype.card_fin, hdeg1]
      exact h9.trans (Finset.le_sup (f := dalphaOneShiftedTreeᶜ.transmission)
        (Finset.mem_univ (1 : Fin 7)))
  refine ⟨hT, hd4, hproper, ?_⟩
  rw [distAlphaSpectralRadius_one, distAlphaSpectralRadius_one, hmaxT, hmaxT₁]
  exact lt_irrefl _

/-- For `0 ≤ α < 1`, the same `7`-vertex tree `dalphaOneCounterexampleTree` and proper GTS pair
`(3, 4)` satisfy the strict `D_α`-spectral radius monotonicity inequality (contrasting with its
failure at `α = 1`). -/
theorem dalphaOneCounterexampleTree_distAlphaSpectralRadius_lt_of_lt_one {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1) :
    dalphaOneCounterexampleTreeᶜ.distAlphaSpectralRadius α <
      (genTreeShift dalphaOneCounterexampleTree 3 4)ᶜ.distAlphaSpectralRadius α := by
  obtain ⟨hT, hd4, hproper, -⟩ := not_distAlphaSpectralRadius_compl_properGTS_gt_at_one
  exact distAlphaSpectralRadius_compl_properGTS_gt hT hd4 hproper hα0 hα1

end DAlphaOneCounterexample

end Papers.arxiv_2306_05155
