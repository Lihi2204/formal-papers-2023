module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anupam Mondal, Pritam Chandra Pramanik, "A
   note on an application of discrete Morse theoretic techniques on the complex of disconnected
   graphs", arXiv:2305.08086, https://arxiv.org/abs/2305.08086, DOI:
   https://doi.org/10.1016/j.exco.2025.100174. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_08086.VectorField

import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Papers.arxiv_2305_08086.Observation

/-!
# Acyclicity of the Discrete Vector Field on the Complex of Disconnected Graphs

Formalizes Section 5 of Mondal and Pramanik (`arXiv:2305.08086`), proving
under standard Lean axioms that both the initial discrete vector field $\mathscr{V}_{12}$
(`vfTwo`) and the full discrete vector field $\mathscr{V}$ (`vf`) on the complex of disconnected
labelled graphs $\mathcal{N}_n$ (`disconnectedGraphComplex n`, `n ≥ 3`) are gradient vector
fields.

## Proof outline

1. **Gradient property of $\mathscr{V}_{12}$** (`isHead_vfTwo_alpha_one`, `isGradient_vfTwo`):
   In any `vfTwo`-path, `α_1` must contain `edgeZeroOne` and hence be a head in `vfTwo`, so no
   `vfTwo`-path can continue past `α_1` or close up.
2. **Stagewise prefix bridge lemma** (`isBridge_of_isUnpairedStageSpec`):
   If `G` satisfies the stage-`p` unpaired invariant `IsUnpairedStageSpec hn p hp G`, then every
   edge `(a, b)` inside the prefix `{0, ..., p - 1}` is a bridge of `G`.
3. **Gradient property of $\mathscr{V}$** (`isGradient_vf`):
   Given a closed `vf`-path `γ₀`, `isGradient_vfTwo` yields a step not paired in `vfTwo`; cyclic
   rotation (`rotateClosedVPath`) moves this step to index `0`, where it first enters at some
   stage `p + 1 ≥ 3` via an edge `e_jk = (j_vtx, ⟨p, _⟩)` (`j_vtx < p`). Induction along the
   rotated closed path `γ` shows that every `γ.alpha i` and `γ.beta j` has two components
   separating `0` and `1` and remains unpaired at stage `p` (sharing the prefix forest `F` on
   `{0, ..., p - 1}` and retaining `j_vtx` in the outer component of `⟨p, _⟩`). Applying the
   first-exit observation (`observation_first_exit`) to `e_jk` yields a least index `ℓ ≥ 2` with
   `γ.alpha ℓ = (γ.beta (ℓ - 1)).erase e_jk`, forcing `(γ.alpha ℓ, γ.beta (ℓ - 1)) ∈ vf hn` and
   contradicting `γ.next_ne`.

## Main declarations

- `Papers.arxiv_2305_08086.isHead_vfTwo_alpha_one`:
  every `vfTwo`-path ends its first step at a head of `vfTwo`.
- `Papers.arxiv_2305_08086.isGradient_vfTwo`:
  $\mathscr{V}_{12}$ is a gradient discrete vector field on `disconnectedGraphComplex n`.
- `Papers.arxiv_2305_08086.isBridge_of_isUnpairedStageSpec`:
  edges inside `{0, ..., p - 1}` are bridges for graphs satisfying `IsUnpairedStageSpec hn p hp G`.
- `Papers.arxiv_2305_08086.isGradient_vf`:
  $\mathscr{V}$ is a gradient discrete vector field on `disconnectedGraphComplex n`.

## Source correspondence

- `main.tex`, Section 4 (L150) and Section 5 (`\label{alt-proof}`,
  L336--392).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2305_08086

open Finset SimpleGraph PreAbstractSimplicialComplex DiscreteVectorField

/-! ### 1. Acyclicity of $\mathscr{V}_{12}$ -/

private theorem mem_of_ssubset_insert {ι : Type*} [DecidableEq ι] {α α' : Finset ι} {e : ι}
    (hss : α' ⊂ insert e α) (hcard : α'.card = α.card) (hne : α' ≠ α) : e ∈ α' := by
  by_contra he'
  have hsub : α' ⊆ α := by
    intro z hz
    rcases Finset.mem_insert.mp (hss.subset hz) with rfl | hzα
    · exact (he' hz).elim
    · exact hzα
  exact hne (Finset.eq_of_subset_of_card_le hsub hcard.ge)

/-- In any `(vfTwo hn).VPath r`, the simplex `γ.alpha 1` is a head of an arrow in `vfTwo hn`. -/
theorem isHead_vfTwo_alpha_one {n r : ℕ} (hn : 3 ≤ n) (γ : (vfTwo hn).VPath r) :
    (vfTwo hn).IsHead (γ.alpha 1) := by
  let e₀ := edgeZeroOne (by omega : 2 ≤ n)
  have hp0 := (mem_vfTwo_iff hn).mp (γ.paired 0)
  dsimp only at hp0
  have h0_cast : (0 : Fin (r + 1)).castSucc = 0 := Fin.castSucc_zero
  have h0_succ : (0 : Fin (r + 1)).succ = 1 :=
    Fin.ext (by simp [Nat.mod_eq_of_lt (by omega : 1 < r + 2)])
  have hss : γ.alpha 1 ⊂ insert e₀ (γ.alpha 0) := by
    rw [← h0_succ, ← h0_cast, ← hp0.2.2.1]
    exact γ.next_ssubset 0
  have hcard : (γ.alpha 1).card = (γ.alpha 0).card := by
    rw [← h0_succ, ← h0_cast]
    exact γ.next_card 0
  have hne : γ.alpha 1 ≠ γ.alpha 0 := by
    rw [← h0_succ, ← h0_cast]
    exact γ.next_ne 0
  have he₀_mem : e₀ ∈ γ.alpha 1 := mem_of_ssubset_insert hss hcard hne
  rw [isHead_def]
  refine ⟨(γ.alpha 1).erase e₀, (mem_vfTwo_iff hn).mpr ?_⟩
  exact ⟨memAug_of_subset (memAug_of_mem (γ.alpha_mem 1)) (Finset.erase_subset _ _),
    Finset.notMem_erase _ _, (Finset.insert_erase he₀_mem).symm, γ.alpha_mem 1⟩

/-- The initial discrete vector field $\mathscr{V}_{12}$ (`vfTwo hn`) is a gradient vector field
on `disconnectedGraphComplex n` (`3 ≤ n`). -/
theorem isGradient_vfTwo {n : ℕ} (hn : 3 ≤ n) : (vfTwo hn).IsGradient := by
  rw [isGradient_def]
  intro r γ hclosed
  have hr2 : 2 ≤ r := γ.two_le_of_isClosed hclosed
  let i₁ : Fin (r + 1) := ⟨1, by omega⟩
  have hi₁_cast : i₁.castSucc = 1 :=
    Fin.ext (by simp [i₁, Nat.mod_eq_of_lt (by omega : 1 < r + 2)])
  have hnot := γ.not_isHead_alpha_castSucc i₁
  rw [hi₁_cast] at hnot
  exact hnot (isHead_vfTwo_alpha_one hn γ)

/-! ### 2. Prefix bridge property and stage-increment lemmas -/

private theorem outerGraph_mono {n : ℕ} (k : ℕ) {G H : SimpleGraph (Fin n)} (h : G ≤ H) :
    outerGraph k G ≤ outerGraph k H := by
  rw [outerGraph_def, outerGraph_def]
  exact deleteEdges_mono h

private theorem mem_vf_of_mem_vfStage {n k : ℕ} (hn : 3 ≤ n) (hk : 2 ≤ k ∧ k ≤ n)
    {p : Finset (GraphEdge n) × Finset (GraphEdge n)} (hp : p ∈ vfStage hn k hk) :
    p ∈ vf hn := by
  rw [vf_def]
  exact vfStage_mono hn hk ⟨by omega, le_rfl⟩ hk.2 hp

private theorem mem_vfStage_of_mem_vf {n : ℕ} (hn : 3 ≤ n)
    {p : Finset (GraphEdge n) × Finset (GraphEdge n)} (hp : p ∈ vf hn) :
    p ∈ vfStage hn n ⟨by omega, le_rfl⟩ := by
  rw [← vf_def]
  exact hp

private theorem graphEdge_eq_edgeMk {n : ℕ} {a b : Fin n} (hs : ¬ s(a, b).IsDiag)
    (hab : a ≠ b) : (⟨s(a, b), hs⟩ : GraphEdge n) = edgeMk a b hab :=
  Subtype.ext (edgeMk_val a b hab).symm

private theorem reachable_prefix_deleteEdges_of_walk {n p : ℕ} (hp : p ≤ n)
    {G : SimpleGraph (Fin n)} {a b : Fin n} (ha : a.val < p) (hb : b.val < p)
    {u v : Fin n} (w : (G.deleteEdges {s(a, b)}).Walk u v)
    (hu : u.val < p) (hv : v.val < p) (hsupp : ∀ z ∈ w.support, z.val < p) :
    ((inducedPrefixGraph hp G).deleteEdges {s(⟨a.val, ha⟩, ⟨b.val, hb⟩)}).Reachable
      ⟨u.val, hu⟩ ⟨v.val, hv⟩ := by
  induction w with
  | nil => exact Reachable.rfl
  | @cons x y z hxy q ih =>
    have hy : y.val < p := hsupp y (by simp [Walk.support_cons])
    have hq : ∀ t ∈ q.support, t.val < p := fun t ht ↦ hsupp t (by simp [Walk.support_cons, ht])
    rw [deleteEdges_adj, Set.mem_singleton_iff] at hxy
    have hcx : Fin.castLE hp ⟨x.val, hu⟩ = x := Fin.ext rfl
    have hcy : Fin.castLE hp ⟨y.val, hy⟩ = y := Fin.ext rfl
    have hadj_F : ((inducedPrefixGraph hp G).deleteEdges
        {s((⟨a.val, ha⟩ : Fin p), (⟨b.val, hb⟩ : Fin p))}).Adj ⟨x.val, hu⟩ ⟨y.val, hy⟩ := by
      rw [deleteEdges_adj, Set.mem_singleton_iff, inducedPrefixGraph_adj, hcx, hcy]
      refine ⟨hxy.1, fun heq ↦ hxy.2 ?_⟩
      rw [Sym2.eq_iff] at heq ⊢
      rcases heq with ⟨hx, hy'⟩ | ⟨hx, hy'⟩
      · exact Or.inl ⟨Fin.ext (by simpa using congrArg Fin.val hx),
          Fin.ext (by simpa using congrArg Fin.val hy')⟩
      · exact Or.inr ⟨Fin.ext (by simpa using congrArg Fin.val hx),
          Fin.ext (by simpa using congrArg Fin.val hy')⟩
    exact hadj_F.reachable.trans (ih hy hv hq)

private theorem exists_prefix_mem_support_of_walk {n p : ℕ} {H G : SimpleGraph (Fin n)}
    (hHG : H ≤ G) {x z : Fin n} (w : H.Walk x z) (hx : ¬ x.val < p) (hz : z.val < p) :
    ∃ u : Fin n, u.val < p ∧ u ∈ w.support ∧ (outerGraph p G).Reachable x u := by
  induction w with
  | nil => exact absurd hz hx
  | @cons a b c hab q ih =>
    have hab_outer : (outerGraph p G).Adj a b :=
      (outerGraph_adj p G).mpr ⟨hHG hab, fun h ↦ hx h.1⟩
    by_cases hb : b.val < p
    · refine ⟨b, hb, ?_, hab_outer.reachable⟩
      simp only [Walk.support_cons, List.mem_cons]
      exact Or.inr q.start_mem_support
    · obtain ⟨u, hu, hu_mem, hbu⟩ := ih hb hz
      refine ⟨u, hu, ?_, hab_outer.reachable.trans hbu⟩
      simp only [Walk.support_cons, List.mem_cons]
      exact Or.inr hu_mem

private theorem exists_distinct_outer_reachable_of_path {n p : ℕ} {H G : SimpleGraph (Fin n)}
    (hHG : H ≤ G) {u v : Fin n} (w : H.Walk u v) (hu : u.val < p) (hv : v.val < p)
    (hw : w.IsPath) (houter_vert : ∃ z ∈ w.support, ¬ z.val < p) :
    ∃ u₁ u₂ : Fin n, u₁.val < p ∧ u₂.val < p ∧ u₁ ≠ u₂ ∧
      (outerGraph p G).Reachable u₁ u₂ := by
  induction w with
  | nil =>
    obtain ⟨z, hz, hnz⟩ := houter_vert
    simp only [Walk.support_nil, List.mem_singleton] at hz
    exact absurd (hz ▸ hu) hnz
  | @cons x y z hxy w' ih =>
    obtain ⟨t, ht, hnt⟩ := houter_vert
    rw [Walk.support_cons, List.mem_cons] at ht
    rcases ht with rfl | ht_w'
    · exact absurd hu hnt
    · by_cases hy : y.val < p
      · exact ih hy hv hw.of_cons ⟨t, ht_w', hnt⟩
      · obtain ⟨u₂, hu₂, hu₂_mem, hyu₂⟩ := exists_prefix_mem_support_of_walk hHG w' hy hv
        have hnodup := hw.support_nodup
        rw [Walk.support_cons, List.nodup_cons] at hnodup
        have hne : x ≠ u₂ := fun heq ↦ hnodup.1 (heq ▸ hu₂_mem)
        have hxy_outer : (outerGraph p G).Adj x y :=
          (outerGraph_adj p G).mpr ⟨hHG hxy, fun h ↦ hy h.2⟩
        exact ⟨x, u₂, hu, hu₂, hne, hxy_outer.reachable.trans hyu₂⟩

/-- If `G` satisfies `IsUnpairedStageSpec p hp G`, then every edge `(a, b)` of `G` with both
endpoints in `{0, ..., p - 1}` is a bridge of `G` (so deleting it leaves `3` components). -/
theorem isBridge_of_isUnpairedStageSpec {n p : ℕ} (hp : 2 ≤ p ∧ p ≤ n)
    {G : SimpleGraph (Fin n)} (hG : IsUnpairedStageSpec p hp G)
    {a b : Fin n} (ha : a.val < p) (hb : b.val < p) (hadj : G.Adj a b) :
    G.IsBridge s(a, b) := by
  rw [SimpleGraph.isBridge_iff]
  intro hreach
  obtain ⟨q, hq⟩ := hreach.exists_isPath
  by_cases hall : ∀ z ∈ q.support, z.val < p
  · have hreachF := reachable_prefix_deleteEdges_of_walk hp.2 ha hb q ha hb hall
    have hfor := ((isUnpairedStageSpec_iff p hp G).mp hG).2.2.1
    have hacyc : (inducedPrefixGraph hp.2 G).IsAcyclic :=
      ((isIncreasingTwoForest_iff hp.1).mp hfor).1
    have hadjF : (inducedPrefixGraph hp.2 G).Adj ⟨a.val, ha⟩ ⟨b.val, hb⟩ := by
      rw [inducedPrefixGraph_adj]
      have hca : Fin.castLE hp.2 ⟨a.val, ha⟩ = a := Fin.ext rfl
      have hcb : Fin.castLE hp.2 ⟨b.val, hb⟩ = b := Fin.ext rfl
      rwa [hca, hcb]
    have hbridge := (SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp hacyc) hadjF
    exact (SimpleGraph.isBridge_iff.mp hbridge) hreachF
  · rw [not_forall] at hall
    obtain ⟨z, hzs⟩ := hall
    rw [not_imp] at hzs
    obtain ⟨u₁, u₂, hu₁, hu₂, hne, hur⟩ :=
      exists_distinct_outer_reachable_of_path (deleteEdges_le _) q ha hb hq ⟨z, hzs.1, hzs.2⟩
    have houter := ((isUnpairedStageSpec_iff p hp G).mp hG).2.2.2
    exact hne (houter u₁ u₂ hu₁ hu₂ hur)

private theorem mem_vfStage_pair_of_notMem {n : ℕ} (hn : 3 ≤ n) {p q : ℕ}
    (hp : 2 ≤ p ∧ p ≤ n) (hq : 2 ≤ q ∧ q ≤ n) (hpq : p ≤ q)
    {α β : Finset (GraphEdge n)}
    (hmem : (α, β) ∈ vfStage hn q hq) (hnot : (α, β) ∉ vfStage hn p hp) :
    ¬ (vfStage hn p hp).IsPaired α ∧
      ¬ (vfStage hn p hp).IsPaired β ∧
      ∃ (u w : Fin n) (hne : u ≠ w), p ≤ w.val ∧ u.val < w.val ∧
        β = insert (edgeMk u w hne) α ∧ edgeMk u w hne ∉ α := by
  refine @Nat.le_induction p
    (fun m _ ↦ ∀ hm : 2 ≤ m ∧ m ≤ n, (α, β) ∈ vfStage hn m hm →
      ¬ (vfStage hn p hp).IsPaired α ∧ ¬ (vfStage hn p hp).IsPaired β ∧
        ∃ (u w : Fin n) (hne : u ≠ w), p ≤ w.val ∧ u.val < w.val ∧
          β = insert (edgeMk u w hne) α ∧ edgeMk u w hne ∉ α)
    (fun _ hmem_p ↦ False.elim (hnot hmem_p))
    (fun m hm_ge ih hm_succ hmem_succ ↦ ?_) q hpq hq hmem
  have hm : 2 ≤ m ∧ m ≤ n := ⟨by omega, by omega⟩
  rw [mem_vfStage_succ_iff hn hm hm_succ] at hmem_succ
  rcases hmem_succ with hprev | ⟨u, hu, _, hnpα, hne_α, hins, _, hnpβ⟩
  · exact ih hm hprev
  · refine ⟨fun hp_α ↦ hnpα (isPaired_vfStage_mono hn hp hm hm_ge hp_α),
      fun hp_β ↦ hnpβ (isPaired_vfStage_mono hn hp hm hm_ge hp_β),
      u, ⟨m, hm_succ.2⟩, by simp [Fin.ext_iff]; omega, hm_ge, hu, hins, hne_α⟩

private theorem inducedPrefixGraph_insert_of_le {n p : ℕ} (hp : p ≤ n)
    (E : Finset (GraphEdge n)) {u w : Fin n} (hw : p ≤ w.val) (hne : u ≠ w) :
    inducedPrefixGraph hp (graphOfEdges (insert (edgeMk u w hne) E)) =
      inducedPrefixGraph hp (graphOfEdges E) := by
  ext a b
  rw [inducedPrefixGraph_adj, inducedPrefixGraph_adj, graphOfEdges_insert_adj]
  simp only [edgeMk_val, Sym2.eq_iff]
  refine ⟨?_, Or.inl⟩
  rintro (h | ⟨-, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩)
  · exact h
  · have := b.isLt; simp only [Fin.val_castLE] at hw; omega
  · have := a.isLt; simp only [Fin.val_castLE] at hw; omega

private theorem inducedPrefixGraph_erase_of_not_both_lt {n p : ℕ} (hp : p ≤ n)
    (E : Finset (GraphEdge n)) {a b : Fin n} (hab : a ≠ b) (hnot : ¬ (a.val < p ∧ b.val < p)) :
    inducedPrefixGraph hp (graphOfEdges (E.erase (edgeMk a b hab))) =
      inducedPrefixGraph hp (graphOfEdges E) := by
  ext x y
  rw [inducedPrefixGraph_adj, inducedPrefixGraph_adj, graphOfEdges_erase_adj]
  refine ⟨And.left, fun h ↦ ⟨h, fun heq ↦ ?_⟩⟩
  rw [edgeMk_val, Sym2.eq_iff] at heq
  have hx := x.isLt
  have hy := y.isLt
  rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    [have h1' := congrArg Fin.val h1; have h1' := congrArg Fin.val h1] <;>
    [have h2' := congrArg Fin.val h2; have h2' := congrArg Fin.val h2] <;>
    simp only [Fin.val_castLE] at h1' h2' <;> omega

private theorem not_isPaired_vfStage_insert_of_outerReach {n p : ℕ} (hn : 3 ≤ n)
    (hp : 2 ≤ p ∧ p ≤ n) {α : Finset (GraphEdge n)}
    (hspec : IsUnpairedStageSpec p hp (graphOfEdges α))
    {u w : Fin n} (hw : p ≤ w.val) (hne : u ≠ w)
    (hur : (outerGraph p (graphOfEdges α)).Reachable u w)
    (hmem : insert (edgeMk u w hne) α ∈ disconnectedGraphComplex n) :
    ¬ (vfStage hn p hp).IsPaired (insert (edgeMk u w hne) α) := by
  rw [not_isPaired_vfStage_iff hn hp hmem, isUnpairedStageSpec_iff]
  have hspec' := (isUnpairedStageSpec_iff p hp (graphOfEdges α)).mp hspec
  have hsup : graphOfEdges (insert (edgeMk u w hne) α) = graphOfEdges α ⊔ edge u w :=
    graphOfEdges_insert α hne
  have hGr : (graphOfEdges α).Reachable u w := hur.mono (outerGraph_le p _)
  have houter_sup : outerGraph p (graphOfEdges α ⊔ edge u w) =
      outerGraph p (graphOfEdges α) ⊔ edge u w := by
    ext a b
    rw [outerGraph_adj, sup_adj, sup_adj, outerGraph_adj, edge_adj]
    refine ⟨fun ⟨h, hnot⟩ ↦ h.imp (fun hG ↦ ⟨hG, hnot⟩) id, ?_⟩
    rintro (⟨hG, hnot⟩ | ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, hab⟩)
    · exact ⟨Or.inl hG, hnot⟩
    · exact ⟨Or.inr ⟨Or.inl ⟨rfl, rfl⟩, hab⟩, fun h ↦ by omega⟩
    · exact ⟨Or.inr ⟨Or.inr ⟨rfl, rfl⟩, hab⟩, fun h ↦ by omega⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hsup, numComponents_sup_edge_of_reachable hGr, hspec'.1]
  · rw [hsup, reachable_sup_edge_of_reachable hGr]
    exact hspec'.2.1
  · rw [inducedPrefixGraph_insert_of_le hp.2 α hw hne]
    exact hspec'.2.2.1
  · intro a b ha hb hr
    rw [hsup, houter_sup, reachable_sup_edge_of_reachable hur] at hr
    exact hspec'.2.2.2 a b ha hb hr

/-! ### 3. Acyclicity of the full discrete vector field $\mathscr{V}$ -/

private theorem not_isHead_vf_alpha {n r : ℕ} (hn : 3 ≤ n) (γ : (vf hn).VPath r)
    (hclosed : γ.IsClosed) (i : Fin (r + 2)) : ¬ (vf hn).IsHead (γ.alpha i) := by
  by_cases hi : i.val = r + 1
  · have hlast : i = Fin.last (r + 1) := Fin.ext hi
    rw [hlast, (VPath.isClosed_iff γ).mp hclosed, ← Fin.castSucc_zero]
    exact γ.not_isHead_alpha_castSucc 0
  · have hcast : i = (⟨i.val, by omega⟩ : Fin (r + 1)).castSucc := Fin.ext rfl
    rw [hcast]
    exact γ.not_isHead_alpha_castSucc ⟨i.val, by omega⟩

private theorem closed_vpath_two_components_of_not_vfTwo {n r : ℕ} (hn : 3 ≤ n)
    (γ : (vf hn).VPath r) (hclosed : γ.IsClosed)
    (hnot_vfTwo : (γ.alpha 0, γ.beta 0) ∉ vfTwo hn) :
    ∀ i : Fin (r + 2),
      numComponents (graphOfEdges (γ.alpha i)) = 2 ∧
        ¬ (graphOfEdges (γ.alpha i)).Reachable ⟨0, by omega⟩ ⟨1, by omega⟩ := by
  let _ : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  let e₀ := edgeZeroOne (by omega : 2 ≤ n)
  have hbase : numComponents (graphOfEdges (γ.alpha 0)) = 2 ∧
      ¬ (graphOfEdges (γ.alpha 0)).Reachable ⟨0, by omega⟩ ⟨1, by omega⟩ := by
    rw [← not_isPaired_vfTwo_iff_of_mem hn (γ.alpha_mem 0), isPaired_def, isTail_def, isHead_def]
    rintro (⟨β, hβ⟩ | ⟨α, hα⟩)
    · have hβ_vf2 : (γ.alpha (0 : Fin (r + 1)).castSucc, β) ∈ vfStage hn 2 ⟨le_rfl, by omega⟩ := by
        rw [Fin.castSucc_zero, vfStage_two]
        exact hβ
      have hβ_vf : (γ.alpha (0 : Fin (r + 1)).castSucc, β) ∈ vf hn :=
        mem_vf_of_mem_vfStage hn ⟨le_rfl, by omega⟩ hβ_vf2
      have hbeq : γ.beta 0 = β := snd_unique (γ.paired 0) hβ_vf
      exact hnot_vfTwo (hbeq ▸ hβ)
    · have hα_vf2 : (α, γ.alpha (0 : Fin (r + 1)).castSucc) ∈ vfStage hn 2 ⟨le_rfl, by omega⟩ := by
        rw [Fin.castSucc_zero, vfStage_two]
        exact hα
      have hα_vf : (α, γ.alpha (0 : Fin (r + 1)).castSucc) ∈ vf hn :=
        mem_vf_of_mem_vfStage hn ⟨le_rfl, by omega⟩ hα_vf2
      have hhead_vf : (vf hn).IsHead (γ.alpha (0 : Fin (r + 1)).castSucc) := by
        rw [isHead_def]
        exact ⟨α, hα_vf⟩
      exact γ.not_isHead_alpha_castSucc 0 hhead_vf
  intro i
  induction i using Fin.induction with
  | zero => exact hbase
  | @succ j ih =>
    obtain ⟨hnum_αj, h01_αj⟩ := ih
    obtain ⟨e, ⟨-, hβ_ins⟩, -⟩ := γ.exists_unique_insert_beta j
    rcases e with ⟨s, hs⟩
    induction s using Sym2.ind with
    | _ a b =>
      have hab : a ≠ b := by simpa using hs
      have hβ_ins' : γ.beta j = insert (edgeMk a b hab) (γ.alpha j.castSucc) := by
        rwa [← graphEdge_eq_edgeMk hs hab]
      have hsup_βj : graphOfEdges (γ.beta j) =
          graphOfEdges (γ.alpha j.castSucc) ⊔ edge a b := by
        rw [hβ_ins']
        exact graphOfEdges_insert (γ.alpha j.castSucc) hab
      have hβj_spec : numComponents (graphOfEdges (γ.beta j)) = 2 ∧
          ¬ (graphOfEdges (γ.beta j)).Reachable ⟨0, by omega⟩ ⟨1, by omega⟩ := by
        by_cases hreach : (graphOfEdges (γ.alpha j.castSucc)).Reachable a b
        · rw [hsup_βj, numComponents_sup_edge_of_reachable hreach,
            reachable_sup_edge_of_reachable hreach]
          exact ⟨hnum_αj, h01_αj⟩
        · have hnum1 : numComponents (graphOfEdges (γ.beta j)) = 1 := by
            have := numComponents_sup_edge_of_not_reachable
              (G := graphOfEdges (γ.alpha j.castSucc)) hreach
            rw [← hsup_βj, hnum_αj] at this
            omega
          have hconn : (graphOfEdges (γ.beta j)).Connected :=
            (connected_iff_numComponents_eq_one _).mpr hnum1
          exact absurd hconn (mem_disconnectedGraphComplex_iff.mp (γ.beta_mem j)).2
      have h01_succ : ¬ (graphOfEdges (γ.alpha j.succ)).Reachable
          ⟨0, by omega⟩ ⟨1, by omega⟩ := fun hr ↦
        hβj_spec.2 (hr.mono (graphOfEdges_mono (γ.next_ssubset j).subset))
      have hnum_succ : numComponents (graphOfEdges (γ.alpha j.succ)) = 2 := by
        by_contra hne2
        have hpaired_vf2 : (vfTwo hn).IsPaired (γ.alpha j.succ) := by
          by_contra hnotp
          rw [not_isPaired_vfTwo_iff_of_mem hn (γ.alpha_mem j.succ)] at hnotp
          exact hne2 hnotp.1
        rw [isPaired_def, isTail_def, isHead_def] at hpaired_vf2
        rcases hpaired_vf2 with ⟨β', htail⟩ | ⟨α', hhead⟩
        · have hex_m : ∃ m : Fin (r + 1), γ.alpha j.succ = γ.alpha m.castSucc := by
            by_cases hlast : j.succ.val = r + 1
            · refine ⟨0, ?_⟩
              rw [show j.succ = Fin.last (r + 1) from Fin.ext hlast,
                (VPath.isClosed_iff γ).mp hclosed, Fin.castSucc_zero]
            · exact ⟨⟨j.succ.val, by omega⟩, rfl⟩
          obtain ⟨m, hm_eq⟩ := hex_m
          rw [hm_eq] at htail
          have htail_s2 : (γ.alpha m.castSucc, β') ∈ vfStage hn 2 ⟨le_rfl, by omega⟩ := by
            rw [vfStage_two]
            exact htail
          have hβ'_vf : (γ.alpha m.castSucc, β') ∈ vf hn :=
            mem_vf_of_mem_vfStage hn ⟨le_rfl, by omega⟩ htail_s2
          have hβm_eq : γ.beta m = β' := snd_unique (γ.paired m) hβ'_vf
          have hm_vf2 : (γ.alpha m.castSucc, γ.beta m) ∈ vfTwo hn := hβm_eq ▸ htail
          have hm_spec := (mem_vfTwo_iff hn).mp hm_vf2
          dsimp only at hm_spec
          have he₀_mem : e₀ ∈ γ.alpha m.succ := by
            refine mem_of_ssubset_insert ?_ (γ.next_card m) (γ.next_ne m)
            rw [← hm_spec.2.2.1]
            exact γ.next_ssubset m
          have hhead_vf2 : ((γ.alpha m.succ).erase e₀, γ.alpha m.succ) ∈ vfTwo hn :=
            (mem_vfTwo_iff hn).mpr ⟨memAug_of_subset (memAug_of_mem (γ.alpha_mem m.succ))
              (Finset.erase_subset _ _), Finset.notMem_erase _ _,
              (Finset.insert_erase he₀_mem).symm, γ.alpha_mem m.succ⟩
          have hhead_s2 : ((γ.alpha m.succ).erase e₀, γ.alpha m.succ) ∈
              vfStage hn 2 ⟨le_rfl, by omega⟩ := by
            rw [vfStage_two]
            exact hhead_vf2
          have hhead_vf : (vf hn).IsHead (γ.alpha m.succ) := by
            rw [isHead_def]
            exact ⟨_, mem_vf_of_mem_vfStage hn ⟨le_rfl, by omega⟩ hhead_s2⟩
          exact not_isHead_vf_alpha hn γ hclosed m.succ hhead_vf
        · have hhead_s2 : (α', γ.alpha j.succ) ∈ vfStage hn 2 ⟨le_rfl, by omega⟩ := by
            rw [vfStage_two]
            exact hhead
          have hhead_vf : (vf hn).IsHead (γ.alpha j.succ) := by
            rw [isHead_def]
            exact ⟨α', mem_vf_of_mem_vfStage hn ⟨le_rfl, by omega⟩ hhead_s2⟩
          exact not_isHead_vf_alpha hn γ hclosed j.succ hhead_vf
      exact ⟨hnum_succ, h01_succ⟩

private theorem closed_vpath_unpaired_stage {n r p : ℕ} (hn : 3 ≤ n) (hp : 2 ≤ p ∧ p ≤ n)
    (γ : (vf hn).VPath r) (hclosed : γ.IsClosed)
    (hnot_vfTwo : (γ.alpha 0, γ.beta 0) ∉ vfTwo hn)
    (hnot_p0 : ¬ (vfStage hn p hp).IsPaired (γ.alpha 0)) :
    (∀ i : Fin (r + 2),
      ¬ (vfStage hn p hp).IsPaired (γ.alpha i) ∧
        inducedPrefixGraph hp.2 (graphOfEdges (γ.alpha i)) =
          inducedPrefixGraph hp.2 (graphOfEdges (γ.alpha 0))) ∧
    (∀ j : Fin (r + 1), ¬ (vfStage hn p hp).IsPaired (γ.beta j)) := by
  have htwo := closed_vpath_two_components_of_not_vfTwo hn γ hclosed hnot_vfTwo
  have halpha : ∀ i : Fin (r + 2),
      ¬ (vfStage hn p hp).IsPaired (γ.alpha i) ∧
        inducedPrefixGraph hp.2 (graphOfEdges (γ.alpha i)) =
          inducedPrefixGraph hp.2 (graphOfEdges (γ.alpha 0)) := by
    intro i
    induction i using Fin.induction with
    | zero => exact ⟨hnot_p0, rfl⟩
    | @succ j ih =>
      obtain ⟨hnp_αj, hF_αj⟩ := ih
      have hp_mem : (γ.alpha j.castSucc, γ.beta j) ∈ vfStage hn n ⟨by omega, le_rfl⟩ :=
        mem_vfStage_of_mem_vf hn (γ.paired j)
      have hp_not_p : (γ.alpha j.castSucc, γ.beta j) ∉ vfStage hn p hp := by
        intro hmem
        apply hnp_αj
        rw [isPaired_def, isTail_def]
        exact Or.inl ⟨γ.beta j, hmem⟩
      obtain ⟨_, hnp_βj, u, w, hne, hw, _, hins_βj, _⟩ :=
        mem_vfStage_pair_of_notMem hn hp ⟨by omega, le_rfl⟩ hp.2 hp_mem hp_not_p
      have hspec_βj : IsUnpairedStageSpec p hp (graphOfEdges (γ.beta j)) :=
        (not_isPaired_vfStage_iff hn hp (γ.beta_mem j)).mp hnp_βj
      have hspec_βj' := (isUnpairedStageSpec_iff p hp _).mp hspec_βj
      have hF_βj : inducedPrefixGraph hp.2 (graphOfEdges (γ.beta j)) =
          inducedPrefixGraph hp.2 (graphOfEdges (γ.alpha 0)) := by
        rw [hins_βj, inducedPrefixGraph_insert_of_le hp.2 _ hw hne, hF_αj]
      obtain ⟨e', ⟨he'_αj, hα_succ_eq⟩, -⟩ := γ.exists_unique_erase_alpha j
      rcases e' with ⟨s', hs'⟩
      induction s' using Sym2.ind with
      | _ a b =>
        have hab : a ≠ b := by simpa using hs'
        have he'_eq : (⟨s(a, b), hs'⟩ : GraphEdge n) = edgeMk a b hab :=
          graphEdge_eq_edgeMk hs' hab
        have he'_βj : edgeMk a b hab ∈ γ.beta j :=
          ((vf hn).ssubset_of_mem (γ.paired j)).subset (he'_eq ▸ he'_αj)
        have hadj_βj : (graphOfEdges (γ.beta j)).Adj a b :=
          (graphOfEdges_adj_of_ne _ hab).mpr he'_βj
        have hnot_lt : ¬ (a.val < p ∧ b.val < p) := by
          rintro ⟨ha, hb⟩
          have hbridge := isBridge_of_isUnpairedStageSpec hp hspec_βj ha hb hadj_βj
          have hnot_reach := SimpleGraph.isBridge_iff.mp hbridge
          have hG_succ : graphOfEdges (γ.alpha j.succ) =
              (graphOfEdges (γ.beta j)).deleteEdges {s(a, b)} := by
            rw [hα_succ_eq, graphOfEdges_erase]
          have hnum3 := numComponents_deleteEdges_of_not_reachable hadj_βj hnot_reach
          rw [← hG_succ, hspec_βj'.1, (htwo j.succ).1] at hnum3
          omega
        have hF_succ : inducedPrefixGraph hp.2 (graphOfEdges (γ.alpha j.succ)) =
            inducedPrefixGraph hp.2 (graphOfEdges (γ.alpha 0)) := by
          rw [hα_succ_eq, he'_eq, inducedPrefixGraph_erase_of_not_both_lt hp.2 _ hab hnot_lt,
            hF_βj]
        have hspec_succ : IsUnpairedStageSpec p hp (graphOfEdges (γ.alpha j.succ)) := by
          rw [isUnpairedStageSpec_iff]
          refine ⟨(htwo j.succ).1, (htwo j.succ).2, ?_, ?_⟩
          · rw [hF_succ, ← hF_βj]
            exact hspec_βj'.2.2.1
          · intro x y hx hy hr
            have hle : outerGraph p (graphOfEdges (γ.alpha j.succ)) ≤
                outerGraph p (graphOfEdges (γ.beta j)) :=
              outerGraph_mono p (graphOfEdges_mono (γ.next_ssubset j).subset)
            exact hspec_βj'.2.2.2 x y hx hy (hr.mono hle)
        exact ⟨(not_isPaired_vfStage_iff hn hp (γ.alpha_mem j.succ)).mpr hspec_succ, hF_succ⟩
  refine ⟨halpha, fun j ↦ ?_⟩
  have hp_mem : (γ.alpha j.castSucc, γ.beta j) ∈ vfStage hn n ⟨by omega, le_rfl⟩ :=
    mem_vfStage_of_mem_vf hn (γ.paired j)
  have hp_not_p : (γ.alpha j.castSucc, γ.beta j) ∉ vfStage hn p hp := by
    intro hmem
    apply (halpha j.castSucc).1
    rw [isPaired_def, isTail_def]
    exact Or.inl ⟨γ.beta j, hmem⟩
  exact (mem_vfStage_pair_of_notMem hn hp ⟨by omega, le_rfl⟩ hp.2 hp_mem hp_not_p).2.1

private theorem closed_vpath_outer_component {n r p : ℕ} (hn : 3 ≤ n) (hp : 2 ≤ p ∧ p ≤ n)
    (γ : (vf hn).VPath r) {j_vtx vk : Fin n} (hj : j_vtx.val < p) (hvk : ¬ vk.val < p)
    (hne : j_vtx ≠ vk) (hβ₀_eq : γ.beta 0 = insert (edgeMk j_vtx vk hne) (γ.alpha 0))
    (hα_unp : ∀ i : Fin (r + 2), ¬ (vfStage hn p hp).IsPaired (γ.alpha i))
    (hβ_unp : ∀ j : Fin (r + 1), ¬ (vfStage hn p hp).IsPaired (γ.beta j)) :
    ∀ i : Fin (r + 2), (outerGraph p (graphOfEdges (γ.alpha i))).Reachable j_vtx vk := by
  have hspec_β : ∀ j : Fin (r + 1), IsUnpairedStageSpec p hp (graphOfEdges (γ.beta j)) :=
    fun j ↦ (not_isPaired_vfStage_iff hn hp (γ.beta_mem j)).mp (hβ_unp j)
  have hspec_α : ∀ i : Fin (r + 2), IsUnpairedStageSpec p hp (graphOfEdges (γ.alpha i)) :=
    fun i ↦ (not_isPaired_vfStage_iff hn hp (γ.alpha_mem i)).mp (hα_unp i)
  have hβ₀_reach : (outerGraph p (graphOfEdges (γ.beta 0))).Reachable j_vtx vk := by
    have hadj : (graphOfEdges (γ.beta 0)).Adj j_vtx vk :=
      (graphOfEdges_adj_of_ne _ hne).mpr (hβ₀_eq ▸ Finset.mem_insert_self _ _)
    exact ((outerGraph_adj p _).mpr ⟨hadj, fun h ↦ hvk h.2⟩).reachable
  have hα₀_reach : (outerGraph p (graphOfEdges (γ.alpha 0))).Reachable j_vtx vk := by
    obtain ⟨u₀, ⟨hu₀, hur₀⟩, _⟩ :=
      exists_unique_outer_vertex_of_isUnpairedStageSpec hp (hspec_α 0) vk
    have hle : outerGraph p (graphOfEdges (γ.alpha 0)) ≤
        outerGraph p (graphOfEdges (γ.beta 0)) :=
      outerGraph_mono p (graphOfEdges_mono (hβ₀_eq ▸ Finset.subset_insert _ _))
    have houter₀ := ((isUnpairedStageSpec_iff p hp _).mp (hspec_β 0)).2.2.2
    have hu₀_eq : u₀ = j_vtx := houter₀ u₀ j_vtx hu₀ hj ((hur₀.mono hle).trans hβ₀_reach.symm)
    exact hu₀_eq ▸ hur₀
  intro i
  induction i using Fin.induction with
  | zero => exact hα₀_reach
  | @succ j ih =>
    have hle_j : outerGraph p (graphOfEdges (γ.alpha j.castSucc)) ≤
        outerGraph p (graphOfEdges (γ.beta j)) :=
      outerGraph_mono p (graphOfEdges_mono ((vf hn).ssubset_of_mem (γ.paired j)).subset)
    have hβj_reach : (outerGraph p (graphOfEdges (γ.beta j))).Reachable j_vtx vk :=
      ih.mono hle_j
    obtain ⟨u', ⟨hu', hur'⟩, _⟩ :=
      exists_unique_outer_vertex_of_isUnpairedStageSpec hp (hspec_α j.succ) vk
    have hle_succ : outerGraph p (graphOfEdges (γ.alpha j.succ)) ≤
        outerGraph p (graphOfEdges (γ.beta j)) :=
      outerGraph_mono p (graphOfEdges_mono (γ.next_ssubset j).subset)
    have houterj := ((isUnpairedStageSpec_iff p hp _).mp (hspec_β j)).2.2.2
    have hu'_eq : u' = j_vtx := houterj u' j_vtx hu' hj ((hur'.mono hle_succ).trans hβj_reach.symm)
    exact hu'_eq ▸ hur'

/-- **Main theorem (Section 5 of `arXiv:2305.08086`)**: the discrete vector field $\mathscr{V}$
(`vf hn`) on `disconnectedGraphComplex n` (`3 ≤ n`) is a gradient discrete vector field. -/
theorem isGradient_vf {n : ℕ} (hn : 3 ≤ n) : (vf hn).IsGradient := by
  classical
  rw [isGradient_def]
  intro r γ₀ hclosed₀
  have hex_not : ∃ i₀ : Fin (r + 1), (γ₀.alpha i₀.castSucc, γ₀.beta i₀) ∉ vfTwo hn := by
    by_contra hall
    push Not at hall
    let γ₂ : (vfTwo hn).VPath r :=
      { alpha := γ₀.alpha
        beta := γ₀.beta
        paired := hall
        next_ssubset := γ₀.next_ssubset
        next_card := γ₀.next_card
        next_ne := γ₀.next_ne }
    have hclosed₂ : γ₂.IsClosed := (VPath.isClosed_iff γ₂).mpr ((VPath.isClosed_iff γ₀).mp hclosed₀)
    exact (isGradient_def _).mp (isGradient_vfTwo hn) r γ₂ hclosed₂
  obtain ⟨i₀, hi₀⟩ := hex_not
  let γ := rotateClosedVPath γ₀ hclosed₀ i₀
  have hclosed : γ.IsClosed := isClosed_rotateClosedVPath γ₀ hclosed₀ i₀
  have hnot_vfTwo : (γ.alpha 0, γ.beta 0) ∉ vfTwo hn := by
    rw [rotateClosedVPath_alpha_zero, rotateClosedVPath_beta_zero]
    exact hi₀
  have hmem_n : (γ.alpha 0, γ.beta 0) ∈ vfStage hn n ⟨by omega, le_rfl⟩ :=
    mem_vfStage_of_mem_vf hn (γ.paired 0)
  have hnot_2 : (γ.alpha 0, γ.beta 0) ∉ vfStage hn 2 ⟨le_rfl, by omega⟩ := by
    rw [vfStage_two]
    exact hnot_vfTwo
  let P : ℕ → Prop := fun m ↦ ∃ hm : 2 ≤ m ∧ m ≤ n, (γ.alpha 0, γ.beta 0) ∈ vfStage hn m hm
  let S : Finset ℕ := (Finset.Icc 2 n).filter P
  have hSn : n ∈ S := Finset.mem_filter.mpr
    ⟨Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, ⟨by omega, le_rfl⟩, hmem_n⟩
  have hk_ex : ∃ k : ℕ, (∃ hk : 2 ≤ k ∧ k ≤ n, (γ.alpha 0, γ.beta 0) ∈ vfStage hn k hk) ∧
      ∀ m : ℕ, 2 ≤ m → m < k →
        ∀ hm : 2 ≤ m ∧ m ≤ n, (γ.alpha 0, γ.beta 0) ∉ vfStage hn m hm := by
    refine ⟨S.min' ⟨n, hSn⟩, (Finset.mem_filter.mp (Finset.min'_mem S ⟨n, hSn⟩)).2,
      fun m hm2 hmlt hm hmem_m ↦ ?_⟩
    have hmS : m ∈ S := Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨hm.1, hm.2⟩, hm, hmem_m⟩
    have hle := Finset.min'_le S m hmS
    omega
  obtain ⟨k, ⟨hk, hpair_k⟩, hk_min⟩ := hk_ex
  have hk3 : 3 ≤ k := by
    by_contra hklt
    have hk2 : k = 2 := by omega
    subst hk2
    exact hnot_2 hpair_k
  obtain ⟨p, rfl⟩ : ∃ p : ℕ, k = p + 1 := ⟨k - 1, by omega⟩
  have hp : 2 ≤ p ∧ p ≤ n := ⟨by omega, by omega⟩
  have hp_not_mem : (γ.alpha 0, γ.beta 0) ∉ vfStage hn p hp :=
    hk_min p hp.1 (Nat.lt_succ_self p) hp
  rw [mem_vfStage_succ_iff hn hp hk] at hpair_k
  rcases hpair_k with hmem_p | ⟨j_vtx, hj, _, hnp_α₀, he_not_α₀, hβ₀_eq, _, _⟩
  · exact hp_not_mem hmem_p
  · let vk : Fin n := ⟨p, hk.2⟩
    let hne : j_vtx ≠ vk := by simp [vk, Fin.ext_iff]; omega
    let e_jk : GraphEdge n := edgeMk j_vtx vk hne
    change e_jk ∉ γ.alpha 0 at he_not_α₀
    change γ.beta 0 = insert e_jk (γ.alpha 0) at hβ₀_eq
    obtain ⟨hα_unp, hβ_unp⟩ :=
      closed_vpath_unpaired_stage hn hp γ hclosed hnot_vfTwo hnp_α₀
    have houter_reach := closed_vpath_outer_component hn hp γ hj
      (by simp [vk]) hne hβ₀_eq (fun i ↦ (hα_unp i).1) hβ_unp
    obtain ⟨y, ⟨hy_α₀, hα₁_eq⟩, _⟩ := γ.exists_unique_erase_alpha 0
    have h0_cast : (0 : Fin (r + 1)).castSucc = 0 := Fin.castSucc_zero
    have h0_succ : (0 : Fin (r + 1)).succ = 1 :=
      Fin.ext (by simp [Nat.mod_eq_of_lt (by omega : 1 < r + 2)])
    rw [h0_cast] at hy_α₀
    rw [h0_succ] at hα₁_eq
    obtain ⟨ℓ, hℓ2, hℓr, he_not_ℓ, hmin_ℓ, herase_ℓ⟩ :=
      observation_first_exit γ hclosed he_not_α₀ hβ₀_eq hy_α₀ hα₁_eq
    let prev : Fin (r + 1) := ⟨ℓ.val - 1, by omega⟩
    have hprev_succ : prev.succ = ℓ := Fin.ext (by simp [prev]; omega)
    have he_prev : e_jk ∈ γ.alpha prev.castSucc :=
      hmin_ℓ prev.castSucc (by simp only [Fin.val_castSucc, prev]; omega)
        (by simp only [Fin.val_castSucc, prev]; omega)
    have he_βprev : e_jk ∈ γ.beta prev :=
      ((vf hn).ssubset_of_mem (γ.paired prev)).subset he_prev
    have hαℓ_eq : γ.alpha ℓ = (γ.beta prev).erase e_jk := herase_ℓ (by omega)
    have hβprev_eq : γ.beta prev = insert e_jk (γ.alpha ℓ) := by
      rw [hαℓ_eq, Finset.insert_erase he_βprev]
    have hspec_ℓ : IsUnpairedStageSpec p hp (graphOfEdges (γ.alpha ℓ)) :=
      (not_isPaired_vfStage_iff hn hp (γ.alpha_mem ℓ)).mp (hα_unp ℓ).1
    have hnp_βprev : ¬ (vfStage hn p hp).IsPaired (γ.beta prev) := by
      rw [hβprev_eq]
      exact not_isPaired_vfStage_insert_of_outerReach hn hp hspec_ℓ (by simp [vk]) hne
        (houter_reach ℓ) (hβprev_eq ▸ γ.beta_mem prev)
    have hpair_ℓ : (γ.alpha ℓ, γ.beta prev) ∈ vfStage hn (p + 1) hk := by
      rw [mem_vfStage_succ_iff hn hp hk]
      exact Or.inr ⟨j_vtx, hj, γ.alpha_mem ℓ, (hα_unp ℓ).1, he_not_ℓ, hβprev_eq,
        γ.beta_mem prev, hnp_βprev⟩
    have hpair_vf : (γ.alpha ℓ, γ.beta prev) ∈ vf hn :=
      mem_vf_of_mem_vfStage hn hk hpair_ℓ
    have heq_prev : γ.alpha ℓ = γ.alpha prev.castSucc :=
      fst_unique hpair_vf (γ.paired prev)
    rw [← hprev_succ] at heq_prev
    exact γ.next_ne prev heq_prev

end Papers.arxiv_2305_08086
