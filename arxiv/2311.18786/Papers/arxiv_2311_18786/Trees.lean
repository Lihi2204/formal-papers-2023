module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Fabian, Patrick Morris, Tibor Szabó,
   "Slow graph bootstrap percolation II: Accelerating properties", arXiv:2311.18786,
   https://arxiv.org/abs/2311.18786. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.BootstrapPercolation.Basic
public import PaperLib.Combinatorics.SimpleGraph.BootstrapPercolation.TreeCover
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.UniversalVerts

import PaperLib.Combinatorics.SimpleGraph.BootstrapPercolation.Structural
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Constant-Time Graph Bootstrap Percolation for Trees

This module formalizes the constant-time upper bound for $T$-bootstrap percolation on any finite
tree $T$ on $t$ vertices (`M_T(n) ≤ (t^2 + 6 t + 60) / 8` for all `n ≥ 2 t`), together with the
supporting structural lemmas:

1. **Single-vertex replacement and almost-universal cover vertices**:
   `SimpleGraph.bootstrapStep_adj_of_tree_replace` replaces one vertex of a copy of `T` by an
   outside vertex `x'` to force an edge at the next step;
   `SimpleGraph.adj_bootstrapIter_of_mem_minVertexCover` iterates this along a rooted non-leaf
   minimum vertex cover `U` so that after `⌈height_z(T) / 2⌉` steps every vertex in `φ(U)` is
   adjacent to every vertex outside `Set.range φ`.
2. **Exact universal-vertex growth step**:
   `SimpleGraph.exists_new_universal_of_exact_universal_card` shows that whenever `2 ≤ δ`,
   `δ' ≤ δ - 2`, and a non-stable host graph `G` with `|V(T)| ≤ |V(G)|` has exactly `|U| + δ'`
   universal vertices, `G.bootstrapStep T` acquires a new universal vertex.
3. **Many universal vertices before stabilization**:
   `SimpleGraph.exists_many_universal_of_lt_bootstrapTime` proves that if the `T`-process on `G`
   (with `2 * |V(T)| ≤ |V(G)|`) has not stabilized by time
   `i* = 1 + 3 * ⌈height_z(T) / 2⌉ + μ + δ`, then `G.bootstrapIter T i*` contains at least
   `|U| + δ - 2` universal vertices.
4. **Main tree running-time bound**:
   `SimpleGraph.maxBootstrapTime_tree_le_nat` and `SimpleGraph.maxBootstrapTime_tree_le` combine
   the star case (`T.diam ≤ 2`) with the diameter-midpoint root selection (`3 ≤ T.diam`),
   averaging over the diametral path to obtain `h * δ ≤ t`, and deduce
   `8 * maxBootstrapTime T n ≤ t ^ 2 + 6 * t + 60` for `2 * t ≤ n`.

## Main declarations

- `SimpleGraph.bootstrapStep_adj_of_tree_replace`
- `SimpleGraph.adj_bootstrapIter_of_mem_minVertexCover`
- `SimpleGraph.exists_new_universal_of_exact_universal_card`
- `SimpleGraph.exists_many_universal_of_lt_bootstrapTime`
- `SimpleGraph.maxBootstrapTime_tree_le_nat`
- `SimpleGraph.maxBootstrapTime_tree_le`

## Source correspondence

Corresponds to `Paper_II.tex` (§1 `\label{thm:trees}` and §3
`\label{sec:trees}`):
- `\label{obs:trees_core}`: `SimpleGraph.bootstrapStep_adj_of_tree_replace`.
- `\label{lem:trees_almostuniversal}`: `SimpleGraph.adj_bootstrapIter_of_mem_minVertexCover`.
- `\label{clm:trees_finaliteration}`: `SimpleGraph.exists_new_universal_of_exact_universal_card`.
- `\label{prop:tree_many_univ}`: `SimpleGraph.exists_many_universal_of_lt_bootstrapTime`.
- `\label{thm:trees}`: `SimpleGraph.maxBootstrapTime_tree_le_nat`,
  `SimpleGraph.maxBootstrapTime_tree_le`.

## Formalization Notes

- In `\label{clm:trees_finaliteration}` (`Paper_II.tex`), the copy `T_0 ⊆ G_{i+1}` completed at
  step `i + 1` may be missing one edge `s(a_0, b_0)` from `G_i`, so at most one vertex of
  `φ(U) \ U*` loses one outside-`U*` `G_i`-neighbor; this weakens the edge lower bound by `1` to
  `(δ* + 3) * k - 1 ≤ k + |B| - 1`, which still gives `(δ* + 2) * k ≤ k + δ*`, contradicting
  `k ≥ 1`.
- In `\label{prop:tree_many_univ}` (`Paper_II.tex`), the stage decomposition
  `i* = (1 + 2 ⌈height_z(T)/2⌉) + (μ + 1) + (1 + ⌈height_z(T)/2⌉) + (δ - 2)` requires `δ ≥ 2`.
  When `δ = 1`, Stage (i) already makes `U_1 = φ_1(U)` complete-bipartite to `V(G) \ U_1` at time
  `1 + 2 ⌈height_z(T)/2⌉`, after which one further step makes every vertex of `V(G) \ U_1`
  universal, yielding `n - |U| ≥ |U| ≥ |U| + δ - 2` universal vertices by time
  `2 + 2 ⌈height_z(T)/2⌉ ≤ i*`.
- In Stage (ii) of `\label{prop:tree_many_univ}` (`Paper_II.tex`), the `T[U]`-process on `U_1`
  starts from `G_{t_1}[U_1]` with `t_1 = 1 + 2 ⌈height_z(T)/2⌉`, so a copy `φ_2` with
  `φ_2(U) ≠ U_1` occurs at some `i_2 ∈ [t_1 + 1, t_1 + μ + 1]`.
-/

@[expose] public section

open scoped Finset

namespace SimpleGraph

/-! ### 1. Single-Vertex Replacement and Almost-Universal Cover Vertices -/

section CoreAndAlmostUniversal

variable {V W : Type*}

/-- Replacing a single vertex `x` of a copy `φ : T.Copy G` by an outside vertex `x' ∉ Set.range φ`
adjacent in `G` to all `T`-neighbors of `x` except `y` forces `(G.bootstrapStep T).Adj x' (φ y)`.
-/
theorem bootstrapStep_adj_of_tree_replace {G : SimpleGraph V} {T : SimpleGraph W}
    (φ : T.Copy G) {x y : W} {x' : V} (hx' : x' ∉ Set.range φ) (hxy : T.Adj x y)
    (hnb : ∀ z : W, T.Adj x z → z ≠ y → G.Adj x' (φ z)) :
    (G.bootstrapStep T).Adj x' (φ y) := by
  classical
  let ψFun : W → V := fun w ↦ if w = x then x' else φ w
  have hψ_inj : Function.Injective ψFun := fun a b hab ↦ by
    dsimp only [ψFun] at hab
    split_ifs at hab with ha hb hb
    · exact ha.trans hb.symm
    · exact absurd ⟨b, hab.symm⟩ hx'
    · exact absurd ⟨a, hab⟩ hx'
    · exact φ.injective hab
  refine bootstrapStep_adj.mpr (.inr ⟨x, y, hxy, ⟨ψFun, hψ_inj⟩, by simp [ψFun],
    by simp [ψFun, hxy.ne'], fun a b hab hne ↦ ?_⟩)
  dsimp only [Function.Embedding.coeFn_mk, ψFun]
  by_cases ha : a = x
  · subst ha; simp only [↓reduceIte, hab.ne']
    exact hnb b hab (fun hb ↦ hne (by simp [hb]))
  · by_cases hb : b = x
    · subst hb; simp only [ha, ↓reduceIte]
      exact (hnb a hab.symm (fun ha' ↦ hne (by simp [ha', Sym2.eq_swap]))).symm
    · simp only [ha, hb, ↓reduceIte]
      exact φ.toHom.map_adj hab

/-- Given a finite tree `T` with root `z`, a vertex cover `U` characterized by
`v ∈ U ↔ ∃ c, hT.IsChild z v c ∧ c ∉ U`, and a copy `φ : T.Copy (G.bootstrapIter T i₀)`, at time
`i₀ + (hT.treeHeight z + 1) / 2` every vertex `φ u` (`u ∈ U`) is adjacent to every vertex outside
`Set.range φ`. -/
theorem adj_bootstrapIter_of_mem_minVertexCover [Finite W] {G : SimpleGraph V} {T : SimpleGraph W}
    (hT : T.IsTree) {z : W} {U : Finset W} (hU_cov : T.IsVertexCover (U : Set W))
    (hU_child : ∀ v : W, v ∈ U ↔ ∃ c : W, hT.IsChild z v c ∧ c ∉ U)
    {i₀ : ℕ} (φ : T.Copy (G.bootstrapIter T i₀)) {u : W} (hu : u ∈ U)
    {w : V} (hw : w ∉ Set.range φ) :
    (G.bootstrapIter T (i₀ + (hT.treeHeight z + 1) / 2)).Adj (φ u) w := by
  have hind : ∀ k : ℕ, ∀ u' ∈ U, hT.treeHeightAt z u' ≤ 2 * k →
      (G.bootstrapIter T (i₀ + k)).Adj (φ u') w := by
    intro k
    induction k with
    | zero =>
      intro u' hu' hht
      obtain ⟨v, huv, -⟩ := (hU_child u').mp hu'
      have hpos := hT.treeHeightAt_add_one_le_of_isChild huv
      omega
    | succ k ih =>
      intro u' hu' hht
      obtain ⟨v, huv, hvU⟩ := (hU_child u').mp hu'
      let φk : T.Copy (G.bootstrapIter T (i₀ + k)) :=
        (Copy.ofLE _ _ (G.bootstrapIter_mono_nat T (Nat.le_add_right i₀ k))).comp φ
      have hnb : ∀ c : W, T.Adj v c → c ≠ u' → (G.bootstrapIter T (i₀ + k)).Adj w (φk c) := by
        intro c hvc hcu
        have hchild_vc : hT.IsChild z v c := by
          rcases (hT.adj_iff_isChild_or_isChild (o := z)).mp hvc with h1 | h2
          · exact h1
          · exact absurd (h2.unique_parent huv) hcu
        have hcU : c ∈ U := (hU_cov hvc).resolve_left hvU
        have hht1 := hT.treeHeightAt_add_one_le_of_isChild hchild_vc
        have hht2 := hT.treeHeightAt_add_one_le_of_isChild huv
        exact (ih c hcU (by omega)).symm
      rw [← Nat.add_assoc, bootstrapIter_succ]
      exact (bootstrapStep_adj_of_tree_replace φk hw huv.adj.symm hnb).symm
  have hle : hT.treeHeightAt z u ≤ 2 * ((hT.treeHeight z + 1) / 2) := by
    have := hT.treeHeightAt_le_treeHeight z u; omega
  exact hind ((hT.treeHeight z + 1) / 2) u hu hle

end CoreAndAlmostUniversal

/-! ### 2. Embedding Combinators and Exact Universal-Vertex Growth -/

section UniversalGrowth

variable {V W : Type*}

private def unionEmbedding [DecidableEq W] {A C : Finset W}
    (f : A ↪ V) (g : C ↪ V) (hfg : ∀ (a : A) (c : C), f a ≠ g c) : ↥(A ∪ C) ↪ V :=
  ⟨fun x ↦ if hx : x.1 ∈ A then f ⟨x.1, hx⟩
    else g ⟨x.1, (Finset.mem_union.mp x.2).resolve_left hx⟩, by
    rintro ⟨x, hx⟩ ⟨y, hy⟩ heq; dsimp only at heq; apply Subtype.ext
    split_ifs at heq with hxA hyA hyA
    · exact congrArg (Subtype.val : A → W) (f.injective heq)
    · exact absurd heq (hfg _ _)
    · exact absurd heq.symm (hfg _ _)
    · exact congrArg (Subtype.val : C → W) (g.injective heq)⟩

private lemma unionEmbedding_left [DecidableEq W] {A C : Finset W}
    (f : A ↪ V) (g : C ↪ V) (hfg : ∀ (a : A) (c : C), f a ≠ g c)
    {x : W} (hx : x ∈ A) (hAC : x ∈ A ∪ C) :
    unionEmbedding f g hfg ⟨x, hAC⟩ = f ⟨x, hx⟩ := by
  change (if hx' : x ∈ A then f ⟨x, hx'⟩ else _) = f ⟨x, hx⟩
  simp [hx]

private lemma unionEmbedding_right [DecidableEq W] {A C : Finset W}
    (hdisj : Disjoint A C) (f : A ↪ V) (g : C ↪ V) (hfg : ∀ (a : A) (c : C), f a ≠ g c)
    {x : W} (hx : x ∈ C) (hAC : x ∈ A ∪ C) :
    unionEmbedding f g hfg ⟨x, hAC⟩ = g ⟨x, hx⟩ := by
  have hxA : x ∉ A := Finset.disjoint_right.mp hdisj hx
  change (if hx' : x ∈ A then f ⟨x, hx'⟩ else g ⟨x, _⟩) = g ⟨x, hx⟩
  simp [hxA]

private lemma exists_extend_embedding [Fintype W] {A : Finset W}
    (f : A ↪ V) {B : Finset V} (hdisj : ∀ a : A, f a ∉ B)
    (hcard : Fintype.card W - A.card ≤ B.card) :
    ∃ φ : W ↪ V, (∀ x (hx : x ∈ A), φ x = f ⟨x, hx⟩) ∧ (∀ x, x ∉ A → φ x ∈ B) := by
  classical
  have hcard' : (Finset.univ \ A).card ≤ B.card := by
    rwa [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
  obtain ⟨B', hB'sub, hB'card⟩ := Finset.exists_subset_card_eq hcard'
  let e : ↥(Finset.univ \ A) ≃ B' := Fintype.equivOfCardEq (by
    rw [Fintype.card_coe, Fintype.card_coe, hB'card])
  let φFun : W → V := fun x ↦
    if hx : x ∈ A then f ⟨x, hx⟩ else (e ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩⟩).1
  have hφ_in : ∀ x (hx : x ∈ A), φFun x = f ⟨x, hx⟩ := fun x hx ↦ by simp [φFun, hx]
  have hφ_out : ∀ x (hx : x ∉ A),
      φFun x = (e ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩⟩).1 :=
    fun x hx ↦ by simp [φFun, hx]
  have hφ_out_mem : ∀ x, x ∉ A → φFun x ∈ B := fun x hx ↦ by
    rw [hφ_out x hx]; exact hB'sub (e _).2
  have hφ_inj : Function.Injective φFun := fun x₁ x₂ heq ↦ by
    by_cases hx₁ : x₁ ∈ A <;> by_cases hx₂ : x₂ ∈ A
    · rw [hφ_in x₁ hx₁, hφ_in x₂ hx₂] at heq; exact congrArg Subtype.val (f.injective heq)
    · rw [hφ_in x₁ hx₁] at heq; exact absurd (heq ▸ hφ_out_mem x₂ hx₂) (hdisj ⟨x₁, hx₁⟩)
    · rw [hφ_in x₂ hx₂] at heq; exact absurd (heq.symm ▸ hφ_out_mem x₁ hx₁) (hdisj ⟨x₂, hx₂⟩)
    · rw [hφ_out x₁ hx₁, hφ_out x₂ hx₂] at heq
      exact congrArg Subtype.val (e.injective (Subtype.ext heq))
  exact ⟨⟨φFun, hφ_inj⟩, hφ_in, hφ_out_mem⟩

private def pairEmbedding [DecidableEq W] {u₀ w₀ : W} (huw : u₀ ≠ w₀) {v w : V} (hvw : v ≠ w) :
    ↥({u₀, w₀} : Finset W) ↪ V :=
  ⟨fun x ↦ if x.1 = u₀ then v else w, by
    rintro ⟨a, ha⟩ ⟨b, hb⟩ heq; dsimp only at heq; apply Subtype.ext
    rcases Finset.mem_insert.mp ha with rfl | ha' <;>
      rcases Finset.mem_insert.mp hb with rfl | hb'
    · rfl
    · simp only [Finset.mem_singleton] at hb'; subst hb'
      simp only [↓reduceIte, huw.symm] at heq; exact absurd heq hvw
    · simp only [Finset.mem_singleton] at ha'; subst ha'
      simp only [↓reduceIte, huw.symm] at heq; exact absurd heq.symm hvw
    · simp only [Finset.mem_singleton] at ha' hb'; exact ha'.trans hb'.symm⟩

private lemma pairEmbedding_fst [DecidableEq W] {u₀ w₀ : W} (huw : u₀ ≠ w₀) {v w : V}
    (hvw : v ≠ w) (h : u₀ ∈ ({u₀, w₀} : Finset W)) :
    pairEmbedding huw hvw ⟨u₀, h⟩ = v := by
  change (if u₀ = u₀ then v else w) = v; simp

private lemma pairEmbedding_snd [DecidableEq W] {u₀ w₀ : W} (huw : u₀ ≠ w₀) {v w : V}
    (hvw : v ≠ w) (h : w₀ ∈ ({u₀, w₀} : Finset W)) :
    pairEmbedding huw hvw ⟨w₀, h⟩ = w := by
  change (if w₀ = u₀ then v else w) = w; simp [huw.symm]

private lemma pairEmbedding_mem [DecidableEq W] {u₀ w₀ : W} (huw : u₀ ≠ w₀) {v w : V}
    (hvw : v ≠ w) (a : ↥({u₀, w₀} : Finset W)) :
    pairEmbedding huw hvw a = v ∨ pairEmbedding huw hvw a = w := by
  change (if a.1 = u₀ then v else w) = v ∨ (if a.1 = u₀ then v else w) = w
  split_ifs <;> simp

private lemma bootstrapStep_adj_of_universal_and_neighbors [Fintype V] [Fintype W]
    {G : SimpleGraph V} {T : SimpleGraph W} {U : Finset W}
    (hU_cov : T.IsVertexCover (U : Set W)) {u₀ w₀ : W} (hu₀ : u₀ ∈ U)
    (hu₀w₀ : T.Adj u₀ w₀) (hw₀U : w₀ ∉ U) {v w : V} (hvw : v ≠ w) (hnot : ¬ G.Adj v w)
    {A₁ A₂ : Finset V} (hA₁_univ : ∀ x ∈ A₁, G.IsUniversal x) (hA₁_card : A₁.card = U.card - 1)
    (hA₂_adj : ∀ x ∈ A₂, G.Adj v x)
    (hA₂_card : A₂.card = (T.neighborSet u₀ \ (U : Set W)).ncard - 1)
    (hdisj : Disjoint A₁ A₂) (hn : Fintype.card W ≤ Fintype.card V) :
    (G.bootstrapStep T).Adj v w := by
  classical
  have hw₀_mem : w₀ ∈ T.neighborFinset u₀ \ U :=
    Finset.mem_sdiff.mpr ⟨(T.mem_neighborFinset u₀ w₀).mpr hu₀w₀, hw₀U⟩
  have hncard_eq : (T.neighborSet u₀ \ (U : Set W)).ncard = (T.neighborFinset u₀ \ U).card := by
    have hcoe : ((T.neighborFinset u₀ \ U : Finset W) : Set W) =
        T.neighborSet u₀ \ (U : Set W) := by
      ext x; simp
    rw [← hcoe, Set.ncard_coe_finset]
  let P : Finset W := {u₀, w₀}
  let U_rest : Finset W := U.erase u₀
  let N₀ : Finset W := (T.neighborFinset u₀ \ U).erase w₀
  let e₁ : U_rest ≃ A₁ := Fintype.equivOfCardEq (by
    rw [Fintype.card_coe, Fintype.card_coe, Finset.card_erase_of_mem hu₀, hA₁_card])
  let e₂ : N₀ ≃ A₂ := Fintype.equivOfCardEq (by
    rw [Fintype.card_coe, Fintype.card_coe, Finset.card_erase_of_mem hw₀_mem, hA₂_card, hncard_eq])
  let f₀ : P ↪ V := pairEmbedding hu₀w₀.ne hvw
  let f₁ : U_rest ↪ V := e₁.toEmbedding.trans (Function.Embedding.subtype _)
  let f₂ : N₀ ↪ V := e₂.toEmbedding.trans (Function.Embedding.subtype _)
  have hf₀_mem : ∀ a : P, f₀ a = v ∨ f₀ a = w := pairEmbedding_mem hu₀w₀.ne hvw
  have hv_not_A₁ : v ∉ A₁ := fun hv ↦ hnot (hA₁_univ v hv hvw)
  have hw_not_A₁ : w ∉ A₁ := fun hw ↦ hnot (hA₁_univ w hw hvw.symm).symm
  have hv_not_A₂ : v ∉ A₂ := fun hv ↦ G.loopless.irrefl v (hA₂_adj v hv)
  have hw_not_A₂ : w ∉ A₂ := fun hw ↦ hnot (hA₂_adj w hw)
  have hdisj_PU : Disjoint P U_rest := by
    rw [Finset.disjoint_left]; intro x hxP hxU
    rcases Finset.mem_insert.mp hxP with rfl | hx
    · exact (Finset.mem_erase.mp hxU).1 rfl
    · rw [Finset.mem_singleton.mp hx] at hxU; exact hw₀U (Finset.mem_of_mem_erase hxU)
  let f₀₁ : ↥(P ∪ U_rest) ↪ V := unionEmbedding f₀ f₁ fun a c heq ↦ by
    rcases hf₀_mem a with h | h <;> rw [h] at heq
    · exact hv_not_A₁ (heq ▸ (e₁ c).2)
    · exact hw_not_A₁ (heq ▸ (e₁ c).2)
  have hdisj_PUN : Disjoint (P ∪ U_rest) N₀ := by
    rw [Finset.disjoint_left]; intro x hx hxN
    have hxU : x ∉ U := (Finset.mem_sdiff.mp (Finset.mem_erase.mp hxN).2).2
    rcases Finset.mem_union.mp hx with hxP | hxU'
    · rcases Finset.mem_insert.mp hxP with rfl | hxw
      · exact hxU hu₀
      · exact (Finset.mem_erase.mp hxN).1 (Finset.mem_singleton.mp hxw)
    · exact hxU (Finset.mem_of_mem_erase hxU')
  let f₀₁₂ : ↥((P ∪ U_rest) ∪ N₀) ↪ V := unionEmbedding f₀₁ f₂ fun a c heq ↦ by
    by_cases ha : a.1 ∈ P
    · rw [unionEmbedding_left f₀ f₁ _ ha a.2] at heq
      rcases hf₀_mem ⟨a.1, ha⟩ with h | h <;> rw [h] at heq
      · exact hv_not_A₂ (heq ▸ (e₂ c).2)
      · exact hw_not_A₂ (heq ▸ (e₂ c).2)
    · have haU : a.1 ∈ U_rest := (Finset.mem_union.mp a.2).resolve_left ha
      rw [unionEmbedding_right hdisj_PU f₀ f₁ _ haU a.2] at heq
      have hval : (e₁ ⟨a.1, haU⟩).1 = (e₂ c).1 := heq
      exact Finset.disjoint_left.mp hdisj (e₁ ⟨a.1, haU⟩).2 (hval ▸ (e₂ c).2)
  let used : Finset V := insert v (insert w (A₁ ∪ A₂))
  have hS_card : ((P ∪ U_rest) ∪ N₀).card = used.card := by
    have hU_pos : 1 ≤ U.card := Finset.one_le_card.mpr ⟨u₀, hu₀⟩
    have hN_pos : 1 ≤ (T.neighborFinset u₀ \ U).card := Finset.one_le_card.mpr ⟨w₀, hw₀_mem⟩
    rw [Finset.card_union_of_disjoint hdisj_PUN, Finset.card_union_of_disjoint hdisj_PU,
      Finset.card_pair hu₀w₀.ne, Finset.card_erase_of_mem hu₀, Finset.card_erase_of_mem hw₀_mem,
      Finset.card_insert_of_notMem (by simp [hvw, hv_not_A₁, hv_not_A₂]),
      Finset.card_insert_of_notMem (by simp [hw_not_A₁, hw_not_A₂]),
      Finset.card_union_of_disjoint hdisj, hA₁_card, hA₂_card, hncard_eq]
    omega
  have hf_used : ∀ a : ↥((P ∪ U_rest) ∪ N₀), f₀₁₂ a ∈ used := by
    intro a; by_cases ha1 : a.1 ∈ P ∪ U_rest
    · rw [unionEmbedding_left f₀₁ f₂ _ ha1 a.2]
      by_cases haP : a.1 ∈ P
      · rw [unionEmbedding_left f₀ f₁ _ haP ha1]
        rcases hf₀_mem ⟨a.1, haP⟩ with h | h <;> rw [h] <;> simp [used]
      · have haU : a.1 ∈ U_rest := (Finset.mem_union.mp ha1).resolve_left haP
        rw [unionEmbedding_right hdisj_PU f₀ f₁ _ haU ha1]
        exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (Finset.mem_union_left _ (e₁ ⟨a.1, haU⟩).2))
    · have haN : a.1 ∈ N₀ := (Finset.mem_union.mp a.2).resolve_left ha1
      rw [unionEmbedding_right hdisj_PUN f₀₁ f₂ _ haN a.2]
      exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_union_right _ (e₂ ⟨a.1, haN⟩).2))
  have hcard_rem : Fintype.card W - ((P ∪ U_rest) ∪ N₀).card ≤ (Finset.univ \ used).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, ← hS_card]; omega
  obtain ⟨φ, hφ_in, -⟩ := exists_extend_embedding f₀₁₂
    (fun a hm ↦ (Finset.mem_sdiff.mp hm).2 (hf_used a)) hcard_rem
  have hφ_u₀ : φ u₀ = v := by
    have h1 : u₀ ∈ P := Finset.mem_insert_self _ _
    have h2 : u₀ ∈ P ∪ U_rest := Finset.mem_union_left _ h1
    rw [hφ_in u₀ (Finset.mem_union_left _ h2), unionEmbedding_left f₀₁ f₂ _ h2,
      unionEmbedding_left f₀ f₁ _ h1]
    exact pairEmbedding_fst hu₀w₀.ne hvw h1
  have hφ_w₀ : φ w₀ = w := by
    have h1 : w₀ ∈ P := Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    have h2 : w₀ ∈ P ∪ U_rest := Finset.mem_union_left _ h1
    rw [hφ_in w₀ (Finset.mem_union_left _ h2), unionEmbedding_left f₀₁ f₂ _ h2,
      unionEmbedding_left f₀ f₁ _ h1]
    exact pairEmbedding_snd hu₀w₀.ne hvw h1
  have hφ_U : ∀ {x : W}, x ∈ U_rest → φ x ∈ A₁ := fun {x} hx ↦ by
    have h2 : x ∈ P ∪ U_rest := Finset.mem_union_right _ hx
    rw [hφ_in x (Finset.mem_union_left _ h2), unionEmbedding_left f₀₁ f₂ _ h2,
      unionEmbedding_right hdisj_PU f₀ f₁ _ hx]; exact (e₁ ⟨x, hx⟩).2
  have hφ_N : ∀ {x : W}, x ∈ N₀ → φ x ∈ A₂ := fun {x} hx ↦ by
    rw [hφ_in x (Finset.mem_union_right _ hx), unionEmbedding_right hdisj_PUN f₀₁ f₂ _ hx]
    exact (e₂ ⟨x, hx⟩).2
  refine bootstrapStep_adj.mpr (.inr ⟨u₀, w₀, hu₀w₀, φ, hφ_u₀, hφ_w₀, fun x y hxy hne ↦ ?_⟩)
  by_cases hxU : x ∈ U_rest
  · exact hA₁_univ (φ x) (hφ_U hxU) (φ.injective.ne hxy.ne)
  · by_cases hyU : y ∈ U_rest
    · exact (hA₁_univ (φ y) (hφ_U hyU) (φ.injective.ne hxy.ne')).symm
    · rcases hU_cov hxy with hx | hy
      · have hxu : x = u₀ := by by_contra h; exact hxU (Finset.mem_erase.mpr ⟨h, hx⟩)
        subst hxu
        have hyN : y ∈ N₀ := Finset.mem_erase.mpr ⟨fun h ↦ hne (by simp [h]),
          Finset.mem_sdiff.mpr ⟨(T.mem_neighborFinset x y).mpr hxy,
            fun h ↦ hyU (Finset.mem_erase.mpr ⟨hxy.ne', h⟩)⟩⟩
        rw [hφ_u₀]; exact hA₂_adj (φ y) (hφ_N hyN)
      · have hyu : y = u₀ := by by_contra h; exact hyU (Finset.mem_erase.mpr ⟨h, hy⟩)
        subst hyu
        have hxN : x ∈ N₀ := Finset.mem_erase.mpr ⟨fun h ↦ hne (by simp [h, Sym2.eq_swap]),
          Finset.mem_sdiff.mpr ⟨(T.mem_neighborFinset y x).mpr hxy.symm,
            fun h ↦ hxU (Finset.mem_erase.mpr ⟨hxy.ne, h⟩)⟩⟩
        rw [hφ_u₀]; exact (hA₂_adj (φ x) (hφ_N hxN)).symm

private lemma bootstrapStep_eq_top_of_universalVerts_ge [Fintype V] [Fintype W]
    {G : SimpleGraph V} {T : SimpleGraph W} {U : Finset W}
    (hU_cov : T.IsVertexCover (U : Set W)) {δ : ℕ} (hδ1 : 1 ≤ δ)
    (hδ_att : ∃ u ∈ U, (T.neighborSet u \ (U : Set W)).ncard = δ)
    (hn : Fintype.card W ≤ Fintype.card V)
    (huniv : U.card + δ - 2 ≤ G.universalVerts.ncard) :
    G.bootstrapStep T = ⊤ := by
  classical
  obtain ⟨u₀, hu₀, hu₀_card⟩ := hδ_att
  obtain ⟨w₀, hw₀_adj, hw₀U⟩ : ∃ w₀ : W, T.Adj u₀ w₀ ∧ w₀ ∉ U :=
    (Set.ncard_pos (Set.toFinite _)).mp (by omega : 0 < (T.neighborSet u₀ \ (U : Set W)).ncard)
  let Ustar : Finset V := Finset.univ.filter G.IsUniversal
  have hUstar_card : U.card + δ - 2 ≤ Ustar.card := by
    have hcoe : (Ustar : Set V) = G.universalVerts := by ext x; simp [Ustar, universalVerts]
    rwa [← hcoe, Set.ncard_coe_finset] at huniv
  have hU_pos : 1 ≤ U.card := Finset.one_le_card.mpr ⟨u₀, hu₀⟩
  refine eq_top_iff.mpr fun v w hvw ↦ ?_
  by_cases hadj : G.Adj v w
  · exact le_bootstrapStep G T hadj
  obtain ⟨A₁, hA₁_sub, hA₁_card⟩ := Finset.exists_subset_card_eq (s := Ustar)
    (by omega : U.card - 1 ≤ Ustar.card)
  obtain ⟨A₂, hA₂_sub, hA₂_card⟩ := Finset.exists_subset_card_eq (s := Ustar \ A₁) (by
    rw [Finset.card_sdiff_of_subset hA₁_sub, hA₁_card]; omega : δ - 1 ≤ (Ustar \ A₁).card)
  exact bootstrapStep_adj_of_universal_and_neighbors hU_cov hu₀ hw₀_adj hw₀U hvw hadj
    (fun x hx ↦ (Finset.mem_filter.mp (hA₁_sub hx)).2) hA₁_card
    (fun x hx ↦ by
      have hxU := (Finset.mem_filter.mp (Finset.mem_sdiff.mp (hA₂_sub hx)).1).2
      exact (hxU (fun h ↦ hadj ((h ▸ hxU) hvw))).symm)
    (by omega) (Finset.disjoint_of_subset_right hA₂_sub disjoint_sdiff_self_right) hn

private lemma sum_inter_add_one_le_of_acyclic [Fintype W] [DecidableEq W]
    {T : SimpleGraph W} [DecidableRel T.Adj] (hT : T.IsAcyclic)
    {A B : Finset W} (hA : A.Nonempty) (hdisj : Disjoint A B) :
    (∑ u ∈ A, (T.neighborFinset u ∩ B).card) + 1 ≤ A.card + B.card := by
  classical
  let S : Finset W := A ∪ B
  let T' : SimpleGraph S := T.induce (S : Set W)
  have hS_ne : Nonempty S := let ⟨a, ha⟩ := hA; ⟨⟨a, Finset.mem_union_left B ha⟩⟩
  have hacyc_bound : T'.edgeSet.ncard + 1 ≤ Nat.card S :=
    (hT.induce (S : Set W)).ncard_edgeSet_add_one_le_card
  have hcard_S : Nat.card S = A.card + B.card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_coe, Finset.card_union_of_disjoint hdisj]
  let P : Finset (W × W) := A.biUnion fun u ↦ (T.neighborFinset u ∩ B).image fun w ↦ (u, w)
  have hP_card : P.card = ∑ u ∈ A, (T.neighborFinset u ∩ B).card := by
    rw [Finset.card_biUnion]
    · exact Finset.sum_congr rfl fun u _ ↦
        Finset.card_image_of_injective _ fun _ _ h ↦ (Prod.mk.inj h).2
    · intro u₁ _ u₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro p hp₁ hp₂
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hp₁
      obtain ⟨_, _, heq⟩ := Finset.mem_image.mp hp₂
      exact hne (Prod.mk.inj heq).1.symm
  have hP_le : P.card ≤ T'.edgeFinset.card := by
    let f : (W × W) → Sym2 S := fun p ↦
      if h : p.1 ∈ S ∧ p.2 ∈ S then s(⟨p.1, h.1⟩, ⟨p.2, h.2⟩) else s(hS_ne.some, hS_ne.some)
    refine Finset.card_le_card_of_injOn f (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ heq ↦ ?_)
    · obtain ⟨u, huA, hmem⟩ := Finset.mem_biUnion.mp hp
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hmem
      obtain ⟨huw, hwB⟩ := Finset.mem_inter.mp hw
      have hS : u ∈ S ∧ w ∈ S := ⟨Finset.mem_union_left B huA, Finset.mem_union_right A hwB⟩
      rw [Finset.mem_coe, mem_edgeFinset]
      dsimp only [f]; simp only [hS]
      exact (T.mem_neighborFinset u w).mp huw
    · obtain ⟨u₁, hu₁A, hmem₁⟩ := Finset.mem_biUnion.mp hp₁
      obtain ⟨w₁, hw₁, rfl⟩ := Finset.mem_image.mp hmem₁
      obtain ⟨_, hw₁B⟩ := Finset.mem_inter.mp hw₁
      obtain ⟨u₂, hu₂A, hmem₂⟩ := Finset.mem_biUnion.mp hp₂
      obtain ⟨w₂, hw₂, rfl⟩ := Finset.mem_image.mp hmem₂
      obtain ⟨_, hw₂B⟩ := Finset.mem_inter.mp hw₂
      have hS₁ : u₁ ∈ S ∧ w₁ ∈ S := ⟨Finset.mem_union_left B hu₁A, Finset.mem_union_right A hw₁B⟩
      have hS₂ : u₂ ∈ S ∧ w₂ ∈ S := ⟨Finset.mem_union_left B hu₂A, Finset.mem_union_right A hw₂B⟩
      dsimp only [f] at heq
      simp only [hS₁, hS₂] at heq
      rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Prod.ext (congrArg Subtype.val h1) (congrArg Subtype.val h2)
      · have hval : u₁ = w₂ := congrArg Subtype.val h1
        exact absurd (hval ▸ hw₂B) (Finset.disjoint_left.mp hdisj hu₁A)
  have hncard_eq : T'.edgeSet.ncard = T'.edgeFinset.card := by
    rw [← Set.ncard_coe_finset, coe_edgeFinset]
  omega

/-- Single-step universal-vertex creation: if `T` is a finite tree with vertex cover `U` whose
minimum outside-`U` degree `δ ≥ 2` is attained in `U`, `δ' ≤ δ - 2`,
`Fintype.card W ≤ Fintype.card V`, and a non-`T`-stable graph `G` on `V` has exactly `U.card + δ'`
universal vertices, then `G.bootstrapStep T` acquires a new universal vertex. -/
theorem exists_new_universal_of_exact_universal_card [Fintype V] [Fintype W]
    {G : SimpleGraph V} {T : SimpleGraph W} (hT : T.IsTree) {U : Finset W}
    (hU_cov : T.IsVertexCover (U : Set W)) {δ δ' : ℕ}
    (hδ_min : ∀ u ∈ U, δ ≤ (T.neighborSet u \ (U : Set W)).ncard)
    (hδ_att : ∃ u ∈ U, (T.neighborSet u \ (U : Set W)).ncard = δ)
    (hδ2 : 2 ≤ δ) (hδ' : δ' ≤ δ - 2) (hn : Fintype.card W ≤ Fintype.card V)
    (huniv : G.universalVerts.ncard = U.card + δ') (hne : G ≠ G.bootstrapStep T) :
    ∃ v : V, ¬ G.IsUniversal v ∧ (G.bootstrapStep T).IsUniversal v := by
  classical
  let Ustar : Finset V := Finset.univ.filter G.IsUniversal
  have hUstar_card : Ustar.card = U.card + δ' := by
    have hcoe : (Ustar : Set V) = G.universalVerts := by ext x; simp [Ustar, universalVerts]
    rwa [← hcoe, Set.ncard_coe_finset] at huniv
  have hδ_fmin : ∀ u ∈ U, δ ≤ (T.neighborFinset u \ U).card := fun u hu ↦ by
    have hcoe : ((T.neighborFinset u \ U : Finset W) : Set W) = T.neighborSet u \ (U : Set W) := by
      ext x; simp
    have hle := hδ_min u hu; rwa [← hcoe, Set.ncard_coe_finset] at hle
  obtain ⟨u₀, hu₀, hu₀_ncard⟩ := hδ_att
  by_cases hex : ∃ v : V, v ∉ Ustar ∧ δ - δ' - 2 ≤ (G.neighborFinset v \ Ustar).card
  · obtain ⟨v, hv_not, hv_deg⟩ := hex
    have hv_notU : ¬ G.IsUniversal v :=
      fun h ↦ hv_not (Finset.mem_filter.mpr ⟨Finset.mem_univ v, h⟩)
    obtain ⟨w₀, hw₀_adj, hw₀U⟩ : ∃ w₀ : W, T.Adj u₀ w₀ ∧ w₀ ∉ U :=
      (Set.ncard_pos (Set.toFinite _)).mp (by omega : 0 < (T.neighborSet u₀ \ (U : Set W)).ncard)
    refine ⟨v, hv_notU, fun w hvw ↦ ?_⟩
    by_cases hadj : G.Adj v w
    · exact le_bootstrapStep G T hadj
    have hU_pos : 1 ≤ U.card := Finset.one_le_card.mpr ⟨u₀, hu₀⟩
    obtain ⟨A₁, hA₁_sub, hA₁_card⟩ := Finset.exists_subset_card_eq (s := Ustar)
      (by omega : U.card - 1 ≤ Ustar.card)
    obtain ⟨A₃, hA₃_sub, hA₃_card⟩ := Finset.exists_subset_card_eq hv_deg
    let A₂ : Finset V := (Ustar \ A₁) ∪ A₃
    have hdisj_23 : Disjoint (Ustar \ A₁) A₃ :=
      Finset.disjoint_of_subset_right hA₃_sub (Finset.disjoint_of_subset_left Finset.sdiff_subset
        disjoint_sdiff_self_right)
    have hA₂_card : A₂.card = (T.neighborSet u₀ \ (U : Set W)).ncard - 1 := by
      rw [Finset.card_union_of_disjoint hdisj_23, Finset.card_sdiff_of_subset hA₁_sub,
        hUstar_card, hA₁_card, hA₃_card, hu₀_ncard]; omega
    exact bootstrapStep_adj_of_universal_and_neighbors hU_cov hu₀ hw₀_adj hw₀U hvw hadj
      (fun x hx ↦ (Finset.mem_filter.mp (hA₁_sub hx)).2) hA₁_card
      (fun x hx ↦ by
        rcases Finset.mem_union.mp hx with hx1 | hx3
        · have hxU := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hx1).1).2
          have hxv : x ≠ v := fun h ↦ hv_notU (h ▸ hxU)
          exact (hxU hxv).symm
        · exact (G.mem_neighborFinset v x).mp (Finset.mem_sdiff.mp (hA₃_sub hx3)).1)
      hA₂_card
      (Finset.disjoint_union_right.mpr ⟨disjoint_sdiff_self_right,
        Finset.disjoint_of_subset_right hA₃_sub
          (Finset.disjoint_of_subset_left hA₁_sub disjoint_sdiff_self_right)⟩) hn
  · exfalso
    push Not at hex
    obtain ⟨p, q, hpq1, hpq0⟩ : ∃ p q : V, (G.bootstrapStep T).Adj p q ∧ ¬ G.Adj p q := by
      by_contra! hall; exact hne (le_antisymm (le_bootstrapStep G T) fun x y h ↦ hall x y h)
    rw [bootstrapStep_adj] at hpq1
    rcases hpq1 with hG | ⟨a₀, b₀, hab₀, φ, rfl, rfl, hφ⟩
    · exact hpq0 hG
    let S : Finset W := Finset.univ.filter fun w ↦ φ w ∈ Ustar
    let A : Finset W := U \ S
    let B : Finset W := S \ U
    have hA_ne : A.Nonempty := by
      have ha₀ : a₀ ∉ S := fun ha ↦
        hpq0 ((Finset.mem_filter.mp (Finset.mem_filter.mp ha).2).2 (φ.injective.ne hab₀.ne))
      have hb₀ : b₀ ∉ S := fun hb ↦
        hpq0 ((Finset.mem_filter.mp (Finset.mem_filter.mp hb).2).2 (φ.injective.ne hab₀.ne')).symm
      rcases hU_cov hab₀ with haU | hbU
      exacts [⟨a₀, Finset.mem_sdiff.mpr ⟨haU, ha₀⟩⟩, ⟨b₀, Finset.mem_sdiff.mpr ⟨hbU, hb₀⟩⟩]
    have hA_pos : 1 ≤ A.card := Finset.one_le_card.mpr hA_ne
    have hδ_gap : δ' + 3 ≤ δ := by
      obtain ⟨u, huA⟩ := hA_ne
      have hlt := hex (φ u) (fun hm ↦ (Finset.mem_sdiff.mp huA).2
        (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hm⟩))
      omega
    have hB_le : B.card ≤ A.card + δ' := by
      have hS_le : S.card ≤ Ustar.card := by
        rw [← Finset.card_image_of_injective S φ.injective]
        exact Finset.card_le_card fun x hx ↦ by
          obtain ⟨w, hwS, rfl⟩ := Finset.mem_image.mp hx; exact (Finset.mem_filter.mp hwS).2
      have h1 : B.card + (S ∩ U).card = S.card := Finset.card_sdiff_add_card_inter S U
      have h2 : A.card + (U ∩ S).card = U.card := Finset.card_sdiff_add_card_inter U S
      rw [Finset.inter_comm] at h1; omega
    have hsplit_u : ∀ u ∈ A,
        ((T.neighborFinset u \ U) \ S).card + (T.neighborFinset u ∩ B).card =
          (T.neighborFinset u \ U).card := fun u _ ↦ by
      have heq : (T.neighborFinset u \ U) ∩ S = T.neighborFinset u ∩ B := by
        ext w; simp only [B, Finset.mem_inter, Finset.mem_sdiff]; tauto
      rw [← heq]; exact Finset.card_sdiff_add_card_inter _ _
    let u_bad : W := if a₀ ∈ U ∧ b₀ ∉ U then a₀ else b₀
    have hu_good : ∀ u ∈ A, u ≠ u_bad → δ' + 3 ≤ (T.neighborFinset u ∩ B).card := by
      intro u huA hne_bad
      have huU : u ∈ U := (Finset.mem_sdiff.mp huA).1
      have hlt_u : (G.neighborFinset (φ u) \ Ustar).card ≤ δ - δ' - 3 := by
        have := hex (φ u) (fun hm ↦ (Finset.mem_sdiff.mp huA).2
          (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hm⟩)); omega
      have hsub : ((T.neighborFinset u \ U) \ S).image φ ⊆ G.neighborFinset (φ u) \ Ustar := by
        intro x hx; obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨hw_out, hw_notS⟩ := Finset.mem_sdiff.mp hw
        obtain ⟨huw, hwU⟩ := Finset.mem_sdiff.mp hw_out
        have hne_e : s(u, w) ≠ s(a₀, b₀) := fun heq ↦ by
          rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact hne_bad (by simp [u_bad, h1 ▸ huU, h2 ▸ hwU, h1])
          · have hnot_ab : ¬ (a₀ ∈ U ∧ b₀ ∉ U) := fun h ↦ hwU (h2 ▸ h.1)
            exact hne_bad (by simp [u_bad, hnot_ab, h1])
        exact Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset (φ u) (φ w)).mpr
          (hφ ((T.mem_neighborFinset u w).mp huw) hne_e),
          fun hm ↦ hw_notS (Finset.mem_filter.mpr ⟨Finset.mem_univ w, hm⟩)⟩
      have hout_le : ((T.neighborFinset u \ U) \ S).card ≤ δ - δ' - 3 := by
        rw [← Finset.card_image_of_injective _ φ.injective]
        exact (Finset.card_le_card hsub).trans hlt_u
      have hsp := hsplit_u u huA; have hmin := hδ_fmin u huU; omega
    have hbad_all : ∀ u ∈ A, δ' + 2 ≤ (T.neighborFinset u ∩ B).card := by
      intro u huA
      have huU : u ∈ U := (Finset.mem_sdiff.mp huA).1
      have hlt_u : (G.neighborFinset (φ u) \ Ustar).card ≤ δ - δ' - 3 := by
        have := hex (φ u) (fun hm ↦ (Finset.mem_sdiff.mp huA).2
          (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hm⟩)); omega
      let w_bad : W := if u = a₀ then b₀ else a₀
      have hsub : (((T.neighborFinset u \ U) \ S).erase w_bad).image φ ⊆
          G.neighborFinset (φ u) \ Ustar := by
        intro x hx; obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨hw_ne, hw_mem⟩ := Finset.mem_erase.mp hw
        obtain ⟨hw_out, hw_notS⟩ := Finset.mem_sdiff.mp hw_mem
        obtain ⟨huw, _⟩ := Finset.mem_sdiff.mp hw_out
        have hne_e : s(u, w) ≠ s(a₀, b₀) := fun heq ↦ by
          rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact hw_ne (by simp [w_bad, h1, h2])
          · exact hw_ne (by simp [w_bad, h1, h2, hab₀.ne'])
        exact Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset (φ u) (φ w)).mpr
          (hφ ((T.mem_neighborFinset u w).mp huw) hne_e),
          fun hm ↦ hw_notS (Finset.mem_filter.mpr ⟨Finset.mem_univ w, hm⟩)⟩
      have herase_le : (((T.neighborFinset u \ U) \ S).erase w_bad).card ≤ δ - δ' - 3 := by
        rw [← Finset.card_image_of_injective _ φ.injective]
        exact (Finset.card_le_card hsub).trans hlt_u
      have hpred := Finset.pred_card_le_card_erase (s := (T.neighborFinset u \ U) \ S) (a := w_bad)
      have hsp := hsplit_u u huA; have hmin := hδ_fmin u huU; omega
    have hsum_lb : (δ' + 3) * A.card ≤ (∑ u ∈ A, (T.neighborFinset u ∩ B).card) + 1 := by
      by_cases hmem : u_bad ∈ A
      · rw [← Finset.add_sum_erase A (fun u ↦ (T.neighborFinset u ∩ B).card) hmem]
        have h1 : (A.erase u_bad).card * (δ' + 3) ≤
            ∑ u ∈ A.erase u_bad, (T.neighborFinset u ∩ B).card := by
          calc (A.erase u_bad).card * (δ' + 3) = ∑ _ ∈ A.erase u_bad, (δ' + 3) := by simp
            _ ≤ ∑ u ∈ A.erase u_bad, (T.neighborFinset u ∩ B).card := Finset.sum_le_sum fun u hu ↦
                hu_good u (Finset.mem_of_mem_erase hu) (Finset.mem_erase.mp hu).1
        have h2 := hbad_all u_bad hmem; have h3 := Finset.card_erase_add_one hmem; nlinarith
      · have h1 : A.card * (δ' + 3) ≤ ∑ u ∈ A, (T.neighborFinset u ∩ B).card := by
          calc A.card * (δ' + 3) = ∑ _ ∈ A, (δ' + 3) := by simp
            _ ≤ ∑ u ∈ A, (T.neighborFinset u ∩ B).card := Finset.sum_le_sum fun u hu ↦
                hu_good u hu (fun h ↦ hmem (h ▸ hu))
        nlinarith
    have hdisj_AB : Disjoint A B := by
      rw [Finset.disjoint_left]; intro w hwA hwB
      exact (Finset.mem_sdiff.mp hwB).2 (Finset.mem_sdiff.mp hwA).1
    have hsum_ub := sum_inter_add_one_le_of_acyclic hT.isAcyclic hA_ne hdisj_AB
    nlinarith

end UniversalGrowth

/-! ### 3. Many Universal Vertices Before Stabilization -/

section ManyUniversal

variable {V W : Type*}

private lemma exists_copy_bootstrapIter_one_of_ne {G : SimpleGraph V} {T : SimpleGraph W}
    (hne : G.bootstrapIter T 0 ≠ G.bootstrapIter T 1) :
    Nonempty (T.Copy (G.bootstrapIter T 1)) := by
  obtain ⟨u, v, huv1, huv0⟩ : ∃ u v : V, (G.bootstrapIter T 1).Adj u v ∧ ¬ G.Adj u v := by
    by_contra! hall; exact hne (le_antisymm (le_bootstrapStep G T) fun x y h ↦ hall x y h)
  rw [bootstrapIter_succ, bootstrapIter_zero, bootstrapStep_adj] at huv1
  rcases huv1 with hG | ⟨a, b, hab, φ, rfl, rfl, hφ⟩
  · exact absurd hG huv0
  refine ⟨⟨⟨φ, fun {x y} hxy ↦ ?_⟩, φ.injective⟩⟩
  by_cases heq : s(x, y) = s(a, b)
  · rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact bootstrapStep_adj.mpr (.inr ⟨x, y, hab, φ, rfl, rfl, hφ⟩)
    · exact (bootstrapStep_adj.mpr (.inr ⟨y, x, hab, φ, rfl, rfl, hφ⟩)).symm
  · exact le_bootstrapStep G T (hφ hxy heq)

private lemma stage1_complete_bipartite [Fintype V] [Fintype W] [DecidableEq V]
    {G : SimpleGraph V} {T : SimpleGraph W} (hT : T.IsTree) {z : W} {U : Finset W}
    (hU_cov : T.IsVertexCover (U : Set W))
    (hU_child : ∀ v : W, v ∈ U ↔ ∃ c : W, hT.IsChild z v c ∧ c ∉ U)
    (hn : 2 * Fintype.card W ≤ Fintype.card V) (φ₁ : T.Copy (G.bootstrapIter T 1))
    {u₁ w : V} (hu₁ : u₁ ∈ U.image φ₁) (hw : w ∉ U.image φ₁) :
    (G.bootstrapIter T (1 + 2 * ((hT.treeHeight z + 1) / 2))).Adj u₁ w := by
  classical
  set h : ℕ := (hT.treeHeight z + 1) / 2
  obtain ⟨u, huU, rfl⟩ := Finset.mem_image.mp hu₁
  by_cases hrange : w ∈ Set.range φ₁
  · obtain ⟨x, rfl⟩ := hrange
    have hxU : x ∉ U := fun hx ↦ hw (Finset.mem_image_of_mem φ₁ hx)
    have hcard_lt : (Finset.univ.image φ₁).card < Fintype.card V := by
      have hpos : 1 ≤ Fintype.card W := Fintype.card_pos_iff.mpr ⟨u⟩
      have hcard_eq : (Finset.univ.image φ₁).card = (Finset.univ : Finset W).card :=
        Finset.card_image_of_injective _ φ₁.injective
      rw [hcard_eq, Finset.card_univ]; omega
    obtain ⟨w', hw'⟩ : ∃ w' : V, w' ∉ Set.range φ₁ := by
      obtain ⟨w', hw'⟩ := Finset.card_pos.mp (by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]; omega :
        0 < (Finset.univ \ Finset.univ.image φ₁).card)
      refine ⟨w', fun ⟨y, hy⟩ ↦ (Finset.mem_sdiff.mp hw').2
        (hy ▸ Finset.mem_image_of_mem φ₁ (Finset.mem_univ y))⟩
    let ψFun : W → V := fun y ↦ if y = x then w' else φ₁ y
    have hψ_inj : Function.Injective ψFun := fun a b hab ↦ by
      dsimp only [ψFun] at hab
      split_ifs at hab with ha hb hb
      · exact ha.trans hb.symm
      · exact absurd ⟨b, hab.symm⟩ hw'
      · exact absurd ⟨a, hab⟩ hw'
      · exact φ₁.injective hab
    let ψ : T.Copy (G.bootstrapIter T (1 + h)) := ⟨⟨ψFun, fun {a b} hab ↦ by
      dsimp only [ψFun]
      by_cases ha : a = x
      · subst ha; simp only [↓reduceIte, hab.ne']
        exact (adj_bootstrapIter_of_mem_minVertexCover hT hU_cov hU_child φ₁
          ((hU_cov hab).resolve_left hxU) hw').symm
      · by_cases hb : b = x
        · subst hb; simp only [ha, ↓reduceIte]
          exact adj_bootstrapIter_of_mem_minVertexCover hT hU_cov hU_child φ₁
            ((hU_cov hab).resolve_right hxU) hw'
        · simp only [ha, hb, ↓reduceIte]
          exact G.bootstrapIter_mono_nat T (Nat.le_add_right 1 h) (φ₁.toHom.map_adj hab)⟩,
      hψ_inj⟩
    have hφx_not : φ₁ x ∉ Set.range ψ := by
      rintro ⟨y, hy⟩; change (if y = x then w' else φ₁ y) = φ₁ x at hy
      split_ifs at hy with hyx
      · exact hw' ⟨x, hy.symm⟩
      · exact hyx (φ₁.injective hy)
    have hψu : ψ u = φ₁ u := by
      change (if u = x then w' else φ₁ u) = φ₁ u
      simp [show u ≠ x from fun h ↦ hxU (h ▸ huU)]
    have hadj := adj_bootstrapIter_of_mem_minVertexCover hT hU_cov hU_child ψ huU hφx_not
    rw [hψu, show 1 + h + h = 1 + 2 * h by omega] at hadj; exact hadj
  · exact G.bootstrapIter_mono_nat T (by omega : 1 + h ≤ 1 + 2 * h)
      (adj_bootstrapIter_of_mem_minVertexCover hT hU_cov hU_child φ₁ huU hrange)

private lemma exists_many_universal_of_delta_eq_one [Fintype V] [Fintype W]
    {G : SimpleGraph V} {T : SimpleGraph W} (hT : T.IsTree) {z : W} {U : Finset W}
    (hU_cov : T.IsVertexCover (U : Set W))
    (hU_child : ∀ v : W, v ∈ U ↔ ∃ c : W, hT.IsChild z v c ∧ c ∉ U)
    (hδ_att : ∃ u ∈ U, (T.neighborSet u \ (U : Set W)).ncard = 1)
    (hn : 2 * Fintype.card W ≤ Fintype.card V) (φ₁ : T.Copy (G.bootstrapIter T 1)) :
    U.card + 1 - 2 ≤
      (G.bootstrapIter T (1 + 3 * ((hT.treeHeight z + 1) / 2) +
        maxBootstrapTime (T.induce (U : Set W)) U.card + 1)).universalVerts.ncard := by
  classical
  set h : ℕ := (hT.treeHeight z + 1) / 2
  set t₁ : ℕ := 1 + 2 * h
  set i_star : ℕ := 1 + 3 * h + maxBootstrapTime (T.induce (U : Set W)) U.card + 1
  set U₁ : Finset V := U.image φ₁
  have hU₁_card : U₁.card = U.card :=
    Finset.card_image_of_injective U (fun _ _ h ↦ φ₁.injective h)
  obtain ⟨u₀, hu₀, hu₀_ncard⟩ := hδ_att
  have hu₀_fcard : (T.neighborFinset u₀ \ U).card = 1 := by
    have hcoe : ((T.neighborFinset u₀ \ U : Finset W) : Set W) =
        T.neighborSet u₀ \ (U : Set W) := by
      ext x; simp
    rwa [← hcoe, Set.ncard_coe_finset] at hu₀_ncard
  obtain ⟨w₀, hw₀_eq⟩ := Finset.card_eq_one.mp hu₀_fcard
  have hw₀_mem : w₀ ∈ T.neighborFinset u₀ \ U := by rw [hw₀_eq]; exact Finset.mem_singleton_self w₀
  have hu₀w₀ : T.Adj u₀ w₀ := (T.mem_neighborFinset u₀ w₀).mp (Finset.mem_sdiff.mp hw₀_mem).1
  have hw₀U : w₀ ∉ U := (Finset.mem_sdiff.mp hw₀_mem).2
  have hbipart : ∀ u₁ ∈ U₁, ∀ w ∉ U₁, (G.bootstrapIter T t₁).Adj u₁ w :=
    fun u₁ hu₁ w hw ↦ stage1_complete_bipartite hT hU_cov hU_child hn φ₁ hu₁ hw
  have hall_univ : ∀ x : V, x ∉ U₁ → (G.bootstrapIter T (t₁ + 1)).IsUniversal x := by
    intro x hxU₁ y hxy
    by_cases hyU₁ : y ∈ U₁
    · exact le_bootstrapStep _ _ (hbipart y hyU₁ x hxU₁).symm
    let P : Finset W := {u₀, w₀}
    let U_rest : Finset W := U.erase u₀
    have hdisj_PU : Disjoint P U_rest := by
      rw [Finset.disjoint_left]; intro a haP haU
      rcases Finset.mem_insert.mp haP with rfl | ha
      · exact (Finset.mem_erase.mp haU).1 rfl
      · rw [Finset.mem_singleton.mp ha] at haU; exact hw₀U (Finset.mem_of_mem_erase haU)
    let f₀ : P ↪ V := pairEmbedding hu₀w₀.ne hxy
    let f₁ : U_rest ↪ V := ⟨fun a ↦ φ₁ a.1, fun a b h ↦ Subtype.ext (φ₁.injective h)⟩
    let f : ↥(P ∪ U_rest) ↪ V := unionEmbedding f₀ f₁ fun a c heq ↦ by
      have hc : φ₁ c.1 ∈ U₁ := Finset.mem_image_of_mem φ₁ (Finset.mem_of_mem_erase c.2)
      rcases pairEmbedding_mem hu₀w₀.ne hxy a with h | h <;> rw [h] at heq
      · exact hxU₁ (heq ▸ hc)
      · exact hyU₁ (heq ▸ hc)
    let B : Finset V := Finset.univ \ insert x (insert y U₁)
    have hdisj_B : ∀ a : ↥(P ∪ U_rest), f a ∉ B := fun a hm ↦ by
      have hnot := (Finset.mem_sdiff.mp hm).2
      by_cases haP : a.1 ∈ P
      · rw [unionEmbedding_left f₀ f₁ _ haP a.2] at hnot
        rcases pairEmbedding_mem hu₀w₀.ne hxy ⟨a.1, haP⟩ with h | h <;>
          rw [h] at hnot <;> simp at hnot
      · have haU : a.1 ∈ U_rest := (Finset.mem_union.mp a.2).resolve_left haP
        rw [unionEmbedding_right hdisj_PU f₀ f₁ _ haU a.2] at hnot
        exact hnot (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (Finset.mem_image_of_mem φ₁ (Finset.mem_of_mem_erase haU))))
    have hcard_B : Fintype.card W - (P ∪ U_rest).card ≤ B.card := by
      have hU_pos : 1 ≤ U.card := Finset.one_le_card.mpr ⟨u₀, hu₀⟩
      have hPU_card : (P ∪ U_rest).card = U.card + 1 := by
        rw [Finset.card_union_of_disjoint hdisj_PU, Finset.card_pair hu₀w₀.ne,
          Finset.card_erase_of_mem hu₀]; omega
      have hB_card : B.card = Fintype.card V - (U.card + 2) := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
          Finset.card_insert_of_notMem (by simp [hxy, hxU₁]),
          Finset.card_insert_of_notMem hyU₁, hU₁_card]
      have h2W : 2 ≤ Fintype.card W := by
        have hpair : ({u₀, w₀} : Finset W).card ≤ Fintype.card W := Finset.card_le_univ _
        rwa [Finset.card_pair hu₀w₀.ne] at hpair
      rw [hPU_card, hB_card]; omega
    obtain ⟨φ, hφ_in, hφ_out⟩ := exists_extend_embedding f hdisj_B hcard_B
    have hφ_u₀ : φ u₀ = x := by
      have h1 : u₀ ∈ P := Finset.mem_insert_self _ _
      rw [hφ_in u₀ (Finset.mem_union_left _ h1), unionEmbedding_left f₀ f₁ _ h1]
      exact pairEmbedding_fst hu₀w₀.ne hxy h1
    have hφ_w₀ : φ w₀ = y := by
      have h1 : w₀ ∈ P := Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      rw [hφ_in w₀ (Finset.mem_union_left _ h1), unionEmbedding_left f₀ f₁ _ h1]
      exact pairEmbedding_snd hu₀w₀.ne hxy h1
    have hφ_U : ∀ {u : W}, u ∈ U_rest → φ u = φ₁ u := fun {u} hu ↦ by
      rw [hφ_in u (Finset.mem_union_right _ hu), unionEmbedding_right hdisj_PU f₀ f₁ _ hu]; rfl
    have hφ_notU₁ : ∀ {w : W}, w ∉ U_rest → φ w ∉ U₁ := fun {w} hw ↦ by
      by_cases hwP : w ∈ P
      · rcases Finset.mem_insert.mp hwP with rfl | hxw
        · rwa [hφ_u₀]
        · rw [Finset.mem_singleton.mp hxw, hφ_w₀]; exact hyU₁
      · have hnot : w ∉ P ∪ U_rest := by simp [hwP, hw]
        exact fun hm ↦ (Finset.mem_sdiff.mp (hφ_out w hnot)).2
          (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
    rw [bootstrapIter_succ]
    refine bootstrapStep_adj.mpr (.inr ⟨u₀, w₀, hu₀w₀, φ, hφ_u₀, hφ_w₀, fun a b hab hne ↦ ?_⟩)
    by_cases ha : a ∈ U_rest
    · rw [hφ_U ha]
      by_cases hb : b ∈ U_rest
      · rw [hφ_U hb]; exact G.bootstrapIter_mono_nat T (by omega : 1 ≤ t₁) (φ₁.toHom.map_adj hab)
      · exact hbipart (φ₁ a) (Finset.mem_image_of_mem φ₁ (Finset.mem_of_mem_erase ha))
          (φ b) (hφ_notU₁ hb)
    · by_cases hb : b ∈ U_rest
      · rw [hφ_U hb]
        exact (hbipart (φ₁ b) (Finset.mem_image_of_mem φ₁ (Finset.mem_of_mem_erase hb))
          (φ a) (hφ_notU₁ ha)).symm
      · exfalso; rcases hU_cov hab with haU | hbU
        · have hau : a = u₀ := by by_contra h; exact ha (Finset.mem_erase.mpr ⟨h, haU⟩)
          subst hau
          have hb_mem : b ∈ T.neighborFinset a \ U := Finset.mem_sdiff.mpr
            ⟨(T.mem_neighborFinset a b).mpr hab, fun h ↦ hb (Finset.mem_erase.mpr ⟨hab.ne', h⟩)⟩
          rw [hw₀_eq, Finset.mem_singleton] at hb_mem; exact hne (by simp [hb_mem])
        · have hbu : b = u₀ := by by_contra h; exact hb (Finset.mem_erase.mpr ⟨h, hbU⟩)
          subst hbu
          have ha_mem : a ∈ T.neighborFinset b \ U := Finset.mem_sdiff.mpr
            ⟨(T.mem_neighborFinset b a).mpr hab.symm, fun h ↦ ha (Finset.mem_erase.mpr ⟨hab.ne, h⟩)⟩
          rw [hw₀_eq, Finset.mem_singleton] at ha_mem; exact hne (by simp [ha_mem, Sym2.eq_swap])
  have hsub : ((Finset.univ \ U₁ : Finset V) : Set V) ⊆ (G.bootstrapIter T i_star).universalVerts :=
    fun x hx y hxy ↦ G.bootstrapIter_mono_nat T (by omega : t₁ + 1 ≤ i_star)
      (hall_univ x (Finset.mem_sdiff.mp (Finset.mem_coe.mp hx)).2 hxy)
  have hcard_le := Set.ncard_le_ncard hsub (Set.toFinite _)
  rw [Set.ncard_coe_finset, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
    hU₁_card] at hcard_le
  have hU_le : U.card ≤ Fintype.card W := Finset.card_le_univ U
  omega

private lemma stage2_exists_shifted_copy [Fintype V] [Fintype W] [DecidableEq V]
    {G : SimpleGraph V} {T : SimpleGraph W} {U : Finset W}
    (hU_cov : T.IsVertexCover (U : Set W)) (hn : Fintype.card W ≤ Fintype.card V)
    {t₁ : ℕ} {U₁ : Finset V} (hU₁_card : U₁.card = U.card)
    (hbipart : ∀ u₁ ∈ U₁, ∀ w ∉ U₁, (G.bootstrapIter T t₁).Adj u₁ w)
    (hlt : t₁ + maxBootstrapTime (T.induce (U : Set W)) U.card < G.bootstrapTime T) :
    ∃ i₂ : ℕ, t₁ + 1 ≤ i₂ ∧ i₂ ≤ t₁ + maxBootstrapTime (T.induce (U : Set W)) U.card + 1 ∧
      ∃ φ₂ : T.Copy (G.bootstrapIter T i₂), U.image φ₂ ≠ U₁ := by
  classical
  set μ : ℕ := maxBootstrapTime (T.induce (U : Set W)) U.card
  set T_U : SimpleGraph U := T.induce (U : Set W)
  set H₀ : SimpleGraph U₁ := (G.bootstrapIter T t₁).induce (U₁ : Set V)
  by_contra hno
  push Not at hno
  have hstep_eq : ∀ k ≤ μ, ∀ (a b : W) (_ : T.Adj a b) (φ : W ↪ V),
      (∀ ⦃x y : W⦄, T.Adj x y → s(x, y) ≠ s(a, b) →
        (G.bootstrapIter T (t₁ + k)).Adj (φ x) (φ y)) → U.image φ = U₁ := by
    intro k hk a b hab φ hφ
    let φ' : T.Copy (G.bootstrapIter T (t₁ + k + 1)) := ⟨⟨φ, fun {x y} hxy ↦ by
      rw [bootstrapIter_succ]
      by_cases heq : s(x, y) = s(a, b)
      · rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact bootstrapStep_adj.mpr (.inr ⟨x, y, hab, φ, rfl, rfl, hφ⟩)
        · exact (bootstrapStep_adj.mpr (.inr ⟨y, x, hab, φ, rfl, rfl, hφ⟩)).symm
      · exact le_bootstrapStep _ _ (hφ hxy heq)⟩, φ.injective⟩
    exact hno (t₁ + k + 1) (by omega) (by omega) φ'
  have hsim : ∀ k ≤ μ + 1,
      (G.bootstrapIter T (t₁ + k)).induce (U₁ : Set V) = H₀.bootstrapIter T_U k := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      have ihk := ih (Nat.le_of_succ_le hk)
      ext x y
      rw [induce_adj, ← Nat.add_assoc, bootstrapIter_succ, bootstrapIter_succ, ← ihk]
      constructor
      · intro hadj
        rw [bootstrapStep_adj] at hadj
        rcases hadj with hprev | ⟨a, b, hab, φ, hφa, hφb, hφ⟩
        · exact le_bootstrapStep _ _ hprev
        · have himg : U.image φ = U₁ := hstep_eq k (Nat.le_of_succ_le_succ hk) a b hab φ hφ
          have hmem_U : ∀ {w : W}, φ w ∈ U₁ → w ∈ U := fun {w} hw ↦ by
            rw [← himg] at hw; obtain ⟨u, hu, heq⟩ := Finset.mem_image.mp hw
            exact φ.injective heq ▸ hu
          let φU : U ↪ U₁ := ⟨fun u ↦ ⟨φ u.1, himg ▸ Finset.mem_image_of_mem φ u.2⟩,
            fun _ _ h ↦ Subtype.ext (φ.injective (congrArg Subtype.val h))⟩
          refine bootstrapStep_adj.mpr (.inr ⟨⟨a, hmem_U (hφa ▸ x.2)⟩, ⟨b, hmem_U (hφb ▸ y.2)⟩,
            hab, φU, Subtype.ext hφa, Subtype.ext hφb, fun u v huv hne ↦ ?_⟩)
          refine hφ huv fun heq ↦ hne ?_
          rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact congrArg₂ (fun p q ↦ s(p, q)) (Subtype.ext h1) (Subtype.ext h2)
          · exact (congrArg₂ (fun p q ↦ s(p, q)) (Subtype.ext h1) (Subtype.ext h2)).trans
              Sym2.eq_swap
      · intro hadj
        rw [bootstrapStep_adj] at hadj
        rcases hadj with hprev | ⟨a, b, hab, ψ, hψa, hψb, hψ⟩
        · exact le_bootstrapStep _ _ hprev
        let f : U ↪ V := ψ.trans (Function.Embedding.subtype _)
        have hcard : Fintype.card W - U.card ≤ (Finset.univ \ U₁).card := by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hU₁_card]; omega
        obtain ⟨φ, hφ_in, hφ_out⟩ := exists_extend_embedding f
          (fun u hm ↦ (Finset.mem_sdiff.mp hm).2 (ψ u).2) hcard
        refine bootstrapStep_adj.mpr (.inr ⟨a.1, b.1, hab, φ,
          (hφ_in a.1 a.2).trans (congrArg Subtype.val hψa),
          (hφ_in b.1 b.2).trans (congrArg Subtype.val hψb), fun u v huv hne ↦ ?_⟩)
        by_cases hu : u ∈ U <;> by_cases hv : v ∈ U
        · rw [hφ_in u hu, hφ_in v hv]
          refine hψ (x := ⟨u, hu⟩) (y := ⟨v, hv⟩) huv fun heq ↦ hne ?_
          rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact congrArg₂ (fun p q ↦ s(p, q)) (congrArg Subtype.val h1) (congrArg Subtype.val h2)
          · exact (congrArg₂ (fun p q ↦ s(p, q))
              (congrArg Subtype.val h1) (congrArg Subtype.val h2)).trans Sym2.eq_swap
        · rw [hφ_in u hu]
          exact G.bootstrapIter_mono_nat T (Nat.le_add_right t₁ k)
            (hbipart (ψ ⟨u, hu⟩).1 (ψ ⟨u, hu⟩).2 (φ v) (Finset.mem_sdiff.mp (hφ_out v hv)).2)
        · rw [hφ_in v hv]
          exact (G.bootstrapIter_mono_nat T (Nat.le_add_right t₁ k)
            (hbipart (ψ ⟨v, hv⟩).1 (ψ ⟨v, hv⟩).2 (φ u) (Finset.mem_sdiff.mp (hφ_out u hu)).2)).symm
        · exact absurd (hU_cov huv) (by simp [hu, hv])
  have hne_mu : G.bootstrapIter T (t₁ + μ) ≠ G.bootstrapIter T (t₁ + μ + 1) :=
    le_bootstrapTime_iff.mp (Nat.succ_le_of_lt hlt) (t₁ + μ) (Nat.lt_succ_self _)
  obtain ⟨p, q, hpq1, hpq0⟩ : ∃ p q : V,
      (G.bootstrapIter T (t₁ + μ + 1)).Adj p q ∧ ¬ (G.bootstrapIter T (t₁ + μ)).Adj p q := by
    by_contra! hall; exact hne_mu (le_antisymm (le_bootstrapStep _ _) fun x y h ↦ hall x y h)
  have hpq_U₁ : p ∈ U₁ ∧ q ∈ U₁ := by
    rw [bootstrapIter_succ, bootstrapStep_adj] at hpq1
    rcases hpq1 with hprev | ⟨a, b, hab, φ, rfl, rfl, hφ⟩
    · exact absurd hprev hpq0
    have himg : U.image φ = U₁ := hstep_eq μ le_rfl a b hab φ hφ
    have hcross : ∀ {x y : V}, x ∈ U₁ → y ∉ U₁ → (G.bootstrapIter T (t₁ + μ)).Adj x y :=
      fun hx hy ↦ G.bootstrapIter_mono_nat T (Nat.le_add_right t₁ μ) (hbipart _ hx _ hy)
    rcases hU_cov hab with haU | hbU
    · have hp : φ a ∈ U₁ := himg ▸ Finset.mem_image_of_mem φ haU
      exact ⟨hp, by by_contra hq; exact hpq0 (hcross hp hq)⟩
    · have hq : φ b ∈ U₁ := himg ▸ Finset.mem_image_of_mem φ hbU
      exact ⟨by by_contra hp; exact hpq0 (hcross hq hp).symm, hq⟩
  have hH₀_stab : H₀.bootstrapIter T_U μ = H₀.bootstrapIter T_U (μ + 1) :=
    bootstrapTime_le_iff.mp (bootstrapTime_le_maxBootstrapTime_of_card
      (by rw [Nat.card_eq_fintype_card, Fintype.card_coe, hU₁_card]) H₀ T_U)
  have heq_ind : (G.bootstrapIter T (t₁ + μ)).induce (U₁ : Set V) =
      (G.bootstrapIter T (t₁ + μ + 1)).induce (U₁ : Set V) := by
    rw [hsim μ (Nat.le_succ μ), hH₀_stab, ← hsim (μ + 1) le_rfl, Nat.add_assoc]
  have hadj_ind : ((G.bootstrapIter T (t₁ + μ + 1)).induce (U₁ : Set V)).Adj
      ⟨p, hpq_U₁.1⟩ ⟨q, hpq_U₁.2⟩ := hpq1
  rw [← heq_ind] at hadj_ind; exact hpq0 hadj_ind

private lemma stage3_image_universal [Fintype V] [Fintype W] [DecidableEq V]
    {G : SimpleGraph V} {T : SimpleGraph W} (hT : T.IsTree) {z : W} {U : Finset W}
    (hU_cov : T.IsVertexCover (U : Set W))
    (hU_child : ∀ v : W, v ∈ U ↔ ∃ c : W, hT.IsChild z v c ∧ c ∉ U)
    (hn : 2 * Fintype.card W ≤ Fintype.card V) (φ₁ : T.Copy (G.bootstrapIter T 1))
    {i₂ : ℕ} (hi₂_lo : 1 + 2 * ((hT.treeHeight z + 1) / 2) ≤ i₂)
    (φ₂ : T.Copy (G.bootstrapIter T i₂)) (hdiff : U.image φ₂ ≠ U.image φ₁) :
    ∀ u₁ ∈ U.image φ₁,
      (G.bootstrapIter T (i₂ + 1 + (hT.treeHeight z + 1) / 2)).IsUniversal u₁ := by
  classical
  set h : ℕ := (hT.treeHeight z + 1) / 2
  set t₁ : ℕ := 1 + 2 * h
  set U₁ : Finset V := U.image φ₁
  have hU₁_card : U₁.card = U.card :=
    Finset.card_image_of_injective U (fun _ _ h ↦ φ₁.injective h)
  have hbipart : ∀ u₁ ∈ U₁, ∀ w ∉ U₁, (G.bootstrapIter T t₁).Adj u₁ w :=
    fun u₁ hu₁ w hw ↦ stage1_complete_bipartite hT hU_cov hU_child hn φ₁ hu₁ hw
  let U_out : Finset W := U.filter fun u ↦ φ₂ u ∉ U₁
  have hU_out_ne : U_out.Nonempty := by
    by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have hsub : U.image φ₂ ⊆ U₁ := fun x hx ↦ by
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx; by_contra hnot
      have : u ∈ U_out := Finset.mem_filter.mpr ⟨hu, hnot⟩; simp [hempty] at this
    have hcard : (U.image φ₂).card = U₁.card :=
      (Finset.card_image_of_injective U φ₂.injective).trans hU₁_card.symm
    exact hdiff (Finset.eq_of_subset_of_card_le hsub hcard.ge)
  obtain ⟨u_min, hu_min_mem, hu_min_le⟩ :=
    Finset.exists_min_image U_out (fun u ↦ hT.treeHeightAt z u) hU_out_ne
  obtain ⟨hu_minU, hφ₂_notU₁⟩ := Finset.mem_filter.mp hu_min_mem
  obtain ⟨v, huv, hvU⟩ := (hU_child u_min).mp hu_minU
  have hφ₂_adj_out : ∀ w : V, w ∉ U₁ → w ∉ Set.range φ₂ →
      (G.bootstrapIter T (i₂ + 1)).Adj (φ₂ u_min) w := by
    intro w hwU₁ hwφ₂
    have hnb : ∀ c : W, T.Adj v c → c ≠ u_min → (G.bootstrapIter T i₂).Adj w (φ₂ c) := by
      intro c hvc hcu
      have hchild_vc : hT.IsChild z v c := by
        rcases (hT.adj_iff_isChild_or_isChild (o := z)).mp hvc with h1 | h2
        · exact h1
        · exact absurd (h2.unique_parent huv) hcu
      have hcU : c ∈ U := (hU_cov hvc).resolve_left hvU
      have hht1 := hT.treeHeightAt_add_one_le_of_isChild hchild_vc
      have hht2 := hT.treeHeightAt_add_one_le_of_isChild huv
      have hφ₂c_U₁ : φ₂ c ∈ U₁ := by
        by_contra hnot; have := hu_min_le c (Finset.mem_filter.mpr ⟨hcU, hnot⟩); omega
      exact (G.bootstrapIter_mono_nat T hi₂_lo (hbipart (φ₂ c) hφ₂c_U₁ w hwU₁)).symm
    rw [bootstrapIter_succ]
    exact (bootstrapStep_adj_of_tree_replace φ₂ hwφ₂ huv.adj.symm hnb).symm
  let B : Finset V := Finset.univ \ (U₁ ∪ Finset.univ.image φ₂)
  have hcard_B : Fintype.card W - U.card ≤ B.card := by
    have hunion_le : (U₁ ∪ Finset.univ.image φ₂).card ≤ U.card + Fintype.card W := by
      calc (U₁ ∪ Finset.univ.image φ₂).card ≤ U₁.card + (Finset.univ.image φ₂).card :=
            Finset.card_union_le _ _
        _ = U.card + Fintype.card W := by
            have h2 : (Finset.univ.image φ₂).card = Fintype.card W :=
              (Finset.card_image_of_injective _ φ₂.injective).trans Finset.card_univ
            rw [hU₁_card, h2]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]; omega
  let f : U ↪ V := ⟨fun u ↦ φ₁ u.1, fun _ _ h ↦ Subtype.ext (φ₁.injective h)⟩
  obtain ⟨φ₃_emb, hφ₃_in, hφ₃_out⟩ := exists_extend_embedding f
    (fun u hm ↦ (Finset.mem_sdiff.mp hm).2
      (Finset.mem_union_left _ (Finset.mem_image_of_mem φ₁ u.2)))
    hcard_B
  let φ₃ : T.Copy (G.bootstrapIter T (i₂ + 1)) := ⟨⟨φ₃_emb, fun {a b} hab ↦ by
    by_cases ha : a ∈ U <;> by_cases hb : b ∈ U
    · rw [hφ₃_in a ha, hφ₃_in b hb]
      exact G.bootstrapIter_mono_nat T (by omega : 1 ≤ i₂ + 1) (φ₁.toHom.map_adj hab)
    · rw [hφ₃_in a ha]
      exact G.bootstrapIter_mono_nat T (by omega : t₁ ≤ i₂ + 1)
        (hbipart (φ₁ a) (Finset.mem_image_of_mem φ₁ ha) (φ₃_emb b) fun hm ↦
          (Finset.mem_sdiff.mp (hφ₃_out b hb)).2 (Finset.mem_union_left _ hm))
    · rw [hφ₃_in b hb]
      exact (G.bootstrapIter_mono_nat T (by omega : t₁ ≤ i₂ + 1)
        (hbipart (φ₁ b) (Finset.mem_image_of_mem φ₁ hb) (φ₃_emb a) fun hm ↦
          (Finset.mem_sdiff.mp (hφ₃_out a ha)).2 (Finset.mem_union_left _ hm))).symm
    · exact absurd (hU_cov hab) (by simp [ha, hb])⟩, φ₃_emb.injective⟩
  have hφ₂u_not_range : φ₂ u_min ∉ Set.range φ₃ := by
    rintro ⟨y, hy⟩
    by_cases hyU : y ∈ U
    · exact hφ₂_notU₁ (((hφ₃_in y hyU).symm.trans hy) ▸ Finset.mem_image_of_mem φ₁ hyU)
    · have hB := hφ₃_out y hyU
      rw [show φ₃_emb y = φ₂ u_min from hy] at hB
      exact (Finset.mem_sdiff.mp hB).2
        (Finset.mem_union_right _ (Finset.mem_image_of_mem φ₂ (Finset.mem_univ u_min)))
  have hφ₂u_adj_range : ∀ y : W, (G.bootstrapIter T (i₂ + 1)).Adj (φ₂ u_min) (φ₃ y) := fun y ↦ by
    by_cases hyU : y ∈ U
    · rw [show φ₃ y = φ₁ y from hφ₃_in y hyU]
      exact (G.bootstrapIter_mono_nat T (by omega : t₁ ≤ i₂ + 1)
        (hbipart (φ₁ y) (Finset.mem_image_of_mem φ₁ hyU) (φ₂ u_min) hφ₂_notU₁)).symm
    · have hnot := (Finset.mem_sdiff.mp (hφ₃_out y hyU)).2
      exact hφ₂_adj_out (φ₃ y) (fun hm ↦ hnot (Finset.mem_union_left _ hm))
        (fun ⟨w, hw⟩ ↦ hnot (Finset.mem_union_right _
          (hw ▸ Finset.mem_image_of_mem φ₂ (Finset.mem_univ w))))
  intro u₁ hu₁ x hx_ne
  obtain ⟨u', hu'U, rfl⟩ := Finset.mem_image.mp hu₁
  by_cases hxU₁ : x ∈ U₁
  · obtain ⟨u'', hu''U, rfl⟩ := Finset.mem_image.mp hxU₁
    have hu_ne : u'' ≠ u' := fun h ↦ hx_ne (congrArg φ₁ h.symm)
    let ψFun : W → V := fun y ↦ if y = u' then φ₂ u_min else φ₃ y
    have hψ_inj : Function.Injective ψFun := fun a b hab ↦ by
      dsimp only [ψFun] at hab
      split_ifs at hab with ha hb hb
      · exact ha.trans hb.symm
      · exact absurd ⟨b, hab.symm⟩ hφ₂u_not_range
      · exact absurd ⟨a, hab⟩ hφ₂u_not_range
      · exact φ₃.injective hab
    let ψ : T.Copy (G.bootstrapIter T (i₂ + 1)) := ⟨⟨ψFun, fun {a b} hab ↦ by
      dsimp only [ψFun]
      by_cases ha : a = u'
      · subst ha; simp only [↓reduceIte, hab.ne']; exact hφ₂u_adj_range b
      · by_cases hb : b = u'
        · subst hb; simp only [ha, ↓reduceIte]; exact (hφ₂u_adj_range a).symm
        · simp only [ha, hb, ↓reduceIte]; exact φ₃.toHom.map_adj hab⟩, hψ_inj⟩
    have hφ₁u'_not : φ₁ u' ∉ Set.range ψ := by
      rintro ⟨y, hy⟩; change (if y = u' then φ₂ u_min else φ₃ y) = φ₁ u' at hy
      split_ifs at hy with hyu
      · exact hφ₂_notU₁ (hy ▸ Finset.mem_image_of_mem φ₁ hu'U)
      · exact hyu (φ₃.injective (hy.trans (hφ₃_in u' hu'U).symm))
    have hψu'' : ψ u'' = φ₁ u'' := by
      change (if u'' = u' then φ₂ u_min else φ₃ u'') = φ₁ u''
      simp only [hu_ne, ↓reduceIte]
      exact hφ₃_in u'' hu''U
    have hadj := adj_bootstrapIter_of_mem_minVertexCover hT hU_cov hU_child ψ hu''U hφ₁u'_not
    rw [hψu''] at hadj; exact hadj.symm
  · exact G.bootstrapIter_mono_nat T (by omega : t₁ ≤ i₂ + 1 + h)
      (hbipart (φ₁ u') (Finset.mem_image_of_mem φ₁ hu'U) x hxU₁)

/-- For a finite tree `T` rooted at `z` with vertex cover `U` satisfying
`v ∈ U ↔ ∃ c, hT.IsChild z v c ∧ c ∉ U` and minimum outside-`U` degree `δ` attained in `U`, if
`2 * Fintype.card W ≤ Fintype.card V` and the `T`-bootstrap process on `G` has not stabilized by
`i* = 1 + 3 * ((hT.treeHeight z + 1) / 2) + maxBootstrapTime (T.induce U) U.card + δ`, then
`G.bootstrapIter T i*` has at least `U.card + δ - 2` universal vertices. -/
theorem exists_many_universal_of_lt_bootstrapTime [Fintype V] [Fintype W]
    {G : SimpleGraph V} {T : SimpleGraph W} (hT : T.IsTree) {z : W} {U : Finset W}
    (hU_cov : T.IsVertexCover (U : Set W))
    (hU_child : ∀ v : W, v ∈ U ↔ ∃ c : W, hT.IsChild z v c ∧ c ∉ U) {δ : ℕ}
    (hδ_min : ∀ u ∈ U, δ ≤ (T.neighborSet u \ (U : Set W)).ncard)
    (hδ_att : ∃ u ∈ U, (T.neighborSet u \ (U : Set W)).ncard = δ)
    (hn : 2 * Fintype.card W ≤ Fintype.card V)
    (htime : 1 + 3 * ((hT.treeHeight z + 1) / 2) +
      maxBootstrapTime (T.induce (U : Set W)) U.card + δ < G.bootstrapTime T) :
    U.card + δ - 2 ≤
      (G.bootstrapIter T (1 + 3 * ((hT.treeHeight z + 1) / 2) +
        maxBootstrapTime (T.induce (U : Set W)) U.card + δ)).universalVerts.ncard := by
  classical
  set h : ℕ := (hT.treeHeight z + 1) / 2
  set μ : ℕ := maxBootstrapTime (T.induce (U : Set W)) U.card
  set i_star : ℕ := 1 + 3 * h + μ + δ
  have hδ1 : 1 ≤ δ := by
    obtain ⟨u, huU, hucard⟩ := hδ_att
    obtain ⟨c, huc, hcU⟩ := (hU_child u).mp huU
    have hpos : 0 < (T.neighborSet u \ (U : Set W)).ncard :=
      (Set.ncard_pos (Set.toFinite _)).mpr ⟨c, huc.adj, hcU⟩
    omega
  have hne0 : G.bootstrapIter T 0 ≠ G.bootstrapIter T 1 :=
    le_bootstrapTime_iff.mp (Nat.le_of_lt htime) 0 (by omega)
  obtain ⟨φ₁⟩ := exists_copy_bootstrapIter_one_of_ne hne0
  rcases Nat.eq_or_lt_of_le hδ1 with rfl | hδ2
  · exact exists_many_universal_of_delta_eq_one hT hU_cov hU_child hδ_att hn φ₁
  set t₁ : ℕ := 1 + 2 * h
  set U₁ : Finset V := U.image φ₁
  have hU₁_card : U₁.card = U.card :=
    Finset.card_image_of_injective U (fun _ _ h ↦ φ₁.injective h)
  have hbipart : ∀ u₁ ∈ U₁, ∀ w ∉ U₁, (G.bootstrapIter T t₁).Adj u₁ w :=
    fun u₁ hu₁ w hw ↦ stage1_complete_bipartite hT hU_cov hU_child hn φ₁ hu₁ hw
  obtain ⟨i₂, hi₂_lo, hi₂_hi, φ₂, hdiff⟩ := stage2_exists_shifted_copy hU_cov (by omega) hU₁_card
    hbipart (by omega : t₁ + μ < G.bootstrapTime T)
  have hU₁_univ_i₂ := stage3_image_universal hT hU_cov hU_child hn φ₁ (by omega : t₁ ≤ i₂) φ₂ hdiff
  set t₃ : ℕ := 3 + 3 * h + μ
  have hU₁_univ_t₃ : U.card ≤ (G.bootstrapIter T t₃).universalVerts.ncard := by
    have hsub : (U₁ : Set V) ⊆ (G.bootstrapIter T t₃).universalVerts := fun x hx y hxy ↦
      G.bootstrapIter_mono_nat T (by omega : i₂ + 1 + h ≤ t₃) (hU₁_univ_i₂ x hx hxy)
    have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
    rwa [Set.ncard_coe_finset, hU₁_card] at hle
  have hstage4 : ∀ k ≤ δ - 2,
      U.card + k ≤ (G.bootstrapIter T (t₃ + k)).universalVerts.ncard := by
    intro k
    induction k with
    | zero => intro _; simpa using hU₁_univ_t₃
    | succ k ih =>
      intro hk
      have ihk := ih (Nat.le_of_succ_le hk)
      have hmono : (G.bootstrapIter T (t₃ + k)).universalVerts ⊆
          (G.bootstrapIter T (t₃ + (k + 1))).universalVerts := fun x hx y hxy ↦ by
        rw [← Nat.add_assoc]; exact le_bootstrapStep _ _ (hx hxy)
      rcases Nat.eq_or_lt_of_le ihk with heq | hlt_card
      · have hne_k : G.bootstrapIter T (t₃ + k) ≠ (G.bootstrapIter T (t₃ + k)).bootstrapStep T := by
          rw [← bootstrapIter_succ]
          exact le_bootstrapTime_iff.mp (Nat.le_of_lt htime) (t₃ + k) (by omega)
        obtain ⟨v, hv0, hv1⟩ := exists_new_universal_of_exact_universal_card hT hU_cov hδ_min hδ_att
          hδ2 (by omega : k ≤ δ - 2) (by omega) heq.symm hne_k
        have hsub : insert v (G.bootstrapIter T (t₃ + k)).universalVerts ⊆
            (G.bootstrapIter T (t₃ + (k + 1))).universalVerts := by
          rintro x (rfl | hx)
          · rw [← Nat.add_assoc]; exact hv1
          · exact hmono hx
        have hcard_le := Set.ncard_le_ncard hsub (Set.toFinite _)
        rw [Set.ncard_insert_of_notMem hv0 (Set.toFinite _), ← heq] at hcard_le
        omega
      · have hle := Set.ncard_le_ncard hmono (Set.toFinite _); omega
  have hfinal := hstage4 (δ - 2) le_rfl
  rwa [show t₃ + (δ - 2) = i_star by omega, show U.card + (δ - 2) = U.card + δ - 2 by omega]
    at hfinal

end ManyUniversal

/-! ### 4. Quadratic-in-`t` Constant Upper Bound for All Trees -/

section TreeMainTheorem

variable {W : Type*}

private lemma exists_eq_starGraph_of_diam_le_two [Finite W] {T : SimpleGraph W}
    (hT : T.IsTree) (hdiam : T.diam ≤ 2) : ∃ r : W, T = starGraph r := by
  classical
  have hne : Nonempty W := hT.connected.nonempty
  have hed : T.ediam ≠ ⊤ := connected_iff_ediam_ne_top.mp hT.connected
  by_cases h0 : T.diam = 0
  · obtain ⟨r⟩ := hne
    have hsub : Subsingleton W := subsingleton_iff.mpr fun a b ↦
      hT.connected.dist_eq_zero_iff.mp (Nat.eq_zero_of_le_zero (h0 ▸ dist_le_diam hed))
    exact ⟨r, by ext x y; simp [Subsingleton.elim x y]⟩
  · by_cases h1 : T.diam = 1
    · obtain ⟨r⟩ := hne
      have huniv : T.IsUniversal r := fun v hv ↦ by
        have hpos : 0 < T.dist r v := hT.connected.pos_dist_of_ne hv
        have hle : T.dist r v ≤ 1 := h1 ▸ dist_le_diam hed
        exact dist_eq_one_iff_adj.mp (by omega)
      exact ⟨r, eq_starGraph_of_isUniversal_of_cliqueFree_three huniv hT.isAcyclic.cliqueFree_three⟩
    · have h2 : T.diam = 2 := by omega
      obtain ⟨a, b, hab⟩ := T.exists_dist_eq_diam
      let p : T.Walk a b := hT.uniquePath a b
      have hplen : p.length = 2 := (hT.uniquePath_length_eq_dist a b).trans (hab.trans h2)
      let r : W := p.getVert 1
      have har : T.Adj a r := by simpa [r] using p.adj_getVert_succ (by omega : 0 < p.length)
      have hrb : T.Adj r b := by
        have h := p.adj_getVert_succ (by omega : 1 < p.length)
        have h2v : p.getVert 2 = b := by rw [← hplen]; exact Walk.getVert_length p
        simpa [r, h2v] using h
      have huniv : T.IsUniversal r := fun v hv ↦ by
        have hpos : 0 < T.dist r v := hT.connected.pos_dist_of_ne hv
        have hdist1 : T.dist r v = 1 := by
          by_contra hne1
          let w : T.Walk a b := (hT.uniquePath a v).append (hT.uniquePath v b)
          have hwb : w.bypass = p := hT.uniquePath_eq_of_isPath w.bypass_isPath
          have hr_w : r ∈ w.support :=
            w.support_bypass_subset_support (hwb ▸ p.getVert_mem_support 1)
          rcases (Walk.mem_support_append_iff _ _).mp hr_w with hr_av | hr_vb
          · have hadd := hT.dist_add_dist_eq_of_mem_uniquePath_support hr_av
            have hd_ar : T.dist a r = 1 := dist_eq_one_iff_adj.mpr har
            have hd_av : T.dist a v ≤ 2 := h2 ▸ dist_le_diam hed
            omega
          · have hadd := hT.dist_add_dist_eq_of_mem_uniquePath_support hr_vb
            have hd_rb : T.dist r b = 1 := dist_eq_one_iff_adj.mpr hrb
            have hd_vb : T.dist v b ≤ 2 := h2 ▸ dist_le_diam hed
            have hcomm : T.dist v r = T.dist r v := dist_comm
            omega
        exact dist_eq_one_iff_adj.mp hdist1
      exact ⟨r, eq_starGraph_of_isUniversal_of_cliqueFree_three huniv hT.isAcyclic.cliqueFree_three⟩

private lemma card_neighborFinset_inter_path_le_two [Fintype W] [DecidableEq W]
    {T : SimpleGraph W} [DecidableRel T.Adj] (hT : T.IsTree)
    {a b : W} {p : T.Walk a b} (hp : p.IsPath) {u : W} (hu : u ∈ p.support) :
    (T.neighborFinset u ∩ p.support.toFinset).card ≤ 2 := by
  let p₁ : T.Walk a u := p.takeUntil u hu
  let p₂ : T.Walk u b := p.dropUntil u hu
  have hsub : T.neighborFinset u ∩ p.support.toFinset ⊆ {p₁.penultimate, p₂.snd} := by
    intro v hv
    obtain ⟨huv, hv_supp⟩ := Finset.mem_inter.mp hv
    have hadj : T.Adj u v := (T.mem_neighborFinset u v).mp huv
    have hv_p : v ∈ p.support := List.mem_toFinset.mp hv_supp
    rw [← p.take_spec hu] at hv_p
    rcases (Walk.mem_support_append_iff p₁ p₂).mp hv_p with hv1 | hv2
    · exact Finset.mem_insert.mpr (Or.inl
        (hT.isAcyclic.eq_penultimate_of_adj_end (hp.takeUntil hu) hadj hv1))
    · exact Finset.mem_insert_of_mem (Finset.mem_singleton.mpr
        (hT.isAcyclic.eq_snd_of_adj_start (hp.dropUntil hu) hadj hv2))
  exact (Finset.card_le_card hsub).trans Finset.card_le_two

private lemma uniquePath_support_subset_path_support {T : SimpleGraph W} (hT : T.IsTree)
    {a b : W} {p : T.Walk a b} (hp : p.IsPath) {u₁ u₂ : W}
    (hu₁ : u₁ ∈ p.support) (hu₂ : u₂ ∈ p.support) :
    ∀ x ∈ (hT.uniquePath u₁ u₂).support, x ∈ p.support := by
  classical
  let p₁ : T.Walk a u₁ := p.takeUntil u₁ hu₁
  let p₂ : T.Walk u₁ b := p.dropUntil u₁ hu₁
  have hspec : p₁.append p₂ = p := p.take_spec hu₁
  rcases (Walk.mem_support_append_iff p₁ p₂).mp (hspec ▸ hu₂) with h1 | h2
  · rw [← hT.uniquePath_eq_of_isPath (((hp.takeUntil hu₁).dropUntil h1).reverse)]
    intro x hx; rw [Walk.support_reverse, List.mem_reverse] at hx
    have hx1 : x ∈ p₁.support := by
      rw [← p₁.take_spec h1]; exact (Walk.mem_support_append_iff _ _).mpr (Or.inr hx)
    rw [← hspec]; exact (Walk.mem_support_append_iff p₁ p₂).mpr (Or.inl hx1)
  · rw [← hT.uniquePath_eq_of_isPath ((hp.dropUntil hu₁).takeUntil h2)]
    intro x hx
    have hx2 : x ∈ p₂.support := by
      rw [← p₂.take_spec h2]; exact (Walk.mem_support_append_iff _ _).mpr (Or.inl hx)
    rw [← hspec]; exact (Walk.mem_support_append_iff p₁ p₂).mpr (Or.inr hx2)

private lemma card_neighborFinset_inter_path_le_one_of_notMem [Fintype W] [DecidableEq W]
    {T : SimpleGraph W} [DecidableRel T.Adj] (hT : T.IsTree)
    {a b : W} {p : T.Walk a b} (hp : p.IsPath) {w : W} (hw : w ∉ p.support) :
    (T.neighborFinset w ∩ p.support.toFinset).card ≤ 1 := by
  refine Finset.card_le_one.mpr fun u₁ hu₁ u₂ hu₂ ↦ ?_
  by_contra hne
  obtain ⟨h1, hu₁p⟩ := Finset.mem_inter.mp hu₁
  obtain ⟨h2, hu₂p⟩ := Finset.mem_inter.mp hu₂
  have hadj₁ : T.Adj w u₁ := (T.mem_neighborFinset w u₁).mp h1
  have hadj₂ : T.Adj w u₂ := (T.mem_neighborFinset w u₂).mp h2
  let r : T.Walk u₁ u₂ := Walk.cons hadj₁.symm (Walk.cons hadj₂ Walk.nil)
  have hr_path : r.IsPath := (Walk.cons_isPath_iff _ _).mpr
    ⟨(Walk.cons_isPath_iff _ _).mpr ⟨Walk.IsPath.nil, by simp [hadj₂.ne]⟩,
      by simp [hadj₁.ne', hne]⟩
  have hw_r : w ∈ (hT.uniquePath u₁ u₂).support := by
    rw [← hT.uniquePath_eq_of_isPath hr_path]; simp [r]
  exact hw (uniquePath_support_subset_path_support hT hp (List.mem_toFinset.mp hu₁p)
    (List.mem_toFinset.mp hu₂p) w hw_r)

private lemma height_mul_delta_le_card [Fintype W] [DecidableEq W]
    {T : SimpleGraph W} (hT : T.IsTree) {a b : W} {p : T.Walk a b} (hp : p.IsPath)
    {U : Finset W} {δ : ℕ}
    (hδ_min : ∀ u ∈ U, δ ≤ (T.neighborSet u \ (U : Set W)).ncard)
    (hcov_p : (p.length + 1) / 2 ≤ #{v ∈ U | v ∈ p.support}) :
    ((p.length + 1) / 2) * δ ≤ Fintype.card W := by
  classical
  let P_set : Finset W := p.support.toFinset
  let U_P : Finset W := U.filter fun v ↦ v ∈ p.support
  have hP_card : P_set.card = p.length + 1 := by
    rw [List.toFinset_card_of_nodup hp.support_nodup, Walk.length_support]
  have hP_le : p.length + 1 ≤ Fintype.card W := hP_card ▸ Finset.card_le_univ P_set
  have hsum_deg : U_P.card * δ ≤ ∑ u ∈ U_P, (T.neighborFinset u).card := by
    calc U_P.card * δ = ∑ _ ∈ U_P, δ := by simp
      _ ≤ ∑ u ∈ U_P, (T.neighborFinset u).card := Finset.sum_le_sum fun u hu ↦ by
        have hcoe : ((T.neighborFinset u \ U : Finset W) : Set W) =
            T.neighborSet u \ (U : Set W) := by ext x; simp
        have hle := hδ_min u (Finset.mem_filter.mp hu).1
        rw [← hcoe, Set.ncard_coe_finset] at hle
        exact hle.trans (Finset.card_le_card Finset.sdiff_subset)
  have hsplit_sum : ∑ u ∈ U_P, (T.neighborFinset u).card =
      (∑ u ∈ U_P, (T.neighborFinset u ∩ P_set).card) +
        (∑ u ∈ U_P, (T.neighborFinset u \ P_set).card) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun u _ ↦ by rw [add_comm, Finset.card_sdiff_add_card_inter]
  have hsum1 : ∑ u ∈ U_P, (T.neighborFinset u ∩ P_set).card ≤ 2 * U_P.card := by
    calc ∑ u ∈ U_P, (T.neighborFinset u ∩ P_set).card
        ≤ ∑ _ ∈ U_P, 2 := Finset.sum_le_sum fun u hu ↦
          card_neighborFinset_inter_path_le_two hT hp (Finset.mem_filter.mp hu).2
      _ = 2 * U_P.card := by simp [mul_comm]
  have hsum2 : ∑ u ∈ U_P, (T.neighborFinset u \ P_set).card ≤ Fintype.card W - (p.length + 1) := by
    have hswap : ∑ u ∈ U_P, (T.neighborFinset u \ P_set).card =
        ∑ w ∈ Finset.univ \ P_set, (T.neighborFinset w ∩ U_P).card := by
      have hL : ∀ u ∈ U_P, (T.neighborFinset u \ P_set).card =
          ∑ w ∈ Finset.univ \ P_set, if T.Adj u w then 1 else 0 := fun u _ ↦ by
        rw [← Finset.card_filter]; congr 1; ext w; simp [T.mem_neighborFinset, and_comm]
      have hR : ∀ w ∈ Finset.univ \ P_set, (T.neighborFinset w ∩ U_P).card =
          ∑ u ∈ U_P, if T.Adj u w then 1 else 0 := fun w _ ↦ by
        rw [← Finset.card_filter]; congr 1; ext u
        simp only [Finset.mem_inter, mem_neighborFinset, Finset.mem_filter]
        exact ⟨fun h ↦ ⟨h.2, h.1.symm⟩, fun h ↦ ⟨h.2.symm, h.1⟩⟩
      rw [Finset.sum_congr rfl hL, Finset.sum_comm, Finset.sum_congr rfl hR]
    rw [hswap]
    calc ∑ w ∈ Finset.univ \ P_set, (T.neighborFinset w ∩ U_P).card
        ≤ ∑ _ ∈ Finset.univ \ P_set, 1 := Finset.sum_le_sum fun w hw ↦ by
          have hwP : w ∉ p.support := fun h ↦ (Finset.mem_sdiff.mp hw).2 (List.mem_toFinset.mpr h)
          have hsub : T.neighborFinset w ∩ U_P ⊆ T.neighborFinset w ∩ P_set :=
            Finset.inter_subset_inter_left fun u hu ↦
              List.mem_toFinset.mpr (Finset.mem_filter.mp hu).2
          exact (Finset.card_le_card hsub).trans
            (card_neighborFinset_inter_path_le_one_of_notMem hT hp hwP)
      _ = (Finset.univ \ P_set).card := by simp
      _ = Fintype.card W - (p.length + 1) := by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hP_card]
  set h : ℕ := (p.length + 1) / 2
  have h2h : 2 * h ≤ p.length + 1 := Nat.mul_div_le (p.length + 1) 2
  rcases le_or_gt δ 2 with hδ2 | hδ2
  · calc h * δ ≤ h * 2 := Nat.mul_le_mul_left h hδ2
      _ = 2 * h := mul_comm h 2
      _ ≤ Fintype.card W := h2h.trans hP_le
  · have hstep1 : U_P.card * (δ - 2) ≤ Fintype.card W - (p.length + 1) := by
      rw [Nat.mul_sub_left_distrib]; omega
    have hstep2 : h * (δ - 2) ≤ Fintype.card W - (p.length + 1) :=
      (Nat.mul_le_mul_right (δ - 2) hcov_p).trans hstep1
    have hmul : h * δ = h * (δ - 2) + 2 * h := by
      calc h * δ = h * ((δ - 2) + 2) := by rw [Nat.sub_add_cancel (by omega)]
        _ = h * (δ - 2) + 2 * h := by rw [Nat.mul_add, mul_comm h 2]
    omega

private lemma tree_bound_arith {t h μ δ : ℕ} (hh2 : 2 ≤ h) (h2h : 2 * h ≤ t)
    (hμ : 8 * μ ≤ t ^ 2) (hδ : h * δ ≤ t) :
    8 * (2 + 3 * ((h + 1) / 2) + μ + δ) ≤ t ^ 2 + 6 * t + 60 := by
  have hmul : h * (12 * h + 8 * δ) ≤ h * (6 * t + 32) := by
    have h1 : h * (12 * h + 8 * δ) ≤ 12 * h ^ 2 + 8 * t := by nlinarith
    have h2 : 12 * h ^ 2 + 8 * t ≤ (6 * t + 32) * h := by
      have hid : (6 * h - 8) * (t - 2 * h) + 16 * h + (12 * h ^ 2 + 8 * t) =
          (6 * t + 32) * h := by
        zify [show 8 ≤ 6 * h by omega, h2h]; ring
      omega
    nlinarith
  have hlin : 12 * h + 8 * δ ≤ 6 * t + 32 := Nat.le_of_mul_le_mul_left hmul (by omega)
  have hdiv : 2 * ((h + 1) / 2) ≤ h + 1 := Nat.mul_div_le (h + 1) 2
  omega

/-- Every finite tree `T` on `t = Fintype.card W` vertices satisfies
`8 * maxBootstrapTime T n ≤ t ^ 2 + 6 * t + 60` whenever `2 * t ≤ n`. -/
theorem maxBootstrapTime_tree_le_nat [Fintype W] {T : SimpleGraph W} (hT : T.IsTree) {n : ℕ}
    (hn : 2 * Fintype.card W ≤ n) :
    8 * maxBootstrapTime T n ≤ (Fintype.card W) ^ 2 + 6 * Fintype.card W + 60 := by
  classical
  set t : ℕ := Fintype.card W
  by_cases hdiam : T.diam ≤ 2
  · obtain ⟨r, rfl⟩ := exists_eq_starGraph_of_diam_le_two hT hdiam
    have hstar : maxBootstrapTime (starGraph r) n ≤ t - 1 := by
      simpa [t, Nat.card_eq_fintype_card] using maxBootstrapTime_starGraph_le_of_finite r n
    have ht1 : t - 1 ≤ t := Nat.sub_le t 1
    have hsq : 2 * t ≤ t ^ 2 + 1 := by nlinarith
    omega
  have hdiam3 : 3 ≤ T.diam := by omega
  obtain ⟨a, b, z, p, hp, hplen, -, hz_nonleaf, hht, hcov_p⟩ :=
    hT.exists_root_treeHeight_eq_diam_midpoint hdiam3
  obtain ⟨U, hU_cov, hU_vcn, -, hU_child⟩ := hT.exists_minVertexCover_no_leaves hz_nonleaf
  have hU_le_half : U.card ≤ t / 2 :=
    Nat.cast_le.mp (hU_vcn.symm ▸ hT.vertexCoverNum_le_card_div_two :
      (U.card : ℕ∞) ≤ ((t / 2 : ℕ) : ℕ∞))
  have hcov_U : (T.diam + 1) / 2 ≤ #{v ∈ U | v ∈ p.support} := hcov_p U hU_cov
  have hU_ne : U.Nonempty := Finset.card_pos.mp (by
    have hfilt := Finset.card_filter_le U (· ∈ p.support); omega)
  set h : ℕ := (T.diam + 1) / 2
  set μ : ℕ := maxBootstrapTime (T.induce (U : Set W)) U.card
  set δ : ℕ := U.inf' hU_ne fun u ↦ (T.neighborSet u \ (U : Set W)).ncard
  have hδ_min : ∀ u ∈ U, δ ≤ (T.neighborSet u \ (U : Set W)).ncard :=
    fun u hu ↦ Finset.inf'_le _ hu
  have hδ_att : ∃ u ∈ U, (T.neighborSet u \ (U : Set W)).ncard = δ := by
    obtain ⟨u, hu, heq⟩ := Finset.exists_mem_eq_inf' hU_ne
      (fun u ↦ (T.neighborSet u \ (U : Set W)).ncard)
    exact ⟨u, hu, heq.symm⟩
  have hδ1 : 1 ≤ δ := by
    obtain ⟨u, huU, hucard⟩ := hδ_att
    obtain ⟨c, huc, hcU⟩ := (hU_child u).mp huU
    have hpos : 0 < (T.neighborSet u \ (U : Set W)).ncard :=
      (Set.ncard_pos (Set.toFinite _)).mpr ⟨c, huc.adj, hcU⟩
    omega
  set i_star : ℕ := 1 + 3 * ((h + 1) / 2) + μ + δ
  have hM_le : maxBootstrapTime T n ≤ i_star + 1 := by
    rw [maxBootstrapTime_le_iff]
    intro G
    by_cases hle : G.bootstrapTime T ≤ i_star
    · exact hle.trans (Nat.le_succ i_star)
    have hlt : 1 + 3 * ((hT.treeHeight z + 1) / 2) + μ + δ < G.bootstrapTime T := by
      rw [hht]; omega
    have huniv : U.card + δ - 2 ≤ (G.bootstrapIter T i_star).universalVerts.ncard := by
      have hres := exists_many_universal_of_lt_bootstrapTime hT hU_cov hU_child hδ_min hδ_att
        (by simpa [t] using hn) hlt
      simpa [i_star, h, hht] using hres
    have htop : G.bootstrapIter T (i_star + 1) = ⊤ := by
      rw [bootstrapIter_succ]
      exact bootstrapStep_eq_top_of_universalVerts_ge hU_cov hδ1 hδ_att (by simp; omega) huniv
    exact bootstrapTime_le_iff.mpr (by rw [htop, bootstrapIter_succ, htop, bootstrapStep_top])
  have hμ_bound : 8 * μ ≤ t ^ 2 := by
    have hch : μ ≤ U.card.choose 2 := maxBootstrapTime_le_choose_two _ _
    have h2ch : 2 * U.card.choose 2 ≤ U.card * U.card := by
      rw [Nat.choose_two_right]
      exact (Nat.mul_div_le _ 2).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
    have h2U : 2 * U.card ≤ t := by omega
    nlinarith
  have hδ_bound : h * δ ≤ t := by
    simpa [h, hplen] using height_mul_delta_le_card hT hp hδ_min (by rwa [hplen])
  have h2h : 2 * h ≤ t := by
    have hP_card : p.support.toFinset.card = T.diam + 1 := by
      rw [List.toFinset_card_of_nodup hp.support_nodup, Walk.length_support, hplen]
    have hP_le : T.diam + 1 ≤ t := hP_card ▸ Finset.card_le_univ _
    omega
  have harith := tree_bound_arith (by omega : 2 ≤ h) h2h hμ_bound hδ_bound
  have heq_step : i_star + 1 = 2 + 3 * ((h + 1) / 2) + μ + δ := by omega
  omega

/-- Every finite tree `T` on `t = Fintype.card W` vertices satisfies
`maxBootstrapTime T n ≤ (1 / 8) * (t ^ 2 + 6 * t + 60)` whenever `2 * t ≤ n`. -/
theorem maxBootstrapTime_tree_le [Fintype W] {T : SimpleGraph W} (hT : T.IsTree) {n : ℕ}
    (hn : 2 * Fintype.card W ≤ n) :
    (maxBootstrapTime T n : ℝ) ≤
      (1 / 8 : ℝ) * ((Fintype.card W : ℝ) ^ 2 + 6 * Fintype.card W + 60) := by
  have hnat : ((8 * maxBootstrapTime T n : ℕ) : ℝ) ≤
      (((Fintype.card W) ^ 2 + 6 * Fintype.card W + 60 : ℕ) : ℝ) :=
    Nat.cast_le.mpr (maxBootstrapTime_tree_le_nat hT hn)
  push_cast at hnat
  linarith

end TreeMainTheorem

end SimpleGraph
