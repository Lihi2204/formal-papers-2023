module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chun Jiang Zhu, "Communication-Efficient
   Distributed Graph Clustering and Sparsification under Duplication Models", arXiv:2302.09652,
   https://arxiv.org/abs/2302.09652. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_09652.Defs
public import Papers.arxiv_2302_09652.BlackboardLowerBounds
import Papers.arxiv_2302_09652.AbboudBodwinGraph

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Unconditional `+k`-Spanner Blackboard Lower Bounds (`thm:+kl`, `thm:+kl-non`)

This module proves the unconditional `Ω(s + n^{4/3 - ε} log s)` (duplication model) and
`Ω(s + n^{4/3 - ε})` (non-duplication model) blackboard communication lower bounds for additive
`+k`-spanners (Theorems `thm:+kl` and `thm:+kl-non`, `main.tex:917, 923`) of Chun Jiang Zhu
(`arXiv:2302.09652`) under standard Lean axioms, without any unproved external axioms.

## Construction overview

Following the Abboud–Bodwin obstacle-graph paradigm (`[AB16]`):
1. Fix `k : ℕ` (`1 ≤ k`) and `ε > 0`; choose dimension `d := ⌈3 / ε⌉ + 2` so that
   `4 / 3 - ε < 4 d / (3 d + 2)`, and set `L := k + 1` (yielding `2 L` long-step layers and
   `2 L - 1 = 2 k + 1` internal bipartite `K_{M, M}` port-switching gadgets).
2. For scaling parameter `q ≥ 1` (`R := 2 L q`, `M := R^d`), each long edge between consecutive
   layers changes either the `x`-coordinate or the `y`-coordinate on `[R]^d` and is subdivided into
   a path of exact length `W_0 + (k + 1) * ‖u' - u‖₂²` (with `W_0 = Θ_{k,d}(q²)` chosen so that any
   walk taking `≥ 2 L + 1` long steps exceeds every canonical path length by `> k`).
3. Each bundle `B_p` (`p = (x₀, y₀, Δx, Δy)`) consists of the `2 L - 1` short `(IN, OUT)` edges
   along the unique constant-velocity path `u_j = x₀ + j Δx`, `v_j = y₀ + j Δy`. By strict
   convexity of integer squared step lengths (`∑ (a_i - Δ)² ≥ 2` whenever `∑ a_i = L Δ` and not all
   `a_i = Δ`) and bipartiteness of each internal gadget (`≥ 3` short edges when the direct `(IN,
   OUT)` edge is deleted, adding `2 (2 L - 1) = 4 k + 2 > k`), deleting all edges of `B_p` increases
   the `s_p–t_p` distance by strictly more than `k`, even when all other bundles `B_{p'}` are
   present.
4. There are `L^{2 d} q^{4 d} = Ω_{k, ε}(n^{4/3 - ε})` pairwise edge-disjoint bundles disjoint from
   the subdivided backbone `G₀`. Plugging `(G₀, B)` into the backbone-extended rectangle and
   transcript-counting lemmas yields `thm_plus_k_lower` and `thm_plus_k_lower_non`.

## Main results

- `Papers.arxiv_2302_09652.abboudBodwin_graph_bundles`: explicit `Ω_{k,ε}(n^{4/3 - ε})` family of
  pairwise edge-disjoint `+k`-critical bundles disjoint from a backbone graph on `Fin n`.
- `Papers.arxiv_2302_09652.thm_plus_k_lower` (`thm:+kl`, `main.tex:917`):
  `Ω(s + n^{4/3 - ε} log s)` duplication blackboard lower bound for `+k`-spanners.
- `Papers.arxiv_2302_09652.thm_plus_k_lower_non` (`thm:+kl-non`, `main.tex:923`):
  `Ω(s + n^{4/3 - ε})` non-duplication blackboard lower bound for `+k`-spanners.
-/

public section

namespace Papers.arxiv_2302_09652

open SimpleGraph

/-! ### 1. Backbone-Extended Bundle Lower-Bound Lemmas -/


section BackboneLowerBounds

/-- **Backbone-extended duplication bundle lower bound**: if `G₀` is a fixed backbone graph on
`Fin n`, `B_0, …, B_{m-1}` are pairwise edge-disjoint subgraphs disjoint from `G₀`, and every valid
`Q`-spanner `H` of `G₀ ⊔ ⨆ e, B e` must contain at least one edge from every `B e`, then every
subgraph-outputting randomized blackboard protocol `P` with success probability `≥ 2 / 3` on all
duplication instances satisfies `(2 / 3) * s^m ≤ 2 ^ P.cost`. -/
theorem lemma_lb_bundles_backbone {n s m : ℕ} (hs : 2 ≤ s)
    (G₀ : SimpleGraph (Fin n)) (B : Fin m → SimpleGraph (Fin n))
    (hG₀_disj : ∀ e : Fin m, Disjoint G₀ (B e))
    (hB_disj : ∀ e₁ e₂ : Fin m, e₁ ≠ e₂ → Disjoint (B e₁) (B e₂))
    (Q : SimpleGraph (Fin n) → SimpleGraph (Fin n) → Prop)
    (hcrit : ∀ H : SimpleGraph (Fin n), Q (G₀ ⊔ ⨆ e : Fin m, B e) H →
      ∀ e : Fin m, ∃ u v : Fin n, (B e).Adj u v ∧ H.Adj u v)
    (P : RandomizedBlackboardProtocol s (fun _ ↦ SimpleGraph (Fin n)) (SimpleGraph (Fin n)))
    (hsub : ∀ (r : Fin P.numCoins) (D : DistributedGraph s (Fin n)),
      (P.proto r).run D ≤ D.unionGraph)
    (hsucc : ∀ D : DistributedGraph s (Fin n),
      (2 / 3 : ℝ) ≤ P.probSatisfies D (Q D.unionGraph)) :
    (2 / 3 : ℝ) * (s : ℝ) ^ m ≤ (2 : ℝ) ^ P.cost := by
  classical
  have hB_nonempty : ∀ e : Fin m, ∃ u v : Fin n, (B e).Adj u v := by
    intro e
    let D0 : DistributedGraph s (Fin n) := fun _ ↦ G₀ ⊔ ⨆ e' : Fin m, B e'
    have hD0_u : D0.unionGraph = G₀ ⊔ ⨆ e' : Fin m, B e' := by
      ext u v
      simp [D0, DistributedGraph.unionGraph_adj, show Nonempty (Fin s) from ⟨⟨0, by omega⟩⟩]
    have hp := hsucc D0
    rw [hD0_u, P.probSatisfies_eq_sum] at hp
    have hex : ∃ r : Fin P.numCoins, Q (G₀ ⊔ ⨆ e' : Fin m, B e') ((P.proto r).run D0) := by
      by_contra hnot; push Not at hnot
      have h0 : (∑ r : Fin P.numCoins,
          if Q (G₀ ⊔ ⨆ e' : Fin m, B e') ((P.proto r).run D0) then (P.dist r).toReal else 0) =
          0 := Finset.sum_eq_zero fun r _ ↦ by simp [hnot r]
      linarith
    obtain ⟨r, hr⟩ := hex
    obtain ⟨u, v, huv, _⟩ := hcrit _ hr e
    exact ⟨u, v, huv⟩
  -- Place `G₀` at every site (duplication allowed!) and bundle `B e` uniquely at site `f e`.
  let instOf : (Fin m → Fin s) → DistributedGraph s (Fin n) :=
    fun f j ↦ G₀ ⊔ bundleUnion B (fun e ↦ f e = j)
  have hinst_union : ∀ f : Fin m → Fin s, (instOf f).unionGraph = G₀ ⊔ ⨆ e : Fin m, B e := by
    intro f; ext u v
    simp only [DistributedGraph.unionGraph_adj, instOf, SimpleGraph.sup_adj, bundleUnion_adj,
      SimpleGraph.iSup_adj]
    constructor
    · rintro ⟨_, h0 | ⟨e, _, he⟩⟩
      · exact Or.inl h0
      · exact Or.inr ⟨e, he⟩
    · rintro (h0 | ⟨e, he⟩)
      · exact ⟨⟨0, by omega⟩, Or.inl h0⟩
      · exact ⟨f e, Or.inr ⟨e, rfl, he⟩⟩
  have hnotG₀ : ∀ e u v, (B e).Adj u v → ¬ G₀.Adj u v := fun e u v hB h0 ↦ by
    have hbot : (G₀ ⊓ B e).Adj u v := ⟨h0, hB⟩
    rw [disjoint_iff.mp (hG₀_disj e)] at hbot
    exact hbot
  have hinst_inj : Function.Injective instOf := by
    intro f g hfg
    funext e
    obtain ⟨u, v, huv⟩ := hB_nonempty e
    have hf : (instOf f (f e)).Adj u v := Or.inr ((bundleUnion_adj B _ u v).mpr ⟨e, rfl, huv⟩)
    rw [hfg] at hf
    rcases hf with h0 | hbun
    · exact absurd h0 (hnotG₀ e u v huv)
    · obtain ⟨e', he'_eq, he'_adj⟩ := (bundleUnion_adj B _ u v).mp hbun
      have he_eq : e' = e := by
        by_contra hne
        have hbot : (B e' ⊓ B e).Adj u v := ⟨he'_adj, huv⟩
        rw [disjoint_iff.mp (hB_disj e' e hne)] at hbot
        exact hbot
      rw [he_eq] at he'_eq
      exact he'_eq.symm
  let S : Finset (DistributedGraph s (Fin n)) := Finset.univ.image instOf
  have hS_card : S.card = s ^ m := by
    rw [Finset.card_image_of_injective _ hinst_inj, Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_fin]
  have hbound := randomized_bb_two_pow_cost_ge P
    (fun (D : DistributedGraph s (Fin n)) H ↦ Q D.unionGraph H) S (q := 2 / 3)
    (fun D _ ↦ hsucc D) (by
      intro r D₁ hD₁ D₂ hD₂ hQ₁ hQ₂ hleaf
      obtain ⟨f, _, rfl⟩ := Finset.mem_image.mp hD₁
      obtain ⟨g, _, rfl⟩ := Finset.mem_image.mp hD₂
      by_contra hne
      have hfg : f ≠ g := fun h ↦ hne (congrArg instOf h)
      have hex : ∃ e : Fin m, f e ≠ g e := by
        by_contra hall; push Not at hall; exact hfg (funext hall)
      obtain ⟨e₀, he₀⟩ := hex
      let z : DistributedGraph s (Fin n) := fun j ↦
        if j = f e₀ then instOf g (f e₀) else instOf f j
      have hz_coord : ∀ j : Fin s, z j = instOf f j ∨ z j = instOf g j := fun j ↦ by
        dsimp only [z]; split_ifs with h
        · subst h; exact Or.inr rfl
        · exact Or.inl rfl
      have hrun_z : (P.proto r).run z = (P.proto r).run (instOf f) :=
        ((P.proto r).leafIdx_eq_imp_hybrid hleaf hz_coord).2
      rw [hinst_union f] at hQ₁
      obtain ⟨u, v, huvB, huvH⟩ := hcrit _ hQ₁ e₀
      have huv_z : z.unionGraph.Adj u v := hsub r z (hrun_z.symm ▸ huvH)
      obtain ⟨j, hj⟩ := (z.unionGraph_adj u v).mp huv_z
      dsimp only [z] at hj
      by_cases hjf : j = f e₀
      · simp only [hjf, ↓reduceIte, instOf, SimpleGraph.sup_adj, bundleUnion_adj] at hj
        rcases hj with h0 | ⟨e', he'_eq, he'_adj⟩
        · exact hnotG₀ e₀ u v huvB h0
        · have heq : e' = e₀ := by
            by_contra hne'
            have hbot : (B e' ⊓ B e₀).Adj u v := ⟨he'_adj, huvB⟩
            rw [disjoint_iff.mp (hB_disj e' e₀ hne')] at hbot
            exact hbot
          rw [heq] at he'_eq
          exact he₀ he'_eq.symm
      · simp only [hjf, ↓reduceIte, instOf, SimpleGraph.sup_adj, bundleUnion_adj] at hj
        rcases hj with h0 | ⟨e', he'_eq, he'_adj⟩
        · exact hnotG₀ e₀ u v huvB h0
        · have heq : e' = e₀ := by
            by_contra hne'
            have hbot : (B e' ⊓ B e₀).Adj u v := ⟨he'_adj, huvB⟩
            rw [disjoint_iff.mp (hB_disj e' e₀ hne')] at hbot
            exact hbot
          rw [heq] at he'_eq
          exact hjf he'_eq.symm)
  rw [hS_card] at hbound
  simpa only [Nat.cast_pow] using hbound

/-- **Backbone-extended non-duplication bundle lower bound**: placing `G₀ ⊔ bundleUnion B mask` at
site `0` and `⊥` at all other sites produces `2^m` non-duplicating instances requiring
`(2 / 3) * 2^m ≤ 2 ^ P.cost` for every randomized blackboard protocol `P` succeeding with
probability `≥ 2 / 3` on all non-duplication instances. -/
theorem lemma_lb_non_bundles_backbone {n s m : ℕ} (hs : 0 < s)
    (G₀ : SimpleGraph (Fin n)) (B : Fin m → SimpleGraph (Fin n))
    (hG₀_disj : ∀ e : Fin m, Disjoint G₀ (B e))
    (hB_disj : ∀ e₁ e₂ : Fin m, e₁ ≠ e₂ → Disjoint (B e₁) (B e₂))
    (Q : SimpleGraph (Fin n) → SimpleGraph (Fin n) → Prop)
    (hcrit : ∀ (mask : Fin m → Bool) (H : SimpleGraph (Fin n)),
      Q (G₀ ⊔ bundleUnion B (fun e ↦ mask e = true)) H →
      ∀ e : Fin m, (∃ u v : Fin n, (B e).Adj u v ∧ H.Adj u v) ↔ mask e = true)
    (P : RandomizedBlackboardProtocol s (fun _ ↦ SimpleGraph (Fin n)) (SimpleGraph (Fin n)))
    (hsucc : ∀ D : DistributedGraph s (Fin n), D.IsNonDuplication →
      (2 / 3 : ℝ) ≤ P.probSatisfies D (Q D.unionGraph)) :
    (2 / 3 : ℝ) * (2 : ℝ) ^ m ≤ (2 : ℝ) ^ P.cost := by
  classical
  let instOf : (Fin m → Bool) → DistributedGraph s (Fin n) :=
    fun mask j ↦ if j = ⟨0, hs⟩ then G₀ ⊔ bundleUnion B (fun e ↦ mask e = true) else ⊥
  have hinst_nondup : ∀ mask, (instOf mask).IsNonDuplication := by
    intro mask
    rw [DistributedGraph.isNonDuplication_iff]
    intro i j hij u v hi hj
    dsimp only [instOf] at hi hj
    split_ifs at hi hj with hi0 hj0
    · exact hij (hi0.trans hj0.symm)
    · exact hj
    · exact hi
    · exact hi
  have hinst_union : ∀ mask,
      (instOf mask).unionGraph = G₀ ⊔ bundleUnion B (fun e ↦ mask e = true) :=
    fun mask ↦ unionGraph_single_site ⟨0, hs⟩ (G₀ ⊔ bundleUnion B (fun e ↦ mask e = true))
  have hnotG₀ : ∀ e u v, (B e).Adj u v → ¬ G₀.Adj u v := fun e u v hB h0 ↦ by
    have hbot : (G₀ ⊓ B e).Adj u v := ⟨h0, hB⟩
    rw [disjoint_iff.mp (hG₀_disj e)] at hbot
    exact hbot
  have hB_nonempty : ∀ e : Fin m, ∃ u v : Fin n, (B e).Adj u v := by
    intro e
    let mask1 : Fin m → Bool := fun _ ↦ true
    have hp := hsucc (instOf mask1) (hinst_nondup mask1)
    rw [hinst_union mask1, P.probSatisfies_eq_sum] at hp
    have hex : ∃ r : Fin P.numCoins,
        Q (G₀ ⊔ bundleUnion B (fun e' ↦ mask1 e' = true)) ((P.proto r).run (instOf mask1)) := by
      by_contra hnot; push Not at hnot
      have h0 : (∑ r : Fin P.numCoins,
          if Q (G₀ ⊔ bundleUnion B (fun e' ↦ mask1 e' = true)) ((P.proto r).run (instOf mask1))
          then (P.dist r).toReal else 0) = 0 := Finset.sum_eq_zero fun r _ ↦ by simp [hnot r]
      linarith
    obtain ⟨r, hr⟩ := hex
    obtain ⟨u, v, huv, _⟩ := (hcrit mask1 _ hr e).mpr rfl
    exact ⟨u, v, huv⟩
  have hinst_inj : Function.Injective instOf := by
    intro m₁ m₂ heq
    funext e
    obtain ⟨u, v, huv⟩ := hB_nonempty e
    have h0 := congrFun heq ⟨0, hs⟩
    simp only [instOf, ↓reduceIte] at h0
    have hiff : m₁ e = true ↔ m₂ e = true := by
      have hmem : ∀ mask : Fin m → Bool,
          (G₀ ⊔ bundleUnion B (fun e' ↦ mask e' = true)).Adj u v ↔ mask e = true := by
        intro mask
        simp only [SimpleGraph.sup_adj, bundleUnion_adj]
        constructor
        · rintro (hG0 | ⟨e', hm', he'⟩)
          · exact absurd hG0 (hnotG₀ e u v huv)
          · have : e' = e := by
              by_contra hne
              have hbot : (B e' ⊓ B e).Adj u v := ⟨he', huv⟩
              rw [disjoint_iff.mp (hB_disj e' e hne)] at hbot
              exact hbot
            rwa [← this]
        · intro hm; exact Or.inr ⟨e, hm, huv⟩
      rw [← hmem m₁, ← hmem m₂, h0]
    cases h1 : m₁ e <;> cases h2 : m₂ e <;> simp [h1, h2] at hiff ⊢
  let S : Finset (DistributedGraph s (Fin n)) := Finset.univ.image instOf
  have hS_card : S.card = 2 ^ m := by
    rw [Finset.card_image_of_injective _ hinst_inj, Finset.card_univ, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin]
  have hbound := randomized_bb_two_pow_cost_ge P
    (fun (D : DistributedGraph s (Fin n)) H ↦ Q D.unionGraph H) S (q := 2 / 3)
    (fun D hD ↦ by
      obtain ⟨mask, _, rfl⟩ := Finset.mem_image.mp hD
      exact hsucc (instOf mask) (hinst_nondup mask))
    (by
      intro r D₁ hD₁ D₂ hD₂ hQ₁ hQ₂ hleaf
      obtain ⟨m₁, _, rfl⟩ := Finset.mem_image.mp hD₁
      obtain ⟨m₂, _, rfl⟩ := Finset.mem_image.mp hD₂
      have hrun_eq : (P.proto r).run (instOf m₁) = (P.proto r).run (instOf m₂) :=
        (P.proto r).run_eq_of_leafIdx_eq hleaf
      rw [hinst_union m₁] at hQ₁
      rw [hinst_union m₂, ← hrun_eq] at hQ₂
      congr 1
      funext e
      have h1 := hcrit m₁ _ hQ₁ e
      have h2 := hcrit m₂ _ hQ₂ e
      have hiff : m₁ e = true ↔ m₂ e = true := h1.symm.trans h2
      cases hm1 : m₁ e <;> cases hm2 : m₂ e <;> simp [hm1, hm2] at hiff ⊢)
  rw [hS_card] at hbound
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using hbound

end BackboneLowerBounds

/-! ### 2. Deterministic Quadratic-Weight Layered Graph with Bipartite Port Gadgets -/


section AbboudBodwinCriticality

/-- Bipartite short-walk splitting lemma for a zero-backward `MacroWalk` starting at `mIn t x y a`:
before its next `.fwd` step, every `.short` step stays inside `(t, x, y)` and alternates `mIn` ↔
`mOut`, so the next `.fwd` edge `e` has `e.1.1 = t + 1`, starts at `mOut t x y b`, and the short
prefix has length `c ≥ 1`, with `c ≥ 3` whenever the direct edge `(mIn t x y a, mOut t x y b)` is
missing from `H`. -/
private lemma split_short_prefix {k d q : ℕ} {H : SimpleGraph (AbboudV k d q)}
    (hH : H ≤ fullAbboudGraph k d q) :
    ∀ {u w : MacroV k d q} (mw : MacroWalk H u w),
      mw.numBwd = 0 →
      (∀ t x y a, u = mIn t x y a → 0 < mw.numFwd →
        ∃ (e : LongEdge k d q) (c : ℕ) (rest : MacroWalk H (longEnd e) w),
          e.1.1 = t.1 + 1 ∧ e.2.1 = x ∧ e.2.2.1 = y ∧
          rest.numBwd = 0 ∧ rest.numFwd + 1 = mw.numFwd ∧
          mw.len = c + longWeight k d q e + rest.len ∧
          1 ≤ c ∧ (¬ H.Adj (vMacro (mIn t x y a)) (vMacro (mOut t x y e.2.2.2)) → 3 ≤ c)) ∧
      (∀ t x y b, u = mOut t x y b → 0 < mw.numFwd →
        ∃ (e : LongEdge k d q) (c : ℕ) (rest : MacroWalk H (longEnd e) w),
          e.1.1 = t.1 + 1 ∧ e.2.1 = x ∧ e.2.2.1 = y ∧
          rest.numBwd = 0 ∧ rest.numFwd + 1 = mw.numFwd ∧
          mw.len = c + longWeight k d q e + rest.len ∧
          (c = 0 → e.2.2.2 = b) ∧ (c ≠ 0 → 2 ≤ c)) := by
  intro u w mw
  induction mw with
  | nil u =>
      intro _
      exact ⟨fun _ _ _ _ _ hpos ↦ by simp [MacroWalk.numFwd_nil] at hpos,
             fun _ _ _ _ _ hpos ↦ by simp [MacroWalk.numFwd_nil] at hpos⟩
  | @short u v w hadj rest ih =>
      intro hbwd
      have hbwd' : rest.numBwd = 0 := hbwd
      obtain ⟨ih_in, ih_out⟩ := ih hbwd'
      constructor
      · intro t x y a hu hpos
        subst hu
        obtain ⟨t', x', y', a', b', ⟨h1, h2⟩ | ⟨h1, _⟩⟩ := fullAbboudGraph_adj_vMacro (hH hadj)
        · simp only [Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq] at h1
          obtain ⟨rfl, rfl, rfl, rfl⟩ := h1
          obtain ⟨e, c, rest', he1, hex, hey, hrb, hrf, hlen, hc0, hcne⟩ := ih_out t x y b' h2 hpos
          refine ⟨e, c + 1, rest', he1, hex, hey, hrb, hrf, ?_, by omega, ?_⟩
          · rw [MacroWalk.len_short]; omega
          · intro hmiss
            by_cases hc : c = 0
            · have hb_eq := hc0 hc
              rw [← hb_eq] at h2
              exact absurd (h2 ▸ hadj) hmiss
            · have := hcne hc; omega
        · simp at h1
      · intro t x y b hu hpos
        subst hu
        obtain ⟨t', x', y', a', b', ⟨h1, _⟩ | ⟨h1, h2⟩⟩ := fullAbboudGraph_adj_vMacro (hH hadj)
        · simp at h1
        · simp only [Sum.inr.injEq, Prod.mk.injEq] at h1
          obtain ⟨rfl, rfl, rfl, rfl⟩ := h1
          obtain ⟨e, c, rest', he1, hex, hey, hrb, hrf, hlen, hc1, _⟩ := ih_in t x y a' h2 hpos
          refine ⟨e, c + 1, rest', he1, hex, hey, hrb, hrf, ?_, by omega, fun _ ↦ by omega⟩
          rw [MacroWalk.len_short]; omega
  | @fwd e w rest ih =>
      intro hbwd
      constructor
      · intro t x y a hu _
        exact absurd hu (longStart_ne_mIn e t x y a)
      · intro t x y b hu _
        obtain ⟨he1, hx, hy, hb⟩ := longStart_eq_mOut hu
        refine ⟨e, 0, rest, he1, hx, hy, hbwd, ?_, ?_, fun _ ↦ hb, fun h ↦ absurd rfl h⟩
        · rw [MacroWalk.numFwd_fwd]; omega
        · rw [MacroWalk.len_fwd, zero_add]
  | bwd _ =>
      intro hbwd
      rw [MacroWalk.numBwd_bwd] at hbwd
      omega

/-- Extracting the exact `2(k+1)` forward long-edge sequence from a zero-backward `MacroWalk`
starting at `mSrc x₀ y₀` and ending at `mDst x_dst y_dst`. -/
private lemma extract_monotone_edges {k d q : ℕ} {H : SimpleGraph (AbboudV k d q)}
    (hH : H ≤ fullAbboudGraph k d q) {x₀ y₀ x_dst y_dst : AbVec d (abR k q)}
    (mw : MacroWalk H (mSrc x₀ y₀) (mDst x_dst y_dst)) (hbwd : mw.numBwd = 0) :
    ∃ (E : Fin (2 * (k + 1)) → LongEdge k d q) (C : Fin (2 * (k + 1) - 1) → ℕ),
      (∀ s, (E s).1 = s) ∧
      (E ⟨0, by omega⟩).2.1 = x₀ ∧ (E ⟨0, by omega⟩).2.2.1 = y₀ ∧
      (E ⟨2 * (k + 1) - 1, by omega⟩).2.1 = x_dst ∧
      (E ⟨2 * (k + 1) - 1, by omega⟩).2.2.2 = y_dst ∧
      (∀ t : Fin (2 * (k + 1) - 1),
        if t.1 % 2 = 0 then
          (E ⟨t.1 + 1, by omega⟩).2.1 = (E ⟨t.1, by omega⟩).2.2.2 ∧
          (E ⟨t.1 + 1, by omega⟩).2.2.1 = (E ⟨t.1, by omega⟩).2.2.1 ∧
          (¬ H.Adj (vMacro (mIn t (E ⟨t.1, by omega⟩).2.2.2 (E ⟨t.1, by omega⟩).2.2.1
                (E ⟨t.1, by omega⟩).2.1))
              (vMacro (mOut t (E ⟨t.1, by omega⟩).2.2.2 (E ⟨t.1, by omega⟩).2.2.1
                (E ⟨t.1 + 1, by omega⟩).2.2.2)) → 3 ≤ C t)
        else
          (E ⟨t.1 + 1, by omega⟩).2.1 = (E ⟨t.1, by omega⟩).2.1 ∧
          (E ⟨t.1 + 1, by omega⟩).2.2.1 = (E ⟨t.1, by omega⟩).2.2.2 ∧
          (¬ H.Adj (vMacro (mIn t (E ⟨t.1, by omega⟩).2.1 (E ⟨t.1, by omega⟩).2.2.2
                (E ⟨t.1, by omega⟩).2.2.1))
              (vMacro (mOut t (E ⟨t.1, by omega⟩).2.1 (E ⟨t.1, by omega⟩).2.2.2
                (E ⟨t.1 + 1, by omega⟩).2.2.2)) → 3 ≤ C t)) ∧
      (∀ t, 1 ≤ C t) ∧
      mw.len = (∑ s : Fin (2 * (k + 1)), longWeight k d q (E s)) +
        ∑ t : Fin (2 * (k + 1) - 1), C t := by
  have hfwd_tot : mw.numFwd = 2 * (k + 1) := by
    have hb := mw.layer_balance hH
    rw [mLayer_mSrc, mLayer_mDst, hbwd] at hb
    omega
  -- First step from `mSrc x₀ y₀` MUST be `.fwd` (since no short edge touches `mSrc`).
  have hfirst : ∃ (e₀ : LongEdge k d q) (rest0 : MacroWalk H (longEnd e₀) (mDst x_dst y_dst)),
      longStart e₀ = mSrc x₀ y₀ ∧ rest0.numBwd = 0 ∧ rest0.numFwd = 2 * (k + 1) - 1 ∧
      mw.len = longWeight k d q e₀ + rest0.len := by
    generalize hu : mSrc x₀ y₀ = u at mw hfwd_tot hbwd
    cases mw with
    | nil => rw [MacroWalk.numFwd_nil] at hfwd_tot; omega
    | short hadj _ =>
        subst hu
        obtain ⟨_, _, _, _, _, ⟨h1, _⟩ | ⟨h1, _⟩⟩ := fullAbboudGraph_adj_vMacro (hH hadj) <;>
          simp at h1
    | bwd _ => rw [MacroWalk.numBwd_bwd] at hbwd; omega
    | @fwd e₀ _ rest0 =>
        refine ⟨e₀, rest0, rfl, hbwd, ?_, rfl⟩
        rw [MacroWalk.numFwd_fwd] at hfwd_tot; omega
  obtain ⟨e₀, rest0, hstart, hrest0_bwd, hrest0_fwd, hmw_len⟩ := hfirst
  have he₀_props : e₀.1.1 = 0 ∧ e₀.2.1 = x₀ ∧ e₀.2.2.1 = y₀ :=
    longStart_eq_mSrc hstart
  have hpeel : ∀ (rem : ℕ) (hrem : rem ≤ 2 * (k + 1) - 1) (e_cur : LongEdge k d q)
      (hcur : e_cur.1.1 + rem = 2 * (k + 1) - 1)
      (mw_cur : MacroWalk H (longEnd e_cur) (mDst x_dst y_dst)),
      mw_cur.numBwd = 0 → mw_cur.numFwd = rem →
      ∃ (E_tail : Fin (rem + 1) → LongEdge k d q) (C_tail : Fin rem → ℕ),
        E_tail ⟨0, Nat.succ_pos _⟩ = e_cur ∧
        (∀ j : Fin (rem + 1), (E_tail j).1.1 = e_cur.1.1 + j.1) ∧
        (E_tail ⟨rem, Nat.lt_succ_self _⟩).2.1 = x_dst ∧
        (E_tail ⟨rem, Nat.lt_succ_self _⟩).2.2.2 = y_dst ∧
        (∀ j : Fin rem,
          let e_prev := E_tail j.castSucc
          let e_next := E_tail j.succ
          let t : Fin (2 * (k + 1) - 1) := ⟨e_cur.1.1 + j.1, by omega⟩
          1 ≤ C_tail j ∧
          if (e_cur.1.1 + j.1) % 2 = 0 then
            e_next.2.1 = e_prev.2.2.2 ∧ e_next.2.2.1 = e_prev.2.2.1 ∧
            (¬ H.Adj (vMacro (mIn t e_prev.2.2.2 e_prev.2.2.1 e_prev.2.1))
                (vMacro (mOut t e_prev.2.2.2 e_prev.2.2.1 e_next.2.2.2)) → 3 ≤ C_tail j)
          else
            e_next.2.1 = e_prev.2.1 ∧ e_next.2.2.1 = e_prev.2.2.2 ∧
            (¬ H.Adj (vMacro (mIn t e_prev.2.1 e_prev.2.2.2 e_prev.2.2.1))
                (vMacro (mOut t e_prev.2.1 e_prev.2.2.2 e_next.2.2.2)) → 3 ≤ C_tail j)) ∧
        mw_cur.len = (∑ j : Fin rem, longWeight k d q (E_tail j.succ)) +
          ∑ j : Fin rem, C_tail j := by
    intro rem
    induction rem with
    | zero =>
        intro _ e_cur hcur mw_cur hbwd_c hfwd_c
        have he_end : longEnd e_cur = mDst e_cur.2.1 e_cur.2.2.2 :=
          longEnd_of_last (by omega)
        have hnil : e_cur.2.1 = x_dst ∧ e_cur.2.2.2 = y_dst ∧ mw_cur.len = 0 := by
          generalize hu : longEnd e_cur = u at mw_cur hbwd_c hfwd_c
          cases mw_cur with
          | nil =>
              have hEq : mDst e_cur.2.1 e_cur.2.2.2 = mDst x_dst y_dst := he_end.symm.trans hu
              obtain ⟨hx, hy⟩ := mDst_injective hEq
              exact ⟨hx, hy, rfl⟩
          | short hadj _ =>
              have hadj' := (hu.symm.trans he_end) ▸ hH hadj
              obtain ⟨_, _, _, _, _, ⟨h1, _⟩ | ⟨h1, _⟩⟩ := fullAbboudGraph_adj_vMacro hadj' <;>
                simp at h1
          | fwd _ => rw [MacroWalk.numFwd_fwd] at hfwd_c; omega
          | bwd _ => rw [MacroWalk.numBwd_bwd] at hbwd_c; omega
        refine ⟨fun _ ↦ e_cur, fun j ↦ Fin.elim0 j, rfl, fun j ↦ by simp [Fin.eq_zero j],
          hnil.1, hnil.2.1, fun j ↦ Fin.elim0 j, by simp [hnil.2.2]⟩
    | succ rem ih =>
        intro hrem e_cur hcur mw_cur hbwd_c hfwd_c
        have hne_end : ¬ e_cur.1.1 + 1 = 2 * (k + 1) := by omega
        let t : Fin (2 * (k + 1) - 1) := ⟨e_cur.1.1, by omega⟩
        by_cases hpar : e_cur.1.1 % 2 = 0
        · have hend_eq : longEnd e_cur = mIn t e_cur.2.2.2 e_cur.2.2.1 e_cur.2.1 :=
            longEnd_of_even hne_end hpar
          obtain ⟨e_next, c0, rest_next, he_n1, he_nx, he_ny, hr_bwd, hr_fwd, hlen0, hc1, hc3⟩ :=
            (split_short_prefix hH mw_cur hbwd_c).1 t e_cur.2.2.2 e_cur.2.2.1 e_cur.2.1
              hend_eq (by omega)
          have he_n1' : e_next.1.1 = e_cur.1.1 + 1 := he_n1
          obtain ⟨Et, Ct, hEt0, hEt_idx, hEt_x, hEt_y, hEt_step, hEt_len⟩ :=
            ih (by omega) e_next (by omega) rest_next hr_bwd (by omega)
          refine ⟨Fin.cons e_cur Et, Fin.cons c0 Ct, rfl, fun j ↦ ?_, hEt_x, hEt_y,
            fun j ↦ ?_, ?_⟩
          · refine Fin.cases ?_ (fun j' ↦ ?_) j
            · simp
            · simp only [Fin.cons_succ, Fin.val_succ, hEt_idx j']; omega
          · refine Fin.cases ?_ (fun j' ↦ ?_) j
            · have hcons1 : Fin.cons (α := fun _ ↦ LongEdge k d q) e_cur Et
                  (0 : Fin (rem + 1)).succ = e_next := by
                rw [Fin.cons_succ]; exact hEt0
              simp only [Fin.castSucc_zero, Fin.cons_zero, Fin.val_zero, add_zero, hcons1, hpar,
                ↓reduceIte]
              exact ⟨hc1, he_nx, he_ny, hc3⟩
            · have hstep := hEt_step j'
              have hadd : e_cur.1.1 + (j'.1 + 1) = e_next.1.1 + j'.1 := by omega
              have ht_eq : (⟨e_cur.1.1 + (j'.1 + 1), by omega⟩ : Fin (2 * (k + 1) - 1)) =
                  ⟨e_next.1.1 + j'.1, by omega⟩ := Fin.ext hadd
              simpa only [Fin.castSucc_succ, Fin.cons_succ, Fin.val_succ, hadd, ht_eq] using hstep
          · have hsum_w :
                (∑ j : Fin (rem + 1), longWeight k d q ((Fin.cons e_cur Et :
                    Fin (rem + 2) → LongEdge k d q) j.succ)) =
                  longWeight k d q e_next + ∑ x : Fin rem, longWeight k d q (Et x.succ) := by
              rw [Fin.sum_univ_succ]
              have h0 : Fin.cons (α := fun _ ↦ LongEdge k d q) e_cur Et
                  (0 : Fin (rem + 1)).succ = e_next := by
                rw [Fin.cons_succ]; exact hEt0
              rw [h0]
              congr 1
            have hsum_c : (∑ j : Fin (rem + 1), (Fin.cons c0 Ct : Fin (rem + 1) → ℕ) j) =
                c0 + ∑ x : Fin rem, Ct x := by
              rw [Fin.sum_univ_succ]; simp
            rw [hsum_w, hsum_c]
            omega
        · have hend_eq : longEnd e_cur = mIn t e_cur.2.1 e_cur.2.2.2 e_cur.2.2.1 :=
            longEnd_of_odd hne_end hpar
          obtain ⟨e_next, c0, rest_next, he_n1, he_nx, he_ny, hr_bwd, hr_fwd, hlen0, hc1, hc3⟩ :=
            (split_short_prefix hH mw_cur hbwd_c).1 t e_cur.2.1 e_cur.2.2.2 e_cur.2.2.1
              hend_eq (by omega)
          have he_n1' : e_next.1.1 = e_cur.1.1 + 1 := he_n1
          obtain ⟨Et, Ct, hEt0, hEt_idx, hEt_x, hEt_y, hEt_step, hEt_len⟩ :=
            ih (by omega) e_next (by omega) rest_next hr_bwd (by omega)
          refine ⟨Fin.cons e_cur Et, Fin.cons c0 Ct, rfl, fun j ↦ ?_, hEt_x, hEt_y,
            fun j ↦ ?_, ?_⟩
          · refine Fin.cases ?_ (fun j' ↦ ?_) j
            · simp
            · simp only [Fin.cons_succ, Fin.val_succ, hEt_idx j']; omega
          · refine Fin.cases ?_ (fun j' ↦ ?_) j
            · have hcons1 : Fin.cons (α := fun _ ↦ LongEdge k d q) e_cur Et
                  (0 : Fin (rem + 1)).succ = e_next := by
                rw [Fin.cons_succ]; exact hEt0
              simp only [Fin.castSucc_zero, Fin.cons_zero, Fin.val_zero, add_zero, hcons1, hpar,
                ↓reduceIte]
              exact ⟨hc1, he_nx, he_ny, hc3⟩
            · have hstep := hEt_step j'
              have hadd : e_cur.1.1 + (j'.1 + 1) = e_next.1.1 + j'.1 := by omega
              have ht_eq : (⟨e_cur.1.1 + (j'.1 + 1), by omega⟩ : Fin (2 * (k + 1) - 1)) =
                  ⟨e_next.1.1 + j'.1, by omega⟩ := Fin.ext hadd
              simpa only [Fin.castSucc_succ, Fin.cons_succ, Fin.val_succ, hadd, ht_eq] using hstep
          · have hsum_w :
                (∑ j : Fin (rem + 1), longWeight k d q ((Fin.cons e_cur Et :
                    Fin (rem + 2) → LongEdge k d q) j.succ)) =
                  longWeight k d q e_next + ∑ x : Fin rem, longWeight k d q (Et x.succ) := by
              rw [Fin.sum_univ_succ]
              have h0 : Fin.cons (α := fun _ ↦ LongEdge k d q) e_cur Et
                  (0 : Fin (rem + 1)).succ = e_next := by
                rw [Fin.cons_succ]; exact hEt0
              rw [h0]
              congr 1
            have hsum_c : (∑ j : Fin (rem + 1), (Fin.cons c0 Ct : Fin (rem + 1) → ℕ) j) =
                c0 + ∑ x : Fin rem, Ct x := by
              rw [Fin.sum_univ_succ]; simp
            rw [hsum_w, hsum_c]
            omega
  obtain ⟨Et, Ct, hEt0, hEt_idx, hEt_x, hEt_y, hEt_step, hEt_len⟩ :=
    hpeel (2 * (k + 1) - 1) le_rfl e₀ (by omega) rest0 hrest0_bwd hrest0_fwd
  have hcard : 2 * (k + 1) - 1 + 1 = 2 * (k + 1) := by omega
  let E : Fin (2 * (k + 1)) → LongEdge k d q := fun s ↦ Et ⟨s.1, by omega⟩
  refine ⟨E, Ct, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s
    have hidx := hEt_idx ⟨s.1, by omega⟩
    apply Fin.ext
    dsimp only [E]
    dsimp only at hidx
    omega
  · dsimp only [E]; rw [hEt0]; exact he₀_props.2.1
  · dsimp only [E]; rw [hEt0]; exact he₀_props.2.2
  · exact hEt_x
  · exact hEt_y
  · intro t
    have hs := (hEt_step t).2
    have hsum_t : e₀.1.1 + t.1 = t.1 := by omega
    have ht_eq : (⟨e₀.1.1 + t.1, by omega⟩ : Fin (2 * (k + 1) - 1)) = t := Fin.ext hsum_t
    have hE_prev : E ⟨t.1, by omega⟩ = Et t.castSucc := rfl
    have hE_next : E ⟨t.1 + 1, by omega⟩ = Et t.succ := rfl
    rw [hE_prev, hE_next]
    simpa only [hsum_t, ht_eq] using hs
  · intro t; exact (hEt_step t).1
  · rw [hmw_len, hEt_len]
    have hsum_eq : ∑ s : Fin (2 * (k + 1)), longWeight k d q (E s) =
        longWeight k d q e₀ + ∑ j : Fin (2 * (k + 1) - 1), longWeight k d q (Et j.succ) := by
      have heq1 : (∑ s : Fin (2 * (k + 1)), longWeight k d q (E s)) =
          ∑ s : Fin (2 * (k + 1) - 1 + 1), longWeight k d q (Et s) :=
        Fintype.sum_equiv (finCongr hcard.symm) _ _ (fun s ↦ rfl)
      rw [heq1, Fin.sum_univ_succ]
      have h0 : Et 0 = e₀ := hEt0
      rw [h0]
    omega

/-- **Core criticality theorem for every bundle `abBundle p`**: if `H ≤ fullAbboudGraph` contains
NO edge of `abBundle p`, then EVERY walk in `H` between the canonical endpoints of `p` has length
strictly greater than `canonLen p + k`! -/
private lemma walk_len_gt_of_missing_bundle {k d q : ℕ} {H : SimpleGraph (AbboudV k d q)}
    (hH : H ≤ fullAbboudGraph k d q) (p : BundleIdx k d q)
    (hmiss : ∀ u v : AbboudV k d q, (abBundle p).Adj u v → ¬ H.Adj u v)
    (w : H.Walk (vMacro (mSrc (wpX p ⟨0, by omega⟩) (wpY p ⟨0, by omega⟩)))
      (vMacro (mDst (wpX p ⟨k + 1, by omega⟩) (wpY p ⟨k + 1, by omega⟩)))) :
    canonLen p + k < w.length := by
  classical
  let qpath := w.toPath
  have hq_le : qpath.1.length ≤ w.length := w.length_bypass_le_length
  suffices hgt : canonLen p + k < qpath.1.length by omega
  obtain ⟨⟨mw, hmw_len⟩⟩ := compress_path hH qpath.1.length qpath.1 qpath.2 le_rfl
  rw [← hmw_len]
  have hbal := mw.layer_balance hH
  rw [mLayer_mSrc, mLayer_mDst] at hbal
  by_cases hbwd0 : mw.numBwd = 0
  · -- Case 2: strictly monotone (`2(k+1)` forward long edges, `0` backward).
    obtain ⟨E, C, hE_idx, hE0x, hE0y, hElastx, hElasty, hE_trans, hC_ge1, hlen_eq⟩ :=
      extract_monotone_edges hH mw hbwd0
    let X : Fin (k + 2) → AbVec d (abR k q) := fun j ↦
      if hj : j.1 < k + 1 then (E ⟨2 * j.1, by omega⟩).2.1
      else (E ⟨2 * (k + 1) - 1, by omega⟩).2.1
    let Y : Fin (k + 2) → AbVec d (abR k q) := fun j ↦
      if hj : j.1 < k + 1 then (E ⟨2 * j.1, by omega⟩).2.2.1
      else (E ⟨2 * (k + 1) - 1, by omega⟩).2.2.2
    have hX0 : X ⟨0, by omega⟩ = wpX p ⟨0, by omega⟩ := by
      dsimp only [X]
      have hlt : 0 < k + 1 := Nat.succ_pos k
      simp only [hlt, ↓reduceDIte]
      exact hE0x
    have hY0 : Y ⟨0, by omega⟩ = wpY p ⟨0, by omega⟩ := by
      dsimp only [Y]
      have hlt : 0 < k + 1 := Nat.succ_pos k
      simp only [hlt, ↓reduceDIte]
      exact hE0y
    have hXlast : X ⟨k + 1, by omega⟩ = wpX p ⟨k + 1, by omega⟩ := by
      dsimp only [X]; simp [hElastx]
    have hYlast : Y ⟨k + 1, by omega⟩ = wpY p ⟨k + 1, by omega⟩ := by
      dsimp only [Y]; simp [hElasty]
    have heven_step : ∀ i : Fin (k + 1),
        (E ⟨2 * i.1, by omega⟩).2.1 = X i.castSucc ∧
        (E ⟨2 * i.1, by omega⟩).2.2.1 = Y i.castSucc ∧
        (E ⟨2 * i.1, by omega⟩).2.2.2 = X i.succ := by
      intro i
      have h1 : (E ⟨2 * i.1, by omega⟩).2.1 = X i.castSucc := by
        dsimp only [X]; simp only [Fin.val_castSucc, i.2, ↓reduceDIte]
      have h2 : (E ⟨2 * i.1, by omega⟩).2.2.1 = Y i.castSucc := by
        dsimp only [Y]; simp only [Fin.val_castSucc, i.2, ↓reduceDIte]
      have htr_even := hE_trans ⟨2 * i.1, by omega⟩
      have hmod0 : (2 * i.1) % 2 = 0 := by omega
      simp only [hmod0, ↓reduceIte] at htr_even
      have h3 : (E ⟨2 * i.1, by omega⟩).2.2.2 = X i.succ := by
        by_cases hi : i.1 + 1 < k + 1
        · have htr_odd := hE_trans ⟨2 * i.1 + 1, by omega⟩
          have hmod1 : ¬ (2 * i.1 + 1) % 2 = 0 := by omega
          simp only [hmod1, ↓reduceIte] at htr_odd
          have hx_next : X i.succ = (E ⟨2 * (i.1 + 1), by omega⟩).2.1 := by
            simp only [X, Fin.val_succ, hi, ↓reduceDIte]
          rw [hx_next]
          have hidx_eq : (⟨2 * (i.1 + 1), by omega⟩ : Fin (2 * (k + 1))) =
              ⟨2 * i.1 + 1 + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
          rw [hidx_eq, htr_odd.1, htr_even.1]
        · have hi_eq : i.1 = k := by omega
          have hx_last : X i.succ = (E ⟨2 * (k + 1) - 1, by omega⟩).2.1 := by
            simp only [X, Fin.val_succ, hi, ↓reduceDIte]
          rw [hx_last]
          have hidx_eq : (⟨2 * (k + 1) - 1, by omega⟩ : Fin (2 * (k + 1))) =
              ⟨2 * i.1 + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
          rw [hidx_eq, htr_even.1]
      exact ⟨h1, h2, h3⟩
    have hodd_step : ∀ i : Fin (k + 1),
        (E ⟨2 * i.1 + 1, by omega⟩).2.1 = X i.succ ∧
        (E ⟨2 * i.1 + 1, by omega⟩).2.2.1 = Y i.castSucc ∧
        (E ⟨2 * i.1 + 1, by omega⟩).2.2.2 = Y i.succ := by
      intro i
      have htr_even := hE_trans ⟨2 * i.1, by omega⟩
      have hmod0 : (2 * i.1) % 2 = 0 := by omega
      simp only [hmod0, ↓reduceIte] at htr_even
      have h1 : (E ⟨2 * i.1 + 1, by omega⟩).2.1 = X i.succ := by
        rw [htr_even.1, (heven_step i).2.2]
      have h2 : (E ⟨2 * i.1 + 1, by omega⟩).2.2.1 = Y i.castSucc := by
        rw [htr_even.2.1, (heven_step i).2.1]
      have h3 : (E ⟨2 * i.1 + 1, by omega⟩).2.2.2 = Y i.succ := by
        by_cases hi : i.1 + 1 < k + 1
        · have htr_odd := hE_trans ⟨2 * i.1 + 1, by omega⟩
          have hmod1 : ¬ (2 * i.1 + 1) % 2 = 0 := by omega
          simp only [hmod1, ↓reduceIte] at htr_odd
          have hy_next : Y i.succ = (E ⟨2 * (i.1 + 1), by omega⟩).2.2.1 := by
            simp only [Y, Fin.val_succ, hi, ↓reduceDIte]
          rw [hy_next]
          have hidx_eq : (⟨2 * (i.1 + 1), by omega⟩ : Fin (2 * (k + 1))) =
              ⟨2 * i.1 + 1 + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
          rw [hidx_eq, htr_odd.2.1]
        · have hi_eq : i.1 = k := by omega
          have hy_last : Y i.succ = (E ⟨2 * (k + 1) - 1, by omega⟩).2.2.2 := by
            simp only [Y, Fin.val_succ, hi, ↓reduceDIte]
          rw [hy_last]
          have hidx_eq : (⟨2 * (k + 1) - 1, by omega⟩ : Fin (2 * (k + 1))) =
              ⟨2 * i.1 + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
          rw [hidx_eq]
      exact ⟨h1, h2, h3⟩
    -- Express the sum of long weights in terms of `X` and `Y`.
    have hlong_sum : (∑ s : Fin (2 * (k + 1)), longWeight k d q (E s)) =
        2 * (k + 1) * abW0 k d q +
          (k + 1) * ((∑ i : Fin (k + 1), abSqDist (X i.castSucc) (X i.succ)) +
            ∑ i : Fin (k + 1), abSqDist (Y i.castSucc) (Y i.succ)) := by
      have hpair_sum : ∀ (m : ℕ) (f : Fin (2 * m) → ℕ),
          ∑ s : Fin (2 * m), f s =
            (∑ i : Fin m, f ⟨2 * i.1, by omega⟩) + ∑ i : Fin m, f ⟨2 * i.1 + 1, by omega⟩ := by
        intro m
        induction m with
        | zero => intro f; simp
        | succ m ih =>
            intro f
            have h2m : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
            have hrew : ∑ s : Fin (2 * (m + 1)), f s =
                ∑ s : Fin ((2 * m + 1) + 1), f ⟨s.1, by omega⟩ :=
              Fintype.sum_equiv (finCongr h2m) _ _ (fun s ↦ rfl)
            rw [hrew, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc,
              Fin.sum_univ_castSucc (f := fun i : Fin (m + 1) ↦ f ⟨2 * i.1, by omega⟩),
              Fin.sum_univ_castSucc (f := fun i : Fin (m + 1) ↦ f ⟨2 * i.1 + 1, by omega⟩)]
            have ih' := ih (fun s : Fin (2 * m) ↦ f ⟨s.1, by omega⟩)
            simp only [Fin.val_castSucc, Fin.val_last] at ih' ⊢
            omega
      rw [hpair_sum (k + 1) (fun s ↦ longWeight k d q (E s))]
      have heven_w : ∀ i : Fin (k + 1),
          longWeight k d q (E ⟨2 * i.1, by omega⟩) =
            abW0 k d q + (k + 1) * abSqDist (X i.castSucc) (X i.succ) := fun i ↦ by
        have hidx : (E ⟨2 * i.1, by omega⟩).1.1 = 2 * i.1 := by rw [hE_idx]
        rw [longWeight_of_even _ (by omega), (heven_step i).1, (heven_step i).2.2]
      have hodd_w : ∀ i : Fin (k + 1),
          longWeight k d q (E ⟨2 * i.1 + 1, by omega⟩) =
            abW0 k d q + (k + 1) * abSqDist (Y i.castSucc) (Y i.succ) := fun i ↦ by
        have hidx : (E ⟨2 * i.1 + 1, by omega⟩).1.1 = 2 * i.1 + 1 := by rw [hE_idx]
        rw [longWeight_of_odd _ (by omega), (hodd_step i).2.1, (hodd_step i).2.2]
      simp_rw [heven_w, hodd_w, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      ring
    -- Apply 1D strict convexity coordinatewise to `X` and `Y`.
    have hX_conv : ∀ c : Fin d,
        (k + 1) * (p.2.2.1 c).1 ^ 2 ≤
          ∑ i : Fin (k + 1), (((X i.succ c).1 : ℤ) - ((X i.castSucc c).1 : ℤ)).natAbs ^ 2 ∧
        ((∃ j : Fin (k + 2), (X j c).1 ≠ (wpX p j c).1) →
          (k + 1) * (p.2.2.1 c).1 ^ 2 + 2 ≤
            ∑ i : Fin (k + 1), (((X i.succ c).1 : ℤ) - ((X i.castSucc c).1 : ℤ)).natAbs ^ 2) := by
      intro c
      have hend_c :
          (X ⟨k + 1, by omega⟩ c).1 = (X ⟨0, by omega⟩ c).1 + (k + 1) * (p.2.2.1 c).1 := by
        rw [hX0, hXlast, wpX_val, wpX_val]; simp
      have hsc := sum_sq_step_strict_convex (fun j : Fin (k + 2) ↦ (X j c).1) (p.2.2.1 c).1 hend_c
      refine ⟨hsc.1, fun ⟨j, hj⟩ ↦ hsc.2 ⟨j, ?_⟩⟩
      intro heq; apply hj; rw [heq, hX0, wpX_val, wpX_val]; simp
    have hY_conv : ∀ c : Fin d,
        (k + 1) * (p.2.2.2 c).1 ^ 2 ≤
          ∑ i : Fin (k + 1), (((Y i.succ c).1 : ℤ) - ((Y i.castSucc c).1 : ℤ)).natAbs ^ 2 ∧
        ((∃ j : Fin (k + 2), (Y j c).1 ≠ (wpY p j c).1) →
          (k + 1) * (p.2.2.2 c).1 ^ 2 + 2 ≤
            ∑ i : Fin (k + 1), (((Y i.succ c).1 : ℤ) - ((Y i.castSucc c).1 : ℤ)).natAbs ^ 2) := by
      intro c
      have hend_c :
          (Y ⟨k + 1, by omega⟩ c).1 = (Y ⟨0, by omega⟩ c).1 + (k + 1) * (p.2.2.2 c).1 := by
        rw [hY0, hYlast, wpY_val, wpY_val]; simp
      have hsc := sum_sq_step_strict_convex (fun j : Fin (k + 2) ↦ (Y j c).1) (p.2.2.2 c).1 hend_c
      refine ⟨hsc.1, fun ⟨j, hj⟩ ↦ hsc.2 ⟨j, ?_⟩⟩
      intro heq; apply hj; rw [heq, hY0, wpY_val, wpY_val]; simp
    have hX_sum_eq : (∑ i : Fin (k + 1), abSqDist (X i.castSucc) (X i.succ)) =
        ∑ c : Fin d, ∑ i : Fin (k + 1),
          (((X i.succ c).1 : ℤ) - ((X i.castSucc c).1 : ℤ)).natAbs ^ 2 := by
      simp_rw [abSqDist_eq_sum_sub]
      exact Finset.sum_comm
    have hY_sum_eq : (∑ i : Fin (k + 1), abSqDist (Y i.castSucc) (Y i.succ)) =
        ∑ c : Fin d, ∑ i : Fin (k + 1),
          (((Y i.succ c).1 : ℤ) - ((Y i.castSucc c).1 : ℤ)).natAbs ^ 2 := by
      simp_rw [abSqDist_eq_sum_sub]
      exact Finset.sum_comm
    have hX_ge :
        (k + 1) * sqNormΔ p.2.2.1 ≤ ∑ i : Fin (k + 1), abSqDist (X i.castSucc) (X i.succ) := by
      rw [hX_sum_eq, sqNormΔ_eq_sum, Finset.mul_sum]
      exact Finset.sum_le_sum fun c _ ↦ (hX_conv c).1
    have hY_ge :
        (k + 1) * sqNormΔ p.2.2.2 ≤ ∑ i : Fin (k + 1), abSqDist (Y i.castSucc) (Y i.succ) := by
      rw [hY_sum_eq, sqNormΔ_eq_sum, Finset.mul_sum]
      exact Finset.sum_le_sum fun c _ ↦ (hY_conv c).1
    have hC_sum_ge : 2 * (k + 1) - 1 ≤ ∑ t : Fin (2 * (k + 1) - 1), C t := by
      calc 2 * (k + 1) - 1 = ∑ _t : Fin (2 * (k + 1) - 1), 1 := by simp
        _ ≤ ∑ t : Fin (2 * (k + 1) - 1), C t := Finset.sum_le_sum fun t _ ↦ hC_ge1 t
    by_cases hsame : X = wpX p ∧ Y = wpY p
    · -- Subcase 2b: exact canonical outer trajectory — every internal layer `t` misses `abBundle p`
      -- so `C t ≥ 3`, adding `2 * (2 k + 1) = 4 k + 2 > k`!
      obtain ⟨hX_eq, hY_eq⟩ := hsame
      have hC_ge3 : ∀ t : Fin (2 * (k + 1) - 1), 3 ≤ C t := by
        intro t
        have htr := hE_trans t
        by_cases hpar : t.1 % 2 = 0
        · simp only [hpar, ↓reduceIte] at htr
          have ht_eq : t.1 = 2 * (t.1 / 2) := by omega
          have hev := heven_step ⟨t.1 / 2, by omega⟩
          have hodd := hodd_step ⟨t.1 / 2, by omega⟩
          have hidx0 : (⟨t.1, by omega⟩ : Fin (2 * (k + 1))) = ⟨2 * (t.1 / 2), by omega⟩ :=
            Fin.ext ht_eq
          have hidx1 : (⟨t.1 + 1, by omega⟩ : Fin (2 * (k + 1))) =
              ⟨2 * (t.1 / 2) + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
          rw [hidx0, hidx1, hev.1, hev.2.1, hev.2.2, hodd.2.2, hX_eq, hY_eq] at htr
          refine htr.2.2 (hmiss _ _ ⟨t, Or.inl ⟨?_, ?_⟩⟩)
          · rw [bIn_of_even p t hpar]; rfl
          · rw [bOut_of_even p t hpar]; rfl
        · simp only [hpar, ↓reduceIte] at htr
          have ht_eq : t.1 = 2 * (t.1 / 2) + 1 := by omega
          have hodd := hodd_step ⟨t.1 / 2, by omega⟩
          have hev := heven_step ⟨t.1 / 2 + 1, by omega⟩
          have hidx0 : (⟨t.1, by omega⟩ : Fin (2 * (k + 1))) =
              ⟨2 * (t.1 / 2) + 1, by omega⟩ := Fin.ext ht_eq
          have hidx1 : (⟨t.1 + 1, by omega⟩ : Fin (2 * (k + 1))) =
              ⟨2 * (t.1 / 2 + 1), by omega⟩ := Fin.ext (by dsimp only; omega)
          rw [hidx0, hidx1, hodd.1, hodd.2.1, hodd.2.2, hev.2.2, hX_eq, hY_eq] at htr
          refine htr.2.2 (hmiss _ _ ⟨t, Or.inl ⟨?_, ?_⟩⟩)
          · rw [bIn_of_odd p t hpar]; rfl
          · rw [bOut_of_odd p t hpar]; rfl
      have hC_sum3 : 3 * (2 * (k + 1) - 1) ≤ ∑ t : Fin (2 * (k + 1) - 1), C t := by
        calc 3 * (2 * (k + 1) - 1) = ∑ _t : Fin (2 * (k + 1) - 1), 3 := by simp [mul_comm]
          _ ≤ ∑ t : Fin (2 * (k + 1) - 1), C t := Finset.sum_le_sum fun t _ ↦ hC_ge3 t
      rw [hlen_eq, hlong_sum, canonLen_eq]
      have hmul : (k + 1) * ((k + 1) * (sqNormΔ p.2.2.1 + sqNormΔ p.2.2.2)) ≤
          (k + 1) * ((∑ i : Fin (k + 1), abSqDist (X i.castSucc) (X i.succ)) +
            ∑ i : Fin (k + 1), abSqDist (Y i.castSucc) (Y i.succ)) := by
        have : (k + 1) * (sqNormΔ p.2.2.1 + sqNormΔ p.2.2.2) =
            (k + 1) * sqNormΔ p.2.2.1 + (k + 1) * sqNormΔ p.2.2.2 := by ring
        rw [this]
        exact Nat.mul_le_mul_left _ (Nat.add_le_add hX_ge hY_ge)
      omega
    · -- Subcase 2a: outer trajectory deviates in `X` or `Y` — quadratic cost adds `≥ 2(k+1) > k`!
      have hdev : (k + 1) * (sqNormΔ p.2.2.1 + sqNormΔ p.2.2.2) + 2 ≤
          (∑ i : Fin (k + 1), abSqDist (X i.castSucc) (X i.succ)) +
            ∑ i : Fin (k + 1), abSqDist (Y i.castSucc) (Y i.succ) := by
        have hne : X ≠ wpX p ∨ Y ≠ wpY p := by
          by_contra h; push Not at h; exact hsame h
        rcases hne with hneX | hneY
        · have hex : ∃ (c : Fin d) (j : Fin (k + 2)), (X j c).1 ≠ (wpX p j c).1 := by
            by_contra hall; push Not at hall
            exact hneX (funext fun j ↦ funext fun c ↦ Fin.ext (hall c j))
          obtain ⟨c₀, hc₀⟩ := hex
          have hX_plus2 : (k + 1) * sqNormΔ p.2.2.1 + 2 ≤
              ∑ i : Fin (k + 1), abSqDist (X i.castSucc) (X i.succ) := by
            rw [hX_sum_eq, sqNormΔ_eq_sum, Finset.mul_sum]
            have hsplit1 := (Finset.add_sum_erase Finset.univ
              (fun c : Fin d ↦ (k + 1) * (p.2.2.1 c).1 ^ 2) (Finset.mem_univ c₀)).symm
            have hsplit2 := (Finset.add_sum_erase Finset.univ
              (fun c : Fin d ↦ ∑ i : Fin (k + 1),
                (((X i.succ c).1 : ℤ) - ((X i.castSucc c).1 : ℤ)).natAbs ^ 2)
              (Finset.mem_univ c₀)).symm
            rw [hsplit1, hsplit2]
            have hrest := Finset.sum_le_sum (s := Finset.univ.erase c₀) fun c _ ↦ (hX_conv c).1
            have hc0_le := (hX_conv c₀).2 hc₀
            omega
          have : (k + 1) * (sqNormΔ p.2.2.1 + sqNormΔ p.2.2.2) =
              (k + 1) * sqNormΔ p.2.2.1 + (k + 1) * sqNormΔ p.2.2.2 := by ring
          omega
        · have hex : ∃ (c : Fin d) (j : Fin (k + 2)), (Y j c).1 ≠ (wpY p j c).1 := by
            by_contra hall; push Not at hall
            exact hneY (funext fun j ↦ funext fun c ↦ Fin.ext (hall c j))
          obtain ⟨c₀, hc₀⟩ := hex
          have hY_plus2 : (k + 1) * sqNormΔ p.2.2.2 + 2 ≤
              ∑ i : Fin (k + 1), abSqDist (Y i.castSucc) (Y i.succ) := by
            rw [hY_sum_eq, sqNormΔ_eq_sum, Finset.mul_sum]
            have hsplit1 := (Finset.add_sum_erase Finset.univ
              (fun c : Fin d ↦ (k + 1) * (p.2.2.2 c).1 ^ 2) (Finset.mem_univ c₀)).symm
            have hsplit2 := (Finset.add_sum_erase Finset.univ
              (fun c : Fin d ↦ ∑ i : Fin (k + 1),
                (((Y i.succ c).1 : ℤ) - ((Y i.castSucc c).1 : ℤ)).natAbs ^ 2)
              (Finset.mem_univ c₀)).symm
            rw [hsplit1, hsplit2]
            have hrest := Finset.sum_le_sum (s := Finset.univ.erase c₀) fun c _ ↦ (hY_conv c).1
            have hc0_le := (hY_conv c₀).2 hc₀
            omega
          have : (k + 1) * (sqNormΔ p.2.2.1 + sqNormΔ p.2.2.2) =
              (k + 1) * sqNormΔ p.2.2.1 + (k + 1) * sqNormΔ p.2.2.2 := by ring
          omega
      rw [hlen_eq, hlong_sum, canonLen_eq]
      have hmul : (k + 1) * ((k + 1) * (sqNormΔ p.2.2.1 + sqNormΔ p.2.2.2)) + 2 * (k + 1) ≤
          (k + 1) * ((∑ i : Fin (k + 1), abSqDist (X i.castSucc) (X i.succ)) +
            ∑ i : Fin (k + 1), abSqDist (Y i.castSucc) (Y i.succ)) := by
        calc (k + 1) * ((k + 1) * (sqNormΔ p.2.2.1 + sqNormΔ p.2.2.2)) + 2 * (k + 1)
            = (k + 1) * ((k + 1) * (sqNormΔ p.2.2.1 + sqNormΔ p.2.2.2) + 2) := by ring
          _ ≤ (k + 1) * ((∑ i : Fin (k + 1), abSqDist (X i.castSucc) (X i.succ)) +
                ∑ i : Fin (k + 1), abSqDist (Y i.castSucc) (Y i.succ)) :=
              Nat.mul_le_mul_left _ hdev
      omega
  · -- Case 1: at least one backward long edge (`numFwd + numBwd ≥ 2(k+1) + 2 > 2(k+1)`).
    have hlong_ge : 2 * (k + 1) + 1 ≤ mw.numFwd + mw.numBwd := by omega
    have hlen_ge : (2 * (k + 1) + 1) * abW0 k d q ≤ mw.len :=
      (Nat.mul_le_mul_right _ hlong_ge).trans mw.long_len_bound
    exact lt_of_lt_of_le (canonLen_add_k_lt_extra_long p) hlen_ge

/-- Polymorphic union of selected bundles over any vertex type `V` and index type `ι`. -/
private def genBundleUnion {V ι : Type*} (B : ι → SimpleGraph V) (P : ι → Prop) : SimpleGraph V :=
  ⨆ (e : ι) (_ : P e), B e

private lemma genBundleUnion_adj {V ι : Type*} (B : ι → SimpleGraph V) (P : ι → Prop) (u v : V) :
    (genBundleUnion B P).Adj u v ↔ ∃ e, P e ∧ (B e).Adj u v := by
  simp [genBundleUnion, SimpleGraph.iSup_adj]

/-- Exact criticality equivalence on `AbboudV k d q`: for every `mask : BundleIdx k d q → Bool`,
every `+k`-spanner `H` of `G_mask := backboneGraph ⊔ genBundleUnion abBundle (mask · = true)`
intersects `abBundle p` iff `mask p = true`. -/
private lemma abBundle_critical {k d q : ℕ} (mask : BundleIdx k d q → Bool)
    (H : SimpleGraph (AbboudV k d q))
    (hsp : (backboneGraph k d q ⊔ genBundleUnion abBundle (fun p ↦ mask p = true)).IsAdditiveSpanner
      (k : ℝ) H) :
    ∀ p : BundleIdx k d q, (∃ u v, (abBundle p).Adj u v ∧ H.Adj u v) ↔ mask p = true := by
  intro p
  set Gmask := backboneGraph k d q ⊔ genBundleUnion abBundle (fun p' ↦ mask p' = true)
  constructor
  · rintro ⟨u, v, huvB, huvH⟩
    rcases hsp.1 huvH with hback | hbun
    · exfalso
      have hbot : (backboneGraph k d q ⊓ abBundle p).Adj u v := ⟨hback, huvB⟩
      rw [disjoint_iff.mp (backboneGraph_disjoint_abBundle p)] at hbot
      exact hbot
    · obtain ⟨p', hp', hBp'⟩ := (genBundleUnion_adj abBundle _ u v).mp hbun
      have heq : p' = p := by
        by_contra hne
        have hbot : (abBundle p' ⊓ abBundle p).Adj u v := ⟨hBp', huvB⟩
        rw [disjoint_iff.mp (abBundle_disjoint hne)] at hbot
        exact hbot
      rwa [← heq]
  · intro hmp
    by_contra hnone
    push Not at hnone
    have hH_le_full : H ≤ fullAbboudGraph k d q := by
      refine hsp.1.trans (sup_le le_sup_left ?_)
      intro u v huv
      obtain ⟨p', _, hp'⟩ := (genBundleUnion_adj abBundle _ u v).mp huv
      exact Or.inr (SimpleGraph.iSup_adj.mpr ⟨p', hp'⟩)
    have hbp_le : abBundle p ≤ Gmask := fun u v huv ↦
      Or.inr ((genBundleUnion_adj abBundle _ u v).mpr ⟨p, hmp, huv⟩)
    set sV : AbboudV k d q := vMacro (mSrc (wpX p ⟨0, by omega⟩) (wpY p ⟨0, by omega⟩))
    set tV : AbboudV k d q := vMacro (mDst (wpX p ⟨k + 1, by omega⟩) (wpY p ⟨k + 1, by omega⟩))
    obtain ⟨wG, hwG_len⟩ := exists_canonWalk (G := Gmask) le_sup_left hbp_le
    obtain ⟨hrH, hdist_le⟩ := (SimpleGraph.isAdditiveSpanner_iff.mp hsp).2 sV tV ⟨wG⟩
    obtain ⟨wH, hwH_len⟩ := hrH.exists_walk_length_eq_dist
    have hdistG_le : Gmask.dist sV tV ≤ canonLen p := hwG_len ▸ SimpleGraph.dist_le wG
    have hgt : canonLen p + k < H.dist sV tV := by
      rw [← hwH_len]
      exact walk_len_gt_of_missing_bundle hH_le_full p hnone wH
    have hdistG_leR : (Gmask.dist sV tV : ℝ) ≤ (canonLen p : ℝ) := by exact_mod_cast hdistG_le
    have hgtR : (canonLen p : ℝ) + (k : ℝ) < (H.dist sV tV : ℝ) := by exact_mod_cast hgt
    linarith

/-! ### 5. Cardinality Bound, `Fin n` Embedding, and Main Lower Bounds -/

/-- Embedding a graph along an injection `ι : V ↪ Fin n` preserves `+k`-spanner criticality! -/
private lemma map_embedding_critical {V : Type*} {n m k : ℕ} (ι : V ↪ Fin n)
    (G₀ : SimpleGraph V) (B : Fin m → SimpleGraph V)
    (hG₀_disj : ∀ e, Disjoint G₀ (B e))
    (hB_disj : ∀ e₁ e₂, e₁ ≠ e₂ → Disjoint (B e₁) (B e₂))
    (hcrit : ∀ (mask : Fin m → Bool) (H : SimpleGraph V),
      (G₀ ⊔ genBundleUnion B (fun e ↦ mask e = true)).IsAdditiveSpanner (k : ℝ) H →
      ∀ e, (∃ u v, (B e).Adj u v ∧ H.Adj u v) ↔ mask e = true) :
    let G₀' : SimpleGraph (Fin n) := G₀.map ι
    let B' : Fin m → SimpleGraph (Fin n) := fun e ↦ (B e).map ι
    (∀ e, Disjoint G₀' (B' e)) ∧
    (∀ e₁ e₂, e₁ ≠ e₂ → Disjoint (B' e₁) (B' e₂)) ∧
    (∀ (mask : Fin m → Bool) (H' : SimpleGraph (Fin n)),
      (G₀' ⊔ bundleUnion B' (fun e ↦ mask e = true)).IsAdditiveSpanner (k : ℝ) H' →
      ∀ e, (∃ u v, (B' e).Adj u v ∧ H'.Adj u v) ↔ mask e = true) := by
  intro G₀' B'
  refine ⟨?_, ?_, ?_⟩
  · intro e; rw [disjoint_iff]; ext x y
    simp only [SimpleGraph.inf_adj, SimpleGraph.bot_adj, iff_false, not_and, G₀', B',
      SimpleGraph.map_adj]
    rintro ⟨u₁, v₁, h1, rfl, rfl⟩ ⟨u₂, v₂, h2, hu, hv⟩
    have hu' := ι.injective hu; have hv' := ι.injective hv
    have hbot : (G₀ ⊓ B e).Adj u₂ v₂ := ⟨hu' ▸ hv' ▸ h1, h2⟩
    rw [disjoint_iff.mp (hG₀_disj e)] at hbot; exact hbot
  · intro e₁ e₂ hne; rw [disjoint_iff]; ext x y
    simp only [SimpleGraph.inf_adj, SimpleGraph.bot_adj, iff_false, not_and, B',
      SimpleGraph.map_adj]
    rintro ⟨u₁, v₁, h1, rfl, rfl⟩ ⟨u₂, v₂, h2, hu, hv⟩
    have hu' := ι.injective hu; have hv' := ι.injective hv
    have hbot : (B e₁ ⊓ B e₂).Adj u₂ v₂ := ⟨hu' ▸ hv' ▸ h1, h2⟩
    rw [disjoint_iff.mp (hB_disj e₁ e₂ hne)] at hbot; exact hbot
  · intro mask H' hsp e
    let Gmask := G₀ ⊔ genBundleUnion B (fun e' ↦ mask e' = true)
    let Gmask' := G₀' ⊔ bundleUnion B' (fun e' ↦ mask e' = true)
    have hGmask'_eq : Gmask' = Gmask.map ι := by
      ext x y
      simp only [Gmask', Gmask, G₀', B', SimpleGraph.sup_adj, bundleUnion_adj,
        genBundleUnion_adj, SimpleGraph.map_adj]
      constructor
      · rintro (⟨u, v, h0, rfl, rfl⟩ | ⟨e', hm', u, v, hb, rfl, rfl⟩)
        · exact ⟨u, v, Or.inl h0, rfl, rfl⟩
        · exact ⟨u, v, Or.inr ⟨e', hm', hb⟩, rfl, rfl⟩
      · rintro ⟨u, v, h0 | ⟨e', hm', hb⟩, rfl, rfl⟩
        · exact Or.inl ⟨u, v, h0, rfl, rfl⟩
        · exact Or.inr ⟨e', hm', u, v, hb, rfl, rfl⟩
    let H : SimpleGraph V := H'.comap ι
    have hH_le : H ≤ Gmask := by
      intro u v huv
      have h1 : Gmask'.Adj (ι u) (ι v) := hsp.1 huv
      rw [hGmask'_eq, SimpleGraph.map_adj] at h1
      obtain ⟨u', v', hadj, hu, hv⟩ := h1
      rw [← ι.injective hu, ← ι.injective hv]
      exact hadj
    -- Every `H'`-walk between `ι u` and `ι v` stays inside `Set.range ι` (`H' ≤ Gmask.map ι`).
    have hpull_walk : ∀ {a b : V} (w' : H'.Walk (ι a) (ι b)),
        ∃ w : H.Walk a b, w.length = w'.length := by
      intro a b w'
      have hgen : ∀ {x y : Fin n} (w : H'.Walk x y) (a b : V),
          x = ι a → y = ι b → ∃ w₀ : H.Walk a b, w₀.length = w.length := by
        intro x y w
        induction w with
        | nil =>
            intro a b ha hb
            have hab : a = b := ι.injective (ha.symm.trans hb)
            subst hab; exact ⟨.nil, rfl⟩
        | @cons x z y hxz rest ih =>
            intro a b hx hy
            have hgm : (Gmask.map ι).Adj x z := hGmask'_eq ▸ hsp.1 hxz
            rw [SimpleGraph.map_adj] at hgm
            obtain ⟨u₁, v₁, _, hu₁, hv₁⟩ := hgm
            obtain ⟨w_rest, hw_len⟩ := ih v₁ b hv₁.symm hy
            have ha_eq : a = u₁ := ι.injective (hx.symm.trans hu₁.symm)
            subst ha_eq
            have hstep : H.Adj a v₁ := by
              change H'.Adj (ι a) (ι v₁)
              rwa [← hx, hv₁]
            exact ⟨.cons hstep w_rest, by simp [hw_len]⟩
      exact hgen w' a b rfl rfl
    have hH_sp : Gmask.IsAdditiveSpanner (k : ℝ) H := by
      refine ⟨hH_le, fun u v hreach ↦ ?_⟩
      obtain ⟨wG, hwG⟩ := hreach.exists_walk_length_eq_dist
      let hmap_hom : Gmask →g Gmask' :=
        ⟨ι, fun {a b} h ↦ hGmask'_eq ▸
          ((SimpleGraph.map_adj (f := ι) Gmask (ι a) (ι b)).mpr ⟨a, b, h, rfl, rfl⟩)⟩
      let hwG' : Gmask'.Walk (ι u) (ι v) := wG.map hmap_hom
      obtain ⟨hrH', hdH'⟩ := (SimpleGraph.isAdditiveSpanner_iff.mp hsp).2 (ι u) (ι v) ⟨hwG'⟩
      obtain ⟨wH', hwH'⟩ := hrH'.exists_walk_length_eq_dist
      obtain ⟨wH, hwH⟩ := hpull_walk wH'
      refine ⟨⟨wH⟩, ?_⟩
      have hle1 : H.dist u v ≤ H'.dist (ι u) (ι v) := by
        rw [← hwH', ← hwH]; exact SimpleGraph.dist_le wH
      have hle2 : Gmask'.dist (ι u) (ι v) ≤ Gmask.dist u v := by
        have hlen_w : hwG'.length = Gmask.dist u v := by
          dsimp only [hwG']; rw [Walk.length_map, hwG]
        rw [← hlen_w]
        exact SimpleGraph.dist_le hwG'
      have hle1R : (H.dist u v : ℝ) ≤ (H'.dist (ι u) (ι v) : ℝ) := by exact_mod_cast hle1
      have hle2R : (Gmask'.dist (ι u) (ι v) : ℝ) ≤ (Gmask.dist u v : ℝ) := by exact_mod_cast hle2
      linarith
    have hbase := hcrit mask H hH_sp e
    rw [← hbase]
    constructor
    · rintro ⟨x, y, hBx, hHx⟩
      rw [SimpleGraph.map_adj] at hBx
      obtain ⟨u, v, hBu, rfl, rfl⟩ := hBx
      exact ⟨u, v, hBu, hHx⟩
    · rintro ⟨u, v, hBu, hHu⟩
      refine ⟨ι u, ι v, ?_, hHu⟩
      rw [SimpleGraph.map_adj]
      exact ⟨u, v, hBu, rfl, rfl⟩

/-- **Explicit deterministic Abboud–Bodwin bundle family**: for every `k ≥ 1` and `ε > 0`, there
exist `c > 0` and `n₀` such that for every `n ≥ n₀`, there exist `m` with
`c * n^{4/3 - ε} ≤ m`, a backbone graph `G₀` on `Fin n`, and `m` pairwise edge-disjoint bundles
`B : Fin m → SimpleGraph (Fin n)` disjoint from `G₀`, such that for every `mask : Fin m → Bool` and
every `+k`-spanner `H` of `G₀ ⊔ bundleUnion B (mask · = true)`, `H` intersects `B e` iff
`mask e = true`. -/
theorem abboudBodwin_graph_bundles {k : ℕ} (_hk : 1 ≤ k) {ε : ℝ} (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      ∃ (m : ℕ) (G₀ : SimpleGraph (Fin n)) (B : Fin m → SimpleGraph (Fin n)),
        c * (n : ℝ) ^ ((4 : ℝ) / 3 - ε) ≤ (m : ℝ) ∧
        (∀ e, Disjoint G₀ (B e)) ∧
        (∀ e₁ e₂, e₁ ≠ e₂ → Disjoint (B e₁) (B e₂)) ∧
        (∀ (mask : Fin m → Bool) (H : SimpleGraph (Fin n)),
          (G₀ ⊔ bundleUnion B (fun e ↦ mask e = true)).IsAdditiveSpanner (k : ℝ) H →
          ∀ e, (∃ u v, (B e).Adj u v ∧ H.Adj u v) ↔ mask e = true) := by
  classical
  let d : ℕ := Nat.ceil (3 / ε) + 2
  have hd_pos : 0 < d := by omega
  let CN : ℕ := abCardConst k d
  have hCN_pos : 0 < CN := Nat.succ_pos _
  have hCN_posR : (0 : ℝ) < (CN : ℝ) := by exact_mod_cast hCN_pos
  -- Exponent check: `4 / 3 - ε ≤ 4 d / (3 d + 2)`.
  have hexp_le : (4 : ℝ) / 3 - ε ≤ (4 * (d : ℝ)) / (3 * (d : ℝ) + 2) := by
    have hd_ge : 3 / ε ≤ (d : ℝ) := by
      have h1 : 3 / ε ≤ (Nat.ceil (3 / ε) : ℝ) := Nat.le_ceil _
      have h2 : (Nat.ceil (3 / ε) : ℝ) ≤ (d : ℝ) := by
        exact_mod_cast (by omega : Nat.ceil (3 / ε) ≤ d)
      linarith
    have hd_posR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
    have h3_div_le : 3 / (d : ℝ) ≤ ε := by
      rw [div_le_iff₀ hd_posR]
      have := (div_le_iff₀ hε).mp hd_ge
      linarith
    have hgap : (4 : ℝ) / 3 - (4 * (d : ℝ)) / (3 * (d : ℝ) + 2) ≤ 3 / (d : ℝ) := by
      have hden : (0 : ℝ) < 3 * (d : ℝ) + 2 := by positivity
      have hdiff : (4 : ℝ) / 3 - (4 * (d : ℝ)) / (3 * (d : ℝ) + 2) =
          8 / (3 * (3 * (d : ℝ) + 2)) := by
        field_simp [hden.ne']; ring
      rw [hdiff, div_le_div_iff₀ (by positivity) hd_posR]
      nlinarith
    linarith
  let c : ℝ := ((1 / 2 : ℝ) * ((CN : ℝ)⁻¹) ^ ((1 : ℝ) / (3 * (d : ℝ) + 2))) ^ (4 * d)
  have hc_pos : 0 < c := by
    apply pow_pos
    exact mul_pos (by norm_num) (Real.rpow_pos_of_pos (inv_pos.mpr hCN_posR) _)
  refine ⟨c, hc_pos, max 2 CN, fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := by omega
  have hnCN : CN ≤ n := le_trans (le_max_right 2 CN) hn
  have hn_posR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hden_pos : (0 : ℝ) < 3 * (d : ℝ) + 2 := by positivity
  let r : ℝ := ((n : ℝ) / (CN : ℝ)) ^ ((1 : ℝ) / (3 * (d : ℝ) + 2))
  have hr_ge1 : 1 ≤ r := by
    have hfrac_ge1 : 1 ≤ (n : ℝ) / (CN : ℝ) := by
      rw [one_le_div hCN_posR]; exact_mod_cast hnCN
    exact Real.one_le_rpow hfrac_ge1 (by positivity)
  let q : ℕ := Nat.floor r
  have hq_ge1 : 1 ≤ q := Nat.le_floor (by simpa using hr_ge1)
  have hq_le_r : (q : ℝ) ≤ r := Nat.floor_le (by linarith)
  have hr_lt_2q : r ≤ 2 * (q : ℝ) := by
    have h1 : r < (q : ℝ) + 1 := Nat.lt_floor_add_one r
    have hq1R : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq_ge1
    linarith
  -- Show `Fintype.card (AbboudV k d q) ≤ n`.
  have hcard_le_n : Fintype.card (AbboudV k d q) ≤ n := by
    have hq_pow : (q : ℝ) ^ (3 * d + 2) ≤ (n : ℝ) / (CN : ℝ) := by
      have h1 : (q : ℝ) ^ (3 * d + 2) ≤ r ^ (3 * d + 2) :=
        pow_le_pow_left₀ (by positivity) hq_le_r _
      have h2 : r ^ (3 * d + 2) = (n : ℝ) / (CN : ℝ) := by
        rw [← Real.rpow_natCast r (3 * d + 2)]
        dsimp only [r]
        rw [← Real.rpow_mul (by positivity)]
        have hexp1 : (1 : ℝ) / (3 * (d : ℝ) + 2) * ((3 * d + 2 : ℕ) : ℝ) = 1 := by
          push_cast; field_simp [hden_pos.ne']
        rw [hexp1, Real.rpow_one]
      linarith
    have hCNq_leR : ((CN * q ^ (3 * d + 2) : ℕ) : ℝ) ≤ (n : ℝ) := by
      push_cast
      have := (le_div_iff₀' hCN_posR).mp hq_pow
      linarith
    have hCNq_le : CN * q ^ (3 * d + 2) ≤ n := by exact_mod_cast hCNq_leR
    exact (card_abboudV_le k d q hq_ge1).trans hCNq_le
  -- Embed `AbboudV k d q` into `Fin n` and index `BundleIdx k d q` by `Fin m`.
  let ι : AbboudV k d q ↪ Fin n :=
    (Fintype.equivFin (AbboudV k d q)).toEmbedding.trans (Fin.castLEEmb hcard_le_n)
  let m : ℕ := Fintype.card (BundleIdx k d q)
  let eB : Fin m ≃ BundleIdx k d q := (Fintype.equivFin (BundleIdx k d q)).symm
  let B0 : Fin m → SimpleGraph (AbboudV k d q) := fun idx ↦ abBundle (eB idx)
  have hcrit0 : ∀ (mask : Fin m → Bool) (H : SimpleGraph (AbboudV k d q)),
      (backboneGraph k d q ⊔ genBundleUnion B0 (fun e ↦ mask e = true)).IsAdditiveSpanner
        (k : ℝ) H →
      ∀ e, (∃ u v, (B0 e).Adj u v ∧ H.Adj u v) ↔ mask e = true := by
    intro mask H hsp e
    let mask' : BundleIdx k d q → Bool := fun p ↦ mask (eB.symm p)
    have hbu_eq : genBundleUnion B0 (fun e' ↦ mask e' = true) =
        genBundleUnion abBundle (fun p ↦ mask' p = true) := by
      ext u v
      simp only [genBundleUnion_adj, B0, mask']
      constructor
      · rintro ⟨e', hm', hB'⟩
        exact ⟨eB e', by simpa using hm', hB'⟩
      · rintro ⟨p, hm', hBp⟩
        exact ⟨eB.symm p, hm', by simpa using hBp⟩
    rw [hbu_eq] at hsp
    have h1 := abBundle_critical mask' H hsp (eB e)
    dsimp only [mask'] at h1
    rw [Equiv.symm_apply_apply] at h1
    exact h1
  obtain ⟨hG0_d, hB_d, hcrit_fin⟩ := map_embedding_critical ι (backboneGraph k d q) B0
    (fun idx ↦ backboneGraph_disjoint_abBundle (eB idx))
    (fun e₁ e₂ hne ↦ abBundle_disjoint (fun h ↦ hne (eB.injective h)))
    hcrit0
  refine ⟨m, (backboneGraph k d q).map ι, fun idx ↦ (B0 idx).map ι, ?_, hG0_d, hB_d, hcrit_fin⟩
  -- Lower bound `m = (k + 1)^{2 d} * q^{4 d} ≥ c * n^{4/3 - ε}`.
  have hm_eq : m = (k + 1) ^ (2 * d) * q ^ (4 * d) := card_bundleIdx k d q
  have hq4d_le_m : (q : ℝ) ^ (4 * d) ≤ (m : ℝ) := by
    have h1 : q ^ (4 * d) ≤ (k + 1) ^ (2 * d) * q ^ (4 * d) :=
      Nat.le_mul_of_pos_left _ (Nat.pow_pos (Nat.succ_pos k))
    rw [← hm_eq] at h1
    exact_mod_cast h1
  have hr_half_le_q : (1 / 2 : ℝ) * r ≤ (q : ℝ) := by linarith
  have hpow_r : ((1 / 2 : ℝ) * r) ^ (4 * d) =
      c * (n : ℝ) ^ ((4 * (d : ℝ)) / (3 * (d : ℝ) + 2)) := by
    have hsplit : r = ((CN : ℝ)⁻¹) ^ ((1 : ℝ) / (3 * (d : ℝ) + 2)) *
        (n : ℝ) ^ ((1 : ℝ) / (3 * (d : ℝ) + 2)) := by
      dsimp only [r]
      rw [div_eq_inv_mul, Real.mul_rpow (inv_nonneg.mpr hCN_posR.le) hn_posR.le]
    rw [hsplit, ← mul_assoc, mul_pow]
    congr 1
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn_posR.le]
    congr 1
    push_cast; ring
  have hmono_n : (n : ℝ) ^ ((4 : ℝ) / 3 - ε) ≤ (n : ℝ) ^ ((4 * (d : ℝ)) / (3 * (d : ℝ) + 2)) :=
    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn1) hexp_le
  calc c * (n : ℝ) ^ ((4 : ℝ) / 3 - ε)
      ≤ c * (n : ℝ) ^ ((4 * (d : ℝ)) / (3 * (d : ℝ) + 2)) :=
        mul_le_mul_of_nonneg_left hmono_n hc_pos.le
    _ = ((1 / 2 : ℝ) * r) ^ (4 * d) := hpow_r.symm
    _ ≤ (q : ℝ) ^ (4 * d) := pow_le_pow_left₀ (by positivity) hr_half_le_q _
    _ ≤ (m : ℝ) := hq4d_le_m

end AbboudBodwinCriticality

/-! ### 6. Headline Theorems `thm:+kl` and `thm:+kl-non` (`main.tex:917, 923`) -/

section MainAdditiveLowerBounds

/-- **Theorem `thm:+kl` (`main.tex:917`)**: unconditionally (under standard Lean axioms), for every
constant `k ≥ 1` and `ε > 0`, there exist `c > 0` and `n₀` such that for all `n ≥ n₀` (`n ≥ 2`),
`s ≥ 2`, and every subgraph-outputting randomized blackboard protocol `P` computing an additive
`+k`-spanner with probability `≥ 2 / 3` on every duplication instance on `Fin n`:
1. `(2 / 3) * s ^ (c * n^{4/3 - ε}) ≤ 2 ^ P.cost` (i.e. `P.cost = Ω(n^{4/3 - ε} log s)`), and
2. `(1 / 3) * s ≤ P.cost` (i.e. `P.cost = Ω(s)`). -/
theorem thm_plus_k_lower {k : ℕ} (hk : 1 ≤ k) {ε : ℝ} (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ (n s : ℕ), n₀ ≤ n → 2 ≤ n → 2 ≤ s →
      ∀ P : RandomizedBlackboardProtocol s (fun _ ↦ SimpleGraph (Fin n)) (SimpleGraph (Fin n)),
        (∀ r (D : DistributedGraph s (Fin n)), (P.proto r).run D ≤ D.unionGraph) →
        (∀ D : DistributedGraph s (Fin n),
          (2 / 3 : ℝ) ≤ P.probSatisfies D
            (fun H ↦ D.unionGraph.IsAdditiveSpanner (k : ℝ) H)) →
        (2 / 3 : ℝ) * (s : ℝ) ^ (c * (n : ℝ) ^ ((4 : ℝ) / 3 - ε)) ≤ (2 : ℝ) ^ P.cost ∧
          (1 / 3 : ℝ) * (s : ℝ) ≤ (P.cost : ℝ) := by
  classical
  obtain ⟨c, hc, n₀, hfam⟩ := abboudBodwin_graph_bundles hk hε
  refine ⟨c, hc, n₀, fun n s hn hn2 hs P hsub hsucc ↦ ?_⟩
  obtain ⟨m, G₀, B, hm_ge, hG₀_disj, hB_disj, hcrit_mask⟩ := hfam n hn
  have hcrit_all : ∀ H : SimpleGraph (Fin n),
      (G₀ ⊔ ⨆ e : Fin m, B e).IsAdditiveSpanner (k : ℝ) H →
      ∀ e : Fin m, ∃ u v : Fin n, (B e).Adj u v ∧ H.Adj u v := by
    intro H hsp e
    have heq : bundleUnion B (fun _ : Fin m ↦ true = true) = ⨆ e' : Fin m, B e' := by
      ext u v; simp [bundleUnion_adj, SimpleGraph.iSup_adj]
    rw [← heq] at hsp
    exact (hcrit_mask (fun _ ↦ true) H hsp e).mpr rfl
  have hlb := lemma_lb_bundles_backbone hs G₀ B hG₀_disj hB_disj
    (fun G H ↦ G.IsAdditiveSpanner (k : ℝ) H) hcrit_all P hsub hsucc
  constructor
  · have hs1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast (by omega : 1 ≤ s)
    have hpow_mono : (s : ℝ) ^ (c * (n : ℝ) ^ ((4 : ℝ) / 3 - ε)) ≤ (s : ℝ) ^ (m : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hs1 hm_ge
    rw [Real.rpow_natCast] at hpow_mono
    calc (2 / 3 : ℝ) * (s : ℝ) ^ (c * (n : ℝ) ^ ((4 : ℝ) / 3 - ε))
        ≤ (2 / 3 : ℝ) * (s : ℝ) ^ m := mul_le_mul_of_nonneg_left hpow_mono (by norm_num)
      _ ≤ (2 : ℝ) ^ P.cost := hlb
  · let E0 : SimpleGraph (Fin n) :=
      SimpleGraph.fromEdgeSet {s((⟨0, by omega⟩ : Fin n), (⟨1, by omega⟩ : Fin n))}
    have h1 := randomized_bb_cost_ge_sites (by omega : 0 < s) P
      (fun G H ↦ G.IsAdditiveSpanner (k : ℝ) H) E0
      (spanner_sep_single_edge (by intro h; have := congrArg Fin.val h; norm_num at this)
        (fun G H ↦ G.IsAdditiveSpanner (k : ℝ) H)
        (fun _ _ h ↦ h.1) (fun _ _ h hr ↦ (h.2 _ _ hr).1)) (q := 2 / 3)
      (by
        have hu : DistributedGraph.unionGraph (fun _ : Fin s ↦ (⊥ : SimpleGraph (Fin n))) = ⊥ := by
          ext a b; simp [DistributedGraph.unionGraph_adj]
        simpa [hu] using hsucc (fun _ ↦ ⊥))
      (fun j ↦ by
        have hu := unionGraph_single_site j E0
        simpa [hu] using hsucc (fun i ↦ if i = j then E0 else ⊥))
    linarith

/-- **Theorem `thm:+kl-non` (`main.tex:923`)**: unconditionally (under standard Lean axioms), for
every constant `k ≥ 1` and `ε > 0`, there exist `c > 0` and `n₀` such that for all `n ≥ n₀`
(`n ≥ 2`), `s ≥ 1`, and every randomized blackboard protocol `P` computing an additive `+k`-spanner
with probability `≥ 2 / 3` on every **non-duplication** instance on `Fin n`:
1. `(2 / 3) * 2 ^ (c * n^{4/3 - ε}) ≤ 2 ^ P.cost` (i.e. `P.cost = Ω(n^{4/3 - ε})`), and
2. `(1 / 3) * s ≤ P.cost` (i.e. `P.cost = Ω(s)`). -/
theorem thm_plus_k_lower_non {k : ℕ} (hk : 1 ≤ k) {ε : ℝ} (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ (n s : ℕ), n₀ ≤ n → 2 ≤ n → 1 ≤ s →
      ∀ P : RandomizedBlackboardProtocol s (fun _ ↦ SimpleGraph (Fin n)) (SimpleGraph (Fin n)),
        (∀ D : DistributedGraph s (Fin n), D.IsNonDuplication →
          (2 / 3 : ℝ) ≤ P.probSatisfies D
            (fun H ↦ D.unionGraph.IsAdditiveSpanner (k : ℝ) H)) →
        (2 / 3 : ℝ) * (2 : ℝ) ^ (c * (n : ℝ) ^ ((4 : ℝ) / 3 - ε)) ≤ (2 : ℝ) ^ P.cost ∧
          (1 / 3 : ℝ) * (s : ℝ) ≤ (P.cost : ℝ) := by
  classical
  obtain ⟨c, hc, n₀, hfam⟩ := abboudBodwin_graph_bundles hk hε
  refine ⟨c, hc, n₀, fun n s hn hn2 hs P hsucc ↦ ?_⟩
  obtain ⟨m, G₀, B, hm_ge, hG₀_disj, hB_disj, hcrit_mask⟩ := hfam n hn
  have hlb := lemma_lb_non_bundles_backbone (by omega : 0 < s) G₀ B hG₀_disj hB_disj
    (fun G H ↦ G.IsAdditiveSpanner (k : ℝ) H) hcrit_mask P hsucc
  constructor
  · have hpow_mono : (2 : ℝ) ^ (c * (n : ℝ) ^ ((4 : ℝ) / 3 - ε)) ≤ (2 : ℝ) ^ (m : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) hm_ge
    rw [Real.rpow_natCast] at hpow_mono
    calc (2 / 3 : ℝ) * (2 : ℝ) ^ (c * (n : ℝ) ^ ((4 : ℝ) / 3 - ε))
        ≤ (2 / 3 : ℝ) * (2 : ℝ) ^ m := mul_le_mul_of_nonneg_left hpow_mono (by norm_num)
      _ ≤ (2 : ℝ) ^ P.cost := hlb
  · let E0 : SimpleGraph (Fin n) :=
      SimpleGraph.fromEdgeSet {s((⟨0, by omega⟩ : Fin n), (⟨1, by omega⟩ : Fin n))}
    have h1 := randomized_bb_cost_ge_sites (by omega : 0 < s) P
      (fun G H ↦ G.IsAdditiveSpanner (k : ℝ) H) E0
      (spanner_sep_single_edge (by intro h; have := congrArg Fin.val h; norm_num at this)
        (fun G H ↦ G.IsAdditiveSpanner (k : ℝ) H)
        (fun _ _ h ↦ h.1) (fun _ _ h hr ↦ (h.2 _ _ hr).1)) (q := 2 / 3)
      (by
        have hnd : DistributedGraph.IsNonDuplication
            (fun _ : Fin s ↦ (⊥ : SimpleGraph (Fin n))) := by
          rw [DistributedGraph.isNonDuplication_iff]; intro _ _ _ _ _ h; exact False.elim h
        have hu : DistributedGraph.unionGraph (fun _ : Fin s ↦ (⊥ : SimpleGraph (Fin n))) = ⊥ := by
          ext a b; simp [DistributedGraph.unionGraph_adj]
        simpa [hu] using hsucc (fun _ ↦ ⊥) hnd)
      (fun j ↦ by
        have hnd : DistributedGraph.IsNonDuplication
            (fun i : Fin s ↦ if i = j then E0 else ⊥) := by
          rw [DistributedGraph.isNonDuplication_iff]
          intro i₁ i₂ hij _ _ h1 h2
          split_ifs at h1 h2 with c1 c2
          · exact hij (c1.trans c2.symm)
          · exact h2
          · exact h1
          · exact h1
        have hu := unionGraph_single_site j E0
        simpa [hu] using hsucc (fun i ↦ if i = j then E0 else ⊥) hnd)
    linarith

end MainAdditiveLowerBounds

end Papers.arxiv_2302_09652
