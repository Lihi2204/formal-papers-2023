module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yair Caro, Matthew Cassar, Josef Lauri,
   Christina Zarb, "The Feasibility Problem -- the family ${\cal F}$$(G)$ of all induced
   $G$-free graphs", arXiv:2311.01082, https://arxiv.org/abs/2311.01082. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.CoTreeBridge
public import Papers.arxiv_2311_01082.Basic
public import Papers.arxiv_2311_01082.K3K2Elimination
public import Papers.arxiv_2311_01082.UEP

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic

/-!
# The Feasibility Problem for Induced $G$-Free Graphs: Paired Forbidden Subgraphs

Formalization of the paired forbidden-subgraph theorems in Section 4 of
`inducedGfree3.tex` (`arXiv:2311.01082`), proved under
standard Lean axioms:

1. **Complement and isomorphism identifications**: `pawGraphIsoHGraph` identifying
   `SimpleGraph.pawGraph` with `hGraph 4 2 0`, `complPawGraphIso` identifying
   `SimpleGraph.pawGraphᶜ` with `pathGraph 3 ⊕g ⊥`, `complStarGraphIso` identifying
   `(starGraph 0)ᶜ` with `⊤ ⊕g ⊥`, and `inducedFreePairClass_congr`.
2. **Non-feasibility of $\mathcal{F}(\mathrm{Paw}, \mathrm{Claw})$**: exact infeasible edge range
   $\lfloor n/2 \rfloor + 1 \le m \le n - 2$ for $\mathcal{F}(P_3 \cup K_1, K_3 \cup K_1)$
   ($n \ge 5$), feasible ranges $0 \le m \le \lfloor n/2 \rfloor$ and $m = n - 1$,
   and exact formulas $f(n, \mathcal{F}(P_3 \cup K_1, K_3 \cup K_1)) = \lfloor n/2 \rfloor + 1$ and
   $F(n, \mathcal{F}(\mathrm{Paw}, \mathrm{Claw})) = \binom{n}{2} - \lfloor n/2 \rfloor - 1$.
3. **Feasibility of $\mathcal{F}(\mathrm{Paw}, K_{1,r})$ for $r \ge 4$**: explicit
   split-plus-packed-cliques construction `splitPackedGraph` covering $0 \le m \le \binom{n}{2} - 2$
   via Lemma `\label{K3K2}`, together with $K_n \setminus K_2$ and $K_n$, proving feasibility of
   $\mathcal{F}(P_3 \cup K_1, K_4 \cup K_1)$ and $\mathcal{F}(\mathrm{Paw}, K_{1,r})$ for all
   $r \ge 4$.

## Main declarations

- `pawGraphIsoHGraph`, `complPawGraphIso`, `complStarGraphIso`, `inducedFreePairClass_congr`.
- `not_isFeasiblePair_p3k1_k3k1_of_range`, `isFeasiblePair_p3k1_k3k1_of_le_half`,
  `isFeasiblePair_p3k1_k3k1_sub_one`, `not_isFeasible_inducedFreePairClass_p3k1_k3k1`,
  `not_isFeasible_inducedFreePairClass_paw_claw`, `minInfeasibleEdges_p3k1_k3k1`,
  `maxInfeasibleEdges_paw_claw`, `inducedFreeClass_pathGraph_three_subset_paw_claw`.
- `splitPackedGraph`, `natCard_edgeSet_splitPackedGraph`, `splitPackedGraph_free_p3k1`,
  `splitPackedGraph_free_k4k1`, `isFeasible_inducedFreePairClass_p3k1_k4k1`,
  `isFeasible_inducedFreePairClass_paw_starFour`, `isFeasible_inducedFreePairClass_paw_star`.

## Source correspondence

Corresponds to `inducedGfree3.tex`, Section 4 (lines 361–422):
- Theorem (`\mathcal{F}(Paw, Claw)` not feasible, lines 368–394):
  `not_isFeasible_inducedFreePairClass_paw_claw`, `not_isFeasible_inducedFreePairClass_p3k1_k3k1`,
  `minInfeasibleEdges_p3k1_k3k1`, `maxInfeasibleEdges_paw_claw`.
- Theorem (`\mathcal{F}(Paw, K_{1,r})` feasible for `r ≥ 4`, lines 404–422):
  `isFeasible_inducedFreePairClass_paw_starFour`, `isFeasible_inducedFreePairClass_paw_star`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2311_01082

open Finset SimpleGraph

/-! ### 1. Graph Identifications and Pair-Class Congruences -/

section Identifications

/-- Graph isomorphism between `SimpleGraph.pawGraph` and `hGraph 4 2 0`. -/
def pawGraphIsoHGraph : SimpleGraph.pawGraph ≃g hGraph 4 2 0 where
  toFun
    | 0 => .inl 1
    | 1 => .inl 2
    | 2 => .inl 3
    | 3 => .inl 0
  invFun
    | .inl 0 => 3
    | .inl 1 => 0
    | .inl 2 => 1
    | .inl 3 => 2
    | .inr j => Fin.elim0 j
  left_inv x := by fin_cases x <;> rfl
  right_inv y := by
    rcases y with i | j
    · fin_cases i <;> rfl
    · exact Fin.elim0 j
  map_rel_iff' {x y} := by
    fin_cases x <;> fin_cases y <;> simp [pawGraph_adj]

/-- Graph isomorphism between `SimpleGraph.pawGraphᶜ` and `pathGraph 3 ⊕g (⊥ : SimpleGraph (Fin 1))`
($P_3 \cup K_1$). -/
def complPawGraphIso :
    SimpleGraph.pawGraphᶜ ≃g SimpleGraph.pathGraph 3 ⊕g (⊥ : SimpleGraph (Fin 1)) where
  toFun
    | 0 => .inl 0
    | 1 => .inl 2
    | 2 => .inr 0
    | 3 => .inl 1
  invFun
    | .inl 0 => 0
    | .inl 1 => 3
    | .inl 2 => 1
    | .inr _ => 2
  left_inv x := by fin_cases x <;> rfl
  right_inv y := by
    rcases y with i | j
    · fin_cases i <;> rfl
    · simp [Subsingleton.elim j 0]
  map_rel_iff' {x y} := by
    fin_cases x <;> fin_cases y <;> simp [compl_adj, pawGraph_adj, pathGraph_adj]

/-- Graph isomorphism between `(SimpleGraph.starGraph (0 : Fin (r + 1)))ᶜ` and
`(⊤ : SimpleGraph (Fin r)) ⊕g (⊥ : SimpleGraph (Fin 1))` ($K_r \cup K_1$). -/
def complStarGraphIso (r : ℕ) :
    (SimpleGraph.starGraph (0 : Fin (r + 1)))ᶜ ≃g
      (⊤ : SimpleGraph (Fin r)) ⊕g (⊥ : SimpleGraph (Fin 1)) where
  toFun i := if hi : i.val = 0 then .inr 0 else .inl ⟨i.val - 1, by omega⟩
  invFun
    | .inl j => ⟨j.val + 1, by omega⟩
    | .inr _ => 0
  left_inv i := by
    dsimp only
    split_ifs with hi
    · exact Fin.ext hi.symm
    · exact Fin.ext (by dsimp; omega)
  right_inv x := by
    rcases x with j | k
    · simp
    · simp [Subsingleton.elim k 0]
  map_rel_iff' {x y} := by
    rcases eq_or_ne x.val 0 with hx | hx <;> rcases eq_or_ne y.val 0 with hy | hy
    · have hxy : x = y := Fin.ext (hx.trans hy.symm)
      subst hxy
      simp [hx]
    · have hy' : y ≠ 0 := fun h ↦ hy (congrArg Fin.val h)
      have hx0 : x = 0 := Fin.ext hx
      subst hx0
      simp [hy', compl_adj]
    · have hx' : x ≠ 0 := fun h ↦ hx (congrArg Fin.val h)
      have hy0 : y = 0 := Fin.ext hy
      subst hy0
      simp [hx', compl_adj]
    · have hx' : x ≠ 0 := fun h ↦ hx (congrArg Fin.val h)
      have hy' : y ≠ 0 := fun h ↦ hy (congrArg Fin.val h)
      simp only [Equiv.coe_fn_mk, hx, hy, ↓reduceDIte, sum_adj_inl, top_adj, ne_eq,
        Fin.ext_iff, compl_adj, starGraph_adj, hx', hy', or_self, and_false,
        not_false_eq_true, and_true]
      exact not_congr ⟨fun h ↦ by omega, fun h ↦ by omega⟩

/-- Isomorphic pattern pairs determine the same `inducedFreePairClass`. -/
lemma inducedFreePairClass_congr {W₁ W₁' W₂ W₂' : Type*}
    {H₁ : SimpleGraph W₁} {H₁' : SimpleGraph W₁'} {H₂ : SimpleGraph W₂} {H₂' : SimpleGraph W₂'}
    (e₁ : H₁ ≃g H₁') (e₂ : H₂ ≃g H₂') :
    inducedFreePairClass H₁ H₂ = inducedFreePairClass H₁' H₂' := by
  funext V G
  exact propext (and_congr (Iso.isInducedSubgraphFree_iff_right G e₁)
    (Iso.isInducedSubgraphFree_iff_right G e₂))

end Identifications

/-! ### 2. Non-Feasibility of $\mathcal{F}(\mathrm{Paw}, \mathrm{Claw})$ -/

section PawClawInfeasible

private lemma exists_induced_path3_of_walk {V : Type*} {G : SimpleGraph V} :
    ∀ (k : ℕ) {u v : V} (w : G.Walk u v), w.length = k → u ≠ v → ¬ G.Adj u v →
      ∃ p₀ p₁ p₂ : V, p₀ ≠ p₁ ∧ p₁ ≠ p₂ ∧ p₀ ≠ p₂ ∧
        G.Adj p₀ p₁ ∧ G.Adj p₁ p₂ ∧ ¬ G.Adj p₀ p₂ ∧
        G.Reachable u p₀ ∧ G.Reachable u p₁ ∧ G.Reachable u p₂ := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro u v w hlen huv hna
    cases w with
    | nil => exact absurd rfl huv
    | cons hadj₁ w₁ =>
      cases w₁ with
      | nil => exact absurd hadj₁ hna
      | cons hadj₂ w₂ =>
        rename_i u₁ u₂
        by_cases hu2 : u = u₂
        · subst hu2
          have hlt : w₂.length < k := by rw [← hlen]; simp
          exact ih w₂.length hlt w₂ rfl huv hna
        · by_cases hadj02 : G.Adj u u₂
          · let w' : G.Walk u v := Walk.cons hadj02 w₂
            have hlt : w'.length < k := by rw [← hlen]; simp [w']
            exact ih w'.length hlt w' rfl huv hna
          · exact ⟨u, u₁, u₂, G.ne_of_adj hadj₁, G.ne_of_adj hadj₂, hu2, hadj₁, hadj₂, hadj02,
              Reachable.rfl, hadj₁.reachable, (hadj₁.reachable.trans hadj₂.reachable)⟩

private lemma exists_deg_ge_two_of_edges {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (h : n / 2 + 1 ≤ #G.edgeFinset) : ∃ x : Fin n, 2 ≤ G.degree x := by
  by_contra hlt
  push Not at hlt
  have hsum : ∑ x : Fin n, G.degree x ≤ n := by
    calc ∑ x : Fin n, G.degree x ≤ ∑ _x : Fin n, 1 := Finset.sum_le_sum fun x _ ↦ by
          have := hlt x; omega
      _ = n := by simp
  rw [sum_degrees_eq_twice_card_edges] at hsum
  omega

/-- For `n ≥ 5` and `n / 2 + 1 ≤ m ≤ n - 2`, `(n, m)` is not a feasible pair for
$\mathcal{F}(P_3 \cup K_1, K_3 \cup K_1)$. -/
theorem not_isFeasiblePair_p3k1_k3k1_of_range {n m : ℕ} (hn : 5 ≤ n)
    (hm_lo : n / 2 + 1 ≤ m) (hm_hi : m ≤ n - 2) :
    ¬ IsFeasiblePair (inducedFreePairClass
      (SimpleGraph.pathGraph 3 ⊕g (⊥ : SimpleGraph (Fin 1)))
      ((⊤ : SimpleGraph (Fin 3)) ⊕g (⊥ : SimpleGraph (Fin 1)))) n m := by
  classical
  rw [isFeasiblePair_iff_exists_fin (isGraphClass_inducedFreePairClass _ _)]
  rintro ⟨G, ⟨hfreeP, hfreeK⟩, hedge⟩
  have hedge' : #G.edgeFinset = m := by
    rw [← hedge, Nat.card_eq_fintype_card, card_edgeSet]
  obtain ⟨x, hx⟩ := exists_deg_ge_two_of_edges (hedge'.symm ▸ hm_lo)
  have htwo : 1 < #(G.neighborFinset x) := by rw [← degree]; omega
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp htwo
  rw [mem_neighborFinset] at ha hb
  have hnotconn : ¬ G.Connected := by
    intro hconn
    have hle := hconn.card_vert_le_card_edgeSet_add_one
    rw [Nat.card_eq_fintype_card, Fintype.card_fin, hedge] at hle
    omega
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hnotpre : ¬ G.Preconnected := fun hpre ↦ hnotconn ⟨hpre⟩
  simp only [Preconnected, not_forall] at hnotpre
  obtain ⟨u, v, huv_nr⟩ := hnotpre
  have hv₀ : ∃ v₀ : Fin n, ¬ G.Reachable x v₀ := by
    by_cases hxu : G.Reachable x u
    · exact ⟨v, fun hxv ↦ huv_nr (hxu.symm.trans hxv)⟩
    · exact ⟨u, hxu⟩
  obtain ⟨v₀, hv₀⟩ := hv₀
  have hna_v₀ : ∀ y : Fin n, G.Reachable x y → y ≠ v₀ ∧ ¬ G.Adj y v₀ := by
    intro y hxy
    refine ⟨fun heq ↦ hv₀ (heq ▸ hxy), fun hadj ↦ hv₀ (hxy.trans hadj.reachable)⟩
  by_cases hcl : ∀ y₁ y₂ : Fin n, G.Reachable x y₁ → G.Reachable x y₂ → y₁ ≠ y₂ → G.Adj y₁ y₂
  · let f : Fin 3 ⊕ Fin 1 → Fin n := fun
      | .inl 0 => x
      | .inl 1 => a
      | .inl 2 => b
      | .inr _ => v₀
    have hrx : G.Reachable x x := Reachable.rfl
    have hra : G.Reachable x a := ha.reachable
    have hrb : G.Reachable x b := hb.reachable
    have hx_ne_a : x ≠ a := G.ne_of_adj ha
    have hx_ne_b : x ≠ b := G.ne_of_adj hb
    have hxa_v0 : x ≠ v₀ := (hna_v₀ x hrx).1
    have ha_v0 : a ≠ v₀ := (hna_v₀ a hra).1
    have hb_v0 : b ≠ v₀ := (hna_v₀ b hrb).1
    have hf_inj : Function.Injective f := by
      rintro (i | i) (j | j) h
      · fin_cases i <;> fin_cases j <;> dsimp only [f] at h ⊢
        · exact absurd h hx_ne_a
        · exact absurd h hx_ne_b
        · exact absurd h.symm hx_ne_a
        · exact absurd h hab
        · exact absurd h.symm hx_ne_b
        · exact absurd h.symm hab
      · fin_cases i <;> dsimp only [f] at h
        · exact absurd h hxa_v0
        · exact absurd h ha_v0
        · exact absurd h hb_v0
      · fin_cases j <;> dsimp only [f] at h
        · exact absurd h.symm hxa_v0
        · exact absurd h.symm ha_v0
        · exact absurd h.symm hb_v0
      · exact congrArg Sum.inr (Subsingleton.elim i j)
    refine hfreeK ⟨⟨⟨f, hf_inj⟩, fun {y₁ y₂} ↦ ?_⟩⟩
    rcases y₁ with i | i <;> rcases y₂ with j | j
    · fin_cases i <;> fin_cases j <;>
        simp [f, ha, ha.symm, hb, hb.symm, hcl a b hra hrb hab, hcl b a hrb hra hab.symm]
    · fin_cases i <;> simp [f, (hna_v₀ x hrx).2, (hna_v₀ a hra).2, (hna_v₀ b hrb).2]
    · fin_cases j <;> simp only [f, sum_adj, iff_false]
      · exact fun h ↦ (hna_v₀ x hrx).2 h.symm
      · exact fun h ↦ (hna_v₀ a hra).2 h.symm
      · exact fun h ↦ (hna_v₀ b hrb).2 h.symm
    · simp [f, Subsingleton.elim i j]
  · push Not at hcl
    obtain ⟨y₁, y₂, hxy₁, hxy₂, hyne, hyna⟩ := hcl
    obtain ⟨w⟩ := hxy₁.symm.trans hxy₂
    obtain ⟨p₀, p₁, p₂, hp01, hp12, hp02, ha01, ha12, hna02, hr0, hr1, hr2⟩ :=
      exists_induced_path3_of_walk w.length w rfl hyne hyna
    have hxr0 : G.Reachable x p₀ := hxy₁.trans hr0
    have hxr1 : G.Reachable x p₁ := hxy₁.trans hr1
    have hxr2 : G.Reachable x p₂ := hxy₁.trans hr2
    let f : Fin 3 ⊕ Fin 1 → Fin n := fun
      | .inl 0 => p₀
      | .inl 1 => p₁
      | .inl 2 => p₂
      | .inr _ => v₀
    have hf_inj : Function.Injective f := by
      rintro (i | i) (j | j) h
      · fin_cases i <;> fin_cases j <;> dsimp only [f] at h ⊢
        · exact absurd h hp01
        · exact absurd h hp02
        · exact absurd h.symm hp01
        · exact absurd h hp12
        · exact absurd h.symm hp02
        · exact absurd h.symm hp12
      · fin_cases i <;> dsimp only [f] at h
        · exact absurd h (hna_v₀ p₀ hxr0).1
        · exact absurd h (hna_v₀ p₁ hxr1).1
        · exact absurd h (hna_v₀ p₂ hxr2).1
      · fin_cases j <;> dsimp only [f] at h
        · exact absurd h.symm (hna_v₀ p₀ hxr0).1
        · exact absurd h.symm (hna_v₀ p₁ hxr1).1
        · exact absurd h.symm (hna_v₀ p₂ hxr2).1
      · exact congrArg Sum.inr (Subsingleton.elim i j)
    refine hfreeP ⟨⟨⟨f, hf_inj⟩, fun {z₁ z₂} ↦ ?_⟩⟩
    have hna20 : ¬ G.Adj p₂ p₀ := fun h ↦ hna02 h.symm
    rcases z₁ with i | i <;> rcases z₂ with j | j
    · fin_cases i <;> fin_cases j <;>
        simp [f, pathGraph_adj, ha01, ha01.symm, ha12, ha12.symm, hna02, hna20]
    · fin_cases i <;> simp [f, (hna_v₀ p₀ hxr0).2, (hna_v₀ p₁ hxr1).2, (hna_v₀ p₂ hxr2).2]
    · fin_cases j <;> simp only [f, sum_adj, iff_false]
      · exact fun h ↦ (hna_v₀ p₀ hxr0).2 h.symm
      · exact fun h ↦ (hna_v₀ p₁ hxr1).2 h.symm
      · exact fun h ↦ (hna_v₀ p₂ hxr2).2 h.symm
    · simp [f, Subsingleton.elim i j]

private lemma sum_free_of_deg_le_one {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W)
    (hdeg : ∀ x y z : V, G.Adj x y → G.Adj x z → y = z)
    (hH : ∃ a b c : W, H.Adj a b ∧ H.Adj b c ∧ a ≠ c) :
    G.IsInducedSubgraphFree H := by
  rw [isInducedSubgraphFree_iff]
  refine ⟨fun f ↦ ?_⟩
  obtain ⟨a, b, c, hab, hbc, hac⟩ := hH
  have h1 : G.Adj (f b) (f a) := (f.map_rel_iff.mpr hab).symm
  have h2 : G.Adj (f b) (f c) := f.map_rel_iff.mpr hbc
  exact hac (f.injective (hdeg (f b) (f a) (f c) h1 h2))

private lemma card_edgeFinset_disjCliques_two (m : ℕ) :
    #(disjCliques m 2).edgeFinset = m := by
  have heq : (Finset.univ : Finset (Fin m)).map
      ⟨fun i : Fin m ↦ s((i, (0 : Fin 2)), (i, 1)), fun i j h ↦ by
        rw [Sym2.eq_iff] at h
        rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact (Prod.mk.inj h1).1
        · exact absurd (Prod.mk.inj h1).2 (by decide)⟩ = (disjCliques m 2).edgeFinset := by
    ext e
    induction e using Sym2.ind with | _ u v
    simp only [Finset.mem_map, Finset.mem_univ, true_and, mem_edgeFinset, mem_edgeSet,
      disjCliques_adj]
    constructor
    · rintro ⟨i, hi⟩
      change s((i, (0 : Fin 2)), (i, 1)) = s(u, v) at hi
      rw [Sym2.eq_iff] at hi
      rcases hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
    · rintro ⟨h1, h2⟩
      rcases u with ⟨iu, ju⟩; rcases v with ⟨iv, jv⟩
      dsimp at h1 h2
      subst h1
      refine ⟨iu, ?_⟩
      fin_cases ju <;> fin_cases jv
      · exact absurd rfl h2
      · rfl
      · exact Sym2.eq_swap
      · exact absurd rfl h2
  rw [← heq, Finset.card_map, Finset.card_fin]

/-- For `m ≤ n / 2`, `(n, m)` is feasible for $\mathcal{F}(P_3 \cup K_1, K_3 \cup K_1)$
(witnessed by $m K_2 \cup (n - 2m) K_1$). -/
theorem isFeasiblePair_p3k1_k3k1_of_le_half {n m : ℕ} (hm : m ≤ n / 2) :
    IsFeasiblePair (inducedFreePairClass
      (SimpleGraph.pathGraph 3 ⊕g (⊥ : SimpleGraph (Fin 1)))
      ((⊤ : SimpleGraph (Fin 3)) ⊕g (⊥ : SimpleGraph (Fin 1)))) n m := by
  classical
  let G : SimpleGraph (Fin m × Fin 2 ⊕ Fin (n - 2 * m)) :=
    disjCliques m 2 ⊕g (⊥ : SimpleGraph (Fin (n - 2 * m)))
  have hdeg : ∀ x y z, G.Adj x y → G.Adj x z → y = z := by
    rintro (⟨ix, jx⟩ | x) (⟨iy, jy⟩ | y) (⟨iz, jz⟩ | z) h1 h2
    · simp only [G, sum_adj_inl, disjCliques_adj] at h1 h2
      have hxy : ix = iy := h1.1
      have hxz : ix = iz := h2.1
      subst hxy hxz
      congr 1; congr 1
      fin_cases jx <;> fin_cases jy <;> fin_cases jz <;> simp_all
    · simp [G] at h2
    · simp [G] at h1
    · simp [G] at h1
    · simp [G] at h1
    · simp [G] at h1
    · simp [G] at h1
    · simp [G] at h1
  refine ⟨Fin m × Fin 2 ⊕ Fin (n - 2 * m), inferInstance, G, ?_, ⟨?_, ?_⟩, ?_⟩
  · simp [Fintype.card_sum, Fintype.card_prod]; omega
  · exact sum_free_of_deg_le_one G _ hdeg
      ⟨.inl 0, .inl 1, .inl 2, by simp [pathGraph_adj], by simp [pathGraph_adj], by decide⟩
  · exact sum_free_of_deg_le_one G _ hdeg
      ⟨.inl 0, .inl 1, .inl 2, by simp, by simp, by decide⟩
  · rw [Nat.card_congr (edgeSetSumEquiv (G := disjCliques m 2)
        (H := (⊥ : SimpleGraph (Fin (n - 2 * m))))), Nat.card_sum]
    have hbot : Nat.card (⊥ : SimpleGraph (Fin (n - 2 * m))).edgeSet = 0 := by
      rw [Nat.card_eq_fintype_card, card_edgeSet, edgeFinset_bot, Finset.card_empty]
    rw [hbot, add_zero, Nat.card_eq_fintype_card, card_edgeSet, card_edgeFinset_disjCliques_two]

private lemma starGraph_free_sum_bot {V W : Type*} (v₀ : V) {H : SimpleGraph W}
    (hH : H ≠ ⊥) : (SimpleGraph.starGraph v₀).IsInducedSubgraphFree
      (H ⊕g (⊥ : SimpleGraph (Fin 1))) := by
  rw [isInducedSubgraphFree_iff]
  refine ⟨fun f ↦ hH ?_⟩
  have hzero : ∀ x : W ⊕ Fin 1, f x ≠ v₀ := by
    intro x hx
    rcases x with u | k
    · have hna : ¬ (SimpleGraph.starGraph v₀).Adj (f (.inl u)) (f (.inr 0)) := by
        rw [f.map_rel_iff]
        simp
      apply hna
      rw [hx]
      refine starGraph_center_adj (fun h ↦ by cases f.injective (hx.trans h))
    · have hne : ∃ u v : W, H.Adj u v := by
        by_contra hnone
        push Not at hnone
        apply hH
        ext a b
        simp [hnone a b]
      obtain ⟨u, _, _⟩ := hne
      have hna : ¬ (SimpleGraph.starGraph v₀).Adj (f (.inr k)) (f (.inl u)) := by
        rw [f.map_rel_iff]
        simp
      apply hna
      rw [hx]
      refine starGraph_center_adj (fun h ↦ by cases f.injective (hx.trans h))
  ext u v
  simp only [bot_adj, iff_false]
  intro huv
  have hadj := f.map_rel_iff.mpr (sum_adj_inl.mpr huv)
  rw [starGraph_adj] at hadj
  exact hadj.2.elim (hzero (.inl u)) (hzero (.inl v))

/-- For `1 ≤ n`, `(n, n - 1)` is feasible for $\mathcal{F}(P_3 \cup K_1, K_3 \cup K_1)$
(witnessed by the star $K_{1, n-1}$). -/
theorem isFeasiblePair_p3k1_k3k1_sub_one {n : ℕ} (hn : 1 ≤ n) :
    IsFeasiblePair (inducedFreePairClass
      (SimpleGraph.pathGraph 3 ⊕g (⊥ : SimpleGraph (Fin 1)))
      ((⊤ : SimpleGraph (Fin 3)) ⊕g (⊥ : SimpleGraph (Fin 1)))) n (n - 1) := by
  classical
  let v₀ : Fin n := ⟨0, hn⟩
  refine ⟨Fin n, inferInstance, SimpleGraph.starGraph v₀, Fintype.card_fin n, ⟨?_, ?_⟩, ?_⟩
  · refine starGraph_free_sum_bot v₀ fun hbot ↦ ?_
    have hadj : (SimpleGraph.pathGraph 3).Adj 0 1 := by simp [pathGraph_adj]
    rw [hbot] at hadj
    exact hadj
  · refine starGraph_free_sum_bot v₀ fun hbot ↦ ?_
    have hadj : (⊤ : SimpleGraph (Fin 3)).Adj 0 1 := by decide
    rw [hbot] at hadj
    exact hadj
  · rw [Nat.card_eq_fintype_card, card_edgeSet]
    have ht := (isTree_starGraph v₀).card_edgeFinset
    rw [Fintype.card_fin] at ht
    omega

/-- For `5 ≤ n`, the minimum infeasible edge count for $\mathcal{F}(P_3 \cup K_1, K_3 \cup K_1)$
is $\lfloor n / 2 \rfloor + 1$. -/
theorem minInfeasibleEdges_p3k1_k3k1 {n : ℕ} (hn : 5 ≤ n) :
    minInfeasibleEdges (inducedFreePairClass
      (SimpleGraph.pathGraph 3 ⊕g (⊥ : SimpleGraph (Fin 1)))
      ((⊤ : SimpleGraph (Fin 3)) ⊕g (⊥ : SimpleGraph (Fin 1)))) n = n / 2 + 1 := by
  have hle : n / 2 + 1 ≤ n - 2 := by omega
  have hsub : n - 2 ≤ n.choose 2 := by
    have ht := (starGraph (⟨0, by omega⟩ : Fin n)).card_edgeFinset_le_card_choose_two
    have hc := (isTree_starGraph (⟨0, by omega⟩ : Fin n)).card_edgeFinset
    rw [Fintype.card_fin] at ht hc
    omega
  have hmem : n / 2 + 1 ∈ infeasibleEdgeSet (inducedFreePairClass
      (SimpleGraph.pathGraph 3 ⊕g (⊥ : SimpleGraph (Fin 1)))
      ((⊤ : SimpleGraph (Fin 3)) ⊕g (⊥ : SimpleGraph (Fin 1)))) n :=
    ⟨hle.trans hsub, not_isFeasiblePair_p3k1_k3k1_of_range hn le_rfl hle⟩
  refine le_antisymm (minInfeasibleEdges_le hmem) ?_
  by_contra hlt
  have hlt' : minInfeasibleEdges (inducedFreePairClass
      (SimpleGraph.pathGraph 3 ⊕g (⊥ : SimpleGraph (Fin 1)))
      ((⊤ : SimpleGraph (Fin 3)) ⊕g (⊥ : SimpleGraph (Fin 1)))) n < n / 2 + 1 := not_le.mp hlt
  have hmem_min := minInfeasibleEdges_mem ⟨n / 2 + 1, hmem⟩
  exact hmem_min.2 (isFeasiblePair_p3k1_k3k1_of_le_half (by omega))

/-- For `5 ≤ n`, the maximum infeasible edge count for $\mathcal{F}(\mathrm{Paw}, \mathrm{Claw})$
is $\binom{n}{2} - \lfloor n / 2 \rfloor - 1$. -/
theorem maxInfeasibleEdges_paw_claw {n : ℕ} (hn : 5 ≤ n) :
    maxInfeasibleEdges
      (inducedFreePairClass SimpleGraph.pawGraph (SimpleGraph.starGraph (0 : Fin 4))) n =
      n.choose 2 - n / 2 - 1 := by
  have heq : inducedFreePairClass SimpleGraph.pawGraph (SimpleGraph.starGraph (0 : Fin 4)) =
      complClass (inducedFreePairClass
        (SimpleGraph.pathGraph 3 ⊕g (⊥ : SimpleGraph (Fin 1)))
        ((⊤ : SimpleGraph (Fin 3)) ⊕g (⊥ : SimpleGraph (Fin 1)))) := by
    rw [complClass_inducedFreePairClass]
    exact inducedFreePairClass_congr
      (by simpa only [compl_compl] using complPawGraphIso.compl)
      (by simpa only [compl_compl] using (complStarGraphIso 3).compl)
  rw [heq, maxInfeasibleEdges_complClass, minInfeasibleEdges_p3k1_k3k1 hn]
  · omega
  · have hle : n / 2 + 1 ≤ n - 2 := by omega
    have hsub : n - 2 ≤ n.choose 2 := by
      have ht := (starGraph (⟨0, by omega⟩ : Fin n)).card_edgeFinset_le_card_choose_two
      have hc := (isTree_starGraph (⟨0, by omega⟩ : Fin n)).card_edgeFinset
      rw [Fintype.card_fin] at ht hc
      omega
    exact ⟨n / 2 + 1, hle.trans hsub, not_isFeasiblePair_p3k1_k3k1_of_range hn le_rfl hle⟩

/-- $\mathcal{F}(P_3 \cup K_1, K_3 \cup K_1)$ is not feasible. -/
theorem not_isFeasible_inducedFreePairClass_p3k1_k3k1 :
    ¬ IsFeasible (inducedFreePairClass
      (SimpleGraph.pathGraph 3 ⊕g (⊥ : SimpleGraph (Fin 1)))
      ((⊤ : SimpleGraph (Fin 3)) ⊕g (⊥ : SimpleGraph (Fin 1)))) := by
  intro hfeas
  have h5 : (3 : ℕ) ≤ (5 : ℕ).choose 2 := by decide
  exact not_isFeasiblePair_p3k1_k3k1_of_range (n := 5) (m := 3) le_rfl (by decide) (by decide)
    (hfeas 5 (by omega) 3 h5)

/-- $\mathcal{F}(\mathrm{Paw}, \mathrm{Claw})$ is not feasible. -/
theorem not_isFeasible_inducedFreePairClass_paw_claw :
    ¬ IsFeasible
      (inducedFreePairClass SimpleGraph.pawGraph (SimpleGraph.starGraph (0 : Fin 4))) := by
  have heq : inducedFreePairClass SimpleGraph.pawGraph (SimpleGraph.starGraph (0 : Fin 4)) =
      complClass (inducedFreePairClass
        (SimpleGraph.pathGraph 3 ⊕g (⊥ : SimpleGraph (Fin 1)))
        ((⊤ : SimpleGraph (Fin 3)) ⊕g (⊥ : SimpleGraph (Fin 1)))) := by
    rw [complClass_inducedFreePairClass]
    exact inducedFreePairClass_congr
      (by simpa only [compl_compl] using complPawGraphIso.compl)
      (by simpa only [compl_compl] using (complStarGraphIso 3).compl)
  rw [heq, isFeasible_complClass_iff]
  exact not_isFeasible_inducedFreePairClass_p3k1_k3k1

/-- Every induced-$P_3$-free graph (i.e., disjoint union of cliques) belongs to
$\mathcal{F}(\mathrm{Paw}, \mathrm{Claw})$. -/
theorem inducedFreeClass_pathGraph_three_subset_paw_claw :
    (inducedFreeClass (SimpleGraph.pathGraph 3)).Subset
      (inducedFreePairClass SimpleGraph.pawGraph (SimpleGraph.starGraph (0 : Fin 4))) := by
  have hpaw : SimpleGraph.pathGraph 3 ⊴ SimpleGraph.pawGraph := by
    let f : Fin 3 → Fin 4 := fun | 0 => 0 | 1 => 2 | 2 => 3
    have hf_inj : Function.Injective f := by
      intro a b hab
      fin_cases a <;> fin_cases b <;> simp [f] at hab ⊢
    refine ⟨⟨⟨f, hf_inj⟩, fun {a b} ↦ ?_⟩⟩
    fin_cases a <;> fin_cases b <;> simp [f, pawGraph_adj, pathGraph_adj]
  have hclaw : SimpleGraph.pathGraph 3 ⊴ SimpleGraph.starGraph (0 : Fin 4) := by
    let f : Fin 3 → Fin 4 := fun | 0 => 1 | 1 => 0 | 2 => 2
    have hf_inj : Function.Injective f := by
      intro a b hab
      fin_cases a <;> fin_cases b <;> simp [f] at hab ⊢
    refine ⟨⟨⟨f, hf_inj⟩, fun {a b} ↦ ?_⟩⟩
    fin_cases a <;> fin_cases b <;> simp [f, starGraph_adj, pathGraph_adj]
  intro V G hfree
  exact ⟨hfree.mono_right hpaw, hfree.mono_right hclaw⟩

end PawClawInfeasible

/-! ### 3. Feasibility of $\mathcal{F}(\mathrm{Paw}, K_{1,r})$ for $r \ge 4$ -/

section PawK14Feasible

/-- Split graph $K_p$ joined completely to a disjoint union $a K_3 \cup b K_2 \cup c K_1$ on
`Fin p ⊕ ((Fin a × Fin 3 ⊕ Fin b × Fin 2) ⊕ Fin c)`. -/
@[expose] def splitPackedGraph (p a b c : ℕ) :
    SimpleGraph (Fin p ⊕ ((Fin a × Fin 3 ⊕ Fin b × Fin 2) ⊕ Fin c)) :=
  (⊤ : SimpleGraph (Fin p)).completeJoin
    ((disjCliques a 3 ⊕g disjCliques b 2) ⊕g (⊥ : SimpleGraph (Fin c)))

/-- Definitional unfolding of `splitPackedGraph`. -/
lemma splitPackedGraph_def (p a b c : ℕ) :
    splitPackedGraph p a b c =
      (⊤ : SimpleGraph (Fin p)).completeJoin
        ((disjCliques a 3 ⊕g disjCliques b 2) ⊕g (⊥ : SimpleGraph (Fin c))) := rfl

/-- Adjacency between two left-component vertices of `splitPackedGraph`. -/
@[simp] lemma splitPackedGraph_adj_inl (p a b c : ℕ) (i j : Fin p) :
    (splitPackedGraph p a b c).Adj (.inl i) (.inl j) ↔ i ≠ j := Iff.rfl

/-- Adjacency between two right-component vertices of `splitPackedGraph`. -/
@[simp] lemma splitPackedGraph_adj_inr (p a b c : ℕ)
    (u v : (Fin a × Fin 3 ⊕ Fin b × Fin 2) ⊕ Fin c) :
    (splitPackedGraph p a b c).Adj (.inr u) (.inr v) ↔
      ((disjCliques a 3 ⊕g disjCliques b 2) ⊕g (⊥ : SimpleGraph (Fin c))).Adj u v := Iff.rfl

/-- Every left-component vertex is adjacent to every right-component vertex in
`splitPackedGraph`. -/
@[simp] lemma splitPackedGraph_adj_inl_inr (p a b c : ℕ) (i : Fin p)
    (u : (Fin a × Fin 3 ⊕ Fin b × Fin 2) ⊕ Fin c) :
    (splitPackedGraph p a b c).Adj (.inl i) (.inr u) := trivial

/-- Every right-component vertex is adjacent to every left-component vertex in
`splitPackedGraph`. -/
@[simp] lemma splitPackedGraph_adj_inr_inl (p a b c : ℕ)
    (u : (Fin a × Fin 3 ⊕ Fin b × Fin 2) ⊕ Fin c) (i : Fin p) :
    (splitPackedGraph p a b c).Adj (.inr u) (.inl i) := trivial

private lemma choose_two_add_card (p q : ℕ) :
    (p + q).choose 2 = p.choose 2 + p * q + q.choose 2 := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [Nat.add_right_comm p 1 q, Nat.choose_succ_succ, ih, Nat.choose_one_right,
      Nat.choose_succ_succ, Nat.choose_one_right]
    ring

private lemma card_edgeFinset_completeJoin {V W : Type*} [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] [DecidableRel (G.completeJoin H).Adj] :
    #(G.completeJoin H).edgeFinset =
      #G.edgeFinset + #H.edgeFinset + Fintype.card V * Fintype.card W := by
  classical
  have hcompl : #(G.completeJoin H)ᶜ.edgeFinset = #Gᶜ.edgeFinset + #Hᶜ.edgeFinset := by
    rw [← card_edgeSet, ← Nat.card_eq_fintype_card, compl_completeJoin,
      Nat.card_congr (edgeSetSumEquiv (G := Gᶜ) (H := Hᶜ)), Nat.card_sum,
      Nat.card_eq_fintype_card, card_edgeSet, Nat.card_eq_fintype_card, card_edgeSet]
  have hc_all := card_edgeFinset_compl (G.completeJoin H)
  have hc_G := card_edgeFinset_compl G
  have hc_H := card_edgeFinset_compl H
  have hle_all := (G.completeJoin H).card_edgeFinset_le_card_choose_two
  have hle_G := G.card_edgeFinset_le_card_choose_two
  have hle_H := H.card_edgeFinset_le_card_choose_two
  rw [Fintype.card_sum, choose_two_add_card] at hc_all hle_all
  omega

private lemma card_edgeFinset_disjCliques_three (a : ℕ) :
    #(disjCliques a 3).edgeFinset = 3 * a := by
  classical
  have h2 := sum_degrees_eq_twice_card_edges (disjCliques a 3)
  have hdeg : ∀ v : Fin a × Fin 3, (disjCliques a 3).degree v = 2 := by
    rintro ⟨i, j⟩
    have hnb : (disjCliques a 3).neighborFinset (i, j) =
        (Finset.univ.erase j).image (fun j' ↦ (i, j')) := by
      ext ⟨a', b'⟩
      simp only [mem_neighborFinset, disjCliques_adj, Finset.mem_image, Finset.mem_erase,
        Finset.mem_univ, and_true, Prod.ext_iff]
      constructor
      · rintro ⟨rfl, hjb⟩; exact ⟨b', hjb.symm, rfl, rfl⟩
      · rintro ⟨b'', hjb', rfl, rfl⟩; exact ⟨rfl, hjb'.symm⟩
    rw [degree, hnb, Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2),
      Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_fin]
  simp only [hdeg, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
    smul_eq_mul] at h2
  omega

/-- Exact edge count of `splitPackedGraph p a b c`:
`p.choose 2 + p * (3 * a + 2 * b + c) + (3 * a + b)`. -/
theorem natCard_edgeSet_splitPackedGraph (p a b c : ℕ) :
    Nat.card (splitPackedGraph p a b c).edgeSet =
      p.choose 2 + p * (3 * a + 2 * b + c) + (3 * a + b) := by
  classical
  rw [Nat.card_eq_fintype_card, card_edgeSet, splitPackedGraph_def, card_edgeFinset_completeJoin]
  have htop : #(⊤ : SimpleGraph (Fin p)).edgeFinset = p.choose 2 := by
    rw [card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]
  have hR_card :
      Fintype.card ((Fin a × Fin 3 ⊕ Fin b × Fin 2) ⊕ Fin c) = 3 * a + 2 * b + c := by
    simp [Fintype.card_sum, Fintype.card_prod]; ring
  have hR_edges :
      #((disjCliques a 3 ⊕g disjCliques b 2) ⊕g (⊥ : SimpleGraph (Fin c))).edgeFinset =
        3 * a + b := by
    rw [← card_edgeSet, ← Nat.card_eq_fintype_card,
      Nat.card_congr (edgeSetSumEquiv (G := disjCliques a 3 ⊕g disjCliques b 2)
        (H := (⊥ : SimpleGraph (Fin c)))),
      Nat.card_sum, Nat.card_congr (edgeSetSumEquiv (G := disjCliques a 3)
        (H := disjCliques b 2)),
      Nat.card_sum, Nat.card_eq_fintype_card, card_edgeSet,
      Nat.card_eq_fintype_card, card_edgeSet,
      Nat.card_eq_fintype_card, card_edgeSet, edgeFinset_bot, Finset.card_empty, add_zero,
      card_edgeFinset_disjCliques_three, card_edgeFinset_disjCliques_two]
  rw [htop, hR_card, hR_edges, Fintype.card_fin]
  ring

private lemma splitPackedGraph_no_left_when_isolated {p a b c : ℕ} {W : Type*}
    {H : SimpleGraph W} [Nonempty W]
    (f : (H ⊕g (⊥ : SimpleGraph (Fin 1))) ↪g splitPackedGraph p a b c) (u : W ⊕ Fin 1) :
    ∃ x, f u = .inr x := by
  cases hu : f u with
  | inr x => exact ⟨x, rfl⟩
  | inl i =>
    exfalso
    rcases u with w | k
    · have hna : ¬ (splitPackedGraph p a b c).Adj (f (.inl w)) (f (.inr 0)) := by
        rw [f.map_rel_iff]; simp
      apply hna; rw [hu]
      cases h0 : f (.inr 0) with
      | inr x => simp
      | inl j =>
        exact fun heq ↦ by cases f.injective (hu.trans (congrArg Sum.inl heq |>.trans h0.symm))
    · obtain ⟨w₀⟩ := ‹Nonempty W›
      have hna : ¬ (splitPackedGraph p a b c).Adj (f (.inr k)) (f (.inl w₀)) := by
        rw [f.map_rel_iff]; simp
      apply hna; rw [hu]
      cases hw : f (.inl w₀) with
      | inr x => simp
      | inl j =>
        exact fun heq ↦ by cases f.injective (hu.trans (congrArg Sum.inl heq |>.trans hw.symm))

/-- Every `splitPackedGraph p a b c` is induced-$(P_3 \cup K_1)$-free. -/
theorem splitPackedGraph_free_p3k1 (p a b c : ℕ) :
    (splitPackedGraph p a b c).IsInducedSubgraphFree
      (SimpleGraph.pathGraph 3 ⊕g (⊥ : SimpleGraph (Fin 1))) := by
  rw [isInducedSubgraphFree_iff]
  refine ⟨fun f ↦ ?_⟩
  obtain ⟨x0, hx0⟩ := splitPackedGraph_no_left_when_isolated f (.inl 0)
  obtain ⟨x1, hx1⟩ := splitPackedGraph_no_left_when_isolated f (.inl 1)
  obtain ⟨x2, hx2⟩ := splitPackedGraph_no_left_when_isolated f (.inl 2)
  let R := (disjCliques a 3 ⊕g disjCliques b 2) ⊕g (⊥ : SimpleGraph (Fin c))
  have hadj01 : R.Adj x0 x1 := by
    have h := f.map_rel_iff.mpr (sum_adj_inl.mpr (by simp [pathGraph_adj] :
      (SimpleGraph.pathGraph 3).Adj 0 1))
    rwa [hx0, hx1, splitPackedGraph_adj_inr] at h
  have hadj12 : R.Adj x1 x2 := by
    have h := f.map_rel_iff.mpr (sum_adj_inl.mpr (by simp [pathGraph_adj] :
      (SimpleGraph.pathGraph 3).Adj 1 2))
    rwa [hx1, hx2, splitPackedGraph_adj_inr] at h
  have hna02 : ¬ R.Adj x0 x2 := by
    have h := mt f.map_rel_iff.mp (by simp [pathGraph_adj] :
      ¬ (SimpleGraph.pathGraph 3 ⊕g (⊥ : SimpleGraph (Fin 1))).Adj (.inl 0) (.inl 2))
    rwa [hx0, hx2, splitPackedGraph_adj_inr] at h
  have hne02 : x0 ≠ x2 := fun h ↦ by
    have heq : (.inl 0 : Fin 3 ⊕ Fin 1) = .inl 2 :=
      f.injective (hx0.trans (congrArg Sum.inr h |>.trans hx2.symm))
    exact absurd heq (by decide)
  rcases x0 with (⟨i0, j0⟩ | ⟨i0, j0⟩) | c0 <;>
    rcases x1 with (⟨i1, j1⟩ | ⟨i1, j1⟩) | c1 <;>
    rcases x2 with (⟨i2, j2⟩ | ⟨i2, j2⟩) | c2 <;>
    simp only [R, sum_adj, bot_adj, disjCliques_adj] at hadj01 hadj12 hna02
  · apply hna02 ⟨hadj01.1.trans hadj12.1, fun h ↦ hne02 ?_⟩
    congr 1; congr 1
    exact Prod.ext (hadj01.1.trans hadj12.1) h
  · apply hna02 ⟨hadj01.1.trans hadj12.1, fun h ↦ hne02 ?_⟩
    congr 1; congr 1
    exact Prod.ext (hadj01.1.trans hadj12.1) h

/-- Every `splitPackedGraph p a b c` is induced-$(K_4 \cup K_1)$-free. -/
theorem splitPackedGraph_free_k4k1 (p a b c : ℕ) :
    (splitPackedGraph p a b c).IsInducedSubgraphFree
      ((⊤ : SimpleGraph (Fin 4)) ⊕g (⊥ : SimpleGraph (Fin 1))) := by
  rw [isInducedSubgraphFree_iff]
  refine ⟨fun f ↦ ?_⟩
  obtain ⟨x0, hx0⟩ := splitPackedGraph_no_left_when_isolated f (.inl 0)
  obtain ⟨x1, hx1⟩ := splitPackedGraph_no_left_when_isolated f (.inl 1)
  obtain ⟨x2, hx2⟩ := splitPackedGraph_no_left_when_isolated f (.inl 2)
  obtain ⟨x3, hx3⟩ := splitPackedGraph_no_left_when_isolated f (.inl 3)
  let R := (disjCliques a 3 ⊕g disjCliques b 2) ⊕g (⊥ : SimpleGraph (Fin c))
  have hadj : ∀ u v : Fin 4, u ≠ v → (splitPackedGraph p a b c).Adj (f (.inl u)) (f (.inl v)) :=
    fun u v huv ↦ f.map_rel_iff.mpr (sum_adj_inl.mpr huv)
  have h01 := hadj 0 1 (by decide); rw [hx0, hx1, splitPackedGraph_adj_inr] at h01
  have h02 := hadj 0 2 (by decide); rw [hx0, hx2, splitPackedGraph_adj_inr] at h02
  have h03 := hadj 0 3 (by decide); rw [hx0, hx3, splitPackedGraph_adj_inr] at h03
  have h12 := hadj 1 2 (by decide); rw [hx1, hx2, splitPackedGraph_adj_inr] at h12
  have h13 := hadj 1 3 (by decide); rw [hx1, hx3, splitPackedGraph_adj_inr] at h13
  have h23 := hadj 2 3 (by decide); rw [hx2, hx3, splitPackedGraph_adj_inr] at h23
  rcases x0 with (⟨i0, j0⟩ | ⟨i0, j0⟩) | c0 <;>
    rcases x1 with (⟨i1, j1⟩ | ⟨i1, j1⟩) | c1 <;>
    rcases x2 with (⟨i2, j2⟩ | ⟨i2, j2⟩) | c2 <;>
    rcases x3 with (⟨i3, j3⟩ | ⟨i3, j3⟩) | c3 <;>
    simp only [sum_adj, bot_adj, disjCliques_adj] at h01 h02 h03 h12 h13 h23
  · fin_cases j0 <;> fin_cases j1 <;> fin_cases j2 <;> fin_cases j3 <;> simp_all
  · fin_cases j0 <;> fin_cases j1 <;> fin_cases j2 <;> fin_cases j3 <;> simp_all

private lemma free_of_max_nondeg_one {n : ℕ} (G : SimpleGraph (Fin n))
    (hnondeg : ∀ u v w : Fin n, u ≠ v → u ≠ w → v ≠ w → G.Adj u v ∨ G.Adj u w)
    {W : Type*} (H : SimpleGraph W)
    (h2 : ∃ a b c : W, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ ¬ H.Adj a b ∧ ¬ H.Adj a c) :
    G.IsInducedSubgraphFree H := by
  rw [isInducedSubgraphFree_iff]
  refine ⟨fun f ↦ ?_⟩
  obtain ⟨a, b, c, hab, hac, hbc, hnab, hnac⟩ := h2
  have h1 : ¬ G.Adj (f a) (f b) := fun h ↦ hnab (f.map_rel_iff.mp h)
  have h2 : ¬ G.Adj (f a) (f c) := fun h ↦ hnac (f.map_rel_iff.mp h)
  rcases hnondeg (f a) (f b) (f c) (f.injective.ne hab) (f.injective.ne hac)
    (f.injective.ne hbc) with h | h
  · exact h1 h
  · exact h2 h

private lemma split_edge_formula_step (p n : ℕ) (hp : p + 1 ≤ n) :
    (p + 1).choose 2 + (p + 1) * (n - (p + 1)) =
      (p.choose 2 + p * (n - p)) + (n - p - 1) := by
  have h1 : n - p = (n - (p + 1)) + 1 := by omega
  have h2 : n - p - 1 = n - (p + 1) := by omega
  rw [h2, h1, Nat.choose_succ_succ, Nat.choose_one_right]
  ring

/-- $\mathcal{F}(P_3 \cup K_1, K_4 \cup K_1)$ is feasible. -/
theorem isFeasible_inducedFreePairClass_p3k1_k4k1 :
    IsFeasible (inducedFreePairClass
      (SimpleGraph.pathGraph 3 ⊕g (⊥ : SimpleGraph (Fin 1)))
      ((⊤ : SimpleGraph (Fin 4)) ⊕g (⊥ : SimpleGraph (Fin 1)))) := by
  classical
  intro n hn m hm
  by_cases hn3 : n ≤ 3
  · refine ⟨Fin n, inferInstance, uepGraph n (n.choose 2 - m), Fintype.card_fin n, ⟨?_, ?_⟩, ?_⟩
    · rw [isInducedSubgraphFree_iff]
      refine ⟨fun f ↦ ?_⟩
      have hcard := Fintype.card_le_of_injective f f.injective
      simp only [Fintype.card_sum, Fintype.card_fin] at hcard
      omega
    · rw [isInducedSubgraphFree_iff]
      refine ⟨fun f ↦ ?_⟩
      have hcard := Fintype.card_le_of_injective f f.injective
      simp only [Fintype.card_sum, Fintype.card_fin] at hcard
      omega
    · rw [natCard_edgeSet_uepGraph (Nat.sub_le _ _)]
      omega
  · have hn4 : 4 ≤ n := by omega
    by_cases hm_top : m = n.choose 2
    · subst hm_top
      refine ⟨Fin n, inferInstance, (⊤ : SimpleGraph (Fin n)), Fintype.card_fin n, ⟨?_, ?_⟩, ?_⟩
      · refine free_of_max_nondeg_one _ (fun u v w huv _ _ ↦ Or.inl huv) _
          ⟨.inr 0, .inl 0, .inl 1, by decide, by decide, by decide, by simp, by simp⟩
      · refine free_of_max_nondeg_one _ (fun u v w huv _ _ ↦ Or.inl huv) _
          ⟨.inr 0, .inl 0, .inl 1, by decide, by decide, by decide, by simp, by simp⟩
      · rw [Nat.card_eq_fintype_card, card_edgeSet, card_edgeFinset_top_eq_card_choose_two,
          Fintype.card_fin]
    · by_cases hm_sub1 : m = n.choose 2 - 1
      · subst hm_sub1
        have hnondeg : ∀ u v w : Fin n, u ≠ v → u ≠ w → v ≠ w →
            (cliqueMinusEdge n).Adj u v ∨ (cliqueMinusEdge n).Adj u w := by
          intro u v w huv huw hvw
          by_contra hnot
          rw [not_or, cliqueMinusEdge_adj, cliqueMinusEdge_adj] at hnot
          have h1 : (u.val = 0 ∧ v.val = 1) ∨ (u.val = 1 ∧ v.val = 0) := by
            by_contra h; exact hnot.1 ⟨huv, h⟩
          have h2 : (u.val = 0 ∧ w.val = 1) ∨ (u.val = 1 ∧ w.val = 0) := by
            by_contra h; exact hnot.2 ⟨huw, h⟩
          rcases h1 with ⟨hu0, hv1⟩ | ⟨hu1, hv0⟩ <;> rcases h2 with ⟨_, hw1⟩ | ⟨_, hw0⟩
          · exact hvw (Fin.ext (by omega))
          · omega
          · omega
          · exact hvw (Fin.ext (by omega))
        refine ⟨Fin n, inferInstance, cliqueMinusEdge n, Fintype.card_fin n, ⟨?_, ?_⟩, ?_⟩
        · exact free_of_max_nondeg_one _ hnondeg _
            ⟨.inr 0, .inl 0, .inl 1, by decide, by decide, by decide, by simp, by simp⟩
        · exact free_of_max_nondeg_one _ hnondeg _
            ⟨.inr 0, .inl 0, .inl 1, by decide, by decide, by decide, by simp, by simp⟩
        · exact natCard_edgeSet_cliqueMinusEdge (by omega)
      · have hm_le : m ≤ n.choose 2 - 2 := by omega
        let base (p : ℕ) : ℕ := p.choose 2 + p * (n - p)
        let S : Finset ℕ := (Finset.Iic (n - 3)).filter fun p ↦ base p ≤ m
        have h0S : 0 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr (by omega), by simp [base]⟩
        let p : ℕ := S.max' ⟨0, h0S⟩
        have hp_mem : p ∈ S := Finset.max'_mem S ⟨0, h0S⟩
        have hp_le : p ≤ n - 3 := Finset.mem_Iic.mp (Finset.mem_filter.mp hp_mem).1
        have hbase_le : base p ≤ m := (Finset.mem_filter.mp hp_mem).2
        have hupper : m ≤ base p + (n - p - 2) := by
          by_cases hpn3 : p = n - 3
          · have hbase_n3 : base (n - 3) = n.choose 2 - 3 := by
              have hch : n.choose 2 = (n - 3).choose 2 + (n - 3) * 3 + 3 := by
                have h := choose_two_add_card (n - 3) 3
                rw [show (n - 3) + 3 = n by omega, show (3 : ℕ).choose 2 = 3 by decide] at h
                exact h
              dsimp [base]
              rw [show n - (n - 3) = 3 by omega]
              omega
            rw [hpn3, hbase_n3]
            omega
          · have hsucc_not : p + 1 ∉ S := fun hmem ↦ by
              have := Finset.le_max' S (p + 1) hmem
              omega
            simp only [S, Finset.mem_filter, Finset.mem_Iic, not_and, not_le] at hsucc_not
            have hlt := hsucc_not (by omega)
            have hstep := split_edge_formula_step p n (by omega)
            dsimp [base] at hlt ⊢
            omega
        let k : ℕ := m - base p
        have hk_le : k ≤ n - p - 2 := by omega
        obtain ⟨a, b, hab, hpack⟩ := exists_k3_k2_packing (by omega : 2 ≤ n - p) hk_le
        let c : ℕ := (n - p) - (3 * a + 2 * b)
        refine ⟨Fin p ⊕ ((Fin a × Fin 3 ⊕ Fin b × Fin 2) ⊕ Fin c), inferInstance,
          splitPackedGraph p a b c, ?_, ⟨splitPackedGraph_free_p3k1 p a b c,
          splitPackedGraph_free_k4k1 p a b c⟩, ?_⟩
        · simp [Fintype.card_sum, Fintype.card_prod]; omega
        · rw [natCard_edgeSet_splitPackedGraph]
          have hlen : 3 * a + 2 * b + c = n - p := by omega
          rw [hlen, hab]
          dsimp [base, k] at hbase_le ⊢
          omega

/-- $\mathcal{F}(\mathrm{Paw}, K_{1,4})$ is feasible. -/
theorem isFeasible_inducedFreePairClass_paw_starFour :
    IsFeasible
      (inducedFreePairClass SimpleGraph.pawGraph (SimpleGraph.starGraph (0 : Fin 5))) := by
  have heq : inducedFreePairClass SimpleGraph.pawGraph (SimpleGraph.starGraph (0 : Fin 5)) =
      complClass (inducedFreePairClass
        (SimpleGraph.pathGraph 3 ⊕g (⊥ : SimpleGraph (Fin 1)))
        ((⊤ : SimpleGraph (Fin 4)) ⊕g (⊥ : SimpleGraph (Fin 1)))) := by
    rw [complClass_inducedFreePairClass]
    exact inducedFreePairClass_congr
      (by simpa only [compl_compl] using complPawGraphIso.compl)
      (by simpa only [compl_compl] using (complStarGraphIso 4).compl)
  rw [heq, isFeasible_complClass_iff]
  exact isFeasible_inducedFreePairClass_p3k1_k4k1

/-- For every `r ≥ 4`, $\mathcal{F}(\mathrm{Paw}, K_{1,r})$ is feasible. -/
theorem isFeasible_inducedFreePairClass_paw_star {r : ℕ} (hr : 4 ≤ r) :
    IsFeasible
      (inducedFreePairClass SimpleGraph.pawGraph (SimpleGraph.starGraph (0 : Fin (r + 1)))) := by
  have hsub : (SimpleGraph.starGraph (0 : Fin 5)) ⊴ SimpleGraph.starGraph (0 : Fin (r + 1)) := by
    refine ⟨⟨⟨Fin.castLE (by omega), Fin.castLE_injective (by omega)⟩, fun {a b} ↦ ?_⟩⟩
    simp only [Function.Embedding.coeFn_mk, starGraph_adj, ne_eq, Fin.ext_iff, Fin.val_castLE,
      Fin.val_zero]
  refine isFeasible_inducedFreePairClass_paw_starFour.mono ?_
  intro V G ⟨hpaw, hstar4⟩
  exact ⟨hpaw, hstar4.mono_right hsub⟩

end PawK14Feasible

end Papers.arxiv_2311_01082
