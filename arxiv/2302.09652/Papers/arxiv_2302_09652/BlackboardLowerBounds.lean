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
public import Papers.arxiv_2302_09652.WeightedSpanners

import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Blackboard Communication Lower Bounds for Graph Spanners (`sec:spanner`, `adx:+2`)

This module formalizes Section 5 and Appendix B.2 (`main.tex:415–465`, `868–908`) of Chun Jiang Zhu
(`arXiv:2302.09652`):

1. **General combinatorial rectangle and fooling-set lower bounds for blackboard protocols**:
   * `lemma_lb` & `lemma_lb_bundles` (`lemma:lb`, `main.tex:436`): `Ω(s + m log s)` bits in the
     blackboard model with duplication for any graph `F` with `m` critical edges (or `P` pairwise
     edge-disjoint critical bundles).
   * `lemma_lb_non` & `lemma_lb_non_bundles` (`lemma:lb-non`, `main.tex:891`): `Ω(s + m)` bits in
     the blackboard model without duplication (holding for arbitrary two-sided-error randomized
     protocols).
2. **Multiplicative `(2k - 1)`-spanner lower bounds (`thm:spanner-lb`, `thm:spanner-lb-non`)**:
   * `thm_spanner_lb` (`main.tex:428`): `Ω(s + n^{1 + 1/k} log s)` conditional on
     `ErdosGirthConjecture k` (plus unconditional corollaries for `k = 1, 2`).
   * `thm_spanner_lb_non` (`main.tex:454`): `Ω(s + n^{1 + 1/k} max(1, s^{-1/2 - 1/(2k)} log s))`
     via the `q = ⌈√s⌉`-cloud vertex-blowup black-box reduction (`main.tex:460–465`).
3. **Projective-plane Levi graph `PG(2, p)` (`lemma:+2`, `main.tex:882`) and `+2`/`3`-spanner
   lower bounds (`thm:+2l`, `thm:+2l-non`, `main.tex:868, 899`)**:
   * `lemma_plus2`: for every `n ≥ 14`, there is an `n`-vertex bipartite graph of girth `≥ 6`
     with `≥ n^(3/2) / 64` edges (constructed explicitly from `PG(2, p)` via Bertrand's postulate).
   * `thm_plus2_lower`: `Ω(s + n^{3/2} log s)` in the duplication blackboard model.
   * `thm_plus2_lower_non`: `Ω(s + n^{3/2})` in the non-duplication blackboard model.
4. **Formalization note witness (`main.tex:908`)**:
   * `no_proper_plus_k_spanner_edge_bound`: any `n`-vertex graph having no proper `+k`-spanner
     must have `egirth ≥ k + 3`, hence at most `mooreEdgeCap n ((k + 2) / 2)` edges (`O(n^{5/4})`
     for `k ≥ 6`), explaining why `+k`-spanner `n^{4/3 - o(1)}` lower bounds use critical bundles
     (formalized in `AbboudBodwin.lean`) rather than single-edge critical graphs.

## Main results

* `Papers.arxiv_2302_09652.lemma_lb_bundles`
* `Papers.arxiv_2302_09652.lemma_lb`
* `Papers.arxiv_2302_09652.lemma_lb_non_bundles`
* `Papers.arxiv_2302_09652.lemma_lb_non`
* `Papers.arxiv_2302_09652.thm_spanner_lb`
* `Papers.arxiv_2302_09652.thm_spanner_lb_non`
* `Papers.arxiv_2302_09652.lemma_plus2`
* `Papers.arxiv_2302_09652.thm_plus2_lower`
* `Papers.arxiv_2302_09652.thm_plus2_lower_non`
* `Papers.arxiv_2302_09652.no_proper_plus_k_spanner_edge_bound`
-/

public section

namespace Papers.arxiv_2302_09652

open Finset SimpleGraph
open scoped BigOperators

/-! ### 1. Combinatorial Rectangles, Leaf Counting, and General Blackboard Lower Bounds -/

section RectangleMachinery

/-- Number of leaves of a blackboard protocol tree. -/
def BlackboardProtocol.numLeaves {s : ℕ} {X : Fin s → Type*} {Z : Type*} :
    BlackboardProtocol s X Z → ℕ
  | .output _ => 1
  | .speak _ _ p₀ p₁ => p₀.numLeaves + p₁.numLeaves

theorem BlackboardProtocol.numLeaves_pos {s : ℕ} {X : Fin s → Type*} {Z : Type*} :
    ∀ p : BlackboardProtocol s X Z, 0 < p.numLeaves
  | .output _ => Nat.zero_lt_one
  | .speak _ _ p₀ _ => Nat.add_pos_left (numLeaves_pos p₀) _

/-- A depth-`d` binary protocol tree has at most `2 ^ d` leaves. -/
theorem BlackboardProtocol.numLeaves_le_two_pow_depth {s : ℕ} {X : Fin s → Type*} {Z : Type*} :
    ∀ p : BlackboardProtocol s X Z, p.numLeaves ≤ 2 ^ p.depth
  | .output _ => by simp [numLeaves, depth]
  | .speak _ _ p₀ p₁ => by
      simp only [numLeaves, depth, pow_succ]
      have h0 : p₀.numLeaves ≤ 2 ^ max p₀.depth p₁.depth :=
        (numLeaves_le_two_pow_depth p₀).trans (Nat.pow_le_pow_right (by omega) (le_max_left _ _))
      have h1 : p₁.numLeaves ≤ 2 ^ max p₀.depth p₁.depth :=
        (numLeaves_le_two_pow_depth p₁).trans (Nat.pow_le_pow_right (by omega) (le_max_right _ _))
      omega

/-- Leaf index reached by a blackboard protocol on input `x`. -/
def BlackboardProtocol.leafIdx {s : ℕ} {X : Fin s → Type*} {Z : Type*} :
    (p : BlackboardProtocol s X Z) → (∀ i, X i) → Fin p.numLeaves
  | .output _, _ => ⟨0, Nat.zero_lt_one⟩
  | .speak i f p₀ p₁, x =>
      if f (x i) then Fin.natAdd p₀.numLeaves (p₁.leafIdx x)
      else Fin.castAdd p₁.numLeaves (p₀.leafIdx x)

/-- **Combinatorial rectangle property of blackboard protocols**: if `x` and `y` reach the same leaf
of `p` and every coordinate of `z` agrees with either `x` or `y`, then `z` reaches the same leaf
and produces the same output `p.run z = p.run x`. -/
theorem BlackboardProtocol.leafIdx_eq_imp_hybrid {s : ℕ} {X : Fin s → Type*} {Z : Type*} :
    ∀ (p : BlackboardProtocol s X Z) {x y z : ∀ i, X i},
      p.leafIdx x = p.leafIdx y → (∀ i, z i = x i ∨ z i = y i) →
      p.leafIdx z = p.leafIdx x ∧ p.run z = p.run x
  | .output _, _, _, _, _, _ => ⟨rfl, rfl⟩
  | .speak i f p₀ p₁, x, y, z, heq, hz => by
      simp only [leafIdx, run] at heq ⊢
      cases hx : f (x i) <;> cases hy : f (y i)
      · simp only [hx, hy, Bool.false_eq_true, ↓reduceIte] at heq
        have heq' : p₀.leafIdx x = p₀.leafIdx y :=
          Fin.ext (by have := congrArg Fin.val heq; simpa using this)
        have hfz : f (z i) = false := by rcases hz i with h | h <;> rw [h] <;> assumption
        simp only [hfz, Bool.false_eq_true, ↓reduceIte]
        have ih := leafIdx_eq_imp_hybrid p₀ heq' hz
        exact ⟨congrArg (Fin.castAdd p₁.numLeaves) ih.1, ih.2⟩
      · simp only [hx, hy, Bool.false_eq_true, ↓reduceIte] at heq
        have hval := congrArg Fin.val heq
        simp only [Fin.val_castAdd, Fin.val_natAdd] at hval
        exact absurd hval (by have := (p₀.leafIdx x).2; omega)
      · simp only [hx, hy, Bool.false_eq_true, ↓reduceIte] at heq
        have hval := congrArg Fin.val heq
        simp only [Fin.val_natAdd, Fin.val_castAdd] at hval
        exact absurd hval (by have := (p₀.leafIdx y).2; omega)
      · simp only [hx, hy, ↓reduceIte] at heq
        have heq' : p₁.leafIdx x = p₁.leafIdx y :=
          Fin.ext (by have := congrArg Fin.val heq; simp only [Fin.val_natAdd] at this; omega)
        have hfz : f (z i) = true := by rcases hz i with h | h <;> rw [h] <;> assumption
        simp only [hfz, ↓reduceIte]
        have ih := leafIdx_eq_imp_hybrid p₁ heq' hz
        exact ⟨congrArg (Fin.natAdd p₀.numLeaves) ih.1, ih.2⟩

/-- Same leaf implies same output. -/
theorem BlackboardProtocol.run_eq_of_leafIdx_eq {s : ℕ} {X : Fin s → Type*} {Z : Type*}
    (p : BlackboardProtocol s X Z) {x y : ∀ i, X i} (h : p.leafIdx x = p.leafIdx y) :
    p.run x = p.run y :=
  ((p.leafIdx_eq_imp_hybrid h (fun _ ↦ Or.inr rfl)).2).symm

/-- **Yao's minimax leaf-counting lower bound**: if on a finite family `S` of inputs, no two
distinct `x, y ∈ S` can both satisfy `Q` while landing in the same leaf of `P.proto r`, and `P`
succeeds on every `x ∈ S` with probability at least `q`, then `q * |S| ≤ 2 ^ P.cost`. -/
theorem randomized_bb_two_pow_cost_ge {s : ℕ} {X : Fin s → Type*} {Z : Type*}
    (P : RandomizedBlackboardProtocol s X Z) (Q : (∀ i, X i) → Z → Prop)
    (S : Finset (∀ i, X i)) {q : ℝ} (hsucc : ∀ x ∈ S, q ≤ P.probSatisfies x (Q x))
    (hfool : ∀ (r : Fin P.numCoins), ∀ x ∈ S, ∀ y ∈ S,
      Q x ((P.proto r).run x) → Q y ((P.proto r).run y) →
      (P.proto r).leafIdx x = (P.proto r).leafIdx y → x = y) :
    q * (S.card : ℝ) ≤ (2 : ℝ) ^ P.cost := by
  classical
  have hcard_r : ∀ r : Fin P.numCoins,
      ((S.filter fun x ↦ Q x ((P.proto r).run x)).card : ℝ) ≤ (2 : ℝ) ^ P.cost := by
    intro r
    have hinj : Set.InjOn (P.proto r).leafIdx ↑(S.filter fun x ↦ Q x ((P.proto r).run x)) := by
      intro x hx y hy hleaf
      rw [Finset.mem_coe, Finset.mem_filter] at hx hy
      exact hfool r x hx.1 y hy.1 hx.2 hy.2 hleaf
    have hle1 : (S.filter fun x ↦ Q x ((P.proto r).run x)).card ≤ (P.proto r).numLeaves := by
      calc (S.filter fun x ↦ Q x ((P.proto r).run x)).card
          = ((S.filter fun x ↦ Q x ((P.proto r).run x)).image (P.proto r).leafIdx).card :=
            (Finset.card_image_of_injOn hinj).symm
        _ ≤ (Finset.univ : Finset (Fin (P.proto r).numLeaves)).card :=
            Finset.card_le_univ _
        _ = (P.proto r).numLeaves := by simp
    have hle2 : (P.proto r).numLeaves ≤ 2 ^ P.cost :=
      ((P.proto r).numLeaves_le_two_pow_depth).trans
        (Nat.pow_le_pow_right (by omega) (P.depth_le_cost r))
    exact_mod_cast hle1.trans hle2
  have hsum_dist : ∑ r : Fin P.numCoins, (P.dist r).toReal = 1 := by
    have h1 : (∑ r : Fin P.numCoins, P.dist r) = 1 := by
      have hts := P.dist.tsum_coe
      rwa [tsum_eq_sum (s := Finset.univ) fun r hr ↦ absurd (Finset.mem_univ r) hr] at hts
    rw [← ENNReal.toReal_sum fun r _ ↦ P.dist.apply_ne_top r, h1, ENNReal.toReal_one]
  calc q * (S.card : ℝ)
      = ∑ _x ∈ S, q := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ x ∈ S, P.probSatisfies x (Q x) := Finset.sum_le_sum hsucc
    _ = ∑ x ∈ S, ∑ r : Fin P.numCoins,
          if Q x ((P.proto r).run x) then (P.dist r).toReal else 0 := by
        refine Finset.sum_congr rfl fun x _ ↦ P.probSatisfies_eq_sum x (Q x)
    _ = ∑ r : Fin P.numCoins,
          (P.dist r).toReal * ((S.filter fun x ↦ Q x ((P.proto r).run x)).card : ℝ) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ r : Fin P.numCoins, (P.dist r).toReal * (2 : ℝ) ^ P.cost :=
        Finset.sum_le_sum fun r _ ↦ mul_le_mul_of_nonneg_left (hcard_r r) ENNReal.toReal_nonneg
    _ = (∑ r : Fin P.numCoins, (P.dist r).toReal) * (2 : ℝ) ^ P.cost := (Finset.sum_mul ..).symm
    _ = (2 : ℝ) ^ P.cost := by rw [hsum_dist, one_mul]

/-- **Silent-site `Ω(s)` lower bound** for ANY randomized blackboard protocol (working in both the
duplication and non-duplication models, with no subgraph-soundness assumption on failing coins):
if `G₀` is any nonempty graph (e.g. a single edge) such that `Q ⊥ H` and `Q G₀ H` are mutually
exclusive, and `P` succeeds on every single-site instance `⊥` and `single(j, G₀)` with probability
at least `q > 1 / 2`, then `(2 * q - 1) * s ≤ P.cost`. -/
theorem randomized_bb_cost_ge_sites {n s : ℕ} (hs : 0 < s)
    (P : RandomizedBlackboardProtocol s (fun _ ↦ SimpleGraph (Fin n)) (SimpleGraph (Fin n)))
    (Q : SimpleGraph (Fin n) → SimpleGraph (Fin n) → Prop)
    (G₀ : SimpleGraph (Fin n)) (hdisj : ∀ H, ¬ (Q ⊥ H ∧ Q G₀ H)) {q : ℝ}
    (hsucc_bot : q ≤ P.probSatisfies (fun _ ↦ ⊥) (Q ⊥))
    (hsucc_single : ∀ j : Fin s,
      q ≤ P.probSatisfies (fun i ↦ if i = j then G₀ else ⊥) (Q G₀)) :
    (2 * q - 1) * (s : ℝ) ≤ (P.cost : ℝ) := by
  classical
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs
  have hsum_dist : ∑ r : Fin P.numCoins, (P.dist r).toReal = 1 := by
    have h1 : (∑ r : Fin P.numCoins, P.dist r) = 1 := by
      have hts := P.dist.tsum_coe
      rwa [tsum_eq_sum (s := Finset.univ) fun r hr ↦ absurd (Finset.mem_univ r) hr] at hts
    rw [← ENNReal.toReal_sum fun r _ ↦ P.dist.apply_ne_top r, h1, ENNReal.toReal_one]
  let Dbot : DistributedGraph s (Fin n) := fun _ ↦ ⊥
  let Dsing : Fin s → DistributedGraph s (Fin n) := fun j i ↦ if i = j then G₀ else ⊥
  have hper_r : ∀ r : Fin P.numCoins,
      (if Q ⊥ ((P.proto r).run Dbot) then (s : ℝ) else 0) +
        ∑ j : Fin s, (if Q G₀ ((P.proto r).run (Dsing j)) then (1 : ℝ) else 0) ≤
        (s : ℝ) + (P.cost : ℝ) := by
    intro r
    by_cases hbot : Q ⊥ ((P.proto r).run Dbot)
    · simp only [hbot, ↓reduceIte]
      have hsub : (Finset.univ.filter fun j : Fin s ↦ Q G₀ ((P.proto r).run (Dsing j))) ⊆
          (P.proto r).speakers Dbot := by
        intro j hj
        have hqj : Q G₀ ((P.proto r).run (Dsing j)) := (Finset.mem_filter.mp hj).2
        by_contra hnot_sp
        have heq_sp : ∀ i ∈ (P.proto r).speakers Dbot, Dsing j i = Dbot i := fun i hi ↦ by
          have hij : i ≠ j := fun h ↦ by subst h; exact hnot_sp hi
          simp [Dsing, Dbot, hij]
        have hrun_eq : (P.proto r).run (Dsing j) = (P.proto r).run Dbot :=
          (P.proto r).run_eq_of_eq_on_speakers heq_sp
        rw [hrun_eq] at hqj
        exact hdisj _ ⟨hbot, hqj⟩
      have hcard_le :
          ((Finset.univ.filter fun j : Fin s ↦ Q G₀ ((P.proto r).run (Dsing j))).card : ℝ) ≤
            (P.cost : ℝ) := by
        have h1 : (Finset.univ.filter fun j : Fin s ↦ Q G₀ ((P.proto r).run (Dsing j))).card ≤
            ((P.proto r).speakers Dbot).card := Finset.card_le_card hsub
        have h2 := ((P.proto r).speakers_card_le_depth Dbot).trans (P.depth_le_cost r)
        exact_mod_cast h1.trans h2
      have hsum_eq : (∑ j : Fin s, if Q G₀ ((P.proto r).run (Dsing j)) then (1 : ℝ) else 0) =
          ((Finset.univ.filter fun j : Fin s ↦ Q G₀ ((P.proto r).run (Dsing j))).card : ℝ) := by
        rw [← Finset.sum_filter]; simp
      rw [hsum_eq]; linarith
    · simp only [hbot, ↓reduceIte, zero_add]
      have hle : (∑ j : Fin s, if Q G₀ ((P.proto r).run (Dsing j)) then (1 : ℝ) else 0) ≤
          ∑ _j : Fin s, (1 : ℝ) := Finset.sum_le_sum fun j _ ↦ by split_ifs <;> norm_num
      have hcard : ∑ _j : Fin s, (1 : ℝ) = (s : ℝ) := by simp
      linarith [Nat.cast_nonneg (α := ℝ) P.cost]
  have hcomb : (2 * q) * (s : ℝ) ≤ (s : ℝ) + (P.cost : ℝ) := by
    calc (2 * q) * (s : ℝ)
        = (s : ℝ) * q + ∑ _j : Fin s, q := by simp; ring
      _ ≤ (s : ℝ) * P.probSatisfies Dbot (Q ⊥) + ∑ j : Fin s, P.probSatisfies (Dsing j) (Q G₀) :=
          add_le_add (mul_le_mul_of_nonneg_left hsucc_bot hs_pos.le)
            (Finset.sum_le_sum fun j _ ↦ hsucc_single j)
      _ = ∑ r : Fin P.numCoins, (P.dist r).toReal *
            ((if Q ⊥ ((P.proto r).run Dbot) then (s : ℝ) else 0) +
              ∑ j : Fin s, (if Q G₀ ((P.proto r).run (Dsing j)) then (1 : ℝ) else 0)) := by
          rw [P.probSatisfies_eq_sum Dbot (Q ⊥), Finset.mul_sum]
          simp_rw [P.probSatisfies_eq_sum _ (Q G₀)]
          rw [Finset.sum_comm, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [mul_add, Finset.mul_sum]
          congr 1
          · split_ifs <;> ring
          · refine Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> ring
      _ ≤ ∑ r : Fin P.numCoins, (P.dist r).toReal * ((s : ℝ) + (P.cost : ℝ)) :=
          Finset.sum_le_sum fun r _ ↦ mul_le_mul_of_nonneg_left (hper_r r) ENNReal.toReal_nonneg
      _ = (∑ r : Fin P.numCoins, (P.dist r).toReal) * ((s : ℝ) + (P.cost : ℝ)) :=
          (Finset.sum_mul ..).symm
      _ = (s : ℝ) + (P.cost : ℝ) := by rw [hsum_dist, one_mul]
  linarith

/-- Helper: union of a subset of edge-disjoint bundles `B : Fin m → SimpleGraph (Fin n)`. -/
def bundleUnion {n m : ℕ} (B : Fin m → SimpleGraph (Fin n)) (sel : Fin m → Prop) :
    SimpleGraph (Fin n) :=
  ⨆ e : {e : Fin m // sel e}, B e.1

theorem bundleUnion_adj {n m : ℕ} (B : Fin m → SimpleGraph (Fin n)) (sel : Fin m → Prop)
    (u v : Fin n) :
    (bundleUnion B sel).Adj u v ↔ ∃ e : Fin m, sel e ∧ (B e).Adj u v := by
  simp only [bundleUnion, SimpleGraph.iSup_adj, Subtype.exists, exists_prop]

/-- The union of a single-site distributed graph equals that site's graph. -/
theorem unionGraph_single_site {n s : ℕ} (j : Fin s) (G : SimpleGraph (Fin n)) :
    DistributedGraph.unionGraph (fun i : Fin s ↦ if i = j then G else ⊥) = G := by
  ext a b
  simp only [DistributedGraph.unionGraph_adj]
  constructor
  · rintro ⟨i, hi⟩
    by_cases h : i = j
    · subst h; simpa only [↓reduceIte] using hi
    · simp only [h, ↓reduceIte] at hi; exact False.elim hi
  · intro h; exact ⟨j, by simpa only [↓reduceIte] using h⟩

/-- **Lemma 3 (`lemma:lb`, bundle version, `main.tex:436`)**:
suppose `B_0, …, B_{m-1}` are `m` pairwise edge-disjoint nonempty subgraphs (bundles) of an
`n`-vertex graph `F = ⨆ e, B e` such that EVERY valid `Q`-spanner `H` of `F` must contain at
least one edge from every bundle `B e` (in particular, no subgraph missing a whole bundle `B e`
satisfies `Q F`). Then for every `s ≥ 2` and every subgraph-outputting randomized blackboard
protocol `P` (`∀ r D, (P.proto r).run D ≤ D.unionGraph`) succeeding with probability `≥ 2 / 3` on
all distributed graphs with duplication:
1. `(2 / 3) * (s : ℝ) ^ m ≤ (2 : ℝ) ^ P.cost` (i.e. `P.cost ≥ m * log₂ s - 1`), and
2. if `m ≥ 1` and `Q` separates `⊥` from `B 0`, `(1 / 3) * s ≤ P.cost`.
Thus `P.cost = Ω(s + m * log s)`. -/
theorem lemma_lb_bundles {n s m : ℕ} (hs : 2 ≤ s)
    (B : Fin m → SimpleGraph (Fin n))
    (hB_disj : ∀ e₁ e₂ : Fin m, e₁ ≠ e₂ → Disjoint (B e₁) (B e₂))
    (Q : SimpleGraph (Fin n) → SimpleGraph (Fin n) → Prop)
    (hcrit : ∀ H : SimpleGraph (Fin n), Q (⨆ e : Fin m, B e) H →
      ∀ e : Fin m, ∃ u v : Fin n, (B e).Adj u v ∧ H.Adj u v)
    (P : RandomizedBlackboardProtocol s (fun _ ↦ SimpleGraph (Fin n)) (SimpleGraph (Fin n)))
    (hsub : ∀ (r : Fin P.numCoins) (D : DistributedGraph s (Fin n)),
      (P.proto r).run D ≤ D.unionGraph)
    (hsucc : ∀ D : DistributedGraph s (Fin n),
      (2 / 3 : ℝ) ≤ P.probSatisfies D (Q D.unionGraph)) :
    (2 / 3 : ℝ) * (s : ℝ) ^ m ≤ (2 : ℝ) ^ P.cost ∧
      (∀ (hm : 0 < m), (∀ H, ¬ (Q ⊥ H ∧ Q (B ⟨0, hm⟩) H)) →
        (1 / 3 : ℝ) * (s : ℝ) ≤ (P.cost : ℝ)) := by
  classical
  have hB_nonempty : ∀ e : Fin m, ∃ u v : Fin n, (B e).Adj u v := by
    intro e
    -- Every `D` has some coin `r` succeeding; apply to the constant-`F` instance.
    let D0 : DistributedGraph s (Fin n) := fun _ ↦ ⨆ e' : Fin m, B e'
    have hD0_u : D0.unionGraph = ⨆ e' : Fin m, B e' := by
      ext u v; simp [D0, DistributedGraph.unionGraph_adj,
        show Nonempty (Fin s) from ⟨⟨0, by omega⟩⟩]
    have hp := hsucc D0
    rw [hD0_u, P.probSatisfies_eq_sum] at hp
    have hex : ∃ r : Fin P.numCoins, Q (⨆ e' : Fin m, B e') ((P.proto r).run D0) := by
      by_contra hnot; push Not at hnot
      have h0 : (∑ r : Fin P.numCoins,
          if Q (⨆ e' : Fin m, B e') ((P.proto r).run D0) then (P.dist r).toReal else 0) = 0 :=
        Finset.sum_eq_zero fun r _ ↦ by simp [hnot r]
      linarith
    obtain ⟨r, hr⟩ := hex
    obtain ⟨u, v, huv, _⟩ := hcrit _ hr e
    exact ⟨u, v, huv⟩
  -- Construct the `s^m` distributed instances `instOf f` placing bundle `B e` ONLY at site `f e`.
  let instOf : (Fin m → Fin s) → DistributedGraph s (Fin n) :=
    fun f j ↦ bundleUnion B (fun e ↦ f e = j)
  have hinst_union : ∀ f : Fin m → Fin s, (instOf f).unionGraph = ⨆ e : Fin m, B e := by
    intro f; ext u v
    simp only [DistributedGraph.unionGraph_adj, instOf, bundleUnion_adj, SimpleGraph.iSup_adj]
    constructor
    · rintro ⟨_, e, _, he⟩; exact ⟨e, he⟩
    · rintro ⟨e, he⟩; exact ⟨f e, e, rfl, he⟩
  have hinst_inj : Function.Injective instOf := by
    intro f g hfg
    funext e
    obtain ⟨u, v, huv⟩ := hB_nonempty e
    have hf : (instOf f (f e)).Adj u v := (bundleUnion_adj B _ u v).mpr ⟨e, rfl, huv⟩
    rw [hfg] at hf
    obtain ⟨e', he'_eq, he'_adj⟩ := (bundleUnion_adj B _ u v).mp hf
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
  constructor
  · have hbound := randomized_bb_two_pow_cost_ge P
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
        -- Hybrid `z`: replace site `f e₀` with `instOf g (f e₀)`, keep `instOf f j` elsewhere.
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
        · simp only [hjf, ↓reduceIte, instOf, bundleUnion_adj] at hj
          obtain ⟨e', he'_eq, he'_adj⟩ := hj
          have heq : e' = e₀ := by
            by_contra hne'
            have hbot : (B e' ⊓ B e₀).Adj u v := ⟨he'_adj, huvB⟩
            rw [disjoint_iff.mp (hB_disj e' e₀ hne')] at hbot
            exact hbot
          rw [heq] at he'_eq
          exact he₀ he'_eq.symm
        · simp only [hjf, ↓reduceIte, instOf, bundleUnion_adj] at hj
          obtain ⟨e', he'_eq, he'_adj⟩ := hj
          have heq : e' = e₀ := by
            by_contra hne'
            have hbot : (B e' ⊓ B e₀).Adj u v := ⟨he'_adj, huvB⟩
            rw [disjoint_iff.mp (hB_disj e' e₀ hne')] at hbot
            exact hbot
          rw [heq] at he'_eq
          exact hjf he'_eq.symm)
    rw [hS_card] at hbound
    simpa only [Nat.cast_pow] using hbound
  · intro hm hdisj
    have h1 := randomized_bb_cost_ge_sites (by omega : 0 < s) P Q (B ⟨0, hm⟩) hdisj (q := 2 / 3)
      (by
        have hu : DistributedGraph.unionGraph (fun _ : Fin s ↦ (⊥ : SimpleGraph (Fin n))) = ⊥ := by
          ext u v; simp [DistributedGraph.unionGraph_adj]
        simpa [hu] using hsucc (fun _ ↦ ⊥))
      (fun j ↦ by
        have hu := unionGraph_single_site j (B ⟨0, hm⟩)
        simpa [hu] using hsucc (fun i ↦ if i = j then B ⟨0, hm⟩ else ⊥))
    linarith

/-- **Lemma 3 (`lemma:lb`, single-edge version, `main.tex:436`)**:
if `F` is an `n`-vertex graph such that `F` is the only valid `Q`-spanner of itself
(`∀ H, Q F H → H = F`), then for every `s ≥ 2` and every subgraph-outputting randomized
blackboard protocol `P` succeeding with probability `≥ 2 / 3` on all distributed graphs with
duplication, `(2 / 3) * s ^ |E(F)| ≤ 2 ^ P.cost` (so `P.cost ≥ |E(F)| * log₂ s - 1`), and when
`|E(F)| ≥ 1` and `Q` separates `⊥` from a single edge, `(1 / 3) * s ≤ P.cost`. -/
theorem lemma_lb {n s : ℕ} (hs : 2 ≤ s) (F : SimpleGraph (Fin n)) [Fintype F.edgeSet]
    (Q : SimpleGraph (Fin n) → SimpleGraph (Fin n) → Prop)
    (huniq : ∀ H : SimpleGraph (Fin n), Q F H → H = F)
    (P : RandomizedBlackboardProtocol s (fun _ ↦ SimpleGraph (Fin n)) (SimpleGraph (Fin n)))
    (hsub : ∀ (r : Fin P.numCoins) (D : DistributedGraph s (Fin n)),
      (P.proto r).run D ≤ D.unionGraph)
    (hsucc : ∀ D : DistributedGraph s (Fin n),
      (2 / 3 : ℝ) ≤ P.probSatisfies D (Q D.unionGraph)) :
    (2 / 3 : ℝ) * (s : ℝ) ^ F.edgeFinset.card ≤ (2 : ℝ) ^ P.cost ∧
      (∀ u v : Fin n, F.Adj u v →
        (∀ H, ¬ (Q ⊥ H ∧ Q (SimpleGraph.fromEdgeSet {s(u, v)}) H)) →
        (1 / 3 : ℝ) * (s : ℝ) ≤ (P.cost : ℝ)) := by
  classical
  let eEquiv : Fin F.edgeFinset.card ≃ {e : Sym2 (Fin n) // e ∈ F.edgeFinset} :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe F.edgeFinset)).symm
  let B : Fin F.edgeFinset.card → SimpleGraph (Fin n) :=
    fun idx ↦ SimpleGraph.fromEdgeSet {(eEquiv idx).1}
  have hB_adj : ∀ idx (a b : Fin n),
      (B idx).Adj a b ↔ s(a, b) = (eEquiv idx).1 := fun idx a b ↦ by
    simp only [B, SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff, and_iff_left_iff_imp]
    intro heq
    have hmem : s(a, b) ∈ F.edgeSet := by
      rw [heq]; exact SimpleGraph.mem_edgeFinset.mp (eEquiv idx).2
    exact F.ne_of_adj hmem
  have hB_disj : ∀ i j : Fin F.edgeFinset.card, i ≠ j → Disjoint (B i) (B j) := by
    intro i j hij
    rw [disjoint_iff]; ext a b
    simp only [SimpleGraph.inf_adj, SimpleGraph.bot_adj, iff_false, not_and, hB_adj]
    intro h1 h2
    exact hij (eEquiv.injective (Subtype.ext (h1.symm.trans h2)))
  have hsup_eq : (⨆ idx : Fin F.edgeFinset.card, B idx) = F := by
    ext a b
    simp only [SimpleGraph.iSup_adj, hB_adj]
    constructor
    · rintro ⟨idx, heq⟩
      have hmem : s(a, b) ∈ F.edgeSet := by
        rw [heq]; exact SimpleGraph.mem_edgeFinset.mp (eEquiv idx).2
      exact hmem
    · intro hab
      have hmem : s(a, b) ∈ F.edgeFinset := SimpleGraph.mem_edgeFinset.mpr hab
      exact ⟨eEquiv.symm ⟨s(a, b), hmem⟩, by simp⟩
  have hcrit : ∀ H : SimpleGraph (Fin n), Q (⨆ idx : Fin F.edgeFinset.card, B idx) H →
      ∀ idx : Fin F.edgeFinset.card, ∃ a b : Fin n, (B idx).Adj a b ∧ H.Adj a b := by
    intro H hQH idx
    rw [hsup_eq] at hQH
    have hHF : H = F := huniq H hQH
    have hmem : (eEquiv idx).1 ∈ F.edgeSet := SimpleGraph.mem_edgeFinset.mp (eEquiv idx).2
    obtain ⟨a, b, hab_eq⟩ : ∃ a b : Fin n, s(a, b) = (eEquiv idx).1 := by
      induction h : (eEquiv idx).1 using Sym2.ind with
      | _ x y => exact ⟨x, y, rfl⟩
    refine ⟨a, b, (hB_adj idx a b).mpr hab_eq, ?_⟩
    rw [hHF]
    rwa [← hab_eq] at hmem
  refine ⟨(lemma_lb_bundles hs B hB_disj Q hcrit P hsub hsucc).1, fun u v huv hdisj ↦ ?_⟩
  have h1 := randomized_bb_cost_ge_sites (by omega : 0 < s) P Q (SimpleGraph.fromEdgeSet {s(u, v)})
    hdisj (q := 2 / 3)
    (by
      have hu : DistributedGraph.unionGraph (fun _ : Fin s ↦ (⊥ : SimpleGraph (Fin n))) = ⊥ := by
        ext a b; simp [DistributedGraph.unionGraph_adj]
      simpa [hu] using hsucc (fun _ ↦ ⊥))
    (fun j ↦ by
      have hu := unionGraph_single_site j (SimpleGraph.fromEdgeSet {s(u, v)})
      simpa [hu] using hsucc (fun i ↦ if i = j then SimpleGraph.fromEdgeSet {s(u, v)} else ⊥))
  linarith

/-- **Lemma 6 (`lemma:lb-non`, bundle version, `main.tex:891`)**:
suppose `B_0, …, B_{m-1}` are `m` pairwise edge-disjoint nonempty subgraphs of `Fin n` such that
for EVERY subset `mask : Fin m → Bool`, every valid `Q`-spanner `H` of
`G_mask := bundleUnion B (fun e ↦ mask e = true)` satisfies:
`(∃ u v, (B e).Adj u v ∧ H.Adj u v) ↔ mask e = true` (i.e. `H` contains at least one edge from
every present bundle and zero edges from every absent bundle).
Then for EVERY randomized blackboard protocol `P` (with arbitrary two-sided error — zero subgraph
assumption on failing coins!) succeeding with probability `≥ 2 / 3` on every non-duplication
instance:
1. `(2 / 3) * 2 ^ m ≤ 2 ^ P.cost` (so `P.cost ≥ m - 1`), and
2. `(1 / 3) * s ≤ P.cost` whenever `m ≥ 1` and `Q` separates `⊥` from `B 0`. -/
theorem lemma_lb_non_bundles {n s m : ℕ} (hs : 0 < s)
    (B : Fin m → SimpleGraph (Fin n))
    (hB_disj : ∀ e₁ e₂ : Fin m, e₁ ≠ e₂ → Disjoint (B e₁) (B e₂))
    (Q : SimpleGraph (Fin n) → SimpleGraph (Fin n) → Prop)
    (hcrit : ∀ (mask : Fin m → Bool) (H : SimpleGraph (Fin n)),
      Q (bundleUnion B (fun e ↦ mask e = true)) H →
      ∀ e : Fin m, (∃ u v : Fin n, (B e).Adj u v ∧ H.Adj u v) ↔ mask e = true)
    (P : RandomizedBlackboardProtocol s (fun _ ↦ SimpleGraph (Fin n)) (SimpleGraph (Fin n)))
    (hsucc : ∀ D : DistributedGraph s (Fin n), D.IsNonDuplication →
      (2 / 3 : ℝ) ≤ P.probSatisfies D (Q D.unionGraph)) :
    (2 / 3 : ℝ) * (2 : ℝ) ^ m ≤ (2 : ℝ) ^ P.cost ∧
      (∀ (hm : 0 < m), (∀ H, ¬ (Q ⊥ H ∧ Q (B ⟨0, hm⟩) H)) →
        (1 / 3 : ℝ) * (s : ℝ) ≤ (P.cost : ℝ)) := by
  classical
  -- Place `G_mask` entirely at site `0` and `⊥` at all other sites (trivially non-duplicating!).
  let instOf : (Fin m → Bool) → DistributedGraph s (Fin n) :=
    fun mask j ↦ if j = ⟨0, hs⟩ then bundleUnion B (fun e ↦ mask e = true) else ⊥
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
  have hinst_union : ∀ mask, (instOf mask).unionGraph = bundleUnion B (fun e ↦ mask e = true) :=
    fun mask ↦ unionGraph_single_site ⟨0, hs⟩ (bundleUnion B (fun e ↦ mask e = true))
  have hB_nonempty : ∀ e : Fin m, ∃ u v : Fin n, (B e).Adj u v := by
    intro e
    let mask1 : Fin m → Bool := fun _ ↦ true
    have hp := hsucc (instOf mask1) (hinst_nondup mask1)
    rw [hinst_union mask1, P.probSatisfies_eq_sum] at hp
    have hex : ∃ r : Fin P.numCoins,
        Q (bundleUnion B (fun e' ↦ mask1 e' = true)) ((P.proto r).run (instOf mask1)) := by
      by_contra hnot; push Not at hnot
      have h0 : (∑ r : Fin P.numCoins,
          if Q (bundleUnion B (fun e' ↦ mask1 e' = true)) ((P.proto r).run (instOf mask1))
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
      have h1 : (bundleUnion B (fun e' ↦ m₁ e' = true)).Adj u v ↔ m₁ e = true := by
        rw [bundleUnion_adj]
        constructor
        · rintro ⟨e', hm', he'⟩
          have : e' = e := by
            by_contra hne
            have hbot : (B e' ⊓ B e).Adj u v := ⟨he', huv⟩
            rw [disjoint_iff.mp (hB_disj e' e hne)] at hbot; exact hbot
          rwa [← this]
        · intro hm; exact ⟨e, hm, huv⟩
      have h2 : (bundleUnion B (fun e' ↦ m₂ e' = true)).Adj u v ↔ m₂ e = true := by
        rw [bundleUnion_adj]
        constructor
        · rintro ⟨e', hm', he'⟩
          have : e' = e := by
            by_contra hne
            have hbot : (B e' ⊓ B e).Adj u v := ⟨he', huv⟩
            rw [disjoint_iff.mp (hB_disj e' e hne)] at hbot; exact hbot
          rwa [← this]
        · intro hm; exact ⟨e, hm, huv⟩
      rw [← h1, ← h2, h0]
    cases h1 : m₁ e <;> cases h2 : m₂ e <;> simp [h1, h2] at hiff ⊢
  let S : Finset (DistributedGraph s (Fin n)) := Finset.univ.image instOf
  have hS_card : S.card = 2 ^ m := by
    rw [Finset.card_image_of_injective _ hinst_inj, Finset.card_univ, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin]
  constructor
  · have hbound := randomized_bb_two_pow_cost_ge P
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
  · intro hm hdisj
    have h1 := randomized_bb_cost_ge_sites hs P Q (B ⟨0, hm⟩) hdisj (q := 2 / 3)
      (by
        have hnd : DistributedGraph.IsNonDuplication
            (fun _ : Fin s ↦ (⊥ : SimpleGraph (Fin n))) := by
          rw [DistributedGraph.isNonDuplication_iff]; intro _ _ _ _ _ h; exact False.elim h
        have hu : DistributedGraph.unionGraph (fun _ : Fin s ↦ (⊥ : SimpleGraph (Fin n))) = ⊥ := by
          ext u v; simp [DistributedGraph.unionGraph_adj]
        simpa [hu] using hsucc (fun _ ↦ ⊥) hnd)
      (fun j ↦ by
        have hnd : DistributedGraph.IsNonDuplication
            (fun i : Fin s ↦ if i = j then B ⟨0, hm⟩ else ⊥) := by
          rw [DistributedGraph.isNonDuplication_iff]
          intro i₁ i₂ hij _ _ h1 h2
          split_ifs at h1 h2 with c1 c2
          · exact hij (c1.trans c2.symm)
          · exact h2
          · exact h1
          · exact h1
        have hu := unionGraph_single_site j (B ⟨0, hm⟩)
        simpa [hu] using hsucc (fun i ↦ if i = j then B ⟨0, hm⟩ else ⊥) hnd)
    linarith

/-- **Lemma 6 (`lemma:lb-non`, single-edge version, `main.tex:891`)**:
if `F` is an `n`-vertex graph such that EVERY subgraph `G ≤ F` is the only valid `Q`-spanner of
itself (`∀ G ≤ F, ∀ H, Q G H → H = G`, which holds automatically for every girth-based spanner
property), then for every `s ≥ 1` and every randomized blackboard protocol `P` succeeding with
probability `≥ 2 / 3` on every non-duplication instance, `(2 / 3) * 2 ^ |E(F)| ≤ 2 ^ P.cost`
(so `P.cost ≥ |E(F)| - 1`) and `(1 / 3) * s ≤ P.cost`. -/
theorem lemma_lb_non {n s : ℕ} (hs : 0 < s) (F : SimpleGraph (Fin n)) [Fintype F.edgeSet]
    (Q : SimpleGraph (Fin n) → SimpleGraph (Fin n) → Prop)
    (huniq_sub : ∀ G : SimpleGraph (Fin n), G ≤ F → ∀ H : SimpleGraph (Fin n), Q G H → H = G)
    (P : RandomizedBlackboardProtocol s (fun _ ↦ SimpleGraph (Fin n)) (SimpleGraph (Fin n)))
    (hsucc : ∀ D : DistributedGraph s (Fin n), D.IsNonDuplication →
      (2 / 3 : ℝ) ≤ P.probSatisfies D (Q D.unionGraph)) :
    (2 / 3 : ℝ) * (2 : ℝ) ^ F.edgeFinset.card ≤ (2 : ℝ) ^ P.cost ∧
      (∀ u v : Fin n, F.Adj u v →
        (∀ H, ¬ (Q ⊥ H ∧ Q (SimpleGraph.fromEdgeSet {s(u, v)}) H)) →
        (1 / 3 : ℝ) * (s : ℝ) ≤ (P.cost : ℝ)) := by
  classical
  let eEquiv : Fin F.edgeFinset.card ≃ {e : Sym2 (Fin n) // e ∈ F.edgeFinset} :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe F.edgeFinset)).symm
  let B : Fin F.edgeFinset.card → SimpleGraph (Fin n) :=
    fun idx ↦ SimpleGraph.fromEdgeSet {(eEquiv idx).1}
  have hB_adj : ∀ idx (a b : Fin n), (B idx).Adj a b ↔ s(a, b) = (eEquiv idx).1 := fun idx a b ↦ by
    simp only [B, SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff, and_iff_left_iff_imp]
    intro heq
    have hmem : s(a, b) ∈ F.edgeSet := by
      rw [heq]; exact SimpleGraph.mem_edgeFinset.mp (eEquiv idx).2
    exact F.ne_of_adj hmem
  have hB_disj : ∀ i j : Fin F.edgeFinset.card, i ≠ j → Disjoint (B i) (B j) := by
    intro i j hij
    rw [disjoint_iff]; ext a b
    simp only [SimpleGraph.inf_adj, SimpleGraph.bot_adj, iff_false, not_and, hB_adj]
    intro h1 h2; exact hij (eEquiv.injective (Subtype.ext (h1.symm.trans h2)))
  have hcrit : ∀ (mask : Fin F.edgeFinset.card → Bool) (H : SimpleGraph (Fin n)),
      Q (bundleUnion B (fun e ↦ mask e = true)) H →
      ∀ idx : Fin F.edgeFinset.card,
        (∃ a b : Fin n, (B idx).Adj a b ∧ H.Adj a b) ↔ mask idx = true := by
    intro mask H hQH idx
    have hleF : bundleUnion B (fun e ↦ mask e = true) ≤ F := by
      intro a b hab
      obtain ⟨e, _, he⟩ := (bundleUnion_adj B _ a b).mp hab
      have hmem : (eEquiv e).1 ∈ F.edgeSet := SimpleGraph.mem_edgeFinset.mp (eEquiv e).2
      rwa [← (hB_adj e a b).mp he] at hmem
    have hH_eq : H = bundleUnion B (fun e ↦ mask e = true) := huniq_sub _ hleF H hQH
    rw [hH_eq]
    constructor
    · rintro ⟨a, b, hB1, hB2⟩
      obtain ⟨e', hm', he'⟩ := (bundleUnion_adj B _ a b).mp hB2
      have heq : e' = idx := by
        by_contra hne
        have hbot : (B e' ⊓ B idx).Adj a b := ⟨he', hB1⟩
        rw [disjoint_iff.mp (hB_disj e' idx hne)] at hbot; exact hbot
      rwa [← heq]
    · intro hm
      have hmem : (eEquiv idx).1 ∈ F.edgeSet := SimpleGraph.mem_edgeFinset.mp (eEquiv idx).2
      obtain ⟨a, b, hab_eq⟩ : ∃ a b : Fin n, s(a, b) = (eEquiv idx).1 := by
        induction h : (eEquiv idx).1 using Sym2.ind with
        | _ x y => exact ⟨x, y, rfl⟩
      have hBi : (B idx).Adj a b := (hB_adj idx a b).mpr hab_eq
      exact ⟨a, b, hBi, (bundleUnion_adj B _ a b).mpr ⟨idx, hm, hBi⟩⟩
  refine ⟨(lemma_lb_non_bundles hs B hB_disj Q hcrit P hsucc).1, fun u v huv hdisj ↦ ?_⟩
  have h1 := randomized_bb_cost_ge_sites hs P Q (SimpleGraph.fromEdgeSet {s(u, v)}) hdisj
    (q := 2 / 3)
    (by
      have hnd : DistributedGraph.IsNonDuplication
          (fun _ : Fin s ↦ (⊥ : SimpleGraph (Fin n))) := by
        rw [DistributedGraph.isNonDuplication_iff]; intro _ _ _ _ _ h; exact False.elim h
      have hu : DistributedGraph.unionGraph (fun _ : Fin s ↦ (⊥ : SimpleGraph (Fin n))) = ⊥ := by
        ext a b; simp [DistributedGraph.unionGraph_adj]
      simpa [hu] using hsucc (fun _ ↦ ⊥) hnd)
    (fun j ↦ by
      have hnd : DistributedGraph.IsNonDuplication
          (fun i : Fin s ↦ if i = j then SimpleGraph.fromEdgeSet {s(u, v)} else ⊥) := by
        rw [DistributedGraph.isNonDuplication_iff]
        intro i₁ i₂ hij _ _ h1 h2
        split_ifs at h1 h2 with c1 c2
        · exact hij (c1.trans c2.symm)
        · exact h2
        · exact h1
        · exact h1
      have hu := unionGraph_single_site j (SimpleGraph.fromEdgeSet {s(u, v)})
      simpa [hu] using hsucc (fun i ↦ if i = j then SimpleGraph.fromEdgeSet {s(u, v)} else ⊥) hnd)
  linarith

end RectangleMachinery

/-! ### 2. Girth-Based Unique-Spanner Lemmas and Multiplicative Lower Bounds -/

section MultiplicativeLowerBounds

private lemma walk_mapLe_edges {V : Type*} {G F : SimpleGraph V} (hGF : G ≤ F) :
    ∀ {a b : V} (w : G.Walk a b), (w.mapLe hGF).edges = w.edges
  | _, _, .nil => rfl
  | _, _, .cons _ rest => by simp [Walk.mapLe, Walk.edges_cons, walk_mapLe_edges hGF rest]

private lemma walk_mapLe_support {V : Type*} {G F : SimpleGraph V} (hGF : G ≤ F) :
    ∀ {a b : V} (w : G.Walk a b), (w.mapLe hGF).support = w.support
  | _, _, .nil => rfl
  | _, _, .cons _ rest => by simp [Walk.mapLe, Walk.support_cons, walk_mapLe_support hGF rest]

/-- Taking a subgraph cannot decrease extended girth: `G ≤ F → F.egirth ≤ G.egirth`. -/
theorem egirth_ge_of_le {V : Type*} {G F : SimpleGraph V} (hGF : G ≤ F) :
    F.egirth ≤ G.egirth := by
  rw [SimpleGraph.le_egirth]
  intro a c hc
  have hcF : (c.mapLe hGF).IsCycle := by
    refine ⟨⟨⟨?_⟩, ?_⟩, ?_⟩
    · rw [walk_mapLe_edges]; exact hc.edges_nodup
    · intro hnil
      cases c with
      | nil => exact hc.ne_nil rfl
      | cons _ _ => simp [Walk.mapLe] at hnil
    · rw [walk_mapLe_support]; exact hc.support_nodup
  simpa only [Walk.length_mapLe] using Walk.IsCycle.egirth_le_length hcF

/-- In any simple graph `F` of extended girth `≥ g`, deleting an edge `(u, v)` leaves
`H.edist u v ≥ g - 1` for every subgraph `H ≤ F` missing `{u, v}`. -/
theorem edist_ge_of_egirth_ge_missing {V : Type*} {F H : SimpleGraph V}
    (hHF : H ≤ F) {g : ℕ} (hg : (g : ℕ∞) ≤ F.egirth) {u v : V} (huvF : F.Adj u v)
    (huvH : ¬ H.Adj u v) : ((g - 1 : ℕ) : ℕ∞) ≤ H.edist u v := by
  classical
  by_contra hlt
  push Not at hlt
  have hne_top : H.edist u v ≠ ⊤ := ne_top_of_lt hlt
  obtain ⟨p, hp_len⟩ := H.exists_walk_of_edist_ne_top hne_top
  let q := p.toPath
  have hq_len : q.1.length ≤ p.length := p.length_bypass_le_length
  have hq_not_edge : s(v, u) ∉ (q.1.mapLe hHF).edges := by
    intro hmem
    rw [walk_mapLe_edges] at hmem
    have hHad : H.Adj v u := Walk.adj_of_mem_edges _ hmem
    exact huvH hHad.symm
  let c : F.Walk v v := .cons huvF.symm (q.1.mapLe hHF)
  have hc_cyc : c.IsCycle := by
    refine ⟨⟨⟨?_⟩, ?_⟩, ?_⟩
    · rw [Walk.edges_cons, List.nodup_cons]
      refine ⟨hq_not_edge, ?_⟩
      rw [walk_mapLe_edges]
      exact q.2.edges_nodup
    · intro h; simp [c] at h
    · simp only [c, Walk.support_cons, List.tail_cons, walk_mapLe_support]
      exact q.2.support_nodup
  have hle_c : F.egirth ≤ (c.length : ℕ∞) := Walk.IsCycle.egirth_le_length hc_cyc
  have hclen : c.length = q.1.length + 1 := by simp [c]
  have hgl : g ≤ q.1.length + 1 := by
    have : (g : ℕ∞) ≤ ((q.1.length + 1 : ℕ) : ℕ∞) := hg.trans (hclen ▸ hle_c)
    exact_mod_cast this
  have hpl : p.length < g - 1 := by
    have : (p.length : ℕ∞) < ((g - 1 : ℕ) : ℕ∞) := hp_len ▸ hlt
    exact_mod_cast this
  omega

/-- If `F` has `egirth ≥ 2k + 1` (`k ≥ 1`), then the ONLY unweighted `(2k - 1)`-spanner of `F` is
`F` itself. -/
theorem eq_of_isMultSpanner_of_egirth_ge {V : Type*} {F H : SimpleGraph V} {k : ℕ} (hk : 1 ≤ k)
    (hg : ((2 * k + 1 : ℕ) : ℕ∞) ≤ F.egirth) (hsp : F.IsMultSpanner (2 * (k : ℝ) - 1) H) :
    H = F := by
  refine le_antisymm hsp.1 fun u v huvF ↦ ?_
  by_contra huvH
  have hge := edist_ge_of_egirth_ge_missing hsp.1 hg huvF huvH
  obtain ⟨hrH, hle⟩ := (SimpleGraph.isMultSpanner_iff.mp hsp).2 u v huvF.reachable
  have hF1 : F.dist u v = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr huvF
  rw [hF1, Nat.cast_one, mul_one] at hle
  have hedH : ((H.dist u v : ℕ) : ℕ∞) = H.edist u v :=
    ENat.natCast_toNat (SimpleGraph.edist_ne_top_iff_reachable.mpr hrH)
  rw [← hedH] at hge
  have hnat : 2 * k ≤ H.dist u v := by
    have : 2 * k + 1 - 1 ≤ H.dist u v := Nat.cast_le.mp hge
    omega
  have hreal : (2 * k : ℝ) ≤ (H.dist u v : ℝ) := by exact_mod_cast hnat
  linarith

/-- If `F` has `egirth ≥ k + 3`, then the ONLY unweighted `+k`-spanner of `F` is `F` itself. -/
theorem eq_of_isAdditiveSpanner_of_egirth_ge {V : Type*} {F H : SimpleGraph V} {k : ℕ}
    (hg : ((k + 3 : ℕ) : ℕ∞) ≤ F.egirth) (hsp : F.IsAdditiveSpanner (k : ℝ) H) :
    H = F := by
  refine le_antisymm hsp.1 fun u v huvF ↦ ?_
  by_contra huvH
  have hge := edist_ge_of_egirth_ge_missing hsp.1 hg huvF huvH
  obtain ⟨hrH, hle⟩ := (SimpleGraph.isAdditiveSpanner_iff.mp hsp).2 u v huvF.reachable
  have hF1 : F.dist u v = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr huvF
  rw [hF1, Nat.cast_one] at hle
  have hedH : ((H.dist u v : ℕ) : ℕ∞) = H.edist u v :=
    ENat.natCast_toNat (SimpleGraph.edist_ne_top_iff_reachable.mpr hrH)
  rw [← hedH] at hge
  have hnat : k + 2 ≤ H.dist u v := by
    have : k + 3 - 1 ≤ H.dist u v := Nat.cast_le.mp hge
    omega
  have hreal : (k + 2 : ℝ) ≤ (H.dist u v : ℝ) := by exact_mod_cast hnat
  linarith

/-- Any spanner relation `Q` (multiplicative or additive) separates `⊥` from a single edge
`{u, v}` (`u ≠ v`). -/
theorem spanner_sep_single_edge {V : Type*} {u v : V} (huv : u ≠ v)
    (Q : SimpleGraph V → SimpleGraph V → Prop)
    (hsub : ∀ G H, Q G H → H ≤ G)
    (hreach : ∀ G H, Q G H → G.Reachable u v → H.Reachable u v) :
    ∀ H : SimpleGraph V, ¬ (Q ⊥ H ∧ Q (SimpleGraph.fromEdgeSet {s(u, v)}) H) := by
  rintro H ⟨hbot, hedge⟩
  have hHbot : H = ⊥ := le_bot_iff.mp (hsub ⊥ H hbot)
  have hEadj : (SimpleGraph.fromEdgeSet {s(u, v)}).Adj u v := by
    simp [SimpleGraph.fromEdgeSet_adj, huv]
  have hr := hreach _ H hedge hEadj.reachable
  rw [hHbot] at hr
  obtain ⟨p⟩ := hr
  cases p with
  | nil => exact huv rfl
  | cons hadj _ => exact hadj

/-- **Theorem 4 (`thm:spanner-lb`, `main.tex:428`)**:
assuming `ErdosGirthConjecture k` (`k ≥ 1`), there exist constants `c > 0` and `n₀` such that for
every `n ≥ n₀` (with `n ≥ 2`), `s ≥ 2`, and every subgraph-outputting randomized blackboard
protocol `P` computing a `(2k - 1)`-spanner with probability `≥ 2 / 3` on every duplication
instance on `Fin n`:
1. `(2 / 3) * (s : ℝ) ^ (c * (n : ℝ) ^ (1 + 1 / (k : ℝ))) ≤ (2 : ℝ) ^ P.cost`
   (i.e. `P.cost = Ω(n^{1 + 1/k} log s)`), and
2. `(1 / 3) * (s : ℝ) ≤ (P.cost : ℝ)` (i.e. `P.cost = Ω(s)`). -/
theorem thm_spanner_lb {k : ℕ} (hk : 1 ≤ k) (hEG : ErdosGirthConjecture k) :
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ (n s : ℕ), n₀ ≤ n → 2 ≤ n → 2 ≤ s →
      ∀ P : RandomizedBlackboardProtocol s (fun _ ↦ SimpleGraph (Fin n)) (SimpleGraph (Fin n)),
        (∀ r (D : DistributedGraph s (Fin n)), (P.proto r).run D ≤ D.unionGraph) →
        (∀ D : DistributedGraph s (Fin n),
          (2 / 3 : ℝ) ≤ P.probSatisfies D
            (fun H ↦ D.unionGraph.IsMultSpanner (2 * (k : ℝ) - 1) H)) →
        (2 / 3 : ℝ) * (s : ℝ) ^ (c * (n : ℝ) ^ (1 + 1 / (k : ℝ))) ≤ (2 : ℝ) ^ P.cost ∧
          (1 / 3 : ℝ) * (s : ℝ) ≤ (P.cost : ℝ) := by
  classical
  obtain ⟨c, hc, n₀, hF_ex⟩ := hEG
  refine ⟨c, hc, n₀, fun n s hn hn2 hs P hsub hsucc ↦ ?_⟩
  obtain ⟨F, hFgirth, hFcard⟩ := hF_ex n hn
  have hlb := lemma_lb hs F (fun G H ↦ G.IsMultSpanner (2 * (k : ℝ) - 1) H)
    (fun H hsp ↦ eq_of_isMultSpanner_of_egirth_ge hk hFgirth hsp) P hsub hsucc
  constructor
  · have hs1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast (by omega : 1 ≤ s)
    have hpow_mono : (s : ℝ) ^ (c * (n : ℝ) ^ (1 + 1 / (k : ℝ))) ≤
        (s : ℝ) ^ (F.edgeFinset.card : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hs1 hFcard
    rw [Real.rpow_natCast] at hpow_mono
    calc (2 / 3 : ℝ) * (s : ℝ) ^ (c * (n : ℝ) ^ (1 + 1 / (k : ℝ)))
        ≤ (2 / 3 : ℝ) * (s : ℝ) ^ F.edgeFinset.card :=
          mul_le_mul_of_nonneg_left hpow_mono (by norm_num)
      _ ≤ (2 : ℝ) ^ P.cost := hlb.1
  · let E0 : SimpleGraph (Fin n) :=
      SimpleGraph.fromEdgeSet {s((⟨0, by omega⟩ : Fin n), (⟨1, by omega⟩ : Fin n))}
    have h1 := randomized_bb_cost_ge_sites (by omega : 0 < s) P
      (fun G H ↦ G.IsMultSpanner (2 * (k : ℝ) - 1) H) E0
      (spanner_sep_single_edge (by intro h; have := congrArg Fin.val h; norm_num at this)
        (fun G H ↦ G.IsMultSpanner (2 * (k : ℝ) - 1) H)
        (fun _ _ h ↦ h.1) (fun _ _ h hr ↦ (h.2 _ _ hr).1)) (q := 2 / 3)
      (by
        have hu : DistributedGraph.unionGraph (fun _ : Fin s ↦ (⊥ : SimpleGraph (Fin n))) = ⊥ := by
          ext a b; simp [DistributedGraph.unionGraph_adj]
        have hs0 := hsucc (fun _ ↦ ⊥)
        rwa [hu] at hs0)
      (fun j ↦ by
        have hu := unionGraph_single_site j E0
        have hsj := hsucc (fun i ↦ if i = j then E0 else ⊥)
        rwa [hu] at hsj)
    linarith

/-- Vertex-blowup embedding (`main.tex:460`, Fig. 1): embeds a duplication instance on `n'`
vertices across `s` sites into a **non-duplication** instance on `n` vertices using `q`-vertex
clouds `S_v = {v * q + r | r < q}` where `s ≤ q ^ 2` and `n' * q ≤ n`. -/
def blowupSiteGraph {n n' s q : ℕ} (_hnq : n' * q ≤ n) (_hsq : s ≤ q * q)
    (j : Fin s) (Gj : SimpleGraph (Fin n')) : SimpleGraph (Fin n) where
  Adj x y :=
    ∃ (hx : x.1 < n' * q) (hy : y.1 < n' * q),
      let u : Fin n' := ⟨x.1 / q, Nat.div_lt_of_lt_mul (by linarith)⟩
      let v : Fin n' := ⟨y.1 / q, Nat.div_lt_of_lt_mul (by linarith)⟩
      Gj.Adj u v ∧
      ((u < v ∧ x.1 % q = j.1 / q ∧ y.1 % q = j.1 % q) ∨
       (v < u ∧ y.1 % q = j.1 / q ∧ x.1 % q = j.1 % q))
  symm := ⟨fun x y ⟨hx, hy, hadj, hord⟩ ↦
    ⟨hy, hx, hadj.symm, hord.symm⟩⟩
  loopless := ⟨fun x ⟨hx, _, hadj, _⟩ ↦ Gj.loopless.irrefl _ hadj⟩

/-- Blowup cloud-projection: collapses any subgraph `H'` on `Fin n` back to `Fin n'` by keeping
`(u, v)` iff `u ≠ v` and `H'` contains at least one edge between clouds `S_u` and `S_v`. -/
def collapseBlowupGraph {n n' q : ℕ} (hnq : n' * q ≤ n) (H' : SimpleGraph (Fin n)) :
    SimpleGraph (Fin n') where
  Adj u v := u ≠ v ∧ ∃ a b : Fin q,
    H'.Adj ⟨u.1 * q + a.1, by nlinarith [u.2, a.2]⟩ ⟨v.1 * q + b.1, by nlinarith [v.2, b.2]⟩
  symm := ⟨fun _ _ ⟨hne, a, b, hadj⟩ ↦ ⟨hne.symm, b, a, hadj.symm⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

private lemma blowup_isNonDuplication {n n' s q : ℕ} (_hq : 0 < q) (hnq : n' * q ≤ n)
    (hsq : s ≤ q * q) (D : DistributedGraph s (Fin n')) :
    DistributedGraph.IsNonDuplication (fun j : Fin s ↦ blowupSiteGraph hnq hsq j (D j)) := by
  rw [DistributedGraph.isNonDuplication_iff]
  intro i j hij x y ⟨hx, hy, _, hord_i⟩ ⟨_, _, _, hord_j⟩
  have hqdiv_mod : ∀ (a b : Fin s), a.1 / q = b.1 / q → a.1 % q = b.1 % q → a = b := by
    intro a b hd hm
    have h1 := Nat.div_add_mod a.1 q
    have h2 := Nat.div_add_mod b.1 q
    rw [hd, hm] at h1
    exact Fin.ext (by omega)
  rcases hord_i with ⟨huv, hxi, hyi⟩ | ⟨hvu, hyi, hxi⟩ <;>
    rcases hord_j with ⟨huv', hxj, hyj⟩ | ⟨hvu', hyj, hxj⟩
  · exact hij (hqdiv_mod i j (hxi.symm.trans hxj) (hyi.symm.trans hyj))
  · exact absurd (lt_trans huv hvu') (lt_irrefl _)
  · exact absurd (lt_trans huv' hvu) (lt_irrefl _)
  · exact hij (hqdiv_mod i j (hyi.symm.trans hyj) (hxi.symm.trans hxj))

private lemma collapseBlowupGraph_le {n n' s q : ℕ} (hq : 0 < q) (hnq : n' * q ≤ n)
    (hsq : s ≤ q * q) (D : DistributedGraph s (Fin n')) {H' : SimpleGraph (Fin n)}
    (hH' : H' ≤ DistributedGraph.unionGraph (fun j : Fin s ↦ blowupSiteGraph hnq hsq j (D j))) :
    collapseBlowupGraph hnq H' ≤ D.unionGraph := by
  intro u v ⟨_, a, b, hadj⟩
  obtain ⟨j, _, _, hDj, _⟩ := (DistributedGraph.unionGraph_adj _ _ _).mp (hH' hadj)
  have hu_eq : (⟨(u.1 * q + a.1) / q, by
      have : u.1 * q + a.1 < n' * q := by nlinarith [u.2, a.2]
      exact Nat.div_lt_of_lt_mul (by linarith)⟩ : Fin n') = u := by
    apply Fin.ext
    change (u.1 * q + a.1) / q = u.1
    rw [mul_comm u.1 q, Nat.mul_add_div hq, Nat.div_eq_of_lt a.2, add_zero]
  have hv_eq : (⟨(v.1 * q + b.1) / q, by
      have : v.1 * q + b.1 < n' * q := by nlinarith [v.2, b.2]
      exact Nat.div_lt_of_lt_mul (by linarith)⟩ : Fin n') = v := by
    apply Fin.ext
    change (v.1 * q + b.1) / q = v.1
    rw [mul_comm v.1 q, Nat.mul_add_div hq, Nat.div_eq_of_lt b.2, add_zero]
  rw [hu_eq, hv_eq] at hDj
  exact (D.unionGraph_adj u v).mpr ⟨j, hDj⟩

private lemma collapseBlowupGraph_isMultSpanner {n n' s q : ℕ} (hq : 0 < q) (hnq : n' * q ≤ n)
    (hsq : s ≤ q * q) (D : DistributedGraph s (Fin n')) {α : ℝ} (_hα : 0 ≤ α)
    {H' : SimpleGraph (Fin n)}
    (hsp : (DistributedGraph.unionGraph
      (fun j : Fin s ↦ blowupSiteGraph hnq hsq j (D j))).IsMultSpanner α H') :
    D.unionGraph.IsMultSpanner α (collapseBlowupGraph hnq H') := by
  have hle : collapseBlowupGraph hnq H' ≤ D.unionGraph :=
    collapseBlowupGraph_le hq hnq hsq D hsp.1
  -- Walk projection lemma: any `H'`-walk between cloud vertices projects to a walk of equal length.
  have hproj_walk : ∀ {x y : Fin n} (p' : H'.Walk x y)
      (hx : x.1 < n' * q) (hy : y.1 < n' * q),
      ∃ p : (collapseBlowupGraph hnq H').Walk
          ⟨x.1 / q, Nat.div_lt_of_lt_mul (by linarith)⟩
          ⟨y.1 / q, Nat.div_lt_of_lt_mul (by linarith)⟩,
        p.length = p'.length := by
    intro x y p'
    induction p' with
    | nil =>
        intro hx _
        exact ⟨.nil, rfl⟩
    | @cons x z y hxz rest ih =>
        intro hx hy
        obtain ⟨j, hx', hz', hDj, hord⟩ := (DistributedGraph.unionGraph_adj _ _ _).mp (hsp.1 hxz)
        obtain ⟨qwalk, hqlen⟩ := ih hz' hy
        have hne : (⟨x.1 / q, Nat.div_lt_of_lt_mul (by linarith)⟩ : Fin n') ≠
            ⟨z.1 / q, Nat.div_lt_of_lt_mul (by linarith)⟩ := (D j).ne_of_adj hDj
        have hstep : (collapseBlowupGraph hnq H').Adj
            ⟨x.1 / q, Nat.div_lt_of_lt_mul (by linarith)⟩
            ⟨z.1 / q, Nat.div_lt_of_lt_mul (by linarith)⟩ := by
          refine ⟨hne, ⟨x.1 % q, Nat.mod_lt _ hq⟩, ⟨z.1 % q, Nat.mod_lt _ hq⟩, ?_⟩
          have hx_eq : (⟨(x.1 / q) * q + x.1 % q, by
              have : (x.1 / q) * q + x.1 % q = x.1 := by
                rw [mul_comm]; exact Nat.div_add_mod x.1 q
              omega⟩ : Fin n) = x := by
            apply Fin.ext; change (x.1 / q) * q + x.1 % q = x.1
            rw [mul_comm]; exact Nat.div_add_mod x.1 q
          have hz_eq : (⟨(z.1 / q) * q + z.1 % q, by
              have : (z.1 / q) * q + z.1 % q = z.1 := by
                rw [mul_comm]; exact Nat.div_add_mod z.1 q
              omega⟩ : Fin n) = z := by
            apply Fin.ext; change (z.1 / q) * q + z.1 % q = z.1
            rw [mul_comm]; exact Nat.div_add_mod z.1 q
          rwa [hx_eq, hz_eq]
        exact ⟨.cons hstep qwalk, by simp [hqlen]⟩
  -- Check adjacent pairs of `D.unionGraph`, then lift to arbitrary walks by induction.
  have hadj_span : ∀ u v : Fin n', D.unionGraph.Adj u v →
      (collapseBlowupGraph hnq H').Reachable u v ∧
      ((collapseBlowupGraph hnq H').dist u v : ℝ) ≤ α := by
    intro u v huv
    obtain ⟨j, hDj⟩ := (D.unionGraph_adj u v).mp huv
    have hjdiv : j.1 / q < q := Nat.div_lt_of_lt_mul (lt_of_lt_of_le j.2 hsq)
    have hjmod : j.1 % q < q := Nat.mod_lt _ hq
    have hne : u ≠ v := D.unionGraph.ne_of_adj huv
    -- Pick the canonical endpoints `(u, a)` and `(v, b)` assigned to site `j`.
    let a : Fin q := if u < v then ⟨j.1 / q, hjdiv⟩ else ⟨j.1 % q, hjmod⟩
    let b : Fin q := if u < v then ⟨j.1 % q, hjmod⟩ else ⟨j.1 / q, hjdiv⟩
    let x : Fin n := ⟨u.1 * q + a.1, by nlinarith [u.2, a.2]⟩
    let y : Fin n := ⟨v.1 * q + b.1, by nlinarith [v.2, b.2]⟩
    have hxlt : x.1 < n' * q := by change u.1 * q + a.1 < n' * q; nlinarith [u.2, a.2]
    have hylt : y.1 < n' * q := by change v.1 * q + b.1 < n' * q; nlinarith [v.2, b.2]
    have hxdiv : x.1 / q = u.1 := by
      change (u.1 * q + a.1) / q = u.1
      rw [mul_comm u.1 q, Nat.mul_add_div hq, Nat.div_eq_of_lt a.2, add_zero]
    have hydiv : y.1 / q = v.1 := by
      change (v.1 * q + b.1) / q = v.1
      rw [mul_comm v.1 q, Nat.mul_add_div hq, Nat.div_eq_of_lt b.2, add_zero]
    have hxmod : x.1 % q = a.1 := by
      change (u.1 * q + a.1) % q = a.1
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt a.2]
    have hymod : y.1 % q = b.1 := by
      change (v.1 * q + b.1) % q = b.1
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt b.2]
    have hxy_adj : (DistributedGraph.unionGraph
        (fun i : Fin s ↦ blowupSiteGraph hnq hsq i (D i))).Adj x y := by
      rw [DistributedGraph.unionGraph_adj]
      refine ⟨j, hxlt, hylt, ?_, ?_⟩
      · have hu' : (⟨x.1 / q, Nat.div_lt_of_lt_mul (by linarith)⟩ : Fin n') = u := Fin.ext hxdiv
        have hv' : (⟨y.1 / q, Nat.div_lt_of_lt_mul (by linarith)⟩ : Fin n') = v := Fin.ext hydiv
        rwa [hu', hv']
      · have hu' : (⟨x.1 / q, Nat.div_lt_of_lt_mul (by linarith)⟩ : Fin n') = u := Fin.ext hxdiv
        have hv' : (⟨y.1 / q, Nat.div_lt_of_lt_mul (by linarith)⟩ : Fin n') = v := Fin.ext hydiv
        rw [hu', hv', hxmod, hymod]
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · left; simp [hlt, a, b]
        · right; have hnot : ¬ u < v := not_lt.mpr hgt.le; simp [hgt, hnot, a, b]
    obtain ⟨hr', hd'⟩ := (SimpleGraph.isMultSpanner_iff.mp hsp).2 x y hxy_adj.reachable
    have hdist1 : (DistributedGraph.unionGraph
        (fun i : Fin s ↦ blowupSiteGraph hnq hsq i (D i))).dist x y = 1 :=
      SimpleGraph.dist_eq_one_iff_adj.mpr hxy_adj
    rw [hdist1, Nat.cast_one, mul_one] at hd'
    obtain ⟨p', hp'len⟩ := hr'.exists_walk_length_eq_dist
    obtain ⟨p, hplen⟩ := hproj_walk p' hxlt hylt
    have hu_eq : (⟨x.1 / q, Nat.div_lt_of_lt_mul (by linarith)⟩ : Fin n') = u := Fin.ext hxdiv
    have hv_eq : (⟨y.1 / q, Nat.div_lt_of_lt_mul (by linarith)⟩ : Fin n') = v := Fin.ext hydiv
    let p_uv : (collapseBlowupGraph hnq H').Walk u v := p.copy hu_eq hv_eq
    refine ⟨⟨p_uv⟩, ?_⟩
    have hdle : (collapseBlowupGraph hnq H').dist u v ≤ p_uv.length :=
      SimpleGraph.dist_le p_uv
    have hlen_eq : p_uv.length = H'.dist x y := by simp [p_uv, hplen, hp'len]
    have hreal : ((collapseBlowupGraph hnq H').dist u v : ℝ) ≤ (H'.dist x y : ℝ) := by
      exact_mod_cast (hlen_eq ▸ hdle)
    exact hreal.trans hd'
  refine ⟨hle, fun u v hreach ↦ ?_⟩
  obtain ⟨w, hwlen⟩ := hreach.exists_walk_length_eq_dist
  have hwalk_ind : ∀ {a b : Fin n'} (qwalk : D.unionGraph.Walk a b),
      (collapseBlowupGraph hnq H').Reachable a b ∧
      ((collapseBlowupGraph hnq H').dist a b : ℝ) ≤ α * (qwalk.length : ℝ) := by
    intro a b qwalk
    induction qwalk with
    | nil => simp [SimpleGraph.dist_self]
    | @cons a c b hac rest ih =>
        obtain ⟨hr1, hd1⟩ := hadj_span a c hac
        obtain ⟨hr2, hd2⟩ := ih
        refine ⟨hr1.trans hr2, ?_⟩
        obtain ⟨p1, hp1⟩ := hr1.exists_walk_length_eq_dist
        obtain ⟨p2, hp2⟩ := hr2.exists_walk_length_eq_dist
        have htri : (collapseBlowupGraph hnq H').dist a b ≤
            (collapseBlowupGraph hnq H').dist a c + (collapseBlowupGraph hnq H').dist c b := by
          simpa [Walk.length_append, hp1, hp2] using SimpleGraph.dist_le (p1.append p2)
        have htriR : ((collapseBlowupGraph hnq H').dist a b : ℝ) ≤
            ((collapseBlowupGraph hnq H').dist a c : ℝ) +
              ((collapseBlowupGraph hnq H').dist c b : ℝ) := by exact_mod_cast htri
        simp only [Walk.length_cons, Nat.cast_add, Nat.cast_one]
        linarith
  obtain ⟨hr, hd⟩ := hwalk_ind w
  exact ⟨hr, by rwa [hwlen] at hd⟩

/-- **Theorem 5 (`thm:spanner-lb-non`, `main.tex:454`)**:
assuming `ErdosGirthConjecture k` (`k ≥ 1`), there exist constants `c > 0` and `n₀` such that for
every `s ≥ 2` and `n` with `n₀ * ⌈√s⌉ ≤ n` (and `2 ≤ n`), and every subgraph-outputting randomized
blackboard protocol `P` computing a `(2k - 1)`-spanner with probability `≥ 2 / 3` on every
**non-duplication** instance on `Fin n`:
1. `(1 / 3) * (s : ℝ) ≤ (P.cost : ℝ)` (`Ω(s)`),
2. `(2 / 3) * (2 : ℝ) ^ (c * (n : ℝ) ^ (1 + 1 / (k : ℝ))) ≤ (2 : ℝ) ^ P.cost` (`Ω(n^{1 + 1/k})`),
3. `(2 / 3) * (s : ℝ) ^ (c * ((n / ⌈√s⌉ : ℕ) : ℝ) ^ (1 + 1 / (k : ℝ))) ≤ (2 : ℝ) ^ P.cost`
   (`Ω(n^{1 + 1/k} * s^{-1/2 - 1/(2k)} log s)` via the `⌈√s⌉`-cloud vertex-blowup reduction of
   `main.tex:460–465`). -/
theorem thm_spanner_lb_non {k : ℕ} (hk : 1 ≤ k) (hEG : ErdosGirthConjecture k) :
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ (n s : ℕ), 2 ≤ s → 2 ≤ n →
      let q := Nat.ceil (Real.sqrt (s : ℝ))
      n₀ * q ≤ n →
      ∀ P : RandomizedBlackboardProtocol s (fun _ ↦ SimpleGraph (Fin n)) (SimpleGraph (Fin n)),
        (∀ r (D : DistributedGraph s (Fin n)),
          D.IsNonDuplication → (P.proto r).run D ≤ D.unionGraph) →
        (∀ D : DistributedGraph s (Fin n), D.IsNonDuplication →
          (2 / 3 : ℝ) ≤ P.probSatisfies D
            (fun H ↦ D.unionGraph.IsMultSpanner (2 * (k : ℝ) - 1) H)) →
        (1 / 3 : ℝ) * (s : ℝ) ≤ (P.cost : ℝ) ∧
        (2 / 3 : ℝ) * (2 : ℝ) ^ (c * (n : ℝ) ^ (1 + 1 / (k : ℝ))) ≤ (2 : ℝ) ^ P.cost ∧
        (2 / 3 : ℝ) * (s : ℝ) ^ (c * ((n / q : ℕ) : ℝ) ^ (1 + 1 / (k : ℝ))) ≤ (2 : ℝ) ^ P.cost := by
  classical
  obtain ⟨c, hc, n₀, hF_ex⟩ := hEG
  refine ⟨c, hc, n₀, fun n s hs hn2 hnq_ge P hsub hsucc ↦ ?_⟩
  let q := Nat.ceil (Real.sqrt (s : ℝ))
  have hq_pos : 0 < q := by
    have hsqrt_pos : 0 < Real.sqrt (s : ℝ) := Real.sqrt_pos.mpr (by positivity)
    exact Nat.ceil_pos.mpr hsqrt_pos
  have hsq : s ≤ q * q := by
    have h1 : Real.sqrt (s : ℝ) ≤ (q : ℝ) := Nat.le_ceil _
    have h2 : (s : ℝ) ≤ (q : ℝ) * (q : ℝ) := by
      have hsq_eq : Real.sqrt (s : ℝ) * Real.sqrt (s : ℝ) = (s : ℝ) :=
        Real.mul_self_sqrt (by positivity)
      nlinarith [Real.sqrt_nonneg (s : ℝ)]
    exact_mod_cast h2
  have hn_ge : n₀ ≤ n := le_trans (Nat.le_mul_of_pos_right n₀ hq_pos) hnq_ge
  obtain ⟨F, hFgirth, hFcard⟩ := hF_ex n hn_ge
  have hlb_non := lemma_lb_non (by omega : 0 < s) F
    (fun G H ↦ G.IsMultSpanner (2 * (k : ℝ) - 1) H)
    (fun G hGF H hsp ↦
      eq_of_isMultSpanner_of_egirth_ge hk (hFgirth.trans (egirth_ge_of_le hGF)) hsp)
    P hsucc
  refine ⟨?_, ?_, ?_⟩
  · let E0 : SimpleGraph (Fin n) :=
      SimpleGraph.fromEdgeSet {s((⟨0, by omega⟩ : Fin n), (⟨1, by omega⟩ : Fin n))}
    have h1 := randomized_bb_cost_ge_sites (by omega : 0 < s) P
      (fun G H ↦ G.IsMultSpanner (2 * (k : ℝ) - 1) H) E0
      (spanner_sep_single_edge (by intro h; have := congrArg Fin.val h; norm_num at this)
        (fun G H ↦ G.IsMultSpanner (2 * (k : ℝ) - 1) H)
        (fun _ _ h ↦ h.1) (fun _ _ h hr ↦ (h.2 _ _ hr).1)) (q := 2 / 3)
      (by
        have hnd : DistributedGraph.IsNonDuplication
            (fun _ : Fin s ↦ (⊥ : SimpleGraph (Fin n))) := by
          rw [DistributedGraph.isNonDuplication_iff]; intro _ _ _ _ _ h; exact False.elim h
        have hu : DistributedGraph.unionGraph (fun _ : Fin s ↦ (⊥ : SimpleGraph (Fin n))) = ⊥ := by
          ext a b; simp [DistributedGraph.unionGraph_adj]
        have hs0 := hsucc (fun _ ↦ ⊥) hnd
        rwa [hu] at hs0)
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
        have hsj := hsucc (fun i ↦ if i = j then E0 else ⊥) hnd
        rwa [hu] at hsj)
    linarith
  · have hpow_mono : (2 : ℝ) ^ (c * (n : ℝ) ^ (1 + 1 / (k : ℝ))) ≤
        (2 : ℝ) ^ (F.edgeFinset.card : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) hFcard
    rw [Real.rpow_natCast] at hpow_mono
    calc (2 / 3 : ℝ) * (2 : ℝ) ^ (c * (n : ℝ) ^ (1 + 1 / (k : ℝ)))
        ≤ (2 / 3 : ℝ) * (2 : ℝ) ^ F.edgeFinset.card :=
          mul_le_mul_of_nonneg_left hpow_mono (by norm_num)
      _ ≤ (2 : ℝ) ^ P.cost := hlb_non.1
  · -- Reduce duplication on `n' = n / q` vertices to non-duplication on `n` vertices!
    let n' : ℕ := n / q
    have hn'q : n' * q ≤ n := Nat.div_mul_le_self n q
    have hn'_ge : n₀ ≤ n' := (Nat.le_div_iff_mul_le hq_pos).mpr hnq_ge
    let P' : RandomizedBlackboardProtocol s (fun _ ↦ SimpleGraph (Fin n')) (SimpleGraph (Fin n')) :=
      { numCoins := P.numCoins
        dist := P.dist
        proto := fun r ↦ ((P.proto r).comap (blowupSiteGraph hn'q hsq)).map
          (collapseBlowupGraph hn'q) }
    have hcost_le : P'.cost ≤ P.cost := by
      rw [P'.cost_le_iff]
      intro r
      have hd : (P'.proto r).depth ≤ (P.proto r).depth := by
        calc (P'.proto r).depth
            ≤ ((P.proto r).comap (blowupSiteGraph hn'q hsq)).depth :=
              BlackboardProtocol.depth_map_le _ _
          _ = (P.proto r).depth := BlackboardProtocol.depth_comap _ _
      exact hd.trans (P.depth_le_cost r)
    have hsub' : ∀ r (D : DistributedGraph s (Fin n')), (P'.proto r).run D ≤ D.unionGraph := by
      intro r D
      simp only [P', BlackboardProtocol.run_map, BlackboardProtocol.run_comap]
      exact collapseBlowupGraph_le hq_pos hn'q hsq D
        (hsub r _ (blowup_isNonDuplication hq_pos hn'q hsq D))
    have hsucc' : ∀ D : DistributedGraph s (Fin n'),
        (2 / 3 : ℝ) ≤ P'.probSatisfies D
          (fun H ↦ D.unionGraph.IsMultSpanner (2 * (k : ℝ) - 1) H) := by
      intro D
      let D' : DistributedGraph s (Fin n) := fun j ↦ blowupSiteGraph hn'q hsq j (D j)
      have hnd' : D'.IsNonDuplication := blowup_isNonDuplication hq_pos hn'q hsq D
      have h1 := hsucc D' hnd'
      rw [P.probSatisfies_eq_sum] at h1
      rw [P'.probSatisfies_eq_sum]
      have hk_nn : (0 : ℝ) ≤ 2 * (k : ℝ) - 1 := by
        have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        linarith
      refine h1.trans (Finset.sum_le_sum fun r _ ↦ ?_)
      by_cases hgood : D'.unionGraph.IsMultSpanner (2 * (k : ℝ) - 1) ((P.proto r).run D')
      · have hgood' : D.unionGraph.IsMultSpanner (2 * (k : ℝ) - 1) ((P'.proto r).run D) := by
          simp only [P', BlackboardProtocol.run_map, BlackboardProtocol.run_comap]
          exact collapseBlowupGraph_isMultSpanner hq_pos hn'q hsq D hk_nn hgood
        simp only [hgood, hgood', ↓reduceIte]
        exact le_rfl
      · simp only [hgood, ↓reduceIte]
        split_ifs
        · exact ENNReal.toReal_nonneg
        · exact le_rfl
    obtain ⟨F', hF'girth, hF'card⟩ := hF_ex n' hn'_ge
    have hlb' := lemma_lb hs F' (fun G H ↦ G.IsMultSpanner (2 * (k : ℝ) - 1) H)
      (fun H hsp ↦ eq_of_isMultSpanner_of_egirth_ge hk hF'girth hsp) P' hsub' hsucc'
    have hs1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast (by omega : 1 ≤ s)
    have hpow_mono : (s : ℝ) ^ (c * (n' : ℝ) ^ (1 + 1 / (k : ℝ))) ≤
        (s : ℝ) ^ (F'.edgeFinset.card : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hs1 hF'card
    rw [Real.rpow_natCast] at hpow_mono
    have h2mono : (2 : ℝ) ^ P'.cost ≤ (2 : ℝ) ^ P.cost :=
      pow_le_pow_right₀ (by norm_num) hcost_le
    calc (2 / 3 : ℝ) * (s : ℝ) ^ (c * (n' : ℝ) ^ (1 + 1 / (k : ℝ)))
        ≤ (2 / 3 : ℝ) * (s : ℝ) ^ F'.edgeFinset.card :=
          mul_le_mul_of_nonneg_left hpow_mono (by norm_num)
      _ ≤ (2 : ℝ) ^ P'.cost := hlb'.1
      _ ≤ (2 : ℝ) ^ P.cost := h2mono

end MultiplicativeLowerBounds

end Papers.arxiv_2302_09652
