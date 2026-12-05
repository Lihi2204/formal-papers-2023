module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mason DiCicco, Henry Poskanzer, Daniel
   Reichman, "Inoculation strategies for bounded degree graphs", arXiv:2304.12303,
   https://arxiv.org/abs/2304.12303. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import PaperLib.GroupTheory.GeometricGroupTheory.GraphMinor
public import PaperLib.Topology.JordanCurve.PlanarGraph.Basic

import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2304_12303.PlanarCycleLemma
import Papers.arxiv_2304_12303.TopPlanarBridge
import PaperLib.Combinatorics.StructuralDecomposition.WagnerEdgeSurgery

/-!
# Lipton–Tarjan Planar Separator Theorem

Formalizes Theorem `th:planarsep` (`main.tex:561-569`, Lipton and Tarjan 1979) unconditionally
under standard Lean axioms: every `n`-vertex planar graph admits a vertex partition
`V = A ⊔ S ⊔ B` with `|A|, |B| ≤ n / 2`, `|S| ≤ planarSepConst * √n`, and no edges between `A`
and `B`.

## Main definitions

* `Papers.arxiv_2304_12303.planarSepConst`: explicit constant `7 / (1 - √(2 / 3))` (`≤ 39`).

## Main results

* `exists_planar_separator_of_isWagnerPlanar`: **Theorem `th:planarsep`** (`main.tex:561-569`) for
  Wagner-planar graphs.
* `exists_planar_separator_of_isTopologicallyPlanar`: **Theorem `th:planarsep`**
  (`main.tex:561-569`) for topologically planar graphs (`SimpleGraph.IsTopologicallyPlanar`).
-/

public section

namespace Papers.arxiv_2304_12303

open Finset SimpleGraph

/-- Explicit constant `7 / (1 - √(2 / 3))` in the Lipton–Tarjan `1/2`-separator bound. -/
noncomputable def planarSepConst : ℝ :=
  7 / (1 - Real.sqrt (2 / 3))

/-- Positivity of `planarSepConst`. -/
theorem planarSepConst_pos : 0 < planarSepConst := by
  unfold planarSepConst
  have hlt : Real.sqrt (2 / 3) < 1 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  exact div_pos (by norm_num) (by linarith)

/-- Concrete numerical upper bound `planarSepConst ≤ 39`. -/
theorem planarSepConst_le : planarSepConst ≤ 39 := by
  unfold planarSepConst
  have h1 : Real.sqrt (2 / 3) ≤ 32 / 39 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hpos : 0 < 1 - Real.sqrt (2 / 3) := by linarith
  rw [div_le_iff₀ hpos]
  nlinarith

section BFSSpanningTree

variable {V : Type*}

private lemma exists_parent_dist {G : SimpleGraph V} (hG : G.Connected) (r v : V) (hvr : v ≠ r) :
    ∃ u : V, G.Adj v u ∧ G.dist r u + 1 = G.dist r v := by
  obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist r v
  cases hr : p.reverse with
  | nil => exact absurd rfl hvr
  | @cons _ u _ hvu q =>
    refine ⟨u, hvu, ?_⟩
    have hq_len : q.length + 1 = G.dist r v := by
      have := congrArg SimpleGraph.Walk.length hr
      rw [SimpleGraph.Walk.length_reverse, hp] at this
      simpa using this.symm
    have hdu_le : G.dist r u ≤ q.length := by
      have := G.dist_le q.reverse
      rwa [SimpleGraph.Walk.length_reverse] at this
    have hdv_le : G.dist r v ≤ G.dist r u + 1 := by
      obtain ⟨w, hw⟩ := hG.exists_walk_length_eq_dist r u
      have := G.dist_le (w.concat hvu.symm)
      rw [SimpleGraph.Walk.length_concat, hw] at this
      exact this
    omega

/-- Every finite connected graph `G` with root `r` and radius at most `R` admits a BFS spanning
tree `T ≤ G` of radius at most `R`. -/
private lemma exists_bfs_spanning_tree {G : SimpleGraph V} (hG : G.Connected)
    (r : V) (R : ℕ) (hR : ∀ v : V, G.dist r v ≤ R) :
    ∃ T : SimpleGraph V, T ≤ G ∧ T.IsTree ∧ ∀ v : V, ∃ w : T.Walk r v, w.length ≤ R := by
  classical
  let par : V → V := fun v ↦
    if h : v = r then r else (exists_parent_dist hG r v h).choose
  have hpar_adj : ∀ {v : V}, v ≠ r → G.Adj v (par v) := fun {v} hv ↦ by
    dsimp only [par]; simp only [hv, ↓reduceDIte]
    exact (exists_parent_dist hG r v hv).choose_spec.1
  have hpar_dist : ∀ {v : V}, v ≠ r → G.dist r (par v) + 1 = G.dist r v := fun {v} hv ↦ by
    dsimp only [par]; simp only [hv, ↓reduceDIte]
    exact (exists_parent_dist hG r v hv).choose_spec.2
  let T : SimpleGraph V :=
    { Adj := fun u v ↦ (u ≠ r ∧ par u = v) ∨ (v ≠ r ∧ par v = u)
      symm := ⟨fun _ _ h ↦ h.symm⟩
      loopless := ⟨fun u h ↦ by
        rcases h with ⟨hu, heq⟩ | ⟨hu, heq⟩ <;>
        · have := hpar_dist hu; rw [heq] at this; omega⟩ }
  have hTle : T ≤ G := by
    intro u v h
    rcases h with ⟨hu, rfl⟩ | ⟨hv, rfl⟩
    · exact hpar_adj hu
    · exact (hpar_adj hv).symm
  have hwalk : ∀ d : ℕ, ∀ v : V, G.dist r v = d → ∃ w : T.Walk r v, w.length = d := by
    intro d
    induction d with
    | zero =>
      intro v hv
      have hvr : r = v := hG.dist_eq_zero_iff.mp hv
      subst hvr
      exact ⟨.nil, rfl⟩
    | succ k ih =>
      intro v hv
      have hvr : v ≠ r := fun h ↦ by subst h; simp at hv
      have hpd : G.dist r (par v) = k := by have := hpar_dist hvr; omega
      obtain ⟨w, hw⟩ := ih (par v) hpd
      have hadj : T.Adj (par v) v := Or.inr ⟨hvr, rfl⟩
      exact ⟨w.concat hadj, by rw [SimpleGraph.Walk.length_concat, hw]⟩
  have hTconn : T.Connected := by
    have : Nonempty V := ⟨r⟩
    refine SimpleGraph.Connected.mk fun u v ↦ ?_
    obtain ⟨wu, _⟩ := hwalk (G.dist r u) u rfl
    obtain ⟨wv, _⟩ := hwalk (G.dist r v) v rfl
    exact ⟨wu.reverse.append wv⟩
  have hTacyc : T.IsAcyclic := by
    intro a p hp
    have hsupp_ne : p.support.toFinset.Nonempty :=
      ⟨a, List.mem_toFinset.mpr (SimpleGraph.Walk.start_mem_support p)⟩
    obtain ⟨v, hv_mem, hv_max⟩ := Finset.exists_max_image p.support.toFinset (G.dist r) hsupp_ne
    have hv_supp : v ∈ p.support := List.mem_toFinset.mp hv_mem
    let q : T.Walk v v := p.rotate v hv_supp
    have hq_cyc : q.IsCycle := hp.rotate hv_supp
    have hq_len : 3 ≤ q.length := hq_cyc.three_le_length
    let u₁ : V := q.getVert 1
    let u₂ : V := q.getVert (q.length - 1)
    have hadj₁ : T.Adj v u₁ := by
      have h0 : q.getVert 0 = v := SimpleGraph.Walk.getVert_zero q
      rw [← h0]
      exact q.adj_getVert_succ (by omega)
    have hadj₂ : T.Adj u₂ v := by
      have hend : q.getVert q.length = v := SimpleGraph.Walk.getVert_length q
      have hstep := q.adj_getVert_succ (i := q.length - 1) (by omega)
      have hidx : q.length - 1 + 1 = q.length := by omega
      rwa [hidx, hend] at hstep
    have hu₁_supp : u₁ ∈ p.support := by
      have h1 : u₁ ∈ q.support := SimpleGraph.Walk.getVert_mem_support q 1
      exact (SimpleGraph.Walk.mem_support_rotate_iff p v hv_supp).mp h1
    have hu₂_supp : u₂ ∈ p.support := by
      have h2 : u₂ ∈ q.support := SimpleGraph.Walk.getVert_mem_support q (q.length - 1)
      exact (SimpleGraph.Walk.mem_support_rotate_iff p v hv_supp).mp h2
    have hd₁ : G.dist r u₁ ≤ G.dist r v := hv_max u₁ (List.mem_toFinset.mpr hu₁_supp)
    have hd₂ : G.dist r u₂ ≤ G.dist r v := hv_max u₂ (List.mem_toFinset.mpr hu₂_supp)
    have hpar₁ : v ≠ r ∧ par v = u₁ := by
      rcases hadj₁ with h | ⟨hu₁r, heq⟩
      · exact h
      · have := hpar_dist hu₁r; rw [heq] at this; omega
    have hpar₂ : v ≠ r ∧ par v = u₂ := by
      rcases hadj₂.symm with h | ⟨hu₂r, heq⟩
      · exact h
      · have := hpar_dist hu₂r; rw [heq] at this; omega
    have hu_eq : u₁ = u₂ := hpar₁.2.symm.trans hpar₂.2
    -- In a simple cycle of length ≥ 3, `q.getVert 1 ≠ q.getVert (q.length - 1)`
    have hnd_tail : q.support.tail.Nodup := hq_cyc.support_nodup
    have hlen_tail : q.support.tail.length = q.length := by
      rw [List.length_tail, SimpleGraph.Walk.length_support]; omega
    have hget_tail : ∀ i : ℕ, (hi : i < q.support.tail.length) →
        q.support.tail[i]'hi = q.getVert (i + 1) := by
      intro i hi
      rw [List.getElem_tail, SimpleGraph.Walk.getVert_eq_support_getElem q (by omega)]
    have h0_lt : 0 < q.support.tail.length := by omega
    have hm_lt : q.length - 2 < q.support.tail.length := by omega
    have hidx_eq := (List.nodup_iff_injective_getElem.mp hnd_tail)
      (a₁ := ⟨0, h0_lt⟩) (a₂ := ⟨q.length - 2, hm_lt⟩) (by
        dsimp only
        rw [hget_tail 0 h0_lt, hget_tail (q.length - 2) hm_lt]
        have : q.length - 2 + 1 = q.length - 1 := by omega
        rw [this]; exact hu_eq)
    have h0_eq : (0 : ℕ) = q.length - 2 := congrArg Fin.val hidx_eq
    omega
  refine ⟨T, hTle, ⟨hTconn, hTacyc⟩, fun v ↦ ?_⟩
  obtain ⟨w, hw⟩ := hwalk (G.dist r v) v rfl
  exact ⟨w, hw.le.trans (hR v)⟩

end BFSSpanningTree

section TwoThirdsSeparator

private lemma isWagnerPlanar_induce {V : Type*} {G : SimpleGraph V}
    (hW : G.IsWagnerPlanar) (S : Set V) :
    (G.induce S).IsWagnerPlanar := by
  refine hW.of_isMinor ?_
  exact SimpleGraph.IsMinor.of_injective_of_adj (f := Subtype.val) Subtype.val_injective
    (fun _ _ h ↦ h)

private lemma dist_diff_le_one {V : Type*} {G : SimpleGraph V} (hG : G.Connected) (r : V)
    {u v : V} (huv : G.Adj u v) : G.dist r u ≤ G.dist r v + 1 := by
  obtain ⟨w, hw⟩ := hG.exists_walk_length_eq_dist r v
  have := G.dist_le (w.concat huv.symm)
  rw [SimpleGraph.Walk.length_concat, hw] at this
  exact this

private lemma disjoint_image_of_injective {α β : Type*} [DecidableEq β] {f : α → β}
    (hf : Function.Injective f) {s t : Finset α} (h : Disjoint s t) :
    Disjoint (s.image f) (t.image f) := by
  rw [Finset.disjoint_left]
  intro y hy1 hy2
  obtain ⟨x₁, hx₁, rfl⟩ := Finset.mem_image.mp hy1
  obtain ⟨x₂, hx₂, hEq⟩ := Finset.mem_image.mp hy2
  exact Finset.disjoint_left.mp h hx₁ (hf hEq ▸ hx₂)

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma exists_twoThirds_separator_of_isWagnerPlanar {G : SimpleGraph V}
    (hW : G.IsWagnerPlanar) :
    ∃ (A S B : Finset V),
      Disjoint A S ∧ Disjoint A B ∧ Disjoint S B ∧
      A ∪ S ∪ B = Finset.univ ∧
      (S.card : ℝ) ≤ 7 * Real.sqrt (Fintype.card V : ℝ) ∧
      3 * A.card ≤ 2 * Fintype.card V ∧
      3 * B.card ≤ 2 * Fintype.card V ∧
      ∀ u ∈ A, ∀ v ∈ B, ¬ G.Adj u v := by
  classical
  set n := Fintype.card V with hn_def
  by_cases hn49 : n ≤ 49
  · refine ⟨∅, Finset.univ, ∅, by simp, by simp, by simp, by simp, ?_, by simp, by simp, by simp⟩
    rw [Finset.card_univ, ← hn_def]
    have hsq : ((n : ℝ)) ^ 2 ≤ (7 * Real.sqrt (n : ℝ)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
      have hn49r : (n : ℝ) ≤ 49 := by exact_mod_cast hn49
      nlinarith [Nat.cast_nonneg (α := ℝ) n]
    nlinarith [Real.sqrt_nonneg (n : ℝ), Nat.cast_nonneg (α := ℝ) n]
  have hn50 : 50 ≤ n := by omega
  have hncard3 : 3 ≤ Nat.card V := by rw [Nat.card_eq_fintype_card]; omega
  obtain ⟨G₁, hGG₁, hW₁, h2₁⟩ := exists_twoConnected_isWagnerPlanar_sup hncard3 hW
  have hG₁_conn : G₁.Connected := by
    have hcard3 : 3 ≤ Fintype.card V := by omega
    have hconn' := ((SimpleGraph.isVertexConnected_two_iff_card G₁).mp h2₁).2
    have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    refine SimpleGraph.Connected.mk fun u v ↦ ?_
    by_cases huv : u = v
    · subst huv; exact .rfl
    · obtain ⟨z, hzu, hzv⟩ : ∃ z : V, z ≠ u ∧ z ≠ v := by
        have hlt : ({u, v} : Finset V).card < (Finset.univ : Finset V).card := by
          rw [Finset.card_pair huv, Finset.card_univ]; omega
        obtain ⟨z, _, hz⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz
        exact ⟨z, hz.1, hz.2⟩
      obtain ⟨p⟩ := hconn' z ⟨u, hzu.symm⟩ ⟨v, hzv.symm⟩
      exact ⟨p.map (SimpleGraph.Embedding.induce ({z}ᶜ : Set V)).toHom⟩
  obtain ⟨r⟩ := hG₁_conn.nonempty
  let d : V → ℕ := fun v ↦ G₁.dist r v
  let L : ℕ → Finset V := fun k ↦ Finset.univ.filter fun v ↦ d v = k
  set s := Nat.sqrt n with hs_def
  have hs7 : 7 ≤ s := by
    have : 7 ≤ Nat.sqrt 50 := Nat.le_sqrt.mpr (by omega)
    exact this.trans (Nat.sqrt_le_sqrt hn50)
  have hs_le_sqrt : (s : ℝ) ≤ Real.sqrt (n : ℝ) := by
    rw [Real.le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _), sq]
    exact_mod_cast Nat.sqrt_le n
  have hn_lt_s1 : n < (s + 1) * (s + 1) := Nat.lt_succ_sqrt n
  -- Helper: pigeonhole on any s + 1 consecutive BFS levels
  have hlevel_pig : ∀ a : ℕ, ∃ k : ℕ, a ≤ k ∧ k ≤ a + s ∧ (L k).card ≤ s := by
    intro a
    by_contra hall
    push Not at hall
    have hsum_ge : (s + 1) * (s + 1) ≤ ∑ j ∈ Finset.range (s + 1), (L (a + j)).card := by
      calc (s + 1) * (s + 1)
          = ∑ _j ∈ Finset.range (s + 1), (s + 1) := by simp
        _ ≤ ∑ j ∈ Finset.range (s + 1), (L (a + j)).card := by
            refine Finset.sum_le_sum fun j hj ↦ ?_
            have hjs : j ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
            exact hall (a + j) (by omega) (by omega)
    have hdisj : Set.PairwiseDisjoint (Finset.range (s + 1) : Set ℕ) (fun j ↦ L (a + j)) := by
      intro i _ j _ hij
      change Disjoint (L (a + i)) (L (a + j))
      rw [Finset.disjoint_left]
      intro v hvi hvj
      have h1 := (Finset.mem_filter.mp hvi).2
      have h2 := (Finset.mem_filter.mp hvj).2
      omega
    have hsum_le : ∑ j ∈ Finset.range (s + 1), (L (a + j)).card ≤ n := by
      rw [← Finset.card_biUnion hdisj, hn_def]
      exact Finset.card_le_univ _
    omega
  -- Median level l₁: smallest l with 2 * |{v | d v ≤ l}| > n
  have hex_l : ∃ l : ℕ, n < 2 * (Finset.univ.filter fun v : V ↦ d v ≤ l).card := by
    refine ⟨n, ?_⟩
    have hall : (Finset.univ.filter fun v : V ↦ d v ≤ n) = Finset.univ := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      obtain ⟨p, hp⟩ := hG₁_conn.exists_walk_length_eq_dist r v
      have hbp : p.bypass.length ≤ Fintype.card V := by
        have hlen := (SimpleGraph.Walk.bypass_isPath p).support_nodup.length_le_card
        rw [SimpleGraph.Walk.length_support] at hlen; omega
      have hdist_le : d v ≤ p.bypass.length := G₁.dist_le p.bypass
      omega
    rw [hall, Finset.card_univ]; omega
  let l₁ := Nat.find hex_l
  have hl₁_gt : n < 2 * (Finset.univ.filter fun v : V ↦ d v ≤ l₁).card := Nat.find_spec hex_l
  have hl₁_lt : ∀ l < l₁, 2 * (Finset.univ.filter fun v : V ↦ d v ≤ l).card ≤ n := fun l hl ↦
    Nat.le_of_not_lt (Nat.find_min hex_l hl)
  obtain ⟨l₂, hl₂_lo, hl₂_hi, hl₂_card⟩ := hlevel_pig (l₁ + 1)
  have hBot_le : 2 * (Finset.univ.filter fun v : V ↦ l₂ < d v).card ≤ n := by
    have hdisj : Disjoint (Finset.univ.filter fun v : V ↦ d v ≤ l₁)
        (Finset.univ.filter fun v : V ↦ l₂ < d v) := by
      rw [Finset.disjoint_left]
      intro v h1 h2
      have := (Finset.mem_filter.mp h1).2
      have := (Finset.mem_filter.mp h2).2
      omega
    have hsum := Finset.card_union_of_disjoint hdisj
    have hle : ((Finset.univ.filter fun v : V ↦ d v ≤ l₁) ∪
        (Finset.univ.filter fun v : V ↦ l₂ < d v)).card ≤ n := Finset.card_le_univ _
    omega
  -- Helper: any separator of G₁ is a separator of G
  have lift_adj : ∀ {A B : Finset V},
      (∀ u ∈ A, ∀ v ∈ B, ¬ G₁.Adj u v) → (∀ u ∈ A, ∀ v ∈ B, ¬ G.Adj u v) :=
    fun h u hu v hv huv ↦ h u hu v hv (hGG₁ huv)
  -- Helper: for any non-adjacent triple (X, Y, Z) with 3*|·| ≤ 2n and sum ≤ n, merge two
  have merge_three : ∀ (X Y Z S : Finset V),
      Disjoint X Y → Disjoint X Z → Disjoint Y Z →
      Disjoint X S → Disjoint Y S → Disjoint Z S →
      X ∪ Y ∪ Z ∪ S = Finset.univ →
      (S.card : ℝ) ≤ 7 * Real.sqrt (n : ℝ) →
      3 * X.card ≤ 2 * n → 3 * Y.card ≤ 2 * n → 3 * Z.card ≤ 2 * n →
      (∀ u ∈ X, ∀ v ∈ Y, ¬ G₁.Adj u v) →
      (∀ u ∈ X, ∀ v ∈ Z, ¬ G₁.Adj u v) →
      (∀ u ∈ Y, ∀ v ∈ Z, ¬ G₁.Adj u v) →
      ∃ (A S' B : Finset V),
        Disjoint A S' ∧ Disjoint A B ∧ Disjoint S' B ∧
        A ∪ S' ∪ B = Finset.univ ∧ (S'.card : ℝ) ≤ 7 * Real.sqrt (n : ℝ) ∧
        3 * A.card ≤ 2 * n ∧ 3 * B.card ≤ 2 * n ∧ ∀ u ∈ A, ∀ v ∈ B, ¬ G.Adj u v := by
    intro X Y Z S hXY hXZ hYZ hXS hYS hZS hun hSc hX hY hZ haXY haXZ haYZ
    have htot : X.card + Y.card + Z.card ≤ n := by
      have h1 : (X ∪ Y ∪ Z).card = X.card + Y.card + Z.card := by
        rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hXZ, hYZ⟩),
          Finset.card_union_of_disjoint hXY]
      rw [← h1, hn_def]; exact Finset.card_le_univ _
    by_cases h1 : X.card ≤ Z.card ∧ Y.card ≤ Z.card
    · refine ⟨X ∪ Y, S, Z, Finset.disjoint_union_left.mpr ⟨hXS, hYS⟩,
        Finset.disjoint_union_left.mpr ⟨hXZ, hYZ⟩, hZS.symm, ?_, hSc, ?_, hZ,
        lift_adj fun u hu v hv ↦ ?_⟩
      · ext v; simp only [Finset.mem_union, Finset.mem_univ, iff_true]
        have := (Finset.ext_iff.mp hun v).mpr (Finset.mem_univ v)
        simp only [Finset.mem_union] at this; tauto
      · rw [Finset.card_union_of_disjoint hXY]; omega
      · rcases Finset.mem_union.mp hu with h | h
        · exact haXZ u h v hv
        · exact haYZ u h v hv
    · by_cases h2 : X.card ≤ Y.card ∧ Z.card ≤ Y.card
      · refine ⟨X ∪ Z, S, Y, Finset.disjoint_union_left.mpr ⟨hXS, hZS⟩,
          Finset.disjoint_union_left.mpr ⟨hXY, hYZ.symm⟩, hYS.symm, ?_, hSc, ?_, hY,
          lift_adj fun u hu v hv ↦ ?_⟩
        · ext v; simp only [Finset.mem_union, Finset.mem_univ, iff_true]
          have := (Finset.ext_iff.mp hun v).mpr (Finset.mem_univ v)
          simp only [Finset.mem_union] at this; tauto
        · rw [Finset.card_union_of_disjoint hXZ]; omega
        · rcases Finset.mem_union.mp hu with h | h
          · exact haXY u h v hv
          · exact fun hadj ↦ haYZ v hv u h hadj.symm
      · refine ⟨Y ∪ Z, S, X, Finset.disjoint_union_left.mpr ⟨hYS, hZS⟩,
          Finset.disjoint_union_left.mpr ⟨hXY.symm, hXZ.symm⟩, hXS.symm, ?_, hSc, ?_, hX,
          lift_adj fun u hu v hv ↦ ?_⟩
        · ext v; simp only [Finset.mem_union, Finset.mem_univ, iff_true]
          have := (Finset.ext_iff.mp hun v).mpr (Finset.mem_univ v)
          simp only [Finset.mem_union] at this; tauto
        · rw [Finset.card_union_of_disjoint hYZ]; omega
        · rcases Finset.mem_union.mp hu with h | h
          · exact fun hadj ↦ haXY v hv u h hadj.symm
          · exact fun hadj ↦ haXZ v hv u h hadj.symm
  -- Helper: lift a balanced separator of Mid (size > 2n/3) back to V
  have finish_from_mid : ∀ (Cuts Top Mid Bot : Finset V),
      Disjoint Top Cuts → Disjoint Mid Cuts → Disjoint Bot Cuts →
      Disjoint Top Mid → Disjoint Top Bot → Disjoint Mid Bot →
      Top ∪ Mid ∪ Bot ∪ Cuts = Finset.univ →
      2 * n < 3 * Mid.card →
      (∀ u ∈ Top, ∀ v ∈ Mid, ¬ G₁.Adj u v) →
      (∀ u ∈ Bot, ∀ v ∈ Mid, ¬ G₁.Adj u v) →
      ∀ (A₁ S₁ B₁ : Finset V),
        A₁ ⊆ Mid → S₁ ⊆ Mid → B₁ ⊆ Mid →
        Disjoint A₁ S₁ → Disjoint A₁ B₁ → Disjoint S₁ B₁ →
        A₁ ∪ S₁ ∪ B₁ = Mid →
        ((Cuts ∪ S₁).card : ℝ) ≤ 7 * Real.sqrt (n : ℝ) →
        3 * A₁.card ≤ 2 * Mid.card → 3 * B₁.card ≤ 2 * Mid.card →
        (∀ u ∈ A₁, ∀ v ∈ B₁, ¬ G₁.Adj u v) →
        ∃ (A S B : Finset V),
          Disjoint A S ∧ Disjoint A B ∧ Disjoint S B ∧
          A ∪ S ∪ B = Finset.univ ∧ (S.card : ℝ) ≤ 7 * Real.sqrt (n : ℝ) ∧
          3 * A.card ≤ 2 * n ∧ 3 * B.card ≤ 2 * n ∧ ∀ u ∈ A, ∀ v ∈ B, ¬ G.Adj u v := by
    intro Cuts Top Mid Bot hTC hMC hBC hTM hTB hMB hun hMid_big haTM haBM
      A₁ S₁ B₁ hA₁M hS₁M hB₁M hAS hAB hSB hM_un hS_card hA₁_le hB₁_le haAB
    have hTB_sum : (Top ∪ Bot).card + Mid.card ≤ n := by
      have hdisj : Disjoint (Top ∪ Bot) Mid := Finset.disjoint_union_left.mpr ⟨hTM, hMB.symm⟩
      rw [← Finset.card_union_of_disjoint hdisj, hn_def]
      exact Finset.card_le_univ _
    have hMid_le : Mid.card ≤ n := Finset.card_le_univ _
    have hA₁B₁_sum : A₁.card + B₁.card ≤ Mid.card := by
      rw [← Finset.card_union_of_disjoint hAB]
      exact Finset.card_le_card (Finset.union_subset hA₁M hB₁M)
    have hdisj_TB_M : Disjoint (Top ∪ Bot) Mid := Finset.disjoint_union_left.mpr ⟨hTM, hMB.symm⟩
    have hdisj_TB_C : Disjoint (Top ∪ Bot) Cuts := Finset.disjoint_union_left.mpr ⟨hTC, hBC⟩
    by_cases hcmp : A₁.card ≤ B₁.card
    · refine ⟨A₁ ∪ (Top ∪ Bot), Cuts ∪ S₁, B₁, ?_, ?_, ?_, ?_, hS_card, ?_, ?_,
        lift_adj fun u hu v hv ↦ ?_⟩
      · exact Finset.disjoint_union_left.mpr
          ⟨Finset.disjoint_union_right.mpr ⟨Finset.disjoint_of_subset_left hA₁M hMC, hAS⟩,
           Finset.disjoint_union_right.mpr
             ⟨hdisj_TB_C, Finset.disjoint_of_subset_right hS₁M hdisj_TB_M⟩⟩
      · exact Finset.disjoint_union_left.mpr
          ⟨hAB, Finset.disjoint_of_subset_right hB₁M hdisj_TB_M⟩
      · exact Finset.disjoint_union_left.mpr
          ⟨Finset.disjoint_of_subset_right hB₁M hMC.symm, hSB⟩
      · ext v; simp only [Finset.mem_union, Finset.mem_univ, iff_true]
        have hv := (Finset.ext_iff.mp hun v).mpr (Finset.mem_univ v)
        simp only [Finset.mem_union] at hv
        rcases hv with ((hT | hM) | hB) | hC
        · left; left; right; left; exact hT
        · rw [← hM_un] at hM; simp only [Finset.mem_union] at hM; tauto
        · left; left; right; right; exact hB
        · left; right; left; exact hC
      · rw [Finset.card_union_of_disjoint (Finset.disjoint_of_subset_left hA₁M hdisj_TB_M.symm)]
        omega
      · omega
      · rcases Finset.mem_union.mp hu with h | h
        · exact haAB u h v hv
        · rcases Finset.mem_union.mp h with hT | hB
          · exact haTM u hT v (hB₁M hv)
          · exact haBM u hB v (hB₁M hv)
    · refine ⟨A₁, Cuts ∪ S₁, B₁ ∪ (Top ∪ Bot), ?_, ?_, ?_, ?_, hS_card, ?_, ?_,
        lift_adj fun u hu v hv ↦ ?_⟩
      · exact Finset.disjoint_union_right.mpr ⟨Finset.disjoint_of_subset_left hA₁M hMC, hAS⟩
      · exact Finset.disjoint_union_right.mpr
          ⟨hAB, Finset.disjoint_of_subset_left hA₁M hdisj_TB_M.symm⟩
      · exact Finset.disjoint_union_right.mpr
          ⟨Finset.disjoint_union_left.mpr ⟨Finset.disjoint_of_subset_right hB₁M hMC.symm, hSB⟩,
           Finset.disjoint_union_left.mpr
             ⟨hdisj_TB_C.symm, Finset.disjoint_of_subset_left hS₁M hdisj_TB_M.symm⟩⟩
      · ext v; simp only [Finset.mem_union, Finset.mem_univ, iff_true]
        have hv := (Finset.ext_iff.mp hun v).mpr (Finset.mem_univ v)
        simp only [Finset.mem_union] at hv
        rcases hv with ((hT | hM) | hB) | hC
        · right; right; left; exact hT
        · rw [← hM_un] at hM; simp only [Finset.mem_union] at hM; tauto
        · right; right; right; exact hB
        · left; right; left; exact hC
      · omega
      · rw [Finset.card_union_of_disjoint (Finset.disjoint_of_subset_left hB₁M hdisj_TB_M.symm)]
        omega
      · rcases Finset.mem_union.mp hv with h | h
        · exact haAB u hu v h
        · rcases Finset.mem_union.mp h with hT | hB
          · exact fun hadj ↦ haTM v hT u (hA₁M hu) hadj.symm
          · exact fun hadj ↦ haBM v hB u (hA₁M hu) hadj.symm
  -- Split on whether l₁ < s (no lower level cut needed) or s ≤ l₁ (super-root contraction)
  by_cases hl₁_small : l₁ < s
  · let Cuts : Finset V := L l₂
    let Mid : Finset V := Finset.univ.filter fun v ↦ d v < l₂
    let Bot : Finset V := Finset.univ.filter fun v ↦ l₂ < d v
    have hMC : Disjoint Mid Cuts := Finset.disjoint_left.mpr fun v h1 h2 ↦ by
      have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
    have hBC : Disjoint Bot Cuts := Finset.disjoint_left.mpr fun v h1 h2 ↦ by
      have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
    have hMB : Disjoint Mid Bot := Finset.disjoint_left.mpr fun v h1 h2 ↦ by
      have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
    have hun : ∅ ∪ Mid ∪ Bot ∪ Cuts = Finset.univ := by
      ext v; simp only [Finset.empty_union, Finset.mem_union, Finset.mem_univ, iff_true,
        Mid, Bot, Cuts, L, Finset.mem_filter, true_and]; omega
    have haBM : ∀ u ∈ Bot, ∀ v ∈ Mid, ¬ G₁.Adj u v := fun u hu v hv huv ↦ by
      have h1 : l₂ < G₁.dist r u := (Finset.mem_filter.mp hu).2
      have h2 : G₁.dist r v < l₂ := (Finset.mem_filter.mp hv).2
      have := dist_diff_le_one hG₁_conn r huv
      omega
    have hBot_le' : 2 * Bot.card ≤ n := hBot_le
    by_cases hMid_le : 3 * Mid.card ≤ 2 * n
    · refine merge_three ∅ Mid Bot Cuts (by simp) (by simp) hMB (by simp) hMC hBC hun ?_
        (by simp) hMid_le (by omega) (by simp) (by simp)
        (fun u hu v hv hadj ↦ haBM v hv u hu hadj.symm)
      calc (Cuts.card : ℝ) ≤ (s : ℝ) := by exact_mod_cast hl₂_card
        _ ≤ 7 * Real.sqrt (n : ℝ) := by linarith [Real.sqrt_nonneg (n : ℝ)]
    · push Not at hMid_le
      have hMid_ge3 : 3 ≤ Fintype.card {v : V // v ∈ Mid} := by
        rw [Fintype.card_coe]; omega
      let GM := G₁.induce (Mid : Set V)
      have hGM_W : GM.IsWagnerPlanar := isWagnerPlanar_induce hW₁ (Mid : Set V)
      have hr_Mid : r ∈ Mid := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        change G₁.dist r r < l₂; simp; omega⟩
      have hGM_dist : ∀ u : {v : V // v ∈ Mid},
          ∃ w : GM.Walk ⟨r, hr_Mid⟩ u, w.length ≤ 2 * s := by
        intro u
        have hu_lt : d u.1 < l₂ := (Finset.mem_filter.mp u.2).2
        have hrec : ∀ k : ℕ, ∀ x : V, (hx : x ∈ Mid) → d x = k →
            ∃ w : GM.Walk ⟨r, hr_Mid⟩ ⟨x, hx⟩, w.length ≤ k := by
          intro k
          induction k with
          | zero =>
            intro x hx hdx
            have hxr : r = x := hG₁_conn.dist_eq_zero_iff.mp hdx
            subst hxr; exact ⟨.nil, le_rfl⟩
          | succ m ih =>
            intro x hx hdx
            have hxr : x ≠ r := fun h ↦ by subst h; simp [d] at hdx
            obtain ⟨y, hxy, hdy⟩ := exists_parent_dist hG₁_conn r x hxr
            have hdx' : G₁.dist r x = m + 1 := hdx
            have hx_lt : G₁.dist r x < l₂ := (Finset.mem_filter.mp hx).2
            have hy_Mid : y ∈ Mid := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              change G₁.dist r y < l₂; omega⟩
            obtain ⟨w, hw⟩ := ih y hy_Mid (by change G₁.dist r y = m; omega)
            have hadj : GM.Adj ⟨y, hy_Mid⟩ ⟨x, hx⟩ := hxy.symm
            exact ⟨w.concat hadj, by rw [SimpleGraph.Walk.length_concat]; omega⟩
        obtain ⟨w, hw⟩ := hrec (d u.1) u.1 u.2 rfl
        exact ⟨w, hw.trans (by omega)⟩
      have hGM_conn : GM.Connected := by
        have : Nonempty {v : V // v ∈ Mid} := ⟨⟨r, hr_Mid⟩⟩
        refine SimpleGraph.Connected.mk fun a b ↦ ?_
        obtain ⟨wa, _⟩ := hGM_dist a
        obtain ⟨wb, _⟩ := hGM_dist b
        exact ⟨wa.reverse.append wb⟩
      obtain ⟨T, hTle, hT, hTR⟩ := exists_bfs_spanning_tree hGM_conn ⟨r, hr_Mid⟩ (2 * s) fun u ↦ by
        obtain ⟨w, hw⟩ := hGM_dist u; exact (GM.dist_le w).trans hw
      obtain ⟨H, M, hGMH, h2H, htri⟩ := exists_triangulated_planarMap hMid_ge3 hGM_W
      obtain ⟨AM, SM, BM, hAS, hAB, hSB, hM_un, hSM_card, hAM_w, hBM_w, haAB⟩ :=
        exists_fundamental_cycle_separator h2H M htri (hTle.trans hGMH) hT ⟨r, hr_Mid⟩ (2 * s) hTR
          (fun _ ↦ 1)
      let A₁ := AM.image Subtype.val
      let S₁ := SM.image Subtype.val
      let B₁ := BM.image Subtype.val
      have hcardA : A₁.card = AM.card := Finset.card_image_of_injective _ Subtype.val_injective
      have hcardS : S₁.card = SM.card := Finset.card_image_of_injective _ Subtype.val_injective
      have hcardB : B₁.card = BM.card := Finset.card_image_of_injective _ Subtype.val_injective
      have hMid_wt : (∑ _ : {v : V // v ∈ Mid}, (1 : ℕ)) = Mid.card := by simp
      rw [Finset.sum_const, smul_eq_mul, mul_one, hMid_wt] at hAM_w hBM_w
      refine finish_from_mid Cuts ∅ Mid Bot (by simp) hMC hBC (by simp) (by simp) hMB hun hMid_le
        (by simp) haBM A₁ S₁ B₁ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (by omega) (by omega) ?_
      · intro v hv; obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hv; exact x.2
      · intro v hv; obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hv; exact x.2
      · intro v hv; obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hv; exact x.2
      · exact disjoint_image_of_injective Subtype.val_injective hAS
      · exact disjoint_image_of_injective Subtype.val_injective hAB
      · exact disjoint_image_of_injective Subtype.val_injective hSB
      · ext v
        simp only [A₁, S₁, B₁, Finset.mem_union, Finset.mem_image]
        constructor
        · rintro ((⟨x, _, rfl⟩ | ⟨x, _, rfl⟩) | ⟨x, _, rfl⟩) <;> exact x.2
        · intro hv
          have hm := (Finset.ext_iff.mp hM_un ⟨v, hv⟩).mpr (Finset.mem_univ _)
          simp only [Finset.mem_union] at hm
          rcases hm with (h | h) | h
          · left; left; exact ⟨⟨v, hv⟩, h, rfl⟩
          · left; right; exact ⟨⟨v, hv⟩, h, rfl⟩
          · right; exact ⟨⟨v, hv⟩, h, rfl⟩
      · have hCuts_card : Cuts.card ≤ s := hl₂_card
        have hle_nat : (Cuts ∪ S₁).card ≤ 5 * s + 1 := by
          calc (Cuts ∪ S₁).card ≤ Cuts.card + S₁.card := Finset.card_union_le _ _
            _ ≤ s + (2 * (2 * s) + 1) := by omega
            _ = 5 * s + 1 := by omega
        have hle7 : (Cuts ∪ S₁).card ≤ 7 * s := by omega
        calc ((Cuts ∪ S₁).card : ℝ) ≤ (7 * s : ℕ) := by exact_mod_cast hle7
          _ = 7 * (s : ℝ) := by push_cast; rfl
          _ ≤ 7 * Real.sqrt (n : ℝ) := by linarith
      · intro u hu v hv huv
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hv
        exact haAB x hx y hy (hGMH huv)
  · -- Case s ≤ l₁: pick l₀ ∈ [l₁ - s, l₁] and contract {d ≤ l₀} into a super-root
    push Not at hl₁_small
    obtain ⟨l₀, hl₀_lo, hl₀_hi, hl₀_card⟩ := hlevel_pig (l₁ - s)
    have hl₀_le_l₁ : l₀ ≤ l₁ := by omega
    let Cuts : Finset V := L l₀ ∪ L l₂
    let Top : Finset V := Finset.univ.filter fun v ↦ d v < l₀
    let Mid : Finset V := Finset.univ.filter fun v ↦ l₀ < d v ∧ d v < l₂
    let Bot : Finset V := Finset.univ.filter fun v ↦ l₂ < d v
    have hTop_le : 2 * Top.card ≤ n := by
      by_cases hl₀0 : l₀ = 0
      · have hemp : Top = ∅ := by ext v; simp [Top, hl₀0]
        rw [hemp]; simp
      · have hsub : Top ⊆ Finset.univ.filter fun v : V ↦ d v ≤ l₀ - 1 := by
          intro v hv
          simp only [Top, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
          omega
        exact (Nat.mul_le_mul_left 2 (Finset.card_le_card hsub)).trans
          (hl₁_lt (l₀ - 1) (by omega))
    have hTC : Disjoint Top Cuts := Finset.disjoint_left.mpr fun v h1 h2 ↦ by
      have := (Finset.mem_filter.mp h1).2
      rcases Finset.mem_union.mp h2 with h | h <;>
        have := (Finset.mem_filter.mp h).2 <;> omega
    have hMC : Disjoint Mid Cuts := Finset.disjoint_left.mpr fun v h1 h2 ↦ by
      have := (Finset.mem_filter.mp h1).2
      rcases Finset.mem_union.mp h2 with h | h <;>
        have := (Finset.mem_filter.mp h).2 <;> omega
    have hBC : Disjoint Bot Cuts := Finset.disjoint_left.mpr fun v h1 h2 ↦ by
      have := (Finset.mem_filter.mp h1).2
      rcases Finset.mem_union.mp h2 with h | h <;>
        have := (Finset.mem_filter.mp h).2 <;> omega
    have hTM : Disjoint Top Mid := Finset.disjoint_left.mpr fun v h1 h2 ↦ by
      have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
    have hTB : Disjoint Top Bot := Finset.disjoint_left.mpr fun v h1 h2 ↦ by
      have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
    have hMB : Disjoint Mid Bot := Finset.disjoint_left.mpr fun v h1 h2 ↦ by
      have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
    have hun : Top ∪ Mid ∪ Bot ∪ Cuts = Finset.univ := by
      ext v; simp only [Finset.mem_union, Finset.mem_univ, iff_true, Top, Mid, Bot, Cuts, L,
        Finset.mem_filter, true_and]; omega
    have haTM : ∀ u ∈ Top, ∀ v ∈ Mid, ¬ G₁.Adj u v := fun u hu v hv huv ↦ by
      have h1 : G₁.dist r u < l₀ := (Finset.mem_filter.mp hu).2
      have h2 : l₀ < G₁.dist r v ∧ G₁.dist r v < l₂ := (Finset.mem_filter.mp hv).2
      have := dist_diff_le_one hG₁_conn r huv.symm
      omega
    have haTB : ∀ u ∈ Top, ∀ v ∈ Bot, ¬ G₁.Adj u v := fun u hu v hv huv ↦ by
      have h1 : G₁.dist r u < l₀ := (Finset.mem_filter.mp hu).2
      have h2 : l₂ < G₁.dist r v := (Finset.mem_filter.mp hv).2
      have := dist_diff_le_one hG₁_conn r huv.symm
      omega
    have haBM : ∀ u ∈ Bot, ∀ v ∈ Mid, ¬ G₁.Adj u v := fun u hu v hv huv ↦ by
      have h1 : l₂ < G₁.dist r u := (Finset.mem_filter.mp hu).2
      have h2 : l₀ < G₁.dist r v ∧ G₁.dist r v < l₂ := (Finset.mem_filter.mp hv).2
      have := dist_diff_le_one hG₁_conn r huv
      omega
    have hBot_le' : 2 * Bot.card ≤ n := hBot_le
    have hCuts_le : Cuts.card ≤ 2 * s := (Finset.card_union_le _ _).trans (by omega)
    by_cases hMid_le : 3 * Mid.card ≤ 2 * n
    · refine merge_three Top Mid Bot Cuts hTM hTB hMB hTC hMC hBC hun ?_
        (by omega) hMid_le (by omega) haTM haTB (fun u hu v hv hadj ↦ haBM v hv u hu hadj.symm)
      calc (Cuts.card : ℝ) ≤ (2 * s : ℕ) := by exact_mod_cast hCuts_le
        _ = 2 * (s : ℝ) := by push_cast; rfl
        _ ≤ 7 * Real.sqrt (n : ℝ) := by linarith [Real.sqrt_nonneg (n : ℝ)]
    · push Not at hMid_le
      -- Contract U = {v | d v ≤ l₀} into super-root `none`
      let MidT := {v : V // v ∈ Mid}
      let GM : SimpleGraph (Option MidT) :=
        { Adj := fun x y ↦ match x, y with
            | none, none => False
            | none, some u => ∃ w : V, d w ≤ l₀ ∧ G₁.Adj w u.1
            | some u, none => ∃ w : V, d w ≤ l₀ ∧ G₁.Adj w u.1
            | some u, some v => G₁.Adj u.1 v.1
          symm := ⟨fun x y h ↦ match x, y with
            | none, none => h
            | none, some _ => h
            | some _, none => h
            | some _, some _ => h.symm⟩
          loopless := ⟨fun x h ↦ match x with
            | none => h
            | some u => G₁.loopless.irrefl u.1 h⟩ }
      have hGM_minor : SimpleGraph.IsMinor GM G₁ := by
        rw [SimpleGraph.isMinor_iff]
        let branch : Option MidT → Set V := fun x ↦ match x with
          | none => {v : V | d v ≤ l₀}
          | some u => {u.1}
        refine ⟨branch, ?_, ?_, ?_, ?_⟩
        · rintro (_ | u)
          · exact ⟨r, by change G₁.dist r r ≤ l₀; simp⟩
          · exact ⟨u.1, rfl⟩
        · rintro (_ | u)
          · have hrU : r ∈ branch none := by change G₁.dist r r ≤ l₀; simp
            have hwalkU : ∀ k : ℕ, ∀ x : V, (hx : d x ≤ l₀) → d x = k →
                (G₁.induce (branch none)).Reachable ⟨r, hrU⟩ ⟨x, hx⟩ := by
              intro k
              induction k with
              | zero =>
                intro x hx hdx
                have hxr : r = x := hG₁_conn.dist_eq_zero_iff.mp hdx
                subst hxr; exact .rfl
              | succ m ih =>
                intro x hx hdx
                have hxr : x ≠ r := fun h ↦ by subst h; simp [d] at hdx
                obtain ⟨y, hxy, hdy⟩ := exists_parent_dist hG₁_conn r x hxr
                have hdx' : G₁.dist r x = m + 1 := hdx
                have hx' : G₁.dist r x ≤ l₀ := hx
                have hyU : d y ≤ l₀ := by change G₁.dist r y ≤ l₀; omega
                have hadj : (G₁.induce (branch none)).Adj ⟨y, hyU⟩ ⟨x, hx⟩ := hxy.symm
                exact (ih y hyU (by change G₁.dist r y = m; omega)).trans
                  (SimpleGraph.Adj.reachable hadj)
            have : Nonempty (branch none) := ⟨⟨r, hrU⟩⟩
            refine SimpleGraph.Connected.mk fun a b ↦
              (hwalkU (d a.1) a.1 a.2 rfl).symm.trans (hwalkU (d b.1) b.1 b.2 rfl)
          · have : Nonempty (branch (some u)) := ⟨⟨u.1, rfl⟩⟩
            refine SimpleGraph.Connected.mk fun a b ↦ by
              have ha : a.1 = u.1 := a.2
              have hb : b.1 = u.1 := b.2
              have : a = b := Subtype.ext (ha.trans hb.symm)
              rw [this]
        · rintro (_ | u) (_ | v) hne
          · exact False.elim (hne rfl)
          · rw [Set.disjoint_singleton_right]
            have := (Finset.mem_filter.mp v.2).2; change ¬ d v.1 ≤ l₀; omega
          · rw [Set.disjoint_singleton_left]
            have := (Finset.mem_filter.mp u.2).2; change ¬ d u.1 ≤ l₀; omega
          · rw [Set.disjoint_singleton]
            exact fun h ↦ hne (congrArg some (Subtype.ext h))
        · rintro (_ | u) (_ | v) hadj
          · exact False.elim hadj
          · obtain ⟨w, hw, hwu⟩ := hadj
            exact ⟨w, hw, v.1, rfl, hwu⟩
          · obtain ⟨w, hw, hwu⟩ := hadj
            exact ⟨u.1, rfl, w, hw, hwu.symm⟩
          · exact ⟨u.1, rfl, v.1, rfl, hadj⟩
      have hGM_W : GM.IsWagnerPlanar := hW₁.of_isMinor hGM_minor
      have hGM_dist : ∀ x : Option MidT, ∃ w : GM.Walk none x, w.length ≤ 2 * s := by
        rintro (_ | u)
        · exact ⟨.nil, Nat.zero_le _⟩
        · have hu := (Finset.mem_filter.mp u.2).2
          have hrec : ∀ k : ℕ, ∀ v : V, (hv : v ∈ Mid) → d v = l₀ + k →
              ∃ w : GM.Walk none (some ⟨v, hv⟩), w.length ≤ k := by
            intro k
            induction k with
            | zero =>
              intro v hv hdv
              have := (Finset.mem_filter.mp hv).2; omega
            | succ m ih =>
              intro v hv hdv
              have hvr : v ≠ r := fun h ↦ by subst h; simp [d] at hdv
              obtain ⟨y, hvy, hdy⟩ := exists_parent_dist hG₁_conn r v hvr
              have hdv' : G₁.dist r v = l₀ + (m + 1) := hdv
              have hv' : l₀ < G₁.dist r v ∧ G₁.dist r v < l₂ := (Finset.mem_filter.mp hv).2
              by_cases hm0 : m = 0
              · subst hm0
                have hadj : GM.Adj none (some ⟨v, hv⟩) := ⟨y, by change G₁.dist r y ≤ l₀; omega,
                  hvy.symm⟩
                exact ⟨SimpleGraph.Walk.cons hadj .nil, le_rfl⟩
              · have hyMid : y ∈ Mid := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                  change l₀ < G₁.dist r y ∧ G₁.dist r y < l₂
                  omega⟩
                obtain ⟨w, hw⟩ := ih y hyMid (by change G₁.dist r y = l₀ + m; omega)
                have hadj : GM.Adj (some ⟨y, hyMid⟩) (some ⟨v, hv⟩) := hvy.symm
                exact ⟨w.concat hadj, by rw [SimpleGraph.Walk.length_concat]; omega⟩
          obtain ⟨w, hw⟩ := hrec (d u.1 - l₀) u.1 u.2 (by omega)
          exact ⟨w, hw.trans (by omega)⟩
      have hGM_conn : GM.Connected := by
        have : Nonempty (Option MidT) := ⟨none⟩
        refine SimpleGraph.Connected.mk fun a b ↦ ?_
        obtain ⟨wa, _⟩ := hGM_dist a
        obtain ⟨wb, _⟩ := hGM_dist b
        exact ⟨wa.reverse.append wb⟩
      have hcard_opt : 3 ≤ Fintype.card (Option MidT) := by
        rw [Fintype.card_option, Fintype.card_coe]; omega
      obtain ⟨T, hTle, hT, hTR⟩ := exists_bfs_spanning_tree hGM_conn none (2 * s) fun x ↦ by
        obtain ⟨w, hw⟩ := hGM_dist x; exact (GM.dist_le w).trans hw
      obtain ⟨H, M, hGMH, h2H, htri⟩ := exists_triangulated_planarMap hcard_opt hGM_W
      let wt : Option MidT → ℕ := fun x ↦ match x with | none => 0 | some _ => 1
      obtain ⟨AM, SM, BM, hAS, hAB, hSB, hM_un, hSM_card, hAM_w, hBM_w, haAB⟩ :=
        exists_fundamental_cycle_separator h2H M htri (hTle.trans hGMH) hT none (2 * s) hTR wt
      have hW_eq : ∑ x : Option MidT, wt x = Mid.card := by
        rw [Fintype.sum_option]; simp [wt, MidT]
      let A₁ : Finset V := Mid.filter fun v ↦ ∃ h : v ∈ Mid, some ⟨v, h⟩ ∈ AM
      let S₁ : Finset V := Mid.filter fun v ↦ ∃ h : v ∈ Mid, some ⟨v, h⟩ ∈ SM
      let B₁ : Finset V := Mid.filter fun v ↦ ∃ h : v ∈ Mid, some ⟨v, h⟩ ∈ BM
      have hwt_card : ∀ (Q : Finset (Option MidT)),
          (Mid.filter fun v ↦ ∃ h : v ∈ Mid, some ⟨v, h⟩ ∈ Q).card = ∑ x ∈ Q, wt x := by
        intro Q
        have hsum : ∑ x ∈ Q, wt x = (Q.filter fun x ↦ x.isSome).card := by
          rw [Finset.card_filter]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          cases x <;> simp [wt]
        rw [hsum]
        refine Finset.card_bij (fun v hv ↦ some ⟨v, (Finset.mem_filter.mp hv).1⟩) ?_ ?_ ?_
        · intro v hv
          obtain ⟨hvM, _, hmem⟩ := Finset.mem_filter.mp hv
          exact Finset.mem_filter.mpr ⟨hmem, rfl⟩
        · intro _ _ _ _ h
          exact congrArg (fun x : Option MidT ↦ match x with | none => r | some y => y.1) h
        · intro x hx
          obtain ⟨hxQ, hsome⟩ := Finset.mem_filter.mp hx
          cases x with
          | none => simp at hsome
          | some u =>
            exact ⟨u.1, Finset.mem_filter.mpr ⟨u.2, u.2, hxQ⟩, rfl⟩
      have hcardA : A₁.card = ∑ x ∈ AM, wt x := hwt_card AM
      have hcardS : S₁.card ≤ SM.card := by
        rw [hwt_card SM]
        calc ∑ x ∈ SM, wt x ≤ ∑ _x ∈ SM, 1 := Finset.sum_le_sum fun x _ ↦ by cases x <;> simp [wt]
          _ = SM.card := by simp
      have hcardB : B₁.card = ∑ x ∈ BM, wt x := hwt_card BM
      rw [hW_eq] at hAM_w hBM_w
      refine finish_from_mid Cuts Top Mid Bot hTC hMC hBC hTM hTB hMB hun hMid_le haTM haBM
        A₁ S₁ B₁ (Finset.filter_subset _ _) (Finset.filter_subset _ _) (Finset.filter_subset _ _)
        ?_ ?_ ?_ ?_ ?_ (by omega) (by omega) ?_
      · exact Finset.disjoint_left.mpr fun v h1 h2 ↦ by
          obtain ⟨_, hv, hA⟩ := Finset.mem_filter.mp h1
          obtain ⟨_, _, hS⟩ := Finset.mem_filter.mp h2
          exact Finset.disjoint_left.mp hAS hA hS
      · exact Finset.disjoint_left.mpr fun v h1 h2 ↦ by
          obtain ⟨_, hv, hA⟩ := Finset.mem_filter.mp h1
          obtain ⟨_, _, hB⟩ := Finset.mem_filter.mp h2
          exact Finset.disjoint_left.mp hAB hA hB
      · exact Finset.disjoint_left.mpr fun v h1 h2 ↦ by
          obtain ⟨_, hv, hS⟩ := Finset.mem_filter.mp h1
          obtain ⟨_, _, hB⟩ := Finset.mem_filter.mp h2
          exact Finset.disjoint_left.mp hSB hS hB
      · ext v
        simp only [A₁, S₁, B₁, Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
        · intro hv
          have hm := (Finset.ext_iff.mp hM_un (some ⟨v, hv⟩)).mpr (Finset.mem_univ _)
          simp only [Finset.mem_union] at hm
          rcases hm with (h | h) | h
          · left; left; exact ⟨hv, hv, h⟩
          · left; right; exact ⟨hv, hv, h⟩
          · right; exact ⟨hv, hv, h⟩
      · have hle_nat : (Cuts ∪ S₁).card ≤ 6 * s + 1 := by
          calc (Cuts ∪ S₁).card ≤ Cuts.card + S₁.card := Finset.card_union_le _ _
            _ ≤ 2 * s + (2 * (2 * s) + 1) := by omega
            _ = 6 * s + 1 := by omega
        have hle7 : (Cuts ∪ S₁).card ≤ 7 * s := by omega
        calc ((Cuts ∪ S₁).card : ℝ) ≤ (7 * s : ℕ) := by exact_mod_cast hle7
          _ = 7 * (s : ℝ) := by push_cast; rfl
          _ ≤ 7 * Real.sqrt (n : ℝ) := by linarith
      · intro u hu v hv huv
        obtain ⟨_, huM, hA⟩ := Finset.mem_filter.mp hu
        obtain ⟨_, hvM, hB⟩ := Finset.mem_filter.mp hv
        exact haAB (some ⟨u, huM⟩) hA (some ⟨v, hvM⟩) hB (hGMH huv)

end TwoThirdsSeparator

section HalfSeparator

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma half_separator_aux {G : SimpleGraph V} (hW : G.IsWagnerPlanar) :
    ∀ (m : ℕ) (A B S R : Finset V),
      R.card ≤ m →
      Disjoint A B → Disjoint A S → Disjoint A R →
      Disjoint B S → Disjoint B R → Disjoint S R →
      A ∪ B ∪ S ∪ R = Finset.univ →
      2 * A.card ≤ Fintype.card V → 2 * B.card ≤ Fintype.card V →
      (∀ u ∈ A, ∀ v ∈ B, ¬ G.Adj u v) →
      (∀ u ∈ A, ∀ v ∈ R, ¬ G.Adj u v) →
      (∀ u ∈ B, ∀ v ∈ R, ¬ G.Adj u v) →
      ∃ (A' S' B' : Finset V),
        Disjoint A' S' ∧ Disjoint A' B' ∧ Disjoint S' B' ∧
        A' ∪ S' ∪ B' = Finset.univ ∧
        (S'.card : ℝ) ≤ (S.card : ℝ) + planarSepConst * Real.sqrt (R.card : ℝ) ∧
        2 * A'.card ≤ Fintype.card V ∧ 2 * B'.card ≤ Fintype.card V ∧
        ∀ u ∈ A', ∀ v ∈ B', ¬ G.Adj u v := by
  intro m
  induction m with
  | zero =>
    intro A B S R hRm hAB hAS hAR hBS hBR hSR hun hA hB haAB _ _
    have hR0 : R = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hRm)
    subst hR0
    refine ⟨A, S, B, hAS, hAB, hBS.symm, ?_, by simp, hA, hB, haAB⟩
    ext v; simp only [Finset.mem_union, Finset.mem_univ, iff_true]
    have hv := (Finset.ext_iff.mp hun v).mpr (Finset.mem_univ v)
    simp only [Finset.mem_union, Finset.notMem_empty, or_false] at hv; tauto
  | succ m ih =>
    intro A B S R hRm hAB hAS hAR hBS hBR hSR hun hA hB haAB haAR haBR
    by_cases hR0 : R = ∅
    · subst hR0
      refine ⟨A, S, B, hAS, hAB, hBS.symm, ?_, by simp, hA, hB, haAB⟩
      ext v; simp only [Finset.mem_union, Finset.mem_univ, iff_true]
      have hv := (Finset.ext_iff.mp hun v).mpr (Finset.mem_univ v)
      simp only [Finset.mem_union, Finset.notMem_empty, or_false] at hv; tauto
    have hR_pos : 0 < R.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hR0)
    have hGR_W : (G.induce (R : Set V)).IsWagnerPlanar := isWagnerPlanar_induce hW (R : Set V)
    obtain ⟨XR, SR, YR, hXS, hXY, hSY, hRun, hSR_card, hXR_le, hYR_le, haXY⟩ :=
      exists_twoThirds_separator_of_isWagnerPlanar hGR_W
    have hcardR : Fintype.card (R : Set V) = R.card := by
      rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, Set.ncard_coe_finset]
    rw [hcardR] at hSR_card hXR_le hYR_le
    let X := XR.image Subtype.val
    let S₀ := SR.image Subtype.val
    let Y := YR.image Subtype.val
    have hcardX : X.card = XR.card := Finset.card_image_of_injective _ Subtype.val_injective
    have hcardS₀ : S₀.card = SR.card := Finset.card_image_of_injective _ Subtype.val_injective
    have hcardY : Y.card = YR.card := Finset.card_image_of_injective _ Subtype.val_injective
    have hXR_sub : X ⊆ R := fun v hv ↦ by
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hv; exact Finset.mem_coe.mp x.2
    have hS₀R_sub : S₀ ⊆ R := fun v hv ↦ by
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hv; exact Finset.mem_coe.mp x.2
    have hYR_sub : Y ⊆ R := fun v hv ↦ by
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hv; exact Finset.mem_coe.mp x.2
    have hXS' : Disjoint X S₀ := disjoint_image_of_injective Subtype.val_injective hXS
    have hXY' : Disjoint X Y := disjoint_image_of_injective Subtype.val_injective hXY
    have hSY' : Disjoint S₀ Y := disjoint_image_of_injective Subtype.val_injective hSY
    have hR_eq : X ∪ S₀ ∪ Y = R := by
      ext v
      simp only [X, S₀, Y, Finset.mem_union, Finset.mem_image]
      constructor
      · rintro ((⟨x, _, rfl⟩ | ⟨x, _, rfl⟩) | ⟨x, _, rfl⟩) <;> exact Finset.mem_coe.mp x.2
      · intro hv
        have hm := (Finset.ext_iff.mp hRun ⟨v, Finset.mem_coe.mpr hv⟩).mpr (Finset.mem_univ _)
        simp only [Finset.mem_union] at hm
        rcases hm with (h | h) | h
        · left; left; exact ⟨⟨v, Finset.mem_coe.mpr hv⟩, h, rfl⟩
        · left; right; exact ⟨⟨v, Finset.mem_coe.mpr hv⟩, h, rfl⟩
        · right; exact ⟨⟨v, Finset.mem_coe.mpr hv⟩, h, rfl⟩
    have haXY' : ∀ u ∈ X, ∀ v ∈ Y, ¬ G.Adj u v := fun u hu v hv huv ↦ by
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hv
      exact haXY x hx y hy huv
    have htot_ABXY : A.card + B.card + (X.card + Y.card) ≤ Fintype.card V := by
      have h1 : Disjoint (A ∪ B) (X ∪ Y) := Finset.disjoint_of_subset_right
        (Finset.union_subset hXR_sub hYR_sub) (Finset.disjoint_union_left.mpr ⟨hAR, hBR⟩)
      have h2 := Finset.card_union_of_disjoint h1
      rw [Finset.card_union_of_disjoint hAB, Finset.card_union_of_disjoint hXY'] at h2
      rw [← h2]; exact Finset.card_le_univ _
    -- Recurrence identity: 7 + c * √(2/3) = c
    have hrec_id : 7 + planarSepConst * Real.sqrt (2 / 3) = planarSepConst := by
      unfold planarSepConst
      have hlt : Real.sqrt (2 / 3) < 1 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
      have hne : 1 - Real.sqrt (2 / 3) ≠ 0 := by linarith
      field_simp; ring
    have hstep : ∀ (P Q : Finset V) (X' Y' : Finset V),
        P.card ≤ Q.card → X'.card ≤ Y'.card →
        Disjoint P Q → Disjoint P S → Disjoint Q S →
        Disjoint P R → Disjoint Q R →
        P ∪ Q ∪ S ∪ R = Finset.univ →
        2 * P.card ≤ Fintype.card V → 2 * Q.card ≤ Fintype.card V →
        (∀ u ∈ P, ∀ v ∈ Q, ¬ G.Adj u v) →
        (∀ u ∈ P, ∀ v ∈ R, ¬ G.Adj u v) →
        (∀ u ∈ Q, ∀ v ∈ R, ¬ G.Adj u v) →
        X' ⊆ R → Y' ⊆ R → Disjoint X' S₀ → Disjoint X' Y' → Disjoint S₀ Y' →
        X' ∪ S₀ ∪ Y' = R → 3 * Y'.card ≤ 2 * R.card →
        (∀ u ∈ X', ∀ v ∈ Y', ¬ G.Adj u v) →
        P.card + Q.card + (X'.card + Y'.card) ≤ Fintype.card V →
        ∃ (A' S' B' : Finset V),
          Disjoint A' S' ∧ Disjoint A' B' ∧ Disjoint S' B' ∧
          A' ∪ S' ∪ B' = Finset.univ ∧
          (S'.card : ℝ) ≤ (S.card : ℝ) + planarSepConst * Real.sqrt (R.card : ℝ) ∧
          2 * A'.card ≤ Fintype.card V ∧ 2 * B'.card ≤ Fintype.card V ∧
          ∀ u ∈ A', ∀ v ∈ B', ¬ G.Adj u v := by
      intro P Q X' Y' hPQ hX'Y' hdPQ hdPS hdQS hdPR hdQR hPun hP2 hQ2 haPQ haPR haQR
        hX'R hY'R hdX'S₀ hdX'Y' hdS₀Y' hR' hY'3 haX'Y' htot'
      have hY'_le_m : Y'.card ≤ m := by omega
      have hPX'_le : 2 * (P ∪ X').card ≤ Fintype.card V := by
        rw [Finset.card_union_of_disjoint (Finset.disjoint_of_subset_right hX'R hdPR)]
        omega
      obtain ⟨A', S', B', h1, h2, h3, h4, hS'_le, h5, h6, h7⟩ :=
        ih (P ∪ X') Q (S ∪ S₀) Y' hY'_le_m
          (Finset.disjoint_union_left.mpr ⟨hdPQ, Finset.disjoint_of_subset_left hX'R hdQR.symm⟩)
          (Finset.disjoint_union_left.mpr
            ⟨Finset.disjoint_union_right.mpr ⟨hdPS, Finset.disjoint_of_subset_right hS₀R_sub hdPR⟩,
             Finset.disjoint_union_right.mpr
               ⟨Finset.disjoint_of_subset_left hX'R hSR.symm, hdX'S₀⟩⟩)
          (Finset.disjoint_union_left.mpr ⟨Finset.disjoint_of_subset_right hY'R hdPR, hdX'Y'⟩)
          (Finset.disjoint_union_right.mpr ⟨hdQS, Finset.disjoint_of_subset_right hS₀R_sub hdQR⟩)
          (Finset.disjoint_of_subset_right hY'R hdQR)
          (Finset.disjoint_union_left.mpr ⟨Finset.disjoint_of_subset_right hY'R hSR, hdS₀Y'⟩)
          (by
            ext v; simp only [Finset.mem_union, Finset.mem_univ, iff_true]
            have hv := (Finset.ext_iff.mp hPun v).mpr (Finset.mem_univ v)
            simp only [Finset.mem_union] at hv
            rcases hv with ((hP | hQ) | hS) | hR
            · left; left; left; left; exact hP
            · left; left; right; exact hQ
            · left; right; left; exact hS
            · rw [← hR'] at hR; simp only [Finset.mem_union] at hR; tauto)
          hPX'_le hQ2
          (fun u hu v hv ↦ by
            rcases Finset.mem_union.mp hu with h | h
            · exact haPQ u h v hv
            · exact fun hadj ↦ haQR v hv u (hX'R h) hadj.symm)
          (fun u hu v hv ↦ by
            rcases Finset.mem_union.mp hu with h | h
            · exact haPR u h v (hY'R hv)
            · exact haX'Y' u h v hv)
          (fun u hu v hv ↦ haQR u hu v (hY'R hv))
      refine ⟨A', S', B', h1, h2, h3, h4, ?_, h5, h6, h7⟩
      have hS_add : ((S ∪ S₀).card : ℝ) ≤ (S.card : ℝ) + 7 * Real.sqrt (R.card : ℝ) := by
        have h1' : ((S ∪ S₀).card : ℝ) ≤ (S.card : ℝ) + (S₀.card : ℝ) := by
          exact_mod_cast Finset.card_union_le S S₀
        rw [hcardS₀] at h1'; linarith
      have hsqrt_Y : Real.sqrt (Y'.card : ℝ) ≤ Real.sqrt (2 / 3) * Real.sqrt (R.card : ℝ) := by
        rw [← Real.sqrt_mul (by norm_num)]
        refine Real.sqrt_le_sqrt ?_
        have hY3r : (3 : ℝ) * (Y'.card : ℝ) ≤ 2 * (R.card : ℝ) := by exact_mod_cast hY'3
        linarith
      have hc_pos := planarSepConst_pos
      calc (S'.card : ℝ)
          ≤ ((S ∪ S₀).card : ℝ) + planarSepConst * Real.sqrt (Y'.card : ℝ) := hS'_le
        _ ≤ ((S.card : ℝ) + 7 * Real.sqrt (R.card : ℝ)) +
              planarSepConst * (Real.sqrt (2 / 3) * Real.sqrt (R.card : ℝ)) := by
            have := mul_le_mul_of_nonneg_left hsqrt_Y hc_pos.le
            linarith
        _ = (S.card : ℝ) + (7 + planarSepConst * Real.sqrt (2 / 3)) * Real.sqrt (R.card : ℝ) := by
            ring
        _ = (S.card : ℝ) + planarSepConst * Real.sqrt (R.card : ℝ) := by rw [hrec_id]
    by_cases hAB_cmp : A.card ≤ B.card <;> by_cases hXY_cmp : X.card ≤ Y.card
    · exact hstep A B X Y hAB_cmp hXY_cmp hAB hAS hBS hAR hBR hun hA hB haAB haAR haBR
        hXR_sub hYR_sub hXS' hXY' hSY' hR_eq (by omega) haXY' htot_ABXY
    · exact hstep A B Y X hAB_cmp (by omega) hAB hAS hBS hAR hBR hun hA hB haAB haAR haBR
        hYR_sub hXR_sub hSY'.symm hXY'.symm hXS'.symm
        (by ext v; simp only [← hR_eq, Finset.mem_union]; tauto) (by omega)
        (fun u hu v hv hadj ↦ haXY' v hv u hu hadj.symm) (by omega)
    · exact hstep B A X Y (by omega) hXY_cmp hAB.symm hBS hAS hBR hAR
        (by ext v; simp only [← hun, Finset.mem_union]; tauto) hB hA
        (fun u hu v hv hadj ↦ haAB v hv u hu hadj.symm) haBR haAR
        hXR_sub hYR_sub hXS' hXY' hSY' hR_eq (by omega) haXY' (by omega)
    · exact hstep B A Y X (by omega) (by omega) hAB.symm hBS hAS hBR hAR
        (by ext v; simp only [← hun, Finset.mem_union]; tauto) hB hA
        (fun u hu v hv hadj ↦ haAB v hv u hu hadj.symm) haBR haAR
        hYR_sub hXR_sub hSY'.symm hXY'.symm hXS'.symm
        (by ext v; simp only [← hR_eq, Finset.mem_union]; tauto) (by omega)
        (fun u hu v hv hadj ↦ haXY' v hv u hu hadj.symm) (by omega)

/-- **Theorem `th:planarsep`** (`main.tex:561-569`, Lipton and Tarjan 1979) for Wagner-planar
graphs: every `n`-vertex Wagner-planar graph admits a partition `V = A ⊔ S ⊔ B` with
`|A|, |B| ≤ n / 2`, `|S| ≤ planarSepConst * √n`, and no edges between `A` and `B`. -/
theorem exists_planar_separator_of_isWagnerPlanar {G : SimpleGraph V}
    (hW : G.IsWagnerPlanar) :
    ∃ (A S B : Finset V),
      Disjoint A S ∧ Disjoint A B ∧ Disjoint S B ∧
      A ∪ S ∪ B = Finset.univ ∧
      (S.card : ℝ) ≤ planarSepConst * Real.sqrt (Fintype.card V : ℝ) ∧
      2 * A.card ≤ Fintype.card V ∧
      2 * B.card ≤ Fintype.card V ∧
      ∀ u ∈ A, ∀ v ∈ B, ¬ G.Adj u v := by
  obtain ⟨A, S, B, h1, h2, h3, h4, hS, h5, h6, h7⟩ :=
    half_separator_aux hW (Fintype.card V) ∅ ∅ ∅ Finset.univ (by simp)
      (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp) (by simp) (by simp) (by simp) (by simp)
  refine ⟨A, S, B, h1, h2, h3, h4, ?_, h5, h6, h7⟩
  simpa using hS

/-- **Theorem `th:planarsep`** (`main.tex:561-569`, Lipton and Tarjan 1979) for topologically
planar graphs (`SimpleGraph.IsTopologicallyPlanar`). -/
theorem exists_planar_separator_of_isTopologicallyPlanar {G : SimpleGraph V}
    (hP : G.IsTopologicallyPlanar) :
    ∃ (A S B : Finset V),
      Disjoint A S ∧ Disjoint A B ∧ Disjoint S B ∧
      A ∪ S ∪ B = Finset.univ ∧
      (S.card : ℝ) ≤ planarSepConst * Real.sqrt (Fintype.card V : ℝ) ∧
      2 * A.card ≤ Fintype.card V ∧
      2 * B.card ≤ Fintype.card V ∧
      ∀ u ∈ A, ∀ v ∈ B, ¬ G.Adj u v :=
  exists_planar_separator_of_isWagnerPlanar (isWagnerPlanar_of_isTopologicallyPlanar hP)

end HalfSeparator

end Papers.arxiv_2304_12303
