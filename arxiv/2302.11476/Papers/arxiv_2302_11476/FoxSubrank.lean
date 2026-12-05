module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Josh Alman, Jarosław Błasiok, "Matrix
   Multiplication and Number On the Forehead Communication", arXiv:2302.11476,
   https://arxiv.org/abs/2302.11476. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import CslibFrontier.Foundations.Data.Nat.LogStar
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Basic
public import Papers.arxiv_2302_11476.ColoringAndHypergraph
public import Papers.arxiv_2302_11476.Communication
public import Papers.arxiv_2302_11476.Defs

import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Triangle.Tripartite
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2302_11476.FoxEntropy
import Papers.arxiv_2302_11476.FoxOuterStep

/-!
# Fox's Quantitative Ruzsa–Szemerédi Bound and Matrix Multiplication Zeroing-Out Subrank

This module formalizes Section 2.7 of `arXiv:2302.11476` (`math.tex:380-416`) unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- `fox_ruzsa_szemeredi` (`thm:ruzsa-szemeredi`, `math.tex:401-404`): there exists `c > 0` such that
  every finite simple graph `G` on `N` vertices whose triangles are pairwise edge-disjoint has at
  most `N² / 2^(c · log* N)` triangles, proved by iterating `fox_single_triple_increment`
  (`FoxSingleTriple.lean`) on the triangle subgraph with `bipPartEntropy` (`FoxEntropy.lean`) and
  bounding the resulting partition size by `Nat.twoTower`
  (`CslibFrontier.Foundations.Data.Nat.LogStar`).
- `zeroOutSubrank_mm_le_const_mul_logStar` and `zeroOutSubrank_mm_le_logStar`
  (`thm:subrank-triangle-lb`, `math.tex:380-386`): `Q_zo(⟨N, N, N⟩) ≤ N² / 2^(Ω(log* N))`, deduced
  via `SimpleGraph.TripartiteFromTriangles`.
- `commComplexity_nof_ge_logStar` (`math.tex:388`, `[LPS17]`): every NOF permutation problem `I`
  over `Fin N` has deterministic communication complexity `Ω(log* N)`.
-/

public section

namespace Papers.arxiv_2302_11476

open Finset Filter Real
open scoped BigOperators

/-! ### Elementary Tower Bounds and Triangle Subgraph -/

section OuterLoopHelpers

private theorem four_mul_cube_le_two_pow : ∀ x : ℕ, 16 ≤ x → 4 * x ^ 3 ≤ 2 ^ x := by
  intro x hx
  induction x, hx using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have hstep : 4 * (k + 1) ^ 3 ≤ 2 * (4 * k ^ 3) := by
      have h1 : 12 * k ^ 2 + 12 * k + 4 ≤ 4 * k ^ 3 := by
        have hk2 : 16 * k ^ 2 ≤ k ^ 3 := by
          calc 16 * k ^ 2 ≤ k * k ^ 2 := Nat.mul_le_mul_right _ hk
            _ = k ^ 3 := by ring
        nlinarith
      linarith [show 4 * (k + 1) ^ 3 = 4 * k ^ 3 + (12 * k ^ 2 + 12 * k + 4) by ring]
    calc 4 * (k + 1) ^ 3 ≤ 2 * (4 * k ^ 3) := hstep
      _ ≤ 2 * 2 ^ k := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (k + 1) := by ring

private theorem pow_four_le_two_pow : ∀ x : ℕ, 16 ≤ x → x ^ 4 ≤ 2 ^ x := by
  intro x hx
  induction x, hx using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have hstep : (k + 1) ^ 4 ≤ 2 * k ^ 4 := by
      have hk3 : 16 * k ^ 3 ≤ k ^ 4 := by
        calc 16 * k ^ 3 ≤ k * k ^ 3 := Nat.mul_le_mul_right _ hk
          _ = k ^ 4 := by ring
      have h1 : 4 * k ^ 3 + 6 * k ^ 2 + 4 * k + 1 ≤ k ^ 4 := by nlinarith
      linarith [show (k + 1) ^ 4 = k ^ 4 + (4 * k ^ 3 + 6 * k ^ 2 + 4 * k + 1) by ring]
    calc (k + 1) ^ 4 ≤ 2 * k ^ 4 := hstep
      _ ≤ 2 * 2 ^ k := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (k + 1) := by ring

private theorem twoTower_step_bound {h m B : ℕ} (hh : 3 ≤ h)
    (hm : m ≤ Nat.twoTower h) (hB : B ≤ Nat.twoTower h) :
    m * (2 ^ B) ^ (3 * m ^ 2) ≤ Nat.twoTower (h + 2) := by
  set X := Nat.twoTower h
  have hX16 : 16 ≤ X := by
    have h3 : Nat.twoTower 3 = 16 := by decide
    exact h3 ▸ Nat.twoTower_monotone hh
  have hm_pow : m ≤ 2 ^ m := Nat.lt_two_pow_self.le
  have hexp : m + 3 * B * m ^ 2 ≤ Nat.twoTower (h + 1) := by
    calc m + 3 * B * m ^ 2
        ≤ X + 3 * X * X ^ 2 := by
          have h1 : B * m ^ 2 ≤ X * X ^ 2 :=
            Nat.mul_le_mul hB (Nat.pow_le_pow_left hm 2)
          have h2 : 3 * B * m ^ 2 ≤ 3 * X * X ^ 2 := by
            rw [mul_assoc, mul_assoc]
            exact Nat.mul_le_mul_left 3 h1
          exact Nat.add_le_add hm h2
      _ ≤ 4 * X ^ 3 := by
          have : X ≤ X ^ 3 := le_self_pow₀ (by omega) (by omega)
          nlinarith
      _ ≤ 2 ^ X := four_mul_cube_le_two_pow X hX16
      _ = Nat.twoTower (h + 1) := (Nat.twoTower_succ h).symm
  calc m * (2 ^ B) ^ (3 * m ^ 2)
      = m * 2 ^ (B * (3 * m ^ 2)) := by rw [← pow_mul]
    _ ≤ 2 ^ m * 2 ^ (B * (3 * m ^ 2)) := Nat.mul_le_mul_right _ hm_pow
    _ = 2 ^ (m + 3 * B * m ^ 2) := by rw [← pow_add]; congr 1; ring
    _ ≤ 2 ^ (Nat.twoTower (h + 1)) := Nat.pow_le_pow_right Nat.two_pos hexp
    _ = Nat.twoTower (h + 2) := (Nat.twoTower_succ (h + 1)).symm

private theorem two_pow_40_le_twoTower_five : (2 : ℕ) ^ 40 ≤ Nat.twoTower 5 := by
  have h4 : 40 ≤ Nat.twoTower 4 := by
    rw [Nat.twoTower_succ, Nat.twoTower_succ, Nat.twoTower_succ, Nat.twoTower_succ,
      Nat.twoTower_zero]
    norm_num
  rw [Nat.twoTower_succ]
  exact Nat.pow_le_pow_right Nat.two_pos h4

private theorem logStar_le_of_le_two_pow {k m : ℕ} (h : k ≤ 2 ^ m) :
    Nat.logStar k ≤ m + 1 := by
  rw [Nat.logStar_le_iff, Nat.twoTower_succ]
  exact h.trans (Nat.pow_le_pow_right Nat.two_pos (Nat.lt_twoTower m).le)

/-- The subgraph of `G` keeping only edges that lie in at least one triangle of `G`. -/
private def triSubgraph {V : Type*} (G : SimpleGraph V) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ ∃ w, G.Adj u w ∧ G.Adj v w
  symm := ⟨fun _ _ ⟨h, w, hw1, hw2⟩ => ⟨h.symm, w, hw2, hw1⟩⟩
  loopless := ⟨fun _ ⟨h, _⟩ => G.ne_of_adj h rfl⟩

private theorem triSubgraph_le {V : Type*} (G : SimpleGraph V) : triSubgraph G ≤ G :=
  fun _ _ h => h.1

private theorem triSubgraph_is3Clique_iff {V : Type*} (G : SimpleGraph V) (s : Finset V) :
    (triSubgraph G).IsNClique 3 s ↔ G.IsNClique 3 s := by
  classical
  constructor
  · exact fun h => h.mono (triSubgraph_le G)
  · rintro ⟨hclique, hcard⟩
    refine ⟨fun u hu v hv huv => ?_, hcard⟩
    have hguv : G.Adj u v := hclique hu hv huv
    have hex : (s.erase u |>.erase v).Nonempty := by
      have hv_in : v ∈ s.erase u := mem_erase.mpr ⟨huv.symm, hv⟩
      have hc : ((s.erase u).erase v).card = 1 := by
        rw [card_erase_of_mem hv_in, card_erase_of_mem hu, hcard]
      exact Finset.card_pos.mp (by omega)
    obtain ⟨w, hw⟩ := hex
    have hwv : w ≠ v := ne_of_mem_erase hw
    have hw' := mem_of_mem_erase hw
    have hwu : w ≠ u := ne_of_mem_erase hw'
    have hws : w ∈ s := mem_of_mem_erase hw'
    exact ⟨hguv, w, hclique hu hws hwu.symm, hclique hv hws hwv.symm⟩

private theorem is3Clique_triple {V : Type*} [DecidableEq V] {G : SimpleGraph V} {u v w : V}
    (huv : G.Adj u v) (huw : G.Adj u w) (hvw : G.Adj v w) :
    G.IsNClique 3 ({u, v, w} : Finset V) := by
  have huv' : u ≠ v := huv.ne
  have huw' : u ≠ w := huw.ne
  have hvw' : v ≠ w := hvw.ne
  refine ⟨?_, by rw [card_insert_of_notMem, card_insert_of_notMem, card_singleton] <;> simp [*]⟩
  intro a ha b hb hab
  simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
    first | exact absurd rfl hab | exact huv | exact huv.symm | exact huw | exact huw.symm
          | exact hvw | exact hvw.symm

private theorem triSubgraph_locallyLinear {V : Type*} (G : SimpleGraph V)
    (hG : G.EdgeDisjointTriangles) : (triSubgraph G).LocallyLinear := by
  classical
  refine ⟨hG.mono (triSubgraph_le G), fun u v ⟨hguv, w, hguw, hgvw⟩ => ?_⟩
  exact ⟨{u, v, w}, (triSubgraph_is3Clique_iff G _).mpr (is3Clique_triple hguv hguw hgvw),
    by simp, by simp⟩

end OuterLoopHelpers

section FoxRuzsaSzemeredi

/-- **Fox's quantitative Ruzsa–Szemerédi theorem (`thm:ruzsa-szemeredi`, `math.tex:401-404`)**:
There exists an absolute constant `c > 0` (`c = 1 / 2^52`) such that every finite simple graph `G`
on `N` vertices whose triangles are pairwise edge-disjoint has at most
`N² / 2^(c · log* N)` triangles. -/
theorem fox_ruzsa_szemeredi :
    ∃ c : ℝ, 0 < c ∧
      ∀ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        G.EdgeDisjointTriangles →
        ((G.cliqueFinset 3).card : ℝ) ≤
          ((Fintype.card V : ℝ) ^ 2) / (2 : ℝ) ^ (c * (Nat.logStar (Fintype.card V) : ℝ)) := by
  classical
  refine ⟨1 / (2 : ℝ) ^ (52 : ℕ), by positivity, ?_⟩
  intro V _ _ G _ hG
  set N := Fintype.card V
  set t := (G.cliqueFinset 3).card
  rcases Nat.eq_zero_or_pos t with ht0 | ht_pos
  · simp only [ht0, Nat.cast_zero]; positivity
  -- Pass to the locally linear triangle subgraph `H = triSubgraph G`.
  let H := triSubgraph G
  have hH_ll : H.LocallyLinear := triSubgraph_locallyLinear G hG
  have hH_tris : (H.cliqueFinset 3).card = t := by
    congr 1; ext s; simp [H, SimpleGraph.mem_cliqueFinset_iff, triSubgraph_is3Clique_iff]
  have hN_ge3 : 3 ≤ N := by
    obtain ⟨T, hT⟩ := Finset.card_pos.mp ht_pos
    exact (SimpleGraph.mem_cliqueFinset_iff.mp hT).2 ▸ Finset.card_le_univ T
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  set ε : ℝ := (t : ℝ) / (N : ℝ) ^ 2
  have hε_pos : 0 < ε := div_pos (by exact_mod_cast ht_pos) (sq_pos_of_pos hN_pos)
  -- Since `H` is locally linear, `bipEdgeCount H.Adj univ univ = 6 * t < N^2`, so `6 * ε < 1`.
  have hH_edges : bipEdgeCount H.Adj Finset.univ Finset.univ = 6 * t := by
    have hE := hH_ll.card_edgeFinset
    rw [hH_tris] at hE
    have hord : bipEdgeCount H.Adj Finset.univ Finset.univ = 2 * H.edgeFinset.card := by
      rw [bipEdgeCount_univ_eq_card_filter]
      have hsum :
          ((Finset.univ : Finset (V × V)).filter fun p => H.Adj p.1 p.2).card =
          ∑ v : V, H.degree v := by
        rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t :=
          Finset.univ) fun _ _ => mem_univ _]
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [← H.card_neighborFinset_eq_degree]
        refine Finset.card_bij (fun p _ => p.2)
          (fun p hp => by
            rw [mem_filter, mem_filter] at hp
            exact (H.mem_neighborFinset v p.2).mpr (hp.2 ▸ hp.1.2))
          (fun p₁ h₁ p₂ h₂ h => Prod.ext
            ((mem_filter.mp h₁).2.trans (mem_filter.mp h₂).2.symm) h)
          (fun w hw => ⟨(v, w), mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,
            (H.mem_neighborFinset v w).mp hw⟩, rfl⟩, rfl⟩)
      rw [hsum, SimpleGraph.sum_degrees_eq_twice_card_edges]
    omega
  have h6ε_lt1 : 6 * ε < 1 := by
    have hle : bipEdgeCount H.Adj Finset.univ Finset.univ ≤ N * (N - 1) := by
      rw [bipEdgeCount_univ_eq_card_filter]
      have hsub : ((Finset.univ : Finset (V × V)).filter fun p => H.Adj p.1 p.2) ⊆
          (Finset.univ : Finset (V × V)).filter fun p => p.1 ≠ p.2 := fun p hp =>
        mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hp).2.ne⟩
      have h1 := Finset.card_le_card hsub
      have h2 : ((Finset.univ : Finset (V × V)).filter fun p => p.1 ≠ p.2).card =
          N * (N - 1) := by
        rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t :=
          Finset.univ) fun _ _ => mem_univ _]
        have hper : ∀ v : V,
            (((Finset.univ : Finset (V × V)).filter fun p => p.1 ≠ p.2).filter
              fun p => p.1 = v).card = N - 1 := fun v => by
          have hbij : (((Finset.univ : Finset (V × V)).filter fun p => p.1 ≠ p.2).filter
              fun p => p.1 = v).card = (Finset.univ.erase v).card :=
            Finset.card_bij (fun p _ => p.2)
              (fun p hp => by
                rw [mem_filter, mem_filter] at hp
                exact mem_erase.mpr ⟨(hp.2 ▸ hp.1.2).symm, mem_univ _⟩)
              (fun p₁ h₁ p₂ h₂ h => Prod.ext
                ((mem_filter.mp h₁).2.trans (mem_filter.mp h₂).2.symm) h)
              (fun w hw => ⟨(v, w), mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,
                (ne_of_mem_erase hw).symm⟩, rfl⟩, rfl⟩)
          rw [hbij, Finset.card_erase_of_mem (mem_univ v), Finset.card_univ]
        simp [hper, N]
      exact h1.trans_eq h2
    have hltN : 6 * t < N ^ 2 := by
      have hlt : N * (N - 1) < N * N := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
      rw [sq]; omega
    have hltR : 6 * (t : ℝ) < (N : ℝ) ^ 2 := by exact_mod_cast hltN
    rw [show 6 * ε = 6 * (t : ℝ) / (N : ℝ) ^ 2 by ring, div_lt_one (sq_pos_of_pos hN_pos)]
    exact hltR
  -- Initial trivial partition `c₀ : V → Fin 1` has entropy `≤ 6 * ε * log(1 / ε)`.
  have hinit_ent : bipPartEntropy H.Adj (fun _ : V => (0 : Fin 1)) (fun _ : V => (0 : Fin 1)) ≤
      6 * ε * Real.log (1 / ε) := by
    have hd0 : bipDensity H.Adj Finset.univ Finset.univ = 6 * ε := by
      have hV0 : (Finset.univ : Finset V).card ≠ 0 := by rw [Finset.card_univ]; omega
      rw [bipDensity_eq_div H.Adj hV0 hV0, hH_edges, Finset.card_univ]
      dsimp only [ε, N]
      push_cast; field_simp [hN_pos.ne']
    have hpe : bipPartEntropy H.Adj (fun _ : V => (0 : Fin 1)) (fun _ : V => (0 : Fin 1)) =
        negMulLog (6 * ε) := by
      rw [bipPartEntropy_of_unique, hd0]
    rw [hpe, negMulLog]
    have hlog6 : (0 : ℝ) < Real.log 6 := Real.log_pos (by norm_num)
    have h1 : -(6 * ε * Real.log (6 * ε)) = 6 * ε * (Real.log (1 / ε) - Real.log 6) := by
      rw [Real.log_mul (by norm_num) hε_pos.ne', one_div, Real.log_inv]; ring
    nlinarith
  have hent_nonneg : ∀ (m : ℕ) (c : V → Fin m), 0 ≤ bipPartEntropy H.Adj c c := fun _ c =>
    bipPartEntropy_nonneg H.Adj c c
  -- Iterate `fox_outer_refinement_step` up to `R := Nat.ceil (6 * 2^47 * log(1/ε)) + 1` steps.
  set B : ℕ := Nat.ceil (256 / ε ^ 2) + 1
  set h₀ : ℕ := max 5 (Nat.logStar B)
  have hB_le : B ≤ Nat.twoTower h₀ :=
    Nat.logStar_le_iff.mp (le_max_right 5 (Nat.logStar B))
  have hh₀_ge5 : 5 ≤ h₀ := le_max_left 5 _
  have hloop : ∀ r : ℕ,
      (∃ m : ℕ, 1 ≤ m ∧ m ≤ Nat.twoTower (h₀ + 2 * r) ∧
        (N : ℝ) ≤ (2 : ℝ) ^ (40 : ℕ) * (m : ℝ) / ε ^ 4) ∨
      (∃ (m : ℕ) (c : V → Fin m), 1 ≤ m ∧ m ≤ Nat.twoTower (h₀ + 2 * r) ∧
        bipPartEntropy H.Adj c c ≤
          6 * ε * Real.log (1 / ε) - (r : ℝ) * ((1 / (2 : ℝ) ^ (47 : ℕ)) * ε)) := by
    intro r
    induction r with
    | zero =>
      right
      refine ⟨1, fun _ => 0, le_rfl, Nat.twoTower_pos _, ?_⟩
      simpa using hinit_ent
    | succ r ih =>
      rcases ih with ⟨m, hm1, hm_tw, hstop⟩ | ⟨m, c, hm1, hm_tw, hent⟩
      · exact Or.inl ⟨m, hm1, hm_tw.trans (Nat.twoTower_monotone (by omega)), hstop⟩
      · have hstep := fox_outer_refinement_step H hH_ll (hH_tris ▸ ht_pos) hm1 c
        simp only [hH_tris] at hstep
        rcases hstep with hstop | ⟨m', c', hm'1, hm'_le, hent'⟩
        · exact Or.inl ⟨m, hm1, hm_tw.trans (Nat.twoTower_monotone (by omega)), hstop⟩
        · right
          have hm'_tw : m' ≤ Nat.twoTower (h₀ + 2 * (r + 1)) := by
            have hB' : B ≤ Nat.twoTower (h₀ + 2 * r) :=
              hB_le.trans (Nat.twoTower_monotone (by omega))
            exact hm'_le.trans (by
              simpa [show h₀ + 2 * (r + 1) = (h₀ + 2 * r) + 2 by omega] using
                twoTower_step_bound (by omega : 3 ≤ h₀ + 2 * r) hm_tw hB')
          refine ⟨m', c', hm'1, hm'_tw, ?_⟩
          push_cast
          linarith
  set R : ℕ := Nat.ceil (6 * (2 : ℝ) ^ (47 : ℕ) * Real.log (1 / ε)) + 1
  have hstop_R : ∃ m : ℕ, 1 ≤ m ∧ m ≤ Nat.twoTower (h₀ + 2 * R) ∧
      (N : ℝ) ≤ (2 : ℝ) ^ (40 : ℕ) * (m : ℝ) / ε ^ 4 := by
    rcases hloop R with h | ⟨m, c, -, -, hent⟩
    · exact h
    · exfalso
      have h0 := hent_nonneg m c
      have hR_gt : 6 * (2 : ℝ) ^ (47 : ℕ) * Real.log (1 / ε) < (R : ℝ) := by
        have h1 : 6 * (2 : ℝ) ^ (47 : ℕ) * Real.log (1 / ε) ≤
            (Nat.ceil (6 * (2 : ℝ) ^ (47 : ℕ) * Real.log (1 / ε)) : ℝ) := Nat.le_ceil _
        simp only [R, Nat.cast_add, Nat.cast_one]
        linarith
      have hneg : 6 * ε * Real.log (1 / ε) - (R : ℝ) * ((1 / (2 : ℝ) ^ (47 : ℕ)) * ε) < 0 := by
        have h1 : 6 * ε * Real.log (1 / ε) =
            (6 * (2 : ℝ) ^ (47 : ℕ) * Real.log (1 / ε)) * ((1 / (2 : ℝ) ^ (47 : ℕ)) * ε) := by
          ring
        rw [h1]
        nlinarith [show (0 : ℝ) < (1 / (2 : ℝ) ^ (47 : ℕ)) * ε by positivity]
      linarith
  obtain ⟨m, _, hm_tw, hN_le⟩ := hstop_R
  -- Deduce `N ≤ twoTower (h₀ + 2 * R + 1)`, hence `logStar N ≤ h₀ + 2 * R + 1`.
  have hN_tw : N ≤ Nat.twoTower (h₀ + 2 * R + 1) := by
    set X := Nat.twoTower (h₀ + 2 * R)
    have h2_40 : (2 : ℕ) ^ 40 ≤ X :=
      two_pow_40_le_twoTower_five.trans
        (Nat.twoTower_monotone (hh₀_ge5.trans (Nat.le_add_right h₀ (2 * R))))
    have hX16 : 16 ≤ X := le_trans (by norm_num) h2_40
    have hinvε2 : 1 / ε ^ 2 ≤ (B : ℝ) := by
      have h1 : 1 / ε ^ 2 ≤ 256 / ε ^ 2 := by
        rw [div_le_div_iff₀ (sq_pos_of_pos hε_pos) (sq_pos_of_pos hε_pos)]
        nlinarith only [sq_pos_of_pos hε_pos]
      have h2 : 256 / ε ^ 2 ≤ (Nat.ceil (256 / ε ^ 2) : ℝ) := Nat.le_ceil _
      simp only [B, Nat.cast_add, Nat.cast_one]; linarith only [h1, h2]
    have hBX : (B : ℝ) ≤ (X : ℝ) := by
      exact_mod_cast hB_le.trans (Nat.twoTower_monotone (Nat.le_add_right h₀ (2 * R)))
    have hinvε4 : 1 / ε ^ 4 ≤ (X : ℝ) ^ 2 := by
      have h1 : 1 / ε ^ 4 = (1 / ε ^ 2) ^ 2 := by ring
      rw [h1]
      exact pow_le_pow_left₀ (by positivity) (hinvε2.trans hBX) 2
    have hN_le_X4 : (N : ℝ) ≤ (X : ℝ) ^ 4 := by
      have h240R : (2 : ℝ) ^ (40 : ℕ) ≤ (X : ℝ) := by exact_mod_cast h2_40
      have hmR : (m : ℝ) ≤ (X : ℝ) := by exact_mod_cast hm_tw
      calc (N : ℝ) ≤ (2 : ℝ) ^ (40 : ℕ) * (m : ℝ) / ε ^ 4 := hN_le
        _ = (2 : ℝ) ^ (40 : ℕ) * (m : ℝ) * (1 / ε ^ 4) := by ring
        _ ≤ (X : ℝ) * (X : ℝ) * (X : ℝ) ^ 2 := by
            have h1 : (2 : ℝ) ^ (40 : ℕ) * (m : ℝ) ≤ (X : ℝ) * (X : ℝ) :=
              mul_le_mul h240R hmR (by positivity) (by positivity)
            exact mul_le_mul h1 hinvε4 (by positivity) (by positivity)
        _ = (X : ℝ) ^ 4 := by ring
    have hN_nat : N ≤ X ^ 4 := by exact_mod_cast hN_le_X4
    exact hN_nat.trans ((pow_four_le_two_pow X hX16).trans_eq (Nat.twoTower_succ _).symm)
  have hlogStar_le : Nat.logStar N ≤ h₀ + 2 * R + 1 := Nat.logStar_le_iff.mpr hN_tw
  -- Bound `h₀ + 2 * R + 1 ≤ 2^52 * log₂(1 / ε)`.
  have hinvε_gt6 : (6 : ℝ) < 1 / ε := by
    rw [lt_div_iff₀ hε_pos]; linarith
  have hlog2_gt1 : (1 : ℝ) < Real.logb 2 (1 / ε) := by
    rw [Real.lt_logb_iff_rpow_lt (by norm_num) (by positivity), Real.rpow_one]
    linarith
  have hlog_le_logb : Real.log (1 / ε) ≤ Real.logb 2 (1 / ε) := by
    rw [Real.logb]
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlog2_le1 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      linarith
    have hlog_pos : 0 ≤ Real.log (1 / ε) := Real.log_nonneg (by linarith)
    exact (le_div_iff₀ hlog2_pos).mpr (by nlinarith)
  have hlogStar_B : (Nat.logStar B : ℝ) ≤ 2 * Real.logb 2 (1 / ε) + 12 := by
    set kB := Nat.ceil (2 * Real.logb 2 (1 / ε)) + 10
    have hB_pow : B ≤ 2 ^ kB := by
      have hB_R : (B : ℝ) ≤ 258 / ε ^ 2 := by
        have h1 : (Nat.ceil (256 / ε ^ 2) : ℝ) < 256 / ε ^ 2 + 1 :=
          Nat.ceil_lt_add_one (by positivity)
        have h2 : (1 : ℝ) ≤ 1 / ε ^ 2 := by
          rw [one_le_div (sq_pos_of_pos hε_pos)]; nlinarith only [hε_pos, h6ε_lt1]
        have hadd : 256 / ε ^ 2 + 1 / ε ^ 2 + 1 / ε ^ 2 = 258 / ε ^ 2 := by ring
        simp only [B, Nat.cast_add, Nat.cast_one]
        linarith only [h1, h2, hadd]
      have h258 : (258 : ℝ) ≤ (2 : ℝ) ^ (10 : ℕ) := by norm_num
      have hinv2 : (1 / ε) ^ 2 ≤ (2 : ℝ) ^ (Nat.ceil (2 * Real.logb 2 (1 / ε))) := by
        have h1 : (1 / ε) ^ 2 = (2 : ℝ) ^ (2 * Real.logb 2 (1 / ε)) := by
          rw [← Real.rpow_natCast (1 / ε) 2, Nat.cast_ofNat]
          rw [mul_comm, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
            Real.rpow_logb (by norm_num) (by norm_num) (by positivity)]
        rw [h1, ← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.le_ceil _)
      have hR : (B : ℝ) ≤ (2 : ℝ) ^ kB := by
        calc (B : ℝ) ≤ 258 * (1 / ε) ^ 2 := by
              linarith only [hB_R, show 258 / ε ^ 2 = 258 * (1 / ε) ^ 2 by ring]
          _ ≤ (2 : ℝ) ^ (10 : ℕ) * (2 : ℝ) ^ (Nat.ceil (2 * Real.logb 2 (1 / ε))) :=
              mul_le_mul h258 hinv2 (by positivity) (by positivity)
          _ = (2 : ℝ) ^ kB := by simp only [kB, pow_add]; ring
      exact_mod_cast hR
    have hls : Nat.logStar B ≤ kB + 1 := logStar_le_of_le_two_pow hB_pow
    have hlsR : (Nat.logStar B : ℝ) ≤ (kB : ℝ) + 1 := by exact_mod_cast hls
    have hceil_lt : (Nat.ceil (2 * Real.logb 2 (1 / ε)) : ℝ) < 2 * Real.logb 2 (1 / ε) + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    simp only [kB, Nat.cast_add, Nat.cast_ofNat] at hlsR
    linarith only [hlsR, hceil_lt]
  have hh₀_le : (h₀ : ℝ) ≤ 2 * Real.logb 2 (1 / ε) + 12 := by
    simp only [h₀]
    rcases le_total 5 (Nat.logStar B) with h | h
    · rw [max_eq_right h]; exact hlogStar_B
    · rw [max_eq_left h]; push_cast; linarith only [hlog2_gt1]
  have hR_le : (R : ℝ) ≤ 6 * (2 : ℝ) ^ (47 : ℕ) * Real.logb 2 (1 / ε) + 2 := by
    have h1 : (Nat.ceil (6 * (2 : ℝ) ^ (47 : ℕ) * Real.log (1 / ε)) : ℝ) <
        6 * (2 : ℝ) ^ (47 : ℕ) * Real.log (1 / ε) + 1 :=
      Nat.ceil_lt_add_one (by positivity [Real.log_nonneg (by linarith : (1 : ℝ) ≤ 1 / ε)])
    simp only [R, Nat.cast_add, Nat.cast_one]
    nlinarith
  have hls_bound : (Nat.logStar N : ℝ) ≤ (2 : ℝ) ^ (52 : ℕ) * Real.logb 2 (1 / ε) := by
    have h1 : (Nat.logStar N : ℝ) ≤ (h₀ : ℝ) + 2 * (R : ℝ) + 1 := by exact_mod_cast hlogStar_le
    nlinarith
  have hexp_le : (1 / (2 : ℝ) ^ (52 : ℕ)) * (Nat.logStar N : ℝ) ≤ Real.logb 2 (1 / ε) := by
    have h1 : (2 : ℝ) ^ (52 : ℕ) ≠ 0 := by positivity
    linarith [show (1 / (2 : ℝ) ^ (52 : ℕ)) * ((2 : ℝ) ^ (52 : ℕ) * Real.logb 2 (1 / ε)) =
      Real.logb 2 (1 / ε) by field_simp [h1],
      mul_le_mul_of_nonneg_left hls_bound (by positivity : (0 : ℝ) ≤ 1 / (2 : ℝ) ^ (52 : ℕ))]
  have hpow_le : (2 : ℝ) ^ ((1 / (2 : ℝ) ^ (52 : ℕ)) * (Nat.logStar N : ℝ)) ≤ 1 / ε := by
    calc (2 : ℝ) ^ ((1 / (2 : ℝ) ^ (52 : ℕ)) * (Nat.logStar N : ℝ))
        ≤ (2 : ℝ) ^ (Real.logb 2 (1 / ε)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le
      _ = 1 / ε := Real.rpow_logb (by norm_num) (by norm_num) (by positivity)
  rw [le_div_iff₀ (Real.rpow_pos_of_pos (by norm_num) _)]
  have h2 := mul_le_mul_of_nonneg_left hpow_le (show (0 : ℝ) ≤ (t : ℝ) by positivity)
  have hte : (t : ℝ) * (1 / ε) = (N : ℝ) ^ 2 := by
    simp only [ε]; field_simp [hN_pos.ne', (show (t : ℝ) ≠ 0 by exact_mod_cast ht_pos.ne')]
  linarith

end FoxRuzsaSzemeredi

/-! ### Matrix Multiplication Zeroing-Out Subrank and NOF `Ω(log* N)` Lower Bound -/

section SubrankAndNOFLowerBound

/-- **Theorem (`thm:subrank-triangle-lb`, explicit universal form, `math.tex:380-386`)**:
There exists `c > 0` such that for all `N : ℕ`,
`Q_zo(⟨N, N, N⟩) ≤ 9 * N² / 2^(c · log* N)`. -/
theorem zeroOutSubrank_mm_le_const_mul_logStar :
    ∃ c : ℝ, 0 < c ∧ ∀ N : ℕ,
      (zeroOutSubrank (mmPromise N) : ℝ) ≤
        9 * ((N : ℝ) ^ 2) / (2 : ℝ) ^ (c * (Nat.logStar N : ℝ)) := by
  classical
  obtain ⟨c, hc, hfox⟩ := fox_ruzsa_szemeredi
  refine ⟨c, hc, fun N => ?_⟩
  rcases Nat.eq_zero_or_pos N with rfl | hNpos
  · have h0 : zeroOutSubrank (mmPromise 0) = 0 := by
      have h := zeroOutSubrank_le_card (mmPromise 0)
      have he : mmPromise 0 = ∅ := by ext t; exact t.1.1.elim0
      rw [he, Finset.card_empty] at h
      exact Nat.eq_zero_of_le_zero (he ▸ h)
    simp [h0]
  obtain ⟨S, hS, hScard⟩ := exists_isIndependentSet_card_eq_zeroOutSubrank (mmPromise N)
  let tris : Finset (Fin N × Fin N × Fin N) :=
    Finset.univ.filter fun q => ((q.1, q.2.1), (q.2.1, q.2.2), (q.2.2, q.1)) ∈ S
  have htris_card : tris.card = S.card := by
    refine Finset.card_bij
      (fun q _ => ((q.1, q.2.1), (q.2.1, q.2.2), (q.2.2, q.1)))
      (fun q hq => (mem_filter.mp hq).2)
      (fun q₁ _ q₂ _ h => by
        simp only [Prod.mk.injEq] at h
        exact Prod.ext h.1.1 (Prod.ext h.1.2 h.2.1.2))
      (fun t ht => by
        rcases t with ⟨⟨a, b⟩, ⟨b', c⟩, ⟨c', a'⟩⟩
        have hP := hS.1 ht
        rw [PromiseProblem.ofPromise_accept, ← nofPromise_fin, mem_nofPromise] at hP
        simp only at hP
        rcases hP with ⟨rfl, rfl, ha⟩
        rw [ha] at ht ⊢
        exact ⟨(a, b, c), mem_filter.mpr ⟨mem_univ _, ht⟩, rfl⟩)
  have : SimpleGraph.TripartiteFromTriangles.ExplicitDisjoint tris := by
    refine ⟨?_, ?_, ?_⟩
    · intro a b c a' h₁ h₂
      have hEq := hS.2.1.2.1 _ (mem_filter.mp h₁).2 _ (mem_filter.mp h₂).2 rfl
      simp only [Prod.mk.injEq] at hEq
      exact hEq.1.1
    · intro a b c b' h₁ h₂
      have hEq := hS.2.1.2.2 _ (mem_filter.mp h₁).2 _ (mem_filter.mp h₂).2 rfl
      simp only [Prod.mk.injEq] at hEq
      exact hEq.1.2
    · intro a b c c' h₁ h₂
      have hEq := hS.2.1.1 _ (mem_filter.mp h₁).2 _ (mem_filter.mp h₂).2 rfl
      simp only [Prod.mk.injEq] at hEq
      exact hEq.2.1.2
  have : SimpleGraph.TripartiteFromTriangles.NoAccidental tris := by
    refine ⟨fun a a' b b' c c' h₁ h₂ h₃ => ?_⟩
    have hP : ((a, b), (b, c), (c, a)) ∈ (PromiseProblem.ofPromise (mmPromise N)).promise := by
      rw [PromiseProblem.ofPromise_promise, ← nofPromise_fin, mem_nofPromise]
      exact ⟨rfl, rfl, rfl⟩
    have hmem : ((a, b), (b, c), (c, a)) ∈ S :=
      hS.2.2 _ hP
        ⟨_, (mem_filter.mp h₃).2, rfl⟩
        ⟨_, (mem_filter.mp h₁).2, rfl⟩
        ⟨_, (mem_filter.mp h₂).2, rfl⟩
    have hEq := hS.2.1.1 _ hmem _ (mem_filter.mp h₃).2 rfl
    simp only [Prod.mk.injEq] at hEq
    exact Or.inr (Or.inr hEq.2.1.2)
  let G := SimpleGraph.TripartiteFromTriangles.graph tris
  have hG_ed : G.EdgeDisjointTriangles :=
    (SimpleGraph.TripartiteFromTriangles.locallyLinear (t := tris)).edgeDisjointTriangles
  have hG_card : (G.cliqueFinset 3).card = zeroOutSubrank (mmPromise N) := by
    rw [SimpleGraph.TripartiteFromTriangles.card_triangles, htris_card, hScard]
  have hV_card : Fintype.card (Fin N ⊕ Fin N ⊕ Fin N) = 3 * N := by
    simp [Fintype.card_sum, Fintype.card_fin]; omega
  have hbound := hfox G hG_ed
  rw [hG_card, hV_card] at hbound
  have hls_mono : (Nat.logStar N : ℝ) ≤ (Nat.logStar (3 * N) : ℝ) := by
    exact_mod_cast Nat.logStar_mono (by omega : N ≤ 3 * N)
  have hpow_mono : (2 : ℝ) ^ (c * (Nat.logStar N : ℝ)) ≤
      (2 : ℝ) ^ (c * (Nat.logStar (3 * N) : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (mul_le_mul_of_nonneg_left hls_mono hc.le)
  calc (zeroOutSubrank (mmPromise N) : ℝ)
      ≤ (((3 * N : ℕ) : ℝ) ^ 2) / (2 : ℝ) ^ (c * (Nat.logStar (3 * N) : ℝ)) := hbound
    _ ≤ (((3 * N : ℕ) : ℝ) ^ 2) / (2 : ℝ) ^ (c * (Nat.logStar N : ℝ)) :=
        div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos (by norm_num) _) hpow_mono
    _ = 9 * ((N : ℝ) ^ 2) / (2 : ℝ) ^ (c * (Nat.logStar N : ℝ)) := by
        push_cast; ring

/-- **Theorem (`thm:subrank-triangle-lb`, asymptotic form, `math.tex:380-386`)**:
There exists `c > 0` such that for all sufficiently large `N`,
`Q_zo(⟨N, N, N⟩) ≤ N² / 2^(c · log* N)`. -/
theorem zeroOutSubrank_mm_le_logStar :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop,
      (zeroOutSubrank (mmPromise N) : ℝ) ≤
        ((N : ℝ) ^ 2) / (2 : ℝ) ^ (c * (Nat.logStar N : ℝ)) := by
  obtain ⟨c, hc, hbound⟩ := zeroOutSubrank_mm_le_const_mul_logStar
  refine ⟨c / 2, by positivity, ?_⟩
  let K0 := Nat.ceil (8 / c) + 1
  filter_upwards [eventually_ge_atTop (Nat.twoTower K0 + 1)] with N hN
  have hls_ge : K0 ≤ Nat.logStar N := by
    by_contra hlt
    push Not at hlt
    have hle : Nat.logStar N ≤ K0 - 1 := by omega
    have htw := Nat.logStar_le_iff.mp hle
    have hmono : Nat.twoTower (K0 - 1) ≤ Nat.twoTower K0 := Nat.twoTower_monotone (by omega)
    omega
  have h9_le : (9 : ℝ) ≤ (2 : ℝ) ^ ((c / 2) * (Nat.logStar N : ℝ)) := by
    have hexp : (4 : ℝ) ≤ (c / 2) * (Nat.logStar N : ℝ) := by
      have h1 : 8 / c ≤ (K0 : ℝ) := by
        have := Nat.le_ceil (8 / c)
        simp only [K0, Nat.cast_add, Nat.cast_one]; linarith
      have h2 : (K0 : ℝ) ≤ (Nat.logStar N : ℝ) := by exact_mod_cast hls_ge
      have h3 : (8 : ℝ) ≤ c * (Nat.logStar N : ℝ) := by
        have := mul_le_mul_of_nonneg_left (h1.trans h2) hc.le
        rwa [mul_div_cancel₀ _ hc.ne'] at this
      linarith
    calc (9 : ℝ) ≤ (2 : ℝ) ^ (4 : ℝ) := by norm_num
      _ ≤ (2 : ℝ) ^ ((c / 2) * (Nat.logStar N : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
  calc (zeroOutSubrank (mmPromise N) : ℝ)
      ≤ 9 * ((N : ℝ) ^ 2) / (2 : ℝ) ^ (c * (Nat.logStar N : ℝ)) := hbound N
    _ ≤ (2 : ℝ) ^ ((c / 2) * (Nat.logStar N : ℝ)) * ((N : ℝ) ^ 2) /
          (2 : ℝ) ^ (c * (Nat.logStar N : ℝ)) := by
        gcongr
    _ = ((N : ℝ) ^ 2) / (2 : ℝ) ^ ((c / 2) * (Nat.logStar N : ℝ)) := by
        have hsplit : (2 : ℝ) ^ (c * (Nat.logStar N : ℝ)) =
            (2 : ℝ) ^ ((c / 2) * (Nat.logStar N : ℝ)) *
              (2 : ℝ) ^ ((c / 2) * (Nat.logStar N : ℝ)) := by
          rw [← Real.rpow_add (by norm_num)]; congr 1; ring
        rw [hsplit]
        have hp : (2 : ℝ) ^ ((c / 2) * (Nat.logStar N : ℝ)) ≠ 0 := by positivity
        field_simp [hp]

/-- **Corollary (`math.tex:388`, `[LPS17]`)**:
There exists `c > 0` such that for all sufficiently large `N`, every NOF permutation problem `I`
over `Fin N` has deterministic communication complexity `CC(nofLift I) ≥ c · log* N`. -/
theorem commComplexity_nof_ge_logStar :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop,
      ∀ (I : Finset (Fin N × Fin N × Fin N)),
        IsNOFPermutationProblem I →
        c * (Nat.logStar N : ℝ) ≤ (commComplexity (nofLift I) : ℝ) := by
  obtain ⟨c, hc, hsub⟩ := zeroOutSubrank_mm_le_logStar
  refine ⟨c, hc, ?_⟩
  filter_upwards [hsub, eventually_ge_atTop 1] with N hQ hN1 I hI
  have hsq := sq_le_two_pow_mul_zeroOutSubrank_mm hI le_rfl
  have hsqR : ((N : ℝ) ^ 2) ≤
      (2 : ℝ) ^ (commComplexity (nofLift I)) * (zeroOutSubrank (mmPromise N) : ℝ) := by
    exact_mod_cast hsq
  have hN2_pos : (0 : ℝ) < (N : ℝ) ^ 2 := by
    have : (0 : ℝ) < N := by exact_mod_cast hN1
    positivity
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (c * (Nat.logStar N : ℝ)) :=
    Real.rpow_pos_of_pos (by norm_num) _
  have hle : ((N : ℝ) ^ 2) ≤
      (2 : ℝ) ^ (commComplexity (nofLift I)) *
        (((N : ℝ) ^ 2) / (2 : ℝ) ^ (c * (Nat.logStar N : ℝ))) :=
    hsqR.trans (mul_le_mul_of_nonneg_left hQ (by positivity))
  have hpow : (2 : ℝ) ^ (c * (Nat.logStar N : ℝ)) ≤
    (2 : ℝ) ^ ((commComplexity (nofLift I) : ℝ)) := by
    rw [Real.rpow_natCast]
    have h1 : ((N : ℝ) ^ 2) * (2 : ℝ) ^ (c * (Nat.logStar N : ℝ)) ≤
        (2 : ℝ) ^ (commComplexity (nofLift I)) * ((N : ℝ) ^ 2) := by
      have h2 := mul_le_mul_of_nonneg_right hle hpow_pos.le
      have hrew : (2 : ℝ) ^ (commComplexity (nofLift I)) *
            (((N : ℝ) ^ 2) / (2 : ℝ) ^ (c * (Nat.logStar N : ℝ))) *
            (2 : ℝ) ^ (c * (Nat.logStar N : ℝ)) =
          (2 : ℝ) ^ (commComplexity (nofLift I)) * ((N : ℝ) ^ 2) := by
        field_simp [hpow_pos.ne']
      linarith
    nlinarith
  have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hpow_pos hpow
  rw [Real.logb_rpow (by norm_num) (by norm_num),
    Real.logb_rpow (by norm_num) (by norm_num)] at hlog
  exact hlog

end SubrankAndNOFLowerBound

end Papers.arxiv_2302_11476
