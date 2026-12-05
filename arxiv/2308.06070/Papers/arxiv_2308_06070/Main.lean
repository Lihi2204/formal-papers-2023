module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomasz Łuczak, Joanna Polcyn, Christian
   Reiher, "The next case of Andrásfai's conjecture", arXiv:2308.06070,
   https://arxiv.org/abs/2308.06070, DOI: https://doi.org/10.1016/j.jctb.2024.12.010. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.OddGirth
public import Papers.arxiv_2308_06070.BipartiteElimination
public import Papers.arxiv_2308_06070.Defs
public import Papers.arxiv_2308_06070.PentagonImprints

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Bipartite Fortresses and Theorem 1.2 (Andrásfai's Conjecture for `k = 4`)

Completes the formalization of Tomasz Łuczak, Joanna Polcyn, and Christian Reiher,
*The next case of Andrásfai's conjecture* (`arXiv:2308.06070`), proven under standard Lean axioms:
- Lemma 5.1 (`isBipartite_fortress_of_isMinCounterexample`): for a minimal counterexample `(n, s)`,
  every extremal graph `G ∈ 𝔈(n, s)` has a bipartite fortress;
- Lemma 5.2 (`exists_fortress_edge_small_inter`, `lem:56`): unconditional existence of a fortress
  edge `XY` such that every fortress vertex `Z` satisfies `|X ∩ Z| < 3s - n` or `|Y ∩ Z| < 3s - n`;
- `not_isMinCounterexample`: no minimal counterexample `(n, s)` exists;
- Theorem 1.2 (`ramseyTuranNumber_three_eq_andrasfaiQuad_four`,
  `ramseyTuranNumber_three_eq_poly_four`, `ramseyTuranNumber_three_eq_of_real_bounds`, `th:main`):
  if `4n/11 ≤ s ≤ 3n/8`, then `ex(n, s) = g_4(n, s) = 6 n^2 - 32 n s + 44 s^2`;
- Non-vacuity witnesses (`ramseyTuranNumber_three_nineteen_seven`,
  `ramseyTuranNumber_three_eleven_four`, `ramseyTuranNumber_three_eight_three`).
-/

public section

namespace Papers.arxiv_2308_06070

open Finset SimpleGraph PaperLib

/-! ### Private Walk Helpers for Lemma 5.1 -/

/-- Auxiliary: consecutive vertices along a walk are adjacent. -/
private theorem walk_adj_getVert_succ {V : Type*} {G : SimpleGraph V} {u v : V}
    (w : G.Walk u v) : ∀ k < w.length, G.Adj (w.getVert k) (w.getVert (k + 1)) := by
  induction w with
  | nil =>
    intro k hk
    simp at hk
  | @cons a b c hab q ih =>
    intro k hk
    cases k with
    | zero => simpa using hab
    | succ k =>
      simpa [SimpleGraph.Walk.getVert_cons_succ] using
        ih k (by simpa [SimpleGraph.Walk.length_cons] using hk)

/-- Auxiliary: the suffix of a walk starting at index `k ≤ w.length` has length `w.length - k`. -/
private theorem exists_walk_from_getVert {V : Type*} {G : SimpleGraph V} {u v : V}
    (w : G.Walk u v) : ∀ k ≤ w.length, ∃ p : G.Walk (w.getVert k) v, p.length = w.length - k := by
  induction w with
  | nil =>
    intro k hk
    have hk0 : k = 0 := by simp at hk; omega
    subst hk0
    exact ⟨SimpleGraph.Walk.nil, rfl⟩
  | @cons a b c hab q ih =>
    intro k hk
    cases k with
    | zero => exact ⟨SimpleGraph.Walk.cons hab q, rfl⟩
    | succ k =>
      have hk' : k ≤ q.length := by simpa [SimpleGraph.Walk.length_cons] using hk
      obtain ⟨p, hp⟩ := ih k hk'
      exact ⟨p, by
        simpa [SimpleGraph.Walk.getVert_cons_succ, SimpleGraph.Walk.length_cons] using hp⟩

/-- Auxiliary: in a triangle-free graph, no three vertices can form a triangle. -/
private theorem not_adj_of_cliqueFree_three {V : Type*} {G : SimpleGraph V}
    (hcf : G.CliqueFree 3) {a b c : V} (hab : G.Adj a b) (hbc : G.Adj b c) (hac : G.Adj a c) :
    False := by
  classical
  have htri : G.IsNClique 3 ({a, b, c} : Finset V) := by
    refine ⟨?_, ?_⟩
    · intro x hx y hy hxy
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
      · exact absurd rfl hxy
      · exact hab
      · exact hac
      · exact hab.symm
      · exact absurd rfl hxy
      · exact hbc
      · exact hac.symm
      · exact hbc.symm
      · exact absurd rfl hxy
    · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [hbc.ne]
      · simp [hab.ne, hac.ne]
  exact hcf {a, b, c} htri

/-- Auxiliary: a closed walk of length `5` in a triangle-free graph yields an induced embedding of
`andrasfaiGraph 2`. -/
private theorem embedding_andrasfaiGraph_two_of_closed_walk_five {V : Type*} {G : SimpleGraph V}
    (hcf : G.CliqueFree 3) {u : V} (w : G.Walk u u) (hlen : w.length = 5) :
    Nonempty (SimpleGraph.andrasfaiGraph 2 ↪g G) := by
  let a : Fin 5 → V := fun i ↦ w.getVert i.val
  have h01 : G.Adj (a 0) (a 1) := walk_adj_getVert_succ w 0 (by omega)
  have h12 : G.Adj (a 1) (a 2) := walk_adj_getVert_succ w 1 (by omega)
  have h23 : G.Adj (a 2) (a 3) := walk_adj_getVert_succ w 2 (by omega)
  have h34 : G.Adj (a 3) (a 4) := walk_adj_getVert_succ w 3 (by omega)
  have h40 : G.Adj (a 4) (a 0) := by
    have h := walk_adj_getVert_succ w 4 (by omega)
    have h5 : w.getVert 5 = a 0 := by
      calc
        w.getVert 5 = w.getVert w.length := by rw [hlen]
        _ = u := SimpleGraph.Walk.getVert_length w
        _ = a 0 := (SimpleGraph.Walk.getVert_zero w).symm
    simpa [a, h5] using h
  have h02 : ¬ G.Adj (a 0) (a 2) := fun h ↦ not_adj_of_cliqueFree_three hcf h01 h12 h
  have h13 : ¬ G.Adj (a 1) (a 3) := fun h ↦ not_adj_of_cliqueFree_three hcf h12 h23 h
  have h24 : ¬ G.Adj (a 2) (a 4) := fun h ↦ not_adj_of_cliqueFree_three hcf h23 h34 h
  have h30 : ¬ G.Adj (a 3) (a 0) := fun h ↦ not_adj_of_cliqueFree_three hcf h34 h40 h
  have h41 : ¬ G.Adj (a 4) (a 1) := fun h ↦ not_adj_of_cliqueFree_three hcf h40 h01 h
  -- Map `i ↦ a ((3 * i) % 5)` explicitly: `0 ↦ a 0, 1 ↦ a 3, 2 ↦ a 1, 3 ↦ a 4, 4 ↦ a 2`.
  let f : Fin 5 → V := ![a 0, a 3, a 1, a 4, a 2]
  have hf_adj : ∀ i j : Fin 5, G.Adj (f i) (f j) ↔ (SimpleGraph.andrasfaiGraph 2).Adj i j := by
    intro i j
    fin_cases i <;> fin_cases j <;> dsimp only [f] <;>
      first
      | exact ⟨fun h ↦ absurd h (G.loopless.irrefl _), fun h ↦ absurd h (by decide)⟩
      | exact ⟨fun _ ↦ by decide, fun _ ↦ h01⟩
      | exact ⟨fun _ ↦ by decide, fun _ ↦ h01.symm⟩
      | exact ⟨fun _ ↦ by decide, fun _ ↦ h12⟩
      | exact ⟨fun _ ↦ by decide, fun _ ↦ h12.symm⟩
      | exact ⟨fun _ ↦ by decide, fun _ ↦ h23⟩
      | exact ⟨fun _ ↦ by decide, fun _ ↦ h23.symm⟩
      | exact ⟨fun _ ↦ by decide, fun _ ↦ h34⟩
      | exact ⟨fun _ ↦ by decide, fun _ ↦ h34.symm⟩
      | exact ⟨fun _ ↦ by decide, fun _ ↦ h40⟩
      | exact ⟨fun _ ↦ by decide, fun _ ↦ h40.symm⟩
      | exact ⟨fun h ↦ absurd h h02, fun h ↦ absurd h (by decide)⟩
      | exact ⟨fun h ↦ absurd h.symm h02, fun h ↦ absurd h (by decide)⟩
      | exact ⟨fun h ↦ absurd h h13, fun h ↦ absurd h (by decide)⟩
      | exact ⟨fun h ↦ absurd h.symm h13, fun h ↦ absurd h (by decide)⟩
      | exact ⟨fun h ↦ absurd h h24, fun h ↦ absurd h (by decide)⟩
      | exact ⟨fun h ↦ absurd h.symm h24, fun h ↦ absurd h (by decide)⟩
      | exact ⟨fun h ↦ absurd h h30, fun h ↦ absurd h (by decide)⟩
      | exact ⟨fun h ↦ absurd h.symm h30, fun h ↦ absurd h (by decide)⟩
      | exact ⟨fun h ↦ absurd h h41, fun h ↦ absurd h (by decide)⟩
      | exact ⟨fun h ↦ absurd h.symm h41, fun h ↦ absurd h (by decide)⟩
  have hf_inj : Function.Injective f := by
    intro i j hij
    by_contra hne
    have hdiff : ∃ k : Fin 5,
        (SimpleGraph.andrasfaiGraph 2).Adj i k ∧ ¬ (SimpleGraph.andrasfaiGraph 2).Adj j k := by
      fin_cases i <;> fin_cases j <;> first | exact absurd rfl hne | decide
    obtain ⟨k, hik, hjk⟩ := hdiff
    have h1 : G.Adj (f i) (f k) := (hf_adj i k).mpr hik
    rw [hij] at h1
    exact hjk ((hf_adj j k).mp h1)
  exact ⟨⟨⟨f, hf_inj⟩, fun {i j} ↦ hf_adj i j⟩⟩

/-! ### Section 5: Lemma 5.1, Unconditional Lemma 5.2, and Theorem 1.2 -/

/-- Lemma 5.1: If `(n, s)` is a minimal counterexample, then every extremal graph `G ∈ 𝔈(n, s)`
has a bipartite fortress `fortress G s`. -/
theorem isBipartite_fortress_of_isMinCounterexample {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {s : ℕ}
    (hmin : IsMinCounterexample (Fintype.card V) s)
    (hG : G.IsRamseyTuranExtremal 3 s) :
    (fortress G s).IsBipartite := by
  by_contra hnotbip
  obtain ⟨u, w, _hcyc, hodd, hlen_eq⟩ := SimpleGraph.exists_oddGirth_eq_length hnotbip
  have hcf : (fortress G s).CliqueFree 3 := fortress_cliqueFree_three hmin.lt_three_mul
  have hfive_le_e : 5 ≤ (fortress G s).eoddGirth :=
    SimpleGraph.cliqueFree_three_iff_five_le_eoddGirth.mp hcf
  have hfive_le : 5 ≤ w.length := by
    rw [← hlen_eq]
    have hnat : ((fortress G s).oddGirth : ℕ∞) = (fortress G s).eoddGirth :=
      SimpleGraph.natCast_oddGirth_eq_eoddGirth hnotbip
    rw [← hnat] at hfive_le_e
    exact_mod_cast hfive_le_e
  have hne_five : w.length ≠ 5 := by
    intro h5
    exact not_nonempty_imprint_andrasfaiGraph_two hmin hG
      (embedding_andrasfaiGraph_two_of_closed_walk_five hcf w h5)
  have hseven_le : 7 ≤ w.length := by
    obtain ⟨t, ht⟩ := hodd
    omega
  -- Apply Corollary 3.5 to edge `A₁A₂` (`w.getVert 0`, `w.getVert 1`) and `A₅` (`w.getVert 4`).
  have h01 : (fortress G s).Adj (w.getVert 0) (w.getVert 1) :=
    walk_adj_getVert_succ w 0 (by omega)
  have h12 : (fortress G s).Adj (w.getVert 1) (w.getVert 2) :=
    walk_adj_getVert_succ w 1 (by omega)
  have h23 : (fortress G s).Adj (w.getVert 2) (w.getVert 3) :=
    walk_adj_getVert_succ w 2 (by omega)
  have h34 : (fortress G s).Adj (w.getVert 3) (w.getVert 4) :=
    walk_adj_getVert_succ w 3 (by omega)
  obtain ⟨T, h4T, h0T | h1T⟩ :=
    exists_fortress_adj_and_adj_of_edge hmin hG h01 (w.getVert 4)
  · -- Closed walk `T → A₅ → A₆ → ... → A₁ → T` of odd length `w.length - 2`.
    obtain ⟨p, hp⟩ := exists_walk_from_getVert w 4 (by omega)
    have h0_eq : w.getVert 0 = u := SimpleGraph.Walk.getVert_zero w
    rw [h0_eq] at h0T
    let w' : (fortress G s).Walk T T :=
      SimpleGraph.Walk.cons h4T.symm (p.append (SimpleGraph.Walk.cons h0T SimpleGraph.Walk.nil))
    have hw'_len : w'.length = w.length - 2 := by
      simp only [w', SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_append,
        SimpleGraph.Walk.length_nil, hp]
      omega
    have hw'_odd : Odd w'.length := by
      obtain ⟨t, ht⟩ := hodd
      refine ⟨t - 1, ?_⟩
      omega
    have hle : (fortress G s).oddGirth ≤ w'.length := w'.oddGirth_le_length_of_odd hw'_odd
    omega
  · -- Closed walk `T → A₂ → A₃ → A₄ → A₅ → T` of odd length `5 < w.length`.
    let w' : (fortress G s).Walk T T :=
      SimpleGraph.Walk.cons h1T.symm
        (SimpleGraph.Walk.cons h12
          (SimpleGraph.Walk.cons h23
            (SimpleGraph.Walk.cons h34
              (SimpleGraph.Walk.cons h4T SimpleGraph.Walk.nil))))
    have hw'_len : w'.length = 5 := rfl
    have hw'_odd : Odd w'.length := ⟨2, rfl⟩
    have hle : (fortress G s).oddGirth ≤ w'.length := w'.oddGirth_le_length_of_odd hw'_odd
    omega

/-- Lemma 5.2 (`lem:56`): For every minimal counterexample `(n, s)` and every extremal graph
`G ∈ 𝔈(n, s)`, there exists an edge `XY` of `fortress G s` such that every vertex `Z` of
`fortress G s` satisfies `|X ∩ Z| < 3s - n` or `|Y ∩ Z| < 3s - n`. -/
theorem exists_fortress_edge_small_inter {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {s : ℕ}
    (hmin : IsMinCounterexample (Fintype.card V) s)
    (hG : G.IsRamseyTuranExtremal 3 s) :
    ∃ X Y : { X : Finset V // G.IsNIndepSet s X },
      (fortress G s).Adj X Y ∧
        ∀ Z : { X : Finset V // G.IsNIndepSet s X },
          (X.1 ∩ Z.1).card < 3 * s - Fintype.card V ∨
            (Y.1 ∩ Z.1).card < 3 * s - Fintype.card V :=
  exists_fortress_edge_small_inter_of_isBipartite hmin hG
    (isBipartite_fortress_of_isMinCounterexample hmin hG)

/-- No minimal counterexample `(n, s)` exists. -/
theorem not_isMinCounterexample (n s : ℕ) : ¬ IsMinCounterexample n s := by
  intro hmin
  have hlt : Fintype.card (Fin n) < 3 * s := by
    simpa using hmin.lt_three_mul
  obtain ⟨G, dG, hG⟩ :=
    SimpleGraph.exists_isRamseyTuranExtremal_three_of_lt_three_mul (V := Fin n) (Or.inl hlt)
  have hmin' : IsMinCounterexample (Fintype.card (Fin n)) s := by
    simpa using hmin
  have hbip : (fortress G s).IsBipartite :=
    isBipartite_fortress_of_isMinCounterexample hmin' hG
  exact false_of_isMinCounterexample_of_isBipartite hmin' hG hbip

/-- Upper bound `ex(n, s) ≤ g_4(n, s)` for all `n, s : ℕ`. -/
theorem ramseyTuranNumber_three_le_andrasfaiQuad_four (n s : ℕ) :
    (SimpleGraph.ramseyTuranNumber 3 n s : ℤ) ≤ SimpleGraph.andrasfaiQuad 4 n s := by
  by_contra hnot
  push Not at hnot
  obtain ⟨n₀, s₀, hmin⟩ := exists_isMinCounterexample_of_lt hnot
  exact not_isMinCounterexample n₀ s₀ hmin

/-- Theorem 1.2 (`th:main`, quadratic-bound form): If `4n ≤ 11s` and `8s ≤ 3n`, then
`ex(n, s) = g_4(n, s)`. -/
theorem ramseyTuranNumber_three_eq_andrasfaiQuad_four {n s : ℕ}
    (hlo : 4 * n ≤ 11 * s) (hhi : 8 * s ≤ 3 * n) :
    (SimpleGraph.ramseyTuranNumber 3 n s : ℤ) = SimpleGraph.andrasfaiQuad 4 n s := by
  have hle := ramseyTuranNumber_three_le_andrasfaiQuad_four n s
  have hlo_r : (4 : ℝ) / (3 * (4 : ℕ) - 1 : ℝ) * (n : ℝ) ≤ (s : ℝ) := by
    have h : 4 * (n : ℝ) ≤ 11 * (s : ℝ) := by exact_mod_cast hlo
    norm_num
    linarith
  have hhi_r : (s : ℝ) ≤ ((4 : ℕ) - 1 : ℝ) / (3 * (4 : ℕ) - 4 : ℝ) * (n : ℝ) := by
    have h : 8 * (s : ℝ) ≤ 3 * (n : ℝ) := by exact_mod_cast hhi
    norm_num
    linarith
  have hge := SimpleGraph.andrasfaiQuad_le_ramseyTuranNumber_three (k := 4) (by omega) hlo_r hhi_r
  exact le_antisymm hle hge

/-- Theorem 1.2 (`th:main`, explicit polynomial form): If `4n ≤ 11s` and `8s ≤ 3n`, then
`ex(n, s) = 6 n^2 - 32 n s + 44 s^2`. -/
theorem ramseyTuranNumber_three_eq_poly_four {n s : ℕ}
    (hlo : 4 * n ≤ 11 * s) (hhi : 8 * s ≤ 3 * n) :
    (SimpleGraph.ramseyTuranNumber 3 n s : ℤ) =
      6 * (n : ℤ) ^ 2 - 32 * (n : ℤ) * (s : ℤ) + 44 * (s : ℤ) ^ 2 := by
  rw [ramseyTuranNumber_three_eq_andrasfaiQuad_four hlo hhi, andrasfaiQuad_four]

/-- Theorem 1.2 (`th:main`, real-inequality form): If `4n/11 ≤ s ≤ 3n/8`, then
`ex(n, s) = g_4(n, s) = 6 n^2 - 32 n s + 44 s^2`. -/
theorem ramseyTuranNumber_three_eq_of_real_bounds {n s : ℕ}
    (hlo : (4 : ℝ) * (n : ℝ) / 11 ≤ (s : ℝ)) (hhi : (s : ℝ) ≤ (3 : ℝ) * (n : ℝ) / 8) :
    (SimpleGraph.ramseyTuranNumber 3 n s : ℤ) = SimpleGraph.andrasfaiQuad 4 n s ∧
      SimpleGraph.andrasfaiQuad 4 n s =
        6 * (n : ℤ) ^ 2 - 32 * (n : ℤ) * (s : ℤ) + 44 * (s : ℤ) ^ 2 := by
  have hlo' : 4 * n ≤ 11 * s := by
    have h : 4 * (n : ℝ) ≤ 11 * (s : ℝ) := by linarith
    exact_mod_cast h
  have hhi' : 8 * s ≤ 3 * n := by
    have h : 8 * (s : ℝ) ≤ 3 * (n : ℝ) := by linarith
    exact_mod_cast h
  exact ⟨ramseyTuranNumber_three_eq_andrasfaiQuad_four hlo' hhi', andrasfaiQuad_four n s⟩

/-! ### Non-Vacuity Witnesses -/

/-- Interior witness for Theorem 1.2: `(n, s) = (19, 7)` satisfies `4n/11 < s < 3n/8` and
`ex(19, 7) = 66`. -/
theorem ramseyTuranNumber_three_nineteen_seven :
    SimpleGraph.ramseyTuranNumber 3 19 7 = 66 := by
  have h := ramseyTuranNumber_three_eq_poly_four (n := 19) (s := 7) (by omega) (by omega)
  norm_num at h
  exact_mod_cast h

/-- Lower-endpoint witness for Theorem 1.2: `(n, s) = (11, 4)` satisfies `s = 4n/11` and
`ex(11, 4) = 22`. -/
theorem ramseyTuranNumber_three_eleven_four :
    SimpleGraph.ramseyTuranNumber 3 11 4 = 22 := by
  have h := ramseyTuranNumber_three_eq_poly_four (n := 11) (s := 4) (by omega) (by omega)
  norm_num at h
  exact_mod_cast h

/-- Upper-endpoint witness for Theorem 1.2: `(n, s) = (8, 3)` satisfies `s = 3n/8` and
`ex(8, 3) = 12`. -/
theorem ramseyTuranNumber_three_eight_three :
    SimpleGraph.ramseyTuranNumber 3 8 3 = 12 := by
  have h := ramseyTuranNumber_three_eq_poly_four (n := 8) (s := 3) (by omega) (by omega)
  norm_num at h
  exact_mod_cast h

end Papers.arxiv_2308_06070
