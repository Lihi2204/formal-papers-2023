module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmad T. Anaqreh, Boglárka G. -Tóth, Tamás
   Vinkó, "Exact Methods for the Longest Induced Cycle Problem", arXiv:2311.15899,
   https://arxiv.org/abs/2311.15899. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.SmallInducedCycle
public import Papers.arxiv_2311_15899.Defs

import CslibFrontier.Foundations.Combinatorics.SimpleGraph.Metric
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.WLOG
import Papers.arxiv_2311_15899.CycleStructure

/-!
# Longest Isometric Cycle and Lokshtanov's Algorithm (`arXiv:2311.15899`, Section 3.3)

This module formalizes Section 3.3 of Ahmad T. Anaqreh, Boglárka G. -Tóth, and Tamás Vinkó,
*"Exact Methods for the Longest Induced Cycle Problem"* (`arXiv:2311.15899`, `main.tex:402–457`),
analyzing Lokshtanov's auxiliary graph `G_k` and Algorithm 3 (`alg:LIC`) for computing the
longest isometric cycle length `LISC` used as a lower bound for the longest induced cycle.

## Formalization Notes on Literal `main.tex:408, 449`

Three discrepancies in the printed prose and pseudocode of Algorithm 3 are formally proved and
sharply repaired here (see `Papers/arxiv_2311_15899/README.md`, `## Formalization Notes`):

1. **Prose typo (`main.tex:408`)**: defining `M_k(u, v) = {(u, x) ∈ V(G_k) : (v, x) ∈ E(G)}` and
   testing `(v, x) ∈ M_k(u, v)` forces `v = u`, which is impossible whenever `⌊k/2⌋ ≥ 1` (`k ≥ 2`)
   (`alg3_prose_mk_typo_false`).
2. **Even-`k` false negative (`main.tex:449`)**: Algorithm 3 tests `(v, x) ∈ M_k(v, u)` (i.e.,
   `d(v, x) = ⌊k/2⌋` and `(u, x) ∈ E(G)`), which is impossible for every even `k = 2r` in any
   bipartite graph (`alg3_literal_false_of_bipartite`), causing Algorithm 3 to miss the isometric
   `4`-cycle in `cycleGraph 4` (`alg3_literal_false_negative_cycleGraph_four`). Lokshtanov's exact
   even-`k` criterion is `d_{G_{2r}}((u, v), (v, u)) = r` (`hasIsometricCycle_two_mul_iff`).
3. **Odd-`k` false positive (`main.tex:449`)**: on `chordedC5` (`cycleGraph 5` plus the single
   chord `{0, 3}`), literal Algorithm 3 accepts `k = 5` via `(u, v, x) = (0, 2, 4)` and path
   `(0, 2) - (1, 3) - (2, 4)` in `G_5`, yet `chordedC5` has no induced or isometric `5`-cycle
   (`alg3_literal_false_positive_chorded_c5`). Lokshtanov's exact odd-`k = 2r + 1` criterion uses
   antipodal vertex-edge triples `(u, v, w)` (`hasIsometricCycle_two_mul_add_one_iff`).

## Main definitions

- `Papers.arxiv_2311_15899.lokshtanovVert`, `lokshtanovGraph`, `lokshtanovTargetSet`: the
  auxiliary graph `G_k = (V_k, E_k)` and target set `M_k(u, v)` (`main.tex:404–446`).
- `Papers.arxiv_2311_15899.Alg3ProseCond`, `Alg3LiteralCond`: the printed prose (`main.tex:408`)
  and pseudocode (`main.tex:449`) test conditions of Algorithm 3.
- `Papers.arxiv_2311_15899.LokshtanovOddVert`, `LokshtanovOddStep`, `LokshtanovOddCond`:
  Lokshtanov's exact antipodal vertex-edge characterization for odd `k = 2r + 1`.
- `Papers.arxiv_2311_15899.chordedC5`: `5`-vertex false-positive counterexample for Algorithm 3.

## Main results

- `Papers.arxiv_2311_15899.hasIsometricCycle_two_mul_iff`: exact characterization of even
  isometric cycles `k = 2r` (`r ≥ 2`) via `G_{2r}`.
- `Papers.arxiv_2311_15899.hasIsometricCycle_two_mul_add_one_iff`: exact characterization of odd
  isometric cycles `k = 2r + 1` (`r ≥ 1`) via antipodal vertex-edge chains.
- `Papers.arxiv_2311_15899.alg3_prose_mk_typo_false`,
  `Papers.arxiv_2311_15899.alg3_literal_false_of_bipartite`,
  `Papers.arxiv_2311_15899.alg3_literal_false_negative_cycleGraph_four`, and
  `Papers.arxiv_2311_15899.alg3_literal_false_positive_chorded_c5`: disproofs of literal
  `main.tex:408, 449`.
-/

public section

open SimpleGraph

namespace Papers.arxiv_2311_15899

/-! ### 1. Lokshtanov's Auxiliary Graph `G_k` and Algorithm 3 Predicates -/

section Definitions

variable {V : Type*} (G : SimpleGraph V)

/-- Vertices of Lokshtanov's auxiliary graph `G_k`: ordered pairs `(u, v)` at distance `⌊k/2⌋`
(`main.tex:404, 431`). -/
abbrev lokshtanovVert (k : ℕ) : Type _ :=
  {p : V × V // G.edist p.1 p.2 = (k / 2 : ℕ)}

/-- Lokshtanov's auxiliary graph `G_k`: `(u, v)` is adjacent to `(w, x)` iff `G.Adj u w` and
`G.Adj v x` (`main.tex:404, 440`). -/
def lokshtanovGraph (k : ℕ) : SimpleGraph (lokshtanovVert G k) where
  Adj p q := G.Adj p.1.1 q.1.1 ∧ G.Adj p.1.2 q.1.2
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun p h ↦ G.loopless.irrefl p.1.1 h.1⟩

/-- Adjacency characterization for `lokshtanovGraph G k`. -/
theorem lokshtanovGraph_adj {k : ℕ} {p q : lokshtanovVert G k} :
    (lokshtanovGraph G k).Adj p q ↔ G.Adj p.1.1 q.1.1 ∧ G.Adj p.1.2 q.1.2 :=
  Iff.rfl

/-- First-coordinate projection homomorphism `G_k →g G`. -/
def lokshtanovFstHom (k : ℕ) : lokshtanovGraph G k →g G where
  toFun p := p.1.1
  map_rel' h := h.1

/-- Second-coordinate projection homomorphism `G_k →g G`. -/
def lokshtanovSndHom (k : ℕ) : lokshtanovGraph G k →g G where
  toFun p := p.1.2
  map_rel' h := h.2

/-- The printed target set `M_k(u, v) := {(u, x) : (u, x) ∈ V(G_k) ∧ (v, x) ∈ E(G)}`
(`main.tex:408`). -/
def lokshtanovTargetSet (k : ℕ) (u v : V) : Set (V × V) :=
  {p | p.1 = u ∧ G.edist p.1 p.2 = (k / 2 : ℕ) ∧ G.Adj v p.2}

/-- Printed prose condition at `main.tex:408`: there exist `(u, v), (v, x) ∈ V(G_k)` with
`(v, x) ∈ M_k(u, v)` and `d_{G_k}((u, v), (v, x)) = ⌊k/2⌋`. -/
def Alg3ProseCond (k : ℕ) : Prop :=
  ∃ (u v x : V) (huv : G.edist u v = (k / 2 : ℕ)) (hvx : G.edist v x = (k / 2 : ℕ)),
    (v, x) ∈ lokshtanovTargetSet G k u v ∧
      (lokshtanovGraph G k).edist ⟨(u, v), huv⟩ ⟨(v, x), hvx⟩ = (k / 2 : ℕ)

/-- Printed pseudocode condition at `main.tex:449`: there exist `(u, v), (v, x) ∈ V(G_k)` with
`(v, x) ∈ M_k(v, u)` and `d_{G_k}((u, v), (v, x)) = ⌊k/2⌋`. -/
def Alg3LiteralCond (k : ℕ) : Prop :=
  ∃ (u v x : V) (huv : G.edist u v = (k / 2 : ℕ)) (hvx : G.edist v x = (k / 2 : ℕ)),
    (v, x) ∈ lokshtanovTargetSet G k v u ∧
      (lokshtanovGraph G k).edist ⟨(u, v), huv⟩ ⟨(v, x), hvx⟩ = (k / 2 : ℕ)

/-- Antipodal vertex-edge triple `(u, v, w)` for odd isometric cycle length `k = 2r + 1`:
`d(u, v) = r`, `d(u, w) = r`, and `G.Adj v w`. -/
abbrev LokshtanovOddVert (r : ℕ) : Type _ :=
  {t : V × V × V // G.edist t.1 t.2.1 = r ∧ G.edist t.1 t.2.2 = r ∧ G.Adj t.2.1 t.2.2}

/-- Single directed step between antipodal vertex-edge triples: `u` moves along an edge of `G` and
the antipodal edge advances from `(v, w)` to `(w, w')`. -/
def LokshtanovOddStep (r : ℕ) (t t' : LokshtanovOddVert G r) : Prop :=
  G.Adj t.1.1 t'.1.1 ∧ t'.1.2.1 = t.1.2.2

/-- Exact Lokshtanov condition for an odd isometric cycle of length `2r + 1`: a length-`r` step
chain `(u_0, v_0, w_0) → ... → (u_r, v_r, w_r)` closing with `u_r = v_0` and `w_r = u_0`. -/
def LokshtanovOddCond (r : ℕ) : Prop :=
  ∃ f : Fin (r + 1) → LokshtanovOddVert G r,
    (∀ i : Fin r, LokshtanovOddStep G r (f i.castSucc) (f i.succ)) ∧
      (f (Fin.last r)).1.1 = (f 0).1.2.1 ∧ (f (Fin.last r)).1.2.2 = (f 0).1.1

end Definitions

/-! ### 2. Exact Lokshtanov Characterizations for Even and Odd `k ≥ 3` -/

section ExactCharacterizations

variable {V : Type*} {G : SimpleGraph V}

/-- Build a walk of length `m` from a sequence `f : ℕ → V` with adjacent consecutive vertices. -/
private def walkOfSeq :
    ∀ {m : ℕ} (f : ℕ → V), (∀ i < m, G.Adj (f i) (f (i + 1))) → G.Walk (f 0) (f m)
  | 0, _, _ => Walk.nil
  | m + 1, f, hadj =>
    Walk.cons (hadj 0 (Nat.zero_lt_succ m))
      (walkOfSeq (fun i ↦ f (i + 1)) fun i hi ↦ hadj (i + 1) (Nat.succ_lt_succ hi))

private lemma walkOfSeq_length :
    ∀ {m : ℕ} (f : ℕ → V) (hadj : ∀ i < m, G.Adj (f i) (f (i + 1))),
      (walkOfSeq f hadj).length = m
  | 0, _, _ => rfl
  | m + 1, f, hadj => by
    simp only [walkOfSeq, Walk.length_cons,
      walkOfSeq_length (fun i ↦ f (i + 1)) (fun i hi ↦ hadj (i + 1) (Nat.succ_lt_succ hi))]

private lemma walkOfSeq_getVert :
    ∀ {m : ℕ} (f : ℕ → V) (hadj : ∀ i < m, G.Adj (f i) (f (i + 1))) {j : ℕ},
      j ≤ m → (walkOfSeq f hadj).getVert j = f j
  | 0, _, _, 0, _ => rfl
  | m + 1, f, hadj, 0, _ => rfl
  | m + 1, f, hadj, j + 1, hj => by
    simp only [walkOfSeq, Walk.getVert_cons_succ]
    exact walkOfSeq_getVert (fun i ↦ f (i + 1))
      (fun i hi ↦ hadj (i + 1) (Nat.succ_lt_succ hi)) (Nat.le_of_succ_le_succ hj)

/-- Distance bound along an adjacent sequence via `Adj.edist_le_edist_add_one` from
`CslibFrontier`. -/
private lemma edist_le_of_adj_seq {m : ℕ} (f : ℕ → V)
    (hadj : ∀ i < m, G.Adj (f i) (f (i + 1))) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ m) :
    G.edist (f a) (f b) ≤ ((b - a : ℕ) : ENat) := by
  obtain ⟨d, rfl⟩ : ∃ d, b = a + d := ⟨b - a, by omega⟩
  rw [Nat.add_sub_cancel_left]
  induction d with
  | zero => simp
  | succ d ih =>
    have hstep : G.edist (f (a + d + 1)) (f a) ≤ G.edist (f (a + d)) (f a) + 1 :=
      (hadj (a + d) (by omega)).symm.edist_le_edist_add_one (f a)
    rw [edist_comm, edist_comm (u := f (a + d))] at hstep
    have hprev := ih (Nat.le_add_right a d) (by omega)
    calc G.edist (f a) (f (a + (d + 1)))
        ≤ G.edist (f a) (f (a + d)) + 1 := by simpa [Nat.add_assoc] using hstep
      _ ≤ (d : ENat) + 1 := add_le_add hprev le_rfl
      _ = ((d + 1 : ℕ) : ENat) := by norm_cast

/-- Wrap-around distance bound along a closed adjacent sequence (`f m = f 0`). -/
private lemma edist_wrap_le_of_adj_seq {m : ℕ} (f : ℕ → V)
    (hadj : ∀ i < m, G.Adj (f i) (f (i + 1))) (hclose : f m = f 0)
    {a b : ℕ} (hab : a ≤ b) (hb : b ≤ m) :
    G.edist (f a) (f b) ≤ ((m - (b - a) : ℕ) : ENat) := by
  have h1 : G.edist (f b) (f 0) ≤ ((m - b : ℕ) : ENat) := by
    rw [← hclose]
    exact edist_le_of_adj_seq f hadj hb le_rfl
  have h2 : G.edist (f 0) (f a) ≤ (a : ENat) := by
    simpa using edist_le_of_adj_seq f hadj (Nat.zero_le a) (by omega)
  calc G.edist (f a) (f b)
      = G.edist (f b) (f a) := edist_comm
    _ ≤ G.edist (f b) (f 0) + G.edist (f 0) (f a) := G.edist_triangle
    _ ≤ ((m - b : ℕ) : ENat) + (a : ENat) := add_le_add h1 h2
    _ = ((m - (b - a) : ℕ) : ENat) := by
      have : m - b + a = m - (b - a) := by omega
      rw [← Nat.cast_add, this]

/-- Convert a closed adjacent sequence of length `m ≥ 3` whose exact `edist` values match the
cycle metric into an isometric cycle of length `m`. -/
private lemma hasIsometricCycle_of_adj_seq {m : ℕ} (hm : 3 ≤ m) (f : ℕ → V)
    (hadj : ∀ i < m, G.Adj (f i) (f (i + 1))) (hclose : f m = f 0)
    (hedist : ∀ a b : ℕ, a ≤ b → b ≤ m →
      G.edist (f a) (f b) = ((min (b - a) (m - (b - a)) : ℕ) : ENat)) :
    HasIsometricCycle G m := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  let tailWalk : G.Walk (f 1) (f 0) :=
    (walkOfSeq (fun i ↦ f (i + 1)) fun i hi ↦ hadj (i + 1) (Nat.succ_lt_succ hi)).copy rfl hclose
  let c : G.Walk (f 0) (f 0) := Walk.cons (hadj 0 (Nat.zero_lt_succ n)) tailWalk
  have htail_len : tailWalk.length = n := by
    simp [tailWalk, walkOfSeq_length]
  have hc_len : c.length = n + 1 := by
    simp [c, htail_len]
  have htail_getVert : ∀ j ≤ n, tailWalk.getVert j = f (j + 1) := by
    intro j hj
    simp only [tailWalk, Walk.getVert_copy]
    exact walkOfSeq_getVert (fun i ↦ f (i + 1))
      (fun i hi ↦ hadj (i + 1) (Nat.succ_lt_succ hi)) hj
  have hc_getVert : ∀ j ≤ n + 1, c.getVert j = f j := by
    intro j hj
    cases j with
    | zero => rfl
    | succ j =>
      simp only [c, Walk.getVert_cons_succ]
      exact htail_getVert j (Nat.le_of_succ_le_succ hj)
  have hne : ∀ a b : ℕ, a < b → b < n + 1 → f a ≠ f b := by
    intro a b hab hb heq
    have h0 := hedist a b (le_of_lt hab) (le_of_lt hb)
    rw [heq, edist_self] at h0
    have hmin0 : min (b - a) (n + 1 - (b - a)) = 0 := by exact_mod_cast h0.symm
    omega
  have htail_path : tailWalk.IsPath := by
    rw [Walk.isPath_def]
    refine List.nodup_iff_injective_getElem.mpr fun ⟨i, hi⟩ ⟨j, hj⟩ heq ↦ ?_
    simp only [Fin.mk.injEq]
    dsimp only at heq
    rw [Walk.support_getElem_eq_getVert, Walk.support_getElem_eq_getVert] at heq
    rw [Walk.length_support, htail_len] at hi hj
    rw [htail_getVert i (by omega), htail_getVert j (by omega)] at heq
    by_contra hneq
    wlog hlt : i < j generalizing i j
    · exact this j hj i hi heq.symm (Ne.symm hneq) (by omega)
    by_cases hjlast : j = n
    · subst hjlast
      rw [hclose] at heq
      exact hne 0 (i + 1) (by omega) (by omega) heq.symm
    · exact hne (i + 1) (j + 1) (by omega) (by omega) heq
  have hc_cyc : c.IsCycle := by
    rw [Walk.isCycle_iff_isPath_tail_and_le_length]
    exact ⟨by simpa [c] using htail_path, by omega⟩
  refine hasIsometricCycle_iff.mpr ⟨f 0, c, isIsometricCycle_iff.mpr ⟨hc_cyc, ?_⟩, hc_len⟩
  intro a b hab hb
  rw [hc_len] at hb ⊢
  rw [hc_getVert a (by omega), hc_getVert b hb]
  have hreach : G.Reachable (f a) (f b) := by
    apply reachable_of_edist_ne_top
    rw [hedist a b hab hb]
    exact ENat.natCast_ne_top _
  have hcoe : (G.dist (f a) (f b) : ENat) = ((min (b - a) (n + 1 - (b - a)) : ℕ) : ENat) :=
    (hreach.coe_dist_eq_edist).trans (hedist a b hab hb)
  exact_mod_cast hcoe

/-- Exact `edist` along an isometric cycle `c`. -/
private lemma edist_of_isIsometricCycle {u : V} {c : G.Walk u u} (hc : IsIsometricCycle G c)
    {a b : ℕ} (hab : a ≤ b) (hb : b ≤ c.length) :
    G.edist (c.getVert a) (c.getVert b) = ((min (b - a) (c.length - (b - a)) : ℕ) : ENat) := by
  have hc' := isIsometricCycle_iff.mp hc
  have hreach : G.Reachable (c.getVert a) (c.getVert b) :=
    (c.take a).reachable.symm.trans (c.take b).reachable
  rw [← hreach.coe_dist_eq_edist, hc'.2 a b hab hb]

/-- **Even Lokshtanov Theorem (`k = 2r`, `r ≥ 2`)**: `G` contains an isometric cycle of even
length `2r` iff there exists `(u, v) ∈ V(G_{2r})` whose distance to `(v, u)` in `G_{2r}` equals
`r` (sharp repair of Algorithm 3 for even `k`, `main.tex:404, 449`). -/
theorem hasIsometricCycle_two_mul_iff {r : ℕ} (hr : 2 ≤ r) :
    HasIsometricCycle G (2 * r) ↔
      ∃ p : lokshtanovVert G (2 * r),
        (lokshtanovGraph G (2 * r)).edist p ⟨(p.1.2, p.1.1), edist_comm.trans p.2⟩ =
          (r : ENat) := by
  have hhalf : (2 * r) / 2 = r := Nat.mul_div_right r (by decide)
  constructor
  · intro h
    obtain ⟨u, c, hc, hlen⟩ := hasIsometricCycle_iff.mp h
    have h0l : c.getVert (2 * r) = c.getVert 0 := by
      rw [← hlen, Walk.getVert_length, Walk.getVert_zero]
    have hvert : ∀ i ≤ r, G.edist (c.getVert i) (c.getVert (i + r)) = ((2 * r) / 2 : ℕ) := by
      intro i hi
      rw [hhalf]
      have h := edist_of_isIsometricCycle hc (a := i) (b := i + r) (by omega) (by omega)
      have hmin : min (i + r - i) (c.length - (i + r - i)) = r := by omega
      rwa [hmin] at h
    let g : ℕ → lokshtanovVert G (2 * r) := fun i ↦
      if hi : i ≤ r then ⟨(c.getVert i, c.getVert (i + r)), hvert i hi⟩
      else ⟨(c.getVert 0, c.getVert r), by simpa using hvert 0 (Nat.zero_le r)⟩
    have hg_adj : ∀ i < r, (lokshtanovGraph G (2 * r)).Adj (g i) (g (i + 1)) := by
      intro i hi
      have hi1 : i ≤ r := by omega
      have hi2 : i + 1 ≤ r := by omega
      simp only [g, hi1, hi2, ↓reduceDIte]
      refine ⟨c.adj_getVert_succ (show i < c.length by omega), ?_⟩
      change G.Adj (c.getVert (i + r)) (c.getVert (i + 1 + r))
      rw [show i + 1 + r = i + r + 1 by omega]
      exact c.adj_getVert_succ (show i + r < c.length by omega)
    let p₀ : lokshtanovVert G (2 * r) := g 0
    have hgr : g r = ⟨(p₀.1.2, p₀.1.1), edist_comm.trans p₀.2⟩ := by
      apply Subtype.ext
      simp only [g, p₀, le_refl, Nat.zero_le, ↓reduceDIte, zero_add]
      exact Prod.ext rfl (by rw [show r + r = 2 * r by omega, h0l])
    refine ⟨p₀, le_antisymm ?_ ?_⟩
    · have hle := edist_le_of_adj_seq g hg_adj (Nat.zero_le r) le_rfl
      simpa [p₀, hgr] using hle
    · have hproj := (lokshtanovFstHom G (2 * r)).edist_le p₀
        ⟨(p₀.1.2, p₀.1.1), edist_comm.trans p₀.2⟩
      have hp0 : G.edist p₀.1.1 p₀.1.2 = (r : ENat) := by
        simpa [hhalf] using p₀.2
      simpa [lokshtanovFstHom, hp0] using hproj
  · rintro ⟨p, hdist⟩
    obtain ⟨w, hwlen⟩ := exists_walk_of_edist_eq_coe hdist
    let f : ℕ → V := fun i ↦
      if i ≤ r then (w.getVert i).1.1 else (w.getVert (i - r)).1.2
    have hf0 : f 0 = p.1.1 := by simp [f]
    have hfr : f r = p.1.2 := by
      simp only [f, le_refl, ↓reduceIte, ← hwlen, Walk.getVert_length]
    have hf2r : f (2 * r) = f 0 := by
      have hnot : ¬ 2 * r ≤ r := by omega
      have h1 : f (2 * r) = (w.getVert r).1.2 := by
        simp only [f, hnot, ↓reduceIte, show 2 * r - r = r by omega]
      have hwr : w.getVert r = ⟨(p.1.2, p.1.1), edist_comm.trans p.2⟩ :=
        (congrArg w.getVert hwlen.symm).trans (Walk.getVert_length w)
      rw [h1, hwr, hf0]
    have hanti : ∀ i ≤ r, G.edist (f i) (f (i + r)) = (r : ENat) := by
      intro i hi
      by_cases hi0 : i = 0
      · subst hi0
        simpa [hf0, hfr, hhalf] using p.2
      · have hnot : ¬ i + r ≤ r := by omega
        have h1 : f i = (w.getVert i).1.1 := by simp [f, hi]
        have h2 : f (i + r) = (w.getVert i).1.2 := by
          simp only [f, hnot, ↓reduceIte, Nat.add_sub_cancel]
        rw [h1, h2]
        simpa [hhalf] using (w.getVert i).2
    have hf_adj : ∀ i < 2 * r, G.Adj (f i) (f (i + 1)) := by
      intro i hi
      by_cases hlt : i < r
      · have h1 : f i = (w.getVert i).1.1 := by simp [f, show i ≤ r by omega]
        have h2 : f (i + 1) = (w.getVert (i + 1)).1.1 := by simp [f, show i + 1 ≤ r by omega]
        rw [h1, h2]
        exact (w.adj_getVert_succ (by omega)).1
      · by_cases heq : i = r
        · rw [heq]
          have h1 : f r = (w.getVert 0).1.2 := by
            rw [Walk.getVert_zero]
            exact hfr
          have h2 : f (r + 1) = (w.getVert 1).1.2 := by
            have hnot : ¬ r + 1 ≤ r := by omega
            simp only [f, hnot, ↓reduceIte, show r + 1 - r = 1 by omega]
          rw [h1, h2]
          exact (w.adj_getVert_succ (by omega)).2
        · have hnot1 : ¬ i ≤ r := by omega
          have hnot2 : ¬ i + 1 ≤ r := by omega
          have h1 : f i = (w.getVert (i - r)).1.2 := by simp [f, hnot1]
          have h2 : f (i + 1) = (w.getVert (i - r + 1)).1.2 := by
            simp only [f, hnot2, ↓reduceIte, show i + 1 - r = i - r + 1 by omega]
          rw [h1, h2]
          exact (w.adj_getVert_succ (by omega)).2
    refine hasIsometricCycle_of_adj_seq (by omega) f hf_adj hf2r fun a b hab hb ↦ ?_
    refine le_antisymm ?_ ?_
    · have h1 := edist_le_of_adj_seq f hf_adj hab hb
      have h2 := edist_wrap_le_of_adj_seq f hf_adj hf2r hab hb
      by_cases hle : b - a ≤ 2 * r - (b - a)
      · rwa [min_eq_left hle]
      · rwa [min_eq_right (le_of_not_ge hle)]
    · -- Lower bound via triangle inequality from antipodal pairs `(f j, f (j + r))`.
      have hle_of_add : ∀ {x y : ℕ} {e : ENat},
          ((x + y : ℕ) : ENat) ≤ (x : ENat) + e → (y : ENat) ≤ e := by
        intro x y e h
        cases e with
        | top => exact le_top
        | coe z =>
          rw [← Nat.cast_add] at h
          have hnat : x + y ≤ x + z := by exact_mod_cast h
          exact_mod_cast (show y ≤ z by omega)
      by_cases hle : b - a ≤ r
      · rw [min_eq_left (by omega)]
        by_cases hbr : b ≤ r
        · -- `0 ≤ a ≤ b ≤ r`: use `(f 0, f r)`
          have htri : G.edist (f 0) (f r) ≤
              G.edist (f 0) (f a) + (G.edist (f a) (f b) + G.edist (f b) (f r)) :=
            le_trans G.edist_triangle (add_le_add le_rfl G.edist_triangle)
          have h0a := edist_le_of_adj_seq f hf_adj (Nat.zero_le a) (by omega)
          have hbr' := edist_le_of_adj_seq f hf_adj hbr (by omega)
          have h0r : G.edist (f 0) (f r) = (r : ENat) := by
            simpa using hanti 0 (Nat.zero_le r)
          rw [h0r] at htri
          have hcomb : ((a + (r - b) + (b - a) : ℕ) : ENat) ≤
              ((a + (r - b) : ℕ) : ENat) + G.edist (f a) (f b) := by
            have hsum : a + (r - b) + (b - a) = r := by omega
            rw [hsum, Nat.cast_add]
            calc (r : ENat)
                ≤ G.edist (f 0) (f a) + (G.edist (f a) (f b) + G.edist (f b) (f r)) := htri
              _ ≤ (a : ENat) + (G.edist (f a) (f b) + ((r - b : ℕ) : ENat)) :=
                add_le_add (by simpa using h0a) (add_le_add le_rfl hbr')
              _ = (a : ENat) + ((r - b : ℕ) : ENat) + G.edist (f a) (f b) := by
                rw [add_comm (G.edist (f a) (f b)), ← add_assoc]
          exact hle_of_add hcomb
        · by_cases har : a ≤ r
          · -- `a ≤ r < b`, `b - a ≤ r`: use antipodal pair at `j = b - r ≤ a`.
            let j := b - r
            have hj_le_a : j ≤ a := by omega
            have htri : G.edist (f j) (f b) ≤ G.edist (f j) (f a) + G.edist (f a) (f b) :=
              G.edist_triangle
            have hja := edist_le_of_adj_seq f hf_adj hj_le_a (by omega)
            have hjanti : G.edist (f j) (f b) = (r : ENat) := by
              have hbr_eq : j + r = b := by omega
              rw [← hbr_eq]
              exact hanti j (by omega)
            rw [hjanti] at htri
            have hcomb : (((a - j) + (b - a) : ℕ) : ENat) ≤
                ((a - j : ℕ) : ENat) + G.edist (f a) (f b) := by
              have hsum : (a - j) + (b - a) = r := by omega
              rw [hsum]
              exact le_trans htri (add_le_add hja le_rfl)
            exact hle_of_add hcomb
          · -- `r < a ≤ b ≤ 2r`: use `(f r, f (2r))` (same as `(f 0, f r)` by `hf2r`).
            have htri : G.edist (f r) (f (2 * r)) ≤
                G.edist (f r) (f a) + (G.edist (f a) (f b) + G.edist (f b) (f (2 * r))) :=
              le_trans G.edist_triangle (add_le_add le_rfl G.edist_triangle)
            have hra := edist_le_of_adj_seq f hf_adj (show r ≤ a by omega) (by omega)
            have hb2 := edist_le_of_adj_seq f hf_adj hb le_rfl
            have hr2 : G.edist (f r) (f (2 * r)) = (r : ENat) := by
              rw [hf2r, edist_comm]
              simpa using hanti 0 (Nat.zero_le r)
            rw [hr2] at htri
            have hcomb : (((a - r) + (2 * r - b) + (b - a) : ℕ) : ENat) ≤
                (((a - r) + (2 * r - b) : ℕ) : ENat) + G.edist (f a) (f b) := by
              have hsum : (a - r) + (2 * r - b) + (b - a) = r := by omega
              rw [hsum, Nat.cast_add]
              calc (r : ENat)
                  ≤ G.edist (f r) (f a) +
                      (G.edist (f a) (f b) + G.edist (f b) (f (2 * r))) := htri
                _ ≤ ((a - r : ℕ) : ENat) + (G.edist (f a) (f b) + ((2 * r - b : ℕ) : ENat)) :=
                  add_le_add hra (add_le_add le_rfl hb2)
                _ = ((a - r : ℕ) : ENat) + ((2 * r - b : ℕ) : ENat) + G.edist (f a) (f b) := by
                  rw [add_comm (G.edist (f a) (f b)), ← add_assoc]
            exact hle_of_add hcomb
      · -- `b - a > r`: use antipodal pair at `j = b - r > a`.
        rw [min_eq_right (by omega)]
        let j := b - r
        have ha_le_j : a ≤ j := by omega
        have htri : G.edist (f j) (f b) ≤ G.edist (f j) (f a) + G.edist (f a) (f b) :=
          G.edist_triangle
        have haj : G.edist (f j) (f a) ≤ ((j - a : ℕ) : ENat) := by
          rw [edist_comm]
          exact edist_le_of_adj_seq f hf_adj ha_le_j (by omega)
        have hjanti : G.edist (f j) (f b) = (r : ENat) := by
          have hbr_eq : j + r = b := by omega
          rw [← hbr_eq]
          exact hanti j (by omega)
        rw [hjanti] at htri
        have hcomb : (((j - a) + (2 * r - (b - a)) : ℕ) : ENat) ≤
            ((j - a : ℕ) : ENat) + G.edist (f a) (f b) := by
          have hsum : (j - a) + (2 * r - (b - a)) = r := by omega
          rw [hsum]
          exact le_trans htri (add_le_add haj le_rfl)
        exact hle_of_add hcomb

/-- **Odd Lokshtanov Theorem (`k = 2r + 1`, `r ≥ 1`)**: `G` contains an isometric cycle of odd
length `2r + 1` iff there exists a closed length-`r` chain of antipodal vertex-edge triples
`(u_i, v_i, w_i)` (`LokshtanovOddCond G r`; sharp repair of Algorithm 3 for odd `k`,
`main.tex:404, 449`). -/
theorem hasIsometricCycle_two_mul_add_one_iff {r : ℕ} (hr : 1 ≤ r) :
    HasIsometricCycle G (2 * r + 1) ↔ LokshtanovOddCond G r := by
  constructor
  · intro h
    obtain ⟨u, c, hc, hlen⟩ := hasIsometricCycle_iff.mp h
    have h0l : c.getVert (2 * r + 1) = c.getVert 0 := by
      rw [← hlen, Walk.getVert_length, Walk.getVert_zero]
    let f : Fin (r + 1) → LokshtanovOddVert G r := fun i ↦
      ⟨(c.getVert i.val, c.getVert (i.val + r), c.getVert (i.val + r + 1)), by
        refine ⟨?_, ?_, c.adj_getVert_succ (by omega)⟩
        · have h1 := edist_of_isIsometricCycle hc (a := i.val) (b := i.val + r)
            (by omega) (by omega)
          have hmin : min (i.val + r - i.val) (c.length - (i.val + r - i.val)) = r := by omega
          rwa [hmin] at h1
        · have h2 := edist_of_isIsometricCycle hc (a := i.val) (b := i.val + r + 1)
            (by omega) (by omega)
          have hmin : min (i.val + r + 1 - i.val) (c.length - (i.val + r + 1 - i.val)) = r := by
            omega
          rwa [hmin] at h2⟩
    refine ⟨f, fun i ↦ ?_, ?_, ?_⟩
    · refine ⟨c.adj_getVert_succ (by omega), ?_⟩
      simp only [f, Fin.val_succ, Fin.val_castSucc]
      rw [show i.val + 1 + r = i.val + r + 1 by omega]
    · simp [f]
    · simp only [f, Fin.val_last, Fin.val_zero]
      rw [show r + r + 1 = 2 * r + 1 by omega, h0l]
  · rintro ⟨g, hstep, hclose1, hclose2⟩
    let f : ℕ → V := fun i ↦
      if hi : i ≤ r then (g ⟨i, by omega⟩).1.1
      else if hi2 : i ≤ 2 * r then (g ⟨i - r, by omega⟩).1.2.1
      else (g 0).1.1
    have hf_le_r : ∀ i (hi : i ≤ r), f i = (g ⟨i, by omega⟩).1.1 := by
      intro i hi; simp [f, hi]
    have hf_mid : ∀ j (hj : j ≤ r), f (j + r) = (g ⟨j, by omega⟩).1.2.1 := by
      intro j hj
      by_cases hj0 : j = 0
      · subst hj0
        rw [zero_add, hf_le_r r le_rfl]
        exact hclose1
      · have hnot : ¬ j + r ≤ r := by omega
        have hle2 : j + r ≤ 2 * r := by omega
        simp only [f, hnot, hle2, ↓reduceDIte, Nat.add_sub_cancel]
    have hf_w : ∀ j (hj : j ≤ r), f (j + r + 1) = (g ⟨j, by omega⟩).1.2.2 := by
      intro j hj
      by_cases hjr : j = r
      · have hidx : j + r + 1 = 2 * r + 1 := by omega
        have hnot1 : ¬ 2 * r + 1 ≤ r := by omega
        have hnot2 : ¬ 2 * r + 1 ≤ 2 * r := by omega
        have hfin : (⟨j, by omega⟩ : Fin (r + 1)) = Fin.last r := Fin.ext hjr
        rw [hidx, hfin]
        simp only [f, hnot1, hnot2, ↓reduceDIte]
        exact hclose2.symm
      · have h1 := hf_mid (j + 1) (by omega)
        have hstepj := (hstep ⟨j, by omega⟩).2
        have heq_idx : j + 1 + r = j + r + 1 := by omega
        rw [← heq_idx, h1]
        exact hstepj
    have hf_close : f (2 * r + 1) = f 0 := by
      have h1 := hf_w r le_rfl
      rw [show r + r + 1 = 2 * r + 1 by omega] at h1
      rw [h1, hf_le_r 0 (Nat.zero_le r)]
      exact hclose2
    have hf_adj : ∀ i < 2 * r + 1, G.Adj (f i) (f (i + 1)) := by
      intro i hi
      by_cases hlt : i < r
      · rw [hf_le_r i (by omega), hf_le_r (i + 1) (by omega)]
        exact (hstep ⟨i, hlt⟩).1
      · let j := i - r
        have hj : j ≤ r := by omega
        have hi_eq : j + r = i := by omega
        rw [← hi_eq, hf_mid j hj, hf_w j hj]
        exact (g ⟨j, by omega⟩).2.2.2
    have hanti_v : ∀ j (hj : j ≤ r), G.edist (f j) (f (j + r)) = (r : ENat) := by
      intro j hj
      rw [hf_le_r j hj, hf_mid j hj]
      exact (g ⟨j, by omega⟩).2.1
    have hanti_w : ∀ j (hj : j ≤ r), G.edist (f j) (f (j + r + 1)) = (r : ENat) := by
      intro j hj
      rw [hf_le_r j hj, hf_w j hj]
      exact (g ⟨j, by omega⟩).2.2.1
    refine hasIsometricCycle_of_adj_seq (by omega) f hf_adj hf_close fun a b hab hb ↦ ?_
    refine le_antisymm ?_ ?_
    · have h1 := edist_le_of_adj_seq f hf_adj hab hb
      have h2 := edist_wrap_le_of_adj_seq f hf_adj hf_close hab hb
      by_cases hle : b - a ≤ 2 * r + 1 - (b - a)
      · rwa [min_eq_left hle]
      · rwa [min_eq_right (le_of_not_ge hle)]
    · have hle_of_add : ∀ {x y : ℕ} {e : ENat},
          ((x + y : ℕ) : ENat) ≤ (x : ENat) + e → (y : ENat) ≤ e := by
        intro x y e h
        cases e with
        | top => exact le_top
        | coe z =>
          rw [← Nat.cast_add] at h
          have hnat : x + y ≤ x + z := by exact_mod_cast h
          exact_mod_cast (show y ≤ z by omega)
      by_cases hle : b - a ≤ r
      · rw [min_eq_left (by omega)]
        by_cases hbr : b ≤ r
        · -- `0 ≤ a ≤ b ≤ r`: use `(f 0, f r)`.
          have htri : G.edist (f 0) (f r) ≤
              G.edist (f 0) (f a) + (G.edist (f a) (f b) + G.edist (f b) (f r)) :=
            le_trans G.edist_triangle (add_le_add le_rfl G.edist_triangle)
          have h0a := edist_le_of_adj_seq f hf_adj (Nat.zero_le a) (by omega)
          have hbr' := edist_le_of_adj_seq f hf_adj hbr (by omega)
          have h0r : G.edist (f 0) (f r) = (r : ENat) := by
            simpa using hanti_v 0 (Nat.zero_le r)
          rw [h0r] at htri
          have hcomb : ((a + (r - b) + (b - a) : ℕ) : ENat) ≤
              ((a + (r - b) : ℕ) : ENat) + G.edist (f a) (f b) := by
            have hsum : a + (r - b) + (b - a) = r := by omega
            rw [hsum, Nat.cast_add]
            calc (r : ENat)
                ≤ G.edist (f 0) (f a) + (G.edist (f a) (f b) + G.edist (f b) (f r)) := htri
              _ ≤ (a : ENat) + (G.edist (f a) (f b) + ((r - b : ℕ) : ENat)) :=
                add_le_add (by simpa using h0a) (add_le_add le_rfl hbr')
              _ = (a : ENat) + ((r - b : ℕ) : ENat) + G.edist (f a) (f b) := by
                rw [add_comm (G.edist (f a) (f b)), ← add_assoc]
          exact hle_of_add hcomb
        · by_cases har : a ≤ r
          · -- `a ≤ r < b` and `b - a ≤ r`: use `(f j, f (j + r))` at `j = b - r ≤ a`.
            let j := b - r
            have hj_le_a : j ≤ a := by omega
            have htri : G.edist (f j) (f b) ≤ G.edist (f j) (f a) + G.edist (f a) (f b) :=
              G.edist_triangle
            have hja := edist_le_of_adj_seq f hf_adj hj_le_a (by omega)
            have hjanti : G.edist (f j) (f b) = (r : ENat) := by
              have hjb : j + r = b := by omega
              rw [← hjb]
              exact hanti_v j (by omega)
            rw [hjanti] at htri
            have hcomb : (((a - j) + (b - a) : ℕ) : ENat) ≤
                ((a - j : ℕ) : ENat) + G.edist (f a) (f b) := by
              have hsum : (a - j) + (b - a) = r := by omega
              rw [hsum]
              exact le_trans htri (add_le_add hja le_rfl)
            exact hle_of_add hcomb
          · -- `r + 1 ≤ a ≤ b ≤ 2r + 1`: use `(f (r + 1), f (2r + 1))` = `(f (r + 1), f 0)`.
            have htri : G.edist (f (r + 1)) (f (2 * r + 1)) ≤
                G.edist (f (r + 1)) (f a) +
                  (G.edist (f a) (f b) + G.edist (f b) (f (2 * r + 1))) :=
              le_trans G.edist_triangle (add_le_add le_rfl G.edist_triangle)
            have hra := edist_le_of_adj_seq f hf_adj (show r + 1 ≤ a by omega) (by omega)
            have hb2 := edist_le_of_adj_seq f hf_adj hb le_rfl
            have hr2 : G.edist (f (r + 1)) (f (2 * r + 1)) = (r : ENat) := by
              rw [hf_close, edist_comm]
              simpa using hanti_w 0 (Nat.zero_le r)
            rw [hr2] at htri
            have hcomb : (((a - (r + 1)) + (2 * r + 1 - b) + (b - a) : ℕ) : ENat) ≤
                (((a - (r + 1)) + (2 * r + 1 - b) : ℕ) : ENat) + G.edist (f a) (f b) := by
              have hsum : (a - (r + 1)) + (2 * r + 1 - b) + (b - a) = r := by omega
              rw [hsum, Nat.cast_add]
              calc (r : ENat)
                  ≤ G.edist (f (r + 1)) (f a) +
                      (G.edist (f a) (f b) + G.edist (f b) (f (2 * r + 1))) := htri
                _ ≤ ((a - (r + 1) : ℕ) : ENat) +
                      (G.edist (f a) (f b) + ((2 * r + 1 - b : ℕ) : ENat)) :=
                  add_le_add hra (add_le_add le_rfl hb2)
                _ = ((a - (r + 1) : ℕ) : ENat) +
                      ((2 * r + 1 - b : ℕ) : ENat) + G.edist (f a) (f b) := by
                  rw [add_comm (G.edist (f a) (f b)), ← add_assoc]
            exact hle_of_add hcomb
      · -- `b - a ≥ r + 1`: use `(f j, f (j + r + 1))` at `j = b - (r + 1) ≥ a`.
        rw [min_eq_right (by omega)]
        let j := b - (r + 1)
        have ha_le_j : a ≤ j := by omega
        have htri : G.edist (f j) (f b) ≤ G.edist (f j) (f a) + G.edist (f a) (f b) :=
          G.edist_triangle
        have haj : G.edist (f j) (f a) ≤ ((j - a : ℕ) : ENat) := by
          rw [edist_comm]
          exact edist_le_of_adj_seq f hf_adj ha_le_j (by omega)
        have hjanti : G.edist (f j) (f b) = (r : ENat) := by
          have hjb : j + r + 1 = b := by omega
          rw [← hjb]
          exact hanti_w j (by omega)
        rw [hjanti] at htri
        have hcomb : (((j - a) + (2 * r + 1 - (b - a)) : ℕ) : ENat) ≤
            ((j - a : ℕ) : ENat) + G.edist (f a) (f b) := by
          have hsum : (j - a) + (2 * r + 1 - (b - a)) = r := by omega
          rw [hsum]
          exact le_trans htri (add_le_add haj le_rfl)
        exact hle_of_add hcomb

/-- Unified Lokshtanov exact characterization for every `k ≥ 3`. -/
theorem hasIsometricCycle_iff_lokshtanov {k : ℕ} (hk : 3 ≤ k) :
    HasIsometricCycle G k ↔
      if k % 2 = 0 then
        ∃ p : lokshtanovVert G k,
          (lokshtanovGraph G k).edist p ⟨(p.1.2, p.1.1), edist_comm.trans p.2⟩ =
            ((k / 2 : ℕ) : ENat)
      else
        LokshtanovOddCond G (k / 2) := by
  by_cases heven : k % 2 = 0
  · simp only [heven, ↓reduceIte]
    have hk_eq : k = 2 * (k / 2) := by omega
    conv_lhs => rw [hk_eq]
    rw [hasIsometricCycle_two_mul_iff (by omega)]
    rw [← hk_eq]
  · simp only [heven, ↓reduceIte]
    have hk_eq : k = 2 * (k / 2) + 1 := by omega
    conv_lhs => rw [hk_eq]
    exact hasIsometricCycle_two_mul_add_one_iff (by omega)

end ExactCharacterizations

/-! ### 3. Disproofs of Literal Algorithm 3 (`main.tex:408, 449`) and Non-Vacuity Witnesses -/

section DisproofsAndWitnesses

/-- Disproof 1 (`main.tex:408` prose typo): the prose condition `(v, x) ∈ M_k(u, v)` forces
`v = u`, contradicting `d(u, v) = ⌊k/2⌋ ≥ 1` for every graph `G` and every `k ≥ 2`. -/
theorem alg3_prose_mk_typo_false {V : Type*} (G : SimpleGraph V) {k : ℕ} (hk : 2 ≤ k) :
    ¬ Alg3ProseCond G k := by
  rintro ⟨u, v, x, huv, _, ⟨hvu, _, _⟩, _⟩
  subst hvu
  rw [edist_self] at huv
  have hzero : 0 = k / 2 := by exact_mod_cast huv
  omega

/-- Along any walk of length `m` in a `2`-colorable graph, the endpoint colors agree iff `m` is
even. -/
private lemma walk_color_parity {V : Type*} {G : SimpleGraph V} (c : V → Bool)
    (hc : ∀ u v : V, G.Adj u v → c u ≠ c v) :
    ∀ {u v : V} (p : G.Walk u v), c v = (if p.length % 2 = 0 then c u else !c u)
  | u, _, Walk.nil => by simp
  | u, w, Walk.cons hadj q => by
    have ih := walk_color_parity c hc q
    have hne := hc _ _ hadj
    have hflip : ∀ a b : Bool, a ≠ b → b = !a := by decide
    have hv : c _ = !c u := hflip _ _ hne
    rw [ih, hv, Walk.length_cons]
    by_cases hmod : q.length % 2 = 0
    · have hmod1 : (q.length + 1) % 2 ≠ 0 := by omega
      simp [hmod, hmod1]
    · have hmod1 : (q.length + 1) % 2 = 0 := by omega
      simp [hmod, hmod1]

/-- Disproof 2a (`main.tex:449` even-`k` false negative on all bipartite graphs): if `G` admits a
proper `2`-coloring, then literal Algorithm 3 rejects every even cycle length `k = 2r`. -/
theorem alg3_literal_false_of_bipartite {V : Type*} {G : SimpleGraph V} (c : V → Bool)
    (hc : ∀ u v : V, G.Adj u v → c u ≠ c v) (r : ℕ) :
    ¬ Alg3LiteralCond G (2 * r) := by
  rintro ⟨u, v, x, huv, hvx, ⟨_, _, hux⟩, _⟩
  obtain ⟨p1, hp1⟩ := exists_walk_of_edist_eq_coe huv
  obtain ⟨p2, hp2⟩ := exists_walk_of_edist_eq_coe hvx
  have h1 := walk_color_parity c hc p1
  have h2 := walk_color_parity c hc p2
  rw [hp1] at h1
  rw [hp2] at h2
  have hcu_x : c x = c u := by
    rw [h2, h1]
    split_ifs <;> simp
  exact hc u x hux hcu_x.symm

/-- `cycleGraph 4` has an isometric `4`-cycle (concrete even witness). -/
theorem hasIsometricCycle_cycleGraph_four : HasIsometricCycle (cycleGraph 4) 4 := by
  let f : ℕ → Fin 4 := fun i ↦ ⟨i % 4, Nat.mod_lt _ (by decide)⟩
  have hadj : ∀ i < 4, (cycleGraph 4).Adj (f i) (f (i + 1)) := by
    intro i hi
    interval_cases i <;> decide
  have hclose : f 4 = f 0 := by decide
  have hcommon : ∀ u v : Fin 4, u ≠ v → ¬ (cycleGraph 4).Adj u v →
      ∃ w : Fin 4, (cycleGraph 4).Adj u w ∧ (cycleGraph 4).Adj v w := by decide
  have hdist_val : ∀ u v : Fin 4,
      (cycleGraph 4).edist u v =
        if u = v then 0 else if (cycleGraph 4).Adj u v then 1 else 2 := by
    intro u v
    by_cases heq : u = v
    · subst heq; simp
    · simp only [heq, ↓reduceIte]
      by_cases ha : (cycleGraph 4).Adj u v
      · simp only [ha, ↓reduceIte]; exact edist_eq_one_iff_adj.mpr ha
      · simp only [ha, ↓reduceIte]
        rw [edist_eq_two_iff]
        obtain ⟨w, hw1, hw2⟩ := hcommon u v heq ha
        exact ⟨heq, ha, ⟨w, hw1, hw2⟩⟩
  have hedist_all : ∀ a b : Fin 4, (cycleGraph 4).edist a b =
      ((min ((b.val + 4 - a.val) % 4) ((a.val + 4 - b.val) % 4) : ℕ) : ENat) := by
    intro a b
    rw [hdist_val a b]
    fin_cases a <;> fin_cases b <;> decide
  refine hasIsometricCycle_of_adj_seq (by decide) f hadj hclose fun a b hab hb ↦ ?_
  rw [hedist_all (f a) (f b)]
  congr 1
  dsimp [f]
  omega

/-- Disproof 2b (`main.tex:449` concrete false negative): `cycleGraph 4` has an isometric
`4`-cycle, yet literal Algorithm 3 fails on `k = 4`. -/
theorem alg3_literal_false_negative_cycleGraph_four :
    HasIsometricCycle (cycleGraph 4) 4 ∧ ¬ Alg3LiteralCond (cycleGraph 4) 4 := by
  refine ⟨hasIsometricCycle_cycleGraph_four, ?_⟩
  exact alg3_literal_false_of_bipartite (G := cycleGraph 4) (fun i ↦ i.val % 2 == 0)
    (by decide) 2

/-- `cycleGraph 5` has an isometric `5`-cycle (concrete odd witness). -/
theorem hasIsometricCycle_cycleGraph_five : HasIsometricCycle (cycleGraph 5) 5 := by
  let f : ℕ → Fin 5 := fun i ↦ ⟨i % 5, Nat.mod_lt _ (by decide)⟩
  have hadj : ∀ i < 5, (cycleGraph 5).Adj (f i) (f (i + 1)) := by
    intro i hi
    interval_cases i <;> decide
  have hclose : f 5 = f 0 := by decide
  have hcommon : ∀ u v : Fin 5, u ≠ v → ¬ (cycleGraph 5).Adj u v →
      ∃ w : Fin 5, (cycleGraph 5).Adj u w ∧ (cycleGraph 5).Adj v w := by decide
  have hdist_val : ∀ u v : Fin 5,
      (cycleGraph 5).edist u v =
        if u = v then 0 else if (cycleGraph 5).Adj u v then 1 else 2 := by
    intro u v
    by_cases heq : u = v
    · subst heq; simp
    · simp only [heq, ↓reduceIte]
      by_cases ha : (cycleGraph 5).Adj u v
      · simp only [ha, ↓reduceIte]; exact edist_eq_one_iff_adj.mpr ha
      · simp only [ha, ↓reduceIte]
        rw [edist_eq_two_iff]
        obtain ⟨w, hw1, hw2⟩ := hcommon u v heq ha
        exact ⟨heq, ha, ⟨w, hw1, hw2⟩⟩
  have hedist_all : ∀ a b : Fin 5, (cycleGraph 5).edist a b =
      ((min ((b.val + 5 - a.val) % 5) ((a.val + 5 - b.val) % 5) : ℕ) : ENat) := by
    intro a b
    rw [hdist_val a b]
    fin_cases a <;> fin_cases b <;> decide
  have hmod : ∀ a b : Fin 6, a.val ≤ b.val →
      min ((b.val % 5 + 5 - a.val % 5) % 5) ((a.val % 5 + 5 - b.val % 5) % 5) =
        min (b.val - a.val) (5 - (b.val - a.val)) := by decide
  refine hasIsometricCycle_of_adj_seq (by decide) f hadj hclose fun a b hab hb ↦ ?_
  rw [hedist_all (f a) (f b)]
  congr 1
  exact hmod ⟨a, by omega⟩ ⟨b, by omega⟩ hab

/-- Edge predicate for `chordedC5`: `cycleGraph 5` plus the single chord `{0, 3}`. -/
@[expose] def chordedC5Bool (u v : Fin 5) : Bool :=
  let a := min u.val v.val
  let b := max u.val v.val
  (a == 0 && b == 1) || (a == 1 && b == 2) || (a == 2 && b == 3) ||
  (a == 3 && b == 4) || (a == 0 && b == 4) || (a == 0 && b == 3)

/-- `5`-vertex false-positive counterexample (`C₅` with chord `{0, 3}`) for literal Algorithm 3
at `k = 5` (`main.tex:449`). -/
@[expose] def chordedC5 : SimpleGraph (Fin 5) where
  Adj u v := chordedC5Bool u v = true
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

instance instDecidableRelChordedC5 : DecidableRel chordedC5.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (chordedC5Bool u v = true))

/-- Disproof 3 (`main.tex:449` odd-`k` false positive): on `chordedC5`, literal Algorithm 3
accepts `k = 5` via `(u, v, x) = (0, 2, 4)` and path `(0, 2) - (1, 3) - (2, 4)` in `G_5`, yet
`chordedC5` has neither an isometric `5`-cycle nor an induced `5`-cycle. -/
theorem alg3_literal_false_positive_chorded_c5 :
    Alg3LiteralCond chordedC5 5 ∧
      ¬ HasIsometricCycle chordedC5 5 ∧
      ¬ chordedC5.HasInducedCycle 5 := by
  have hd02 : chordedC5.edist (0 : Fin 5) 2 = ((5 / 2 : ℕ) : ENat) := by
    change chordedC5.edist (0 : Fin 5) 2 = 2
    rw [edist_eq_two_iff]
    exact ⟨by decide, by decide, ⟨1, by decide, by decide⟩⟩
  have hd13 : chordedC5.edist (1 : Fin 5) 3 = ((5 / 2 : ℕ) : ENat) := by
    change chordedC5.edist (1 : Fin 5) 3 = 2
    rw [edist_eq_two_iff]
    exact ⟨by decide, by decide, ⟨2, by decide, by decide⟩⟩
  have hd24 : chordedC5.edist (2 : Fin 5) 4 = ((5 / 2 : ℕ) : ENat) := by
    change chordedC5.edist (2 : Fin 5) 4 = 2
    rw [edist_eq_two_iff]
    exact ⟨by decide, by decide, ⟨3, by decide, by decide⟩⟩
  have halg3 : Alg3LiteralCond chordedC5 5 := by
    refine ⟨0, 2, 4, hd02, hd24, ⟨rfl, hd24, by decide⟩, le_antisymm ?_ ?_⟩
    · let p0 : lokshtanovVert chordedC5 5 := ⟨(0, 2), hd02⟩
      let p1 : lokshtanovVert chordedC5 5 := ⟨(1, 3), hd13⟩
      let p2 : lokshtanovVert chordedC5 5 := ⟨(2, 4), hd24⟩
      have h01 : (lokshtanovGraph chordedC5 5).Adj p0 p1 := by
        change chordedC5.Adj 0 1 ∧ chordedC5.Adj 2 3; decide
      have h12 : (lokshtanovGraph chordedC5 5).Adj p1 p2 := by
        change chordedC5.Adj 1 2 ∧ chordedC5.Adj 3 4; decide
      let hwalk : (lokshtanovGraph chordedC5 5).Walk p0 p2 := Walk.cons h01 (Walk.cons h12 Walk.nil)
      have hlen : hwalk.length = 2 := rfl
      simpa [p0, p2, hlen] using (lokshtanovGraph chordedC5 5).edist_le hwalk
    · have hproj := (lokshtanovFstHom chordedC5 5).edist_le ⟨(0, 2), hd02⟩ ⟨(2, 4), hd24⟩
      simpa [lokshtanovFstHom, hd02] using hproj
  have hno_ind5 : ¬ chordedC5.HasInducedCycle 5 := by
    rw [hasInducedCycle_iff_exists_isInducedCycleVerts (by decide)]
    rintro ⟨S, hS, hScard⟩
    have hSuniv : S = Finset.univ :=
      Finset.eq_univ_of_card S (by simpa [Fintype.card_fin] using hScard)
    subst hSuniv
    let v0 : ↥((Finset.univ : Finset (Fin 5)) : Set (Fin 5)) := ⟨0, by simp⟩
    let v1 : ↥((Finset.univ : Finset (Fin 5)) : Set (Fin 5)) := ⟨1, by simp⟩
    let v3 : ↥((Finset.univ : Finset (Fin 5)) : Set (Fin 5)) := ⟨3, by simp⟩
    let v4 : ↥((Finset.univ : Finset (Fin 5)) : Set (Fin 5)) := ⟨4, by simp⟩
    have hreg := hS.isInducedCycleUnion.degree_eq_two v0
    have hsub : ({v1, v3, v4} : Finset _) ⊆
        (chordedC5.induce ((Finset.univ : Finset (Fin 5)) : Set (Fin 5))).neighborFinset v0 := by
      intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rw [mem_neighborFinset]
      rcases hw with rfl | rfl | rfl <;> change chordedC5.Adj 0 _ <;> decide
    have hcard3 : ({v1, v3, v4} : Finset _).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair]
      · decide
      · decide
    have hge3 : 3 ≤ (chordedC5.induce ((Finset.univ : Finset (Fin 5)) : Set (Fin 5))).degree v0 :=
      hcard3 ▸ Finset.card_le_card hsub
    omega
  exact ⟨halg3, fun hiso ↦ hno_ind5 (hasInducedCycle_of_hasIsometricCycle hiso), hno_ind5⟩

/-- Non-degenerate joint-hypothesis witness verifying both the even (`cycleGraph 4`, `k = 4`) and
odd (`cycleGraph 5`, `k = 5`) Lokshtanov characterizations. -/
theorem lokshtanov_nonvacuity_even_and_odd :
    (∃ p : lokshtanovVert (cycleGraph 4) 4,
      (lokshtanovGraph (cycleGraph 4) 4).edist p ⟨(p.1.2, p.1.1), edist_comm.trans p.2⟩ = 2) ∧
    LokshtanovOddCond (cycleGraph 5) 2 :=
  ⟨(hasIsometricCycle_two_mul_iff (G := cycleGraph 4) (r := 2) (by decide)).mp
      hasIsometricCycle_cycleGraph_four,
   (hasIsometricCycle_two_mul_add_one_iff (G := cycleGraph 5) (r := 2) (by decide)).mp
      hasIsometricCycle_cycleGraph_five⟩

end DisproofsAndWitnesses

end Papers.arxiv_2311_15899
