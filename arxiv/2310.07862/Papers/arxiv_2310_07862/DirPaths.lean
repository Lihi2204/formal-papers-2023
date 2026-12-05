module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu Chen, Zihan Tan, "An
   $\tilde\Omega\big(\sqrt{\log |T|}\big)$ Lower Bound for Steiner Point Removal",
   arXiv:2310.07862, https://arxiv.org/abs/2310.07862. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Girth
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Directed Non-Backtracking Paths in High-Girth Cubic Graphs (`arXiv:2310.07862`, Section 3)

This module formalizes directed non-backtracking paths of fixed length `L` in a simple graph `G'`
(`DirPath G' L`) and proves the combinatorial counting and uniformity lemmas used in the proof of
Lemma 2 in `main.tex` (lines 404–425):

- `DirPath G' L`: ordered vertex sequences `(v₀, ..., v_L)` with adjacent consecutive vertices and
  no immediate backtracking (`v_i ≠ v_{i+2}`).
- `DirPath.toWalk`, `DirPath.injective_verts_of_lt_egirth`, `DirPath.isPath_toWalk_of_lt_egirth`:
  when `L < G'.egirth`, every `DirPath G' L` is a simple path of length `L`.
- **Observation 6** (`main.tex:404-417`):
  - `card_dirPath`: in a `3`-regular graph `G'`, `|DirPath G' S| = |V'| * 3 * 2 ^ (S - 1)` for
    all `S ≥ 1`.
  - `card_dirPath_subpath_fiber`: for `1 ≤ S` and `a + S ≤ M`, every `q : DirPath G' S` appears as
    the `[a, a + S]` subpath of exactly `2 ^ (M - S)` paths `p : DirPath G' M`, establishing exact
    uniformity of each subpath `P_j`.
- **Observation 7** (`main.tex:420-425`):
  - `card_coveredDirPaths_eq` and `card_coveredDirPaths_le`: a simple path `q` of length `r` covers
    exactly `if S ≤ r then 2 * (r + 1 - S) else 0` directed length-`S` paths (at most `2 * r`),
    which is both the sharp directed bound used in Lemma 2 and the exact formula witnessing that
    directed paths exceed `r` by a factor of `2` for reversal.
  - `card_coveredUndirPaths_le`: a simple path `q` of length `r` covers at most `r` undirected
    length-`S` edge sets (matching the undirected argument in `main.tex:423-425`).
-/

public section

namespace Papers.arxiv_2310_07862

open SimpleGraph

section DirPathDefs

variable {V' : Type*}

/-- A directed non-backtracking walk of length `L` in `G'`: a sequence of `L + 1` vertices
`(v₀, ..., v_L)` such that consecutive vertices are adjacent and `v_i ≠ v_{i+2}` for all
`i + 2 ≤ L`. When `L < G'.egirth`, every `DirPath G' L` is a simple path. -/
@[ext]
structure DirPath (G' : SimpleGraph V') (L : ℕ) where
  /-- The ordered vertex sequence of length `L + 1`. -/
  verts : Fin (L + 1) → V'
  /-- Consecutive vertices are adjacent in `G'`. -/
  adj : ∀ i : Fin L, G'.Adj (verts i.castSucc) (verts i.succ)
  /-- No immediate backtracking: `v_i ≠ v_{i+2}`. -/
  noBacktrack : ∀ (i : ℕ) (hi : i + 2 ≤ L),
    verts ⟨i, by omega⟩ ≠ verts ⟨i + 2, by omega⟩

variable {G' : SimpleGraph V'}

/-- The `i`-th unordered edge of a directed path `p : DirPath G' L`. -/
def DirPath.edge {L : ℕ} (p : DirPath G' L) (i : Fin L) : Sym2 V' :=
  s(p.verts i.castSucc, p.verts i.succ)

/-- If the `i`-th edge of `p` lies in `q.edges`, its left endpoint lies in `q.support`. -/
theorem DirPath.castSucc_mem_support_of_edge_mem {L : ℕ} {u v : V'} (p : DirPath G' L)
    (q : G'.Walk u v) {i : Fin L} (h : p.edge i ∈ q.edges) :
    p.verts i.castSucc ∈ q.support :=
  Walk.fst_mem_support_of_mem_edges q h

/-- If the `i`-th edge of `p` lies in `q.edges`, its right endpoint lies in `q.support`. -/
theorem DirPath.succ_mem_support_of_edge_mem {L : ℕ} {u v : V'} (p : DirPath G' L)
    (q : G'.Walk u v) {i : Fin L} (h : p.edge i ∈ q.edges) :
    p.verts i.succ ∈ q.support :=
  Walk.snd_mem_support_of_mem_edges q h

/-- The set of edges traversed by `p : DirPath G' L`, as a `Finset (Sym2 V')`. -/
def DirPath.edgeFinset [DecidableEq V'] {L : ℕ} (p : DirPath G' L) : Finset (Sym2 V') :=
  Finset.univ.image p.edge

/-- Contiguous length-`S` subpath of `p : DirPath G' M` starting at vertex index `a`. -/
def DirPath.subpath {M : ℕ} (p : DirPath G' M) (a S : ℕ) (ha : a + S ≤ M) : DirPath G' S where
  verts i := p.verts ⟨a + i.val, by omega⟩
  adj i := by
    have h := p.adj ⟨a + i.val, by omega⟩
    simpa [Fin.castSucc, Fin.succ, Nat.add_assoc] using h
  noBacktrack i hi := by
    have h := p.noBacktrack (a + i) (by omega)
    simpa [Nat.add_assoc] using h

/-- Vertex lookup on `p.subpath a S ha`. -/
@[simp]
theorem DirPath.verts_subpath {M : ℕ} (p : DirPath G' M) (a S : ℕ) (ha : a + S ≤ M)
    (i : Fin (S + 1)) : (p.subpath a S ha).verts i = p.verts ⟨a + i.val, by omega⟩ := by
  rfl

/-- The `i`-th edge of `p.subpath a S ha` is the `(a + i)`-th edge of `p`. -/
@[simp]
theorem DirPath.edge_subpath {M : ℕ} (p : DirPath G' M) (a S : ℕ) (ha : a + S ≤ M) (i : Fin S) :
    (p.subpath a S ha).edge i = p.edge ⟨a + i.val, by omega⟩ := by
  simp [DirPath.edge, DirPath.subpath, Nat.add_assoc]

private lemma fin_castSucc_rev_eq_rev_succ {L : ℕ} (i : Fin L) :
    i.castSucc.rev = i.rev.succ := by
  ext
  simp only [Fin.val_rev, Fin.val_castSucc, Fin.val_succ]
  omega

private lemma fin_succ_rev_eq_rev_castSucc {L : ℕ} (i : Fin L) :
    i.succ.rev = i.rev.castSucc := by
  ext
  simp only [Fin.val_rev, Fin.val_castSucc, Fin.val_succ]
  omega

/-- Reversal of a directed non-backtracking path `p : DirPath G' L`. -/
def DirPath.reverse {L : ℕ} (p : DirPath G' L) : DirPath G' L where
  verts i := p.verts i.rev
  adj i := by
    have h := (p.adj i.rev).symm
    rwa [fin_castSucc_rev_eq_rev_succ i, fin_succ_rev_eq_rev_castSucc i]
  noBacktrack i hi := by
    have h := (p.noBacktrack (L - (i + 2)) (by omega)).symm
    have h1 : (⟨i, by omega⟩ : Fin (L + 1)).rev = ⟨L - (i + 2) + 2, by omega⟩ := by
      ext; simp only [Fin.val_rev]; omega
    have h2 : (⟨i + 2, by omega⟩ : Fin (L + 1)).rev = ⟨L - (i + 2), by omega⟩ := by
      ext; simp only [Fin.val_rev]; omega
    rwa [h1, h2]

/-- Vertex lookup on `p.reverse`. -/
@[simp]
theorem DirPath.verts_reverse {L : ℕ} (p : DirPath G' L) (i : Fin (L + 1)) :
    p.reverse.verts i = p.verts i.rev := by
  rfl

/-- Edge lookup on `p.reverse`. -/
@[simp]
theorem DirPath.edge_reverse {L : ℕ} (p : DirPath G' L) (i : Fin L) :
    p.reverse.edge i = p.edge i.rev := by
  simp [DirPath.edge, DirPath.reverse, fin_castSucc_rev_eq_rev_succ,
    fin_succ_rev_eq_rev_castSucc, Sym2.eq_swap]

/-- Reversing twice is the identity on `DirPath G' L`. -/
@[simp]
theorem DirPath.reverse_reverse {L : ℕ} (p : DirPath G' L) : p.reverse.reverse = p := by
  ext i
  simp

/-- Reversal preserves the unordered edge set of `p`. -/
theorem DirPath.edgeFinset_reverse [DecidableEq V'] {L : ℕ} (p : DirPath G' L) :
    p.reverse.edgeFinset = p.edgeFinset := by
  ext e
  simp only [DirPath.edgeFinset, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨i.rev, (DirPath.edge_reverse p i).symm⟩
  · rintro ⟨i, rfl⟩
    refine ⟨i.rev, ?_⟩
    rw [DirPath.edge_reverse, Fin.rev_rev]

/-- Prefix walk of length `k ≤ L` associated to `p : DirPath G' L`. -/
def DirPath.toWalkPrefix {L : ℕ} (p : DirPath G' L) :
    ∀ (k : ℕ) (hk : k ≤ L), G'.Walk (p.verts 0) (p.verts ⟨k, by omega⟩)
  | 0, _ => .nil
  | k + 1, hk => (p.toWalkPrefix k (by omega)).concat (p.adj ⟨k, by omega⟩)

/-- Full walk `G'.Walk (p.verts 0) (p.verts (Fin.last L))` associated to `p : DirPath G' L`. -/
def DirPath.toWalk {L : ℕ} (p : DirPath G' L) :
    G'.Walk (p.verts 0) (p.verts (Fin.last L)) :=
  p.toWalkPrefix L le_rfl

/-- Combinatorial length of `p.toWalkPrefix k hk` is `k`. -/
@[simp]
theorem DirPath.length_toWalkPrefix {L : ℕ} (p : DirPath G' L) (k : ℕ) (hk : k ≤ L) :
    (p.toWalkPrefix k hk).length = k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp [DirPath.toWalkPrefix, Walk.length_concat, ih (by omega)]

/-- Combinatorial length of `p.toWalk` is `L`. -/
@[simp]
theorem DirPath.length_toWalk {L : ℕ} (p : DirPath G' L) : p.toWalk.length = L :=
  p.length_toWalkPrefix L le_rfl

/-- Support membership of `p.toWalkPrefix k hk`. -/
theorem DirPath.mem_support_toWalkPrefix_iff {L : ℕ} (p : DirPath G' L) (k : ℕ) (hk : k ≤ L)
    (v : V') :
    v ∈ (p.toWalkPrefix k hk).support ↔ ∃ i : Fin (L + 1), i.val ≤ k ∧ p.verts i = v := by
  induction k with
  | zero =>
    change v ∈ [p.verts 0] ↔ ∃ i : Fin (L + 1), i.val ≤ 0 ∧ p.verts i = v
    simp only [List.mem_singleton, Nat.le_zero]
    constructor
    · intro h
      exact ⟨0, rfl, h.symm⟩
    · rintro ⟨i, hi, rfl⟩
      have : i = 0 := Fin.ext hi
      rw [this]
  | succ k ih =>
    rw [DirPath.toWalkPrefix, Walk.support_concat, List.mem_append,
      List.mem_singleton, ih (by omega)]
    constructor
    · rintro (⟨i, hi, rfl⟩ | rfl)
      · exact ⟨i, by omega, rfl⟩
      · exact ⟨⟨k + 1, by omega⟩, le_rfl, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      by_cases hlt : i.val ≤ k
      · left; exact ⟨i, hlt, rfl⟩
      · right
        have heq : i = ⟨k + 1, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [heq]

/-- Vertex lookup `getVert` on `p.toWalkPrefix k hk`. -/
theorem DirPath.getVert_toWalkPrefix {L : ℕ} (p : DirPath G' L) (k : ℕ) (hk : k ≤ L)
    {i : ℕ} (hi : i ≤ k) :
    (p.toWalkPrefix k hk).getVert i = p.verts ⟨i, by omega⟩ := by
  induction k with
  | zero =>
    have hi0 : i = 0 := by omega
    subst hi0
    rfl
  | succ k ih =>
    rw [DirPath.toWalkPrefix, Walk.concat_eq_append, Walk.getVert_append',
      p.length_toWalkPrefix k (by omega)]
    by_cases hlt : i ≤ k
    · simp only [hlt, ↓reduceIte]
      exact ih (by omega) hlt
    · simp only [hlt, ↓reduceIte]
      have heq : i - k = 1 := by omega
      have hik : i = k + 1 := by omega
      rw [heq]
      simp only [Walk.getVert_cons_succ, Walk.getVert_nil]
      congr 1; exact Fin.ext hik.symm

/-- Vertex lookup `getVert` on `p.toWalk`. -/
theorem DirPath.getVert_toWalk {L : ℕ} (p : DirPath G' L) {i : ℕ} (hi : i ≤ L) :
    p.toWalk.getVert i = p.verts ⟨i, by omega⟩ :=
  p.getVert_toWalkPrefix L le_rfl hi

/-- Edge membership of `p.toWalkPrefix k hk`. -/
theorem DirPath.mem_edges_toWalkPrefix_iff {L : ℕ} (p : DirPath G' L) (k : ℕ) (hk : k ≤ L)
    (e : Sym2 V') :
    e ∈ (p.toWalkPrefix k hk).edges ↔ ∃ i : Fin L, i.val < k ∧ p.edge i = e := by
  induction k with
  | zero => simp [DirPath.toWalkPrefix]
  | succ k ih =>
    rw [DirPath.toWalkPrefix, Walk.edges_concat, List.concat_eq_append, List.mem_append,
      List.mem_singleton, ih (by omega)]
    constructor
    · rintro (⟨i, hi, rfl⟩ | rfl)
      · exact ⟨i, by omega, rfl⟩
      · exact ⟨⟨k, by omega⟩, Nat.lt_succ_self k, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      by_cases hlt : i.val < k
      · left; exact ⟨i, hlt, rfl⟩
      · right
        have heq : i = ⟨k, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [heq]
        rfl

/-- Edge membership of `p.toWalk`. -/
theorem DirPath.mem_edges_toWalk_iff {L : ℕ} (p : DirPath G' L) (e : Sym2 V') :
    e ∈ p.toWalk.edges ↔ ∃ i : Fin L, p.edge i = e := by
  rw [DirPath.toWalk, p.mem_edges_toWalkPrefix_iff L le_rfl]
  exact ⟨fun ⟨i, _, h⟩ ↦ ⟨i, h⟩, fun ⟨i, h⟩ ↦ ⟨i, i.isLt, h⟩⟩

/-- Every `DirPath G' L` of length strictly less than `G'.egirth` visits pairwise distinct
vertices. -/
theorem DirPath.injective_verts_of_lt_egirth {L : ℕ} (p : DirPath G' L)
    (hgir : (L : ℕ∞) < G'.egirth) : Function.Injective p.verts := by
  classical
  by_contra hnot
  have hex : ∃ d : ℕ, 0 < d ∧ ∃ (a : ℕ) (ha : a + d ≤ L),
      p.verts ⟨a, by omega⟩ = p.verts ⟨a + d, by omega⟩ := by
    rw [Function.Injective] at hnot
    push Not at hnot
    obtain ⟨x, y, hxy, hne⟩ := hnot
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · refine ⟨y.val - x.val, by omega, x.val, by omega, ?_⟩
      have hy : (⟨x.val + (y.val - x.val), by omega⟩ : Fin (L + 1)) = y :=
        Fin.ext (by dsimp; omega)
      rw [hy]; exact hxy
    · refine ⟨x.val - y.val, by omega, y.val, by omega, ?_⟩
      have hx : (⟨y.val + (x.val - y.val), by omega⟩ : Fin (L + 1)) = x :=
        Fin.ext (by dsimp; omega)
      rw [hx]; exact hxy.symm
  let d := Nat.find hex
  have hd_spec : 0 < d ∧ ∃ (a : ℕ) (ha : a + d ≤ L),
      p.verts ⟨a, by omega⟩ = p.verts ⟨a + d, by omega⟩ := Nat.find_spec hex
  have hd_min : ∀ d' < d, ¬ (0 < d' ∧ ∃ (a : ℕ) (ha : a + d' ≤ L),
      p.verts ⟨a, by omega⟩ = p.verts ⟨a + d', by omega⟩) :=
    fun d' hlt ↦ Nat.find_min hex hlt
  obtain ⟨hd_pos, a, ha, haeq⟩ := hd_spec
  have hd_ne1 : d ≠ 1 := by
    intro h1
    have hadj := p.adj ⟨a, by omega⟩
    have hneq := G'.ne_of_adj hadj
    apply hneq
    have hidx : (⟨a, by omega⟩ : Fin L).succ = ⟨a + d, by omega⟩ := Fin.ext (by simp [h1])
    rw [hidx]
    exact haeq
  have hd_ne2 : d ≠ 2 := by
    intro h2
    have hnb := p.noBacktrack a (by omega)
    apply hnb
    have hidx : (⟨a + 2, by omega⟩ : Fin (L + 1)) = ⟨a + d, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    rw [hidx]
    exact haeq
  have hd3 : 3 ≤ d := by omega
  let q : DirPath G' d := p.subpath a d ha
  have hqend : q.verts (Fin.last d) = q.verts 0 := by
    simp only [q, DirPath.verts_subpath, Fin.val_last, Fin.val_zero, Nat.add_zero]
    exact haeq.symm
  let c : G'.Walk (q.verts 0) (q.verts 0) := q.toWalk.copy rfl hqend
  have hclen : c.length = d := by simp [c]
  have hq_dist : ∀ i j : Fin (d + 1), i.val < j.val → j.val - i.val < d →
      q.verts i ≠ q.verts j := by
    intro i j hij hlt hveq
    apply hd_min (j.val - i.val) hlt
    refine ⟨by omega, a + i.val, by omega, ?_⟩
    have hj : (⟨a + i.val + (j.val - i.val), by omega⟩ : Fin (L + 1)) =
        ⟨a + j.val, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hj]
    simpa [q] using hveq
  have htail_nodup : c.support.tail.Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro x y hxy
    have hlen_tail : c.support.tail.length = d := by
      simp [c, Walk.length_support]
    have hx : x.val < d := by have := x.isLt; omega
    have hy : y.val < d := by have := y.isLt; omega
    have hget : ∀ (z : Fin c.support.tail.length),
        c.support.tail[z.val] = q.verts ⟨z.val + 1, by have := z.isLt; omega⟩ := by
      intro z
      have hz : z.val < d := by have := z.isLt; omega
      rw [List.getElem_tail, Walk.support_getElem_eq_getVert]
      simp only [c, Walk.getVert_copy]
      exact q.getVert_toWalk (by omega)
    have hveq : q.verts ⟨x.val + 1, by omega⟩ = q.verts ⟨y.val + 1, by omega⟩ := by
      rw [← hget x, ← hget y]
      exact hxy
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · exact hq_dist ⟨x.val + 1, by omega⟩ ⟨y.val + 1, by omega⟩
        (by dsimp; omega) (by dsimp; omega) hveq
    · exact hq_dist ⟨y.val + 1, by omega⟩ ⟨x.val + 1, by omega⟩
        (by dsimp; omega) (by dsimp; omega) hveq.symm
  have hedges_nodup : c.edges.Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro x y hxy
    have hlen_edges : c.edges.length = d := by simp [c]
    have hx : x.val < d := by have := x.isLt; omega
    have hy : y.val < d := by have := y.isLt; omega
    have hget : ∀ (z : Fin c.edges.length),
        c.edges[z.val] = q.edge ⟨z.val, by have := z.isLt; omega⟩ := by
      intro z
      have hz : z.val < d := by have := z.isLt; omega
      rw [Walk.getElem_edges]
      simp only [c, Walk.getVert_copy, DirPath.edge]
      rw [q.getVert_toWalk (by omega), q.getVert_toWalk (by omega)]
      rfl
    have heeq : q.edge ⟨x.val, hx⟩ = q.edge ⟨y.val, hy⟩ := by
      rw [← hget x, ← hget y]; exact hxy
    by_contra hne
    have hsym := Sym2.eq_iff.mp heeq
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · rcases hsym with ⟨h1, _⟩ | ⟨h1, h2⟩
      · exact hq_dist ⟨x.val, by omega⟩ ⟨y.val, by omega⟩
          (by dsimp; omega) (by dsimp; omega) h1
      · by_cases hxy1 : x.val + 1 = y.val
        · have hnb := q.noBacktrack x.val (by omega)
          apply hnb
          have hidx : (⟨x.val + 2, by omega⟩ : Fin (d + 1)) = (⟨y.val, hy⟩ : Fin d).succ :=
            Fin.ext (by simp [hxy1])
          rw [hidx]; exact h1
        · exact hq_dist ⟨x.val + 1, by omega⟩ ⟨y.val, by omega⟩
            (by dsimp; omega) (by dsimp; omega) h2
    · rcases hsym with ⟨h1, _⟩ | ⟨h1, h2⟩
      · exact hq_dist ⟨y.val, by omega⟩ ⟨x.val, by omega⟩
          (by dsimp; omega) (by dsimp; omega) h1.symm
      · by_cases hyx1 : y.val + 1 = x.val
        · have hnb := q.noBacktrack y.val (by omega)
          apply hnb
          have hidx : (⟨y.val + 2, by omega⟩ : Fin (d + 1)) = (⟨x.val, hx⟩ : Fin d).succ :=
            Fin.ext (by simp [hyx1])
          rw [hidx]; exact h2.symm
        · exact hq_dist ⟨y.val + 1, by omega⟩ ⟨x.val, by omega⟩
            (by dsimp; omega) (by dsimp; omega) h1.symm
  have hcyc : c.IsCycle := by
    refine ⟨⟨⟨hedges_nodup⟩, ?_⟩, htail_nodup⟩
    intro hnil
    have hlen0 : c.length = 0 := by rw [hnil]; rfl
    omega
  have hle : G'.egirth ≤ (d : ℕ∞) := hclen ▸ hcyc.egirth_le_length
  have hdleL : (d : ℕ∞) ≤ (L : ℕ∞) := Nat.cast_le.mpr (by omega)
  exact not_le_of_gt hgir (hle.trans hdleL)

/-- Every `DirPath G' L` with `L < G'.egirth` yields a simple path `p.toWalk.IsPath`. -/
theorem DirPath.isPath_toWalk_of_lt_egirth {L : ℕ} (p : DirPath G' L)
    (hgir : (L : ℕ∞) < G'.egirth) : p.toWalk.IsPath := by
  refine Walk.IsPath.mk' ?_
  rw [List.nodup_iff_injective_getElem]
  intro i j hij
  have hlen : p.toWalk.support.length = L + 1 := by simp [Walk.length_support]
  have hi : i.val ≤ L := by have := i.isLt; omega
  have hj : j.val ≤ L := by have := j.isLt; omega
  have h1 : p.toWalk.support[i.val] = p.verts ⟨i.val, by omega⟩ := by
    rw [Walk.support_getElem_eq_getVert, p.getVert_toWalk hi]
  have h2 : p.toWalk.support[j.val] = p.verts ⟨j.val, by omega⟩ := by
    rw [Walk.support_getElem_eq_getVert, p.getVert_toWalk hj]
  dsimp only at hij
  rw [h1, h2] at hij
  have hfin := p.injective_verts_of_lt_egirth hgir hij
  exact Fin.ext (by simpa using congrArg Fin.val hfin)

/-- Every `DirPath G' L` with `2 * L < G'.egirth` realizes the shortest-path distance `G'.dist`
between its endpoints: `G'.dist (p.verts 0) (p.verts (Fin.last L)) = L`. -/
theorem DirPath.dist_endpoints_of_two_mul_lt_egirth {L : ℕ} (p : DirPath G' L)
    (hgir : ((2 * L : ℕ) : ℕ∞) < G'.egirth) :
    G'.dist (p.verts 0) (p.verts (Fin.last L)) = L := by
  classical
  have hgirL : (L : ℕ∞) < G'.egirth :=
    lt_of_le_of_lt (Nat.cast_le.mpr (by omega)) hgir
  have hpPath : p.toWalk.IsPath := p.isPath_toWalk_of_lt_egirth hgirL
  apply le_antisymm
  · exact (G'.dist_le p.toWalk).trans_eq p.length_toWalk
  · obtain ⟨q, hq⟩ := (show G'.Reachable (p.verts 0) (p.verts (Fin.last L)) from ⟨p.toWalk⟩)
      |>.exists_walk_length_eq_dist
    by_cases heq : p.toWalk = q.bypass
    · have h1 : L = q.bypass.length := by
        calc L = p.toWalk.length := p.length_toWalk.symm
          _ = q.bypass.length := congrArg Walk.length heq
      have h2 := q.length_bypass_le_length
      omega
    · obtain ⟨_, _, p', q', hp'sub, hq'sub, hcyc⟩ :=
        Walk.IsPath.exists_isCycle_of_ne hpPath q.bypass_isPath heq
      have hlen_p' : p'.length ≤ L := by
        have hinf := hp'sub.edges_isInfix.sublist.length_le
        simp only [Walk.length_edges, p.length_toWalk] at hinf
        exact hinf
      have hlen_q' : q'.length ≤ q.length := by
        have hinf := hq'sub.edges_isInfix.sublist.length_le
        simp only [Walk.length_edges] at hinf
        exact hinf.trans q.length_bypass_le_length
      have hcyc_le : (p'.append q'.reverse).length ≤ L + q.length := by
        rw [Walk.length_append, Walk.length_reverse]
        omega
      have hgir_le : G'.egirth ≤ ((L + q.length : ℕ) : ℕ∞) :=
        hcyc.egirth_le_length.trans (Nat.cast_le.mpr hcyc_le)
      have hlt : 2 * L < L + q.length := Nat.cast_lt.mp (hgir.trans_le hgir_le)
      omega

end DirPathDefs

section CountingAndUniformity

variable {V' : Type*} [Fintype V']
variable {G' : SimpleGraph V'}

/-- `DirPath G' L` embeds into `Fin (L + 1) → V'` with a decidable image predicate, giving a
`Fintype` instance. -/
noncomputable instance instFintypeDirPath (G' : SimpleGraph V') (L : ℕ) :
    Fintype (DirPath G' L) := by
  classical
  let P : (Fin (L + 1) → V') → Prop := fun f ↦
    (∀ i : Fin L, G'.Adj (f i.castSucc) (f i.succ)) ∧
    (∀ (i : ℕ) (hi : i + 2 ≤ L), f ⟨i, by omega⟩ ≠ f ⟨i + 2, by omega⟩)
  refine Fintype.ofEquiv { f : Fin (L + 1) → V' // P f }
    { toFun := fun ⟨f, h1, h2⟩ ↦ ⟨f, h1, h2⟩
      invFun := fun p ↦ ⟨p.verts, p.adj, p.noBacktrack⟩
      left_inv := fun ⟨_, _, _⟩ ↦ rfl
      right_inv := fun ⟨_, _, _⟩ ↦ rfl }

/-- Decidable equality on `DirPath G' L`. -/
instance instDecidableEqDirPath [DecidableEq V'] (G' : SimpleGraph V') (L : ℕ) :
    DecidableEq (DirPath G' L) := fun p q ↦
  decidable_of_iff (p.verts = q.verts) ⟨fun h ↦ DirPath.ext h, fun h ↦ congrArg DirPath.verts h⟩

/-- The length-`L` initial prefix of a `DirPath G' (L + 1)`. -/
private def DirPath.init {L : ℕ} (p : DirPath G' (L + 1)) : DirPath G' L :=
  p.subpath 0 L (by omega)

/-- For `L ≥ 1` in a `3`-regular graph `G'`, every `q : DirPath G' L` has exactly `2` one-step
non-backtracking extensions `p : DirPath G' (L + 1)` with `p.init = q`. -/
private theorem card_dirPath_init_fiber [DecidableEq V'] [DecidableRel G'.Adj]
    (hreg : G'.IsRegularOfDegree 3) {L : ℕ} (hL : 1 ≤ L) (q : DirPath G' L) :
    Fintype.card { p : DirPath G' (L + 1) // p.init = q } = 2 := by
  classical
  let prev : V' := q.verts ⟨L - 1, by omega⟩
  let last : V' := q.verts (Fin.last L)
  let S : Finset V' := (G'.neighborFinset last).erase prev
  have hprev_mem : prev ∈ G'.neighborFinset last := by
    rw [mem_neighborFinset]
    have h := (q.adj ⟨L - 1, by omega⟩).symm
    have h1 : (⟨L - 1, by omega⟩ : Fin L).succ = Fin.last L := by
      ext; simp only [Fin.val_succ, Fin.val_last]; omega
    rwa [h1] at h
  have hcardS : S.card = 2 := by
    rw [Finset.card_erase_of_mem hprev_mem, card_neighborFinset_eq_degree, hreg last]
  let e : { p : DirPath G' (L + 1) // p.init = q } ≃ S :=
    { toFun := fun ⟨p, hp⟩ ↦
        ⟨p.verts (Fin.last (L + 1)), by
          refine Finset.mem_erase.mpr ⟨?_, ?_⟩
          · intro heq
            have hnb := p.noBacktrack (L - 1) (by omega)
            have hp0 : p.verts ⟨L - 1, by omega⟩ = prev := by
              have := congrArg (fun r : DirPath G' L ↦ r.verts ⟨L - 1, by omega⟩) hp
              simpa [DirPath.init, prev] using this
            have hlast : (⟨L - 1 + 2, by omega⟩ : Fin (L + 2)) = Fin.last (L + 1) := by
              ext; simp only [Fin.val_last]; omega
            rw [hp0, hlast] at hnb
            exact hnb heq.symm
          · rw [mem_neighborFinset]
            have hpl : p.verts ⟨L, by omega⟩ = last := by
              have := congrArg (fun r : DirPath G' L ↦ r.verts (Fin.last L)) hp
              simpa [DirPath.init, last] using this
            have hadj := p.adj (Fin.last L)
            have h1 : (Fin.last L : Fin (L + 1)).castSucc = ⟨L, by omega⟩ := by ext; simp
            have h2 : (Fin.last L : Fin (L + 1)).succ = Fin.last (L + 1) := by ext; simp
            rw [h1, h2, hpl] at hadj
            exact hadj⟩
      invFun := fun ⟨w, hw⟩ ↦
        have hmem := Finset.mem_erase.mp hw
        have hadj_w : G'.Adj last w := (mem_neighborFinset G' last w).mp hmem.2
        ⟨{ verts := fun i ↦ if hi : i.val ≤ L then q.verts ⟨i.val, by omega⟩ else w
           adj := fun i ↦ by
             by_cases hi : i.val + 1 ≤ L
             · simp only [Fin.val_castSucc, Fin.val_succ, show i.val ≤ L by omega, hi,
                 ↓reduceDIte]
               exact q.adj ⟨i.val, by omega⟩
             · have hieq : i.val = L := by omega
               simp only [Fin.val_castSucc, Fin.val_succ, show i.val ≤ L by omega, hi,
                 ↓reduceDIte]
               have hfi : (⟨i.val, by omega⟩ : Fin (L + 1)) = Fin.last L := Fin.ext hieq
               rw [hfi]
               exact hadj_w
           noBacktrack := fun i hi ↦ by
             by_cases hi2 : i + 2 ≤ L
             · simp only [show i ≤ L by omega, hi2, ↓reduceDIte]
               exact q.noBacktrack i hi2
             · have hieq : i = L - 1 := by omega
               simp only [show i ≤ L by omega, hi2, ↓reduceDIte]
               have hfi : (⟨i, by omega⟩ : Fin (L + 1)) = ⟨L - 1, by omega⟩ := Fin.ext hieq
               rw [hfi]
               exact Ne.symm hmem.1 },
         by
           ext i
           simp [DirPath.init, show i.val ≤ L by omega]⟩
      left_inv := fun ⟨p, hp⟩ ↦ by
        apply Subtype.ext
        ext i
        by_cases hi : i.val ≤ L
        · simp only [hi, ↓reduceDIte]
          have := congrArg (fun r : DirPath G' L ↦ r.verts ⟨i.val, by omega⟩) hp
          simpa [DirPath.init] using this.symm
        · simp only [hi, ↓reduceDIte]
          have hlast : i = Fin.last (L + 1) :=
            Fin.ext (by simp only [Fin.val_last]; omega)
          rw [hlast]
      right_inv := fun ⟨w, hw⟩ ↦ by
        apply Subtype.ext
        simp }
  rw [Fintype.card_congr e, Fintype.card_coe, hcardS]

/-- **Observation 6 (first part, `main.tex:404-409`)**: in a `3`-regular graph `G'` on `k`
vertices, the number of directed non-backtracking length-`S` paths (`S ≥ 1`) is
`k * 3 * 2 ^ (S - 1)`. -/
theorem card_dirPath [DecidableRel G'.Adj] (hreg : G'.IsRegularOfDegree 3) {S : ℕ}
    (hS : 1 ≤ S) :
    Fintype.card (DirPath G' S) = Fintype.card V' * 3 * 2 ^ (S - 1) := by
  classical
  obtain ⟨m, rfl⟩ : ∃ m, S = m + 1 := ⟨S - 1, by omega⟩
  induction m with
  | zero =>
    simp only [Nat.zero_add, Nat.sub_self, pow_zero, mul_one]
    let e : DirPath G' 1 ≃ Σ v : V', G'.neighborFinset v :=
      { toFun := fun p ↦
          ⟨p.verts 0, ⟨p.verts 1, (mem_neighborFinset G' _ _).mpr (p.adj 0)⟩⟩
        invFun := fun ⟨v, ⟨w, hw⟩⟩ ↦
          { verts := fun i ↦ if i.val = 0 then v else w
            adj := fun i ↦ by
              have hi : i = 0 := Fin.ext (by omega)
              subst hi
              simpa using (mem_neighborFinset G' v w).mp hw
            noBacktrack := fun i hi ↦ by omega }
        left_inv := fun p ↦ by
          ext i
          fin_cases i <;> rfl
        right_inv := fun ⟨v, ⟨w, hw⟩⟩ ↦ rfl }
    rw [Fintype.card_congr e, Fintype.card_sigma]
    simp only [Fintype.card_coe, card_neighborFinset_eq_degree]
    rw [Finset.sum_congr rfl fun v _ ↦ hreg v]
    simp
  | succ m ih =>
    have hstep : Fintype.card (DirPath G' (m + 2)) =
        ∑ q : DirPath G' (m + 1),
          Fintype.card { p : DirPath G' (m + 2) // p.init = q } := by
      rw [← Fintype.card_sigma]
      exact Fintype.card_congr (Equiv.sigmaFiberEquiv (DirPath.init : DirPath G' (m + 2) → _)).symm
    rw [hstep, Finset.sum_congr rfl fun q _ ↦ card_dirPath_init_fiber hreg (by omega : 1 ≤ m + 1) q]
    simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, ih (by omega : 1 ≤ m + 1),
      Nat.add_sub_cancel]
    ring

/-- Prefix-extension fiber count: for `1 ≤ S ≤ M`, every `q : DirPath G' S` extends to exactly
`2 ^ (M - S)` directed paths `p : DirPath G' M` with initial prefix `q`. -/
theorem card_dirPath_prefix_fiber [DecidableEq V'] [DecidableRel G'.Adj]
    (hreg : G'.IsRegularOfDegree 3) {S M : ℕ} (hS : 1 ≤ S) (hSM : S ≤ M) (q : DirPath G' S) :
    Fintype.card { p : DirPath G' M // p.subpath 0 S (by omega) = q } = 2 ^ (M - S) := by
  classical
  obtain ⟨d, rfl⟩ : ∃ d, M = S + d := ⟨M - S, by omega⟩
  induction d with
  | zero =>
    simp only [Nat.add_zero, Nat.sub_self, pow_zero]
    refine Fintype.card_eq_one_iff.mpr ⟨⟨q, by ext i; simp⟩, ?_⟩
    rintro ⟨p, hp⟩
    apply Subtype.ext
    ext i
    have := congrArg (fun r : DirPath G' S ↦ r.verts i) hp
    simpa using this
  | succ d ih =>
    have hSd : S ≤ S + d := Nat.le_add_right S d
    have hsub : ∀ p : DirPath G' (S + (d + 1)),
        p.subpath 0 S (by omega) = p.init.subpath 0 S (by simp) := by
      intro p; ext i; simp [DirPath.init]
    let e : { p : DirPath G' (S + (d + 1)) // p.subpath 0 S (by omega) = q } ≃
        Σ r : { r : DirPath G' (S + d) // r.subpath 0 S (by simp) = q },
          { p : DirPath G' (S + (d + 1)) // p.init = r.val } :=
      { toFun := fun ⟨p, hp⟩ ↦ ⟨⟨p.init, by rw [← hsub]; exact hp⟩, ⟨p, rfl⟩⟩
        invFun := fun ⟨⟨r, hr⟩, ⟨p, hp⟩⟩ ↦ ⟨p, by rw [hsub, hp, hr]⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := by
          rintro ⟨⟨r, hr⟩, ⟨p, hp⟩⟩
          change p.init = r at hp
          subst hp
          rfl }
    rw [Fintype.card_congr e, Fintype.card_sigma]
    rw [Finset.sum_congr rfl fun r _ ↦ card_dirPath_init_fiber hreg (by omega : 1 ≤ S + d) r.val]
    simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, ih hSd]
    rw [show S + (d + 1) - S = d + 1 by omega, show S + d - S = d by omega, pow_succ]

/-- **Observation 6 (uniformity part, `main.tex:404-417`)**: in a `3`-regular graph `G'`, for any
`1 ≤ S`, `a + S ≤ M`, and any fixed directed length-`S` path `q : DirPath G' S`, the number of
directed length-`M` paths `p : DirPath G' M` whose `[a, a + S]` subpath equals `q` is exactly
`2 ^ (M - S)` (independent of `q`). Thus `P_j` is uniformly distributed over `DirPath G' S`. -/
theorem card_dirPath_subpath_fiber [DecidableEq V'] [DecidableRel G'.Adj]
    (hreg : G'.IsRegularOfDegree 3) {a S M : ℕ} (hS : 1 ≤ S) (ha : a + S ≤ M)
    (q : DirPath G' S) :
    Fintype.card { p : DirPath G' M // p.subpath a S ha = q } = 2 ^ (M - S) := by
  classical
  have hcomp : ∀ p : DirPath G' M,
      p.subpath a S ha = (p.subpath 0 (a + S) (by omega)).subpath a S le_rfl := by
    intro p; ext i; simp
  let e1 : { p : DirPath G' M // p.subpath a S ha = q } ≃
      Σ r : { r : DirPath G' (a + S) // r.subpath a S le_rfl = q },
        { p : DirPath G' M // p.subpath 0 (a + S) (by omega) = r.val } :=
    { toFun := fun ⟨p, hp⟩ ↦
        ⟨⟨p.subpath 0 (a + S) (by omega), by rw [← hcomp]; exact hp⟩, ⟨p, rfl⟩⟩
      invFun := fun ⟨⟨r, hr⟩, ⟨p, hp⟩⟩ ↦ ⟨p, by rw [hcomp, hp, hr]⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := by
        rintro ⟨⟨r, hr⟩, ⟨p, hp⟩⟩
        change p.subpath 0 (a + S) (by omega) = r at hp
        subst hp
        rfl }
  have hrev_sub : ∀ r : DirPath G' (a + S),
      r.subpath a S le_rfl = q ↔ r.reverse.subpath 0 S (by omega) = q.reverse := by
    intro r
    constructor
    · intro h
      ext i
      have hi := congrArg (fun x : DirPath G' S ↦ x.verts i.rev) h
      have hidx : (⟨0 + i.val, by omega⟩ : Fin (a + S + 1)).rev =
          ⟨a + i.rev.val, by omega⟩ := by
        ext; simp only [Fin.val_rev]; omega
      rw [DirPath.verts_subpath, DirPath.verts_reverse, DirPath.verts_reverse, hidx]
      simpa only [DirPath.verts_subpath] using hi
    · intro h
      ext i
      have hi := congrArg (fun x : DirPath G' S ↦ x.verts i.rev) h
      have hidx : (⟨0 + i.rev.val, by omega⟩ : Fin (a + S + 1)).rev =
          ⟨a + i.val, by omega⟩ := by
        ext; simp only [Fin.val_rev]; omega
      rw [DirPath.verts_subpath, ← hidx]
      simpa only [DirPath.verts_subpath, DirPath.verts_reverse, Fin.rev_rev] using hi
  let e2 : { r : DirPath G' (a + S) // r.subpath a S le_rfl = q } ≃
      { r' : DirPath G' (a + S) // r'.subpath 0 S (by omega) = q.reverse } :=
    { toFun := fun ⟨r, hr⟩ ↦ ⟨r.reverse, (hrev_sub r).mp hr⟩
      invFun := fun ⟨r', hr'⟩ ↦
        ⟨r'.reverse, (hrev_sub r'.reverse).mpr (by simpa using hr')⟩
      left_inv := fun ⟨r, _⟩ ↦ by apply Subtype.ext; simp
      right_inv := fun ⟨r', _⟩ ↦ by apply Subtype.ext; simp }
  rw [Fintype.card_congr e1, Fintype.card_sigma]
  rw [Finset.sum_congr rfl fun r _ ↦
    card_dirPath_prefix_fiber hreg (by omega : 1 ≤ a + S) ha r.val]
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, Fintype.card_congr e2,
    card_dirPath_prefix_fiber hreg hS (by omega : S ≤ a + S)]
  rw [show a + S - S = a by omega, ← pow_add, show a + (M - (a + S)) = M - S by omega]

end CountingAndUniformity

section SubpathOfWalk

variable {V' : Type*} {G' : SimpleGraph V'}

/-- Extract the forward directed length-`S` subpath of a simple path `q` starting at index `k`. -/
def subpathOfWalk {u v : V'} (q : G'.Walk u v) (hq : q.IsPath) (k S : ℕ)
    (hk : k + S ≤ q.length) : DirPath G' S where
  verts i := q.getVert (k + i.val)
  adj i := by
    have hlt : k + i.val < q.edges.length := by rw [Walk.length_edges]; omega
    have hmem : s(q.getVert (k + i.val), q.getVert (k + i.val + 1)) ∈ q.edges := by
      rw [← Walk.getElem_edges hlt]
      exact List.getElem_mem hlt
    simpa [Fin.castSucc, Fin.succ, Nat.add_assoc] using q.adj_of_mem_edges hmem
  noBacktrack i hi := by
    intro heq
    have hnodup : q.support.Nodup := hq.support_nodup
    have h1 : k + i < q.support.length := by simp [Walk.length_support]; omega
    have h2 : k + (i + 2) < q.support.length := by simp [Walk.length_support]; omega
    have hget := (List.nodup_iff_injective_getElem.mp hnodup)
      (a₁ := ⟨k + i, h1⟩) (a₂ := ⟨k + (i + 2), h2⟩)
      (by simpa [Walk.support_getElem_eq_getVert] using heq)
    have : k + i = k + (i + 2) := congrArg Fin.val hget
    omega

/-- Vertex lookup on `subpathOfWalk q hq k S hk`. -/
@[simp]
theorem verts_subpathOfWalk {u v : V'} (q : G'.Walk u v) (hq : q.IsPath) (k S : ℕ)
    (hk : k + S ≤ q.length) (i : Fin (S + 1)) :
    (subpathOfWalk q hq k S hk).verts i = q.getVert (k + i.val) := by
  rfl

/-- Every edge of `subpathOfWalk q hq k S hk` lies in `q.edges`. -/
theorem edge_subpathOfWalk_mem {u v : V'} (q : G'.Walk u v) (hq : q.IsPath) (k S : ℕ)
    (hk : k + S ≤ q.length) (i : Fin S) :
    (subpathOfWalk q hq k S hk).edge i ∈ q.edges := by
  have hlt : k + i.val < q.edges.length := by rw [Walk.length_edges]; omega
  have h2 : (subpathOfWalk q hq k S hk).edge i =
      s(q.getVert (k + i.val), q.getVert (k + i.val + 1)) := by
    simp [DirPath.edge, Nat.add_assoc]
  rw [h2, ← Walk.getElem_edges hlt]
  exact List.getElem_mem hlt

private theorem getVert_injective_of_isPath {u v : V'} {q : G'.Walk u v} (hq : q.IsPath)
    {i j : ℕ} (hi : i ≤ q.length) (hj : j ≤ q.length) (heq : q.getVert i = q.getVert j) :
    i = j := by
  have hi' : i < q.support.length := by simp [Walk.length_support]; omega
  have hj' : j < q.support.length := by simp [Walk.length_support]; omega
  have h := (List.nodup_iff_injective_getElem.mp hq.support_nodup)
    (a₁ := ⟨i, hi'⟩) (a₂ := ⟨j, hj'⟩)
    (by simpa [Walk.support_getElem_eq_getVert] using heq)
  exact congrArg Fin.val h

private theorem mem_edges_iff_exists_getVert {u v : V'} (q : G'.Walk u v) (e : Sym2 V') :
    e ∈ q.edges ↔ ∃ k < q.length, s(q.getVert k, q.getVert (k + 1)) = e := by
  induction e using Sym2.ind with
  | _ a b => exact Walk.mk_mem_edges_iff_exists q

end SubpathOfWalk

section SimplePathCovering

variable {V' : Type*} [Fintype V'] {G' : SimpleGraph V'}

/-- The `Finset` of directed length-`S` paths in `G'` whose edges all belong to a walk `q`. -/
noncomputable def coveredDirPaths {u v : V'} (q : G'.Walk u v) (S : ℕ) :
    Finset (DirPath G' S) := by
  classical exact Finset.univ.filter fun p ↦ ∀ i : Fin S, p.edge i ∈ q.edges

/-- Membership characterization of `coveredDirPaths q S`. -/
theorem mem_coveredDirPaths_iff_forall_edge {u v : V'} {q : G'.Walk u v} {S : ℕ}
    {p : DirPath G' S} :
    p ∈ coveredDirPaths q S ↔ ∀ i : Fin S, p.edge i ∈ q.edges := by
  classical simp [coveredDirPaths]

/-- Classification of directed length-`S` paths covered by a simple path `q`: every such path is
either a forward subpath `subpathOfWalk q` or the reversal of one. -/
theorem mem_coveredDirPaths_iff {u v : V'} {q : G'.Walk u v} (hq : q.IsPath)
    {S : ℕ} (hS : 1 ≤ S) (p : DirPath G' S) :
    p ∈ coveredDirPaths q S ↔
      (∃ (k : ℕ) (hk : k + S ≤ q.length), p = subpathOfWalk q hq k S hk) ∨
      (∃ (k : ℕ) (hk : k + S ≤ q.length), p = (subpathOfWalk q hq k S hk).reverse) := by
  rw [mem_coveredDirPaths_iff_forall_edge]
  constructor
  · intro hcov
    have he0 := (mem_edges_iff_exists_getVert q (p.edge ⟨0, by omega⟩)).mp (hcov ⟨0, by omega⟩)
    obtain ⟨k, hk_lt, hk_eq⟩ := he0
    simp only [DirPath.edge, Fin.castSucc_mk, Fin.succ_mk, Nat.zero_add] at hk_eq
    rcases Sym2.eq_iff.mp hk_eq.symm with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · left
      have hrec : ∀ t : ℕ, (ht : t + 1 ≤ S) →
          (k + t ≤ q.length ∧ p.verts ⟨t, by omega⟩ = q.getVert (k + t)) ∧
          (k + (t + 1) ≤ q.length ∧
            p.verts ⟨t + 1, by omega⟩ = q.getVert (k + (t + 1))) := by
        intro t
        induction t with
        | zero =>
          intro _
          exact ⟨⟨by omega, by simpa using h0⟩, ⟨by omega, by simpa using h1⟩⟩
        | succ t ih =>
          intro ht
          have ⟨⟨hkt0, hv0⟩, ⟨hkt1, hv1⟩⟩ := ih (by omega)
          refine ⟨⟨hkt1, hv1⟩, ?_⟩
          have hem := (mem_edges_iff_exists_getVert q (p.edge ⟨t + 1, by omega⟩)).mp
            (hcov ⟨t + 1, by omega⟩)
          obtain ⟨m, hm_lt, hm_eq⟩ := hem
          simp only [DirPath.edge, Fin.castSucc_mk, Fin.succ_mk] at hm_eq
          rw [hv1] at hm_eq
          rcases Sym2.eq_iff.mp hm_eq with ⟨ha, hb⟩ | ⟨ha, hb⟩
          · have hmeq : m = k + (t + 1) :=
              getVert_injective_of_isPath hq (by omega) hkt1 ha
            exact ⟨by omega, by rw [← hb, hmeq, Nat.add_assoc]⟩
          · have hmeq : m + 1 = k + (t + 1) :=
              getVert_injective_of_isPath hq (by omega) hkt1 hb
            have hmt : m = k + t := by omega
            have hcontra : p.verts ⟨t, by omega⟩ = p.verts ⟨t + 2, by omega⟩ := by
              rw [hv0, ← hmt, ha]
            exact False.elim (p.noBacktrack t (by omega) hcontra)
      have htop := hrec (S - 1) (by omega)
      have hkS : k + S ≤ q.length := by
        have := htop.2.1; omega
      refine ⟨k, hkS, ?_⟩
      ext i
      rw [verts_subpathOfWalk]
      by_cases hi : i.val = 0
      · have hi0 : i = ⟨0, by omega⟩ := Fin.ext hi
        rw [hi0]
        simpa using h0
      · have hi_lt : i.val ≤ S := by have := i.isLt; omega
        have hstep := (hrec (i.val - 1) (by omega)).2.2
        have hidx : (⟨i.val - 1 + 1, by omega⟩ : Fin (S + 1)) = i :=
          Fin.ext (by dsimp; omega)
        have hidx2 : k + (i.val - 1 + 1) = k + i.val := by omega
        rw [hidx, hidx2] at hstep
        exact hstep
    · right
      have hrec : ∀ t : ℕ, (ht : t + 1 ≤ S) →
          (t ≤ k + 1 ∧ p.verts ⟨t, by omega⟩ = q.getVert (k + 1 - t)) ∧
          (t + 1 ≤ k + 1 ∧ p.verts ⟨t + 1, by omega⟩ = q.getVert (k - t)) := by
        intro t
        induction t with
        | zero =>
          intro _
          exact ⟨⟨by omega, by simpa using h0⟩, ⟨by omega, by simpa using h1⟩⟩
        | succ t ih =>
          intro ht
          have ⟨⟨ht0, hv0⟩, ⟨ht1, hv1⟩⟩ := ih (by omega)
          refine ⟨⟨ht1, by rwa [Nat.succ_sub_succ_eq_sub]⟩, ?_⟩
          have hem := (mem_edges_iff_exists_getVert q (p.edge ⟨t + 1, by omega⟩)).mp
            (hcov ⟨t + 1, by omega⟩)
          obtain ⟨m, hm_lt, hm_eq⟩ := hem
          simp only [DirPath.edge, Fin.castSucc_mk, Fin.succ_mk] at hm_eq
          rw [hv1] at hm_eq
          rcases Sym2.eq_iff.mp hm_eq with ⟨ha, hb⟩ | ⟨ha, hb⟩
          · have hmeq : m = k - t :=
              getVert_injective_of_isPath hq (by omega) (by omega) ha
            have hcontra : p.verts ⟨t, by omega⟩ = p.verts ⟨t + 2, by omega⟩ := by
              rw [hv0, show k + 1 - t = m + 1 by omega, hb]
            exact False.elim (p.noBacktrack t (by omega) hcontra)
          · have hmeq : m + 1 = k - t :=
              getVert_injective_of_isPath hq (by omega) (by omega) hb
            exact ⟨by omega, by rw [← ha, show m = k - (t + 1) by omega]⟩
      have htop := hrec (S - 1) (by omega)
      have hS_le : S ≤ k + 1 := by
        have := htop.2.1; omega
      let k₀ : ℕ := k + 1 - S
      have hk₀ : k₀ + S ≤ q.length := by omega
      refine ⟨k₀, hk₀, ?_⟩
      ext i
      rw [DirPath.verts_reverse, verts_subpathOfWalk, Fin.val_rev]
      by_cases hi : i.val = 0
      · have hi0 : i = ⟨0, by omega⟩ := Fin.ext hi
        rw [hi0]
        have hidx : k₀ + (S + 1 - (0 + 1)) = k + 1 := by omega
        rw [Fin.val_mk, hidx]
        exact h0
      · have hi_lt : i.val ≤ S := by have := i.isLt; omega
        have hstep := (hrec (i.val - 1) (by omega)).2.2
        have hidx : (⟨i.val - 1 + 1, by omega⟩ : Fin (S + 1)) = i :=
          Fin.ext (by dsimp; omega)
        have hidx2 : k - (i.val - 1) = k₀ + (S + 1 - (i.val + 1)) := by omega
        rw [hidx, hidx2] at hstep
        exact hstep
  · rintro (⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩)
    · intro i
      exact edge_subpathOfWalk_mem q hq k S hk i
    · intro i
      rw [DirPath.edge_reverse]
      exact edge_subpathOfWalk_mem q hq k S hk i.rev

/-- **Observation 7 (exact directed count)**: a simple path `q` of length `r` covers exactly
`if S ≤ r then 2 * (r + 1 - S) else 0` directed length-`S` paths (`S ≥ 1`). -/
theorem card_coveredDirPaths_eq {u v : V'} {q : G'.Walk u v} (hq : q.IsPath)
    {S : ℕ} (hS : 1 ≤ S) :
    (coveredDirPaths q S).card = if S ≤ q.length then 2 * (q.length + 1 - S) else 0 := by
  classical
  split_ifs with hSq
  · let φ : Bool × Fin (q.length + 1 - S) → DirPath G' S := fun x ↦
      if x.1 then subpathOfWalk q hq x.2.val S (by omega)
      else (subpathOfWalk q hq x.2.val S (by omega)).reverse
    have himg : Finset.univ.image φ = coveredDirPaths q S := by
      ext p
      rw [Finset.mem_image, mem_coveredDirPaths_iff hq hS]
      constructor
      · rintro ⟨⟨b, k⟩, -, rfl⟩
        cases b
        · right; exact ⟨k.val, by omega, rfl⟩
        · left; exact ⟨k.val, by omega, rfl⟩
      · rintro (⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩)
        · exact ⟨(true, ⟨k, by omega⟩), Finset.mem_univ _, rfl⟩
        · exact ⟨(false, ⟨k, by omega⟩), Finset.mem_univ _, rfl⟩
    have hinj : Function.Injective φ := by
      rintro ⟨b₁, k₁⟩ ⟨b₂, k₂⟩ heq
      cases b₁ <;> cases b₂
      · simp only [φ, Bool.false_eq_true, ↓reduceIte] at heq
        have hrev : subpathOfWalk q hq k₁.val S (by omega) =
            subpathOfWalk q hq k₂.val S (by omega) := by
          have := congrArg DirPath.reverse heq
          simpa using this
        have h0 := congrArg (fun r : DirPath G' S ↦ r.verts 0) hrev
        have hk : k₁.val = k₂.val :=
          getVert_injective_of_isPath hq (by omega) (by omega) (by simpa using h0)
        exact Prod.ext rfl (Fin.ext hk)
      · simp only [φ, Bool.false_eq_true, ↓reduceIte] at heq
        have h0 := congrArg (fun r : DirPath G' S ↦ r.verts 0) heq
        have h1 := congrArg (fun r : DirPath G' S ↦ r.verts ⟨1, by omega⟩) heq
        simp only [DirPath.verts_reverse, verts_subpathOfWalk, Fin.val_rev, Fin.val_zero,
          Nat.add_zero] at h0 h1
        have he0 : k₁.val + S = k₂.val :=
          getVert_injective_of_isPath hq (by omega) (by omega) (by
            simpa [show S + 1 - 1 = S by omega] using h0)
        have he1 : k₁.val + (S - 1) = k₂.val + 1 :=
          getVert_injective_of_isPath hq (by omega) (by omega) (by
            simpa [show S + 1 - (1 + 1) = S - 1 by omega] using h1)
        omega
      · simp only [φ, Bool.false_eq_true, ↓reduceIte] at heq
        have h0 := congrArg (fun r : DirPath G' S ↦ r.verts 0) heq
        have h1 := congrArg (fun r : DirPath G' S ↦ r.verts ⟨1, by omega⟩) heq
        simp only [DirPath.verts_reverse, verts_subpathOfWalk, Fin.val_rev, Fin.val_zero,
          Nat.add_zero] at h0 h1
        have he0 : k₁.val = k₂.val + S :=
          getVert_injective_of_isPath hq (by omega) (by omega) (by
            simpa [show S + 1 - 1 = S by omega] using h0)
        have he1 : k₁.val + 1 = k₂.val + (S - 1) :=
          getVert_injective_of_isPath hq (by omega) (by omega) (by
            simpa [show S + 1 - (1 + 1) = S - 1 by omega] using h1)
        omega
      · simp only [φ, ↓reduceIte] at heq
        have h0 := congrArg (fun r : DirPath G' S ↦ r.verts 0) heq
        have hk : k₁.val = k₂.val :=
          getVert_injective_of_isPath hq (by omega) (by omega) (by simpa using h0)
        exact Prod.ext rfl (Fin.ext hk)
    rw [← himg, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_prod,
      Fintype.card_bool, Fintype.card_fin]
  · rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro p hp
    rw [mem_coveredDirPaths_iff hq hS] at hp
    rcases hp with ⟨k, hk, _⟩ | ⟨k, hk, _⟩ <;> omega

/-- **Observation 7 (sharp directed upper bound)**: a simple path `q` of length `r` covers at most
`2 * r` directed length-`S` paths (`S ≥ 1`). -/
theorem card_coveredDirPaths_le {u v : V'} {q : G'.Walk u v} (hq : q.IsPath)
    {S : ℕ} (hS : 1 ≤ S) :
    (coveredDirPaths q S).card ≤ 2 * q.length := by
  rw [card_coveredDirPaths_eq hq hS]
  split_ifs with hSq <;> omega

/-- **Observation 7 (undirected edge-set count, matching `main.tex:420-425`)**: a simple path `q`
of length `r` covers at most `r` undirected length-`S` edge sets (`S ≥ 1`). -/
theorem card_coveredUndirPaths_le [DecidableEq V'] {u v : V'} {q : G'.Walk u v} (hq : q.IsPath)
    {S : ℕ} (hS : 1 ≤ S) :
    ((coveredDirPaths q S).image DirPath.edgeFinset).card ≤ q.length := by
  classical
  by_cases hSq : S ≤ q.length
  · let ψ : Fin (q.length + 1 - S) → Finset (Sym2 V') := fun k ↦
      (subpathOfWalk q hq k.val S (by omega)).edgeFinset
    have hsub : (coveredDirPaths q S).image DirPath.edgeFinset ⊆ Finset.univ.image ψ := by
      intro E hE
      rw [Finset.mem_image] at hE ⊢
      obtain ⟨p, hp, rfl⟩ := hE
      rw [mem_coveredDirPaths_iff hq hS] at hp
      rcases hp with ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩
      · exact ⟨⟨k, by omega⟩, Finset.mem_univ _, rfl⟩
      · exact ⟨⟨k, by omega⟩, Finset.mem_univ _, (DirPath.edgeFinset_reverse _).symm⟩
    calc ((coveredDirPaths q S).image DirPath.edgeFinset).card
        ≤ (Finset.univ.image ψ).card := Finset.card_le_card hsub
      _ ≤ (Finset.univ : Finset (Fin (q.length + 1 - S))).card := Finset.card_image_le
      _ = q.length + 1 - S := by simp
      _ ≤ q.length := by omega
  · have hemp : coveredDirPaths q S = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro p hp
      rw [mem_coveredDirPaths_iff hq hS] at hp
      rcases hp with ⟨k, hk, _⟩ | ⟨k, hk, _⟩ <;> omega
    simp [hemp]

end SimplePathCovering

end Papers.arxiv_2310_07862
