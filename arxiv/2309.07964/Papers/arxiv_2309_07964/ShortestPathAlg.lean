module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Greg Bodwin, Lily Wang, "Improved Shortest Path Restoration Lemmas for Multiple Edge
   Failures: Trade-offs Between Fault-tolerance and Subpaths", arXiv:2309.07964 (v1),
   https://arxiv.org/abs/2309.07964v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2309_07964.Defs
public import PaperLib.Combinatorics.WeightedGraph.Metric
public import Mathlib.Data.Finset.Sort

/-!
# Computable Unweighted and Weighted Shortest-Path Oracles (`arXiv:2309.07964v1`, Section 6)

Exact polynomial-time shortest-path distance algorithms over explicit vertex lists `verts` (and
`sortedVerts` for `[Fintype V] [LinearOrder V]`):
1. `bfsDist` in `WithTop ℕ` (`ℕ∞`), proved equal to `H.edist s t` for every simple graph `H`
   (including `G` and `G.deleteEdges F`), handling disconnected vertices faithfully via `⊤`.
2. `bellmanFordDist` in `WithTop ℝ`, proved equal to `↑(H.weightedDist w s t)` on reachable pairs
   and `⊤` on disconnected pairs under nonnegative edge weights `∀ x y, H.Adj x y → 0 ≤ w x y`.
3. Explicit relaxation-table step counters (`bfsSteps`, `bellmanFordSteps`) bounded by
   `shortestPathOpBound verts.length` (`O(|V| ^ 3)`).

## Main declarations

- `Papers.arxiv_2309_07964.sortedVerts`: computable canonical sorted enumeration of `V`.
- `Papers.arxiv_2309_07964.bfsDist` and `Papers.arxiv_2309_07964.bfsDist_eq_edist`:
  computable unweighted distance in `WithTop ℕ` and exactness against `H.edist`.
- `Papers.arxiv_2309_07964.bellmanFordDist`,
  `Papers.arxiv_2309_07964.bellmanFordDist_eq_weightedDist_of_reachable`, and
  `Papers.arxiv_2309_07964.bellmanFordDist_eq_top_of_not_reachable`: weighted shortest-path
  distance in `WithTop ℝ` and exactness against `H.weightedDist` and `Reachable`.
- `Papers.arxiv_2309_07964.shortestPathOpBound`, `Papers.arxiv_2309_07964.bfsSteps_le`, and
  `Papers.arxiv_2309_07964.bellmanFordSteps_le`: explicit `O(|V| ^ 3)` step-count bounds.

## Source correspondence

Corresponds to the polynomial-time distance queries used in
`main.tex` (`arXiv:2309.07964v1`, Section 6, lines 813–824 and
line 871).

## Formalization Notes

None in this module.
-/

universe u

namespace Papers.arxiv_2309_07964

@[expose] public section

open SimpleGraph

section SortedVerticesAndFoldHelpers

/-- Computable sorted list enumeration of all vertices of `[Fintype V] [LinearOrder V]`. -/
def sortedVerts (V : Type*) [Fintype V] [LinearOrder V] : List V :=
  (Finset.univ : Finset V).sort (· ≤ ·)

lemma mem_sortedVerts {V : Type*} [Fintype V] [LinearOrder V] (v : V) :
    v ∈ sortedVerts V := by
  simp [sortedVerts]

lemma length_sortedVerts (V : Type*) [Fintype V] [LinearOrder V] :
    (sortedVerts V).length = Fintype.card V := by
  simp [sortedVerts]

/-- Look up the value associated with vertex `v` in an association table `tbl`, returning
`default` if absent. -/
def lookupDist {V W : Type*} [BEq V] (tbl : List (V × W)) (default : W) (v : V) : W :=
  match tbl.find? (fun p ↦ p.1 == v) with
  | some p => p.2
  | none => default

lemma lookupDist_map {V W : Type*} [DecidableEq V] {verts : List V} {f : V → W}
    {default : W} {v : V} (hv : v ∈ verts) :
    lookupDist (verts.map fun x ↦ (x, f x)) default v = f v := by
  induction verts with
  | nil => simp at hv
  | cons x xs ih =>
    rw [lookupDist, List.map_cons, List.find?_cons]
    dsimp only
    by_cases hxv : x = v
    · subst hxv
      simp
    · have hne : (x == v) = false := beq_false_of_ne hxv
      rw [hne]
      dsimp only
      exact ih ((List.mem_cons.mp hv).resolve_left (Ne.symm hxv))

private lemma isPath_length_le_of_forall_mem {V : Type*} {H : SimpleGraph V}
    {s t : V} {p : H.Walk s t} (hp : p.IsPath) (verts : List V) (hverts : ∀ v : V, v ∈ verts) :
    p.length ≤ verts.length := by
  classical
  have hsub : p.support.toFinset ⊆ verts.toFinset := fun v _ ↦ List.mem_toFinset.mpr (hverts v)
  have hcard := Finset.card_le_card hsub
  rw [List.toFinset_card_of_nodup hp.support_nodup, Walk.length_support] at hcard
  have := List.toFinset_card_le verts
  omega

private lemma foldl_min_le_init {V W : Type*} [LinearOrder W] (P : V → Bool) (f : V → W)
    (verts : List V) (init : W) :
    verts.foldl (fun acc u ↦ if P u then min acc (f u) else acc) init ≤ init := by
  induction verts generalizing init with
  | nil => exact le_rfl
  | cons x xs ih =>
    dsimp only [List.foldl_cons]
    by_cases hPx : P x = true
    · simp only [hPx, ↓reduceIte]
      exact (ih (min init (f x))).trans (min_le_left init (f x))
    · have hfalse : P x = false := Bool.eq_false_iff.mpr hPx
      simp only [hfalse, Bool.false_eq_true, ↓reduceIte]
      exact ih init

private lemma foldl_min_le_mem {V W : Type*} [LinearOrder W] (P : V → Bool) (f : V → W)
    {verts : List V} {u : V} (hu : u ∈ verts) (hP : P u = true) (init : W) :
    verts.foldl (fun acc x ↦ if P x then min acc (f x) else acc) init ≤ f u := by
  induction verts generalizing init with
  | nil => simp at hu
  | cons x xs ih =>
    dsimp only [List.foldl_cons]
    rcases List.mem_cons.mp hu with rfl | hxs
    · simp only [hP, ↓reduceIte]
      exact (foldl_min_le_init P f xs (min init (f u))).trans (min_le_right init (f u))
    · exact ih hxs _

private lemma eq_or_exists_mem_of_foldl_min {V W : Type*} [LinearOrder W]
    (P : V → Bool) (f : V → W) (verts : List V) (init : W) :
    verts.foldl (fun acc x ↦ if P x then min acc (f x) else acc) init = init ∨
      ∃ u ∈ verts, P u = true ∧
        verts.foldl (fun acc x ↦ if P x then min acc (f x) else acc) init = f u := by
  induction verts generalizing init with
  | nil => exact Or.inl rfl
  | cons x xs ih =>
    dsimp only [List.foldl_cons]
    let init' := if P x then min init (f x) else init
    rcases ih init' with hleft | ⟨u, hu, hPu, heq⟩
    · by_cases hPx : P x = true
      · simp only [init', hPx, ↓reduceIte] at hleft ⊢
        rcases min_choice init (f x) with hmin | hmin
        · exact Or.inl (hleft.trans hmin)
        · exact Or.inr ⟨x, List.mem_cons_self, hPx, hleft.trans hmin⟩
      · have hfalse : P x = false := Bool.eq_false_iff.mpr hPx
        simp only [init', hfalse, Bool.false_eq_true, ↓reduceIte] at hleft ⊢
        exact Or.inl hleft
    · exact Or.inr ⟨u, List.mem_cons_of_mem _ hu, hPu, heq⟩

private lemma exists_concat_of_nonnil {V : Type*} {H : SimpleGraph V} {s v : V}
    (p : H.Walk s v) (hlen : 0 < p.length) :
    ∃ (u : V) (q : H.Walk s u) (hadj : H.Adj u v),
      q.length + 1 = p.length ∧ p = q.concat hadj := by
  cases hrev : p.reverse with
  | nil =>
    have hl : p.reverse.length = 0 := by rw [hrev]; rfl
    rw [Walk.length_reverse] at hl
    omega
  | cons hadj q =>
    refine ⟨_, q.reverse, hadj.symm, ?_, ?_⟩
    · have hl : p.reverse.length = q.length + 1 := by rw [hrev, Walk.length_cons]
      rw [Walk.length_reverse] at hl
      rw [Walk.length_reverse, hl]
    · have := congrArg Walk.reverse hrev
      rw [Walk.reverse_reverse, Walk.reverse_cons] at this
      simpa [Walk.concat_eq_append] using this

end SortedVerticesAndFoldHelpers

section UnweightedBFS

/-- One unweighted distance relaxation pass over association list `tbl : List (V × WithTop ℕ)`. -/
def bfsRelaxTbl {V : Type*} (adj : V → V → Bool) (tbl : List (V × WithTop ℕ)) :
    List (V × WithTop ℕ) :=
  tbl.map fun p ↦
    (p.1, min p.2 (tbl.foldl (fun acc q ↦ if adj q.1 p.1 then min acc (q.2 + 1) else acc) ⊤))

/-- Iterative `k`-round unweighted distance association table from `s`. -/
def bfsTbl {V : Type*} [DecidableEq V] (verts : List V) (adj : V → V → Bool) (s : V) :
    ℕ → List (V × WithTop ℕ)
  | 0 => verts.map fun v ↦ (v, if v = s then 0 else ⊤)
  | k + 1 => bfsRelaxTbl adj (bfsTbl verts adj s k)

/-- Computable unweighted shortest-path distance in `WithTop ℕ` from `s` to `t` over `verts`. -/
def bfsDist {V : Type*} [DecidableEq V] (verts : List V) (adj : V → V → Bool)
    (s t : V) : WithTop ℕ :=
  lookupDist (bfsTbl verts adj s verts.length) ⊤ t

/-- Specification function matching `bfsTbl` on `verts`. -/
private def bfsFun {V : Type*} [DecidableEq V] (verts : List V) (adj : V → V → Bool) (s : V) :
    ℕ → V → WithTop ℕ
  | 0 => fun v ↦ if v = s then 0 else ⊤
  | k + 1 => fun v ↦ min (bfsFun verts adj s k v)
      (verts.foldl (fun acc u ↦ if adj u v then min acc (bfsFun verts adj s k u + 1) else acc) ⊤)

private lemma bfsTbl_eq_map {V : Type*} [DecidableEq V] (verts : List V) (adj : V → V → Bool)
    (s : V) : ∀ k : ℕ, bfsTbl verts adj s k = verts.map fun v ↦ (v, bfsFun verts adj s k v)
  | 0 => rfl
  | k + 1 => by
    rw [bfsTbl, bfsTbl_eq_map verts adj s k, bfsRelaxTbl, List.map_map]
    refine List.map_congr_left fun v _ ↦ ?_
    dsimp only [Function.comp_def, bfsFun]
    rw [List.foldl_map]

private lemma bfsFun_sound {V : Type*} [DecidableEq V] (verts : List V) (adj : V → V → Bool)
    {H : SimpleGraph V} (hadj : ∀ u v, adj u v = true → H.Adj u v) (s : V) :
    ∀ (k : ℕ) (v : V), H.edist s v ≤ bfsFun verts adj s k v
  | 0, v => by
    dsimp only [bfsFun]
    split_ifs with hvs
    · subst hvs
      rw [SimpleGraph.edist_self]
      exact le_rfl
    · exact le_top
  | k + 1, v => by
    dsimp only [bfsFun]
    refine le_min (bfsFun_sound verts adj hadj s k v) ?_
    rcases eq_or_exists_mem_of_foldl_min (fun u ↦ adj u v) (fun u ↦ bfsFun verts adj s k u + 1)
        verts ⊤ with htop | ⟨u, _, huv, heq⟩
    · rw [htop]; exact le_top
    · rw [heq]
      have hedge : H.edist u v ≤ 1 := by
        simpa using H.edist_le (Walk.cons (hadj u v huv) Walk.nil)
      exact H.edist_triangle.trans (add_le_add (bfsFun_sound verts adj hadj s k u) hedge)

private lemma bfsFun_complete {V : Type*} [DecidableEq V] (verts : List V)
    (hverts : ∀ v : V, v ∈ verts) (adj : V → V → Bool) {H : SimpleGraph V}
    (hadj : ∀ u v, H.Adj u v → adj u v = true) (s : V) :
    ∀ (k : ℕ) {v : V} (p : H.Walk s v), p.length ≤ k → bfsFun verts adj s k v ≤ p.length
  | 0, v, p, hlen => by
    cases p with
    | nil => simp [bfsFun]
    | cons _ _ => simp at hlen
  | k + 1, v, p, hlen => by
    dsimp only [bfsFun]
    by_cases hlen0 : p.length ≤ k
    · exact (min_le_left _ _).trans (bfsFun_complete verts hverts adj hadj s k p hlen0)
    · have hpos : 0 < p.length := by omega
      obtain ⟨u, q, huv, hqlen, _⟩ := exists_concat_of_nonnil p hpos
      have hqle : q.length ≤ k := by omega
      have ih := bfsFun_complete verts hverts adj hadj s k q hqle
      have hfold := foldl_min_le_mem (fun x ↦ adj x v) (fun x ↦ bfsFun verts adj s k x + 1)
        (hverts u) (hadj u v huv) ⊤
      refine (min_le_right _ _).trans (hfold.trans ?_)
      have hinc : bfsFun verts adj s k u + 1 ≤ (q.length : WithTop ℕ) + 1 :=
        add_le_add ih le_rfl
      have hcast : ((q.length : WithTop ℕ) + 1) = (p.length : WithTop ℕ) := by
        rw [← hqlen, Nat.cast_add, Nat.cast_one]
      exact hinc.trans_eq hcast

/-- Exactness of `bfsDist` against `H.edist` on any finite simple graph `H` (including `G` and
`G.deleteEdges F`) whenever `verts` covers `V` and `adj` agrees with `H.Adj`. -/
theorem bfsDist_eq_edist {V : Type*} [DecidableEq V] (verts : List V)
    (hverts : ∀ v : V, v ∈ verts) (adj : V → V → Bool) {H : SimpleGraph V}
    (hadj : ∀ u v, adj u v = true ↔ H.Adj u v) (s t : V) :
    bfsDist verts adj s t = H.edist s t := by
  have hval : bfsDist verts adj s t = bfsFun verts adj s verts.length t := by
    rw [bfsDist, bfsTbl_eq_map, lookupDist_map (hverts t)]
  rw [hval]
  refine le_antisymm ?_ (bfsFun_sound verts adj (fun u v h ↦ (hadj u v).mp h) s verts.length t)
  by_cases hreach : H.Reachable s t
  · obtain ⟨p, hp⟩ := hreach.exists_walk_length_eq_edist
    have hbp_len : p.bypass.length ≤ verts.length :=
      isPath_length_le_of_forall_mem p.bypass_isPath verts hverts
    have hle := bfsFun_complete verts hverts adj (fun u v h ↦ (hadj u v).mpr h) s
      verts.length p.bypass hbp_len
    have hbp_le : p.bypass.length ≤ p.length := Walk.length_bypass_le_length p
    have hed_eq : (p.length : WithTop ℕ) = H.edist s t := hp
    exact hle.trans (le_trans (Nat.cast_le.mpr hbp_le) hed_eq.le)
  · rw [H.edist_eq_top_of_not_reachable hreach]
    exact le_top

/-- When `bfsDist verts adj s t` is finite `(m : WithTop ℕ)`, there exists an `H`-walk of length
`m` from `s` to `t`. -/
theorem exists_walk_of_bfsDist_eq_coe {V : Type*} [DecidableEq V] (verts : List V)
    (hverts : ∀ v : V, v ∈ verts) (adj : V → V → Bool) {H : SimpleGraph V}
    (hadj : ∀ u v, adj u v = true ↔ H.Adj u v) {s t : V} {m : ℕ}
    (hm : bfsDist verts adj s t = (m : WithTop ℕ)) :
    ∃ q : H.Walk s t, q.length = m := by
  rw [bfsDist_eq_edist verts hverts adj hadj s t] at hm
  exact H.exists_walk_of_edist_eq_coe hm

/-- Explicit table-relaxation operation count for `bfsRelaxTbl`. -/
def bfsRelaxTblSteps {V : Type*} (tbl : List (V × WithTop ℕ)) : ℕ :=
  tbl.length * (tbl.length + 1) + 1

/-- Explicit operation count of `bfsTbl verts adj s k`. -/
def bfsTblSteps {V : Type*} [DecidableEq V] (verts : List V) (adj : V → V → Bool) (s : V) :
    ℕ → ℕ
  | 0 => verts.length + 1
  | k + 1 => bfsTblSteps verts adj s k + bfsRelaxTblSteps (bfsTbl verts adj s k)

/-- Total explicit operation count of `bfsDist verts adj s t`. -/
def bfsSteps {V : Type*} [DecidableEq V] (verts : List V) (adj : V → V → Bool)
    (s : V) : ℕ :=
  bfsTblSteps verts adj s verts.length + (verts.length + 1)

/-- Polynomial `O(|V| ^ 3)` upper bound on single-source shortest-path relaxation steps. -/
def shortestPathOpBound (n : ℕ) : ℕ :=
  n * (n * (n + 1) + 1) + 2 * (n + 1) + 1

lemma shortestPathOpBound_mono {n₁ n₂ : ℕ} (h : n₁ ≤ n₂) :
    shortestPathOpBound n₁ ≤ shortestPathOpBound n₂ := by
  unfold shortestPathOpBound
  have h1 : n₁ * (n₁ + 1) + 1 ≤ n₂ * (n₂ + 1) + 1 :=
    Nat.add_le_add_right (Nat.mul_le_mul h (Nat.add_le_add_right h 1)) 1
  have h2 : n₁ * (n₁ * (n₁ + 1) + 1) ≤ n₂ * (n₂ * (n₂ + 1) + 1) := Nat.mul_le_mul h h1
  omega

private lemma bfsTbl_length {V : Type*} [DecidableEq V] (verts : List V) (adj : V → V → Bool)
    (s : V) (k : ℕ) : (bfsTbl verts adj s k).length = verts.length := by
  rw [bfsTbl_eq_map, List.length_map]

private lemma bfsTblSteps_le {V : Type*} [DecidableEq V] (verts : List V) (adj : V → V → Bool)
    (s : V) : ∀ k : ℕ,
      bfsTblSteps verts adj s k ≤ k * (verts.length * (verts.length + 1) + 1) + verts.length + 1
  | 0 => by simp [bfsTblSteps]
  | k + 1 => by
    have ih := bfsTblSteps_le verts adj s k
    dsimp only [bfsTblSteps, bfsRelaxTblSteps]
    rw [bfsTbl_length, Nat.succ_mul]
    omega

/-- `bfsSteps` is bounded above by `shortestPathOpBound verts.length` (`O(|V| ^ 3)`). -/
theorem bfsSteps_le {V : Type*} [DecidableEq V] (verts : List V) (adj : V → V → Bool)
    (s : V) : bfsSteps verts adj s ≤ shortestPathOpBound verts.length := by
  have h := bfsTblSteps_le verts adj s verts.length
  unfold bfsSteps shortestPathOpBound
  omega

end UnweightedBFS

section WeightedBellmanFord

/-- One weighted Bellman-Ford distance relaxation pass over `tbl : List (V × WithTop ℝ)`. -/
noncomputable def bfRelaxTbl {V : Type*} (adj : V → V → Bool) (w : V → V → ℝ)
    (tbl : List (V × WithTop ℝ)) : List (V × WithTop ℝ) :=
  tbl.map fun p ↦
    (p.1, min p.2
      (tbl.foldl (fun acc q ↦ if adj q.1 p.1 then min acc (q.2 + (w q.1 p.1 : WithTop ℝ)) else acc)
        ⊤))

/-- Iterative `k`-round weighted Bellman-Ford distance table from `s` in `WithTop ℝ`. -/
noncomputable def bfTbl {V : Type*} [DecidableEq V] (verts : List V) (adj : V → V → Bool)
    (w : V → V → ℝ) (s : V) : ℕ → List (V × WithTop ℝ)
  | 0 => verts.map fun v ↦ (v, if v = s then 0 else ⊤)
  | k + 1 => bfRelaxTbl adj w (bfTbl verts adj w s k)

/-- Weighted single-source shortest-path distance in `WithTop ℝ` from `s` to `t` over `verts`. -/
noncomputable def bellmanFordDist {V : Type*} [DecidableEq V] (verts : List V)
    (adj : V → V → Bool) (w : V → V → ℝ) (s t : V) : WithTop ℝ :=
  lookupDist (bfTbl verts adj w s verts.length) ⊤ t

private noncomputable def bfFun {V : Type*} [DecidableEq V] (verts : List V)
    (adj : V → V → Bool) (w : V → V → ℝ) (s : V) : ℕ → V → WithTop ℝ
  | 0 => fun v ↦ if v = s then 0 else ⊤
  | k + 1 => fun v ↦ min (bfFun verts adj w s k v)
      (verts.foldl
        (fun acc u ↦ if adj u v then min acc (bfFun verts adj w s k u + (w u v : WithTop ℝ))
          else acc)
        ⊤)

private lemma bfTbl_eq_map {V : Type*} [DecidableEq V] (verts : List V) (adj : V → V → Bool)
    (w : V → V → ℝ) (s : V) :
    ∀ k : ℕ, bfTbl verts adj w s k = verts.map fun v ↦ (v, bfFun verts adj w s k v)
  | 0 => rfl
  | k + 1 => by
    classical
    rw [bfTbl, bfTbl_eq_map verts adj w s k, bfRelaxTbl, List.map_map]
    refine List.map_congr_left fun v _ ↦ ?_
    dsimp only [Function.comp_def, bfFun]
    rw [List.foldl_map]

private lemma bfFun_sound {V : Type*} [DecidableEq V] (verts : List V) (adj : V → V → Bool)
    (w : V → V → ℝ) {H : SimpleGraph V} (hadj : ∀ u v, adj u v = true → H.Adj u v) (s : V) :
    ∀ (k : ℕ) (v : V), bfFun verts adj w s k v ≠ ⊤ →
      ∃ p : H.Walk s v, (p.weight w : WithTop ℝ) = bfFun verts adj w s k v
  | 0, v, hne => by
    dsimp only [bfFun] at hne ⊢
    by_cases hvs : v = s
    · subst hvs
      exact ⟨Walk.nil, by simp⟩
    · simp [hvs] at hne
  | k + 1, v, hne => by
    classical
    dsimp only [bfFun] at hne ⊢
    rcases min_choice (bfFun verts adj w s k v)
        (verts.foldl
          (fun acc u ↦ if adj u v then min acc (bfFun verts adj w s k u + (w u v : WithTop ℝ))
            else acc)
          ⊤) with hleft | hright
    · rw [hleft] at hne ⊢
      exact bfFun_sound verts adj w hadj s k v hne
    · rw [hright] at hne ⊢
      rcases eq_or_exists_mem_of_foldl_min (fun u ↦ adj u v)
          (fun u ↦ bfFun verts adj w s k u + (w u v : WithTop ℝ)) verts ⊤ with
          htop | ⟨u, _, huv, heq⟩
      · exact absurd htop hne
      · rw [heq] at hne ⊢
        have hu_ne : bfFun verts adj w s k u ≠ ⊤ := by
          intro htop
          rw [htop] at hne
          simp at hne
        obtain ⟨q, hq⟩ := bfFun_sound verts adj w hadj s k u hu_ne
        refine ⟨q.concat (hadj u v huv), ?_⟩
        rw [Walk.weight_concat, WithTop.coe_add, hq]

private lemma bfFun_complete {V : Type*} [DecidableEq V] (verts : List V)
    (hverts : ∀ v : V, v ∈ verts) (adj : V → V → Bool) (w : V → V → ℝ)
    {H : SimpleGraph V} (hadj : ∀ u v, H.Adj u v → adj u v = true) (s : V) :
    ∀ (k : ℕ) {v : V} (p : H.Walk s v),
      p.length ≤ k → bfFun verts adj w s k v ≤ (p.weight w : WithTop ℝ)
  | 0, v, p, hlen => by
    cases p with
    | nil => simp [bfFun]
    | cons _ _ => simp at hlen
  | k + 1, v, p, hlen => by
    classical
    dsimp only [bfFun]
    by_cases hlen0 : p.length ≤ k
    · exact (min_le_left _ _).trans (bfFun_complete verts hverts adj w hadj s k p hlen0)
    · have hpos : 0 < p.length := by omega
      obtain ⟨u, q, huv, hqlen, rfl⟩ := exists_concat_of_nonnil p hpos
      have hqle : q.length ≤ k := by omega
      have ih := bfFun_complete verts hverts adj w hadj s k q hqle
      have hfold := foldl_min_le_mem (fun x ↦ adj x v)
        (fun x ↦ bfFun verts adj w s k x + (w x v : WithTop ℝ)) (hverts u) (hadj u v huv) ⊤
      refine (min_le_right _ _).trans (hfold.trans ?_)
      rw [Walk.weight_concat, WithTop.coe_add]
      exact add_le_add ih le_rfl

/-- Exactness of `bellmanFordDist` on disconnected pairs (`⊤` iff unreachable). -/
theorem bellmanFordDist_eq_top_of_not_reachable {V : Type*} [DecidableEq V] (verts : List V)
    (hverts : ∀ v : V, v ∈ verts) (adj : V → V → Bool) (w : V → V → ℝ)
    {H : SimpleGraph V} (hadj : ∀ u v, adj u v = true → H.Adj u v) {s t : V}
    (hnot : ¬ H.Reachable s t) :
    bellmanFordDist verts adj w s t = ⊤ := by
  have hval : bellmanFordDist verts adj w s t = bfFun verts adj w s verts.length t := by
    rw [bellmanFordDist, bfTbl_eq_map, lookupDist_map (hverts t)]
  rw [hval]
  by_contra hne
  obtain ⟨p, _⟩ := bfFun_sound verts adj w hadj s verts.length t hne
  exact hnot ⟨p⟩

/-- Exactness of `bellmanFordDist` on reachable pairs under nonnegative edge weights: equals
`↑(H.weightedDist w s t)`. -/
theorem bellmanFordDist_eq_weightedDist_of_reachable {V : Type*} [DecidableEq V]
    (verts : List V) (hverts : ∀ v : V, v ∈ verts) (adj : V → V → Bool) (w : V → V → ℝ)
    {H : SimpleGraph V} (hw : ∀ ⦃x y : V⦄, H.Adj x y → 0 ≤ w x y)
    (hadj : ∀ u v, adj u v = true ↔ H.Adj u v) {s t : V} (hreach : H.Reachable s t) :
    bellmanFordDist verts adj w s t = (H.weightedDist w s t : WithTop ℝ) := by
  have hval : bellmanFordDist verts adj w s t = bfFun verts adj w s verts.length t := by
    rw [bellmanFordDist, bfTbl_eq_map, lookupDist_map (hverts t)]
  rw [hval]
  have hle_all : ∀ p : H.Walk s t,
      bfFun verts adj w s verts.length t ≤ (p.weight w : WithTop ℝ) := by
    intro p
    have hbp_len : p.bypass.length ≤ verts.length :=
      isPath_length_le_of_forall_mem p.bypass_isPath verts hverts
    have hbf := bfFun_complete verts hverts adj w (fun u v h ↦ (hadj u v).mpr h) s
      verts.length p.bypass hbp_len
    have hwt : (p.bypass.weight w : WithTop ℝ) ≤ (p.weight w : WithTop ℝ) :=
      WithTop.coe_le_coe.mpr (Walk.weight_bypass_le hw p)
    exact hbf.trans hwt
  obtain ⟨p₀⟩ := hreach
  have hne : bfFun verts adj w s verts.length t ≠ ⊤ := by
    intro htop
    have hle0 := hle_all p₀
    rw [htop] at hle0
    exact (WithTop.coe_lt_top (p₀.weight w)).not_ge hle0
  obtain ⟨q, hq⟩ := bfFun_sound verts adj w (fun u v h ↦ (hadj u v).mp h) s verts.length t hne
  rw [← hq, WithTop.coe_eq_coe]
  refine le_antisymm ?_ (weightedDist_le_weight hw q)
  refine le_csInf ⟨p₀.weight w, p₀, rfl⟩ ?_
  rintro _ ⟨p, rfl⟩
  have hle_p := hle_all p
  rw [← hq] at hle_p
  exact WithTop.coe_le_coe.mp hle_p

/-- When `bellmanFordDist verts adj w s t` equals `(r : WithTop ℝ)`, there exists an `H`-walk
from `s` to `t` whose weight equals `r`. -/
theorem exists_walk_of_bellmanFordDist_eq_coe {V : Type*} [DecidableEq V] (verts : List V)
    (hverts : ∀ v : V, v ∈ verts) (adj : V → V → Bool) (w : V → V → ℝ)
    {H : SimpleGraph V} (hadj : ∀ u v, adj u v = true → H.Adj u v) {s t : V} {r : ℝ}
    (hr : bellmanFordDist verts adj w s t = (r : WithTop ℝ)) :
    ∃ q : H.Walk s t, q.weight w = r := by
  rw [bellmanFordDist, bfTbl_eq_map, lookupDist_map (hverts t)] at hr
  have hne : bfFun verts adj w s verts.length t ≠ ⊤ := by
    rw [hr]
    exact WithTop.coe_ne_top
  obtain ⟨q, hq⟩ := bfFun_sound verts adj w hadj s verts.length t hne
  exact ⟨q, WithTop.coe_injective (hq.trans hr)⟩

/-- Explicit table-relaxation operation count for `bfRelaxTbl`. -/
def bfRelaxTblSteps {V : Type*} (tbl : List (V × WithTop ℝ)) : ℕ :=
  tbl.length * (tbl.length + 1) + 1

/-- Explicit operation count of `bfTbl verts adj w s k`. -/
noncomputable def bfTblSteps {V : Type*} [DecidableEq V] (verts : List V) (adj : V → V → Bool)
    (w : V → V → ℝ) (s : V) : ℕ → ℕ
  | 0 => verts.length + 1
  | k + 1 => bfTblSteps verts adj w s k + bfRelaxTblSteps (bfTbl verts adj w s k)

/-- Total explicit operation count of `bellmanFordDist verts adj w s t`. -/
noncomputable def bellmanFordSteps {V : Type*} [DecidableEq V] (verts : List V)
    (adj : V → V → Bool) (w : V → V → ℝ) (s : V) : ℕ :=
  bfTblSteps verts adj w s verts.length + (verts.length + 1)

private lemma bfTbl_length {V : Type*} [DecidableEq V] (verts : List V) (adj : V → V → Bool)
    (w : V → V → ℝ) (s : V) (k : ℕ) : (bfTbl verts adj w s k).length = verts.length := by
  rw [bfTbl_eq_map, List.length_map]

private lemma bfTblSteps_le {V : Type*} [DecidableEq V] (verts : List V) (adj : V → V → Bool)
    (w : V → V → ℝ) (s : V) : ∀ k : ℕ,
      bfTblSteps verts adj w s k ≤ k * (verts.length * (verts.length + 1) + 1) + verts.length + 1
  | 0 => by simp [bfTblSteps]
  | k + 1 => by
    have ih := bfTblSteps_le verts adj w s k
    dsimp only [bfTblSteps, bfRelaxTblSteps]
    rw [bfTbl_length, Nat.succ_mul]
    omega

/-- `bellmanFordSteps` is bounded above by `shortestPathOpBound verts.length` (`O(|V| ^ 3)`). -/
theorem bellmanFordSteps_le {V : Type*} [DecidableEq V] (verts : List V) (adj : V → V → Bool)
    (w : V → V → ℝ) (s : V) :
    bellmanFordSteps verts adj w s ≤ shortestPathOpBound verts.length := by
  have h := bfTblSteps_le verts adj w s verts.length
  unfold bellmanFordSteps shortestPathOpBound
  omega

end WeightedBellmanFord

end

end Papers.arxiv_2309_07964
