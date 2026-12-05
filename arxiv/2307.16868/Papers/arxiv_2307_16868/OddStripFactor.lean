module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lorenzo Mella, "A solution to the
   7-prince's tour problem", arXiv:2307.16868 (v1), https://arxiv.org/abs/2307.16868v1. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_16868.TourDefs

/-!
# Odd-Height Strip Cycle Factors and Board Helpers

Shared `0`-indexed chessboard coordinate helpers (`boardPt`), horizontal strip vertex sets
(`oddStripSet`, `evenStripSet`), the inductive chain-merging builder
`exists_isCycleFactorOn_biUnion_chain`, and constructive cycle factors for
`(2 * k - 1) × (2 * n)` horizontal strips (`exists_oddStripFactor`) in
`princeGraph k (squareBoard (2 * n))` for odd `k ≥ 3` and `3 ≤ n`. Proved under standard Lean
axioms.

## Main declarations

- **Board & strip API**: `boardPt`, `princeGraph_adj_boardPt_iff`, `oddStripSet`, `evenStripSet`,
  `oddStripSet_disjoint_of_le`, `evenStripSet_disjoint_of_le`,
  `oddStripSet_disjoint_evenStripSet_of_le`.
- **Cycle-factor builders**: `isCycleFactorOn_squareBoard_of_coords`,
  `exists_isCycleFactorOn_biUnion_chain`.
- **Odd-height strip factor**: `exists_oddStripFactor` (with preserved top and bottom splicing
  edges on `oddStripSet n k r0`).

## Source correspondence (`main.tex`, `arXiv:2307.16868v1`)

- Constructive odd-height horizontal strip building blocks used in the proof of the unnumbered
  asymptotic $k$-prince tour theorem (`main.tex:115-117`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2307_16868

open Combinatorics.Chessboard

/-! ### Board coordinates, strip vertex sets, and cycle-factor helpers -/

section BoardHelpers

/-- Map `0`-indexed chessboard coordinates `(r, c)` with `r < N` and `c < N` to the `1`-indexed
canonical vertex type `squareBoard N`. -/
def boardPt (N r c : ℕ) (hr : r < N) (hc : c < N) : squareBoard N :=
  ⟨((r : ℤ) + 1, (c : ℤ) + 1), by rw [mem_squareBoard_iff]; omega⟩

/-- Definitional unfolding of `boardPt`. -/
theorem boardPt_def (N r c : ℕ) (hr : r < N) (hc : c < N) :
    (boardPt N r c hr hc).1 = ((r : ℤ) + 1, (c : ℤ) + 1) := by
  rfl

/-- Underlying `ℤ × ℤ` pair of `boardPt N r c hr hc`. -/
@[simp, grind =] theorem boardPt_val (N r c : ℕ) (hr : r < N) (hc : c < N) :
    (boardPt N r c hr hc).1 = ((r : ℤ) + 1, (c : ℤ) + 1) := by
  rfl

/-- Extensionality characterization of `boardPt`. -/
@[simp] theorem boardPt_eq_iff {N r1 c1 r2 c2 : ℕ} (h1 : r1 < N) (h2 : c1 < N) (h3 : r2 < N)
    (h4 : c2 < N) :
    boardPt N r1 c1 h1 h2 = boardPt N r2 c2 h3 h4 ↔ r1 = r2 ∧ c1 = c2 := by
  simp only [Subtype.ext_iff, boardPt_val, Prod.ext_iff]
  omega

/-- Adjacency in `princeGraph k (squareBoard N)` between `0`-indexed coordinates `boardPt`. -/
theorem princeGraph_adj_boardPt_iff {N k r1 c1 r2 c2 : ℕ} (h1 : r1 < N) (h2 : c1 < N)
    (h3 : r2 < N) (h4 : c2 < N) :
    (princeGraph k (squareBoard N)).Adj (boardPt N r1 c1 h1 h2) (boardPt N r2 c2 h3 h4) ↔
      (r1 ≠ r2 ∨ c1 ≠ c2) ∧ |(r1 : ℤ) - r2| + |(c1 : ℤ) - c2| = (k : ℤ) := by
  rw [princeGraph_adj, princeAdj_def, boardPt_val, boardPt_val]
  simp only [ne_eq, Prod.ext_iff]
  have hfst : ((r1 : ℤ) + 1) - ((r2 : ℤ) + 1) = (r1 : ℤ) - r2 := by ring
  have hsnd : ((c1 : ℤ) + 1) - ((c2 : ℤ) + 1) = (c1 : ℤ) - c2 := by ring
  rw [hfst, hsnd]
  omega

/-- For positive `k`, adjacency in `princeGraph k (squareBoard N)` reduces to Manhattan
distance `k`. -/
theorem princeGraph_adj_boardPt_of_pos {N k r1 c1 r2 c2 : ℕ} (hk : 0 < k) (h1 : r1 < N)
    (h2 : c1 < N) (h3 : r2 < N) (h4 : c2 < N) :
    (princeGraph k (squareBoard N)).Adj (boardPt N r1 c1 h1 h2) (boardPt N r2 c2 h3 h4) ↔
      |(r1 : ℤ) - r2| + |(c1 : ℤ) - c2| = (k : ℤ) := by
  rw [princeGraph_adj_boardPt_iff]
  refine ⟨And.right, fun h ↦ ⟨?_, h⟩⟩
  by_contra hnot
  push Not at hnot
  rcases hnot with ⟨rfl, rfl⟩
  simp only [sub_self, abs_zero, add_zero] at h
  omega

/-- The `(2 * k - 1) × (2 * n)` horizontal strip of `squareBoard (2 * n)` starting at `0`-indexed
row `r0`. -/
def oddStripSet (n k r0 : ℕ) : Finset (squareBoard (2 * n)) :=
  Finset.univ.filter fun u ↦ (r0 : ℤ) + 1 ≤ u.1.1 ∧ u.1.1 ≤ ((r0 + (2 * k - 1) : ℕ) : ℤ)

/-- The `(2 * k) × (2 * n)` horizontal strip of `squareBoard (2 * n)` starting at `0`-indexed row
`r0`. -/
def evenStripSet (n k r0 : ℕ) : Finset (squareBoard (2 * n)) :=
  Finset.univ.filter fun u ↦ (r0 : ℤ) + 1 ≤ u.1.1 ∧ u.1.1 ≤ ((r0 + 2 * k : ℕ) : ℤ)

/-- Definitional unfolding of `oddStripSet`. -/
theorem oddStripSet_def (n k r0 : ℕ) :
    oddStripSet n k r0 =
      Finset.univ.filter fun u ↦ (r0 : ℤ) + 1 ≤ u.1.1 ∧ u.1.1 ≤ ((r0 + (2 * k - 1) : ℕ) : ℤ) := by
  rfl

/-- Definitional unfolding of `evenStripSet`. -/
theorem evenStripSet_def (n k r0 : ℕ) :
    evenStripSet n k r0 =
      Finset.univ.filter fun u ↦ (r0 : ℤ) + 1 ≤ u.1.1 ∧ u.1.1 ≤ ((r0 + 2 * k : ℕ) : ℤ) := by
  rfl

/-- Membership characterization for `oddStripSet`. -/
@[simp, grind =] theorem mem_oddStripSet_iff {n k r0 : ℕ} {u : squareBoard (2 * n)} :
    u ∈ oddStripSet n k r0 ↔ (r0 : ℤ) + 1 ≤ u.1.1 ∧ u.1.1 ≤ ((r0 + (2 * k - 1) : ℕ) : ℤ) := by
  simp [oddStripSet_def]

/-- Membership characterization for `evenStripSet`. -/
@[simp, grind =] theorem mem_evenStripSet_iff {n k r0 : ℕ} {u : squareBoard (2 * n)} :
    u ∈ evenStripSet n k r0 ↔ (r0 : ℤ) + 1 ≤ u.1.1 ∧ u.1.1 ≤ ((r0 + 2 * k : ℕ) : ℤ) := by
  simp [evenStripSet_def]

/-- Membership of `boardPt` in `oddStripSet`. -/
theorem boardPt_mem_oddStripSet_iff {n k r0 r c : ℕ} (hr : r < 2 * n) (hc : c < 2 * n) :
    boardPt (2 * n) r c hr hc ∈ oddStripSet n k r0 ↔ r0 ≤ r ∧ r < r0 + (2 * k - 1) := by
  rw [mem_oddStripSet_iff, boardPt_val]
  omega

/-- Membership of `boardPt` in `evenStripSet`. -/
theorem boardPt_mem_evenStripSet_iff {n k r0 r c : ℕ} (hr : r < 2 * n) (hc : c < 2 * n) :
    boardPt (2 * n) r c hr hc ∈ evenStripSet n k r0 ↔ r0 ≤ r ∧ r < r0 + 2 * k := by
  rw [mem_evenStripSet_iff, boardPt_val]
  omega

/-- Two `oddStripSet` strips with non-overlapping row ranges are disjoint. -/
theorem oddStripSet_disjoint_of_le {n k r1 r2 : ℕ}
    (h : r1 + (2 * k - 1) ≤ r2 ∨ r2 + (2 * k - 1) ≤ r1) :
    Disjoint (oddStripSet n k r1) (oddStripSet n k r2) := by
  rw [Finset.disjoint_left]
  intro u hu1 hu2
  rw [mem_oddStripSet_iff] at hu1 hu2
  omega

/-- Two `evenStripSet` strips with non-overlapping row ranges are disjoint. -/
theorem evenStripSet_disjoint_of_le {n k r1 r2 : ℕ} (h : r1 + 2 * k ≤ r2 ∨ r2 + 2 * k ≤ r1) :
    Disjoint (evenStripSet n k r1) (evenStripSet n k r2) := by
  rw [Finset.disjoint_left]
  intro u hu1 hu2
  rw [mem_evenStripSet_iff] at hu1 hu2
  omega

/-- An `oddStripSet` and an `evenStripSet` with non-overlapping row ranges are disjoint. -/
theorem oddStripSet_disjoint_evenStripSet_of_le {n k r1 r2 : ℕ}
    (h : r1 + (2 * k - 1) ≤ r2 ∨ r2 + 2 * k ≤ r1) :
    Disjoint (oddStripSet n k r1) (evenStripSet n k r2) := by
  rw [Finset.disjoint_left]
  intro u hu1 hu2
  rw [mem_oddStripSet_iff] at hu1
  rw [mem_evenStripSet_iff] at hu2
  omega

/-- General builder converting a duplicate-free list of `0`-indexed coordinates with cyclic
Manhattan distance `k` into a `SimpleGraph.IsCycleFactorOn` witness on `squareBoard N`, together
with its consecutive cycle edges. -/
theorem isCycleFactorOn_squareBoard_of_coords {N k : ℕ} (coords : List (ℕ × ℕ))
    (hne : 0 < coords.length) (hnd : coords.Nodup) (hbounds : ∀ p ∈ coords, p.1 < N ∧ p.2 < N)
    (hadj : ∀ (i : ℕ) (hi : i < coords.length),
      let p := coords[i]
      let q := coords[(i + 1) % coords.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hi))
      (p.1 ≠ q.1 ∨ p.2 ≠ q.2) ∧ |(p.1 : ℤ) - q.1| + |(p.2 : ℤ) - q.2| = (k : ℤ))
    (S : Finset (squareBoard N))
    (hS : ∀ u : squareBoard N, u ∈ S ↔ ((u.1.1 - 1).toNat, (u.1.2 - 1).toNat) ∈ coords) :
    ∃ σ : Equiv.Perm (squareBoard N),
      (princeGraph k (squareBoard N)).IsCycleFactorOn S σ ∧
        ∀ {r1 c1 r2 c2 : ℕ} (h1 : r1 < N) (h2 : c1 < N) (h3 : r2 < N) (h4 : c2 < N),
          (∃ (i : ℕ) (hi : i < coords.length),
            coords[i] = (r1, c1) ∧
              coords[(i + 1) % coords.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hi)) = (r2, c2)) →
          SimpleGraph.HasCycleEdge σ (boardPt N r1 c1 h1 h2) (boardPt N r2 c2 h3 h4) := by
  let pts : List (squareBoard N) :=
    coords.pmap (fun p hp ↦ boardPt N p.1 p.2 (hbounds p hp).1 (hbounds p hp).2) (fun _ h ↦ h)
  have hlen : pts.length = coords.length := List.length_pmap
  have hpts_nd : pts.Nodup := hnd.pmap fun p hp q hq heq ↦ by
    obtain ⟨h1, h2⟩ := (boardPt_eq_iff _ _ _ _).mp heq
    exact Prod.ext h1 h2
  have hpts_fin : pts.toFinset = S := by
    ext u
    rw [List.mem_toFinset, hS]
    simp only [pts, List.mem_pmap]
    constructor
    · rintro ⟨p, hp, rfl⟩
      simpa [boardPt_val] using hp
    · intro hu
      have huB := mem_squareBoard_iff.mp u.2
      refine ⟨((u.1.1 - 1).toNat, (u.1.2 - 1).toNat), hu, ?_⟩
      ext <;> dsimp [boardPt] <;> omega
  have hpts_adj : ∀ (i : ℕ) (hi : i < pts.length),
      (princeGraph k (squareBoard N)).Adj pts[i]
        (pts[(i + 1) % pts.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hi))) := by
    intro i hi
    have hi' : i < coords.length := hlen ▸ hi
    have hmod : (i + 1) % pts.length = (i + 1) % coords.length := by rw [hlen]
    have hget1 : pts[i] =
        boardPt N coords[i].1 coords[i].2
          (hbounds _ (List.getElem_mem hi')).1 (hbounds _ (List.getElem_mem hi')).2 := by
      simp [pts]
    have hmod_lt : (i + 1) % coords.length < coords.length :=
      Nat.mod_lt _ (Nat.zero_lt_of_lt hi')
    have hget2 : pts[(i + 1) % pts.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hi)) =
        boardPt N (coords[(i + 1) % coords.length]'hmod_lt).1
          (coords[(i + 1) % coords.length]'hmod_lt).2
          (hbounds _ (List.getElem_mem hmod_lt)).1 (hbounds _ (List.getElem_mem hmod_lt)).2 := by
      simp only [pts, List.getElem_pmap, hmod]
    rw [hget1, hget2, princeGraph_adj_boardPt_iff]
    exact hadj i hi'
  have hcf := SimpleGraph.isCycleFactorOn_formPerm_of_list hpts_nd hpts_adj
  rw [hpts_fin] at hcf
  refine ⟨pts.formPerm, hcf, ?_⟩
  rintro r1 c1 r2 c2 h1 h2 h3 h4 ⟨i, hi, hp, hq⟩
  have hip : i < pts.length := hlen ▸ hi
  have hmod_lt : (i + 1) % coords.length < coords.length := Nat.mod_lt _ hne
  have hmod : (i + 1) % pts.length = (i + 1) % coords.length := by rw [hlen]
  have hget1 : pts[i]'hip = boardPt N r1 c1 h1 h2 := by
    simp only [pts, List.getElem_pmap, boardPt_eq_iff]
    exact ⟨congrArg Prod.fst hp, congrArg Prod.snd hp⟩
  have hget2 : pts[(i + 1) % pts.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hip)) =
      boardPt N r2 c2 h3 h4 := by
    simp only [pts, List.getElem_pmap, boardPt_eq_iff]
    exact ⟨by simpa [hmod] using congrArg Prod.fst hq,
      by simpa [hmod] using congrArg Prod.snd hq⟩
  have hfp := List.formPerm_apply_getElem pts hpts_nd i hip
  rw [hget1, hget2] at hfp
  exact SimpleGraph.hasCycleEdge_iff.mpr (Or.inl hfp)

/-- Inductive chain-merging helper: given `m ≥ 1` pairwise disjoint cycle factors `(S i, σ i)`
and consecutive bridge 4-cycles `(uL i, vL i, uR i, vR i)` whose incoming and outgoing bridge
edges on each intermediate block `S i` are distinct, produces a cycle factor on
`(Finset.range m).biUnion S` preserving all non-bridge edges. -/
theorem exists_isCycleFactorOn_biUnion_chain {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (m : ℕ) (hm : 1 ≤ m) (S : ℕ → Finset V) (σ : ℕ → Equiv.Perm V)
    (uL vL uR vR : ℕ → V)
    (hfactor : ∀ i < m, G.IsCycleFactorOn (S i) (σ i))
    (hdisj : ∀ i j, i < m → j < m → i ≠ j → Disjoint (S i) (S j))
    (huL : ∀ i, i + 1 < m → uL i ∈ S i)
    (heL : ∀ i, i + 1 < m → SimpleGraph.HasCycleEdge (σ i) (uL i) (vL i))
    (huR : ∀ i, i + 1 < m → uR i ∈ S (i + 1))
    (heR : ∀ i, i + 1 < m → SimpleGraph.HasCycleEdge (σ (i + 1)) (uR i) (vR i))
    (hadj1 : ∀ i, i + 1 < m → G.Adj (uL i) (uR i))
    (hadj2 : ∀ i, i + 1 < m → G.Adj (vL i) (vR i))
    (hsep : ∀ i, i + 2 < m → s(uR i, vR i) ≠ s(uL (i + 1), vL (i + 1))) :
    ∃ τ : Equiv.Perm V,
      G.IsCycleFactorOn ((Finset.range m).biUnion S) τ ∧
        ∀ i < m, ∀ a b : V, a ∈ S i → b ∈ S i → SimpleGraph.HasCycleEdge (σ i) a b →
          (0 < i → s(a, b) ≠ s(uR (i - 1), vR (i - 1))) →
          (i + 1 < m → s(a, b) ≠ s(uL i, vL i)) →
          SimpleGraph.HasCycleEdge τ a b := by
  obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' hm
  clear hm
  induction m' with
  | zero =>
    refine ⟨σ 0, ?_, fun i hi a b _ _ hab _ h2 ↦ ?_⟩
    · simpa using hfactor 0 (by omega)
    · have hi0 : i = 0 := by omega
      subst hi0
      exact hab
  | succ m' ih =>
    have hm1 : 1 ≤ m' + 1 := by omega
    obtain ⟨τ1, hτ1, hpres1⟩ := ih
      (fun i hi ↦ hfactor i (by omega))
      (fun i j hi hj hne ↦ hdisj i j (by omega) (by omega) hne)
      (fun i hi ↦ huL i (by omega))
      (fun i hi ↦ heL i (by omega))
      (fun i hi ↦ huR i (by omega))
      (fun i hi ↦ heR i (by omega))
      (fun i hi ↦ hadj1 i (by omega))
      (fun i hi ↦ hadj2 i (by omega))
      (fun i hi ↦ hsep i (by omega))
    have huL_mem : uL m' ∈ (Finset.range (m' + 1)).biUnion S :=
      Finset.mem_biUnion.mpr ⟨m', Finset.mem_range.mpr (by omega), huL m' (by omega)⟩
    have hvL_mem : vL m' ∈ S m' :=
      (hfactor m' (by omega)).mem_of_hasCycleEdge_left (huL m' (by omega)) (heL m' (by omega))
    have hedgeL_τ1 : SimpleGraph.HasCycleEdge τ1 (uL m') (vL m') := by
      refine hpres1 m' (by omega) (uL m') (vL m') (huL m' (by omega)) hvL_mem
        (heL m' (by omega)) (fun hpos ↦ ?_) (fun hlt ↦ by omega)
      have hne := hsep (m' - 1) (by omega)
      rw [show m' - 1 + 1 = m' by omega] at hne
      exact hne.symm
    have hdisj_union : Disjoint ((Finset.range (m' + 1)).biUnion S) (S (m' + 1)) := by
      rw [Finset.disjoint_biUnion_left]
      intro i hi
      rw [Finset.mem_range] at hi
      exact hdisj i (m' + 1) (by omega) (by omega) (by omega)
    obtain ⟨τ, hτ, _, _, hleft, hright⟩ :=
      SimpleGraph.exists_isCycleFactorOn_union_of_fourCycle
        (uL m') (vL m') (uR m') (vR m')
        hτ1 (hfactor (m' + 1) (by omega)) hdisj_union
        huL_mem hedgeL_τ1 (huR m' (by omega)) (heR m' (by omega))
        (hadj1 m' (by omega)) (hadj2 m' (by omega))
    have hrange : (Finset.range (m' + 1 + 1)).biUnion S =
        (Finset.range (m' + 1)).biUnion S ∪ S (m' + 1) := by
      rw [Finset.range_add_one, Finset.biUnion_insert, Finset.union_comm]
    rw [hrange]
    refine ⟨τ, hτ, fun i hi a b ha hb hab hprev hnext ↦ ?_⟩
    rcases (by omega : i = m' + 1 ∨ i ≤ m') with rfl | hi_le
    · exact hright ha hb hab (by simpa using hprev (by omega))
    · have haU : a ∈ (Finset.range (m' + 1)).biUnion S :=
        Finset.mem_biUnion.mpr ⟨i, Finset.mem_range.mpr (by omega), ha⟩
      have hbU : b ∈ (Finset.range (m' + 1)).biUnion S :=
        Finset.mem_biUnion.mpr ⟨i, Finset.mem_range.mpr (by omega), hb⟩
      have hab1 : SimpleGraph.HasCycleEdge τ1 a b :=
        hpres1 i (by omega) a b ha hb hab hprev (fun hlt ↦ hnext (by omega))
      have hne_uL : s(a, b) ≠ s(uL m', vL m') := by
        rcases (by omega : i = m' ∨ i < m') with rfl | hi_lt
        · exact hnext (by omega)
        · intro heq
          have ha_in : a ∈ s(uL m', vL m') := by rw [← heq]; simp
          rw [Sym2.mem_iff] at ha_in
          have haSm : a ∈ S m' := by
            rcases ha_in with rfl | rfl
            · exact huL m' (by omega)
            · exact hvL_mem
          exact Finset.disjoint_left.mp (hdisj i m' (by omega) (by omega) (by omega)) ha haSm
      exact hleft haU hbU hab1 hne_uL

/-- Sufficient coordinate condition for two unordered `boardPt` edges to be distinct. -/
theorem sym2_boardPt_ne {N r1 c1 r2 c2 r3 c3 r4 c4 : ℕ}
    {h1 : r1 < N} {h2 : c1 < N} {h3 : r2 < N} {h4 : c2 < N}
    {h5 : r3 < N} {h6 : c3 < N} {h7 : r4 < N} {h8 : c4 < N}
    (h : ((r1 ≠ r3 ∨ c1 ≠ c3) ∨ (r2 ≠ r4 ∨ c2 ≠ c4)) ∧
      ((r1 ≠ r4 ∨ c1 ≠ c4) ∨ (r2 ≠ r3 ∨ c2 ≠ c3))) :
    s(boardPt N r1 c1 h1 h2, boardPt N r2 c2 h3 h4) ≠
      s(boardPt N r3 c3 h5 h6, boardPt N r4 c4 h7 h8) := by
  rw [ne_eq, Sym2.eq_iff]
  rintro (⟨ha, hb⟩ | ⟨ha, hb⟩) <;> rw [boardPt_eq_iff] at ha hb <;> omega

/-- Natural-number Manhattan-distance criterion for adjacency in `princeGraph k`. -/
theorem princeGraph_adj_boardPt_nat {N k r1 c1 r2 c2 : ℕ} (hk : 0 < k)
    (h1 : r1 < N) (h2 : c1 < N) (h3 : r2 < N) (h4 : c2 < N)
    (hdist : (if r2 ≤ r1 then r1 - r2 else r2 - r1) +
      (if c2 ≤ c1 then c1 - c2 else c2 - c1) = k) :
    (princeGraph k (squareBoard N)).Adj (boardPt N r1 c1 h1 h2) (boardPt N r2 c2 h3 h4) := by
  rw [princeGraph_adj_boardPt_of_pos hk]
  rcases le_or_gt r2 r1 with hr | hr <;> rcases le_or_gt c2 c1 with hc | hc <;>
    simp only [hr, hc, not_le_of_gt, ↓reduceIte] at hdist
  · rw [abs_of_nonneg (by omega), abs_of_nonneg (by omega)]; omega
  · rw [abs_of_nonneg (by omega), abs_of_neg (by omega)]; omega
  · rw [abs_of_neg (by omega), abs_of_nonneg (by omega)]; omega
  · rw [abs_of_neg (by omega), abs_of_neg (by omega)]; omega

/-- Transport `HasCycleEdge` across equal `boardPt` coordinates with distinct bound proofs. -/
theorem hasCycleEdge_boardPt_of_eq {N : ℕ} {σ : Equiv.Perm (squareBoard N)}
    {r1 c1 r2 c2 r1' c1' r2' c2' : ℕ}
    {h1 : r1 < N} {h2 : c1 < N} {h3 : r2 < N} {h4 : c2 < N}
    {h1' : r1' < N} {h2' : c1' < N} {h3' : r2' < N} {h4' : c2' < N}
    (he : SimpleGraph.HasCycleEdge σ (boardPt N r1 c1 h1 h2) (boardPt N r2 c2 h3 h4))
    (hr1 : r1 = r1') (hc1 : c1 = c1') (hr2 : r2 = r2') (hc2 : c2 = c2') :
    SimpleGraph.HasCycleEdge σ (boardPt N r1' c1' h1' h2') (boardPt N r2' c2' h3' h4') := by
  have hA : boardPt N r1 c1 h1 h2 = boardPt N r1' c1' h1' h2' :=
    (boardPt_eq_iff _ _ _ _).mpr ⟨hr1, hc1⟩
  have hB : boardPt N r2 c2 h3 h4 = boardPt N r2' c2' h3' h4' :=
    (boardPt_eq_iff _ _ _ _).mpr ⟨hr2, hc2⟩
  rwa [← hA, ← hB]

/-- Rewrite integer absolute coordinate differences using natural-number `if`-branches. -/
theorem pair_dist_iff (a b c d k : ℕ) :
    ((a ≠ c ∨ b ≠ d) ∧ |(a : ℤ) - c| + |(b : ℤ) - d| = (k : ℤ)) ↔
      ((a ≠ c ∨ b ≠ d) ∧
        (if c ≤ a then a - c else c - a) + (if d ≤ b then b - d else d - b) = k) := by
  rcases le_or_gt c a with h1 | h1 <;> rcases le_or_gt d b with h2 | h2 <;>
    simp only [h1, h2, not_le_of_gt, ↓reduceIte]
  · rw [abs_of_nonneg (by omega), abs_of_nonneg (by omega)]; omega
  · rw [abs_of_nonneg (by omega), abs_of_neg (by omega)]; omega
  · rw [abs_of_neg (by omega), abs_of_nonneg (by omega)]; omega
  · rw [abs_of_neg (by omega), abs_of_neg (by omega)]; omega

end BoardHelpers

/-! ### Horizontal `(2 * k - 1) × (2 * n)` strip cycle factor -/

section OddStripFactor

private def oddBlockPt (k r0 blk idx : ℕ) : ℕ × ℕ :=
  if idx < 2 * (k - 1) then
    let t := idx / 2
    (if idx % 2 = 0 then r0 + t else r0 + t + k, 2 * blk + t % 2)
  else if idx = 2 * (k - 1) then
    (r0 + k - 1, 2 * blk)
  else if idx < 4 * k - 3 then
    let idx' := idx - (2 * k - 1)
    let t := idx' / 2
    (if idx' % 2 = 0 then r0 + t else r0 + t + k, 2 * blk + (1 - t % 2))
  else
    (r0 + k - 1, 2 * blk + 1)

private def oddBlockCoords (k r0 blk : ℕ) : List (ℕ × ℕ) :=
  List.ofFn fun i : Fin (2 * (2 * k - 1)) ↦ oddBlockPt k r0 blk i.val

private lemma oddBlockPt_branch1 {k r0 blk idx : ℕ} (h : idx < 2 * (k - 1)) :
    oddBlockPt k r0 blk idx =
      (if idx % 2 = 0 then r0 + idx / 2 else r0 + idx / 2 + k, 2 * blk + (idx / 2) % 2) := by
  dsimp only [oddBlockPt]; simp only [h, ↓reduceIte]

private lemma oddBlockPt_branch2 {k r0 blk : ℕ} :
    oddBlockPt k r0 blk (2 * (k - 1)) = (r0 + k - 1, 2 * blk) := by
  dsimp only [oddBlockPt]; simp only [lt_irrefl, ↓reduceIte]

private lemma oddBlockPt_branch3 {k r0 blk idx : ℕ} (h1 : 2 * (k - 1) < idx)
    (h2 : idx < 4 * k - 3) :
    oddBlockPt k r0 blk idx =
      (if (idx - (2 * k - 1)) % 2 = 0 then r0 + (idx - (2 * k - 1)) / 2
        else r0 + (idx - (2 * k - 1)) / 2 + k,
        2 * blk + (1 - ((idx - (2 * k - 1)) / 2) % 2)) := by
  dsimp only [oddBlockPt]
  simp only [show ¬ idx < 2 * (k - 1) by omega, show idx ≠ 2 * (k - 1) by omega, h2, ↓reduceIte]

private lemma oddBlockPt_branch4 {k r0 blk : ℕ} (hk : 3 ≤ k) :
    oddBlockPt k r0 blk (4 * k - 3) = (r0 + k - 1, 2 * blk + 1) := by
  dsimp only [oddBlockPt]
  simp only [show ¬ 4 * k - 3 < 2 * (k - 1) by omega,
    show (4 * k - 3) ≠ 2 * (k - 1) by omega, lt_irrefl, ↓reduceIte]

private lemma oddBlockPt_bounds {k r0 blk idx : ℕ} (hk : 3 ≤ k) (hidx : idx < 2 * (2 * k - 1)) :
    r0 ≤ (oddBlockPt k r0 blk idx).1 ∧ (oddBlockPt k r0 blk idx).1 < r0 + (2 * k - 1) ∧
      ((oddBlockPt k r0 blk idx).2 = 2 * blk ∨ (oddBlockPt k r0 blk idx).2 = 2 * blk + 1) := by
  dsimp only [oddBlockPt]
  split_ifs <;> omega

private lemma oddBlockPt_injOn {k r0 blk i j : ℕ} (hk : 3 ≤ k) (hi : i < 2 * (2 * k - 1))
    (hj : j < 2 * (2 * k - 1)) (heq : oddBlockPt k r0 blk i = oddBlockPt k r0 blk j) :
    i = j := by
  dsimp only [oddBlockPt] at heq
  split_ifs at heq <;> simp only [Prod.ext_iff] at heq <;> omega

private lemma oddBlockCoords_nodup {k r0 blk : ℕ} (hk : 3 ≤ k) :
    (oddBlockCoords k r0 blk).Nodup :=
  List.nodup_ofFn.mpr fun i j heq ↦ Fin.ext (oddBlockPt_injOn hk i.isLt j.isLt heq)

private lemma oddBlockCoords_mem_iff {k r0 blk r c : ℕ} (hk : 3 ≤ k) :
    (r, c) ∈ oddBlockCoords k r0 blk ↔
      r0 ≤ r ∧ r < r0 + (2 * k - 1) ∧ (c = 2 * blk ∨ c = 2 * blk + 1) := by
  rw [oddBlockCoords, List.mem_ofFn]
  constructor
  · rintro ⟨⟨idx, hidx⟩, h⟩
    have hb := oddBlockPt_bounds (r0 := r0) (blk := blk) hk hidx
    rw [h] at hb
    exact hb
  · rintro ⟨hr1, hr2, hc⟩
    by_cases hmid : r = r0 + k - 1
    · subst hmid
      rcases hc with rfl | rfl
      · exact ⟨⟨2 * (k - 1), by omega⟩, oddBlockPt_branch2⟩
      · exact ⟨⟨4 * k - 3, by omega⟩, oddBlockPt_branch4 hk⟩
    · by_cases htop : r < r0 + k - 1
      · let t := r - r0
        have ht : t < k - 1 := by omega
        by_cases hpar : c = 2 * blk + t % 2
        · refine ⟨⟨2 * t, by omega⟩, ?_⟩
          dsimp only; rw [oddBlockPt_branch1 (by omega)]
          simp only [show (2 * t) % 2 = 0 by omega, show (2 * t) / 2 = t by omega, ↓reduceIte]
          exact Prod.ext (by omega) (by omega)
        · refine ⟨⟨(2 * k - 1) + 2 * t, by omega⟩, ?_⟩
          dsimp only; rw [oddBlockPt_branch3 (by omega) (by omega)]
          simp only [show (2 * k - 1) + 2 * t - (2 * k - 1) = 2 * t by omega,
            show (2 * t) % 2 = 0 by omega, show (2 * t) / 2 = t by omega, ↓reduceIte]
          exact Prod.ext (by omega) (by omega)
      · let t := r - (r0 + k)
        have ht : t < k - 1 := by omega
        by_cases hpar : c = 2 * blk + t % 2
        · refine ⟨⟨2 * t + 1, by omega⟩, ?_⟩
          dsimp only; rw [oddBlockPt_branch1 (by omega)]
          simp only [show (2 * t + 1) % 2 = 1 by omega, show (2 * t + 1) / 2 = t by omega,
            one_ne_zero, ↓reduceIte]
          exact Prod.ext (by omega) (by omega)
        · refine ⟨⟨(2 * k - 1) + 2 * t + 1, by omega⟩, ?_⟩
          dsimp only; rw [oddBlockPt_branch3 (by omega) (by omega)]
          simp only [show (2 * k - 1) + 2 * t + 1 - (2 * k - 1) = 2 * t + 1 by omega,
            show (2 * t + 1) % 2 = 1 by omega, show (2 * t + 1) / 2 = t by omega,
            one_ne_zero, ↓reduceIte]
          exact Prod.ext (by omega) (by omega)

private lemma oddBlockPt_adj {k r0 blk i : ℕ} (hk : 3 ≤ k) (hk_odd : Odd k)
    (hi : i < 2 * (2 * k - 1)) :
    let p := oddBlockPt k r0 blk i
    let q := oddBlockPt k r0 blk ((i + 1) % (2 * (2 * k - 1)))
    (p.1 ≠ q.1 ∨ p.2 ≠ q.2) ∧ |(p.1 : ℤ) - q.1| + |(p.2 : ℤ) - q.2| = (k : ℤ) := by
  have hk2 : (k - 2) % 2 = 1 := by obtain ⟨m, rfl⟩ := hk_odd; omega
  have hmod : ∀ j : ℕ, j + 1 < 2 * (2 * k - 1) → (j + 1) % (2 * (2 * k - 1)) = j + 1 :=
    fun j hj ↦ Nat.mod_eq_of_lt hj
  dsimp only
  by_cases h1 : i + 1 < 2 * (k - 1)
  · rw [hmod i (by omega), oddBlockPt_branch1 (by omega), oddBlockPt_branch1 h1]
    rcases Nat.even_or_odd' i with ⟨t, rfl | rfl⟩
    · simp only [show (2 * t) % 2 = 0 by omega, show (2 * t + 1) % 2 = 1 by omega,
        show (2 * t) / 2 = t by omega, show (2 * t + 1) / 2 = t by omega, ↓reduceIte,
        one_ne_zero, pair_dist_iff]
      split_ifs <;> omega
    · simp only [show (2 * t + 1) % 2 = 1 by omega, show (2 * t + 1 + 1) % 2 = 0 by omega,
        show (2 * t + 1) / 2 = t by omega, show (2 * t + 1 + 1) / 2 = t + 1 by omega,
        ↓reduceIte, one_ne_zero, pair_dist_iff]
      split_ifs <;> omega
  · by_cases h2 : i + 1 = 2 * (k - 1)
    · have hi_eq : i = 2 * k - 3 := by omega
      rw [hmod i (by omega), hi_eq, show 2 * k - 3 + 1 = 2 * (k - 1) by omega,
        oddBlockPt_branch1 (by omega), oddBlockPt_branch2]
      simp only [show (2 * k - 3) % 2 = 1 by omega, show (2 * k - 3) / 2 = k - 2 by omega,
        hk2, one_ne_zero, ↓reduceIte, pair_dist_iff]
      split_ifs <;> omega
    · by_cases h3 : i = 2 * (k - 1)
      · rw [hmod i (by omega), h3, oddBlockPt_branch2,
          oddBlockPt_branch3 (by omega) (by omega)]
        simp only [show 2 * (k - 1) + 1 - (2 * k - 1) = 0 by omega, Nat.zero_mod,
          Nat.zero_div, ↓reduceIte, Nat.add_zero, Nat.sub_zero, pair_dist_iff]
        split_ifs <;> omega
      · by_cases h4 : i + 1 < 4 * k - 3
        · rw [hmod i (by omega), oddBlockPt_branch3 (by omega) (by omega),
            oddBlockPt_branch3 (by omega) h4]
          set j := i - (2 * k - 1)
          have hj_eq : i + 1 - (2 * k - 1) = j + 1 := by omega
          rw [hj_eq]
          rcases Nat.even_or_odd' j with ⟨t, hjt | hjt⟩ <;> rw [hjt]
          · simp only [show (2 * t) % 2 = 0 by omega, show (2 * t + 1) % 2 = 1 by omega,
              show (2 * t) / 2 = t by omega, show (2 * t + 1) / 2 = t by omega, ↓reduceIte,
              one_ne_zero, pair_dist_iff]
            split_ifs <;> omega
          · simp only [show (2 * t + 1) % 2 = 1 by omega, show (2 * t + 1 + 1) % 2 = 0 by omega,
              show (2 * t + 1) / 2 = t by omega, show (2 * t + 1 + 1) / 2 = t + 1 by omega,
              ↓reduceIte, one_ne_zero, pair_dist_iff]
            split_ifs <;> omega
        · by_cases h5 : i + 1 = 4 * k - 3
          · have hi_eq : i = 4 * k - 4 := by omega
            rw [hmod i (by omega), hi_eq, show 4 * k - 4 + 1 = 4 * k - 3 by omega,
              oddBlockPt_branch3 (by omega) (by omega), oddBlockPt_branch4 hk]
            simp only [show 4 * k - 4 - (2 * k - 1) = 2 * k - 3 by omega,
              show (2 * k - 3) % 2 = 1 by omega, show (2 * k - 3) / 2 = k - 2 by omega,
              hk2, one_ne_zero, ↓reduceIte, Nat.sub_self, pair_dist_iff]
            split_ifs <;> omega
          · have hi_last : i = 4 * k - 3 := by omega
            have hwrap : (4 * k - 3 + 1) % (2 * (2 * k - 1)) = 0 := by
              rw [show 4 * k - 3 + 1 = 2 * (2 * k - 1) by omega, Nat.mod_self]
            rw [hi_last, hwrap, oddBlockPt_branch4 hk, oddBlockPt_branch1 (by omega)]
            simp only [Nat.zero_mod, Nat.zero_div, ↓reduceIte, Nat.add_zero, pair_dist_iff]
            split_ifs <;> omega

private def oddBlockSet (n k r0 blk : ℕ) : Finset (squareBoard (2 * n)) :=
  (oddStripSet n k r0).filter fun u ↦
    u.1.2 = ((2 * blk : ℕ) : ℤ) + 1 ∨ u.1.2 = ((2 * blk + 1 : ℕ) : ℤ) + 1

private lemma mem_oddBlockSet_iff {n k r0 blk : ℕ} {u : squareBoard (2 * n)} :
    u ∈ oddBlockSet n k r0 blk ↔
      ((r0 : ℤ) + 1 ≤ u.1.1 ∧ u.1.1 ≤ ((r0 + (2 * k - 1) : ℕ) : ℤ)) ∧
        (u.1.2 = ((2 * blk : ℕ) : ℤ) + 1 ∨ u.1.2 = ((2 * blk + 1 : ℕ) : ℤ) + 1) := by
  simp [oddBlockSet, mem_oddStripSet_iff]

private lemma boardPt_mem_oddBlockSet {n k r0 blk r c : ℕ}
    (hr1 : r0 ≤ r) (hr2 : r < r0 + (2 * k - 1)) (hc : c = 2 * blk ∨ c = 2 * blk + 1)
    (hrb : r < 2 * n) (hcb : c < 2 * n) :
    boardPt (2 * n) r c hrb hcb ∈ oddBlockSet n k r0 blk := by
  rw [mem_oddBlockSet_iff, boardPt_val]
  refine ⟨⟨by omega, by omega⟩, ?_⟩
  rcases hc with rfl | rfl <;> [exact Or.inl rfl; exact Or.inr rfl]

private lemma oddBlockSet_disjoint {n k r0 b1 b2 : ℕ} (hne : b1 ≠ b2) :
    Disjoint (oddBlockSet n k r0 b1) (oddBlockSet n k r0 b2) := by
  rw [Finset.disjoint_left]
  intro u hu1 hu2
  rw [mem_oddBlockSet_iff] at hu1 hu2
  omega

private lemma biUnion_oddBlockSet {n k r0 : ℕ} :
    (Finset.range n).biUnion (oddBlockSet n k r0) = oddStripSet n k r0 := by
  ext u
  rw [Finset.mem_biUnion, mem_oddStripSet_iff]
  constructor
  · rintro ⟨blk, _, hu⟩
    exact (mem_oddBlockSet_iff.mp hu).1
  · intro hu
    have huB := mem_squareBoard_iff.mp u.2
    let c := (u.1.2 - 1).toNat
    refine ⟨c / 2, Finset.mem_range.mpr (by omega), mem_oddBlockSet_iff.mpr ⟨hu, ?_⟩⟩
    omega

private lemma exists_oddBlockFactor {n k r0 blk : ℕ} (hk : 3 ≤ k) (hk_odd : Odd k)
    (hblk : blk < n) (hr : r0 + (2 * k - 1) ≤ 2 * n) :
    ∃ σ : Equiv.Perm (squareBoard (2 * n)),
      (princeGraph k (squareBoard (2 * n))).IsCycleFactorOn (oddBlockSet n k r0 blk) σ ∧
        SimpleGraph.HasCycleEdge σ
          (boardPt (2 * n) r0 (2 * blk) (by omega) (by omega))
          (boardPt (2 * n) (r0 + k) (2 * blk) (by omega) (by omega)) ∧
        SimpleGraph.HasCycleEdge σ
          (boardPt (2 * n) (r0 + k - 3) (2 * blk + 1) (by omega) (by omega))
          (boardPt (2 * n) (r0 + 2 * k - 3) (2 * blk + 1) (by omega) (by omega)) ∧
        SimpleGraph.HasCycleEdge σ
          (boardPt (2 * n) (r0 + k - 1) (2 * blk + 1) (by omega) (by omega))
          (boardPt (2 * n) r0 (2 * blk) (by omega) (by omega)) ∧
        SimpleGraph.HasCycleEdge σ
          (boardPt (2 * n) (r0 + 2 * k - 2) (2 * blk + 1) (by omega) (by omega))
          (boardPt (2 * n) (r0 + k - 1) (2 * blk) (by omega) (by omega)) := by
  have hk_odd_3 : (k - 3) % 2 = 0 := by obtain ⟨m, rfl⟩ := hk_odd; omega
  have hk_odd_2 : (k - 2) % 2 = 1 := by obtain ⟨m, rfl⟩ := hk_odd; omega
  let L := oddBlockCoords k r0 blk
  have hlen : L.length = 2 * (2 * k - 1) := List.length_ofFn
  have hbounds : ∀ p ∈ L, p.1 < 2 * n ∧ p.2 < 2 * n := fun p hp ↦ by
    have hm := (oddBlockCoords_mem_iff (blk := blk) hk).mp hp; omega
  have hadj : ∀ (i : ℕ) (hi : i < L.length),
      let p := L[i]
      let q := L[(i + 1) % L.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hi))
      (p.1 ≠ q.1 ∨ p.2 ≠ q.2) ∧ |(p.1 : ℤ) - q.1| + |(p.2 : ℤ) - q.2| = (k : ℤ) := by
    intro i hi
    have hi' : i < 2 * (2 * k - 1) := hlen ▸ hi
    simp only [L, oddBlockCoords, List.length_ofFn, List.getElem_ofFn]
    exact oddBlockPt_adj hk hk_odd hi'
  have hS : ∀ u : squareBoard (2 * n),
      u ∈ oddBlockSet n k r0 blk ↔ ((u.1.1 - 1).toNat, (u.1.2 - 1).toNat) ∈ L := by
    intro u; rw [mem_oddBlockSet_iff, oddBlockCoords_mem_iff hk]
    have huB := mem_squareBoard_iff.mp u.2; omega
  obtain ⟨σ, hσ, hedge⟩ := isCycleFactorOn_squareBoard_of_coords L (by omega)
    (oddBlockCoords_nodup hk) hbounds hadj (oddBlockSet n k r0 blk) hS
  have hget : ∀ (j : ℕ) (hj : j < L.length), L[j]'hj = oddBlockPt k r0 blk j := fun j hj ↦ by
    simp only [L, oddBlockCoords, List.getElem_ofFn]
  have hmod : ∀ (j : ℕ) (hj : j + 1 < 2 * (2 * k - 1)), (j + 1) % L.length = j + 1 :=
    fun j hj ↦ by rw [hlen]; exact Nat.mod_eq_of_lt hj
  refine ⟨σ, hσ, ?_, ?_, ?_, ?_⟩
  · refine hedge _ _ _ _ ⟨0, by omega, ?_, ?_⟩
    · rw [hget 0 (by omega), oddBlockPt_branch1 (by omega)]
      simp only [Nat.zero_mod, Nat.zero_div, ↓reduceIte, Nat.add_zero]
    · rw [hget _ (Nat.mod_lt _ (by omega)), hmod 0 (by omega), oddBlockPt_branch1 (by omega)]
      simp only [show (0 + 1) % 2 = 1 by omega, show (0 + 1) / 2 = 0 by omega,
        Nat.zero_mod, one_ne_zero, ↓reduceIte, Nat.add_zero]
  · refine hedge _ _ _ _ ⟨4 * k - 7, by omega, ?_, ?_⟩
    · rw [hget (4 * k - 7) (by omega), oddBlockPt_branch3 (by omega) (by omega)]
      simp only [show 4 * k - 7 - (2 * k - 1) = 2 * (k - 3) by omega,
        show (2 * (k - 3)) % 2 = 0 by omega, show (2 * (k - 3)) / 2 = k - 3 by omega,
        hk_odd_3, Nat.sub_zero, ↓reduceIte]
      exact Prod.ext (by omega) rfl
    · rw [hget _ (Nat.mod_lt _ (by omega)), hmod (4 * k - 7) (by omega),
        oddBlockPt_branch3 (by omega) (by omega)]
      simp only [show 4 * k - 7 + 1 - (2 * k - 1) = 2 * (k - 3) + 1 by omega,
        show (2 * (k - 3) + 1) % 2 = 1 by omega, show (2 * (k - 3) + 1) / 2 = k - 3 by omega,
        hk_odd_3, one_ne_zero, Nat.sub_zero, ↓reduceIte]
      exact Prod.ext (by omega) rfl
  · refine hedge _ _ _ _ ⟨4 * k - 3, by omega, ?_, ?_⟩
    · rw [hget (4 * k - 3) (by omega), oddBlockPt_branch4 hk]
    · rw [hget _ (Nat.mod_lt _ (by omega)),
        show (4 * k - 3 + 1) % L.length = 0 by
          rw [hlen, show 4 * k - 3 + 1 = 2 * (2 * k - 1) by omega, Nat.mod_self],
        oddBlockPt_branch1 (by omega)]
      simp only [Nat.zero_mod, Nat.zero_div, ↓reduceIte, Nat.add_zero]
  · refine hedge _ _ _ _ ⟨2 * k - 3, by omega, ?_, ?_⟩
    · rw [hget (2 * k - 3) (by omega), oddBlockPt_branch1 (by omega)]
      simp only [show (2 * k - 3) % 2 = 1 by omega, show (2 * k - 3) / 2 = k - 2 by omega,
        hk_odd_2, one_ne_zero, ↓reduceIte]
      exact Prod.ext (by omega) rfl
    · rw [hget _ (Nat.mod_lt _ (by omega)), hmod (2 * k - 3) (by omega),
        show 2 * k - 3 + 1 = 2 * (k - 1) by omega, oddBlockPt_branch2]

/-- Existence of a cycle factor on the `(2 * k - 1) × (2 * n)` horizontal strip `oddStripSet` for
every odd `k ≥ 3`, `3 ≤ n`, and `r0 + (2 * k - 1) ≤ 2 * n`, preserving the three boundary edges
required for vertical strip stacking. -/
theorem exists_oddStripFactor {n k r0 : ℕ} (hk3 : 3 ≤ k) (hk_odd : Odd k) (hn : 3 ≤ n)
    (hr : r0 + (2 * k - 1) ≤ 2 * n) :
    ∃ σ : Equiv.Perm (squareBoard (2 * n)),
      (princeGraph k (squareBoard (2 * n))).IsCycleFactorOn (oddStripSet n k r0) σ ∧
        SimpleGraph.HasCycleEdge σ
          (boardPt (2 * n) (r0 + k - 1) 5 (by omega) (by omega))
          (boardPt (2 * n) r0 4 (by omega) (by omega)) ∧
        SimpleGraph.HasCycleEdge σ
          (boardPt (2 * n) (r0 + 2 * k - 2) 5 (by omega) (by omega))
          (boardPt (2 * n) (r0 + k - 1) 4 (by omega) (by omega)) ∧
        SimpleGraph.HasCycleEdge σ
          (boardPt (2 * n) (r0 + 2 * k - 2) 3 (by omega) (by omega))
          (boardPt (2 * n) (r0 + k - 1) 2 (by omega) (by omega)) := by
  classical
  let G := princeGraph k (squareBoard (2 * n))
  let S : ℕ → Finset (squareBoard (2 * n)) := oddBlockSet n k r0
  have hblk_ex : ∀ blk : ℕ, ∃ σ : Equiv.Perm (squareBoard (2 * n)),
      ∀ (hblk : blk < n),
        G.IsCycleFactorOn (S blk) σ ∧
        SimpleGraph.HasCycleEdge σ
          (boardPt (2 * n) r0 (2 * blk) (by omega) (by omega))
          (boardPt (2 * n) (r0 + k) (2 * blk) (by omega) (by omega)) ∧
        SimpleGraph.HasCycleEdge σ
          (boardPt (2 * n) (r0 + k - 3) (2 * blk + 1) (by omega) (by omega))
          (boardPt (2 * n) (r0 + 2 * k - 3) (2 * blk + 1) (by omega) (by omega)) ∧
        SimpleGraph.HasCycleEdge σ
          (boardPt (2 * n) (r0 + k - 1) (2 * blk + 1) (by omega) (by omega))
          (boardPt (2 * n) r0 (2 * blk) (by omega) (by omega)) ∧
        SimpleGraph.HasCycleEdge σ
          (boardPt (2 * n) (r0 + 2 * k - 2) (2 * blk + 1) (by omega) (by omega))
          (boardPt (2 * n) (r0 + k - 1) (2 * blk) (by omega) (by omega)) := by
    intro blk
    by_cases h : blk < n
    · obtain ⟨σ, h1, h2, h3, h4, h5⟩ := exists_oddBlockFactor (r0 := r0) hk3 hk_odd h hr
      exact ⟨σ, fun _ ↦ ⟨h1, h2, h3, h4, h5⟩⟩
    · exact ⟨1, fun h' ↦ absurd h' h⟩
  choose σ hσ using hblk_ex
  let dflt : squareBoard (2 * n) := boardPt (2 * n) r0 0 (by omega) (by omega)
  let uL : ℕ → squareBoard (2 * n) := fun blk ↦
    if h : blk < n then boardPt (2 * n) r0 (2 * blk) (by omega) (by omega) else dflt
  let vL : ℕ → squareBoard (2 * n) := fun blk ↦
    if h : blk < n then boardPt (2 * n) (r0 + k) (2 * blk) (by omega) (by omega) else dflt
  let uR : ℕ → squareBoard (2 * n) := fun blk ↦
    if h : blk + 1 < n then boardPt (2 * n) (r0 + k - 3) (2 * (blk + 1) + 1) (by omega) (by omega)
    else dflt
  let vR : ℕ → squareBoard (2 * n) := fun blk ↦
    if h : blk + 1 < n then
      boardPt (2 * n) (r0 + 2 * k - 3) (2 * (blk + 1) + 1) (by omega) (by omega)
    else dflt
  obtain ⟨τ, hτ, hpres⟩ := exists_isCycleFactorOn_biUnion_chain n (by omega) S σ uL vL uR vR
    (fun i hi ↦ (hσ i hi).1)
    (fun i j _ _ hne ↦ oddBlockSet_disjoint hne)
    (fun i hi ↦ by
      simp only [uL, show i < n by omega, ↓reduceDIte, S]
      exact boardPt_mem_oddBlockSet (by omega) (by omega) (Or.inl rfl) _ _)
    (fun i hi ↦ by
      simp only [uL, vL, show i < n by omega, ↓reduceDIte]
      exact (hσ i (by omega)).2.1)
    (fun i hi ↦ by
      simp only [uR, hi, ↓reduceDIte, S]
      exact boardPt_mem_oddBlockSet (by omega) (by omega) (Or.inr rfl) _ _)
    (fun i hi ↦ by simp only [uR, vR, hi, ↓reduceDIte]; exact (hσ (i + 1) hi).2.2.1)
    (fun i hi ↦ by
      simp only [uL, uR, hi, show i < n by omega, ↓reduceDIte, G]
      apply princeGraph_adj_boardPt_nat (by omega); split_ifs <;> omega)
    (fun i hi ↦ by
      simp only [vL, vR, hi, show i < n by omega, ↓reduceDIte, G]
      apply princeGraph_adj_boardPt_nat (by omega); split_ifs <;> omega)
    (fun i hi heq ↦ by
      simp only [uR, vR, uL, vL, show i + 1 < n by omega, ↓reduceDIte] at heq
      exact sym2_boardPt_ne (by omega) heq)
  rw [biUnion_oddBlockSet] at hτ
  refine ⟨τ, hτ, ?_, ?_, ?_⟩
  · refine hpres 2 (by omega) _ _
      (boardPt_mem_oddBlockSet (by omega) (by omega) (Or.inr rfl) _ _)
      (boardPt_mem_oddBlockSet (by omega) (by omega) (Or.inl rfl) _ _)
      (hσ 2 (by omega)).2.2.2.1
      (fun _ heq ↦ by
        simp only [uR, vR, show 2 - 1 + 1 < n by omega, ↓reduceDIte] at heq
        exact sym2_boardPt_ne (by omega) heq)
      (fun hlt heq ↦ by
        simp only [uL, vL, show 2 < n by omega, ↓reduceDIte] at heq
        exact sym2_boardPt_ne (by omega) heq)
  · refine hpres 2 (by omega) _ _
      (boardPt_mem_oddBlockSet (by omega) (by omega) (Or.inr rfl) _ _)
      (boardPt_mem_oddBlockSet (by omega) (by omega) (Or.inl rfl) _ _)
      (hσ 2 (by omega)).2.2.2.2
      (fun _ heq ↦ by
        simp only [uR, vR, show 2 - 1 + 1 < n by omega, ↓reduceDIte] at heq
        exact sym2_boardPt_ne (by omega) heq)
      (fun hlt heq ↦ by
        simp only [uL, vL, show 2 < n by omega, ↓reduceDIte] at heq
        exact sym2_boardPt_ne (by omega) heq)
  · refine hpres 1 (by omega) _ _
      (boardPt_mem_oddBlockSet (by omega) (by omega) (Or.inr rfl) _ _)
      (boardPt_mem_oddBlockSet (by omega) (by omega) (Or.inl rfl) _ _)
      (hσ 1 (by omega)).2.2.2.2
      (fun _ heq ↦ by
        simp only [uR, vR, show 1 - 1 + 1 < n by omega, ↓reduceDIte] at heq
        exact sym2_boardPt_ne (by omega) heq)
      (fun hlt heq ↦ by
        simp only [uL, vL, show 1 < n by omega, ↓reduceDIte] at heq
        exact sym2_boardPt_ne (by omega) heq)

end OddStripFactor


end Papers.arxiv_2307_16868
