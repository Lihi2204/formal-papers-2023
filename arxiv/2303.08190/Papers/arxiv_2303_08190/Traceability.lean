module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. C. Brewster, C. M. Mynhardt, L. E.
   Teshima, "The $i$-Graphs of Paths and Cycles", arXiv:2303.08190,
   https://arxiv.org/abs/2303.08190. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_08190.CyclesBracelet
public import Papers.arxiv_2303_08190.Hamiltonicity
public import PaperLib.Combinatorics.ExtremalGraphTheory.HamiltonianExtremal

/-!
# Traceability of $\mathscr{I}(C_{6k+1})$ for $k \ge 3$

Formalization of Section 3.4 (`\label{subsec:i:C3k1Trac}`, Theorem 3.10 `\label{thm:i:C6r1}`),
the complete traceability characterization for $\mathscr{I}(C_n)$ (`n ≥ 3`), and the concrete
$C_{19}$ check from Figure 11 of Brewster, Mynhardt, and Teshima,
*The $i$-Graphs of Paths and Cycles* (`arXiv:2303.08190`), proved under standard Lean axioms.

## Main declarations

- **Sequence walks**: `walkOfSeq`, `walkOfSeq_length`, `walkOfSeq_support`, `walkOfSeq_isPath`.
- **Cycle decomposition $\mathcal{H}_{\ell,\ell+3}$ of $\mathfrak{B}_{2k}$**:
  `cyclicDist`, `bFin`, `levelSet`, `levelLength`, `sum_levelLength`, `wPair`, `wStep`,
  `wStep_mem_levelSet`, `wStep_adj_succ`, `wStep_adj_wrap`, `wStep_injOn`, `levelSet_disjoint`,
  `card_levelSet`, `levelSet_biUnion_eq_univ`.
- **Splicing path $\mathcal{P}$ and traceability**:
  `levelWalkSeq`, `levelWalk`, `braceletGraph_two_mul_hasHamiltonianPath`,
  `iGraph_cycleGraph_six_mul_add_one_hasHamiltonianPath`,
  `iGraph_cycleGraph_mod_six_one_hasHamiltonianPath`,
  `iGraph_cycleGraph_hasHamiltonianPath_iff`.
- **Concrete $C_{19}$ check and even-$k$ induced-subgraph note**:
  `iGraph_cycleGraph_nineteen_hasHamiltonianPath`, `card_indepDomSet_cycleGraph_nineteen`,
  `levelLength_three_checks`, `levelSet_four_one_not_iso_cycleGraph`.

## Formalization Notes

In the proof of Theorem 3.10 (`i-GraphsPathsCycles.tex`, lines 1536–1576 and 1625–1629), for even
$k = 2k'$ the innermost induced subgraph $\mathcal{H}_{6k'-4,6k'-1}$ has chords between vertices
of cyclic distance $6k'-1$ and is therefore not isomorphic to $C_{24k'+2}$ (witnessed at $k = 4$,
$n = 25$ by `levelSet_four_one_not_iso_cycleGraph`). The spanning cycle $\mathcal{W}_{\ell,\ell+3}$
still exists at every level, so Theorem 3.10 itself holds verbatim.
-/

@[expose] public section

namespace Papers.arxiv_2303_08190

open SimpleGraph

/-! ### 1. Walks from Indexed Vertex Sequences -/

section WalkOfSeq

/-- Build a walk of length `m` in `G` from a sequence `f : ℕ → V` satisfying consecutive
adjacencies `G.Adj (f i) (f (i + 1))` for all `i < m`. -/
def walkOfSeq {V : Type*} {G : SimpleGraph V} (f : ℕ → V) :
    ∀ m : ℕ, (∀ i < m, G.Adj (f i) (f (i + 1))) → G.Walk (f 0) (f m)
  | 0, _ => .nil
  | m + 1, h =>
    (walkOfSeq f m fun i hi ↦ h i (Nat.lt_succ_of_lt hi)).concat (h m (Nat.lt_succ_self m))

/-- The walk `walkOfSeq f m h` has length `m`. -/
@[simp]
lemma walkOfSeq_length {V : Type*} {G : SimpleGraph V} (f : ℕ → V) (m : ℕ)
    (h : ∀ i < m, G.Adj (f i) (f (i + 1))) :
    (walkOfSeq f m h).length = m := by
  induction m with
  | zero => rfl
  | succ m ih => simp [walkOfSeq, ih]

/-- The support of `walkOfSeq f m h` is `(List.range (m + 1)).map f`. -/
@[simp]
lemma walkOfSeq_support {V : Type*} {G : SimpleGraph V} (f : ℕ → V) (m : ℕ)
    (h : ∀ i < m, G.Adj (f i) (f (i + 1))) :
    (walkOfSeq f m h).support = (List.range (m + 1)).map f := by
  induction m with
  | zero => simp [walkOfSeq]
  | succ m ih =>
    rw [walkOfSeq, Walk.support_concat, ih]
    simp [List.range_succ]

/-- If `f` is injective on `{i | i ≤ m}`, then `walkOfSeq f m h` is a simple path. -/
lemma walkOfSeq_isPath {V : Type*} {G : SimpleGraph V} (f : ℕ → V) (m : ℕ)
    (h : ∀ i < m, G.Adj (f i) (f (i + 1)))
    (hinj : ∀ i ≤ m, ∀ j ≤ m, f i = f j → i = j) :
    (walkOfSeq f m h).IsPath := by
  rw [Walk.isPath_def, walkOfSeq_support]
  exact List.nodup_range.map_on fun i hi j hj hij ↦ by
    simp only [List.mem_range] at hi hj
    exact hinj i (by omega) j (by omega) hij

end WalkOfSeq

/-! ### 2. Cycle Decomposition $\mathcal{H}_{\ell,\ell+3}$ of $\mathfrak{B}_{2k}$ -/

section CycleDecomposition

/-- Shorter cyclic distance between two vertices of the `m`-cycle `Fin m`. -/
def cyclicDist {m : ℕ} (a b : Fin m) : ℕ :=
  min (b - a).val (a - b).val

/-- Cyclic distance is symmetric. -/
lemma cyclicDist_comm {m : ℕ} (a b : Fin m) : cyclicDist a b = cyclicDist b a :=
  min_comm _ _

/-- Cyclic distance between `j` and `j + ⟨d, hd⟩` on `Fin (n + 1)` for `d < n + 1`. -/
lemma cyclicDist_add_mk {n : ℕ} (j : Fin (n + 1)) {d : ℕ} (hd : d < n + 1) :
    cyclicDist j (j + ⟨d, hd⟩) = min d (n + 1 - d) := by
  have h1 : (j + ⟨d, hd⟩ - j).val = d := by rw [add_sub_cancel_left]
  have h2 : (j - (j + ⟨d, hd⟩)).val = if d = 0 then 0 else n + 1 - d := by
    rw [sub_add_eq_sub_sub, sub_self, zero_sub, Fin.val_neg']
    split_ifs with hz
    · subst hz; simp
    · change (n + 1 - d) % (n + 1) = n + 1 - d
      exact Nat.mod_eq_of_lt (by omega)
  simp only [cyclicDist, h1, h2]
  split_ifs with hz
  · subst hz; simp
  · rfl

/-- Canonical residue class of a natural number modulo `3 * (2 * k) + 1 = 6 * k + 1`. -/
def bFin (k x : ℕ) : Fin (3 * (2 * k) + 1) :=
  ⟨x % (3 * (2 * k) + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩

/-- `bFin k 0` equals `0`. -/
@[simp]
lemma bFin_zero (k : ℕ) : bFin k 0 = 0 := by
  apply Fin.ext; simp [bFin]

/-- `bFin k 3` equals `3`. -/
lemma bFin_three (k : ℕ) : bFin k 3 = 3 :=
  Fin.ext rfl

/-- `bFin k` preserves addition. -/
lemma bFin_add (k a b : ℕ) : bFin k (a + b) = bFin k a + bFin k b := by
  apply Fin.ext
  simp [bFin, Fin.val_add, Nat.add_mod]

/-- When `d < 3 * (2 * k) + 1`, `bFin k d` coincides with `⟨d, hd⟩`. -/
lemma bFin_eq_mk {k d : ℕ} (hd : d < 3 * (2 * k) + 1) :
    bFin k d = ⟨d, hd⟩ :=
  Fin.ext (Nat.mod_eq_of_lt hd)

private lemma bFin_add_mul_mod {k : ℕ} (a q : ℕ) :
    bFin k (a + q * (3 * (2 * k) + 1)) = bFin k a :=
  Fin.ext (by simp [bFin, Nat.add_mul_mod_self_right])

private lemma bFin_mul_mod_zero {k : ℕ} (q : ℕ) :
    bFin k (q * (3 * (2 * k) + 1)) = 0 :=
  Fin.ext (by simp [bFin, Nat.mul_mod_left])

private lemma card_braceletVertex_two_mul {k : ℕ} (hk : 1 ≤ k) :
    Fintype.card (BraceletVertex (2 * k)) = k * (6 * k + 1) := by
  rw [card_braceletVertex (2 * k) (by omega),
    show 2 * k * (3 * (2 * k) + 1) = 2 * (k * (6 * k + 1)) by ring,
    Nat.mul_div_right _ (by omega)]

/-- Vertex set of level `r` in $\mathfrak{B}_{2k}$, corresponding to the subgraph
$\mathcal{H}_{\ell,\ell+3}$ ($\ell = 6r + 2$): bracelet pairs `{j, j + 6r + 2}` and
`{j, j + 6r + 5}`. -/
def levelSet (k r : ℕ) : Finset (BraceletVertex (2 * k)) :=
  Finset.univ.filter fun p ↦
    ∃ j : Fin (3 * (2 * k) + 1),
      p.1 = s(j, j + bFin k (6 * r + 2)) ∨ p.1 = s(j, j + bFin k (6 * r + 5))

/-- Membership characterization for `levelSet k r`. -/
@[simp]
lemma mem_levelSet {k r : ℕ} {p : BraceletVertex (2 * k)} :
    p ∈ levelSet k r ↔
      ∃ j : Fin (3 * (2 * k) + 1),
        p.1 = s(j, j + bFin k (6 * r + 2)) ∨ p.1 = s(j, j + bFin k (6 * r + 5)) := by
  simp [levelSet]

/-- Every vertex in `levelSet k r` (`r < (k + 1) / 2`) has cyclic distance `6 * r + 2` or
`6 * r + 5`. -/
lemma levelSet_cyclicDist {k r : ℕ} (hr : r < (k + 1) / 2)
    {p : BraceletVertex (2 * k)} (hp : p ∈ levelSet k r)
    {a b : Fin (3 * (2 * k) + 1)} (hab : p.1 = s(a, b)) :
    cyclicDist a b = 6 * r + 2 ∨ cyclicDist a b = 6 * r + 5 := by
  obtain ⟨j, hj⟩ := mem_levelSet.mp hp
  have h2r : 2 * r < k := by omega
  rcases hj with h0 | h1
  · have hd : 6 * r + 2 < 3 * (2 * k) + 1 := by omega
    have heq : s(a, b) = s(j, j + ⟨6 * r + 2, hd⟩) := by
      rw [← bFin_eq_mk hd]; exact hab.symm.trans h0
    have hcd : cyclicDist a b = cyclicDist j (j + ⟨6 * r + 2, hd⟩) := by
      rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact cyclicDist_comm _ _
    rw [hcd, cyclicDist_add_mk j hd]
    left; omega
  · have hd : 6 * r + 5 < 3 * (2 * k) + 1 := by omega
    have heq : s(a, b) = s(j, j + ⟨6 * r + 5, hd⟩) := by
      rw [← bFin_eq_mk hd]; exact hab.symm.trans h1
    have hcd : cyclicDist a b = cyclicDist j (j + ⟨6 * r + 5, hd⟩) := by
      rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact cyclicDist_comm _ _
    rw [hcd, cyclicDist_add_mk j hd]
    by_cases hlast : 2 * r + 1 = k
    · left; omega
    · right; omega

/-- Distinct levels `r₁ ≠ r₂` below `(k + 1) / 2` have disjoint vertex sets. -/
theorem levelSet_disjoint {k r₁ r₂ : ℕ}
    (hr₁ : r₁ < (k + 1) / 2) (hr₂ : r₂ < (k + 1) / 2) (hne : r₁ ≠ r₂) :
    Disjoint (levelSet k r₁) (levelSet k r₂) := by
  rw [Finset.disjoint_left]
  intro p hp₁ hp₂
  obtain ⟨j, hj⟩ := mem_levelSet.mp hp₁
  rcases hj with hpab | hpab
  · have h1 := levelSet_cyclicDist hr₁ hp₁ hpab
    have h2 := levelSet_cyclicDist hr₂ hp₂ hpab
    omega
  · have h1 := levelSet_cyclicDist hr₁ hp₁ hpab
    have h2 := levelSet_cyclicDist hr₂ hp₂ hpab
    omega

/-- Length (and order) of the cycle $\mathcal{H}_{\ell,\ell+3}$ at level `r` in
$\mathfrak{B}_{2k}$: `6 * k + 1` when `2 * r + 1 = k`, and `2 * (6 * k + 1)` otherwise. -/
def levelLength (k r : ℕ) : ℕ :=
  if 2 * r + 1 = k then 6 * k + 1 else 2 * (6 * k + 1)

/-- The level lengths satisfy `6 * k + 1 ≤ levelLength k r ≤ 2 * (6 * k + 1)`. -/
lemma levelLength_bounds (k r : ℕ) :
    6 * k + 1 ≤ levelLength k r ∧ levelLength k r ≤ 2 * (6 * k + 1) := by
  dsimp only [levelLength]
  split_ifs <;> omega

/-- The sum of `levelLength k r` over `r < (k + 1) / 2` equals `k * (6 * k + 1)`. -/
theorem sum_levelLength {k : ℕ} (hk : 1 ≤ k) :
    ∑ r ∈ Finset.range ((k + 1) / 2), levelLength k r = k * (6 * k + 1) := by
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hdiv : (m + m + 1) / 2 = m := by omega
    rw [hdiv]
    have hterm : ∀ r ∈ Finset.range m, levelLength (m + m) r = 2 * (6 * (m + m) + 1) := by
      intro r hr
      rw [Finset.mem_range] at hr
      exact ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, smul_eq_mul]
    ring
  · have hdiv : (2 * m + 1 + 1) / 2 = m + 1 := by omega
    rw [hdiv, Finset.sum_range_succ]
    have hterm :
        ∀ r ∈ Finset.range m, levelLength (2 * m + 1) r = 2 * (6 * (2 * m + 1) + 1) := by
      intro r hr
      rw [Finset.mem_range] at hr
      exact ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)
    have hlast : levelLength (2 * m + 1) m = 6 * (2 * m + 1) + 1 :=
      ite_eq_left_iff.mpr fun h ↦ absurd (by omega) h
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, smul_eq_mul, hlast]
    ring

/-- Underlying unordered pair at step `t` of the forward cycle walk $\mathcal{W}_{\ell,\ell+3}$
on `Fin (3 * (2 * k) + 1)`. -/
def wPair (k ℓ t : ℕ) : Sym2 (Fin (3 * (2 * k) + 1)) :=
  if t % 2 = 0 then
    s(bFin k (3 * (t / 2)), bFin k (ℓ + 3 * (t / 2)))
  else
    s(bFin k (3 * (t / 2)), bFin k (ℓ + 3 * (t / 2 + 1)))

/-- Even step formula for `wPair`. -/
lemma wPair_two_mul (k ℓ x : ℕ) :
    wPair k ℓ (2 * x) = s(bFin k (3 * x), bFin k (ℓ + 3 * x)) := by
  simp [wPair]

/-- Odd step formula for `wPair`. -/
lemma wPair_two_mul_add_one (k ℓ x : ℕ) :
    wPair k ℓ (2 * x + 1) = s(bFin k (3 * x), bFin k (ℓ + 3 * (x + 1))) := by
  have hdiv : (2 * x + 1) / 2 = x := by omega
  have hmod : (2 * x + 1) % 2 = 1 := by omega
  simp [wPair, hdiv, hmod]

/-- Every vertex visited by `wPair k (6 * r + 2) t` (`r < (k + 1) / 2`) satisfies
`isBraceletPair (2 * k)`. -/
lemma wPair_isBraceletPair {k r : ℕ} (hr : r < (k + 1) / 2) (t : ℕ) :
    isBraceletPair (2 * k) (wPair k (6 * r + 2) t) := by
  have h2r : 2 * r < k := by omega
  dsimp only [wPair]
  split_ifs with hev
  · refine ⟨bFin k (3 * (t / 2)), ⟨2 * r, by omega⟩, ?_⟩
    rw [← bFin_eq_mk (by omega : 3 * (2 * r) + 2 < 3 * (2 * k) + 1),
      show 3 * (2 * r) + 2 = 6 * r + 2 by omega, ← bFin_add,
      add_comm (3 * (t / 2)) (6 * r + 2)]
  · refine ⟨bFin k (3 * (t / 2)), ⟨2 * r + 1, by omega⟩, ?_⟩
    rw [← bFin_eq_mk (by omega : 3 * (2 * r + 1) + 2 < 3 * (2 * k) + 1),
      show 3 * (2 * r + 1) + 2 = 6 * r + 5 by omega, ← bFin_add,
      show 3 * (t / 2) + (6 * r + 5) = 6 * r + 2 + 3 * (t / 2 + 1) by omega]

/-- Step `t` of the forward cycle walk $\mathcal{W}_{\ell,\ell+3}$ ($\ell = 6r + 2$) as a vertex
of `braceletGraph (2 * k)`. -/
def wStep (k r : ℕ) (hr : r < (k + 1) / 2) (t : ℕ) : BraceletVertex (2 * k) :=
  ⟨wPair k (6 * r + 2) t, wPair_isBraceletPair hr t⟩

/-- Value at `t = 0` of `wStep k r`. -/
lemma wStep_zero_val (k r : ℕ) (hr : r < (k + 1) / 2) :
    (wStep k r hr 0).1 = s(0, bFin k (6 * r + 2)) := by
  change wPair k (6 * r + 2) 0 = _
  simp [wPair]

/-- Value at `t = 1` of `wStep k r`. -/
lemma wStep_one_val (k r : ℕ) (hr : r < (k + 1) / 2) :
    (wStep k r hr 1).1 = s(0, bFin k (6 * r + 5)) := by
  change wPair k (6 * r + 2) 1 = _
  simp [wPair]

/-- Every vertex of `wStep k r` belongs to `levelSet k r`. -/
lemma wStep_mem_levelSet (k r : ℕ) (hr : r < (k + 1) / 2) (t : ℕ) :
    wStep k r hr t ∈ levelSet k r := by
  rw [mem_levelSet]
  refine ⟨bFin k (3 * (t / 2)), ?_⟩
  change wPair k (6 * r + 2) t = _ ∨ wPair k (6 * r + 2) t = _
  dsimp only [wPair]
  split_ifs with hev
  · left
    rw [← bFin_add, add_comm (3 * (t / 2)) (6 * r + 2)]
  · right
    rw [← bFin_add, show 3 * (t / 2) + (6 * r + 5) = 6 * r + 2 + 3 * (t / 2 + 1) by omega]

/-- Consecutive steps `wStep k r t` and `wStep k r (t + 1)` are adjacent in
`braceletGraph (2 * k)`. -/
theorem wStep_adj_succ (k r : ℕ) (hr : r < (k + 1) / 2) (t : ℕ) :
    (braceletGraph (2 * k)).Adj (wStep k r hr t) (wStep k r hr (t + 1)) := by
  rcases Nat.even_or_odd' t with ⟨x, rfl | rfl⟩
  · refine ⟨bFin k (3 * x), bFin k (6 * r + 2 + 3 * x), bFin k (6 * r + 2 + 3 * (x + 1)),
      wPair_two_mul k (6 * r + 2) x, wPair_two_mul_add_one k (6 * r + 2) x, Or.inl ?_⟩
    rw [show 6 * r + 2 + 3 * (x + 1) = (6 * r + 2 + 3 * x) + 3 by omega, bFin_add, bFin_three]
  · refine ⟨bFin k (6 * r + 2 + 3 * (x + 1)), bFin k (3 * x), bFin k (3 * (x + 1)),
      (wPair_two_mul_add_one k (6 * r + 2) x).trans Sym2.eq_swap,
      (wPair_two_mul k (6 * r + 2) (x + 1)).trans Sym2.eq_swap, Or.inl ?_⟩
    rw [show 3 * (x + 1) = 3 * x + 3 by omega, bFin_add, bFin_three]

/-- The last step `levelLength k r - 1` of the cycle walk wraps back adjacent to step `0`. -/
theorem wStep_adj_wrap (k r : ℕ) (hr : r < (k + 1) / 2) :
    (braceletGraph (2 * k)).Adj
      (wStep k r hr (levelLength k r - 1)) (wStep k r hr 0) := by
  dsimp only [levelLength]
  split_ifs with hlast
  · have heq_len : 6 * k + 1 - 1 = 2 * (3 * k) := by omega
    change (braceletGraph (2 * k)).Adj (wStep k r hr (6 * k + 1 - 1)) (wStep k r hr 0)
    rw [heq_len]
    have h1 : (wStep k r hr (2 * (3 * k))).1 =
        s(bFin k (6 * r + 2), bFin k (6 * r + 2 + 3 * (3 * k))) := by
      change wPair k (6 * r + 2) (2 * (3 * k)) = _
      rw [wPair_two_mul]
      have h9k : 3 * (3 * k) = (6 * r + 2) + 1 * (3 * (2 * k) + 1) := by omega
      rw [h9k, bFin_add_mul_mod]
    have h0 : (wStep k r hr 0).1 = s(bFin k (6 * r + 2), 0) := by
      rw [wStep_zero_val, Sym2.eq_swap]
    refine ⟨bFin k (6 * r + 2), bFin k (6 * r + 2 + 3 * (3 * k)), 0, h1, h0, Or.inl ?_⟩
    have hsum : 6 * r + 2 + 3 * (3 * k) + 3 = 2 * (3 * (2 * k) + 1) := by omega
    rw [← bFin_three, ← bFin_add, hsum, bFin_mul_mod_zero]
  · have heq_len : 2 * (6 * k + 1) - 1 = 2 * (6 * k) + 1 := by omega
    change (braceletGraph (2 * k)).Adj
      (wStep k r hr (2 * (6 * k + 1) - 1)) (wStep k r hr 0)
    rw [heq_len]
    have h1 : (wStep k r hr (2 * (6 * k) + 1)).1 =
        s(bFin k (6 * r + 2), bFin k (3 * (6 * k))) := by
      change wPair k (6 * r + 2) (2 * (6 * k) + 1) = _
      rw [wPair_two_mul_add_one, Sym2.eq_swap]
      have hmul : 6 * r + 2 + 3 * (6 * k + 1) = (6 * r + 2) + 3 * (3 * (2 * k) + 1) := by omega
      rw [hmul, bFin_add_mul_mod]
    have h0 : (wStep k r hr 0).1 = s(bFin k (6 * r + 2), 0) := by
      rw [wStep_zero_val, Sym2.eq_swap]
    refine ⟨bFin k (6 * r + 2), bFin k (3 * (6 * k)), 0, h1, h0, Or.inl ?_⟩
    have hsum : 3 * (6 * k) + 3 = 3 * (3 * (2 * k) + 1) := by omega
    rw [← bFin_three, ← bFin_add, hsum, bFin_mul_mod_zero]

private lemma bFin_eq_exists_mul {k x y : ℕ} (hy : y < 6 * k + 1)
    (heq : bFin k x = bFin k y) : ∃ q : ℕ, x = q * (6 * k + 1) + y := by
  have hv := congrArg Fin.val heq
  change x % (3 * (2 * k) + 1) = y % (3 * (2 * k) + 1) at hv
  rw [show 3 * (2 * k) + 1 = 6 * k + 1 by omega, Nat.mod_eq_of_lt hy] at hv
  refine ⟨x / (6 * k + 1), ?_⟩
  have hdiv := Nat.div_add_mod x (6 * k + 1)
  rw [hv, mul_comm] at hdiv
  exact hdiv.symm

private lemma three_mul_eq_cancel {k a b : ℕ} (hle : a ≤ b) (hlt : b - a < 6 * k + 1)
    (heq : bFin k (3 * a) = bFin k (3 * b)) : a = b := by
  let d := b - a
  have h0 : bFin k (3 * d) = bFin k 0 := by
    have hba : bFin k (3 * a) + bFin k (3 * d) = bFin k (3 * a) + 0 := by
      rw [add_zero, ← bFin_add, show 3 * a + 3 * d = 3 * b by omega, heq]
    simpa [bFin_zero] using add_left_cancel hba
  obtain ⟨q, hq⟩ := bFin_eq_exists_mul (by omega : 0 < 6 * k + 1) h0
  have hq_lt : q < 3 := by
    have hmul : q * (6 * k + 1) < 3 * (6 * k + 1) := by omega
    exact Nat.lt_of_mul_lt_mul_right hmul
  rcases show q = 0 ∨ q = 1 ∨ q = 2 by omega with rfl | rfl | rfl <;> omega

private lemma two_mul_bFin_ne_zero {k m : ℕ} (hm0 : 0 < m) (hmlt : m < 6 * k + 1) :
    bFin k (2 * m) ≠ 0 := by
  intro heq
  rw [← bFin_zero k] at heq
  obtain ⟨q, hq⟩ := bFin_eq_exists_mul (by omega : 0 < 6 * k + 1) heq
  have hq_lt : q < 2 := by
    have hmul : q * (6 * k + 1) < 2 * (6 * k + 1) := by omega
    exact Nat.lt_of_mul_lt_mul_right hmul
  rcases show q = 0 ∨ q = 1 by omega with rfl | rfl <;> omega

private lemma two_mul_add_three_bFin_eq_zero {k r : ℕ} (hr : r < (k + 1) / 2)
    (heq : bFin k (2 * (6 * r + 2) + 3) = 0) : 2 * r + 1 = k := by
  have hv := congrArg Fin.val heq
  change (2 * (6 * r + 2) + 3) % (3 * (2 * k) + 1) = 0 at hv
  rw [show 3 * (2 * k) + 1 = 6 * k + 1 by omega] at hv
  by_cases hlast : 2 * r + 1 = k
  · exact hlast
  · have hle : 2 * (6 * r + 2) + 3 < 6 * k + 1 := by omega
    rw [Nat.mod_eq_of_lt hle] at hv
    omega

private lemma three_mul_ne_last_ell {k d : ℕ} (hk : 1 ≤ k) (hd : d ≤ 3 * k - 1) :
    bFin k (3 * d) ≠ bFin k (3 * k - 1) := by
  intro heq
  obtain ⟨q, hq⟩ := bFin_eq_exists_mul (by omega : 3 * k - 1 < 6 * k + 1) heq
  have hq_lt : q < 2 := by
    have hmul : q * (6 * k + 1) < 2 * (6 * k + 1) := by omega
    exact Nat.lt_of_mul_lt_mul_right hmul
  rcases show q = 0 ∨ q = 1 by omega with rfl | rfl <;> omega

private lemma three_mul_ne_last_ell_add_three {k d : ℕ} (hk : 1 ≤ k) (hd : d ≤ 3 * k) :
    bFin k (3 * d) ≠ bFin k (3 * k + 2) := by
  intro heq
  obtain ⟨q, hq⟩ := bFin_eq_exists_mul (by omega : 3 * k + 2 < 6 * k + 1) heq
  have hq_lt : q < 2 := by
    have hmul : q * (6 * k + 1) < 2 * (6 * k + 1) := by omega
    exact Nat.lt_of_mul_lt_mul_right hmul
  rcases show q = 0 ∨ q = 1 by omega with rfl | rfl <;> omega

private lemma wStep_lt_ne {k r : ℕ} (hr : r < (k + 1) / 2)
    {t₁ t₂ : ℕ} (hlt : t₁ < t₂) (hbound : t₂ < levelLength k r) :
    wStep k r hr t₁ ≠ wStep k r hr t₂ := by
  intro heq
  have h2r : 2 * r < k := by omega
  have hk : 1 ≤ k := by omega
  let ℓ := 6 * r + 2
  have hpair : wPair k ℓ t₁ = wPair k ℓ t₂ := congrArg Subtype.val heq
  have hL_le : levelLength k r ≤ 2 * (6 * k + 1) := (levelLength_bounds k r).2
  have hℓ_lt : ℓ < 6 * k + 1 := by omega
  have hℓ3_lt : ℓ + 3 < 6 * k + 1 := by omega
  rcases Nat.even_or_odd' t₁ with ⟨x₁, rfl | rfl⟩ <;>
    rcases Nat.even_or_odd' t₂ with ⟨x₂, rfl | rfl⟩
  · rw [wPair_two_mul, wPair_two_mul, Sym2.eq_iff] at hpair
    rcases hpair with ⟨h1, _⟩ | ⟨h1, h2⟩
    · have : x₁ = x₂ := three_mul_eq_cancel (by omega) (by omega) h1
      omega
    · have h2ℓ : bFin k (2 * ℓ) = 0 := by
        rw [bFin_add k ℓ (3 * x₂)] at h1
        rw [bFin_add k ℓ (3 * x₁), h1, ← add_assoc, ← bFin_add k ℓ ℓ,
          show ℓ + ℓ = 2 * ℓ by omega] at h2
        exact add_right_cancel (h2.trans (zero_add _).symm)
      exact two_mul_bFin_ne_zero (by omega) hℓ_lt h2ℓ
  · rw [wPair_two_mul, wPair_two_mul_add_one, Sym2.eq_iff] at hpair
    rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hxeq : x₁ = x₂ := three_mul_eq_cancel (by omega) (by omega) h1
      subst hxeq
      have h3 : bFin k 3 = 0 := by
        have h' : bFin k (ℓ + 3 * x₁) + bFin k 3 = bFin k (ℓ + 3 * (x₁ + 1)) := by
          rw [← bFin_add, show ℓ + 3 * x₁ + 3 = ℓ + 3 * (x₁ + 1) by omega]
        rw [← h2] at h'
        exact add_left_cancel (h'.trans (add_zero _).symm)
      have hv := congrArg Fin.val h3
      change 3 % (3 * (2 * k) + 1) = 0 at hv
      rw [Nat.mod_eq_of_lt (by omega : 3 < 3 * (2 * k) + 1)] at hv
      omega
    · have h2ℓ3 : bFin k (2 * ℓ + 3) = 0 := by
        rw [show ℓ + 3 * (x₂ + 1) = (ℓ + 3) + 3 * x₂ by omega, bFin_add k (ℓ + 3) (3 * x₂),
          ← h2, bFin_add k ℓ (3 * x₁), ← add_assoc, ← bFin_add k (ℓ + 3) ℓ,
          show ℓ + 3 + ℓ = 2 * ℓ + 3 by omega] at h1
        have hzero : 0 + bFin k (3 * x₁) = bFin k (2 * ℓ + 3) + bFin k (3 * x₁) := by
          rw [zero_add]; exact h1
        exact (add_right_cancel hzero).symm
      have hlast : 2 * r + 1 = k := two_mul_add_three_bFin_eq_zero hr h2ℓ3
      have hlen : levelLength k r = 6 * k + 1 := ite_eq_left_iff.mpr fun h ↦ absurd hlast h
      rw [hlen] at hbound
      have hd_eq : bFin k (3 * (x₂ - x₁)) = bFin k (3 * k - 1) := by
        have h3x : bFin k (3 * x₂) = bFin k (3 * x₁) + bFin k (3 * (x₂ - x₁)) := by
          rw [← bFin_add, show 3 * x₁ + 3 * (x₂ - x₁) = 3 * x₂ by omega]
        have hℓeq : ℓ = 3 * k - 1 := by omega
        rw [bFin_add k ℓ (3 * x₁), add_comm (bFin k ℓ), h3x] at h2
        rw [← hℓeq]
        exact (add_left_cancel h2).symm
      exact three_mul_ne_last_ell hk (by omega : x₂ - x₁ ≤ 3 * k - 1) hd_eq
  · rw [wPair_two_mul_add_one, wPair_two_mul, Sym2.eq_iff] at hpair
    rcases hpair with ⟨h1, _⟩ | ⟨h1, h2⟩
    · have : x₁ = x₂ := three_mul_eq_cancel (by omega) (by omega) h1
      omega
    · have h2ℓ3 : bFin k (2 * ℓ + 3) = 0 := by
        rw [bFin_add k ℓ (3 * x₂), ← h2,
          show ℓ + 3 * (x₁ + 1) = (ℓ + 3) + 3 * x₁ by omega, bFin_add k (ℓ + 3) (3 * x₁),
          ← add_assoc, ← bFin_add k ℓ (ℓ + 3),
          show ℓ + (ℓ + 3) = 2 * ℓ + 3 by omega] at h1
        have hzero : 0 + bFin k (3 * x₁) = bFin k (2 * ℓ + 3) + bFin k (3 * x₁) := by
          rw [zero_add]; exact h1
        exact (add_right_cancel hzero).symm
      have hlast : 2 * r + 1 = k := two_mul_add_three_bFin_eq_zero hr h2ℓ3
      have hlen : levelLength k r = 6 * k + 1 := ite_eq_left_iff.mpr fun h ↦ absurd hlast h
      rw [hlen] at hbound
      have hd_eq : bFin k (3 * (x₂ - x₁)) = bFin k (3 * k + 2) := by
        have h3x : bFin k (3 * x₂) = bFin k (3 * x₁) + bFin k (3 * (x₂ - x₁)) := by
          rw [← bFin_add, show 3 * x₁ + 3 * (x₂ - x₁) = 3 * x₂ by omega]
        have hℓeq : ℓ + 3 = 3 * k + 2 := by omega
        rw [show ℓ + 3 * (x₁ + 1) = (ℓ + 3) + 3 * x₁ by omega,
          bFin_add k (ℓ + 3) (3 * x₁), h3x, add_comm (bFin k (3 * x₁))] at h2
        rw [← hℓeq]
        exact (add_right_cancel h2).symm
      exact three_mul_ne_last_ell_add_three hk (by omega : x₂ - x₁ ≤ 3 * k) hd_eq
  · rw [wPair_two_mul_add_one, wPair_two_mul_add_one, Sym2.eq_iff] at hpair
    rcases hpair with ⟨h1, _⟩ | ⟨h1, h2⟩
    · have : x₁ = x₂ := three_mul_eq_cancel (by omega) (by omega) h1
      omega
    · have h2ℓ : bFin k (2 * (ℓ + 3)) = 0 := by
        rw [show ℓ + 3 * (x₂ + 1) = (ℓ + 3) + 3 * x₂ by omega,
          bFin_add k (ℓ + 3) (3 * x₂)] at h1
        rw [show ℓ + 3 * (x₁ + 1) = (ℓ + 3) + 3 * x₁ by omega,
          bFin_add k (ℓ + 3) (3 * x₁), h1, ← add_assoc,
          ← bFin_add k (ℓ + 3) (ℓ + 3), show ℓ + 3 + (ℓ + 3) = 2 * (ℓ + 3) by omega] at h2
        exact add_right_cancel (h2.trans (zero_add _).symm)
      exact two_mul_bFin_ne_zero (by omega) hℓ3_lt h2ℓ

/-- Injectivity of `wStep k r` on `[0, levelLength k r)`. -/
theorem wStep_injOn {k r : ℕ} (hr : r < (k + 1) / 2)
    {t₁ t₂ : ℕ} (ht₁ : t₁ < levelLength k r) (ht₂ : t₂ < levelLength k r)
    (heq : wStep k r hr t₁ = wStep k r hr t₂) : t₁ = t₂ := by
  rcases lt_trichotomy t₁ t₂ with hlt | rfl | hgt
  · exact absurd heq (wStep_lt_ne hr hlt ht₂)
  · rfl
  · exact absurd heq.symm (wStep_lt_ne hr hgt ht₁)

/-- Each level set `levelSet k r` (`r < (k + 1) / 2`) has cardinality `levelLength k r`. -/
theorem card_levelSet {k r : ℕ} (hk : 1 ≤ k) (hr : r < (k + 1) / 2) :
    (levelSet k r).card = levelLength k r := by
  have hsub : ∀ s : ℕ, (hs : s < (k + 1) / 2) → levelLength k s ≤ (levelSet k s).card := by
    intro s hs
    let img := (Finset.range (levelLength k s)).image (wStep k s hs)
    have hcard : img.card = levelLength k s := by
      rw [Finset.card_image_of_injOn, Finset.card_range]
      intro a ha b hb hab
      rw [Finset.coe_range, Set.mem_Iio] at ha hb
      exact wStep_injOn hs ha hb hab
    rw [← hcard]
    refine Finset.card_le_card fun v hv ↦ ?_
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hv
    exact wStep_mem_levelSet k s hs t
  have hdisj : Set.PairwiseDisjoint (Finset.range ((k + 1) / 2) : Set ℕ) (levelSet k) := by
    intro a ha b hb hne
    rw [Finset.mem_coe, Finset.mem_range] at ha hb
    exact levelSet_disjoint ha hb hne
  have hsum_le : ∑ s ∈ Finset.range ((k + 1) / 2), (levelSet k s).card ≤ k * (6 * k + 1) := by
    rw [← Finset.card_biUnion hdisj]
    exact (Finset.card_le_univ _).trans_eq (card_braceletVertex_two_mul hk)
  have hsum_eq : ∑ s ∈ Finset.range ((k + 1) / 2), levelLength k s =
      ∑ s ∈ Finset.range ((k + 1) / 2), (levelSet k s).card := by
    refine le_antisymm ?_ (hsum_le.trans_eq (sum_levelLength hk).symm)
    exact Finset.sum_le_sum fun s hs ↦ hsub s (Finset.mem_range.mp hs)
  have hle_all : ∀ s ∈ Finset.range ((k + 1) / 2), levelLength k s ≤ (levelSet k s).card :=
    fun s hs ↦ hsub s (Finset.mem_range.mp hs)
  exact ((Finset.sum_eq_sum_iff_of_le hle_all).mp hsum_eq r (Finset.mem_range.mpr hr)).symm

/-- The disjoint union of `levelSet k r` over `r < (k + 1) / 2` spans `BraceletVertex (2 * k)`. -/
theorem levelSet_biUnion_eq_univ {k : ℕ} (hk : 1 ≤ k) :
    (Finset.range ((k + 1) / 2)).biUnion (levelSet k) = Finset.univ := by
  apply Finset.eq_univ_of_card
  have hdisj : Set.PairwiseDisjoint (Finset.range ((k + 1) / 2) : Set ℕ) (levelSet k) := by
    intro a ha b hb hne
    rw [Finset.mem_coe, Finset.mem_range] at ha hb
    exact levelSet_disjoint ha hb hne
  rw [Finset.card_biUnion hdisj,
    Finset.sum_congr rfl fun r hr ↦ card_levelSet hk (Finset.mem_range.mp hr),
    sum_levelLength hk, card_braceletVertex_two_mul hk]

end CycleDecomposition

/-! ### 3. Splicing Path and Traceability of $\mathscr{I}(C_{6k+1})$ -/

section SplicingAndTheorem39

/-- Reversed vertex sequence of the cycle $\mathcal{H}_{\ell,\ell+3}$ ($\ell = 6r + 2$) starting
at `s(0, 6 * r + 2)` (`i = 0`) and ending at `s(0, 6 * r + 5)` (`i = levelLength k r - 1`). -/
def levelWalkSeq (k r : ℕ) (hr : r < (k + 1) / 2) (i : ℕ) :
    BraceletVertex (2 * k) :=
  wStep k r hr (if i = 0 then 0 else levelLength k r - i)

/-- Every vertex in `levelWalkSeq k r` belongs to `levelSet k r`. -/
lemma levelWalkSeq_mem_levelSet (k r : ℕ) (hr : r < (k + 1) / 2) (i : ℕ) :
    levelWalkSeq k r hr i ∈ levelSet k r :=
  wStep_mem_levelSet k r hr _

/-- The start vertex `levelWalkSeq k r hr 0` is `s(0, 6 * r + 2)`. -/
lemma levelWalkSeq_zero_val (k r : ℕ) (hr : r < (k + 1) / 2) :
    (levelWalkSeq k r hr 0).1 = s(0, bFin k (6 * r + 2)) := by
  simp [levelWalkSeq, wStep_zero_val]

/-- The terminal vertex `levelWalkSeq k r hr (levelLength k r - 1)` is `s(0, 6 * r + 5)`. -/
lemma levelWalkSeq_last_val (k r : ℕ) (hr : r < (k + 1) / 2) :
    (levelWalkSeq k r hr (levelLength k r - 1)).1 = s(0, bFin k (6 * r + 5)) := by
  have hge := (levelLength_bounds k r).1
  have hne : levelLength k r - 1 ≠ 0 := by omega
  have hsub : levelLength k r - (levelLength k r - 1) = 1 := by omega
  simp [levelWalkSeq, hne, hsub, wStep_one_val]

/-- Consecutive vertices of `levelWalkSeq k r` are adjacent in `braceletGraph (2 * k)`. -/
lemma levelWalkSeq_adj (k r : ℕ) (hr : r < (k + 1) / 2) {i : ℕ}
    (hi : i + 1 < levelLength k r) :
    (braceletGraph (2 * k)).Adj
      (levelWalkSeq k r hr i) (levelWalkSeq k r hr (i + 1)) := by
  dsimp only [levelWalkSeq]
  by_cases hi0 : i = 0
  · subst hi0
    simp only [↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false]
    exact (wStep_adj_wrap k r hr).symm
  · have hstep : levelLength k r - i = (levelLength k r - (i + 1)) + 1 := by omega
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hi0),
      ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega : i + 1 ≠ 0)), hstep]
    exact (wStep_adj_succ k r hr (levelLength k r - (i + 1))).symm

/-- `levelWalkSeq k r` is injective on `[0, levelLength k r)`. -/
lemma levelWalkSeq_injOn (k r : ℕ) (hr : r < (k + 1) / 2)
    {i₁ i₂ : ℕ} (hi₁ : i₁ < levelLength k r) (hi₂ : i₂ < levelLength k r)
    (heq : levelWalkSeq k r hr i₁ = levelWalkSeq k r hr i₂) : i₁ = i₂ := by
  have hlt₁ : (if i₁ = 0 then 0 else levelLength k r - i₁) < levelLength k r := by
    split_ifs <;> omega
  have hlt₂ : (if i₂ = 0 then 0 else levelLength k r - i₂) < levelLength k r := by
    split_ifs <;> omega
  have hinj := wStep_injOn hr hlt₁ hlt₂ heq
  split_ifs at hinj <;> omega

/-- Spanning path of `levelSet k r` from `s(0, 6 * r + 2)` to `s(0, 6 * r + 5)`. -/
def levelWalk (k r : ℕ) (hr : r < (k + 1) / 2) :
    (braceletGraph (2 * k)).Walk
      (levelWalkSeq k r hr 0) (levelWalkSeq k r hr (levelLength k r - 1)) :=
  walkOfSeq (levelWalkSeq k r hr) (levelLength k r - 1) fun _ hi ↦
    levelWalkSeq_adj k r hr (by omega)

/-- The level walk `levelWalk k r` has length `levelLength k r - 1`. -/
lemma levelWalk_length (k r : ℕ) (hr : r < (k + 1) / 2) :
    (levelWalk k r hr).length = levelLength k r - 1 :=
  walkOfSeq_length _ _ _

/-- The level walk `levelWalk k r` is a simple path. -/
lemma levelWalk_isPath (k r : ℕ) (hr : r < (k + 1) / 2) :
    (levelWalk k r hr).IsPath := by
  have hge := (levelLength_bounds k r).1
  exact walkOfSeq_isPath _ _ _ fun i hi j hj hij ↦
    levelWalkSeq_injOn k r hr (by omega) (by omega) hij

/-- Every vertex in the support of `levelWalk k r` belongs to `levelSet k r`. -/
lemma levelWalk_mem_levelSet (k r : ℕ) (hr : r < (k + 1) / 2)
    {v : BraceletVertex (2 * k)} (hv : v ∈ (levelWalk k r hr).support) :
    v ∈ levelSet k r := by
  rw [levelWalk, walkOfSeq_support, List.mem_map] at hv
  obtain ⟨i, _, rfl⟩ := hv
  exact levelWalkSeq_mem_levelSet k r hr i

/-- Bridge edge in `braceletGraph (2 * k)` connecting `s(0, 6 * r + 5)` (end of level `r`) to
`s(0, 6 * (r + 1) + 2)` (start of level `r + 1`). -/
lemma levelBridgeAdj (k r : ℕ) (hr : r + 1 < (k + 1) / 2) :
    (braceletGraph (2 * k)).Adj
      (levelWalkSeq k r (by omega) (levelLength k r - 1))
      (levelWalkSeq k (r + 1) hr 0) := by
  refine ⟨0, bFin k (6 * r + 5), bFin k (6 * (r + 1) + 2),
    levelWalkSeq_last_val k r (by omega), levelWalkSeq_zero_val k (r + 1) hr, Or.inl ?_⟩
  rw [show 6 * (r + 1) + 2 = (6 * r + 5) + 3 by omega, bFin_add, bFin_three]

private def splicedWalkAux (k : ℕ) :
    ∀ (t : ℕ) (ht : t < (k + 1) / 2),
      (braceletGraph (2 * k)).Walk
        (levelWalkSeq k 0 (by omega) 0)
        (levelWalkSeq k t ht (levelLength k t - 1))
  | 0, ht => levelWalk k 0 ht
  | t + 1, ht =>
    (splicedWalkAux k t (by omega)).append
      (Walk.cons (levelBridgeAdj k t ht) (levelWalk k (t + 1) ht))

private lemma splicedWalkAux_length (k : ℕ) :
    ∀ (t : ℕ) (ht : t < (k + 1) / 2),
      (splicedWalkAux k t ht).length + 1 = ∑ r ∈ Finset.range (t + 1), levelLength k r
  | 0, ht => by
    have hge := (levelLength_bounds k 0).1
    rw [splicedWalkAux, levelWalk_length, Finset.sum_range_one]
    omega
  | t + 1, ht => by
    have ih := splicedWalkAux_length k t (by omega)
    have hge := (levelLength_bounds k (t + 1)).1
    rw [splicedWalkAux, Walk.length_append, Walk.length_cons, levelWalk_length,
      Finset.sum_range_succ]
    omega

private lemma splicedWalkAux_mem_levelSet (k : ℕ) :
    ∀ (t : ℕ) (ht : t < (k + 1) / 2) {v : BraceletVertex (2 * k)},
      v ∈ (splicedWalkAux k t ht).support → ∃ r ≤ t, v ∈ levelSet k r
  | 0, ht, _, hv => ⟨0, le_rfl, levelWalk_mem_levelSet k 0 ht hv⟩
  | t + 1, ht, v, hv => by
    rw [splicedWalkAux, Walk.support_append, Walk.support_cons, List.tail_cons,
      List.mem_append] at hv
    rcases hv with hv1 | hv2
    · obtain ⟨r, hr_le, hvr⟩ := splicedWalkAux_mem_levelSet k t (by omega) hv1
      exact ⟨r, by omega, hvr⟩
    · exact ⟨t + 1, le_rfl, levelWalk_mem_levelSet k (t + 1) ht hv2⟩

private lemma splicedWalkAux_isPath (k : ℕ) :
    ∀ (t : ℕ) (ht : t < (k + 1) / 2), (splicedWalkAux k t ht).IsPath
  | 0, ht => levelWalk_isPath k 0 ht
  | t + 1, ht => by
    rw [Walk.isPath_def, splicedWalkAux, Walk.support_append, Walk.support_cons,
      List.tail_cons, List.nodup_append]
    refine ⟨(splicedWalkAux_isPath k t (by omega)).support_nodup,
      (levelWalk_isPath k (t + 1) ht).support_nodup, fun v hv1 w hw2 hvw ↦ ?_⟩
    subst hvw
    obtain ⟨r, hr_le, hvr⟩ := splicedWalkAux_mem_levelSet k t (by omega) hv1
    have hvt1 := levelWalk_mem_levelSet k (t + 1) ht hw2
    exact (Finset.disjoint_left.mp
      (levelSet_disjoint (by omega) ht (by omega : r ≠ t + 1))) hvr hvt1

/-- For `3 ≤ k`, the bracelet graph $\mathfrak{B}_{2k}$ has a Hamiltonian path. -/
theorem braceletGraph_two_mul_hasHamiltonianPath {k : ℕ} (hk : 3 ≤ k) :
    (braceletGraph (2 * k)).HasHamiltonianPath := by
  have hk1 : 1 ≤ k := by omega
  let m := (k + 1) / 2
  have ht : m - 1 < (k + 1) / 2 := by omega
  let w := splicedWalkAux k (m - 1) ht
  have hw_path : w.IsPath := splicedWalkAux_isPath k (m - 1) ht
  have hw_len : w.length = Fintype.card (BraceletVertex (2 * k)) - 1 := by
    have hsum := splicedWalkAux_length k (m - 1) ht
    change w.length + 1 = ∑ r ∈ Finset.range (m - 1 + 1), levelLength k r at hsum
    have hpos : 1 ≤ k * (6 * k + 1) := Nat.mul_pos (by omega) (by omega)
    rw [show m - 1 + 1 = (k + 1) / 2 by omega, sum_levelLength hk1] at hsum
    rw [card_braceletVertex_two_mul hk1]
    omega
  exact ⟨_, _, w, Walk.isHamiltonian_iff_isPath_and_length_eq.mpr ⟨hw_path, hw_len⟩⟩

private def cycleGraphCastIso {m n : ℕ} (h : m = n) : cycleGraph m ≃g cycleGraph n where
  toEquiv := Equiv.cast (congrArg Fin h)
  map_rel_iff' := by subst h; intro a b; rfl

/-- For `3 ≤ k`, the $i$-graph of `cycleGraph (6 * k + 1)` has a Hamiltonian path. -/
theorem iGraph_cycleGraph_six_mul_add_one_hasHamiltonianPath {k : ℕ} (hk : 3 ≤ k) :
    (iGraph (cycleGraph (6 * k + 1))).HasHamiltonianPath := by
  let e1 : iGraph (cycleGraph (3 * (2 * k) + 1)) ≃g braceletGraph (2 * k) :=
    cycleModOneIGraphIsoBracelet (k := 2 * k) (by omega)
  let e2 : iGraph (cycleGraph (3 * (2 * k) + 1)) ≃g iGraph (cycleGraph (6 * k + 1)) :=
    iGraphIso (cycleGraphCastIso (by omega : 3 * (2 * k) + 1 = 6 * k + 1))
  exact (SimpleGraph.Iso.hasHamiltonianPath_iff (e2.symm.trans e1)).mpr
    (braceletGraph_two_mul_hasHamiltonianPath hk)

/-- Modulo-`6` formulation: for every `n ≥ 19` with `n % 6 = 1`, `iGraph (cycleGraph n)` has a
Hamiltonian path. -/
theorem iGraph_cycleGraph_mod_six_one_hasHamiltonianPath {n : ℕ} (hn : 19 ≤ n)
    (hmod : n % 6 = 1) : (iGraph (cycleGraph n)).HasHamiltonianPath := by
  obtain ⟨k, hk, rfl⟩ : ∃ k : ℕ, 3 ≤ k ∧ n = 6 * k + 1 := ⟨n / 6, by omega, by omega⟩
  exact iGraph_cycleGraph_six_mul_add_one_hasHamiltonianPath hk

/-- Complete characterization of traceability of `iGraph (cycleGraph n)` for all `3 ≤ n`:
`iGraph (cycleGraph n)` has a Hamiltonian path if and only if `n = 3`, `n ≡ 2 (mod 3)`, or
`n ≡ 1 (mod 6)`. -/
theorem iGraph_cycleGraph_hasHamiltonianPath_iff {n : ℕ} (hn : 3 ≤ n) :
    (iGraph (cycleGraph n)).HasHamiltonianPath ↔ n = 3 ∨ n % 3 = 2 ∨ n % 6 = 1 := by
  constructor
  · intro hP
    by_cases h3 : n = 3
    · exact Or.inl h3
    · by_cases hmod2 : n % 3 = 2
      · exact Or.inr (Or.inl hmod2)
      · by_cases hmod0 : n % 3 = 0
        · exact absurd hP
            ((iGraph_cycleGraph_hamiltonian_classification hn).1 hmod0 h3).2.2
        · by_cases hmod4 : n % 6 = 4
          · exact absurd hP
              (iGraph_cycleGraph_not_hamiltonian_not_traceable_of_mod_six_four hn hmod4).2
          · exact Or.inr (Or.inr (by omega))
  · rintro (rfl | hmod2 | hmod1)
    · exact (iGraph_cycleGraph_isHamiltonian_of_mod_three_two_or_three hn
        (Or.inr rfl)).hasHamiltonianPath
    · exact (iGraph_cycleGraph_isHamiltonian_of_mod_three_two_or_three hn
        (Or.inl hmod2)).hasHamiltonianPath
    · by_cases h7 : n = 7
      · subst h7; exact iGraph_cycleGraph_seven_isHamiltonian.hasHamiltonianPath
      · by_cases h13 : n = 13
        · subst h13; exact iGraph_cycleGraph_thirteen_isHamiltonian.hasHamiltonianPath
        · exact iGraph_cycleGraph_mod_six_one_hasHamiltonianPath (by omega) hmod1

end SplicingAndTheorem39

/-! ### 4. Concrete $C_{19}$ Verification and Even-$k$ Level Note -/

section C19Check

/-- Concrete check: `iGraph (cycleGraph 19)` has a Hamiltonian path. -/
theorem iGraph_cycleGraph_nineteen_hasHamiltonianPath :
    (iGraph (cycleGraph 19)).HasHamiltonianPath :=
  iGraph_cycleGraph_six_mul_add_one_hasHamiltonianPath (k := 3) (by omega)

/-- Concrete check: `iGraph (cycleGraph 19)` has `57` vertices. -/
theorem card_indepDomSet_cycleGraph_nineteen :
    Fintype.card (IndepDomSet (cycleGraph 19)) = 57 := by
  simpa using card_indepDomSet_cycleGraph_mod_one_of_bracelet (k := 6) (by omega)

/-- Concrete check for `k = 3`: the two levels $\mathcal{H}_{2,5}$ and $\mathcal{H}_{8,11}$
have orders `38` and `19`, summing to `57`. -/
theorem levelLength_three_checks :
    levelLength 3 0 = 38 ∧ levelLength 3 1 = 19 ∧
      Fintype.card (BraceletVertex (2 * 3)) = 57 := by
  rw [card_braceletVertex 6 (by omega)]
  decide

/-- Counterexample to the proof-internal induced-subgraph isomorphism claim in Theorem 3.10
(`i-GraphsPathsCycles.tex`, lines 1536–1576 and 1625–1629) at the smallest even case `k = 4`
(`C_{25}`, `ℓ = 8`): the vertex `s(0, 11)` of `levelSet 4 1` has four distinct neighbors inside
`levelSet 4 1` (`s(0, 8)`, `s(3, 11)`, `s(0, 14)`, and `s(22, 11)`), so the induced subgraph on
`levelSet 4 1` is not isomorphic to `cycleGraph 50`. -/
theorem levelSet_four_one_not_iso_cycleGraph :
    ¬ Nonempty (((braceletGraph (2 * 4)).induce
      (levelSet 4 1 : Set (BraceletVertex (2 * 4)))) ≃g cycleGraph 50) := by
  rintro ⟨e⟩
  let p₀ : BraceletVertex (2 * 4) := ⟨s(0, 11), 0, ⟨3, by decide⟩, by decide⟩
  let q₁ : BraceletVertex (2 * 4) := ⟨s(0, 8), 0, ⟨2, by decide⟩, by decide⟩
  let q₂ : BraceletVertex (2 * 4) := ⟨s(3, 11), 3, ⟨2, by decide⟩, by decide⟩
  let q₃ : BraceletVertex (2 * 4) := ⟨s(0, 14), 14, ⟨3, by decide⟩, by decide⟩
  let q₄ : BraceletVertex (2 * 4) := ⟨s(22, 11), 11, ⟨3, by decide⟩, by decide⟩
  have hp₀ : p₀ ∈ (levelSet 4 1 : Set (BraceletVertex (2 * 4))) := by
    rw [Finset.mem_coe, mem_levelSet]; exact ⟨0, Or.inr (by decide)⟩
  have hq₁ : q₁ ∈ (levelSet 4 1 : Set (BraceletVertex (2 * 4))) := by
    rw [Finset.mem_coe, mem_levelSet]; exact ⟨0, Or.inl (by decide)⟩
  have hq₂ : q₂ ∈ (levelSet 4 1 : Set (BraceletVertex (2 * 4))) := by
    rw [Finset.mem_coe, mem_levelSet]; exact ⟨3, Or.inl (by decide)⟩
  have hq₃ : q₃ ∈ (levelSet 4 1 : Set (BraceletVertex (2 * 4))) := by
    rw [Finset.mem_coe, mem_levelSet]; exact ⟨14, Or.inr (by decide)⟩
  have hq₄ : q₄ ∈ (levelSet 4 1 : Set (BraceletVertex (2 * 4))) := by
    rw [Finset.mem_coe, mem_levelSet]; exact ⟨11, Or.inr (by decide)⟩
  let v₀ : (levelSet 4 1 : Set (BraceletVertex (2 * 4))) := ⟨p₀, hp₀⟩
  let u₁ : (levelSet 4 1 : Set (BraceletVertex (2 * 4))) := ⟨q₁, hq₁⟩
  let u₂ : (levelSet 4 1 : Set (BraceletVertex (2 * 4))) := ⟨q₂, hq₂⟩
  let u₃ : (levelSet 4 1 : Set (BraceletVertex (2 * 4))) := ⟨q₃, hq₃⟩
  let u₄ : (levelSet 4 1 : Set (BraceletVertex (2 * 4))) := ⟨q₄, hq₄⟩
  have hadj1 : (braceletGraph (2 * 4)).Adj p₀ q₁ := ⟨0, 11, 8, rfl, rfl, Or.inr (by decide)⟩
  have hadj2 : (braceletGraph (2 * 4)).Adj p₀ q₂ :=
    ⟨11, 0, 3, Sym2.eq_swap, Sym2.eq_swap, Or.inl (by decide)⟩
  have hadj3 : (braceletGraph (2 * 4)).Adj p₀ q₃ := ⟨0, 11, 14, rfl, rfl, Or.inl (by decide)⟩
  have hadj4 : (braceletGraph (2 * 4)).Adj p₀ q₄ :=
    ⟨11, 0, 22, Sym2.eq_swap, Sym2.eq_swap, Or.inr (by decide)⟩
  have hne : ∀ a b : (levelSet 4 1 : Set (BraceletVertex (2 * 4))),
      a.1.1 ≠ b.1.1 → e a ≠ e b := fun a b h he ↦ h (congrArg (fun x ↦ x.1.1) (e.injective he))
  have h12 : e u₁ ≠ e u₂ := hne u₁ u₂ (show (s(0, 8) : Sym2 (Fin 25)) ≠ s(3, 11) by decide)
  have h13 : e u₁ ≠ e u₃ := hne u₁ u₃ (show (s(0, 8) : Sym2 (Fin 25)) ≠ s(0, 14) by decide)
  have h14 : e u₁ ≠ e u₄ := hne u₁ u₄ (show (s(0, 8) : Sym2 (Fin 25)) ≠ s(22, 11) by decide)
  have h23 : e u₂ ≠ e u₃ := hne u₂ u₃ (show (s(3, 11) : Sym2 (Fin 25)) ≠ s(0, 14) by decide)
  have h24 : e u₂ ≠ e u₄ := hne u₂ u₄ (show (s(3, 11) : Sym2 (Fin 25)) ≠ s(22, 11) by decide)
  have h34 : e u₃ ≠ e u₄ := hne u₃ u₄ (show (s(0, 14) : Sym2 (Fin 25)) ≠ s(22, 11) by decide)
  have hcard4 : ({e u₁, e u₂, e u₃, e u₄} : Finset (Fin 50)).card = 4 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_singleton]
    all_goals simp [h12, h13, h14, h23, h24, h34]
  have hsub : ({e u₁, e u₂, e u₃, e u₄} : Finset (Fin 50)) ⊆
      (cycleGraph 50).neighborFinset (e v₀) := by
    intro w hw
    rw [mem_neighborFinset]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl
    · exact e.map_rel_iff.mpr hadj1
    · exact e.map_rel_iff.mpr hadj2
    · exact e.map_rel_iff.mpr hadj3
    · exact e.map_rel_iff.mpr hadj4
  have hle : 4 ≤ (cycleGraph 50).degree (e v₀) := by
    rw [← card_neighborFinset_eq_degree]
    exact hcard4.symm.le.trans (Finset.card_le_card hsub)
  have hdeg : (cycleGraph 50).degree (e v₀) = 2 := cycleGraph_degree_three_le (n := 47)
  omega

end C19Check

end Papers.arxiv_2303_08190
