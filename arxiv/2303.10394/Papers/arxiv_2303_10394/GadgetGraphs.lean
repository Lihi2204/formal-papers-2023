module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrzej Pelc, "Explorable families of
   graphs", arXiv:2303.10394, https://arxiv.org/abs/2303.10394. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_10394.OracleModel

/-!
# Gadget Graphs `C_k` and `D_j` (`arXiv:2303.10394`, Section 3.2)

Concrete finite port-numbered graph constructions from the proof of Theorem 3.2
in Andrzej Pelc, *"Explorable families of graphs"* (`arXiv:2303.10394`, `main.tex:370-384`):

* **Lollipop ring `C_k` (`lollipopRing`, `k ≥ 3`)**: the clockwise ring `R_k` on `{0, ..., k - 1}`
  with a single leaf `k` attached to vertex `0` via port `2` (size `k + 1`, primitive recursive).
* **Marked ring `D_j` (`markedRing`, `j ≥ 1`)**: the clockwise ring `R_{6j}` on
  `{0, ..., 6j - 1}`, with a leaf `6j + t` attached via port `2` at every third ring vertex
  `3t` (`0 ≤ t < 2j`), plus a second leaf `8j` attached via port `3` at vertex `0`
  (size `8j + 1`, primitive recursive).
* **Distinguishing view bounds**:
  - `lollipopRing_truncatedView_ne`: for `3 ≤ k₁ < k₂`, `C_{k₁}` and `C_{k₂}` disagree at depth
    `2 * k₁ + 2` from any pair of vertices.
  - `markedRing_truncatedView_ne_lollipopRing`: `D_j` and `C_k` disagree at depth `3 * j + 2` from
    any pair of vertices (since every node of `D_j` reaches the unique degree-4 node within
    `3 * j + 1` steps, whereas `C_k` has maximum degree `3`).
* **Local view agreement (`truncatedView_lollipopRing_three_eq_markedRing`)**: for every `j ≥ 1`
  and `d ≤ 3 * j`, the depth-`d` truncated view from vertex `0` in `C_3` equals the depth-`d`
  truncated view from the antipodal vertex `3 * j` in `D_j`.
-/

public section

namespace Papers.arxiv_2303_10394

open Cslib.Distributed.LocalGraph

/-! ### Arithmetic helpers for cyclic rings -/

private theorem ring_mod_sub_ne_self {n u : ℕ} (hn : 3 ≤ n) (hu : u < n) :
    (u + n - 1) % n ≠ u := by
  intro h
  cases u with
  | zero =>
    rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega)] at h
    omega
  | succ k =>
    have h1 : (k + 1 + n - 1) % n = k := by
      have : k + 1 + n - 1 = k + n := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [h1] at h
    omega

private theorem ring_mod_add_ne_self {n u : ℕ} (hn : 3 ≤ n) (hu : u < n) :
    (u + 1) % n ≠ u := by
  intro h
  by_cases hlt : u + 1 < n
  · rw [Nat.mod_eq_of_lt hlt] at h; omega
  · have huEq : u + 1 = n := by omega
    rw [huEq, Nat.mod_self] at h; omega

private theorem ring_mod_sub_ne_add {n u : ℕ} (hn : 3 ≤ n) (hu : u < n) :
    (u + n - 1) % n ≠ (u + 1) % n := by
  intro h
  cases u with
  | zero =>
    rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h
    omega
  | succ k =>
    have h1 : (k + 1 + n - 1) % n = k := by
      have : k + 1 + n - 1 = k + n := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [h1] at h
    by_cases hlt : k + 2 < n
    · rw [Nat.mod_eq_of_lt hlt] at h; omega
    · have hkEq : k + 2 = n := by omega
      rw [hkEq, Nat.mod_self] at h; omega

private theorem ring_mod_pred_succ {n u : ℕ} (hn : 3 ≤ n) (hu : u < n) :
    ((u + 1) % n + n - 1) % n = u := by
  by_cases hlt : u + 1 < n
  · rw [Nat.mod_eq_of_lt hlt]
    have : u + 1 + n - 1 = u + n := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hu]
  · have huEq : u + 1 = n := by omega
    rw [huEq, Nat.mod_self, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
    omega

private theorem ring_mod_succ_pred {n u : ℕ} (hn : 3 ≤ n) (hu : u < n) :
    ((u + n - 1) % n + 1) % n = u := by
  cases u with
  | zero =>
    have h1 : (0 + n - 1) % n = n - 1 := by
      rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
    rw [h1]
    have : n - 1 + 1 = n := by omega
    rw [this, Nat.mod_self]
  | succ k =>
    have h1 : (k + 1 + n - 1) % n = k := by
      have : k + 1 + n - 1 = k + n := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [h1, Nat.mod_eq_of_lt (by omega)]

private theorem list_getElem_eq_of_eq {l₁ l₂ : List ℕ} (h : l₁ = l₂) (i : ℕ)
    (hi₁ : i < l₁.length) (hi₂ : i < l₂.length) : l₁[i]'hi₁ = l₂[i]'hi₂ := by
  subst h; rfl

/-! ### Lollipop ring `C_k` (`main.tex:370-371`) -/

/-- Adjacency list of the lollipop ring `C_k` on `k + 1` vertices: ring `0..k-1` with clockwise
ports `0, 1` and leaf `k` attached to vertex `0` via port `2`. -/
def lollipopAdjList (k : ℕ) : List (List ℕ) :=
  (List.range (k + 1)).map fun u =>
    if u = 0 then [k - 1, 1, k]
    else if u < k then [(u + k - 1) % k, (u + 1) % k]
    else [0]

private theorem lollipopAdjList_length (k : ℕ) : (lollipopAdjList k).length = k + 1 := by
  simp [lollipopAdjList]

private theorem lollipopAdjList_getElem (k u : ℕ) (hu : u < (lollipopAdjList k).length) :
    (lollipopAdjList k)[u] =
      if u = 0 then [k - 1, 1, k]
      else if u < k then [(u + k - 1) % k, (u + 1) % k]
      else [0] := by
  simp [lollipopAdjList]

/-- The lollipop ring `C_k` (`k ≥ 3`) as a concrete `FinPortGraph` of size `k + 1`
(`main.tex:370-371`). -/
def lollipopRing (k : ℕ) (hk : 3 ≤ k) : FinPortGraph where
  adjList := lollipopAdjList k
  valid := by
    have hlen : (lollipopAdjList k).length = k + 1 := lollipopAdjList_length k
    have hpos : 0 < (lollipopAdjList k).length := by omega
    have hmem_lt : ∀ u (hu : u < (lollipopAdjList k).length),
        ∀ v ∈ (lollipopAdjList k)[u], v < (lollipopAdjList k).length := by
      intro u hu v hv
      rw [lollipopAdjList_getElem k u hu] at hv
      split_ifs at hv with hu0 huk
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl <;> omega
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl
        · exact lt_trans (Nat.mod_lt _ (by omega)) (by omega)
        · exact lt_trans (Nat.mod_lt _ (by omega)) (by omega)
      · simp only [List.mem_singleton] at hv
        omega
    have hnodup : ∀ u (hu : u < (lollipopAdjList k).length), (lollipopAdjList k)[u].Nodup := by
      intro u hu
      rw [lollipopAdjList_getElem k u hu]
      split_ifs with hu0 huk
      · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
          List.nodup_nil, not_false_eq_true, and_true]
        exact ⟨⟨by omega, by omega⟩, by omega⟩
      · rw [List.nodup_cons]
        exact ⟨by simp [ring_mod_sub_ne_add hk huk], List.nodup_singleton _⟩
      · exact List.nodup_singleton _
    have hloopless : ∀ u (hu : u < (lollipopAdjList k).length), u ∉ (lollipopAdjList k)[u] := by
      intro u hu hmem
      rw [lollipopAdjList_getElem k u hu] at hmem
      split_ifs at hmem with hu0 huk
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
        omega
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with h | h
        · exact ring_mod_sub_ne_self hk huk h.symm
        · exact ring_mod_add_ne_self hk huk h.symm
      · simp only [List.mem_singleton] at hmem
        omega
    have hsymm : ∀ u (hu : u < (lollipopAdjList k).length)
        v (hv : v < (lollipopAdjList k).length),
        v ∈ (lollipopAdjList k)[u] → u ∈ (lollipopAdjList k)[v] := by
      intro u hu v hv hmem
      rw [lollipopAdjList_getElem k u hu] at hmem
      rw [lollipopAdjList_getElem k v hv]
      split_ifs at hmem with hu0 huk
      · subst hu0
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with rfl | rfl | hvEq
        · have h1 : k - 1 ≠ 0 := by omega
          have h2 : k - 1 < k := by omega
          simp only [h1, ↓reduceIte, h2, List.mem_cons]
          right; left
          have : k - 1 + 1 = k := by omega
          rw [this, Nat.mod_self]
        · have h1 : (1 : ℕ) ≠ 0 := by omega
          have h2 : 1 < k := by omega
          simp only [h1, ↓reduceIte, h2, List.mem_cons]
          left
          have : 1 + k - 1 = k := by omega
          rw [this, Nat.mod_self]
        · rw [hvEq]
          have h1 : k ≠ 0 := by omega
          have h2 : ¬ k < k := by omega
          simp only [h1, ↓reduceIte, h2, List.mem_singleton]
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with rfl | rfl
        · have hv_lt : (u + k - 1) % k < k := Nat.mod_lt _ (by omega)
          have hsp := ring_mod_succ_pred hk huk
          by_cases hv0 : (u + k - 1) % k = 0
          · simp only [hv0, ↓reduceIte, List.mem_cons]
            rw [hv0, Nat.zero_add, Nat.mod_eq_of_lt (by omega)] at hsp
            right; left; exact hsp.symm
          · simp only [hv0, ↓reduceIte, hv_lt, List.mem_cons]
            right; left; exact hsp.symm
        · have hv_lt : (u + 1) % k < k := Nat.mod_lt _ (by omega)
          have hps := ring_mod_pred_succ hk huk
          by_cases hv0 : (u + 1) % k = 0
          · simp only [hv0, ↓reduceIte, List.mem_cons]
            rw [hv0, Nat.zero_add, Nat.mod_eq_of_lt (by omega)] at hps
            left; exact hps.symm
          · simp only [hv0, ↓reduceIte, hv_lt, List.mem_cons]
            left; exact hps.symm
      · simp only [List.mem_singleton] at hmem
        subst hmem
        have hukEq : u = k := by omega
        subst hukEq
        simp
    have hconn : (adjListGraph (lollipopAdjList k)).Connected := by
      have : Nonempty (Fin (lollipopAdjList k).length) := ⟨⟨0, hpos⟩⟩
      have hreachRing : ∀ m (hm : m < k),
          (adjListGraph (lollipopAdjList k)).Reachable ⟨0, hpos⟩ ⟨m, by omega⟩ := by
        intro m
        induction m with
        | zero => intro _; exact SimpleGraph.Reachable.refl _
        | succ m ih =>
          intro hm
          refine (ih (by omega)).trans (SimpleGraph.Adj.reachable ⟨?_, ?_, ?_⟩)
          · rw [lollipopAdjList_getElem k m (by omega)]
            cases m with
            | zero => simp
            | succ m' =>
              have hne : m' + 1 ≠ 0 := Nat.succ_ne_zero m'
              have hlt : m' + 1 < k := by omega
              simp only [hne, ↓reduceIte, hlt, List.mem_cons, List.not_mem_nil, or_false]
              right
              exact (Nat.mod_eq_of_lt (show m' + 1 + 1 < k by omega)).symm
          · rw [lollipopAdjList_getElem k (m + 1) (by omega)]
            have hne : m + 1 ≠ 0 := Nat.succ_ne_zero m
            simp only [hne, ↓reduceIte, hm, List.mem_cons, List.not_mem_nil, or_false]
            left
            have : m + 1 + k - 1 = m + k := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          · intro heq; have := congrArg Fin.val heq; dsimp at this; omega
      have hreachLeaf :
          (adjListGraph (lollipopAdjList k)).Reachable ⟨0, hpos⟩ ⟨k, by omega⟩ := by
        refine SimpleGraph.Adj.reachable ⟨?_, ?_, ?_⟩
        · rw [lollipopAdjList_getElem k 0 hpos]; simp
        · rw [lollipopAdjList_getElem k k (by omega)]
          have hne : k ≠ 0 := by omega
          simp [hne]
        · intro heq; have := congrArg Fin.val heq; dsimp at this; omega
      have hreachAll : ∀ v : Fin (lollipopAdjList k).length,
          (adjListGraph (lollipopAdjList k)).Reachable ⟨0, hpos⟩ v := by
        intro ⟨v, hv⟩
        by_cases hlt : v < k
        · exact hreachRing v hlt
        · have hvk : v = k := by omega
          subst hvk
          exact hreachLeaf
      exact SimpleGraph.Connected.mk fun u v => (hreachAll u).symm.trans (hreachAll v)
    exact ⟨hpos, hmem_lt, hnodup, hloopless, hsymm, hconn⟩

/-- `lollipopRing k hk` has `k + 1` vertices. -/
theorem lollipopRing_size (k : ℕ) (hk : 3 ≤ k) : (lollipopRing k hk).size = k + 1 := by
  rw [FinPortGraph.size_eq_adjList_length]
  simp [lollipopRing, lollipopAdjList_length]

/-- Degree of every vertex in `lollipopRing k hk`. -/
theorem lollipopRing_degree (k : ℕ) (hk : 3 ≤ k) (v : Fin (lollipopRing k hk).size) :
    (lollipopRing k hk).toSimpleGraph.degree v =
      if v.val = 0 then 3 else if v.val < k then 2 else 1 := by
  rw [FinPortGraph.degree_eq_row_length]
  simp only [lollipopRing, lollipopAdjList, List.getElem_map, List.getElem_range]
  split_ifs <;> rfl

/-- Every vertex of `lollipopRing k hk` has degree at most `3`. -/
theorem lollipopRing_degree_le_three (k : ℕ) (hk : 3 ≤ k) (v : Fin (lollipopRing k hk).size) :
    (lollipopRing k hk).toSimpleGraph.degree v ≤ 3 := by
  rw [lollipopRing_degree]
  split_ifs <;> omega

/-- Vertex `0` is the unique degree-`3` vertex of `lollipopRing k hk`. -/
theorem lollipopRing_degree_eq_three_iff (k : ℕ) (hk : 3 ≤ k) (v : Fin (lollipopRing k hk).size) :
    (lollipopRing k hk).toSimpleGraph.degree v = 3 ↔ v.val = 0 := by
  rw [lollipopRing_degree]
  split_ifs with h0 hlt <;> simp [h0]

/-- Port-0 step from a ring vertex of `lollipopRing k hk`. -/
theorem lollipopRing_stepVertex_zero (k : ℕ) (hk : 3 ≤ k) (v : Fin (lollipopRing k hk).size)
    (hv : v.val < k) (hp : 0 < (lollipopRing k hk).toSimpleGraph.degree v) :
    (stepVertex (lollipopRing k hk).toPortNumbering v ⟨0, hp⟩).val = (v.val + k - 1) % k := by
  rw [FinPortGraph.stepVertex_val]
  have hv' : v.val < (lollipopAdjList k).length := v.isLt
  by_cases h0 : v.val = 0
  · have hrow : (lollipopRing k hk).adjList[v.val] = [k - 1, 1, k] := by
      have h := lollipopAdjList_getElem k v.val hv'
      change (lollipopRing k hk).adjList[v.val] = _ at h
      simpa [h0] using h
    exact (list_getElem_eq_of_eq hrow 0 _ (by simp)).trans
      (by simp [h0, Nat.mod_eq_of_lt (by omega : k - 1 < k)])
  · have hrow : (lollipopRing k hk).adjList[v.val] = [(v.val + k - 1) % k, (v.val + 1) % k] := by
      have h := lollipopAdjList_getElem k v.val hv'
      change (lollipopRing k hk).adjList[v.val] = _ at h
      simpa [h0, hv] using h
    exact (list_getElem_eq_of_eq hrow 0 _ (by simp)).trans rfl

/-- Port-1 step from a ring vertex of `lollipopRing k hk`. -/
theorem lollipopRing_stepVertex_one (k : ℕ) (hk : 3 ≤ k) (v : Fin (lollipopRing k hk).size)
    (hv : v.val < k) (hp : 1 < (lollipopRing k hk).toSimpleGraph.degree v) :
    (stepVertex (lollipopRing k hk).toPortNumbering v ⟨1, hp⟩).val = (v.val + 1) % k := by
  rw [FinPortGraph.stepVertex_val]
  have hv' : v.val < (lollipopAdjList k).length := v.isLt
  by_cases h0 : v.val = 0
  · have hrow : (lollipopRing k hk).adjList[v.val] = [k - 1, 1, k] := by
      have h := lollipopAdjList_getElem k v.val hv'
      change (lollipopRing k hk).adjList[v.val] = _ at h
      simpa [h0] using h
    exact (list_getElem_eq_of_eq hrow 1 _ (by simp)).trans
      (by simp [h0, Nat.mod_eq_of_lt (by omega : 1 < k)])
  · have hrow : (lollipopRing k hk).adjList[v.val] = [(v.val + k - 1) % k, (v.val + 1) % k] := by
      have h := lollipopAdjList_getElem k v.val hv'
      change (lollipopRing k hk).adjList[v.val] = _ at h
      simpa [h0, hv] using h
    exact (list_getElem_eq_of_eq hrow 1 _ (by simp)).trans rfl

/-- Port-2 step from vertex `0` of `lollipopRing k hk` lands on leaf `k`. -/
theorem lollipopRing_stepVertex_two (k : ℕ) (hk : 3 ≤ k) (v : Fin (lollipopRing k hk).size)
    (hv0 : v.val = 0) (hp : 2 < (lollipopRing k hk).toSimpleGraph.degree v) :
    (stepVertex (lollipopRing k hk).toPortNumbering v ⟨2, hp⟩).val = k := by
  rw [FinPortGraph.stepVertex_val]
  have hv' : v.val < (lollipopAdjList k).length := v.isLt
  have hrow : (lollipopRing k hk).adjList[v.val] = [k - 1, 1, k] := by
    have h := lollipopAdjList_getElem k v.val hv'
    change (lollipopRing k hk).adjList[v.val] = _ at h
    simpa [hv0] using h
  exact (list_getElem_eq_of_eq hrow 2 _ (by simp)).trans rfl

/-- Port-0 step from leaf `k` of `lollipopRing k hk` lands on vertex `0`. -/
theorem lollipopRing_stepVertex_leaf (k : ℕ) (hk : 3 ≤ k) (v : Fin (lollipopRing k hk).size)
    (hvk : v.val = k) (hp : 0 < (lollipopRing k hk).toSimpleGraph.degree v) :
    (stepVertex (lollipopRing k hk).toPortNumbering v ⟨0, hp⟩).val = 0 := by
  rw [FinPortGraph.stepVertex_val]
  have hv' : v.val < (lollipopAdjList k).length := v.isLt
  have hrow : (lollipopRing k hk).adjList[v.val] = [0] := by
    have h := lollipopAdjList_getElem k v.val hv'
    change (lollipopRing k hk).adjList[v.val] = _ at h
    have hne : k ≠ 0 := by omega
    simpa [hvk, hne] using h
  exact (list_getElem_eq_of_eq hrow 0 _ (by simp)).trans rfl

/-- Entry port when leaving a ring vertex of `lollipopRing k hk` by port `0` is `1`. -/
theorem lollipopRing_entryPort_zero (k : ℕ) (hk : 3 ≤ k) (v : Fin (lollipopRing k hk).size)
    (hv : v.val < k) (hp : 0 < (lollipopRing k hk).toSimpleGraph.degree v) :
    (entryPort (lollipopRing k hk).toPortNumbering v ⟨0, hp⟩).val = 1 := by
  let w := stepVertex (lollipopRing k hk).toPortNumbering v ⟨0, hp⟩
  have hw_lt : w.val < k := by
    rw [lollipopRing_stepVertex_zero k hk v hv hp]
    exact Nat.mod_lt _ (by omega)
  have hw1 : 1 < (lollipopRing k hk).toSimpleGraph.degree w := by
    rw [lollipopRing_degree]; split_ifs <;> omega
  have hback : stepVertex (lollipopRing k hk).toPortNumbering w ⟨1, hw1⟩ = v := by
    apply Fin.ext
    rw [lollipopRing_stepVertex_one k hk w hw_lt hw1, lollipopRing_stepVertex_zero k hk v hv hp]
    exact ring_mod_succ_pred hk hv
  exact congrArg Fin.val (stepVertex_injective (lollipopRing k hk).toPortNumbering w
    ((stepVertex_entryPort (lollipopRing k hk).toPortNumbering v ⟨0, hp⟩).trans hback.symm))

/-- Entry port when leaving a ring vertex of `lollipopRing k hk` by port `1` is `0`. -/
theorem lollipopRing_entryPort_one (k : ℕ) (hk : 3 ≤ k) (v : Fin (lollipopRing k hk).size)
    (hv : v.val < k) (hp : 1 < (lollipopRing k hk).toSimpleGraph.degree v) :
    (entryPort (lollipopRing k hk).toPortNumbering v ⟨1, hp⟩).val = 0 := by
  let w := stepVertex (lollipopRing k hk).toPortNumbering v ⟨1, hp⟩
  have hw_lt : w.val < k := by
    rw [lollipopRing_stepVertex_one k hk v hv hp]
    exact Nat.mod_lt _ (by omega)
  have hw0 : 0 < (lollipopRing k hk).toSimpleGraph.degree w := by
    rw [lollipopRing_degree]; split_ifs <;> omega
  have hback : stepVertex (lollipopRing k hk).toPortNumbering w ⟨0, hw0⟩ = v := by
    apply Fin.ext
    rw [lollipopRing_stepVertex_zero k hk w hw_lt hw0, lollipopRing_stepVertex_one k hk v hv hp]
    exact ring_mod_pred_succ hk hv
  exact congrArg Fin.val (stepVertex_injective (lollipopRing k hk).toPortNumbering w
    ((stepVertex_entryPort (lollipopRing k hk).toPortNumbering v ⟨1, hp⟩).trans hback.symm))

/-- Entry port when leaving vertex `0` of `lollipopRing k hk` by port `2` is `0`. -/
theorem lollipopRing_entryPort_two (k : ℕ) (hk : 3 ≤ k) (v : Fin (lollipopRing k hk).size)
    (hv0 : v.val = 0) (hp : 2 < (lollipopRing k hk).toSimpleGraph.degree v) :
    (entryPort (lollipopRing k hk).toPortNumbering v ⟨2, hp⟩).val = 0 := by
  let w := stepVertex (lollipopRing k hk).toPortNumbering v ⟨2, hp⟩
  have hwk : w.val = k := lollipopRing_stepVertex_two k hk v hv0 hp
  have hw0 : 0 < (lollipopRing k hk).toSimpleGraph.degree w := by
    rw [lollipopRing_degree]; split_ifs <;> omega
  have hback : stepVertex (lollipopRing k hk).toPortNumbering w ⟨0, hw0⟩ = v := by
    apply Fin.ext
    rw [lollipopRing_stepVertex_leaf k hk w hwk hw0, hv0]
  exact congrArg Fin.val (stepVertex_injective (lollipopRing k hk).toPortNumbering w
    ((stepVertex_entryPort (lollipopRing k hk).toPortNumbering v ⟨2, hp⟩).trans hback.symm))

/-- Entry port when leaving leaf `k` of `lollipopRing k hk` by port `0` is `2`. -/
theorem lollipopRing_entryPort_leaf (k : ℕ) (hk : 3 ≤ k) (v : Fin (lollipopRing k hk).size)
    (hvk : v.val = k) (hp : 0 < (lollipopRing k hk).toSimpleGraph.degree v) :
    (entryPort (lollipopRing k hk).toPortNumbering v ⟨0, hp⟩).val = 2 := by
  let w := stepVertex (lollipopRing k hk).toPortNumbering v ⟨0, hp⟩
  have hw0 : w.val = 0 := lollipopRing_stepVertex_leaf k hk v hvk hp
  have hw2 : 2 < (lollipopRing k hk).toSimpleGraph.degree w := by
    rw [lollipopRing_degree]; simp only [hw0, ↓reduceIte]; omega
  have hback : stepVertex (lollipopRing k hk).toPortNumbering w ⟨2, hw2⟩ = v := by
    apply Fin.ext
    rw [lollipopRing_stepVertex_two k hk w hw0 hw2, hvk]
  exact congrArg Fin.val (stepVertex_injective (lollipopRing k hk).toPortNumbering w
    ((stepVertex_entryPort (lollipopRing k hk).toPortNumbering v ⟨0, hp⟩).trans hback.symm))

/-- Walking `t` steps clockwise `(1, 0)` from a ring vertex `v` in `lollipopRing k hk` reaches
`(v + t) % k`. -/
theorem lollipopRing_followWalk_clockwise (k : ℕ) (hk : 3 ≤ k) :
    ∀ (t : ℕ) (v : Fin (lollipopRing k hk).size), v.val < k →
      followWalk (lollipopRing k hk).toPortNumbering v (List.replicate t (1, 0)) =
        some ⟨(v.val + t) % k, by
          have := Nat.mod_lt (v.val + t) (show 0 < k by omega)
          have := lollipopRing_size k hk; omega⟩ := by
  intro t
  induction t with
  | zero =>
    intro v hv
    rw [List.replicate_zero, followWalk_nil]
    congr 1
    apply Fin.ext
    simp [Nat.mod_eq_of_lt hv]
  | succ t ih =>
    intro v hv
    rw [List.replicate_succ, followWalk_cons]
    have hp : 1 < (lollipopRing k hk).toSimpleGraph.degree v := by
      rw [lollipopRing_degree]; split_ifs <;> omega
    have hq : (entryPort (lollipopRing k hk).toPortNumbering v ⟨1, hp⟩).val = 0 :=
      lollipopRing_entryPort_one k hk v hv hp
    rw [dite_eq_left_of_eq_true (eq_true hp), ite_eq_left_iff.2 (fun h => absurd hq h)]
    have hw_val :
        (stepVertex (lollipopRing k hk).toPortNumbering v ⟨1, hp⟩).val = (v.val + 1) % k :=
      lollipopRing_stepVertex_one k hk v hv hp
    have hw_lt : (stepVertex (lollipopRing k hk).toPortNumbering v ⟨1, hp⟩).val < k := by
      rw [hw_val]; exact Nat.mod_lt _ (by omega)
    rw [ih _ hw_lt]
    congr 1
    apply Fin.ext
    dsimp only
    rw [hw_val, Nat.mod_add_mod]
    congr 1
    omega

/-- Any two lollipop rings `C_{k₁}` and `C_{k₂}` with `3 ≤ k₁ < k₂` have distinct truncated views
at depth `2 * k₁ + 2` from any pair of vertices. -/
theorem lollipopRing_truncatedView_ne {k₁ k₂ : ℕ} (h₁ : 3 ≤ k₁) (h₂ : 3 ≤ k₂) (hlt : k₁ < k₂)
    (v₁ : Fin (lollipopRing k₁ h₁).size) (v₂ : Fin (lollipopRing k₂ h₂).size) :
    truncatedView (lollipopRing k₁ h₁).toPortNumbering v₁ (2 * k₁ + 2) ≠
      truncatedView (lollipopRing k₂ h₂).toPortNumbering v₂ (2 * k₁ + 2) := by
  intro htv
  have hsz₁ : (lollipopRing k₁ h₁).size = k₁ + 1 := lollipopRing_size k₁ h₁
  have hsz₂ : (lollipopRing k₂ h₂).size = k₂ + 1 := lollipopRing_size k₂ h₂
  have hwalk0 : ∃ w₁ : List (ℕ × ℕ), w₁.length ≤ k₁ ∧
      followWalk (lollipopRing k₁ h₁).toPortNumbering v₁ w₁ = some ⟨0, by omega⟩ := by
    by_cases hvk : v₁.val < k₁
    · refine ⟨List.replicate (k₁ - v₁.val) (1, 0), by simp, ?_⟩
      rw [lollipopRing_followWalk_clockwise k₁ h₁ (k₁ - v₁.val) v₁ hvk]
      congr 1
      apply Fin.ext
      have : v₁.val + (k₁ - v₁.val) = k₁ := by omega
      simp [this]
    · have hveq : v₁.val = k₁ := by omega
      refine ⟨[(0, 2)], by simp; omega, ?_⟩
      rw [followWalk_cons]
      have hp : 0 < (lollipopRing k₁ h₁).toSimpleGraph.degree v₁ := by
        rw [lollipopRing_degree]; split_ifs <;> omega
      have hq : (entryPort (lollipopRing k₁ h₁).toPortNumbering v₁ ⟨0, hp⟩).val = 2 :=
        lollipopRing_entryPort_leaf k₁ h₁ v₁ hveq hp
      rw [dite_eq_left_of_eq_true (eq_true hp), ite_eq_left_iff.2 (fun h => absurd hq h),
        followWalk_nil]
      congr 1
      apply Fin.ext
      exact lollipopRing_stepVertex_leaf k₁ h₁ v₁ hveq hp
  obtain ⟨w₁, hw₁Len, hw₁⟩ := hwalk0
  have hmem₁ : w₁ ∈ allWalksView (lollipopRing k₁ h₁).toPortNumbering v₁ (2 * k₁ + 2) := by
    rw [mem_allWalksView_iff]
    exact ⟨by omega, by rw [hw₁]; rfl⟩
  rw [truncatedView_eq_iff_allWalksView_eq] at htv
  have hmem₂ : w₁ ∈ allWalksView (lollipopRing k₂ h₂).toPortNumbering v₂ (2 * k₁ + 2) :=
    htv ▸ hmem₁
  rw [mem_allWalksView_iff] at hmem₂
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 hmem₂.2
  rw [← truncatedView_eq_iff_allWalksView_eq] at htv
  have hdegY : (lollipopRing k₂ h₂).toSimpleGraph.degree y = 3 := by
    have hdeg := (degree_and_entryPort_eq_of_truncatedView_eq htv (by omega) hw₁ hy).1
    have hdeg0 : (lollipopRing k₁ h₁).toSimpleGraph.degree ⟨0, by omega⟩ = 3 := by
      rw [lollipopRing_degree]; simp
    exact hdeg.symm.trans hdeg0
  have hy0 : y = ⟨0, by omega⟩ := Fin.ext ((lollipopRing_degree_eq_three_iff k₂ h₂ y).1 hdegY)
  rw [hy0] at hy
  let w := w₁ ++ List.replicate k₁ (1, 0)
  have hfw₁ : followWalk (lollipopRing k₁ h₁).toPortNumbering v₁ w = some ⟨0, by omega⟩ := by
    rw [followWalk_append, hw₁, Option.bind_some,
      lollipopRing_followWalk_clockwise k₁ h₁ k₁ ⟨0, by omega⟩ (show (0 : ℕ) < k₁ by omega)]
    congr 1
    apply Fin.ext
    simp
  have hfw₂ : followWalk (lollipopRing k₂ h₂).toPortNumbering v₂ w = some ⟨k₁, by omega⟩ := by
    rw [followWalk_append, hy, Option.bind_some,
      lollipopRing_followWalk_clockwise k₂ h₂ k₁ ⟨0, by omega⟩ (show (0 : ℕ) < k₂ by omega)]
    congr 1
    apply Fin.ext
    simp [Nat.mod_eq_of_lt hlt]
  have hwLen : w.length ≤ 2 * k₁ + 1 := by simp [w]; omega
  have hdegEnd := (degree_and_entryPort_eq_of_truncatedView_eq htv hwLen hfw₁ hfw₂).1
  have hdegL : (lollipopRing k₁ h₁).toSimpleGraph.degree ⟨0, by omega⟩ = 3 := by
    rw [lollipopRing_degree]; simp
  have hdegR : (lollipopRing k₂ h₂).toSimpleGraph.degree ⟨k₁, by omega⟩ = 2 := by
    rw [lollipopRing_degree]
    have hne : k₁ ≠ 0 := by omega
    simp [hne, hlt]
  omega

/-- `fun i => lollipopRing (i + 3) _` is primitive recursive. -/
theorem primrec_lollipopRing : Primrec fun i : ℕ => lollipopRing (i + 3) (by omega) := by
  rw [FinPortGraph.primrec_iff_adjList]
  have hrow : Primrec₂ fun (k u : ℕ) =>
      if u = 0 then [k - 1, 1, k]
      else if u < k then [(u + k - 1) % k, (u + 1) % k]
      else [0] := by
    have h1 : Primrec fun p : ℕ × ℕ => [p.1 - 1, 1, p.1] :=
      Primrec.list_cons.comp (Primrec.nat_sub.comp Primrec.fst (Primrec.const 1))
        (Primrec.list_cons.comp (Primrec.const 1)
          (Primrec.list_cons.comp Primrec.fst (Primrec.const [])))
    have h2 : Primrec fun p : ℕ × ℕ => [(p.2 + p.1 - 1) % p.1, (p.2 + 1) % p.1] :=
      Primrec.list_cons.comp
        (Primrec.nat_mod.comp
          (Primrec.nat_sub.comp (Primrec.nat_add.comp Primrec.snd Primrec.fst) (Primrec.const 1))
          Primrec.fst)
        (Primrec.list_cons.comp
          (Primrec.nat_mod.comp (Primrec.nat_add.comp Primrec.snd (Primrec.const 1)) Primrec.fst)
          (Primrec.const []))
    exact Primrec₂.mk (Primrec.ite
      (Primrec.eq.comp Primrec.snd (Primrec.const 0)) h1
      (Primrec.ite (Primrec.nat_lt.comp Primrec.snd Primrec.fst) h2 (Primrec.const [0])))
  have hL : Primrec lollipopAdjList :=
    Primrec.list_map (Primrec.list_range.comp (Primrec.nat_add.comp Primrec.id (Primrec.const 1)))
      hrow
  exact hL.comp (Primrec.nat_add.comp Primrec.id (Primrec.const 3))

/-! ### Marked ring `D_j` (`main.tex:382-383`) -/

/-- Adjacency list of the marked ring `D_j` (`j ≥ 1`) on `8 * j + 1` vertices: ring `R_{6j}` on
`0..6j-1`, leaves `6j + t` attached via port `2` at `3 * t` (`0 ≤ t < 2j`), and an extra leaf
`8 * j` attached via port `3` at `0`. -/
def markedAdjList (j : ℕ) : List (List ℕ) :=
  (List.range (8 * j + 1)).map fun u =>
    if u = 0 then [6 * j - 1, 1, 6 * j, 8 * j]
    else if u < 6 * j then
      if u % 3 = 0 then [(u + 6 * j - 1) % (6 * j), (u + 1) % (6 * j), 6 * j + u / 3]
      else [(u + 6 * j - 1) % (6 * j), (u + 1) % (6 * j)]
    else if u < 8 * j then [3 * (u - 6 * j)]
    else [0]

private theorem markedAdjList_length (j : ℕ) : (markedAdjList j).length = 8 * j + 1 := by
  simp [markedAdjList]

private theorem markedAdjList_getElem (j u : ℕ) (hu : u < (markedAdjList j).length) :
    (markedAdjList j)[u] =
      if u = 0 then [6 * j - 1, 1, 6 * j, 8 * j]
      else if u < 6 * j then
        if u % 3 = 0 then [(u + 6 * j - 1) % (6 * j), (u + 1) % (6 * j), 6 * j + u / 3]
        else [(u + 6 * j - 1) % (6 * j), (u + 1) % (6 * j)]
      else if u < 8 * j then [3 * (u - 6 * j)]
      else [0] := by
  simp [markedAdjList]

/-- The marked ring `D_j` (`j ≥ 1`) as a concrete `FinPortGraph` of size `8 * j + 1`
(`main.tex:382-383`). -/
def markedRing (j : ℕ) (hj : 1 ≤ j) : FinPortGraph where
  adjList := markedAdjList j
  valid := by
    have h6 : 3 ≤ 6 * j := by omega
    have hlen : (markedAdjList j).length = 8 * j + 1 := markedAdjList_length j
    have hpos : 0 < (markedAdjList j).length := by omega
    have hmem_lt : ∀ u (hu : u < (markedAdjList j).length),
        ∀ v ∈ (markedAdjList j)[u], v < (markedAdjList j).length := by
      intro u hu v hv
      rw [markedAdjList_getElem j u hu] at hv
      split_ifs at hv with hu0 hu6 hu3 hu8
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl <;> omega
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl
        · exact lt_trans (Nat.mod_lt _ (by omega)) (by omega)
        · exact lt_trans (Nat.mod_lt _ (by omega)) (by omega)
        · omega
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl
        · exact lt_trans (Nat.mod_lt _ (by omega)) (by omega)
        · exact lt_trans (Nat.mod_lt _ (by omega)) (by omega)
      · simp only [List.mem_singleton] at hv
        omega
      · simp only [List.mem_singleton] at hv
        omega
    have hnodup : ∀ u (hu : u < (markedAdjList j).length), (markedAdjList j)[u].Nodup := by
      intro u hu
      rw [markedAdjList_getElem j u hu]
      split_ifs with hu0 hu6 hu3 hu8
      · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
          List.nodup_nil, not_false_eq_true, and_true]
        exact ⟨⟨by omega, by omega, by omega⟩, ⟨by omega, by omega⟩, by omega⟩
      · have hlt1 : (u + 6 * j - 1) % (6 * j) < 6 * j := Nat.mod_lt _ (by omega)
        have hlt2 : (u + 1) % (6 * j) < 6 * j := Nat.mod_lt _ (by omega)
        have hne12 := ring_mod_sub_ne_add h6 hu6
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
          List.nodup_nil, not_false_eq_true, and_true]
        exact ⟨⟨hne12, by omega⟩, by omega⟩
      · rw [List.nodup_cons]
        exact ⟨by simp [ring_mod_sub_ne_add h6 hu6], List.nodup_singleton _⟩
      · exact List.nodup_singleton _
      · exact List.nodup_singleton _
    have hloopless : ∀ u (hu : u < (markedAdjList j).length), u ∉ (markedAdjList j)[u] := by
      intro u hu hmem
      rw [markedAdjList_getElem j u hu] at hmem
      split_ifs at hmem with hu0 hu6 hu3 hu8
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem; omega
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with h | h | h
        · exact ring_mod_sub_ne_self h6 hu6 h.symm
        · exact ring_mod_add_ne_self h6 hu6 h.symm
        · omega
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with h | h
        · exact ring_mod_sub_ne_self h6 hu6 h.symm
        · exact ring_mod_add_ne_self h6 hu6 h.symm
      · simp only [List.mem_singleton] at hmem; omega
      · simp only [List.mem_singleton] at hmem; omega
    have hsymm : ∀ u (hu : u < (markedAdjList j).length)
        v (hv : v < (markedAdjList j).length),
        v ∈ (markedAdjList j)[u] → u ∈ (markedAdjList j)[v] := by
      intro u hu v hv hmem
      rw [markedAdjList_getElem j u hu] at hmem
      rw [markedAdjList_getElem j v hv]
      have hring_back_pred : ∀ x (hx : x < 6 * j) (hx0 : x ≠ 0),
          x ∈ (if (x + 6 * j - 1) % (6 * j) = 0 then [6 * j - 1, 1, 6 * j, 8 * j]
            else if (x + 6 * j - 1) % (6 * j) < 6 * j then
              if (x + 6 * j - 1) % (6 * j) % 3 = 0 then
                [((x + 6 * j - 1) % (6 * j) + 6 * j - 1) % (6 * j),
                 ((x + 6 * j - 1) % (6 * j) + 1) % (6 * j),
                 6 * j + (x + 6 * j - 1) % (6 * j) / 3]
              else [((x + 6 * j - 1) % (6 * j) + 6 * j - 1) % (6 * j),
                    ((x + 6 * j - 1) % (6 * j) + 1) % (6 * j)]
            else if (x + 6 * j - 1) % (6 * j) < 8 * j then
              [3 * ((x + 6 * j - 1) % (6 * j) - 6 * j)]
            else [0]) := by
        intro x hx _
        have hv_lt : (x + 6 * j - 1) % (6 * j) < 6 * j := Nat.mod_lt _ (by omega)
        have hsp := ring_mod_succ_pred h6 hx
        by_cases hv0 : (x + 6 * j - 1) % (6 * j) = 0
        · simp only [hv0, ↓reduceIte, List.mem_cons]
          rw [hv0, Nat.zero_add, Nat.mod_eq_of_lt (by omega)] at hsp
          right; left; exact hsp.symm
        · simp only [hv0, ↓reduceIte, hv_lt]
          by_cases hv3 : (x + 6 * j - 1) % (6 * j) % 3 = 0
          · simp only [hv3, ↓reduceIte, List.mem_cons]; right; left; exact hsp.symm
          · simp only [hv3, ↓reduceIte, List.mem_cons]; right; left; exact hsp.symm
      have hring_back_succ : ∀ x (hx : x < 6 * j) (hx0 : x ≠ 0),
          x ∈ (if (x + 1) % (6 * j) = 0 then [6 * j - 1, 1, 6 * j, 8 * j]
            else if (x + 1) % (6 * j) < 6 * j then
              if (x + 1) % (6 * j) % 3 = 0 then
                [((x + 1) % (6 * j) + 6 * j - 1) % (6 * j),
                 ((x + 1) % (6 * j) + 1) % (6 * j),
                 6 * j + (x + 1) % (6 * j) / 3]
              else [((x + 1) % (6 * j) + 6 * j - 1) % (6 * j),
                    ((x + 1) % (6 * j) + 1) % (6 * j)]
            else if (x + 1) % (6 * j) < 8 * j then
              [3 * ((x + 1) % (6 * j) - 6 * j)]
            else [0]) := by
        intro x hx _
        have hv_lt : (x + 1) % (6 * j) < 6 * j := Nat.mod_lt _ (by omega)
        have hps := ring_mod_pred_succ h6 hx
        by_cases hv0 : (x + 1) % (6 * j) = 0
        · simp only [hv0, ↓reduceIte, List.mem_cons]
          rw [hv0, Nat.zero_add, Nat.mod_eq_of_lt (by omega)] at hps
          left; exact hps.symm
        · simp only [hv0, ↓reduceIte, hv_lt]
          by_cases hv3 : (x + 1) % (6 * j) % 3 = 0
          · simp only [hv3, ↓reduceIte, List.mem_cons]; left; exact hps.symm
          · simp only [hv3, ↓reduceIte, List.mem_cons]; left; exact hps.symm
      split_ifs at hmem with hu0 hu6 hu3 hu8
      · subst hu0
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with rfl | rfl | rfl | rfl
        · have hne : 6 * j - 1 ≠ 0 := by omega
          have hlt : 6 * j - 1 < 6 * j := by omega
          have hmod : (6 * j - 1 + 1) % (6 * j) = 0 := by
            have : 6 * j - 1 + 1 = 6 * j := by omega
            rw [this, Nat.mod_self]
          simp only [hne, ↓reduceIte, hlt]
          by_cases h3 : (6 * j - 1) % 3 = 0
          · simp only [h3, ↓reduceIte, List.mem_cons]; right; left; exact hmod.symm
          · simp only [h3, ↓reduceIte, List.mem_cons]; right; left; exact hmod.symm
        · have hne : (1 : ℕ) ≠ 0 := by omega
          have hlt : 1 < 6 * j := by omega
          have hmod : (1 + 6 * j - 1) % (6 * j) = 0 := by
            have : 1 + 6 * j - 1 = 6 * j := by omega
            rw [this, Nat.mod_self]
          simp only [hne, ↓reduceIte, hlt, List.mem_cons]
          left; exact hmod.symm
        · have hne : 6 * j ≠ 0 := by omega
          have hlt8 : 6 * j < 8 * j := by omega
          simp [hne, hlt8]
        · have hne : 8 * j ≠ 0 := by omega
          have hnl : ¬ 8 * j < 6 * j := by omega
          simp [hne, hnl]
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with rfl | rfl | rfl
        · exact hring_back_pred u hu6 hu0
        · exact hring_back_succ u hu6 hu0
        · have hne : 6 * j + u / 3 ≠ 0 := by omega
          have hnl : ¬ 6 * j + u / 3 < 6 * j := by omega
          have hlt8 : 6 * j + u / 3 < 8 * j := by omega
          simp only [hne, ↓reduceIte, hnl, hlt8, List.mem_singleton]
          omega
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with rfl | rfl
        · exact hring_back_pred u hu6 hu0
        · exact hring_back_succ u hu6 hu0
      · simp only [List.mem_singleton] at hmem
        subst hmem
        by_cases hv0 : 3 * (u - 6 * j) = 0
        · simp only [hv0, ↓reduceIte, List.mem_cons]
          right; right; left; omega
        · have hlt6 : 3 * (u - 6 * j) < 6 * j := by omega
          have h3 : 3 * (u - 6 * j) % 3 = 0 := by omega
          simp only [hv0, ↓reduceIte, hlt6, h3, List.mem_cons]
          right; right; left; omega
      · simp only [List.mem_singleton] at hmem
        subst hmem
        have huEq : u = 8 * j := by omega
        simp [huEq]
    have hconn : (adjListGraph (markedAdjList j)).Connected := by
      have : Nonempty (Fin (markedAdjList j).length) := ⟨⟨0, hpos⟩⟩
      have hreachRing : ∀ m (hm : m < 6 * j),
          (adjListGraph (markedAdjList j)).Reachable ⟨0, hpos⟩ ⟨m, by omega⟩ := by
        intro m
        induction m with
        | zero => intro _; exact SimpleGraph.Reachable.refl _
        | succ m ih =>
          intro hm
          refine (ih (by omega)).trans (SimpleGraph.Adj.reachable ⟨?_, ?_, ?_⟩)
          · rw [markedAdjList_getElem j m (by omega)]
            cases m with
            | zero => simp
            | succ m' =>
              have hne : m' + 1 ≠ 0 := Nat.succ_ne_zero m'
              have hlt : m' + 1 < 6 * j := by omega
              have hmod : (m' + 1 + 1) % (6 * j) = m' + 2 := Nat.mod_eq_of_lt (by omega)
              simp only [hne, ↓reduceIte, hlt]
              by_cases h3 : (m' + 1) % 3 = 0
              · simp only [h3, ↓reduceIte, List.mem_cons]; right; left; exact hmod.symm
              · simp only [h3, ↓reduceIte, List.mem_cons]; right; left; exact hmod.symm
          · rw [markedAdjList_getElem j (m + 1) (by omega)]
            have hne : m + 1 ≠ 0 := Nat.succ_ne_zero m
            have hmod : (m + 1 + 6 * j - 1) % (6 * j) = m := by
              have : m + 1 + 6 * j - 1 = m + 6 * j := by omega
              rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            simp only [hne, ↓reduceIte, hm]
            by_cases h3 : (m + 1) % 3 = 0
            · simp only [h3, ↓reduceIte, List.mem_cons]; left; exact hmod.symm
            · simp only [h3, ↓reduceIte, List.mem_cons]; left; exact hmod.symm
          · intro heq; have := congrArg Fin.val heq; dsimp at this; omega
      have hreachAll : ∀ v : Fin (markedAdjList j).length,
          (adjListGraph (markedAdjList j)).Reachable ⟨0, hpos⟩ v := by
        intro ⟨v, hv⟩
        by_cases h6v : v < 6 * j
        · exact hreachRing v h6v
        · by_cases h8v : v < 8 * j
          · refine (hreachRing (3 * (v - 6 * j)) (by omega)).trans (SimpleGraph.Adj.reachable ?_)
            refine ⟨?_, ?_, ?_⟩
            · rw [markedAdjList_getElem j (3 * (v - 6 * j)) (by omega)]
              by_cases h0 : 3 * (v - 6 * j) = 0
              · simp only [h0, ↓reduceIte, List.mem_cons]
                right; right; left; omega
              · have hlt : 3 * (v - 6 * j) < 6 * j := by omega
                have h3 : 3 * (v - 6 * j) % 3 = 0 := by omega
                simp only [h0, ↓reduceIte, hlt, h3, List.mem_cons]
                right; right; left; omega
            · rw [markedAdjList_getElem j v hv]
              have hne : v ≠ 0 := by omega
              simp only [hne, ↓reduceIte, h6v, h8v, List.mem_singleton]
            · intro heq; have := congrArg Fin.val heq; dsimp at this; omega
          · have hvEq : v = 8 * j := by omega
            subst hvEq
            refine SimpleGraph.Adj.reachable ⟨?_, ?_, ?_⟩
            · rw [markedAdjList_getElem j 0 hpos]; simp
            · rw [markedAdjList_getElem j (8 * j) hv]
              have hne : 8 * j ≠ 0 := by omega
              have hnl : ¬ 8 * j < 6 * j := by omega
              simp [hne, hnl]
            · intro heq; have := congrArg Fin.val heq; dsimp at this; omega
      exact SimpleGraph.Connected.mk fun u v => (hreachAll u).symm.trans (hreachAll v)
    exact ⟨hpos, hmem_lt, hnodup, hloopless, hsymm, hconn⟩

/-- `markedRing j hj` has `8 * j + 1` vertices. -/
theorem markedRing_size (j : ℕ) (hj : 1 ≤ j) : (markedRing j hj).size = 8 * j + 1 := by
  rw [FinPortGraph.size_eq_adjList_length]
  simp [markedRing, markedAdjList_length]

/-- Degree of every vertex in `markedRing j hj`. -/
theorem markedRing_degree (j : ℕ) (hj : 1 ≤ j) (v : Fin (markedRing j hj).size) :
    (markedRing j hj).toSimpleGraph.degree v =
      if v.val = 0 then 4
      else if v.val < 6 * j then (if v.val % 3 = 0 then 3 else 2)
      else 1 := by
  rw [FinPortGraph.degree_eq_row_length]
  simp only [markedRing, markedAdjList, List.getElem_map, List.getElem_range]
  split_ifs <;> rfl

private theorem markedRing_row_zero (j : ℕ) (hj : 1 ≤ j) (v : Fin (markedRing j hj).size)
    (h0 : v.val = 0) :
    (markedRing j hj).adjList[v.val] = [6 * j - 1, 1, 6 * j, 8 * j] := by
  have h := markedAdjList_getElem j v.val v.isLt
  change (markedRing j hj).adjList[v.val] = _ at h
  simpa [h0] using h

private theorem markedRing_row_ring3 (j : ℕ) (hj : 1 ≤ j) (v : Fin (markedRing j hj).size)
    (h0 : v.val ≠ 0) (hv : v.val < 6 * j) (h3 : v.val % 3 = 0) :
    (markedRing j hj).adjList[v.val] =
      [(v.val + 6 * j - 1) % (6 * j), (v.val + 1) % (6 * j), 6 * j + v.val / 3] := by
  have h := markedAdjList_getElem j v.val v.isLt
  change (markedRing j hj).adjList[v.val] = _ at h
  simpa [h0, hv, h3] using h

private theorem markedRing_row_ring2 (j : ℕ) (hj : 1 ≤ j) (v : Fin (markedRing j hj).size)
    (h0 : v.val ≠ 0) (hv : v.val < 6 * j) (h3 : v.val % 3 ≠ 0) :
    (markedRing j hj).adjList[v.val] =
      [(v.val + 6 * j - 1) % (6 * j), (v.val + 1) % (6 * j)] := by
  have h := markedAdjList_getElem j v.val v.isLt
  change (markedRing j hj).adjList[v.val] = _ at h
  simpa [h0, hv, h3] using h

/-- Port-0 step from a ring vertex of `markedRing j hj`. -/
theorem markedRing_stepVertex_zero (j : ℕ) (hj : 1 ≤ j) (v : Fin (markedRing j hj).size)
    (hv : v.val < 6 * j) (hp : 0 < (markedRing j hj).toSimpleGraph.degree v) :
    (stepVertex (markedRing j hj).toPortNumbering v ⟨0, hp⟩).val =
      (v.val + 6 * j - 1) % (6 * j) := by
  rw [FinPortGraph.stepVertex_val]
  by_cases h0 : v.val = 0
  · exact (list_getElem_eq_of_eq (markedRing_row_zero j hj v h0) 0 _ (by simp)).trans
      (by simp [h0, Nat.mod_eq_of_lt (by omega : 6 * j - 1 < 6 * j)])
  · by_cases h3 : v.val % 3 = 0
    · exact (list_getElem_eq_of_eq (markedRing_row_ring3 j hj v h0 hv h3) 0 _ (by simp)).trans rfl
    · exact (list_getElem_eq_of_eq (markedRing_row_ring2 j hj v h0 hv h3) 0 _ (by simp)).trans rfl

/-- Port-1 step from a ring vertex of `markedRing j hj`. -/
theorem markedRing_stepVertex_one (j : ℕ) (hj : 1 ≤ j) (v : Fin (markedRing j hj).size)
    (hv : v.val < 6 * j) (hp : 1 < (markedRing j hj).toSimpleGraph.degree v) :
    (stepVertex (markedRing j hj).toPortNumbering v ⟨1, hp⟩).val = (v.val + 1) % (6 * j) := by
  rw [FinPortGraph.stepVertex_val]
  by_cases h0 : v.val = 0
  · exact (list_getElem_eq_of_eq (markedRing_row_zero j hj v h0) 1 _ (by simp)).trans
      (by simp [h0, Nat.mod_eq_of_lt (by omega : 1 < 6 * j)])
  · by_cases h3 : v.val % 3 = 0
    · exact (list_getElem_eq_of_eq (markedRing_row_ring3 j hj v h0 hv h3) 1 _ (by simp)).trans rfl
    · exact (list_getElem_eq_of_eq (markedRing_row_ring2 j hj v h0 hv h3) 1 _ (by simp)).trans rfl

/-- Port-2 step from a multiple-of-3 ring vertex of `markedRing j hj`. -/
theorem markedRing_stepVertex_two (j : ℕ) (hj : 1 ≤ j) (v : Fin (markedRing j hj).size)
    (hv : v.val < 6 * j) (h3 : v.val % 3 = 0)
    (hp : 2 < (markedRing j hj).toSimpleGraph.degree v) :
    (stepVertex (markedRing j hj).toPortNumbering v ⟨2, hp⟩).val = 6 * j + v.val / 3 := by
  rw [FinPortGraph.stepVertex_val]
  by_cases h0 : v.val = 0
  · exact (list_getElem_eq_of_eq (markedRing_row_zero j hj v h0) 2 _ (by simp)).trans (by simp [h0])
  · exact (list_getElem_eq_of_eq (markedRing_row_ring3 j hj v h0 hv h3) 2 _ (by simp)).trans rfl

/-- Port-0 step from a regular leaf `6 * j ≤ v < 8 * j` of `markedRing j hj`. -/
theorem markedRing_stepVertex_leaf (j : ℕ) (hj : 1 ≤ j) (v : Fin (markedRing j hj).size)
    (hlo : 6 * j ≤ v.val) (hhi : v.val < 8 * j)
    (hp : 0 < (markedRing j hj).toSimpleGraph.degree v) :
    (stepVertex (markedRing j hj).toPortNumbering v ⟨0, hp⟩).val = 3 * (v.val - 6 * j) := by
  rw [FinPortGraph.stepVertex_val]
  have hv' : v.val < (markedAdjList j).length := v.isLt
  have hrow : (markedRing j hj).adjList[v.val] = [3 * (v.val - 6 * j)] := by
    have h := markedAdjList_getElem j v.val hv'
    change (markedRing j hj).adjList[v.val] = _ at h
    have hne0 : v.val ≠ 0 := by omega
    have hnl6 : ¬ v.val < 6 * j := by omega
    simpa [hne0, hnl6, hhi] using h
  exact (list_getElem_eq_of_eq hrow 0 _ (by simp)).trans rfl

/-- Port-0 step from the extra leaf `8 * j` of `markedRing j hj` lands on `0`. -/
theorem markedRing_stepVertex_extraLeaf (j : ℕ) (hj : 1 ≤ j) (v : Fin (markedRing j hj).size)
    (hv8 : v.val = 8 * j) (hp : 0 < (markedRing j hj).toSimpleGraph.degree v) :
    (stepVertex (markedRing j hj).toPortNumbering v ⟨0, hp⟩).val = 0 := by
  rw [FinPortGraph.stepVertex_val]
  have hv' : v.val < (markedAdjList j).length := v.isLt
  have hrow : (markedRing j hj).adjList[v.val] = [0] := by
    have h := markedAdjList_getElem j v.val hv'
    change (markedRing j hj).adjList[v.val] = _ at h
    have hne0 : v.val ≠ 0 := by omega
    have hnl6 : ¬ v.val < 6 * j := by omega
    have hnl8 : ¬ v.val < 8 * j := by omega
    simpa [hne0, hnl6, hnl8] using h
  exact (list_getElem_eq_of_eq hrow 0 _ (by simp)).trans rfl

/-- Port-3 step from vertex `0` of `markedRing j hj` lands on extra leaf `8 * j`. -/
theorem markedRing_stepVertex_three (j : ℕ) (hj : 1 ≤ j) (v : Fin (markedRing j hj).size)
    (hv0 : v.val = 0) (hp : 3 < (markedRing j hj).toSimpleGraph.degree v) :
    (stepVertex (markedRing j hj).toPortNumbering v ⟨3, hp⟩).val = 8 * j := by
  rw [FinPortGraph.stepVertex_val]
  have hv' : v.val < (markedAdjList j).length := v.isLt
  have hrow : (markedRing j hj).adjList[v.val] = [6 * j - 1, 1, 6 * j, 8 * j] := by
    have h := markedAdjList_getElem j v.val hv'
    change (markedRing j hj).adjList[v.val] = _ at h
    simpa [hv0] using h
  exact (list_getElem_eq_of_eq hrow 3 _ (by simp)).trans rfl

/-- Entry port for port `0` from a ring vertex of `markedRing j hj` is `1`. -/
theorem markedRing_entryPort_zero (j : ℕ) (hj : 1 ≤ j) (v : Fin (markedRing j hj).size)
    (hv : v.val < 6 * j) (hp : 0 < (markedRing j hj).toSimpleGraph.degree v) :
    (entryPort (markedRing j hj).toPortNumbering v ⟨0, hp⟩).val = 1 := by
  let w := stepVertex (markedRing j hj).toPortNumbering v ⟨0, hp⟩
  have hw_lt : w.val < 6 * j := by
    rw [markedRing_stepVertex_zero j hj v hv hp]; exact Nat.mod_lt _ (by omega)
  have hw1 : 1 < (markedRing j hj).toSimpleGraph.degree w := by
    rw [markedRing_degree]; split_ifs <;> omega
  have hback : stepVertex (markedRing j hj).toPortNumbering w ⟨1, hw1⟩ = v := by
    apply Fin.ext
    rw [markedRing_stepVertex_one j hj w hw_lt hw1, markedRing_stepVertex_zero j hj v hv hp]
    exact ring_mod_succ_pred (by omega) hv
  exact congrArg Fin.val (stepVertex_injective (markedRing j hj).toPortNumbering w
    ((stepVertex_entryPort (markedRing j hj).toPortNumbering v ⟨0, hp⟩).trans hback.symm))

/-- Entry port for port `1` from a ring vertex of `markedRing j hj` is `0`. -/
theorem markedRing_entryPort_one (j : ℕ) (hj : 1 ≤ j) (v : Fin (markedRing j hj).size)
    (hv : v.val < 6 * j) (hp : 1 < (markedRing j hj).toSimpleGraph.degree v) :
    (entryPort (markedRing j hj).toPortNumbering v ⟨1, hp⟩).val = 0 := by
  let w := stepVertex (markedRing j hj).toPortNumbering v ⟨1, hp⟩
  have hw_lt : w.val < 6 * j := by
    rw [markedRing_stepVertex_one j hj v hv hp]; exact Nat.mod_lt _ (by omega)
  have hw0 : 0 < (markedRing j hj).toSimpleGraph.degree w := by
    rw [markedRing_degree]; split_ifs <;> omega
  have hback : stepVertex (markedRing j hj).toPortNumbering w ⟨0, hw0⟩ = v := by
    apply Fin.ext
    rw [markedRing_stepVertex_zero j hj w hw_lt hw0, markedRing_stepVertex_one j hj v hv hp]
    exact ring_mod_pred_succ (by omega) hv
  exact congrArg Fin.val (stepVertex_injective (markedRing j hj).toPortNumbering w
    ((stepVertex_entryPort (markedRing j hj).toPortNumbering v ⟨1, hp⟩).trans hback.symm))

/-- Entry port for port `2` from a multiple-of-3 ring vertex of `markedRing j hj` is `0`. -/
theorem markedRing_entryPort_two (j : ℕ) (hj : 1 ≤ j) (v : Fin (markedRing j hj).size)
    (hv : v.val < 6 * j) (h3 : v.val % 3 = 0)
    (hp : 2 < (markedRing j hj).toSimpleGraph.degree v) :
    (entryPort (markedRing j hj).toPortNumbering v ⟨2, hp⟩).val = 0 := by
  let w := stepVertex (markedRing j hj).toPortNumbering v ⟨2, hp⟩
  have hwv : w.val = 6 * j + v.val / 3 := markedRing_stepVertex_two j hj v hv h3 hp
  have hw0 : 0 < (markedRing j hj).toSimpleGraph.degree w := by
    rw [markedRing_degree]; split_ifs <;> omega
  have hback : stepVertex (markedRing j hj).toPortNumbering w ⟨0, hw0⟩ = v := by
    apply Fin.ext
    rw [markedRing_stepVertex_leaf j hj w (by omega) (by omega) hw0, hwv]
    omega
  exact congrArg Fin.val (stepVertex_injective (markedRing j hj).toPortNumbering w
    ((stepVertex_entryPort (markedRing j hj).toPortNumbering v ⟨2, hp⟩).trans hback.symm))

/-- Entry port for port `0` from a regular leaf `6 * j ≤ v < 8 * j` of `markedRing j hj` is `2`. -/
theorem markedRing_entryPort_leaf (j : ℕ) (hj : 1 ≤ j) (v : Fin (markedRing j hj).size)
    (hlo : 6 * j ≤ v.val) (hhi : v.val < 8 * j)
    (hp : 0 < (markedRing j hj).toSimpleGraph.degree v) :
    (entryPort (markedRing j hj).toPortNumbering v ⟨0, hp⟩).val = 2 := by
  let w := stepVertex (markedRing j hj).toPortNumbering v ⟨0, hp⟩
  have hwv : w.val = 3 * (v.val - 6 * j) := markedRing_stepVertex_leaf j hj v hlo hhi hp
  have hw2 : 2 < (markedRing j hj).toSimpleGraph.degree w := by
    rw [markedRing_degree]
    split_ifs <;> omega
  have hback : stepVertex (markedRing j hj).toPortNumbering w ⟨2, hw2⟩ = v := by
    apply Fin.ext
    rw [markedRing_stepVertex_two j hj w (by omega) (by omega) hw2, hwv]
    omega
  exact congrArg Fin.val (stepVertex_injective (markedRing j hj).toPortNumbering w
    ((stepVertex_entryPort (markedRing j hj).toPortNumbering v ⟨0, hp⟩).trans hback.symm))

/-- Entry port for port `0` from the extra leaf `8 * j` of `markedRing j hj` is `3`. -/
theorem markedRing_entryPort_extraLeaf (j : ℕ) (hj : 1 ≤ j) (v : Fin (markedRing j hj).size)
    (hv8 : v.val = 8 * j) (hp : 0 < (markedRing j hj).toSimpleGraph.degree v) :
    (entryPort (markedRing j hj).toPortNumbering v ⟨0, hp⟩).val = 3 := by
  let w := stepVertex (markedRing j hj).toPortNumbering v ⟨0, hp⟩
  have hw0 : w.val = 0 := markedRing_stepVertex_extraLeaf j hj v hv8 hp
  have hw3 : 3 < (markedRing j hj).toSimpleGraph.degree w := by
    rw [markedRing_degree]; simp only [hw0, ↓reduceIte]; omega
  have hback : stepVertex (markedRing j hj).toPortNumbering w ⟨3, hw3⟩ = v := by
    apply Fin.ext
    rw [markedRing_stepVertex_three j hj w hw0 hw3, hv8]
  exact congrArg Fin.val (stepVertex_injective (markedRing j hj).toPortNumbering w
    ((stepVertex_entryPort (markedRing j hj).toPortNumbering v ⟨0, hp⟩).trans hback.symm))

private theorem markedRing_followWalk_clockwise (j : ℕ) (hj : 1 ≤ j) :
    ∀ (t : ℕ) (v : Fin (markedRing j hj).size), v.val < 6 * j →
      followWalk (markedRing j hj).toPortNumbering v (List.replicate t (1, 0)) =
        some ⟨(v.val + t) % (6 * j), by
          have := Nat.mod_lt (v.val + t) (show 0 < 6 * j by omega)
          have := markedRing_size j hj; omega⟩ := by
  intro t
  induction t with
  | zero =>
    intro v hv
    rw [List.replicate_zero, followWalk_nil]
    congr 1; apply Fin.ext; simp [Nat.mod_eq_of_lt hv]
  | succ t ih =>
    intro v hv
    rw [List.replicate_succ, followWalk_cons]
    have hp : 1 < (markedRing j hj).toSimpleGraph.degree v := by
      rw [markedRing_degree]; split_ifs <;> omega
    have hq : (entryPort (markedRing j hj).toPortNumbering v ⟨1, hp⟩).val = 0 :=
      markedRing_entryPort_one j hj v hv hp
    rw [dite_eq_left_of_eq_true (eq_true hp), ite_eq_left_iff.2 (fun h => absurd hq h)]
    have hw_val : (stepVertex (markedRing j hj).toPortNumbering v ⟨1, hp⟩).val =
        (v.val + 1) % (6 * j) := markedRing_stepVertex_one j hj v hv hp
    have hw_lt : (stepVertex (markedRing j hj).toPortNumbering v ⟨1, hp⟩).val < 6 * j := by
      rw [hw_val]; exact Nat.mod_lt _ (by omega)
    rw [ih _ hw_lt]
    congr 1; apply Fin.ext
    dsimp only
    rw [hw_val, Nat.mod_add_mod]; congr 1; omega

private theorem markedRing_followWalk_ccw (j : ℕ) (hj : 1 ≤ j) :
    ∀ (t : ℕ) (v : Fin (markedRing j hj).size), t ≤ v.val → v.val < 6 * j →
      followWalk (markedRing j hj).toPortNumbering v (List.replicate t (0, 1)) =
        some ⟨v.val - t, by have := markedRing_size j hj; omega⟩ := by
  intro t
  induction t with
  | zero =>
    intro v _ _
    rw [List.replicate_zero, followWalk_nil]
    congr 1
  | succ t ih =>
    intro v htv hv
    rw [List.replicate_succ, followWalk_cons]
    have hp : 0 < (markedRing j hj).toSimpleGraph.degree v := by
      rw [markedRing_degree]; split_ifs <;> omega
    have hq : (entryPort (markedRing j hj).toPortNumbering v ⟨0, hp⟩).val = 1 :=
      markedRing_entryPort_zero j hj v hv hp
    rw [dite_eq_left_of_eq_true (eq_true hp), ite_eq_left_iff.2 (fun h => absurd hq h)]
    have hw_val : (stepVertex (markedRing j hj).toPortNumbering v ⟨0, hp⟩).val = v.val - 1 := by
      rw [markedRing_stepVertex_zero j hj v hv hp]
      have : v.val + 6 * j - 1 = (v.val - 1) + 6 * j := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [ih _ (by omega) (by omega)]
    congr 1; apply Fin.ext; dsimp only; rw [hw_val]; omega

/-- Every vertex of `markedRing j hj` reaches the unique degree-`4` vertex `0` within `3 * j + 1`
steps, so `markedRing j hj` and `lollipopRing k hk` disagree at depth `3 * j + 2`. -/
theorem markedRing_truncatedView_ne_lollipopRing {j k : ℕ} (hj : 1 ≤ j) (hk : 3 ≤ k)
    (v : Fin (markedRing j hj).size) (u : Fin (lollipopRing k hk).size) :
    truncatedView (markedRing j hj).toPortNumbering v (3 * j + 2) ≠
      truncatedView (lollipopRing k hk).toPortNumbering u (3 * j + 2) := by
  intro htv
  have hsz : (markedRing j hj).size = 8 * j + 1 := markedRing_size j hj
  have hring : ∀ z : Fin (markedRing j hj).size, z.val < 6 * j →
      ∃ w : List (ℕ × ℕ), w.length ≤ 3 * j ∧
        followWalk (markedRing j hj).toPortNumbering z w = some ⟨0, by omega⟩ := by
    intro z hz
    by_cases hle : z.val ≤ 3 * j
    · refine ⟨List.replicate z.val (0, 1), by simp; omega, ?_⟩
      rw [markedRing_followWalk_ccw j hj z.val z le_rfl hz]
      congr 1; apply Fin.ext; simp
    · refine ⟨List.replicate (6 * j - z.val) (1, 0), by simp; omega, ?_⟩
      rw [markedRing_followWalk_clockwise j hj (6 * j - z.val) z hz]
      congr 1; apply Fin.ext
      have : z.val + (6 * j - z.val) = 6 * j := by omega
      simp [this]
  have hwalk0 : ∃ w : List (ℕ × ℕ), w.length ≤ 3 * j + 1 ∧
      followWalk (markedRing j hj).toPortNumbering v w = some ⟨0, by omega⟩ := by
    by_cases h6 : v.val < 6 * j
    · obtain ⟨w, hwLen, hw⟩ := hring v h6
      exact ⟨w, by omega, hw⟩
    · by_cases h8 : v.val < 8 * j
      · have hp : 0 < (markedRing j hj).toSimpleGraph.degree v := by
          rw [markedRing_degree]; split_ifs <;> omega
        let z := stepVertex (markedRing j hj).toPortNumbering v ⟨0, hp⟩
        have hz_val : z.val = 3 * (v.val - 6 * j) :=
          markedRing_stepVertex_leaf j hj v (by omega) h8 hp
        obtain ⟨w, hwLen, hw⟩ := hring z (by omega)
        refine ⟨(0, 2) :: w, by simp; omega, ?_⟩
        rw [followWalk_cons, dite_eq_left_of_eq_true (eq_true hp)]
        have hq : (entryPort (markedRing j hj).toPortNumbering v ⟨0, hp⟩).val = 2 :=
          markedRing_entryPort_leaf j hj v (by omega) h8 hp
        rw [ite_eq_left_iff.2 (fun h => absurd hq h)]
        exact hw
      · have hv8 : v.val = 8 * j := by omega
        refine ⟨[(0, 3)], by simp, ?_⟩
        rw [followWalk_cons]
        have hp : 0 < (markedRing j hj).toSimpleGraph.degree v := by
          rw [markedRing_degree]; split_ifs <;> omega
        have hq : (entryPort (markedRing j hj).toPortNumbering v ⟨0, hp⟩).val = 3 :=
          markedRing_entryPort_extraLeaf j hj v hv8 hp
        rw [dite_eq_left_of_eq_true (eq_true hp), ite_eq_left_iff.2 (fun h => absurd hq h),
          followWalk_nil]
        congr 1; apply Fin.ext
        exact markedRing_stepVertex_extraLeaf j hj v hv8 hp
  obtain ⟨w, hwLen, hw⟩ := hwalk0
  have hmem₁ : w ∈ allWalksView (markedRing j hj).toPortNumbering v (3 * j + 2) := by
    rw [mem_allWalksView_iff]
    exact ⟨by omega, by rw [hw]; rfl⟩
  rw [truncatedView_eq_iff_allWalksView_eq] at htv
  have hmem₂ : w ∈ allWalksView (lollipopRing k hk).toPortNumbering u (3 * j + 2) :=
    htv ▸ hmem₁
  rw [mem_allWalksView_iff] at hmem₂
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 hmem₂.2
  rw [← truncatedView_eq_iff_allWalksView_eq] at htv
  have hdegY := (degree_and_entryPort_eq_of_truncatedView_eq htv (by omega) hw hy).1
  have hdeg0 : (markedRing j hj).toSimpleGraph.degree ⟨0, by omega⟩ = 4 := by
    rw [markedRing_degree]; simp
  have hle3 := lollipopRing_degree_le_three k hk y
  omega

/-- `fun j => markedRing (j + 1) _` is primitive recursive. -/
theorem primrec_markedRing : Primrec fun j : ℕ => markedRing (j + 1) (by omega) := by
  rw [FinPortGraph.primrec_iff_adjList]
  have h6j : Primrec fun p : ℕ × ℕ => 6 * p.1 := Primrec.nat_mul.comp (Primrec.const 6) Primrec.fst
  have h8j : Primrec fun p : ℕ × ℕ => 8 * p.1 := Primrec.nat_mul.comp (Primrec.const 8) Primrec.fst
  have hrow0 : Primrec fun p : ℕ × ℕ => [6 * p.1 - 1, 1, 6 * p.1, 8 * p.1] :=
    Primrec.list_cons.comp (Primrec.nat_sub.comp h6j (Primrec.const 1))
      (Primrec.list_cons.comp (Primrec.const 1)
        (Primrec.list_cons.comp h6j
          (Primrec.list_cons.comp h8j (Primrec.const []))))
  have hprev : Primrec fun p : ℕ × ℕ => (p.2 + 6 * p.1 - 1) % (6 * p.1) :=
    Primrec.nat_mod.comp
      (Primrec.nat_sub.comp (Primrec.nat_add.comp Primrec.snd h6j) (Primrec.const 1)) h6j
  have hnext : Primrec fun p : ℕ × ℕ => (p.2 + 1) % (6 * p.1) :=
    Primrec.nat_mod.comp (Primrec.nat_add.comp Primrec.snd (Primrec.const 1)) h6j
  have hleafIdx : Primrec fun p : ℕ × ℕ => 6 * p.1 + p.2 / 3 :=
    Primrec.nat_add.comp h6j (Primrec.nat_div.comp Primrec.snd (Primrec.const 3))
  have hrow3 : Primrec fun p : ℕ × ℕ =>
      [(p.2 + 6 * p.1 - 1) % (6 * p.1), (p.2 + 1) % (6 * p.1), 6 * p.1 + p.2 / 3] :=
    Primrec.list_cons.comp hprev
      (Primrec.list_cons.comp hnext (Primrec.list_cons.comp hleafIdx (Primrec.const [])))
  have hrow2 : Primrec fun p : ℕ × ℕ =>
      [(p.2 + 6 * p.1 - 1) % (6 * p.1), (p.2 + 1) % (6 * p.1)] :=
    Primrec.list_cons.comp hprev (Primrec.list_cons.comp hnext (Primrec.const []))
  have hrowLeaf : Primrec fun p : ℕ × ℕ => [3 * (p.2 - 6 * p.1)] :=
    Primrec.list_cons.comp
      (Primrec.nat_mul.comp (Primrec.const 3) (Primrec.nat_sub.comp Primrec.snd h6j))
      (Primrec.const [])
  have hrow : Primrec₂ fun (j u : ℕ) =>
      if u = 0 then [6 * j - 1, 1, 6 * j, 8 * j]
      else if u < 6 * j then
        if u % 3 = 0 then [(u + 6 * j - 1) % (6 * j), (u + 1) % (6 * j), 6 * j + u / 3]
        else [(u + 6 * j - 1) % (6 * j), (u + 1) % (6 * j)]
      else if u < 8 * j then [3 * (u - 6 * j)]
      else [0] :=
    Primrec₂.mk (Primrec.ite (Primrec.eq.comp Primrec.snd (Primrec.const 0)) hrow0
      (Primrec.ite (Primrec.nat_lt.comp Primrec.snd h6j)
        (Primrec.ite (Primrec.eq.comp (Primrec.nat_mod.comp Primrec.snd (Primrec.const 3))
          (Primrec.const 0)) hrow3 hrow2)
        (Primrec.ite (Primrec.nat_lt.comp Primrec.snd h8j) hrowLeaf (Primrec.const [0]))))
  have hL : Primrec markedAdjList :=
    Primrec.list_map
      (Primrec.list_range.comp
        (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 8) Primrec.id)
          (Primrec.const 1)))
      hrow
  exact hL.comp (Primrec.nat_add.comp Primrec.id (Primrec.const 1))

/-! ### Local view agreement between `C_3` and `D_j` (`main.tex:430`) -/

private def markedDistToZero (j u : ℕ) : ℕ :=
  if u < 6 * j then min u (6 * j - u)
  else if u < 8 * j then min (3 * (u - 6 * j)) (6 * j - 3 * (u - 6 * j)) + 1
  else 0

private def projMarkedToC3 (j : ℕ) (hj : 1 ≤ j) (u : Fin (markedRing j hj).size) :
    Fin (lollipopRing 3 (by omega)).size :=
  if u.val < 6 * j then ⟨u.val % 3, by have := lollipopRing_size 3 (by omega); omega⟩
  else ⟨3, by have := lollipopRing_size 3 (by omega); omega⟩

private theorem markedDistToZero_antipodal (j : ℕ) : markedDistToZero j (3 * j) = 3 * j := by
  dsimp only [markedDistToZero]
  split_ifs <;> omega

private theorem marked_local_followWalk_iff (j : ℕ) (hj : 1 ≤ j) :
    ∀ (w : List (ℕ × ℕ)) (u : Fin (markedRing j hj).size),
      u.val < 8 * j →
      w.length ≤ markedDistToZero j u.val →
      ((followWalk (markedRing j hj).toPortNumbering u w).isSome ↔
        (followWalk (lollipopRing 3 (by omega)).toPortNumbering
          (projMarkedToC3 j hj u) w).isSome) := by
  intro w
  induction w with
  | nil => intro u _ _; simp
  | cons s rest ih =>
    intro u hu8 hlen
    rcases s with ⟨p, q⟩
    have hdistPos : 0 < markedDistToZero j u.val := by simp at hlen; omega
    have hu0 : u.val ≠ 0 := by
      intro h
      rw [h] at hdistPos
      have h0lt : 0 < 6 * j := by omega
      simp [markedDistToZero, h0lt] at hdistPos
    let v := projMarkedToC3 j hj u
    have hdegEq : (markedRing j hj).toSimpleGraph.degree u =
        (lollipopRing 3 (by omega)).toSimpleGraph.degree v := by
      rw [markedRing_degree, lollipopRing_degree]
      dsimp only [v, projMarkedToC3]
      by_cases h6 : u.val < 6 * j
      · simp only [hu0, ↓reduceIte, h6]
        by_cases h3 : u.val % 3 = 0
        · simp [h3]
        · have hlt3 : u.val % 3 < 3 := Nat.mod_lt _ (by omega)
          simp [h3, hlt3]
      · simp only [hu0, ↓reduceIte, h6]
        rfl
    rw [followWalk_cons, followWalk_cons]
    by_cases hp : p < (markedRing j hj).toSimpleGraph.degree u
    · have hpv : p < (lollipopRing 3 (by omega)).toSimpleGraph.degree v := hdegEq ▸ hp
      rw [dite_eq_left_of_eq_true (eq_true hp), dite_eq_left_of_eq_true (eq_true hpv)]
      let u' := stepVertex (markedRing j hj).toPortNumbering u ⟨p, hp⟩
      let v' := stepVertex (lollipopRing 3 (by omega)).toPortNumbering v ⟨p, hpv⟩
      have hstepProps : u'.val < 8 * j ∧
          rest.length ≤ markedDistToZero j u'.val ∧
          projMarkedToC3 j hj u' = v' ∧
          (entryPort (markedRing j hj).toPortNumbering u ⟨p, hp⟩).val =
            (entryPort (lollipopRing 3 (by omega)).toPortNumbering v ⟨p, hpv⟩).val := by
        by_cases h6 : u.val < 6 * j
        · have hv_val : v.val = u.val % 3 := by simp [v, projMarkedToC3, h6]
          have hv_lt3 : v.val < 3 := by rw [hv_val]; exact Nat.mod_lt _ (by omega)
          have hdist_u : markedDistToZero j u.val = min u.val (6 * j - u.val) := by
            simp [markedDistToZero, h6]
          cases p with
          | zero =>
            have hu'_val : u'.val = (u.val + 6 * j - 1) % (6 * j) :=
              markedRing_stepVertex_zero j hj u h6 hp
            have hv'_val : v'.val = (v.val + 3 - 1) % 3 :=
              lollipopRing_stepVertex_zero 3 (by omega) v hv_lt3 hpv
            have hu'_lt6 : u'.val < 6 * j := by rw [hu'_val]; exact Nat.mod_lt _ (by omega)
            have hu'_eq : u'.val = u.val - 1 := by
              rw [hu'_val]
              have : u.val + 6 * j - 1 = (u.val - 1) + 6 * j := by omega
              rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            refine ⟨by omega, ?_, ?_, ?_⟩
            · simp only [markedDistToZero, hu'_lt6, ↓reduceIte]
              rw [hu'_eq]
              simp only [List.length_cons] at hlen
              omega
            · apply Fin.ext
              simp only [projMarkedToC3, hu'_lt6, ↓reduceIte]
              rw [hv'_val, hv_val, hu'_eq]
              omega
            · rw [markedRing_entryPort_zero j hj u h6 hp,
                lollipopRing_entryPort_zero 3 (by omega) v hv_lt3 hpv]
          | succ p' =>
            cases p' with
            | zero =>
              have hu'_val : u'.val = (u.val + 1) % (6 * j) :=
                markedRing_stepVertex_one j hj u h6 hp
              have hv'_val : v'.val = (v.val + 1) % 3 :=
                lollipopRing_stepVertex_one 3 (by omega) v hv_lt3 hpv
              have hu'_lt6 : u'.val < 6 * j := by rw [hu'_val]; exact Nat.mod_lt _ (by omega)
              refine ⟨by omega, ?_, ?_, ?_⟩
              · simp only [markedDistToZero, hu'_lt6, ↓reduceIte]
                simp only [List.length_cons] at hlen
                by_cases hlt : u.val + 1 < 6 * j
                · have hu'_eq : u'.val = u.val + 1 := by rw [hu'_val, Nat.mod_eq_of_lt hlt]
                  omega
                · have huEq : u.val + 1 = 6 * j := by omega
                  have hu'_eq : u'.val = 0 := by rw [hu'_val, huEq, Nat.mod_self]
                  omega
              · apply Fin.ext
                simp only [projMarkedToC3, hu'_lt6, ↓reduceIte]
                rw [hv'_val, hv_val, hu'_val]
                by_cases hlt : u.val + 1 < 6 * j
                · rw [Nat.mod_eq_of_lt hlt]; omega
                · have huEq : u.val + 1 = 6 * j := by omega
                  rw [huEq, Nat.mod_self]; omega
              · rw [markedRing_entryPort_one j hj u h6 hp,
                  lollipopRing_entryPort_one 3 (by omega) v hv_lt3 hpv]
            | succ p'' =>
              have hp''0 : p'' = 0 := by
                have hdegU : (markedRing j hj).toSimpleGraph.degree u ≤ 3 := by
                  rw [markedRing_degree]; split_ifs <;> omega
                omega
              subst hp''0
              have h3 : u.val % 3 = 0 := by
                rw [markedRing_degree] at hp
                simp only [hu0, ↓reduceIte, h6] at hp
                by_contra hne
                simp [hne] at hp
              have hv0 : v.val = 0 := by rw [hv_val, h3]
              have hu'_val : u'.val = 6 * j + u.val / 3 :=
                markedRing_stepVertex_two j hj u h6 h3 hp
              have hv'_val : v'.val = 3 := lollipopRing_stepVertex_two 3 (by omega) v hv0 hpv
              have hu'_lt8 : u'.val < 8 * j := by omega
              have hu'_nlt6 : ¬ u'.val < 6 * j := by omega
              refine ⟨hu'_lt8, ?_, ?_, ?_⟩
              · simp only [markedDistToZero, hu'_nlt6, hu'_lt8, ↓reduceIte]
                simp only [List.length_cons] at hlen
                omega
              · apply Fin.ext
                simp only [projMarkedToC3, hu'_nlt6, ↓reduceIte, hv'_val]
              · rw [markedRing_entryPort_two j hj u h6 h3 hp,
                  lollipopRing_entryPort_two 3 (by omega) v hv0 hpv]
        · have hv3 : v.val = 3 := by simp [v, projMarkedToC3, h6]
          have hp0 : p = 0 := by
            rw [markedRing_degree] at hp
            simp only [hu0, ↓reduceIte, h6] at hp
            omega
          subst hp0
          have hu'_val : u'.val = 3 * (u.val - 6 * j) :=
            markedRing_stepVertex_leaf j hj u (by omega) hu8 hp
          have hv'_val : v'.val = 0 := lollipopRing_stepVertex_leaf 3 (by omega) v hv3 hpv
          have hu'_lt6 : u'.val < 6 * j := by omega
          have hdist_u : markedDistToZero j u.val =
              min (3 * (u.val - 6 * j)) (6 * j - 3 * (u.val - 6 * j)) + 1 := by
            simp [markedDistToZero, h6, hu8]
          refine ⟨by omega, ?_, ?_, ?_⟩
          · simp only [markedDistToZero, hu'_lt6, ↓reduceIte]
            rw [hu'_val]
            simp only [List.length_cons] at hlen
            omega
          · apply Fin.ext
            simp only [projMarkedToC3, hu'_lt6, ↓reduceIte]
            rw [hv'_val, hu'_val]
            omega
          · rw [markedRing_entryPort_leaf j hj u (by omega) hu8 hp,
              lollipopRing_entryPort_leaf 3 (by omega) v hv3 hpv]
      rcases hstepProps with ⟨hu'8, hrestLen, hproj', hqEq⟩
      rw [hqEq]
      split_ifs with hq
      · change (followWalk (markedRing j hj).toPortNumbering u' rest).isSome = true ↔
          (followWalk (lollipopRing 3 (by omega)).toPortNumbering v' rest).isSome = true
        rw [← hproj']
        exact ih u' hu'8 hrestLen
      · rfl
    · have hnotv : ¬ p < (lollipopRing 3 (by omega)).toSimpleGraph.degree v := by omega
      rw [dite_eq_right_of_eq_false (eq_false hp), dite_eq_right_of_eq_false (eq_false hnotv)]
      rfl

/-- **Local view agreement (`main.tex:430`)**: for every `j ≥ 1` and every depth `d ≤ 3 * j`,
the depth-`d` truncated view from the degree-`3` vertex `0` of `C_3` equals the depth-`d`
truncated view from the antipodal vertex `3 * j` of `D_j`. -/
theorem truncatedView_lollipopRing_three_eq_markedRing (j : ℕ) (hj : 1 ≤ j) (d : ℕ)
    (hd : d ≤ 3 * j) :
    truncatedView (lollipopRing 3 (by omega)).toPortNumbering
        ⟨0, by rw [lollipopRing_size]; omega⟩ d =
      truncatedView (markedRing j hj).toPortNumbering
        ⟨3 * j, by rw [markedRing_size]; omega⟩ d := by
  rw [truncatedView_eq_iff_allWalksView_eq]
  ext w
  simp only [mem_allWalksView_iff]
  refine and_congr_right fun hwLen => ?_
  have hproj : projMarkedToC3 j hj ⟨3 * j, by rw [markedRing_size]; omega⟩ =
      ⟨0, by rw [lollipopRing_size]; omega⟩ := by
    apply Fin.ext
    simp only [projMarkedToC3, show 3 * j < 6 * j by omega, ↓reduceIte]
    omega
  have hiff := marked_local_followWalk_iff j hj w ⟨3 * j, by rw [markedRing_size]; omega⟩
    (show (3 * j : ℕ) < 8 * j by omega)
    (by dsimp only; rw [markedDistToZero_antipodal]; omega)
  rw [hproj] at hiff
  exact hiff.symm

end Papers.arxiv_2303_10394

end
