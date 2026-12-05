module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zeev Nutov, Dawod Kahba, "A
   1.5-pproximation algorithms for activating 2 disjoint $st$-paths", arXiv:2307.12646,
   https://arxiv.org/abs/2307.12646. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_12646.Defs
import Papers.arxiv_2307_12646.Connectivity
import TauCeti.Combinatorics.Graph.Connectivity.Walk.Maps

/-!
# Section 3 (Theory): Dynamic programming structure for 3-Cost Hamiltonian 2-DP Augmentation

Formalizes the complete combinatorial and dynamic programming theory of Section 3 (lines 427–667)
of Zeev Nutov and Dawod Kahba, *A 1.5-approximation algorithm for activating 2 disjoint
$st$-paths* (`arXiv:2307.12646`):

* **Vertex-cut characterization** (`hasTwoIDPFrom_iff_coversVerts`): using $k = 2$ vertex-Menger
  (`hasTwoInternallyDisjointPaths_of_path_ge_two`), `P ∪ F` contains two internally disjoint
  `(j - 1, n)`-paths (`1 ≤ j < n`) iff every internal vertex `z ∈ {j, ..., n - 1}` is strictly
  spanned by some edge `(x, y) ∈ F` (`x < z < y`).
* **Family `FF_{i, j}`** (`ThreeCostInstance.FamilyF`, Def. lines 438–447) and **Lemma 3**:
  `familyF_iff` characterizing `F ∈ FF_{i, j}` recursively into singleton
  `{(x, n)}` vs. `{(x, y)} ∪ F'` with `i ≤ x < j < y < n` and `F' ∈ FF_{j, y}`, plus the ordered
  edge-sequence consequence (lines 480–488, `familyF_exists_ordered_seq`).
* **Forced cost `α_F(l_i, l_j)`** (`forcedCost`) and **Corollary 4**:
  `totalCost_le_forcedCost` and `forcedCost_eq_totalCost_iff`.
* **DP table values `f(i, j, l_i, l_j)`** (`dpVal`) and **Lemma 5 (lines 527–543)**:
  `optVal_eq_iInf_dpVal` (`opt = min_{l_0 ∈ L_0, l_1 ∈ L_1} f(0, 1, l_0, l_1)` for `n ≥ 2`), plus
  the `n = 1` base case (`isFeasible_of_n_eq_one`).
* **`β_e`, `g`, `h`**, **Lemma 6**: `forcedCost_eq_of_first_edge`,
  **Lemma 7**: `dpH_eq_iInf_nonSingleton`, and **DP recurrence**:
  `dpVal_eq_min`, together with the `j = n - 1` and `j = n - 2` boundary formulas (lines 645–665).

## Main results

* `ThreeCostInstance.hasTwoIDPFrom_iff_coversVerts`: vertex-covering characterization of 2-DP
  connectivity along a Hamiltonian path.
* `ThreeCostInstance.familyF_iff`: Lemma `\label{l:F}`.
* `ThreeCostInstance.forcedCost_eq_totalCost_iff`: Corollary `\label{c:al}`.
* `ThreeCostInstance.optVal_eq_iInf_dpVal`: Lemma (lines 527–543).
* `ThreeCostInstance.forcedCost_eq_of_first_edge`: Lemma `\label{l:e}`.
* `ThreeCostInstance.dpH_eq_iInf_nonSingleton`: Lemma `\label{l:F*}`.
* `ThreeCostInstance.dpVal_eq_min`: recurrence `\label{e:rec}`.
-/

public section

namespace Papers.arxiv_2307_12646

open Graph Graph.Walk

namespace ThreeCostInstance

/-! ### Candidate activation levels `L_v` -/

/-- All candidate activation levels at vertex `v` in a `ThreeCostInstance`, always including `0`. -/
def levelsAt (I : ThreeCostInstance) (v : ℕ) : List ℕ :=
  0 :: (I.edges.filter fun e => e.u == v || e.v == v).map fun e => e.costAt v

/-- `0` always lies in `I.levelsAt v`. -/
@[simp]
theorem zero_mem_levelsAt (I : ThreeCostInstance) (v : ℕ) : 0 ∈ I.levelsAt v := by
  simp [levelsAt]

/-- Membership characterization for `I.levelsAt v`. -/
theorem mem_levelsAt {I : ThreeCostInstance} {v l : ℕ} :
    l ∈ I.levelsAt v ↔ l = 0 ∨ ∃ e ∈ I.edges, (e.u = v ∨ e.v = v) ∧ e.costAt v = l := by
  simp [levelsAt, and_assoc]

/-- Every activation level `I.levelAt F v` belongs to `I.levelsAt v.val`. -/
theorem mem_levelsAt_of_levelAt (I : ThreeCostInstance)
    (F : Finset (Fin I.edges.length)) (v : Fin (I.n + 1)) :
    I.levelAt F v ∈ I.levelsAt v.val := by
  by_cases h0 : I.levelAt F v = 0
  · rw [h0]; exact I.zero_mem_levelsAt v.val
  · have hex : ∃ i ∈ F, (I.edges[i]).costAt v.val = I.levelAt F v := by
      by_contra hall
      push Not at hall
      have hle : I.levelAt F v ≤ I.levelAt F v - 1 := by
        rw [I.levelAt_le_iff]
        intro i hi
        have h1 := I.costAt_le_levelAt hi v
        have h2 := hall i hi
        omega
      omega
    obtain ⟨i, _, heq⟩ := hex
    have hcost_pos : (I.edges[i]).costAt v.val ≠ 0 := by omega
    have hinc : I.edges[i].u == v.val || I.edges[i].v == v.val := by
      rcases (I.edges[i]).eq_u_or_eq_v_of_costAt_ne_zero hcost_pos with h1 | h2
      · simp [h1]
      · simp [h2]
    simp only [levelsAt, List.mem_cons]
    right
    exact List.mem_map.2 ⟨I.edges[i], List.mem_filter.2 ⟨List.getElem_mem i.isLt, hinc⟩, heq⟩

/-- `levelAt` of `insert e F` is the maximum of `(I.edges[e]).costAt v` and `I.levelAt F v`. -/
theorem levelAt_insert (I : ThreeCostInstance) (e : Fin I.edges.length)
    (F : Finset (Fin I.edges.length)) (v : Fin (I.n + 1)) :
    I.levelAt (insert e F) v = max ((I.edges[e]).costAt v.val) (I.levelAt F v) := by
  apply le_antisymm
  · rw [I.levelAt_le_iff]
    intro i hi
    rcases Finset.mem_insert.1 hi with rfl | hiF
    · exact le_max_left _ _
    · exact (I.costAt_le_levelAt hiF v).trans (le_max_right _ _)
  · exact max_le (I.costAt_le_levelAt (Finset.mem_insert_self e F) v)
      (I.levelAt_mono (Finset.subset_insert e F) v)

/-- `levelAt` of a singleton `{e}` equals `(I.edges[e]).costAt v.val`. -/
@[simp]
theorem levelAt_singleton (I : ThreeCostInstance) (e : Fin I.edges.length) (v : Fin (I.n + 1)) :
    I.levelAt {e} v = (I.edges[e]).costAt v.val := by
  apply le_antisymm
  · rw [I.levelAt_le_iff]
    intro i hi
    rw [Finset.mem_singleton] at hi
    subst hi
    exact le_rfl
  · exact I.costAt_le_levelAt (Finset.mem_singleton_self e) v

/-! ### Vertex-cut characterization of two internally disjoint `(j - 1, n)`-paths -/

/-- `F` covers every internal vertex `z ∈ {j, ..., n - 1}` if each such `z` is strictly spanned
by some edge `(u, v) ∈ F` (`u < z < v`). -/
def CoversVerts (I : ThreeCostInstance) (F : Finset (Fin I.edges.length)) (j : ℕ) : Prop :=
  ∀ z, j ≤ z → z < I.n → ∃ e ∈ F, I.edges[e].u < z ∧ z < I.edges[e].v

/-- Semantic characterization of `CoversVerts`. -/
theorem coversVerts_iff (I : ThreeCostInstance) (F : Finset (Fin I.edges.length)) (j : ℕ) :
    I.CoversVerts F j ↔ ∀ z, j ≤ z → z < I.n → ∃ e ∈ F, I.edges[e].u < z ∧ z < I.edges[e].v :=
  Iff.rfl

/-- Monotonicity of `CoversVerts` in `F`. -/
theorem CoversVerts.mono {I : ThreeCostInstance} {F₁ F₂ : Finset (Fin I.edges.length)} {j : ℕ}
    (hsub : F₁ ⊆ F₂) (h : I.CoversVerts F₁ j) : I.CoversVerts F₂ j :=
  fun z hz1 hz2 => let ⟨e, he, h1, h2⟩ := h z hz1 hz2; ⟨e, hsub he, h1, h2⟩

/-- Explicit simple path along `P` from `a` to `a + d` (`a + d ≤ I.n`) in `I.toAugGraph F`. -/
private def hamWalk (I : ThreeCostInstance) (F : Set (Fin I.edges.length))
    (a : ℕ) : (d : ℕ) → (h : a + d ≤ I.n) →
    (I.toAugGraph F).Walk ⟨a, by omega⟩ ⟨a + d, by omega⟩
  | 0, _ => Graph.Walk.nil
  | d + 1, h =>
    have hlink : (I.toAugGraph F).IsLink (Sum.inl ⟨a + d, by omega⟩)
        ⟨a + d, by omega⟩ ⟨a + (d + 1), by omega⟩ :=
      (I.toAugGraph_isLink_inl F ⟨a + d, by omega⟩ _ _).2 (Or.inl ⟨rfl, rfl⟩)
    (hamWalk I F a d (by omega)).append
      (Graph.Walk.cons (Sum.inl ⟨a + d, by omega⟩) hlink Graph.Walk.nil)

private theorem hamWalk_length (I : ThreeCostInstance) (F : Set (Fin I.edges.length))
    (a : ℕ) : ∀ (d : ℕ) (h : a + d ≤ I.n), (hamWalk I F a d h).length = d
  | 0, _ => by simp [hamWalk]
  | d + 1, h => by simp [hamWalk, hamWalk_length I F a d (by omega)]

private theorem mem_support_hamWalk_iff (I : ThreeCostInstance) (F : Set (Fin I.edges.length))
    (a : ℕ) : ∀ (d : ℕ) (h : a + d ≤ I.n) (w : Fin (I.n + 1)),
    w ∈ (hamWalk I F a d h).support ↔ a ≤ w.val ∧ w.val ≤ a + d
  | 0, _, w => by
    simp only [hamWalk, Graph.Walk.support_nil, List.mem_singleton, Fin.ext_iff]
    omega
  | d + 1, h, w => by
    simp only [hamWalk, Graph.Walk.support_append, Graph.Walk.support_cons, Graph.Walk.support_nil,
      List.tail_cons, List.mem_append, List.mem_singleton, Fin.ext_iff,
      mem_support_hamWalk_iff I F a d (by omega) w]
    omega

private theorem hamWalk_isPath (I : ThreeCostInstance) (F : Set (Fin I.edges.length))
    (a : ℕ) : ∀ (d : ℕ) (h : a + d ≤ I.n), (hamWalk I F a d h).IsPath
  | 0, _ => by rw [Graph.Walk.isPath_def]; simp [hamWalk]
  | d + 1, h => by
    rw [Graph.Walk.isPath_def, hamWalk, Graph.Walk.support_append, Graph.Walk.support_cons,
      Graph.Walk.support_nil, List.tail_cons, List.nodup_append]
    refine ⟨(Graph.Walk.isPath_def _).1 (hamWalk_isPath I F a d (by omega)), by simp, ?_⟩
    intro x hx y hy heq
    simp only [List.mem_singleton] at hy
    subst hy
    rw [mem_support_hamWalk_iff] at hx
    have : x.val = a + (d + 1) := congrArg Fin.val heq
    omega

private theorem hamWalk_reachable_deleteVerts (I : ThreeCostInstance) (F : Set (Fin I.edges.length))
    {a b : ℕ} (ha : a ≤ I.n) (hb : b ≤ I.n) {z : Fin (I.n + 1)}
    (havoid : ∀ w, min a b ≤ w → w ≤ max a b → w ≠ z.val) :
    ((I.toAugGraph F).deleteVerts {z}).Reachable ⟨a, by omega⟩ ⟨b, by omega⟩ := by
  rw [reachable_deleteVerts_iff_exists_walk]
  rcases le_total a b with hab | hba
  · have hbd : (⟨a + (b - a), by omega⟩ : Fin (I.n + 1)) = ⟨b, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    rw [← hbd]
    refine ⟨hamWalk I F a (b - a) (by omega), by simp, fun w hw hmem => ?_⟩
    rw [mem_support_hamWalk_iff] at hw
    simp only [Set.mem_singleton_iff] at hmem
    exact havoid w.val (by omega) (by omega) (congrArg Fin.val hmem)
  · have had : (⟨b + (a - b), by omega⟩ : Fin (I.n + 1)) = ⟨a, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    rw [← had]
    refine ⟨(hamWalk I F b (a - b) (by omega)).reverse, by simp, fun w hw hmem => ?_⟩
    rw [Graph.Walk.support_reverse, List.mem_reverse, mem_support_hamWalk_iff] at hw
    simp only [Set.mem_singleton_iff] at hmem
    exact havoid w.val (by omega) (by omega) (congrArg Fin.val hmem)

/-- $k = 2$ Menger cut characterization for `P ∪ F`: for any `1 ≤ j < I.n`, `P ∪ F` contains two
internally disjoint `(j - 1, n)`-paths if and only if `I.CoversVerts F j`. -/
theorem hasTwoIDPFrom_iff_coversVerts {I : ThreeCostInstance} (hI : I.Valid)
    (F : Finset (Fin I.edges.length)) {j : ℕ} (hj1 : 1 ≤ j) (hjn : j < I.n) :
    HasTwoInternallyDisjointPaths (I.toAugGraph (F : Set (Fin I.edges.length)))
      ⟨j - 1, by omega⟩ ⟨I.n, Nat.lt_succ_self I.n⟩ ↔ I.CoversVerts F j := by
  set G := I.toAugGraph (F : Set (Fin I.edges.length))
  constructor
  · intro h2dp z hzj hzn
    have hreach := HasTwoInternallyDisjointPaths.reachable_deleteVerts (by simp [G]) h2dp
      (z := ⟨z, by omega⟩)
      (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
      (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
    rw [reachable_deleteVerts_iff_exists_walk] at hreach
    obtain ⟨w, -, havoid⟩ := hreach
    have hcross : ∀ {a b : Fin (I.n + 1)} (p : G.Walk a b),
        (∀ v ∈ p.support, v ≠ ⟨z, by omega⟩) → a.val < z → z < b.val →
        ∃ e ∈ F, I.edges[e].u < z ∧ z < I.edges[e].v := by
      intro a b p hp ha hb
      induction p with
      | @nil x => omega
      | @cons x y t e he p ih =>
        have hxz : x.val ≠ z := fun h => hp x (by simp) (Fin.ext h)
        have hyz : y.val ≠ z := fun h => hp y (by simp) (Fin.ext h)
        by_cases hy : y.val < z
        · exact ih (fun v hv => hp v (by simp [hv])) hy hb
        · have hygt : z < y.val := by omega
          cases e with
          | inl k =>
            rw [I.toAugGraph_isLink_inl] at he
            rcases he with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
          | inr i =>
            rw [I.toAugGraph_isLink_inr] at he
            have hval := hI.edges_valid I.edges[i] (List.getElem_mem i.isLt)
            refine ⟨i, he.1, ?_⟩
            rcases he.2 with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
    exact hcross w (fun v hv hmem => havoid v hv hmem) (by dsimp; omega) hzn
  · intro hcov
    let d := I.n - (j - 1)
    have hnd : (⟨(j - 1) + d, by omega⟩ : Fin (I.n + 1)) = ⟨I.n, Nat.lt_succ_self I.n⟩ :=
      Fin.ext (by dsimp; omega)
    rw [← hnd]
    have hP := hamWalk_isPath I (F : Set (Fin I.edges.length)) (j - 1) d (by omega)
    have hPlen : 2 ≤ (hamWalk I (F : Set (Fin I.edges.length)) (j - 1) d (by omega)).length := by
      rw [hamWalk_length]; omega
    refine hasTwoInternallyDisjointPaths_of_path_ge_two (hamWalk I _ (j - 1) d (by omega))
      hP hPlen ?_
    intro z hz_sup hzs hzt
    rw [mem_support_hamWalk_iff] at hz_sup
    have hzs' : z.val ≠ j - 1 := fun h => hzs (Fin.ext h)
    have hzt' : z.val ≠ (j - 1) + d := fun h => hzt (Fin.ext h)
    have hzj : j ≤ z.val := by omega
    have hzn : z.val < I.n := by omega
    obtain ⟨e, heF, heu, hev⟩ := hcov z.val hzj hzn
    have hval := hI.edges_valid I.edges[e] (List.getElem_mem e.isLt)
    have h1 := hamWalk_reachable_deleteVerts I (F : Set (Fin I.edges.length))
      (a := j - 1) (b := I.edges[e].u) (by omega) (by omega) (z := z) fun w _ hw2 => by omega
    have h2 := hamWalk_reachable_deleteVerts I (F : Set (Fin I.edges.length))
      (a := I.edges[e].v) (b := (j - 1) + d) (by omega) (by omega) (z := z) fun w hw1 _ => by omega
    have hmid : (G.deleteVerts {z}).IsLink (Sum.inr e)
        ⟨I.edges[e].u, by omega⟩ ⟨I.edges[e].v, by omega⟩ := by
      rw [Graph.deleteVerts_isLink]
      refine ⟨(I.toAugGraph_isLink_inr _ _ _ _).2 ⟨heF, Or.inl ⟨rfl, rfl⟩⟩, ?_, ?_⟩
      · intro h; simp only [Set.mem_singleton_iff] at h
        have hzu : I.edges[e].u = z.val := congrArg Fin.val h
        omega
      · intro h; simp only [Set.mem_singleton_iff] at h
        have hzv : I.edges[e].v = z.val := congrArg Fin.val h
        omega
    exact (h1.trans hmid.reachable).trans h2

/-- For `2 ≤ I.n`, `I.IsFeasible F` is equivalent to `I.CoversVerts F 1`. -/
theorem isFeasible_iff_coversVerts {I : ThreeCostInstance} (hI : I.Valid) (hn : 2 ≤ I.n)
    (F : Finset (Fin I.edges.length)) :
    I.IsFeasible F ↔ I.CoversVerts F 1 := by
  rw [I.isFeasible_iff]
  exact hasTwoIDPFrom_iff_coversVerts hI F le_rfl (by omega)

/-- For `I.n = 1`, `I.IsFeasible F` is equivalent to `F.Nonempty` (since every valid edge connects
`0` to `1`, giving a second edge-disjoint `(0, 1)`-path alongside `P`). -/
theorem isFeasible_of_n_eq_one {I : ThreeCostInstance} (hI : I.Valid) (hn : I.n = 1)
    (F : Finset (Fin I.edges.length)) :
    I.IsFeasible F ↔ F.Nonempty := by
  rw [I.isFeasible_iff, hasTwoInternallyDisjointPaths_iff]
  constructor
  · intro hF
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    subst hemp
    obtain ⟨p, q, -, -, hed, -⟩ := hF
    have hmem0 : ∀ {a b : Fin (I.n + 1)}
        (w : (I.toAugGraph
          ((∅ : Finset (Fin I.edges.length)) : Set (Fin I.edges.length))).Walk a b),
        a.val = 0 → b.val = I.n →
        (Sum.inl ⟨0, by omega⟩ : Fin I.n ⊕ Fin I.edges.length) ∈ w.edges := by
      intro a b w ha hb
      cases w with
      | nil => omega
      | @cons _ z _ e he rest =>
        cases e with
        | inl k =>
          have hk : k = ⟨0, by omega⟩ := Fin.ext (by omega)
          subst hk; simp
        | inr i =>
          rw [I.toAugGraph_isLink_inr] at he
          exact (Finset.notMem_empty i (Finset.mem_coe.1 he.1)).elim
    exact hed (hmem0 p rfl rfl) (hmem0 q rfl rfl)
  · rintro ⟨e, heF⟩
    have hval := hI.edges_valid I.edges[e] (List.getElem_mem e.isLt)
    have heu : I.edges[e].u = 0 := by omega
    have hev : I.edges[e].v = I.n := by omega
    set G := I.toAugGraph (F : Set (Fin I.edges.length))
    have h1 : G.IsLink (Sum.inl ⟨0, by omega⟩) ⟨0, Nat.zero_lt_succ I.n⟩
        ⟨I.n, Nat.lt_succ_self I.n⟩ :=
      (I.toAugGraph_isLink_inl _ _ _ _).2 (Or.inl ⟨rfl, by omega⟩)
    have h2 : G.IsLink (Sum.inr e) ⟨0, Nat.zero_lt_succ I.n⟩ ⟨I.n, Nat.lt_succ_self I.n⟩ :=
      (I.toAugGraph_isLink_inr _ _ _ _).2 ⟨heF, Or.inl ⟨heu.symm, hev.symm⟩⟩
    let p : G.Walk ⟨0, Nat.zero_lt_succ I.n⟩ ⟨I.n, Nat.lt_succ_self I.n⟩ :=
      Graph.Walk.cons (Sum.inl ⟨0, by omega⟩) h1 Graph.Walk.nil
    let q : G.Walk ⟨0, Nat.zero_lt_succ I.n⟩ ⟨I.n, Nat.lt_succ_self I.n⟩ :=
      Graph.Walk.cons (Sum.inr e) h2 Graph.Walk.nil
    refine ⟨p, q, ?_, ?_, ?_, ?_⟩
    · rw [Graph.Walk.isPath_def]; dsimp only [p]
      rw [Graph.Walk.support_cons, Graph.Walk.support_nil]
      simp [Fin.ext_iff, hn]
    · rw [Graph.Walk.isPath_def]; dsimp only [q]
      rw [Graph.Walk.support_cons, Graph.Walk.support_nil]
      simp [Fin.ext_iff, hn]
    · dsimp only [p, q]
      rw [Graph.Walk.edges_cons, Graph.Walk.edges_nil, Graph.Walk.edges_cons, Graph.Walk.edges_nil]
      simp
    · rw [Graph.Walk.internallyDisjoint_def]
      intro v hv _
      dsimp only [p] at hv
      rw [Graph.Walk.support_cons, Graph.Walk.support_nil] at hv
      simpa using hv

/-! ### Family `FF_{i, j}` (Def. lines 438–447) and Lemma 3 -/

/-- The family `FF_{i, j}` (`0 ≤ i < j < n`, Def. lines 438–447): inclusion-minimal edge sets `F`
such that `P ∪ F` contains two internally disjoint `(j - 1, n)`-paths and every edge `(x, y) ∈ F`
satisfies `x ≥ i`. -/
def FamilyF (I : ThreeCostInstance) (i j : ℕ) (F : Finset (Fin I.edges.length)) : Prop :=
  ∃ (_ : i < j) (hjn : j < I.n),
    HasTwoInternallyDisjointPaths (I.toAugGraph (F : Set (Fin I.edges.length)))
      ⟨j - 1, by omega⟩ ⟨I.n, Nat.lt_succ_self I.n⟩ ∧
    (∀ F' ⊂ F, ¬ HasTwoInternallyDisjointPaths (I.toAugGraph (F' : Set (Fin I.edges.length)))
      ⟨j - 1, by omega⟩ ⟨I.n, Nat.lt_succ_self I.n⟩) ∧
    (∀ e ∈ F, i ≤ I.edges[e].u)

/-- Cut-covering reformulation of `FamilyF`. -/
theorem familyF_iff_coversVerts {I : ThreeCostInstance} (hI : I.Valid) {i j : ℕ}
    (hij : i < j) (hjn : j < I.n) (F : Finset (Fin I.edges.length)) :
    I.FamilyF i j F ↔
      I.CoversVerts F j ∧ (∀ e ∈ F, ¬ I.CoversVerts (F.erase e) j) ∧
      (∀ e ∈ F, i ≤ I.edges[e].u) := by
  have hj1 : 1 ≤ j := by omega
  unfold FamilyF
  constructor
  · intro hF
    obtain ⟨_, _, h2dp, hmin, hlb⟩ := hF
    refine ⟨(hasTwoIDPFrom_iff_coversVerts hI F hj1 hjn).1 h2dp, fun e heF hcov => ?_, hlb⟩
    exact hmin (F.erase e) (Finset.erase_ssubset heF)
      ((hasTwoIDPFrom_iff_coversVerts hI _ hj1 hjn).2 hcov)
  · rintro ⟨hcov, hmin, hlb⟩
    refine ⟨hij, hjn, (hasTwoIDPFrom_iff_coversVerts hI F hj1 hjn).2 hcov,
      fun F' hss h2dp => ?_, hlb⟩
    obtain ⟨e, heF, heF'⟩ := Finset.exists_of_ssubset hss
    have hsub : F' ⊆ F.erase e := Finset.subset_erase.2 ⟨hss.subset, heF'⟩
    exact hmin e heF (((hasTwoIDPFrom_iff_coversVerts hI F' hj1 hjn).1 h2dp).mono hsub)

/-- Every feasible solution for `2 ≤ I.n` contains an inclusion-minimal subset in
`FamilyF I 0 1`. -/
theorem exists_subset_familyF_zero_one {I : ThreeCostInstance} (hI : I.Valid) (hn : 2 ≤ I.n)
    {F : Finset (Fin I.edges.length)} (hF : I.IsFeasible F) :
    ∃ F' ⊆ F, I.FamilyF 0 1 F' := by
  suffices hgen : ∀ k (S : Finset (Fin I.edges.length)), S.card ≤ k → I.CoversVerts S 1 →
      ∃ F' ⊆ S, I.FamilyF 0 1 F' by
    exact hgen F.card F le_rfl ((isFeasible_iff_coversVerts hI hn F).1 hF)
  intro k
  induction k with
  | zero =>
    intro S hcard hcov
    have hS : S = ∅ := Finset.card_eq_zero.1 (Nat.eq_zero_of_le_zero hcard)
    subst hS
    obtain ⟨e, he, -, -⟩ := hcov 1 le_rfl (by omega)
    exact (Finset.notMem_empty e he).elim
  | succ k ih =>
    intro S hcard hcov
    by_cases hmin : ∀ e ∈ S, ¬ I.CoversVerts (S.erase e) 1
    · exact ⟨S, Finset.Subset.refl _, (familyF_iff_coversVerts hI (by omega) (by omega) S).2
        ⟨hcov, hmin, fun _ _ => Nat.zero_le _⟩⟩
    · push Not at hmin
      obtain ⟨e, heS, hcov'⟩ := hmin
      have hcard' : (S.erase e).card ≤ k := by
        rw [Finset.card_erase_of_mem heS]; omega
      obtain ⟨F', hF'sub, hfam⟩ := ih (S.erase e) hcard' hcov'
      exact ⟨F', hF'sub.trans (Finset.erase_subset e S), hfam⟩

/-- **Lemma 3**: `F ∈ FF_{i, j}` if and only if there exists an edge `e` with
`i ≤ e.u < j` such that either:
(i) `F = {e}` with `e.v = n`, or
(ii) `F = insert e F'` with `j < e.v < n` and `F' ∈ FF_{j, e.v}` (and `e ∉ F'`).
Moreover, the two cases are mutually exclusive. -/
theorem familyF_iff {I : ThreeCostInstance} (hI : I.Valid) {i j : ℕ}
    (hij : i < j) (hjn : j < I.n) (F : Finset (Fin I.edges.length)) :
    I.FamilyF i j F ↔
      ∃ e : Fin I.edges.length, i ≤ I.edges[e].u ∧ I.edges[e].u < j ∧
        ((F = {e} ∧ I.edges[e].v = I.n) ∨
         (j < I.edges[e].v ∧ I.edges[e].v < I.n ∧
           ∃ F' : Finset (Fin I.edges.length),
             e ∉ F' ∧ F = insert e F' ∧ I.FamilyF j I.edges[e].v F')) := by
  rw [familyF_iff_coversVerts hI hij hjn]
  constructor
  · rintro ⟨hcov, hmin, hlb⟩
    obtain ⟨e, heF, heu, hev⟩ := hcov j le_rfl hjn
    have hval := hI.edges_valid I.edges[e] (List.getElem_mem e.isLt)
    refine ⟨e, hlb e heF, heu, ?_⟩
    by_cases hvn : I.edges[e].v = I.n
    · left
      refine ⟨?_, hvn⟩
      apply Finset.Subset.antisymm
      · intro e' he'F
        by_contra hne
        rw [Finset.mem_singleton] at hne
        have he_in : e ∈ F.erase e' := Finset.mem_erase.2 ⟨Ne.symm hne, heF⟩
        refine hmin e' he'F fun z hzj hzn => ⟨e, he_in, by omega, by omega⟩
      · exact Finset.singleton_subset_iff.2 heF
    · right
      have hlt : I.edges[e].v < I.n := by omega
      refine ⟨hev, hlt, F.erase e, Finset.notMem_erase e F, (Finset.insert_erase heF).symm, ?_⟩
      rw [familyF_iff_coversVerts hI hev hlt]
      refine ⟨?_, ?_, ?_⟩
      · intro z hzy hzn
        obtain ⟨e', he'F, h1, h2⟩ := hcov z (by omega) hzn
        have hne : e' ≠ e := by rintro rfl; omega
        exact ⟨e', Finset.mem_erase.2 ⟨hne, he'F⟩, h1, h2⟩
      · intro e' he' hcov'
        rcases Finset.mem_erase.1 he' with ⟨hne, he'F⟩
        refine hmin e' he'F fun z hzj hzn => ?_
        by_cases hzy : z < I.edges[e].v
        · exact ⟨e, Finset.mem_erase.2 ⟨Ne.symm hne, heF⟩, by omega, hzy⟩
        · obtain ⟨e'', he'', h1, h2⟩ := hcov' z (by omega) hzn
          have he''_in : e'' ∈ F.erase e' := by
            have := Finset.mem_erase.1 he''
            exact Finset.mem_erase.2 ⟨this.1, (Finset.mem_erase.1 this.2).2⟩
          exact ⟨e'', he''_in, h1, h2⟩
      · intro e' he'
        rcases Finset.mem_erase.1 he' with ⟨hne, he'F⟩
        by_contra hlt_j
        push Not at hlt_j
        rcases le_total I.edges[e'].v I.edges[e].v with hle | hle
        · refine hmin e' he'F fun z hzj hzn => ?_
          obtain ⟨e'', he''F, h1, h2⟩ := hcov z hzj hzn
          by_cases heq : e'' = e'
          · subst heq
            exact ⟨e, Finset.mem_erase.2 ⟨Ne.symm hne, heF⟩, by omega, by omega⟩
          · exact ⟨e'', Finset.mem_erase.2 ⟨heq, he''F⟩, h1, h2⟩
        · refine hmin e heF fun z hzj hzn => ?_
          obtain ⟨e'', he''F, h1, h2⟩ := hcov z hzj hzn
          by_cases heq : e'' = e
          · subst heq
            exact ⟨e', Finset.mem_erase.2 ⟨hne, he'F⟩, by omega, by omega⟩
          · exact ⟨e'', Finset.mem_erase.2 ⟨heq, he''F⟩, h1, h2⟩
  · rintro ⟨e, heu_ge, heu_lt, ⟨rfl, hvn⟩ | ⟨hev_gt, hev_lt, F', he_not, rfl, hfam'⟩⟩
    · refine ⟨fun z hzj hzn => ⟨e, Finset.mem_singleton_self e, by omega, by omega⟩, ?_, ?_⟩
      · intro e' he' hcov'
        rw [Finset.mem_singleton] at he'
        subst he'
        obtain ⟨e'', he'', -, -⟩ := hcov' j le_rfl hjn
        simp at he''
      · intro e' he'
        rw [Finset.mem_singleton] at he'
        subst he'
        exact heu_ge
    · rw [familyF_iff_coversVerts hI hev_gt hev_lt] at hfam'
      rcases hfam' with ⟨hcov', hmin', hlb'⟩
      refine ⟨?_, ?_, ?_⟩
      · intro z hzj hzn
        by_cases hzy : z < I.edges[e].v
        · exact ⟨e, Finset.mem_insert_self e F', by omega, hzy⟩
        · obtain ⟨e', he'F', h1, h2⟩ := hcov' z (by omega) hzn
          exact ⟨e', Finset.mem_insert_of_mem he'F', h1, h2⟩
      · intro e' he' hcov_er
        rcases Finset.mem_insert.1 he' with rfl | he'F'
        · rw [Finset.erase_insert he_not] at hcov_er
          obtain ⟨e'', he''F', h1, -⟩ := hcov_er j le_rfl hjn
          have := hlb' e'' he''F'
          omega
        · refine hmin' e' he'F' fun z hzy hzn => ?_
          obtain ⟨e'', he''_er, h1, h2⟩ := hcov_er z (by omega) hzn
          rcases Finset.mem_erase.1 he''_er with ⟨hne, he''_ins⟩
          rcases Finset.mem_insert.1 he''_ins with rfl | he''F'
          · omega
          · exact ⟨e'', Finset.mem_erase.2 ⟨hne, he''F'⟩, h1, h2⟩
      · intro e' he'
        rcases Finset.mem_insert.1 he' with rfl | he'F'
        · exact heu_ge
        · have := hlb' e' he'F'; omega

/-- Uniqueness of the first edge in `F ∈ FF_{i, j}`: `e` is the unique edge of `F` with
`e.u < j`. -/
theorem familyF_unique_first_edge {I : ThreeCostInstance} (hI : I.Valid) {i j : ℕ}
    {F : Finset (Fin I.edges.length)} (hF : I.FamilyF i j F)
    {e₁ e₂ : Fin I.edges.length} (h1 : e₁ ∈ F) (hu1 : I.edges[e₁].u < j)
    (h2 : e₂ ∈ F) (hu2 : I.edges[e₂].u < j) : e₁ = e₂ := by
  have hij := hF.1
  have hjn := hF.2.1
  obtain ⟨e, -, heu, ⟨rfl, -⟩ | ⟨-, -, F', -, rfl, hfam'⟩⟩ := (familyF_iff hI hij hjn F).1 hF
  · rw [Finset.mem_singleton] at h1 h2; exact h1.trans h2.symm
  · rcases Finset.mem_insert.1 h1 with rfl | h1'
    · rcases Finset.mem_insert.1 h2 with rfl | h2'
      · rfl
      · have := hfam'.2.2.2.2 e₂ h2'; omega
    · have := hfam'.2.2.2.2 e₁ h1'; omega

/-- **Consequence of Lemma 3 (lines 480–488)**: every `F ∈ FF_{i, j}` admits a duplicate-free list
ordering `[e₀, ..., e_q]` with `i ≤ e₀.u < j`, `e_q.v = n`, and for every `k < q`:
- `e_k.u < e_{k+1}.u < e_k.v < e_{k+1}.v` (strictly interleaving),
- and for `k + 2 ≤ q`: `e_k.v ≤ e_{k+2}.u` (non-overlapping two steps apart),
matching `0 = v_0 < v_1 < v_2 ≤ v_3 < v_4 ≤ v_5 < ⋯ < v_{2q+1} = n` when `(i, j) = (0, 1)`. -/
theorem familyF_exists_ordered_seq {I : ThreeCostInstance} (hI : I.Valid) :
    ∀ {i j : ℕ} {F : Finset (Fin I.edges.length)}, I.FamilyF i j F →
      ∃ L : List (Fin I.edges.length),
        L.Nodup ∧ L.toFinset = F ∧ L ≠ [] ∧
        (∀ h : 0 < L.length, i ≤ I.edges[L[0]'h].u ∧ I.edges[L[0]'h].u < j) ∧
        (∀ h : 0 < L.length, I.edges[L[L.length - 1]'(by omega)].v = I.n) ∧
        (∀ k (hk : k + 1 < L.length),
          j ≤ I.edges[L[k + 1]'hk].u ∧
          I.edges[L[k]'(by omega)].u < I.edges[L[k + 1]'hk].u ∧
          I.edges[L[k + 1]'hk].u < I.edges[L[k]'(by omega)].v ∧
          I.edges[L[k]'(by omega)].v < I.edges[L[k + 1]'hk].v) ∧
        (∀ k (hk : k + 2 < L.length),
          I.edges[L[k]'(by omega)].v ≤ I.edges[L[k + 2]'hk].u) := by
  suffices hgen : ∀ m {i j : ℕ} {F : Finset (Fin I.edges.length)},
      F.card ≤ m → I.FamilyF i j F →
      ∃ L : List (Fin I.edges.length),
        L.Nodup ∧ L.toFinset = F ∧ L ≠ [] ∧
        (∀ h : 0 < L.length, i ≤ I.edges[L[0]'h].u ∧ I.edges[L[0]'h].u < j) ∧
        (∀ h : 0 < L.length, I.edges[L[L.length - 1]'(by omega)].v = I.n) ∧
        (∀ k (hk : k + 1 < L.length),
          j ≤ I.edges[L[k + 1]'hk].u ∧
          I.edges[L[k]'(by omega)].u < I.edges[L[k + 1]'hk].u ∧
          I.edges[L[k + 1]'hk].u < I.edges[L[k]'(by omega)].v ∧
          I.edges[L[k]'(by omega)].v < I.edges[L[k + 1]'hk].v) ∧
        (∀ k (hk : k + 2 < L.length),
          I.edges[L[k]'(by omega)].v ≤ I.edges[L[k + 2]'hk].u) by
    intro i j F hF
    exact hgen F.card le_rfl hF
  intro m
  induction m with
  | zero =>
    intro i j F hcard hF
    have hF0 : F = ∅ := Finset.card_eq_zero.1 (Nat.eq_zero_of_le_zero hcard)
    obtain ⟨e, -, -, ⟨h1, -⟩ | ⟨-, -, F', -, h1, -⟩⟩ :=
      (familyF_iff hI hF.1 hF.2.1 F).1 hF
    · rw [hF0] at h1; exact (Finset.singleton_ne_empty e h1.symm).elim
    · rw [hF0] at h1; exact (Finset.insert_ne_empty e F' h1.symm).elim
  | succ m ih =>
    intro i j F hcard hF
    obtain ⟨e, heu_ge, heu_lt, ⟨rfl, hvn⟩ | ⟨hev_gt, hev_lt, F', he_not, rfl, hfam'⟩⟩ :=
      (familyF_iff hI hF.1 hF.2.1 F).1 hF
    · refine ⟨[e], by simp, by simp, by simp, fun _ => ⟨heu_ge, heu_lt⟩, fun _ => hvn,
        fun k hk => by simp at hk, fun k hk => by simp at hk⟩
    · have hcard' : F'.card ≤ m := by
        rw [Finset.card_insert_of_notMem he_not] at hcard; omega
      obtain ⟨L', hnod', hset', hne', hfirst', hlast', hstep', hskip'⟩ := ih hcard' hfam'
      have he_not_L' : e ∉ L' := by
        intro hm; exact he_not (hset' ▸ List.mem_toFinset.2 hm)
      have hlen' : 0 < L'.length := List.length_pos_of_ne_nil hne'
      refine ⟨e :: L', List.nodup_cons.2 ⟨he_not_L', hnod'⟩, by simp [hset'], by simp,
        fun _ => ⟨heu_ge, heu_lt⟩, ?_, ?_, ?_⟩
      · intro _
        have heq_last : (e :: L')[(e :: L').length - 1]'(by simp) =
            L'[L'.length - 1]'(by omega) := by
          cases L' with
          | nil => exact (hne' rfl).elim
          | cons hd tl => simp
        have hv_last : I.edges[(e :: L')[(e :: L').length - 1]'(by simp)].v =
            I.edges[L'[L'.length - 1]'(by omega)].v :=
          congrArg (fun x : Fin I.edges.length => I.edges[x].v) heq_last
        rw [hv_last]
        exact hlast' hlen'
      · intro k hk
        cases k with
        | zero =>
          have hf0 := hfirst' hlen'
          have hv0 : I.edges[e].v < I.edges[L'[0]'hlen'].v := by
            have h0_mem : L'[0]'hlen' ∈ F' := hset' ▸ List.mem_toFinset.2 (List.getElem_mem hlen')
            obtain ⟨e0, -, -, ⟨h1, hvn0⟩ | ⟨hev0, -, F'', -, h1, hfam''⟩⟩ :=
              (familyF_iff hI hev_gt hev_lt F').1 hfam'
            · have heq : L'[0]'hlen' = e0 := by
                rw [h1, Finset.mem_singleton] at h0_mem; exact h0_mem
              have hv_eq : I.edges[L'[0]'hlen'].v = I.edges[e0].v :=
                congrArg (fun x : Fin I.edges.length => I.edges[x].v) heq
              rw [hv_eq, hvn0]; exact hev_lt
            · have heq : L'[0]'hlen' = e0 := by
                rw [h1, Finset.mem_insert] at h0_mem
                rcases h0_mem with rfl | hmem''
                · rfl
                · have := hfam''.2.2.2.2 _ hmem''; omega
              have hv_eq : I.edges[L'[0]'hlen'].v = I.edges[e0].v :=
                congrArg (fun x : Fin I.edges.length => I.edges[x].v) heq
              rw [hv_eq]; exact hev0
          simp only [List.getElem_cons_zero, List.getElem_cons_succ]
          exact ⟨hf0.1, by omega, hf0.2, hv0⟩
        | succ k' =>
          have hk' : k' + 1 < L'.length := by simp at hk; omega
          have hs := hstep' k' hk'
          simp only [List.getElem_cons_succ]
          exact ⟨by omega, hs.2.1, hs.2.2.1, hs.2.2.2⟩
      · intro k hk
        cases k with
        | zero =>
          have hk1 : 0 + 1 < L'.length := by simp at hk; omega
          simpa using (hstep' 0 hk1).1
        | succ k' =>
          have hk' : k' + 2 < L'.length := by simp at hk; omega
          simpa using hskip' k' hk'

/-! ### Forced cost `α_F(l_i, l_j)` and Corollary 4 -/

/-- Edge admissibility `e ∈ E(i, j, l_i, l_j)` (line 494): activation cost of `e` at `i` is `≤ l_i`
and at `j` is `≤ l_j`. -/
def AllowedEdge (I : ThreeCostInstance) (i j l_i l_j : ℕ) (e : Fin I.edges.length) : Prop :=
  (I.edges[e]).costAt i ≤ l_i ∧ (I.edges[e]).costAt j ≤ l_j

/-- Characterization of `ThreeCostInstance.AllowedEdge`. -/
theorem allowedEdge_iff (I : ThreeCostInstance) (i j l_i l_j : ℕ) (e : Fin I.edges.length) :
    I.AllowedEdge i j l_i l_j e ↔ (I.edges[e]).costAt i ≤ l_i ∧ (I.edges[e]).costAt j ≤ l_j :=
  Iff.rfl

/-- The `(l_i, l_j)`-forced cost `α_F(l_i, l_j) ∈ ℕ∞` of an edge set `F` (lines 498–501):
`c(F) + ℓ_F(V \ {i, j}) + l_i + l_j` if every edge in `F` lies in `E(i, j, l_i, l_j)`, and `⊤`
otherwise. -/
noncomputable def forcedCost (I : ThreeCostInstance) (i j : Fin (I.n + 1)) (l_i l_j : ℕ)
    (F : Finset (Fin I.edges.length)) : ℕ∞ :=
  if I.levelAt F i ≤ l_i ∧ I.levelAt F j ≤ l_j then
    ((I.midCostSum F + I.actCostOn F (Finset.univ \ {i, j}) + l_i + l_j : ℕ) : ℕ∞)
  else ⊤

/-- Explicit formula for `forcedCost` when `F ⊆ E(i, j, l_i, l_j)`. -/
theorem forcedCost_of_le (I : ThreeCostInstance) {i j : Fin (I.n + 1)} {l_i l_j : ℕ}
    {F : Finset (Fin I.edges.length)} (hi : I.levelAt F i ≤ l_i) (hj : I.levelAt F j ≤ l_j) :
    I.forcedCost i j l_i l_j F =
      ((I.midCostSum F + I.actCostOn F (Finset.univ \ {i, j}) + l_i + l_j : ℕ) : ℕ∞) := by
  unfold forcedCost
  simp [hi, hj]

/-- `forcedCost` is `⊤` when `F` violates either `l_i` or `l_j`. -/
theorem forcedCost_of_not_le (I : ThreeCostInstance) {i j : Fin (I.n + 1)} {l_i l_j : ℕ}
    {F : Finset (Fin I.edges.length)} (h : ¬ (I.levelAt F i ≤ l_i ∧ I.levelAt F j ≤ l_j)) :
    I.forcedCost i j l_i l_j F = ⊤ := by
  unfold forcedCost
  simp [h]

/-- Exact sum decomposition of `actCost F` splitting off distinct vertices `i ≠ j` (line 508). -/
theorem actCost_eq_sdiff_pair (I : ThreeCostInstance) (F : Finset (Fin I.edges.length))
    {i j : Fin (I.n + 1)} (hij : i ≠ j) :
    I.actCost F = I.actCostOn F (Finset.univ \ {i, j}) + I.levelAt F i + I.levelAt F j := by
  rw [I.actCost_eq_sum, I.actCostOn_eq_sum]
  have hsub : ({i, j} : Finset (Fin (I.n + 1))) ⊆ Finset.univ := Finset.subset_univ _
  have hsum := Finset.sum_sdiff hsub (f := fun v => I.levelAt F v)
  rw [Finset.sum_pair hij] at hsum
  omega

/-- **Corollary 4 (`\label{c:al}`, part 1)**: for distinct `i ≠ j`, `τ(F) ≤ α_F(l_i, l_j)`. -/
theorem totalCost_le_forcedCost (I : ThreeCostInstance) {i j : Fin (I.n + 1)} (hij : i ≠ j)
    (l_i l_j : ℕ) (F : Finset (Fin I.edges.length)) :
    (I.totalCost F : ℕ∞) ≤ I.forcedCost i j l_i l_j F := by
  by_cases h : I.levelAt F i ≤ l_i ∧ I.levelAt F j ≤ l_j
  · rw [I.forcedCost_of_le h.1 h.2, Nat.cast_le, I.totalCost_eq, I.actCost_eq_sdiff_pair F hij]
    omega
  · rw [I.forcedCost_of_not_le h]
    exact le_top

/-- **Corollary 4 (`\label{c:al}`, part 2)**: for distinct `i ≠ j`, `α_F(l_i, l_j) = τ(F)` if and
only if `ℓ_F(i) = l_i ∧ ℓ_F(j) = l_j`. -/
theorem forcedCost_eq_totalCost_iff (I : ThreeCostInstance) {i j : Fin (I.n + 1)} (hij : i ≠ j)
    (l_i l_j : ℕ) (F : Finset (Fin I.edges.length)) :
    I.forcedCost i j l_i l_j F = (I.totalCost F : ℕ∞) ↔
      I.levelAt F i = l_i ∧ I.levelAt F j = l_j := by
  constructor
  · intro heq
    by_cases h : I.levelAt F i ≤ l_i ∧ I.levelAt F j ≤ l_j
    · rw [I.forcedCost_of_le h.1 h.2, Nat.cast_inj, I.totalCost_eq,
        I.actCost_eq_sdiff_pair F hij] at heq
      omega
    · rw [I.forcedCost_of_not_le h] at heq
      exact (WithTop.top_ne_coe heq).elim
  · rintro ⟨h1, h2⟩
    rw [I.forcedCost_of_le h1.le h2.le, Nat.cast_inj, I.totalCost_eq,
      I.actCost_eq_sdiff_pair F hij]
    omega

/-! ### DP value `f(i, j, l_i, l_j)` and Lemma 5 (lines 527–543) -/

/-- Minimum `(l_i, l_j)`-forced cost over `F ∈ FF_{i, j}` (`f(l_i, l_j)`, eq. `\label{e:f}`). -/
noncomputable def dpVal (I : ThreeCostInstance) (i j : Fin (I.n + 1)) (l_i l_j : ℕ) : ℕ∞ :=
  ⨅ F : {F : Finset (Fin I.edges.length) // I.FamilyF i.val j.val F},
    I.forcedCost i j l_i l_j F.1

/-- **Lemma 5 (lines 527–543)**: for `2 ≤ I.n`, the optimal 3-cost value `optVal` equals the
minimum of `f(0, 1, l₀, l₁)` over `(l₀, l₁) ∈ L₀ × L₁`. -/
theorem optVal_eq_iInf_dpVal {I : ThreeCostInstance} (hI : I.Valid) (hn : 2 ≤ I.n) :
    I.optVal =
      ⨅ l₀ : {l : ℕ // l ∈ I.levelsAt 0}, ⨅ l₁ : {l : ℕ // l ∈ I.levelsAt 1},
        I.dpVal ⟨0, by omega⟩ ⟨1, by omega⟩ l₀.1 l₁.1 := by
  have h0ne1 : (⟨0, by omega⟩ : Fin (I.n + 1)) ≠ ⟨1, by omega⟩ := by
    intro h; have := congrArg Fin.val h; dsimp at this; omega
  rw [I.optVal_eq]
  apply le_antisymm
  · refine le_iInf fun l₀ => le_iInf fun l₁ => le_iInf fun F => ?_
    have hfeas : I.IsFeasible F.1 :=
      (isFeasible_iff_coversVerts hI hn F.1).2
        ((familyF_iff_coversVerts hI (by dsimp; omega) (by dsimp; omega) F.1).1 F.2).1
    exact (iInf_le (fun G : {G // I.IsFeasible G} => (I.totalCost G.1 : ℕ∞)) ⟨F.1, hfeas⟩).trans
      (I.totalCost_le_forcedCost h0ne1 l₀.1 l₁.1 F.1)
  · refine le_iInf fun F => ?_
    obtain ⟨F', hF'sub, hfam⟩ := exists_subset_familyF_zero_one hI hn F.2
    let l₀ : {l : ℕ // l ∈ I.levelsAt 0} :=
      ⟨I.levelAt F' ⟨0, by omega⟩, I.mem_levelsAt_of_levelAt F' ⟨0, by omega⟩⟩
    let l₁ : {l : ℕ // l ∈ I.levelsAt 1} :=
      ⟨I.levelAt F' ⟨1, by omega⟩, I.mem_levelsAt_of_levelAt F' ⟨1, by omega⟩⟩
    have h1 : (⨅ l₀ : {l : ℕ // l ∈ I.levelsAt 0}, ⨅ l₁ : {l : ℕ // l ∈ I.levelsAt 1},
        I.dpVal ⟨0, by omega⟩ ⟨1, by omega⟩ l₀.1 l₁.1) ≤
        I.forcedCost ⟨0, by omega⟩ ⟨1, by omega⟩ l₀.1 l₁.1 F' :=
      (iInf_le (fun a : {l : ℕ // l ∈ I.levelsAt 0} =>
          ⨅ b : {l : ℕ // l ∈ I.levelsAt 1},
            I.dpVal ⟨0, by omega⟩ ⟨1, by omega⟩ a.1 b.1) l₀).trans
        ((iInf_le (fun b : {l : ℕ // l ∈ I.levelsAt 1} =>
            I.dpVal ⟨0, by omega⟩ ⟨1, by omega⟩ l₀.1 b.1) l₁).trans
          (iInf_le (fun G : {G // I.FamilyF 0 1 G} =>
            I.forcedCost ⟨0, by omega⟩ ⟨1, by omega⟩ l₀.1 l₁.1 G.1) ⟨F', hfam⟩))
    have h2 : I.forcedCost ⟨0, by omega⟩ ⟨1, by omega⟩ l₀.1 l₁.1 F' = (I.totalCost F' : ℕ∞) :=
      (I.forcedCost_eq_totalCost_iff h0ne1 l₀.1 l₁.1 F').2 ⟨rfl, rfl⟩
    rw [h2] at h1
    exact h1.trans (Nat.cast_le.2 (I.totalCost_mono hF'sub))

/-! ### Functions `β_e`, `g`, `h`, Lemmas 6–7, and Recurrence -/

/-- Auxiliary left-endpoint cost `β_e(i)` (lines 548–551): `0` if `e.u = i`, and `e.costU` if
`e.u > i`. -/
@[expose] def betaCost (i : ℕ) (e : ThreeCostEdge) : ℕ :=
  if e.u = i then 0 else e.costU

/-- Singleton-branch value `g(i, j, l_i, l_j)` (line 555): minimum `(l_i, l_j)`-forced cost over
single edges `e = (x, n)` with `i ≤ x < j`. -/
noncomputable def dpG (I : ThreeCostInstance) (i j : Fin (I.n + 1)) (l_i l_j : ℕ) : ℕ∞ :=
  ⨅ e : {e : Fin I.edges.length // i.val ≤ I.edges[e].u ∧ I.edges[e].u < j.val ∧
      I.edges[e].v = I.n},
    I.forcedCost i j l_i l_j {e.1}

/-- Non-singleton-branch value `h(i, j, l_i, l_j)` (lines 556, 564): minimum over `e = (x, y)` with
`i ≤ x < j < y < n` and `l_y ∈ L_y` with `e ∈ E(i, y, l_i, l_y)` of
`c(e) + l_i + β_e(i) + f(j, y, l_j, l_y)`. -/
noncomputable def dpH (I : ThreeCostInstance) (i j : Fin (I.n + 1)) (l_i l_j : ℕ) : ℕ∞ :=
  ⨅ e : {e : Fin I.edges.length // i.val ≤ I.edges[e].u ∧ I.edges[e].u < j.val ∧
      j.val < I.edges[e].v ∧ I.edges[e].v < I.n},
    ⨅ l_y : {l : ℕ // l ∈ I.levelsAt I.edges[e.1].v ∧
        I.AllowedEdge i.val I.edges[e.1].v l_i l e.1},
      ((I.edges[e.1].midCost + l_i + betaCost i.val I.edges[e.1] : ℕ) : ℕ∞) +
        I.dpVal j ⟨I.edges[e.1].v, by omega⟩ l_j l_y.1

/-- Lower-bound criterion for `I.dpG`. -/
theorem le_dpG {I : ThreeCostInstance} {i j : Fin (I.n + 1)} {l_i l_j : ℕ} {x : ℕ∞}
    (h : ∀ e : Fin I.edges.length,
      i.val ≤ I.edges[e].u → I.edges[e].u < j.val → I.edges[e].v = I.n →
      x ≤ I.forcedCost i j l_i l_j {e}) :
    x ≤ I.dpG i j l_i l_j :=
  le_iInf fun e => h e.1 e.2.1 e.2.2.1 e.2.2.2

/-- Lower-bound criterion for `I.dpH`. -/
theorem le_dpH {I : ThreeCostInstance} {i j : Fin (I.n + 1)} {l_i l_j : ℕ} {x : ℕ∞}
    (h : ∀ e : Fin I.edges.length,
      i.val ≤ I.edges[e].u → I.edges[e].u < j.val → j.val < I.edges[e].v →
      (hev : I.edges[e].v < I.n) → ∀ l_y ∈ I.levelsAt I.edges[e].v,
      I.AllowedEdge i.val I.edges[e].v l_i l_y e →
      x ≤ ((I.edges[e].midCost + l_i + betaCost i.val I.edges[e] : ℕ) : ℕ∞) +
        I.dpVal j ⟨I.edges[e].v, by omega⟩ l_j l_y) :
    x ≤ I.dpH i j l_i l_j :=
  le_iInf fun e => le_iInf fun l_y => h e.1 e.2.1 e.2.2.1 e.2.2.2.1 e.2.2.2.2 l_y.1 l_y.2.1 l_y.2.2

/-- Key vertex-level identity (line 578) for `F = insert e F'` with `i ≤ e.u < j < e.v < n` and
`F' ∈ FF_{j, e.v}`:
`ℓ_F(V \ {i, j}) = β_e(i) + ℓ_{F'}(V \ {j, y}) + ℓ_F(y)`. -/
theorem actCostOn_insert_eq {I : ThreeCostInstance} (hI : I.Valid)
    {i j : Fin (I.n + 1)} (hij : i.val < j.val)
    {e : Fin I.edges.length} (heu_ge : i.val ≤ I.edges[e].u) (heu_lt : I.edges[e].u < j.val)
    (hev_gt : j.val < I.edges[e].v) (hev_lt : I.edges[e].v < I.n)
    {F' : Finset (Fin I.edges.length)} (hF' : I.FamilyF j.val I.edges[e].v F') :
    let y : Fin (I.n + 1) := ⟨I.edges[e].v, by omega⟩
    I.actCostOn (insert e F') (Finset.univ \ {i, j}) =
      betaCost i.val I.edges[e] + I.actCostOn F' (Finset.univ \ {j, y}) +
        I.levelAt (insert e F') y := by
  intro y
  have hval := hI.edges_valid I.edges[e] (List.getElem_mem e.isLt)
  have hlb' : ∀ e' ∈ F', j.val ≤ I.edges[e'].u := hF'.2.2.2.2
  have hF'_zero_lt : ∀ v : Fin (I.n + 1), v.val < j.val → I.levelAt F' v = 0 := by
    intro v hv
    apply Nat.eq_zero_of_le_zero
    rw [I.levelAt_le_iff]
    intro e' he'
    have hlb := hlb' e' he'
    have hve' := hI.edges_valid I.edges[e'] (List.getElem_mem e'.isLt)
    rw [ThreeCostEdge.costAt_of_ne _ (by omega) (by omega)]
  have hlev_ne : ∀ v : Fin (I.n + 1), v.val ≠ I.edges[e].u → v.val ≠ I.edges[e].v →
      I.levelAt (insert e F') v = I.levelAt F' v := by
    intro v hvu hvv
    rw [I.levelAt_insert, ThreeCostEdge.costAt_of_ne _ hvu hvv, Nat.zero_max]
  let x : Fin (I.n + 1) := ⟨I.edges[e].u, by omega⟩
  have hy_val : y.val = I.edges[e].v := rfl
  have hx_val : x.val = I.edges[e].u := rfl
  have hy_mem : y ∈ Finset.univ \ ({i, j} : Finset (Fin (I.n + 1))) := by
    simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
      true_and, not_or, Fin.ext_iff]
    exact ⟨by omega, by omega⟩
  have hi_mem : i ∈ Finset.univ \ ({j, y} : Finset (Fin (I.n + 1))) := by
    simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
      true_and, not_or, Fin.ext_iff]
    exact ⟨by omega, by omega⟩
  have hsdiff_eq : (Finset.univ \ ({i, j} : Finset (Fin (I.n + 1)))).erase y =
      (Finset.univ \ ({j, y} : Finset (Fin (I.n + 1)))).erase i := by
    ext v
    simp only [Finset.mem_erase, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert,
      Finset.mem_singleton, true_and, not_or]
    tauto
  rw [I.actCostOn_eq_sum, I.actCostOn_eq_sum]
  rw [← Finset.add_sum_erase _ _ hy_mem, ← Finset.add_sum_erase _ _ hi_mem,
    hF'_zero_lt i hij, Nat.zero_add, hsdiff_eq]
  set S := (Finset.univ \ ({j, y} : Finset (Fin (I.n + 1)))).erase i
  by_cases hxi : I.edges[e].u = i.val
  · have hbeta : betaCost i.val I.edges[e] = 0 := by
      unfold betaCost; simp only [hxi, ↓reduceIte]
    have hsum_eq : ∑ v ∈ S, I.levelAt (insert e F') v = ∑ v ∈ S, I.levelAt F' v := by
      refine Finset.sum_congr rfl fun v hv => ?_
      simp only [S, Finset.mem_erase, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert,
        Finset.mem_singleton, true_and, not_or, Fin.ext_iff] at hv
      exact hlev_ne v (by omega) (by omega)
    rw [hbeta, hsum_eq]; omega
  · have hbeta : betaCost i.val I.edges[e] = I.edges[e].costU := by
      unfold betaCost; simp only [hxi, ↓reduceIte]
    have hx_mem : x ∈ S := by
      simp only [S, Finset.mem_erase, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert,
        Finset.mem_singleton, true_and, not_or, Fin.ext_iff]
      exact ⟨by omega, by omega, by omega⟩
    rw [← Finset.add_sum_erase _ _ hx_mem,
      ← Finset.add_sum_erase _ (fun v => I.levelAt F' v) hx_mem]
    have hx_F' : I.levelAt F' x = 0 := hF'_zero_lt x heu_lt
    have hx_ins : I.levelAt (insert e F') x = I.edges[e].costU := by
      rw [I.levelAt_insert, hx_F', Nat.max_zero, hx_val]
      exact ThreeCostEdge.costAt_u I.edges[e]
    have hsum_eq : ∑ v ∈ S.erase x, I.levelAt (insert e F') v =
        ∑ v ∈ S.erase x, I.levelAt F' v := by
      refine Finset.sum_congr rfl fun v hv => ?_
      simp only [S, Finset.mem_erase, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert,
        Finset.mem_singleton, true_and, not_or, Fin.ext_iff] at hv
      exact hlev_ne v (by omega) (by omega)
    rw [hbeta, hx_ins, hx_F', hsum_eq]
    omega

/-- Upper-bound half of the forced-cost recursion (holds for ANY admissible `l_y`, used in the
`≤` half of Lemma 7 `\label{l:F*}`). -/
theorem forcedCost_insert_le {I : ThreeCostInstance} (hI : I.Valid)
    {i j : Fin (I.n + 1)} (hij : i.val < j.val)
    {e : Fin I.edges.length} (heu_ge : i.val ≤ I.edges[e].u) (heu_lt : I.edges[e].u < j.val)
    (hev_gt : j.val < I.edges[e].v) (hev_lt : I.edges[e].v < I.n)
    {F' : Finset (Fin I.edges.length)} (hF' : I.FamilyF j.val I.edges[e].v F')
    {l_i l_j l_y : ℕ} (he_al : I.AllowedEdge i.val I.edges[e].v l_i l_y e) :
    let y : Fin (I.n + 1) := ⟨I.edges[e].v, by omega⟩
    I.forcedCost i j l_i l_j (insert e F') ≤
      ((I.edges[e].midCost + l_i + betaCost i.val I.edges[e] : ℕ) : ℕ∞) +
        I.forcedCost j y l_j l_y F' := by
  intro y
  have hlb' : ∀ e' ∈ F', j.val ≤ I.edges[e'].u := hF'.2.2.2.2
  have he_not : e ∉ F' := fun hm => by have := hlb' e hm; omega
  by_cases hF'_al : I.levelAt F' j ≤ l_j ∧ I.levelAt F' y ≤ l_y
  · have hF'_i : I.levelAt F' i = 0 := by
      apply Nat.eq_zero_of_le_zero
      rw [I.levelAt_le_iff]
      intro e' he'
      have hlb := hlb' e' he'
      have hve' := hI.edges_valid I.edges[e'] (List.getElem_mem e'.isLt)
      rw [ThreeCostEdge.costAt_of_ne _ (by omega) (by omega)]
    have hli : I.levelAt (insert e F') i ≤ l_i := by
      rw [I.levelAt_insert, hF'_i, Nat.max_zero]
      exact he_al.1
    have hlj : I.levelAt (insert e F') j ≤ l_j := by
      rw [I.levelAt_insert, ThreeCostEdge.costAt_of_ne _ (by omega) (by omega), Nat.zero_max]
      exact hF'_al.1
    have hly : I.levelAt (insert e F') y ≤ l_y := by
      rw [I.levelAt_insert]
      exact max_le he_al.2 hF'_al.2
    rw [I.forcedCost_of_le hli hlj, I.forcedCost_of_le hF'_al.1 hF'_al.2, ← Nat.cast_add,
      Nat.cast_le]
    have hmid : I.midCostSum (insert e F') = I.edges[e].midCost + I.midCostSum F' := by
      rw [I.midCostSum_eq_sum, I.midCostSum_eq_sum, Finset.sum_insert he_not]
    have hact : I.actCostOn (insert e F') (Finset.univ \ {i, j}) =
        betaCost i.val I.edges[e] + I.actCostOn F' (Finset.univ \ {j, y}) +
          I.levelAt (insert e F') y :=
      actCostOn_insert_eq hI hij heu_ge heu_lt hev_gt hev_lt hF'
    rw [hmid, hact]
    omega
  · rw [I.forcedCost_of_not_le hF'_al, add_top]
    exact le_top

/-- **Lemma 6**: for `F = insert e F' ∈ FF_{i, j}` with `i ≤ e.u < j < e.v < n`,
`F' ∈ FF_{j, e.v}`, `F ⊆ E(i, j, l_i, l_j)`, and `l_y = ℓ_F(y)`, we have exact equality:
`α_F(l_i, l_j) = c(e) + l_i + β_e(i) + α_{F'}(l_j, l_y)`. -/
theorem forcedCost_eq_of_first_edge {I : ThreeCostInstance} (hI : I.Valid)
    {i j : Fin (I.n + 1)} (hij : i.val < j.val)
    {e : Fin I.edges.length} (heu_ge : i.val ≤ I.edges[e].u) (heu_lt : I.edges[e].u < j.val)
    (hev_gt : j.val < I.edges[e].v) (hev_lt : I.edges[e].v < I.n)
    {F' : Finset (Fin I.edges.length)} (hF' : I.FamilyF j.val I.edges[e].v F')
    {l_i l_j : ℕ}
    (hli : I.levelAt (insert e F') i ≤ l_i) (hlj : I.levelAt (insert e F') j ≤ l_j) :
    let y : Fin (I.n + 1) := ⟨I.edges[e].v, by omega⟩
    let l_y := I.levelAt (insert e F') y
    I.forcedCost i j l_i l_j (insert e F') =
      ((I.edges[e].midCost + l_i + betaCost i.val I.edges[e] : ℕ) : ℕ∞) +
        I.forcedCost j y l_j l_y F' := by
  intro y l_y
  have hlb' : ∀ e' ∈ F', j.val ≤ I.edges[e'].u := hF'.2.2.2.2
  have he_not : e ∉ F' := fun hm => by have := hlb' e hm; omega
  have hF'_j : I.levelAt F' j ≤ l_j :=
    (I.levelAt_mono (Finset.subset_insert e F') j).trans hlj
  have hF'_y : I.levelAt F' y ≤ l_y :=
    I.levelAt_mono (Finset.subset_insert e F') y
  rw [I.forcedCost_of_le hli hlj, I.forcedCost_of_le hF'_j hF'_y, ← Nat.cast_add, Nat.cast_inj]
  have hmid : I.midCostSum (insert e F') = I.edges[e].midCost + I.midCostSum F' := by
    rw [I.midCostSum_eq_sum, I.midCostSum_eq_sum, Finset.sum_insert he_not]
  have hact : I.actCostOn (insert e F') (Finset.univ \ {i, j}) =
      betaCost i.val I.edges[e] + I.actCostOn F' (Finset.univ \ {j, y}) +
        I.levelAt (insert e F') y :=
    actCostOn_insert_eq hI hij heu_ge heu_lt hev_gt hev_lt hF'
  rw [hmid, hact]
  omega

/-- **Lemma 7**: `h(i, j, l_i, l_j)` equals the minimum `(l_i, l_j)`-forced cost
over all non-singleton sets `F ∈ FF_{i, j}` (`2 ≤ F.card`). -/
theorem dpH_eq_iInf_nonSingleton {I : ThreeCostInstance} (hI : I.Valid)
    {i j : Fin (I.n + 1)} (hij : i.val < j.val) (hjn : j.val < I.n) (l_i l_j : ℕ) :
    I.dpH i j l_i l_j =
      ⨅ F : {F : Finset (Fin I.edges.length) // I.FamilyF i.val j.val F ∧ 2 ≤ F.card},
        I.forcedCost i j l_i l_j F.1 := by
  apply le_antisymm
  · refine le_iInf fun F => ?_
    obtain ⟨e, heu_ge, heu_lt, ⟨h1, -⟩ | ⟨hev_gt, hev_lt, F', he_not, hF_eq, hfam'⟩⟩ :=
      (familyF_iff hI hij hjn F.1).1 F.2.1
    · exfalso; have := F.2.2; rw [h1, Finset.card_singleton] at this; omega
    · by_cases hal : I.levelAt F.1 i ≤ l_i ∧ I.levelAt F.1 j ≤ l_j
      · rw [hF_eq] at hal ⊢
        let y : Fin (I.n + 1) := ⟨I.edges[e].v, by omega⟩
        let l_y := I.levelAt (insert e F') y
        have he_al : I.AllowedEdge i.val I.edges[e].v l_i l_y e :=
          ⟨(I.costAt_le_levelAt (Finset.mem_insert_self e F') i).trans hal.1,
           I.costAt_le_levelAt (Finset.mem_insert_self e F') y⟩
        have hly_mem : l_y ∈ I.levelsAt I.edges[e].v := I.mem_levelsAt_of_levelAt (insert e F') y
        have heq := forcedCost_eq_of_first_edge hI hij heu_ge heu_lt hev_gt hev_lt hfam' hal.1 hal.2
        dsimp only at heq
        rw [heq]
        unfold dpH
        let eSub : {e : Fin I.edges.length // i.val ≤ I.edges[e].u ∧ I.edges[e].u < j.val ∧
            j.val < I.edges[e].v ∧ I.edges[e].v < I.n} := ⟨e, heu_ge, heu_lt, hev_gt, hev_lt⟩
        let lySub : {l : ℕ // l ∈ I.levelsAt I.edges[eSub.1].v ∧
            I.AllowedEdge i.val I.edges[eSub.1].v l_i l eSub.1} := ⟨l_y, hly_mem, he_al⟩
        refine (iInf_le _ eSub).trans ((iInf_le _ lySub).trans ?_)
        exact add_le_add le_rfl (iInf_le (fun G : {G // I.FamilyF j.val I.edges[e].v G} =>
          I.forcedCost j y l_j l_y G.1) ⟨F', hfam'⟩)
      · rw [I.forcedCost_of_not_le hal]; exact le_top
  · refine le_iInf fun e => le_iInf fun l_y => ?_
    rw [dpVal, ENat.add_iInf]
    refine le_iInf fun F' => ?_
    have he_not : e.1 ∉ F'.1 := fun hm => by have := F'.2.2.2.2.2 e.1 hm; omega
    have hfam : I.FamilyF i.val j.val (insert e.1 F'.1) :=
      (familyF_iff hI hij hjn _).2
        ⟨e.1, e.2.1, e.2.2.1, Or.inr ⟨e.2.2.2.1, e.2.2.2.2, F'.1, he_not, rfl, F'.2⟩⟩
    have hF'_ne : F'.1.Nonempty := by
      rcases Finset.eq_empty_or_nonempty F'.1 with hemp | hne
      · exfalso
        have hcov := ((familyF_iff_coversVerts hI e.2.2.2.1 e.2.2.2.2 F'.1).1 F'.2).1
        obtain ⟨e0, he0, -, -⟩ := hcov I.edges[e.1].v le_rfl e.2.2.2.2
        rw [hemp] at he0; exact Finset.notMem_empty e0 he0
      · exact hne
    have hcard : 2 ≤ (insert e.1 F'.1).card := by
      rw [Finset.card_insert_of_notMem he_not]
      have := Finset.card_pos.2 hF'_ne
      omega
    exact (iInf_le (fun G : {G // I.FamilyF i.val j.val G ∧ 2 ≤ G.card} =>
      I.forcedCost i j l_i l_j G.1) ⟨insert e.1 F'.1, hfam, hcard⟩).trans
      (forcedCost_insert_le hI hij e.2.1 e.2.2.1 e.2.2.2.1 e.2.2.2.2 F'.2 l_y.2.2)

/-- Singleton characterization of `g(i, j, l_i, l_j)` (lines 559–561). -/
theorem dpG_eq_iInf_singleton {I : ThreeCostInstance} (hI : I.Valid)
    {i j : Fin (I.n + 1)} (hij : i.val < j.val) (hjn : j.val < I.n) (l_i l_j : ℕ) :
    I.dpG i j l_i l_j =
      ⨅ F : {F : Finset (Fin I.edges.length) // I.FamilyF i.val j.val F ∧ F.card = 1},
        I.forcedCost i j l_i l_j F.1 := by
  apply le_antisymm
  · refine le_iInf fun F => ?_
    obtain ⟨e, heu_ge, heu_lt, ⟨h1, hvn⟩ | ⟨hev_gt, hev_lt, F', he_not, h1, hfam'⟩⟩ :=
      (familyF_iff hI hij hjn F.1).1 F.2.1
    · rw [h1]
      exact iInf_le (fun e0 : {e0 : Fin I.edges.length // i.val ≤ I.edges[e0].u ∧
        I.edges[e0].u < j.val ∧ I.edges[e0].v = I.n} => I.forcedCost i j l_i l_j {e0.1})
        ⟨e, heu_ge, heu_lt, hvn⟩
    · exfalso
      have hcov := ((familyF_iff_coversVerts hI hev_gt hev_lt F').1 hfam').1
      obtain ⟨e0, he0, -, -⟩ := hcov I.edges[e].v le_rfl hev_lt
      have hcard := F.2.2
      rw [h1, Finset.card_insert_of_notMem he_not] at hcard
      have := Finset.card_pos.2 ⟨e0, he0⟩
      omega
  · refine le_iInf fun e => ?_
    have hfam : I.FamilyF i.val j.val {e.1} :=
      (familyF_iff hI hij hjn {e.1}).2 ⟨e.1, e.2.1, e.2.2.1, Or.inl ⟨rfl, e.2.2.2⟩⟩
    exact iInf_le (fun G : {G // I.FamilyF i.val j.val G ∧ G.card = 1} =>
      I.forcedCost i j l_i l_j G.1) ⟨{e.1}, hfam, Finset.card_singleton e.1⟩

/-- **DP Recurrence (eq. `\label{e:rec}`, line 630)**:
`f(i, j, l_i, l_j) = min (g(i, j, l_i, l_j)) (h(i, j, l_i, l_j))`. -/
theorem dpVal_eq_min {I : ThreeCostInstance} (hI : I.Valid)
    {i j : Fin (I.n + 1)} (hij : i.val < j.val) (hjn : j.val < I.n) (l_i l_j : ℕ) :
    I.dpVal i j l_i l_j = min (I.dpG i j l_i l_j) (I.dpH i j l_i l_j) := by
  rw [dpG_eq_iInf_singleton hI hij hjn l_i l_j, dpH_eq_iInf_nonSingleton hI hij hjn l_i l_j]
  apply le_antisymm
  · refine le_min
      (le_iInf fun F => iInf_le (fun G : {G // I.FamilyF i.val j.val G} =>
        I.forcedCost i j l_i l_j G.1) ⟨F.1, F.2.1⟩)
      (le_iInf fun F => iInf_le (fun G : {G // I.FamilyF i.val j.val G} =>
        I.forcedCost i j l_i l_j G.1) ⟨F.1, F.2.1⟩)
  · refine le_iInf fun F => ?_
    have hne : F.1.Nonempty := by
      have hcov := ((familyF_iff_coversVerts hI hij hjn F.1).1 F.2).1
      obtain ⟨e0, he0, -, -⟩ := hcov j.val le_rfl hjn
      exact ⟨e0, he0⟩
    have hpos := Finset.card_pos.2 hne
    by_cases h1 : F.1.card = 1
    · exact (min_le_left _ _).trans
        (iInf_le (fun G : {G // I.FamilyF i.val j.val G ∧ G.card = 1} =>
          I.forcedCost i j l_i l_j G.1) ⟨F.1, F.2, h1⟩)
    · exact (min_le_right _ _).trans
        (iInf_le (fun G : {G // I.FamilyF i.val j.val G ∧ 2 ≤ G.card} =>
          I.forcedCost i j l_i l_j G.1) ⟨F.1, F.2, by omega⟩)

/-- Boundary case `j = n - 1` (lines 645–648): `h(i, n - 1, l_i, l_j) = ⊤` and
`f(i, n - 1, l_i, l_j) = g(i, n - 1, l_i, l_j)`. -/
theorem dpH_of_j_eq_n_sub_one {I : ThreeCostInstance} {i j : Fin (I.n + 1)}
    (hj : j.val = I.n - 1) (l_i l_j : ℕ) :
    I.dpH i j l_i l_j = ⊤ := by
  unfold dpH
  have : IsEmpty {e : Fin I.edges.length // i.val ≤ I.edges[e].u ∧ I.edges[e].u < j.val ∧
      j.val < I.edges[e].v ∧ I.edges[e].v < I.n} :=
    ⟨fun e => by have := e.2.2.2.1; have := e.2.2.2.2; omega⟩
  rw [iInf_of_isEmpty, sInf_empty]

/-- Boundary case `j = n - 1` (line 647): `f(i, n - 1, l_i, l_j) = g(i, n - 1, l_i, l_j)`. -/
theorem dpVal_of_j_eq_n_sub_one {I : ThreeCostInstance} (hI : I.Valid)
    {i j : Fin (I.n + 1)} (hij : i.val < j.val) (hjn : j.val < I.n) (hj : j.val = I.n - 1)
    (l_i l_j : ℕ) :
    I.dpVal i j l_i l_j = I.dpG i j l_i l_j := by
  rw [dpVal_eq_min hI hij hjn l_i l_j, dpH_of_j_eq_n_sub_one hj l_i l_j, min_top_right]

/-- Boundary case `j = n - 2` (lines 653–664): the only possible `y` with `j < y < n` is
`y = n - 1`, where `f(n - 2, n - 1, l_j, l_y) = g(n - 2, n - 1, l_j, l_y)`. -/
theorem dpH_of_j_eq_n_sub_two {I : ThreeCostInstance} (hI : I.Valid)
    {i j : Fin (I.n + 1)} (hj : j.val = I.n - 2) (hn : 2 ≤ I.n)
    (l_i l_j : ℕ) :
    I.dpH i j l_i l_j =
      ⨅ e : {e : Fin I.edges.length // i.val ≤ I.edges[e].u ∧ I.edges[e].u < j.val ∧
          I.edges[e].v = I.n - 1},
        ⨅ l_y : {l : ℕ // l ∈ I.levelsAt (I.n - 1) ∧
            I.AllowedEdge i.val (I.n - 1) l_i l e.1},
          ((I.edges[e.1].midCost + l_i + betaCost i.val I.edges[e.1] : ℕ) : ℕ∞) +
            I.dpG j ⟨I.n - 1, by omega⟩ l_j l_y.1 := by
  unfold dpH
  apply le_antisymm
  · refine le_iInf fun e => le_iInf fun l_y => ?_
    have hev_gt : j.val < I.edges[e.1].v := by omega
    have hev_lt : I.edges[e.1].v < I.n := by omega
    have hfin : (⟨I.edges[e.1].v, by omega⟩ : Fin (I.n + 1)) = ⟨I.n - 1, by omega⟩ :=
      Fin.ext e.2.2.2
    have hdp : I.dpVal j ⟨I.edges[e.1].v, by omega⟩ l_j l_y.1 =
        I.dpG j ⟨I.n - 1, by omega⟩ l_j l_y.1 := by
      rw [hfin]
      exact dpVal_of_j_eq_n_sub_one hI (by dsimp; omega) (by dsimp; omega) rfl l_j l_y.1
    rw [← hdp]
    let eSub : {e : Fin I.edges.length // i.val ≤ I.edges[e].u ∧ I.edges[e].u < j.val ∧
        j.val < I.edges[e].v ∧ I.edges[e].v < I.n} :=
      ⟨e.1, e.2.1, e.2.2.1, hev_gt, hev_lt⟩
    let lySub : {l : ℕ // l ∈ I.levelsAt I.edges[eSub.1].v ∧
        I.AllowedEdge i.val I.edges[eSub.1].v l_i l eSub.1} :=
      ⟨l_y.1, e.2.2.2.symm ▸ l_y.2.1, e.2.2.2.symm ▸ l_y.2.2⟩
    exact (iInf_le _ eSub).trans (iInf_le _ lySub)
  · refine le_iInf fun e => le_iInf fun l_y => ?_
    have hev_eq : I.edges[e.1].v = I.n - 1 := by
      have := e.2.2.2.1; have := e.2.2.2.2; omega
    have hfin : (⟨I.edges[e.1].v, by omega⟩ : Fin (I.n + 1)) = ⟨I.n - 1, by omega⟩ :=
      Fin.ext hev_eq
    have hdp : I.dpVal j ⟨I.edges[e.1].v, by omega⟩ l_j l_y.1 =
        I.dpG j ⟨I.n - 1, by omega⟩ l_j l_y.1 := by
      rw [hfin]
      exact dpVal_of_j_eq_n_sub_one hI (by dsimp; omega) (by dsimp; omega) rfl l_j l_y.1
    rw [hdp]
    let eSub : {e : Fin I.edges.length // i.val ≤ I.edges[e].u ∧ I.edges[e].u < j.val ∧
        I.edges[e].v = I.n - 1} := ⟨e.1, e.2.1, e.2.2.1, hev_eq⟩
    have hly1 : l_y.1 ∈ I.levelsAt (I.n - 1) := by rw [← hev_eq]; exact l_y.2.1
    have hly2 : I.AllowedEdge i.val (I.n - 1) l_i l_y.1 eSub.1 := by
      change I.edges[e.1].costAt i.val ≤ l_i ∧ I.edges[e.1].costAt (I.n - 1) ≤ l_y.1
      rw [← hev_eq]; exact l_y.2.2
    let lySub : {l : ℕ // l ∈ I.levelsAt (I.n - 1) ∧
        I.AllowedEdge i.val (I.n - 1) l_i l eSub.1} := ⟨l_y.1, hly1, hly2⟩
    exact (iInf_le _ eSub).trans (iInf_le _ lySub)

end ThreeCostInstance

end Papers.arxiv_2307_12646
