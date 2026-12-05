module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ervin Győri, Binlong Li, Nika Salia, Casey
   Tompkins, Kitti Varga, Manran Zhu, "On graphs without cycles of length 0 modulo 4",
   arXiv:2312.09999 (v1), https://arxiv.org/abs/2312.09999v1, DOI:
   https://doi.org/10.1016/j.jctb.2025.07.008. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.GraphMinor.PlanarClosedWalk.Basic
public import PaperLib.Combinatorics.GraphMinor.PlanarClosedWalk.PlanarJordan
public import Papers.arxiv_2312_09999.Prelim

/-!
# Oriented Simple Cycle Lists, Arcs, Spans, Bridges, and Crossings

Develops oriented simple cycle lists (`IsCycleList`), directed cycle arcs (`cycleArc`), cycle
spans (`cycleSpan`), cyclic 4-order (`CyclicOrder4`), cycle bridges (`IsCycleBridge`), adjustable
bridges (`IsAdjustableBridge`), crossed bridges (`AreCrossedBridges`), and path-splitting /
adjustable-path extension helpers supporting the bridge lemmas of Section 2 in
`arXiv:2312.09999v1`.

## Main declarations

* `cyclicDist_self`, `cyclicDist_inj`: modular cyclic-distance arithmetic used throughout arc and
  span proofs.
* `IsCycleList`, `mem_cycleEdgeSet_iff_exists_getElem`, `cycleEdgeSet_rotate`: oriented simple
  cycles represented as duplicate-free vertex lists of length $\ge 3$, compatible with
  `SimpleGraph.Walk.IsCycle`, `SimpleGraph.IsClosedSeqWalk`, and `SimpleGraph.cycleEdgeSet`, closed
  under `List.rotate` and `List.reverse`.
* `cycleSteps`, `cycleArc`: forward walks and simple paths along an oriented cycle list `L`,
  with exact length, support, internal disjointness, arc splitting, and odd-cycle parity helpers.
* `cycleSpan`, `CyclicOrder4`: bridge span $\sigma_C(P)$ and cyclic ordering of four distinct
  indices around a cycle, with arc-disjointness and length-partition lemmas.
* `IsCycleBridge`, `IsAdjustableBridge`, `AreCrossedBridges`: simple and adjustable bridges of a
  cycle, bridge crossing predicate, and extraction of even/odd bridges from adjustable bridges.
* `walk_split_at`, `IsAdjustablePath.append_path`, `IsAdjustablePath.deleteEdges_of_avoid`,
  `mkK4Walk`, `mkK4Walk_isPath`: path splitting, adjustable-path extension, and $K_4$-subdivision
  assembly utilities.

## Source correspondence

* `arXiv:2312.09999v1` (`main.tex`), Section 2 (lines 183–188):
  `IsCycleList`, `cycleArc`, `cycleSpan`, `CyclicOrder4`, `IsCycleBridge`, `IsAdjustableBridge`,
  `IsAdjustableBridge.exists_even_and_odd_bridge`, `AreCrossedBridges`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2312_09999

open SimpleGraph

/-! ### 1. Modular Cyclic-Distance Helpers -/

section CyclicArith

/-- The cyclic distance from an index to itself modulo `n` is `0`. -/
lemma cyclicDist_self (n i : ℕ) : (i + n - i) % n = 0 := by
  rw [Nat.add_sub_cancel_left, Nat.mod_self]

private lemma cyclicDist_eq_of_le {n i j : ℕ} (hj : j < n) (hij : i ≤ j) :
    (j + n - i) % n = j - i := by
  have h1 : j + n - i = (j - i) + n := by omega
  rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

private lemma cyclicDist_eq_of_lt {n i j : ℕ} (hi : i < n) (hji : j < i) :
    (j + n - i) % n = j + n - i :=
  Nat.mod_eq_of_lt (by omega)

/-- Cyclic distance modulo `n` between indices `< n` vanishes iff the indices are equal. -/
lemma cyclicDist_eq_zero_iff {n i j : ℕ} (hi : i < n) (hj : j < n) :
    (j + n - i) % n = 0 ↔ i = j := by
  by_cases h : i ≤ j
  · rw [cyclicDist_eq_of_le hj h]; omega
  · rw [cyclicDist_eq_of_lt hi (by omega)]; omega

/-- Distinct indices `< n` have strictly positive cyclic distance modulo `n`. -/
lemma cyclicDist_pos_of_ne {n i j : ℕ} (hi : i < n) (hj : j < n) (hne : i ≠ j) :
    0 < (j + n - i) % n := by
  have h := (cyclicDist_eq_zero_iff hi hj).not.mpr hne; omega

/-- The forward and backward cyclic distances between two distinct indices `< n` sum to `n`. -/
lemma cyclicDist_add_symm {n i j : ℕ} (hi : i < n) (hj : j < n) (hne : i ≠ j) :
    (j + n - i) % n + (i + n - j) % n = n := by
  by_cases h : i ≤ j
  · rw [cyclicDist_eq_of_le hj h, cyclicDist_eq_of_lt hj (by omega)]; omega
  · rw [cyclicDist_eq_of_lt hi (by omega), cyclicDist_eq_of_le hi (by omega)]; omega

/-- Advancing `i` by the cyclic distance to `j` modulo `n` recovers `j`. -/
lemma add_cyclicDist_mod {n i j : ℕ} (hi : i < n) (hj : j < n) :
    (i + (j + n - i) % n) % n = j := by
  by_cases h : i ≤ j
  · rw [cyclicDist_eq_of_le hj h, Nat.add_sub_of_le h, Nat.mod_eq_of_lt hj]
  · rw [cyclicDist_eq_of_lt hi (by omega), show i + (j + n - i) = j + n by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt hj]

/-- Cyclic distance from a fixed base `i < n` is injective on indices `< n`. -/
lemma cyclicDist_inj {n i a b : ℕ} (hi : i < n) (ha : a < n) (hb : b < n)
    (heq : (a + n - i) % n = (b + n - i) % n) : a = b := by
  rw [← add_cyclicDist_mod hi ha, ← add_cyclicDist_mod hi hb, heq]

private lemma cyclicDist_add_mod {n i m : ℕ} (hi : i < n) (hm : m < n) :
    ((i + m) % n + n - i) % n = m := by
  by_cases h : i + m < n
  · rw [Nat.mod_eq_of_lt h, cyclicDist_eq_of_le h (by omega)]; omega
  · set r := i + m - n
    have hmod : (i + m) % n = r := by
      rw [show i + m = r + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hmod, cyclicDist_eq_of_lt hi (by omega)]; omega

/-- Additivity of cyclic distance along an ordered triple `(i, k, j)` modulo `n`. -/
lemma cyclicDist_triangle {n i k j : ℕ} (hi : i < n) (hk : k < n) (hj : j < n)
    (hle : (k + n - i) % n ≤ (j + n - i) % n) :
    (k + n - i) % n + (j + n - k) % n = (j + n - i) % n := by
  set a := (k + n - i) % n; set b := (j + n - i) % n
  have ha : a < n := Nat.mod_lt _ (by omega); have hb : b < n := Nat.mod_lt _ (by omega)
  have h1 : (k + (b - a)) % n = j := by
    rw [← add_cyclicDist_mod hi hk, Nat.mod_add_mod, add_assoc, Nat.add_sub_of_le hle]
    exact add_cyclicDist_mod hi hj
  have h2 : (j + n - k) % n = b - a := by rw [← h1]; exact cyclicDist_add_mod hk (by omega)
  omega

private lemma eq_left_or_right_of_cyclicDist_le {n i j k : ℕ} (hi : i < n) (hj : j < n)
    (hk : k < n) (hij : i ≠ j)
    (h1 : (k + n - i) % n ≤ (j + n - i) % n) (h2 : (k + n - j) % n ≤ (i + n - j) % n) :
    k = i ∨ k = j := by
  have hsum := cyclicDist_add_symm hi hj hij
  have ht1 := cyclicDist_triangle hi hk hj h1
  have ht2 := cyclicDist_triangle hj hk hi h2
  by_cases hkj : k = j
  · exact Or.inr hkj
  · have hsym := cyclicDist_add_symm hk hj hkj
    exact Or.inl ((cyclicDist_eq_zero_iff hi hk).mp (by omega)).symm

end CyclicArith

/-! ### 2. Oriented Simple Cycle Lists (`IsCycleList`, `SimpleGraph.cycleEdgeSet`) -/

section CycleList
variable {V : Type*}

/-- An oriented simple cycle in $G$ represented as a duplicate-free vertex list $L$ of length at
least $3$ in which consecutive vertices (wrapping modulo $|L|$) are adjacent in $G$. -/
def IsCycleList (G : SimpleGraph V) (L : List V) : Prop :=
  3 ≤ L.length ∧ L.Nodup ∧
    ∀ (i : ℕ) (hi : i < L.length),
      G.Adj (L[i]'hi) (L[(i + 1) % L.length]'(Nat.mod_lt _ (by omega)))

/-- Definitional expansion of `IsCycleList`. -/
lemma isCycleList_def (G : SimpleGraph V) (L : List V) :
    IsCycleList G L = (3 ≤ L.length ∧ L.Nodup ∧
      ∀ (i : ℕ) (hi : i < L.length),
        G.Adj (L[i]'hi) (L[(i + 1) % L.length]'(Nat.mod_lt _ (by omega)))) := rfl

/-- Unfolding characterization of `IsCycleList`. -/
@[simp, grind =]
lemma isCycleList_iff (G : SimpleGraph V) (L : List V) :
    IsCycleList G L ↔ 3 ≤ L.length ∧ L.Nodup ∧
      ∀ (i : ℕ) (hi : i < L.length),
        G.Adj (L[i]'hi) (L[(i + 1) % L.length]'(Nat.mod_lt _ (by omega))) := Iff.rfl

/-- Index-level membership characterization of `SimpleGraph.cycleEdgeSet`. -/
lemma mem_cycleEdgeSet_iff_exists_getElem (L : List V) (e : Sym2 V) :
    e ∈ cycleEdgeSet L ↔ ∃ (i : ℕ) (hi : i < L.length),
      e = s(L[i]'hi, L[(i + 1) % L.length]'(Nat.mod_lt _ (by omega))) := by
  constructor
  · rintro ⟨_, ⟨i, hi, rfl⟩, rfl⟩; exact ⟨i, hi, rfl⟩
  · rintro ⟨i, hi, rfl⟩; exact ⟨_, ⟨i, hi, rfl⟩, rfl⟩

/-- Every cycle list has strictly positive length. -/
lemma IsCycleList.pos_length {G : SimpleGraph V} {L : List V} (hL : IsCycleList G L) :
    0 < L.length := by have := hL.1; omega

/-- Every cycle list is nonempty. -/
lemma IsCycleList.ne_nil {G : SimpleGraph V} {L : List V} (hL : IsCycleList G L) : L ≠ [] :=
  List.ne_nil_of_length_pos hL.pos_length

/-- Indexing into a cycle list is injective. -/
lemma IsCycleList.getElem_inj {G : SimpleGraph V} {L : List V} (hL : IsCycleList G L)
    {i j : ℕ} (hi : i < L.length) (hj : j < L.length) (h : L[i]'hi = L[j]'hj) : i = j :=
  congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hL.2.1) (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) h)

/-- Monotonicity of `IsCycleList` under spanning supergraphs. -/
theorem IsCycleList.mono {G H : SimpleGraph V} (hle : G ≤ H) {L : List V}
    (hL : IsCycleList G L) : IsCycleList H L :=
  ⟨hL.1, hL.2.1, fun i hi ↦ hle (hL.2.2 i hi)⟩

/-- Rotating a cycle list by `k` steps preserves `IsCycleList`. -/
theorem IsCycleList.rotate {G : SimpleGraph V} {L : List V} (hL : IsCycleList G L) (k : ℕ) :
    IsCycleList G (L.rotate k) := by
  have hpos := hL.pos_length
  refine ⟨by simpa using hL.1, by simpa using hL.2.1, fun i hi ↦ ?_⟩
  have hmod : ((i + 1) % L.length + k) % L.length = ((i + k) % L.length + 1) % L.length := by
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_mod (a := (i + k) % L.length),
      Nat.mod_mod, ← Nat.add_mod]; congr 1; omega
  simp only [List.length_rotate, List.getElem_rotate, hmod]
  exact hL.2.2 _ (Nat.mod_lt _ hpos)

/-- Reversing a cycle list preserves `IsCycleList`. -/
theorem IsCycleList.reverse {G : SimpleGraph V} {L : List V} (hL : IsCycleList G L) :
    IsCycleList G L.reverse := by
  have hpos := hL.pos_length
  refine ⟨by simpa using hL.1, by simpa using hL.2.1, fun i hi ↦ ?_⟩
  have hi' : i < L.length := by simpa using hi
  simp only [List.length_reverse, List.getElem_reverse]
  by_cases hlast : i + 1 = L.length
  · have hm : (i + 1) % L.length = 0 := by rw [hlast, Nat.mod_self]
    have h0 : L.length - 1 - i = 0 := by omega
    have h1 : L.length - 1 - (i + 1) % L.length = L.length - 1 := by rw [hm]; omega
    have hm' : (L.length - 1 + 1) % L.length = 0 := by
      rw [Nat.sub_add_cancel (by omega), Nat.mod_self]
    simpa [h0, h1, hm'] using (hL.2.2 (L.length - 1) (by omega)).symm
  · have hm : (i + 1) % L.length = i + 1 := Nat.mod_eq_of_lt (by omega)
    set j := L.length - 1 - (i + 1)
    have hj1 : (j + 1) % L.length = L.length - 1 - i := by rw [Nat.mod_eq_of_lt (by omega)]; omega
    simpa [hm, j, hj1] using (hL.2.2 j (by omega)).symm

/-- `SimpleGraph.cycleEdgeSet` is invariant under cyclic rotation. -/
theorem cycleEdgeSet_rotate (L : List V) (k : ℕ) :
    cycleEdgeSet (L.rotate k) = cycleEdgeSet L := by
  ext e; simp only [mem_cycleEdgeSet_iff_exists_getElem, List.length_rotate]
  constructor
  · rintro ⟨i, hi, rfl⟩
    have hpos : 0 < L.length := by omega
    have hmod : ((i + 1) % L.length + k) % L.length = ((i + k) % L.length + 1) % L.length := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_mod (a := (i + k) % L.length),
        Nat.mod_mod, ← Nat.add_mod]; congr 1; omega
    exact ⟨(i + k) % L.length, Nat.mod_lt _ hpos, by simp [List.getElem_rotate, hmod]⟩
  · rintro ⟨j, hj, rfl⟩
    have hpos : 0 < L.length := by omega
    set r := k % L.length; have hr : r < L.length := Nat.mod_lt _ hpos
    set i := (j + L.length - r) % L.length; have hi : i < L.length := Nat.mod_lt _ hpos
    have hik : (i + k) % L.length = j := by
      calc (i + k) % L.length = (i + r) % L.length := by
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        _ = j := by simpa [i, Nat.add_comm] using add_cyclicDist_mod hr hj
    have hi1k : ((i + 1) % L.length + k) % L.length = (j + 1) % L.length := by
      have hmod : ((i + 1) % L.length + k) % L.length = ((i + k) % L.length + 1) % L.length := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_mod (a := (i + k) % L.length),
          Nat.mod_mod, ← Nat.add_mod]; congr 1; omega
      rw [hmod, hik]
    exact ⟨i, hi, by simp [List.getElem_rotate, hik, hi1k]⟩

/-- Every `IsCycleList` is a closed vertex-sequence walk (`SimpleGraph.IsClosedSeqWalk`). -/
theorem IsCycleList.isClosedSeqWalk {G : SimpleGraph V} {L : List V} (hL : IsCycleList G L) :
    G.IsClosedSeqWalk L := by
  have hpos := hL.pos_length
  refine ⟨hL.ne_nil, List.isChain_iff_getElem.mpr fun i hi ↦
    Or.inr (by simpa [Nat.mod_eq_of_lt hi] using hL.2.2 i (by omega)), ?_⟩
  rw [List.head_eq_getElem_zero, List.getLast_eq_getElem]
  have hm : (L.length - 1 + 1) % L.length = 0 := by rw [Nat.sub_add_cancel hpos, Nat.mod_self]
  exact Or.inr (by simpa [hm] using (hL.2.2 (L.length - 1) (by omega)).symm)

/-- A duplicate-free closed vertex-sequence walk of length at least $3$ is an `IsCycleList`. -/
theorem isCycleList_of_isClosedSeqWalk {G : SimpleGraph V} {L : List V}
    (hc : G.IsClosedSeqWalk L) (hlen : 3 ≤ L.length) (hnod : L.Nodup) : IsCycleList G L := by
  refine ⟨hlen, hnod, fun i hi ↦ ?_⟩
  obtain ⟨hne, hchain, hlast⟩ := hc
  by_cases h : i + 1 < L.length
  · rcases (List.isChain_iff_getElem.mp hchain) i h with heq | hadj
    · have hfin : (⟨i, hi⟩ : Fin L.length) = ⟨i + 1, h⟩ :=
        (List.nodup_iff_injective_getElem.mp hnod) heq
      have hval : i = i + 1 := congrArg Fin.val hfin
      omega
    · simpa [Nat.mod_eq_of_lt h] using hadj
  · have hi_eq : i = L.length - 1 := by omega
    have hm : (i + 1) % L.length = 0 := by rw [hi_eq, Nat.sub_add_cancel (by omega), Nat.mod_self]
    rw [List.head_eq_getElem_zero, List.getLast_eq_getElem] at hlast
    rcases hlast with heq | hadj
    · have hfin : (⟨0, by omega⟩ : Fin L.length) = ⟨L.length - 1, by omega⟩ :=
        (List.nodup_iff_injective_getElem.mp hnod) heq
      have hval : 0 = L.length - 1 := congrArg Fin.val hfin
      omega
    · have hadj' : G.Adj (L[i]'hi) (L[0]'(by omega)) := by simpa [hi_eq] using hadj.symm
      simpa [hm] using hadj'

/-- Dropping the repeated final vertex of a `Walk.IsCycle` yields an `IsCycleList` with the same
length and vertex set. -/
theorem isCycleList_of_walk_isCycle {G : SimpleGraph V} {v : V} {c : G.Walk v v}
    (hc : c.IsCycle) :
    IsCycleList G c.support.dropLast ∧ c.support.dropLast.length = c.length ∧
      ∀ x : V, x ∈ c.support.dropLast ↔ x ∈ c.support := by
  have hlen : c.support.dropLast.length = c.length := by simp [Walk.length_support c]
  have hget : ∀ (i : ℕ) (hi : i < c.support.dropLast.length),
      c.support.dropLast[i]'hi = c.getVert i := fun i hi ↦ by
    rw [List.getElem_dropLast, Walk.getVert_eq_support_getElem c (by omega)]
  have hnod : c.support.dropLast.Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro ⟨i, hi⟩ ⟨j, hj⟩ heq
    have hij : c.getVert i = c.getVert j := by simpa [hget] using heq
    cases c with
    | nil => exact absurd Walk.Nil.nil hc.not_nil
    | @cons _ w _ hadj p =>
      have ⟨hp, _⟩ := (Walk.cons_isCycle_iff p hadj).mp hc
      simp only [Walk.length_cons] at hlen
      rcases i with _ | i <;> rcases j with _ | j
      · rfl
      · exfalso
        have hmem : p.getVert j = p.getVert p.length := by simpa [p.getVert_length] using hij.symm
        have := hp.getVert_injOn (x₁ := j) (x₂ := p.length)
          (by simp only [Set.mem_ofPred_eq]; omega) (by simp only [Set.mem_ofPred_eq]; omega) hmem
        omega
      · exfalso
        have hmem : p.getVert i = p.getVert p.length := by simpa [p.getVert_length] using hij
        have := hp.getVert_injOn (x₁ := i) (x₂ := p.length)
          (by simp only [Set.mem_ofPred_eq]; omega) (by simp only [Set.mem_ofPred_eq]; omega) hmem
        omega
      · simp only [Walk.getVert_cons_succ] at hij
        have := hp.getVert_injOn (x₁ := i) (x₂ := j)
          (by simp only [Set.mem_ofPred_eq]; omega) (by simp only [Set.mem_ofPred_eq]; omega) hij
        exact Fin.ext (by simp [this])
  have hcyc : IsCycleList G c.support.dropLast := by
    refine ⟨by rw [hlen]; exact hc.three_le_length, hnod, fun i hi ↦ ?_⟩
    rw [hget i hi, hget ((i + 1) % c.support.dropLast.length) (Nat.mod_lt _ (by omega))]
    by_cases hlast : i + 1 < c.support.dropLast.length
    · rw [Nat.mod_eq_of_lt hlast]; exact c.adj_getVert_succ (by omega)
    · have h3 := hc.three_le_length
      have hi_eq : i = c.length - 1 := by omega
      have hm : (i + 1) % c.support.dropLast.length = 0 := by
        rw [hlen, hi_eq, Nat.sub_add_cancel (by omega), Nat.mod_self]
      have hadj := c.adj_getVert_succ (i := c.length - 1) (by omega)
      have hlv : c.getVert (c.length - 1 + 1) = v := by
        rw [Nat.sub_add_cancel (by omega), c.getVert_length]
      rw [hm, Walk.getVert_zero, hi_eq]; rwa [hlv] at hadj
  refine ⟨hcyc, hlen, fun x ↦ ⟨fun hx ↦ List.dropLast_subset _ hx, fun hx ↦ ?_⟩⟩
  obtain ⟨i, rfl, hi⟩ := Walk.mem_support_iff_exists_getVert.mp hx
  by_cases hlt : i < c.length
  · exact List.mem_iff_getElem.mpr ⟨i, by omega, hget i (by omega)⟩
  · have hi_eq : i = c.length := by omega
    rw [hi_eq, c.getVert_length, List.mem_iff_getElem]
    exact ⟨0, by have := hc.three_le_length; omega,
      by rw [hget 0 (by have := hc.three_le_length; omega), c.getVert_zero]⟩

/-- Positive witness: `[0, 1, 2]` is a cycle list in `cycleGraph 3`. -/
theorem isCycleList_cycleGraph_three : IsCycleList (cycleGraph 3) [0, 1, 2] :=
  isCycleList_of_isClosedSeqWalk isClosedSeqWalk_cycleGraph_three (by decide) (by decide)

/-- Negative witness: the empty graph `⊥` on `Fin 3` admits no cycle list. -/
theorem not_isCycleList_bot_fin_three (L : List (Fin 3)) :
    ¬ IsCycleList (⊥ : SimpleGraph (Fin 3)) L :=
  fun hL ↦ hL.2.2 0 hL.pos_length

end CycleList

/-! ### 3. Directed Cycle Steps, `cycleArc`, and `Walk.IsCycle` Conversion -/

section CycleArc
variable {V : Type*}

/-- Forward walk of `k` steps along a cycle list `L` starting at index `i % L.length`. -/
def cycleSteps (G : SimpleGraph V) {L : List V} (hL : IsCycleList G L) (i : ℕ) :
    (k : ℕ) → G.Walk (L[i % L.length]'(Nat.mod_lt _ hL.pos_length))
      (L[(i + k) % L.length]'(Nat.mod_lt _ hL.pos_length))
  | 0 => Walk.copy .nil rfl (by simp)
  | k + 1 =>
    let hadj : G.Adj (L[i % L.length]'(Nat.mod_lt _ hL.pos_length))
        (L[(i + 1) % L.length]'(Nat.mod_lt _ hL.pos_length)) := by
      have hidx : (i % L.length + 1) % L.length = (i + 1) % L.length := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      simpa [hidx] using hL.2.2 (i % L.length) (Nat.mod_lt _ hL.pos_length)
    Walk.copy (.cons hadj (cycleSteps G hL (i + 1) k)) rfl (by congr 2; omega)

/-- `cycleSteps G hL i k` has length `k`. -/
@[simp]
lemma cycleSteps_length {G : SimpleGraph V} {L : List V} (hL : IsCycleList G L)
    (i k : ℕ) : (cycleSteps G hL i k).length = k := by
  induction k generalizing i with | zero => simp [cycleSteps] | succ k ih => simp [cycleSteps, ih]

/-- Indexing of `cycleSteps G hL i k` along `L`. -/
lemma cycleSteps_getVert {G : SimpleGraph V} {L : List V} (hL : IsCycleList G L)
    (i k m : ℕ) (hm : m ≤ k) :
    (cycleSteps G hL i k).getVert m = L[(i + m) % L.length]'(Nat.mod_lt _ hL.pos_length) := by
  induction k generalizing i m with
  | zero =>
    obtain rfl : m = 0 := by omega
    simp [cycleSteps]
  | succ k ih =>
    cases m with
    | zero => simp [cycleSteps]
    | succ m =>
      simp only [cycleSteps, Walk.getVert_copy, Walk.getVert_cons_succ]
      rw [ih (i + 1) m (by omega)]; congr 2; omega

private lemma cycleSteps_mem_support_iff {G : SimpleGraph V} {L : List V} (hL : IsCycleList G L)
    (i k : ℕ) (x : V) :
    x ∈ (cycleSteps G hL i k).support ↔
      ∃ m ≤ k, x = L[(i + m) % L.length]'(Nat.mod_lt _ hL.pos_length) := by
  rw [Walk.mem_support_iff_exists_getVert, cycleSteps_length]
  exact ⟨fun ⟨m, hx, hm⟩ ↦ ⟨m, hm, hx.symm.trans (cycleSteps_getVert hL i k m hm)⟩,
    fun ⟨m, hm, hx⟩ ↦ ⟨m, (cycleSteps_getVert hL i k m hm).trans hx.symm, hm⟩⟩

private lemma cycleSteps_isPath {G : SimpleGraph V} {L : List V} (hL : IsCycleList G L)
    (i k : ℕ) (hk : k < L.length) : (cycleSteps G hL i k).IsPath := by
  rw [Walk.isPath_def, List.nodup_iff_injective_getElem]
  intro ⟨a, ha⟩ ⟨b, hb⟩ heq
  have hlen : (cycleSteps G hL i k).support.length = k + 1 := by
    rw [Walk.length_support, cycleSteps_length]
  have ha' : a ≤ k := by omega
  have hb' : b ≤ k := by omega
  have hg : L[(i + a) % L.length]'(Nat.mod_lt _ hL.pos_length) =
      L[(i + b) % L.length]'(Nat.mod_lt _ hL.pos_length) := by
    rw [← cycleSteps_getVert hL i k a ha', ← cycleSteps_getVert hL i k b hb',
      Walk.getVert_eq_support_getElem _ (by rw [cycleSteps_length]; exact ha'),
      Walk.getVert_eq_support_getElem _ (by rw [cycleSteps_length]; exact hb')]
    exact heq
  have hmod := hL.getElem_inj _ _ hg
  have h1 := cyclicDist_add_mod (Nat.mod_lt i hL.pos_length) (by omega : a < L.length)
  have h2 := cyclicDist_add_mod (Nat.mod_lt i hL.pos_length) (by omega : b < L.length)
  have hmod' : (i % L.length + a) % L.length = (i % L.length + b) % L.length := by
    simpa [Nat.add_mod, Nat.mod_mod] using hmod
  exact Fin.ext <| h1.symm.trans <|
    (congrArg (fun t ↦ (t + L.length - i % L.length) % L.length) hmod').trans h2

private lemma cycleSteps_edges_subset {G : SimpleGraph V} {L : List V} (hL : IsCycleList G L)
    (i k : ℕ) {e : Sym2 V} (he : e ∈ (cycleSteps G hL i k).edges) : e ∈ cycleEdgeSet L := by
  induction k generalizing i with
  | zero => simp [cycleSteps] at he
  | succ k ih =>
    simp only [cycleSteps, Walk.edges_copy, Walk.edges_cons, List.mem_cons] at he
    rcases he with rfl | he'
    · have hidx : (i % L.length + 1) % L.length = (i + 1) % L.length := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      exact (mem_cycleEdgeSet_iff_exists_getElem L _).mpr
        ⟨i % L.length, Nat.mod_lt _ hL.pos_length, by simp [hidx]⟩
    · exact ih (i + 1) he'

/-- Convert an `IsCycleList` into a closed `SimpleGraph.Walk` based at `L[0]`. -/
def IsCycleList.toWalk {G : SimpleGraph V} {L : List V} (hL : IsCycleList G L) :
    G.Walk (L[0]'hL.pos_length) (L[0]'hL.pos_length) :=
  let h1 : 1 < L.length := by have := hL.1; omega
  let hadj : G.Adj (L[0]'hL.pos_length) (L[1]'h1) := by
    simpa [Nat.mod_eq_of_lt h1] using hL.2.2 0 hL.pos_length
  let rest : G.Walk (L[1]'h1) (L[0]'hL.pos_length) :=
    (cycleSteps G hL 1 (L.length - 1)).copy
      (by congr 1; exact Nat.mod_eq_of_lt h1)
      (by congr 1; rw [Nat.add_sub_of_le hL.pos_length, Nat.mod_self])
  .cons hadj rest

/-- `IsCycleList.toWalk` has length equal to `L.length`. -/
@[simp]
lemma IsCycleList.toWalk_length {G : SimpleGraph V} {L : List V} (hL : IsCycleList G L) :
    hL.toWalk.length = L.length := by
  simp only [IsCycleList.toWalk, Walk.length_cons, Walk.length_copy, cycleSteps_length]
  have := hL.1; omega

/-- `IsCycleList.toWalk` is a simple cycle (`Walk.IsCycle`). -/
theorem IsCycleList.toWalk_isCycle {G : SimpleGraph V} {L : List V} (hL : IsCycleList G L) :
    hL.toWalk.IsCycle := by
  rw [Walk.isCycle_iff_isPath_tail_and_le_length, toWalk_length]
  refine ⟨?_, hL.1⟩
  dsimp only [IsCycleList.toWalk]
  simp only [Walk.tail_cons, Walk.getVert_cons_succ, Walk.isPath_copy]
  exact cycleSteps_isPath hL 1 (L.length - 1) (by have := hL.1; omega)

/-- Membership in `hL.toWalk.support` is equivalent to membership in `L`. -/
@[simp]
lemma IsCycleList.toWalk_mem_support_iff {G : SimpleGraph V} {L : List V}
    (hL : IsCycleList G L) (x : V) : x ∈ hL.toWalk.support ↔ x ∈ L := by
  rw [IsCycleList.toWalk, Walk.support_cons, List.mem_cons, Walk.support_copy,
    cycleSteps_mem_support_iff, List.mem_iff_getElem]
  constructor
  · rintro (rfl | ⟨m, _, rfl⟩)
    · exact ⟨0, hL.pos_length, rfl⟩
    · exact ⟨(1 + m) % L.length, Nat.mod_lt _ hL.pos_length, rfl⟩
  · rintro ⟨i, hi, rfl⟩
    rcases i with _ | j
    · exact Or.inl rfl
    · exact Or.inr ⟨j, by omega, by congr 1; rw [Nat.mod_eq_of_lt (by omega)]; omega⟩

/-- Every `IsCycleList` yields a `Walk.IsCycle` with the same length and vertex support. -/
theorem IsCycleList.exists_walk_isCycle {G : SimpleGraph V} {L : List V} (hL : IsCycleList G L) :
    ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ c.length = L.length ∧
      ∀ x : V, x ∈ c.support ↔ x ∈ L :=
  ⟨L[0]'hL.pos_length, hL.toWalk, hL.toWalk_isCycle, hL.toWalk_length, hL.toWalk_mem_support_iff⟩

/-- Forward simple arc along an oriented cycle list $L$ from index $i$ to index $j$. -/
def cycleArc (G : SimpleGraph V) {L : List V} (hL : IsCycleList G L)
    (i j : ℕ) (hi : i < L.length) (hj : j < L.length) :
    G.Walk (L[i]'hi) (L[j]'hj) :=
  (cycleSteps G hL i ((j + L.length - i) % L.length)).copy
    (by congr 1; exact Nat.mod_eq_of_lt hi)
    (by congr 1; exact add_cyclicDist_mod hi hj)

/-- The length of `cycleArc G hL i j hi hj` equals `(j + L.length - i) % L.length`. -/
@[simp]
lemma cycleArc_length (G : SimpleGraph V) {L : List V} (hL : IsCycleList G L)
    (i j : ℕ) (hi : i < L.length) (hj : j < L.length) :
    (cycleArc G hL i j hi hj).length = (j + L.length - i) % L.length := by
  simp [cycleArc]

/-- Indexing of `cycleArc G hL i j hi hj` along `L`. -/
lemma cycleArc_getVert (G : SimpleGraph V) {L : List V} (hL : IsCycleList G L)
    {i j m : ℕ} (hi : i < L.length) (hj : j < L.length)
    (hm : m ≤ (j + L.length - i) % L.length) :
    (cycleArc G hL i j hi hj).getVert m = L[(i + m) % L.length]'(Nat.mod_lt _ hL.pos_length) := by
  simp only [cycleArc, Walk.getVert_copy]
  exact cycleSteps_getVert hL i _ m hm

/-- Every `cycleArc` is a simple path. -/
theorem cycleArc_isPath (G : SimpleGraph V) {L : List V} (hL : IsCycleList G L)
    (i j : ℕ) (hi : i < L.length) (hj : j < L.length) :
    (cycleArc G hL i j hi hj).IsPath := by
  simp only [cycleArc, Walk.isPath_copy]
  exact cycleSteps_isPath hL i _ (Nat.mod_lt _ hL.pos_length)

/-- The lengths of complementary arcs `cycleArc i j` and `cycleArc j i` sum to `L.length`. -/
theorem cycleArc_length_add_symm (G : SimpleGraph V) {L : List V} (hL : IsCycleList G L)
    {i j : ℕ} (hi : i < L.length) (hj : j < L.length) (hne : i ≠ j) :
    (cycleArc G hL i j hi hj).length + (cycleArc G hL j i hj hi).length = L.length := by
  simp only [cycleArc_length]; exact cyclicDist_add_symm hi hj hne

/-- Cyclic-interval characterization of vertex membership in `cycleArc G hL i j hi hj`. -/
theorem cycleArc_mem_support_iff (G : SimpleGraph V) {L : List V} (hL : IsCycleList G L)
    {i j : ℕ} (hi : i < L.length) (hj : j < L.length) (x : V) :
    x ∈ (cycleArc G hL i j hi hj).support ↔
      ∃ (k : ℕ) (hk : k < L.length), x = L[k]'hk ∧
        (k + L.length - i) % L.length ≤ (j + L.length - i) % L.length := by
  rw [cycleArc, Walk.support_copy, cycleSteps_mem_support_iff]
  have hlt : (j + L.length - i) % L.length < L.length := Nat.mod_lt _ hL.pos_length
  constructor
  · rintro ⟨m, hm, rfl⟩
    exact ⟨(i + m) % L.length, Nat.mod_lt _ hL.pos_length, rfl,
      by rw [cyclicDist_add_mod hi (by omega)]; exact hm⟩
  · rintro ⟨k, hk, rfl, hle⟩
    exact ⟨(k + L.length - i) % L.length, hle, by congr 1; exact (add_cyclicDist_mod hi hk).symm⟩

/-- Every vertex of a `cycleArc` belongs to `L`. -/
lemma cycleArc_mem_list (G : SimpleGraph V) {L : List V} (hL : IsCycleList G L)
    {i j : ℕ} (hi : i < L.length) (hj : j < L.length) {x : V}
    (hx : x ∈ (cycleArc G hL i j hi hj).support) : x ∈ L := by
  obtain ⟨_, hk, rfl, _⟩ := (cycleArc_mem_support_iff G hL hi hj x).mp hx; exact List.getElem_mem hk

/-- Every edge of a `cycleArc` lies in `cycleEdgeSet L`. -/
lemma cycleArc_edges_subset (G : SimpleGraph V) {L : List V} (hL : IsCycleList G L)
    {i j : ℕ} (hi : i < L.length) (hj : j < L.length) {e : Sym2 V}
    (he : e ∈ (cycleArc G hL i j hi hj).edges) : e ∈ cycleEdgeSet L := by
  rw [cycleArc, Walk.edges_copy] at he; exact cycleSteps_edges_subset hL i _ he

/-- Complementary arcs `cycleArc i j` and `(cycleArc j i).reverse` meet only at `{L[i], L[j]}`. -/
theorem cycleArc_internallyDisjoint (G : SimpleGraph V) {L : List V} (hL : IsCycleList G L)
    {i j : ℕ} (hi : i < L.length) (hj : j < L.length) (hne : i ≠ j) {x : V}
    (hx1 : x ∈ (cycleArc G hL i j hi hj).support)
    (hx2 : x ∈ (cycleArc G hL j i hj hi).reverse.support) :
    x = L[i]'hi ∨ x = L[j]'hj := by
  rw [Walk.support_reverse, List.mem_reverse] at hx2
  obtain ⟨k₁, hk₁, rfl, hle₁⟩ := (cycleArc_mem_support_iff G hL hi hj x).mp hx1
  obtain ⟨k₂, hk₂, heq, hle₂⟩ := (cycleArc_mem_support_iff G hL hj hi _).mp hx2
  obtain rfl : k₁ = k₂ := hL.getElem_inj hk₁ hk₂ heq
  rcases eq_left_or_right_of_cyclicDist_le hi hj hk₁ hne hle₁ hle₂ with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- Splitting a `cycleArc` at an intermediate cyclic index `k`: lengths add, supports partition,
and the two subarcs intersect exclusively at `L[k]`. -/
theorem cycleArc_split (G : SimpleGraph V) {L : List V} (hL : IsCycleList G L)
    {i k j : ℕ} (hi : i < L.length) (hk : k < L.length) (hj : j < L.length)
    (hle : (k + L.length - i) % L.length ≤ (j + L.length - i) % L.length) :
    ((cycleArc G hL i k hi hk).append (cycleArc G hL k j hk hj)).length =
        (cycleArc G hL i j hi hj).length ∧
      (∀ x : V, x ∈ ((cycleArc G hL i k hi hk).append (cycleArc G hL k j hk hj)).support ↔
        x ∈ (cycleArc G hL i j hi hj).support) ∧
      (∀ x : V, x ∈ (cycleArc G hL i k hi hk).support →
        x ∈ (cycleArc G hL k j hk hj).support → x = L[k]'hk) := by
  have htri := cyclicDist_triangle hi hk hj hle
  refine ⟨by simp [Walk.length_append, htri], fun x ↦ ?_, fun x hx1 hx2 ↦ ?_⟩
  · rw [Walk.mem_support_append_iff, cycleArc_mem_support_iff, cycleArc_mem_support_iff,
      cycleArc_mem_support_iff]
    constructor
    · rintro (⟨m, hm, rfl, hmk⟩ | ⟨m, hm, rfl, hmj⟩)
      · exact ⟨m, hm, rfl, le_trans hmk hle⟩
      · refine ⟨m, hm, rfl, ?_⟩
        have h2 : (i + ((k + L.length - i) % L.length + (m + L.length - k) % L.length)) %
            L.length = m := by
          rw [← add_assoc, ← Nat.mod_add_mod, add_cyclicDist_mod hi hk, add_cyclicDist_mod hk hm]
        have hlt_j : (j + L.length - i) % L.length < L.length := Nat.mod_lt _ hL.pos_length
        have h3 := cyclicDist_add_mod hi (m := (k + L.length - i) % L.length +
          (m + L.length - k) % L.length) (by omega)
        rw [h2] at h3; omega
    · rintro ⟨m, hm, rfl, hmj⟩
      by_cases hmk : (m + L.length - i) % L.length ≤ (k + L.length - i) % L.length
      · exact Or.inl ⟨m, hm, rfl, hmk⟩
      · have htm := cyclicDist_triangle hi hk hm (by omega)
        exact Or.inr ⟨m, hm, rfl, by omega⟩
  · obtain ⟨m₁, hm₁, rfl, h1⟩ := (cycleArc_mem_support_iff G hL hi hk x).mp hx1
    obtain ⟨m₂, hm₂, heq, h2⟩ := (cycleArc_mem_support_iff G hL hk hj _).mp hx2
    obtain rfl : m₁ = m₂ := hL.getElem_inj hm₁ hm₂ heq
    have htm := cyclicDist_triangle hi hm₁ hk h1
    by_cases hmk : m₁ = k
    · subst hmk; rfl
    · have hsym := cyclicDist_add_symm hm₁ hk hmk
      have hlt_j : (j + L.length - i) % L.length < L.length := Nat.mod_lt _ hL.pos_length
      omega

/-- Every odd cycle list connects any two distinct vertices on it by both an even and an odd simple
path whose lengths sum to `L.length` and whose vertices lie on `L`. -/
theorem IsCycleList.exists_even_and_odd_arc {G : SimpleGraph V} {L : List V}
    (hL : IsCycleList G L) (hodd : Odd L.length) {u v : V} (hu : u ∈ L) (hv : v ∈ L)
    (huv : u ≠ v) :
    ∃ (pe po : G.Walk u v), pe.IsPath ∧ po.IsPath ∧ Even pe.length ∧ Odd po.length ∧
      pe.length + po.length = L.length ∧
      (∀ z ∈ pe.support, z ∈ L) ∧ (∀ z ∈ po.support, z ∈ L) := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hu
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hv
  have hij : i ≠ j := fun h ↦ huv (by subst h; rfl)
  let a := cycleArc G hL i j hi hj
  let b := (cycleArc G hL j i hj hi).reverse
  have hsum : a.length + b.length = L.length := by
    simpa [a, b, Walk.length_reverse] using cycleArc_length_add_symm G hL hi hj hij
  have ha : a.IsPath := cycleArc_isPath G hL i j hi hj
  have hb : b.IsPath := (cycleArc_isPath G hL j i hj hi).reverse
  have haL : ∀ z ∈ a.support, z ∈ L := fun _ hz ↦ cycleArc_mem_list G hL hi hj hz
  have hbL : ∀ z ∈ b.support, z ∈ L := fun _ hz ↦
    cycleArc_mem_list G hL hj hi (by simpa [b, Walk.support_reverse] using hz)
  rcases Nat.even_or_odd a.length with hae | hao
  · refine ⟨a, b, ha, hb, hae, ?_, hsum, haL, hbL⟩
    rw [Nat.even_iff] at hae; rw [Nat.odd_iff] at hodd ⊢; omega
  · refine ⟨b, a, hb, ha, ?_, hao, by omega, hbL, haL⟩
    rw [Nat.odd_iff] at hao hodd; rw [Nat.even_iff]; omega

/-- Given three pairwise distinct vertices $x, z, y$ on a cycle list $L$, either $L$ or
$L.\mathrm{reverse}$ orients them in cyclic order $x, z, y$. -/
theorem IsCycleList.exists_oriented_three {G : SimpleGraph V} {L : List V} (hL : IsCycleList G L)
    {x z y : V} (hx : x ∈ L) (hz : z ∈ L) (hy : y ∈ L)
    (hxz : x ≠ z) (hxy : x ≠ y) (hzy : z ≠ y) :
    ∃ (L' : List V), IsCycleList G L' ∧ ∃ (ix iz iy : ℕ)
      (hix : ix < L'.length) (hiz : iz < L'.length) (hiy : iy < L'.length),
      L'.length = L.length ∧ (∀ w : V, w ∈ L' ↔ w ∈ L) ∧
      L'[ix]'hix = x ∧ L'[iz]'hiz = z ∧ L'[iy]'hiy = y ∧
      0 < (iz + L'.length - ix) % L'.length ∧
      (iz + L'.length - ix) % L'.length < (iy + L'.length - ix) % L'.length := by
  obtain ⟨ix, hix, rfl⟩ := List.mem_iff_getElem.mp hx
  obtain ⟨iz, hiz, rfl⟩ := List.mem_iff_getElem.mp hz
  obtain ⟨iy, hiy, rfl⟩ := List.mem_iff_getElem.mp hy
  have h1 : ix ≠ iz := fun h ↦ hxz (by subst h; rfl)
  have h2 : ix ≠ iy := fun h ↦ hxy (by subst h; rfl)
  have h3 : iz ≠ iy := fun h ↦ hzy (by subst h; rfl)
  have hdz_pos := cyclicDist_pos_of_ne hix hiz h1
  have hdy_pos := cyclicDist_pos_of_ne hix hiy h2
  have hne_d : (iz + L.length - ix) % L.length ≠ (iy + L.length - ix) % L.length := fun heq ↦
    h3 (by rw [← add_cyclicDist_mod hix hiz, ← add_cyclicDist_mod hix hiy, heq])
  by_cases hlt : (iz + L.length - ix) % L.length < (iy + L.length - ix) % L.length
  · exact ⟨L, hL, ix, iz, iy, hix, hiz, hiy, rfl, fun _ ↦ Iff.rfl, rfl, rfl, rfl, hdz_pos, hlt⟩
  · set rx := L.length - 1 - ix; set rz := L.length - 1 - iz; set ry := L.length - 1 - iy
    have hrx : rx < L.reverse.length := by simp [rx]; omega
    have hrz : rz < L.reverse.length := by simp [rz]; omega
    have hry : ry < L.reverse.length := by simp [ry]; omega
    have hrev_dist : ∀ {a b : ℕ} (ha : a < L.length) (hb : b < L.length) (hab : a ≠ b),
        ((L.length - 1 - b) + L.length - (L.length - 1 - a)) % L.length =
          L.length - (b + L.length - a) % L.length := fun {a b} ha hb hab ↦ by
      by_cases h : a ≤ b
      · rw [cyclicDist_eq_of_le hb h, cyclicDist_eq_of_lt (by omega) (by omega)]; omega
      · rw [cyclicDist_eq_of_lt ha (by omega), cyclicDist_eq_of_le (by omega) (by omega)]; omega
    refine ⟨L.reverse, hL.reverse, rx, rz, ry, hrx, hrz, hry, List.length_reverse,
      fun _ ↦ List.mem_reverse,
      by simp [List.getElem_reverse, rx, Nat.sub_sub_self (by omega : ix ≤ L.length - 1)],
      by simp [List.getElem_reverse, rz, Nat.sub_sub_self (by omega : iz ≤ L.length - 1)],
      by simp [List.getElem_reverse, ry, Nat.sub_sub_self (by omega : iy ≤ L.length - 1)], ?_, ?_⟩
    · simp only [List.length_reverse, rx, rz]; rw [hrev_dist hix hiz h1]
      have := Nat.mod_lt (iz + L.length - ix) hL.pos_length; omega
    · simp only [List.length_reverse, rx, rz, ry]
      rw [hrev_dist hix hiz h1, hrev_dist hix hiy h2]
      have := Nat.mod_lt (iy + L.length - ix) hL.pos_length; omega

end CycleArc

/-! ### 4. Cycle Span (`cycleSpan`) and Cyclic 4-Order (`CyclicOrder4`) -/

section SpanAndCyclicOrder
variable {V : Type*}

/-- The span $\sigma_L(i, j)$ between indices $i, j$ along a cycle list $L$: the shorter of the
two arc lengths separating $i$ and $j$. -/
def cycleSpan (L : List V) (i j : ℕ) : ℕ :=
  min ((j + L.length - i) % L.length) ((i + L.length - j) % L.length)

/-- Definitional expansion of `cycleSpan`. -/
lemma cycleSpan_def (L : List V) (i j : ℕ) :
    cycleSpan L i j = min ((j + L.length - i) % L.length) ((i + L.length - j) % L.length) := rfl

/-- Symmetry of `cycleSpan`. -/
lemma cycleSpan_comm (L : List V) (i j : ℕ) : cycleSpan L i j = cycleSpan L j i := min_comm _ _

/-- The span from an index to itself is zero. -/
@[simp]
lemma cycleSpan_self (L : List V) (i : ℕ) : cycleSpan L i i = 0 := by simp [cycleSpan]

/-- On an even-length list $L$, the span between $i$ and $j$ is even iff the forward arc distance
from $i$ to $j$ is even. -/
theorem even_cycleSpan_iff {L : List V} (heven : Even L.length) {i j : ℕ}
    (hi : i < L.length) (hj : j < L.length) :
    Even (cycleSpan L i j) ↔ Even ((j + L.length - i) % L.length) := by
  by_cases h : i = j
  · subst h; simp
  · have hsum := cyclicDist_add_symm hi hj h
    rw [Nat.even_iff] at heven; rw [cycleSpan, Nat.even_iff, Nat.even_iff]
    by_cases hm : (j + L.length - i) % L.length ≤ (i + L.length - j) % L.length
    · rw [min_eq_left hm]
    · rw [min_eq_right (by omega)]; omega

/-- On an even cycle list, `cycleSpan L i j` is even iff `(cycleArc G hL i j hi hj).length` is
even. -/
theorem even_cycleArc_length_iff_even_cycleSpan {G : SimpleGraph V} {L : List V}
    (hL : IsCycleList G L) (heven : Even L.length) {i j : ℕ}
    (hi : i < L.length) (hj : j < L.length) :
    Even (cycleArc G hL i j hi hj).length ↔ Even (cycleSpan L i j) := by
  rw [cycleArc_length, even_cycleSpan_iff heven hi hj]

/-- Four indices `i₁, i₂, i₃, i₄ < n` appear in strict cyclic order around `Fin n`: rotating `i₁`
to `0` places them in strictly increasing order `0 < d(i₂) < d(i₃) < d(i₄) < n`. -/
def CyclicOrder4 (n i₁ i₂ i₃ i₄ : ℕ) : Prop :=
  i₁ < n ∧ i₂ < n ∧ i₃ < n ∧ i₄ < n ∧
    0 < (i₂ + n - i₁) % n ∧
    (i₂ + n - i₁) % n < (i₃ + n - i₁) % n ∧
    (i₃ + n - i₁) % n < (i₄ + n - i₁) % n

/-- Definitional expansion of `CyclicOrder4`. -/
lemma cyclicOrder4_def (n i₁ i₂ i₃ i₄ : ℕ) :
    CyclicOrder4 n i₁ i₂ i₃ i₄ = (i₁ < n ∧ i₂ < n ∧ i₃ < n ∧ i₄ < n ∧
      0 < (i₂ + n - i₁) % n ∧
      (i₂ + n - i₁) % n < (i₃ + n - i₁) % n ∧
      (i₃ + n - i₁) % n < (i₄ + n - i₁) % n) := rfl

/-- Unfolding characterization of `CyclicOrder4`. -/
@[simp, grind =]
lemma cyclicOrder4_iff (n i₁ i₂ i₃ i₄ : ℕ) :
    CyclicOrder4 n i₁ i₂ i₃ i₄ ↔ i₁ < n ∧ i₂ < n ∧ i₃ < n ∧ i₄ < n ∧
      0 < (i₂ + n - i₁) % n ∧
      (i₂ + n - i₁) % n < (i₃ + n - i₁) % n ∧
      (i₃ + n - i₁) % n < (i₄ + n - i₁) % n := Iff.rfl

/-- Four indices in `CyclicOrder4` are pairwise distinct. -/
lemma CyclicOrder4.pairwise_ne {n i₁ i₂ i₃ i₄ : ℕ} (h : CyclicOrder4 n i₁ i₂ i₃ i₄) :
    i₁ ≠ i₂ ∧ i₁ ≠ i₃ ∧ i₁ ≠ i₄ ∧ i₂ ≠ i₃ ∧ i₂ ≠ i₄ ∧ i₃ ≠ i₄ := by
  rcases h with ⟨h1, h2, h3, h4, hd2, hd23, hd34⟩
  have hne : ∀ {a b : ℕ}, (a + n - i₁) % n ≠ (b + n - i₁) % n → a ≠ b :=
    fun hne heq ↦ hne (by subst heq; rfl)
  exact ⟨hne (by rw [cyclicDist_self]; omega), hne (by rw [cyclicDist_self]; omega),
    hne (by rw [cyclicDist_self]; omega), hne (by omega), hne (by omega), hne (by omega)⟩

/-- Cyclic shift invariance of `CyclicOrder4`: `(i₁, i₂, i₃, i₄)` shifts to `(i₂, i₃, i₄, i₁)`. -/
theorem CyclicOrder4.rotate {n i₁ i₂ i₃ i₄ : ℕ} (h : CyclicOrder4 n i₁ i₂ i₃ i₄) :
    CyclicOrder4 n i₂ i₃ i₄ i₁ := by
  have ⟨h12, _, _, _, _, _⟩ := h.pairwise_ne
  rcases h with ⟨h1, h2, h3, h4, hd2, hd23, hd34⟩
  have ht23 := cyclicDist_triangle h1 h2 h3 (by omega)
  have ht24 := cyclicDist_triangle h1 h2 h4 (by omega)
  have hsym := cyclicDist_add_symm h1 h2 h12
  have hlt4 : (i₄ + n - i₁) % n < n := Nat.mod_lt _ (by omega)
  exact ⟨h2, h3, h4, h1, by omega, by omega, by omega⟩

/-- Positive witness for `CyclicOrder4`: `0, 1, 2, 3` around `Fin 4`. -/
theorem cyclicOrder4_four_zero_one_two_three : CyclicOrder4 4 0 1 2 3 := by
  rw [cyclicOrder4_iff]; decide

/-- Negative witness for `CyclicOrder4`: `0, 2, 1, 3` is not in cyclic order around `Fin 4`. -/
theorem not_cyclicOrder4_four_zero_two_one_three : ¬ CyclicOrder4 4 0 2 1 3 := by
  rw [cyclicOrder4_iff]; decide

/-- For four indices in `CyclicOrder4`, the lengths of the four consecutive arcs sum to
`L.length`. -/
theorem CyclicOrder4.arc_length_sum {G : SimpleGraph V} {L : List V} (hL : IsCycleList G L)
    {i₁ i₂ i₃ i₄ : ℕ} (h : CyclicOrder4 L.length i₁ i₂ i₃ i₄) :
    (cycleArc G hL i₁ i₂ h.1 h.2.1).length +
      (cycleArc G hL i₂ i₃ h.2.1 h.2.2.1).length +
      (cycleArc G hL i₃ i₄ h.2.2.1 h.2.2.2.1).length +
      (cycleArc G hL i₄ i₁ h.2.2.2.1 h.1).length = L.length := by
  have ⟨_, _, h14, _, _, _⟩ := h.pairwise_ne
  rcases h with ⟨h1, h2, h3, h4, hd2, hd23, hd34⟩
  simp only [cycleArc_length]
  have ht1 := cyclicDist_triangle h1 h2 h3 (by omega)
  have ht2 := cyclicDist_triangle h1 h3 h4 (by omega)
  have hsym := cyclicDist_add_symm h1 h4 h14
  omega

/-- For four indices in `CyclicOrder4`, opposite arcs `cycleArc i₁ i₂` and `cycleArc i₃ i₄` are
vertex-disjoint. -/
theorem CyclicOrder4.arc_disjoint_opposite {G : SimpleGraph V} {L : List V} (hL : IsCycleList G L)
    {i₁ i₂ i₃ i₄ : ℕ} (h : CyclicOrder4 L.length i₁ i₂ i₃ i₄) {x : V}
    (hx1 : x ∈ (cycleArc G hL i₁ i₂ h.1 h.2.1).support)
    (hx2 : x ∈ (cycleArc G hL i₃ i₄ h.2.2.1 h.2.2.2.1).support) : False := by
  rcases h with ⟨h1, h2, h3, h4, hd2, hd23, hd34⟩
  obtain ⟨k₁, hk₁, rfl, hle₁⟩ := (cycleArc_mem_support_iff G hL h1 h2 x).mp hx1
  obtain ⟨k₂, hk₂, heq, hle₂⟩ := (cycleArc_mem_support_iff G hL h3 h4 _).mp hx2
  obtain rfl : k₁ = k₂ := hL.getElem_inj hk₁ hk₂ heq
  have ht34 := cyclicDist_triangle h1 h3 h4 (by omega)
  have ht3k := cyclicDist_triangle h1 hk₁ h3 (by omega)
  by_cases hk3 : k₁ = i₃
  · subst hk3; omega
  · have hsym := cyclicDist_add_symm hk₁ h3 hk3
    have hlt4 : (i₄ + L.length - i₁) % L.length < L.length := Nat.mod_lt _ hL.pos_length
    omega

/-- For four indices in `CyclicOrder4`, adjacent arcs `cycleArc i₁ i₂` and `cycleArc i₂ i₃` meet
exclusively at `L[i₂]`. -/
theorem CyclicOrder4.arc_inter_adjacent {G : SimpleGraph V} {L : List V} (hL : IsCycleList G L)
    {i₁ i₂ i₃ i₄ : ℕ} (h : CyclicOrder4 L.length i₁ i₂ i₃ i₄) {x : V}
    (hx1 : x ∈ (cycleArc G hL i₁ i₂ h.1 h.2.1).support)
    (hx2 : x ∈ (cycleArc G hL i₂ i₃ h.2.1 h.2.2.1).support) :
    x = L[i₂]'h.2.1 :=
  (cycleArc_split G hL h.1 h.2.1 h.2.2.1 (le_of_lt h.2.2.2.2.2.1)).2.2 x hx1 hx2

/-- For four indices in `CyclicOrder4`, neither opposite vertex `L[i₃]` nor `L[i₄]` lies on
`cycleArc i₁ i₂`. -/
theorem CyclicOrder4.not_mem_arc_endpoints {G : SimpleGraph V} {L : List V} (hL : IsCycleList G L)
    {i₁ i₂ i₃ i₄ : ℕ} (h : CyclicOrder4 L.length i₁ i₂ i₃ i₄) :
    L[i₃]'h.2.2.1 ∉ (cycleArc G hL i₁ i₂ h.1 h.2.1).support ∧
      L[i₄]'h.2.2.2.1 ∉ (cycleArc G hL i₁ i₂ h.1 h.2.1).support :=
  ⟨fun hm ↦ h.arc_disjoint_opposite hL hm (Walk.start_mem_support _),
   fun hm ↦ h.arc_disjoint_opposite hL hm (Walk.end_mem_support _)⟩

/-- The four consecutive cyclic-distance splits determined by `CyclicOrder4`. -/
theorem CyclicOrder4.cyclicDist_splits {n i₁ i₂ i₃ i₄ : ℕ} (h : CyclicOrder4 n i₁ i₂ i₃ i₄) :
    (i₂ + n - i₁) % n + (i₃ + n - i₂) % n = (i₃ + n - i₁) % n ∧
    (i₃ + n - i₂) % n + (i₄ + n - i₃) % n = (i₄ + n - i₂) % n ∧
    (i₄ + n - i₃) % n + (i₁ + n - i₄) % n = (i₁ + n - i₃) % n ∧
    (i₁ + n - i₄) % n + (i₂ + n - i₁) % n = (i₂ + n - i₄) % n :=
  ⟨cyclicDist_triangle h.1 h.2.1 h.2.2.1 (le_of_lt h.2.2.2.2.2.1),
   cyclicDist_triangle h.rotate.1 h.rotate.2.1 h.rotate.2.2.1 (le_of_lt h.rotate.2.2.2.2.2.1),
   cyclicDist_triangle h.rotate.rotate.1 h.rotate.rotate.2.1 h.rotate.rotate.2.2.1
     (le_of_lt h.rotate.rotate.2.2.2.2.2.1),
   cyclicDist_triangle h.rotate.rotate.rotate.1 h.rotate.rotate.rotate.2.1
     h.rotate.rotate.rotate.2.2.1 (le_of_lt h.rotate.rotate.rotate.2.2.2.2.2.1)⟩

end SpanAndCyclicOrder

/-! ### 5. Cycle Bridges, Adjustable Bridges, and Crossings -/

section Bridges
variable {V : Type*}

/-- A simple path $p$ from $x$ to $y$ is a *bridge* of a cycle list $L$ if it is nontrivial,
has distinct endpoints $x, y \in L$, is edge-disjoint from $L$, and meets $L$ exclusively at
$\{x, y\}$. -/
def IsCycleBridge (G : SimpleGraph V) (L : List V) {x y : V} (p : G.Walk x y) : Prop :=
  p.IsPath ∧ 1 ≤ p.length ∧ x ∈ L ∧ y ∈ L ∧ x ≠ y ∧
    (∀ e ∈ p.edges, e ∉ cycleEdgeSet L) ∧
    (∀ z ∈ p.support, z ∈ L → z = x ∨ z = y)

/-- Definitional expansion of `IsCycleBridge`. -/
lemma isCycleBridge_def (G : SimpleGraph V) (L : List V) {x y : V} (p : G.Walk x y) :
    IsCycleBridge G L p = (p.IsPath ∧ 1 ≤ p.length ∧ x ∈ L ∧ y ∈ L ∧ x ≠ y ∧
      (∀ e ∈ p.edges, e ∉ cycleEdgeSet L) ∧
      (∀ z ∈ p.support, z ∈ L → z = x ∨ z = y)) := rfl

/-- Unfolding characterization of `IsCycleBridge`. -/
@[simp, grind =]
lemma isCycleBridge_iff (G : SimpleGraph V) (L : List V) {x y : V} (p : G.Walk x y) :
    IsCycleBridge G L p ↔ p.IsPath ∧ 1 ≤ p.length ∧ x ∈ L ∧ y ∈ L ∧ x ≠ y ∧
      (∀ e ∈ p.edges, e ∉ cycleEdgeSet L) ∧
      (∀ z ∈ p.support, z ∈ L → z = x ∨ z = y) := Iff.rfl

/-- Reversing a cycle bridge yields a cycle bridge. -/
theorem IsCycleBridge.symm {G : SimpleGraph V} {L : List V} {x y : V} {p : G.Walk x y}
    (hp : IsCycleBridge G L p) : IsCycleBridge G L p.reverse :=
  ⟨hp.1.reverse, by simpa using hp.2.1, hp.2.2.2.1, hp.2.2.1, hp.2.2.2.2.1.symm,
    fun e he ↦ hp.2.2.2.2.2.1 e (by simpa [Walk.edges_reverse] using he),
    fun z hz hzL ↦ (hp.2.2.2.2.2.2 z (by simpa using hz) hzL).symm⟩

/-- Any simple path of length at least $2$ between distinct vertices of $L$ meeting $L$ only at
its endpoints is automatically edge-disjoint from $L$, hence a cycle bridge. -/
theorem IsCycleBridge.of_two_le_length {G : SimpleGraph V} {L : List V} {x y : V}
    {p : G.Walk x y} (hp : p.IsPath) (h2 : 2 ≤ p.length) (hx : x ∈ L) (hy : y ∈ L) (hxy : x ≠ y)
    (hinter : ∀ z ∈ p.support, z ∈ L → z = x ∨ z = y) : IsCycleBridge G L p := by
  refine ⟨hp, by omega, hx, hy, hxy, fun e he heL ↦ ?_, hinter⟩
  obtain ⟨u, v, rfl⟩ : ∃ u v, e = s(u, v) := Sym2.ind (fun u v ↦ ⟨u, v, rfl⟩) e
  obtain ⟨i, hi, heq⟩ := (mem_cycleEdgeSet_iff_exists_getElem L _).mp heL
  have huvL : u ∈ L ∧ v ∈ L := by
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact ⟨List.getElem_mem _, List.getElem_mem _⟩
  obtain ⟨k, hk, hkeq⟩ : ∃ k < p.length, s(u, v) = s(p.getVert k, p.getVert (k + 1)) := by
    obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp he
    have hk' : k < p.length := by simpa [Walk.length_edges] using hk
    have hstep : p.edges[k]'hk = s(p.getVert k, p.getVert (k + 1)) := by
      clear hp h2 hx hy hxy hinter he heL heq huvL hget hk'
      induction p generalizing k with
      | nil => simp at hk
      | cons hadj p' ih =>
        cases k with
        | zero => simp
        | succ k => simpa using ih k (by simpa using hk)
    exact ⟨k, hk', hget.symm.trans hstep⟩
  have h1 : p.getVert k ∈ L ∧ p.getVert (k + 1) ∈ L := by
    rw [Sym2.eq_iff] at hkeq; rcases hkeq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto
  have hpos_end : ∀ m ≤ p.length, p.getVert m ∈ L → m = 0 ∨ m = p.length := fun m hm hmL ↦ by
    rcases hinter (p.getVert m) (Walk.getVert_mem_support p m) hmL with hmx | hmy
    · left; exact hp.getVert_injOn (by simp only [Set.mem_ofPred_eq]; omega)
        (by simp only [Set.mem_ofPred_eq]; omega) (hmx.trans p.getVert_zero.symm)
    · right; exact hp.getVert_injOn (by simp only [Set.mem_ofPred_eq]; omega)
        (by simp only [Set.mem_ofPred_eq]; omega) (hmy.trans p.getVert_length.symm)
  rcases hpos_end k (by omega) h1.1 with hk0 | hkl <;>
    rcases hpos_end (k + 1) (by omega) h1.2 with hk10 | hk1l <;> omega

/-- An *adjustable bridge* of a cycle list $L$ with endpoints $x, y$ and carrier $S$ is an
adjustable $(x, y)$-path in $G \setminus E(L)$ whose carrier intersects $L$ only at $\{x, y\}$. -/
def IsAdjustableBridge (G : SimpleGraph V) (L : List V) (x y : V) (S : Set V) : Prop :=
  IsAdjustablePath (G.deleteEdges (cycleEdgeSet L)) x y S ∧
    x ∈ L ∧ y ∈ L ∧ (∀ z ∈ S, z ∈ L → z = x ∨ z = y)

/-- Definitional expansion of `IsAdjustableBridge`. -/
lemma isAdjustableBridge_def (G : SimpleGraph V) (L : List V) (x y : V) (S : Set V) :
    IsAdjustableBridge G L x y S =
      (IsAdjustablePath (G.deleteEdges (cycleEdgeSet L)) x y S ∧
        x ∈ L ∧ y ∈ L ∧ (∀ z ∈ S, z ∈ L → z = x ∨ z = y)) := rfl

/-- Unfolding characterization of `IsAdjustableBridge`. -/
@[simp, grind =]
lemma isAdjustableBridge_iff (G : SimpleGraph V) (L : List V) (x y : V) (S : Set V) :
    IsAdjustableBridge G L x y S ↔
      IsAdjustablePath (G.deleteEdges (cycleEdgeSet L)) x y S ∧
        x ∈ L ∧ y ∈ L ∧ (∀ z ∈ S, z ∈ L → z = x ∨ z = y) := Iff.rfl

/-- Symmetry of `IsAdjustableBridge` in its two endpoints. -/
theorem IsAdjustableBridge.symm {G : SimpleGraph V} {L : List V} {x y : V} {S : Set V}
    (h : IsAdjustableBridge G L x y S) : IsAdjustableBridge G L y x S :=
  ⟨h.1.symm, h.2.2.1, h.2.1, fun z hz hzL ↦ (h.2.2.2 z hz hzL).symm⟩

/-- Every adjustable bridge is an adjustable path in $G$. -/
theorem IsAdjustableBridge.isAdjustablePath {G : SimpleGraph V} {L : List V} {x y : V} {S : Set V}
    (h : IsAdjustableBridge G L x y S) : IsAdjustablePath G x y S :=
  h.1.mono (deleteEdges_le _) Set.Subset.rfl

/-- Every adjustable bridge of $L$ supported in $S$ contains both an even cycle bridge and an odd
cycle bridge of $L$ supported in $S$. -/
theorem IsAdjustableBridge.exists_even_and_odd_bridge {G : SimpleGraph V} {L : List V}
    {x y : V} {S : Set V} (h : IsAdjustableBridge G L x y S) :
    ∃ (pe po : G.Walk x y), IsCycleBridge G L pe ∧ IsCycleBridge G L po ∧
      Even pe.length ∧ Odd po.length ∧
      (∀ z ∈ pe.support, z ∈ S) ∧ (∀ z ∈ po.support, z ∈ S) := by
  obtain ⟨pe, po, hpe, hpo, he, ho, heS, hoS⟩ := h.1.exists_even_and_odd_path
  have hxy : x ≠ y := h.1.ne
  have hlift : ∀ (w : (G.deleteEdges (cycleEdgeSet L)).Walk x y), w.IsPath →
      (∀ z ∈ w.support, z ∈ S) →
      IsCycleBridge G L (w.mapLe (deleteEdges_le _)) ∧
        (w.mapLe (deleteEdges_le _)).length = w.length ∧
        (∀ z ∈ (w.mapLe (deleteEdges_le _)).support, z ∈ S) := fun w hw hwS ↦ by
    have hsupp : (w.mapLe (deleteEdges_le _)).support = w.support := by
      simp [Walk.mapLe, Walk.support_map]
    have hedges : (w.mapLe (deleteEdges_le _)).edges = w.edges := by
      simp [Walk.mapLe, Walk.edges_map]
    have hlen1 : 1 ≤ w.length := by
      cases w with | nil => exact absurd rfl hxy | cons _ _ => simp
    refine ⟨⟨hw.mapLe _, by simpa [Walk.length_mapLe] using hlen1, h.2.1, h.2.2.1, hxy,
      fun e he ↦ ?_, fun z hz hzL ↦ h.2.2.2 z (hwS z (hsupp ▸ hz)) hzL⟩,
      Walk.length_mapLe _ _, fun z hz ↦ hwS z (hsupp ▸ hz)⟩
    rw [hedges] at he
    have hadj : e ∈ (G.deleteEdges (cycleEdgeSet L)).edgeSet := Walk.edges_subset_edgeSet w he
    rw [edgeSet_deleteEdges] at hadj; exact hadj.2
  obtain ⟨hbe, hle, hSe⟩ := hlift pe hpe heS
  obtain ⟨hbo, hlo, hSo⟩ := hlift po hpo hoS
  exact ⟨pe.mapLe _, po.mapLe _, hbe, hbo, hle.symm ▸ he, hlo.symm ▸ ho, hSe, hSo⟩

/-- Two bridges $p_1, p_2$ of a cycle list $L$ are *crossed* on $L$ if they are vertex-disjoint
and their endpoints alternate along $L$. -/
def AreCrossedBridges (G : SimpleGraph V) (L : List V) {x₁ y₁ x₂ y₂ : V}
    (p₁ : G.Walk x₁ y₁) (p₂ : G.Walk x₂ y₂) : Prop :=
  IsCycleBridge G L p₁ ∧ IsCycleBridge G L p₂ ∧
    (∀ z ∈ p₁.support, z ∉ p₂.support) ∧
    ∃ (i₁ j₁ i₂ j₂ : ℕ) (hi₁ : i₁ < L.length) (hj₁ : j₁ < L.length)
      (hi₂ : i₂ < L.length) (hj₂ : j₂ < L.length),
      L[i₁]'hi₁ = x₁ ∧ L[j₁]'hj₁ = y₁ ∧ L[i₂]'hi₂ = x₂ ∧ L[j₂]'hj₂ = y₂ ∧
      (CyclicOrder4 L.length i₁ i₂ j₁ j₂ ∨ CyclicOrder4 L.length i₁ j₂ j₁ i₂)

/-- Definitional expansion of `AreCrossedBridges`. -/
lemma areCrossedBridges_def (G : SimpleGraph V) (L : List V) {x₁ y₁ x₂ y₂ : V}
    (p₁ : G.Walk x₁ y₁) (p₂ : G.Walk x₂ y₂) :
    AreCrossedBridges G L p₁ p₂ = (IsCycleBridge G L p₁ ∧ IsCycleBridge G L p₂ ∧
      (∀ z ∈ p₁.support, z ∉ p₂.support) ∧
      ∃ (i₁ j₁ i₂ j₂ : ℕ) (hi₁ : i₁ < L.length) (hj₁ : j₁ < L.length)
        (hi₂ : i₂ < L.length) (hj₂ : j₂ < L.length),
        L[i₁]'hi₁ = x₁ ∧ L[j₁]'hj₁ = y₁ ∧ L[i₂]'hi₂ = x₂ ∧ L[j₂]'hj₂ = y₂ ∧
        (CyclicOrder4 L.length i₁ i₂ j₁ j₂ ∨ CyclicOrder4 L.length i₁ j₂ j₁ i₂)) := rfl

/-- Unfolding characterization of `AreCrossedBridges`. -/
@[simp, grind =]
lemma areCrossedBridges_iff (G : SimpleGraph V) (L : List V) {x₁ y₁ x₂ y₂ : V}
    (p₁ : G.Walk x₁ y₁) (p₂ : G.Walk x₂ y₂) :
    AreCrossedBridges G L p₁ p₂ ↔ IsCycleBridge G L p₁ ∧ IsCycleBridge G L p₂ ∧
      (∀ z ∈ p₁.support, z ∉ p₂.support) ∧
      ∃ (i₁ j₁ i₂ j₂ : ℕ) (hi₁ : i₁ < L.length) (hj₁ : j₁ < L.length)
        (hi₂ : i₂ < L.length) (hj₂ : j₂ < L.length),
        L[i₁]'hi₁ = x₁ ∧ L[j₁]'hj₁ = y₁ ∧ L[i₂]'hi₂ = x₂ ∧ L[j₂]'hj₂ = y₂ ∧
        (CyclicOrder4 L.length i₁ i₂ j₁ j₂ ∨ CyclicOrder4 L.length i₁ j₂ j₁ i₂) := Iff.rfl

/-- Symmetry of `AreCrossedBridges` in its two bridges. -/
theorem AreCrossedBridges.symm {G : SimpleGraph V} {L : List V} {x₁ y₁ x₂ y₂ : V}
    {p₁ : G.Walk x₁ y₁} {p₂ : G.Walk x₂ y₂} (h : AreCrossedBridges G L p₁ p₂) :
    AreCrossedBridges G L p₂ p₁ := by
  rcases h with ⟨hp₁, hp₂, hdisj, i₁, j₁, i₂, j₂, hi₁, hj₁, hi₂, hj₂, hx₁, hy₁, hx₂, hy₂, hord⟩
  refine ⟨hp₂, hp₁, fun z hz2 hz1 ↦ hdisj z hz1 hz2,
    i₂, j₂, i₁, j₁, hi₂, hj₂, hi₁, hj₁, hx₂, hy₂, hx₁, hy₁, ?_⟩
  rcases hord with h1 | h2
  · exact Or.inr h1.rotate
  · exact Or.inl h2.rotate.rotate.rotate

/-- Reversing the first bridge preserves `AreCrossedBridges`. -/
theorem AreCrossedBridges.reverse_left {G : SimpleGraph V} {L : List V} {x₁ y₁ x₂ y₂ : V}
    {p₁ : G.Walk x₁ y₁} {p₂ : G.Walk x₂ y₂} (h : AreCrossedBridges G L p₁ p₂) :
    AreCrossedBridges G L p₁.reverse p₂ := by
  rcases h with ⟨hp₁, hp₂, hdisj, i₁, j₁, i₂, j₂, hi₁, hj₁, hi₂, hj₂, hx₁, hy₁, hx₂, hy₂, hord⟩
  refine ⟨hp₁.symm, hp₂, fun z hz1 hz2 ↦ hdisj z (by simpa using hz1) hz2,
    j₁, i₁, i₂, j₂, hj₁, hi₁, hi₂, hj₂, hy₁, hx₁, hx₂, hy₂, ?_⟩
  rcases hord with h1 | h2
  · exact Or.inr h1.rotate.rotate
  · exact Or.inl h2.rotate.rotate

/-- Reversing the second bridge preserves `AreCrossedBridges`. -/
theorem AreCrossedBridges.reverse_right {G : SimpleGraph V} {L : List V} {x₁ y₁ x₂ y₂ : V}
    {p₁ : G.Walk x₁ y₁} {p₂ : G.Walk x₂ y₂} (h : AreCrossedBridges G L p₁ p₂) :
    AreCrossedBridges G L p₁ p₂.reverse :=
  h.symm.reverse_left.symm

/-- Positive witness: the diagonal chords `(0, 2)` and `(1, 3)` of `K_4` are crossed bridges of
the $4$-cycle `[0, 1, 2, 3]`. -/
theorem areCrossedBridges_completeGraph_fin_four :
    AreCrossedBridges (completeGraph (Fin 4)) [0, 1, 2, 3]
      (.cons (show (completeGraph (Fin 4)).Adj 0 2 by decide) .nil)
      (.cons (show (completeGraph (Fin 4)).Adj 1 3 by decide) .nil) := by
  have hnot02 : s((0 : Fin 4), 2) ∉ cycleEdgeSet [0, 1, 2, 3] := by
    rw [mem_cycleEdgeSet_iff_exists_getElem]
    rintro ⟨i, hi, heq⟩; simp only [List.length_cons, List.length_nil] at hi
    interval_cases i <;> simp at heq
  have hnot13 : s((1 : Fin 4), 3) ∉ cycleEdgeSet [0, 1, 2, 3] := by
    rw [mem_cycleEdgeSet_iff_exists_getElem]
    rintro ⟨i, hi, heq⟩; simp only [List.length_cons, List.length_nil] at hi
    interval_cases i <;> simp at heq
  refine ⟨⟨by simp [Walk.isPath_def], by simp, by decide, by decide, by decide,
      fun e he ↦ by simp only [Walk.edges_cons, Walk.edges_nil, List.mem_singleton] at he; rwa [he],
      fun z hz _ ↦ by simpa using hz⟩,
    ⟨by simp [Walk.isPath_def], by simp, by decide, by decide, by decide,
      fun e he ↦ by simp only [Walk.edges_cons, Walk.edges_nil, List.mem_singleton] at he; rwa [he],
      fun z hz _ ↦ by simpa using hz⟩,
    fun z hz1 hz2 ↦ by
      simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
        or_false] at hz1 hz2
      rcases hz1 with rfl | rfl <;> rcases hz2 with h | h <;> exact absurd h (by decide),
    0, 2, 1, 3, by decide, by decide, by decide, by decide, rfl, rfl, rfl, rfl,
    Or.inl cyclicOrder4_four_zero_one_two_three⟩

/-- Negative witness: no nil walk is a cycle bridge. -/
theorem not_isCycleBridge_nil (G : SimpleGraph V) (L : List V) (x : V) :
    ¬ IsCycleBridge G L (Walk.nil (u := x)) :=
  fun h ↦ h.2.2.2.2.1 rfl

/-- Positive witness: in $K_5$, the triangle `[0, 2, 4]` gives an adjustable bridge between `0`
and `2` of the $4$-cycle `[0, 1, 2, 3]`. -/
theorem isAdjustableBridge_completeGraph_fin_five :
    IsAdjustableBridge (completeGraph (Fin 5)) [0, 1, 2, 3] 0 2 {0, 2, 4} := by
  have hnot : ∀ a b : Fin 5, (a = 0 ∧ b = 2) ∨ (a = 2 ∧ b = 4) ∨ (a = 4 ∧ b = 0) →
      s(a, b) ∉ cycleEdgeSet ([0, 1, 2, 3] : List (Fin 5)) := by
    intro a b hab he
    obtain ⟨i, hi, heq⟩ := (mem_cycleEdgeSet_iff_exists_getElem _ _).mp he
    simp only [List.length_cons, List.length_nil] at hi
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> interval_cases i <;> simp at heq
  let G' := (completeGraph (Fin 5)).deleteEdges (cycleEdgeSet ([0, 1, 2, 3] : List (Fin 5)))
  have h02 : G'.Adj 0 2 := deleteEdges_adj.mpr ⟨by decide, hnot 0 2 (Or.inl ⟨rfl, rfl⟩)⟩
  have h24 : G'.Adj 2 4 := deleteEdges_adj.mpr ⟨by decide, hnot 2 4 (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
  have h40 : G'.Adj 4 0 := deleteEdges_adj.mpr ⟨by decide, hnot 4 0 (Or.inr (Or.inr ⟨rfl, rfl⟩))⟩
  let c : G'.Walk 0 0 := .cons h02 (.cons h24 (.cons h40 .nil))
  refine ⟨⟨0, 2, c, .nil, .nil, Walk.isCycle_iff_isPath_tail_and_le_length.mpr
      ⟨by simp only [c, Walk.tail_cons, Walk.getVert_cons_succ, Walk.isPath_def,
            Walk.support_copy, Walk.support_cons, Walk.support_nil]; decide,
       by simp [c]⟩,
    ⟨1, rfl⟩, by simp [c], Walk.IsPath.nil, Walk.IsPath.nil,
    fun _ hz _ ↦ by simpa using hz, fun _ hz _ ↦ by simpa using hz,
    fun _ hz1 hz2 ↦ by
      simp only [Walk.support_nil, List.mem_singleton] at hz1 hz2
      exact absurd (hz1.symm.trans hz2) (by decide),
    fun z hz ↦ by simp [c] at hz; tauto, fun z hz ↦ by simp at hz; tauto,
    fun z hz ↦ by simp at hz; tauto⟩,
    by decide, by decide, fun z hz hzL ↦ by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact absurd hzL (by decide)⟩

/-- Negative witness: the empty graph `⊥` on `Fin 3` admits no adjustable bridge. -/
theorem not_isAdjustableBridge_bot_fin_three (L : List (Fin 3)) (x y : Fin 3) (S : Set (Fin 3)) :
    ¬ IsAdjustableBridge (⊥ : SimpleGraph (Fin 3)) L x y S := by
  rintro ⟨⟨_, _, c, _, _, hc, _, _, _, _, _, _, _, _, _, _⟩, _⟩
  exact hc.ne_bot (le_bot_iff.mp (deleteEdges_le _))

end Bridges

/-! ### 6. Path Splitting and Adjustable-Path Extension Helpers -/

section WalkSplitAndExtend
variable {V : Type*}

/-- Splitting a simple path $p$ from $a$ to $b$ at any vertex $y \in V(p)$ yields two simple paths
from $a$ to $y$ and from $y$ to $b$ whose lengths sum to $|p|$, whose supports and edge lists lie
in those of $p$, and whose supports intersect exclusively at $y$. -/
theorem walk_split_at {G : SimpleGraph V} {a b y : V} {p : G.Walk a b} (hp : p.IsPath)
    (hy : y ∈ p.support) :
    ∃ (p₁ : G.Walk a y) (p₂ : G.Walk y b),
      p₁.IsPath ∧ p₂.IsPath ∧ p₁.length + p₂.length = p.length ∧
      (∀ z ∈ p₁.support, z ∈ p.support) ∧ (∀ z ∈ p₂.support, z ∈ p.support) ∧
      (∀ e ∈ p₁.edges, e ∈ p.edges) ∧ (∀ e ∈ p₂.edges, e ∈ p.edges) ∧
      (∀ z ∈ p₁.support, z ∈ p₂.support → z = y) := by
  classical
  have hedges : (p.takeUntil y hy).edges ++ (p.dropUntil y hy).edges = p.edges := by
    rw [← Walk.edges_append, Walk.take_spec p hy]
  refine ⟨p.takeUntil y hy, p.dropUntil y hy, hp.takeUntil hy, hp.dropUntil hy, ?_,
    fun z hz ↦ Walk.support_takeUntil_subset_support p hy hz,
    fun z hz ↦ Walk.support_dropUntil_subset_support p hy hz,
    fun e he ↦ hedges ▸ List.mem_append_left _ he,
    fun e he ↦ hedges ▸ List.mem_append_right _ he, ?_⟩
  · have hspec := congrArg Walk.length (Walk.take_spec p hy)
    rwa [Walk.length_append] at hspec
  · intro z hz1 hz2
    have hnod : ((p.takeUntil y hy).append (p.dropUntil y hy)).support.Nodup := by
      rw [Walk.take_spec p hy]; exact hp.support_nodup
    rw [Walk.support_append, List.nodup_append] at hnod
    have hcons : y :: (p.dropUntil y hy).support.tail = (p.dropUntil y hy).support := by
      cases p.dropUntil y hy <;> rfl
    rw [← hcons, List.mem_cons] at hz2
    rcases hz2 with rfl | hz2'
    · rfl
    · exact absurd rfl (hnod.2.2 z hz1 z hz2')

/-- Lifting a walk from $G$ into `G.deleteEdges E` when none of its edges lie in $E$. -/
theorem exists_walk_deleteEdges_of_notMem {G : SimpleGraph V} {E : Set (Sym2 V)}
    {a b : V} (w : G.Walk a b) (hE : ∀ e ∈ w.edges, e ∉ E) :
    ∃ w' : (G.deleteEdges E).Walk a b, w'.support = w.support ∧ w'.length = w.length ∧
      (w.IsPath → w'.IsPath) := by
  induction w with
  | nil => exact ⟨.nil, rfl, rfl, fun _ ↦ Walk.IsPath.nil⟩
  | @cons a b c hab w' ih =>
    have hab' : (G.deleteEdges E).Adj a b :=
      deleteEdges_adj.mpr ⟨hab, hE s(a, b) (by simp)⟩
    obtain ⟨w'', hs, hl, _⟩ := ih fun e he ↦ hE e (by simp [he])
    refine ⟨.cons hab' w'', by simp [hs], by simp [hl], fun hp ↦ ?_⟩
    rw [Walk.isPath_def, Walk.support_cons, hs]; exact hp.support_nodup

/-- Extending an adjustable $(x, y)$-path supported in $S$ by a simple $(y, z)$-path $q$ that meets
$S$ only at $y$ yields an adjustable $(x, z)$-path supported in $S \cup V(q)$. -/
theorem IsAdjustablePath.append_path {G : SimpleGraph V} {x y z : V} {S : Set V}
    (hR : IsAdjustablePath G x y S) {q : G.Walk y z} (hq : q.IsPath)
    (hinter : ∀ w ∈ S, w ∈ q.support → w = y) :
    IsAdjustablePath G x z (S ∪ {w | w ∈ q.support}) := by
  rcases hR with ⟨u, v, c, p₁, p₂, hc, hodd, hv, hp₁, hp₂, h1c, h2c, h12, hcS, h1S, h2S⟩
  have hp₂q : (p₂.append q).IsPath :=
    isPath_append_of_support_inter hp₂ hq fun w hw2 hwq ↦ hinter w (h2S w hw2) hwq
  refine ⟨u, v, c, p₁, p₂.append q, hc, hodd, hv, hp₁, hp₂q, h1c, ?_, ?_, ?_, ?_, ?_⟩
  · intro w hw2q hwc
    rcases (Walk.mem_support_append_iff p₂ q).mp hw2q with hw2 | hwq
    · exact h2c w hw2 hwc
    · have hwy : w = y := hinter w (hcS w hwc) hwq
      subst hwy; exact h2c w (Walk.end_mem_support p₂) hwc
  · intro w hw1 hw2q
    rcases (Walk.mem_support_append_iff p₂ q).mp hw2q with hw2 | hwq
    · exact h12 w hw1 hw2
    · have hwy : w = y := hinter w (h1S w hw1) hwq
      subst hwy; exact h12 w hw1 (Walk.end_mem_support p₂)
  · exact fun w hw ↦ Or.inl (hcS w hw)
  · exact fun w hw ↦ Or.inl (h1S w hw)
  · intro w hw; exact ((Walk.mem_support_append_iff p₂ q).mp hw).imp (h2S w) id

/-- Lifting an adjustable path from $G$ into `G.deleteEdges E` when no edge in $E$ has both
endpoints inside the carrier set $S$. -/
theorem IsAdjustablePath.deleteEdges_of_avoid {G : SimpleGraph V} {x y : V} {S : Set V}
    (hR : IsAdjustablePath G x y S) {E : Set (Sym2 V)}
    (havoid : ∀ u ∈ S, ∀ v ∈ S, s(u, v) ∉ E) :
    IsAdjustablePath (G.deleteEdges E) x y S := by
  have hwalk : ∀ {a b : V} (w : G.Walk a b), (∀ z ∈ w.support, z ∈ S) →
      ∃ w' : (G.deleteEdges E).Walk a b, w'.support = w.support ∧ w'.length = w.length := by
    intro a b w
    induction w with
    | nil => intro _; exact ⟨.nil, rfl, rfl⟩
    | @cons a b c hab w' ih =>
      intro hS
      obtain ⟨w'', hs, hl⟩ := ih fun z hz ↦ hS z (by simp [hz])
      have hadj : (G.deleteEdges E).Adj a b :=
        deleteEdges_adj.mpr ⟨hab, havoid a (hS a (by simp)) b (hS b (by simp))⟩
      exact ⟨.cons hadj w'', by simp [hs], by simp [hl]⟩
  rcases hR with ⟨u, v, c, p₁, p₂, hc, hodd, hv, hp₁, hp₂, h1c, h2c, h12, hcS, h1S, h2S⟩
  obtain ⟨c', hc's, hc'l⟩ := hwalk c hcS
  obtain ⟨p₁', hp₁'s, _⟩ := hwalk p₁ h1S
  obtain ⟨p₂', hp₂'s, _⟩ := hwalk p₂ h2S
  have hc'cyc : c'.IsCycle := by
    rw [Walk.isCycle_iff_isPath_tail_and_le_length, hc'l]
    refine ⟨?_, hc.three_le_length⟩
    cases c' with
    | nil => simp [Walk.length_nil] at hc'l; have := hc.three_le_length; omega
    | cons hadj rest =>
      have htail : rest.support = c.support.tail := by simpa using congrArg List.tail hc's
      have hrest : rest.IsPath := by rw [Walk.isPath_def, htail]; exact hc.support_nodup
      simpa [Walk.tail_cons] using hrest
  exact ⟨u, v, c', p₁', p₂', hc'cyc, hc'l.symm ▸ hodd, hc's.symm ▸ hv,
    by rw [Walk.isPath_def, hp₁'s]; exact hp₁.support_nodup,
    by rw [Walk.isPath_def, hp₂'s]; exact hp₂.support_nodup,
    fun z h1 h2 ↦ h1c z (hp₁'s ▸ h1) (hc's ▸ h2),
    fun z h1 h2 ↦ h2c z (hp₂'s ▸ h1) (hc's ▸ h2),
    fun z h1 h2 ↦ h12 z (hp₁'s ▸ h1) (hp₂'s ▸ h2),
    fun z hz ↦ hcS z (hc's ▸ hz), fun z hz ↦ h1S z (hp₁'s ▸ hz), fun z hz ↦ h2S z (hp₂'s ▸ hz)⟩

/-- Lifting an adjustable path into `G.deleteEdges (cycleEdgeSet L)` when its carrier meets a
cycle list $L$ in at most one vertex $x$. -/
theorem IsAdjustablePath.deleteEdges_cycle_of_inter_singleton {G : SimpleGraph V} {L : List V}
    (hL : IsCycleList G L) {x y : V} {S : Set V} (hR : IsAdjustablePath G x y S)
    (hinter : ∀ z ∈ S, z ∈ L → z = x) :
    IsAdjustablePath (G.deleteEdges (cycleEdgeSet L)) x y S :=
  hR.deleteEdges_of_avoid fun u hu v hv he ↦ by
    obtain ⟨i, hi, heq⟩ := (mem_cycleEdgeSet_iff_exists_getElem L _).mp he
    have hne : L[i]'hi ≠ L[(i + 1) % L.length]'(Nat.mod_lt _ hL.pos_length) := (hL.2.2 i hi).ne
    have hux : u = x := hinter u hu (by
      rw [Sym2.eq_iff] at heq; rcases heq with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> exact List.getElem_mem _)
    have hvx : v = x := hinter v hv (by
      rw [Sym2.eq_iff] at heq; rcases heq with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> exact List.getElem_mem _)
    rw [hux, hvx, Sym2.eq_iff] at heq
    rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hne (h1.symm.trans h2)
    · exact hne (h2.symm.trans h1)

/-- Along an oriented cycle arc `cycleArc G hL a b ha hb` containing a bridge `p` between
`L[u]` and `L[v]` in cyclic order `a ≤ u < v ≤ b`, if `(cycleArc u v).length + p.length` is odd,
then `cycleArc a b ∪ p` forms an adjustable `(L[a], L[b])`-path. -/
theorem isAdjustablePath_of_arc_and_bridge {G : SimpleGraph V} {L : List V} (hL : IsCycleList G L)
    {a u v b : ℕ} (ha : a < L.length) (hu : u < L.length) (hv : v < L.length) (hb : b < L.length)
    (huv : (u + L.length - a) % L.length < (v + L.length - a) % L.length)
    (hvb : (v + L.length - a) % L.length ≤ (b + L.length - a) % L.length)
    {p : G.Walk (L[u]'hu) (L[v]'hv)} (hp : IsCycleBridge G L p)
    (hodd : Odd ((cycleArc G hL u v hu hv).length + p.length)) :
    IsAdjustablePath G (L[a]'ha) (L[b]'hb)
      ({z | z ∈ (cycleArc G hL a b ha hb).support} ∪ {z | z ∈ p.support}) := by
  let arcUV := cycleArc G hL u v hu hv
  let p₁ := cycleArc G hL a u ha hu
  let p₂ := cycleArc G hL v b hv hb
  have hne_uv : L[u]'hu ≠ L[v]'hv := hp.2.2.2.2.1
  have hdisj_ap : ∀ z ∈ arcUV.support, z ∈ p.support → z = L[u]'hu ∨ z = L[v]'hv :=
    fun z hza hzp ↦ hp.2.2.2.2.2.2 z hzp (cycleArc_mem_list G hL hu hv hza)
  have hne_walk : arcUV ≠ p := fun heq ↦ by
    have hpos_e : 0 < p.edges.length := by rw [Walk.length_edges]; have := hp.2.1; omega
    have he : p.edges[0]'hpos_e ∈ p.edges := List.getElem_mem hpos_e
    exact hp.2.2.2.2.2.1 _ he (cycleArc_edges_subset G hL hu hv (heq ▸ he))
  have hc : (arcUV.append p.reverse).IsCycle :=
    isCycle_append_reverse_of_internallyDisjoint hne_uv (cycleArc_isPath G hL u v hu hv)
      hp.1 hne_walk hdisj_ap
  have hc_odd : Odd (arcUV.append p.reverse).length := by
    simpa [arcUV, Walk.length_append, Walk.length_reverse] using hodd
  have hsplit_av := cycleArc_split G hL ha hu hv (le_of_lt huv)
  have hsplit_ab := cycleArc_split G hL ha hv hb hvb
  have hsub_au : ∀ z ∈ p₁.support, z ∈ (cycleArc G hL a b ha hb).support := fun z hz ↦
    (hsplit_ab.2.1 z).mp ((Walk.mem_support_append_iff _ _).mpr
      (Or.inl ((hsplit_av.2.1 z).mp ((Walk.mem_support_append_iff _ _).mpr (Or.inl hz)))))
  have hsub_uv : ∀ z ∈ arcUV.support, z ∈ (cycleArc G hL a b ha hb).support := fun z hz ↦
    (hsplit_ab.2.1 z).mp ((Walk.mem_support_append_iff _ _).mpr
      (Or.inl ((hsplit_av.2.1 z).mp ((Walk.mem_support_append_iff _ _).mpr (Or.inr hz)))))
  have hsub_vb : ∀ z ∈ p₂.support, z ∈ (cycleArc G hL a b ha hb).support := fun z hz ↦
    (hsplit_ab.2.1 z).mp ((Walk.mem_support_append_iff _ _).mpr (Or.inr hz))
  have hv_not_p₁ : L[v]'hv ∉ p₁.support := fun hmem ↦ by
    obtain ⟨k, hk, heq, hle⟩ := (cycleArc_mem_support_iff G hL ha hu _).mp hmem
    obtain rfl : v = k := hL.getElem_inj hv hk heq; omega
  have hu_not_p₂ : L[u]'hu ∉ p₂.support := fun hmem ↦ by
    have hmem_av : L[u]'hu ∈ (cycleArc G hL a v ha hv).support :=
      (hsplit_av.2.1 _).mp ((Walk.mem_support_append_iff _ _).mpr
        (Or.inl (Walk.end_mem_support p₁)))
    exact hne_uv (hsplit_ab.2.2 _ hmem_av hmem)
  refine ⟨L[u]'hu, L[v]'hv, arcUV.append p.reverse, p₁, p₂, hc, hc_odd,
    (Walk.mem_support_append_iff _ _).mpr (Or.inl (Walk.end_mem_support arcUV)),
    cycleArc_isPath G hL a u ha hu, cycleArc_isPath G hL v b hv hb, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro z hz1 hzc
    rcases (Walk.mem_support_append_iff arcUV p.reverse).mp hzc with hza | hzp
    · exact hsplit_av.2.2 z hz1 hza
    · rw [Walk.support_reverse, List.mem_reverse] at hzp
      exact (hp.2.2.2.2.2.2 z hzp (cycleArc_mem_list G hL ha hu hz1)).resolve_right
        fun h ↦ hv_not_p₁ (h ▸ hz1)
  · intro z hz2 hzc
    rcases (Walk.mem_support_append_iff arcUV p.reverse).mp hzc with hza | hzp
    · exact hsplit_ab.2.2 z ((hsplit_av.2.1 z).mp
        ((Walk.mem_support_append_iff _ _).mpr (Or.inr hza))) hz2
    · rw [Walk.support_reverse, List.mem_reverse] at hzp
      exact (hp.2.2.2.2.2.2 z hzp (cycleArc_mem_list G hL hv hb hz2)).resolve_left
        fun h ↦ hu_not_p₂ (h ▸ hz2)
  · intro z hz1 hz2
    have hz_av : z ∈ (cycleArc G hL a v ha hv).support :=
      (hsplit_av.2.1 z).mp ((Walk.mem_support_append_iff _ _).mpr (Or.inl hz1))
    exact hv_not_p₁ ((hsplit_ab.2.2 z hz_av hz2) ▸ hz1)
  · intro z hzc
    rcases (Walk.mem_support_append_iff arcUV p.reverse).mp hzc with hza | hzp
    · exact Or.inl (hsub_uv z hza)
    · rw [Walk.support_reverse, List.mem_reverse] at hzp; exact Or.inr hzp
  · exact fun z hz ↦ Or.inl (hsub_au z hz)
  · exact fun z hz ↦ Or.inl (hsub_vb z hz)

end WalkSplitAndExtend

/-! ### 7. $K_4$ Subdivision Walk Helpers -/

section K4SubdivisionHelpers
variable {V : Type*}

/-- Assembles the six oriented branch walks of a $K_4$-subdivision on `f : Fin 4 → V` into a
symmetric family indexed by edges of `completeGraph (Fin 4)`. -/
def mkK4Walk {G : SimpleGraph V} {f : Fin 4 → V}
    (p01 : G.Walk (f 0) (f 1)) (p02 : G.Walk (f 0) (f 2)) (p03 : G.Walk (f 0) (f 3))
    (p12 : G.Walk (f 1) (f 2)) (p13 : G.Walk (f 1) (f 3)) (p23 : G.Walk (f 2) (f 3)) :
    ∀ ⦃u v : Fin 4⦄, (completeGraph (Fin 4)).Adj u v → G.Walk (f u) (f v)
  | 0, 1, _ => p01
  | 0, 2, _ => p02
  | 0, 3, _ => p03
  | 1, 0, _ => p01.reverse
  | 1, 2, _ => p12
  | 1, 3, _ => p13
  | 2, 0, _ => p02.reverse
  | 2, 1, _ => p12.reverse
  | 2, 3, _ => p23
  | 3, 0, _ => p03.reverse
  | 3, 1, _ => p13.reverse
  | 3, 2, _ => p23.reverse
  | 0, 0, h => absurd rfl h.ne
  | 1, 1, h => absurd rfl h.ne
  | 2, 2, h => absurd rfl h.ne
  | 3, 3, h => absurd rfl h.ne

section MkK4WalkSimp
variable {G : SimpleGraph V} {f : Fin 4 → V}
  (p01 : G.Walk (f 0) (f 1)) (p02 : G.Walk (f 0) (f 2)) (p03 : G.Walk (f 0) (f 3))
  (p12 : G.Walk (f 1) (f 2)) (p13 : G.Walk (f 1) (f 3)) (p23 : G.Walk (f 2) (f 3))

@[simp] lemma mkK4Walk_01 (h : (completeGraph (Fin 4)).Adj 0 1) :
    mkK4Walk p01 p02 p03 p12 p13 p23 h = p01 := rfl
@[simp] lemma mkK4Walk_02 (h : (completeGraph (Fin 4)).Adj 0 2) :
    mkK4Walk p01 p02 p03 p12 p13 p23 h = p02 := rfl
@[simp] lemma mkK4Walk_03 (h : (completeGraph (Fin 4)).Adj 0 3) :
    mkK4Walk p01 p02 p03 p12 p13 p23 h = p03 := rfl
@[simp] lemma mkK4Walk_10 (h : (completeGraph (Fin 4)).Adj 1 0) :
    mkK4Walk p01 p02 p03 p12 p13 p23 h = p01.reverse := rfl
@[simp] lemma mkK4Walk_12 (h : (completeGraph (Fin 4)).Adj 1 2) :
    mkK4Walk p01 p02 p03 p12 p13 p23 h = p12 := rfl
@[simp] lemma mkK4Walk_13 (h : (completeGraph (Fin 4)).Adj 1 3) :
    mkK4Walk p01 p02 p03 p12 p13 p23 h = p13 := rfl
@[simp] lemma mkK4Walk_20 (h : (completeGraph (Fin 4)).Adj 2 0) :
    mkK4Walk p01 p02 p03 p12 p13 p23 h = p02.reverse := rfl
@[simp] lemma mkK4Walk_21 (h : (completeGraph (Fin 4)).Adj 2 1) :
    mkK4Walk p01 p02 p03 p12 p13 p23 h = p12.reverse := rfl
@[simp] lemma mkK4Walk_23 (h : (completeGraph (Fin 4)).Adj 2 3) :
    mkK4Walk p01 p02 p03 p12 p13 p23 h = p23 := rfl
@[simp] lemma mkK4Walk_30 (h : (completeGraph (Fin 4)).Adj 3 0) :
    mkK4Walk p01 p02 p03 p12 p13 p23 h = p03.reverse := rfl
@[simp] lemma mkK4Walk_31 (h : (completeGraph (Fin 4)).Adj 3 1) :
    mkK4Walk p01 p02 p03 p12 p13 p23 h = p13.reverse := rfl
@[simp] lemma mkK4Walk_32 (h : (completeGraph (Fin 4)).Adj 3 2) :
    mkK4Walk p01 p02 p03 p12 p13 p23 h = p23.reverse := rfl
end MkK4WalkSimp

/-- `mkK4Walk` produces a family of paths whenever the six base walks are paths. -/
lemma mkK4Walk_isPath {G : SimpleGraph V} {f : Fin 4 → V}
    {p01 : G.Walk (f 0) (f 1)} {p02 : G.Walk (f 0) (f 2)} {p03 : G.Walk (f 0) (f 3)}
    {p12 : G.Walk (f 1) (f 2)} {p13 : G.Walk (f 1) (f 3)} {p23 : G.Walk (f 2) (f 3)}
    (h01 : p01.IsPath) (h02 : p02.IsPath) (h03 : p03.IsPath)
    (h12 : p12.IsPath) (h13 : p13.IsPath) (h23 : p23.IsPath) :
    ∀ ⦃u v : Fin 4⦄ (h : (completeGraph (Fin 4)).Adj u v),
      (mkK4Walk p01 p02 p03 p12 p13 p23 h).IsPath := by
  intro u v h
  fin_cases u <;> fin_cases v
  all_goals first
    | exact absurd rfl h.ne | exact h01 | exact h02 | exact h03 | exact h12 | exact h13 | exact h23
    | exact h01.reverse | exact h02.reverse | exact h03.reverse
    | exact h12.reverse | exact h13.reverse | exact h23.reverse

/-- Reversing the direction of an edge in `mkK4Walk` reverses the corresponding walk. -/
lemma mkK4Walk_symm {G : SimpleGraph V} {f : Fin 4 → V}
    (p01 : G.Walk (f 0) (f 1)) (p02 : G.Walk (f 0) (f 2)) (p03 : G.Walk (f 0) (f 3))
    (p12 : G.Walk (f 1) (f 2)) (p13 : G.Walk (f 1) (f 3)) (p23 : G.Walk (f 2) (f 3)) :
    ∀ ⦃u v : Fin 4⦄ (h : (completeGraph (Fin 4)).Adj u v),
      mkK4Walk p01 p02 p03 p12 p13 p23 h.symm =
        (mkK4Walk p01 p02 p03 p12 p13 p23 h).reverse := by
  intro u v h
  fin_cases u <;> fin_cases v <;> first | exact absurd rfl h.ne | simp [mkK4Walk]

/-- Reduces pairwise internal disjointness of a symmetric $K_4$-subdivision family to the $15$
strictly ordered pairs of increasing edges. -/
lemma k4_hdisj_of_ordered {G : SimpleGraph V} {f : Fin 4 → V}
    (P : ∀ ⦃u v : Fin 4⦄, (completeGraph (Fin 4)).Adj u v → G.Walk (f u) (f v))
    (hsymm : ∀ ⦃u v : Fin 4⦄ (h : (completeGraph (Fin 4)).Adj u v), P h.symm = (P h).reverse)
    (hpair : ∀ ⦃u₁ v₁ u₂ v₂ : Fin 4⦄ (h₁ : (completeGraph (Fin 4)).Adj u₁ v₁)
      (h₂ : (completeGraph (Fin 4)).Adj u₂ v₂), u₁ < v₁ → u₂ < v₂ →
      u₁.val * 4 + v₁.val < u₂.val * 4 + v₂.val → ∀ z : V,
      z ∈ (P h₁).support → z ∈ (P h₂).support →
        (z = f u₁ ∨ z = f v₁) ∧ (z = f u₂ ∨ z = f v₂)) :
    ∀ ⦃u₁ v₁ u₂ v₂ : Fin 4⦄ (h₁ : (completeGraph (Fin 4)).Adj u₁ v₁)
      (h₂ : (completeGraph (Fin 4)).Adj u₂ v₂), s(u₁, v₁) ≠ s(u₂, v₂) →
      ∀ z : V, z ∈ (P h₁).support → z ∈ (P h₂).support →
        (z = f u₁ ∨ z = f v₁) ∧ (z = f u₂ ∨ z = f v₂) := by
  have hcast : ∀ {a b c d : Fin 4}, a = c → b = d →
      ∀ (ha : (completeGraph (Fin 4)).Adj a b) (hc : (completeGraph (Fin 4)).Adj c d) (z : V),
      z ∈ (P ha).support ↔ z ∈ (P hc).support := by rintro a b _ _ rfl rfl _ _ _; rfl
  have hmin_lt : ∀ {u v : Fin 4}, u ≠ v → min u v < max u v := fun hne ↦ by
    rcases lt_or_gt_of_ne hne with h | h
    · rw [min_eq_left (le_of_lt h), max_eq_right (le_of_lt h)]; exact h
    · rw [min_eq_right (le_of_lt h), max_eq_left (le_of_lt h)]; exact h
  have hnorm : ∀ ⦃u v : Fin 4⦄ (h : (completeGraph (Fin 4)).Adj u v) (z : V),
      z ∈ (P h).support ↔
        z ∈ (P (show (completeGraph (Fin 4)).Adj (min u v) (max u v) from
          ne_of_lt (hmin_lt h.ne))).support := by
    intro u v h z
    rcases lt_or_gt_of_ne h.ne with hlt | hgt
    · exact hcast (min_eq_left (le_of_lt hlt)).symm (max_eq_right (le_of_lt hlt)).symm h _ z
    · rw [hsymm h.symm, Walk.support_reverse, List.mem_reverse]
      exact hcast (min_eq_right (le_of_lt hgt)).symm (max_eq_left (le_of_lt hgt)).symm h.symm _ z
  intro u₁ v₁ u₂ v₂ h₁ h₂ hne z hz1 hz2
  have hm1 := hmin_lt h₁.ne; have hm2 := hmin_lt h₂.ne
  have hcode : (min u₁ v₁).val * 4 + (max u₁ v₁).val ≠
      (min u₂ v₂).val * 4 + (max u₂ v₂).val := fun heq ↦ hne <| by
    have ha : min u₁ v₁ = min u₂ v₂ := Fin.ext (by omega)
    have hb : max u₁ v₁ = max u₂ v₂ := Fin.ext (by omega)
    rcases lt_or_gt_of_ne h₁.ne with h1 | h1 <;> rcases lt_or_gt_of_ne h₂.ne with h2 | h2
    all_goals simp only [min_eq_left, min_eq_right, max_eq_left, max_eq_right,
      le_of_lt h1, le_of_lt h2] at ha hb
    · rw [ha, hb]
    · rw [ha, hb, Sym2.eq_swap]
    · rw [ha, hb, Sym2.eq_swap]
    · rw [ha, hb]
  have ha1 : (completeGraph (Fin 4)).Adj (min u₁ v₁) (max u₁ v₁) := ne_of_lt hm1
  have ha2 : (completeGraph (Fin 4)).Adj (min u₂ v₂) (max u₂ v₂) := ne_of_lt hm2
  have hres : (z = f (min u₁ v₁) ∨ z = f (max u₁ v₁)) ∧
      (z = f (min u₂ v₂) ∨ z = f (max u₂ v₂)) := by
    rcases lt_or_gt_of_ne hcode with hlt | hgt
    · exact hpair ha1 ha2 hm1 hm2 hlt z ((hnorm h₁ z).mp hz1) ((hnorm h₂ z).mp hz2)
    · exact (hpair ha2 ha1 hm2 hm1 hgt z ((hnorm h₂ z).mp hz2) ((hnorm h₁ z).mp hz1)).symm
  have hswap : ∀ {u v : Fin 4}, z = f (min u v) ∨ z = f (max u v) → z = f u ∨ z = f v := by
    intro u v h; rcases le_total u v with hle | hle
    · simpa [min_eq_left hle, max_eq_right hle] using h
    · simpa [min_eq_right hle, max_eq_left hle, or_comm] using h
  exact ⟨hswap hres.1, hswap hres.2⟩

/-- Reduces branch-vertex avoidance of a symmetric $K_4$-subdivision family to the $6$ increasing
edges and non-endpoint branch vertices. -/
lemma k4_havoid_of_ordered {G : SimpleGraph V} {f : Fin 4 → V}
    (P : ∀ ⦃u v : Fin 4⦄, (completeGraph (Fin 4)).Adj u v → G.Walk (f u) (f v))
    (hsymm : ∀ ⦃u v : Fin 4⦄ (h : (completeGraph (Fin 4)).Adj u v), P h.symm = (P h).reverse)
    (hcore : ∀ ⦃u v : Fin 4⦄ (h : (completeGraph (Fin 4)).Adj u v), u < v →
      ∀ w : Fin 4, w ≠ u → w ≠ v → f w ∈ (P h).support → False) :
    ∀ ⦃u v : Fin 4⦄ (h : (completeGraph (Fin 4)).Adj u v) (w : Fin 4),
      f w ∈ (P h).support → w = u ∨ w = v := by
  intro u v h w hw
  by_cases hwu : w = u; · exact Or.inl hwu
  by_cases hwv : w = v; · exact Or.inr hwv
  rcases lt_or_gt_of_ne h.ne with hlt | hgt
  · exact absurd hw (hcore h hlt w hwu hwv)
  · rw [hsymm h.symm, Walk.support_reverse, List.mem_reverse] at hw
    exact absurd hw (hcore h.symm hgt w hwv hwu)

end K4SubdivisionHelpers

end Papers.arxiv_2312_09999
