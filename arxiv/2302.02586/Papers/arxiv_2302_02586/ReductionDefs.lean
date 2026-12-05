module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hideo Bannai, Mitsuru Funakoshi, Kazuhiro
   Kurita, Yuto Nakashima, Kazuhisa Seto, Takeaki Uno, "Optimal LZ-End Parsing is Hard",
   arXiv:2302.02586, https://arxiv.org/abs/2302.02586. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Card
public import Papers.arxiv_2302_02586.Defs
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.IntervalCases

/-!
# Gadget Construction `W_G` for NP-Hardness of `OptLE`

This module defines normalized simple graphs `NormGraph`, their vertex cover number `τ_G`,
the disjoint symbol alphabet (`$`, `v_i`, `e_j`, and unique `#` separators), and the
reduction string `W_G = ∏ P_i · ∏ Q_j · ∏ R_i · ∏ S_j` from `arXiv:2302.02586` Section 3,
along with its chunk-level decomposition and hash-uniqueness properties.

## Main definitions

* `Papers.arxiv_2302_02586.NormGraph`: normalized simple graph on vertices `0, ..., n - 1`
  with deduplicated edges `(a, b)` satisfying `a < b < n`.
* `Papers.arxiv_2302_02586.IsNormVertexCover`, `Papers.arxiv_2302_02586.normVertexCoverNum`:
  vertex covers and vertex cover number `τ_G`.
* `Papers.arxiv_2302_02586.symDollar`, `Papers.arxiv_2302_02586.symVertex`,
  `Papers.arxiv_2302_02586.symEdge`, `Papers.arxiv_2302_02586.symHash`:
  disjoint `ℕ` symbol encoding (distinct mod 4).
* `Papers.arxiv_2302_02586.reductionChunks`, `Papers.arxiv_2302_02586.reductionWordRaw`,
  `Papers.arxiv_2302_02586.reductionWord`: the reduction string `W_G` and its `#`-terminated
  chunk list.
-/

public section

namespace Papers.arxiv_2302_02586

/-! ### Normalized Simple Graphs and Vertex Cover Number -/

/-- A normalized simple graph on vertex set `{0, ..., numVerts - 1}` given by a duplicate-free
list of edges `(a, b)` with `a < b < numVerts`. -/
@[ext]
structure NormGraph where
  /-- Number of vertices `n`. -/
  numVerts : ℕ
  /-- Edge list `E = [e_0, ..., e_{m-1}]` with canonical orientation `a < b < n`. -/
  edges : List (ℕ × ℕ)
  /-- Edges are listed without duplicates. -/
  edges_nodup : edges.Nodup
  /-- Every edge joins two distinct vertices in `{0, ..., numVerts - 1}` with `e.1 < e.2`. -/
  edges_lt : ∀ e ∈ edges, e.1 < e.2 ∧ e.2 < numVerts

/-- A finite set `U ⊆ {0, ..., NG.numVerts - 1}` is a vertex cover of `NG` if it contains at
least one endpoint of every edge in `NG.edges`. -/
@[expose] def IsNormVertexCover (NG : NormGraph) (U : Finset ℕ) : Prop :=
  (∀ v ∈ U, v < NG.numVerts) ∧ ∀ e ∈ NG.edges, e.1 ∈ U ∨ e.2 ∈ U

/-- Every `NormGraph` admits the full vertex set as a vertex cover of size `NG.numVerts`. -/
theorem isNormVertexCover_range (NG : NormGraph) :
    IsNormVertexCover NG (Finset.range NG.numVerts) := by
  refine ⟨fun v hv => Finset.mem_range.mp hv, fun e he => Or.inl ?_⟩
  have h := NG.edges_lt e he
  exact Finset.mem_range.mpr (Nat.lt_trans h.1 h.2)

/-- Minimum vertex cover number `τ_G` of a normalized simple graph `NG`. -/
noncomputable def normVertexCoverNum (NG : NormGraph) : ℕ := by
  classical
  exact Nat.find
    (⟨NG.numVerts, Finset.range NG.numVerts, isNormVertexCover_range NG,
      by simp⟩ : ∃ k, ∃ U, IsNormVertexCover NG U ∧ U.card = k)

/-- Every vertex cover of `NG` has cardinality at least `normVertexCoverNum NG`. -/
theorem normVertexCoverNum_le_of_isNormVertexCover {NG : NormGraph} {U : Finset ℕ}
    (hU : IsNormVertexCover NG U) : normVertexCoverNum NG ≤ U.card := by
  classical
  exact Nat.find_min' _ ⟨U, hU, rfl⟩

/-- There exists a minimum vertex cover attaining `normVertexCoverNum NG`. -/
theorem exists_isNormVertexCover_normVertexCoverNum (NG : NormGraph) :
    ∃ U : Finset ℕ, IsNormVertexCover NG U ∧ U.card = normVertexCoverNum NG := by
  classical
  exact Nat.find_spec
    (⟨NG.numVerts, Finset.range NG.numVerts, isNormVertexCover_range NG,
      by simp⟩ : ∃ k, ∃ U, IsNormVertexCover NG U ∧ U.card = k)

/-- `normVertexCoverNum NG ≤ k` iff `NG` has a vertex cover of size at most `k`. -/
theorem normVertexCoverNum_le_iff {NG : NormGraph} {k : ℕ} :
    normVertexCoverNum NG ≤ k ↔ ∃ U : Finset ℕ, IsNormVertexCover NG U ∧ U.card ≤ k := by
  constructor
  · intro hk
    obtain ⟨U, hU, hcard⟩ := exists_isNormVertexCover_normVertexCoverNum NG
    exact ⟨U, hU, hcard.le.trans hk⟩
  · rintro ⟨U, hU, hcard⟩
    exact (normVertexCoverNum_le_of_isNormVertexCover hU).trans hcard

/-! ### Incident Edge Lists and Handshaking Lemma -/

/-- Indices `j < edges.length` of edges incident to vertex `i`. -/
@[expose] def incEdgeIndices (edges : List (ℕ × ℕ)) (i : ℕ) : List ℕ :=
  (List.range edges.length).filter fun j =>
    let e := edges.getD j (0, 0)
    decide (e.1 = i ∨ e.2 = i)

theorem mem_incEdgeIndices_iff {edges : List (ℕ × ℕ)} {i j : ℕ} :
    j ∈ incEdgeIndices edges i ↔
      ∃ hj : j < edges.length, (edges[j]'hj).1 = i ∨ (edges[j]'hj).2 = i := by
  simp only [incEdgeIndices, List.mem_filter, List.mem_range, decide_eq_true_eq]
  constructor
  · rintro ⟨hj, hinc⟩
    rw [List.getD_eq_getElem _ _ hj] at hinc
    exact ⟨hj, hinc⟩
  · rintro ⟨hj, hinc⟩
    refine ⟨hj, ?_⟩
    rwa [List.getD_eq_getElem _ _ hj]

theorem nodup_incEdgeIndices (edges : List (ℕ × ℕ)) (i : ℕ) :
    (incEdgeIndices edges i).Nodup :=
  List.Nodup.filter _ List.nodup_range

theorem pairwise_lt_incEdgeIndices (edges : List (ℕ × ℕ)) (i : ℕ) :
    (incEdgeIndices edges i).Pairwise (· < ·) :=
  List.Pairwise.filter _ List.pairwise_lt_range

/-- Number of incident edges at `i` whose first endpoint is `i`. -/
@[expose] def outDegreeCount (edges : List (ℕ × ℕ)) (i : ℕ) : ℕ :=
  (incEdgeIndices edges i).countP fun j => decide ((edges.getD j (0, 0)).1 = i)

/-- Handshaking lemma: `∑_{i < n} |Γ(i)| = 2m`. -/
theorem sum_length_incEdgeIndices (NG : NormGraph) :
    ((List.range NG.numVerts).map fun i => (incEdgeIndices NG.edges i).length).sum =
      2 * NG.edges.length := by
  have hcount : ∀ i < NG.numVerts,
      (incEdgeIndices NG.edges i).length =
        ((List.range NG.edges.length).map fun j =>
          (decide ((NG.edges.getD j (0, 0)).1 = i)).toNat +
          (decide ((NG.edges.getD j (0, 0)).2 = i)).toNat).sum := by
    intro i _
    have hfilt : (incEdgeIndices NG.edges i).length =
        ((List.range NG.edges.length).map fun j =>
          (decide ((NG.edges.getD j (0, 0)).1 = i ∨
            (NG.edges.getD j (0, 0)).2 = i)).toNat).sum := by
      unfold incEdgeIndices
      rw [← List.countP_eq_length_filter]
      induction List.range NG.edges.length with
      | nil => simp
      | cons a l ih =>
        rw [List.countP_cons, List.map_cons, List.sum_cons, ih]
        cases decide ((NG.edges.getD a (0, 0)).1 = i ∨ (NG.edges.getD a (0, 0)).2 = i) <;>
          simp [Nat.add_comm]
    rw [hfilt]
    congr 1
    refine List.map_congr_left fun j hj => ?_
    have hj_lt : j < NG.edges.length := List.mem_range.mp hj
    have hlt := NG.edges_lt (NG.edges[j]'hj_lt) (List.getElem_mem hj_lt)
    rw [List.getD_eq_getElem _ _ hj_lt]
    by_cases h1 : (NG.edges[j]'hj_lt).1 = i
    · have h2 : (NG.edges[j]'hj_lt).2 ≠ i := by omega
      simp [h1, h2]
    · by_cases h2 : (NG.edges[j]'hj_lt).2 = i
      · simp [h1, h2]
      · simp [h1, h2]
  have hswap : ∀ (A B : List ℕ) (f : ℕ → ℕ → ℕ),
      (A.map fun a => (B.map fun b => f a b).sum).sum =
        (B.map fun b => (A.map fun a => f a b).sum).sum := by
    intro A B f
    induction A with
    | nil => simp
    | cons a A ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      clear ih
      induction B with
      | nil => simp
      | cons b B ihB =>
        simp only [List.map_cons, List.sum_cons]
        omega
  have hcongr : ((List.range NG.numVerts).map fun i => (incEdgeIndices NG.edges i).length) =
      ((List.range NG.numVerts).map fun i =>
        ((List.range NG.edges.length).map fun j =>
          (decide ((NG.edges.getD j (0, 0)).1 = i)).toNat +
          (decide ((NG.edges.getD j (0, 0)).2 = i)).toNat).sum) :=
    List.map_congr_left fun i hi => hcount i (List.mem_range.mp hi)
  rw [hcongr, hswap]
  have hinner : ∀ j ∈ List.range NG.edges.length,
      ((List.range NG.numVerts).map fun i =>
        (decide ((NG.edges.getD j (0, 0)).1 = i)).toNat +
        (decide ((NG.edges.getD j (0, 0)).2 = i)).toNat).sum = 2 := by
    intro j hj
    have hj_lt : j < NG.edges.length := List.mem_range.mp hj
    have hlt := NG.edges_lt (NG.edges[j]'hj_lt) (List.getElem_mem hj_lt)
    have hsum_ind : ∀ (n v : ℕ), v < n →
        ((List.range n).map fun i => (decide (v = i)).toNat).sum = 1 := by
      intro n v hv
      induction n with
      | zero => omega
      | succ n ih =>
        rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
          List.sum_singleton]
        by_cases hvn : v = n
        · have hzero : ((List.range n).map fun i => (decide (v = i)).toNat).sum = 0 := by
            rw [List.sum_eq_zero_iff]
            intro x hx
            rw [List.mem_map] at hx
            obtain ⟨i, hi, rfl⟩ := hx
            rw [List.mem_range] at hi
            have : v ≠ i := by omega
            simp [this]
          rw [hzero]
          simp [hvn]
        · have hvlt : v < n := by omega
          simp [ih hvlt, hvn]
    have hsplit : ∀ (l : List ℕ) (g₁ g₂ : ℕ → ℕ),
        (l.map fun i => g₁ i + g₂ i).sum = (l.map g₁).sum + (l.map g₂).sum := by
      intro l g₁ g₂
      induction l with
      | nil => simp
      | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]; omega
    rw [hsplit, List.getD_eq_getElem _ _ hj_lt,
      hsum_ind NG.numVerts (NG.edges[j]'hj_lt).1 (Nat.lt_trans hlt.1 hlt.2),
      hsum_ind NG.numVerts (NG.edges[j]'hj_lt).2 hlt.2]
  have hconst : ((List.range NG.edges.length).map fun j =>
      ((List.range NG.numVerts).map fun i =>
        (decide ((NG.edges.getD j (0, 0)).1 = i)).toNat +
        (decide ((NG.edges.getD j (0, 0)).2 = i)).toNat).sum) =
      (List.range NG.edges.length).map (fun _ => 2) :=
    List.map_congr_left hinner
  rw [hconst, List.map_const', List.sum_replicate, List.length_range, smul_eq_mul, Nat.mul_comm]

/-- Sum of `outDegreeCount` across all vertices equals `m` (each edge has one first endpoint). -/
theorem sum_outDegreeCount (NG : NormGraph) :
    ((List.range NG.numVerts).map fun i => outDegreeCount NG.edges i).sum = NG.edges.length := by
  have hcount : ∀ i < NG.numVerts,
      outDegreeCount NG.edges i =
        ((List.range NG.edges.length).map fun j =>
          (decide ((NG.edges.getD j (0, 0)).1 = i)).toNat).sum := by
    intro i _
    unfold outDegreeCount incEdgeIndices
    induction List.range NG.edges.length with
    | nil => simp
    | cons a l ih =>
      simp only [List.filter_cons, List.map_cons, List.sum_cons]
      by_cases h1 : (NG.edges.getD a (0, 0)).1 = i
      · have h2 : (decide ((NG.edges.getD a (0, 0)).1 = i ∨ (NG.edges.getD a (0, 0)).2 = i)) =
            true := decide_eq_true (Or.inl h1)
        simp only [h2, ↓reduceIte, List.countP_cons, decide_eq_true h1, ih, Bool.toNat_true]
        omega
      · split_ifs with hor
        · simp only [List.countP_cons, decide_eq_false h1, Bool.false_eq_true, ↓reduceIte,
            Bool.toNat_false, Nat.zero_add, Nat.add_zero, ih]
        · simp only [decide_eq_false h1, Bool.toNat_false, Nat.zero_add, ih]
  have hswap : ∀ (A B : List ℕ) (f : ℕ → ℕ → ℕ),
      (A.map fun a => (B.map fun b => f a b).sum).sum =
        (B.map fun b => (A.map fun a => f a b).sum).sum := by
    intro A B f
    induction A with
    | nil => simp
    | cons a A ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      clear ih
      induction B with
      | nil => simp
      | cons b B ihB => simp only [List.map_cons, List.sum_cons]; omega
  have hcongr : ((List.range NG.numVerts).map fun i => outDegreeCount NG.edges i) =
      ((List.range NG.numVerts).map fun i =>
        ((List.range NG.edges.length).map fun j =>
          (decide ((NG.edges.getD j (0, 0)).1 = i)).toNat).sum) :=
    List.map_congr_left fun i hi => hcount i (List.mem_range.mp hi)
  rw [hcongr, hswap]
  have hsum_ind : ∀ (n v : ℕ), v < n →
      ((List.range n).map fun i => (decide (v = i)).toNat).sum = 1 := by
    intro n v hv
    induction n with
    | zero => omega
    | succ n ih =>
      rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
      by_cases hvn : v = n
      · have hzero : ((List.range n).map fun i => (decide (v = i)).toNat).sum = 0 := by
          rw [List.sum_eq_zero_iff]
          intro x hx
          rw [List.mem_map] at hx
          obtain ⟨i, hi, rfl⟩ := hx
          rw [List.mem_range] at hi
          have : v ≠ i := by omega
          simp [this]
        rw [hzero]
        simp [hvn]
      · simp [ih (by omega : v < n), hvn]
  have hconst : ((List.range NG.edges.length).map fun j =>
      ((List.range NG.numVerts).map fun i =>
        (decide ((NG.edges.getD j (0, 0)).1 = i)).toNat).sum) =
      (List.range NG.edges.length).map (fun _ => 1) := by
    refine List.map_congr_left fun j hj => ?_
    have hj_lt : j < NG.edges.length := List.mem_range.mp hj
    have hlt := NG.edges_lt (NG.edges[j]'hj_lt) (List.getElem_mem hj_lt)
    rw [List.getD_eq_getElem _ _ hj_lt]
    exact hsum_ind NG.numVerts (NG.edges[j]'hj_lt).1 (Nat.lt_trans hlt.1 hlt.2)
  rw [hconst, List.map_const', List.sum_replicate, List.length_range, smul_eq_mul, Nat.mul_one]

/-- Length of a conditional `flatMap` over `incEdgeIndices edges i` assigning length-4 lists when
`(edges.getD j (0, 0)).1 = i` and length-3 lists otherwise. -/
theorem length_flatMap_incEdgeIndices_ite {α : Type*} (edges : List (ℕ × ℕ)) (i : ℕ)
    (f g : ℕ → List α) (hf : ∀ j, (f j).length = 4) (hg : ∀ j, (g j).length = 3) :
    ((incEdgeIndices edges i).flatMap fun j =>
      if (edges.getD j (0, 0)).1 = i then f j else g j).length =
      3 * (incEdgeIndices edges i).length + outDegreeCount edges i := by
  unfold outDegreeCount
  induction incEdgeIndices edges i with
  | nil => simp
  | cons j rest ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, List.countP_cons, ih]
    by_cases h1 : (edges.getD j (0, 0)).1 = i
    · simp only [h1, ↓reduceIte, decide_true, hf j]
      omega
    · simp only [h1, ↓reduceIte, decide_false, Bool.false_eq_true, hg j]
      omega

/-! ### Disjoint Symbol Encoding (`$`, `v_i`, `e_j`, `#`) -/

/-- The delimiter symbol `$` (`≡ 0 mod 4`). -/
@[expose] def symDollar : ℕ := 0

/-- The vertex symbol `v_i` (`≡ 1 mod 4`). -/
@[expose] def symVertex (i : ℕ) : ℕ := 4 * i + 1

/-- The edge symbol `e_j` (`≡ 2 mod 4`). -/
@[expose] def symEdge (j : ℕ) : ℕ := 4 * j + 2

/-- Unique separator symbol `#` parameterized by stride `B = m + 1`, vertex index `i`, edge index
`j < B`, and chunk tag `tag < 8` (`≡ 3 mod 4`). -/
@[expose] def symHash (B i j tag : ℕ) : ℕ := 4 * (8 * (B * i + j) + tag) + 3

theorem symDollar_mod : symDollar % 4 = 0 := by rfl
theorem symVertex_mod (i : ℕ) : symVertex i % 4 = 1 := by unfold symVertex; omega
theorem symEdge_mod (j : ℕ) : symEdge j % 4 = 2 := by unfold symEdge; omega
theorem symHash_mod (B i j tag : ℕ) : symHash B i j tag % 4 = 3 := by unfold symHash; omega

theorem symVertex_inj {i₁ i₂ : ℕ} (h : symVertex i₁ = symVertex i₂) : i₁ = i₂ := by
  unfold symVertex at h; omega

theorem symEdge_inj {j₁ j₂ : ℕ} (h : symEdge j₁ = symEdge j₂) : j₁ = j₂ := by
  unfold symEdge at h; omega

theorem symHash_inj {B i₁ j₁ t₁ i₂ j₂ t₂ : ℕ} (hj₁ : j₁ < B) (hj₂ : j₂ < B)
    (ht₁ : t₁ < 8) (ht₂ : t₂ < 8) (h : symHash B i₁ j₁ t₁ = symHash B i₂ j₂ t₂) :
    i₁ = i₂ ∧ j₁ = j₂ ∧ t₁ = t₂ := by
  unfold symHash at h
  have h1 : 8 * (B * i₁ + j₁) + t₁ = 8 * (B * i₂ + j₂) + t₂ := by omega
  have ht : t₁ = t₂ := by omega
  have h2 : B * i₁ + j₁ = B * i₂ + j₂ := by omega
  have hi : i₁ = i₂ := by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have : B * (i₁ + 1) ≤ B * i₂ := Nat.mul_le_mul_left B hlt
      rw [Nat.mul_succ] at this; omega
    · have : B * (i₂ + 1) ≤ B * i₁ := Nat.mul_le_mul_left B hgt
      rw [Nat.mul_succ] at this; omega
  subst hi
  exact ⟨rfl, by omega, ht⟩

@[simp] theorem symVertex_eq_iff (i₁ i₂ : ℕ) : symVertex i₁ = symVertex i₂ ↔ i₁ = i₂ :=
  ⟨symVertex_inj, fun h => h ▸ rfl⟩

@[simp] theorem symEdge_eq_iff (j₁ j₂ : ℕ) : symEdge j₁ = symEdge j₂ ↔ j₁ = j₂ :=
  ⟨symEdge_inj, fun h => h ▸ rfl⟩

@[simp] theorem symDollar_ne_symVertex (i : ℕ) : symDollar ≠ symVertex i := fun h => by
  have := congrArg (· % 4) h; rw [symDollar_mod, symVertex_mod] at this; omega

@[simp] theorem symVertex_ne_symDollar (i : ℕ) : symVertex i ≠ symDollar :=
  (symDollar_ne_symVertex i).symm

@[simp] theorem symDollar_ne_symEdge (j : ℕ) : symDollar ≠ symEdge j := fun h => by
  have := congrArg (· % 4) h; rw [symDollar_mod, symEdge_mod] at this; omega

@[simp] theorem symEdge_ne_symDollar (j : ℕ) : symEdge j ≠ symDollar :=
  (symDollar_ne_symEdge j).symm

@[simp] theorem symDollar_ne_symHash (B i j tag : ℕ) : symDollar ≠ symHash B i j tag := fun h => by
  have := congrArg (· % 4) h; rw [symDollar_mod, symHash_mod] at this; omega

@[simp] theorem symHash_ne_symDollar (B i j tag : ℕ) : symHash B i j tag ≠ symDollar :=
  (symDollar_ne_symHash B i j tag).symm

@[simp] theorem symVertex_ne_symEdge (i j : ℕ) : symVertex i ≠ symEdge j := fun h => by
  have := congrArg (· % 4) h; rw [symVertex_mod, symEdge_mod] at this; omega

@[simp] theorem symEdge_ne_symVertex (j i : ℕ) : symEdge j ≠ symVertex i :=
  (symVertex_ne_symEdge i j).symm

@[simp] theorem symVertex_ne_symHash (i B i' j tag : ℕ) :
    symVertex i ≠ symHash B i' j tag := fun h => by
  have := congrArg (· % 4) h; rw [symVertex_mod, symHash_mod] at this; omega

@[simp] theorem symHash_ne_symVertex (B i' j tag i : ℕ) :
    symHash B i' j tag ≠ symVertex i :=
  (symVertex_ne_symHash i B i' j tag).symm

@[simp] theorem symEdge_ne_symHash (j B i j' tag : ℕ) :
    symEdge j ≠ symHash B i j' tag := fun h => by
  have := congrArg (· % 4) h; rw [symEdge_mod, symHash_mod] at this; omega

@[simp] theorem symHash_ne_symEdge (B i j' tag j : ℕ) :
    symHash B i j' tag ≠ symEdge j :=
  (symEdge_ne_symHash j B i j' tag).symm

/-! ### Chunk Definitions and Reduction Word `W_G` -/

/-- The `#`-free body of `R_i`: `v_i^4 $ ∏_{j ∈ Γ(i)} (e_j^3 v_i^2 $) $`. -/
@[expose] def blockRBody (edges : List (ℕ × ℕ)) (i : ℕ) : List ℕ :=
  [symVertex i, symVertex i, symVertex i, symVertex i, symDollar] ++
    ((incEdgeIndices edges i).flatMap fun j =>
      [symEdge j, symEdge j, symEdge j, symVertex i, symVertex i, symDollar]) ++
    [symDollar]

/-- Length of `blockRBody edges i` is `6 * |Γ(i)| + 6`. -/
theorem length_blockRBody (edges : List (ℕ × ℕ)) (i : ℕ) :
    (blockRBody edges i).length = 6 * (incEdgeIndices edges i).length + 6 := by
  have hflat : ∀ l : List ℕ,
      (l.flatMap fun j =>
        [symEdge j, symEdge j, symEdge j, symVertex i, symVertex i, symDollar]).length =
        6 * l.length := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih => simp [ih]; omega
  simp only [blockRBody, List.length_append, List.length_cons, List.length_nil, hflat]
  omega

/-- The `#`-terminated chunks of `P_i` (`H_i`, `X_i`, `Y_i`). -/
@[expose] def chunksPFor (edges : List (ℕ × ℕ)) (i : ℕ) : List (List ℕ × ℕ) :=
  let B := edges.length + 1
  [ ([symVertex i, symVertex i, symVertex i], symHash B i 0 0),
    ([symVertex i, symVertex i, symDollar], symHash B i 0 1),
    ([symVertex i, symDollar, symDollar], symHash B i 0 2) ] ++
  ((incEdgeIndices edges i).map fun j =>
    ([symVertex i, symDollar, symEdge j], symHash B i j 3)) ++
  ((incEdgeIndices edges i).map fun j =>
    ([symEdge j, symEdge j, symVertex i], symHash B i j 4))

/-- All `P`-part chunks `∏_{i < n} P_i`. -/
@[expose] def chunksP (n : ℕ) (edges : List (ℕ × ℕ)) : List (List ℕ × ℕ) :=
  (List.range n).flatMap fun i => chunksPFor edges i

/-- All `Q`-part chunks `∏_{j < m} Q_j`. -/
@[expose] def chunksQ (edges : List (ℕ × ℕ)) : List (List ℕ × ℕ) :=
  let B := edges.length + 1
  (List.range edges.length).map fun j => ([symEdge j, symEdge j, symEdge j], symHash B 0 j 5)

/-- All `R`-part chunks `∏_{i < n} R_i`. -/
@[expose] def chunksR (n : ℕ) (edges : List (ℕ × ℕ)) : List (List ℕ × ℕ) :=
  let B := edges.length + 1
  (List.range n).map fun i => (blockRBody edges i, symHash B i 0 6)

/-- All `S`-part chunks `∏_{j < m} S_j`. -/
@[expose] def chunksS (edges : List (ℕ × ℕ)) : List (List ℕ × ℕ) :=
  let B := edges.length + 1
  (List.range edges.length).map fun j =>
    ([symDollar, symEdge j, symEdge j, symEdge j], symHash B 0 j 7)

/-- Complete ordered list of `#`-terminated chunks `(body, hash)` forming `W_G`. -/
@[expose] def reductionChunks (n : ℕ) (edges : List (ℕ × ℕ)) : List (List ℕ × ℕ) :=
  chunksP n edges ++ chunksQ edges ++ chunksR n edges ++ chunksS edges

/-- Executable flattening of `reductionChunks n edges` into the string `W_G`. -/
@[expose] def reductionWordRaw (n : ℕ) (edges : List (ℕ × ℕ)) : List ℕ :=
  (reductionChunks n edges).flatMap fun c => c.1 ++ [c.2]

/-- The reduction string `W_G` for a normalized simple graph `NG` (`arXiv:2302.02586` §3). -/
@[expose] def reductionWord (NG : NormGraph) : List ℕ :=
  reductionWordRaw NG.numVerts NG.edges

/-! ### Hash Uniqueness and Non-Hash Body Properties -/

/-- Every chunk body in `reductionChunks n edges` contains no symbol `≡ 3 mod 4`, and every
chunk terminator has `hash % 4 = 3`. -/
theorem chunks_body_no_hash (n : ℕ) (edges : List (ℕ × ℕ)) :
    ∀ c ∈ reductionChunks n edges, c.2 % 4 = 3 ∧ ∀ x ∈ c.1, x % 4 ≠ 3 := by
  intro c hc
  simp only [reductionChunks, chunksP, chunksPFor, chunksQ, chunksR, chunksS,
    List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range, List.mem_cons,
    List.not_mem_nil, or_false] at hc
  rcases hc with (((⟨i, _, ((rfl | rfl | rfl) | ⟨j, _, rfl⟩) | ⟨j, _, rfl⟩⟩ |
      ⟨j, _, rfl⟩) | ⟨i, _, rfl⟩) | ⟨j, _, rfl⟩)
  · refine ⟨symHash_mod _ _ _ _, fun x hx => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> rw [symVertex_mod] <;> decide
  · refine ⟨symHash_mod _ _ _ _, fun x hx => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · rw [symVertex_mod]; decide
    · rw [symVertex_mod]; decide
    · rw [symDollar_mod]; decide
  · refine ⟨symHash_mod _ _ _ _, fun x hx => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · rw [symVertex_mod]; decide
    · rw [symDollar_mod]; decide
    · rw [symDollar_mod]; decide
  · refine ⟨symHash_mod _ _ _ _, fun x hx => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · rw [symVertex_mod]; decide
    · rw [symDollar_mod]; decide
    · rw [symEdge_mod]; decide
  · refine ⟨symHash_mod _ _ _ _, fun x hx => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · rw [symEdge_mod]; decide
    · rw [symEdge_mod]; decide
    · rw [symVertex_mod]; decide
  · refine ⟨symHash_mod _ _ _ _, fun x hx => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> rw [symEdge_mod] <;> decide
  · refine ⟨symHash_mod _ _ _ _, fun x hx => ?_⟩
    simp only [blockRBody, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_flatMap] at hx
    rcases hx with ((rfl | rfl | rfl | rfl | rfl) |
        ⟨j, _, rfl | rfl | rfl | rfl | rfl | rfl⟩) | rfl
    · rw [symVertex_mod]; decide
    · rw [symVertex_mod]; decide
    · rw [symVertex_mod]; decide
    · rw [symVertex_mod]; decide
    · rw [symDollar_mod]; decide
    · rw [symEdge_mod]; decide
    · rw [symEdge_mod]; decide
    · rw [symEdge_mod]; decide
    · rw [symVertex_mod]; decide
    · rw [symVertex_mod]; decide
    · rw [symDollar_mod]; decide
    · rw [symDollar_mod]; decide
  · refine ⟨symHash_mod _ _ _ _, fun x hx => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · rw [symDollar_mod]; decide
    · rw [symEdge_mod]; decide
    · rw [symEdge_mod]; decide
    · rw [symEdge_mod]; decide

/-- The list of `#` separator symbols in `reductionChunks n edges` has no duplicates. -/
theorem nodup_reductionChunks_hashes (n : ℕ) (edges : List (ℕ × ℕ)) :
    ((reductionChunks n edges).map Prod.snd).Nodup := by
  set B := edges.length + 1
  have hBpos : 0 < B := Nat.succ_pos _
  have htag_ne : ∀ {i₁ j₁ t₁ i₂ j₂ t₂}, j₁ < B → j₂ < B → t₁ < 8 → t₂ < 8 → t₁ ≠ t₂ →
      symHash B i₁ j₁ t₁ ≠ symHash B i₂ j₂ t₂ := fun hj₁ hj₂ ht₁ ht₂ hne heq =>
    hne (symHash_inj hj₁ hj₂ ht₁ ht₂ heq).2.2
  have hinc_lt : ∀ i j, j ∈ incEdgeIndices edges i → j < B := fun i j hj =>
    Nat.lt_succ_of_lt (mem_incEdgeIndices_iff.mp hj).1
  have hndP : ((chunksP n edges).map Prod.snd).Nodup := by
    rw [chunksP, List.map_flatMap, List.nodup_flatMap]
    refine ⟨?_, ?_⟩
    · intro i _
      simp only [chunksPFor, List.map_append, List.map_cons, List.map_nil, List.map_map,
        Function.comp_def]
      rw [List.nodup_append]
      refine ⟨?_, ?_, ?_⟩
      · rw [List.nodup_append]
        refine ⟨?_, ?_, ?_⟩
        · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
            not_false_eq_true, List.nodup_nil, and_true]
          exact ⟨⟨htag_ne hBpos hBpos (by decide) (by decide) (by decide),
            htag_ne hBpos hBpos (by decide) (by decide) (by decide)⟩,
            htag_ne hBpos hBpos (by decide) (by decide) (by decide)⟩
        · rw [List.nodup_map_iff_inj_on (nodup_incEdgeIndices edges i)]
          intro j₁ hj₁ j₂ hj₂ heq
          exact (symHash_inj (hinc_lt i j₁ hj₁) (hinc_lt i j₂ hj₂)
            (by decide) (by decide) heq).2.1
        · intro a ha b hb
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
          rw [List.mem_map] at hb
          obtain ⟨j, hj, rfl⟩ := hb
          rcases ha with rfl | rfl | rfl
          · exact htag_ne hBpos (hinc_lt i j hj) (by decide) (by decide) (by decide)
          · exact htag_ne hBpos (hinc_lt i j hj) (by decide) (by decide) (by decide)
          · exact htag_ne hBpos (hinc_lt i j hj) (by decide) (by decide) (by decide)
      · rw [List.nodup_map_iff_inj_on (nodup_incEdgeIndices edges i)]
        intro j₁ hj₁ j₂ hj₂ heq
        exact (symHash_inj (hinc_lt i j₁ hj₁) (hinc_lt i j₂ hj₂)
          (by decide) (by decide) heq).2.1
      · intro a ha b hb
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at ha
        rw [List.mem_map] at hb
        obtain ⟨j₂, hj₂, rfl⟩ := hb
        rcases ha with (rfl | rfl | rfl) | ⟨j₁, hj₁, rfl⟩
        · exact htag_ne hBpos (hinc_lt i j₂ hj₂) (by decide) (by decide) (by decide)
        · exact htag_ne hBpos (hinc_lt i j₂ hj₂) (by decide) (by decide) (by decide)
        · exact htag_ne hBpos (hinc_lt i j₂ hj₂) (by decide) (by decide) (by decide)
        · exact htag_ne (hinc_lt i j₁ hj₁) (hinc_lt i j₂ hj₂) (by decide) (by decide) (by decide)
    · refine List.Pairwise.imp (fun {i₁ i₂} hne => ?_) List.nodup_range
      intro x hx₁ hx₂
      simp only [chunksPFor, List.map_append, List.map_cons, List.map_nil, List.map_map,
        Function.comp_def, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
        List.mem_map] at hx₁ hx₂
      have hex : ∀ i y,
          ((y = symHash B i 0 0 ∨ y = symHash B i 0 1 ∨ y = symHash B i 0 2) ∨
            (∃ j ∈ incEdgeIndices edges i, symHash B i j 3 = y)) ∨
            (∃ j ∈ incEdgeIndices edges i, symHash B i j 4 = y) →
          ∃ j < B, ∃ t < 8, y = symHash B i j t := by
        intro i y hy
        rcases hy with ((rfl | rfl | rfl) | ⟨j, hj, rfl⟩) | ⟨j, hj, rfl⟩
        · exact ⟨0, hBpos, 0, by decide, rfl⟩
        · exact ⟨0, hBpos, 1, by decide, rfl⟩
        · exact ⟨0, hBpos, 2, by decide, rfl⟩
        · exact ⟨j, hinc_lt i j hj, 3, by decide, rfl⟩
        · exact ⟨j, hinc_lt i j hj, 4, by decide, rfl⟩
      obtain ⟨j₁, hj₁, t₁, ht₁, h1⟩ := hex i₁ x hx₁
      obtain ⟨j₂, hj₂, t₂, ht₂, h2⟩ := hex i₂ x hx₂
      exact hne (symHash_inj hj₁ hj₂ ht₁ ht₂ (h1.symm.trans h2)).1
  have hndQ : ((chunksQ edges).map Prod.snd).Nodup := by
    simp only [chunksQ, List.map_map, Function.comp_def]
    rw [List.nodup_map_iff_inj_on List.nodup_range]
    intro j₁ hj₁ j₂ hj₂ heq
    exact (symHash_inj (Nat.lt_succ_of_lt (List.mem_range.mp hj₁))
      (Nat.lt_succ_of_lt (List.mem_range.mp hj₂)) (by decide) (by decide) heq).2.1
  have hndR : ((chunksR n edges).map Prod.snd).Nodup := by
    simp only [chunksR, List.map_map, Function.comp_def]
    rw [List.nodup_map_iff_inj_on List.nodup_range]
    intro i₁ _ i₂ _ heq
    exact (symHash_inj hBpos hBpos (by decide) (by decide) heq).1
  have hndS : ((chunksS edges).map Prod.snd).Nodup := by
    simp only [chunksS, List.map_map, Function.comp_def]
    rw [List.nodup_map_iff_inj_on List.nodup_range]
    intro j₁ hj₁ j₂ hj₂ heq
    exact (symHash_inj (Nat.lt_succ_of_lt (List.mem_range.mp hj₁))
      (Nat.lt_succ_of_lt (List.mem_range.mp hj₂)) (by decide) (by decide) heq).2.1
  have hmemP : ∀ x ∈ (chunksP n edges).map Prod.snd,
      ∃ i, ∃ j < B, ∃ t < 5, x = symHash B i j t := by
    intro x hx
    simp only [chunksP, chunksPFor, List.map_flatMap, List.mem_flatMap, List.mem_range,
      List.map_append, List.map_cons, List.map_nil, List.map_map, Function.comp_def,
      List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at hx
    obtain ⟨i, _, ((rfl | rfl | rfl) | ⟨j, hj, rfl⟩) | ⟨j, hj, rfl⟩⟩ := hx
    · exact ⟨i, 0, hBpos, 0, by decide, rfl⟩
    · exact ⟨i, 0, hBpos, 1, by decide, rfl⟩
    · exact ⟨i, 0, hBpos, 2, by decide, rfl⟩
    · exact ⟨i, j, hinc_lt i j hj, 3, by decide, rfl⟩
    · exact ⟨i, j, hinc_lt i j hj, 4, by decide, rfl⟩
  have hmemQ : ∀ x ∈ (chunksQ edges).map Prod.snd, ∃ j < B, x = symHash B 0 j 5 := by
    intro x hx
    simp only [chunksQ, List.map_map, Function.comp_def, List.mem_map, List.mem_range] at hx
    obtain ⟨j, hj, rfl⟩ := hx
    exact ⟨j, Nat.lt_succ_of_lt hj, rfl⟩
  have hmemR : ∀ x ∈ (chunksR n edges).map Prod.snd, ∃ i, x = symHash B i 0 6 := by
    intro x hx
    simp only [chunksR, List.map_map, Function.comp_def, List.mem_map, List.mem_range] at hx
    obtain ⟨i, _, rfl⟩ := hx
    exact ⟨i, rfl⟩
  have hmemS : ∀ x ∈ (chunksS edges).map Prod.snd, ∃ j < B, x = symHash B 0 j 7 := by
    intro x hx
    simp only [chunksS, List.map_map, Function.comp_def, List.mem_map, List.mem_range] at hx
    obtain ⟨j, hj, rfl⟩ := hx
    exact ⟨j, Nat.lt_succ_of_lt hj, rfl⟩
  simp only [reductionChunks, List.map_append]
  rw [List.nodup_append]
  refine ⟨?_, hndS, ?_⟩
  · rw [List.nodup_append]
    refine ⟨?_, hndR, ?_⟩
    · rw [List.nodup_append]
      refine ⟨hndP, hndQ, fun a ha b hb => ?_⟩
      obtain ⟨i₁, j₁, hj₁, t₁, ht₁, rfl⟩ := hmemP a ha
      obtain ⟨j₂, hj₂, rfl⟩ := hmemQ b hb
      exact htag_ne hj₁ hj₂ (by omega) (by decide) (by omega)
    · intro a ha b hb
      obtain ⟨i₂, rfl⟩ := hmemR b hb
      rcases List.mem_append.mp ha with haP | haQ
      · obtain ⟨i₁, j₁, hj₁, t₁, ht₁, rfl⟩ := hmemP a haP
        exact htag_ne hj₁ hBpos (by omega) (by decide) (by omega)
      · obtain ⟨j₁, hj₁, rfl⟩ := hmemQ a haQ
        exact htag_ne hj₁ hBpos (by decide) (by decide) (by decide)
  · intro a ha b hb
    obtain ⟨j₂, hj₂, rfl⟩ := hmemS b hb
    rcases List.mem_append.mp ha with haPQ | haR
    · rcases List.mem_append.mp haPQ with haP | haQ
      · obtain ⟨i₁, j₁, hj₁, t₁, ht₁, rfl⟩ := hmemP a haP
        exact htag_ne hj₁ hj₂ (by omega) (by decide) (by omega)
      · obtain ⟨j₁, hj₁, rfl⟩ := hmemQ a haQ
        exact htag_ne hj₁ hj₂ (by decide) (by decide) (by decide)
    · obtain ⟨i₁, rfl⟩ := hmemR a haR
      exact htag_ne hBpos hj₂ (by decide) (by decide) (by decide)

/-! ### Semantic API for `blockRBody`, Chunks, and `reductionWord` -/

/-- Exact character-by-character formula for `blockRBody edges i`. -/
theorem getElem_blockRBody (edges : List (ℕ × ℕ)) (i p : ℕ)
    (hp : p < (blockRBody edges i).length) :
    let inc := incEdgeIndices edges i
    (p < 4 → (blockRBody edges i)[p]'hp = symVertex i) ∧
    (p = 4 → (blockRBody edges i)[p]'hp = symDollar) ∧
    ((hp5 : 5 ≤ p) → (hplt : p < 6 * inc.length + 5) →
      let t := (p - 5) / 6
      let rem := (p - 5) % 6
      have ht : t < inc.length := by omega
      (rem < 3 → (blockRBody edges i)[p]'hp = symEdge (inc[t]'ht)) ∧
      ((rem = 3 ∨ rem = 4) → (blockRBody edges i)[p]'hp = symVertex i) ∧
      (rem = 5 → (blockRBody edges i)[p]'hp = symDollar)) ∧
    (p = 6 * inc.length + 5 → (blockRBody edges i)[p]'hp = symDollar) := by
  intro inc
  have hlen : (blockRBody edges i).length = 6 * inc.length + 6 := length_blockRBody edges i
  have hmid_len : ∀ l : List ℕ,
      (l.flatMap fun j =>
        [symEdge j, symEdge j, symEdge j, symVertex i, symVertex i, symDollar]).length =
      6 * l.length := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih => simp [ih]; omega
  have hmid_get : ∀ (l : List ℕ) (q : ℕ) (hq : q < 6 * l.length),
      let t := q / 6
      let rem := q % 6
      have ht : t < l.length := by omega
      (l.flatMap fun j =>
        [symEdge j, symEdge j, symEdge j, symVertex i, symVertex i, symDollar])[q]? =
        some (if rem < 3 then symEdge (l[t]'ht)
          else if rem < 5 then symVertex i else symDollar) := by
    intro l
    induction l with
    | nil => intro q hq; simp at hq
    | cons a l ih =>
      intro q hq
      simp only [List.flatMap_cons]
      by_cases hq6 : q < 6
      · rw [List.getElem?_append_left (by simpa using hq6)]
        have ht0 : q / 6 = 0 := Nat.div_eq_of_lt hq6
        have hr0 : q % 6 = q := Nat.mod_eq_of_lt hq6
        simp only [ht0, hr0, List.getElem_cons_zero]
        interval_cases q <;> rfl
      · rw [List.getElem?_append_right (by simpa using (show 6 ≤ q by omega))]
        have hsub : q - 6 < 6 * l.length := by simp at hq; omega
        have hih := ih (q - 6) hsub
        have ht_eq : q / 6 = (q - 6) / 6 + 1 := by omega
        have hr_eq : q % 6 = (q - 6) % 6 := by omega
        simpa [ht_eq, hr_eq] using hih
  have hget_opt : (blockRBody edges i)[p]? = some ((blockRBody edges i)[p]'hp) :=
    List.getElem?_eq_getElem hp
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hp4
    apply Option.some.inj
    rw [← hget_opt, blockRBody, List.append_assoc,
      List.getElem?_append_left (by simp; omega)]
    interval_cases p <;> rfl
  · intro hp4
    subst hp4
    apply Option.some.inj
    rw [← hget_opt, blockRBody, List.append_assoc,
      List.getElem?_append_left (by simp)]
    rfl
  · intro hp5 hplt
    set t := (p - 5) / 6
    set rem := (p - 5) % 6
    have ht : t < inc.length := by omega
    have hinc_len : inc.length = (incEdgeIndices edges i).length := rfl
    have hval : (blockRBody edges i)[p]'hp =
        if rem < 3 then symEdge (inc[t]'ht) else if rem < 5 then symVertex i else symDollar := by
      apply Option.some.inj
      rw [← hget_opt, blockRBody, List.append_assoc,
        List.getElem?_append_right (by simp; omega),
        show ([symVertex i, symVertex i, symVertex i, symVertex i, symDollar]).length = 5 from rfl,
        List.getElem?_append_left (by rw [hmid_len]; omega)]
      exact hmid_get inc (p - 5) (by omega)
    refine ⟨fun h => by simp only [hval, h, ↓reduceIte, t], fun h => ?_, fun h => ?_⟩
    · rw [hval]
      have h1 : ¬ rem < 3 := by omega
      have h2 : rem < 5 := by omega
      simp [h1, h2]
    · rw [hval]
      have h1 : ¬ rem < 3 := by omega
      have h2 : ¬ rem < 5 := by omega
      simp [h1, h2]
  · intro hplast
    have hinc_len : inc.length = (incEdgeIndices edges i).length := rfl
    apply Option.some.inj
    rw [← hget_opt, blockRBody,
      List.getElem?_append_right (by simp [hmid_len]; omega)]
    have hsub : p - ([symVertex i, symVertex i, symVertex i, symVertex i, symDollar] ++
        (inc.flatMap fun j =>
          [symEdge j, symEdge j, symEdge j, symVertex i, symVertex i, symDollar])).length = 0 := by
      simp [hmid_len]; omega
    rw [hsub]; rfl

/-- Only `symVertex i'` appears as a vertex symbol in `blockRBody edges i'`. -/
theorem blockRBody_mem_vertex_eq {edges : List (ℕ × ℕ)} {i i' : ℕ}
    (hmem : symVertex i ∈ blockRBody edges i') : i = i' := by
  simp only [blockRBody, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, false_or,
    List.mem_flatMap, symVertex_eq_iff, symVertex_ne_symDollar, symVertex_ne_symEdge,
    or_self] at hmem
  rcases hmem with h | ⟨_, _, h⟩
  · exact h
  · exact h

/-- Cover-vertex phrase factorization of `blockRBody edges i`. -/
theorem flatten_blockRBody_cover (edges : List (ℕ × ℕ)) (i : ℕ) :
    ([[symVertex i, symVertex i], [symVertex i, symVertex i, symDollar]] ++
      ((incEdgeIndices edges i).flatMap fun j =>
        [[symEdge j, symEdge j, symEdge j], [symVertex i, symVertex i, symDollar]]) ++
      [[symDollar]]).flatten = blockRBody edges i := by
  unfold blockRBody
  have hloop : ∀ l : List ℕ,
      (l.flatMap fun j =>
        [[symEdge j, symEdge j, symEdge j], [symVertex i, symVertex i, symDollar]]).flatten =
      l.flatMap fun j =>
        [symEdge j, symEdge j, symEdge j, symVertex i, symVertex i, symDollar] := by
    intro l
    induction l with
    | nil => rfl
    | cons j rest ih => simp [ih]
  simp [List.flatten_append, hloop]

/-- Non-cover-vertex phrase factorization of `blockRBody edges i`. -/
theorem flatten_blockRBody_noncover (edges : List (ℕ × ℕ)) (i : ℕ) :
    ([[symVertex i, symVertex i, symVertex i]] ++
      ((incEdgeIndices edges i).flatMap fun j =>
        [[symVertex i, symDollar, symEdge j], [symEdge j, symEdge j, symVertex i]]) ++
      [[symVertex i, symDollar, symDollar]]).flatten = blockRBody edges i := by
  unfold blockRBody
  have hloop : ∀ l : List ℕ,
      (l.flatMap fun j =>
          [[symVertex i, symDollar, symEdge j], [symEdge j, symEdge j, symVertex i]]).flatten ++
        [symVertex i, symDollar, symDollar] =
      [symVertex i, symDollar] ++
        (l.flatMap fun j =>
          [symEdge j, symEdge j, symEdge j, symVertex i, symVertex i, symDollar]) ++
        [symDollar] := by
    intro l
    induction l with
    | nil => rfl
    | cons j rest ih =>
      simp only [List.flatMap_cons, List.flatten_append, List.flatten_cons, List.flatten_nil,
        List.append_nil, List.append_assoc] at ih ⊢
      simpa [List.append_assoc] using congrArg
        (fun t => [symVertex i, symDollar, symEdge j, symEdge j, symEdge j, symVertex i] ++ t) ih
  have hloop' := congrArg (fun t => [symVertex i, symVertex i, symVertex i] ++ t)
    (hloop (incEdgeIndices edges i))
  simpa [List.flatten_append, List.append_assoc] using hloop'

theorem length_chunksPFor (edges : List (ℕ × ℕ)) (i : ℕ) :
    (chunksPFor edges i).length =
      3 + (incEdgeIndices edges i).length + (incEdgeIndices edges i).length := by
  simp [chunksPFor]; omega

theorem length_chunksQ (edges : List (ℕ × ℕ)) : (chunksQ edges).length = edges.length := by
  simp [chunksQ]

theorem length_chunksR (n : ℕ) (edges : List (ℕ × ℕ)) : (chunksR n edges).length = n := by
  simp [chunksR]

theorem length_chunksS (edges : List (ℕ × ℕ)) : (chunksS edges).length = edges.length := by
  simp [chunksS]

theorem getElem?_chunksQ (edges : List (ℕ × ℕ)) {j : ℕ} (hj : j < edges.length) :
    (chunksQ edges)[j]? = some ([symEdge j, symEdge j, symEdge j], symHash (edges.length + 1) 0 j 5)
    := by
  simp [chunksQ, hj]

theorem getElem?_chunksR (n : ℕ) (edges : List (ℕ × ℕ)) {i : ℕ} (hi : i < n) :
    (chunksR n edges)[i]? = some (blockRBody edges i, symHash (edges.length + 1) i 0 6) := by
  simp [chunksR, hi]

theorem getElem?_chunksS (edges : List (ℕ × ℕ)) {j : ℕ} (hj : j < edges.length) :
    (chunksS edges)[j]? =
      some ([symDollar, symEdge j, symEdge j, symEdge j], symHash (edges.length + 1) 0 j 7) := by
  simp [chunksS, hj]

theorem getElem_chunksPFor_X (edges : List (ℕ × ℕ)) (i idx : ℕ)
    (hidx : idx < (incEdgeIndices edges i).length) :
    (chunksPFor edges i)[3 + idx]'(by rw [length_chunksPFor]; omega) =
      ([symVertex i, symDollar, symEdge ((incEdgeIndices edges i)[idx]'hidx)],
        symHash (edges.length + 1) i ((incEdgeIndices edges i)[idx]'hidx) 3) := by
  apply Option.some.inj
  rw [← List.getElem?_eq_getElem, chunksPFor, List.append_assoc,
    List.getElem?_append_right (by simp)]
  simp only [List.length_cons, List.length_nil]
  rw [show 3 + idx - (0 + 1 + 1 + 1) = idx by omega,
    List.getElem?_append_left (by simp [hidx]), List.getElem?_map,
    List.getElem?_eq_getElem hidx]
  rfl

theorem getElem_chunksPFor_Y (edges : List (ℕ × ℕ)) (i idx : ℕ)
    (hidx : idx < (incEdgeIndices edges i).length) :
    (chunksPFor edges i)[3 + (incEdgeIndices edges i).length + idx]'
      (by rw [length_chunksPFor]; omega) =
      ([symEdge ((incEdgeIndices edges i)[idx]'hidx), symEdge ((incEdgeIndices edges i)[idx]'hidx),
        symVertex i], symHash (edges.length + 1) i ((incEdgeIndices edges i)[idx]'hidx) 4) := by
  apply Option.some.inj
  rw [← List.getElem?_eq_getElem, chunksPFor,
    List.getElem?_append_right (by simp; omega)]
  simp only [List.length_append, List.length_cons, List.length_nil, List.length_map]
  rw [show 3 + (incEdgeIndices edges i).length + idx -
      (0 + 1 + 1 + 1 + (incEdgeIndices edges i).length) = idx by omega,
    List.getElem?_map, List.getElem?_eq_getElem hidx]
  rfl

theorem mem_chunk_P_or_Q_len3 (n : ℕ) (edges : List (ℕ × ℕ)) {c : List ℕ × ℕ}
    (hc : c ∈ chunksP n edges ++ chunksQ edges) : c.1.length = 3 := by
  simp only [chunksP, chunksPFor, chunksQ, List.mem_append, List.mem_flatMap, List.mem_range,
    List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at hc
  rcases hc with ⟨i, _, ((rfl | rfl | rfl) | ⟨j, _, rfl⟩) | ⟨j, _, rfl⟩⟩ | ⟨j, _, rfl⟩ <;> rfl

theorem symVertex_not_mem_chunksPFor_of_ne {edges : List (ℕ × ℕ)} {i k : ℕ} (hik : i ≠ k)
    {c : List ℕ × ℕ} (hc : c ∈ chunksPFor edges i) : symVertex k ∉ c.1 ++ [c.2] := by
  simp only [chunksPFor, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    List.mem_map] at hc
  rcases hc with ((rfl | rfl | rfl) | ⟨j, _, rfl⟩) | ⟨j, _, rfl⟩ <;>
    simp [Ne.symm hik]

theorem symEdge_mem_chunksPFor_imp {edges : List (ℕ × ℕ)} {i j : ℕ} {c : List ℕ × ℕ}
    (hc : c ∈ chunksPFor edges i) (hmem : symEdge j ∈ c.1 ++ [c.2]) :
    j ∈ incEdgeIndices edges i := by
  simp only [chunksPFor, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    List.mem_map] at hc
  rcases hc with ((rfl | rfl | rfl) | ⟨j', hj', rfl⟩) | ⟨j', hj', rfl⟩
  · simp at hmem
  · simp at hmem
  · simp at hmem
  · have hjj : j = j' := by simpa using hmem
    exact hjj ▸ hj'
  · have hjj : j = j' := by simpa using hmem
    exact hjj ▸ hj'

theorem not_infix_e3_of_mem_chunksP {n : ℕ} {edges : List (ℕ × ℕ)} {j : ℕ} {c : List ℕ × ℕ}
    (hc : c ∈ chunksP n edges) : ¬ ([symEdge j, symEdge j, symEdge j] <:+: c.1) := by
  intro hinf
  simp only [chunksP, chunksPFor, List.mem_flatMap, List.mem_range, List.mem_append,
    List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at hc
  obtain ⟨i, _, ((rfl | rfl | rfl) | ⟨j', _, rfl⟩) | ⟨j', _, rfl⟩⟩ := hc
  · have hc3 := hinf.count_le (symEdge j); simp at hc3
  · have hc3 := hinf.count_le (symEdge j); simp at hc3
  · have hc3 := hinf.count_le (symEdge j); simp at hc3
  · have hc3 := hinf.count_le (symEdge j)
    by_cases hjj : j' = j <;> simp [hjj] at hc3
  · have hc3 := hinf.count_le (symEdge j)
    by_cases hjj : j' = j <;> simp [hjj] at hc3

theorem chunksP_split_at (n k : ℕ) (edges : List (ℕ × ℕ)) (hk : k < n) :
    chunksP n edges = ((List.range k).flatMap fun i => chunksPFor edges i) ++
      chunksPFor edges k ++
      (((List.range (n - (k + 1))).map (fun r => k + 1 + r)).flatMap
        fun i => chunksPFor edges i) := by
  unfold chunksP
  have hr : List.range n =
      List.range k ++ [k] ++ (List.range (n - (k + 1))).map (fun r => k + 1 + r) := by
    have h1 : List.range n = List.range (k + 1) ++
        (List.range (n - (k + 1))).map (fun r => k + 1 + r) := by
      conv_lhs => rw [← Nat.add_sub_of_le hk, List.range_add]
    rw [h1, List.range_succ]
  simp [hr, List.flatMap_append]

theorem chunksP_take_prefix (n k : ℕ) (edges : List (ℕ × ℕ)) (hk : k ≤ n) :
    (chunksP n edges).take ((List.range k).flatMap fun i => chunksPFor edges i).length =
      (List.range k).flatMap fun i => chunksPFor edges i := by
  unfold chunksP
  have hr : List.range n = List.range k ++ (List.range (n - k)).map (fun r => k + r) := by
    conv_lhs => rw [← Nat.add_sub_of_le hk, List.range_add]
  rw [hr, List.flatMap_append]
  exact List.take_left

theorem chunksP_succ_flatMap (k : ℕ) (edges : List (ℕ × ℕ)) :
    let B := edges.length + 1
    let incK := incEdgeIndices edges k
    (List.range (k + 1)).flatMap (fun i => chunksPFor edges i) =
      ((List.range k).flatMap fun i => chunksPFor edges i) ++
        [([symVertex k, symVertex k, symVertex k], symHash B k 0 0),
          ([symVertex k, symVertex k, symDollar], symHash B k 0 1),
          ([symVertex k, symDollar, symDollar], symHash B k 0 2)] ++
        (incK.map fun j => ([symVertex k, symDollar, symEdge j], symHash B k j 3)) ++
        (incK.map fun j => ([symEdge j, symEdge j, symVertex k], symHash B k j 4)) := by
  rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
  simp [chunksPFor, List.append_assoc]

theorem flatMap_chunksPFor (edges : List (ℕ × ℕ)) (i : ℕ) :
    let B := edges.length + 1
    (chunksPFor edges i).flatMap (fun c => c.1 ++ [c.2]) =
      [symVertex i, symVertex i, symVertex i, symHash B i 0 0,
        symVertex i, symVertex i, symDollar, symHash B i 0 1,
        symVertex i, symDollar, symDollar, symHash B i 0 2] ++
      ((incEdgeIndices edges i).map fun j =>
          ([symVertex i, symDollar, symEdge j], symHash B i j 3)).flatMap
        (fun c => c.1 ++ [c.2]) ++
      ((incEdgeIndices edges i).map fun j =>
          ([symEdge j, symEdge j, symVertex i], symHash B i j 4)).flatMap
        (fun c => c.1 ++ [c.2]) := by
  simp only [chunksPFor, List.flatMap_append]
  rfl

theorem flatMap_chunksP (n : ℕ) (edges : List (ℕ × ℕ)) :
    (chunksP n edges).flatMap (fun c => c.1 ++ [c.2]) =
      (List.range n).flatMap fun i => (chunksPFor edges i).flatMap (fun c => c.1 ++ [c.2]) := by
  unfold chunksP
  induction List.range n with
  | nil => rfl
  | cons i rest ih => simp only [List.flatMap_cons, List.flatMap_append, ih]

theorem flatMap_chunksQ (edges : List (ℕ × ℕ)) :
    (chunksQ edges).flatMap (fun c => c.1 ++ [c.2]) =
      (List.range edges.length).flatMap fun j =>
        [symEdge j, symEdge j, symEdge j, symHash (edges.length + 1) 0 j 5] := by
  unfold chunksQ
  induction List.range edges.length with
  | nil => rfl
  | cons j rest ih => simp [ih]

theorem flatMap_chunksR (n : ℕ) (edges : List (ℕ × ℕ)) :
    (chunksR n edges).flatMap (fun c => c.1 ++ [c.2]) =
      (List.range n).flatMap fun i => blockRBody edges i ++ [symHash (edges.length + 1) i 0 6] := by
  unfold chunksR
  induction List.range n with
  | nil => rfl
  | cons i rest ih => simp [ih]

theorem flatMap_chunksS (edges : List (ℕ × ℕ)) :
    (chunksS edges).flatMap (fun c => c.1 ++ [c.2]) =
      (List.range edges.length).flatMap fun j =>
        [symDollar, symEdge j, symEdge j, symEdge j, symHash (edges.length + 1) 0 j 7] := by
  unfold chunksS
  induction List.range edges.length with
  | nil => rfl
  | cons j rest ih => simp [ih]

theorem reductionWord_eq_append_parts (NG : NormGraph) :
    reductionWord NG =
      ((chunksP NG.numVerts NG.edges).flatMap fun c => c.1 ++ [c.2]) ++
      ((chunksQ NG.edges).flatMap fun c => c.1 ++ [c.2]) ++
      ((chunksR NG.numVerts NG.edges).flatMap fun c => c.1 ++ [c.2]) ++
      ((chunksS NG.edges).flatMap fun c => c.1 ++ [c.2]) := by
  simp only [reductionWord, reductionWordRaw, reductionChunks, List.flatMap_append]

theorem reductionChunks_split_P_H0 {n k : ℕ} {edges : List (ℕ × ℕ)} (hk : k < n) :
    let B := edges.length + 1
    ∃ post, reductionChunks n edges =
      ((List.range k).flatMap fun i => chunksPFor edges i) ++
        ([symVertex k, symVertex k, symVertex k], symHash B k 0 0) :: post :=
  ⟨_, by
    rw [reductionChunks, chunksP_split_at n k edges hk]
    simp only [chunksPFor, List.append_assoc, List.cons_append]
    rfl⟩

theorem reductionChunks_split_P_H1 {n k : ℕ} {edges : List (ℕ × ℕ)} (hk : k < n) :
    let B := edges.length + 1
    ∃ post, reductionChunks n edges =
      (((List.range k).flatMap fun i => chunksPFor edges i) ++
        [([symVertex k, symVertex k, symVertex k], symHash B k 0 0)]) ++
        ([symVertex k, symVertex k, symDollar], symHash B k 0 1) :: post :=
  ⟨_, by
    rw [reductionChunks, chunksP_split_at n k edges hk]
    simp only [chunksPFor, List.append_assoc, List.cons_append, List.nil_append]
    rfl⟩

theorem reductionChunks_split_P_H2 {n k : ℕ} {edges : List (ℕ × ℕ)} (hk : k < n) :
    let B := edges.length + 1
    ∃ post, reductionChunks n edges =
      (((List.range k).flatMap fun i => chunksPFor edges i) ++
        [([symVertex k, symVertex k, symVertex k], symHash B k 0 0),
          ([symVertex k, symVertex k, symDollar], symHash B k 0 1)]) ++
        ([symVertex k, symDollar, symDollar], symHash B k 0 2) :: post :=
  ⟨_, by
    rw [reductionChunks, chunksP_split_at n k edges hk]
    simp only [chunksPFor, List.append_assoc, List.cons_append, List.nil_append]
    rfl⟩

theorem reductionChunks_split_P_X {n k m : ℕ} {edges : List (ℕ × ℕ)} (hk : k < n)
    (hm : m < (incEdgeIndices edges k).length) :
    let B := edges.length + 1
    let incK := incEdgeIndices edges k
    let j := incK[m]'hm
    ∃ post, reductionChunks n edges =
      (((List.range k).flatMap fun i => chunksPFor edges i) ++
        [([symVertex k, symVertex k, symVertex k], symHash B k 0 0),
          ([symVertex k, symVertex k, symDollar], symHash B k 0 1),
          ([symVertex k, symDollar, symDollar], symHash B k 0 2)] ++
        ((incK.take m).map fun j' => ([symVertex k, symDollar, symEdge j'], symHash B k j' 3))) ++
        ([symVertex k, symDollar, symEdge j], symHash B k j 3) :: post :=
  ⟨_, by
    set B := edges.length + 1
    set incK := incEdgeIndices edges k
    set j := incK[m]'hm
    rw [reductionChunks, chunksP_split_at n k edges hk]
    have hinc_split : incK = incK.take m ++ j :: incK.drop (m + 1) := by
      rw [← List.drop_eq_getElem_cons hm, List.take_append_drop]
    simp only [chunksPFor, List.append_assoc, List.cons_append, List.nil_append]
    conv_lhs =>
      rw [show List.map (fun j' => ([symVertex k, symDollar, symEdge j'],
          symHash (edges.length + 1) k j' 3)) (incEdgeIndices edges k) =
        (incK.take m ++ j :: incK.drop (m + 1)).map
          (fun j' => ([symVertex k, symDollar, symEdge j'], symHash B k j' 3)) by
        rw [← hinc_split]]
    simp only [B, List.map_append, List.map_cons, List.append_assoc, List.cons_append]
    rfl⟩

theorem reductionChunks_split_P_Y {n k m : ℕ} {edges : List (ℕ × ℕ)} (hk : k < n)
    (hm : m < (incEdgeIndices edges k).length) :
    let B := edges.length + 1
    let incK := incEdgeIndices edges k
    let j := incK[m]'hm
    ∃ post, reductionChunks n edges =
      (((List.range k).flatMap fun i => chunksPFor edges i) ++
        [([symVertex k, symVertex k, symVertex k], symHash B k 0 0),
          ([symVertex k, symVertex k, symDollar], symHash B k 0 1),
          ([symVertex k, symDollar, symDollar], symHash B k 0 2)] ++
        (incK.map fun j' => ([symVertex k, symDollar, symEdge j'], symHash B k j' 3)) ++
        ((incK.take m).map fun j' =>
          ([symEdge j', symEdge j', symVertex k], symHash B k j' 4))) ++
        ([symEdge j, symEdge j, symVertex k], symHash B k j 4) :: post :=
  ⟨_, by
    set B := edges.length + 1
    set incK := incEdgeIndices edges k
    set j := incK[m]'hm
    rw [reductionChunks, chunksP_split_at n k edges hk]
    have hinc_split : incK = incK.take m ++ j :: incK.drop (m + 1) := by
      rw [← List.drop_eq_getElem_cons hm, List.take_append_drop]
    simp only [chunksPFor, List.append_assoc, List.cons_append, List.nil_append]
    conv_lhs =>
      rw [show List.map (fun j' => ([symEdge j', symEdge j', symVertex k],
          symHash (edges.length + 1) k j' 4)) (incEdgeIndices edges k) =
        (incK.take m ++ j :: incK.drop (m + 1)).map
          (fun j' => ([symEdge j', symEdge j', symVertex k], symHash B k j' 4)) by
        rw [← hinc_split]]
    simp only [B, List.map_append, List.map_cons, List.append_assoc, List.cons_append]
    rfl⟩

theorem reductionChunks_split_Q {n m : ℕ} {edges : List (ℕ × ℕ)} (hm : m < edges.length) :
    let B := edges.length + 1
    ∃ post, reductionChunks n edges =
      (chunksP n edges ++
        ((List.range m).map fun j => ([symEdge j, symEdge j, symEdge j], symHash B 0 j 5))) ++
        ([symEdge m, symEdge m, symEdge m], symHash B 0 m 5) :: post :=
  ⟨_, by
    rw [reductionChunks]
    have hr : List.range edges.length =
        List.range m ++ m :: (List.range (edges.length - (m + 1))).map (fun r => m + 1 + r) := by
      have h1' : List.range edges.length =
          List.range (m + 1) ++ (List.range (edges.length - (m + 1))).map (fun r => m + 1 + r) := by
        conv_lhs => rw [← Nat.add_sub_of_le hm, List.range_add]
      rw [h1', List.range_succ, List.append_assoc]; rfl
    simp only [chunksQ, hr, List.map_append, List.map_cons, List.append_assoc, List.cons_append]
    rfl⟩

theorem reductionChunks_split_R {n k : ℕ} {edges : List (ℕ × ℕ)} (hk : k < n) :
    let B := edges.length + 1
    ∃ post, reductionChunks n edges =
      ((chunksP n edges ++ chunksQ edges) ++
        ((List.range k).map fun i => (blockRBody edges i, symHash B i 0 6))) ++
        (blockRBody edges k, symHash B k 0 6) :: post :=
  ⟨_, by
    rw [reductionChunks]
    have hr : List.range n =
        List.range k ++ k :: (List.range (n - (k + 1))).map (fun r => k + 1 + r) := by
      have h1' : List.range n =
          List.range (k + 1) ++ (List.range (n - (k + 1))).map (fun r => k + 1 + r) := by
        conv_lhs => rw [← Nat.add_sub_of_le hk, List.range_add]
      rw [h1', List.range_succ, List.append_assoc]; rfl
    simp only [chunksR, hr, List.map_append, List.map_cons, List.append_assoc, List.cons_append]
    rfl⟩

theorem reductionChunks_split_S {n m : ℕ} {edges : List (ℕ × ℕ)} (hm : m < edges.length) :
    let B := edges.length + 1
    ∃ post, reductionChunks n edges =
      ((chunksP n edges ++ chunksQ edges ++ chunksR n edges) ++
        ((List.range m).map fun j =>
          ([symDollar, symEdge j, symEdge j, symEdge j], symHash B 0 j 7))) ++
        ([symDollar, symEdge m, symEdge m, symEdge m], symHash B 0 m 7) :: post :=
  ⟨_, by
    rw [reductionChunks]
    have hr : List.range edges.length =
        List.range m ++ m :: (List.range (edges.length - (m + 1))).map (fun r => m + 1 + r) := by
      have h1' : List.range edges.length =
          List.range (m + 1) ++ (List.range (edges.length - (m + 1))).map (fun r => m + 1 + r) := by
        conv_lhs => rw [← Nat.add_sub_of_le hm, List.range_add]
      rw [h1', List.range_succ, List.append_assoc]; rfl
    simp only [chunksS, hr, List.map_append, List.map_cons, List.append_assoc]
    rfl⟩

end Papers.arxiv_2302_02586
