module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Todd Bichoupan,
"Minimal Posets with Prescribed Maximal Chain Cardinalities",
arXiv:2305.17541 (v1), https://arxiv.org/abs/2305.17541.
Original paper copyright (c) 2023 Todd Bichoupan, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized
in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import PaperLib.Combinatorics.Digraph.WalkCounting
public import Papers.arxiv_2305_17541.CoveringDigraph

/-!
# Counting Chains and Maximal Chains via Covering Adjacency Matrices

This module formalizes Section 2 (Counting Chains with Matrices) of Todd Bichoupan,
*"Minimal Posets with Prescribed Maximal Chain Cardinalities"* (`arXiv:2305.17541v1`):

1. **Covering adjacency matrix and extremal element sets**:
   the `(0, 1)`-adjacency matrix `coveringAdjMatrix P R` of `coveringDigraph P` and the finite sets
   `minimalElements P` and `maximalElements P`.
2. **Walk-to-chain bijection and matrix-power entry formulas**:
   the canonical equivalence `coveringWalkEquivChain` between length-`k` directed walks in
   `coveringDigraph P` from `x` to `y` and covering chains of cardinality `k + 1` with minimum `x`
   and maximum `y` (`coveringChainsBetween P k x y`), together with the entry formulas
   `coveringAdjMatrix_pow_apply_eq_card_coveringChainsBetween` and
   `coveringAdjMatrix_pow_apply_eq_ncard`, and the `Fin 3` sharpness witness
   `fin_three_coveringAdjMatrix_pow_one_zero_two`.
3. **Maximal-chain multiplicity sum and nilpotency**:
   summing `((coveringAdjMatrix P ℕ) ^ k) x y` over minimal `x` and maximal `y` yields the exact
   multiplicity of `k + 1` in `maxChainCardMultiset P`
   (`sum_minimalElements_maximalElements_coveringAdjMatrix_pow`,
   `count_maxChainCardMultiset_eq_sum_coveringAdjMatrix_pow`), and `(coveringAdjMatrix P R) ^ k = 0`
   whenever `Fintype.card P ≤ k` (`coveringAdjMatrix_pow_eq_zero_of_card_le`).

## Main declarations

- `Papers.«arxiv-2305.17541».coveringAdjMatrix`,
  `Papers.«arxiv-2305.17541».minimalElements`,
  `Papers.«arxiv-2305.17541».maximalElements`,
  `Papers.«arxiv-2305.17541».coveringChainsBetween`,
  `Papers.«arxiv-2305.17541».coveringWalkEquivChain`
- `Papers.«arxiv-2305.17541».coveringAdjMatrix_pow_apply_eq_card_coveringChainsBetween`,
  `Papers.«arxiv-2305.17541».coveringAdjMatrix_pow_apply_eq_ncard`,
  `Papers.«arxiv-2305.17541».fin_three_coveringAdjMatrix_pow_one_zero_two`
- `Papers.«arxiv-2305.17541».sum_minimalElements_maximalElements_coveringAdjMatrix_pow`,
  `Papers.«arxiv-2305.17541».count_maxChainCardMultiset_eq_sum_coveringAdjMatrix_pow`,
  `Papers.«arxiv-2305.17541».coveringAdjMatrix_pow_eq_zero_of_card_le`

## Source correspondence

- `arXiv:2305.17541v1`, Section 2 (Counting Chains with Matrices):
  - Covering adjacency matrix and chain-counting entry formula: `coveringAdjMatrix`,
    `coveringAdjMatrix_pow_apply_eq_card_coveringChainsBetween`,
    `coveringAdjMatrix_pow_apply_eq_ncard`.
  - Counting maximal chains of cardinality `k + 1` by summing `(A ^ k)_{i j}` over minimal `p_i`
    and maximal `p_j`: `sum_minimalElements_maximalElements_coveringAdjMatrix_pow`,
    `count_maxChainCardMultiset_eq_sum_coveringAdjMatrix_pow`.
  - Vanishing of `A ^ k` for `k ≥ |P|`: `coveringAdjMatrix_pow_eq_zero_of_card_le`.

## Formalization notes

- In Section 2, entry `(i, j)` of `A ^ k` is identified with the number of chains
  `C` having minimum `p_i`, maximum `p_j`, and `|C| = k + 1`. For general (non-saturated) chains
  this fails when intermediate elements are skipped: on `Fin 3`, `{0, 2}` is a chain of cardinality
  `2` with minimum `0` and maximum `2`, yet `(A ^ 1)_{0, 2} = 0`
  (`fin_three_coveringAdjMatrix_pow_one_zero_two`). The entry formula holds verbatim for covering
  (saturated) chains (`coveringAdjMatrix_pow_apply_eq_card_coveringChainsBetween`,
  `coveringAdjMatrix_pow_apply_eq_ncard`), and the maximal-chain multiplicity sum
  (`sum_minimalElements_maximalElements_coveringAdjMatrix_pow`) holds unconditionally.
-/

public section

open Finset Function Relation
open scoped Matrix

namespace Papers.arxiv_2305_17541

section CoveringAdjMatrix

/-- The `(0, 1)`-adjacency matrix associated with the covering relation `⋖` on `P`, with entries in
`R`. -/
@[nolint defsWithUnderscore]
noncomputable def coveringAdjMatrix (P : Type*) [Preorder P] (R : Type*) [Zero R] [One R] :
    Matrix P P R :=
  (coveringDigraph P).adjMatrix R

/-- Definitional unfolding of `coveringAdjMatrix` in terms of `coveringDigraph`. -/
lemma coveringAdjMatrix_def (P : Type*) [Preorder P] (R : Type*) [Zero R] [One R] :
    coveringAdjMatrix P R = (coveringDigraph P).adjMatrix R := by
  rfl

@[simp]
theorem coveringAdjMatrix_apply (P : Type*) [Preorder P] (R : Type*) [Zero R] [One R]
    [DecidableRel ((· ⋖ ·) : P → P → Prop)] (x y : P) :
    coveringAdjMatrix P R x y = if x ⋖ y then 1 else 0 := by
  let _ : DecidableRel (coveringDigraph P).Adj := ‹DecidableRel (· ⋖ ·)›
  rw [coveringAdjMatrix_def]
  exact (coveringDigraph P).adjMatrix_apply R x y

/-- Entry `(x, y)` of `coveringAdjMatrix P R` equals `1` when `x ⋖ y`. -/
theorem coveringAdjMatrix_apply_of_covBy {P : Type*} [Preorder P] (R : Type*) [Zero R] [One R]
    {x y : P} (h : x ⋖ y) : coveringAdjMatrix P R x y = 1 := by
  rw [coveringAdjMatrix_def]
  exact (coveringDigraph P).adjMatrix_apply_of_adj h

/-- Entry `(x, y)` of `coveringAdjMatrix P R` equals `0` when `¬ x ⋖ y`. -/
theorem coveringAdjMatrix_apply_of_not_covBy {P : Type*} [Preorder P] (R : Type*) [Zero R] [One R]
    {x y : P} (h : ¬ x ⋖ y) : coveringAdjMatrix P R x y = 0 := by
  rw [coveringAdjMatrix_def]
  exact (coveringDigraph P).adjMatrix_apply_of_not_adj h

/-- The finite set of minimal elements of a finite type `P` equipped with `≤`. -/
@[nolint defsWithUnderscore]
noncomputable def minimalElements (P : Type*) [LE P] [Fintype P] : Finset P :=
  @Finset.filter P (Minimal ⊤) (Classical.decPred _) Finset.univ

/-- Definitional unfolding of `minimalElements`. -/
lemma minimalElements_def (P : Type*) [LE P] [Fintype P] :
    minimalElements P = @Finset.filter P (Minimal ⊤) (Classical.decPred _) Finset.univ := by
  rfl

@[simp, grind =]
theorem mem_minimalElements_iff {P : Type*} [LE P] [Fintype P] {x : P} :
    x ∈ minimalElements P ↔ Minimal ⊤ x := by
  classical
  simp [minimalElements_def]

/-- The finite set of maximal elements of a finite type `P` equipped with `≤`. -/
@[nolint defsWithUnderscore]
noncomputable def maximalElements (P : Type*) [LE P] [Fintype P] : Finset P :=
  @Finset.filter P (Maximal ⊤) (Classical.decPred _) Finset.univ

/-- Definitional unfolding of `maximalElements`. -/
lemma maximalElements_def (P : Type*) [LE P] [Fintype P] :
    maximalElements P = @Finset.filter P (Maximal ⊤) (Classical.decPred _) Finset.univ := by
  rfl

@[simp, grind =]
theorem mem_maximalElements_iff {P : Type*} [LE P] [Fintype P] {x : P} :
    x ∈ maximalElements P ↔ Maximal ⊤ x := by
  classical
  simp [maximalElements_def]

/-- The finite set of covering chains `C : Finset P` of cardinality `k + 1` with minimum `x` and
maximum `y`. -/
@[nolint defsWithUnderscore]
noncomputable def coveringChainsBetween (P : Type*) [Preorder P] [Fintype P] (k : ℕ) (x y : P) :
    Finset (Finset P) :=
  @Finset.filter (Finset P)
    (fun C : Finset P ↦
      IsCoveringChainSet P (C : Set P) ∧ IsLeast (C : Set P) x ∧
        IsGreatest (C : Set P) y ∧ C.card = k + 1)
    (Classical.decPred _) Finset.univ

/-- Definitional unfolding of `coveringChainsBetween`. -/
lemma coveringChainsBetween_def (P : Type*) [Preorder P] [Fintype P] (k : ℕ) (x y : P) :
    coveringChainsBetween P k x y =
      @Finset.filter (Finset P)
        (fun C : Finset P ↦
          IsCoveringChainSet P (C : Set P) ∧ IsLeast (C : Set P) x ∧
            IsGreatest (C : Set P) y ∧ C.card = k + 1)
        (Classical.decPred _) Finset.univ := by
  rfl

@[simp, grind =]
theorem mem_coveringChainsBetween_iff {P : Type*} [Preorder P] [Fintype P] {k : ℕ} {x y : P}
    {C : Finset P} :
    C ∈ coveringChainsBetween P k x y ↔
      IsCoveringChainSet P (C : Set P) ∧ IsLeast (C : Set P) x ∧
        IsGreatest (C : Set P) y ∧ C.card = k + 1 := by
  classical
  simp [coveringChainsBetween_def]

/-- Extract the covering sequence `Fin (k + 1) → P` of a length-`k` directed walk in
`coveringDigraph P`. -/
private def walkVertexSeq {P : Type*} [Preorder P] {x y : P} {k : ℕ}
    (p : TauCeti.ArrowWalk (coveringDigraph P).AdjHom x y) (hp : p.length = k) :
    Fin (k + 1) → P :=
  fun i ↦
    p.vertices.get
      (i.cast ((@Quiver.Path.vertices_length P ⟨(coveringDigraph P).AdjHom⟩ x y p).trans
        (congrArg (· + 1) hp)).symm)

private lemma walkVertexSeq_covBy {P : Type*} [Preorder P] {x y : P} {k : ℕ}
    (p : TauCeti.ArrowWalk (coveringDigraph P).AdjHom x y) (hp : p.length = k) (i : Fin k) :
    walkVertexSeq p hp i.castSucc ⋖ walkVertexSeq p hp i.succ := by
  have hlen : p.vertices.length = k + 1 :=
    (@Quiver.Path.vertices_length P ⟨(coveringDigraph P).AdjHom⟩ x y p).trans
      (congrArg (· + 1) hp)
  have hch := List.isChain_iff_getElem.mp ((coveringDigraph P).isChain_vertices p)
  simp only [walkVertexSeq, List.get_eq_getElem, Fin.val_cast, Fin.val_castSucc, Fin.val_succ]
  exact hch i.1 (by omega)

private lemma walkVertexSeq_zero {P : Type*} [Preorder P] {x y : P} {k : ℕ}
    (p : TauCeti.ArrowWalk (coveringDigraph P).AdjHom x y) (hp : p.length = k) :
    walkVertexSeq p hp 0 = x := by
  have hhead : p.vertices.head? = some x :=
    @Quiver.Path.vertices_head? P ⟨(coveringDigraph P).AdjHom⟩ x y p
  have hlen : p.vertices.length = k + 1 :=
    (@Quiver.Path.vertices_length P ⟨(coveringDigraph P).AdjHom⟩ x y p).trans
      (congrArg (· + 1) hp)
  have hne : p.vertices ≠ [] := by intro h; simp [h] at hlen
  rw [List.head?_eq_some_head hne, Option.some.injEq, List.head_eq_getElem] at hhead
  simp only [walkVertexSeq, List.get_eq_getElem, Fin.val_cast, Fin.val_zero, hhead]

private lemma walkVertexSeq_last {P : Type*} [Preorder P] {x y : P} {k : ℕ}
    (p : TauCeti.ArrowWalk (coveringDigraph P).AdjHom x y) (hp : p.length = k) :
    walkVertexSeq p hp (Fin.last k) = y := by
  have hlast : p.vertices.getLast? = some y := p.vertices_getLast?
  have hlen : p.vertices.length = k + 1 :=
    (@Quiver.Path.vertices_length P ⟨(coveringDigraph P).AdjHom⟩ x y p).trans
      (congrArg (· + 1) hp)
  have hne : p.vertices ≠ [] := by intro h; simp [h] at hlen
  rw [List.getLast?_eq_some_getLast hne, Option.some.injEq, List.getLast_eq_getElem hne] at hlast
  have hget : p.vertices[p.vertices.length - 1] =
      p.vertices.get ⟨p.vertices.length - 1, Nat.sub_lt (by omega) Nat.one_pos⟩ :=
    rfl
  rw [hget] at hlast
  refine (congrArg p.vertices.get (Fin.ext ?_)).trans hlast
  simp only [Fin.val_cast, Fin.val_last]
  omega

private lemma range_walkVertexSeq {P : Type*} [Preorder P] {x y : P} {k : ℕ}
    (p : TauCeti.ArrowWalk (coveringDigraph P).AdjHom x y) (hp : p.length = k) :
    Set.range (walkVertexSeq p hp) = {z : P | z ∈ p.vertices} := by
  have hlen : p.vertices.length = k + 1 :=
    (@Quiver.Path.vertices_length P ⟨(coveringDigraph P).AdjHom⟩ x y p).trans
      (congrArg (· + 1) hp)
  ext z
  simp only [Set.mem_range, Set.mem_ofPred_eq, List.mem_iff_get, walkVertexSeq]
  exact ⟨by rintro ⟨i, rfl⟩; exact ⟨i.cast hlen.symm, rfl⟩,
    by rintro ⟨j, rfl⟩; exact ⟨j.cast hlen, congrArg p.vertices.get (Fin.ext rfl)⟩⟩

/-- Any finite subset `C : Finset P` whose elements are the vertices of a length-`k` directed walk
from `x` to `y` in `coveringDigraph P` belongs to `coveringChainsBetween P k x y`. -/
theorem mem_coveringChainsBetween_of_coe_eq_vertices {P : Type*} [PartialOrder P] [Fintype P]
    {k : ℕ} {x y : P} (p : {p : TauCeti.ArrowWalk (coveringDigraph P).AdjHom x y // p.length = k})
    (C : Finset P) (hC : (C : Set P) = {z : P | z ∈ p.1.vertices}) :
    C ∈ coveringChainsBetween P k x y := by
  let a := walkVertexSeq p.1 p.2
  have ha : ∀ i : Fin k, a i.castSucc ⋖ a i.succ := walkVertexSeq_covBy p.1 p.2
  have hrange : Set.range a = (C : Set P) := (range_walkVertexSeq p.1 p.2).trans hC.symm
  have ha0_mem : a 0 ∈ C := Finset.mem_coe.mp (hrange ▸ ⟨0, rfl⟩)
  have hCne : C.Nonempty := ⟨a 0, ha0_mem⟩
  refine mem_coveringChainsBetween_iff.mpr
    ⟨(isCoveringChainSet_iff_exists_covBy_seq hCne).mpr ⟨k, a, hrange, ha⟩,
      walkVertexSeq_zero p.1 p.2 ▸ hrange ▸ isLeast_range_of_covBy_seq ha,
      walkVertexSeq_last p.1 p.2 ▸ hrange ▸ isGreatest_range_of_covBy_seq ha,
      card_eq_of_range_covBy_seq hrange ha⟩

/-- Sending each length-`k` directed walk from `x` to `y` in `coveringDigraph P` to its vertex
finset defines a bijection onto `coveringChainsBetween P k x y`. -/
theorem bijective_coveringWalkToChain {P : Type*} [PartialOrder P] [Fintype P] (k : ℕ)
    (x y : P)
    (f : {p : TauCeti.ArrowWalk (coveringDigraph P).AdjHom x y // p.length = k} →
      coveringChainsBetween P k x y)
    (hf : ∀ p, ((f p : Finset P) : Set P) = {z : P | z ∈ p.1.vertices}) :
    Bijective f := by
  refine ⟨fun p q hpq ↦ ?_, fun ⟨C, hCmem⟩ ↦ ?_⟩
  · have hC_eq : ((f p : Finset P) : Set P) = ((f q : Finset P) : Set P) :=
      congrArg (fun s : coveringChainsBetween P k x y ↦ (s.1 : Set P)) hpq
    have hrange_eq : Set.range (walkVertexSeq p.1 p.2) = Set.range (walkVertexSeq q.1 q.2) := by
      rw [range_walkVertexSeq, range_walkVertexSeq, ← hf p, ← hf q, hC_eq]
    let ep : Fin (k + 1) ↪o P :=
      OrderEmbedding.ofStrictMono (walkVertexSeq p.1 p.2)
        (strictMono_of_covBy_seq (walkVertexSeq_covBy p.1 p.2))
    let eq : Fin (k + 1) ↪o P :=
      OrderEmbedding.ofStrictMono (walkVertexSeq q.1 q.2)
        (strictMono_of_covBy_seq (walkVertexSeq_covBy q.1 q.2))
    have hepq : ep = eq := OrderEmbedding.range_eq_iff.mp hrange_eq
    have hlen_p : p.1.vertices.length = k + 1 :=
      (@Quiver.Path.vertices_length P ⟨(coveringDigraph P).AdjHom⟩ x y p.1).trans
        (congrArg (· + 1) p.2)
    have hlen_q : q.1.vertices.length = k + 1 :=
      (@Quiver.Path.vertices_length P ⟨(coveringDigraph P).AdjHom⟩ x y q.1).trans
        (congrArg (· + 1) q.2)
    apply Subtype.ext
    apply TauCeti.ArrowWalk.vertices_injective
    refine List.ext_getElem (hlen_p.trans hlen_q.symm) fun i hi₁ _ ↦ ?_
    have hi_eq := DFunLike.congr_fun hepq ⟨i, hlen_p ▸ hi₁⟩
    change walkVertexSeq p.1 p.2 ⟨i, hlen_p ▸ hi₁⟩ = walkVertexSeq q.1 q.2 ⟨i, hlen_p ▸ hi₁⟩
      at hi_eq
    simpa only [walkVertexSeq, List.get_eq_getElem, Fin.val_cast] using hi_eq
  · obtain ⟨hcov, hleast, hgreat, hcard⟩ := mem_coveringChainsBetween_iff.mp hCmem
    have hCne : C.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨n, a, hrange, ha⟩ := (isCoveringChainSet_iff_exists_covBy_seq hCne).mp hcov
    have hk : k = n := by
      have hc := card_eq_of_range_covBy_seq hrange ha
      omega
    subst hk
    have ha0 : a 0 = x := IsLeast.unique (hrange ▸ isLeast_range_of_covBy_seq ha) hleast
    have halast : a (Fin.last k) = y :=
      IsGreatest.unique (hrange ▸ isGreatest_range_of_covBy_seq ha) hgreat
    let l : List P := List.ofFn a
    have hl_len : l.length = k + 1 := List.length_ofFn
    have hne_l : l ≠ [] := List.ne_nil_of_length_pos (by omega)
    have hl_chain : l.IsChain (coveringDigraph P).Adj := by
      refine List.isChain_iff_getElem.mpr fun i hi ↦ ?_
      simp only [l, List.getElem_ofFn]
      exact ha ⟨i, by omega⟩
    have hl_head : l.head? = some x := by
      rw [List.head?_eq_some_head hne_l, Option.some.injEq, List.head_eq_getElem]
      simp [l, ha0]
    have hl_last : l.getLast? = some y := by
      rw [List.getLast?_eq_some_getLast hne_l, Option.some.injEq, List.getLast_eq_getElem hne_l]
      have hl_get : l[l.length - 1] = a (Fin.last k) := by
        simp only [l, List.getElem_ofFn]
        exact congrArg a (Fin.ext (by simp [Fin.last]))
      exact hl_get.trans halast
    let p : TauCeti.ArrowWalk (coveringDigraph P).AdjHom x y :=
      ((coveringDigraph P).arrowWalkEquiv x y).symm ⟨l, hl_chain, hl_head, hl_last⟩
    have hp_verts : p.vertices = l :=
      (coveringDigraph P).vertices_arrowWalkEquiv_symm_apply ⟨l, hl_chain, hl_head, hl_last⟩
    have hp_len : p.length = k := by
      have hvlen : p.vertices.length = p.length + 1 :=
        @Quiver.Path.vertices_length P ⟨(coveringDigraph P).AdjHom⟩ x y p
      rw [hp_verts, hl_len] at hvlen
      omega
    refine ⟨⟨p, hp_len⟩, Subtype.ext (Finset.coe_injective ?_)⟩
    rw [hf ⟨p, hp_len⟩, hp_verts, ← hrange]
    ext z
    simp only [l, Set.mem_ofPred_eq, List.mem_ofFn, Set.mem_range]

/-- Canonical bijection between length-`k` directed walks from `x` to `y` in `coveringDigraph P`
and covering chains of cardinality `k + 1` with minimum `x` and maximum `y`. -/
@[nolint defsWithUnderscore]
noncomputable def coveringWalkEquivChain (P : Type*) [PartialOrder P] [Fintype P] (k : ℕ)
    (x y : P) :
    {p : TauCeti.ArrowWalk (coveringDigraph P).AdjHom x y // p.length = k} ≃
      coveringChainsBetween P k x y := by
  classical
  let f : {p : TauCeti.ArrowWalk (coveringDigraph P).AdjHom x y // p.length = k} →
      coveringChainsBetween P k x y := fun p ↦
    ⟨p.1.vertices.toFinset, mem_coveringChainsBetween_of_coe_eq_vertices p p.1.vertices.toFinset
      (by ext z; simp)⟩
  exact Equiv.ofBijective f (bijective_coveringWalkToChain k x y f fun p ↦ by ext z; simp [f])

/-- Entry `(x, y)` of `(coveringAdjMatrix P ℕ) ^ k` equals the number of covering chains
`C : Finset P` of cardinality `k + 1` with minimum `x` and maximum `y`. -/
theorem coveringAdjMatrix_pow_apply_eq_card_coveringChainsBetween {P : Type*} [PartialOrder P]
    [Fintype P] [DecidableEq P] (k : ℕ) (x y : P) :
    ((coveringAdjMatrix P ℕ) ^ k) x y = #(coveringChainsBetween P k x y) := by
  rw [coveringAdjMatrix_def, (coveringDigraph P).adjMatrix_pow_apply_nat_eq_card k x y,
    ← Fintype.card_coe]
  exact Fintype.card_congr (coveringWalkEquivChain P k x y)

/-- Entry `(x, y)` of `(coveringAdjMatrix P ℕ) ^ k` equals the `Set.ncard` of covering chains
`C : Finset P` with minimum `x`, maximum `y`, and cardinality `k + 1`. -/
theorem coveringAdjMatrix_pow_apply_eq_ncard {P : Type*} [PartialOrder P] [Fintype P]
    [DecidableEq P] (k : ℕ) (x y : P) :
    ((coveringAdjMatrix P ℕ) ^ k) x y =
      {C : Finset P |
        IsCoveringChainSet P (C : Set P) ∧ IsLeast (C : Set P) x ∧
          IsGreatest (C : Set P) y ∧ C.card = k + 1}.ncard := by
  rw [coveringAdjMatrix_pow_apply_eq_card_coveringChainsBetween, ← Set.ncard_coe_finset]
  congr 1
  ext C
  simp

/-- Concrete matrix sharpness witness on `Fin 3`: `((coveringAdjMatrix (Fin 3) ℕ) ^ 1) 0 2 = 0`,
whereas the set of general (not necessarily covering) chains `C : Finset (Fin 3)` of cardinality `2`
with minimum `0` and maximum `2` equals `{{0, 2}}` and has cardinality `1`. -/
theorem fin_three_coveringAdjMatrix_pow_one_zero_two :
    ((coveringAdjMatrix (Fin 3) ℕ) ^ 1) 0 2 = 0 ∧
      {C : Finset (Fin 3) |
        IsChain (· ≤ ·) (C : Set (Fin 3)) ∧ IsLeast (C : Set (Fin 3)) (0 : Fin 3) ∧
          IsGreatest (C : Set (Fin 3)) (2 : Fin 3) ∧ C.card = 2} = {{0, 2}} ∧
      {C : Finset (Fin 3) |
        IsChain (· ≤ ·) (C : Set (Fin 3)) ∧ IsLeast (C : Set (Fin 3)) (0 : Fin 3) ∧
          IsGreatest (C : Set (Fin 3)) (2 : Fin 3) ∧ C.card = 2}.ncard = 1 := by
  have hpow : ((coveringAdjMatrix (Fin 3) ℕ) ^ 1) 0 2 = 0 := by
    rw [pow_one]
    refine coveringAdjMatrix_apply_of_not_covBy ℕ fun h02 ↦ ?_
    exact h02.2 (show (0 : Fin 3) < 1 by decide) (show (1 : Fin 3) < 2 by decide)
  have hset :
      {C : Finset (Fin 3) |
        IsChain (· ≤ ·) (C : Set (Fin 3)) ∧ IsLeast (C : Set (Fin 3)) (0 : Fin 3) ∧
          IsGreatest (C : Set (Fin 3)) (2 : Fin 3) ∧ C.card = 2} = {{0, 2}} := by
    ext C
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    refine ⟨fun ⟨_, hleast, hgreat, hcard⟩ ↦ ?_, ?_⟩
    · have hsub : ({0, 2} : Finset (Fin 3)) ⊆ C := by
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact hleast.1
        · exact hgreat.1
      exact (Finset.eq_of_subset_of_card_le hsub (by rw [hcard]; decide)).symm
    · rintro rfl
      have h02 := fin_three_chain_zero_two_not_covBy_seq.1
      exact ⟨h02.2.1, h02.2.2.1, h02.2.2.2.1, h02.2.2.2.2⟩
  refine ⟨hpow, hset, ?_⟩
  rw [hset, Set.ncard_singleton]

/-- **Maximal-chain matrix counting formula**: for any finite partial order `P` and any `k : ℕ`,
summing `((coveringAdjMatrix P ℕ) ^ k) x y` over all minimal elements `x` of `P` and maximal
elements `y` of `P` yields the exact multiplicity of `k + 1` in `maxChainCardMultiset P`. -/
theorem sum_minimalElements_maximalElements_coveringAdjMatrix_pow {P : Type*} [PartialOrder P]
    [Fintype P] [DecidableEq P] (k : ℕ) :
    ∑ x ∈ minimalElements P, ∑ y ∈ maximalElements P, ((coveringAdjMatrix P ℕ) ^ k) x y =
      Multiset.count (k + 1) (maxChainCardMultiset P) := by
  simp_rw [coveringAdjMatrix_pow_apply_eq_card_coveringChainsBetween]
  rw [← Finset.sum_product', count_maxChainCardMultiset]
  rw [← Finset.card_biUnion]
  · congr 1
    ext C
    simp only [Finset.mem_biUnion, Finset.mem_product, mem_minimalElements_iff,
      mem_maximalElements_iff, mem_coveringChainsBetween_iff, Finset.mem_filter, Prod.exists]
    constructor
    · rintro ⟨x, y, ⟨hxmin, hymax⟩, hcov, hleast, hgreat, hcard⟩
      have hCne : C.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨n, a, hrange, ha⟩ := (isCoveringChainSet_iff_exists_covBy_seq hCne).mp hcov
      have ha0 : a 0 = x := IsLeast.unique (hrange ▸ isLeast_range_of_covBy_seq ha) hleast
      have halast : a (Fin.last n) = y :=
        IsGreatest.unique (hrange ▸ isGreatest_range_of_covBy_seq ha) hgreat
      exact ⟨(mem_maximalChains_iff_exists_covBy_seq hCne).mpr
        ⟨n, a, hrange, ha, ha0 ▸ hxmin, halast ▸ hymax⟩, hcard⟩
    · rintro ⟨hCmax, hcard⟩
      have hCne : C.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨n, a, hrange, ha, hmin, hmax⟩ :=
        (mem_maximalChains_iff_exists_covBy_seq hCne).mp hCmax
      exact ⟨a 0, a (Fin.last n), ⟨hmin, hmax⟩,
        (isCoveringChainSet_iff_exists_covBy_seq hCne).mpr ⟨n, a, hrange, ha⟩,
        hrange ▸ isLeast_range_of_covBy_seq ha,
        hrange ▸ isGreatest_range_of_covBy_seq ha, hcard⟩
  · rintro ⟨x₁, y₁⟩ _ ⟨x₂, y₂⟩ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro C h₁ h₂
    obtain ⟨-, hleast₁, hgreat₁, -⟩ := mem_coveringChainsBetween_iff.mp h₁
    obtain ⟨-, hleast₂, hgreat₂, -⟩ := mem_coveringChainsBetween_iff.mp h₂
    exact hne (Prod.ext (IsLeast.unique hleast₁ hleast₂) (IsGreatest.unique hgreat₁ hgreat₂))

/-- On a nonempty finite partial order `P`, the multiplicity of any `m : ℕ` in
`maxChainCardMultiset P` is completely determined by powers of `coveringAdjMatrix P ℕ`. -/
theorem count_maxChainCardMultiset_eq_sum_coveringAdjMatrix_pow {P : Type*} [PartialOrder P]
    [Fintype P] [DecidableEq P] [Nonempty P] (m : ℕ) :
    Multiset.count m (maxChainCardMultiset P) =
      if m = 0 then 0
      else ∑ x ∈ minimalElements P, ∑ y ∈ maximalElements P,
        ((coveringAdjMatrix P ℕ) ^ (m - 1)) x y := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp only [↓reduceIte, Multiset.count_eq_zero]
    intro h0
    exact Nat.lt_irrefl 0 (pos_of_mem_maxChainCardMultiset h0)
  · simp only [hm, ↓reduceIte]
    have hm1 : m - 1 + 1 = m := Nat.sub_add_cancel (Nat.pos_of_ne_zero hm)
    rw [sum_minimalElements_maximalElements_coveringAdjMatrix_pow (m - 1), hm1]

/-- **Nilpotency of the covering adjacency matrix**: for any finite preorder `P`, any semiring `R`,
and any `k : ℕ` with `Fintype.card P ≤ k`, `(coveringAdjMatrix P R) ^ k = 0`. -/
theorem coveringAdjMatrix_pow_eq_zero_of_card_le {P : Type*} [Preorder P] [Fintype P]
    [DecidableEq P] (R : Type*) [Semiring R] {k : ℕ} (hk : Fintype.card P ≤ k) :
    (coveringAdjMatrix P R) ^ k = 0 := by
  ext x y
  rw [Matrix.zero_apply, coveringAdjMatrix_def,
    (coveringDigraph P).adjMatrix_pow_apply_eq_card_finsetWalkLength R k x y]
  suffices (coveringDigraph P).finsetWalkLength k x y = ∅ by simp [this]
  ext p
  simp only [Digraph.mem_finsetWalkLength_iff, Finset.notMem_empty, iff_false]
  intro hp
  have hinj : Injective (walkVertexSeq p hp) :=
    (strictMono_of_covBy_seq (walkVertexSeq_covBy p hp)).injective
  have hle : k + 1 ≤ Fintype.card P := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective (walkVertexSeq p hp) hinj
  omega

end CoveringAdjMatrix

end Papers.arxiv_2305_17541
