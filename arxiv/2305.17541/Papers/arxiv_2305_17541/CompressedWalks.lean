module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Todd Bichoupan, "Minimal Posets with
   Prescribed Maximal Chain Cardinalities", arXiv:2305.17541, https://arxiv.org/abs/2305.17541.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_17541.CompressedPolyMatrix

/-!
# Compressed Edge Chains, Walk-to-Chain Reconstruction, and Degree Bounds

This module formalizes the edge-chain reconstruction `walkToChain` and maximal-chain weight bound
from Section 7 (Validation) of Todd Bichoupan, *"Minimal Posets with Prescribed Maximal Chain
Cardinalities"* (`arXiv:2305.17541v1`):

- **Compressed edge chains**: `compressedEdgeChain M u v` associates `{u, v}` to covering pairs
  `u ⋖ v` and `{z ∈ M | u ≤ z ∧ z ≤ v}` otherwise, satisfying the covering-chain, endpoint,
  cardinality, and `P'`-intersection properties in `compressedEdgeChain_spec`.
- **Walk-to-chain reconstruction and degree bounds**: `walkToChain M p` lifts a directed walk `p` in
  `compressedStepDigraph M` to a covering chain of cardinality `walkWeight M p + 1` whose
  `P'`-trace equals `p.vertices` (`walkToChain_spec`), yielding the strict upper bound
  `walkWeight M p < (maxChainCardMultiset P).sup` (`walkWeight_lt_sup_of_mem_maximalChains`) and
  vanishing of `X ^ l` coefficients in `(compressedPolyAdjMatrix M) ^ k` for
  `(maxChainCardMultiset P).sup ≤ l` (`compressedPolyAdjMatrix_pow_apply_coeff_eq_zero_of_sup_le`).

## Main declarations

- `Papers.«arxiv-2305.17541».compressedEdgeChain`,
  `Papers.«arxiv-2305.17541».compressedEdgeChain_def`,
  `Papers.«arxiv-2305.17541».compressedEdgeChain_of_covBy`,
  `Papers.«arxiv-2305.17541».compressedEdgeChain_of_not_covBy`,
  `Papers.«arxiv-2305.17541».compressedEdgeChain_spec`
- `Papers.«arxiv-2305.17541».walkToChain`,
  `Papers.«arxiv-2305.17541».walkToChain_nil`,
  `Papers.«arxiv-2305.17541».walkToChain_cons`,
  `Papers.«arxiv-2305.17541».walkToChain_spec`,
  `Papers.«arxiv-2305.17541».walkWeight_lt_sup_of_mem_maximalChains`,
  `Papers.«arxiv-2305.17541».compressedPolyAdjMatrix_pow_apply_coeff_eq_zero_of_sup_le`

## Source correspondence

- `arXiv:2305.17541v1`, Section 7 (Validation), paragraph 5:
  - Walk-to-chain reconstruction `walkToChain` and weight bound `< m`:
    `compressedEdgeChain`, `walkToChain`, `walkToChain_spec`,
    `walkWeight_lt_sup_of_mem_maximalChains`,
    `compressedPolyAdjMatrix_pow_apply_coeff_eq_zero_of_sup_le`.
-/

public section

open Finset Relation
open scoped Matrix Polynomial

namespace Papers.arxiv_2305_17541

/-! ### Edge Chains, Walk-to-Chain Reconstruction, and Degree Bounds -/

section WalkToChain

/-- The covering chain segment in `P` associated with an arc `(u, v)` of
`compressedStepDigraph M`: `{u, v}` when `u ⋖ v`, and `{z ∈ M | u ≤ z ∧ z ≤ v}` otherwise. -/
@[nolint defsWithUnderscore]
noncomputable def compressedEdgeChain {P : Type*} [PartialOrder P] (M : Finset P)
    (u v : P) : Finset P :=
  let _ := Classical.decEq P
  let _ := Classical.propDecidable
  if u ⋖ v then {u, v} else M.filter fun z ↦ u ≤ z ∧ z ≤ v

/-- Definitional unfolding of `compressedEdgeChain`. -/
lemma compressedEdgeChain_def {P : Type*} [PartialOrder P] (M : Finset P) (u v : P) :
    compressedEdgeChain M u v =
      (let _ := Classical.decEq P
       let _ := Classical.propDecidable
       if u ⋖ v then {u, v} else M.filter fun z ↦ u ≤ z ∧ z ≤ v) := by
  rfl

/-- Evaluation of `compressedEdgeChain` on a covering pair `u ⋖ v`. -/
theorem compressedEdgeChain_of_covBy {P : Type*} [PartialOrder P] (M : Finset P) {u v : P}
    (hcov : u ⋖ v) :
    compressedEdgeChain M u v = (let _ := Classical.decEq P; {u, v}) := by
  let _ := Classical.decEq P
  let _ := Classical.propDecidable
  rw [compressedEdgeChain_def]
  exact ite_eq_left_iff.mpr fun hncov ↦ (hncov hcov).elim

/-- Evaluation of `compressedEdgeChain` when `¬ u ⋖ v`. -/
theorem compressedEdgeChain_of_not_covBy {P : Type*} [PartialOrder P] (M : Finset P) {u v : P}
    (hncov : ¬ u ⋖ v) :
    compressedEdgeChain M u v =
      (let _ := Classical.propDecidable; M.filter fun z ↦ u ≤ z ∧ z ≤ v) := by
  let _ := Classical.decEq P
  let _ := Classical.propDecidable
  rw [compressedEdgeChain_def]
  exact ite_eq_right_iff.mpr fun hcov ↦ (hncov hcov).elim

private lemma isCoveringChainSet_union_of_isGreatest_isLeast {P : Type*} [PartialOrder P]
    {A B : Set P} {w : P} (hA : IsCoveringChainSet P A) (hB : IsCoveringChainSet P B)
    (hwA : IsGreatest A w) (hwB : IsLeast B w) : IsCoveringChainSet P (A ∪ B) := by
  refine ⟨fun x hx y hy hne ↦ ?_, fun x y hxy ↦ ?_⟩
  · rcases hx with hx | hx <;> rcases hy with hy | hy
    · exact hA.isChain hx hy hne
    · exact .inl ((hwA.2 hx).trans (hwB.2 hy))
    · exact .inr ((hwA.2 hy).trans (hwB.2 hx))
    · exact hB.isChain hx hy hne
  · have hwmem : w ∈ A ∪ B := .inl hwA.1
    rcases x.2 with hxA | hxB <;> rcases y.2 with hyA | hyB
    · refine hA.2 ⟨x.1, hxA⟩ ⟨y.1, hyA⟩ ⟨hxy.lt, fun z hxz hzy ↦ ?_⟩
      exact hxy.2 (c := ⟨z.1, .inl z.2⟩) hxz hzy
    · have hxw : x.1 ≤ w := hwA.2 hxA
      have hwy : w ≤ y.1 := hwB.2 hyB
      rcases eq_or_lt_of_le hxw with rfl | hxw'
      · refine hB.2 ⟨x.1, hwB.1⟩ ⟨y.1, hyB⟩ ⟨hxy.lt, fun z hxz hzy ↦ ?_⟩
        exact hxy.2 (c := ⟨z.1, .inr z.2⟩) hxz hzy
      · rcases eq_or_lt_of_le hwy with rfl | hwy'
        · refine hA.2 ⟨x.1, hxA⟩ ⟨y.1, hwA.1⟩ ⟨hxy.lt, fun z hxz hzy ↦ ?_⟩
          exact hxy.2 (c := ⟨z.1, .inl z.2⟩) hxz hzy
        · exact (hxy.2 (c := ⟨w, hwmem⟩) hxw' hwy').elim
    · have hyw : y.1 ≤ w := hwA.2 hyA
      have hwx : w ≤ x.1 := hwB.2 hxB
      exact (not_le_of_gt (show x.1 < y.1 from hxy.lt) (hyw.trans hwx)).elim
    · refine hB.2 ⟨x.1, hxB⟩ ⟨y.1, hyB⟩ ⟨hxy.lt, fun z hxz hzy ↦ ?_⟩
      exact hxy.2 (c := ⟨z.1, .inr z.2⟩) hxz hzy

private lemma isCoveringChainSet_filter_Icc {P : Type*} [PartialOrder P]
    {M : Finset P} (hM : IsCoveringChainSet P (M : Set P)) (u v : P) :
    IsCoveringChainSet P
      ((let _ := Classical.propDecidable; M.filter fun z ↦ u ≤ z ∧ z ≤ v : Finset P) :
        Set P) := by
  let _ := Classical.propDecidable
  refine ⟨fun x hx y hy hne ↦ ?_, fun x y hxy ↦ ?_⟩
  · simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hx hy
    exact hM.isChain hx.1 hy.1 hne
  · have hx' := Finset.mem_filter.mp x.2
    have hy' := Finset.mem_filter.mp y.2
    refine hM.2 ⟨x.1, hx'.1⟩ ⟨y.1, hy'.1⟩ ⟨hxy.lt, fun z hxz hzy ↦ ?_⟩
    have hxz' : x.1 ≤ z.1 := le_of_lt hxz
    have hzy' : z.1 ≤ y.1 := le_of_lt hzy
    have hz_in : z.1 ∈ M.filter (fun z ↦ u ≤ z ∧ z ≤ v) :=
      Finset.mem_filter.mpr ⟨z.2, hx'.2.1.trans hxz', hzy'.trans hy'.2.2⟩
    exact hxy.2 (c := ⟨z.1, hz_in⟩) hxz hzy

/-- Structural specification of `compressedEdgeChain` along any arc `(u, v)` of
`compressedStepDigraph M`: it is a covering chain from `u.1` to `v.1` of cardinality
`compressedEdgeWeight M u.1 v.1 + 1` meeting `P'` only at `{u.1, v.1}`. -/
theorem compressedEdgeChain_spec {P : Type*} [PartialOrder P] [Fintype P]
    {M : Finset P} (hM : M ∈ maximalChains P) {u v : CompressedVertex M}
    (hadj : (compressedStepDigraph M).Adj u v) :
    IsCoveringChainSet P (compressedEdgeChain M u.1 v.1 : Set P) ∧
      IsLeast (compressedEdgeChain M u.1 v.1 : Set P) u.1 ∧
      IsGreatest (compressedEdgeChain M u.1 v.1 : Set P) v.1 ∧
      (compressedEdgeChain M u.1 v.1).card = compressedEdgeWeight M u.1 v.1 + 1 ∧
      (compressedEdgeChain M u.1 v.1 : Set P) ∩
          ((let _ := Classical.decEq P; compressedSpine M ∪ (Finset.univ \ M) : Finset P) :
            Set P) =
        {u.1, v.1} := by
  classical
  have hcovM : IsCoveringChainSet P (M : Set P) :=
    isCoveringChainSet_of_isMaxChain (mem_maximalChains_iff.mp hM)
  by_cases hcov : u.1 ⋖ v.1
  · rw [compressedEdgeChain_of_covBy M hcov, compressedEdgeWeight_of_covBy M hcov]
    have hne : u.1 ≠ v.1 := hcov.ne
    have hset : (({u.1, v.1} : Finset P) : Set P) = {u.1, v.1} := by ext z; simp
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · refine ⟨fun x hx y hy hxy ↦ ?_, fun x y hxy ↦ ?_⟩
      · simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at hx hy
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
        · exact (hxy rfl).elim
        · exact .inl hcov.le
        · exact .inr hcov.le
        · exact (hxy rfl).elim
      · have hx : x.1 = u.1 ∨ x.1 = v.1 := by simpa using x.2
        have hy : y.1 = u.1 ∨ y.1 = v.1 := by simpa using y.2
        have hlt : x.1 < y.1 := hxy.lt
        rcases hx with hx | hx <;> rcases hy with hy | hy
        · rw [hx, hy] at hlt
          exact (lt_irrefl u.1 hlt).elim
        · exact ⟨hlt, fun z hxz hzy ↦ hcov.2 (hx ▸ hxz) (hy ▸ hzy)⟩
        · rw [hx, hy] at hlt
          exact (not_le_of_gt hlt hcov.le).elim
        · rw [hx, hy] at hlt
          exact (lt_irrefl v.1 hlt).elim
    · rw [hset]
      exact ⟨.inl rfl, by rintro z (rfl | rfl); exacts [le_rfl, hcov.le]⟩
    · rw [hset]
      exact ⟨.inr rfl, by rintro z (rfl | rfl); exacts [hcov.le, le_rfl]⟩
    · rw [Finset.card_pair hne]
    · ext z
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_inter_iff, Finset.mem_coe,
        Set.mem_insert_iff, Set.mem_singleton_iff, and_iff_left_iff_imp]
      rintro (rfl | rfl)
      · exact u.2
      · exact v.2
  · obtain ⟨hu_sp, hv_sp, hlt, hconsec⟩ :=
      ((compressedStepDigraph_adj M u v).mp hadj).resolve_left hcov
    have huM : u.1 ∈ M := compressedSpine_subset M hu_sp
    have hvM : v.1 ∈ M := compressedSpine_subset M hv_sp
    rw [compressedEdgeChain_of_not_covBy M hcov,
      compressedEdgeWeight_of_not_covBy M hu_sp hv_sp hlt hcov]
    refine ⟨isCoveringChainSet_filter_Icc hcovM u.1 v.1, ?_, ?_, ?_, ?_⟩
    · refine ⟨by simp [huM, hlt.le], fun z hz ↦ ?_⟩
      simp only [Finset.mem_coe, Finset.mem_filter] at hz
      exact hz.2.1
    · refine ⟨by simp [hvM, hlt.le], fun z hz ↦ ?_⟩
      simp only [Finset.mem_coe, Finset.mem_filter] at hz
      exact hz.2.2
    · let _ := Classical.propDecidable
      have hdecomp :
          M.filter (fun z ↦ u.1 ≤ z ∧ z ≤ v.1) =
            insert u.1 (insert v.1 (M.filter fun z ↦ u.1 < z ∧ z < v.1)) := by
        ext z
        simp only [Finset.mem_filter, Finset.mem_insert]
        constructor
        · rintro ⟨hzM, huz, hzv⟩
          rcases eq_or_lt_of_le huz with rfl | huz'
          · exact .inl rfl
          · rcases eq_or_lt_of_le hzv with rfl | hzv'
            · exact .inr (.inl rfl)
            · exact .inr (.inr ⟨hzM, huz', hzv'⟩)
        · rintro (rfl | rfl | ⟨hzM, huz', hzv'⟩)
          · exact ⟨huM, le_rfl, hlt.le⟩
          · exact ⟨hvM, hlt.le, le_rfl⟩
          · exact ⟨hzM, huz'.le, hzv'.le⟩
      have hu_not : u.1 ∉ insert v.1 (M.filter fun z ↦ u.1 < z ∧ z < v.1) := by
        simp [hlt.ne]
      have hv_not : v.1 ∉ M.filter (fun z ↦ u.1 < z ∧ z < v.1) := by simp
      have hcard_eq :
          (M.filter fun z ↦ u.1 ≤ z ∧ z ≤ v.1).card =
            (M.filter fun z ↦ u.1 < z ∧ z < v.1).card + 2 := by
        rw [hdecomp, Finset.card_insert_of_notMem hu_not, Finset.card_insert_of_notMem hv_not]
      rw [show (let _ := Classical.propDecidable; M.filter fun z ↦ u.1 ≤ z ∧ z ≤ v.1) =
          M.filter (fun z ↦ u.1 ≤ z ∧ z ≤ v.1) from by ext; simp,
        show (let _ := Classical.propDecidable; M.filter fun z ↦ u.1 < z ∧ z < v.1) =
          M.filter (fun z ↦ u.1 < z ∧ z < v.1) from by ext; simp,
        hcard_eq, Nat.add_comm 1 _, Nat.add_assoc]
    · ext z
      simp only [Set.mem_inter_iff, Finset.mem_coe, Finset.mem_filter, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      refine ⟨?_, ?_⟩
      · rintro ⟨⟨hzM, huz, hzv⟩, hzP'⟩
        rcases eq_or_lt_of_le huz with rfl | huz'
        · exact .inl rfl
        rcases eq_or_lt_of_le hzv with rfl | hzv'
        · exact .inr rfl
        exfalso
        have hz_sp : z ∈ compressedSpine M := by
          rcases Finset.mem_union.mp hzP' with hz1 | hz2
          · exact hz1
          · exact ((Finset.mem_sdiff.mp hz2).2 hzM).elim
        exact hconsec z hz_sp ⟨huz', hzv'⟩
      · rintro (rfl | rfl)
        · exact ⟨⟨huM, le_rfl, hlt.le⟩, u.2⟩
        · exact ⟨⟨hvM, hlt.le, le_rfl⟩, v.2⟩

/-- Reconstruction of a covering chain in `P` from a directed walk in
`compressedStepDigraph M`. -/
@[nolint defsWithUnderscore]
noncomputable def walkToChain {P : Type*} [PartialOrder P] [Fintype P] (M : Finset P) :
    {u v : CompressedVertex M} →
      TauCeti.ArrowWalk (compressedStepDigraph M).AdjHom u v → Finset P
  | u, _, .nil _ => {u.1}
  | _, _, .cons (t := w) (x := z) p _ =>
    let _ := Classical.decEq P
    walkToChain M p ∪ compressedEdgeChain M w.1 z.1

@[simp]
theorem walkToChain_nil {P : Type*} [PartialOrder P] [Fintype P] (M : Finset P)
    (u : CompressedVertex M) :
    walkToChain M (TauCeti.ArrowWalk.nil u) = {u.1} := by
  simp [walkToChain]

@[simp]
theorem walkToChain_cons {P : Type*} [PartialOrder P] [Fintype P] (M : Finset P)
    {u w z : CompressedVertex M}
    (p : TauCeti.ArrowWalk (compressedStepDigraph M).AdjHom u w)
    (e : (compressedStepDigraph M).AdjHom w z) :
    walkToChain M (TauCeti.ArrowWalk.cons p e) =
      (let _ := Classical.decEq P; walkToChain M p ∪ compressedEdgeChain M w.1 z.1) := by
  simp [walkToChain]

/-- Structural specification of `walkToChain M p` for any walk `p` from `u` to `v` in
`compressedStepDigraph M`: it is a covering chain with least element `u.1`, greatest element
`v.1`, cardinality `walkWeight M p + 1`, and `P'`-trace equal to the vertex list of `p`. -/
theorem walkToChain_spec {P : Type*} [PartialOrder P] [Fintype P]
    {M : Finset P} (hM : M ∈ maximalChains P) {u v : CompressedVertex M}
    (p : TauCeti.ArrowWalk (compressedStepDigraph M).AdjHom u v) :
    IsCoveringChainSet P (walkToChain M p : Set P) ∧
      IsLeast (walkToChain M p : Set P) u.1 ∧
      IsGreatest (walkToChain M p : Set P) v.1 ∧
      (walkToChain M p).card = walkWeight M p + 1 ∧
      (walkToChain M p : Set P) ∩
          ((let _ := Classical.decEq P; compressedSpine M ∪ (Finset.univ \ M) : Finset P) :
            Set P) =
        {x : P | ∃ w ∈ p.vertices, w.1 = x} := by
  classical
  induction p with
  | nil =>
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · refine ⟨by simp, fun x y hxy ↦ ?_⟩
      have hx : x.1 = u.1 := by simpa [walkToChain_nil] using x.2
      have hy : y.1 = u.1 := by simpa [walkToChain_nil] using y.2
      have hlt : x.1 < y.1 := hxy.lt
      rw [hx, hy] at hlt
      exact (lt_irrefl u.1 hlt).elim
    · simp
    · simp
    · simp
    · ext x
      simp only [walkToChain_nil, Finset.coe_singleton, Set.mem_inter_iff, Set.mem_singleton_iff,
        Finset.mem_coe, Set.mem_ofPred_eq, TauCeti.ArrowWalk.vertices_nil, List.mem_singleton]
      exact ⟨fun ⟨hx, _⟩ ↦ ⟨u, rfl, hx.symm⟩, fun ⟨w, hwu, hwx⟩ ↦ ⟨hwu ▸ hwx.symm, hwx ▸ w.2⟩⟩
  | @cons w z q e ih =>
    obtain ⟨hcov_q, hleast_q, hgreat_q, hcard_q, hinter_q⟩ := ih
    obtain ⟨hcov_e, hleast_e, hgreat_e, hcard_e, hinter_e⟩ := compressedEdgeChain_spec hM e.down
    have hunion_coe :
        ((walkToChain M (TauCeti.ArrowWalk.cons q e) : Finset P) : Set P) =
          (walkToChain M q : Set P) ∪ (compressedEdgeChain M w.1 z.1 : Set P) := by
      rw [walkToChain_cons]
      simp
    have hcov :
        IsCoveringChainSet P (walkToChain M (TauCeti.ArrowWalk.cons q e) : Set P) := by
      rw [hunion_coe]
      exact isCoveringChainSet_union_of_isGreatest_isLeast hcov_q hcov_e hgreat_q hleast_e
    have hleast : IsLeast (walkToChain M (TauCeti.ArrowWalk.cons q e) : Set P) u.1 := by
      rw [hunion_coe]
      refine ⟨.inl hleast_q.1, ?_⟩
      rintro x (hx | hx)
      · exact hleast_q.2 hx
      · exact (hleast_q.2 hgreat_q.1).trans (hleast_e.2 hx)
    have hgreat : IsGreatest (walkToChain M (TauCeti.ArrowWalk.cons q e) : Set P) z.1 := by
      rw [hunion_coe]
      refine ⟨.inr hgreat_e.1, ?_⟩
      rintro x (hx | hx)
      · exact (hgreat_q.2 hx).trans (hgreat_e.2 hleast_e.1)
      · exact hgreat_e.2 hx
    have hinter_cap : walkToChain M q ∩ compressedEdgeChain M w.1 z.1 = {w.1} := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_singleton]
      refine ⟨fun ⟨hxq, hxe⟩ ↦ le_antisymm (hgreat_q.2 hxq) (hleast_e.2 hxe), ?_⟩
      rintro rfl
      exact ⟨hgreat_q.1, hleast_e.1⟩
    have hcard :
        (walkToChain M (TauCeti.ArrowWalk.cons q e)).card =
          walkWeight M (TauCeti.ArrowWalk.cons q e) + 1 := by
      have hsum :=
        Finset.card_union_add_card_inter (walkToChain M q) (compressedEdgeChain M w.1 z.1)
      rw [hinter_cap, Finset.card_singleton, hcard_q, hcard_e] at hsum
      rw [walkToChain_cons, walkWeight_cons]
      dsimp only
      omega
    have hinter :
        (walkToChain M (TauCeti.ArrowWalk.cons q e) : Set P) ∩
            ((let _ := Classical.decEq P; compressedSpine M ∪ (Finset.univ \ M) : Finset P) :
              Set P) =
          {x : P | ∃ y ∈ (TauCeti.ArrowWalk.cons q e).vertices, y.1 = x} := by
      rw [hunion_coe, Set.union_inter_distrib_right, hinter_q, hinter_e]
      ext x
      simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff,
        TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append, List.mem_append,
        List.mem_singleton]
      refine ⟨?_, ?_⟩
      · rintro (⟨y, hy, rfl⟩ | rfl | rfl)
        · exact ⟨y, .inl hy, rfl⟩
        · exact ⟨w, .inl (List.mem_of_getLast?
            (@TauCeti.ArrowWalk.vertices_getLast? _ (compressedStepDigraph M).AdjHom _ _ q)),
            rfl⟩
        · exact ⟨z, .inr rfl, rfl⟩
      · rintro ⟨y, hy | rfl, rfl⟩
        · exact .inl ⟨y, hy, rfl⟩
        · exact .inr (.inr rfl)
    exact ⟨hcov, hleast, hgreat, hcard, hinter⟩

/-- Every directed walk in `compressedStepDigraph M` has weight strictly below
`(maxChainCardMultiset P).sup`. -/
theorem walkWeight_lt_sup_of_mem_maximalChains {P : Type*} [PartialOrder P] [Fintype P]
    {M : Finset P} (hM : M ∈ maximalChains P) {u v : CompressedVertex M}
    (p : TauCeti.ArrowWalk (compressedStepDigraph M).AdjHom u v) :
    walkWeight M p < (maxChainCardMultiset P).sup := by
  obtain ⟨hcov, -, -, hcard, -⟩ := walkToChain_spec hM p
  have hle : (walkToChain M p).card ≤ (maxChainCardMultiset P).sup :=
    card_le_sup_maxChainCardMultiset hcov.isChain
  omega

/-- Whenever `(maxChainCardMultiset P).sup ≤ l`, the `X ^ l` coefficient of every entry of
`(compressedPolyAdjMatrix M) ^ k` is zero. -/
theorem compressedPolyAdjMatrix_pow_apply_coeff_eq_zero_of_sup_le {P : Type*} [PartialOrder P]
    [Fintype P] [DecidableEq P] {M : Finset P} (hM : M ∈ maximalChains P) (k : ℕ)
    {l : ℕ} (hl : (maxChainCardMultiset P).sup ≤ l) (u v : CompressedVertex M) :
    (((compressedPolyAdjMatrix M ^ k) u v).coeff l) = 0 := by
  rw [compressedPolyAdjMatrix_pow_apply_coeff_eq_card]
  simp only [Fintype.card_eq_zero_iff, isEmpty_subtype]
  rintro ⟨p, _⟩ hp
  have hlt := walkWeight_lt_sup_of_mem_maximalChains hM p
  dsimp only at hp
  omega

end WalkToChain

end Papers.arxiv_2305_17541
