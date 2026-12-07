module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Caleb Ju, Serif Yesil, Mengyuan Sun,
   Chandra Chekuri, Edgar Solomonik, "Efficient parallel implementation of the multiplicative
   weight update method for graph-based linear programs", arXiv:2307.03307 (v3),
   https://arxiv.org/abs/2307.03307. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.Density
public import PaperLib.Optimization.LinearProgramming.StrongDuality
public import Papers.arxiv_2307_03307.Defs

import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Finset.Sym

/-!
# Densest Subgraph LP Formulations, Strong Duality, and Implicit Matrix Representations

This module formalizes the densest-subgraph linear programming formulations, strong duality
characterizations, vertex-edge pair constraint matrices, and implicit sparse matrix-vector
product (`SpMV`) identities of `arXiv:2307.03307v3` (Ju, Yesil, Sun, Chekuri, and Solomonik):

1. **Charikar's primal densest-subgraph LP**:
   - Primal feasibility (`IsCharikarDSFeasible`) and optimality (`IsCharikarDSOptimal`).
   - Exactness of the LP relaxation (`sum_le_maximalDensity_of_isCharikarDSFeasible`,
     `exists_isCharikarDSOptimal_eq_maximalDensity`, `charikarDS_exact_maximalDensity`, and
     `sSup_charikarDS_eq_maximalDensity`), showing the LP optimum equals
     `SimpleGraph.maximalDensity` with zero integrality gap.
2. **Boob et al. dual densest-subgraph LP and strong duality**:
   - Dual feasibility (`IsDualDSFeasible`) over vertex-edge incidence variables `z` and degree
     bound `D`.
   - Weak and strong LP duality (`maximalDensity_le_of_isDualDSFeasible`,
     `exists_isDualDSFeasible_maximalDensity`, `dualDS_feasible_iff_maximalDensity_le`, and
     `sInf_dualDS_eq_maximalDensity`).
3. **Interweaved identity `W`, vertex-edge pair matrix `O`, and implicit `SpMV`s**:
   - Column-interweaving (`interweaveCols`, `finPairTwoEquiv`, `interweaveCols_fin_equiv`),
     interweaved identity matrix (`interweavedIdentity`), edge endpoint decomposition
     (`exists_edgeEndpoints`), and vertex-edge pair matrix (`vertexEdgePairMatrix`).
   - Exact equivalence between the `(W, O)` linear-algebraic feasibility system, normalized mixed
     packing-covering feasibility `IsMixedPCFeasible`, and `IsDualDSFeasible`
     (`densestLinalg_feasible_iff_dualDS`, `densestLinalg_iff_isMixedPCFeasible`,
     `exists_isMixedPCFeasible_densest_iff_maximalDensity_le`).
   - Implicit `SpMV` identities for `W`, `Wᵀ`, `O`, and `Oᵀ` without materializing explicit
     constraint matrices (`interweavedIdentity_mulVec`,
     `transpose_interweavedIdentity_mulVec`, `vertexEdgePairMatrix_mulVec`,
     `transpose_vertexEdgePairMatrix_mulVec_zero`, `transpose_vertexEdgePairMatrix_mulVec_one`).
4. **Concrete diamond-graph witness**:
   - Verification on the 4-vertex, 5-edge diamond graph (`diamondGraphFin4`, `K₄` minus one edge)
     that `diamondGraphFin4.maximalDensity = 5 / 4`, attained by the full 4-vertex graph.

## Main declarations

- `Papers.arxiv_2307_03307.IsCharikarDSFeasible`,
  `Papers.arxiv_2307_03307.IsCharikarDSOptimal`,
  `Papers.arxiv_2307_03307.sum_le_maximalDensity_of_isCharikarDSFeasible`,
  `Papers.arxiv_2307_03307.exists_isCharikarDSOptimal_eq_maximalDensity`,
  `Papers.arxiv_2307_03307.charikarDS_exact_maximalDensity`,
  `Papers.arxiv_2307_03307.sSup_charikarDS_eq_maximalDensity`
- `Papers.arxiv_2307_03307.IsDualDSFeasible`,
  `Papers.arxiv_2307_03307.maximalDensity_le_of_isDualDSFeasible`,
  `Papers.arxiv_2307_03307.exists_isDualDSFeasible_maximalDensity`,
  `Papers.arxiv_2307_03307.dualDS_feasible_iff_maximalDensity_le`,
  `Papers.arxiv_2307_03307.sInf_dualDS_eq_maximalDensity`
- `Papers.arxiv_2307_03307.interweaveCols`,
  `Papers.arxiv_2307_03307.finPairTwoEquiv`,
  `Papers.arxiv_2307_03307.interweaveCols_fin_equiv`,
  `Papers.arxiv_2307_03307.interweavedIdentity`,
  `Papers.arxiv_2307_03307.exists_edgeEndpoints`,
  `Papers.arxiv_2307_03307.vertexEdgePairMatrix`,
  `Papers.arxiv_2307_03307.densestLinalg_feasible_iff_dualDS`,
  `Papers.arxiv_2307_03307.densestLinalg_iff_isMixedPCFeasible`,
  `Papers.arxiv_2307_03307.exists_isMixedPCFeasible_densest_iff_maximalDensity_le`
- `Papers.arxiv_2307_03307.interweavedIdentity_mulVec`,
  `Papers.arxiv_2307_03307.transpose_interweavedIdentity_mulVec`,
  `Papers.arxiv_2307_03307.vertexEdgePairMatrix_mulVec`,
  `Papers.arxiv_2307_03307.transpose_vertexEdgePairMatrix_mulVec_zero`,
  `Papers.arxiv_2307_03307.transpose_vertexEdgePairMatrix_mulVec_one`
- `Papers.arxiv_2307_03307.diamondGraphFin4`,
  `Papers.arxiv_2307_03307.card_edgeFinset_diamondGraphFin4`,
  `Papers.arxiv_2307_03307.maximalDensity_diamondGraphFin4`

## Source correspondence

- `sample-authordraft.tex:777-779` and `940-957`:
  `IsCharikarDSFeasible`, `IsCharikarDSOptimal`, `sum_le_maximalDensity_of_isCharikarDSFeasible`,
  `exists_isCharikarDSOptimal_eq_maximalDensity`, `charikarDS_exact_maximalDensity`,
  `sSup_charikarDS_eq_maximalDensity`.
- `sample-authordraft.tex:961-973`: `IsDualDSFeasible`,
  `maximalDensity_le_of_isDualDSFeasible`, `exists_isDualDSFeasible_maximalDensity`,
  `dualDS_feasible_iff_maximalDensity_le`, `sInf_dualDS_eq_maximalDensity`.
- `sample-authordraft.tex:979-1033`: `interweaveCols`, `finPairTwoEquiv`,
  `interweaveCols_fin_equiv`,
  `interweavedIdentity`, `exists_edgeEndpoints`, `vertexEdgePairMatrix`,
  `densestLinalg_feasible_iff_dualDS`, `densestLinalg_iff_isMixedPCFeasible`,
  `exists_isMixedPCFeasible_densest_iff_maximalDensity_le`.
- `sample-authordraft.tex:1800-1819`:
  `interweavedIdentity_mulVec`, `transpose_interweavedIdentity_mulVec`,
  `vertexEdgePairMatrix_mulVec`, `transpose_vertexEdgePairMatrix_mulVec_zero`,
  `transpose_vertexEdgePairMatrix_mulVec_one`.
- `sample-authordraft.tex:860` and `943-944`: `diamondGraphFin4`,
  `card_edgeFinset_diamondGraphFin4`, `maximalDensity_diamondGraphFin4`.

## Formalization Notes

None in this section. Note that in `\eqref{eq:interweaved}`, `\B{W} \in \{0,1\}^{n \times 2m}` has
a minor dimension typo (`m \times 2m`, since rows are indexed by `e \in E` of size `m = |E|`),
reflected faithfully by `interweavedIdentity E : Matrix E (E × Fin 2) ℝ`.
-/

public section

namespace Papers.arxiv_2307_03307

open scoped BigOperators Finset Matrix SimpleGraph

/-! ### Private Combinatorial Helpers -/

private lemma ncard_edgeSet_induce_eq_card_filter_sym2 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    (G.induce (S : Set V)).edgeSet.ncard = #(G.edgeFinset.filter (· ∈ S.sym2)) := by
  classical
  rw [← (G.induce (S : Set V)).coe_edgeFinset, Set.ncard_coe_finset]
  refine Finset.card_bij (fun e _ ↦ Sym2.map Subtype.val e) (fun e he ↦ ?_) (fun _ _ _ _ h ↦ ?_)
    (fun e he ↦ ?_)
  · induction e using Sym2.ind with
    | _ a b =>
      rw [SimpleGraph.mem_edgeFinset] at he
      exact Finset.mem_filter.mpr ⟨G.mem_edgeFinset.mpr he,
        Finset.mk_mem_sym2_iff.mpr ⟨a.2, b.2⟩⟩
  · exact Sym2.map.injective Subtype.val_injective h
  · induction e using Sym2.ind with
    | _ u v =>
      rcases Finset.mem_filter.mp he with ⟨hedge, hsym⟩
      rcases Finset.mk_mem_sym2_iff.mp hsym with ⟨hu, hv⟩
      have hadj : (G.induce (S : Set V)).Adj ⟨u, hu⟩ ⟨v, hv⟩ := G.mem_edgeFinset.mp hedge
      exact ⟨s(⟨u, hu⟩, ⟨v, hv⟩), (G.induce (S : Set V)).mem_edgeFinset.mpr hadj, rfl⟩

private lemma sum_boole_forall_mem_eq_ncard_edgeSet_induce {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    (∑ e : G.edgeSet, if ∀ u ∈ (e : Sym2 V), u ∈ S then (1 : ℝ) else 0) =
      ((G.induce (S : Set V)).edgeSet.ncard : ℝ) := by
  rw [Finset.sum_boole, ncard_edgeSet_induce_eq_card_filter_sym2]
  congr 1
  refine Finset.card_bij (fun e _ ↦ (e : Sym2 V)) (fun e he ↦ ?_) (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun e he ↦ ?_)
  · have hmem := (Finset.mem_filter.mp he).2
    exact Finset.mem_filter.mpr ⟨G.mem_edgeFinset.mpr e.2, Finset.mem_sym2_iff.mpr hmem⟩
  · rcases Finset.mem_filter.mp he with ⟨hedge, hsym⟩
    refine ⟨⟨e, G.mem_edgeFinset.mp hedge⟩, ?_, rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_sym2_iff.mp hsym⟩

/-! ### 1. Charikar's Primal Densest-Subgraph LP -/

/-- Feasibility of `(x, y)` for Charikar's primal densest-subgraph linear program:
`0 ≤ x e`, `0 ≤ y v`, `∑ v, y v ≤ 1`, and `x e ≤ y u` whenever vertex `u` is incident to edge `e`.
-/
def IsCharikarDSFeasible {V : Type*} [Fintype V] (G : SimpleGraph V)
    (x : G.edgeSet → ℝ) (y : V → ℝ) : Prop :=
  (∀ e, 0 ≤ x e) ∧ (∀ v, 0 ≤ y v) ∧ (∑ v : V, y v ≤ 1) ∧
    ∀ (e : G.edgeSet) (u : V), u ∈ (e : Sym2 V) → x e ≤ y u

lemma isCharikarDSFeasible_def {V : Type*} [Fintype V] (G : SimpleGraph V)
    (x : G.edgeSet → ℝ) (y : V → ℝ) :
    IsCharikarDSFeasible G x y =
      ((∀ e, 0 ≤ x e) ∧ (∀ v, 0 ≤ y v) ∧ (∑ v : V, y v ≤ 1) ∧
        ∀ (e : G.edgeSet) (u : V), u ∈ (e : Sym2 V) → x e ≤ y u) := by
  rfl

@[simp]
lemma isCharikarDSFeasible_iff {V : Type*} [Fintype V] {G : SimpleGraph V}
    {x : G.edgeSet → ℝ} {y : V → ℝ} :
    IsCharikarDSFeasible G x y ↔
      (∀ e, 0 ≤ x e) ∧ (∀ v, 0 ≤ y v) ∧ (∑ v : V, y v ≤ 1) ∧
        ∀ (e : G.edgeSet) (u : V), u ∈ (e : Sym2 V) → x e ≤ y u := by
  rfl

/-- Optimality of `(x, y)` for maximizing `∑ e, x e` over Charikar's primal densest-subgraph LP. -/
def IsCharikarDSOptimal {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (x : G.edgeSet → ℝ) (y : V → ℝ) : Prop :=
  IsCharikarDSFeasible G x y ∧
    ∀ x' y', IsCharikarDSFeasible G x' y' → (∑ e : G.edgeSet, x' e) ≤ ∑ e : G.edgeSet, x e

lemma isCharikarDSOptimal_def {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (x : G.edgeSet → ℝ) (y : V → ℝ) :
    IsCharikarDSOptimal G x y =
      (IsCharikarDSFeasible G x y ∧
        ∀ x' y', IsCharikarDSFeasible G x' y' →
          (∑ e : G.edgeSet, x' e) ≤ ∑ e : G.edgeSet, x e) := by
  rfl

@[simp]
lemma isCharikarDSOptimal_iff {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {x : G.edgeSet → ℝ} {y : V → ℝ} :
    IsCharikarDSOptimal G x y ↔
      IsCharikarDSFeasible G x y ∧
        ∀ x' y', IsCharikarDSFeasible G x' y' →
          (∑ e : G.edgeSet, x' e) ≤ ∑ e : G.edgeSet, x e := by
  rfl

/-- Finite layer-cake upper bound: every feasible solution `(x, y)` to Charikar's primal LP has
objective value at most `G.maximalDensity`. -/
theorem sum_le_maximalDensity_of_isCharikarDSFeasible {V : Type*} [Fintype V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {x : G.edgeSet → ℝ} {y : V → ℝ}
    (hxy : IsCharikarDSFeasible G x y) :
    (∑ e : G.edgeSet, x e) ≤ G.maximalDensity := by
  classical
  let n : ℕ := Fintype.card V
  have hn : 0 < n := Fintype.card_pos
  let eV : Fin n ≃ V := (Fintype.equivFin V).symm
  let σ : Fin n ≃ V := (Tuple.sort (fun i : Fin n ↦ y (eV i))).trans eV
  let g : Fin n → ℝ := fun i ↦ y (σ i)
  have hg_mono : Monotone g := Tuple.monotone_sort (fun i : Fin n ↦ y (eV i))
  have hg_nonneg : ∀ i, 0 ≤ g i := fun i ↦ hxy.2.1 (σ i)
  let Δ : Fin n → ℝ := fun k ↦
    if hk : (k : ℕ) = 0 then g k else g k - g ⟨(k : ℕ) - 1, by omega⟩
  have hΔ_nonneg : ∀ k : Fin n, 0 ≤ Δ k := fun k ↦ by
    dsimp only [Δ]
    split_ifs with hk
    · exact hg_nonneg k
    · exact sub_nonneg.mpr (hg_mono (Fin.mk_le_of_le_val (by omega)))
  have htel : ∀ (m : ℕ) (hm : m < n),
      (∑ k : Fin n, if (k : ℕ) ≤ m then Δ k else 0) = g ⟨m, hm⟩ := by
    intro m
    induction m with
    | zero =>
      intro hm
      have hcongr : (∑ k : Fin n, if (k : ℕ) ≤ 0 then Δ k else 0) =
          ∑ k : Fin n, if k = ⟨0, hm⟩ then Δ k else 0 :=
        Finset.sum_congr rfl fun k _ ↦ by
          split_ifs with hk0 hk1 hk2
          · rfl
          · exact absurd (Fin.ext (Nat.eq_zero_of_le_zero hk0)) hk1
          · exact absurd (by simp [hk2]) hk0
          · rfl
      rw [hcongr]
      simp [Δ]
    | succ m ih =>
      intro hm
      have hsplit : ∀ k : Fin n,
          (if (k : ℕ) ≤ m + 1 then Δ k else 0) =
            (if (k : ℕ) ≤ m then Δ k else 0) + (if k = ⟨m + 1, hm⟩ then Δ k else 0) := by
        intro k
        by_cases hkm : (k : ℕ) ≤ m
        · have hkm1 : (k : ℕ) ≤ m + 1 := Nat.le_succ_of_le hkm
          have hkne : k ≠ ⟨m + 1, hm⟩ := fun heq ↦ by
            have : (k : ℕ) = m + 1 := congrArg Fin.val heq
            omega
          simp [hkm, hkm1, hkne]
        · by_cases hkeq : k = ⟨m + 1, hm⟩
          · simp [hkeq]
          · have hnot : ¬ (k : ℕ) ≤ m + 1 := fun hle ↦ by
              apply hkeq; ext; dsimp; omega
            simp [hkm, hkeq, hnot]
      simp_rw [hsplit]
      rw [Finset.sum_add_distrib, ih (by omega)]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      have hΔsucc : Δ ⟨m + 1, hm⟩ = g ⟨m + 1, hm⟩ - g ⟨m, by omega⟩ := by
        simp [Δ]
      linarith
  have hg_sum : ∀ i : Fin n, g i = ∑ k : Fin n, if k ≤ i then Δ k else 0 := fun i ↦ by
    rw [← htel i.1 i.2]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [Fin.le_iff_val_le_val]
  let U : Fin n → Finset V := fun k ↦
    (Finset.univ.filter fun i : Fin n ↦ k ≤ i).map σ.toEmbedding
  have hU_mem : ∀ (k : Fin n) (u : V), u ∈ U k ↔ k ≤ σ.symm u := fun k u ↦ by
    simp only [U, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Equiv.toEmbedding_apply]
    exact ⟨fun ⟨i, hki, hiu⟩ ↦ hiu ▸ by simpa using hki,
      fun hk ↦ ⟨σ.symm u, hk, σ.apply_symm_apply u⟩⟩
  have hU_nonempty : ∀ k : Fin n, (U k).Nonempty := fun k ↦
    ⟨σ k, (hU_mem k (σ k)).mpr (by simp)⟩
  have hU_card : ∀ k : Fin n, (#(U k) : ℝ) = ∑ i : Fin n, if k ≤ i then (1 : ℝ) else 0 :=
    fun k ↦ by rw [Finset.sum_boole, Finset.card_map]
  have hy_sum : (∑ v : V, y v) = ∑ k : Fin n, (#(U k) : ℝ) * Δ k := by
    rw [← σ.sum_comp y]
    change (∑ i : Fin n, g i) = _
    simp_rw [hg_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hU_card k, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> ring
  have hx_le : ∀ e : G.edgeSet,
      x e ≤ ∑ k : Fin n, if ∀ u ∈ (e : Sym2 V), u ∈ U k then Δ k else 0 := by
    rintro ⟨e, he⟩
    induction e using Sym2.ind with
    | _ u w =>
      let i₀ : Fin n := min (σ.symm u) (σ.symm w)
      have hxe_u : x ⟨s(u, w), he⟩ ≤ g (σ.symm u) := by
        simpa [g] using hxy.2.2.2 ⟨s(u, w), he⟩ u (Sym2.mem_mk_left u w)
      have hxe_w : x ⟨s(u, w), he⟩ ≤ g (σ.symm w) := by
        simpa [g] using hxy.2.2.2 ⟨s(u, w), he⟩ w (Sym2.mem_mk_right u w)
      have hxe_min : x ⟨s(u, w), he⟩ ≤ g i₀ := by
        rcases min_choice (σ.symm u) (σ.symm w) with hmin | hmin
        · simpa [i₀, hmin] using hxe_u
        · simpa [i₀, hmin] using hxe_w
      rw [hg_sum i₀] at hxe_min
      refine hxe_min.trans (le_of_eq (Finset.sum_congr rfl fun k _ ↦ ?_))
      have hiff : k ≤ i₀ ↔ ∀ z ∈ (s(u, w) : Sym2 V), z ∈ U k := by
        simp [i₀, le_min_iff, hU_mem]
      simp [hiff]
  calc
    (∑ e : G.edgeSet, x e)
        ≤ ∑ e : G.edgeSet, ∑ k : Fin n,
            if ∀ u ∈ (e : Sym2 V), u ∈ U k then Δ k else 0 :=
          Finset.sum_le_sum fun e _ ↦ hx_le e
    _ = ∑ k : Fin n,
          (∑ e : G.edgeSet, if ∀ u ∈ (e : Sym2 V), u ∈ U k then (1 : ℝ) else 0) * Δ k := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun e _ ↦ by split_ifs <;> ring
    _ = ∑ k : Fin n, ((G.induce (U k : Set V)).edgeSet.ncard : ℝ) * Δ k := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [sum_boole_forall_mem_eq_ncard_edgeSet_induce]
    _ ≤ ∑ k : Fin n, (G.maximalDensity * (#(U k) : ℝ)) * Δ k := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          have hcard_pos : (0 : ℝ) < (#(U k) : ℝ) := Nat.cast_pos.mpr (hU_nonempty k).card_pos
          have hd := (div_le_iff₀ hcard_pos).mp
            (G.ncard_edgeSet_induce_div_le_maximalDensity (hU_nonempty k))
          exact mul_le_mul_of_nonneg_right hd (hΔ_nonneg k)
    _ = G.maximalDensity * ∑ k : Fin n, (#(U k) : ℝ) * Δ k := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ ↦ by ring
    _ = G.maximalDensity * (∑ v : V, y v) := by rw [← hy_sum]
    _ ≤ G.maximalDensity * 1 :=
          mul_le_mul_of_nonneg_left hxy.2.2.1 G.maximalDensity_nonneg
    _ = G.maximalDensity := mul_one _

/-- Attainment of `G.maximalDensity` by an optimal solution `(x, y)` of Charikar's primal LP
supported uniformly on a densest induced subgraph. -/
theorem exists_isCharikarDSOptimal_eq_maximalDensity {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∃ (x : G.edgeSet → ℝ) (y : V → ℝ),
      IsCharikarDSOptimal G x y ∧ (∑ e : G.edgeSet, x e) = G.maximalDensity := by
  classical
  obtain ⟨S, hS, hSeq⟩ := G.exists_ncard_edgeSet_induce_div_eq_maximalDensity
  have hSpos : (0 : ℝ) < (#S : ℝ) := Nat.cast_pos.mpr hS.card_pos
  let y : V → ℝ := fun v ↦ if v ∈ S then 1 / (#S : ℝ) else 0
  let x : G.edgeSet → ℝ := fun e ↦ if ∀ u ∈ (e : Sym2 V), u ∈ S then 1 / (#S : ℝ) else 0
  have hfeas : IsCharikarDSFeasible G x y := by
    refine ⟨fun e ↦ ?_, fun v ↦ ?_, ?_, fun e u hue ↦ ?_⟩
    · dsimp only [x]; split_ifs <;> positivity
    · dsimp only [y]; split_ifs <;> positivity
    · have hsum : (∑ v : V, y v) = 1 := by
        dsimp only [y]
        rw [← Finset.sum_filter]
        have hfilt : Finset.univ.filter (· ∈ S) = S := by ext v; simp
        rw [hfilt, Finset.sum_const, nsmul_eq_mul, mul_one_div_cancel hSpos.ne']
      exact hsum.le
    · dsimp only [x, y]
      by_cases hall : ∀ w ∈ (e : Sym2 V), w ∈ S
      · have huS : u ∈ S := hall u hue
        rw [ite_eq_left hall, ite_eq_left huS]
      · rw [ite_eq_right hall]
        split_ifs <;> positivity
  have hval : (∑ e : G.edgeSet, x e) = G.maximalDensity := by
    have hmul : (∑ e : G.edgeSet, x e) =
        (∑ e : G.edgeSet, if ∀ u ∈ (e : Sym2 V), u ∈ S then (1 : ℝ) else 0) / (#S : ℝ) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      dsimp only [x]; split_ifs <;> simp
    rw [hmul, sum_boole_forall_mem_eq_ncard_edgeSet_induce, hSeq]
  refine ⟨x, y, ⟨hfeas, fun x' y' hx' ↦ ?_⟩, hval⟩
  exact hval ▸ sum_le_maximalDensity_of_isCharikarDSFeasible hx'

/-- Exactness characterization of Charikar's primal LP: `(x, y)` is optimal iff `(x, y)` is
feasible and achieves objective value `G.maximalDensity`. -/
theorem charikarDS_exact_maximalDensity {V : Type*} [Fintype V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {x : G.edgeSet → ℝ} {y : V → ℝ} :
    IsCharikarDSOptimal G x y ↔
      IsCharikarDSFeasible G x y ∧ (∑ e : G.edgeSet, x e) = G.maximalDensity := by
  constructor
  · rintro ⟨hfeas, hopt⟩
    obtain ⟨x₀, y₀, hopt₀, hval₀⟩ := exists_isCharikarDSOptimal_eq_maximalDensity G
    refine ⟨hfeas, le_antisymm (sum_le_maximalDensity_of_isCharikarDSFeasible hfeas) ?_⟩
    exact hval₀ ▸ hopt x₀ y₀ hopt₀.1
  · rintro ⟨hfeas, hval⟩
    exact ⟨hfeas, fun x' y' hx' ↦ hval ▸ sum_le_maximalDensity_of_isCharikarDSFeasible hx'⟩

/-- The supremum of Charikar's primal LP objective over all feasible pairs `(x, y)` equals
`G.maximalDensity`. -/
theorem sSup_charikarDS_eq_maximalDensity {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [instE : Fintype G.edgeSet] :
    sSup ((fun p : (G.edgeSet → ℝ) × (V → ℝ) ↦ ∑ e : G.edgeSet, p.1 e) ''
      {p | IsCharikarDSFeasible G p.1 p.2}) = G.maximalDensity := by
  classical
  have hsub : instE = G.fintypeEdgeSet := Subsingleton.elim _ _
  subst hsub
  obtain ⟨x, y, hopt, hval⟩ := exists_isCharikarDSOptimal_eq_maximalDensity G
  refine IsGreatest.csSup_eq ⟨⟨(x, y), hopt.1, hval⟩, ?_⟩
  rintro _ ⟨p, hp, rfl⟩
  exact sum_le_maximalDensity_of_isCharikarDSFeasible hp

/-! ### 2. Boob et al. Dual Densest-Subgraph LP and Strong Duality -/

/-- Feasibility of `(D, z)` for the dual densest-subgraph linear program over vertex-edge weights
`z : V → G.edgeSet → ℝ` supported on incident pairs `v ∈ e`:
`0 ≤ z v e`, `z v e = 0` when `v ∉ e`, `1 ≤ ∑_{v ∈ e} z v e` for every edge `e`, and
`∑_e z v e ≤ D` for every vertex `v`. -/
def IsDualDSFeasible {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (D : ℝ) (z : V → G.edgeSet → ℝ) : Prop :=
  (∀ v (e : G.edgeSet), 0 ≤ z v e) ∧
    (∀ v (e : G.edgeSet), v ∉ (e : Sym2 V) → z v e = 0) ∧
    (∀ e : G.edgeSet, 1 ≤ ∑ v ∈ Finset.univ.filter (fun u ↦ u ∈ (e : Sym2 V)), z v e) ∧
    ∀ v : V, (∑ e : G.edgeSet, z v e) ≤ D

lemma isDualDSFeasible_def {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (D : ℝ) (z : V → G.edgeSet → ℝ) :
    IsDualDSFeasible G D z =
      ((∀ v (e : G.edgeSet), 0 ≤ z v e) ∧
        (∀ v (e : G.edgeSet), v ∉ (e : Sym2 V) → z v e = 0) ∧
        (∀ e : G.edgeSet, 1 ≤ ∑ v ∈ Finset.univ.filter (fun u ↦ u ∈ (e : Sym2 V)), z v e) ∧
        ∀ v : V, (∑ e : G.edgeSet, z v e) ≤ D) := by
  rfl

@[simp]
lemma isDualDSFeasible_iff {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {D : ℝ} {z : V → G.edgeSet → ℝ} :
    IsDualDSFeasible G D z ↔
      (∀ v (e : G.edgeSet), 0 ≤ z v e) ∧
        (∀ v (e : G.edgeSet), v ∉ (e : Sym2 V) → z v e = 0) ∧
        (∀ e : G.edgeSet, 1 ≤ ∑ v ∈ Finset.univ.filter (fun u ↦ u ∈ (e : Sym2 V)), z v e) ∧
        ∀ v : V, (∑ e : G.edgeSet, z v e) ≤ D := by
  rfl

/-- Weak duality: every dual-feasible degree bound `D` satisfies `G.maximalDensity ≤ D`. -/
theorem maximalDensity_le_of_isDualDSFeasible {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {D : ℝ} {z : V → G.edgeSet → ℝ}
    (hz : IsDualDSFeasible G D z) :
    G.maximalDensity ≤ D := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  have hD0 : 0 ≤ D := (Finset.sum_nonneg fun e _ ↦ hz.1 v₀ e).trans (hz.2.2.2 v₀)
  rw [SimpleGraph.maximalDensity_le_iff hD0]
  intro S hS
  have hSpos : (0 : ℝ) < (#S : ℝ) := Nat.cast_pos.mpr hS.card_pos
  rw [div_le_iff₀ hSpos, ← sum_boole_forall_mem_eq_ncard_edgeSet_induce]
  calc
    (∑ e : G.edgeSet, if ∀ u ∈ (e : Sym2 V), u ∈ S then (1 : ℝ) else 0)
        ≤ ∑ e : G.edgeSet, ∑ v ∈ S, z v e := by
          refine Finset.sum_le_sum fun e _ ↦ ?_
          split_ifs with hall
          · refine (hz.2.2.1 e).trans
              (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun v _ _ ↦ hz.1 v e)
            intro v hv
            exact hall v (Finset.mem_filter.mp hv).2
          · exact Finset.sum_nonneg fun v _ ↦ hz.1 v e
    _ = ∑ v ∈ S, ∑ e : G.edgeSet, z v e := Finset.sum_comm
    _ ≤ ∑ _v ∈ S, D := Finset.sum_le_sum fun v _ ↦ hz.2.2.2 v
    _ = D * (#S : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- Strong LP duality for the dual densest-subgraph LP: `G.maximalDensity` is dual feasible. -/
theorem exists_isDualDSFeasible_maximalDensity {V : Type*} [Fintype V] [Nonempty V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∃ z : V → G.edgeSet → ℝ, IsDualDSFeasible G G.maximalDensity z := by
  let Inc := {p : V × G.edgeSet // p.1 ∈ (p.2 : Sym2 V)}
  let A : Matrix (G.edgeSet ⊕ V) (Unit ⊕ Inc) ℝ := Matrix.of fun r col ↦
    match r, col with
    | .inl _, .inl () => 0
    | .inr _, .inl () => 1
    | .inl e, .inr p => if e = p.1.2 then 1 else 0
    | .inr v, .inr p => if v = p.1.1 then -1 else 0
  let b : G.edgeSet ⊕ V → ℝ := Sum.elim (fun _ ↦ 1) (fun _ ↦ 0)
  let c : Unit ⊕ Inc → ℝ := Sum.elim (fun _ ↦ 1) (fun _ ↦ 0)
  have hP : ∃ w : Unit ⊕ Inc → ℝ, LinearProgramming.IsIneqPrimalFeasible A b w := by
    refine ⟨Sum.elim (fun _ ↦ (Fintype.card Inc : ℝ)) (fun _ ↦ 1), ?_, ?_⟩
    · rintro (e | v)
      · rcases e with ⟨e, he⟩
        induction e using Sym2.ind with
        | _ u w =>
          simp only [A, b, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_unique,
            Matrix.of_apply, Sum.elim_inl, Sum.elim_inr, zero_mul, mul_one, zero_add]
          let p₀ : Inc := ⟨(u, ⟨s(u, w), he⟩), Sym2.mem_mk_left u w⟩
          have hp₀ : (1 : ℝ) ≤ if (⟨s(u, w), he⟩ : G.edgeSet) = p₀.1.2 then 1 else 0 := by
            simp [p₀]
          exact hp₀.trans (Finset.single_le_sum
            (f := fun p : Inc ↦ if (⟨s(u, w), he⟩ : G.edgeSet) = p.1.2 then (1 : ℝ) else 0)
            (fun p _ ↦ by split_ifs <;> norm_num) (Finset.mem_univ p₀))
      · simp only [A, b, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_unique,
          Matrix.of_apply, Sum.elim_inl, Sum.elim_inr, one_mul, mul_one]
        have hge : -(Fintype.card Inc : ℝ) ≤ ∑ p : Inc, (if v = p.1.1 then (-1 : ℝ) else 0) := by
          calc
            -(Fintype.card Inc : ℝ) = ∑ _p : Inc, (-1 : ℝ) := by simp
            _ ≤ ∑ p : Inc, (if v = p.1.1 then (-1 : ℝ) else 0) :=
              Finset.sum_le_sum fun p _ ↦ by split_ifs <;> norm_num
        linarith
    · rintro (⟨⟩ | _)
      · exact Nat.cast_nonneg _
      · exact zero_le_one
  have hD : ∃ u : G.edgeSet ⊕ V → ℝ, LinearProgramming.IsIneqDualFeasible A c u := by
    refine ⟨0, ?_, fun _ ↦ le_rfl⟩
    rintro (⟨⟩ | _) <;> simp [c]
  obtain ⟨w, u, hw, hu, hEq⟩ :=
    LinearProgramming.exists_isIneqPrimalOptimal_and_isIneqDualOptimal_of_feasible hP hD
  let x : G.edgeSet → ℝ := fun e ↦ u (.inl e)
  let y : V → ℝ := fun v ↦ u (.inr v)
  have hchar : IsCharikarDSFeasible G x y := by
    refine ⟨fun e ↦ hu.isIneqDualFeasible.nonneg (.inl e),
      fun v ↦ hu.isIneqDualFeasible.nonneg (.inr v), ?_, fun e v hve ↦ ?_⟩
    · have h1 := hu.isIneqDualFeasible.le (.inl ())
      simpa [A, c, x, y, Matrix.mulVec, dotProduct, Fintype.sum_sum_type] using h1
    · have h2 := hu.isIneqDualFeasible.le (.inr ⟨(v, e), hve⟩)
      simp only [A, c, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.transpose_apply,
        Matrix.of_apply, Sum.elim_inr, ite_mul, one_mul, neg_mul, zero_mul] at h2
      have hsum1 : (∑ x_1 : G.edgeSet, if x_1 = e then u (.inl x_1) else 0) = x e := by
        rw [Finset.sum_ite_eq' Finset.univ e (fun r ↦ u (.inl r))]
        simp [x]
      have hsum2 : (∑ x_1 : V, if x_1 = v then -u (.inr x_1) else 0) = -y v := by
        rw [Finset.sum_ite_eq' Finset.univ v (fun r ↦ -u (.inr r))]
        simp [y]
      rw [hsum1, hsum2] at h2
      linarith
  let Dstar : ℝ := w (.inl ())
  let z : V → G.edgeSet → ℝ := fun v e ↦
    if h : v ∈ (e : Sym2 V) then w (.inr ⟨(v, e), h⟩) else 0
  have hz_feas : IsDualDSFeasible G Dstar z := by
    refine ⟨fun v e ↦ ?_, fun v e hv ↦ by simp [z, hv], fun e ↦ ?_, fun v ↦ ?_⟩
    · dsimp only [z]
      split_ifs with h
      · exact hw.isIneqPrimalFeasible.nonneg (.inr ⟨(v, e), h⟩)
      · exact le_rfl
    · have he := hw.isIneqPrimalFeasible.le_mulVec (.inl e)
      simp only [A, b, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_unique,
        Matrix.of_apply, Sum.elim_inl, zero_mul, ite_mul, one_mul, zero_add] at he
      rw [← Finset.sum_filter] at he
      refine he.trans (le_of_eq ?_)
      refine Finset.sum_bij (fun p _ ↦ p.1.1) (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ h ↦ ?_)
        (fun v hv ↦ ?_) (fun p hp ↦ ?_)
      · have hep : e = p.1.2 := (Finset.mem_filter.mp hp).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hep ▸ p.2⟩
      · have he₁ : e = p₁.1.2 := (Finset.mem_filter.mp hp₁).2
        have he₂ : e = p₂.1.2 := (Finset.mem_filter.mp hp₂).2
        exact Subtype.ext (Prod.ext h (he₁.symm.trans he₂))
      · have hve : v ∈ (e : Sym2 V) := (Finset.mem_filter.mp hv).2
        exact ⟨⟨(v, e), hve⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
      · have hep : e = p.1.2 := (Finset.mem_filter.mp hp).2
        have hp_mem : p.1.1 ∈ (e : Sym2 V) := hep ▸ p.2
        have hp_eq : (⟨(p.1.1, e), hp_mem⟩ : Inc) = p :=
          Subtype.ext (Prod.ext rfl hep)
        simp only [z, hp_mem, ↓reduceDIte, hp_eq]
    · have hv := hw.isIneqPrimalFeasible.le_mulVec (.inr v)
      simp only [A, b, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_unique,
        Matrix.of_apply, Sum.elim_inr, one_mul, ite_mul, neg_mul, zero_mul] at hv
      have hsum_eq : (∑ p : Inc, if v = p.1.1 then -w (.inr p) else 0) =
          -∑ e : G.edgeSet, z v e := by
        have hneg : (∑ p : Inc, if v = p.1.1 then -w (.inr p) else 0) =
            -∑ p ∈ Finset.univ.filter (fun p : Inc ↦ v = p.1.1), w (.inr p) := by
          rw [Finset.sum_filter, ← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun p _ ↦ by split_ifs <;> ring
        rw [hneg, neg_inj]
        have hz_filt : (∑ e : G.edgeSet, z v e) =
            ∑ e ∈ Finset.univ.filter (fun e : G.edgeSet ↦ v ∈ (e : Sym2 V)), z v e := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun e _ ↦ ?_
          by_cases hve : v ∈ (e : Sym2 V) <;> simp [z, hve]
        rw [hz_filt]
        refine Finset.sum_bij (fun p _ ↦ p.1.2) (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ h ↦ ?_)
          (fun e he ↦ ?_) (fun p hp ↦ ?_)
        · have hvp : v = p.1.1 := (Finset.mem_filter.mp hp).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvp ▸ p.2⟩
        · have hv₁ : v = p₁.1.1 := (Finset.mem_filter.mp hp₁).2
          have hv₂ : v = p₂.1.1 := (Finset.mem_filter.mp hp₂).2
          exact Subtype.ext (Prod.ext (hv₁.symm.trans hv₂) h)
        · have hve : v ∈ (e : Sym2 V) := (Finset.mem_filter.mp he).2
          exact ⟨⟨(v, e), hve⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
        · have hvp : v = p.1.1 := (Finset.mem_filter.mp hp).2
          have hp_mem : v ∈ (p.1.2 : Sym2 V) := hvp ▸ p.2
          have hp_eq : (⟨(v, p.1.2), hp_mem⟩ : Inc) = p :=
            Subtype.ext (Prod.ext hvp rfl)
          simp only [z, hp_mem, ↓reduceDIte, hp_eq]
      rw [hsum_eq] at hv
      change 0 ≤ Dstar + -∑ e : G.edgeSet, z v e at hv
      linarith
  have hc_eq : c ⬝ᵥ w = Dstar := by
    simp [c, Dstar, dotProduct, Fintype.sum_sum_type]
  have hb_eq : b ⬝ᵥ u = ∑ e : G.edgeSet, x e := by
    simp [b, x, dotProduct, Fintype.sum_sum_type]
  have hDstar_eq : Dstar = G.maximalDensity := by
    refine le_antisymm ?_ (maximalDensity_le_of_isDualDSFeasible hz_feas)
    rw [← hc_eq, hEq, hb_eq]
    exact sum_le_maximalDensity_of_isCharikarDSFeasible hchar
  exact ⟨z, hDstar_eq ▸ hz_feas⟩

/-- Exact feasibility threshold of the dual densest-subgraph LP: `D` is dual feasible iff
`G.maximalDensity ≤ D`. -/
theorem dualDS_feasible_iff_maximalDensity_le {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {D : ℝ} :
    (∃ z : V → G.edgeSet → ℝ, IsDualDSFeasible G D z) ↔ G.maximalDensity ≤ D := by
  constructor
  · rintro ⟨z, hz⟩
    exact maximalDensity_le_of_isDualDSFeasible hz
  · intro hle
    obtain ⟨z, hz⟩ := exists_isDualDSFeasible_maximalDensity G
    exact ⟨z, hz.1, hz.2.1, hz.2.2.1, fun v ↦ (hz.2.2.2 v).trans hle⟩

/-- The infimum of feasible degree bounds `D` in the dual densest-subgraph LP equals
`G.maximalDensity`. -/
theorem sInf_dualDS_eq_maximalDensity {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    sInf {D : ℝ | ∃ z : V → G.edgeSet → ℝ, IsDualDSFeasible G D z} = G.maximalDensity := by
  have hset : {D : ℝ | ∃ z : V → G.edgeSet → ℝ, IsDualDSFeasible G D z} =
      Set.Ici G.maximalDensity := by
    ext D
    exact dualDS_feasible_iff_maximalDensity_le
  rw [hset, csInf_Ici]

/-! ### 3. Interweaved Identity `W`, Vertex-Edge Pair Matrix `O`, and Implicit `SpMV`s -/

/-- Column-interweaving operation placing column `e` of `A` at `(e, 0)` and column `e` of `B`
at `(e, 1)`. -/
def interweaveCols {m k R : Type*} (A B : Matrix m k R) : Matrix m (k × Fin 2) R :=
  Matrix.of fun i p ↦ Fin.cases (A i p.1) (fun _ ↦ B i p.1) p.2

lemma interweaveCols_def {m k R : Type*} (A B : Matrix m k R) :
    interweaveCols A B = Matrix.of fun i p ↦ Fin.cases (A i p.1) (fun _ ↦ B i p.1) p.2 := by
  rfl

@[simp]
lemma interweaveCols_apply_zero {m k R : Type*} (A B : Matrix m k R) (i : m) (e : k) :
    interweaveCols A B i (e, 0) = A i e := by
  rfl

@[simp]
lemma interweaveCols_apply_one {m k R : Type*} (A B : Matrix m k R) (i : m) (e : k) :
    interweaveCols A B i (e, 1) = B i e := by
  rfl

/-- Canonical equivalence `(Fin k) × Fin 2 ≃ Fin (2 * k)` mapping `(e, b)` to `2 * e + b`. -/
def finPairTwoEquiv (k : ℕ) : Fin k × Fin 2 ≃ Fin (2 * k) where
  toFun p := ⟨2 * p.1.1 + p.2.1, by omega⟩
  invFun j := (⟨j.1 / 2, by omega⟩, ⟨j.1 % 2, by omega⟩)
  left_inv p := by
    rcases p with ⟨⟨e, he⟩, ⟨b, hb⟩⟩
    ext <;> dsimp <;> omega
  right_inv j := by
    rcases j with ⟨j, hj⟩
    ext; dsimp; omega

@[simp]
lemma finPairTwoEquiv_apply_val (k : ℕ) (e : Fin k) (b : Fin 2) :
    (finPairTwoEquiv k (e, b) : ℕ) = 2 * (e : ℕ) + (b : ℕ) := by
  rfl

/-- Under `finPairTwoEquiv`, column `2 * e` of `interweaveCols A B` is column `e` of `A` and
column `2 * e + 1` is column `e` of `B`. -/
theorem interweaveCols_fin_equiv {m R : Type*} {k : ℕ} (A B : Matrix m (Fin k) R)
    (i : m) (e : Fin k) :
    (interweaveCols A B).submatrix id (finPairTwoEquiv k).symm i (finPairTwoEquiv k (e, 0)) =
        A i e ∧
      (interweaveCols A B).submatrix id (finPairTwoEquiv k).symm i (finPairTwoEquiv k (e, 1)) =
        B i e := by
  simp

/-- Interweaved identity matrix `W = interweaveCols 1 1`, having `1` at `(e, (e, 0))` and
`(e, (e, 1))` and `0` elsewhere. -/
def interweavedIdentity (E : Type*) [DecidableEq E] : Matrix E (E × Fin 2) ℝ :=
  interweaveCols (1 : Matrix E E ℝ) (1 : Matrix E E ℝ)

lemma interweavedIdentity_def (E : Type*) [DecidableEq E] :
    interweavedIdentity E = interweaveCols (1 : Matrix E E ℝ) (1 : Matrix E E ℝ) := by
  rfl

lemma interweavedIdentity_apply_zero (E : Type*) [DecidableEq E] (e e' : E) :
    interweavedIdentity E e (e', 0) = if e = e' then 1 else 0 := by
  simp [interweavedIdentity_def, Matrix.one_apply]

lemma interweavedIdentity_apply_one (E : Type*) [DecidableEq E] (e e' : E) :
    interweavedIdentity E e (e', 1) = if e = e' then 1 else 0 := by
  simp [interweavedIdentity_def, Matrix.one_apply]

@[simp]
lemma interweavedIdentity_apply (E : Type*) [DecidableEq E] (e e' : E) (b : Fin 2) :
    interweavedIdentity E e (e', b) = if e = e' then 1 else 0 := by
  fin_cases b
  · exact interweavedIdentity_apply_zero E e e'
  · exact interweavedIdentity_apply_one E e e'

/-- Every undirected edge of `G` admits an endpoint decomposition `(e : Sym2 V) = s(r e, c e)`. -/
theorem exists_edgeEndpoints {V : Type*} (G : SimpleGraph V) :
    ∃ r c : G.edgeSet → V, ∀ e : G.edgeSet, (e : Sym2 V) = s(r e, c e) := by
  have hex : ∀ e : G.edgeSet, ∃ p : V × V, (e : Sym2 V) = s(p.1, p.2) := fun e ↦ by
    induction (e : Sym2 V) using Sym2.ind with
    | _ u v => exact ⟨(u, v), rfl⟩
  exact ⟨fun e ↦ (Classical.choose (hex e)).1, fun e ↦ (Classical.choose (hex e)).2,
    fun e ↦ Classical.choose_spec (hex e)⟩

/-- Vertex-edge pair matrix `O` associated to endpoint maps `r, c : G.edgeSet → V`, placing `1` at
`(r e, (e, 0))` and `(c e, (e, 1))` and `0` elsewhere. -/
def vertexEdgePairMatrix {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (r c : G.edgeSet → V) : Matrix V (G.edgeSet × Fin 2) ℝ :=
  Matrix.of fun u p ↦
    Fin.cases (if u = r p.1 then (1 : ℝ) else 0) (fun _ ↦ if u = c p.1 then (1 : ℝ) else 0) p.2

lemma vertexEdgePairMatrix_def {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (r c : G.edgeSet → V) :
    vertexEdgePairMatrix G r c =
      Matrix.of fun u p ↦
        Fin.cases (if u = r p.1 then (1 : ℝ) else 0)
          (fun _ ↦ if u = c p.1 then (1 : ℝ) else 0) p.2 := by
  rfl

@[simp]
lemma vertexEdgePairMatrix_apply_zero {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (r c : G.edgeSet → V) (u : V) (e : G.edgeSet) :
    vertexEdgePairMatrix G r c u (e, 0) = if u = r e then 1 else 0 := by
  rfl

@[simp]
lemma vertexEdgePairMatrix_apply_one {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (r c : G.edgeSet → V) (u : V) (e : G.edgeSet) :
    vertexEdgePairMatrix G r c u (e, 1) = if u = c e then 1 else 0 := by
  rfl

/-- Implicit forward `SpMV` identity for the interweaved identity matrix `W`:
`(W *ᵥ w) e = w (e, 0) + w (e, 1)`. -/
theorem interweavedIdentity_mulVec {E : Type*} [Fintype E] [DecidableEq E]
    (w : E × Fin 2 → ℝ) (e : E) :
    (interweavedIdentity E *ᵥ w) e = w (e, 0) + w (e, 1) := by
  simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two]

/-- Implicit transpose `SpMV` identity for the interweaved identity matrix `W`:
`(Wᵀ *ᵥ y) (e, b) = y e`. -/
theorem transpose_interweavedIdentity_mulVec {E : Type*} [Fintype E] [DecidableEq E]
    (y : E → ℝ) (e : E) (b : Fin 2) :
    ((interweavedIdentity E)ᵀ *ᵥ y) (e, b) = y e := by
  simp [Matrix.mulVec, dotProduct]

/-- Implicit forward `SpMV` identity for the vertex-edge pair matrix `O`, accumulating row and
column endpoint contributions separately over edges. -/
theorem vertexEdgePairMatrix_mulVec {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (r c : G.edgeSet → V)
    (w : G.edgeSet × Fin 2 → ℝ) (u : V) :
    (vertexEdgePairMatrix G r c *ᵥ w) u =
      (∑ e : G.edgeSet, if r e = u then w (e, 0) else 0) +
        ∑ e : G.edgeSet, if c e = u then w (e, 1) else 0 := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two,
    vertexEdgePairMatrix_apply_zero, vertexEdgePairMatrix_apply_one, Finset.sum_add_distrib]
  congr 1 <;> refine Finset.sum_congr rfl fun e _ ↦ ?_ <;>
    simp [eq_comm]

/-- Implicit transpose `SpMV` identity for `O` at bit `0`: `(Oᵀ *ᵥ y) (e, 0) = y (r e)`. -/
theorem transpose_vertexEdgePairMatrix_mulVec_zero {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (r c : G.edgeSet → V) (y : V → ℝ) (e : G.edgeSet) :
    ((vertexEdgePairMatrix G r c)ᵀ *ᵥ y) (e, 0) = y (r e) := by
  simp [Matrix.mulVec, dotProduct]

/-- Implicit transpose `SpMV` identity for `O` at bit `1`: `(Oᵀ *ᵥ y) (e, 1) = y (c e)`. -/
theorem transpose_vertexEdgePairMatrix_mulVec_one {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (r c : G.edgeSet → V) (y : V → ℝ) (e : G.edgeSet) :
    ((vertexEdgePairMatrix G r c)ᵀ *ᵥ y) (e, 1) = y (c e) := by
  simp [Matrix.mulVec, dotProduct]

/-- Equivalence between the `(W, O)` linear-algebraic feasibility formulation and
`IsDualDSFeasible G D` for any valid edge-endpoint maps `r, c`. -/
theorem densestLinalg_feasible_iff_dualDS {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {r c : G.edgeSet → V}
    (hrc : ∀ e : G.edgeSet, (e : Sym2 V) = s(r e, c e)) {D : ℝ} :
    (∃ w : G.edgeSet × Fin 2 → ℝ,
        (∀ p, 0 ≤ w p) ∧
          (∀ e : G.edgeSet, 1 ≤ (interweavedIdentity G.edgeSet *ᵥ w) e) ∧
          ∀ u : V, (vertexEdgePairMatrix G r c *ᵥ w) u ≤ D) ↔
      ∃ z : V → G.edgeSet → ℝ, IsDualDSFeasible G D z := by
  have hne : ∀ e : G.edgeSet, r e ≠ c e := fun e ↦ by
    have hadj : G.Adj (r e) (c e) := by
      have hmem := e.2
      rwa [hrc e, SimpleGraph.mem_edgeSet] at hmem
    exact G.ne_of_adj hadj
  have hfilt : ∀ e : G.edgeSet,
      Finset.univ.filter (fun u : V ↦ u ∈ (e : Sym2 V)) = {r e, c e} := fun e ↦ by
    ext u
    simp [hrc e]
  constructor
  · rintro ⟨w, hw0, hW, hO⟩
    let z : V → G.edgeSet → ℝ := fun u e ↦
      (if r e = u then w (e, 0) else 0) + (if c e = u then w (e, 1) else 0)
    refine ⟨z, fun u e ↦ ?_, fun u e hnot ↦ ?_, fun e ↦ ?_, fun u ↦ ?_⟩
    · dsimp only [z]
      exact add_nonneg (by split_ifs; exacts [hw0 (e, 0), le_rfl])
        (by split_ifs; exacts [hw0 (e, 1), le_rfl])
    · rw [hrc e, Sym2.mem_iff, not_or] at hnot
      rcases hnot with ⟨hur, huc⟩
      simp [z, Ne.symm hur, Ne.symm huc]
    · rw [hfilt e, Finset.sum_pair (hne e)]
      have hzr : z (r e) e = w (e, 0) := by simp [z, (hne e).symm]
      have hzc : z (c e) e = w (e, 1) := by simp [z, hne e]
      rw [hzr, hzc, ← interweavedIdentity_mulVec]
      exact hW e
    · have hz_sum : (∑ e : G.edgeSet, z u e) = (vertexEdgePairMatrix G r c *ᵥ w) u := by
        rw [vertexEdgePairMatrix_mulVec, ← Finset.sum_add_distrib]
      exact hz_sum ▸ hO u
  · rintro ⟨z, hz⟩
    let w : G.edgeSet × Fin 2 → ℝ := fun p ↦
      if p.2 = 0 then z (r p.1) p.1 else z (c p.1) p.1
    refine ⟨w, fun ⟨e, b⟩ ↦ ?_, fun e ↦ ?_, fun u ↦ ?_⟩
    · fin_cases b <;> simp [w, hz.1]
    · rw [interweavedIdentity_mulVec]
      have hcov := hz.2.2.1 e
      rw [hfilt e, Finset.sum_pair (hne e)] at hcov
      simpa [w] using hcov
    · rw [vertexEdgePairMatrix_mulVec, ← Finset.sum_add_distrib]
      have hcongr : (∑ e : G.edgeSet,
          ((if r e = u then w (e, 0) else 0) + (if c e = u then w (e, 1) else 0))) =
          ∑ e : G.edgeSet, z u e := by
        refine Finset.sum_congr rfl fun e _ ↦ ?_
        by_cases hur : r e = u
        · subst hur
          simp [w, (hne e).symm]
        · by_cases huc : c e = u
          · subst huc
            simp [w, hur]
          · have hnot : u ∉ (e : Sym2 V) := by
              rw [hrc e, Sym2.mem_iff, not_or]
              exact ⟨Ne.symm hur, Ne.symm huc⟩
            simp [w, hur, huc, hz.2.1 u e hnot]
      exact hcongr ▸ hz.2.2.2 u

/-- Equivalence between normalized mixed packing-covering feasibility
`IsMixedPCFeasible (D⁻¹ • O) W w` and the `(W, O)` densest-subgraph linear constraints for `0 < D`.
-/
theorem densestLinalg_iff_isMixedPCFeasible {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (r c : G.edgeSet → V) {D : ℝ} (hD : 0 < D)
    {w : G.edgeSet × Fin 2 → ℝ} :
    IsMixedPCFeasible (D⁻¹ • vertexEdgePairMatrix G r c) (interweavedIdentity G.edgeSet) w ↔
      (∀ p, 0 ≤ w p) ∧ (∀ u : V, (vertexEdgePairMatrix G r c *ᵥ w) u ≤ D) ∧
        ∀ e : G.edgeSet, 1 ≤ (interweavedIdentity G.edgeSet *ᵥ w) e := by
  rw [isMixedPCFeasible_iff]
  refine and_congr Iff.rfl (and_congr (forall_congr' fun u ↦ ?_) Iff.rfl)
  rw [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, inv_mul_le_iff₀ hD, mul_one]

/-- Binary-search reduction to normalized mixed packing-covering feasibility: for `0 < D`, the
normalized mixed packing-covering LP `(D⁻¹ • O, W)` is feasible iff `G.maximalDensity ≤ D`. -/
theorem exists_isMixedPCFeasible_densest_iff_maximalDensity_le {V : Type*} [Fintype V] [Nonempty V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {r c : G.edgeSet → V}
    (hrc : ∀ e : G.edgeSet, (e : Sym2 V) = s(r e, c e)) {D : ℝ} (hD : 0 < D) :
    (∃ w : G.edgeSet × Fin 2 → ℝ,
        IsMixedPCFeasible (D⁻¹ • vertexEdgePairMatrix G r c) (interweavedIdentity G.edgeSet) w) ↔
      G.maximalDensity ≤ D := by
  have h1 : (∃ w : G.edgeSet × Fin 2 → ℝ,
        IsMixedPCFeasible (D⁻¹ • vertexEdgePairMatrix G r c) (interweavedIdentity G.edgeSet) w) ↔
      ∃ w : G.edgeSet × Fin 2 → ℝ,
        (∀ p, 0 ≤ w p) ∧
          (∀ e : G.edgeSet, 1 ≤ (interweavedIdentity G.edgeSet *ᵥ w) e) ∧
          ∀ u : V, (vertexEdgePairMatrix G r c *ᵥ w) u ≤ D := by
    refine exists_congr fun w ↦ ?_
    rw [densestLinalg_iff_isMixedPCFeasible r c hD]
    tauto
  rw [h1, densestLinalg_feasible_iff_dualDS hrc, dualDS_feasible_iff_maximalDensity_le]

/-! ### 4. Concrete Diamond-Graph Witness (`K₄` Minus One Edge on `Fin 4`) -/

/-- The 4-vertex, 5-edge diamond graph on `Fin 4` (`K₄` minus the single edge `{0, 3}`), whose
unique densest subgraph is the full 4-vertex graph with density `5 / 4`. -/
def diamondGraphFin4 : SimpleGraph (Fin 4) where
  Adj u v := u ≠ v ∧ ¬((u = 0 ∧ v = 3) ∨ (u = 3 ∧ v = 0))
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, fun hor ↦ h.2 (by tauto)⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

instance instDecidableRelDiamondGraphFin4Adj : DecidableRel diamondGraphFin4.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (u ≠ v ∧ ¬((u = 0 ∧ v = 3) ∨ (u = 3 ∧ v = 0))))

/-- The diamond graph on `Fin 4` has exactly `5` edges. -/
theorem card_edgeFinset_diamondGraphFin4 : #diamondGraphFin4.edgeFinset = 5 := by
  decide

/-- The maximal subgraph density of `diamondGraphFin4` is `5 / 4`. -/
theorem maximalDensity_diamondGraphFin4 : diamondGraphFin4.maximalDensity = 5 / 4 := by
  refine le_antisymm ?_ ?_
  · rw [SimpleGraph.maximalDensity_le_iff (by norm_num : (0 : ℝ) ≤ 5 / 4)]
    have hnat : ∀ S : Finset (Fin 4),
        4 * #(diamondGraphFin4.edgeFinset.filter (· ∈ S.sym2)) ≤ 5 * #S := by
      decide
    intro S hS
    have hSpos : (0 : ℝ) < (#S : ℝ) := Nat.cast_pos.mpr hS.card_pos
    rw [ncard_edgeSet_induce_eq_card_filter_sym2, div_le_div_iff₀ hSpos (by norm_num)]
    have hcast : (4 : ℝ) * (#(diamondGraphFin4.edgeFinset.filter (· ∈ S.sym2)) : ℝ) ≤
        5 * (#S : ℝ) := by exact_mod_cast hnat S
    linarith
  · have hle := diamondGraphFin4.ncard_edgeSet_induce_div_le_maximalDensity
      (S := Finset.univ) Finset.univ_nonempty
    rw [ncard_edgeSet_induce_eq_card_filter_sym2] at hle
    have huniv : #(diamondGraphFin4.edgeFinset.filter
        (· ∈ (Finset.univ : Finset (Fin 4)).sym2)) = 5 := by
      decide
    have hcard : #(Finset.univ : Finset (Fin 4)) = 4 := by decide
    rw [huniv, hcard] at hle
    norm_num at hle
    exact hle

end Papers.arxiv_2307_03307
