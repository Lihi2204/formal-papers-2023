module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: G. Beretta, A. Torcinovich, M. Pelillo, "On
   generalized KKT points for the Motzkin-Straus program", arXiv:2305.08519 (v2),
   https://arxiv.org/abs/2305.08519, DOI: https://doi.org/10.1007/s10898-024-01457-2. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import Mathlib.Algebra.Order.Group.End
public import Mathlib.Combinatorics.SimpleGraph.Star
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Papers.arxiv_2305_08519.MotzkinStraus

/-!
# Automorphisms of Induced Support Subgraphs and Symmetrization of KKT Points

Formalizes Section 5 of `arXiv:2305.08519v2` (*On Generalized KKT Points for the Motzkin-Straus
Program* by Beretta, Torcinovich, and Pelillo) under standard Lean axioms:

1. **Non-characteristic KKT witness on the cherry graph (`Papers.arxiv_2305_08519`)**:
   explicit KKT point `Papers.arxiv_2305_08519.cherryKKTPoint` (`(1/4, 1/4, 1/2)`) at `c = 0` on
   `starGraph (2 : Fin 3)`, midpoint identity `cherryKKTPoint_eq_midpoint` (`Fig1.pdf`),
   verification that it has full support and is not a characteristic vector, and invariance under
   the leaf-swapping automorphism `Papers.arxiv_2305_08519.cherrySwapAut`.
2. **Pullback and group averaging along induced-subgraph automorphisms**:
   pullback `Papers.arxiv_2305_08519.pullbackInduceAut` extending an automorphism of
   `G.induce (S : Set V)` by zero outside `S`, payoff equivariance on `S`, preservation of
   `simplexFace`, `simplexRelInt`, and `gkktSet`, subgroup average
   `Papers.arxiv_2305_08519.symmetrizeGKKT`, and existence of `ℋ`-invariant generalized KKT
   points with prescribed support.
3. **Support realizability and obstructions**:
   membership `charVec S ∈ gkktSet G c` whenever `1 ≤ S.card ≤ 2`, non-existence of generalized KKT
   points with support `S' ∪ {i₁, i₂, i₃}` at `c = 1` and `c = 0` under strict neighborhood
   dominance (including the `S' ⊆ (↑{i₁, i₂, i₃})ᶜ` wrapper
   `not_exists_mem_gkktSet_one_and_zero_of_neighbor_sub_sdiff`), and existence of generalized KKT
   points with any nonempty support `S` outside a bounded closed interval `[a, b]`.
4. **Principal submatrix non-eigenvalue uniqueness and partition invariance**:
   uniqueness of generalized KKT points with support `S` when `-c` is not an eigenvalue of the
   principal adjacency submatrix `A[S, S]`, invariance of both coordinates and every class of
   `inducedPartition x` under all automorphisms of `G.induce (suppFinset x : Set V)`, and
   `ℤ`-orbit refinement (`aut_zpow_mem_part_inducedPartition_of_mem_gkktSet` and
   `range_zpow_subset_part_inducedPartition_of_mem_gkktSet`).

## Main declarations

* `Papers.arxiv_2305_08519.cherryKKTPoint`,
  `Papers.arxiv_2305_08519.cherryKKTPoint_eq_midpoint`,
  `Papers.arxiv_2305_08519.cherrySwapAut`,
  `Papers.arxiv_2305_08519.cherryKKTPoint_mem_kktSet_zero`,
  `Papers.arxiv_2305_08519.not_isCharVec_cherryKKTPoint`,
  `Papers.arxiv_2305_08519.cherryKKTPoint_cherrySwapAut`.
* `Papers.arxiv_2305_08519.pullbackInduceAut`, `Papers.arxiv_2305_08519.symmetrizeGKKT`,
  `Papers.arxiv_2305_08519.pullbackInduceAut_mem_gkktSet`,
  `Papers.arxiv_2305_08519.symmetrizeGKKT_spec`,
  `Papers.arxiv_2305_08519.exists_mem_gkktSet_suppFinset_eq_and_aut_invariant`.
* `Papers.arxiv_2305_08519.charVec_mem_gkktSet_of_card_le_two`,
  `Papers.arxiv_2305_08519.not_exists_mem_gkktSet_one_of_adj`,
  `Papers.arxiv_2305_08519.not_exists_mem_gkktSet_zero_of_not_adj`,
  `Papers.arxiv_2305_08519.not_exists_mem_gkktSet_one_and_zero_of_neighbor_sub`,
  `Papers.arxiv_2305_08519.not_exists_mem_gkktSet_one_and_zero_of_neighbor_sub_sdiff`,
  `Papers.arxiv_2305_08519.exists_Icc_forall_notMem_exists_mem_gkktSet_suppFinset_eq`.
* `Papers.arxiv_2305_08519.adjMatrix_submatrix_coe_eq_induce_adjMatrix`,
  `Papers.arxiv_2305_08519.subsingleton_gkktSet_inter_simplexRelInt_of_not_hasEigenvalue`,
  `Papers.arxiv_2305_08519.aut_invariant_of_mem_kktSet`,
  `Papers.arxiv_2305_08519.inducedPartition_part_invariant_of_mem_kktSet`,
  `Papers.arxiv_2305_08519.aut_invariant_of_mem_gkktSet`,
  `Papers.arxiv_2305_08519.inducedPartition_part_invariant_of_mem_gkktSet`,
  `Papers.arxiv_2305_08519.aut_zpow_mem_part_inducedPartition_of_mem_gkktSet`,
  `Papers.arxiv_2305_08519.range_zpow_subset_part_inducedPartition_of_mem_gkktSet`.

## Source correspondence

Corresponds to `0_main.tex` (Section 5, lines 484–615):
* `\label{fig:cherry}` (`Fig1.pdf`, lines 485–494): `cherryKKTPoint`, `cherryKKTPoint_eq_midpoint`,
  `cherrySwapAut`, `cherryKKTPoint_mem_kktSet_zero`, `not_isCharVec_cherryKKTPoint`,
  `suppFinset_cherryKKTPoint`, `cherrySwapAut_ne_one`, `cherryKKTPoint_cherrySwapAut`.
* `\label{lem:symmetrize}` (Lemma 1, lines 495–533; formerly `\label{thm:symmetry}`):
  `pullbackInduceAut`, `msMatrix_mulVec_pullbackInduceAut_of_mem`, `pullbackInduceAut_mem_gkktSet`,
  `symmetrizeGKKT`, `symmetrizeGKKT_spec`, `exists_mem_gkktSet_suppFinset_eq_and_aut_invariant`,
  `exists_mem_gkktSet_suppFinset_eq_and_aut_invariant_of_eq`, `charVec_mem_gkktSet_of_card_le_two`.
* `\label{def:induced-partition}` (Definition 4, lines 535–541) & `\label{thm:nuovo_symmetry}`
  (Theorem 2, lines 545–565; formerly `\label{cor:symmetry}`):
  `adjMatrix_submatrix_coe_eq_induce_adjMatrix`,
  `subsingleton_gkktSet_inter_simplexRelInt_of_not_hasEigenvalue`, `aut_invariant_of_mem_kktSet`,
  `inducedPartition_part_invariant_of_mem_kktSet`, `aut_invariant_of_mem_gkktSet`,
  `inducedPartition_part_invariant_of_mem_gkktSet`,
  `aut_zpow_mem_part_inducedPartition_of_mem_gkktSet`,
  `range_zpow_subset_part_inducedPartition_of_mem_gkktSet`.
* `\label{prop:support-c-0-1}` (Proposition 7, lines 567–591): `not_exists_mem_gkktSet_one_of_adj`,
  `not_exists_mem_gkktSet_zero_of_not_adj`, `not_exists_mem_gkktSet_one_and_zero_of_neighbor_sub`,
  `not_exists_mem_gkktSet_one_and_zero_of_neighbor_sub_sdiff`.
* `\label{prop:support-c-big}` (Proposition 8, lines 597–613):
  `exists_Icc_forall_notMem_exists_mem_gkktSet_suppFinset_eq`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2305_08519

open SimpleGraph Function
open scoped Finset Matrix

/-! ### 1. Non-Characteristic KKT Point on the Cherry Graph -/

section CherryGraph

/-- The point `(1/4, 1/4, 1/2)` in the 3-vertex standard simplex serving as a non-characteristic KKT
point at `c = 0` for the cherry graph `starGraph (2 : Fin 3)`. -/
@[expose] noncomputable def cherryKKTPoint : Fin 3 → ℝ :=
  fun i ↦ if i = 2 then 1 / 2 else 1 / 4

theorem cherryKKTPoint_def :
    cherryKKTPoint = fun i : Fin 3 ↦ if i = 2 then 1 / 2 else 1 / 4 := rfl

@[simp, grind =]
theorem cherryKKTPoint_apply (i : Fin 3) :
    cherryKKTPoint i = if i = 2 then 1 / 2 else 1 / 4 := rfl

/-- `cherryKKTPoint` is the midpoint `(1/2) x^{{0,2}} + (1/2) x^{{1,2}}` (`Fig1.pdf`). -/
theorem cherryKKTPoint_eq_midpoint :
    cherryKKTPoint =
      (1 / 2 : ℝ) • charVec ({0, 2} : Finset (Fin 3)) +
        (1 / 2 : ℝ) • charVec ({1, 2} : Finset (Fin 3)) := by
  ext i
  fin_cases i <;> norm_num [cherryKKTPoint_apply, charVec_apply]

/-- `cherryKKTPoint` belongs to the standard simplex on `Fin 3`. -/
theorem cherryKKTPoint_mem_stdSimplexVec : cherryKKTPoint ∈ stdSimplexVec (Fin 3) := by
  rw [mem_stdSimplexVec_iff]
  refine ⟨fun i ↦ ?_, ?_⟩
  · fin_cases i <;> norm_num
  · rw [Fin.sum_univ_three]; norm_num

/-- `cherryKKTPoint` has full support `Finset.univ`. -/
@[simp]
theorem suppFinset_cherryKKTPoint : suppFinset cherryKKTPoint = Finset.univ := by
  ext i
  simp only [mem_suppFinset_iff, Finset.mem_univ, iff_true]
  fin_cases i <;> norm_num

/-- `cherryKKTPoint` is not a characteristic vector of any nonempty subset of `Fin 3`. -/
theorem not_isCharVec_cherryKKTPoint : ¬ IsCharVec cherryKKTPoint := by
  rw [isCharVec_iff_const_on_suppFinset cherryKKTPoint_mem_stdSimplexVec]
  rintro ⟨a, ha⟩
  have h0 : cherryKKTPoint 0 = a := ha 0 (by simp)
  have h2 : cherryKKTPoint 2 = a := ha 2 (by simp)
  norm_num at h0 h2
  linarith

/-- `cherryKKTPoint` is a KKT point at `c = 0` for the cherry graph `starGraph (2 : Fin 3)`. -/
theorem cherryKKTPoint_mem_kktSet_zero :
    cherryKKTPoint ∈ kktSet (starGraph (2 : Fin 3)) 0 := by
  refine gkktSet_inter_simplexRelInt_univ_subset_kktSet (starGraph (2 : Fin 3)) 0 ⟨?_, ?_⟩
  · rw [mem_gkktSet_iff_exists_const (starGraph (2 : Fin 3))]
    refine ⟨cherryKKTPoint_mem_stdSimplexVec, 1 / 2, fun i _ ↦ ?_⟩
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    fin_cases i <;> norm_num [msMatrix_apply, cherryKKTPoint_apply, starGraph_adj]
  · exact mem_simplexRelInt_iff.mpr ⟨cherryKKTPoint_mem_stdSimplexVec, suppFinset_cherryKKTPoint⟩

/-- The leaf-swapping automorphism of the cherry graph `starGraph (2 : Fin 3)` exchanging `0` and
`1` while fixing the center `2`. -/
@[expose] def cherrySwapAut : starGraph (2 : Fin 3) ≃g starGraph (2 : Fin 3) where
  toEquiv := Equiv.swap 0 1
  map_rel_iff' := by
    intro a b
    fin_cases a <;> fin_cases b <;> decide

theorem cherrySwapAut_def :
    cherrySwapAut.toEquiv = Equiv.swap (0 : Fin 3) 1 := rfl

@[simp, grind =]
theorem cherrySwapAut_apply (i : Fin 3) :
    cherrySwapAut i = Equiv.swap 0 1 i := rfl

/-- The leaf-swapping automorphism `cherrySwapAut` is nontrivial. -/
theorem cherrySwapAut_ne_one : cherrySwapAut ≠ 1 := by
  intro h
  have h0 : cherrySwapAut 0 = (1 : starGraph (2 : Fin 3) ≃g starGraph (2 : Fin 3)) 0 :=
    congrArg (fun σ ↦ σ 0) h
  revert h0
  decide

/-- `cherryKKTPoint` is invariant under pullback by `cherrySwapAut`. -/
theorem cherryKKTPoint_cherrySwapAut (i : Fin 3) :
    cherryKKTPoint (cherrySwapAut i) = cherryKKTPoint i := by
  fin_cases i <;> simp [Equiv.swap_apply_def]

end CherryGraph

/-! ### 2. Pullback and Group Averaging Along Induced-Subgraph Automorphisms -/

section PullbackDefs

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}

/-- Pullback `σ^* x` of `x : V → ℝ` along an automorphism `σ` of `G.induce (S : Set V)`, defined by
`(σ^* x) i = x (σ ⟨i, hi⟩)` for `i ∈ S` and `0` outside `S`. -/
@[expose] def pullbackInduceAut {S : Finset V}
    (σ : G.induce (S : Set V) ≃g G.induce (S : Set V)) (x : V → ℝ) : V → ℝ :=
  fun i ↦ if hi : i ∈ S then x (σ ⟨i, hi⟩) else 0

theorem pullbackInduceAut_def {S : Finset V}
    (σ : G.induce (S : Set V) ≃g G.induce (S : Set V)) (x : V → ℝ) :
    pullbackInduceAut σ x = fun i ↦ if hi : i ∈ S then x (σ ⟨i, hi⟩) else 0 := rfl

@[simp, grind =]
theorem pullbackInduceAut_apply {S : Finset V}
    (σ : G.induce (S : Set V) ≃g G.induce (S : Set V)) (x : V → ℝ) (i : V) :
    pullbackInduceAut σ x i = if hi : i ∈ S then x (σ ⟨i, hi⟩) else 0 := rfl

theorem pullbackInduceAut_of_mem {S : Finset V}
    (σ : G.induce (S : Set V) ≃g G.induce (S : Set V)) (x : V → ℝ) {i : V} (hi : i ∈ S) :
    pullbackInduceAut σ x i = x (σ ⟨i, hi⟩) := by simp [hi]

theorem pullbackInduceAut_of_notMem {S : Finset V}
    (σ : G.induce (S : Set V) ≃g G.induce (S : Set V)) (x : V → ℝ) {i : V} (hi : i ∉ S) :
    pullbackInduceAut σ x i = 0 := by simp [hi]

theorem pullbackInduceAut_coe {S : Finset V}
    (σ : G.induce (S : Set V) ≃g G.induce (S : Set V)) (x : V → ℝ) (u : ↥(S : Set V)) :
    pullbackInduceAut σ x u = x (σ u) := by simp

theorem pullbackInduceAut_one {S : Finset V} (x : V → ℝ) :
    pullbackInduceAut (1 : G.induce (S : Set V) ≃g G.induce (S : Set V)) x =
      fun i ↦ if i ∈ S then x i else 0 := by
  ext i
  by_cases hi : i ∈ S <;> simp [hi]

/-- Contravariant composition law `σ^* (τ^* x) = (τ * σ)^* x` for `pullbackInduceAut`. -/
theorem pullbackInduceAut_mul {S : Finset V}
    (σ τ : G.induce (S : Set V) ≃g G.induce (S : Set V)) (x : V → ℝ) :
    pullbackInduceAut σ (pullbackInduceAut τ x) = pullbackInduceAut (τ * σ) x := by
  ext i
  by_cases hi : i ∈ S
  · simp [hi, RelIso.mul_apply]
  · simp [hi]

private lemma pullbackInduceAut_smul {S : Finset V}
    (σ : G.induce (S : Set V) ≃g G.induce (S : Set V)) (r : ℝ) (x : V → ℝ) :
    pullbackInduceAut σ (r • x) = r • pullbackInduceAut σ x := by
  ext i
  by_cases hi : i ∈ S <;> simp [hi]

private lemma pullbackInduceAut_sum {ι : Type*} {S : Finset V}
    (σ : G.induce (S : Set V) ≃g G.induce (S : Set V)) (s : Finset ι) (f : ι → V → ℝ) :
    pullbackInduceAut σ (∑ a ∈ s, f a) = ∑ a ∈ s, pullbackInduceAut σ (f a) := by
  ext i
  by_cases hi : i ∈ S <;> simp [hi]

/-- Group average `|ℋ|⁻¹ • ∑ σ ∈ ℋ, pullbackInduceAut σ x` of `x : V → ℝ` over a subgroup `ℋ` of
automorphisms of `G.induce (S : Set V)`. -/
@[expose] noncomputable def symmetrizeGKKT {S : Finset V}
    (ℋ : Subgroup (G.induce (S : Set V) ≃g G.induce (S : Set V))) (x : V → ℝ) : V → ℝ :=
  have : Finite (G.induce (S : Set V) ≃g G.induce (S : Set V)) :=
    Finite.of_injective RelIso.toEquiv RelIso.toEquiv_injective
  let _ : Fintype ↥ℋ := Fintype.ofFinite ↥ℋ
  (Fintype.card ↥ℋ : ℝ)⁻¹ • ∑ σ : ↥ℋ, pullbackInduceAut σ.1 x

theorem symmetrizeGKKT_def {S : Finset V}
    (ℋ : Subgroup (G.induce (S : Set V) ≃g G.induce (S : Set V))) (x : V → ℝ) :
    symmetrizeGKKT ℋ x =
      have : Finite (G.induce (S : Set V) ≃g G.induce (S : Set V)) :=
        Finite.of_injective RelIso.toEquiv RelIso.toEquiv_injective
      let _ : Fintype ↥ℋ := Fintype.ofFinite ↥ℋ
      (Fintype.card ↥ℋ : ℝ)⁻¹ • ∑ σ : ↥ℋ, pullbackInduceAut σ.1 x := rfl

theorem symmetrizeGKKT_eq_sum {S : Finset V}
    (ℋ : Subgroup (G.induce (S : Set V) ≃g G.induce (S : Set V))) [Fintype ↥ℋ] (x : V → ℝ) :
    symmetrizeGKKT ℋ x = (Fintype.card ↥ℋ : ℝ)⁻¹ • ∑ σ : ↥ℋ, pullbackInduceAut σ.1 x := by
  rw [symmetrizeGKKT_def]
  congr!

theorem symmetrizeGKKT_of_notMem {S : Finset V}
    (ℋ : Subgroup (G.induce (S : Set V) ≃g G.induce (S : Set V))) (x : V → ℝ) {i : V}
    (hi : i ∉ S) : symmetrizeGKKT ℋ x i = 0 := by
  rw [symmetrizeGKKT_def]
  simp [hi]

/-- Right-translation invariance `τ^* (symmetrizeGKKT ℋ x) = symmetrizeGKKT ℋ x` for every `τ ∈ ℋ`.
-/
theorem pullbackInduceAut_symmetrizeGKKT {S : Finset V}
    (ℋ : Subgroup (G.induce (S : Set V) ≃g G.induce (S : Set V))) (x : V → ℝ)
    {τ : G.induce (S : Set V) ≃g G.induce (S : Set V)} (hτ : τ ∈ ℋ) :
    pullbackInduceAut τ (symmetrizeGKKT ℋ x) = symmetrizeGKKT ℋ x := by
  have : Finite (G.induce (S : Set V) ≃g G.induce (S : Set V)) :=
    Finite.of_injective RelIso.toEquiv RelIso.toEquiv_injective
  let _ : Fintype ↥ℋ := Fintype.ofFinite ↥ℋ
  rw [symmetrizeGKKT_eq_sum ℋ x, pullbackInduceAut_smul, pullbackInduceAut_sum]
  congr 1
  calc
    ∑ σ : ↥ℋ, pullbackInduceAut τ (pullbackInduceAut σ.1 x)
        = ∑ σ : ↥ℋ, pullbackInduceAut ((σ * ⟨τ, hτ⟩ : ↥ℋ).1) x :=
          Finset.sum_congr rfl fun σ _ ↦ pullbackInduceAut_mul τ σ.1 x
    _ = ∑ ρ : ↥ℋ, pullbackInduceAut ρ.1 x :=
          Equiv.sum_comp (Equiv.mulRight (⟨τ, hτ⟩ : ↥ℋ)) fun ρ : ↥ℋ ↦ pullbackInduceAut ρ.1 x

/-- Coordinate invariance `(symmetrizeGKKT ℋ x) (σ u) = (symmetrizeGKKT ℋ x) u` for all `u ∈ S` and
`σ ∈ ℋ`. -/
theorem symmetrizeGKKT_aut_invariant {S : Finset V}
    (ℋ : Subgroup (G.induce (S : Set V) ≃g G.induce (S : Set V))) (x : V → ℝ)
    (u : ↥(S : Set V)) {σ : G.induce (S : Set V) ≃g G.induce (S : Set V)} (hσ : σ ∈ ℋ) :
    symmetrizeGKKT ℋ x (σ u) = symmetrizeGKKT ℋ x u := by
  rw [← pullbackInduceAut_coe σ (symmetrizeGKKT ℋ x) u,
    pullbackInduceAut_symmetrizeGKKT ℋ x hσ]

end PullbackDefs

section PullbackSimplex

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

/-- Pulling back a vector `x` with `suppFinset x = S` along an automorphism of
`G.induce (S : Set V)` preserves its support `S`. -/
theorem suppFinset_pullbackInduceAut {S : Finset V}
    (σ : G.induce (S : Set V) ≃g G.induce (S : Set V)) {x : V → ℝ} (hsupp : suppFinset x = S) :
    suppFinset (pullbackInduceAut σ x) = S := by
  ext i
  rw [mem_suppFinset_iff]
  by_cases hi : i ∈ S
  · simp only [pullbackInduceAut_of_mem σ x hi, hi, iff_true]
    exact mem_suppFinset_iff.mp (hsupp.symm ▸ (σ ⟨i, hi⟩).2)
  · simp [hi]

@[simp]
theorem suppFinset_pullbackInduceAut_suppFinset {x : V → ℝ}
    (σ : G.induce (suppFinset x : Set V) ≃g G.induce (suppFinset x : Set V)) :
    suppFinset (pullbackInduceAut σ x) = suppFinset x :=
  suppFinset_pullbackInduceAut σ rfl

/-- `pullbackInduceAut σ` preserves the simplex face `simplexFace S`. -/
theorem pullbackInduceAut_mem_simplexFace {S : Finset V}
    (σ : G.induce (S : Set V) ≃g G.induce (S : Set V)) {x : V → ℝ} (hx : x ∈ simplexFace S) :
    pullbackInduceAut σ x ∈ simplexFace S := by
  have hxs : x ∈ stdSimplexVec V := simplexFace_subset_stdSimplexVec S hx
  refine mem_simplexFace_iff_eq_zero.mpr ⟨mem_stdSimplexVec_iff.mpr ⟨fun i ↦ ?_, ?_⟩, ?_⟩
  · by_cases hi : i ∈ S
    · rw [pullbackInduceAut_of_mem σ x hi]
      exact nonneg_of_mem_stdSimplexVec hxs _
    · simp [hi]
  · calc
      ∑ i : V, pullbackInduceAut σ x i
          = ∑ i ∈ S, pullbackInduceAut σ x i :=
            (Finset.sum_subset (Finset.subset_univ S) fun i _ hi ↦
              pullbackInduceAut_of_notMem σ x hi).symm
      _ = ∑ u : ↥(S : Set V), x (σ u) := by
            rw [← Finset.sum_coe_sort S]
            exact Finset.sum_congr rfl fun u _ ↦ pullbackInduceAut_of_mem σ x u.2
      _ = ∑ u : ↥(S : Set V), x u := Equiv.sum_comp σ.toEquiv fun u : ↥(S : Set V) ↦ x u
      _ = ∑ i ∈ S, x i := Finset.sum_coe_sort S x
      _ = 1 := sum_simplexFace_eq_one hx
  · exact fun i hi ↦ pullbackInduceAut_of_notMem σ x hi

/-- `pullbackInduceAut σ` preserves the open simplex face `simplexRelInt S`. -/
theorem pullbackInduceAut_mem_simplexRelInt {S : Finset V}
    (σ : G.induce (S : Set V) ≃g G.induce (S : Set V)) {x : V → ℝ} (hx : x ∈ simplexRelInt S) :
    pullbackInduceAut σ x ∈ simplexRelInt S := by
  have hface : pullbackInduceAut σ x ∈ simplexFace S :=
    pullbackInduceAut_mem_simplexFace σ (simplexRelInt_subset_simplexFace S hx)
  exact mem_simplexRelInt_iff.mpr
    ⟨simplexFace_subset_stdSimplexVec S hface,
      suppFinset_pullbackInduceAut σ (mem_simplexRelInt_iff.mp hx).2⟩

/-- `symmetrizeGKKT ℋ` preserves the open simplex face `simplexRelInt S`. -/
theorem symmetrizeGKKT_mem_simplexRelInt {S : Finset V}
    (ℋ : Subgroup (G.induce (S : Set V) ≃g G.induce (S : Set V))) {x : V → ℝ}
    (hx : x ∈ simplexRelInt S) : symmetrizeGKKT ℋ x ∈ simplexRelInt S := by
  have : Finite (G.induce (S : Set V) ≃g G.induce (S : Set V)) :=
    Finite.of_injective RelIso.toEquiv RelIso.toEquiv_injective
  let _ : Fintype ↥ℋ := Fintype.ofFinite ↥ℋ
  rw [symmetrizeGKKT_eq_sum ℋ x, Finset.smul_sum]
  refine (convex_simplexRelInt S).sum_mem (fun _ _ ↦ by positivity) ?_
    (fun σ _ ↦ pullbackInduceAut_mem_simplexRelInt σ.1 hx)
  simp

/-- Group averaging preserves the support `S` when `x ∈ simplexRelInt S`. -/
theorem suppFinset_symmetrizeGKKT {S : Finset V}
    (ℋ : Subgroup (G.induce (S : Set V) ≃g G.induce (S : Set V))) {x : V → ℝ}
    (hx : x ∈ simplexRelInt S) : suppFinset (symmetrizeGKKT ℋ x) = S :=
  (mem_simplexRelInt_iff.mp (symmetrizeGKKT_mem_simplexRelInt ℋ hx)).2

end PullbackSimplex

/-! ### 3. Induced-Subgraph Symmetry Theorem and Support Obstructions / Realizability -/

section SymmetryHelpers

private lemma row_dom_on_S'_outside_triple {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (c : ℝ) {S' : Finset V} {i₁ i₂ j : V}
    (hS' : ∀ k ∈ S', G.Adj k i₁ → G.Adj k i₂) (hjS' : j ∈ S') (hji₁ : j ≠ i₁) (hji₂ : j ≠ i₂) :
    msMatrix G c i₁ j ≤ msMatrix G c i₂ j := by
  rw [msMatrix_apply_of_ne G c hji₁.symm, msMatrix_apply_of_ne G c hji₂.symm]
  by_cases hadj : G.Adj i₁ j
  · have hadj₂ : G.Adj i₂ j := (hS' j hjS' hadj.symm).symm
    simp [hadj, hadj₂]
  · by_cases hadj₂ : G.Adj i₂ j <;> simp [hadj, hadj₂]

private lemma adjMatrix_quadForm_bounds_of_mem_stdSimplexVec {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {x : V → ℝ} (hx : x ∈ stdSimplexVec V) :
    0 ≤ x ⬝ᵥ (G.adjMatrix ℝ *ᵥ x) ∧ x ⬝ᵥ (G.adjMatrix ℝ *ᵥ x) ≤ 1 := by
  have hnn : ∀ i, 0 ≤ x i := nonneg_of_mem_stdSimplexVec hx
  have hsum : ∑ i, x i = 1 := sum_eq_one_of_mem_stdSimplexVec hx
  constructor
  · refine Finset.sum_nonneg fun i _ ↦ mul_nonneg (hnn i) <| Finset.sum_nonneg fun j _ ↦ ?_
    by_cases hadj : G.Adj i j <;> simp [SimpleGraph.adjMatrix_apply, hadj, hnn j]
  · calc
      x ⬝ᵥ (G.adjMatrix ℝ *ᵥ x)
          = ∑ i, x i * ∑ j, G.adjMatrix ℝ i j * x j := rfl
      _ ≤ ∑ i, x i * ∑ j, x j := by
          refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (hnn i)
          refine Finset.sum_le_sum fun j _ ↦ ?_
          by_cases hadj : G.Adj i j <;> simp [SimpleGraph.adjMatrix_apply, hadj, hnn j]
      _ = 1 := by simp [hsum]

end SymmetryHelpers

section SymmetryAndSupport

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Payoff equivariance of `msMatrix G c` under `pullbackInduceAut σ` on `S` when
`suppFinset x ⊆ S`. -/
theorem msMatrix_mulVec_pullbackInduceAut_of_mem (c : ℝ) {S : Finset V}
    (σ : G.induce (S : Set V) ≃g G.induce (S : Set V)) {x : V → ℝ} (hsupp : suppFinset x ⊆ S)
    (u : ↥(S : Set V)) :
    (msMatrix G c *ᵥ pullbackInduceAut σ x) u = (msMatrix G c *ᵥ x) (σ u) := by
  have hentry : ∀ w : ↥(S : Set V), msMatrix G c u w = msMatrix G c (σ u) (σ w) := by
    intro w
    have hadj : G.Adj u w ↔ G.Adj (σ u) (σ w) := σ.map_rel_iff.symm
    have heq : ((u : V) = (w : V)) ↔ ((σ u : V) = (σ w : V)) := by
      rw [Subtype.coe_inj, Subtype.coe_inj, σ.injective.eq_iff]
    simp only [msMatrix_apply, hadj, heq]
  calc
    (msMatrix G c *ᵥ pullbackInduceAut σ x) u
        = ∑ j ∈ S, msMatrix G c u j * pullbackInduceAut σ x j := by
          refine (Finset.sum_subset (Finset.subset_univ S) fun j _ hjS ↦ ?_).symm
          rw [pullbackInduceAut_of_notMem σ x hjS, mul_zero]
    _ = ∑ w : ↥(S : Set V), msMatrix G c (σ u) (σ w) * x (σ w) := by
          rw [← Finset.sum_coe_sort S]
          refine Finset.sum_congr rfl fun w _ ↦ ?_
          rw [pullbackInduceAut_of_mem σ x w.2, hentry ⟨w.1, w.2⟩]
          rfl
    _ = ∑ w : ↥(S : Set V), msMatrix G c (σ u) w * x w :=
          Equiv.sum_comp σ.toEquiv fun w : ↥(S : Set V) ↦ msMatrix G c (σ u) w * x w
    _ = ∑ j ∈ S, msMatrix G c (σ u) j * x j :=
          Finset.sum_coe_sort S fun j ↦ msMatrix G c (σ u) j * x j
    _ = (msMatrix G c *ᵥ x) (σ u) := by
          refine Finset.sum_subset (Finset.subset_univ S) fun j _ hjS ↦ ?_
          simp [notMem_suppFinset_iff.mp fun hj ↦ hjS (hsupp hj)]

/-- Pulling back `x ∈ gkktSet G c` with `suppFinset x ⊆ S` along an automorphism of
`G.induce (S : Set V)` preserves membership in `gkktSet G c`. -/
theorem pullbackInduceAut_mem_gkktSet {c : ℝ} {S : Finset V}
    (σ : G.induce (S : Set V) ≃g G.induce (S : Set V)) {x : V → ℝ} (hx : x ∈ gkktSet G c)
    (hsupp : suppFinset x ⊆ S) : pullbackInduceAut σ x ∈ gkktSet G c := by
  obtain ⟨hxs, lam, hlam⟩ := (mem_gkktSet_iff_exists_const G).mp hx
  have hface : pullbackInduceAut σ x ∈ simplexFace S :=
    pullbackInduceAut_mem_simplexFace σ ⟨hxs, hsupp⟩
  refine (mem_gkktSet_iff_exists_const G).mpr ⟨simplexFace_subset_stdSimplexVec S hface, lam, ?_⟩
  intro i hi
  have hiS : i ∈ S := hface.2 hi
  have hσi : (σ ⟨i, hiS⟩ : V) ∈ suppFinset x := by
    rw [mem_suppFinset_iff, pullbackInduceAut_of_mem σ x hiS] at hi
    exact mem_suppFinset_iff.mpr hi
  rw [msMatrix_mulVec_pullbackInduceAut_of_mem G c σ hsupp ⟨i, hiS⟩]
  exact hlam (σ ⟨i, hiS⟩) hσi

/-- Group averaging `x ∈ gkktSet G c` with `suppFinset x = S` over any subgroup `ℋ` of
automorphisms of `G.induce (S : Set V)` produces an element of `gkktSet G c`. -/
theorem symmetrizeGKKT_mem_gkktSet {c : ℝ} {S : Finset V} {x : V → ℝ} (hx : x ∈ gkktSet G c)
    (hS : suppFinset x = S) (ℋ : Subgroup (G.induce (S : Set V) ≃g G.induce (S : Set V))) :
    symmetrizeGKKT ℋ x ∈ gkktSet G c := by
  have : Finite (G.induce (S : Set V) ≃g G.induce (S : Set V)) :=
    Finite.of_injective RelIso.toEquiv RelIso.toEquiv_injective
  let _ : Fintype ↥ℋ := Fintype.ofFinite ↥ℋ
  have hcard_pos : (0 : ℝ) < (Fintype.card ↥ℋ : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  obtain ⟨hxs, lam, hlam⟩ := (mem_gkktSet_iff_exists_const G).mp hx
  have hrel : symmetrizeGKKT ℋ x ∈ simplexRelInt S :=
    symmetrizeGKKT_mem_simplexRelInt ℋ ⟨hxs, hS⟩
  obtain ⟨hsym_s, hsym_supp⟩ := mem_simplexRelInt_iff.mp hrel
  refine (mem_gkktSet_iff_exists_const G).mpr ⟨hsym_s, lam, fun i hi ↦ ?_⟩
  have hiS : i ∈ S := hsym_supp ▸ hi
  rw [symmetrizeGKKT_eq_sum ℋ x, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul,
    Matrix.mulVec_sum, Finset.sum_apply]
  have hsum : ∑ σ : ↥ℋ, (msMatrix G c *ᵥ pullbackInduceAut σ.1 x) i =
      ∑ _σ : ↥ℋ, lam := by
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [msMatrix_mulVec_pullbackInduceAut_of_mem G c σ.1 hS.subset ⟨i, hiS⟩]
    exact hlam (σ.1 ⟨i, hiS⟩) (hS.symm ▸ (σ.1 ⟨i, hiS⟩).2)
  rw [hsum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ hcard_pos.ne', one_mul]

/-- Specification of `symmetrizeGKKT ℋ x` for `x ∈ gkktSet G c` with `suppFinset x = S`: it lies in
`gkktSet G c`, has support `S`, and is invariant under every `σ ∈ ℋ`. -/
theorem symmetrizeGKKT_spec {c : ℝ} {S : Finset V} {x : V → ℝ} (hx : x ∈ gkktSet G c)
    (hS : suppFinset x = S) (ℋ : Subgroup (G.induce (S : Set V) ≃g G.induce (S : Set V))) :
    symmetrizeGKKT ℋ x ∈ gkktSet G c ∧
      suppFinset (symmetrizeGKKT ℋ x) = S ∧
      ∀ (u : ↥(S : Set V)) (σ : G.induce (S : Set V) ≃g G.induce (S : Set V)),
        σ ∈ ℋ → symmetrizeGKKT ℋ x (σ u) = symmetrizeGKKT ℋ x u :=
  ⟨symmetrizeGKKT_mem_gkktSet G hx hS ℋ,
    suppFinset_symmetrizeGKKT ℋ ⟨mem_stdSimplexVec_of_mem_gkktSet G hx, hS⟩,
    fun u _ hσ ↦ symmetrizeGKKT_aut_invariant ℋ x u hσ⟩

/-- Given `x ∈ gkktSet G c` with `suppFinset x = S` and a subgroup `ℋ` of automorphisms of
`G.induce (S : Set V)`, there exists `xhat ∈ gkktSet G c` with support `S` fixed coordinatewise on
`S` by every `σ ∈ ℋ`. -/
theorem exists_mem_gkktSet_suppFinset_eq_and_aut_invariant_of_eq {c : ℝ} {S : Finset V} {x : V → ℝ}
    (hx : x ∈ gkktSet G c) (hS : suppFinset x = S)
    (ℋ : Subgroup (G.induce (S : Set V) ≃g G.induce (S : Set V))) :
    ∃ xhat ∈ gkktSet G c, suppFinset xhat = S ∧
      ∀ (u : ↥(S : Set V)) (σ : G.induce (S : Set V) ≃g G.induce (S : Set V)),
        σ ∈ ℋ → xhat (σ u) = xhat u :=
  ⟨symmetrizeGKKT ℋ x, symmetrizeGKKT_spec G hx hS ℋ⟩

/-- **Symmetrization of generalized KKT points**: for every `x ∈ gkktSet G c` and every subgroup
`ℋ` of automorphisms of `G.induce (suppFinset x : Set V)`, there exists `xhat ∈ gkktSet G c` with
`suppFinset xhat = suppFinset x` such that `xhat (σ u) = xhat u` for all `u ∈ suppFinset x` and
`σ ∈ ℋ`. -/
theorem exists_mem_gkktSet_suppFinset_eq_and_aut_invariant {c : ℝ} {x : V → ℝ}
    (hx : x ∈ gkktSet G c)
    (ℋ : Subgroup (G.induce (suppFinset x : Set V) ≃g G.induce (suppFinset x : Set V))) :
    ∃ xhat ∈ gkktSet G c, suppFinset xhat = suppFinset x ∧
      ∀ (u : ↥(suppFinset x : Set V))
        (σ : G.induce (suppFinset x : Set V) ≃g G.induce (suppFinset x : Set V)),
        σ ∈ ℋ → xhat (σ u) = xhat u :=
  exists_mem_gkktSet_suppFinset_eq_and_aut_invariant_of_eq G hx rfl ℋ

/-- Every nonempty vertex subset `S` of cardinality at most `2` has characteristic vector
`charVec S ∈ gkktSet G c` for every parameter `c : ℝ`. -/
theorem charVec_mem_gkktSet_of_card_le_two {S : Finset V} (hS : S.Nonempty) (hcard : S.card ≤ 2)
    (c : ℝ) : charVec S ∈ gkktSet G c := by
  rw [charVec_mem_gkktSet_iff G hS]
  simp only [SimpleGraph.IsRegularOfDegree]
  have hpos : 1 ≤ S.card := hS.card_pos
  interval_cases hsc : S.card
  · obtain ⟨i₀, hi₀⟩ := hS
    have hsub : Subsingleton ↥(S : Set V) :=
      Finset.card_le_one.mp hsc.le |> fun h ↦
        ⟨fun u w ↦ Subtype.ext (h u.1 u.2 w.1 w.2)⟩
    refine ⟨(G.induce (S : Set V)).degree ⟨i₀, hi₀⟩, fun u ↦ ?_⟩
    rw [Subsingleton.elim u ⟨i₀, hi₀⟩]
  · obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hsc
    let ua : ↥(({a, b} : Finset V) : Set V) := ⟨a, by simp⟩
    let ub : ↥(({a, b} : Finset V) : Set V) := ⟨b, by simp⟩
    have huab : ua ≠ ub := fun h ↦ hab (congrArg Subtype.val h)
    have huniv : ∀ u : ↥(({a, b} : Finset V) : Set V), u = ua ∨ u = ub := by
      rintro ⟨v, hv⟩
      rcases Finset.mem_insert.mp hv with rfl | hvb
      · exact Or.inl rfl
      · exact Or.inr (Subtype.ext (Finset.mem_singleton.mp hvb))
    have hdeg_eq : (G.induce (({a, b} : Finset V) : Set V)).degree ua =
        (G.induce (({a, b} : Finset V) : Set V)).degree ub := by
      let H := G.induce (({a, b} : Finset V) : Set V)
      rw [← H.card_neighborFinset_eq_degree, ← H.card_neighborFinset_eq_degree]
      by_cases hadj : G.Adj a b
      · have hna : H.neighborFinset ua = {ub} := by
          ext u; rcases huniv u with rfl | rfl <;> simp [H, ua, ub, huab, hadj]
        have hnb : H.neighborFinset ub = {ua} := by
          ext u; rcases huniv u with rfl | rfl <;> simp [H, ua, ub, huab.symm, hadj.symm]
        rw [hna, hnb]; simp
      · have hna : H.neighborFinset ua = ∅ := by
          ext u; rcases huniv u with rfl | rfl <;> simp [H, ua, ub, hadj]
        have hnb : H.neighborFinset ub = ∅ := by
          ext u; rcases huniv u with rfl | rfl <;> simp [H, ua, ub, mt Adj.symm hadj]
        rw [hna, hnb]
    refine ⟨(G.induce (({a, b} : Finset V) : Set V)).degree ua, fun u ↦ ?_⟩
    rcases huniv u with rfl | rfl
    · rfl
    · exact hdeg_eq.symm

private lemma not_exists_mem_gkktSet_of_row_dom {c : ℝ} {S : Finset V} {i₁ i₂ i₃ : V}
    (hi₁ : i₁ ∈ S) (hi₂ : i₂ ∈ S) (hi₃ : i₃ ∈ S)
    (hle : ∀ j ∈ S, msMatrix G c i₁ j ≤ msMatrix G c i₂ j)
    (hlt : msMatrix G c i₁ i₃ < msMatrix G c i₂ i₃) :
    ¬ ∃ x ∈ gkktSet G c, suppFinset x = S := by
  rintro ⟨x, hx, hsupp⟩
  obtain ⟨hxs, hconst⟩ := (mem_gkktSet_iff G).mp hx
  have heq : (msMatrix G c *ᵥ x) i₂ - (msMatrix G c *ᵥ x) i₁ = 0 := by
    rw [hconst i₂ (hsupp ▸ hi₂), hconst i₁ (hsupp ▸ hi₁), sub_self]
  have hsum : (msMatrix G c *ᵥ x) i₂ - (msMatrix G c *ᵥ x) i₁ =
      ∑ j ∈ S, (msMatrix G c i₂ j - msMatrix G c i₁ j) * x j := by
    have hzero : ∀ j ∉ S, x j = 0 := fun j hjS ↦ notMem_suppFinset_iff.mp (hsupp ▸ hjS)
    have h1 : (msMatrix G c *ᵥ x) i₂ = ∑ j ∈ S, msMatrix G c i₂ j * x j :=
      (Finset.sum_subset (Finset.subset_univ S) fun j _ hjS ↦ by simp [hzero j hjS]).symm
    have h2 : (msMatrix G c *ᵥ x) i₁ = ∑ j ∈ S, msMatrix G c i₁ j * x j :=
      (Finset.sum_subset (Finset.subset_univ S) fun j _ hjS ↦ by simp [hzero j hjS]).symm
    rw [h1, h2, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ (sub_mul _ _ _).symm
  have hxi₃ : 0 < x i₃ :=
    (mem_suppFinset_iff_pos_of_mem_stdSimplexVec hxs).mp (hsupp ▸ hi₃)
  have hterm_pos : 0 < (msMatrix G c i₂ i₃ - msMatrix G c i₁ i₃) * x i₃ :=
    mul_pos (sub_pos.mpr hlt) hxi₃
  have hterm_le : (msMatrix G c i₂ i₃ - msMatrix G c i₁ i₃) * x i₃ ≤
      ∑ j ∈ S, (msMatrix G c i₂ j - msMatrix G c i₁ j) * x j :=
    Finset.single_le_sum (fun j hjS ↦ mul_nonneg (sub_nonneg.mpr (hle j hjS))
      (nonneg_of_mem_stdSimplexVec hxs j)) hi₃
  linarith

/-- **Support obstruction at `c = 1` for adjacent dominated pairs**: if `¬ G.Adj i₁ i₃`,
`G.Adj i₂ i₃`, `i₁ ≠ i₃`, `G.Adj i₁ i₂`, and every neighbor of `i₁` in `S'` is also adjacent to
`i₂`, then no `x ∈ gkktSet G 1` has `suppFinset x = S' ∪ {i₁, i₂, i₃}`. -/
theorem not_exists_mem_gkktSet_one_of_adj {S' : Finset V} {i₁ i₂ i₃ : V}
    (hnot₁₃ : ¬ G.Adj i₁ i₃) (h₂₃ : G.Adj i₂ i₃) (hi₁₃ : i₁ ≠ i₃) (h₁₂ : G.Adj i₁ i₂)
    (hS' : ∀ j ∈ S', G.Adj j i₁ → G.Adj j i₂) :
    ¬ ∃ x ∈ gkktSet G 1, suppFinset x = S' ∪ {i₁, i₂, i₃} := by
  have hlt : msMatrix G 1 i₁ i₃ < msMatrix G 1 i₂ i₃ := by
    rw [msMatrix_apply_of_ne G 1 hi₁₃, msMatrix_apply_of_ne G 1 h₂₃.ne]
    simp [hnot₁₃, h₂₃]
  refine not_exists_mem_gkktSet_of_row_dom G (by simp) (by simp) (by simp) (fun j hj ↦ ?_) hlt
  rcases eq_or_ne j i₁ with rfl | hji₁
  · rw [msMatrix_apply_self G 1 j, msMatrix_apply_of_ne G 1 h₁₂.ne.symm]
    simp [h₁₂.symm]
  rcases eq_or_ne j i₂ with rfl | hji₂
  · rw [msMatrix_apply_of_ne G 1 h₁₂.ne, msMatrix_apply_self G 1 j]
    simp [h₁₂]
  rcases eq_or_ne j i₃ with rfl | hji₃
  · exact hlt.le
  have hjS' : j ∈ S' := by simpa [hji₁, hji₂, hji₃] using hj
  exact row_dom_on_S'_outside_triple G 1 hS' hjS' hji₁ hji₂

/-- **Support obstruction at `c = 0` for non-adjacent dominated pairs**: if `i₁ ≠ i₂`,
`¬ G.Adj i₁ i₃`, `G.Adj i₂ i₃`, `¬ G.Adj i₁ i₂`, and every neighbor of `i₁` in `S'` is also
adjacent to `i₂`, then no `x ∈ gkktSet G 0` has `suppFinset x = S' ∪ {i₁, i₂, i₃}`. -/
theorem not_exists_mem_gkktSet_zero_of_not_adj {S' : Finset V} {i₁ i₂ i₃ : V}
    (hi₁₂ : i₁ ≠ i₂) (hnot₁₃ : ¬ G.Adj i₁ i₃) (h₂₃ : G.Adj i₂ i₃) (hnot₁₂ : ¬ G.Adj i₁ i₂)
    (hS' : ∀ j ∈ S', G.Adj j i₁ → G.Adj j i₂) :
    ¬ ∃ x ∈ gkktSet G 0, suppFinset x = S' ∪ {i₁, i₂, i₃} := by
  have hlt : msMatrix G 0 i₁ i₃ < msMatrix G 0 i₂ i₃ := by
    rw [msMatrix_zero G]
    simp [SimpleGraph.adjMatrix_apply, hnot₁₃, h₂₃]
  refine not_exists_mem_gkktSet_of_row_dom G (by simp) (by simp) (by simp) (fun j hj ↦ ?_) hlt
  rcases eq_or_ne j i₁ with rfl | hji₁
  · rw [msMatrix_apply_self G 0 j, msMatrix_apply_of_ne G 0 hi₁₂.symm]
    simp [mt Adj.symm hnot₁₂]
  rcases eq_or_ne j i₂ with rfl | hji₂
  · rw [msMatrix_apply_of_ne G 0 hi₁₂, msMatrix_apply_self G 0 j]
    simp [hnot₁₂]
  rcases eq_or_ne j i₃ with rfl | hji₃
  · exact hlt.le
  have hjS' : j ∈ S' := by simpa [hji₁, hji₂, hji₃] using hj
  exact row_dom_on_S'_outside_triple G 0 hS' hjS' hji₁ hji₂

/-- **Combined support obstruction at `c = 1` and `c = 0`**: for
pairwise distinct `i₁, i₂, i₃` satisfying `¬ G.Adj i₁ i₃`, `G.Adj i₂ i₃`, and
`∀ j ∈ S', G.Adj j i₁ → G.Adj j i₂`, adjacency `G.Adj i₁ i₂` excludes `S' ∪ {i₁, i₂, i₃}` as a
support in `gkktSet G 1`, while non-adjacency `¬ G.Adj i₁ i₂` excludes `S' ∪ {i₁, i₂, i₃}` as a
support in `gkktSet G 0`. Note that `Disjoint S' {i₁, i₂, i₃}` (`S' ⊆ V \ {i₁, i₂, i₃}`) is not
needed for the obstruction itself. -/
theorem not_exists_mem_gkktSet_one_and_zero_of_neighbor_sub {S' : Finset V} {i₁ i₂ i₃ : V}
    (hi₁₂ : i₁ ≠ i₂) (hi₁₃ : i₁ ≠ i₃) (hi₂₃ : i₂ ≠ i₃)
    (hnot₁₃ : ¬ G.Adj i₁ i₃) (h₂₃ : G.Adj i₂ i₃)
    (hS' : ∀ j ∈ S', G.Adj j i₁ → G.Adj j i₂) :
    (G.Adj i₁ i₂ → ¬ ∃ x ∈ gkktSet G 1, suppFinset x = S' ∪ {i₁, i₂, i₃}) ∧
      (¬ G.Adj i₁ i₂ → ¬ ∃ x ∈ gkktSet G 0, suppFinset x = S' ∪ {i₁, i₂, i₃}) := by
  refine ⟨fun h₁₂ ↦ not_exists_mem_gkktSet_one_of_adj G hnot₁₃ h₂₃ hi₁₃ h₁₂ hS', fun hnot₁₂ ↦ ?_⟩
  have hlt : msMatrix G 0 i₁ i₃ < msMatrix G 0 i₂ i₃ := by
    rw [msMatrix_apply_of_ne G 0 hi₁₃, msMatrix_apply_of_ne G 0 hi₂₃]
    simp [hnot₁₃, h₂₃]
  refine not_exists_mem_gkktSet_of_row_dom G (by simp) (by simp) (by simp) (fun j hj ↦ ?_) hlt
  rcases eq_or_ne j i₁ with rfl | hji₁
  · rw [msMatrix_apply_self G 0 j, msMatrix_apply_of_ne G 0 hi₁₂.symm]
    simp [mt Adj.symm hnot₁₂]
  rcases eq_or_ne j i₂ with rfl | hji₂
  · rw [msMatrix_apply_of_ne G 0 hi₁₂, msMatrix_apply_self G 0 j]
    simp [hnot₁₂]
  rcases eq_or_ne j i₃ with rfl | hji₃
  · exact hlt.le
  have hjS' : j ∈ S' := by simpa [hji₁, hji₂, hji₃] using hj
  exact row_dom_on_S'_outside_triple G 0 hS' hjS' hji₁ hji₂

/-- Direct formalization of `\label{prop:support-c-0-1}` taking the explicit complement
hypothesis `(S' : Set V) ⊆ (({i₁, i₂, i₃} : Finset V) : Set V)ᶜ` (`S' ⊆ V \ {i₁, i₂, i₃}`). -/
theorem not_exists_mem_gkktSet_one_and_zero_of_neighbor_sub_sdiff {S' : Finset V} {i₁ i₂ i₃ : V}
    (hi₁₂ : i₁ ≠ i₂) (hi₁₃ : i₁ ≠ i₃) (hi₂₃ : i₂ ≠ i₃)
    (hnot₁₃ : ¬ G.Adj i₁ i₃) (h₂₃ : G.Adj i₂ i₃)
    (hS'_sub : (S' : Set V) ⊆ (({i₁, i₂, i₃} : Finset V) : Set V)ᶜ)
    (hS' : ∀ j ∈ S', G.Adj j i₁ → G.Adj j i₂) :
    (G.Adj i₁ i₂ → ¬ ∃ x ∈ gkktSet G 1, suppFinset x = S' ∪ {i₁, i₂, i₃}) ∧
      (¬ G.Adj i₁ i₂ → ¬ ∃ x ∈ gkktSet G 0, suppFinset x = S' ∪ {i₁, i₂, i₃}) := by
  have hdisj : Disjoint S' {i₁, i₂, i₃} :=
    Finset.disjoint_left.mpr fun j hj ↦ by simpa using hS'_sub hj
  have h := not_exists_mem_gkktSet_one_and_zero_of_neighbor_sub G (S' := S' \ {i₁, i₂, i₃})
    hi₁₂ hi₁₃ hi₂₃ hnot₁₃ h₂₃ fun j hj ↦ hS' j (Finset.mem_sdiff.mp hj).1
  rwa [hdisj.sdiff_eq_left] at h

private lemma exists_mem_gkktSet_suppFinset_eq_of_lt {S : Finset V} (hcard : 2 ≤ S.card) {c : ℝ}
    (hc : c < -(S.card : ℝ) * ((S.card : ℝ) - 1)) :
    ∃ x ∈ gkktSet G c, suppFinset x = S := by
  have hS : S.Nonempty := Finset.card_pos.mp (by omega)
  have hs_ge_two : (2 : ℝ) ≤ (S.card : ℝ) := Nat.ofNat_le_cast.mpr hcard
  set s : ℝ := (S.card : ℝ)
  have hs_pos : 0 < s := by linarith
  have hs1_pos : 0 < s - 1 := by linarith
  have hc_neg : c < 0 := by nlinarith
  obtain ⟨z, hz_face, hmax⟩ :=
    (isCompact_simplexFace S).exists_isMaxOn (simplexFace_nonempty_iff.mpr hS)
      (continuous_msObj G c).continuousOn
  have hz_not_bdy : z ∉ simplexRelBdy S := by
    intro hz_bdy
    have hchar_le : msObj G c (charVec S) ≤ msObj G c z := hmax (charVec_mem_simplexFace hS)
    have hchar_lb : c / s ≤ msObj G c (charVec S) := by
      rw [msObj_eq_adjMatrix_add_dotProduct G, charVec_dot_charVec hS]
      have hadj0 := (adjMatrix_quadForm_bounds_of_mem_stdSimplexVec G
        (charVec_mem_stdSimplexVec hS)).1
      linarith [div_eq_mul_inv c s]
    have hz_ub : msObj G c z ≤ 1 + c / (s - 1) := by
      rw [msObj_eq_adjMatrix_add_dotProduct G]
      have hadj1 := (adjMatrix_quadForm_bounds_of_mem_stdSimplexVec G
        (simplexFace_subset_stdSimplexVec S hz_face)).2
      have hdot := one_div_card_sub_one_le_dotProduct_self_of_mem_simplexRelBdy hcard hz_bdy
      have hcdot : c * (z ⬝ᵥ z) ≤ c * (1 / (s - 1)) :=
        mul_le_mul_of_nonpos_left hdot hc_neg.le
      linarith [mul_one_div c (s - 1)]
    have hgap : 1 + c / (s - 1) < c / s := by
      have hprod_pos : 0 < s * (s - 1) := mul_pos hs_pos hs1_pos
      have hdiff : c / s - c / (s - 1) = -c / (s * (s - 1)) := by
        field_simp
        ring
      have hgt1 : 1 < -c / (s * (s - 1)) := (lt_div_iff₀ hprod_pos).mpr (by linarith)
      linarith
    linarith
  have hz_int : z ∈ simplexRelInt S := by
    by_contra hz_not_int
    exact hz_not_bdy (mem_simplexRelBdy_iff.mpr ⟨hz_face, hz_not_int⟩)
  exact ⟨z, mem_gkktSet_of_isMaxOn_simplexFace G hz_int hmax, (mem_simplexRelInt_iff.mp hz_int).2⟩

/-- **Realizability of nonempty supports for large `|c|`**: for every nonempty `S : Finset V`,
there exists a bounded closed interval `[a, b] ⊆ ℝ` outside which `gkktSet G c` contains at least
one point with support equal to `S`. -/
theorem exists_Icc_forall_notMem_exists_mem_gkktSet_suppFinset_eq {S : Finset V}
    (hS : S.Nonempty) :
    ∃ a b : ℝ, a ≤ b ∧ ∀ c ∉ Set.Icc a b, ∃ x ∈ gkktSet G c, suppFinset x = S := by
  have hs_ge_one : (1 : ℝ) ≤ (S.card : ℝ) := Nat.one_le_cast.mpr hS.card_pos
  set s : ℝ := (S.card : ℝ)
  refine ⟨-s * (s - 1), 1 + s * (s - 1), by nlinarith, fun c hc ↦ ?_⟩
  by_cases hcard : S.card ≤ 2
  · exact ⟨charVec S, charVec_mem_gkktSet_of_card_le_two G hS hcard c, suppFinset_charVec hS⟩
  have hcard2 : 2 ≤ S.card := by omega
  by_cases hca : c < -s * (s - 1)
  · exact exists_mem_gkktSet_suppFinset_eq_of_lt G hcard2 hca
  · have hcb : 1 + s * (s - 1) < c := by
      by_contra hle
      exact hc ⟨not_lt.mp hca, not_lt.mp hle⟩
    have hcompl : 1 - c < -s * (s - 1) := by linarith
    obtain ⟨x, hx, hsupp⟩ := exists_mem_gkktSet_suppFinset_eq_of_lt (G := Gᶜ) hcard2 hcompl
    rw [gkktSet_compl G (1 - c), sub_sub_cancel] at hx
    exact ⟨x, hx, hsupp⟩

end SymmetryAndSupport

/-! ### 4. Principal Submatrix Spectrum and Partition Invariance -/

section PrincipalSubmatrix

variable {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The principal submatrix `A[S, S]` of `G.adjMatrix ℝ` equals the adjacency matrix of the induced
subgraph `G.induce (S : Set V)`. -/
theorem adjMatrix_submatrix_coe_eq_induce_adjMatrix (S : Finset V) :
    (G.adjMatrix ℝ).submatrix (Subtype.val : ↥(S : Set V) → V) Subtype.val =
      (G.induce (S : Set V)).adjMatrix ℝ := by
  ext u w
  simp [SimpleGraph.adjMatrix_apply]

end PrincipalSubmatrix

section EigenvalueRigidity

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- If `-c` is not an eigenvalue of the principal adjacency submatrix `A[S, S]`, then at most one
element of `gkktSet G c` has support equal to `S`. -/
theorem subsingleton_gkktSet_inter_simplexRelInt_of_not_hasEigenvalue {c : ℝ} {S : Finset V}
    (hneig : ¬ Module.End.HasEigenvalue
      (Matrix.toLin' ((G.adjMatrix ℝ).submatrix (Subtype.val : ↥(S : Set V) → V) Subtype.val))
      (-c)) :
    (gkktSet G c ∩ simplexRelInt S).Subsingleton := by
  rintro x ⟨hx_gkkt, hx_int⟩ y ⟨hy_gkkt, hy_int⟩
  obtain ⟨hxs, hx_supp⟩ := mem_simplexRelInt_iff.mp hx_int
  obtain ⟨hys, hy_supp⟩ := mem_simplexRelInt_iff.mp hy_int
  have hx_face : x ∈ simplexFace S := simplexRelInt_subset_simplexFace S hx_int
  have hy_face : y ∈ simplexFace S := simplexRelInt_subset_simplexFace S hy_int
  let xS : ↥(S : Set V) → ℝ := fun u ↦ x u
  let yS : ↥(S : Set V) → ℝ := fun u ↦ y u
  let H := G.induce (S : Set V)
  have hsum_xS : ∑ u : ↥(S : Set V), xS u = 1 :=
    (Finset.sum_coe_sort S x).trans (sum_simplexFace_eq_one hx_face)
  have hsum_yS : ∑ u : ↥(S : Set V), yS u = 1 :=
    (Finset.sum_coe_sort S y).trans (sum_simplexFace_eq_one hy_face)
  obtain ⟨_, lamx, hlamx⟩ := (mem_gkktSet_iff_exists_const G).mp hx_gkkt
  obtain ⟨_, lamy, hlamy⟩ := (mem_gkktSet_iff_exists_const G).mp hy_gkkt
  have hxS_eq : ∀ u : ↥(S : Set V), (msMatrix H c *ᵥ xS) u = lamx := fun u ↦
    (msMatrix_mulVec_eq_of_supp_subset G hx_supp.subset u).trans (hlamx u (hx_supp.symm ▸ u.2))
  have hyS_eq : ∀ u : ↥(S : Set V), (msMatrix H c *ᵥ yS) u = lamy := fun u ↦
    (msMatrix_mulVec_eq_of_supp_subset G hy_supp.subset u).trans (hlamy u (hy_supp.symm ▸ u.2))
  have hlam_eq : lamx = lamy := by
    have h1 : yS ⬝ᵥ (msMatrix H c *ᵥ xS) = lamx := by
      calc
        yS ⬝ᵥ (msMatrix H c *ᵥ xS) = ∑ u : ↥(S : Set V), yS u * lamx :=
          Finset.sum_congr rfl fun u _ ↦ by rw [hxS_eq u]
        _ = (∑ u : ↥(S : Set V), yS u) * lamx := (Finset.sum_mul _ _ _).symm
        _ = lamx := by rw [hsum_yS, one_mul]
    have h2 : xS ⬝ᵥ (msMatrix H c *ᵥ yS) = lamy := by
      calc
        xS ⬝ᵥ (msMatrix H c *ᵥ yS) = ∑ u : ↥(S : Set V), xS u * lamy :=
          Finset.sum_congr rfl fun u _ ↦ by rw [hyS_eq u]
        _ = (∑ u : ↥(S : Set V), xS u) * lamy := (Finset.sum_mul _ _ _).symm
        _ = lamy := by rw [hsum_xS, one_mul]
    have hsymm : yS ⬝ᵥ (msMatrix H c *ᵥ xS) = xS ⬝ᵥ (msMatrix H c *ᵥ yS) := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, (isSymm_msMatrix H c).eq,
        dotProduct_comm]
    exact h1.symm.trans (hsymm.trans h2)
  have hd_eig : xS - yS ∈
      Module.End.eigenspace
        (Matrix.toLin' ((G.adjMatrix ℝ).submatrix (Subtype.val : ↥(S : Set V) → V) Subtype.val))
        (-c) := by
    rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply,
      adjMatrix_submatrix_coe_eq_induce_adjMatrix G S]
    ext u
    have hdiff : (msMatrix H c *ᵥ (xS - yS)) u = 0 := by
      rw [Matrix.mulVec_sub, Pi.sub_apply, hxS_eq u, hyS_eq u, hlam_eq, sub_self]
    rw [msMatrix_def H, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul] at hdiff
    simp only [Pi.smul_apply, smul_eq_mul]
    linarith
  by_contra hxy
  have hd_ne : xS - yS ≠ 0 := by
    intro hd0
    apply hxy
    ext i
    by_cases hiS : i ∈ S
    · have hu := congrFun hd0 ⟨i, hiS⟩
      simp only [xS, yS, Pi.sub_apply, Pi.zero_apply] at hu
      linarith
    · rw [(mem_simplexFace_iff_eq_zero.mp hx_face).2 i hiS,
        (mem_simplexFace_iff_eq_zero.mp hy_face).2 i hiS]
  exact hneig (Module.End.hasEigenvalue_of_hasEigenvector ⟨hd_eig, hd_ne⟩)

/-- If `x ∈ gkktSet G c` and `-c` is not an eigenvalue of `A[suppFinset x, suppFinset x]`, then `x`
is fixed coordinatewise on `suppFinset x` by every automorphism of
`G.induce (suppFinset x : Set V)`. -/
theorem aut_invariant_of_mem_gkktSet {c : ℝ} {x : V → ℝ} (hx : x ∈ gkktSet G c)
    (hneig : ¬ Module.End.HasEigenvalue
      (Matrix.toLin' ((G.adjMatrix ℝ).submatrix
        (Subtype.val : ↥(suppFinset x : Set V) → V) Subtype.val))
      (-c))
    (u : ↥(suppFinset x : Set V))
    (σ : G.induce (suppFinset x : Set V) ≃g G.induce (suppFinset x : Set V)) :
    x (σ u) = x u := by
  obtain ⟨xhat, hxhat_gkkt, hxhat_supp, hxhat_inv⟩ :=
    exists_mem_gkktSet_suppFinset_eq_and_aut_invariant G hx (Subgroup.zpowers σ)
  have hx_rel : x ∈ simplexRelInt (suppFinset x) :=
    ⟨mem_stdSimplexVec_of_mem_gkktSet G hx, rfl⟩
  have hxhat_rel : xhat ∈ simplexRelInt (suppFinset x) :=
    ⟨mem_stdSimplexVec_of_mem_gkktSet G hxhat_gkkt, hxhat_supp⟩
  have hEq : xhat = x :=
    subsingleton_gkktSet_inter_simplexRelInt_of_not_hasEigenvalue G hneig
      ⟨hxhat_gkkt, hxhat_rel⟩ ⟨hx, hx_rel⟩
  exact (congrFun hEq (σ u)).symm.trans
    ((hxhat_inv u σ (Subgroup.mem_zpowers σ)).trans (congrFun hEq u))

/-- If `x ∈ gkktSet G c` and `-c` is not an eigenvalue of `A[suppFinset x, suppFinset x]`, then
every equivalence class `P ∈ (inducedPartition x).parts` is invariant under every automorphism of
`G.induce (suppFinset x : Set V)`. -/
theorem inducedPartition_part_invariant_of_mem_gkktSet {c : ℝ} {x : V → ℝ} (hx : x ∈ gkktSet G c)
    (hneig : ¬ Module.End.HasEigenvalue
      (Matrix.toLin' ((G.adjMatrix ℝ).submatrix
        (Subtype.val : ↥(suppFinset x : Set V) → V) Subtype.val))
      (-c))
    {P : Finset V} (hP : P ∈ (inducedPartition x).parts) (u : ↥(suppFinset x : Set V))
    (σ : G.induce (suppFinset x : Set V) ≃g G.induce (suppFinset x : Set V)) :
    (σ u : V) ∈ P ↔ (u : V) ∈ P := by
  have hinv : x (σ u) = x u := aut_invariant_of_mem_gkktSet G hx hneig u σ
  exact ⟨fun hσu ↦ mem_of_mem_parts_inducedPartition_of_eq hP hσu u.2 hinv,
    fun hu ↦ mem_of_mem_parts_inducedPartition_of_eq hP hu (σ u).2 hinv.symm⟩

/-- **Orbit refinement for generalized KKT points**: if
`x ∈ gkktSet G c` and `-c` is not an eigenvalue of `A[suppFinset x, suppFinset x]`, then for
every automorphism `σ` of `G.induce (suppFinset x : Set V)`, every `k : ℤ`, and every
`u : ↥(suppFinset x : Set V)`, the iterate `(σ ^ k) u` preserves membership in any class
`P ∈ (inducedPartition x).parts` and satisfies `x ((σ ^ k) u) = x u`. -/
theorem aut_zpow_mem_part_inducedPartition_of_mem_gkktSet {c : ℝ} {x : V → ℝ} (hx : x ∈ gkktSet G c)
    (hneig : ¬ Module.End.HasEigenvalue
      (Matrix.toLin' ((G.adjMatrix ℝ).submatrix
        (Subtype.val : ↥(suppFinset x : Set V) → V) Subtype.val))
      (-c))
    {P : Finset V} (hP : P ∈ (inducedPartition x).parts) (u : ↥(suppFinset x : Set V))
    (σ : G.induce (suppFinset x : Set V) ≃g G.induce (suppFinset x : Set V)) (k : ℤ) :
    (((σ ^ k) u : V) ∈ P ↔ (u : V) ∈ P) ∧ x ((σ ^ k) u) = x u :=
  ⟨inducedPartition_part_invariant_of_mem_gkktSet G hx hneig hP u (σ ^ k),
    aut_invariant_of_mem_gkktSet G hx hneig u (σ ^ k)⟩

/-- **Orbit-partition refinement**: under the hypotheses of
`aut_zpow_mem_part_inducedPartition_of_mem_gkktSet`, the `σ`-orbit
`Set.range (fun k : ℤ ↦ ((σ ^ k) u : V))` lies inside the `inducedPartition x` class of `u`. -/
theorem range_zpow_subset_part_inducedPartition_of_mem_gkktSet {c : ℝ} {x : V → ℝ}
    (hx : x ∈ gkktSet G c)
    (hneig : ¬ Module.End.HasEigenvalue
      (Matrix.toLin' ((G.adjMatrix ℝ).submatrix
        (Subtype.val : ↥(suppFinset x : Set V) → V) Subtype.val))
      (-c))
    (u : ↥(suppFinset x : Set V))
    (σ : G.induce (suppFinset x : Set V) ≃g G.induce (suppFinset x : Set V)) :
    Set.range (fun k : ℤ ↦ ((σ ^ k) u : V)) ⊆ ((inducedPartition x).part (u : V) : Set V) := by
  rintro _ ⟨k, rfl⟩
  exact Finset.mem_coe.mpr <| mem_part_inducedPartition_iff.mpr
    ⟨u.2, ((σ ^ k) u).2, (aut_invariant_of_mem_gkktSet G hx hneig u (σ ^ k)).symm⟩

/-- If `x ∈ kktSet G c` and `-c` is not an eigenvalue of `A[suppFinset x, suppFinset x]`, then `x`
is fixed coordinatewise on `suppFinset x` by every automorphism of
`G.induce (suppFinset x : Set V)`. -/
theorem aut_invariant_of_mem_kktSet {c : ℝ} {x : V → ℝ} (hx : x ∈ kktSet G c)
    (hneig : ¬ Module.End.HasEigenvalue
      (Matrix.toLin' ((G.adjMatrix ℝ).submatrix
        (Subtype.val : ↥(suppFinset x : Set V) → V) Subtype.val))
      (-c))
    (u : ↥(suppFinset x : Set V))
    (σ : G.induce (suppFinset x : Set V) ≃g G.induce (suppFinset x : Set V)) :
    x (σ u) = x u :=
  aut_invariant_of_mem_gkktSet G (kktSet_subset_gkktSet G c hx) hneig u σ

/-- **Automorphism invariance of the induced support partition**: if `x ∈ kktSet G c` and `-c` is
not an eigenvalue of `A[suppFinset x, suppFinset x]`, then every equivalence class
`P ∈ (inducedPartition x).parts` is invariant under every automorphism of
`G.induce (suppFinset x : Set V)`. -/
theorem inducedPartition_part_invariant_of_mem_kktSet {c : ℝ} {x : V → ℝ} (hx : x ∈ kktSet G c)
    (hneig : ¬ Module.End.HasEigenvalue
      (Matrix.toLin' ((G.adjMatrix ℝ).submatrix
        (Subtype.val : ↥(suppFinset x : Set V) → V) Subtype.val))
      (-c))
    {P : Finset V} (hP : P ∈ (inducedPartition x).parts) (u : ↥(suppFinset x : Set V))
    (σ : G.induce (suppFinset x : Set V) ≃g G.induce (suppFinset x : Set V)) :
    (σ u : V) ∈ P ↔ (u : V) ∈ P :=
  inducedPartition_part_invariant_of_mem_gkktSet G (kktSet_subset_gkktSet G c hx) hneig hP u σ

/-- Joint non-vacuity witness for `not_exists_mem_gkktSet_one_and_zero_of_neighbor_sub`,
instantiating both the `c = 1` obstruction on `starGraph (2 : Fin 3)` and the `c = 0` obstruction
on its complement `(starGraph (2 : Fin 3))ᶜ`. -/
theorem cherry_support_obstruction_witness :
    ((starGraph (2 : Fin 3)).Adj 0 2 ∧
      ¬ ∃ x ∈ gkktSet (starGraph (2 : Fin 3)) 1,
        suppFinset x = (∅ : Finset (Fin 3)) ∪ {0, 2, 1}) ∧
    (¬ (starGraph (2 : Fin 3))ᶜ.Adj 2 0 ∧
      ¬ ∃ x ∈ gkktSet (starGraph (2 : Fin 3))ᶜ 0,
        suppFinset x = (∅ : Finset (Fin 3)) ∪ {2, 0, 1}) := by
  have h1 := not_exists_mem_gkktSet_one_and_zero_of_neighbor_sub (starGraph (2 : Fin 3))
    (S' := ∅) (i₁ := 0) (i₂ := 2) (i₃ := 1)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by simp)
  have h0 := not_exists_mem_gkktSet_one_and_zero_of_neighbor_sub (starGraph (2 : Fin 3))ᶜ
    (S' := ∅) (i₁ := 2) (i₂ := 0) (i₃ := 1)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by simp)
  have hadj1 : (starGraph (2 : Fin 3)).Adj 0 2 := by decide
  have hadj0 : ¬ (starGraph (2 : Fin 3))ᶜ.Adj 2 0 := by decide
  exact ⟨⟨hadj1, h1.1 hadj1⟩, ⟨hadj0, h0.2 hadj0⟩⟩

/-- Joint non-vacuity witness for `inducedPartition_part_invariant_of_mem_kktSet` on
`⊤ : SimpleGraph (Fin 3)` at `c = 0` and `x = charVec Finset.univ`, proving membership in
`kktSet` via `charVec_univ_mem_kktSet_of_isRegular` and ruling out eigenvalue `0` of the principal
adjacency submatrix directly. -/
theorem completeGraph_fin3_kkt_aut_invariant_witness :
    let G : SimpleGraph (Fin 3) := ⊤
    let x : Fin 3 → ℝ := charVec (Finset.univ : Finset (Fin 3))
    x ∈ kktSet G 0 ∧
      ¬ Module.End.HasEigenvalue
        (Matrix.toLin' ((G.adjMatrix ℝ).submatrix
          (Subtype.val : ↥(suppFinset x : Set (Fin 3)) → Fin 3) Subtype.val))
        (-0) ∧
      (Finset.univ : Finset (Fin 3)) ∈ (inducedPartition x).parts ∧
      ∀ {P : Finset (Fin 3)}, P ∈ (inducedPartition x).parts →
        ∀ (u : ↥(suppFinset x : Set (Fin 3)))
          (σ : G.induce (suppFinset x : Set (Fin 3)) ≃g G.induce (suppFinset x : Set (Fin 3))),
          (σ u : Fin 3) ∈ P ↔ (u : Fin 3) ∈ P := by
  intro G x
  have hreg : ∃ d : ℕ, G.IsRegularOfDegree d :=
    ⟨2, fun i ↦ by fin_cases i <;> decide⟩
  have hx : x ∈ kktSet G 0 := charVec_univ_mem_kktSet_of_isRegular G hreg 0
  have hsupp : suppFinset x = Finset.univ := suppFinset_charVec Finset.univ_nonempty
  have hneig : ¬ Module.End.HasEigenvalue
      (Matrix.toLin' ((G.adjMatrix ℝ).submatrix
        (Subtype.val : ↥(suppFinset x : Set (Fin 3)) → Fin 3) Subtype.val))
      (-0) := by
    intro heig
    obtain ⟨v, hv_eig, hv_ne⟩ := heig.exists_hasEigenvector
    have hmv : ((G.adjMatrix ℝ).submatrix
        (Subtype.val : ↥(suppFinset x : Set (Fin 3)) → Fin 3) Subtype.val) *ᵥ v = 0 := by
      simpa [Module.End.mem_eigenspace_iff] using hv_eig
    let e : ↥(suppFinset x : Set (Fin 3)) ≃ Fin 3 :=
      Equiv.subtypeUnivEquiv fun j ↦ hsupp ▸ Finset.mem_univ j
    let w : Fin 3 → ℝ := fun j ↦ v (e.symm j)
    have hrow : ∀ i : Fin 3, ∑ j : Fin 3, (if i ≠ j then (1 : ℝ) else 0) * w j = 0 := by
      intro i
      have hi := congrFun hmv (e.symm i)
      rw [Matrix.mulVec, dotProduct, Pi.zero_apply] at hi
      rw [← Equiv.sum_comp e.symm] at hi
      simpa [e, G, SimpleGraph.adjMatrix_apply, Matrix.submatrix_apply, w] using hi
    have h0 : w 1 + w 2 = 0 := by
      have := hrow 0
      rw [Fin.sum_univ_three] at this
      simpa using this
    have h1 : w 0 + w 2 = 0 := by
      have := hrow 1
      rw [Fin.sum_univ_three] at this
      simpa using this
    have h2 : w 0 + w 1 = 0 := by
      have := hrow 2
      rw [Fin.sum_univ_three] at this
      simpa using this
    have hw0 : w 0 = 0 := by linarith
    have hw1 : w 1 = 0 := by linarith
    have hw2 : w 2 = 0 := by linarith
    apply hv_ne
    ext u
    have hu : v u = w (e u) := by simp [w]
    rw [hu, Pi.zero_apply]
    have h012 : ∀ j : Fin 3, w j = 0 := fun j ↦ by fin_cases j <;> assumption
    exact h012 (e u)
  have hpart : (Finset.univ : Finset (Fin 3)) ∈ (inducedPartition x).parts := by
    rw [mem_parts_inducedPartition_iff]
    refine ⟨0, hsupp ▸ Finset.mem_univ 0, fun j ↦ ?_⟩
    simp [hsupp, x]
  exact ⟨hx, hneig, hpart, fun hP u σ ↦
    inducedPartition_part_invariant_of_mem_kktSet G hx hneig hP u σ⟩

end EigenvalueRigidity

end Papers.arxiv_2305_08519
