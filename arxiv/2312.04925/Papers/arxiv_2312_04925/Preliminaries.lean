/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew Kwan and Yuval Wigderson, "The
   inertia bound is far from tight", arXiv:2312.04925 (v3), https://arxiv.org/abs/2312.04925v3.
   Original paper copyright (c) 2023-2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.SymmetricScaling
public import PaperLib.Combinatorics.SpectralGraph.QuantumIndependence
public import PaperLib.Probability.Moments.FourthMomentDeviation

import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-!
# Preliminaries for "The Inertia Bound Is Far from Tight"

This module formalizes the Section 1 preliminaries (`thm:ratio`, `thm:inertia`, `qu:godsil`) and
all of Section 2 (`lem:HZZ`, `lem:zelen`, `lem:anticoncentration`, `lem:sylvester`, `lem:monotone`,
`lem:CD`, `lem:scaling`) of Kwan–Wigderson (2023), *The inertia bound is far from tight*
(`main.tex`).

## Main declarations

- **Section 1 preliminaries**:
  - `SimpleGraph.indepNum_le_nonnegInertia_weighted`,
    `SimpleGraph.indepNum_le_nonnegInertia_hermitian`, `SimpleGraph.neg_mem_weightedAdjSet`,
    `Matrix.IsHermitian.min_nonnegInertia_neg_eq`, `SimpleGraph.nonnegInertia_min_symm_eq`:
    real and Hermitian Cvetković inertia bounds and symmetry equivalence under `A ↦ -A`.
  - `SimpleGraph.not_ratio_bound_of_equal_rowSum`, `SimpleGraph.indepNum_le_ratio_bound`,
    `SimpleGraph.indepNum_le_hoffman_ratio_adjMatrix` (with `SimpleGraph.indepNum_le_hoffman_ratio`
    re-exported from `PaperLib.Combinatorics.AssociationScheme.LovaszTheta`): refutation of the
    unqualified equal-row-sum ratio bound and repaired Hoffman–ratio bound for weighted adjacency
    matrices whose constant-`1` eigenvalue is `λ_max > λ_min`.
  - `SimpleGraph.GodsilInertiaTightnessQuestion`,
    `SimpleGraph.godsilInertiaTightnessQuestion_def`: Godsil's inertia tightness question.
- **Section 2 preliminaries**:
  - `ProbabilityTheory.hzz_fourth_moment_bound`: He–Zhang–Zhang fourth-moment deviation bound.
  - `ProbabilityTheory.not_zelen_general_threshold`, `ProbabilityTheory.zelen_zero_threshold`:
    refutation of Zelen's bound at general thresholds `a ∈ (-√E[Y^4], √E[Y^4])` and the valid
    zero-threshold specialization `a = 0`.
  - `ProbabilityTheory.anticoncentration_general`, `ProbabilityTheory.anticoncentration_symm`,
    `ProbabilityTheory.anticoncentration_general_fin`,
    `ProbabilityTheory.anticoncentration_symm_fin`: normalized fourth-moment anti-concentration
    bounds in both probability-measure and discrete `Fin n → ℝ` forms.
  - `Matrix.IsHermitian.sylvester_nonnegInertia_eq`, `Matrix.IsHermitian.sylvester_inertia_eq`:
    Sylvester's law of inertia for positive, negative, zero, and non-negative eigenvalue counts.
  - `Matrix.IsHermitian.submatrix_nonnegInertia_le`: principal submatrix inertia monotonicity.
  - `Matrix.not_csima_datta_without_nonzero`, `Matrix.csima_datta_iff`: refutation of Csima–Datta
    `(2) → (1)` at `M = 0` and the repaired theorem with `Nonempty V → M ≠ 0`.
  - `Matrix.hall_symmetric_scaling`: Hall-condition symmetric doubly stochastic scaling.

## Source correspondence

Corresponds to `main.tex`:
- `\label{thm:ratio}`: `SimpleGraph.not_ratio_bound_of_equal_rowSum`,
  `SimpleGraph.indepNum_le_ratio_bound`, `SimpleGraph.indepNum_le_hoffman_ratio_adjMatrix`,
  `SimpleGraph.indepNum_le_hoffman_ratio`.
- `\label{thm:inertia}` (and footnote): `SimpleGraph.indepNum_le_nonnegInertia_weighted`,
  `SimpleGraph.indepNum_le_nonnegInertia_hermitian`, `SimpleGraph.nonnegInertia_min_symm_eq`.
- `\label{qu:godsil}`: `SimpleGraph.GodsilInertiaTightnessQuestion`.
- `\label{lem:HZZ}`: `ProbabilityTheory.hzz_fourth_moment_bound`.
- `\label{lem:zelen}`: `ProbabilityTheory.not_zelen_general_threshold`,
  `ProbabilityTheory.zelen_zero_threshold`.
- `\label{lem:anticoncentration}`: `ProbabilityTheory.anticoncentration_general`,
  `ProbabilityTheory.anticoncentration_symm`, `ProbabilityTheory.anticoncentration_general_fin`,
  `ProbabilityTheory.anticoncentration_symm_fin`.
- `\label{lem:sylvester}`: `Matrix.IsHermitian.sylvester_nonnegInertia_eq`,
  `Matrix.IsHermitian.sylvester_inertia_eq`.
- `\label{lem:monotone}`: `Matrix.IsHermitian.submatrix_nonnegInertia_le`.
- `\label{lem:CD}`: `Matrix.not_csima_datta_without_nonzero`, `Matrix.csima_datta_iff`.
- `\label{lem:scaling}`: `Matrix.hall_symmetric_scaling`.
-/

@[expose] public section

open scoped Finset Matrix

namespace Papers.arxiv_2312_04925

/-! ### Section 1: Spectral Bounds and Godsil's Question -/

namespace Matrix

open _root_.Matrix

/-- Footnote identity for the inertia bound: for any Hermitian matrix `A` on `V`,
`min n_{≥0}(A) n_{≥0}(-A) = min (|V| - n_{>0}(A)) (|V| - n_{<0}(A))`, and both equal
`hA.inertiaBound`. -/
theorem IsHermitian.min_nonnegInertia_neg_eq {𝕜 V : Type*} [RCLike 𝕜] [Fintype V]
    [DecidableEq V] {A : Matrix V V 𝕜} (hA : A.IsHermitian) :
    min hA.nonnegInertia hA.neg.nonnegInertia =
        min (Fintype.card V - hA.posInertia) (Fintype.card V - hA.negInertia) ∧
      min hA.nonnegInertia hA.neg.nonnegInertia = hA.inertiaBound := by
  have h1 : hA.nonnegInertia = Fintype.card V - hA.negInertia :=
    hA.nonnegInertia_eq_card_sub_negInertia
  have h2 : hA.neg.nonnegInertia = Fintype.card V - hA.posInertia := by
    rw [hA.neg.nonnegInertia_eq_card_sub_negInertia, hA.negInertia_neg]
  have hsum := hA.posInertia_add_negInertia_add_nullity
  have hib : hA.inertiaBound = A.nullity + min hA.posInertia hA.negInertia :=
    hA.inertiaBound_eq_nullity_add_min
  refine ⟨by rw [h1, h2, min_comm], ?_⟩
  rw [h1, h2, hib]
  omega

end Matrix

namespace SimpleGraph

open _root_.SimpleGraph

variable {V : Type*}

/-- Negating a real symmetric weighted adjacency matrix preserves membership in
`G.weightedAdjSet`. -/
theorem neg_mem_weightedAdjSet (G : SimpleGraph V) {W : Matrix V V ℝ}
    (hW : W ∈ G.weightedAdjSet) : -W ∈ G.weightedAdjSet := by
  rw [mem_weightedAdjSet_iff] at hW ⊢
  exact ⟨hW.1.neg, fun u ↦ by simp [hW.2.1 u],
    fun u v huv hna ↦ by simp [hW.2.2 u v huv hna]⟩

/-- **Cvetković inertia bound (`thm:inertia`, real symmetric form)**: for every finite simple graph
`G` and every real symmetric weighted adjacency matrix `W ∈ G.weightedAdjSet`,
`G.indepNum ≤ n_{≥ 0}(W)`. -/
theorem indepNum_le_nonnegInertia_weighted [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    {W : Matrix V V ℝ} (hW : W ∈ G.weightedAdjSet) :
    G.indepNum ≤ (mem_weightedAdjSet_iff.mp hW).1.isHermitian.nonnegInertia := by
  have hmem : W.map (algebraMap ℝ ℂ) ∈ G.hermitianWeightedAdjSet :=
    G.weightedAdjSet_map_subset_hermitianWeightedAdjSet ⟨W, hW, rfl⟩
  have hW_herm := (mem_weightedAdjSet_iff.mp hW).1.isHermitian
  have hle := G.indepNum_le_nonnegInertia_of_mem_hermitianWeightedAdjSet
    (hW_herm.map_algebraMap_real (𝕜 := ℂ)) hmem
  rwa [Matrix.IsHermitian.nonnegInertia_map_algebraMap_real] at hle

/-- **Cvetković inertia bound (`thm:inertia`, Hermitian form)**: for every finite simple graph `G`
and every Hermitian weighted adjacency matrix `A ∈ G.hermitianWeightedAdjSet`,
`G.indepNum ≤ n_{≥ 0}(A)`. -/
theorem indepNum_le_nonnegInertia_hermitian [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    {A : Matrix V V ℂ} (hA : A ∈ G.hermitianWeightedAdjSet) :
    G.indepNum ≤ (mem_hermitianWeightedAdjSet_iff.mp hA).1.nonnegInertia :=
  G.indepNum_le_nonnegInertia_of_mem_hermitianWeightedAdjSet _ hA

/-- **Footnote equivalence for `thm:inertia`**: minimizing `n_{≥ 0}(W)` over all
`W ∈ G.weightedAdjSet` yields the same optimum as minimizing
`min (|V| - n_{> 0}(W)) (|V| - n_{< 0}(W))` (equivalently `min n_{≥ 0}(W) n_{≥ 0}(-W)`), since
`W ∈ G.weightedAdjSet` implies `-W ∈ G.weightedAdjSet`. -/
theorem nonnegInertia_min_symm_eq [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    sInf {k : ℕ | ∃ (W : Matrix V V ℝ) (hW : W ∈ G.weightedAdjSet),
        k = (mem_weightedAdjSet_iff.mp hW).1.isHermitian.nonnegInertia} =
      sInf {k : ℕ | ∃ (W : Matrix V V ℝ) (hW : W ∈ G.weightedAdjSet),
        k = min (Fintype.card V - (mem_weightedAdjSet_iff.mp hW).1.isHermitian.posInertia)
          (Fintype.card V - (mem_weightedAdjSet_iff.mp hW).1.isHermitian.negInertia)} := by
  let S₁ : Set ℕ := {k : ℕ | ∃ (W : Matrix V V ℝ) (hW : W ∈ G.weightedAdjSet),
    k = (mem_weightedAdjSet_iff.mp hW).1.isHermitian.nonnegInertia}
  let S₂ : Set ℕ := {k : ℕ | ∃ (W : Matrix V V ℝ) (hW : W ∈ G.weightedAdjSet),
    k = min (Fintype.card V - (mem_weightedAdjSet_iff.mp hW).1.isHermitian.posInertia)
      (Fintype.card V - (mem_weightedAdjSet_iff.mp hW).1.isHermitian.negInertia)}
  have hS₁_ne : S₁.Nonempty := ⟨_, 0, G.zero_mem_weightedAdjSet, rfl⟩
  have hS₂_ne : S₂.Nonempty := ⟨_, 0, G.zero_mem_weightedAdjSet, rfl⟩
  change sInf S₁ = sInf S₂
  refine le_antisymm (le_csInf hS₂_ne ?_) (le_csInf hS₁_ne ?_)
  · rintro k ⟨W, hW, rfl⟩
    have hH := (mem_weightedAdjSet_iff.mp hW).1.isHermitian
    have hmin := (Matrix.IsHermitian.min_nonnegInertia_neg_eq hH).1
    rw [← hmin]
    rcases le_total hH.nonnegInertia hH.neg.nonnegInertia with hle | hle
    · rw [min_eq_left hle]
      exact Nat.sInf_le ⟨W, hW, rfl⟩
    · rw [min_eq_right hle]
      exact Nat.sInf_le ⟨-W, neg_mem_weightedAdjSet G hW, rfl⟩
  · rintro k ⟨W, hW, rfl⟩
    have hH := (mem_weightedAdjSet_iff.mp hW).1.isHermitian
    have hmin := (Matrix.IsHermitian.min_nonnegInertia_neg_eq hH).1
    have hk_mem : min hH.nonnegInertia hH.neg.nonnegInertia ∈ S₂ := ⟨W, hW, hmin⟩
    exact (Nat.sInf_le hk_mem).trans (min_le_left _ _)

section RatioBoundErratum

private def ratioCounterexampleGraph : SimpleGraph (Fin 5) where
  Adj i j := i ≠ j ∧ ¬((i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0))
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, fun h01 ↦ h.2 (h01.symm.imp And.symm And.symm)⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

private def ratioCounterexampleMatrix : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of fun i j ↦
    if i = j then 0
    else if (i = 0 ∨ i = 1) ∧ (j = 0 ∨ j = 1) then 0
    else if (i = 0 ∨ i = 1) ∧ (j = 2 ∨ j = 3) then -4
    else if (i = 2 ∨ i = 3) ∧ (j = 0 ∨ j = 1) then -4
    else if (i = 0 ∨ i = 1) ∧ j = 4 then 10
    else if i = 4 ∧ (j = 0 ∨ j = 1) then 10
    else if (i = 2 ∨ i = 3) ∧ (j = 2 ∨ j = 3) then 19
    else -9

private lemma ratioCounterexampleMatrix_mem :
    ratioCounterexampleMatrix ∈ ratioCounterexampleGraph.weightedAdjSet := by
  rw [mem_weightedAdjSet_iff]
  refine ⟨Matrix.IsSymm.ext fun i j ↦ ?_, fun i ↦ ?_, fun i j hij hna ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> simp [ratioCounterexampleMatrix]
  · simp [ratioCounterexampleMatrix]
  · fin_cases i <;> fin_cases j <;>
      simp_all [ratioCounterexampleGraph, ratioCounterexampleMatrix]

private lemma ratioCounterexampleMatrix_rowSum (i : Fin 5) :
    ∑ j : Fin 5, ratioCounterexampleMatrix i j = 2 := by
  fin_cases i <;>
    norm_num [Fin.sum_univ_five, ratioCounterexampleMatrix]

private lemma ratioCounterexampleMatrix_quad_sos (x : Fin 5 → ℝ) :
    38 * (x ⬝ᵥ ((ratioCounterexampleMatrix + (19 : ℝ) • 1) *ᵥ x)) =
      361 * (x 0 - x 1) ^ 2 +
        (19 * (x 0 + x 1) - 8 * (x 2 + x 3) + 20 * x 4) ^ 2 +
        14 * (5 * (x 2 + x 3) - 3 * x 4) ^ 2 +
        28 * (x 2 + x 3 + x 4) ^ 2 +
        280 * (x 2 + x 3) ^ 2 + 168 * x 4 ^ 2 := by
  simp only [dotProduct, Matrix.mulVec, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul, Fin.sum_univ_five, ratioCounterexampleMatrix]
  norm_num
  ring

/-- **Disproof of `thm:ratio` without `r = λ_max`**: even for a connected graph with strictly
positive equal row sums (`r = 2`) and `λ_min < λ_max` (`λ_min = -19`, `31 ≤ λ_max`), the ratio
bound `α(G) ≤ |λ_min / (λ_max - λ_min)| * n` fails. -/
theorem not_ratio_bound_of_equal_rowSum :
    ¬ ∀ (n : ℕ) [NeZero n] (G : SimpleGraph (Fin n)) (A : Matrix (Fin n) (Fin n) ℝ)
      (hA : A ∈ G.weightedAdjSet),
      (∃ r : ℝ, ∀ i, ∑ j, A i j = r) →
      let hH := (mem_weightedAdjSet_iff.mp hA).1.isHermitian
      let lmin := hH.eigenvalues₀ ⟨n - 1, by simpa using Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩
      let lmax := hH.eigenvalues₀ ⟨0, by simpa using NeZero.pos n⟩
      lmin < lmax → (G.indepNum : ℝ) ≤ |lmin / (lmax - lmin)| * (n : ℝ) := by
  intro h
  have hspec := h 5 ratioCounterexampleGraph ratioCounterexampleMatrix
    ratioCounterexampleMatrix_mem ⟨2, ratioCounterexampleMatrix_rowSum⟩
  dsimp only at hspec
  have hH : ratioCounterexampleMatrix.IsHermitian :=
    (mem_weightedAdjSet_iff.mp ratioCounterexampleMatrix_mem).1.isHermitian
  let lmin : ℝ :=
    hH.eigenvalues₀ ⟨5 - 1, by simp⟩
  let lmax : ℝ := hH.eigenvalues₀ ⟨0, by simp⟩
  have hind : 2 ≤ ratioCounterexampleGraph.indepNum := by
    have his : ratioCounterexampleGraph.IsIndepSet ({0, 1} : Finset (Fin 5)) := by
      intro x hx y hy hne
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
        simp [ratioCounterexampleGraph] at hne ⊢
    exact (by decide : ({0, 1} : Finset (Fin 5)).card = 2) ▸ his.card_le_indepNum
  have hlmin_ge : -19 ≤ lmin := by
    let e : Fin (Fintype.card (Fin 5)) ≃ Fin 5 :=
      Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin 5)))
    let i4 : Fin (Fintype.card (Fin 5)) := ⟨5 - 1, by simp⟩
    let u : Fin 5 → ℝ := (Matrix.IsHermitian.eigenvectorBasis hH (e i4)).ofLp
    have hu_norm : u ⬝ᵥ u = 1 := by
      have hsq := congrArg (· ^ 2)
        ((Matrix.IsHermitian.eigenvectorBasis hH).norm_eq_one (e i4))
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
        one_pow] at hsq
      simp only [Real.norm_eq_abs, sq_abs] at hsq
      simpa only [u, dotProduct, sq] using hsq
    have hu_eig : ratioCounterexampleMatrix *ᵥ u = lmin • u := by
      have hm := Matrix.IsHermitian.mulVec_eigenvectorBasis hH (e i4)
      simpa only [u, lmin, e, i4, Matrix.IsHermitian.eigenvalues, Equiv.symm_apply_apply] using hm
    have hsos := ratioCounterexampleMatrix_quad_sos u
    have hnn : 0 ≤ 38 * (u ⬝ᵥ ((ratioCounterexampleMatrix + (19 : ℝ) • 1) *ᵥ u)) := by
      rw [hsos]
      positivity
    have hval : u ⬝ᵥ ((ratioCounterexampleMatrix + (19 : ℝ) • 1) *ᵥ u) = lmin + 19 := by
      rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add,
        dotProduct_smul, smul_eq_mul, hu_eig, dotProduct_smul, smul_eq_mul, hu_norm,
        mul_one, mul_one]
    linarith
  have hlmin_le : lmin ≤ -19 := by
    let w : Fin 5 → ℝ := fun i ↦ if i = 2 then 1 else if i = 3 then -1 else 0
    have hw_norm : w ⬝ᵥ w = 2 := by
      simp [dotProduct, Fin.sum_univ_five, w]
      norm_num
    have hw_quad : w ⬝ᵥ (ratioCounterexampleMatrix *ᵥ w) = -38 := by
      simp [dotProduct, Matrix.mulVec, Fin.sum_univ_five, ratioCounterexampleMatrix, w]
      norm_num
    have hray := eigenvalues₀_last_le_dotProduct_mulVec
      (mem_weightedAdjSet_iff.mp ratioCounterexampleMatrix_mem).1 w
    rw [hw_norm, hw_quad] at hray
    change lmin * 2 ≤ -38 at hray
    linarith
  have hlmin_eq : lmin = -19 := le_antisymm hlmin_le hlmin_ge
  have hlmax_ge : 31 ≤ lmax := by
    let v : Fin 5 → ℝ := fun i ↦ match i with | 0 => -1 | 1 => -1 | 2 => 2 | 3 => 2 | 4 => -2
    have hv_norm : v ⬝ᵥ v = 14 := by
      simp [dotProduct, Fin.sum_univ_five, v]
      norm_num
    have hv_quad : v ⬝ᵥ (ratioCounterexampleMatrix *ᵥ v) = 440 := by
      simp [dotProduct, Matrix.mulVec, Fin.sum_univ_five, ratioCounterexampleMatrix, v]
      norm_num
    have hray := dotProduct_mulVec_le_eigenvalues₀_zero
      (mem_weightedAdjSet_iff.mp ratioCounterexampleMatrix_mem).1 v
    rw [hv_norm, hv_quad] at hray
    change 440 ≤ lmax * 14 at hray
    linarith
  have hlt : lmin < lmax := by linarith
  have hbound := hspec hlt
  have hdenom_ge : 50 ≤ lmax - lmin := by linarith
  have hneg : lmin / (lmax - lmin) < 0 := div_neg_of_neg_of_pos (by linarith) (by linarith)
  rw [abs_of_neg hneg, hlmin_eq] at hbound
  have hbound' : (ratioCounterexampleGraph.indepNum : ℝ) ≤ 19 / (lmax - -19) * 5 := by
    simpa [neg_div] using hbound
  have hdiv_le : (19 : ℝ) / (lmax - -19) * 5 ≤ 19 / 50 * 5 := by
    have h1 : (19 : ℝ) / (lmax - -19) ≤ 19 / 50 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
    linarith
  have hind_real : (2 : ℝ) ≤ (ratioCounterexampleGraph.indepNum : ℝ) := by exact_mod_cast hind
  linarith

end RatioBoundErratum

/-- **Repaired weighted Hoffman ratio bound (`thm:ratio`)**: if `G` is a finite nonempty simple
graph and `A ∈ G.weightedAdjSet` has constant-`1` eigenvector with eigenvalue `λ_max` strictly
greater than `λ_min`, then `α(G) ≤ |λ_min / (λ_max - λ_min)| * |V|`. -/
theorem indepNum_le_ratio_bound [Fintype V] [Nonempty V] [DecidableEq V]
    (G : SimpleGraph V) {A : Matrix V V ℝ} (hA : A ∈ G.weightedAdjSet)
    (hrow : A *ᵥ (fun _ ↦ 1) =
      (mem_weightedAdjSet_iff.mp hA).1.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩ •
        fun _ ↦ 1)
    (hlt : (mem_weightedAdjSet_iff.mp hA).1.isHermitian.eigenvalues₀
        ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ <
      (mem_weightedAdjSet_iff.mp hA).1.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩) :
    let hH := (mem_weightedAdjSet_iff.mp hA).1.isHermitian
    let lmax := hH.eigenvalues₀ ⟨0, Fintype.card_pos⟩
    let lmin := hH.eigenvalues₀ ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
    (G.indepNum : ℝ) ≤ |lmin / (lmax - lmin)| * (Fintype.card V : ℝ) := by
  intro hH lmax lmin
  rcases mem_weightedAdjSet_iff.mp hA with ⟨hSymm, hdiag, hoff⟩
  have hAne : A ≠ 0 := by
    intro h0
    have heig0 : Matrix.IsHermitian.eigenvalues hH = 0 :=
      (Matrix.IsHermitian.eigenvalues_eq_zero_iff hH).mpr h0
    have heig₀0 : ∀ k, hH.eigenvalues₀ k = 0 := fun k ↦ by
      simpa only [Matrix.IsHermitian.eigenvalues, Equiv.symm_apply_apply, Pi.zero_apply] using
        congrFun heig0 (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V)) k)
    have hlmin0 : lmin = 0 := heig₀0 _
    have hlmax0 : lmax = 0 := heig₀0 _
    linarith
  have htr0 : A.trace = 0 := Finset.sum_eq_zero fun u _ ↦ hdiag u
  have hlmin_neg : lmin < 0 := eigenvalues₀_last_lt_zero_of_trace_eq_zero hSymm htr0 hAne
  have hdenom_pos : 0 < lmax - lmin := sub_pos.mpr hlt
  have hdiv_neg : lmin / (lmax - lmin) < 0 := div_neg_of_neg_of_pos hlmin_neg hdenom_pos
  rw [abs_of_neg hdiv_neg]
  obtain ⟨S, hS⟩ := G.exists_isNIndepSet_indepNum
  let n : ℝ := Fintype.card V
  have hn_pos : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  have hn_ne : n ≠ 0 := hn_pos.ne'
  let s : ℝ := G.indepNum
  have hScard : (S.card : ℝ) = s := by simp [s, hS.card_eq]
  rcases (Nat.cast_nonneg (α := ℝ) G.indepNum).eq_or_lt with hs0 | hs_pos
  · have hs_eq : s = 0 := hs0.symm
    change s ≤ -(lmin / (lmax - lmin)) * n
    rw [hs_eq]
    exact mul_nonneg (neg_nonneg.mpr hdiv_neg.le) hn_pos.le
  · let ones : V → ℝ := fun _ ↦ 1
    let χ : V → ℝ := fun v ↦ if v ∈ S then 1 else 0
    let c : ℝ := s / n
    let y₀ : V → ℝ := χ - c • ones
    have h11 : ones ⬝ᵥ ones = n := by simp [dotProduct, ones, n]
    have hχ1 : χ ⬝ᵥ ones = s := by
      simp [dotProduct, χ, ones, hScard]
    have hχχ : χ ⬝ᵥ χ = s := by
      simp [dotProduct, χ, hScard]
    have hy1 : y₀ ⬝ᵥ ones = 0 := by
      dsimp only [y₀]
      rw [sub_dotProduct, smul_dotProduct, smul_eq_mul, hχ1, h11]
      dsimp [c]
      field_simp [hn_ne]
      ring
    have hyy : y₀ ⬝ᵥ y₀ = s - s ^ 2 / n := by
      simp only [y₀, dotProduct_sub, sub_dotProduct, dotProduct_smul, smul_dotProduct,
        smul_eq_mul, hχχ, hχ1, h11, show ones ⬝ᵥ χ = χ ⬝ᵥ ones from dotProduct_comm _ _]
      dsimp [c]
      field_simp [hn_ne]
      ring
    have hχAχ : χ ⬝ᵥ (A *ᵥ χ) = 0 := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      refine Finset.sum_eq_zero fun u _ ↦ Finset.sum_eq_zero fun v _ ↦ ?_
      by_cases hu : u ∈ S <;> by_cases hv : v ∈ S
      · by_cases huv : u = v
        · subst huv; simp [hdiag u]
        · simp [hoff u v huv (hS.isIndepSet hu hv huv)]
      · simp [χ, hu, hv]
      · simp [χ, hu, hv]
      · simp [χ, hu, hv]
    have h1Ay : ones ⬝ᵥ (A *ᵥ y₀) = 0 := by
      have hsymm_dot : ones ⬝ᵥ (A *ᵥ y₀) = (A *ᵥ ones) ⬝ᵥ y₀ := by
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hSymm.eq]
      rw [hsymm_dot, hrow, smul_dotProduct, smul_eq_mul,
        dotProduct_comm ones y₀, hy1, mul_zero]
    have hyA1 : y₀ ⬝ᵥ (A *ᵥ ones) = 0 := by
      rw [hrow, dotProduct_smul, smul_eq_mul, hy1, mul_zero]
    have h1A1 : ones ⬝ᵥ (A *ᵥ ones) = lmax * n := by
      rw [hrow, dotProduct_smul, smul_eq_mul, h11]
    have hχ_split : χ = c • ones + y₀ := by
      ext v; simp [y₀]
    have hquad_eq : χ ⬝ᵥ (A *ᵥ χ) = lmax * s ^ 2 / n + y₀ ⬝ᵥ (A *ᵥ y₀) := by
      conv_lhs => rw [hχ_split]
      simp only [Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, add_dotProduct,
        dotProduct_smul, smul_dotProduct, smul_eq_mul, h1A1, h1Ay, hyA1]
      dsimp [c]
      field_simp [hn_ne]
      ring
    have hray := eigenvalues₀_last_le_dotProduct_mulVec hSymm y₀
    rw [hyy] at hray
    have hineq : lmax * s ^ 2 / n + lmin * (s - s ^ 2 / n) ≤ 0 := by linarith
    have hmul_n : 0 ≤ -(lmax * s ^ 2 / n + lmin * (s - s ^ 2 / n)) * n :=
      mul_nonneg (neg_nonneg.mpr hineq) hn_pos.le
    have hpoly : -(lmax * s ^ 2 / n + lmin * (s - s ^ 2 / n)) * n =
        s * (-lmin * n - (lmax - lmin) * s) := by
      field_simp [hn_ne]
      ring
    rw [hpoly] at hmul_n
    have hlin : 0 ≤ -lmin * n - (lmax - lmin) * s := nonneg_of_mul_nonneg_right hmul_n hs_pos
    change s ≤ -(lmin / (lmax - lmin)) * n
    have hrhs : -(lmin / (lmax - lmin)) * n = (-lmin * n) / (lmax - lmin) := by ring
    rw [hrhs, le_div_iff₀ hdenom_pos]
    linarith

/-- **Hoffman ratio bound (`thm:ratio`, ordinary adjacency matrix form)**: for any nonempty
`k`-regular finite simple graph (`1 ≤ k`), `α(G) ≤ |λ_min / (k - λ_min)| * |V|`. -/
theorem indepNum_le_hoffman_ratio_adjMatrix [Fintype V] [Nonempty V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} (hreg : G.IsRegularOfDegree k)
    (hk : 1 ≤ k) :
    let hA := (G.isSymm_adjMatrix (α := ℝ)).isHermitian
    let lmin := hA.eigenvalues₀ ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
    (G.indepNum : ℝ) ≤ |lmin / ((k : ℝ) - lmin)| * (Fintype.card V : ℝ) := by
  intro hA lmin
  have hlt : lmin < 0 := G.eigenvalues₀_last_adjMatrix_lt_zero hreg hk
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hdiv_neg : lmin / ((k : ℝ) - lmin) < 0 := div_neg_of_neg_of_pos hlt (by linarith)
  rw [abs_of_neg hdiv_neg]
  have hhoff := G.indepNum_le_hoffman_ratio hreg hk
  linarith [show -(Fintype.card V : ℝ) * lmin / ((k : ℝ) - lmin) =
    -(lmin / ((k : ℝ) - lmin)) * (Fintype.card V : ℝ) by ring]

/-- **Godsil's inertia tightness question (`qu:godsil`)**: does every finite simple graph `G`
admit a real symmetric weighted adjacency matrix `A ∈ G.weightedAdjSet` whose non-negative inertia
equals `G.indepNum`? -/
def GodsilInertiaTightnessQuestion : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
    ∃ (A : Matrix (Fin n) (Fin n) ℝ) (hA : A ∈ G.weightedAdjSet),
      G.indepNum = (mem_weightedAdjSet_iff.mp hA).1.isHermitian.nonnegInertia

/-- Definitional unfolding of `SimpleGraph.GodsilInertiaTightnessQuestion`. -/
theorem godsilInertiaTightnessQuestion_def :
    GodsilInertiaTightnessQuestion ↔
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
        ∃ (A : Matrix (Fin n) (Fin n) ℝ) (hA : A ∈ G.weightedAdjSet),
          G.indepNum = (mem_weightedAdjSet_iff.mp hA).1.isHermitian.nonnegInertia :=
  Iff.rfl

end SimpleGraph

/-! ### Section 2: Moment Bounds, Inertia Lemmas, and Matrix Scaling -/

namespace ProbabilityTheory

open _root_.ProbabilityTheory MeasureTheory

/-- **He–Zhang–Zhang fourth-moment deviation bound (`lem:HZZ`)**: for any random variable
`Y ∈ L^4(μ)` on a probability space and any `y > 0`,
`μ.real {0 ≤ Y} ≤ 1 - (4 / 9) * (2 √3 - 3) * (-2 E[Y]/y + 3 E[Y^2]/y^2 - E[Y^4]/y^4)`. -/
theorem hzz_fourth_moment_bound {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Y : Ω → ℝ} (hY : MemLp Y 4 μ)
    {y : ℝ} (hy : 0 < y) :
    μ.real {ω | 0 ≤ Y ω} ≤
      1 - (4 / 9 : ℝ) * (2 * Real.sqrt 3 - 3) *
        (-2 * (∫ ω, Y ω ∂μ) / y + 3 * (∫ ω, Y ω ^ 2 ∂μ) / y ^ 2 -
          (∫ ω, Y ω ^ 4 ∂μ) / y ^ 4) :=
  measureReal_ge_zero_le_of_memLp_four hY hy

/-- **Disproof of `lem:zelen` for general thresholds `a ∈ (-√E[Y^4], √E[Y^4])`**: the uniform
`±1` Rademacher random variable on `Bool` satisfies `E[Y] = 0`, `E[Y^2] = 1`, `E[Y^3] = 0`,
`E[Y^4] = 1`, and at `a = 1 / 2 ∈ (-1, 1)` gives `μ.real {Y < 1 / 2} = 1 / 2 < 1`. -/
theorem not_zelen_general_threshold :
    ¬ ∀ {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
      {Y : Ω → ℝ}, MemLp Y 4 μ →
      (∫ ω, Y ω ∂μ = 0) → (∫ ω, Y ω ^ 2 ∂μ = 1) → (∫ ω, Y ω ^ 3 ∂μ = 0) →
      ∀ a : ℝ, a ∈ Set.Ioo (-Real.sqrt (∫ ω, Y ω ^ 4 ∂μ)) (Real.sqrt (∫ ω, Y ω ^ 4 ∂μ)) →
      1 / (2 * Real.sqrt (∫ ω, Y ω ^ 4 ∂μ) * (Real.sqrt (∫ ω, Y ω ^ 4 ∂μ) - a)) ≤
        μ.real {ω | Y ω < a} := by
  intro h
  let p : PMF Bool := PMF.ofFintype (fun _ : Bool ↦ ENNReal.ofReal (1 / 2)) <| by
    rw [Fintype.sum_bool, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  let μ : Measure Bool := p.toMeasure
  let X : Bool → ℝ := fun b ↦ if b then 1 else -1
  have hint (g : Bool → ℝ) : ∫ b, g b ∂μ = (g true + g false) / 2 := by
    rw [PMF.integral_eq_sum, Fintype.sum_bool]
    simp only [p, PMF.ofFintype_apply, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 2),
      smul_eq_mul]
    ring
  have h1 : ∫ b, X b ∂μ = 0 := by rw [hint]; norm_num [X]
  have h2 : ∫ b, X b ^ 2 ∂μ = 1 := by rw [hint]; norm_num [X]
  have h3 : ∫ b, X b ^ 3 ∂μ = 0 := by rw [hint]; norm_num [X]
  have h4 : ∫ b, X b ^ 4 ∂μ = 1 := by rw [hint]; norm_num [X]
  have ha : (1 / 2 : ℝ) ∈ Set.Ioo (-Real.sqrt (∫ b, X b ^ 4 ∂μ))
      (Real.sqrt (∫ b, X b ^ 4 ∂μ)) := by
    rw [h4, Real.sqrt_one]
    exact ⟨by norm_num, by norm_num⟩
  have hz := h (MemLp.of_discrete (μ := μ)) h1 h2 h3 (1 / 2) ha
  have hset : {b : Bool | X b < 1 / 2} = {false} := by
    ext b
    cases b <;> simp [X] <;> norm_num
  have hmeas : μ.real {false} = 1 / 2 := by
    rw [measureReal_def, PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton false)]
    simp [p]
  rw [h4, Real.sqrt_one, hset, hmeas] at hz
  norm_num at hz

/-- **Repaired Zelen bound at threshold `a = 0` (`lem:zelen`)**: for any `Y ∈ L^4(μ)` on a
probability space with `E[Y] = 0`, `E[Y^2] = 1`, and `E[Y^3] = 0`,
`1 / (2 * E[Y^4]) ≤ μ.real {Y < 0}`. -/
theorem zelen_zero_threshold {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Y : Ω → ℝ} (hY : MemLp Y 4 μ)
    (h1 : ∫ ω, Y ω ∂μ = 0) (h2 : ∫ ω, Y ω ^ 2 ∂μ = 1) (h3 : ∫ ω, Y ω ^ 3 ∂μ = 0) :
    1 / (2 * ∫ ω, Y ω ^ 4 ∂μ) ≤ μ.real {ω | Y ω < 0} :=
  measureReal_lt_zero_ge_of_moments hY h1 h2 h3

/-- **Kwan–Wigderson anti-concentration bound (`lem:anticoncentration` (i), measure form)**:
if `X ∈ L^4(μ)` satisfies `E[X] = 0`, `E[X^2] = 1`, and `E[X^4] ≤ 2`, then
`√3 - 3 / 2 ≤ μ.real {0 < X}`. -/
theorem anticoncentration_general {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : MemLp X 4 μ)
    (h1 : ∫ ω, X ω ∂μ = 0) (h2 : ∫ ω, X ω ^ 2 ∂μ = 1) (h4 : ∫ ω, X ω ^ 4 ∂μ ≤ 2) :
    Real.sqrt 3 - 3 / 2 ≤ μ.real {ω | 0 < X ω} :=
  pos_measureReal_gt_zero_ge_of_fourth_moment_le_two hX h1 h2 h4

/-- **Kwan–Wigderson anti-concentration bound (`lem:anticoncentration` (ii), measure form)**:
if `X ∈ L^4(μ)` satisfies `E[X] = 0`, `E[X^2] = 1`, `E[X^3] = 0`, and `E[X^4] ≤ 2`, then
`1 / 4 ≤ μ.real {0 < X}`. -/
theorem anticoncentration_symm {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : MemLp X 4 μ)
    (h1 : ∫ ω, X ω ∂μ = 0) (h2 : ∫ ω, X ω ^ 2 ∂μ = 1)
    (h3 : ∫ ω, X ω ^ 3 ∂μ = 0) (h4 : ∫ ω, X ω ^ 4 ∂μ ≤ 2) :
    1 / 4 ≤ μ.real {ω | 0 < X ω} :=
  quarter_le_measureReal_gt_zero_of_third_moment_eq_zero hX h1 h2 h3 h4

/-- **Kwan–Wigderson anti-concentration bound (`lem:anticoncentration` (i), `Fin n → ℝ` form)**:
for `0 < n` and `f : Fin n → ℝ` with `∑ i, f i = 0`, `∑ i, f i ^ 2 = n`, and
`(∑ i, f i ^ 4) / n ≤ 2`, at least `(√3 - 3 / 2) * n` entries are strictly positive. -/
theorem anticoncentration_general_fin {n : ℕ} (hn : 0 < n) {f : Fin n → ℝ}
    (h1 : ∑ i, f i = 0) (h2 : ∑ i, f i ^ 2 = n) (h4 : (∑ i, f i ^ 4) / n ≤ 2) :
    (Real.sqrt 3 - 3 / 2) * n ≤ ((Finset.univ.filter fun i ↦ 0 < f i).card : ℝ) :=
  card_gt_zero_ge_of_fourth_moment_le_two_fin hn h1 h2 h4

/-- **Kwan–Wigderson anti-concentration bound (`lem:anticoncentration` (ii), `Fin n → ℝ` form)**:
for `0 < n` and `f : Fin n → ℝ` with `∑ i, f i = 0`, `∑ i, f i ^ 2 = n`, `∑ i, f i ^ 3 = 0`, and
`(∑ i, f i ^ 4) / n ≤ 2`, at least `n / 4` entries are strictly positive. -/
theorem anticoncentration_symm_fin {n : ℕ} (hn : 0 < n) {f : Fin n → ℝ}
    (h1 : ∑ i, f i = 0) (h2 : ∑ i, f i ^ 2 = n) (h3 : ∑ i, f i ^ 3 = 0)
    (h4 : (∑ i, f i ^ 4) / n ≤ 2) :
    (n : ℝ) / 4 ≤ ((Finset.univ.filter fun i ↦ 0 < f i).card : ℝ) :=
  quarter_mul_le_card_gt_zero_of_third_moment_eq_zero_fin hn h1 h2 h3 h4

end ProbabilityTheory

namespace Matrix

open _root_.Matrix

/-- **Sylvester's law of inertia (`lem:sylvester`, non-negative inertia)**: for any Hermitian
matrix `A` and invertible `Z`, `n_{≥ 0}(Z * A * Zᴴ) = n_{≥ 0}(A)`. -/
theorem IsHermitian.sylvester_nonnegInertia_eq {𝕜 V : Type*} [RCLike 𝕜] [Fintype V]
    [DecidableEq V] {A Z : Matrix V V 𝕜} (hZ : IsUnit Z.det) (hA : A.IsHermitian) :
    (_root_.Matrix.isHermitian_mul_mul_conjTranspose Z hA).nonnegInertia = hA.nonnegInertia :=
  hA.nonnegInertia_mul_mul_conjTranspose hZ

/-- **Sylvester's law of inertia (`lem:sylvester`, full inertia signature)**: for any Hermitian
matrix `A` and invertible `Z`, `B = Z * A * Zᴴ` has the same positive, negative, zero, and
non-negative eigenvalue counts as `A`. -/
theorem IsHermitian.sylvester_inertia_eq {𝕜 V : Type*} [RCLike 𝕜] [Fintype V] [DecidableEq V]
    {A Z : Matrix V V 𝕜} (hZ : IsUnit Z.det) (hA : A.IsHermitian) :
    let hB := _root_.Matrix.isHermitian_mul_mul_conjTranspose Z hA
    hB.posInertia = hA.posInertia ∧ hB.negInertia = hA.negInertia ∧
      (Z * A * Zᴴ).nullity = A.nullity ∧ hB.nonnegInertia = hA.nonnegInertia := by
  have hZH : IsUnit Zᴴ.det := by
    rw [_root_.Matrix.det_conjTranspose]
    exact hZ.star
  exact ⟨hA.posInertia_congr hZ, hA.negInertia_congr hZ,
    _root_.Matrix.nullity_congr hZ hZH A, hA.nonnegInertia_mul_mul_conjTranspose hZ⟩

/-- **Principal submatrix monotonicity (`lem:monotone`)**: for any Hermitian matrix `A` and
principal embedding `f : W ↪ V`, `n_{≥ 0}(A.submatrix f f) ≤ n_{≥ 0}(A)`. -/
theorem IsHermitian.submatrix_nonnegInertia_le {𝕜 V W : Type*} [RCLike 𝕜] [Fintype V]
    [DecidableEq V] [Fintype W] [DecidableEq W] {A : Matrix V V 𝕜} (hA : A.IsHermitian)
    (f : W ↪ V) :
    (hA.submatrix f).nonnegInertia ≤ hA.nonnegInertia :=
  hA.nonnegInertia_submatrix_le f

/-- **Disproof of `lem:CD` without `Nonempty V → M ≠ 0`**: on `Fin 2`, the zero matrix `0` is
symmetric, non-negative, and satisfies condition `(2)` vacuously, yet admits no doubly stochastic
scaling. -/
theorem not_csima_datta_without_nonzero :
    ¬ ∀ (n : ℕ) (M : Matrix (Fin n) (Fin n) ℝ), M.IsSymm → (∀ i j, 0 ≤ M i j) →
      ((∃ d : Fin n → ℝ, (∀ i, 0 < d i) ∧
          (_root_.Matrix.diagonal d * M * _root_.Matrix.diagonal d).IsDoublyStochastic) ↔
        ∀ a b : Fin n, M a b ≠ 0 →
          ∃ π : Equiv.Perm (Fin n), π a = b ∧ ∀ i, M i (π i) ≠ 0) := by
  intro h
  obtain ⟨hSymm, hNonneg, hPerm, hNo⟩ :=
    _root_.Matrix.not_exists_isDoublyStochastic_zero_finTwo_witness
  exact hNo ((h 2 0 hSymm hNonneg).mpr hPerm)

/-- **Repaired Csima–Datta symmetric scaling theorem (`lem:CD`)**: for a symmetric non-negative
real matrix `M` on `V` satisfying `Nonempty V → M ≠ 0`, `M` admits a strictly positive symmetric
doubly stochastic diagonal scaling `diagonal d * M * diagonal d` if and only if every nonzero
entry lies on a permutation diagonal of nonzero entries. -/
theorem csima_datta_iff {V : Type*} [Fintype V] [DecidableEq V] {M : Matrix V V ℝ}
    (hSymm : M.IsSymm) (hNonneg : ∀ i j, 0 ≤ M i j) (hNe : Nonempty V → M ≠ 0) :
    (∃ d : V → ℝ, (∀ i, 0 < d i) ∧
        (_root_.Matrix.diagonal d * M * _root_.Matrix.diagonal d).IsDoublyStochastic) ↔
      ∀ a b : V, M a b ≠ 0 → ∃ π : Equiv.Perm V, π a = b ∧ ∀ i, M i (π i) ≠ 0 :=
  _root_.Matrix.exists_pos_diagonal_mul_self_isDoublyStochastic_iff hSymm hNonneg hNe

/-- **Hall-condition symmetric doubly stochastic scaling (`lem:scaling`)**: if `M` is symmetric
with non-negative real entries and every nonempty zero block `S × T` satisfies `|S| + |T| < |V|`,
then there exists `d : V → ℝ` with `∀ i, 0 < d i` such that `diagonal d * M * diagonal d` is
doubly stochastic. -/
theorem hall_symmetric_scaling {V : Type*} [Fintype V] [DecidableEq V] {M : Matrix V V ℝ}
    (hSymm : M.IsSymm) (hNonneg : ∀ i j, 0 ≤ M i j)
    (hHall : ∀ S T : Finset V, S.Nonempty → T.Nonempty →
      (∀ s ∈ S, ∀ t ∈ T, M s t = 0) → S.card + T.card < Fintype.card V) :
    ∃ d : V → ℝ, (∀ i, 0 < d i) ∧
      (_root_.Matrix.diagonal d * M * _root_.Matrix.diagonal d).IsDoublyStochastic :=
  _root_.Matrix.exists_pos_diagonal_mul_self_isDoublyStochastic_of_card_add_lt hSymm hNonneg hHall

end Matrix

end Papers.arxiv_2312_04925
