module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mireille Boutin, Gregor Kemper, "Global
   Positioning: the Uniqueness Question and a New Solution Method", arXiv:2310.09261 (v1),
   https://arxiv.org/abs/2310.09261v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Set.Card
public import Papers.arxiv_2310_09261.Defs
public import TauCeti.Analysis.InnerProductSpace.MoorePenrose

import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Geometry.Euclidean.Projection

/-!
# Algebraic Solution Method for the Global Positioning Problem

This module formalizes Section 1 of Mireille Boutin and Gregor Kemper,
*Global Positioning: the Uniqueness Question and a New Solution Method* (`arXiv:2310.09261v1`),
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main results

* Equivalence between the fundamental pseudorange equations (`IsBasicSolution`),
  absolute-value equations (`IsAbsoluteSolution` with `IsArrivalBound`), expanded quadratic
  equations (`IsLinearizedEquiv`), and the matrix formulations `matrixA` and `matrixB`.
* Equivalence between non-coplanarity (`¬ ∃ H, IsAffineHyperplane H ∧ ∀ i, a i ∈ H`),
  full affine span (`affineSpan ℝ (Set.range a) = ⊤`), and full column rank
  `(matrixB a).rank = n + 1`, together with left Moore–Penrose pseudoinverse identities.
* Constant time-shift invariance (`t ↦ t - c`, `tObs ↦ tObs - c`) for solutions,
  `rank (matrixA)`, `vecU`, `quadLeadCoeff`, and `quadDiscriminant`.
* `lemma_lSide_vecV_scalarBeta`, `lemma_lSide_rank_lt_iff`, `lemma_lSide_unique`:
  characterization when `t = 0`.
* `theorem_tLateration_partA`, `theorem_tLateration_partB`, `theorem_tLateration_partC`,
  `theorem_tLateration_procedure`: correctness and 1-or-2-solution guarantee for
  `gpsProcedureOutput`.
* `remark_rLateration_oneDim_sameSide`, `remark_rLateration_oneDim_between`,
  `remark_rLateration_hyperplane`, `remark_rBancroft_origin_rank_drop`,
  `remark_rBancroft_origin_rank_drop_counterexample`, `rank_matrixB_translate`: one-dimensional,
  coplanar-reflection, and Bancroft comparisons.

## Formalization Notes

* `Remark 1.6` (, bullet 2 & ): adding `m ≤ n + 1` in
  `remark_rBancroft_origin_rank_drop` (`remark_rBancroft_origin_rank_drop_counterexample` for
  `m = 4, n = 2`). See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2310_09261

open scoped RealInnerProductSpace Matrix
open Matrix Finset

/-! ### Section 1.1: Equivalence of pseudorange equations -/

/-- Exact reception times satisfy the fundamental pseudorange equations. -/
theorem setupTimes_isBasicSolution {m n : ℕ} (a : Fin m → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    IsBasicSolution a (setupTimes a x t) (t, x) := fun i ↦ by simp [setupTimes_apply]

/-- The fundamental equations hold iff the absolute-value equations and arrival-time inequalities
both hold. -/
theorem isBasicSolution_iff_isAbsoluteSolution_and_isArrivalBound {m n : ℕ}
    (a : Fin m → EuclideanSpace ℝ (Fin n)) (tObs : Fin m → ℝ)
    (sol : ℝ × EuclideanSpace ℝ (Fin n)) :
    IsBasicSolution a tObs sol ↔ IsAbsoluteSolution a tObs sol ∧ IsArrivalBound tObs sol.1 := by
  constructor
  · intro h
    refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
    · have hi : 0 ≤ tObs i - sol.1 := by rw [← h i]; exact norm_nonneg _
      rw [h i, abs_of_nonneg hi]
    · have hi : 0 ≤ tObs i - sol.1 := by rw [← h i]; exact norm_nonneg _
      linarith
  · rintro ⟨habs, hbound⟩ i
    rw [habs i, abs_of_nonneg (sub_nonneg.mpr (hbound i))]

/-- Exact reception times satisfy the absolute-value equations. -/
theorem setupTimes_isAbsoluteSolution {m n : ℕ} (a : Fin m → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    IsAbsoluteSolution a (setupTimes a x t) (t, x) :=
  ((isBasicSolution_iff_isAbsoluteSolution_and_isArrivalBound a (setupTimes a x t) (t, x)).mp
    (setupTimes_isBasicSolution a x t)).1

/-- Lorentz signature quadratic-form expansion of `‖a_i - x'‖^2 - (t_i - t')^2`. -/
theorem lorentz_quadratic_sub {n : ℕ} (t_i t' : ℝ)
    (a_i x' : EuclideanSpace ℝ (Fin n)) :
    ‖a_i - x'‖ ^ 2 - (t_i - t') ^ 2 =
      (spacetimeVec t_i a_i - spacetimeVec t' x') ⬝ᵥ
        (lorentzMatrix n).mulVec (spacetimeVec t_i a_i - spacetimeVec t' x') := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp only [PiLp.sub_apply, dotProduct, Matrix.mulVec, Fin.sum_univ_succ, Pi.sub_apply,
    spacetimeVec_zero, spacetimeVec_succ]
  have hrow0 :
      (∑ j : Fin n, lorentzMatrix n 0 j.succ * (a_i j - x' j)) = 0 := by
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [lorentzMatrix_offDiag (Fin.succ_ne_zero j).symm, zero_mul]
  have hrowSucc (j : Fin n) :
      lorentzMatrix n j.succ 0 * (t_i - t') +
        ∑ k : Fin n, lorentzMatrix n j.succ k.succ * (a_i k - x' k) =
        a_i j - x' j := by
    rw [lorentzMatrix_offDiag (Fin.succ_ne_zero j), zero_mul, zero_add]
    have hsum :
        (∑ k : Fin n, lorentzMatrix n j.succ k.succ * (a_i k - x' k)) =
          ∑ k : Fin n, if j = k then a_i k - x' k else 0 := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      by_cases hjk : j = k
      · subst hjk
        simp [lorentzMatrix_succ_succ]
      · simp [hjk, lorentzMatrix_offDiag (Fin.succ_inj.ne.mpr hjk)]
    rw [hsum, Finset.sum_ite_eq]
    simp
  rw [hrow0, add_zero]
  simp_rw [hrowSucc]
  rw [lorentzMatrix_zero_zero]
  ring_nf

/-- Squaring and expanding turns  into . -/
theorem isAbsoluteSolution_iff_isLinearizedEquiv {m n : ℕ}
    (a : Fin m → EuclideanSpace ℝ (Fin n)) (tObs : Fin m → ℝ)
    (sol : ℝ × EuclideanSpace ℝ (Fin n)) :
    IsAbsoluteSolution a tObs sol ↔ IsLinearizedEquiv a tObs sol := by
  rw [isAbsoluteSolution_iff, isLinearizedEquiv_iff]
  refine forall_congr' fun i ↦ ?_
  have hsq :
      ‖a i - sol.2‖ = |tObs i - sol.1| ↔ ‖a i - sol.2‖ ^ 2 = (tObs i - sol.1) ^ 2 := by
    rw [← sq_abs (tObs i - sol.1), sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)]
  rw [hsq, norm_sub_sq_real]
  constructor <;> intro hi <;> linarith

private lemma two_inner_eq_sum {n : ℕ} (u v : EuclideanSpace ℝ (Fin n)) :
    2 * ⟪u, v⟫ = ∑ j : Fin n, (2 * u j) * v j := by
  rw [PiLp.inner_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [RCLike.inner_apply, conj_trivial]
  ring

private lemma matrixB_mulVec_apply {m n : ℕ} (a : Fin m → EuclideanSpace ℝ (Fin n))
    (w : Fin (n + 1) → ℝ) (i : Fin m) :
    (matrixB a).mulVec w i = (∑ j : Fin n, 2 * a i j * w j.castSucc) - w (Fin.last n) := by
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc]
  simp [matrixB_apply_castSucc, matrixB_apply_last]
  ring

private lemma matrixA_mulVec_apply {m n : ℕ} (a : Fin m → EuclideanSpace ℝ (Fin n))
    (tObs : Fin m → ℝ) (w : Fin (n + 2) → ℝ) (i : Fin m) :
    (matrixA a tObs).mulVec w i =
      -2 * tObs i * w 0 + (∑ j : Fin n, 2 * a i j * w j.castSucc.succ) -
        w (Fin.last (n + 1)) := by
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  simp_rw [matrixA_apply_zero, matrixA_apply_succ]
  rw [Fin.sum_univ_castSucc]
  simp [matrixB_apply_castSucc, matrixB_apply_last, Fin.succ_last]
  ring

/-- Matrix form of the expanded equations using `matrixA`. -/
theorem isLinearizedEquiv_iff_matrixA_mulVec {m n : ℕ}
    (a : Fin m → EuclideanSpace ℝ (Fin n)) (tObs : Fin m → ℝ)
    (sol : ℝ × EuclideanSpace ℝ (Fin n)) :
    IsLinearizedEquiv a tObs sol ↔
      (matrixA a tObs).mulVec (liftedUnknownVec sol.1 sol.2) = rhsVec a tObs := by
  rw [isLinearizedEquiv_iff, funext_iff]
  refine forall_congr' fun i ↦ ?_
  rw [matrixA_mulVec_apply]
  simp only [liftedUnknownVec_zero, liftedUnknownVec_succ, reducedUnknownVec_castSucc,
    liftedUnknownVec_last, rhsVec_apply]
  rw [← two_inner_eq_sum]
  constructor <;> intro hi <;> linarith

/-- Reduced matrix form of the expanded equations using `matrixB`. -/
theorem isLinearizedEquiv_iff_matrixB_mulVec {m n : ℕ}
    (a : Fin m → EuclideanSpace ℝ (Fin n)) (tObs : Fin m → ℝ)
    (sol : ℝ × EuclideanSpace ℝ (Fin n)) :
    IsLinearizedEquiv a tObs sol ↔
      (matrixB a).mulVec (reducedUnknownVec sol.1 sol.2) =
        (2 * sol.1) • tObs + rhsVec a tObs := by
  rw [isLinearizedEquiv_iff, funext_iff]
  refine forall_congr' fun i ↦ ?_
  rw [matrixB_mulVec_apply]
  simp only [reducedUnknownVec_castSucc, reducedUnknownVec_last, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, rhsVec_apply]
  rw [← two_inner_eq_sum]
  constructor <;> intro hi <;> linarith

/-! ### Section 1.2: Non-hyperplane condition, matrix ranks, and left pseudoinverse -/

private lemma exists_hyperplane_submodule_of_lt_top {n : ℕ}
    {W : Submodule ℝ (EuclideanSpace ℝ (Fin n))} (hW : W < ⊤) :
    ∃ W' : Submodule ℝ (EuclideanSpace ℝ (Fin n)),
      W ≤ W' ∧ Module.finrank ℝ W' + 1 = n := by
  have hfin : Module.finrank ℝ W < n := by
    calc
      Module.finrank ℝ W < Module.finrank ℝ (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin n))) :=
        Submodule.finrank_lt_finrank_of_lt hW
      _ = Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) := finrank_top _ _
      _ = n := finrank_euclideanSpace_fin
  have hsum : Module.finrank ℝ W + Module.finrank ℝ Wᗮ = n := by
    simpa [finrank_euclideanSpace_fin] using W.finrank_add_finrank_orthogonal
  have hpos : 0 < Module.finrank ℝ Wᗮ := by omega
  have hne : Wᗮ ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hpos
    exact Nat.lt_irrefl 0 hpos
  obtain ⟨w, hwW, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  refine ⟨(ℝ ∙ w)ᗮ, ?_, ?_⟩
  · intro v hv
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right, real_inner_comm]
    exact (Submodule.mem_orthogonal W w).mp hwW v hv
  · have hspan : Module.finrank ℝ (ℝ ∙ w) = 1 := finrank_span_singleton hw0
    have hsum' : Module.finrank ℝ (ℝ ∙ w) + Module.finrank ℝ (ℝ ∙ w)ᗮ = n := by
      simpa [finrank_euclideanSpace_fin] using (ℝ ∙ w).finrank_add_finrank_orthogonal
    omega

private lemma exists_affineHyperplane_of_finrank_direction_lt {n : ℕ}
    {S : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n))}
    (hS : (S : Set (EuclideanSpace ℝ (Fin n))).Nonempty)
    (hlt : Module.finrank ℝ S.direction < n) :
    ∃ H : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n)), IsAffineHyperplane H ∧ S ≤ H := by
  have hdir_lt : S.direction < ⊤ := by
    refine lt_of_le_of_ne le_top fun htop ↦ ?_
    rw [htop, finrank_top, finrank_euclideanSpace_fin] at hlt
    exact Nat.lt_irrefl n hlt
  obtain ⟨W', hle, hdim⟩ := exists_hyperplane_submodule_of_lt_top hdir_lt
  obtain ⟨p₀, hp₀⟩ := hS
  refine ⟨AffineSubspace.mk' p₀ W', ⟨⟨p₀, AffineSubspace.self_mem_mk' p₀ W'⟩, ?_⟩, ?_⟩
  · rw [AffineSubspace.direction_mk']
    exact hdim
  · intro q hq
    rw [AffineSubspace.mem_mk']
    exact hle (S.vsub_mem_direction hq hp₀)

/-- Points `a_1, ..., a_m ∈ ℝ^n` (`n ≥ 1`) do not lie on a common affine hyperplane if and only
if their affine span is all of `ℝ^n`. -/
theorem not_mem_affineHyperplane_iff_affineSpan_eq_top {m n : ℕ} (hn : 1 ≤ n)
    (a : Fin m → EuclideanSpace ℝ (Fin n)) :
    (¬ ∃ H, IsAffineHyperplane H ∧ ∀ i, a i ∈ H) ↔
      affineSpan ℝ (Set.range a) = ⊤ := by
  constructor
  · intro hnh
    by_contra hne
    rcases (Set.range a).eq_empty_or_nonempty with hemp | hne_range
    · have hbot_lt : (⊥ : Submodule ℝ (EuclideanSpace ℝ (Fin n))) < ⊤ := by
        rw [lt_top_iff_ne_top]
        intro hbot
        have h0 : (0 : ℕ) = n := by
          have := congrArg (fun S : Submodule ℝ (EuclideanSpace ℝ (Fin n)) ↦ Module.finrank ℝ S)
            hbot
          simpa [finrank_euclideanSpace_fin] using this
        omega
      obtain ⟨W', _, hdim⟩ := exists_hyperplane_submodule_of_lt_top hbot_lt
      apply hnh
      refine ⟨AffineSubspace.mk' 0 W', ⟨⟨0, AffineSubspace.self_mem_mk' 0 W'⟩, ?_⟩, fun i ↦ ?_⟩
      · rw [AffineSubspace.direction_mk']
        exact hdim
      · have : a i ∈ (∅ : Set _) := hemp ▸ ⟨i, rfl⟩
        exact this.elim
    · have hne_span : (affineSpan ℝ (Set.range a) : Set _).Nonempty :=
        hne_range.mono (subset_affineSpan ℝ _)
      have hdir_lt : (affineSpan ℝ (Set.range a)).direction < ⊤ := by
        rw [lt_top_iff_ne_top]
        intro hdir_eq
        apply hne
        exact AffineSubspace.ext_of_direction_eq
          (hdir_eq.trans (AffineSubspace.direction_top ℝ _ _).symm)
          ⟨hne_span.some, hne_span.some_mem, trivial⟩
      have hfin : Module.finrank ℝ (affineSpan ℝ (Set.range a)).direction < n := by
        calc
          Module.finrank ℝ (affineSpan ℝ (Set.range a)).direction <
              Module.finrank ℝ (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin n))) :=
            Submodule.finrank_lt_finrank_of_lt hdir_lt
          _ = Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) := finrank_top _ _
          _ = n := finrank_euclideanSpace_fin
      obtain ⟨H, hH, hle⟩ := exists_affineHyperplane_of_finrank_direction_lt hne_span hfin
      exact hnh ⟨H, hH, fun i ↦ hle (subset_affineSpan ℝ _ ⟨i, rfl⟩)⟩
  · rintro htop ⟨H, ⟨_, hdim⟩, ha⟩
    have hle : affineSpan ℝ (Set.range a) ≤ H :=
      affineSpan_le.mpr (Set.range_subset_iff.mpr ha)
    rw [htop, top_le_iff] at hle
    have hdir : H.direction = ⊤ := by simp [hle]
    rw [hdir, finrank_top, finrank_euclideanSpace_fin] at hdim
    omega

private lemma matrixB_mulVec_eq_zero_iff {m n : ℕ} (a : Fin m → EuclideanSpace ℝ (Fin n))
    (w : Fin (n + 1) → ℝ) :
    (matrixB a).mulVec w = 0 ↔
      ∀ i : Fin m, 2 * ⟪a i, WithLp.toLp 2 (fun j ↦ w j.castSucc)⟫ = w (Fin.last n) := by
  rw [funext_iff]
  refine forall_congr' fun i ↦ ?_
  rw [matrixB_mulVec_apply, Pi.zero_apply]
  have hinner :
      2 * ⟪a i, WithLp.toLp 2 (fun j : Fin n ↦ w j.castSucc)⟫ =
        ∑ j : Fin n, 2 * a i j * w j.castSucc := by
    rw [PiLp.inner_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [RCLike.inner_apply, conj_trivial]
    ring
  rw [hinner]
  constructor <;> intro hi <;> linarith

/-- The affine span of `a_1, ..., a_m` is `ℝ^n` if and only if `matrixB a` has full column rank
`n + 1`. -/
theorem affineSpan_eq_top_iff_matrixB_rank {m n : ℕ}
    (a : Fin m → EuclideanSpace ℝ (Fin n)) :
    affineSpan ℝ (Set.range a) = ⊤ ↔ (matrixB a).rank = n + 1 := by
  have hrk :
      (matrixB a).rank + Module.finrank ℝ (LinearMap.ker (matrixB a).mulVecLin) = n + 1 := by
    simpa [Matrix.rank, Module.finrank_pi, Fintype.card_fin] using
      LinearMap.finrank_range_add_finrank_ker (matrixB a).mulVecLin
  constructor
  · intro htop
    have hker : LinearMap.ker (matrixB a).mulVecLin = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro w hw
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, matrixB_mulVec_eq_zero_iff] at hw
      obtain ⟨-, i₀, rfl⟩ := AffineSubspace.nonempty_of_affineSpan_eq_top ℝ _ _ htop
      let u : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun j ↦ w j.castSucc)
      have hv : ∀ v ∈ vectorSpan ℝ (Set.range a), ⟪v, u⟫ = 0 := by
        intro v hv
        rw [vectorSpan_def] at hv
        induction hv using Submodule.span_induction with
        | mem y hy =>
            rcases hy with ⟨p, ⟨i, rfl⟩, q, ⟨j, rfl⟩, rfl⟩
            simp only [vsub_eq_sub, inner_sub_left]
            linarith [hw i, hw j]
        | zero => simp
        | add _ _ _ _ hx hy => simp [inner_add_left, hx, hy]
        | smul _ _ _ hx => simp [inner_smul_left, hx]
      have htop_v : vectorSpan ℝ (Set.range a) = ⊤ :=
        AffineSubspace.vectorSpan_eq_top_of_affineSpan_eq_top ℝ _ _ htop
      have hu0 : u = 0 := by
        have hself : ⟪u, u⟫ = 0 := hv u (htop_v ▸ Submodule.mem_top)
        exact inner_self_eq_zero.mp hself
      have hw_cast : ∀ j : Fin n, w j.castSucc = 0 := fun j ↦ by
        have := congrArg (fun z : EuclideanSpace ℝ (Fin n) ↦ z j) hu0
        simpa [u] using this
      have hw_last : w (Fin.last n) = 0 := by
        have := hw i₀
        have hu_zero : ⟪a i₀, u⟫ = 0 := by simp [hu0]
        linarith
      ext k
      refine Fin.lastCases hw_last hw_cast k
    rw [hker, finrank_bot, add_zero] at hrk
    exact hrk
  · intro hrank
    have hker : LinearMap.ker (matrixB a).mulVecLin = ⊥ := by
      rw [← Submodule.finrank_eq_zero]
      omega
    have hm_pos : 0 < m := by
      have hle : (matrixB a).rank ≤ m := by
        simpa [Matrix.rank, Module.finrank_pi, Fintype.card_fin] using
          Submodule.finrank_le (LinearMap.range (matrixB a).mulVecLin)
      omega
    let i₀ : Fin m := ⟨0, hm_pos⟩
    rw [AffineSubspace.affineSpan_eq_top_iff_vectorSpan_eq_top_of_nonempty ℝ _ _
      ⟨a i₀, Set.mem_range_self i₀⟩]
    by_contra hlt
    have hlt' : vectorSpan ℝ (Set.range a) < ⊤ := lt_of_le_of_ne le_top hlt
    have hsum :
        Module.finrank ℝ (vectorSpan ℝ (Set.range a)) +
          Module.finrank ℝ (vectorSpan ℝ (Set.range a))ᗮ = n := by
      simpa [finrank_euclideanSpace_fin] using
        (vectorSpan ℝ (Set.range a)).finrank_add_finrank_orthogonal
    have hfin : Module.finrank ℝ (vectorSpan ℝ (Set.range a)) < n := by
      calc
        Module.finrank ℝ (vectorSpan ℝ (Set.range a)) <
            Module.finrank ℝ (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin n))) :=
          Submodule.finrank_lt_finrank_of_lt hlt'
        _ = Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) := finrank_top _ _
        _ = n := finrank_euclideanSpace_fin
    have hpos_orth : 0 < Module.finrank ℝ (vectorSpan ℝ (Set.range a))ᗮ := by omega
    have hne_orth : (vectorSpan ℝ (Set.range a))ᗮ ≠ ⊥ := by
      intro hbot
      rw [hbot, finrank_bot] at hpos_orth
      exact Nat.lt_irrefl 0 hpos_orth
    obtain ⟨u, hu_orth, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_orth
    let w : Fin (n + 1) → ℝ := Fin.snoc (fun j ↦ u j) (2 * ⟪a i₀, u⟫)
    have hw_ker : w ∈ LinearMap.ker (matrixB a).mulVecLin := by
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, matrixB_mulVec_eq_zero_iff]
      intro i
      have hmem : a i - a i₀ ∈ vectorSpan ℝ (Set.range a) :=
        vsub_mem_vectorSpan ℝ (Set.mem_range_self i) (Set.mem_range_self i₀)
      have horth : ⟪a i - a i₀, u⟫ = 0 :=
        (Submodule.mem_orthogonal (vectorSpan ℝ (Set.range a)) u).mp hu_orth (a i - a i₀) hmem
      rw [inner_sub_left] at horth
      have hu_eq : WithLp.toLp 2 (fun j : Fin n ↦ w j.castSucc) = u := by
        ext j
        simp [w]
      rw [hu_eq]
      simp only [w, Fin.snoc_last]
      linarith
    rw [hker, Submodule.mem_bot] at hw_ker
    apply hu0
    ext j
    have := congrArg (fun f : Fin (n + 1) → ℝ ↦ f j.castSucc) hw_ker
    simpa [w] using this

/-- Points `a_1, ..., a_m ∈ ℝ^n` (`n ≥ 1`) do not lie on a common affine hyperplane if and only
if `matrixB a` has full column rank `n + 1`. -/
theorem not_mem_affineHyperplane_iff_matrixB_rank {m n : ℕ} (hn : 1 ≤ n)
    (a : Fin m → EuclideanSpace ℝ (Fin n)) :
    (¬ ∃ H, IsAffineHyperplane H ∧ ∀ i, a i ∈ H) ↔ (matrixB a).rank = n + 1 :=
  (not_mem_affineHyperplane_iff_affineSpan_eq_top hn a).trans
    (affineSpan_eq_top_iff_matrixB_rank a)

/-- If points `a_1, ..., a_m ∈ ℝ^n` (`n ≥ 1`) do not lie on a common affine hyperplane, then
`m ≥ n + 1`. -/
theorem not_mem_affineHyperplane_le_card {m n : ℕ} (hn : 1 ≤ n)
    {a : Fin m → EuclideanSpace ℝ (Fin n)}
    (hnh : ¬ ∃ H, IsAffineHyperplane H ∧ ∀ i, a i ∈ H) : n + 1 ≤ m := by
  have hrank : (matrixB a).rank = n + 1 :=
    (not_mem_affineHyperplane_iff_matrixB_rank hn a).mp hnh
  have hle : (matrixB a).rank ≤ m := by
    simpa [Matrix.rank, Module.finrank_pi, Fintype.card_fin] using
      Submodule.finrank_le (LinearMap.range (matrixB a).mulVecLin)
  omega

/-- Range containment `range (matrixB a) ≤ range (matrixA a tObs)`. -/
theorem range_matrixB_le_range_matrixA {m n : ℕ} (a : Fin m → EuclideanSpace ℝ (Fin n))
    (tObs : Fin m → ℝ) :
    LinearMap.range (matrixB a).mulVecLin ≤ LinearMap.range (matrixA a tObs).mulVecLin := by
  rintro y ⟨w, rfl⟩
  refine ⟨Fin.cons 0 w, ?_⟩
  ext i
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

/-- `rank(B) ≤ rank(A)`. -/
theorem rank_matrixB_le_rank_matrixA {m n : ℕ} (a : Fin m → EuclideanSpace ℝ (Fin n))
    (tObs : Fin m → ℝ) :
    (matrixB a).rank ≤ (matrixA a tObs).rank :=
  Submodule.finrank_mono (range_matrixB_le_range_matrixA a tObs)

/-- `rank(A) ≤ n + 2`. -/
theorem rank_matrixA_le {m n : ℕ} (a : Fin m → EuclideanSpace ℝ (Fin n)) (tObs : Fin m → ℝ) :
    (matrixA a tObs).rank ≤ n + 2 := by
  simpa [Matrix.rank, Module.finrank_pi, Fintype.card_fin] using
    (matrixA a tObs).mulVecLin.finrank_range_le

/-- A full-column-rank real matrix `M` has `(M^T M).det ≠ 0`. -/
theorem transpose_mul_self_det_ne_zero_of_rank_eq_card {r c : Type*} [Fintype r] [Fintype c]
    [DecidableEq c] (M : Matrix r c ℝ) (hM : M.rank = Fintype.card c) :
    (Mᵀ * M).det ≠ 0 := by
  have hrank : (Mᵀ * M).rank = Fintype.card c := (Matrix.rank_transpose_mul_self M).trans hM
  have hsurj : (Mᵀ * M).mulVec.Surjective := Matrix.mulVec_surjective_iff_rank_eq_card.mpr hrank
  have hinj : Function.Injective (Mᵀ * M).mulVec := by
    rw [← Matrix.coe_mulVecLin]
    exact LinearMap.injective_iff_surjective.mpr hsurj
  have hunit : IsUnit (Mᵀ * M) := Matrix.mulVec_injective_iff_isUnit.mp hinj
  exact ((Matrix.isUnit_iff_isUnit_det _).mp hunit).ne_zero

/-- A real `r × c` matrix of rank `c` satisfies `(M^T M).det ≠ 0`. -/
theorem transpose_mul_self_det_ne_zero {r c : ℕ} (M : Matrix (Fin r) (Fin c) ℝ)
    (hM : M.rank = c) : (Mᵀ * M).det ≠ 0 :=
  transpose_mul_self_det_ne_zero_of_rank_eq_card M (by simpa [Fintype.card_fin] using hM)

/-- Left Moore–Penrose pseudoinverse identity `leftPseudoinverse M * M = 1` when `M.rank = c`. -/
theorem leftPseudoinverse_mul_eq_one {r c : ℕ} (M : Matrix (Fin r) (Fin c) ℝ)
    (hM : M.rank = c) : leftPseudoinverse M * M = 1 := by
  have hdet : IsUnit (Mᵀ * M).det := Ne.isUnit (transpose_mul_self_det_ne_zero M hM)
  rw [leftPseudoinverse_def, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet]

/-- Left pseudoinverse recovers `w` from `M.mulVec w = b` when `M.rank = c`. -/
theorem leftPseudoinverse_mulVec_of_mulVec {r c : ℕ} (M : Matrix (Fin r) (Fin c) ℝ)
    (hM : M.rank = c) {w : Fin c → ℝ} {b : Fin r → ℝ} (hb : M.mulVec w = b) :
    (leftPseudoinverse M).mulVec b = w := by
  rw [← hb, Matrix.mulVec_mulVec, leftPseudoinverse_mul_eq_one M hM, Matrix.one_mulVec]

/-- For a full-column-rank real matrix `M`, `leftPseudoinverse M` coincides under
`Matrix.toEuclideanLin` with the canonical `TauCeti` Moore–Penrose pseudoinverse
`M.toEuclideanLin.moorePenroseInverse`. -/
theorem leftPseudoinverse_toEuclideanLin_eq_moorePenroseInverse {r c : ℕ}
    (M : Matrix (Fin r) (Fin c) ℝ) (hM : M.rank = c) :
    (leftPseudoinverse M).toEuclideanLin = M.toEuclideanLin.moorePenroseInverse := by
  let D : Matrix (Fin c) (Fin r) ℝ := leftPseudoinverse M
  have hDM : D * M = 1 := leftPseudoinverse_mul_eq_one M hM
  have h1 : M * D * M = M := by rw [Matrix.mul_assoc, hDM, Matrix.mul_one]
  have h2 : D * M * D = D := by rw [hDM, Matrix.one_mul]
  have h3 : (M * D).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    dsimp only [D]
    rw [leftPseudoinverse_def, ← Matrix.mul_assoc, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, Matrix.transpose_nonsing_inv, Matrix.transpose_mul,
      Matrix.transpose_transpose, Matrix.mul_assoc]
  have h4 : (D * M).IsHermitian := by
    rw [hDM]
    exact Matrix.isHermitian_one
  exact (LinearMap.isMoorePenroseInverse_iff_eq_moorePenroseInverse _).mp
    (Matrix.isMoorePenroseInverse_toEuclideanLin_of_penrose h1 h2 h3 h4)

/-! ### Section 1.3: Constant time-shift invariance -/

/-- Shifting emission time `t` by `c` shifts `setupTimes a x t` pointwise by `-c`. -/
theorem setupTimes_sub_const {m n : ℕ} (a : Fin m → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (t c : ℝ) :
    setupTimes a x (t - c) = fun i ↦ setupTimes a x t i - c := by
  ext i
  simp [setupTimes_apply]
  ring

/-- Constant time-shift preserves `IsBasicSolution`. -/
theorem isBasicSolution_shift {m n : ℕ} (a : Fin m → EuclideanSpace ℝ (Fin n))
    (tObs : Fin m → ℝ) (t' c : ℝ) (x' : EuclideanSpace ℝ (Fin n)) :
    IsBasicSolution a (fun i ↦ tObs i - c) (t' - c, x') ↔ IsBasicSolution a tObs (t', x') := by
  simp [isBasicSolution_iff]

/-- Constant time-shift preserves `IsAbsoluteSolution`. -/
theorem isAbsoluteSolution_shift {m n : ℕ} (a : Fin m → EuclideanSpace ℝ (Fin n))
    (tObs : Fin m → ℝ) (t' c : ℝ) (x' : EuclideanSpace ℝ (Fin n)) :
    IsAbsoluteSolution a (fun i ↦ tObs i - c) (t' - c, x') ↔
      IsAbsoluteSolution a tObs (t', x') := by
  simp [isAbsoluteSolution_iff]

/-- Constant time-shift preserves `IsArrivalBound`. -/
theorem isArrivalBound_shift {m : ℕ} (tObs : Fin m → ℝ) (t' c : ℝ) :
    IsArrivalBound (fun i ↦ tObs i - c) (t' - c) ↔ IsArrivalBound tObs t' := by
  simp [isArrivalBound_iff]

/-- Constant shift of `tObs` leaves `(matrixA a tObs).rank` invariant. -/
theorem rank_matrixA_shift {m n : ℕ} (a : Fin m → EuclideanSpace ℝ (Fin n))
    (tObs : Fin m → ℝ) (c : ℝ) :
    (matrixA a (fun i ↦ tObs i - c)).rank = (matrixA a tObs).rank := by
  let shiftW : ℝ → (Fin (n + 2) → ℝ) → (Fin (n + 2) → ℝ) := fun d w k ↦
    if k = Fin.last (n + 1) then w k - 2 * d * w 0 else w k
  have hmulVec (d : ℝ) (w : Fin (n + 2) → ℝ) :
      (matrixA a (fun i ↦ tObs i - d)).mulVec w = (matrixA a tObs).mulVec (shiftW d w) := by
    ext i
    rw [matrixA_mulVec_apply, matrixA_mulVec_apply]
    have h0_ne : (0 : Fin (n + 2)) ≠ Fin.last (n + 1) := by simp [Fin.ext_iff]
    have hcast_ne (j : Fin n) : j.castSucc.succ ≠ Fin.last (n + 1) := by
      simp [Fin.ext_iff]
      omega
    have hsum :
        (∑ j : Fin n, 2 * a i j * shiftW d w j.castSucc.succ) =
          ∑ j : Fin n, 2 * a i j * w j.castSucc.succ := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [shiftW, hcast_ne j]
    simp only [shiftW, h0_ne, ↓reduceIte]
    rw [hsum]
    ring
  have hrange :
      LinearMap.range (matrixA a (fun i ↦ tObs i - c)).mulVecLin =
        LinearMap.range (matrixA a tObs).mulVecLin := by
    ext y
    constructor
    · rintro ⟨w, rfl⟩
      exact ⟨shiftW c w, (hmulVec c w).symm⟩
    · rintro ⟨w, rfl⟩
      refine ⟨shiftW (-c) w, ?_⟩
      change (matrixA a (fun i ↦ tObs i - c)).mulVec (shiftW (-c) w) = (matrixA a tObs).mulVec w
      rw [hmulVec c (shiftW (-c) w)]
      congr 1
      ext k
      by_cases hk : k = Fin.last (n + 1)
      · subst hk
        have h0_ne : (0 : Fin (n + 2)) ≠ Fin.last (n + 1) := by simp [Fin.ext_iff]
        simp [shiftW, h0_ne]
      · simp [shiftW, hk]
  rw [Matrix.rank, Matrix.rank, hrange]

private lemma matrixB_mulVec_constBasis {m n : ℕ} (a : Fin m → EuclideanSpace ℝ (Fin n)) :
    (matrixB a).mulVec (Fin.snoc (fun _ : Fin n ↦ (0 : ℝ)) (-1 : ℝ)) = fun _ ↦ (1 : ℝ) := by
  ext i
  rw [matrixB_mulVec_apply]
  simp

private lemma leftPseudoinverse_matrixB_ones {m n : ℕ} (a : Fin m → EuclideanSpace ℝ (Fin n))
    (hB : (matrixB a).rank = n + 1) :
    (leftPseudoinverse (matrixB a)).mulVec (fun _ ↦ (1 : ℝ)) =
      Fin.snoc (fun _ : Fin n ↦ (0 : ℝ)) (-1 : ℝ) :=
  leftPseudoinverse_mulVec_of_mulVec (matrixB a) hB (matrixB_mulVec_constBasis a)

private lemma uvCombinedVec_shift {m n : ℕ} (a : Fin m → EuclideanSpace ℝ (Fin n))
    (hB : (matrixB a).rank = n + 1) (tObs : Fin m → ℝ) (c : ℝ) :
    uvCombinedVec a (fun i ↦ tObs i - c) =
      uvCombinedVec a tObs - (2 * c) • Fin.snoc (fun _ : Fin n ↦ (0 : ℝ)) (-1 : ℝ) := by
  have ht : (fun i ↦ tObs i - c) = tObs - c • (fun _ ↦ (1 : ℝ)) := by
    ext i
    simp
  rw [uvCombinedVec_def, ht, Matrix.mulVec_sub, Matrix.mulVec_smul,
    leftPseudoinverse_matrixB_ones a hB, smul_sub, smul_smul, uvCombinedVec_def]

/-- Constant time-shift leaves `vecU` invariant when `matrixB` has full column rank. -/
theorem vecU_shift {m n : ℕ} (a : Fin m → EuclideanSpace ℝ (Fin n))
    (hB : (matrixB a).rank = n + 1) (tObs : Fin m → ℝ) (c : ℝ) :
    vecU a (fun i ↦ tObs i - c) = vecU a tObs := by
  ext j
  simp [vecU_apply, uvCombinedVec_shift a hB]

/-- Constant time-shift translates `scalarAlpha` by `+ c` when `matrixB` has full column rank. -/
theorem scalarAlpha_shift {m n : ℕ} (a : Fin m → EuclideanSpace ℝ (Fin n))
    (hB : (matrixB a).rank = n + 1) (tObs : Fin m → ℝ) (c : ℝ) :
    scalarAlpha a (fun i ↦ tObs i - c) = scalarAlpha a tObs + c := by
  have h1 := two_mul_scalarAlpha a (fun i ↦ tObs i - c)
  have h2 := two_mul_scalarAlpha a tObs
  rw [uvCombinedVec_shift a hB, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Fin.snoc_last] at h1
  linarith

private lemma vBetaCombinedVec_shift {m n : ℕ} (a : Fin m → EuclideanSpace ℝ (Fin n))
    (hB : (matrixB a).rank = n + 1) (tObs : Fin m → ℝ) (c : ℝ) :
    vBetaCombinedVec a (fun i ↦ tObs i - c) =
      vBetaCombinedVec a tObs + c • uvCombinedVec a tObs -
        (c ^ 2) • Fin.snoc (fun _ : Fin n ↦ (0 : ℝ)) (-1 : ℝ) := by
  have hrhs :
      rhsVec a (fun i ↦ tObs i - c) =
        rhsVec a tObs + (2 * c) • tObs - (c ^ 2) • (fun _ ↦ (1 : ℝ)) := by
    ext i
    simp [rhsVec_apply]
    ring
  rw [vBetaCombinedVec_def, hrhs, Matrix.mulVec_sub, Matrix.mulVec_add, Matrix.mulVec_smul,
    Matrix.mulVec_smul, leftPseudoinverse_matrixB_ones a hB, vBetaCombinedVec_def,
    uvCombinedVec_def, smul_smul, mul_comm c 2, ← smul_smul]

/-- Constant time-shift transforms `vecV` into `vecV + c • vecU` when `matrixB` has full column
rank. -/
theorem vecV_shift {m n : ℕ} (a : Fin m → EuclideanSpace ℝ (Fin n))
    (hB : (matrixB a).rank = n + 1) (tObs : Fin m → ℝ) (c : ℝ) :
    vecV a (fun i ↦ tObs i - c) = vecV a tObs + c • vecU a tObs := by
  ext j
  simp [vecV_apply, vBetaCombinedVec_shift a hB]

/-- Constant time-shift transforms `scalarBeta` into `β + 2 c α + c^2` when `matrixB` has full
column rank. -/
theorem scalarBeta_shift {m n : ℕ} (a : Fin m → EuclideanSpace ℝ (Fin n))
    (hB : (matrixB a).rank = n + 1) (tObs : Fin m → ℝ) (c : ℝ) :
    scalarBeta a (fun i ↦ tObs i - c) =
      scalarBeta a tObs + 2 * c * scalarAlpha a tObs + c ^ 2 := by
  rw [scalarBeta_def, vBetaCombinedVec_shift a hB, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
    Pi.smul_apply, smul_eq_mul, smul_eq_mul, Fin.snoc_last, ← scalarBeta_def,
    ← two_mul_scalarAlpha]
  ring

/-- Constant time-shift leaves `quadLeadCoeff` invariant when `matrixB` has full column rank. -/
theorem quadLeadCoeff_shift {m n : ℕ} (a : Fin m → EuclideanSpace ℝ (Fin n))
    (hB : (matrixB a).rank = n + 1) (tObs : Fin m → ℝ) (c : ℝ) :
    quadLeadCoeff a (fun i ↦ tObs i - c) = quadLeadCoeff a tObs := by
  simp [quadLeadCoeff_def, vecU_shift a hB]

/-- Constant time-shift transforms `quadHalfLinearCoeff` into `B_half + c A_lead`. -/
theorem quadHalfLinearCoeff_shift {m n : ℕ} (a : Fin m → EuclideanSpace ℝ (Fin n))
    (hB : (matrixB a).rank = n + 1) (tObs : Fin m → ℝ) (c : ℝ) :
    quadHalfLinearCoeff a (fun i ↦ tObs i - c) =
      quadHalfLinearCoeff a tObs + c * quadLeadCoeff a tObs := by
  rw [quadHalfLinearCoeff_def, vecU_shift a hB, vecV_shift a hB, scalarAlpha_shift a hB,
    quadHalfLinearCoeff_def, quadLeadCoeff_def, inner_add_right, inner_smul_right,
    real_inner_self_eq_norm_sq]
  ring

/-- Constant time-shift transforms `quadConstCoeff` into `C + 2 c B_half + c^2 A_lead`. -/
theorem quadConstCoeff_shift {m n : ℕ} (a : Fin m → EuclideanSpace ℝ (Fin n))
    (hB : (matrixB a).rank = n + 1) (tObs : Fin m → ℝ) (c : ℝ) :
    quadConstCoeff a (fun i ↦ tObs i - c) =
      quadConstCoeff a tObs + 2 * c * quadHalfLinearCoeff a tObs +
        c ^ 2 * quadLeadCoeff a tObs := by
  rw [quadConstCoeff_def, vecV_shift a hB, scalarBeta_shift a hB, quadConstCoeff_def,
    quadHalfLinearCoeff_def, quadLeadCoeff_def, norm_add_sq_real, norm_smul, Real.norm_eq_abs,
    mul_pow, sq_abs, inner_smul_right, real_inner_comm]
  ring

/-- Constant time-shift leaves `quadDiscriminant` invariant when `matrixB` has full column rank. -/
theorem quadDiscriminant_shift {m n : ℕ} (a : Fin m → EuclideanSpace ℝ (Fin n))
    (hB : (matrixB a).rank = n + 1) (tObs : Fin m → ℝ) (c : ℝ) :
    quadDiscriminant a (fun i ↦ tObs i - c) = quadDiscriminant a tObs := by
  rw [quadDiscriminant_def, quadLeadCoeff_shift a hB, quadHalfLinearCoeff_shift a hB,
    quadConstCoeff_shift a hB, quadDiscriminant_def]
  ring

/-- Constant time-shift preserves `IsQuadraticSolution` when `matrixB` has full column rank. -/
theorem isQuadraticSolution_shift {m n : ℕ} (a : Fin m → EuclideanSpace ℝ (Fin n))
    (hB : (matrixB a).rank = n + 1) (tObs : Fin m → ℝ) (t' c : ℝ)
    (x' : EuclideanSpace ℝ (Fin n)) :
    IsQuadraticSolution a (fun i ↦ tObs i - c) (t' - c, x') ↔
      IsQuadraticSolution a tObs (t', x') := by
  simp only [isQuadraticSolution_iff, quadLeadCoeff_shift a hB,
    quadHalfLinearCoeff_shift a hB, quadConstCoeff_shift a hB, vecU_shift a hB, vecV_shift a hB]
  constructor
  · rintro ⟨hq, hx⟩
    refine ⟨by linear_combination hq, ?_⟩
    rw [hx]
    module
  · rintro ⟨hq, hx⟩
    refine ⟨by linear_combination hq, ?_⟩
    rw [hx]
    module

/-! ### Section 1.4: The `t = 0` characterization -/

private lemma vecV_scalarBeta_of_rank_matrixB {m n : ℕ}
    {a : Fin m → EuclideanSpace ℝ (Fin n)} (hB : (matrixB a).rank = n + 1)
    (x : EuclideanSpace ℝ (Fin n)) :
    vecV a (setupTimes a x 0) = x ∧ scalarBeta a (setupTimes a x 0) = ‖x‖ ^ 2 := by
  have hmul :
      (matrixB a).mulVec (Fin.snoc (fun j : Fin n ↦ x j) (‖x‖ ^ 2)) =
        rhsVec a (setupTimes a x 0) := by
    ext i
    rw [matrixB_mulVec_apply]
    simp only [Fin.snoc_castSucc, Fin.snoc_last, rhsVec_apply, setupTimes_apply, add_zero]
    rw [← two_inner_eq_sum, norm_sub_sq_real]
    ring
  have hcomb : vBetaCombinedVec a (setupTimes a x 0) =
      Fin.snoc (fun j : Fin n ↦ x j) (‖x‖ ^ 2) :=
    leftPseudoinverse_mulVec_of_mulVec (matrixB a) hB hmul
  refine ⟨?_, ?_⟩
  · ext j
    simp [vecV_apply, hcomb]
  · simp [scalarBeta_def, hcomb]

private lemma unique_of_rank_matrixB {m n : ℕ} {a : Fin m → EuclideanSpace ℝ (Fin n)}
    (hB : (matrixB a).rank = n + 1) (x u' : EuclideanSpace ℝ (Fin n)) (α' : ℝ)
    (h : ∀ i : Fin m, ⟪u', a i⟫ - α' = ‖a i - x‖) :
    u' = vecU a (setupTimes a x 0) ∧ α' = scalarAlpha a (setupTimes a x 0) := by
  have hmul :
      (matrixB a).mulVec (Fin.snoc (fun j : Fin n ↦ u' j) (2 * α')) =
        (2 : ℝ) • setupTimes a x 0 := by
    ext i
    rw [matrixB_mulVec_apply]
    simp only [Fin.snoc_castSucc, Fin.snoc_last, Pi.smul_apply, smul_eq_mul, setupTimes_apply,
      add_zero]
    rw [← two_inner_eq_sum, real_inner_comm]
    linarith [h i]
  have hcomb :
      Fin.snoc (fun j : Fin n ↦ u' j) (2 * α') = uvCombinedVec a (setupTimes a x 0) := by
    rw [uvCombinedVec_def, ← Matrix.mulVec_smul]
    exact (leftPseudoinverse_mulVec_of_mulVec (matrixB a) hB hmul).symm
  refine ⟨?_, ?_⟩
  · ext j
    have hj := congrArg (fun f : Fin (n + 1) → ℝ ↦ f j.castSucc) hcomb
    simpa [vecU_apply] using hj
  · have hl := congrArg (fun f : Fin (n + 1) → ℝ ↦ f (Fin.last n)) hcomb
    rw [Fin.snoc_last, ← two_mul_scalarAlpha] at hl
    linarith

private lemma rank_lt_iff_of_rank_matrixB {m n : ℕ} {a : Fin m → EuclideanSpace ℝ (Fin n)}
    (hB : (matrixB a).rank = n + 1) (x : EuclideanSpace ℝ (Fin n)) :
    (matrixA a (setupTimes a x 0)).rank < n + 2 ↔
      ∀ i : Fin m,
        ⟪vecU a (setupTimes a x 0), a i⟫ - scalarAlpha a (setupTimes a x 0) = ‖a i - x‖ := by
  let tObs := setupTimes a x 0
  have hrk :
      (matrixA a tObs).rank + Module.finrank ℝ (LinearMap.ker (matrixA a tObs).mulVecLin) =
        n + 2 := by
    simpa [Matrix.rank, Module.finrank_pi, Fintype.card_fin] using
      LinearMap.finrank_range_add_finrank_ker (matrixA a tObs).mulVecLin
  constructor
  · intro hlt
    have hker_pos : 0 < Module.finrank ℝ (LinearMap.ker (matrixA a tObs).mulVecLin) := by
      dsimp only [tObs] at hrk ⊢
      omega
    have hker_ne : LinearMap.ker (matrixA a tObs).mulVecLin ≠ ⊥ := by
      intro hbot
      rw [hbot, finrank_bot] at hker_pos
      exact Nat.lt_irrefl 0 hker_pos
    obtain ⟨w, hw_ker, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hw_ker
    have hw0_ne : w 0 ≠ 0 := by
      intro hw0_eq
      let wTail : Fin (n + 1) → ℝ := fun k ↦ w k.succ
      have hw_eq : w = Fin.cons 0 wTail := by
        ext k
        refine Fin.cases hw0_eq (fun _ ↦ rfl) k
      have hBmul : (matrixB a).mulVec wTail = 0 := by
        ext i
        have hi := congr_fun hw_ker i
        simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, hw_eq] using hi
      have hkerB : LinearMap.ker (matrixB a).mulVecLin = ⊥ := by
        have hrkB :
            (matrixB a).rank + Module.finrank ℝ (LinearMap.ker (matrixB a).mulVecLin) =
              n + 1 := by
          simpa [Matrix.rank, Module.finrank_pi, Fintype.card_fin] using
            LinearMap.finrank_range_add_finrank_ker (matrixB a).mulVecLin
        rw [← Submodule.finrank_eq_zero]
        omega
      have hwTail0 : wTail = 0 := by
        change (matrixB a).mulVecLin wTail = 0 at hBmul
        rw [← LinearMap.mem_ker, hkerB, Submodule.mem_bot] at hBmul
        exact hBmul
      apply hw0
      rw [hw_eq, hwTail0]
      ext k
      refine Fin.cases rfl (fun _ ↦ rfl) k
    let z : Fin (n + 2) → ℝ := (w 0)⁻¹ • w
    have hz0 : z 0 = 1 := by simp [z, inv_mul_cancel₀ hw0_ne]
    have hzmul : (matrixA a tObs).mulVec z = 0 := by
      simp [z, Matrix.mulVec_smul, hw_ker]
    let u' : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun j : Fin n ↦ z j.castSucc.succ)
    let α' : ℝ := z (Fin.last (n + 1)) / 2
    have hside : ∀ i : Fin m, ⟪u', a i⟫ - α' = ‖a i - x‖ := by
      intro i
      have hi := congr_fun hzmul i
      rw [matrixA_mulVec_apply, hz0, Pi.zero_apply] at hi
      have hinner : 2 * ⟪u', a i⟫ = ∑ j : Fin n, 2 * a i j * z j.castSucc.succ := by
        rw [real_inner_comm, PiLp.inner_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [u', RCLike.inner_apply, conj_trivial]
        ring
      rw [← hinner] at hi
      have ht : tObs i = ‖a i - x‖ := by simp [tObs]
      dsimp only [α']
      linarith
    obtain ⟨hu, hα⟩ := unique_of_rank_matrixB hB x u' α' hside
    simpa [hu, hα] using hside
  · intro hside
    let z : Fin (n + 2) → ℝ := Fin.cons 1 (uvCombinedVec a tObs)
    have hz_ker : z ∈ LinearMap.ker (matrixA a tObs).mulVecLin := by
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
      ext i
      rw [matrixA_mulVec_apply, Pi.zero_apply]
      have hz0 : z 0 = 1 := by simp [z]
      have hzCast (j : Fin n) : z j.castSucc.succ = uvCombinedVec a tObs j.castSucc := by
        simp [z]
      have hzLast : z (Fin.last (n + 1)) = uvCombinedVec a tObs (Fin.last n) := by
        rw [← Fin.succ_last]
        simp [z]
      have hinner :
          2 * ⟪vecU a tObs, a i⟫ = ∑ j : Fin n, 2 * a i j * z j.castSucc.succ := by
        rw [real_inner_comm, PiLp.inner_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [hzCast j]
        simp only [vecU_apply, RCLike.inner_apply, conj_trivial]
        ring
      rw [hz0, hzLast, ← hinner, ← two_mul_scalarAlpha]
      have hi := hside i
      have ht : tObs i = ‖a i - x‖ := by simp [tObs]
      linarith
    have hz_ne : z ≠ 0 := by
      intro hz0
      have := congr_fun hz0 0
      simp [z] at this
    have hker_ne : LinearMap.ker (matrixA a tObs).mulVecLin ≠ ⊥ := by
      intro hbot
      rw [hbot, Submodule.mem_bot] at hz_ker
      exact hz_ne hz_ker
    have hker_pos : 0 < Module.finrank ℝ (LinearMap.ker (matrixA a tObs).mulVecLin) :=
      Nat.pos_of_ne_zero fun h0 ↦ hker_ne (Submodule.finrank_eq_zero.mp h0)
    dsimp only [tObs] at hrk hker_pos
    omega

/-- In `Setup` with `t = 0`, `vecV = x` and `scalarBeta = ‖x‖^2`. -/
theorem lemma_lSide_vecV_scalarBeta {m n : ℕ} {a : Fin m → EuclideanSpace ℝ (Fin n)}
    (hn : 1 ≤ n) (hnh : ¬ ∃ H, IsAffineHyperplane H ∧ ∀ i, a i ∈ H)
    (x : EuclideanSpace ℝ (Fin n)) :
    vecV a (setupTimes a x 0) = x ∧ scalarBeta a (setupTimes a x 0) = ‖x‖ ^ 2 :=
  vecV_scalarBeta_of_rank_matrixB ((not_mem_affineHyperplane_iff_matrixB_rank hn a).mp hnh) x

/-- In `Setup` with `t = 0`, `rank(A) < n + 2` iff `⟪u, a_i⟫ - α = ‖a_i - x‖` for all `i`. -/
theorem lemma_lSide_rank_lt_iff {m n : ℕ} {a : Fin m → EuclideanSpace ℝ (Fin n)}
    (hn : 1 ≤ n) (hnh : ¬ ∃ H, IsAffineHyperplane H ∧ ∀ i, a i ∈ H)
    (x : EuclideanSpace ℝ (Fin n)) :
    (matrixA a (setupTimes a x 0)).rank < n + 2 ↔
      ∀ i : Fin m,
        ⟪vecU a (setupTimes a x 0), a i⟫ - scalarAlpha a (setupTimes a x 0) = ‖a i - x‖ :=
  rank_lt_iff_of_rank_matrixB ((not_mem_affineHyperplane_iff_matrixB_rank hn a).mp hnh) x

/-- Uniqueness of `(u, α)` satisfying `⟪u', a_i⟫ - α' = ‖a_i - x‖` for all `i`. -/
theorem lemma_lSide_unique {m n : ℕ} {a : Fin m → EuclideanSpace ℝ (Fin n)}
    (hn : 1 ≤ n) (hnh : ¬ ∃ H, IsAffineHyperplane H ∧ ∀ i, a i ∈ H)
    (x u' : EuclideanSpace ℝ (Fin n)) (α' : ℝ)
    (h : ∀ i : Fin m, ⟪u', a i⟫ - α' = ‖a i - x‖) :
    u' = vecU a (setupTimes a x 0) ∧ α' = scalarAlpha a (setupTimes a x 0) :=
  unique_of_rank_matrixB ((not_mem_affineHyperplane_iff_matrixB_rank hn a).mp hnh) x u' α' h

/-! ### Section 1.5: Correctness of the algebraic solution procedure -/

/-- When `rank(A) = n + 2`, the full-rank linear formula recovers `(t, x)` as the unique solution
of both  and . -/
theorem theorem_tLateration_partA {m n : ℕ} {a : Fin m → EuclideanSpace ℝ (Fin n)}
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ)
    (hA : (matrixA a (setupTimes a x t)).rank = n + 2) :
    fullRankSolution a (setupTimes a x t) = (t, x) ∧
      {sol | IsAbsoluteSolution a (setupTimes a x t) sol} = {(t, x)} ∧
      {sol | IsBasicSolution a (setupTimes a x t) sol} = {(t, x)} := by
  let tObs := setupTimes a x t
  have hsol_eq : ∀ sol : ℝ × EuclideanSpace ℝ (Fin n),
      IsAbsoluteSolution a tObs sol → sol = fullRankSolution a tObs := by
    intro sol hsol
    have hmul :
        (matrixA a tObs).mulVec (liftedUnknownVec sol.1 sol.2) = rhsVec a tObs :=
      (isLinearizedEquiv_iff_matrixA_mulVec a tObs sol).mp
        ((isAbsoluteSolution_iff_isLinearizedEquiv a tObs sol).mp hsol)
    have hpinv :
        (leftPseudoinverse (matrixA a tObs)).mulVec (rhsVec a tObs) =
          liftedUnknownVec sol.1 sol.2 :=
      leftPseudoinverse_mulVec_of_mulVec (matrixA a tObs) hA hmul
    have hvec : fullRankSolutionVec a tObs =
        (deleteLastMatrix n).mulVec (liftedUnknownVec sol.1 sol.2) := by
      rw [fullRankSolutionVec_def, ← Matrix.mulVec_mulVec, hpinv]
    ext
    · simp [fullRankSolution_fst, hvec]
    · simp [fullRankSolution_snd_apply, hvec]
  have hfull : fullRankSolution a tObs = (t, x) :=
    (hsol_eq (t, x) (setupTimes_isAbsoluteSolution a x t)).symm
  have habs : {sol | IsAbsoluteSolution a tObs sol} = {(t, x)} := by
    ext sol
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · intro h
      rw [hsol_eq sol h, hfull]
    · rintro rfl
      exact setupTimes_isAbsoluteSolution a x t
  have hbasic : {sol | IsBasicSolution a tObs sol} = {(t, x)} := by
    ext sol
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · intro h
      have h' : sol ∈ {s | IsAbsoluteSolution a tObs s} :=
        ((isBasicSolution_iff_isAbsoluteSolution_and_isArrivalBound a tObs sol).mp h).1
      rwa [habs, Set.mem_singleton_iff] at h'
    · rintro rfl
      exact setupTimes_isBasicSolution a x t
  exact ⟨hfull, habs, hbasic⟩

private lemma isQuadraticSolution_iff_combined {m n : ℕ}
    (a : Fin m → EuclideanSpace ℝ (Fin n)) (tObs : Fin m → ℝ)
    (sol : ℝ × EuclideanSpace ℝ (Fin n)) :
    IsQuadraticSolution a tObs sol ↔
      reducedUnknownVec sol.1 sol.2 =
        sol.1 • uvCombinedVec a tObs + vBetaCombinedVec a tObs := by
  rw [← finSnoc_vecU_two_scalarAlpha a tObs, ← finSnoc_vecV_scalarBeta a tObs]
  constructor
  · rintro ⟨hq, hx⟩
    ext k
    refine Fin.lastCases ?_ ?_ k
    · simp only [reducedUnknownVec_last, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Fin.snoc_last]
      rw [hx, norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
        real_inner_smul_left]
      rw [quadLeadCoeff_def, quadHalfLinearCoeff_def, quadConstCoeff_def] at hq
      linear_combination hq
    · intro j
      have hj := congrArg (fun z : EuclideanSpace ℝ (Fin n) ↦ z j) hx
      simpa using hj
  · intro h
    have hx : sol.2 = sol.1 • vecU a tObs + vecV a tObs := by
      ext j
      have hj := congr_fun h j.castSucc
      simpa using hj
    have hlast := congr_fun h (Fin.last n)
    simp only [reducedUnknownVec_last, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Fin.snoc_last] at hlast
    refine ⟨?_, hx⟩
    rw [quadLeadCoeff_def, quadHalfLinearCoeff_def, quadConstCoeff_def]
    rw [hx, norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      real_inner_smul_left] at hlast
    linear_combination hlast

/-- When `rank(A) = n + 1`, the absolute-value equations  and the quadratic
system  have the exact same solution set. -/
theorem theorem_tLateration_partB {m n : ℕ} (hn : 2 ≤ n)
    {a : Fin m → EuclideanSpace ℝ (Fin n)}
    (hnh : ¬ ∃ H, IsAffineHyperplane H ∧ ∀ i, a i ∈ H)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ)
    (hA : (matrixA a (setupTimes a x t)).rank = n + 1) :
    ∀ sol, IsAbsoluteSolution a (setupTimes a x t) sol ↔
      IsQuadraticSolution a (setupTimes a x t) sol := by
  let tObs := setupTimes a x t
  have hB : (matrixB a).rank = n + 1 :=
    (not_mem_affineHyperplane_iff_matrixB_rank (by omega) a).mp hnh
  have hrange :
      LinearMap.range (matrixB a).mulVecLin = LinearMap.range (matrixA a tObs).mulVecLin := by
    refine Submodule.eq_of_le_of_finrank_eq (range_matrixB_le_range_matrixA a tObs) ?_
    simpa [Matrix.rank] using hB.trans hA.symm
  have ht_mem : tObs ∈ LinearMap.range (matrixB a).mulVecLin := by
    rw [hrange]
    have hcol :
        ((-1 / 2 : ℝ) • (matrixA a tObs).mulVec (Pi.single 0 1)) = tObs := by
      ext i
      rw [Pi.smul_apply, smul_eq_mul, matrixA_mulVec_apply]
      have h0 : (Pi.single 0 (1 : ℝ) : Fin (n + 2) → ℝ) 0 = 1 := by simp
      have hsum :
          (∑ j : Fin n, 2 * a i j * (Pi.single 0 (1 : ℝ) : Fin (n + 2) → ℝ) j.castSucc.succ) =
            0 := by
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        have hne : j.castSucc.succ ≠ (0 : Fin (n + 2)) := Fin.succ_ne_zero j.castSucc
        simp [hne]
      have hlast : (Pi.single 0 (1 : ℝ) : Fin (n + 2) → ℝ) (Fin.last (n + 1)) = 0 := by
        rw [← Fin.succ_last]
        simp
      rw [h0, hsum, hlast]
      ring
    exact ⟨(-1 / 2 : ℝ) • Pi.single 0 1, by
      simpa [Matrix.mulVecLin_apply, Matrix.mulVec_smul] using hcol⟩
  have hrhs_mem : rhsVec a tObs ∈ LinearMap.range (matrixB a).mulVecLin := by
    rw [hrange]
    have hmul :
        (matrixA a tObs).mulVec (liftedUnknownVec t x) = rhsVec a tObs :=
      (isLinearizedEquiv_iff_matrixA_mulVec a tObs (t, x)).mp
        ((isAbsoluteSolution_iff_isLinearizedEquiv a tObs (t, x)).mp
          (setupTimes_isAbsoluteSolution a x t))
    exact ⟨liftedUnknownVec t x, hmul⟩
  have hproj (y : Fin m → ℝ) (hy : y ∈ LinearMap.range (matrixB a).mulVecLin) :
      (matrixB a).mulVec ((leftPseudoinverse (matrixB a)).mulVec y) = y := by
    obtain ⟨w, rfl⟩ := hy
    rw [Matrix.mulVecLin_apply, leftPseudoinverse_mulVec_of_mulVec (matrixB a) hB rfl]
  intro sol
  rw [isAbsoluteSolution_iff_isLinearizedEquiv, isLinearizedEquiv_iff_matrixB_mulVec,
    isQuadraticSolution_iff_combined]
  constructor
  · intro hmul
    rw [← leftPseudoinverse_mulVec_of_mulVec (matrixB a) hB hmul, Matrix.mulVec_add,
      Matrix.mulVec_smul, uvCombinedVec_def, vBetaCombinedVec_def, smul_smul, mul_comm sol.1 2,
      ← smul_smul]
  · intro hcomb
    have hmul := congrArg (matrixB a).mulVec hcomb
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, uvCombinedVec_def, vBetaCombinedVec_def,
      Matrix.mulVec_smul, hproj tObs ht_mem, hproj (rhsVec a tObs) hrhs_mem,
      smul_smul, mul_comm sol.1 2] at hmul
    exact hmul

private lemma quad_coeff_ne_zero_of_setup {m n : ℕ} (hn : 2 ≤ n)
    {a : Fin m → EuclideanSpace ℝ (Fin n)}
    (hnh : ¬ ∃ H, IsAffineHyperplane H ∧ ∀ i, a i ∈ H)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ)
    (hA : (matrixA a (setupTimes a x t)).rank = n + 1) :
    quadLeadCoeff a (setupTimes a x t) ≠ 0 ∨
      2 * quadHalfLinearCoeff a (setupTimes a x t) ≠ 0 := by
  have hB : (matrixB a).rank = n + 1 :=
    (not_mem_affineHyperplane_iff_matrixB_rank (by omega) a).mp hnh
  by_contra hzero
  push Not at hzero
  rcases hzero with ⟨hlead, hlin2⟩
  have hlin : quadHalfLinearCoeff a (setupTimes a x t) = 0 := by linarith
  have h0eq : setupTimes a x 0 = fun i ↦ setupTimes a x t i - t := by
    conv_lhs => rw [← sub_self t]
    exact setupTimes_sub_const a x t t
  have hlead0 : quadLeadCoeff a (setupTimes a x 0) = 0 := by
    rw [h0eq, quadLeadCoeff_shift a hB]
    exact hlead
  have hlin0 : quadHalfLinearCoeff a (setupTimes a x 0) = 0 := by
    rw [h0eq, quadHalfLinearCoeff_shift a hB, hlead, hlin]
    ring
  have hu_norm : ‖vecU a (setupTimes a x 0)‖ = 1 := by
    rw [quadLeadCoeff_def] at hlead0
    nlinarith [norm_nonneg (vecU a (setupTimes a x 0))]
  obtain ⟨hv0, _⟩ := lemma_lSide_vecV_scalarBeta (by omega) hnh x
  have hA0 : (matrixA a (setupTimes a x 0)).rank < n + 2 := by
    rw [h0eq, rank_matrixA_shift, hA]
    omega
  have hside := (lemma_lSide_rank_lt_iff (by omega) hnh x).mp hA0
  have hux : ⟪vecU a (setupTimes a x 0), x⟫ = scalarAlpha a (setupTimes a x 0) := by
    rw [quadHalfLinearCoeff_def, hv0] at hlin0
    linarith
  have hcollinear (i : Fin m) :
      a i - x = ‖a i - x‖ • vecU a (setupTimes a x 0) := by
    set u₀ := vecU a (setupTimes a x 0)
    have hcs : ⟪u₀, a i - x⟫ = ‖a i - x‖ := by
      rw [inner_sub_right, hux]
      exact hside i
    have hsq : ‖(a i - x) - ‖a i - x‖ • u₀‖ ^ 2 = 0 := by
      rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hu_norm, one_pow,
        mul_one, inner_smul_right, real_inner_comm, hcs]
      ring
    have hnorm0 : ‖(a i - x) - ‖a i - x‖ • u₀‖ = 0 := by
      nlinarith [norm_nonneg ((a i - x) - ‖a i - x‖ • u₀)]
    exact sub_eq_zero.mp (norm_eq_zero.mp hnorm0)
  let L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n)) :=
    AffineSubspace.mk' x (ℝ ∙ vecU a (setupTimes a x 0))
  have hL_dim : Module.finrank ℝ L.direction < n := by
    have hle1 : Module.finrank ℝ (ℝ ∙ vecU a (setupTimes a x 0)) ≤ 1 := by
      simpa using finrank_span_le_card ({vecU a (setupTimes a x 0)} : Set _)
    rw [AffineSubspace.direction_mk']
    exact Nat.lt_of_le_of_lt hle1 hn
  obtain ⟨H, hH, hleH⟩ := exists_affineHyperplane_of_finrank_direction_lt
    ⟨x, AffineSubspace.self_mem_mk' x _⟩ hL_dim
  refine hnh ⟨H, hH, fun i ↦ hleH ?_⟩
  rw [AffineSubspace.mem_mk', vsub_eq_sub, hcollinear i]
  exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)

/-- When `rank(A) = n + 1`, the quadratic equation never degenerates, and both
 and  have finitely many solutions, specifically `1` or `2`. -/
theorem theorem_tLateration_partC {m n : ℕ} (hn : 2 ≤ n)
    {a : Fin m → EuclideanSpace ℝ (Fin n)}
    (hnh : ¬ ∃ H, IsAffineHyperplane H ∧ ∀ i, a i ∈ H)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ)
    (hA : (matrixA a (setupTimes a x t)).rank = n + 1) :
    (quadLeadCoeff a (setupTimes a x t) ≠ 0 ∨
        2 * quadHalfLinearCoeff a (setupTimes a x t) ≠ 0) ∧
      {sol | IsQuadraticSolution a (setupTimes a x t) sol}.Finite ∧
      ({sol | IsQuadraticSolution a (setupTimes a x t) sol}.ncard = 1 ∨
        {sol | IsQuadraticSolution a (setupTimes a x t) sol}.ncard = 2) ∧
      {sol | IsAbsoluteSolution a (setupTimes a x t) sol}.Finite ∧
      ({sol | IsAbsoluteSolution a (setupTimes a x t) sol}.ncard = 1 ∨
        {sol | IsAbsoluteSolution a (setupTimes a x t) sol}.ncard = 2) := by
  let tObs := setupTimes a x t
  have hnondeg : quadLeadCoeff a tObs ≠ 0 ∨ 2 * quadHalfLinearCoeff a tObs ≠ 0 :=
    quad_coeff_ne_zero_of_setup hn hnh x t hA
  have hpartB := theorem_tLateration_partB hn hnh x t hA
  have ht_quad : IsQuadraticSolution a tObs (t, x) :=
    (hpartB (t, x)).mp (setupTimes_isAbsoluteSolution a x t)
  let A := quadLeadCoeff a tObs
  let B := 2 * quadHalfLinearCoeff a tObs
  let C := quadConstCoeff a tObs
  let R : Set ℝ := {r | A * r ^ 2 + B * r + C = 0}
  have ht_memR : t ∈ R := ht_quad.1
  have hR_sub : ∃ r₂ : ℝ, R ⊆ ({t, r₂} : Set ℝ) := by
    by_cases hA0 : A = 0
    · have hA0' : quadLeadCoeff a tObs = 0 := hA0
      have hB0 : B ≠ 0 := hnondeg.resolve_left (not_not.mpr hA0')
      refine ⟨t, fun r hr ↦ ?_⟩
      have h1 : B * r + C = 0 := by simpa [R, hA0] using hr
      have h2 : B * t + C = 0 := by simpa [R, hA0] using ht_memR
      have hrt : r = t := mul_left_cancel₀ hB0 (by linarith)
      simp [hrt]
    · refine ⟨-t - B / A, fun r hr ↦ ?_⟩
      have h1 : A * r ^ 2 + B * r + C = 0 := hr
      have h2 : A * t ^ 2 + B * t + C = 0 := ht_memR
      have hprod : (r - t) * (A * (r + t) + B) = 0 := by linear_combination h1 - h2
      rcases mul_eq_zero.mp hprod with hrt | hother
      · left
        exact sub_eq_zero.mp hrt
      · right
        apply mul_left_cancel₀ hA0
        calc
          A * r = -(A * t + B) := by linarith
          _ = A * (-t - B / A) := by
            field_simp [hA0]
            ring
  obtain ⟨r₂, hr₂⟩ := hR_sub
  have hR_fin : R.Finite := (({t, r₂} : Set ℝ).toFinite).subset hr₂
  have hR_le : R.ncard ≤ 2 := by
    calc
      R.ncard ≤ ({t, r₂} : Set ℝ).ncard := Set.ncard_le_ncard hr₂ (({t, r₂} : Set ℝ).toFinite)
      _ ≤ ({r₂} : Set ℝ).ncard + 1 := Set.ncard_insert_le t {r₂}
      _ = 2 := by rw [Set.ncard_singleton]
  have hR_ge : 1 ≤ R.ncard := (Set.ncard_pos hR_fin).mpr ⟨t, ht_memR⟩
  have hR_card : R.ncard = 1 ∨ R.ncard = 2 := by omega
  let f : ℝ → ℝ × EuclideanSpace ℝ (Fin n) := fun r ↦ (r, r • vecU a tObs + vecV a tObs)
  have hf_inj : Function.Injective f := fun r₁ r₂ h ↦ congrArg Prod.fst h
  have hQ_eq : {sol | IsQuadraticSolution a tObs sol} = f '' R := by
    ext sol
    simp only [Set.mem_ofPred_eq, isQuadraticSolution_iff, Set.mem_image, f]
    constructor
    · rintro ⟨hq, hx⟩
      exact ⟨sol.1, hq, Prod.ext rfl hx.symm⟩
    · rintro ⟨r, hr, rfl⟩
      exact ⟨hr, rfl⟩
  have hQ_fin : {sol | IsQuadraticSolution a tObs sol}.Finite := by
    rw [hQ_eq]
    exact hR_fin.image f
  have hQ_card :
      {sol | IsQuadraticSolution a tObs sol}.ncard = 1 ∨
        {sol | IsQuadraticSolution a tObs sol}.ncard = 2 := by
    rw [hQ_eq, Set.ncard_image_of_injective R hf_inj]
    exact hR_card
  have hAbs_eq :
      {sol | IsAbsoluteSolution a tObs sol} = {sol | IsQuadraticSolution a tObs sol} := by
    ext sol
    exact hpartB sol
  have hAbs_fin : {sol | IsAbsoluteSolution a tObs sol}.Finite := by
    rwa [hAbs_eq]
  have hAbs_card :
      {sol | IsAbsoluteSolution a tObs sol}.ncard = 1 ∨
        {sol | IsAbsoluteSolution a tObs sol}.ncard = 2 := by
    rwa [hAbs_eq]
  exact ⟨hnondeg, hQ_fin, hQ_card, hAbs_fin, hAbs_card⟩

/-- The procedure `gpsProcedureOutput` outputs the exact solution set of , which
is finite and has cardinality `1` or `2`. -/
theorem theorem_tLateration_procedure {m n : ℕ} (hn : 2 ≤ n)
    {a : Fin m → EuclideanSpace ℝ (Fin n)}
    (hnh : ¬ ∃ H, IsAffineHyperplane H ∧ ∀ i, a i ∈ H)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    gpsProcedureOutput a (setupTimes a x t) =
        {sol | IsBasicSolution a (setupTimes a x t) sol} ∧
      {sol | IsBasicSolution a (setupTimes a x t) sol}.Finite ∧
      ({sol | IsBasicSolution a (setupTimes a x t) sol}.ncard = 1 ∨
        {sol | IsBasicSolution a (setupTimes a x t) sol}.ncard = 2) := by
  let tObs := setupTimes a x t
  by_cases hfull : (matrixA a tObs).rank = n + 2
  · obtain ⟨hpt, _, hbasic⟩ := theorem_tLateration_partA x t hfull
    have hout : gpsProcedureOutput a tObs = {(t, x)} := by
      dsimp only [tObs]
      simp [gpsProcedureOutput_def,
        show (matrixA a (setupTimes a x t)).rank = n + 2 from hfull, hpt]
    refine ⟨hout.trans hbasic.symm, ?_, ?_⟩
    · rw [hbasic]
      exact Set.finite_singleton (t, x)
    · left
      rw [hbasic, Set.ncard_singleton]
  · have hB : (matrixB a).rank = n + 1 :=
      (not_mem_affineHyperplane_iff_matrixB_rank (by omega) a).mp hnh
    have hle1 : n + 1 ≤ (matrixA a tObs).rank := hB ▸ rank_matrixB_le_rank_matrixA a tObs
    have hle2 : (matrixA a tObs).rank ≤ n + 2 := rank_matrixA_le a tObs
    have hrk : (matrixA a tObs).rank = n + 1 := by omega
    have hpartB := theorem_tLateration_partB hn hnh x t hrk
    obtain ⟨_, hQ_fin, hQ_card, _, _⟩ := theorem_tLateration_partC hn hnh x t hrk
    have hout : gpsProcedureOutput a tObs = {sol | IsBasicSolution a tObs sol} := by
      simp only [gpsProcedureOutput_def, hfull, ↓reduceIte]
      ext sol
      simp only [Set.mem_ofPred_eq, isBasicSolution_iff_isAbsoluteSolution_and_isArrivalBound]
      exact ⟨fun ⟨hq, hb⟩ ↦ ⟨(hpartB sol).mpr hq, hb⟩,
        fun ⟨ha, hb⟩ ↦ ⟨(hpartB sol).mp ha, hb⟩⟩
    have hsub : {sol | IsBasicSolution a tObs sol} ⊆ {sol | IsQuadraticSolution a tObs sol} := by
      intro sol hsol
      exact (hpartB sol).mp
        ((isBasicSolution_iff_isAbsoluteSolution_and_isArrivalBound a tObs sol).mp hsol).1
    have hfin : {sol | IsBasicSolution a tObs sol}.Finite := by
      dsimp only [tObs]
      exact hQ_fin.subset hsub
    have hge : 1 ≤ {sol | IsBasicSolution a tObs sol}.ncard := by
      dsimp only [tObs] at hfin ⊢
      exact (Set.ncard_pos hfin).mpr ⟨(t, x), setupTimes_isBasicSolution a x t⟩
    have hle : {sol | IsBasicSolution a tObs sol}.ncard ≤ 2 := by
      dsimp only [tObs] at hsub ⊢
      calc
        {sol | IsBasicSolution a (setupTimes a x t) sol}.ncard ≤
            {sol | IsQuadraticSolution a (setupTimes a x t) sol}.ncard :=
          Set.ncard_le_ncard hsub hQ_fin
        _ ≤ 2 := by rcases hQ_card with h1 | h2 <;> omega
    dsimp only [tObs] at hge hle
    exact ⟨hout, hfin, by omega⟩

/-! ### Section 1.6: Remarks on degenerate dimensions, hyperplanes, and Bancroft's matrix -/

private lemma norm_fin1_eq (v : EuclideanSpace ℝ (Fin 1)) : ‖v‖ = |v 0| := by
  have hsq : ‖v‖ ^ 2 = |v 0| ^ 2 := by simp [EuclideanSpace.real_norm_sq_eq, sq_abs]
  nlinarith [norm_nonneg v, abs_nonneg (v 0)]

/-- In dimension `1`, if `x` lies on the same side of all `a_i`, then  has
infinitely many solutions. -/
theorem remark_rLateration_oneDim_sameSide {m : ℕ}
    (a : Fin m → EuclideanSpace ℝ (Fin 1)) (x : EuclideanSpace ℝ (Fin 1)) (t : ℝ)
    (hside : (∀ i : Fin m, x 0 ≤ a i 0) ∨ (∀ i : Fin m, a i 0 ≤ x 0)) :
    {sol | IsBasicSolution a (setupTimes a x t) sol}.Infinite := by
  rcases hside with hle | hge
  · let γ : ℝ → ℝ × EuclideanSpace ℝ (Fin 1) :=
      fun s ↦ (t - s, WithLp.toLp 2 (fun _ ↦ x 0 - s))
    have hγ_inj : Function.Injective γ := fun s₁ s₂ h ↦ by
      have := congrArg Prod.fst h
      linarith
    have hsub : γ '' Set.Ici (0 : ℝ) ⊆ {sol | IsBasicSolution a (setupTimes a x t) sol} := by
      rintro _ ⟨s, hs, rfl⟩ i
      have hi1 : 0 ≤ a i 0 - x 0 := sub_nonneg.mpr (hle i)
      have hi2 : 0 ≤ a i 0 - (x 0 - s) := by linarith [Set.mem_Ici.mp hs]
      simp only [γ, setupTimes_apply]
      rw [norm_fin1_eq, norm_fin1_eq]
      simp only [PiLp.sub_apply]
      rw [abs_of_nonneg hi1, abs_of_nonneg hi2]
      ring
    exact (Set.Ici_infinite (0 : ℝ)).image hγ_inj.injOn |>.mono hsub
  · let γ : ℝ → ℝ × EuclideanSpace ℝ (Fin 1) :=
      fun s ↦ (t - s, WithLp.toLp 2 (fun _ ↦ x 0 + s))
    have hγ_inj : Function.Injective γ := fun s₁ s₂ h ↦ by
      have := congrArg Prod.fst h
      linarith
    have hsub : γ '' Set.Ici (0 : ℝ) ⊆ {sol | IsBasicSolution a (setupTimes a x t) sol} := by
      rintro _ ⟨s, hs, rfl⟩ i
      have hi1 : a i 0 - x 0 ≤ 0 := sub_nonpos.mpr (hge i)
      have hi2 : a i 0 - (x 0 + s) ≤ 0 := by linarith [Set.mem_Ici.mp hs]
      simp only [γ, setupTimes_apply]
      rw [norm_fin1_eq, norm_fin1_eq]
      simp only [PiLp.sub_apply]
      rw [abs_of_nonpos hi1, abs_of_nonpos hi2]
      ring
    exact (Set.Ici_infinite (0 : ℝ)).image hγ_inj.injOn |>.mono hsub

/-- In dimension `1`, if the `a_i` do not all coincide
(`¬ ∃ H, IsAffineHyperplane H ∧ ∀ i, a i ∈ H`) and `x` lies on the same side of all `a_i`, then
`matrixA` has rank `2` and all three quadratic coefficients (`quadLeadCoeff`, `quadHalfLinearCoeff`,
`quadConstCoeff`) vanish. -/
theorem remark_rLateration_oneDim_sameSide_rank_and_coeffs {m : ℕ}
    (a : Fin m → EuclideanSpace ℝ (Fin 1))
    (hnh : ¬ ∃ H, IsAffineHyperplane H ∧ ∀ i, a i ∈ H)
    (x : EuclideanSpace ℝ (Fin 1)) (t : ℝ)
    (hside : (∀ i : Fin m, x 0 ≤ a i 0) ∨ (∀ i : Fin m, a i 0 ≤ x 0)) :
    (matrixA a (setupTimes a x t)).rank = 2 ∧
      quadLeadCoeff a (setupTimes a x t) = 0 ∧
      quadHalfLinearCoeff a (setupTimes a x t) = 0 ∧
      quadConstCoeff a (setupTimes a x t) = 0 := by
  have hB : (matrixB a).rank = 2 := (not_mem_affineHyperplane_iff_matrixB_rank le_rfl a).mp hnh
  obtain ⟨hv0, hβ0⟩ := lemma_lSide_vecV_scalarBeta le_rfl hnh x
  have hc0 : quadConstCoeff a (setupTimes a x 0) = 0 := by
    rw [quadConstCoeff_def, hv0, hβ0, sub_self]
  obtain ⟨u', α', hu'_norm, hux, hside_eq⟩ :
      ∃ (u' : EuclideanSpace ℝ (Fin 1)) (α' : ℝ),
        ‖u'‖ = 1 ∧ ⟪u', x⟫ - α' = 0 ∧ ∀ i : Fin m, ⟪u', a i⟫ - α' = ‖a i - x‖ := by
    rcases hside with hle | hge
    · refine ⟨WithLp.toLp 2 (fun _ ↦ (1 : ℝ)), x 0, ?_, ?_, fun i ↦ ?_⟩
      · simp [norm_fin1_eq]
      · simp [PiLp.inner_apply, RCLike.inner_apply]
      · rw [norm_fin1_eq, PiLp.sub_apply, abs_of_nonneg (sub_nonneg.mpr (hle i))]
        simp [PiLp.inner_apply, RCLike.inner_apply]
    · refine ⟨WithLp.toLp 2 (fun _ ↦ (-1 : ℝ)), -x 0, ?_, ?_, fun i ↦ ?_⟩
      · simp [norm_fin1_eq]
      · simp [PiLp.inner_apply, RCLike.inner_apply]
      · rw [norm_fin1_eq, PiLp.sub_apply, abs_of_nonpos (sub_nonpos.mpr (hge i))]
        simp only [PiLp.inner_apply, Finset.univ_unique, Fin.default_eq_zero, Fin.isValue,
          RCLike.inner_apply, conj_trivial, Finset.sum_singleton]
        ring
  obtain ⟨hu_eq, hα_eq⟩ := lemma_lSide_unique le_rfl hnh x u' α' hside_eq
  have hrk0_lt : (matrixA a (setupTimes a x 0)).rank < 3 :=
    (lemma_lSide_rank_lt_iff le_rfl hnh x).mpr (by simpa [hu_eq, hα_eq] using hside_eq)
  have hrk0_ge : 2 ≤ (matrixA a (setupTimes a x 0)).rank := by
    simpa [hB] using rank_matrixB_le_rank_matrixA a (setupTimes a x 0)
  have hrk0 : (matrixA a (setupTimes a x 0)).rank = 2 := by omega
  have hl0 : quadLeadCoeff a (setupTimes a x 0) = 0 := by
    rw [quadLeadCoeff_def, ← hu_eq, hu'_norm, one_pow, sub_self]
  have hlin0 : quadHalfLinearCoeff a (setupTimes a x 0) = 0 := by
    rw [quadHalfLinearCoeff_def, hv0, ← hu_eq, ← hα_eq, hux]
  have hteq : setupTimes a x t = fun i ↦ setupTimes a x 0 i - (-t) := by
    ext i
    simp [setupTimes_apply]
  rw [hteq, rank_matrixA_shift, hrk0, quadLeadCoeff_shift a hB, hl0,
    quadHalfLinearCoeff_shift a hB, hlin0, hl0, quadConstCoeff_shift a hB, hc0, hlin0, hl0]
  norm_num

/-- In dimension `1`, if `x` lies strictly between two `a_i` and `a_j`, then
has the unique solution `(t, x)`. -/
theorem remark_rLateration_oneDim_between {m : ℕ}
    (a : Fin m → EuclideanSpace ℝ (Fin 1)) (x : EuclideanSpace ℝ (Fin 1)) (t : ℝ)
    (hbetween : (∃ i : Fin m, a i 0 < x 0) ∧ (∃ j : Fin m, x 0 < a j 0)) :
    {sol | IsBasicSolution a (setupTimes a x t) sol} = {(t, x)} := by
  rcases hbetween with ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
  ext ⟨t', x'⟩
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · intro hsol
    have hsi := hsol i
    have hsj := hsol j
    simp only [setupTimes_apply] at hsi hsj
    rw [norm_fin1_eq, norm_fin1_eq] at hsi hsj
    simp only [PiLp.sub_apply] at hsi hsj
    rw [abs_of_neg (sub_neg.mpr hi)] at hsi
    rw [abs_of_pos (sub_pos.mpr hj)] at hsj
    have hle1 : a i 0 < x' 0 := by
      by_contra hle
      push Not at hle
      have hsi' := hsi
      have hsj' := hsj
      rw [abs_of_nonneg (sub_nonneg.mpr hle)] at hsi'
      rw [abs_of_nonneg (by linarith)] at hsj'
      linarith
    have hle2 : x' 0 < a j 0 := by
      by_contra hle
      push Not at hle
      have hsi' := hsi
      have hsj' := hsj
      rw [abs_of_neg (sub_neg.mpr hle1)] at hsi'
      rw [abs_of_nonpos (sub_nonpos.mpr hle)] at hsj'
      linarith
    rw [abs_of_neg (sub_neg.mpr hle1)] at hsi
    rw [abs_of_pos (sub_pos.mpr hle2)] at hsj
    have ht_eq : t' = t := by linarith
    have hx_eq : x' = x := by
      ext k
      fin_cases k
      change x' 0 = x 0
      linarith
    exact Prod.ext ht_eq hx_eq
  · rintro ⟨rfl, rfl⟩
    exact setupTimes_isBasicSolution a x t

/-- If all `a_i` lie on an affine hyperplane `H` and `x ∉ H`, then reflecting `x` across `H`
produces another solution `(t, x')` of  with `x' ≠ x`. -/
theorem remark_rLateration_hyperplane {m n : ℕ}
    (a : Fin m → EuclideanSpace ℝ (Fin n))
    {H : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n))} (hH : IsAffineHyperplane H)
    (ha : ∀ i : Fin m, a i ∈ H) (x : EuclideanSpace ℝ (Fin n)) (hx : x ∉ H) (t : ℝ) :
    ∃ x' : EuclideanSpace ℝ (Fin n),
      x' ≠ x ∧ IsBasicSolution a (setupTimes a x t) (t, x') := by
  have : Nonempty H := hH.1.to_subtype
  have : H.direction.HasOrthogonalProjection := inferInstance
  refine ⟨EuclideanGeometry.reflection H x, ?_, ?_⟩
  · intro heq
    exact hx ((EuclideanGeometry.reflection_eq_self_iff x).mp heq)
  · intro i
    have hdist :
        dist (a i) (EuclideanGeometry.reflection H x) = dist (a i) x :=
      EuclideanGeometry.dist_reflection_eq_of_mem H (ha i) x
    simpa [setupTimes_apply, dist_eq_norm] using hdist

/-- If `m ≤ n + 1` and some row `i₀` satisfies `a i₀ = 0` and `tObs i₀ = 0`, then Bancroft's
matrix fails to have rank `n + 1`. The hypothesis `m ≤ n + 1` is sharp:
see `remark_rBancroft_origin_rank_drop_counterexample` for `m = n + 2 = 4`. -/
theorem remark_rBancroft_origin_rank_drop {m n : ℕ} (hm : m ≤ n + 1)
    (a : Fin m → EuclideanSpace ℝ (Fin n)) (tObs : Fin m → ℝ)
    {i₀ : Fin m} (ha : a i₀ = 0) (ht : tObs i₀ = 0) :
    (bancroftMatrix a tObs).rank < n + 1 := by
  have hrow0 : (bancroftMatrix a tObs).row i₀ = 0 := by
    ext k; exact Fin.lastCases (by simp [ht]) (fun j ↦ by simp [ha]) k
  let L : ({i : Fin m // i ≠ i₀} → ℝ) →ₗ[ℝ] (Fin (n + 1) → ℝ) :=
    Fintype.linearCombination ℝ (fun i : {i : Fin m // i ≠ i₀} ↦ (bancroftMatrix a tObs).row i.1)
  have hle_range :
      Submodule.span ℝ (Set.range (bancroftMatrix a tObs).row) ≤ LinearMap.range L := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    by_cases hi : i = i₀
    · subst hi; rw [hrow0]; exact Submodule.zero_mem _
    · exact ⟨Pi.single ⟨i, hi⟩ 1, by simp [L, Fintype.linearCombination_apply_single]⟩
  have hcard1 : Fintype.card {x : Fin m // x = i₀} = 1 :=
    Fintype.card_eq_one_iff.mpr ⟨⟨i₀, rfl⟩, fun ⟨y, hy⟩ ↦ Subtype.ext hy⟩
  have hrk : (bancroftMatrix a tObs).rank ≤ m - 1 := by
    rw [Matrix.rank_eq_finrank_span_row]
    calc
      Module.finrank ℝ (Submodule.span ℝ (Set.range (bancroftMatrix a tObs).row)) ≤
          Module.finrank ℝ (LinearMap.range L) := Submodule.finrank_mono hle_range
      _ ≤ Fintype.card {i : Fin m // i ≠ i₀} := by
        simpa [Module.finrank_pi] using L.finrank_range_le
      _ = m - 1 := by rw [Fintype.card_subtype_compl, Fintype.card_fin, hcard1]
  have hm_pos : 0 < m := Fin.pos i₀
  omega

private lemma rank_eq_three_of_ker_bot {M : Matrix (Fin 4) (Fin 3) ℝ}
    (h : ∀ w, M.mulVec w = 0 → w = 0) : M.rank = 3 := by
  have hrk : M.rank + Module.finrank ℝ (LinearMap.ker M.mulVecLin) = 3 := by
    simpa [Matrix.rank, Module.finrank_pi, Fintype.card_fin] using
      LinearMap.finrank_range_add_finrank_ker M.mulVecLin
  have hker : LinearMap.ker M.mulVecLin = ⊥ := (Submodule.eq_bot_iff _).mpr fun w hw ↦ h w hw
  rw [hker, finrank_bot, add_zero] at hrk; exact hrk

/-- Counterexample for `m ≥ n + 2` (`m = 4`, `n = 2`) showing that 's claim that
zeroing `(a_0, t_0) = (0, 0)` drops `rank(bancroftMatrix)` below `n + 1` fails without
`m ≤ n + 1`, even under all standing assumptions of . -/
theorem remark_rBancroft_origin_rank_drop_counterexample :
    ∃ (a : Fin 4 → EuclideanSpace ℝ (Fin 2)) (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ),
      Function.Injective a ∧ (¬ ∃ H, IsAffineHyperplane H ∧ ∀ i, a i ∈ H) ∧
        a 0 = 0 ∧ setupTimes a x t 0 = 0 ∧ (bancroftMatrix a (setupTimes a x t)).rank = 3 := by
  let c : Fin 4 → Fin 2 → ℝ := fun
    | 0 => ![0, 0] | 1 => ![3, 4] | 2 => ![4, 3] | 3 => ![5, 12]
  let a : Fin 4 → EuclideanSpace ℝ (Fin 2) := fun i ↦ WithLp.toLp 2 (c i)
  refine ⟨a, 0, 0, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    have h01 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ (v 0, v 1)) hij
    fin_cases i <;> fin_cases j <;> first | rfl | (simp [a, c] at h01)
  · rw [not_mem_affineHyperplane_iff_matrixB_rank (by norm_num)]
    refine rank_eq_three_of_ker_bot fun w hw ↦ ?_
    rw [matrixB_mulVec_eq_zero_iff] at hw
    have h0 := hw 0; have h1 := hw 1; have h2 := hw 2
    simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial, a, c,
      Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Fin.castSucc_zero, Fin.castSucc_one] at h0 h1 h2
    have hf : w 0 = 0 ∧ w 1 = 0 ∧ w (Fin.last 2) = 0 := ⟨by linarith, by linarith, by linarith⟩
    exact funext (Fin.lastCases hf.2.2 (Fin.lastCases hf.2.1 fun x ↦ Fin.eq_zero x ▸ hf.1))
  · ext k; fin_cases k <;> simp [a, c]
  · simp [setupTimes_apply, a, c]
  · refine rank_eq_three_of_ker_bot fun w hw ↦ ?_
    have hsq (i : Fin 4) (r : ℝ) (hr : 0 ≤ r) (hs : a i 0 ^ 2 + a i 1 ^ 2 = r ^ 2) :
        setupTimes a 0 0 i = r := by
      have hnsq : ‖a i - 0‖ ^ 2 = r ^ 2 := by
        simpa [sub_zero, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two] using hs
      simpa [setupTimes_apply] using (sq_eq_sq₀ (norm_nonneg _) hr).mp hnsq
    have ht1 : setupTimes a 0 0 1 = 5 := hsq 1 5 (by norm_num) (by norm_num [a, c])
    have ht2 : setupTimes a 0 0 2 = 5 := hsq 2 5 (by norm_num) (by norm_num [a, c])
    have ht3 : setupTimes a 0 0 3 = 13 := hsq 3 13 (by norm_num) (by norm_num [a, c])
    have r1 := congr_fun hw 1; have r2 := congr_fun hw 2; have r3 := congr_fun hw 3
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc, Fin.sum_univ_two] at r1 r2 r3
    simp_rw [bancroftMatrix_apply_castSucc, bancroftMatrix_apply_last] at r1 r2 r3
    simp only [Fin.isValue, a, c, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, ht1, ht2, ht3, Fin.castSucc_zero, Fin.castSucc_one,
      Pi.zero_apply] at r1 r2 r3
    have hf : w 0 = 0 ∧ w 1 = 0 ∧ w (Fin.last 2) = 0 := ⟨by linarith, by linarith, by linarith⟩
    exact funext (Fin.lastCases hf.2.2 (Fin.lastCases hf.2.1 fun x ↦ Fin.eq_zero x ▸ hf.1))

/-- Translating all satellite positions `a_i ↦ a_i + c` preserves `(matrixB a).rank`. -/
theorem rank_matrixB_translate {m n : ℕ} (a : Fin m → EuclideanSpace ℝ (Fin n))
    (c : EuclideanSpace ℝ (Fin n)) :
    (matrixB (fun i ↦ a i + c)).rank = (matrixB a).rank := by
  let transW : EuclideanSpace ℝ (Fin n) → (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) :=
    fun d w ↦ Fin.snoc (fun j : Fin n ↦ w j.castSucc)
      (w (Fin.last n) - 2 * ∑ j : Fin n, d j * w j.castSucc)
  have hmulVec (d : EuclideanSpace ℝ (Fin n)) (w : Fin (n + 1) → ℝ) :
      (matrixB (fun i ↦ a i + d)).mulVec w = (matrixB a).mulVec (transW d w) := by
    ext i; rw [matrixB_mulVec_apply, matrixB_mulVec_apply]
    simp only [PiLp.add_apply, transW, Fin.snoc_castSucc, Fin.snoc_last]
    have hsum : (∑ j : Fin n, 2 * (a i j + d j) * w j.castSucc) =
        (∑ j : Fin n, 2 * a i j * w j.castSucc) + 2 * ∑ j : Fin n, d j * w j.castSucc := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hsum]; ring
  have hrange : LinearMap.range (matrixB (fun i ↦ a i + c)).mulVecLin =
      LinearMap.range (matrixB a).mulVecLin := by
    ext y; constructor
    · rintro ⟨w, rfl⟩; exact ⟨transW c w, (hmulVec c w).symm⟩
    · rintro ⟨w, rfl⟩
      refine ⟨transW (-c) w, ?_⟩
      change (matrixB (fun i ↦ a i + c)).mulVec (transW (-c) w) = (matrixB a).mulVec w
      rw [hmulVec c (transW (-c) w)]; congr 1; ext k
      refine Fin.lastCases (by simp [transW, Finset.sum_neg_distrib]) (fun j ↦ by simp [transW]) k
  rw [Matrix.rank, Matrix.rank, hrange]

end Papers.arxiv_2310_09261
