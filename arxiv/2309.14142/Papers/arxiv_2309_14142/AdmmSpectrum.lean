module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guido Carnevale, Nicola Bastianello,
   Giuseppe Notarstefano, Ruggero Carli, "ADMM-Tracking Gradient for Distributed Optimization
   over Asynchronous and Unreliable Networks", arXiv:2309.14142 (v1),
   https://arxiv.org/abs/2309.14142, DOI: https://doi.org/10.1109/TAC.2025.3539454. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_14142.Defs
public import PaperLib.Optimization.Control.DiscreteLyapunov.Basic
public import PaperLib.Optimization.Control.DiscreteLyapunov.Stein
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# ADMM Operator Spectrum, Orthogonal Decomposition, and Equilibrium Analysis

This module establishes the spectral and structural properties of the network ADMM operator
`admmOp` (`K = I + P - 2ρ P A ℋ Aᵀ`) for `arXiv:2309.14142v1`:

1. Symmetry, adjointness, and the exact quadratic identity for `admmOp`.
2. Kernel characterization (`ker(K) = {z : Aᵀ z = 0 ∧ P z = -z}`).
3. Orthogonal decomposition `DualSpace G n = ker(K) ⊕ ker(K)ᗮ` and Lemma 1 (`lemma:results`).
4. Reduced operator `opF` on `ker(K)ᗮ`, strict Euclidean contraction of `I - α F`, and
   Lemma 2 (`lemma:F`, Schur stability of `I - α F` for `α ∈ (0, 1)`).
5. Dual equilibrium map `zPerpEq`, equilibrium identities (`eq:equilibrium_ralgo`,
   `eq:results_equilibrium`), Lipschitz bound, and linear operator norm bounds.

All results are proved under standard Lean axioms.
-/

namespace Papers.arxiv_2309_14142

open scoped BigOperators RealInnerProductSpace NNReal
open PaperLib.Optimization.FirstOrder Matrix

public section
noncomputable section

/-! ### 1. Adjointness and Core Quadratic Identity for `admmOp` -/

/-- The arc-swap operator `P` is symmetric on `DualSpace G n`. -/
lemma swapOp_isSymmetric {N n : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (z w : DualSpace G n) :
    ⟪swapOp G z, w⟫ = ⟪z, swapOp G w⟫ := by
  simp only [PiLp.inner_apply, swapOp_apply]
  refine Fintype.sum_equiv (Equiv.ofBijective (arcSwap (G := G)) arcSwap_involutive.bijective)
    _ _ fun e ↦ ?_
  simp [Equiv.ofBijective_apply]

/-- The arc-swap operator `P` preserves the Euclidean norm on `DualSpace G n`. -/
lemma norm_swapOp {N n : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (z : DualSpace G n) :
    ‖swapOp G z‖ = ‖z‖ := by
  have hsq : ‖swapOp G z‖ ^ 2 = ‖z‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, swapOp_isSymmetric,
      swapOp_swapOp]
  nlinarith [norm_nonneg (swapOp G z), norm_nonneg z]

/-- The incidence operator `A` and its transpose `Aᵀ` are Euclidean adjoints. -/
lemma inner_incOp_eq {N n : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (v : TotalVec N n) (z : DualSpace G n) :
    ⟪incOp G v, z⟫ = ⟪v, incAdjOp G z⟫ := by
  simp only [PiLp.inner_apply, incOp_apply, incAdjOp_apply, inner_sum]
  rw [← Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset (Arc G)))
    (t := (Finset.univ : Finset (Fin N))) (g := fun e : Arc G ↦ e.1.1)
    (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  refine Finset.sum_congr rfl fun e he ↦ ?_
  rw [(Finset.mem_filter.1 he).2]

/-- The block-diagonal scaling operator `ℋ` is symmetric on `TotalVec N n`. -/
lemma inner_dualScaleOp_eq {N n : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (ρ : ℝ) (v w : TotalVec N n) :
    ⟪dualScaleOp G ρ v, w⟫ = ⟪v, dualScaleOp G ρ w⟫ := by
  simp only [PiLp.inner_apply, dualScaleOp_apply, real_inner_smul_left, real_inner_smul_right]

private lemma norm_sq_incOp {N n : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (v : TotalVec N n) :
    ‖incOp G v‖ ^ 2 = ∑ i : Fin N, (G.degree i : ℝ) * ‖v i‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  simp only [incOp_apply]
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun e : Arc G ↦ e.1.1)
    (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hconst : ∑ e ∈ Finset.univ.filter (fun e : Arc G ↦ e.1.1 = i), ‖v e.1.1‖ ^ 2 =
      ∑ _e ∈ Finset.univ.filter (fun e : Arc G ↦ e.1.1 = i), ‖v i‖ ^ 2 :=
    Finset.sum_congr rfl fun e he ↦ by rw [(Finset.mem_filter.1 he).2]
  rw [hconst, Finset.sum_const, card_arcs_out, nsmul_eq_mul]

private lemma weight_quad_identity (a : ℝ) :
    (1 + a)⁻¹ - a * ((1 + a)⁻¹) ^ 2 = ((1 + a)⁻¹) ^ 2 := by
  by_cases h : 1 + a = 0
  · simp [h]
  · field_simp [h]
    ring

/-- Core ADMM quadratic identity for `K = I + P - 2ρ P A ℋ Aᵀ`. -/
theorem inner_admmOp_eq {N n : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (ρ : ℝ) (z : DualSpace G n) :
    ⟪z, admmOp G ρ z⟫ =
      (1 / 2 : ℝ) * ‖admmOp G ρ z‖ ^ 2 +
        2 * ρ * ∑ i : Fin N, (agentWeight G ρ i) ^ 2 * ‖incAdjOp G z i‖ ^ 2 := by
  set v : TotalVec N n := dualScaleOp G ρ (incAdjOp G z)
  set w : DualSpace G n := z - (2 * ρ) • incOp G v
  have hK : admmOp G ρ z = z + swapOp G w := by
    apply PiLp.ext
    intro e
    simp only [admmOp_apply, PiLp.add_apply, swapOp_apply, w, PiLp.sub_apply, PiLp.smul_apply,
      incOp_apply, v, dualScaleOp_apply, arcSwap_fst]
    abel
  have hinner_zv : ⟪z, incOp G v⟫ =
      ∑ i : Fin N, agentWeight G ρ i * ‖incAdjOp G z i‖ ^ 2 := by
    rw [real_inner_comm, inner_incOp_eq, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [v, dualScaleOp_apply, real_inner_smul_left, real_inner_self_eq_norm_sq]
  have hnorm_incv : ‖incOp G v‖ ^ 2 =
      ∑ i : Fin N, (G.degree i : ℝ) * (agentWeight G ρ i) ^ 2 * ‖incAdjOp G z i‖ ^ 2 := by
    rw [norm_sq_incOp]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [v, dualScaleOp_apply, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  have hnorm_w : ‖z‖ ^ 2 - ‖w‖ ^ 2 =
      4 * ρ * ∑ i : Fin N, (agentWeight G ρ i) ^ 2 * ‖incAdjOp G z i‖ ^ 2 := by
    have hexp : ‖w‖ ^ 2 = ‖z‖ ^ 2 - 4 * ρ * ⟪z, incOp G v⟫ + 4 * ρ ^ 2 * ‖incOp G v‖ ^ 2 := by
      dsimp only [w]
      rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      ring
    rw [hexp, hinner_zv, hnorm_incv]
    have hsum :
        4 * ρ * (∑ i : Fin N, agentWeight G ρ i * ‖incAdjOp G z i‖ ^ 2) -
          4 * ρ ^ 2 *
            (∑ i : Fin N, (G.degree i : ℝ) * (agentWeight G ρ i) ^ 2 * ‖incAdjOp G z i‖ ^ 2) =
        4 * ρ * ∑ i : Fin N, (agentWeight G ρ i) ^ 2 * ‖incAdjOp G z i‖ ^ 2 := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hid := weight_quad_identity (ρ * (G.degree i : ℝ))
      rw [← agentWeight_def G ρ i] at hid
      linear_combination 4 * ρ * ‖incAdjOp G z i‖ ^ 2 * hid
    linarith
  have hnorm_K : ‖admmOp G ρ z‖ ^ 2 = ‖z‖ ^ 2 + 2 * ⟪z, swapOp G w⟫ + ‖w‖ ^ 2 := by
    rw [hK, norm_add_sq_real, norm_swapOp]
  have hinner_K : ⟪z, admmOp G ρ z⟫ = ‖z‖ ^ 2 + ⟪z, swapOp G w⟫ := by
    rw [hK, inner_add_right, real_inner_self_eq_norm_sq]
  linarith

/-! ### 2. Kernel Characterization -/

/-- Characterization of `ker(K)` for `ρ > 0`: `K z = 0 ↔ Aᵀ z = 0 ∧ P z = -z`. -/
theorem admmOp_eq_zero_iff {N n : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {ρ : ℝ} (hρ : 0 < ρ) (z : DualSpace G n) :
    admmOp G ρ z = 0 ↔ incAdjOp G z = 0 ∧ swapOp G z = -z := by
  constructor
  · intro hz
    have hquad := inner_admmOp_eq G ρ z
    rw [hz, inner_zero_right, norm_zero, zero_pow two_ne_zero, mul_zero, zero_add] at hquad
    have hsum : ∑ i : Fin N, (agentWeight G ρ i) ^ 2 * ‖incAdjOp G z i‖ ^ 2 = 0 := by
      have h2ρ : (2 * ρ) ≠ 0 := by positivity
      exact (mul_eq_zero.1 hquad.symm).resolve_left h2ρ
    have hinc : incAdjOp G z = 0 := by
      apply PiLp.ext
      intro i
      have hterm : (agentWeight G ρ i) ^ 2 * ‖incAdjOp G z i‖ ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ by positivity).1 hsum i (Finset.mem_univ i)
      have hwpos : 0 < (agentWeight G ρ i) ^ 2 := sq_pos_of_pos (agentWeight_pos G hρ i)
      have hnorm0 : ‖incAdjOp G z i‖ ^ 2 = 0 :=
        (mul_eq_zero.1 hterm).resolve_left (ne_of_gt hwpos)
      exact norm_eq_zero.1 (sq_eq_zero_iff.1 hnorm0)
    have hswap : swapOp G z = -z := by
      apply PiLp.ext
      intro e
      have he : admmOp G ρ z e = 0 := by rw [hz]; rfl
      rw [admmOp_apply, hinc] at he
      simp only [PiLp.zero_apply, smul_zero, sub_zero] at he
      rw [swapOp_apply, PiLp.neg_apply]
      exact eq_neg_of_add_eq_zero_right he
    exact ⟨hinc, hswap⟩
  · rintro ⟨hinc, hswap⟩
    apply PiLp.ext
    intro e
    rw [admmOp_apply, hinc]
    have hs : z (arcSwap e) = -z e := by
      have := congrArg (fun u : DualSpace G n ↦ u e) hswap
      simpa [swapOp_apply] using this
    simp [hs]

/-- Every element of `ker(K)` lies in `ker(Aᵀ)` for `ρ > 0`. -/
lemma mem_ker_admmOp_imp_incAdjOp_eq_zero {N n : ℕ} (G : SimpleGraph (Fin N))
    [DecidableRel G.Adj] {ρ : ℝ} (hρ : 0 < ρ) {z : DualSpace G n}
    (hz : admmOp G ρ z = 0) : incAdjOp G z = 0 :=
  ((admmOp_eq_zero_iff G hρ z).1 hz).1

/-- Every element of `ker(K)` satisfies `P z = -z` for `ρ > 0`. -/
lemma mem_ker_admmOp_imp_swapOp_eq_neg {N n : ℕ} (G : SimpleGraph (Fin N))
    [DecidableRel G.Adj] {ρ : ℝ} (hρ : 0 < ρ) {z : DualSpace G n}
    (hz : admmOp G ρ z = 0) : swapOp G z = -z :=
  ((admmOp_eq_zero_iff G hρ z).1 hz).2

/-! ### 3. Orthogonal Decomposition `B` / `M` and Lemma 1 (`lemma:results`) -/

/-- Kernel subspace `ker(K) ⊆ DualSpace G n` spanned by the columns of `B`. -/
abbrev admmKerSub {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (n : ℕ) (ρ : ℝ) :
    Submodule ℝ (DualSpace G n) :=
  LinearMap.ker (admmOp G ρ)

/-- Orthogonal complement `ker(K)ᗮ ⊆ DualSpace G n` spanned by the columns of `M`. -/
abbrev admmOrthSub {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (n : ℕ) (ρ : ℝ) :
    Submodule ℝ (DualSpace G n) :=
  (admmKerSub G n ρ)ᗮ

/-- Isometric inclusion `B : ker(K) →ₗᵢ[ℝ] DualSpace G n`. -/
def basisB {N n : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (ρ : ℝ) :
    admmKerSub G n ρ →ₗᵢ[ℝ] DualSpace G n :=
  (admmKerSub G n ρ).subtypeₗᵢ

lemma basisB_def {N n : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (ρ : ℝ) :
    basisB (n := n) G ρ = (admmKerSub G n ρ).subtypeₗᵢ := by rfl

@[simp]
lemma basisB_apply {N n : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (ρ : ℝ)
    (u : admmKerSub G n ρ) : basisB G ρ u = (u : DualSpace G n) := by rfl

/-- Isometric inclusion `M : ker(K)ᗮ →ₗᵢ[ℝ] DualSpace G n`. -/
def basisM {N n : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (ρ : ℝ) :
    admmOrthSub G n ρ →ₗᵢ[ℝ] DualSpace G n :=
  (admmOrthSub G n ρ).subtypeₗᵢ

lemma basisM_def {N n : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (ρ : ℝ) :
    basisM (n := n) G ρ = (admmOrthSub G n ρ).subtypeₗᵢ := by rfl

@[simp]
lemma basisM_apply {N n : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (ρ : ℝ)
    (w : admmOrthSub G n ρ) : basisM G ρ w = (w : DualSpace G n) := by rfl

/-- Orthogonal projection `Bᵀ : DualSpace G n →L[ℝ] ker(K)`. -/
def projB {N n : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (ρ : ℝ) :
    DualSpace G n →L[ℝ] admmKerSub G n ρ :=
  (admmKerSub G n ρ).orthogonalProjectionOnto

lemma projB_def {N n : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (ρ : ℝ) :
    projB (n := n) G ρ = (admmKerSub G n ρ).orthogonalProjectionOnto := by rfl

/-- Orthogonal projection `Mᵀ : DualSpace G n →L[ℝ] ker(K)ᗮ`. -/
def projM {N n : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (ρ : ℝ) :
    DualSpace G n →L[ℝ] admmOrthSub G n ρ :=
  (admmOrthSub G n ρ).orthogonalProjectionOnto

lemma projM_def {N n : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (ρ : ℝ) :
    projM (n := n) G ρ = (admmOrthSub G n ρ).orthogonalProjectionOnto := by rfl

/-- Orthogonal decomposition `B (Bᵀ z) + M (Mᵀ z) = z`. -/
lemma basisB_projB_add_basisM_projM {N n : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (ρ : ℝ) (z : DualSpace G n) :
    basisB G ρ (projB G ρ z) + basisM G ρ (projM G ρ z) = z := by
  rw [basisB_apply, basisM_apply, projB_def, projM_def,
    Submodule.orthogonalProjectionOnto_orthogonal]
  simp [Submodule.coe_orthogonalProjectionOnto_apply]

/-- Left inverse property `Bᵀ B = I`. -/
lemma projB_basisB {N n : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (ρ : ℝ) (u : admmKerSub G n ρ) :
    projB G ρ (basisB G ρ u) = u := by
  exact Submodule.orthogonalProjectionOnto_mem_subspace_eq_self u

/-- Left inverse property `Mᵀ M = I`. -/
lemma projM_basisM {N n : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (ρ : ℝ) (w : admmOrthSub G n ρ) :
    projM G ρ (basisM G ρ w) = w := by
  exact Submodule.orthogonalProjectionOnto_mem_subspace_eq_self w

/-- Orthogonality `Bᵀ M = 0`. -/
lemma projB_basisM {N n : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (ρ : ℝ) (w : admmOrthSub G n ρ) :
    projB G ρ (basisM G ρ w) = 0 := by
  exact Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal w.2

/-- Orthogonality `Mᵀ B = 0`. -/
lemma projM_basisB {N n : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (ρ : ℝ) (u : admmKerSub G n ρ) :
    projM G ρ (basisB G ρ u) = 0 := by
  have hu : (u : DualSpace G n) ∈ (admmOrthSub G n ρ)ᗮ :=
    Submodule.le_orthogonal_orthogonal (admmKerSub G n ρ) u.2
  exact Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal hu

/-- Orthogonality `⟪B u, M w⟫ = 0`. -/
lemma inner_basisB_basisM {N n : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (ρ : ℝ) (u : admmKerSub G n ρ) (w : admmOrthSub G n ρ) :
    ⟪basisB G ρ u, basisM G ρ w⟫ = 0 :=
  w.2 (basisB G ρ u) u.2

/-- Pythagorean identity `‖z‖^2 = ‖Bᵀ z‖^2 + ‖Mᵀ z‖^2`. -/
lemma norm_sq_eq_projB_add_projM {N n : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (ρ : ℝ) (z : DualSpace G n) :
    ‖z‖ ^ 2 = ‖projB G ρ z‖ ^ 2 + ‖projM G ρ z‖ ^ 2 := by
  conv_lhs => rw [← basisB_projB_add_basisM_projM G ρ z]
  rw [norm_add_sq_real, inner_basisB_basisM, mul_zero, add_zero,
    (basisB G ρ).norm_map, (basisM G ρ).norm_map]

/-- Lemma 1 (`lemma:results`, first part of `eq:results_1`): `A_xᵀ B = 0`. -/
lemma lemma_results_incX {N n : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {ρ : ℝ} (hρ : 0 < ρ) (u : admmKerSub G n ρ) :
    incXAdjOp G (basisB G ρ u) = 0 := by
  have hinc : incAdjOp G (basisB G ρ u) = 0 :=
    mem_ker_admmOp_imp_incAdjOp_eq_zero G hρ u.2
  apply PiLp.ext
  intro i
  rw [incXAdjOp_apply, hinc]
  rfl

/-- Lemma 1 (`lemma:results`, second part of `eq:results_1`): `A_∇ᵀ B = 0`. -/
lemma lemma_results_incG {N n : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {ρ : ℝ} (hρ : 0 < ρ) (u : admmKerSub G n ρ) :
    incGAdjOp G (basisB G ρ u) = 0 := by
  have hinc : incAdjOp G (basisB G ρ u) = 0 :=
    mem_ker_admmOp_imp_incAdjOp_eq_zero G hρ u.2
  apply PiLp.ext
  intro i
  rw [incGAdjOp_apply, hinc]
  rfl

private lemma inner_ker_swapOp_incOp {N n : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {ρ : ℝ} (hρ : 0 < ρ) {z : DualSpace G n} (hz : z ∈ admmKerSub G n ρ) (v : TotalVec N n) :
    ⟪z, swapOp G (incOp G v)⟫ = 0 := by
  rw [← swapOp_isSymmetric, mem_ker_admmOp_imp_swapOp_eq_neg G hρ hz, inner_neg_left,
    real_inner_comm, inner_incOp_eq, mem_ker_admmOp_imp_incAdjOp_eq_zero G hρ hz,
    inner_zero_right, neg_zero]

/-- Lemma 1 (`lemma:results`, `eq:B_P_A`): `Bᵀ P A = 0`. -/
lemma lemma_results_B_P_A {N n : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {ρ : ℝ} (hρ : 0 < ρ) (v : TotalVec N n) :
    projB G ρ (swapOp G (incOp G v)) = 0 := by
  refine Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal ?_
  intro z hz
  exact inner_ker_swapOp_incOp G hρ hz v

/-- Lemma 1 (`lemma:results`, `eq:results_2`): `Bᵀ (I + P - 2ρ P A ℋ Aᵀ) = 0`. -/
lemma lemma_results_B_K {N n : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {ρ : ℝ} (hρ : 0 < ρ) (z : DualSpace G n) :
    projB G ρ (admmOp G ρ z) = 0 := by
  refine Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal ?_
  intro u hu
  have hsplit : admmOp G ρ z =
      (z + swapOp G z) -
        (2 * ρ) • swapOp G (incOp G (dualScaleOp G ρ (incAdjOp G z))) := by
    apply PiLp.ext
    intro e
    simp [admmOp_apply, swapOp_apply, incOp_apply, dualScaleOp_apply]
  rw [hsplit, inner_sub_right, inner_add_right, real_inner_smul_right,
    inner_ker_swapOp_incOp G hρ hu, mul_zero, sub_zero,
    ← swapOp_isSymmetric, mem_ker_admmOp_imp_swapOp_eq_neg G hρ hu, inner_neg_left,
    add_neg_cancel]

/-- `A_xᵀ z = A_xᵀ M Mᵀ z` for `ρ > 0`. -/
lemma incXAdjOp_eq_incXAdjOp_projM {N n : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {ρ : ℝ} (hρ : 0 < ρ) (z : DualSpace G n) :
    incXAdjOp G z = incXAdjOp G (basisM G ρ (projM G ρ z)) := by
  conv_lhs => rw [← basisB_projB_add_basisM_projM G ρ z]
  rw [map_add, lemma_results_incX G hρ, zero_add]

/-- `A_∇ᵀ z = A_∇ᵀ M Mᵀ z` for `ρ > 0`. -/
lemma incGAdjOp_eq_incGAdjOp_projM {N n : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {ρ : ℝ} (hρ : 0 < ρ) (z : DualSpace G n) :
    incGAdjOp G z = incGAdjOp G (basisM G ρ (projM G ρ z)) := by
  conv_lhs => rw [← basisB_projB_add_basisM_projM G ρ z]
  rw [map_add, lemma_results_incG G hρ, zero_add]

/-- The image of `K` lies in `ker(K)ᗮ`: `K z = M Mᵀ K z` for `ρ > 0`. -/
lemma admmOp_eq_basisM_projM {N n : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {ρ : ℝ} (hρ : 0 < ρ) (z : DualSpace G n) :
    admmOp G ρ z = basisM G ρ (projM G ρ (admmOp G ρ z)) := by
  conv_lhs => rw [← basisB_projB_add_basisM_projM G ρ (admmOp G ρ z)]
  rw [lemma_results_B_K G hρ, map_zero, zero_add]

/-- `K z = K M Mᵀ z`. -/
lemma admmOp_eq_admmOp_projM {N n : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (ρ : ℝ) (z : DualSpace G n) :
    admmOp G ρ z = admmOp G ρ (basisM G ρ (projM G ρ z)) := by
  conv_lhs => rw [← basisB_projB_add_basisM_projM G ρ z]
  rw [map_add]
  have hker : admmOp G ρ (basisB G ρ (projB G ρ z)) = 0 := (projB G ρ z).2
  rw [hker, zero_add]

/-! ### 4. Reduced Operator `opF`, Orthonormal Matrix `matF`, and Lemma 2 (`lemma:F`) -/

/-- Reduced ADMM operator `F = Mᵀ K M` on `ker(K)ᗮ`. -/
def opF {N n : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (ρ : ℝ) :
    admmOrthSub G n ρ →ₗ[ℝ] admmOrthSub G n ρ :=
  (projM G ρ).toLinearMap.comp ((admmOp G ρ).comp (basisM G ρ).toLinearMap)

lemma opF_def {N n : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (ρ : ℝ) :
    opF (n := n) G ρ =
      (projM G ρ).toLinearMap.comp ((admmOp G ρ).comp (basisM G ρ).toLinearMap) := by rfl

@[simp]
lemma opF_apply {N n : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (ρ : ℝ)
    (w : admmOrthSub G n ρ) :
    opF G ρ w = projM G ρ (admmOp G ρ (basisM G ρ w)) := by rfl

/-- Invariance of `ker(K)ᗮ` under `K`: `M (F w) = K (M w)` for `ρ > 0`. -/
lemma basisM_opF {N n : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {ρ : ℝ} (hρ : 0 < ρ) (w : admmOrthSub G n ρ) :
    basisM G ρ (opF G ρ w) = admmOp G ρ (basisM G ρ w) := by
  rw [opF_apply, ← admmOp_eq_basisM_projM G hρ]

/-- Co-coercivity of `F`: `(1 / 2) ‖F w‖^2 ≤ ⟪w, F w⟫` for `ρ > 0`. -/
lemma inner_opF_ge {N n : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {ρ : ℝ} (hρ : 0 < ρ) (w : admmOrthSub G n ρ) :
    (1 / 2 : ℝ) * ‖opF G ρ w‖ ^ 2 ≤ ⟪w, opF G ρ w⟫ := by
  have hinner : ⟪w, opF G ρ w⟫ = ⟪basisM G ρ w, admmOp G ρ (basisM G ρ w)⟫ := by
    rw [← basisM_opF G hρ, (basisM G ρ).inner_map_map]
  have hnorm : ‖opF G ρ w‖ = ‖admmOp G ρ (basisM G ρ w)‖ := by
    rw [← basisM_opF G hρ, (basisM G ρ).norm_map]
  rw [hinner, hnorm, inner_admmOp_eq]
  have hnonneg :
      0 ≤ 2 * ρ * ∑ i : Fin N, (agentWeight G ρ i) ^ 2 * ‖incAdjOp G (basisM G ρ w) i‖ ^ 2 :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ by positivity)
  linarith

/-- Injectivity of `F` on `ker(K)ᗮ` for `ρ > 0`. -/
lemma opF_injective {N n : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {ρ : ℝ} (hρ : 0 < ρ) : Function.Injective (opF (n := n) G ρ) := by
  rw [injective_iff_map_eq_zero]
  intro w hw
  have hK : admmOp G ρ (basisM G ρ w) = 0 := by
    rw [← basisM_opF G hρ, hw, map_zero]
  have hmem : basisM G ρ w ∈ admmKerSub G n ρ := hK
  have hself : ⟪basisM G ρ w, basisM G ρ w⟫ = 0 := w.2 (basisM G ρ w) hmem
  have hzero : basisM G ρ w = 0 := inner_self_eq_zero.1 hself
  exact (basisM G ρ).injective (hzero.trans (map_zero _).symm)

/-- Bijectivity of `F` on `ker(K)ᗮ` for `ρ > 0`. -/
lemma opF_bijective {N n : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {ρ : ℝ} (hρ : 0 < ρ) : Function.Bijective (opF (n := n) G ρ) :=
  ⟨opF_injective G hρ, LinearMap.injective_iff_surjective.1 (opF_injective G hρ)⟩

/-- Linear equivalence induced by `opF` on `ker(K)ᗮ` for `ρ > 0`. -/
def opFEquiv {N n : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (ρ : ℝ) (hρ : 0 < ρ) : admmOrthSub G n ρ ≃ₗ[ℝ] admmOrthSub G n ρ :=
  LinearEquiv.ofBijective (opF G ρ) (opF_bijective G hρ)

@[simp]
lemma opFEquiv_apply {N n : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (ρ : ℝ) (hρ : 0 < ρ) (w : admmOrthSub G n ρ) :
    opFEquiv G ρ hρ w = opF G ρ w := by rfl

/-- Totalized inverse `F⁻¹` of `opF` on `ker(K)ᗮ` (zero when `ρ ≤ 0`). -/
def opFInv {N n : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (ρ : ℝ) :
    admmOrthSub G n ρ →ₗ[ℝ] admmOrthSub G n ρ :=
  if h : 0 < ρ then (opFEquiv G ρ h).symm.toLinearMap else 0

lemma opF_opFInv {N n : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {ρ : ℝ} (hρ : 0 < ρ) (w : admmOrthSub G n ρ) :
    opF G ρ (opFInv G ρ w) = w := by
  simp only [opFInv, hρ, ↓reduceDIte]
  exact (opFEquiv G ρ hρ).apply_symm_apply w

lemma opFInv_opF {N n : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {ρ : ℝ} (hρ : 0 < ρ) (w : admmOrthSub G n ρ) :
    opFInv G ρ (opF G ρ w) = w := by
  simp only [opFInv, hρ, ↓reduceDIte]
  exact (opFEquiv G ρ hρ).symm_apply_apply w

/-- Positive coercivity lower bound `c ‖w‖ ≤ ‖F w‖` on `ker(K)ᗮ` for `ρ > 0`. -/
lemma exists_opF_lower_bound {N n : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ c > 0, ∀ w : admmOrthSub G n ρ, c * ‖w‖ ≤ ‖opF G ρ w‖ := by
  let Tinv : admmOrthSub G n ρ →L[ℝ] admmOrthSub G n ρ :=
    (opFInv (n := n) G ρ).toContinuousLinearMap
  let M : ℝ := ‖Tinv‖ + 1
  have hM : 0 < M := by positivity
  refine ⟨M⁻¹, inv_pos.2 hM, fun w ↦ ?_⟩
  have hle : ‖w‖ ≤ M * ‖opF G ρ w‖ := by
    calc
      ‖w‖ = ‖Tinv (opF G ρ w)‖ := by
        change ‖w‖ = ‖opFInv G ρ (opF G ρ w)‖
        rw [opFInv_opF G hρ]
      _ ≤ ‖Tinv‖ * ‖opF G ρ w‖ := Tinv.le_opNorm _
      _ ≤ M * ‖opF G ρ w‖ := by
        gcongr
        linarith
  calc
    M⁻¹ * ‖w‖ ≤ M⁻¹ * (M * ‖opF G ρ w‖) := by gcongr
    _ = ‖opF G ρ w‖ := by rw [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hM), one_mul]

/-- Strict Euclidean contraction of `I - α F` on `ker(K)ᗮ` for `ρ > 0` and `α ∈ (0, 1)`. -/
theorem exists_contraction_id_sub_smul_opF {N n : ℕ} (G : SimpleGraph (Fin N))
    [DecidableRel G.Adj] {ρ α : ℝ} (hρ : 0 < ρ) (hα₀ : 0 < α) (hα₁ : α < 1) :
    ∃ r ∈ Set.Ioo (0 : ℝ) 1,
      ∀ w : admmOrthSub G n ρ, ‖w - α • opF G ρ w‖ ≤ r * ‖w‖ := by
  rcases exists_opF_lower_bound (n := n) G hρ with ⟨c, hc, hbound⟩
  let δ : ℝ := min (α * (1 - α) * c ^ 2) (1 / 2)
  have hδ_pos : 0 < δ := lt_min (by positivity) (by norm_num)
  have hδ_le : δ ≤ 1 / 2 := min_le_right _ _
  have h1δ_pos : 0 < 1 - δ := by linarith
  have h1δ_lt : 1 - δ < 1 := by linarith
  refine ⟨√(1 - δ), ⟨Real.sqrt_pos.2 h1δ_pos, ?_⟩, fun w ↦ ?_⟩
  · calc
      √(1 - δ) < √1 := Real.sqrt_lt_sqrt (le_of_lt h1δ_pos) h1δ_lt
      _ = 1 := Real.sqrt_one
  · have hsq : ‖w - α • opF G ρ w‖ ^ 2 ≤ (√(1 - δ) * ‖w‖) ^ 2 := by
      have hinner := inner_opF_ge G hρ w
      have hcw : (c * ‖w‖) ^ 2 ≤ ‖opF G ρ w‖ ^ 2 :=
        pow_le_pow_left₀ (by positivity) (hbound w) 2
      have hδ_le_left : δ ≤ α * (1 - α) * c ^ 2 := min_le_left _ _
      have hexp : ‖w - α • opF G ρ w‖ ^ 2 =
          ‖w‖ ^ 2 - 2 * α * ⟪w, opF G ρ w⟫ + α ^ 2 * ‖opF G ρ w‖ ^ 2 := by
        rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
          abs_of_pos hα₀, mul_pow]
        ring
      have hstep1 : ‖w - α • opF G ρ w‖ ^ 2 ≤ ‖w‖ ^ 2 - α * (1 - α) * ‖opF G ρ w‖ ^ 2 := by
        rw [hexp]
        nlinarith
      have hstep2 : ‖w‖ ^ 2 - α * (1 - α) * ‖opF G ρ w‖ ^ 2 ≤
          (1 - α * (1 - α) * c ^ 2) * ‖w‖ ^ 2 := by
        have hα1 : 0 ≤ α * (1 - α) := by nlinarith
        nlinarith
      have hstep3 : (1 - α * (1 - α) * c ^ 2) * ‖w‖ ^ 2 ≤ (1 - δ) * ‖w‖ ^ 2 := by
        nlinarith [sq_nonneg ‖w‖]
      rw [mul_pow, Real.sq_sqrt (le_of_lt h1δ_pos)]
      linarith
    have hnonneg : 0 ≤ √(1 - δ) * ‖w‖ := by positivity
    nlinarith [norm_nonneg (w - α • opF G ρ w)]

/-- Standard orthonormal basis of `ker(K)ᗮ`. -/
def orthBasis {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (n : ℕ) (ρ : ℝ) :
    OrthonormalBasis (Fin (Module.finrank ℝ (admmOrthSub G n ρ))) ℝ (admmOrthSub G n ρ) :=
  stdOrthonormalBasis ℝ (admmOrthSub G n ρ)

/-- Matrix representation `F` of `opF` in the orthonormal basis `orthBasis G n ρ`. -/
def matF {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (n : ℕ) (ρ : ℝ) :
    Matrix (Fin (Module.finrank ℝ (admmOrthSub G n ρ)))
      (Fin (Module.finrank ℝ (admmOrthSub G n ρ))) ℝ :=
  LinearMap.toMatrix (orthBasis G n ρ).toBasis (orthBasis G n ρ).toBasis (opF G ρ)

/-- Lemma 2 (`lemma:F`): for `ρ > 0` and `α ∈ (0, 1)`, the matrix `I - α F` is Schur stable. -/
theorem lemma_F {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (n : ℕ)
    {ρ α : ℝ} (hρ : 0 < ρ) (hα₀ : 0 < α) (hα₁ : α < 1) :
    (1 - α • matF G n ρ).IsSchurStable := by
  rcases exists_contraction_id_sub_smul_opF (n := n) G hρ hα₀ hα₁ with ⟨r, hr, hcontr⟩
  rw [Matrix.isSchurStable_iff_exists_mulVec_norm_bound]
  refine ⟨1, zero_lt_one, r, hr, fun k x ↦ ?_⟩
  rw [one_mul]
  let b := orthBasis G n ρ
  let T : admmOrthSub G n ρ →ₗ[ℝ] admmOrthSub G n ρ := LinearMap.id - α • opF G ρ
  let A := 1 - α • matF G n ρ
  have hA : LinearMap.toMatrix b.toBasis b.toBasis T = A := by
    simp only [T, A, matF, b, map_sub, map_smul, LinearMap.toMatrix_id]
  have hstep : ∀ y : Fin (Module.finrank ℝ (admmOrthSub G n ρ)) → ℝ,
      ‖WithLp.toLp 2 (A *ᵥ y)‖ ≤ r * ‖WithLp.toLp 2 y‖ := by
    intro y
    let w : admmOrthSub G n ρ := b.repr.symm (WithLp.toLp 2 y)
    have hrepr_w : ⇑(b.toBasis.repr w) = y := by
      ext i
      change (b.repr w).ofLp i = y i
      simp [w]
    have hmul : A *ᵥ y = (b.repr (T w)).ofLp := by
      rw [← hA, ← hrepr_w, LinearMap.toMatrix_mulVec_repr]
      rfl
    have hnorm_lhs : ‖WithLp.toLp 2 (A *ᵥ y)‖ = ‖T w‖ := by
      rw [hmul, WithLp.toLp_ofLp, b.repr.norm_map]
    have hnorm_rhs : ‖WithLp.toLp 2 y‖ = ‖w‖ := by
      rw [← b.repr.symm.norm_map]
    rw [hnorm_lhs, hnorm_rhs]
    exact hcontr w
  induction k with
  | zero =>
    simp
  | succ k ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec]
    calc
      ‖WithLp.toLp 2 (A *ᵥ ((A ^ k) *ᵥ x))‖
          ≤ r * ‖WithLp.toLp 2 ((A ^ k) *ᵥ x)‖ := hstep _
      _ ≤ r * (r ^ k * ‖WithLp.toLp 2 x‖) :=
          mul_le_mul_of_nonneg_left ih (le_of_lt hr.1)
      _ = r ^ (k + 1) * ‖WithLp.toLp 2 x‖ := by rw [pow_succ', mul_assoc]

/-! ### 5. Dual Equilibrium `zPerpEq`, Equilibrium Identities, and Operator Bounds -/

/-- Dual equilibrium component `z_⊥^{eq}(x̃)` in `ker(K)ᗮ` for shifted primal state `x̃`. -/
def zPerpEq {N n : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (g : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (ρ : ℝ) (xStar : EuclideanSpace ℝ (Fin n)) (xTilde : StateSpace N n) :
    admmOrthSub G n ρ :=
  (2 * ρ) • opFInv G ρ
    (projM G ρ
      (swapOp G (incOp G (dualScaleOp G ρ (stackPair g (xTilde + consensusVec N xStar))))))

lemma zPerpEq_def {N n : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (g : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (ρ : ℝ) (xStar : EuclideanSpace ℝ (Fin n)) (xTilde : StateSpace N n) :
    zPerpEq G g ρ xStar xTilde =
      (2 * ρ) • opFInv G ρ
        (projM G ρ
          (swapOp G
            (incOp G (dualScaleOp G ρ (stackPair g (xTilde + consensusVec N xStar)))))) := by
  rfl

/-- Equilibrium equation (`eq:equilibrium_ralgo`): `K (M z_⊥^{eq}(x̃)) = 2ρ P A ℋ v(x̃ + 1 x⋆)`. -/
theorem eq_equilibrium_ralgo {N n : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (g : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    {ρ : ℝ} (hρ : 0 < ρ) (xStar : EuclideanSpace ℝ (Fin n)) (xTilde : StateSpace N n) :
    admmOp G ρ (basisM G ρ (zPerpEq G g ρ xStar xTilde)) =
      (2 * ρ) •
        swapOp G (incOp G (dualScaleOp G ρ (stackPair g (xTilde + consensusVec N xStar)))) := by
  set v : TotalVec N n := dualScaleOp G ρ (stackPair g (xTilde + consensusVec N xStar))
  rw [zPerpEq_def, map_smul, map_smul, ← basisM_opF G hρ, opF_opFInv G hρ]
  congr 1
  have hdecomp := basisB_projB_add_basisM_projM G ρ (swapOp G (incOp G v))
  rw [lemma_results_B_P_A G hρ, map_zero, zero_add] at hdecomp
  exact hdecomp

/-- Equilibrium consensus identities (`eq:results_equilibrium`) on a connected graph `G`:
at `z = M z_⊥^{eq}(x̃)` and `x = x̃ + 1 x⋆`, both `H (x + A_xᵀ z)` and `H (G(x) + A_∇ᵀ z)`
equal the stacked network averages of `x` and `G(x)`. -/
theorem eq_results_equilibrium {N n : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (g : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    {ρ : ℝ} (hG : G.Connected) (hρ : 0 < ρ)
    (xStar : EuclideanSpace ℝ (Fin n)) (xTilde : StateSpace N n) :
    let x := xTilde + consensusVec N xStar
    let z := basisM G ρ (zPerpEq G g ρ xStar xTilde)
    scaleOp G ρ (x + incXAdjOp G z) = consensusVec N (avgVec x) ∧
      scaleOp G ρ (stackGrad g x + incGAdjOp G z) = consensusVec N (avgVec (stackGrad g x)) := by
  intro x z
  set u : TotalVec N n := dualScaleOp G ρ (stackPair g x + incAdjOp G z)
  have heq_arc : ∀ e : Arc G, z e + z (arcSwap e) = (2 * ρ) • u e.1.2 := by
    intro e
    have he := congrArg (fun w : DualSpace G n ↦ w e) (eq_equilibrium_ralgo G g hρ xStar xTilde)
    simp only [admmOp_apply, PiLp.smul_apply, swapOp_apply, incOp_apply, dualScaleOp_apply,
      arcSwap_fst] at he
    have hu : u e.1.2 =
        agentWeight G ρ e.1.2 • stackPair g x e.1.2 +
          agentWeight G ρ e.1.2 • incAdjOp G z e.1.2 := by
      simp [u, dualScaleOp_apply]
    rw [hu, smul_add]
    exact eq_add_of_sub_eq he
  have hu_adj : ∀ {i j : Fin N}, G.Adj i j → u i = u j := by
    intro i j hij
    let e : Arc G := ⟨(i, j), hij⟩
    have h1 := heq_arc e
    have h2 := heq_arc (arcSwap e)
    simp only [arcSwap_arcSwap, arcSwap_fst] at h2
    have hsmul : (2 * ρ) • u i = (2 * ρ) • u j := by
      calc
        (2 * ρ) • u i = z (arcSwap e) + z e := h2.symm
        _ = z e + z (arcSwap e) := add_comm _ _
        _ = (2 * ρ) • u j := h1
    exact smul_right_injective (DualVec n) (by positivity : (2 * ρ) ≠ 0) hsmul
  have hu_walk : ∀ {i j : Fin N}, G.Walk i j → u i = u j := by
    intro i j p
    induction p with
    | nil => rfl
    | cons h _ ih => exact (hu_adj h).trans ih
  obtain ⟨i₀⟩ := hG.nonempty
  set c : DualVec n := u i₀
  have hu_const : ∀ i : Fin N, u i = c := fun i ↦ hu_walk (hG i i₀).some
  have hnode : ∀ i : Fin N,
      (1 + ρ * (G.degree i : ℝ)) • c = stackPair g x i + incAdjOp G z i := by
    intro i
    have hden : 0 < 1 + ρ * (G.degree i : ℝ) := by positivity
    have hui : u i = agentWeight G ρ i • (stackPair g x i + incAdjOp G z i) :=
      dualScaleOp_apply G ρ _ i
    rw [← hu_const i, hui, smul_smul, agentWeight_def, mul_inv_cancel₀ (ne_of_gt hden), one_smul]
  have hsum_inc : ∑ i : Fin N, incAdjOp G z i =
      ∑ i : Fin N, (ρ * (G.degree i : ℝ)) • c := by
    have hfib : ∑ i : Fin N, incAdjOp G z i = ∑ e : Arc G, z e := by
      simp only [incAdjOp_apply]
      exact Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) _
    have hswap_sum : ∑ e : Arc G, z (arcSwap e) = ∑ e : Arc G, z e := by
      refine Fintype.sum_equiv (Equiv.ofBijective (arcSwap (G := G)) arcSwap_involutive.bijective)
        _ _ fun e ↦ ?_
      simp
    have h2sum : (2 : ℝ) • ∑ e : Arc G, z e = (2 * ρ) • ∑ e : Arc G, c := by
      calc
        (2 : ℝ) • ∑ e : Arc G, z e
            = (∑ e : Arc G, z e) + ∑ e : Arc G, z e := two_smul ℝ _
        _ = (∑ e : Arc G, z e) + ∑ e : Arc G, z (arcSwap e) := by rw [hswap_sum]
        _ = ∑ e : Arc G, (z e + z (arcSwap e)) := (Finset.sum_add_distrib).symm
        _ = ∑ e : Arc G, (2 * ρ) • u e.1.2 := Finset.sum_congr rfl fun e _ ↦ heq_arc e
        _ = ∑ e : Arc G, (2 * ρ) • c := Finset.sum_congr rfl fun e _ ↦ by rw [hu_const]
        _ = (2 * ρ) • ∑ e : Arc G, c := (Finset.smul_sum).symm
    have hsum_z : ∑ e : Arc G, z e = ρ • ∑ e : Arc G, c := by
      apply smul_right_injective (DualVec n) (two_ne_zero : (2 : ℝ) ≠ 0)
      dsimp only
      rw [h2sum, smul_smul]
    have hsum_c : ∑ e : Arc G, c = ∑ i : Fin N, (G.degree i : ℝ) • c := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun e : Arc G ↦ e.1.1)
        (fun _ _ ↦ Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_const, card_arcs_out, Nat.cast_smul_eq_nsmul ℝ]
    rw [hfib, hsum_z, hsum_c, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ by rw [smul_smul]
  have hsum_all : (N : ℝ) • c = ∑ i : Fin N, stackPair g x i := by
    have h1 : ∑ i : Fin N, (1 + ρ * (G.degree i : ℝ)) • c =
        (∑ i : Fin N, stackPair g x i) + ∑ i : Fin N, incAdjOp G z i := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ hnode i
    have h2 : ∑ i : Fin N, (1 + ρ * (G.degree i : ℝ)) • c =
        (N : ℝ) • c + ∑ i : Fin N, (ρ * (G.degree i : ℝ)) • c := by
      have hsplit : ∑ i : Fin N, (1 + ρ * (G.degree i : ℝ)) • c =
          (∑ _i : Fin N, c) + ∑ i : Fin N, (ρ * (G.degree i : ℝ)) • c := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [add_smul, one_smul]
      rw [hsplit, Finset.sum_const, Finset.card_univ, Fintype.card_fin, Nat.cast_smul_eq_nsmul ℝ]
    rw [h2, hsum_inc] at h1
    exact add_right_cancel h1
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fin.pos i₀).ne'
  have hc_eq : c = (N : ℝ)⁻¹ • ∑ i : Fin N, stackPair g x i := by
    rw [← hsum_all, smul_smul, inv_mul_cancel₀ hN, one_smul]
  have hpair_fst : ((∑ i : Fin N, stackPair g x i).ofLp).1 = ∑ i : Fin N, x i := by
    rw [WithLp.ofLp_sum, Prod.fst_sum]
    simp [stackPair_apply]
  have hpair_snd : ((∑ i : Fin N, stackPair g x i).ofLp).2 = ∑ i : Fin N, g i (x i) := by
    rw [WithLp.ofLp_sum, Prod.snd_sum]
    simp [stackPair_apply]
  constructor
  · apply PiLp.ext
    intro i
    have hi : ((u i).ofLp).1 = (c.ofLp).1 := congrArg (fun w : DualVec n ↦ (w.ofLp).1) (hu_const i)
    simp only [scaleOp_apply, PiLp.add_apply, incXAdjOp_apply, consensusVec_apply, avgVec_def]
    calc
      agentWeight G ρ i • (x i + ((incAdjOp G z i).ofLp).1) = ((u i).ofLp).1 := by
        simp [u, dualScaleOp_apply, WithLp.ofLp_smul, WithLp.ofLp_add]
      _ = (c.ofLp).1 := hi
      _ = (N : ℝ)⁻¹ • ∑ j : Fin N, x j := by
        rw [hc_eq, WithLp.ofLp_smul, Prod.smul_fst, hpair_fst]
  · apply PiLp.ext
    intro i
    have hi : ((u i).ofLp).2 = (c.ofLp).2 := congrArg (fun w : DualVec n ↦ (w.ofLp).2) (hu_const i)
    simp only [scaleOp_apply, PiLp.add_apply, stackGrad_apply, incGAdjOp_apply, consensusVec_apply,
      avgVec_def]
    calc
      agentWeight G ρ i • (g i (x i) + ((incAdjOp G z i).ofLp).2) = ((u i).ofLp).2 := by
        simp [u, dualScaleOp_apply, WithLp.ofLp_smul, WithLp.ofLp_add]
      _ = (c.ofLp).2 := hi
      _ = (N : ℝ)⁻¹ • ∑ j : Fin N, g j (x j) := by
        rw [hc_eq, WithLp.ofLp_smul, Prod.smul_snd, hpair_snd]

/-- Lipschitz continuity of the dual equilibrium map `x̃ ↦ z_⊥^{eq}(x̃)`. -/
theorem exists_lipschitz_zPerpEq {N n : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {g : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {L : ℝ≥0}
    {ρ : ℝ} (hg : ∀ i, LipschitzWith L (g i)) (_hρ : 0 < ρ)
    (xStar : EuclideanSpace ℝ (Fin n)) :
    ∃ Leq > 0, ∀ xTilde₁ xTilde₂ : StateSpace N n,
      ‖zPerpEq G g ρ xStar xTilde₁ - zPerpEq G g ρ xStar xTilde₂‖ ≤ Leq * ‖xTilde₁ - xTilde₂‖ := by
  let T : TotalVec N n →L[ℝ] admmOrthSub G n ρ :=
    ((2 * ρ) • ((opFInv G ρ).comp
      ((projM G ρ).toLinearMap.comp
        ((swapOp G).comp ((incOp G).comp (dualScaleOp G ρ)))))).toContinuousLinearMap
  let Leq : ℝ := (‖T‖ + 1) * (1 + (L : ℝ))
  have hLeq : 0 < Leq := by positivity
  refine ⟨Leq, hLeq, fun xTilde₁ xTilde₂ ↦ ?_⟩
  have hstack : ∀ y₁ y₂ : StateSpace N n,
      ‖stackPair g y₁ - stackPair g y₂‖ ≤ (1 + (L : ℝ)) * ‖y₁ - y₂‖ := by
    intro y₁ y₂
    have hsq : ‖stackPair g y₁ - stackPair g y₂‖ ^ 2 ≤ ((1 + (L : ℝ)) * ‖y₁ - y₂‖) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hprod : ‖(stackPair g y₁ - stackPair g y₂) i‖ ^ 2 =
          ‖y₁ i - y₂ i‖ ^ 2 + ‖g i (y₁ i) - g i (y₂ i)‖ ^ 2 := by
        simpa [PiLp.sub_apply, stackPair_apply, WithLp.ofLp_sub] using
          (WithLp.prod_norm_sq_eq_of_L2 (x := (stackPair g y₁ - stackPair g y₂) i))
      have hlip : ‖g i (y₁ i) - g i (y₂ i)‖ ≤ (L : ℝ) * ‖y₁ i - y₂ i‖ := by
        simpa [dist_eq_norm] using (hg i).dist_le_mul (y₁ i) (y₂ i)
      have hlip_sq : ‖g i (y₁ i) - g i (y₂ i)‖ ^ 2 ≤ (L : ℝ) ^ 2 * ‖y₁ i - y₂ i‖ ^ 2 := by
        have := pow_le_pow_left₀ (norm_nonneg _) hlip 2
        simpa [mul_pow] using this
      rw [hprod, PiLp.sub_apply]
      have hL : 0 ≤ (L : ℝ) := NNReal.coe_nonneg L
      nlinarith [sq_nonneg ‖y₁ i - y₂ i‖]
    have hnonneg : 0 ≤ (1 + (L : ℝ)) * ‖y₁ - y₂‖ := by positivity
    nlinarith [norm_nonneg (stackPair g y₁ - stackPair g y₂)]
  have hdiff : zPerpEq G g ρ xStar xTilde₁ - zPerpEq G g ρ xStar xTilde₂ =
      T (stackPair g (xTilde₁ + consensusVec N xStar) -
        stackPair g (xTilde₂ + consensusVec N xStar)) := by
    rw [map_sub]
    rfl
  rw [hdiff]
  calc
    ‖T (stackPair g (xTilde₁ + consensusVec N xStar) -
        stackPair g (xTilde₂ + consensusVec N xStar))‖
        ≤ ‖T‖ * ‖stackPair g (xTilde₁ + consensusVec N xStar) -
            stackPair g (xTilde₂ + consensusVec N xStar)‖ := T.le_opNorm _
    _ ≤ (‖T‖ + 1) * ‖stackPair g (xTilde₁ + consensusVec N xStar) -
            stackPair g (xTilde₂ + consensusVec N xStar)‖ := by gcongr; linarith
    _ ≤ (‖T‖ + 1) * ((1 + (L : ℝ)) * ‖(xTilde₁ + consensusVec N xStar) -
            (xTilde₂ + consensusVec N xStar)‖) := by gcongr; exact hstack _ _
    _ = Leq * ‖xTilde₁ - xTilde₂‖ := by
        have hcancel : (xTilde₁ + consensusVec N xStar) - (xTilde₂ + consensusVec N xStar) =
            xTilde₁ - xTilde₂ := by
          abel
        rw [hcancel]
        dsimp only [Leq]
        ring

/-! ### 6. Linear Operator Norm Bounds -/

/-- For `ρ ≥ 0`, `scaleOp G ρ` is nonexpansive: `‖H x‖ ≤ ‖x‖`. -/
lemma norm_scaleOp_le {N n : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {ρ : ℝ} (hρ : 0 ≤ ρ) (x : StateSpace N n) :
    ‖scaleOp G ρ x‖ ≤ ‖x‖ := by
  have hsq : ‖scaleOp G ρ x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    simp only [scaleOp_apply, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    have hw0 : 0 ≤ agentWeight G ρ i := by rw [agentWeight_def]; positivity
    have hw1 : agentWeight G ρ i ≤ 1 := agentWeight_le_one G hρ i
    have hw_sq : (agentWeight G ρ i) ^ 2 ≤ 1 := by nlinarith
    nlinarith [sq_nonneg ‖x i‖]
  nlinarith [norm_nonneg (scaleOp G ρ x), norm_nonneg x]

/-- For `ρ ≥ 0`, `dualScaleOp G ρ` is nonexpansive: `‖ℋ v‖ ≤ ‖v‖`. -/
lemma norm_dualScaleOp_le {N n : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {ρ : ℝ} (hρ : 0 ≤ ρ) (v : TotalVec N n) :
    ‖dualScaleOp G ρ v‖ ≤ ‖v‖ := by
  have hsq : ‖dualScaleOp G ρ v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    simp only [dualScaleOp_apply, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    have hw0 : 0 ≤ agentWeight G ρ i := by rw [agentWeight_def]; positivity
    have hw1 : agentWeight G ρ i ≤ 1 := agentWeight_le_one G hρ i
    have hw_sq : (agentWeight G ρ i) ^ 2 ≤ 1 := by nlinarith
    nlinarith [sq_nonneg ‖v i‖]
  nlinarith [norm_nonneg (dualScaleOp G ρ v), norm_nonneg v]

/-- Component projection bound `‖A_xᵀ z‖ ≤ ‖Aᵀ z‖`. -/
lemma norm_incXAdjOp_le {N n : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (z : DualSpace G n) :
    ‖incXAdjOp G z‖ ≤ ‖incAdjOp G z‖ := by
  have hsq : ‖incXAdjOp G z‖ ^ 2 ≤ ‖incAdjOp G z‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hprod : ‖incAdjOp G z i‖ ^ 2 =
        ‖((incAdjOp G z i).ofLp).1‖ ^ 2 + ‖((incAdjOp G z i).ofLp).2‖ ^ 2 :=
      WithLp.prod_norm_sq_eq_of_L2 (x := incAdjOp G z i)
    simp only [incXAdjOp_apply]
    nlinarith [sq_nonneg ‖((incAdjOp G z i).ofLp).2‖]
  nlinarith [norm_nonneg (incXAdjOp G z), norm_nonneg (incAdjOp G z)]

/-- Component projection bound `‖A_∇ᵀ z‖ ≤ ‖Aᵀ z‖`. -/
lemma norm_incGAdjOp_le {N n : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (z : DualSpace G n) :
    ‖incGAdjOp G z‖ ≤ ‖incAdjOp G z‖ := by
  have hsq : ‖incGAdjOp G z‖ ^ 2 ≤ ‖incAdjOp G z‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hprod : ‖incAdjOp G z i‖ ^ 2 =
        ‖((incAdjOp G z i).ofLp).1‖ ^ 2 + ‖((incAdjOp G z i).ofLp).2‖ ^ 2 :=
      WithLp.prod_norm_sq_eq_of_L2 (x := incAdjOp G z i)
    simp only [incGAdjOp_apply]
    nlinarith [sq_nonneg ‖((incAdjOp G z i).ofLp).1‖]
  nlinarith [norm_nonneg (incGAdjOp G z), norm_nonneg (incAdjOp G z)]

/-- Operator bound `‖A v‖ ≤ √N ‖v‖` for the incidence map `incOp`. -/
lemma norm_incOp_le {N n : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (v : TotalVec N n) :
    ‖incOp G v‖ ≤ √(N : ℝ) * ‖v‖ := by
  have hsq : ‖incOp G v‖ ^ 2 ≤ (√(N : ℝ) * ‖v‖) ^ 2 := by
    rw [norm_sq_incOp, mul_pow, Real.sq_sqrt (Nat.cast_nonneg N), PiLp.norm_sq_eq_of_L2,
      Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hdeg : (G.degree i : ℝ) ≤ (N : ℝ) := by
      have : G.degree i ≤ Fintype.card (Fin N) := G.degree_lt_card_verts i |>.le
      simpa using (Nat.cast_le (α := ℝ)).2 this
    gcongr
  have hnonneg : 0 ≤ √(N : ℝ) * ‖v‖ := by positivity
  nlinarith [norm_nonneg (incOp G v)]

/-- Operator bound `‖Aᵀ z‖ ≤ √N ‖z‖` for the adjoint incidence map `incAdjOp`. -/
lemma norm_incAdjOp_le {N n : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (z : DualSpace G n) :
    ‖incAdjOp G z‖ ≤ √(N : ℝ) * ‖z‖ := by
  by_cases h0 : ‖incAdjOp G z‖ = 0
  · rw [h0]; positivity
  · have hpos : 0 < ‖incAdjOp G z‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    have hsq : ‖incAdjOp G z‖ ^ 2 ≤ ‖incAdjOp G z‖ * (√(N : ℝ) * ‖z‖) := by
      calc
        ‖incAdjOp G z‖ ^ 2 = ⟪incAdjOp G z, incAdjOp G z⟫ :=
          (real_inner_self_eq_norm_sq _).symm
        _ = ⟪incOp G (incAdjOp G z), z⟫ := (inner_incOp_eq G _ _).symm
        _ ≤ ‖incOp G (incAdjOp G z)‖ * ‖z‖ := real_inner_le_norm _ _
        _ ≤ (√(N : ℝ) * ‖incAdjOp G z‖) * ‖z‖ := by
          gcongr
          exact norm_incOp_le G _
        _ = ‖incAdjOp G z‖ * (√(N : ℝ) * ‖z‖) := by ring
    nlinarith

/-- Positive continuity bound for any linear map between finite-dimensional normed spaces. -/
private lemma exists_pos_norm_bound {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] (T : E →ₗ[ℝ] F) :
    ∃ C > 0, ∀ x : E, ‖T x‖ ≤ C * ‖x‖ := by
  let Tc := T.toContinuousLinearMap
  refine ⟨‖Tc‖ + 1, by positivity, fun x ↦ ?_⟩
  calc
    ‖T x‖ = ‖Tc x‖ := rfl
    _ ≤ ‖Tc‖ * ‖x‖ := Tc.le_opNorm x
    _ ≤ (‖Tc‖ + 1) * ‖x‖ := by gcongr; linarith

/-- Existence of a positive operator bound for `scaleOp G ρ`. -/
lemma exists_norm_scaleOp_le {N n : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (ρ : ℝ) :
    ∃ C > 0, ∀ x : StateSpace N n, ‖scaleOp G ρ x‖ ≤ C * ‖x‖ :=
  exists_pos_norm_bound (scaleOp G ρ)

/-- Existence of a positive operator bound for `dualScaleOp G ρ`. -/
lemma exists_norm_dualScaleOp_le {N n : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (ρ : ℝ) :
    ∃ C > 0, ∀ v : TotalVec N n, ‖dualScaleOp G ρ v‖ ≤ C * ‖v‖ :=
  exists_pos_norm_bound (dualScaleOp G ρ)

/-- Existence of a positive operator bound for `incOp G`. -/
lemma exists_norm_incOp_le {N n : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] :
    ∃ C > 0, ∀ v : TotalVec N n, ‖incOp G v‖ ≤ C * ‖v‖ :=
  exists_pos_norm_bound (incOp G)

/-- Existence of a positive operator bound for `incAdjOp G`. -/
lemma exists_norm_incAdjOp_le {N n : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] :
    ∃ C > 0, ∀ z : DualSpace G n, ‖incAdjOp G z‖ ≤ C * ‖z‖ :=
  exists_pos_norm_bound (incAdjOp G)

/-- Existence of a positive operator bound for `incXAdjOp G`. -/
lemma exists_norm_incXAdjOp_le {N n : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] :
    ∃ C > 0, ∀ z : DualSpace G n, ‖incXAdjOp G z‖ ≤ C * ‖z‖ :=
  exists_pos_norm_bound (incXAdjOp G)

/-- Existence of a positive operator bound for `incGAdjOp G`. -/
lemma exists_norm_incGAdjOp_le {N n : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] :
    ∃ C > 0, ∀ z : DualSpace G n, ‖incGAdjOp G z‖ ≤ C * ‖z‖ :=
  exists_pos_norm_bound (incGAdjOp G)

/-- Existence of a positive operator bound for `admmOp G ρ`. -/
lemma exists_norm_admmOp_le {N n : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (ρ : ℝ) :
    ∃ C > 0, ∀ z : DualSpace G n, ‖admmOp G ρ z‖ ≤ C * ‖z‖ :=
  exists_pos_norm_bound (admmOp G ρ)

/-- Existence of a positive operator bound for `opF G ρ`. -/
lemma exists_norm_opF_le {N n : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (ρ : ℝ) :
    ∃ C > 0, ∀ w : admmOrthSub G n ρ, ‖opF G ρ w‖ ≤ C * ‖w‖ :=
  exists_pos_norm_bound (opF G ρ)

/-- Existence of a positive operator bound for `opFInv G ρ`. -/
lemma exists_norm_opFInv_le {N n : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (ρ : ℝ) :
    ∃ C > 0, ∀ w : admmOrthSub G n ρ, ‖opFInv G ρ w‖ ≤ C * ‖w‖ :=
  exists_pos_norm_bound (opFInv G ρ)

end
end
end Papers.arxiv_2309_14142
