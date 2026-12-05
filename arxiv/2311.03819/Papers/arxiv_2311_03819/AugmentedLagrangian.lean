module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pasquale Cascarano, Alessandro Benfenati,
   Ulugbek S. Kamilov, and Xiaojian Xu, "Constrained Regularization by Denoising with Automatic
   Parameter Selection", arXiv:2311.03819, https://arxiv.org/abs/2311.03819. Original paper
   copyright (c) 2023 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   definitions, statements, and proofs formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.GameTheory.VariationalInequality
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Topology.MetricSpace.Contracting
public import Papers.arxiv_2311_03819.RedFormulation

import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Constrained Regularization by Denoising: Augmented Lagrangian and ADMM Subproblems

Formalization of the Constrained RED (CRED) Augmented Lagrangian and the three primal ADMM
subproblems (`x`, `t`, `r`) from Section 2 (`method.tex`, lines 15–46 and 56–58) of Pasquale
Cascarano, Alessandro Benfenati, Ulugbek S. Kamilov, and Xiaojian Xu, *Constrained Regularization
by Denoising with Automatic Parameter Selection* (`arXiv:2311.03819`).

## Main declarations

* Augmented Lagrangian and saddle-point duality: `ConstrainedRED.credAugLag`,
  `ConstrainedRED.credPrimalDualAugLag`, `ConstrainedRED.credAugLag_eq_credPrimalDualAugLag_add`,
  `ConstrainedRED.isMin_credAugLag_iff_credPrimalDual`, `ConstrainedRED.IsCredAugLagSaddlePoint`,
  `ConstrainedRED.isCredAugLagSaddlePoint_iff_kkt`,
  `ConstrainedRED.isCredSplitMin_of_isCredAugLagSaddlePoint`,
  `ConstrainedRED.isCredMin_of_isCredAugLagSaddlePoint`,
  `ConstrainedRED.errata_credAugLag_unbounded_dual_of_beta_lt_one`,
  `ConstrainedRED.errata_credAugLag_not_saddle_at_kkt_fin2`.
* Closed-form `x`-subproblem: `ConstrainedRED.credXMatrix`,
  `ConstrainedRED.isHermitian_credXMatrix`, `ConstrainedRED.posDef_credXMatrix`,
  `ConstrainedRED.isUnit_credXMatrix`, `ConstrainedRED.credXMatrix_mul_nonsing_inv`,
  `ConstrainedRED.credHalfX`, `ConstrainedRED.credUpdateX`,
  `ConstrainedRED.credXMatrix_mul_credUpdateX`, `ConstrainedRED.credAugLag_x_quad_identity`,
  `ConstrainedRED.isMin_credAugLag_x_iff_eq_credUpdateX`.
* Fixed-point `t`-subproblem and Banach contraction: `ConstrainedRED.credFixedPointMap`,
  `ConstrainedRED.credFixedPointMap_eq_self_iff_grad_zero`,
  `ConstrainedRED.isMin_credAugLag_t_iff_fixedPt`,
  `ConstrainedRED.contractingWith_credFixedPointMap`,
  `ConstrainedRED.contractingWith_credFixedPointMap_of_one`, `ConstrainedRED.credExactUpdateT`,
  `ConstrainedRED.credExactUpdateT_isFixedPt`, `ConstrainedRED.credExactUpdateT_unique`,
  `ConstrainedRED.tendsto_iterate_credFixedPointMap`,
  `ConstrainedRED.isMin_credAugLag_t_of_credExactUpdateT`.
* Closed-ball projection and `r`-subproblem: `ConstrainedRED.ballProj`,
  `ConstrainedRED.ballProj_mem_discrepancyBall`, `ConstrainedRED.ballProj_of_mem`,
  `ConstrainedRED.ballProj_of_notMem`, `ConstrainedRED.ballProj_eq_self_iff`,
  `ConstrainedRED.ballProj_idem`, `ConstrainedRED.ballProj_zero`,
  `ConstrainedRED.ballProj_inner_le_zero`, `ConstrainedRED.eq_ballProj_iff_inner_le_zero`,
  `ConstrainedRED.ballProj_eq_hilbertProjection`, `ConstrainedRED.lipschitzWith_one_ballProj`,
  `ConstrainedRED.ballProj_add_eq_self_iff_normalCone`,
  `ConstrainedRED.isMinOn_sq_dist_iff_eq_ballProj`, `ConstrainedRED.credUpdateR`,
  `ConstrainedRED.credUpdateR_mem_discrepancyBall`,
  `ConstrainedRED.isMin_credAugLag_r_iff_eq_credUpdateR`.
* Joint non-vacuity witness on `Fin 2`: `ConstrainedRED.exists_credSubproblem_witness_fin2`.

## Source correspondence

Anchored to `method.tex` (lines 15–46, 56–58):

* `\label{eq:augmented_Lagrangian_constrained}` (lines 15–23): `credAugLag`,
  `credPrimalDualAugLag`, `credAugLag_eq_credPrimalDualAugLag_add`,
  `isMin_credAugLag_iff_credPrimalDual`, `IsCredAugLagSaddlePoint`,
  `isCredAugLagSaddlePoint_iff_kkt`, `isCredSplitMin_of_isCredAugLagSaddlePoint`,
  `isCredMin_of_isCredAugLagSaddlePoint`.
* `\label{al:redpen}`, Lines 3–4 and Remark (lines 32–36, 57): `credXMatrix`,
  `isHermitian_credXMatrix`, `posDef_credXMatrix`, `isUnit_credXMatrix`,
  `credXMatrix_mul_nonsing_inv`, `credHalfX`, `credUpdateX`, `credXMatrix_mul_credUpdateX`,
  `credAugLag_x_quad_identity`, `isMin_credAugLag_x_iff_eq_credUpdateX`.
* `\label{al:redpen}`, Line 5 and Remark (lines 40, 57): `credFixedPointMap`,
  `credFixedPointMap_eq_self_iff_grad_zero`, `isMin_credAugLag_t_iff_fixedPt`,
  `contractingWith_credFixedPointMap`, `contractingWith_credFixedPointMap_of_one`,
  `credExactUpdateT`, `credExactUpdateT_isFixedPt`, `credExactUpdateT_unique`,
  `tendsto_iterate_credFixedPointMap`, `isMin_credAugLag_t_of_credExactUpdateT`.
* `\label{al:redpen}`, Line 6 and Remark (lines 44, 57): `ballProj`,
  `ballProj_mem_discrepancyBall`, `ballProj_of_mem`, `ballProj_of_notMem`, `ballProj_eq_self_iff`,
  `ballProj_idem`, `ballProj_zero`, `ballProj_inner_le_zero`, `eq_ballProj_iff_inner_le_zero`,
  `ballProj_eq_hilbertProjection`, `lipschitzWith_one_ballProj`,
  `ballProj_add_eq_self_iff_normalCone`, `isMinOn_sq_dist_iff_eq_ballProj`, `credUpdateR`,
  `credUpdateR_mem_discrepancyBall`, `isMin_credAugLag_r_iff_eq_credUpdateR`.

## Formalization Notes

* `method.tex`, lines 16–22: the displayed
  Augmented Lagrangian subtracts $-\frac{1}{2}\lVert \lambda_r \rVert_2^2 - \frac{1}{2}\lVert
  \lambda_t \rVert_2^2$ rather than $-\frac{1}{2\beta_r}\lVert \lambda_r \rVert_2^2 -
  \frac{1}{2\beta_t}\lVert \lambda_t \rVert_2^2$. For fixed $(\lambda_t, \lambda_r)$ with
  $\beta_r, \beta_t > 0$, primal $(x, r, t)$-minimizers coincide with those of the primal-dual
  Augmented Lagrangian `credPrimalDualAugLag` (`credAugLag_eq_credPrimalDualAugLag_add`,
  `isMin_credAugLag_iff_credPrimalDual`). However, dual maximization in $(\lambda_t, \lambda_r)$
  is altered whenever $\beta_r \neq 1$ or $\beta_t \neq 1$: for $0 < \beta_r < 1$, `credAugLag`
  is unbounded above in $\lambda_r$ at every feasible point
  (`errata_credAugLag_unbounded_dual_of_beta_lt_one`), and for $\beta_r > 1$ an active
  primal-dual KKT saddle point fails dual maximization in `credAugLag`
  (`errata_credAugLag_not_saddle_at_kkt_fin2`). Saddle-point duality (`IsCredAugLagSaddlePoint`,
  `isCredAugLagSaddlePoint_iff_kkt`) is therefore formulated on `credPrimalDualAugLag`.
* `method.tex`, lines 40, 44, and 57 (formalization notes): the closed-ball projection in the
  `r`-subproblem requires feasibility `0 ≤ δ`; in the `t`-subproblem, equating fixed points with
  stationary points uses the RED gradient identity $\nabla \rho_{\mathrm{RED}}(t) = t - f(t)$
  and minimality uses convexity of $\rho_{\mathrm{RED}}$, while Banach contraction of the
  fixed-point iteration holds for a `K`-Lipschitz denoiser with `K < 1 + β_t` (in particular
  any `1`-Lipschitz denoiser with `0 < β_t`).
-/

@[expose] public section

noncomputable section

open Filter Set Topology
open PaperLib.Optimization.FirstOrder
open scoped ComplexOrder InnerProductSpace Matrix NNReal

namespace ConstrainedRED

private lemma inner_toEuclideanLin_transpose {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (u v : EuclideanSpace ℝ (Fin n)) :
    ⟪Matrix.toEuclideanLin Aᵀ u, v⟫_ℝ = ⟪u, Matrix.toEuclideanLin A v⟫_ℝ := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial,
    Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_left]

private lemma ereal_add_coe_le_add_coe_iff {a b : EReal} {c : ℝ} :
    a + (c : EReal) ≤ b + (c : EReal) ↔ a ≤ b := by
  induction a <;> induction b <;>
    simp [EReal.bot_add, ← EReal.coe_add, EReal.coe_le_coe_iff]

private lemma sq_norm_sub_add_smul {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {β : ℝ} (hβ : β ≠ 0) (u v : E) :
    (β / 2) * ‖u + (1 / β) • v‖ ^ 2 - (1 / 2) * ‖v‖ ^ 2 =
      ⟪v, u⟫_ℝ + (β / 2) * ‖u‖ ^ 2 + (1 / (2 * β) - 1 / 2) * ‖v‖ ^ 2 := by
  rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inner_smul_right,
    real_inner_comm u v]
  field_simp; ring

private lemma hasGradientAt_scaled_half_sq_sub {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (c : ℝ) (z t : E) :
    HasGradientAt (fun s : E ↦ (c / 2) * ‖z - s‖ ^ 2) (c • (t - z)) t := by
  have hsub : HasFDerivAt (fun s : E ↦ s - z) (ContinuousLinearMap.id ℝ E) t :=
    (ContinuousLinearMap.id ℝ E).hasFDerivAt.sub_const z
  have hcomp := ((hasFDerivAt_half_norm_sq (t - z)).comp t hsub).const_smul c
  have hclm : c • ((innerSL ℝ (t - z)).comp (ContinuousLinearMap.id ℝ E)) =
      innerSL ℝ (c • (t - z)) := by ext v; simp
  refine hasGradientAt_iff_hasFDerivAt_innerSL.mpr (hclm ▸ hcomp.congr_of_eventuallyEq ?_)
  exact Filter.Eventually.of_forall fun s ↦ by simp [norm_sub_rev, smul_eq_mul]; ring

private lemma isMinOn_univ_iff_hasGradientAt_zero_of_convexOn {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {φ : E → ℝ} (hconv : ConvexOn ℝ Set.univ φ)
    {g t : E} (hg : HasGradientAt φ g t) : (∀ s, φ t ≤ φ s) ↔ HasGradientAt φ 0 t := by
  constructor
  · intro hmin
    have hf0 := IsLocalMin.hasFDerivAt_eq_zero (Filter.Eventually.of_forall hmin)
      (hasGradientAt_iff_hasFDerivAt_innerSL.mp hg)
    have hg0 : g = 0 := innerSL_inj.mp (hf0.trans (map_zero (innerSL ℝ)).symm)
    simpa [hg0] using hg
  · intro h0 s; by_contra! hlt
    let d : ℝ := φ t - φ s
    let ε : ℝ := d / (2 * (‖s - t‖ + 1))
    have hbound := (hasGradientAt_iff_hasFDerivAt_innerSL.mp h0).isLittleO.bound
      (div_pos (sub_pos.mpr hlt) (by positivity) : 0 < ε)
    have htend : Tendsto (fun c : ℝ ↦ t + c • (s - t)) (𝓝[>] (0 : ℝ)) (𝓝 t) := by
      have h1 : Tendsto (fun c : ℝ ↦ t + c • (s - t)) (𝓝 (0 : ℝ))
          (𝓝 (t + (0 : ℝ) • (s - t))) :=
        tendsto_const_nhds.add (tendsto_id.smul_const (s - t))
      simpa using h1.mono_left nhdsWithin_le_nhds
    obtain ⟨c, ⟨hc0, hc1⟩, hcb⟩ :=
      (Filter.Eventually.and (Ioo_mem_nhdsGT zero_lt_one) (htend.eventually hbound)).exists
    have hcomb : t + c • (s - t) = (1 - c) • t + c • s := by
      rw [sub_smul, one_smul, smul_sub]; abel
    have hcv := hconv.2 (mem_univ t) (mem_univ s) (sub_nonneg.mpr hc1.le) hc0.le
      (sub_add_cancel 1 c)
    rw [← hcomb] at hcv
    simp only [map_zero, zero_apply, sub_zero, add_sub_cancel_left, Real.norm_eq_abs, norm_smul,
      Real.norm_of_nonneg hc0.le] at hcb
    have hε : ε * ‖s - t‖ ≤ d / 2 := by
      have hmul := mul_le_mul_of_nonneg_left (show ‖s - t‖ ≤ ‖s - t‖ + 1 by linarith)
        (by positivity : 0 ≤ ε)
      have heq : ε * (‖s - t‖ + 1) = d / 2 := by dsimp [ε]; field_simp
      linarith
    have h1 : φ t - φ (t + c • (s - t)) ≤ c * (ε * ‖s - t‖) := by linarith [(abs_le.mp hcb).1]
    have h2 : c * (ε * ‖s - t‖) ≤ c * (d / 2) := mul_le_mul_of_nonneg_left hε hc0.le
    have h3 : c * d ≤ φ t - φ (t + c • (s - t)) := by
      dsimp [d]; simp only [smul_eq_mul] at hcv; linarith
    nlinarith [show 0 < c * d from mul_pos hc0 (sub_pos.mpr hlt)]

/-! ### 1. Augmented Lagrangian, primal-dual equivalence, and KKT saddle points -/

section AugmentedLagrangian

variable {n : ℕ}

/-- Scaled Augmented Lagrangian for CRED (`\label{eq:augmented_Lagrangian_constrained}`,
`method.tex`, lines 16–22): `ρ_RED(t) + ι_{B_δ}(r) + (β_r / 2) ‖A x - b - r + (1 / β_r) • λ_r‖²
+ (β_t / 2) ‖x - t + (1 / β_t) • λ_t‖² - (1 / 2) ‖λ_r‖² - (1 / 2) ‖λ_t‖²`. -/
def credAugLag (A : Matrix (Fin n) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin n))
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (δ β_r β_t : ℝ)
    (x r t lamT lamR : EuclideanSpace ℝ (Fin n)) : EReal :=
  credSplitObj f δ t r + (((β_r / 2) * ‖Matrix.toEuclideanLin A x - b - r + (1 / β_r) • lamR‖ ^ 2 +
    (β_t / 2) * ‖x - t + (1 / β_t) • lamT‖ ^ 2 - (1 / 2) * ‖lamR‖ ^ 2 -
    (1 / 2) * ‖lamT‖ ^ 2 : ℝ) : EReal)

theorem credAugLag_def (A : Matrix (Fin n) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin n))
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (δ β_r β_t : ℝ)
    (x r t lamT lamR : EuclideanSpace ℝ (Fin n)) :
    credAugLag A b f δ β_r β_t x r t lamT lamR = credSplitObj f δ t r +
      (((β_r / 2) * ‖Matrix.toEuclideanLin A x - b - r + (1 / β_r) • lamR‖ ^ 2 +
        (β_t / 2) * ‖x - t + (1 / β_t) • lamT‖ ^ 2 - (1 / 2) * ‖lamR‖ ^ 2 -
        (1 / 2) * ‖lamT‖ ^ 2 : ℝ) : EReal) := rfl

@[simp] theorem credAugLag_ne_bot (A : Matrix (Fin n) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin n))
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (δ β_r β_t : ℝ)
    (x r t lamT lamR : EuclideanSpace ℝ (Fin n)) :
    credAugLag A b f δ β_r β_t x r t lamT lamR ≠ ⊥ :=
  EReal.add_ne_bot_iff.mpr ⟨credSplitObj_ne_bot f δ t r, EReal.coe_ne_bot _⟩

@[simp] theorem credAugLag_of_mem (A : Matrix (Fin n) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin n))
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) {δ : ℝ} (β_r β_t : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) {r : EuclideanSpace ℝ (Fin n)}
    (hr : r ∈ (discrepancyBall δ : Set (EuclideanSpace ℝ (Fin n))))
    (t lamT lamR : EuclideanSpace ℝ (Fin n)) :
    credAugLag A b f δ β_r β_t x r t lamT lamR = ((redFunctional f t +
      ((β_r / 2) * ‖Matrix.toEuclideanLin A x - b - r + (1 / β_r) • lamR‖ ^ 2 +
        (β_t / 2) * ‖x - t + (1 / β_t) • lamT‖ ^ 2 - (1 / 2) * ‖lamR‖ ^ 2 -
        (1 / 2) * ‖lamT‖ ^ 2) : ℝ) : EReal) := by
  rw [credAugLag_def, credSplitObj_of_mem f t hr, ← EReal.coe_add]

@[simp] theorem credAugLag_of_notMem (A : Matrix (Fin n) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin n))
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) {δ : ℝ} (β_r β_t : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) {r : EuclideanSpace ℝ (Fin n)}
    (hr : r ∉ (discrepancyBall δ : Set (EuclideanSpace ℝ (Fin n))))
    (t lamT lamR : EuclideanSpace ℝ (Fin n)) :
    credAugLag A b f δ β_r β_t x r t lamT lamR = ⊤ := by
  rw [credAugLag_def, credSplitObj_of_notMem f t hr, EReal.top_add_coe]

theorem credAugLag_ne_top_iff (A : Matrix (Fin n) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin n))
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) {δ : ℝ} (β_r β_t : ℝ)
    (x r t lamT lamR : EuclideanSpace ℝ (Fin n)) :
    credAugLag A b f δ β_r β_t x r t lamT lamR ≠ ⊤ ↔
      r ∈ (discrepancyBall δ : Set (EuclideanSpace ℝ (Fin n))) := by
  by_cases hr : r ∈ (discrepancyBall δ : Set (EuclideanSpace ℝ (Fin n)))
  · rw [credAugLag_of_mem A b f β_r β_t x hr]; exact ⟨fun _ ↦ hr, fun _ ↦ EReal.coe_ne_top _⟩
  · simp [hr]

/-- Standard primal-dual Augmented Lagrangian for CRED: `ρ_RED(t) + ι_{B_δ}(r) +
⟪λ_r, A x - b - r⟫ + (β_r / 2) ‖A x - b - r‖² + ⟪λ_t, x - t⟫ + (β_t / 2) ‖x - t‖²`. -/
def credPrimalDualAugLag (A : Matrix (Fin n) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin n))
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (δ β_r β_t : ℝ)
    (x r t lamT lamR : EuclideanSpace ℝ (Fin n)) : EReal :=
  credSplitObj f δ t r + ((⟪lamR, Matrix.toEuclideanLin A x - b - r⟫_ℝ +
    (β_r / 2) * ‖Matrix.toEuclideanLin A x - b - r‖ ^ 2 +
    ⟪lamT, x - t⟫_ℝ + (β_t / 2) * ‖x - t‖ ^ 2 : ℝ) : EReal)

theorem credPrimalDualAugLag_def (A : Matrix (Fin n) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin n))
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (δ β_r β_t : ℝ)
    (x r t lamT lamR : EuclideanSpace ℝ (Fin n)) :
    credPrimalDualAugLag A b f δ β_r β_t x r t lamT lamR = credSplitObj f δ t r +
      ((⟪lamR, Matrix.toEuclideanLin A x - b - r⟫_ℝ +
        (β_r / 2) * ‖Matrix.toEuclideanLin A x - b - r‖ ^ 2 +
        ⟪lamT, x - t⟫_ℝ + (β_t / 2) * ‖x - t‖ ^ 2 : ℝ) : EReal) := rfl

@[simp] theorem credPrimalDualAugLag_ne_bot (A : Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n)) (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (δ β_r β_t : ℝ) (x r t lamT lamR : EuclideanSpace ℝ (Fin n)) :
    credPrimalDualAugLag A b f δ β_r β_t x r t lamT lamR ≠ ⊥ :=
  EReal.add_ne_bot_iff.mpr ⟨credSplitObj_ne_bot f δ t r, EReal.coe_ne_bot _⟩

@[simp] theorem credPrimalDualAugLag_of_mem (A : Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n)) (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    {δ : ℝ} (β_r β_t : ℝ) (x : EuclideanSpace ℝ (Fin n)) {r : EuclideanSpace ℝ (Fin n)}
    (hr : r ∈ (discrepancyBall δ : Set (EuclideanSpace ℝ (Fin n))))
    (t lamT lamR : EuclideanSpace ℝ (Fin n)) :
    credPrimalDualAugLag A b f δ β_r β_t x r t lamT lamR = ((redFunctional f t +
      (⟪lamR, Matrix.toEuclideanLin A x - b - r⟫_ℝ +
        (β_r / 2) * ‖Matrix.toEuclideanLin A x - b - r‖ ^ 2 +
        ⟪lamT, x - t⟫_ℝ + (β_t / 2) * ‖x - t‖ ^ 2) : ℝ) : EReal) := by
  rw [credPrimalDualAugLag_def, credSplitObj_of_mem f t hr, ← EReal.coe_add]

@[simp] theorem credPrimalDualAugLag_of_notMem (A : Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n)) (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    {δ : ℝ} (β_r β_t : ℝ) (x : EuclideanSpace ℝ (Fin n)) {r : EuclideanSpace ℝ (Fin n)}
    (hr : r ∉ (discrepancyBall δ : Set (EuclideanSpace ℝ (Fin n))))
    (t lamT lamR : EuclideanSpace ℝ (Fin n)) :
    credPrimalDualAugLag A b f δ β_r β_t x r t lamT lamR = ⊤ := by
  rw [credPrimalDualAugLag_def, credSplitObj_of_notMem f t hr, EReal.top_add_coe]

theorem credPrimalDualAugLag_ne_top_iff (A : Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n)) (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    {δ : ℝ} (β_r β_t : ℝ) (x r t lamT lamR : EuclideanSpace ℝ (Fin n)) :
    credPrimalDualAugLag A b f δ β_r β_t x r t lamT lamR ≠ ⊤ ↔
      r ∈ (discrepancyBall δ : Set (EuclideanSpace ℝ (Fin n))) := by
  by_cases hr : r ∈ (discrepancyBall δ : Set (EuclideanSpace ℝ (Fin n)))
  · rw [credPrimalDualAugLag_of_mem A b f β_r β_t x hr]
    exact ⟨fun _ ↦ hr, fun _ ↦ EReal.coe_ne_top _⟩
  · simp [hr]

/-- **Completion-of-squares identity** relating `credAugLag` (`method.tex`, lines 16–22) and
`credPrimalDualAugLag` whenever `β_r ≠ 0` and `β_t ≠ 0`. -/
theorem credAugLag_eq_credPrimalDualAugLag_add (A : Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n)) (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (δ : ℝ) {β_r β_t : ℝ} (hβr : β_r ≠ 0) (hβt : β_t ≠ 0)
    (x r t lamT lamR : EuclideanSpace ℝ (Fin n)) :
    credAugLag A b f δ β_r β_t x r t lamT lamR =
      credPrimalDualAugLag A b f δ β_r β_t x r t lamT lamR +
        (((1 / (2 * β_r) - 1 / 2) * ‖lamR‖ ^ 2 +
          (1 / (2 * β_t) - 1 / 2) * ‖lamT‖ ^ 2 : ℝ) : EReal) := by
  by_cases hr : r ∈ (discrepancyBall δ : Set (EuclideanSpace ℝ (Fin n)))
  · rw [credAugLag_of_mem A b f β_r β_t x hr, credPrimalDualAugLag_of_mem A b f β_r β_t x hr,
      ← EReal.coe_add, EReal.coe_eq_coe_iff]
    have h1 := sq_norm_sub_add_smul hβr (Matrix.toEuclideanLin A x - b - r) lamR
    have h2 := sq_norm_sub_add_smul hβt (x - t) lamT
    linarith
  · rw [credAugLag_of_notMem A b f β_r β_t x hr,
      credPrimalDualAugLag_of_notMem A b f β_r β_t x hr, EReal.top_add_coe]

/-- For fixed multipliers `lamT, lamR` and nonzero penalties `β_r, β_t`, primal minimizers
`(xStar, rStar, tStar)` of `credAugLag` and `credPrimalDualAugLag` coincide. -/
theorem isMin_credAugLag_iff_credPrimalDual (A : Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n)) (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (δ : ℝ) {β_r β_t : ℝ} (hβr : β_r ≠ 0) (hβt : β_t ≠ 0)
    (xStar rStar tStar lamT lamR : EuclideanSpace ℝ (Fin n)) :
    (∀ x r t, credAugLag A b f δ β_r β_t xStar rStar tStar lamT lamR ≤
        credAugLag A b f δ β_r β_t x r t lamT lamR) ↔
      (∀ x r t, credPrimalDualAugLag A b f δ β_r β_t xStar rStar tStar lamT lamR ≤
        credPrimalDualAugLag A b f δ β_r β_t x r t lamT lamR) := by
  refine forall₃_congr fun x r t ↦ ?_
  rw [credAugLag_eq_credPrimalDualAugLag_add A b f δ hβr hβt xStar rStar tStar lamT lamR,
    credAugLag_eq_credPrimalDualAugLag_add A b f δ hβr hβt x r t lamT lamR]
  exact ereal_add_coe_le_add_coe_iff

/-- Primal-dual saddle-point predicate for `credPrimalDualAugLag`: `(xStar, rStar, tStar)` lies in
the effective domain (`rStar ∈ discrepancyBall δ`), `(lamTStar, lamRStar)` maximizes the dual
function, and `(xStar, rStar, tStar)` minimizes the primal objective at `(lamTStar, lamRStar)`. -/
def IsCredAugLagSaddlePoint (A : Matrix (Fin n) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin n))
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (δ β_r β_t : ℝ)
    (xStar rStar tStar lamTStar lamRStar : EuclideanSpace ℝ (Fin n)) : Prop :=
  credPrimalDualAugLag A b f δ β_r β_t xStar rStar tStar lamTStar lamRStar ≠ ⊤ ∧
  (∀ lamT lamR, credPrimalDualAugLag A b f δ β_r β_t xStar rStar tStar lamT lamR ≤
    credPrimalDualAugLag A b f δ β_r β_t xStar rStar tStar lamTStar lamRStar) ∧
  (∀ x r t, credPrimalDualAugLag A b f δ β_r β_t xStar rStar tStar lamTStar lamRStar ≤
    credPrimalDualAugLag A b f δ β_r β_t x r t lamTStar lamRStar)

theorem isCredAugLagSaddlePoint_def (A : Matrix (Fin n) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin n))
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (δ β_r β_t : ℝ)
    (xStar rStar tStar lamTStar lamRStar : EuclideanSpace ℝ (Fin n)) :
    IsCredAugLagSaddlePoint A b f δ β_r β_t xStar rStar tStar lamTStar lamRStar =
      (credPrimalDualAugLag A b f δ β_r β_t xStar rStar tStar lamTStar lamRStar ≠ ⊤ ∧
      (∀ lamT lamR, credPrimalDualAugLag A b f δ β_r β_t xStar rStar tStar lamT lamR ≤
        credPrimalDualAugLag A b f δ β_r β_t xStar rStar tStar lamTStar lamRStar) ∧
      (∀ x r t, credPrimalDualAugLag A b f δ β_r β_t xStar rStar tStar lamTStar lamRStar ≤
        credPrimalDualAugLag A b f δ β_r β_t x r t lamTStar lamRStar)) := rfl

@[simp, grind =] theorem isCredAugLagSaddlePoint_iff (A : Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n)) (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (δ β_r β_t : ℝ) (xStar rStar tStar lamTStar lamRStar : EuclideanSpace ℝ (Fin n)) :
    IsCredAugLagSaddlePoint A b f δ β_r β_t xStar rStar tStar lamTStar lamRStar ↔
      credPrimalDualAugLag A b f δ β_r β_t xStar rStar tStar lamTStar lamRStar ≠ ⊤ ∧
      (∀ lamT lamR, credPrimalDualAugLag A b f δ β_r β_t xStar rStar tStar lamT lamR ≤
        credPrimalDualAugLag A b f δ β_r β_t xStar rStar tStar lamTStar lamRStar) ∧
      (∀ x r t, credPrimalDualAugLag A b f δ β_r β_t xStar rStar tStar lamTStar lamRStar ≤
        credPrimalDualAugLag A b f δ β_r β_t x r t lamTStar lamRStar) := Iff.rfl

private lemma saddle_dual_eq_constraints {A : Matrix (Fin n) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin n)} {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {δ β_r β_t : ℝ} {xStar rStar tStar lamTStar lamRStar : EuclideanSpace ℝ (Fin n)}
    (hfin : credPrimalDualAugLag A b f δ β_r β_t xStar rStar tStar lamTStar lamRStar ≠ ⊤)
    (hdual : ∀ lamT lamR,
      credPrimalDualAugLag A b f δ β_r β_t xStar rStar tStar lamT lamR ≤
        credPrimalDualAugLag A b f δ β_r β_t xStar rStar tStar lamTStar lamRStar) :
    rStar = Matrix.toEuclideanLin A xStar - b ∧ xStar = tStar := by
  have hr_mem := (credPrimalDualAugLag_ne_top_iff A b f β_r β_t xStar rStar tStar lamTStar
    lamRStar).mp hfin
  have hd : ∀ lamT lamR,
      ⟪lamR, Matrix.toEuclideanLin A xStar - b - rStar⟫_ℝ + ⟪lamT, xStar - tStar⟫_ℝ ≤
        ⟪lamRStar, Matrix.toEuclideanLin A xStar - b - rStar⟫_ℝ +
          ⟪lamTStar, xStar - tStar⟫_ℝ := fun lamT lamR ↦ by
    have hle := hdual lamT lamR
    rw [credPrimalDualAugLag_of_mem A b f β_r β_t xStar hr_mem,
      credPrimalDualAugLag_of_mem A b f β_r β_t xStar hr_mem, EReal.coe_le_coe_iff] at hle
    linarith
  have hdr := hd lamTStar (lamRStar + (Matrix.toEuclideanLin A xStar - b - rStar))
  rw [inner_add_left, real_inner_self_eq_norm_sq] at hdr
  have hdt := hd (lamTStar + (xStar - tStar)) lamRStar
  rw [inner_add_left, real_inner_self_eq_norm_sq] at hdt
  exact ⟨(sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
    (le_antisymm (by linarith) (sq_nonneg _))))).symm,
    sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _))))⟩

private lemma quadratic_ray_le_zero {a b : ℝ} (h : ∀ s : ℝ, 0 < s → s ≤ 1 → a * s ≤ b * s ^ 2) :
    a ≤ 0 := by
  by_contra! ha
  let s : ℝ := min 1 (a / (2 * (|b| + 1)))
  have hs_pos : 0 < s := lt_min zero_lt_one (div_pos ha (by positivity))
  have ha_le : a ≤ b * s :=
    le_of_mul_le_mul_right (by simpa [sq, mul_assoc] using h s hs_pos (min_le_left _ _)) hs_pos
  have hbs_le : b * s ≤ |b| * s := mul_le_mul_of_nonneg_right (le_abs_self b) hs_pos.le
  have hs_mul : s * (2 * (|b| + 1)) ≤ a :=
    (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (|b| + 1))).mp (min_le_right _ _)
  nlinarith

private lemma quadratic_ray_nonneg_to_linear {a b : ℝ}
    (h : ∀ s : ℝ, 0 < s → s ≤ 1 → 0 ≤ a * s + b * s ^ 2) : 0 ≤ a := by
  have hneg : -a ≤ 0 := quadratic_ray_le_zero (a := -a) (b := b) fun s hs0 hs1 ↦ by
    linarith [h s hs0 hs1]
  linarith

/-- **KKT characterization of CRED Augmented Lagrangian saddle points**: for nonnegative
penalties `0 ≤ β_r, 0 ≤ β_t` and convex `redFunctional f`, `(xStar, rStar, tStar, lamTStar,
lamRStar)` is a saddle point of `credPrimalDualAugLag` if and only if it satisfies primal
feasibility, dual stationarity `Aᵀ lamRStar + lamTStar = 0`, subgradient optimality for
`redFunctional f` at `tStar`, and the normal-cone condition on `discrepancyBall δ` at `rStar`. -/
theorem isCredAugLagSaddlePoint_iff_kkt (A : Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n)) {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {δ β_r β_t : ℝ} (hβr : 0 ≤ β_r) (hβt : 0 ≤ β_t)
    (hconv : ConvexOn ℝ Set.univ (redFunctional f))
    (xStar rStar tStar lamTStar lamRStar : EuclideanSpace ℝ (Fin n)) :
    IsCredAugLagSaddlePoint A b f δ β_r β_t xStar rStar tStar lamTStar lamRStar ↔
      rStar = Matrix.toEuclideanLin A xStar - b ∧
      rStar ∈ (discrepancyBall δ : Set (EuclideanSpace ℝ (Fin n))) ∧ xStar = tStar ∧
      Matrix.toEuclideanLin Aᵀ lamRStar + lamTStar = 0 ∧
      (∀ t, redFunctional f tStar + ⟪lamTStar, t - tStar⟫_ℝ ≤ redFunctional f t) ∧
      (∀ y ∈ (discrepancyBall δ : Set (EuclideanSpace ℝ (Fin n))),
        ⟪lamRStar, y - rStar⟫_ℝ ≤ 0) := by
  constructor
  · rintro ⟨hfin, hdual, hprim⟩
    have hr_mem := (credPrimalDualAugLag_ne_top_iff A b f β_r β_t xStar rStar tStar lamTStar
      lamRStar).mp hfin
    obtain ⟨hr_eq, ht_eq⟩ := saddle_dual_eq_constraints hfin hdual
    have hx_res0 : Matrix.toEuclideanLin A xStar - b - rStar = 0 := by rw [hr_eq, sub_self]
    have hx_diff0 : xStar - tStar = 0 := by rw [ht_eq, sub_self]
    have h0 : ∀ x r t, r ∈ (discrepancyBall δ : Set (EuclideanSpace ℝ (Fin n))) →
        redFunctional f tStar ≤ redFunctional f t +
          ⟪lamRStar, Matrix.toEuclideanLin A x - b - r⟫_ℝ +
          (β_r / 2) * ‖Matrix.toEuclideanLin A x - b - r‖ ^ 2 +
          ⟪lamTStar, x - t⟫_ℝ + (β_t / 2) * ‖x - t‖ ^ 2 := fun x r t hr ↦ by
      have hle := hprim x r t
      rw [credPrimalDualAugLag_of_mem A b f β_r β_t xStar hr_mem,
        credPrimalDualAugLag_of_mem A b f β_r β_t x hr, EReal.coe_le_coe_iff, hx_res0,
        hx_diff0] at hle
      simp only [inner_zero_right, norm_zero, zero_pow two_ne_zero, mul_zero, add_zero] at hle
      linarith
    have hstat_u : ∀ u : EuclideanSpace ℝ (Fin n),
        0 ≤ ⟪Matrix.toEuclideanLin Aᵀ lamRStar + lamTStar, u⟫_ℝ := fun u ↦ by
      refine quadratic_ray_nonneg_to_linear
        (b := (β_r / 2) * ‖Matrix.toEuclideanLin A u‖ ^ 2 + (β_t / 2) * ‖u‖ ^ 2) fun s _ _ ↦ ?_
      have hxu := h0 (xStar + s • u) rStar tStar hr_mem
      have hres : Matrix.toEuclideanLin A (xStar + s • u) - b - rStar =
          s • Matrix.toEuclideanLin A u := by rw [map_add, map_smul, hr_eq]; abel
      have hdiff : (xStar + s • u) - tStar = s • u := by rw [ht_eq]; abel
      rw [hres, hdiff, inner_smul_right, inner_smul_right, norm_smul, norm_smul, Real.norm_eq_abs,
        mul_pow, mul_pow, sq_abs, ← inner_toEuclideanLin_transpose] at hxu
      rw [inner_add_left]; linarith
    have hstat : Matrix.toEuclideanLin Aᵀ lamRStar + lamTStar = 0 := by
      have hneg := hstat_u (-(Matrix.toEuclideanLin Aᵀ lamRStar + lamTStar))
      rw [inner_neg_right, real_inner_self_eq_norm_sq] at hneg
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _)))
    have hsubg : ∀ t, redFunctional f tStar + ⟪lamTStar, t - tStar⟫_ℝ ≤ redFunctional f t := by
      intro t
      suffices redFunctional f tStar + ⟪lamTStar, t - tStar⟫_ℝ - redFunctional f t ≤ 0 by linarith
      refine quadratic_ray_le_zero (b := (β_t / 2) * ‖t - tStar‖ ^ 2) fun s hs0 hs1 ↦ ?_
      have hts := h0 xStar rStar ((1 - s) • tStar + s • t) hr_mem
      have hdiff : xStar - ((1 - s) • tStar + s • t) = -(s • (t - tStar)) := by
        rw [ht_eq, sub_smul, one_smul, smul_sub]; abel
      have hc := hconv.2 (mem_univ tStar) (mem_univ t) (sub_nonneg.mpr hs1) hs0.le
        (sub_add_cancel 1 s)
      rw [hx_res0, hdiff, inner_zero_right, norm_zero, zero_pow two_ne_zero, mul_zero, add_zero,
        inner_neg_right, inner_smul_right, norm_neg, norm_smul, Real.norm_eq_abs, mul_pow,
        sq_abs] at hts
      simp only [smul_eq_mul] at hc; linarith
    have hcone : ∀ y ∈ (discrepancyBall δ : Set (EuclideanSpace ℝ (Fin n))),
        ⟪lamRStar, y - rStar⟫_ℝ ≤ 0 := fun y hy ↦ by
      refine quadratic_ray_le_zero (b := (β_r / 2) * ‖y - rStar‖ ^ 2) fun s hs0 hs1 ↦ ?_
      have hys := h0 xStar ((1 - s) • rStar + s • y) tStar
        ((convex_discrepancyBall δ) hr_mem hy (sub_nonneg.mpr hs1) hs0.le (sub_add_cancel 1 s))
      have hres : Matrix.toEuclideanLin A xStar - b - ((1 - s) • rStar + s • y) =
          -(s • (y - rStar)) := by rw [← hr_eq, sub_smul, one_smul, smul_sub]; abel
      rw [hres, hx_diff0, inner_zero_right, norm_zero, zero_pow two_ne_zero, mul_zero, add_zero,
        add_zero, inner_neg_right, inner_smul_right, norm_neg, norm_smul, Real.norm_eq_abs,
        mul_pow, sq_abs] at hys
      linarith
    exact ⟨hr_eq, hr_mem, ht_eq, hstat, hsubg, hcone⟩
  · rintro ⟨hr_eq, hr_mem, ht_eq, hstat, hsubg, hcone⟩
    have hfin := (credPrimalDualAugLag_ne_top_iff A b f β_r β_t xStar rStar tStar lamTStar
      lamRStar).mpr hr_mem
    have hx_res0 : Matrix.toEuclideanLin A xStar - b - rStar = 0 := by rw [hr_eq, sub_self]
    have hx_diff0 : xStar - tStar = 0 := by rw [ht_eq, sub_self]
    refine ⟨hfin, fun lamT lamR ↦ ?_, fun x r t ↦ ?_⟩
    · rw [credPrimalDualAugLag_of_mem A b f β_r β_t xStar hr_mem,
        credPrimalDualAugLag_of_mem A b f β_r β_t xStar hr_mem, EReal.coe_le_coe_iff,
        hx_res0, hx_diff0]; simp
    · by_cases hr : r ∈ (discrepancyBall δ : Set (EuclideanSpace ℝ (Fin n)))
      · rw [credPrimalDualAugLag_of_mem A b f β_r β_t xStar hr_mem,
          credPrimalDualAugLag_of_mem A b f β_r β_t x hr, EReal.coe_le_coe_iff,
          hx_res0, hx_diff0]
        have hlin : ⟪lamRStar, Matrix.toEuclideanLin A x - b - r⟫_ℝ + ⟪lamTStar, x - t⟫_ℝ =
            ⟪Matrix.toEuclideanLin Aᵀ lamRStar + lamTStar, x - xStar⟫_ℝ -
              ⟪lamRStar, r - rStar⟫_ℝ - ⟪lamTStar, t - tStar⟫_ℝ := by
          rw [show Matrix.toEuclideanLin A x - b - r =
              Matrix.toEuclideanLin A (x - xStar) - (r - rStar) by rw [map_sub, hr_eq]; abel,
            show x - t = (x - xStar) - (t - tStar) by rw [ht_eq]; abel,
            inner_sub_right, ← inner_toEuclideanLin_transpose]
          simp only [inner_sub_right, inner_add_left]; ring
        have hqr : 0 ≤ (β_r / 2) * ‖Matrix.toEuclideanLin A x - b - r‖ ^ 2 := by positivity
        have hqt : 0 ≤ (β_t / 2) * ‖x - t‖ ^ 2 := by positivity
        have ht_in := hsubg t; have hr_in := hcone r hr
        rw [hstat, inner_zero_left, zero_sub] at hlin
        simp only [inner_zero_right, norm_zero, zero_pow two_ne_zero, mul_zero]; linarith
      · rw [credPrimalDualAugLag_of_notMem A b f β_r β_t x hr]; exact le_top

/-- Any saddle point of `credPrimalDualAugLag` yields a minimizer `IsCredSplitMin` of the
variable-splitting CRED formulation. -/
theorem isCredSplitMin_of_isCredAugLagSaddlePoint (A : Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n)) (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    {δ β_r β_t : ℝ} {xStar rStar tStar lamTStar lamRStar : EuclideanSpace ℝ (Fin n)}
    (hsaddle : IsCredAugLagSaddlePoint A b f δ β_r β_t xStar rStar tStar lamTStar lamRStar) :
    IsCredSplitMin A b f δ xStar tStar rStar := by
  rcases hsaddle with ⟨hfin, hdual, hprim⟩
  obtain ⟨hr_eq, ht_eq⟩ := saddle_dual_eq_constraints hfin hdual
  have hr_mem := (credPrimalDualAugLag_ne_top_iff A b f β_r β_t xStar rStar tStar lamTStar
    lamRStar).mp hfin
  refine (isCredSplitMin_iff A b f δ xStar tStar rStar).mpr
    ⟨hr_eq, ht_eq, (credSplitObj_ne_top_iff f).mpr hr_mem, fun x t r hrx hxt ↦ ?_⟩
  have hle := hprim x r t
  have hlhs : credPrimalDualAugLag A b f δ β_r β_t xStar rStar tStar lamTStar lamRStar =
      credSplitObj f δ tStar rStar := by rw [credPrimalDualAugLag_def, hr_eq, ht_eq]; simp
  have hrhs : credPrimalDualAugLag A b f δ β_r β_t x r t lamTStar lamRStar =
      credSplitObj f δ t r := by rw [credPrimalDualAugLag_def, hrx, hxt]; simp
  rwa [hlhs, hrhs] at hle

/-- Any saddle point of `credPrimalDualAugLag` yields a constrained CRED minimizer `IsCredMin`
(`method.tex`, line 6). -/
theorem isCredMin_of_isCredAugLagSaddlePoint (A : Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n)) (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    {δ β_r β_t : ℝ} {xStar rStar tStar lamTStar lamRStar : EuclideanSpace ℝ (Fin n)}
    (hsaddle : IsCredAugLagSaddlePoint A b f δ β_r β_t xStar rStar tStar lamTStar lamRStar) :
    IsCredMin A b f δ xStar :=
  ((isCredSplitMin_iff_isCredMin A b f δ xStar tStar rStar).mp
    (isCredSplitMin_of_isCredAugLagSaddlePoint A b f hsaddle)).2.2

/-- **Eq. (6) dual-term discrepancy for `0 < β_r < 1`**: when `0 < β_r < 1` and
`[Nonempty (Fin n)]`, the `- (1 / 2) * ‖lamR‖ ^ 2` subtraction in `credAugLag` (`method.tex`,
line 20) leaves a strictly positive quadratic term `(1 / (2 * β_r) - 1 / 2) * ‖lamR‖ ^ 2`, so
`lamR ↦ credAugLag ... lamR` is unbounded above at every primal-feasible tuple. -/
theorem errata_credAugLag_unbounded_dual_of_beta_lt_one [Nonempty (Fin n)]
    (A : Matrix (Fin n) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin n))
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) {δ β_r β_t : ℝ}
    (hβr_pos : 0 < β_r) (hβr_lt : β_r < 1) (x r t lamT lamR : EuclideanSpace ℝ (Fin n))
    (hr : r ∈ (discrepancyBall δ : Set (EuclideanSpace ℝ (Fin n)))) :
    ∃ lamR' : EuclideanSpace ℝ (Fin n),
      credAugLag A b f δ β_r β_t x r t lamT lamR <
        credAugLag A b f δ β_r β_t x r t lamT lamR' := by
  obtain ⟨i₀⟩ := ‹Nonempty (Fin n)›
  let u := Matrix.toEuclideanLin A x - b - r
  let e : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i₀ (1 : ℝ)
  have he : ‖e‖ = 1 := by simp [e, PiLp.norm_single]
  let c : ℝ := 1 / (2 * β_r) - 1 / 2
  have hc_pos : 0 < c := by
    rw [show c = (1 - β_r) / (2 * β_r) by dsimp [c]; field_simp]
    exact div_pos (sub_pos.mpr hβr_lt) (by positivity)
  let cur : ℝ := (β_r / 2) * ‖u + (1 / β_r) • lamR‖ ^ 2 - (1 / 2) * ‖lamR‖ ^ 2
  let s : ℝ := (|cur| + ‖u‖ + 2) / c + 1
  have hs_pos : 0 < s := by positivity
  let lamR' : EuclideanSpace ℝ (Fin n) := s • e
  have hnorm_lamR' : ‖lamR'‖ = s := by
    rw [norm_smul, Real.norm_of_nonneg hs_pos.le, he, mul_one]
  refine ⟨lamR', ?_⟩
  rw [credAugLag_of_mem A b f β_r β_t x hr, credAugLag_of_mem A b f β_r β_t x hr,
    EReal.coe_lt_coe_iff]
  have hnew := sq_norm_sub_add_smul hβr_pos.ne' u lamR'
  have hcs : -(‖u‖ * s) ≤ ⟪lamR', u⟫_ℝ := by
    have h1 := neg_le_of_abs_le (abs_real_inner_le_norm lamR' u)
    rwa [hnorm_lamR', mul_comm s ‖u‖] at h1
  have hcs_eq : c * s = |cur| + ‖u‖ + 2 + c := by dsimp [s]; field_simp
  have hge1 : 1 ≤ s := by
    have hdiv : 0 ≤ (|cur| + ‖u‖ + 2) / c := by positivity
    linarith
  have hquad : |cur| + 2 ≤ c * s ^ 2 - ‖u‖ * s := by
    have h1 : |cur| + 2 ≤ c * s - ‖u‖ := by linarith
    have h2 : (|cur| + 2) * 1 ≤ (|cur| + 2) * s := mul_le_mul_of_nonneg_left hge1 (by positivity)
    have h3 : (|cur| + 2) * s ≤ (c * s - ‖u‖) * s := mul_le_mul_of_nonneg_right h1 hs_pos.le
    linarith [show (c * s - ‖u‖) * s = c * s ^ 2 - ‖u‖ * s by ring]
  have hrew : (β_r / 2) * ‖u + (1 / β_r) • lamR'‖ ^ 2 - (1 / 2) * ‖lamR'‖ ^ 2 =
      ⟪lamR', u⟫_ℝ + (β_r / 2) * ‖u‖ ^ 2 + c * s ^ 2 := by rw [hnew, hnorm_lamR']
  have hu_sq : 0 ≤ (β_r / 2) * ‖u‖ ^ 2 := by positivity
  have hcur_le : cur ≤ |cur| := le_abs_self cur
  dsimp only [cur] at hcur_le; linarith

end AugmentedLagrangian

/-! ### 2. Closed-form `x`-subproblem -/

section XSubproblem

variable {n : ℕ}

/-- Linear-system matrix `(β_r / β_t) • (Aᵀ * A) + 1` in Algorithm 1, Line 4 (`method.tex`, line
36). -/
def credXMatrix (A : Matrix (Fin n) (Fin n) ℝ) (β_r β_t : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (β_r / β_t) • (Aᵀ * A) + 1

theorem credXMatrix_def (A : Matrix (Fin n) (Fin n) ℝ) (β_r β_t : ℝ) :
    credXMatrix A β_r β_t = (β_r / β_t) • (Aᵀ * A) + 1 := rfl

/-- `credXMatrix A β_r β_t` is Hermitian (symmetric over `ℝ`). -/
theorem isHermitian_credXMatrix (A : Matrix (Fin n) (Fin n) ℝ) (β_r β_t : ℝ) :
    (credXMatrix A β_r β_t).IsHermitian := by
  rw [credXMatrix_def]
  have hsm : ((β_r / β_t) • (Aᵀ * A)).IsHermitian := by simp [Matrix.IsHermitian]
  exact hsm.add Matrix.isHermitian_one

/-- For `0 ≤ β_r` and `0 < β_t`, `credXMatrix A β_r β_t` is positive definite. -/
theorem posDef_credXMatrix (A : Matrix (Fin n) (Fin n) ℝ) {β_r β_t : ℝ}
    (hβr : 0 ≤ β_r) (hβt : 0 < β_t) : (credXMatrix A β_r β_t).PosDef := by
  rw [credXMatrix_def]
  have hpsd : (Aᵀ * A).PosSemidef := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact Matrix.posSemidef_conjTranspose_mul_self A
  exact Matrix.PosDef.posSemidef_add (hpsd.smul (div_nonneg hβr hβt.le)) Matrix.PosDef.one

/-- For `0 ≤ β_r` and `0 < β_t`, `credXMatrix A β_r β_t` is invertible (`IsUnit`). -/
theorem isUnit_credXMatrix (A : Matrix (Fin n) (Fin n) ℝ) {β_r β_t : ℝ}
    (hβr : 0 ≤ β_r) (hβt : 0 < β_t) : IsUnit (credXMatrix A β_r β_t) :=
  (posDef_credXMatrix A hβr hβt).isUnit

/-- Right-inverse identity `credXMatrix * (credXMatrix)⁻¹ = 1` for `0 ≤ β_r, 0 < β_t`. -/
theorem credXMatrix_mul_nonsing_inv (A : Matrix (Fin n) (Fin n) ℝ) {β_r β_t : ℝ}
    (hβr : 0 ≤ β_r) (hβt : 0 < β_t) :
    credXMatrix A β_r β_t * (credXMatrix A β_r β_t)⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (posDef_credXMatrix A hβr hβt).det_pos.ne')

/-- Intermediate vector `x^{k+1/2}` in Algorithm 1, Line 3 (`method.tex`, line 32). -/
def credHalfX (A : Matrix (Fin n) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin n)) (β_r β_t : ℝ)
    (r t lamT lamR : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  (β_r / β_t) • Matrix.toEuclideanLin Aᵀ (b + r - (1 / β_r) • lamR) + (t - (1 / β_t) • lamT)

theorem credHalfX_def (A : Matrix (Fin n) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin n))
    (β_r β_t : ℝ) (r t lamT lamR : EuclideanSpace ℝ (Fin n)) :
    credHalfX A b β_r β_t r t lamT lamR = (β_r / β_t) •
      Matrix.toEuclideanLin Aᵀ (b + r - (1 / β_r) • lamR) + (t - (1 / β_t) • lamT) := rfl

/-- Closed-form `x`-subproblem update `x^{k+1}` in Algorithm 1, Line 4 (`method.tex`, line 36). -/
def credUpdateX (A : Matrix (Fin n) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin n)) (β_r β_t : ℝ)
    (r t lamT lamR : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  Matrix.toEuclideanLin (credXMatrix A β_r β_t)⁻¹ (credHalfX A b β_r β_t r t lamT lamR)

theorem credUpdateX_def (A : Matrix (Fin n) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin n))
    (β_r β_t : ℝ) (r t lamT lamR : EuclideanSpace ℝ (Fin n)) :
    credUpdateX A b β_r β_t r t lamT lamR =
      Matrix.toEuclideanLin (credXMatrix A β_r β_t)⁻¹
        (credHalfX A b β_r β_t r t lamT lamR) := rfl

/-- `credUpdateX` solves the normal linear system `credXMatrix * x = credHalfX` for
`0 ≤ β_r, 0 < β_t`. -/
theorem credXMatrix_mul_credUpdateX (A : Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n)) {β_r β_t : ℝ} (hβr : 0 ≤ β_r) (hβt : 0 < β_t)
    (r t lamT lamR : EuclideanSpace ℝ (Fin n)) :
    Matrix.toEuclideanLin (credXMatrix A β_r β_t) (credUpdateX A b β_r β_t r t lamT lamR) =
      credHalfX A b β_r β_t r t lamT lamR := by
  rw [credUpdateX_def, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same,
    credXMatrix_mul_nonsing_inv A hβr hβt, Matrix.toLpLin_one, LinearMap.id_apply]

/-- Exact quadratic completion identity for the `x`-subproblem of `credAugLag`: for `0 ≤ β_r` and
`0 < β_t`, `credAugLag ... x = credAugLag ... xStar + (β_r / 2) ‖A (x - xStar)‖² +
(β_t / 2) ‖x - xStar‖²`, where `xStar = credUpdateX A b β_r β_t r t lamT lamR`. -/
theorem credAugLag_x_quad_identity (A : Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n)) (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (δ : ℝ) {β_r β_t : ℝ} (hβr : 0 ≤ β_r) (hβt : 0 < β_t)
    (x r t lamT lamR : EuclideanSpace ℝ (Fin n)) :
    credAugLag A b f δ β_r β_t x r t lamT lamR =
      credAugLag A b f δ β_r β_t (credUpdateX A b β_r β_t r t lamT lamR) r t lamT lamR +
        (((β_r / 2) *
            ‖Matrix.toEuclideanLin A (x - credUpdateX A b β_r β_t r t lamT lamR)‖ ^ 2 +
          (β_t / 2) *
            ‖x - credUpdateX A b β_r β_t r t lamT lamR‖ ^ 2 : ℝ) : EReal) := by
  by_cases hr : r ∈ (discrepancyBall δ : Set (EuclideanSpace ℝ (Fin n)))
  · let xStar := credUpdateX A b β_r β_t r t lamT lamR
    let wr := Matrix.toEuclideanLin A xStar - b - r + (1 / β_r) • lamR
    let wt := xStar - t + (1 / β_t) • lamT
    have hsplit_r : Matrix.toEuclideanLin A x - b - r + (1 / β_r) • lamR =
        Matrix.toEuclideanLin A (x - xStar) + wr := by rw [map_sub]; dsimp [wr]; abel
    have hsplit_t : x - t + (1 / β_t) • lamT = (x - xStar) + wt := by dsimp [wt]; abel
    have hcross : β_r * ⟪Matrix.toEuclideanLin A (x - xStar), wr⟫_ℝ +
        β_t * ⟪x - xStar, wt⟫_ℝ = 0 := by
      have hadj : ⟪Matrix.toEuclideanLin A (x - xStar), wr⟫_ℝ =
          ⟪x - xStar, Matrix.toEuclideanLin Aᵀ wr⟫_ℝ := by
        rw [real_inner_comm, ← inner_toEuclideanLin_transpose, real_inner_comm]
      rw [hadj, ← real_inner_smul_right, ← real_inner_smul_right, ← inner_add_right]
      have hsys := credXMatrix_mul_credUpdateX A b hβr hβt r t lamT lamR
      rw [credXMatrix_def, map_add, map_smul, Matrix.toLpLin_one, LinearMap.add_apply,
        LinearMap.smul_apply, LinearMap.id_apply, Matrix.toLpLin_mul_same,
        LinearMap.comp_apply, credHalfX_def] at hsys
      have hgrad : β_r • Matrix.toEuclideanLin Aᵀ wr + β_t • wt = 0 := by
        have hwr : wr = Matrix.toEuclideanLin A xStar - (b + r - (1 / β_r) • lamR) := by
          dsimp [wr]; abel
        have hwt : wt = xStar - (t - (1 / β_t) • lamT) := by dsimp [wt]; abel
        have hlin : β_r • Matrix.toEuclideanLin Aᵀ wr + β_t • wt =
            β_t • ((β_r / β_t) • Matrix.toEuclideanLin Aᵀ (Matrix.toEuclideanLin A xStar) +
              xStar - ((β_r / β_t) • Matrix.toEuclideanLin Aᵀ (b + r - (1 / β_r) • lamR) +
                (t - (1 / β_t) • lamT))) := by
          rw [hwr, hwt, map_sub, smul_sub, smul_sub]
          simp only [smul_add, smul_sub, smul_smul, mul_div_cancel₀ _ hβt.ne']; abel
        rw [hlin, show (β_r / β_t) • Matrix.toEuclideanLin Aᵀ (Matrix.toEuclideanLin A xStar) +
            xStar = _ from hsys, sub_self, smul_zero]
      rw [hgrad, inner_zero_right]
    have hnr := norm_add_sq_real (Matrix.toEuclideanLin A (x - xStar)) wr
    have hnt := norm_add_sq_real (x - xStar) wt
    rw [credAugLag_of_mem A b f β_r β_t x hr, credAugLag_of_mem A b f β_r β_t xStar hr,
      ← EReal.coe_add, EReal.coe_eq_coe_iff, hsplit_r, hsplit_t, hnr, hnt]
    dsimp [wr, wt, xStar]; linarith
  · rw [credAugLag_of_notMem A b f β_r β_t x hr,
      credAugLag_of_notMem A b f β_r β_t _ hr, EReal.top_add_coe]

/-- **Unique global optimality of the closed-form `x`-update** (`method.tex`, lines 32–36, 57):
for `0 < β_r`, `0 < β_t`, and `r ∈ discrepancyBall δ`, `x'` minimizes
`x ↦ credAugLag ... x r t lamT lamR` over `ℝⁿ` iff `x' = credUpdateX A b β_r β_t r t lamT lamR`.
-/
theorem isMin_credAugLag_x_iff_eq_credUpdateX (A : Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n)) (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    {δ β_r β_t : ℝ} (hβr : 0 < β_r) (hβt : 0 < β_t)
    {r : EuclideanSpace ℝ (Fin n)} (hr : r ∈ (discrepancyBall δ : Set (EuclideanSpace ℝ (Fin n))))
    (x' t lamT lamR : EuclideanSpace ℝ (Fin n)) :
    (∀ x, credAugLag A b f δ β_r β_t x' r t lamT lamR ≤
        credAugLag A b f δ β_r β_t x r t lamT lamR) ↔
      x' = credUpdateX A b β_r β_t r t lamT lamR := by
  let xStar := credUpdateX A b β_r β_t r t lamT lamR
  constructor
  · intro hmin
    have hle := hmin xStar
    rw [credAugLag_x_quad_identity A b f δ hβr.le hβt x' r t lamT lamR,
      credAugLag_of_mem A b f β_r β_t xStar hr, ← EReal.coe_add, EReal.coe_le_coe_iff] at hle
    have hnr : 0 ≤ (β_r / 2) * ‖Matrix.toEuclideanLin A (x' - xStar)‖ ^ 2 := by positivity
    have hsq : ‖x' - xStar‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right (by linarith) (half_pos hβt)
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))))
  · rintro rfl x
    rw [credAugLag_x_quad_identity A b f δ hβr.le hβt x r t lamT lamR,
      credAugLag_of_mem A b f β_r β_t xStar hr, ← EReal.coe_add, EReal.coe_le_coe_iff]
    have hnr : 0 ≤ (β_r / 2) * ‖Matrix.toEuclideanLin A (x - xStar)‖ ^ 2 := by positivity
    have hnt : 0 ≤ (β_t / 2) * ‖x - xStar‖ ^ 2 := by positivity
    linarith

end XSubproblem

/-! ### 3. `t`-subproblem and Banach fixed-point contraction -/

section TSubproblem

/-- Fixed-point operator for the `t`-subproblem in Algorithm 1, Line 5 (`method.tex`, line 40):
`t ↦ (1 / (1 + β_t)) • f t + (β_t / (1 + β_t)) • (x + (1 / β_t) • lamT)`. -/
def credFixedPointMap {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f : E → E) (β_t : ℝ) (x lamT t : E) : E :=
  (1 / (1 + β_t)) • f t + (β_t / (1 + β_t)) • (x + (1 / β_t) • lamT)

theorem credFixedPointMap_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f : E → E) (β_t : ℝ) (x lamT t : E) : credFixedPointMap f β_t x lamT t =
      (1 / (1 + β_t)) • f t + (β_t / (1 + β_t)) • (x + (1 / β_t) • lamT) := rfl

private lemma credFixedPointMap_eq_self_iff_alg {E : Type*} [AddCommGroup E] [Module ℝ E]
    {f : E → E} {β_t : ℝ} (hβt : 0 < β_t) (x lamT t : E) :
    credFixedPointMap f β_t x lamT t = t ↔
      (t - f t) + β_t • (t - (x + (1 / β_t) • lamT)) = 0 := by
  have h1β : 1 + β_t ≠ 0 := by linarith
  rw [credFixedPointMap_def]
  constructor
  · intro h
    have hmul := congrArg (fun v : E ↦ (1 + β_t) • v) h
    rw [smul_add, smul_smul, smul_smul, mul_one_div_cancel h1β, one_smul,
      mul_div_cancel₀ _ h1β, add_smul, one_smul] at hmul
    rw [show (t - f t) + β_t • (t - (x + (1 / β_t) • lamT)) =
        (t + β_t • t) - (f t + β_t • (x + (1 / β_t) • lamT)) by rw [smul_sub]; abel,
      hmul, sub_self]
  · intro h
    have hbal : f t + β_t • (x + (1 / β_t) • lamT) = (1 + β_t) • t := by
      rw [← sub_eq_zero]
      rw [show f t + β_t • (x + (1 / β_t) • lamT) - (1 + β_t) • t =
          -((t - f t) + β_t • (t - (x + (1 / β_t) • lamT))) by
        rw [add_smul, one_smul, smul_sub]; abel, h, neg_zero]
    have hmul := congrArg (fun v : E ↦ (1 / (1 + β_t)) • v) hbal
    rwa [smul_add, smul_smul, one_div_mul_eq_div, smul_smul, one_div_mul_cancel h1β,
      one_smul] at hmul

private lemma hasGradientAt_credTQuad {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (f : E → E) (β_t : ℝ) (x lamT t : E)
    (hg : HasGradientAt (redFunctional f) (t - f t) t) :
    HasGradientAt (fun s ↦ redFunctional f s + (β_t / 2) * ‖x - s + (1 / β_t) • lamT‖ ^ 2)
      ((t - f t) + β_t • (t - (x + (1 / β_t) • lamT))) t := by
  have hfun : (fun s : E ↦ (β_t / 2) * ‖(x + (1 / β_t) • lamT) - s‖ ^ 2) =
      fun s : E ↦ (β_t / 2) * ‖x - s + (1 / β_t) • lamT‖ ^ 2 := by ext s; congr 2; abel_nf
  have hquad := hfun ▸ hasGradientAt_scaled_half_sq_sub β_t (x + (1 / β_t) • lamT) t
  have hsum := (hasGradientAt_iff_hasFDerivAt_innerSL.mp hg).add
    (hasGradientAt_iff_hasFDerivAt_innerSL.mp hquad)
  rw [hasGradientAt_iff_hasFDerivAt_innerSL]
  convert hsum using 1; ext v; simp

/-- **Stationary-point equivalence for the `t`-subproblem** (`method.tex`, lines 40, 57): for
`0 < β_t` and a RED gradient `HasGradientAt (redFunctional f) (t - f t) t`, `t` is a fixed point
of `credFixedPointMap f β_t x lamT` if and only if the `t`-subproblem gradient vanishes at `t`. -/
theorem credFixedPointMap_eq_self_iff_grad_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f : E → E} {β_t : ℝ} (hβt : 0 < β_t)
    (x lamT t : E) (hg : HasGradientAt (redFunctional f) (t - f t) t) :
    credFixedPointMap f β_t x lamT t = t ↔
      HasGradientAt
        (fun s ↦ redFunctional f s + (β_t / 2) * ‖x - s + (1 / β_t) • lamT‖ ^ 2) 0 t := by
  have hsum := hasGradientAt_credTQuad f β_t x lamT t hg
  rw [credFixedPointMap_eq_self_iff_alg hβt x lamT t]
  refine ⟨fun h0 ↦ by rw [h0] at hsum; exact hsum, fun h0 ↦ ?_⟩
  exact innerSL_inj.mp ((hasGradientAt_iff_hasFDerivAt_innerSL.mp hsum).unique
    (hasGradientAt_iff_hasFDerivAt_innerSL.mp h0))

private lemma convexOn_scaled_half_sq_sub {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {c : ℝ} (hc : 0 ≤ c) (z : E) :
    ConvexOn ℝ Set.univ (fun s : E ↦ (c / 2) * ‖z - s‖ ^ 2) := by
  rw [convexOn_iff_inner_sub_nonneg_of_hasGradientAt convex_univ
    (fun s _ ↦ hasGradientAt_scaled_half_sq_sub c z s)]
  intro u _ v _
  rw [← smul_sub, show (v - z) - (u - z) = v - u by abel, real_inner_smul_left,
    real_inner_self_eq_norm_sq]
  exact mul_nonneg hc (sq_nonneg _)

/-- **Optimality equivalence for the `t`-subproblem** (`method.tex`, lines 40, 57): for
`0 < β_t`, `r ∈ discrepancyBall δ`, convex `redFunctional f`, and RED gradient `(t - f t)` at
`t`, `t` minimizes `s ↦ credAugLag A b f δ β_r β_t x r s lamT lamR` if and only if `t` is a
fixed point of `credFixedPointMap f β_t x lamT`. -/
theorem isMin_credAugLag_t_iff_fixedPt {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n))
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {δ β_r β_t : ℝ}
    (hβt : 0 < β_t) (x : EuclideanSpace ℝ (Fin n)) {r : EuclideanSpace ℝ (Fin n)}
    (hr : r ∈ (discrepancyBall δ : Set (EuclideanSpace ℝ (Fin n))))
    {t lamT lamR : EuclideanSpace ℝ (Fin n)}
    (hconv : ConvexOn ℝ Set.univ (redFunctional f))
    (hg : HasGradientAt (redFunctional f) (t - f t) t) :
    (∀ s, credAugLag A b f δ β_r β_t x r t lamT lamR ≤
        credAugLag A b f δ β_r β_t x r s lamT lamR) ↔
      credFixedPointMap f β_t x lamT t = t := by
  let φ : EuclideanSpace ℝ (Fin n) → ℝ := fun s ↦
    redFunctional f s + (β_t / 2) * ‖x - s + (1 / β_t) • lamT‖ ^ 2
  have hobj : (∀ s, credAugLag A b f δ β_r β_t x r t lamT lamR ≤
      credAugLag A b f δ β_r β_t x r s lamT lamR) ↔ ∀ s, φ t ≤ φ s := by
    refine forall_congr' fun s ↦ ?_
    rw [credAugLag_of_mem A b f β_r β_t x hr, credAugLag_of_mem A b f β_r β_t x hr,
      EReal.coe_le_coe_iff]
    dsimp [φ]; constructor <;> intro h <;> linarith
  have hfun : (fun s : EuclideanSpace ℝ (Fin n) ↦
      (β_t / 2) * ‖(x + (1 / β_t) • lamT) - s‖ ^ 2) =
      fun s ↦ (β_t / 2) * ‖x - s + (1 / β_t) • lamT‖ ^ 2 := by ext s; congr 2; abel_nf
  have hconv_φ : ConvexOn ℝ Set.univ φ :=
    hconv.add (hfun ▸ convexOn_scaled_half_sq_sub hβt.le (x + (1 / β_t) • lamT))
  rw [hobj, credFixedPointMap_eq_self_iff_grad_zero hβt x lamT t hg]
  exact isMinOn_univ_iff_hasGradientAt_zero_of_convexOn hconv_φ
    (hasGradientAt_credTQuad f β_t x lamT t hg)

/-- **Banach contraction theorem for the `t`-subproblem**: if `f` is `K`-Lipschitz on a real
normed space `E`, `0 < β_t`, and `(K : ℝ) < 1 + β_t`, then `credFixedPointMap f β_t x lamT` is
`ContractingWith` constant `K / (1 + β_t)`. -/
theorem contractingWith_credFixedPointMap {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → E} {K : ℝ≥0} (hf : LipschitzWith K f) {β_t : ℝ} (hβt : 0 < β_t)
    (hK : (K : ℝ) < 1 + β_t) (x lamT : E) :
    ContractingWith ⟨(K : ℝ) / (1 + β_t), div_nonneg K.coe_nonneg (by linarith)⟩
      (credFixedPointMap f β_t x lamT) := by
  have h1β : 0 < 1 + β_t := by linarith
  refine ⟨(div_lt_one h1β).mpr hK, lipschitzWith_iff_dist_le_mul.mpr fun t₁ t₂ ↦ ?_⟩
  rw [dist_eq_norm, dist_eq_norm, credFixedPointMap_def, credFixedPointMap_def,
    add_sub_add_right_eq_sub, ← smul_sub, norm_smul, Real.norm_of_nonneg (by positivity)]
  have hdist : ‖f t₁ - f t₂‖ ≤ (K : ℝ) * ‖t₁ - t₂‖ := by
    simpa [dist_eq_norm] using hf.dist_le_mul t₁ t₂
  calc (1 / (1 + β_t)) * ‖f t₁ - f t₂‖
      ≤ (1 / (1 + β_t)) * ((K : ℝ) * ‖t₁ - t₂‖) := mul_le_mul_of_nonneg_left hdist (by positivity)
    _ = ((⟨(K : ℝ) / (1 + β_t), div_nonneg K.coe_nonneg (by linarith)⟩ : ℝ≥0) : ℝ) *
          ‖t₁ - t₂‖ := by dsimp only; ring

/-- Specialization of `contractingWith_credFixedPointMap` to any `1`-Lipschitz denoiser `f` and
positive penalty `0 < β_t`. -/
theorem contractingWith_credFixedPointMap_of_one {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : E → E} (hf : LipschitzWith 1 f) {β_t : ℝ} (hβt : 0 < β_t)
    (x lamT : E) :
    ContractingWith ⟨1 / (1 + β_t), div_nonneg zero_le_one (by linarith)⟩
      (credFixedPointMap f β_t x lamT) := by
  simpa using contractingWith_credFixedPointMap hf hβt (by simpa using hβt) x lamT

/-- Unique exact fixed-point update for the `t`-subproblem via `ContractingWith.fixedPoint` when
`f` is `K`-Lipschitz with `(K : ℝ) < 1 + β_t` on a complete real normed space `E`. -/
def credExactUpdateT {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (f : E → E) {K : ℝ≥0} (hf : LipschitzWith K f) {β_t : ℝ} (hβt : 0 < β_t)
    (hK : (K : ℝ) < 1 + β_t) (x lamT : E) : E :=
  (contractingWith_credFixedPointMap hf hβt hK x lamT).fixedPoint
    (credFixedPointMap f β_t x lamT)

theorem credExactUpdateT_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (f : E → E) {K : ℝ≥0} (hf : LipschitzWith K f) {β_t : ℝ}
    (hβt : 0 < β_t) (hK : (K : ℝ) < 1 + β_t) (x lamT : E) :
    credExactUpdateT f hf hβt hK x lamT = (contractingWith_credFixedPointMap hf hβt hK x
      lamT).fixedPoint (credFixedPointMap f β_t x lamT) := rfl

/-- `credExactUpdateT` is a fixed point of `credFixedPointMap f β_t x lamT`. -/
theorem credExactUpdateT_isFixedPt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (f : E → E) {K : ℝ≥0} (hf : LipschitzWith K f) {β_t : ℝ}
    (hβt : 0 < β_t) (hK : (K : ℝ) < 1 + β_t) (x lamT : E) :
    Function.IsFixedPt (credFixedPointMap f β_t x lamT) (credExactUpdateT f hf hβt hK x lamT) :=
  (contractingWith_credFixedPointMap hf hβt hK x lamT).fixedPoint_isFixedPt

/-- Uniqueness of the `t`-subproblem fixed point: any fixed point equals `credExactUpdateT`. -/
theorem credExactUpdateT_unique {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (f : E → E) {K : ℝ≥0} (hf : LipschitzWith K f) {β_t : ℝ}
    (hβt : 0 < β_t) (hK : (K : ℝ) < 1 + β_t) {x lamT t : E}
    (ht : Function.IsFixedPt (credFixedPointMap f β_t x lamT) t) :
    t = credExactUpdateT f hf hβt hK x lamT :=
  (contractingWith_credFixedPointMap hf hβt hK x lamT).fixedPoint_unique ht

/-- Global geometric convergence of the fixed-point iteration in Algorithm 1, Line 5 from any
initial point `t₀ : E` to `credExactUpdateT`. -/
theorem tendsto_iterate_credFixedPointMap {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (f : E → E) {K : ℝ≥0} (hf : LipschitzWith K f) {β_t : ℝ}
    (hβt : 0 < β_t) (hK : (K : ℝ) < 1 + β_t) (x lamT t₀ : E) :
    Tendsto (fun k ↦ (credFixedPointMap f β_t x lamT)^[k] t₀) atTop
      (𝓝 (credExactUpdateT f hf hβt hK x lamT)) :=
  (contractingWith_credFixedPointMap hf hβt hK x lamT).tendsto_iterate_fixedPoint t₀

/-- Global optimality of `credExactUpdateT` for the `t`-subproblem of `credAugLag` under
`r ∈ discrepancyBall δ`, convex `redFunctional f`, and the RED gradient at `credExactUpdateT`. -/
theorem isMin_credAugLag_t_of_credExactUpdateT {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n))
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {K : ℝ≥0} (hf : LipschitzWith K f)
    {δ β_r β_t : ℝ} (hβt : 0 < β_t) (hK : (K : ℝ) < 1 + β_t) (x : EuclideanSpace ℝ (Fin n))
    {r : EuclideanSpace ℝ (Fin n)}
    (hr : r ∈ (discrepancyBall δ : Set (EuclideanSpace ℝ (Fin n))))
    (lamT lamR : EuclideanSpace ℝ (Fin n)) (hconv : ConvexOn ℝ Set.univ (redFunctional f))
    (hg : HasGradientAt (redFunctional f)
      (credExactUpdateT f hf hβt hK x lamT - f (credExactUpdateT f hf hβt hK x lamT))
      (credExactUpdateT f hf hβt hK x lamT)) :
    ∀ s, credAugLag A b f δ β_r β_t x r (credExactUpdateT f hf hβt hK x lamT) lamT lamR ≤
      credAugLag A b f δ β_r β_t x r s lamT lamR :=
  (isMin_credAugLag_t_iff_fixedPt A b hβt x hr hconv hg).mpr
    (credExactUpdateT_isFixedPt f hf hβt hK x lamT).eq

end TSubproblem

/-! ### 4. Closed-ball projection and `r`-subproblem -/

section RSubproblem

section BallProjection

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Closed-form Euclidean projection onto `discrepancyBall δ = {r : E | ‖r‖ ^ 2 ≤ δ}`, guarded
for `0 ≤ δ` (`method.tex`, lines 44, 57). -/
def ballProj (δ : ℝ) (z : E) : E := if ‖z‖ ^ 2 ≤ δ then z else (Real.sqrt δ / ‖z‖) • z

theorem ballProj_def (δ : ℝ) (z : E) :
    ballProj δ z = if ‖z‖ ^ 2 ≤ δ then z else (Real.sqrt δ / ‖z‖) • z := rfl

theorem ballProj_of_mem {δ : ℝ} {z : E} (hz : z ∈ (discrepancyBall δ : Set E)) :
    ballProj δ z = z := by simp [ballProj_def, (mem_discrepancyBall_iff).mp hz]

theorem ballProj_of_notMem {δ : ℝ} {z : E} (hz : z ∉ (discrepancyBall δ : Set E)) :
    ballProj δ z = (Real.sqrt δ / ‖z‖) • z := by
  simp [ballProj_def, show ¬ ‖z‖ ^ 2 ≤ δ by simpa [mem_discrepancyBall_iff] using hz]

/-- For `0 ≤ δ`, `ballProj δ z` always lies in `discrepancyBall δ`. -/
theorem ballProj_mem_discrepancyBall {δ : ℝ} (hδ : 0 ≤ δ) (z : E) :
    ballProj δ z ∈ (discrepancyBall δ : Set E) := by
  by_cases hz : z ∈ (discrepancyBall δ : Set E)
  · rwa [ballProj_of_mem hz]
  · rw [ballProj_of_notMem hz, mem_discrepancyBall_iff, norm_smul]
    have hgt : δ < ‖z‖ ^ 2 := lt_of_not_ge (by simpa [mem_discrepancyBall_iff] using hz)
    have hnz : 0 < ‖z‖ := lt_of_le_of_ne (norm_nonneg z) fun h0 ↦ by
      have hsq : 0 < ‖z‖ ^ 2 := hδ.trans_lt hgt; simp [← h0] at hsq
    rw [Real.norm_of_nonneg (div_nonneg (Real.sqrt_nonneg δ) hnz.le),
      div_mul_cancel₀ _ hnz.ne', Real.sq_sqrt hδ]

/-- For `0 ≤ δ`, `ballProj δ z = z` if and only if `z ∈ discrepancyBall δ`. -/
theorem ballProj_eq_self_iff {δ : ℝ} (hδ : 0 ≤ δ) {z : E} :
    ballProj δ z = z ↔ z ∈ (discrepancyBall δ : Set E) :=
  ⟨fun h ↦ h ▸ ballProj_mem_discrepancyBall hδ z, ballProj_of_mem⟩

@[simp] theorem ballProj_idem {δ : ℝ} (hδ : 0 ≤ δ) (z : E) :
    ballProj δ (ballProj δ z) = ballProj δ z :=
  ballProj_of_mem (ballProj_mem_discrepancyBall hδ z)

@[simp] theorem ballProj_zero {δ : ℝ} (hδ : 0 ≤ δ) : ballProj δ (0 : E) = 0 :=
  ballProj_of_mem (by simpa [mem_discrepancyBall_iff] using hδ)

/-- Obtuse-angle variational characterization of `ballProj`: for `0 ≤ δ` and every
`y ∈ discrepancyBall δ`, `⟪z - ballProj δ z, y - ballProj δ z⟫_ℝ ≤ 0`. -/
theorem ballProj_inner_le_zero {δ : ℝ} (hδ : 0 ≤ δ) (z : E) {y : E}
    (hy : y ∈ (discrepancyBall δ : Set E)) : ⟪z - ballProj δ z, y - ballProj δ z⟫_ℝ ≤ 0 := by
  by_cases hz : z ∈ (discrepancyBall δ : Set E)
  · rw [ballProj_of_mem hz, sub_self, inner_zero_left]
  · rw [ballProj_of_notMem hz]
    have hgt : δ < ‖z‖ ^ 2 := lt_of_not_ge (by simpa [mem_discrepancyBall_iff] using hz)
    have hnz : 0 < ‖z‖ := lt_of_le_of_ne (norm_nonneg z) fun h0 ↦ by
      have hsq : 0 < ‖z‖ ^ 2 := hδ.trans_lt hgt; simp [← h0] at hsq
    set c : ℝ := Real.sqrt δ / ‖z‖
    have h1c : 0 < 1 - c := sub_pos.mpr ((div_lt_one hnz).mpr ((Real.sqrt_lt' hnz).mpr hgt))
    rw [show z - c • z = (1 - c) • z by rw [sub_smul, one_smul], real_inner_smul_left,
      inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq]
    have hcs : ⟪z, y⟫_ℝ ≤ ‖z‖ * Real.sqrt δ :=
      (real_inner_le_norm z y).trans (mul_le_mul_of_nonneg_left
        (Real.le_sqrt_of_sq_le ((mem_discrepancyBall_iff).mp hy)) (norm_nonneg z))
    have hcm : c * ‖z‖ ^ 2 = ‖z‖ * Real.sqrt δ := by dsimp [c]; field_simp [hnz.ne']
    exact mul_nonpos_of_nonneg_of_nonpos h1c.le (by linarith)

/-- Unique characterization of `ballProj`: for `0 ≤ δ`, `p = ballProj δ z` if and only if
`p ∈ discrepancyBall δ` and `⟪z - p, y - p⟫_ℝ ≤ 0` for all `y ∈ discrepancyBall δ`. -/
theorem eq_ballProj_iff_inner_le_zero {δ : ℝ} (hδ : 0 ≤ δ) {z p : E} :
    p = ballProj δ z ↔
      p ∈ (discrepancyBall δ : Set E) ∧
        ∀ y ∈ (discrepancyBall δ : Set E), ⟪z - p, y - p⟫_ℝ ≤ 0 := by
  refine ⟨?_, fun ⟨hp, hle⟩ ↦ ?_⟩
  · rintro rfl; exact ⟨ballProj_mem_discrepancyBall hδ z, fun _ ↦ ballProj_inner_le_zero hδ z⟩
  · set q := ballProj δ z
    have h1 : ⟪z - p, q - p⟫_ℝ ≤ 0 := hle q (ballProj_mem_discrepancyBall hδ z)
    have h2 : ⟪z - q, p - q⟫_ℝ ≤ 0 := ballProj_inner_le_zero hδ z hp
    rw [show q - p = -(p - q) by abel, inner_neg_right] at h1
    have hself : ⟪p - q, p - q⟫_ℝ ≤ 0 := by
      calc ⟪p - q, p - q⟫_ℝ = ⟪(z - q) - (z - p), p - q⟫_ℝ := by congr 1; abel
        _ = ⟪z - q, p - q⟫_ℝ - ⟪z - p, p - q⟫_ℝ := inner_sub_left _ _ _
        _ ≤ 0 := by linarith
    exact sub_eq_zero.mp (real_inner_self_nonpos.mp hself)

/-- Exact identification of `ballProj δ` with `GameTheory.hilbertProjection (discrepancyBall δ)`
for `0 ≤ δ` on a real Hilbert space `E`. -/
theorem ballProj_eq_hilbertProjection [CompleteSpace E] {δ : ℝ} (hδ : 0 ≤ δ) (z : E) :
    ballProj δ z = GameTheory.hilbertProjection (discrepancyBall δ)
      ⟨0, by simp [mem_discrepancyBall_iff, hδ]⟩ (isClosed_discrepancyBall δ).isComplete
      (convex_discrepancyBall δ) z :=
  (GameTheory.eq_hilbertProjection_iff ⟨0, by simp [mem_discrepancyBall_iff, hδ]⟩
    (isClosed_discrepancyBall δ).isComplete (convex_discrepancyBall δ)).mpr
    ((eq_ballProj_iff_inner_le_zero hδ).mp rfl)

/-- Non-expansiveness (`1`-Lipschitz continuity) of `ballProj δ` for `0 ≤ δ` on a real Hilbert
space `E`. -/
theorem lipschitzWith_one_ballProj [CompleteSpace E] {δ : ℝ} (hδ : 0 ≤ δ) :
    LipschitzWith 1 (ballProj δ : E → E) := by
  rw [show (ballProj δ : E → E) = GameTheory.hilbertProjection (discrepancyBall δ)
      ⟨0, by simp [mem_discrepancyBall_iff, hδ]⟩ (isClosed_discrepancyBall δ).isComplete
      (convex_discrepancyBall δ) from funext (ballProj_eq_hilbertProjection hδ)]
  exact GameTheory.lipschitzWith_one_hilbertProjection (discrepancyBall δ)
    ⟨0, by simp [mem_discrepancyBall_iff, hδ]⟩ (isClosed_discrepancyBall δ).isComplete
    (convex_discrepancyBall δ)

/-- Normal-cone characterization via `ballProj`: for `0 ≤ δ`, `r = ballProj δ (r + u)` if and
only if `r ∈ discrepancyBall δ` and `⟪u, y - r⟫_ℝ ≤ 0` for all `y ∈ discrepancyBall δ`. -/
theorem ballProj_add_eq_self_iff_normalCone {δ : ℝ} (hδ : 0 ≤ δ) (r u : E) :
    r = ballProj δ (r + u) ↔ r ∈ (discrepancyBall δ : Set E) ∧
      ∀ y ∈ (discrepancyBall δ : Set E), ⟪u, y - r⟫_ℝ ≤ 0 := by
  rw [eq_ballProj_iff_inner_le_zero hδ, add_sub_cancel_left]

/-- Squared-distance minimization onto `discrepancyBall δ`: for `0 ≤ δ`, `rStar` lies in
`discrepancyBall δ` and minimizes `r ↦ ‖z - r‖ ^ 2` on `discrepancyBall δ` if and only if
`rStar = ballProj δ z`. -/
theorem isMinOn_sq_dist_iff_eq_ballProj {δ : ℝ} (hδ : 0 ≤ δ) (z rStar : E) :
    (rStar ∈ (discrepancyBall δ : Set E) ∧
        IsMinOn (fun r ↦ ‖z - r‖ ^ 2) (discrepancyBall δ) rStar) ↔
      rStar = ballProj δ z := by
  constructor
  · rintro ⟨hr, hmin⟩
    set q := ballProj δ z
    have hle : ‖z - rStar‖ ^ 2 ≤ ‖z - q‖ ^ 2 := hmin (ballProj_mem_discrepancyBall hδ z)
    have hinner := ballProj_inner_le_zero hδ z hr
    have hsq : ‖z - rStar‖ ^ 2 = ‖z - q‖ ^ 2 - 2 * ⟪z - q, rStar - q⟫_ℝ + ‖rStar - q‖ ^ 2 := by
      rw [show z - rStar = (z - q) - (rStar - q) by abel, norm_sub_sq_real]
    have hnorm : ‖rStar - q‖ ^ 2 ≤ 0 := by linarith
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hnorm (sq_nonneg _))))
  · rintro rfl
    refine ⟨ballProj_mem_discrepancyBall hδ z, fun y hy ↦ ?_⟩
    change ‖z - ballProj δ z‖ ^ 2 ≤ ‖z - y‖ ^ 2
    have hsq := norm_sub_sq_real (z - ballProj δ z) (y - ballProj δ z)
    rw [show z - y = (z - ballProj δ z) - (y - ballProj δ z) by abel, hsq]
    have hinner := ballProj_inner_le_zero hδ z hy
    have hsqy : 0 ≤ ‖y - ballProj δ z‖ ^ 2 := sq_nonneg _
    linarith

end BallProjection

section RSubproblemUpdate

variable {n : ℕ}

/-- Closed-form `r`-subproblem update `r^{k+1}` in Algorithm 1, Line 6 (`method.tex`, line 44). -/
def credUpdateR (A : Matrix (Fin n) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin n)) (δ β_r : ℝ)
    (x lamR : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  ballProj δ (Matrix.toEuclideanLin A x - b + (1 / β_r) • lamR)

theorem credUpdateR_def (A : Matrix (Fin n) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin n))
    (δ β_r : ℝ) (x lamR : EuclideanSpace ℝ (Fin n)) :
    credUpdateR A b δ β_r x lamR =
      ballProj δ (Matrix.toEuclideanLin A x - b + (1 / β_r) • lamR) := rfl

/-- For `0 ≤ δ`, `credUpdateR` always lies in `discrepancyBall δ`. -/
theorem credUpdateR_mem_discrepancyBall (A : Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n)) {δ : ℝ} (hδ : 0 ≤ δ) (β_r : ℝ)
    (x lamR : EuclideanSpace ℝ (Fin n)) :
    credUpdateR A b δ β_r x lamR ∈ (discrepancyBall δ : Set (EuclideanSpace ℝ (Fin n))) :=
  ballProj_mem_discrepancyBall hδ _

/-- **Unique global optimality of the closed-form `r`-update** (`method.tex`, lines 44, 57):
for `0 ≤ δ` and `0 < β_r`, `rStar` minimizes `r ↦ credAugLag A b f δ β_r β_t x r t lamT lamR`
if and only if `rStar = credUpdateR A b δ β_r x lamR`. -/
theorem isMin_credAugLag_r_iff_eq_credUpdateR (A : Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n)) (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    {δ β_r β_t : ℝ} (hδ : 0 ≤ δ) (hβr : 0 < β_r)
    (x rStar t lamT lamR : EuclideanSpace ℝ (Fin n)) :
    (∀ r, credAugLag A b f δ β_r β_t x rStar t lamT lamR ≤
        credAugLag A b f δ β_r β_t x r t lamT lamR) ↔
      rStar = credUpdateR A b δ β_r x lamR := by
  let z : EuclideanSpace ℝ (Fin n) := Matrix.toEuclideanLin A x - b + (1 / β_r) • lamR
  have hrew : ∀ w, Matrix.toEuclideanLin A x - b - w + (1 / β_r) • lamR = z - w := fun w ↦ by
    dsimp [z]; abel
  rw [credUpdateR_def, ← isMinOn_sq_dist_iff_eq_ballProj hδ z rStar]
  constructor
  · intro hmin
    have h0_mem : (0 : EuclideanSpace ℝ (Fin n)) ∈
        (discrepancyBall δ : Set (EuclideanSpace ℝ (Fin n))) := by
      simp [mem_discrepancyBall_iff, hδ]
    have hfin : credAugLag A b f δ β_r β_t x rStar t lamT lamR ≠ ⊤ := fun htop ↦ by
      have hle := hmin 0
      rw [htop, credAugLag_of_mem A b f β_r β_t x h0_mem, top_le_iff] at hle
      exact EReal.coe_ne_top _ hle
    have hr_mem := (credAugLag_ne_top_iff A b f β_r β_t x rStar t lamT lamR).mp hfin
    refine ⟨hr_mem, fun r hr ↦ ?_⟩
    have hle := hmin r
    rw [credAugLag_of_mem A b f β_r β_t x hr_mem, credAugLag_of_mem A b f β_r β_t x hr,
      EReal.coe_le_coe_iff, hrew rStar, hrew r] at hle
    exact (mul_le_mul_iff_right₀ (half_pos hβr)).mp (by linarith)
  · rintro ⟨hr_mem, hmin⟩ r
    by_cases hr : r ∈ (discrepancyBall δ : Set (EuclideanSpace ℝ (Fin n)))
    · rw [credAugLag_of_mem A b f β_r β_t x hr_mem, credAugLag_of_mem A b f β_r β_t x hr,
        EReal.coe_le_coe_iff, hrew rStar, hrew r]
      have hmul := mul_le_mul_of_nonneg_left (hmin hr) (half_pos hβr).le
      linarith
    · rw [credAugLag_of_notMem A b f β_r β_t x hr]; exact le_top

end RSubproblemUpdate

end RSubproblem

/-! ### 5. Non-vacuity and active-constraint saddle-point witnesses on `Fin 2` -/

section Witnesses

private lemma lipschitzWith_one_half_smul {n : ℕ} :
    LipschitzWith 1 (fun z : EuclideanSpace ℝ (Fin n) ↦ (1 / 2 : ℝ) • z) :=
  lipschitzWith_iff_dist_le_mul.mpr fun u v ↦ by
    simp only [dist_eq_norm, ← smul_sub, norm_smul, NNReal.coe_one, one_mul]
    nlinarith [show ‖(1 / 2 : ℝ)‖ ≤ 1 by norm_num, norm_nonneg (u - v)]

private lemma hasGradientAt_redFunctional_half_smul {n : ℕ} (u : EuclideanSpace ℝ (Fin n)) :
    HasGradientAt (redFunctional (fun z : EuclideanSpace ℝ (Fin n) ↦ (1 / 2 : ℝ) • z))
      (u - (1 / 2 : ℝ) • u) u := by
  let Df : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))
  exact hasGradientAt_redFunctional (f := fun z ↦ (1 / 2 : ℝ) • z) Df.hasFDerivAt
    ⟨1, zero_lt_one, fun c _ ↦ smul_comm (1 / 2 : ℝ) c u⟩
    (fun x y ↦ by simp [Df, inner_smul_left, inner_smul_right])

private lemma convexOn_redFunctional_half_smul {n : ℕ} :
    ConvexOn ℝ Set.univ (redFunctional (fun z : EuclideanSpace ℝ (Fin n) ↦ (1 / 2 : ℝ) • z)) :=
  convexOn_iff_inner_sub_nonneg_of_hasGradientAt convex_univ
    (fun u _ ↦ hasGradientAt_redFunctional_half_smul u) |>.mpr fun x _ y _ ↦ by
    rw [show (y - (1 / 2 : ℝ) • y) - (x - (1 / 2 : ℝ) • x) = (1 / 2 : ℝ) • (y - x) by module,
      real_inner_smul_left, real_inner_self_eq_norm_sq]
    positivity

/-- Joint non-vacuity witness on `EuclideanSpace ℝ (Fin 2)`: with non-identity invertible
matrix `A = diag(2, 1)`, nonzero `b`, `β_r = 2`, `β_t = 1`, `δ = 1`, contracting denoiser
`f x = (1 / 2) • x`, and nonzero multipliers `(lamT, lamR)`, all three ADMM subproblem updates
(`credUpdateX`, `credExactUpdateT`, `credUpdateR`) simultaneously achieve global optimality and
Banach fixed-point convergence. -/
theorem exists_credSubproblem_witness_fin2 :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 1]
    let b : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 2
    let f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun z ↦ (1 / 2 : ℝ) • z
    let δ : ℝ := 1
    let β_r : ℝ := 2
    let β_t : ℝ := 1
    let r0 : EuclideanSpace ℝ (Fin 2) := 0
    let t0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let lamT : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
    let lamR : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    ∃ (hf : LipschitzWith 1 f),
      let xNew := credUpdateX A b β_r β_t r0 t0 lamT lamR
      let tNew := credExactUpdateT f hf (by norm_num : (0 : ℝ) < β_t)
        (by norm_num : ((1 : ℝ≥0) : ℝ) < 1 + β_t) xNew lamT
      let rNew := credUpdateR A b δ β_r xNew lamR
      (credXMatrix A β_r β_t).PosDef ∧
      (∀ x, credAugLag A b f δ β_r β_t xNew r0 t0 lamT lamR ≤
        credAugLag A b f δ β_r β_t x r0 t0 lamT lamR) ∧
      Function.IsFixedPt (credFixedPointMap f β_t xNew lamT) tNew ∧
      Tendsto (fun k ↦ (credFixedPointMap f β_t xNew lamT)^[k] t0) atTop (𝓝 tNew) ∧
      (∀ s, credAugLag A b f δ β_r β_t xNew r0 tNew lamT lamR ≤
        credAugLag A b f δ β_r β_t xNew r0 s lamT lamR) ∧
      rNew ∈ (discrepancyBall δ : Set (EuclideanSpace ℝ (Fin 2))) ∧
      (∀ r, credAugLag A b f δ β_r β_t xNew rNew tNew lamT lamR ≤
        credAugLag A b f δ β_r β_t xNew r tNew lamT lamR) := by
  intro A b f δ β_r β_t r0 t0 lamT lamR
  have hr0 : r0 ∈ (discrepancyBall δ : Set (EuclideanSpace ℝ (Fin 2))) := by
    simp [r0, δ, mem_discrepancyBall_iff]
  have hβr : (0 : ℝ) < β_r := by norm_num
  have hβt : (0 : ℝ) < β_t := by norm_num
  have hK : ((1 : ℝ≥0) : ℝ) < 1 + β_t := by norm_num
  refine ⟨lipschitzWith_one_half_smul, ?_⟩
  let xNew := credUpdateX A b β_r β_t r0 t0 lamT lamR
  let tNew := credExactUpdateT f lipschitzWith_one_half_smul hβt hK xNew lamT
  let rNew := credUpdateR A b δ β_r xNew lamR
  refine ⟨posDef_credXMatrix A hβr.le hβt,
    (isMin_credAugLag_x_iff_eq_credUpdateX A b f hβr hβt hr0 xNew t0 lamT lamR).mpr rfl,
    credExactUpdateT_isFixedPt f lipschitzWith_one_half_smul hβt hK xNew lamT,
    tendsto_iterate_credFixedPointMap f lipschitzWith_one_half_smul hβt hK xNew lamT t0,
    isMin_credAugLag_t_of_credExactUpdateT A b lipschitzWith_one_half_smul hβt hK xNew hr0 lamT
      lamR convexOn_redFunctional_half_smul (hasGradientAt_redFunctional_half_smul tNew),
    credUpdateR_mem_discrepancyBall A b (by norm_num : (0 : ℝ) ≤ δ) β_r xNew lamR,
    (isMin_credAugLag_r_iff_eq_credUpdateR A b f (by norm_num : (0 : ℝ) ≤ δ) hβr xNew rNew tNew
      lamT lamR).mpr rfl⟩

/-- **Eq. (6) dual-term discrepancy on an active KKT saddle point (`Fin 2`, `β_r = 2`)**: for
`A = 1`, `b = 2 • e₀`, `δ = 1`, `β_r = 2`, `β_t = 1`, `f x = (1 / 2) • x`, the tuple
`(e₀, -e₀, e₀; (1 / 2) • e₀, -(1 / 2) • e₀)` is a genuine primal-dual KKT saddle point of
`credPrimalDualAugLag` (and hence yields `IsCredSplitMin` and `IsCredMin`), yet fails dual
maximization in `credAugLag` (`method.tex`, lines 16–22) because `lamR = 0` achieves a strictly
larger value. -/
theorem errata_credAugLag_not_saddle_at_kkt_fin2 :
    let A : Matrix (Fin 2) (Fin 2) ℝ := 1
    let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let b : EuclideanSpace ℝ (Fin 2) := (2 : ℝ) • e0
    let f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun z ↦ (1 / 2 : ℝ) • z
    let δ : ℝ := 1
    let β_r : ℝ := 2
    let β_t : ℝ := 1
    let xStar : EuclideanSpace ℝ (Fin 2) := e0
    let rStar : EuclideanSpace ℝ (Fin 2) := -e0
    let tStar : EuclideanSpace ℝ (Fin 2) := e0
    let lamTStar : EuclideanSpace ℝ (Fin 2) := (1 / 2 : ℝ) • e0
    let lamRStar : EuclideanSpace ℝ (Fin 2) := -(1 / 2 : ℝ) • e0
    IsCredAugLagSaddlePoint A b f δ β_r β_t xStar rStar tStar lamTStar lamRStar ∧
    IsCredSplitMin A b f δ xStar tStar rStar ∧
    IsCredMin A b f δ xStar ∧
    credAugLag A b f δ β_r β_t xStar rStar tStar lamTStar lamRStar <
      credAugLag A b f δ β_r β_t xStar rStar tStar lamTStar 0 := by
  intro A e0 b f δ β_r β_t xStar rStar tStar lamTStar lamRStar
  have he0_sq : ‖e0‖ ^ 2 = 1 := by simp [e0, PiLp.norm_single]
  have hr_eq : rStar = Matrix.toEuclideanLin A xStar - b := by
    simp only [A, Matrix.toLpLin_one, LinearMap.id_apply, xStar, b, rStar]; module
  have hr_mem : rStar ∈ (discrepancyBall δ : Set (EuclideanSpace ℝ (Fin 2))) := by
    simp [rStar, δ, mem_discrepancyBall_iff, he0_sq]
  have hstat : Matrix.toEuclideanLin Aᵀ lamRStar + lamTStar = 0 := by
    simp only [A, Matrix.transpose_one, Matrix.toLpLin_one, LinearMap.id_apply, lamRStar,
      lamTStar]; module
  have hsubg : ∀ t, redFunctional f tStar + ⟪lamTStar, t - tStar⟫_ℝ ≤ redFunctional f t := by
    intro t
    have htan := (convexOn_iff_tangent_le_of_hasGradientAt convex_univ
      (fun u _ ↦ hasGradientAt_redFunctional_half_smul u)).mp convexOn_redFunctional_half_smul
      tStar (mem_univ tStar) t (mem_univ t)
    rwa [show tStar - (1 / 2 : ℝ) • tStar = lamTStar by simp only [tStar, lamTStar]; module] at htan
  have hcone : ∀ y ∈ (discrepancyBall δ : Set (EuclideanSpace ℝ (Fin 2))),
      ⟪lamRStar, y - rStar⟫_ℝ ≤ 0 := fun y hy ↦ by
    have hy0_sq : (y 0) ^ 2 ≤ 1 := by
      have hnorm : ‖y‖ ^ 2 ≤ 1 := (mem_discrepancyBall_iff).mp hy
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at hnorm
      have h1 : 0 ≤ ‖y 1‖ ^ 2 := sq_nonneg _
      have h0 : ‖y 0‖ ^ 2 = (y 0) ^ 2 := by simp [Real.norm_eq_abs, sq_abs]
      linarith
    have hy0_ge : -1 ≤ y 0 := by nlinarith
    have hinner : ⟪lamRStar, y - rStar⟫_ℝ = -(1 / 2 : ℝ) * (y 0 + 1) := by
      rw [show lamRStar = (-1 / 2 : ℝ) • e0 by dsimp [lamRStar]; module,
        show rStar = -e0 from rfl, inner_sub_right, inner_smul_left, inner_neg_right,
        inner_smul_left, real_inner_self_eq_norm_sq, he0_sq,
        show ⟪e0, y⟫_ℝ = y 0 by simp [e0, EuclideanSpace.inner_single_left],
        starRingEnd_apply, star_trivial]
      ring
    rw [hinner]; linarith
  have hsaddle : IsCredAugLagSaddlePoint A b f δ β_r β_t xStar rStar tStar lamTStar lamRStar :=
    (isCredAugLagSaddlePoint_iff_kkt A b (by norm_num) (by norm_num)
      convexOn_redFunctional_half_smul xStar rStar tStar lamTStar lamRStar).mpr
      ⟨hr_eq, hr_mem, rfl, hstat, hsubg, hcone⟩
  refine ⟨hsaddle, isCredSplitMin_of_isCredAugLagSaddlePoint A b f hsaddle,
    isCredMin_of_isCredAugLagSaddlePoint A b f hsaddle, ?_⟩
  rw [credAugLag_eq_credPrimalDualAugLag_add A b f δ (by norm_num) (by norm_num),
    credAugLag_eq_credPrimalDualAugLag_add A b f δ (by norm_num) (by norm_num)]
  have hres : Matrix.toEuclideanLin A xStar - b - rStar = 0 := by rw [hr_eq, sub_self]
  rw [credPrimalDualAugLag_of_mem A b f β_r β_t xStar hr_mem,
    credPrimalDualAugLag_of_mem A b f β_r β_t xStar hr_mem, hres, sub_self,
    ← EReal.coe_add, ← EReal.coe_add, EReal.coe_lt_coe_iff]
  have hlamR_sq : ‖lamRStar‖ ^ 2 = 1 / 4 := by
    rw [show lamRStar = (-1 / 2 : ℝ) • e0 by dsimp [lamRStar]; module, norm_smul,
      Real.norm_eq_abs, mul_pow, sq_abs, he0_sq]
    norm_num
  simp only [β_r, hlamR_sq, norm_zero, zero_pow two_ne_zero, inner_zero_right, mul_zero, add_zero,
    zero_add]
  norm_num

end Witnesses

end ConstrainedRED
