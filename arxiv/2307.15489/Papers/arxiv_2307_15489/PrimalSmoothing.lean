module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Fabian Parzer, Clemens Kirisits, and Otmar Scherzer, "Uncertainty Quantification for Scale-Space
Blob Detection", arXiv:2307.15489 (arXiv:2307.15489v1, 2023-07-28 preprint),
https://arxiv.org/abs/2307.15489. Original paper copyright (c) 2023 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Optimization.FirstOrder.Smoothness
public import PaperLib.Optimization.VariationalAnalysis.InfimalConvolution
public import Papers.arxiv_2307_15489.DiscreteOperators
public import Papers.arxiv_2307_15489.SmoothedDualAndFGP

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Discrete ULoG Baseline and Primal Nesterov Huber Smoothing

Formalization of the discrete ULoG baseline and scale-slice decoupling
(`\eqref{eq:old_cost_function}`, Section `\label{subsec:ulog}`) together with primal Nesterov Huber
smoothing and Fast Gradient Projection convergence (Section `\label{sssec:primal_smoothing}`,
`\label{pro:smoothed_primal}`, `\label{alg:fgp}`) from Parzer, Kirisits, and Scherzer,
*Uncertainty Quantification for Scale-Space Blob Detection* (`arXiv:2307.15489v1`).

## Main declarations

- **Discrete ULoG baseline & time decoupling**:
  `Papers.«arxiv-2307.15489».discreteUlogObj`,
  `Papers.«arxiv-2307.15489».discreteUlogObj_eq_sum`,
  `Papers.«arxiv-2307.15489».continuous_discreteUlogObj`,
  `Papers.«arxiv-2307.15489».convexOn_discreteUlogObj`,
  `Papers.«arxiv-2307.15489».IsDiscreteULoGMinimizer`,
  `Papers.«arxiv-2307.15489».exists_isDiscreteULoGMinimizer`,
  `Papers.«arxiv-2307.15489».exists_discreteNormLaplacian_ulog_minimizer`,
  `Papers.«arxiv-2307.15489».sliceImage`,
  `Papers.«arxiv-2307.15489».sliceLaplacian2D`,
  `Papers.«arxiv-2307.15489».discreteUlogObj_discreteNormLaplacian_eq_sum_slice`,
  `Papers.«arxiv-2307.15489».isDiscreteULoGMinimizer_discreteNormLaplacian_iff_forall_slice`.
- **Repaired Huber norm & primal Nesterov smoothing**:
  `Papers.«arxiv-2307.15489».huberNorm`,
  `Papers.«arxiv-2307.15489».huberNorm_real_eq_huberLoss`,
  `Papers.«arxiv-2307.15489».huberNorm_eq_huberLoss_norm`,
  `Papers.«arxiv-2307.15489».convexOn_huberNorm`,
  `Papers.«arxiv-2307.15489».continuous_huberNorm`,
  `Papers.«arxiv-2307.15489».huberNorm_eq_inner_projClosedBall`,
  `Papers.«arxiv-2307.15489».isGreatest_huberNorm`,
  `Papers.«arxiv-2307.15489».hasLipschitzGrad_huberNorm`,
  `Papers.«arxiv-2307.15489».preprintHuber`,
  `Papers.«arxiv-2307.15489».preprintHuber_def`,
  `Papers.«arxiv-2307.15489».erratum_preprintHuber_ne_max`,
  `Papers.«arxiv-2307.15489».erratum_preprintHuber_not_continuousAt`,
  `Papers.«arxiv-2307.15489».smoothedPrimalObj`,
  `Papers.«arxiv-2307.15489».continuous_smoothedPrimalObj`,
  `Papers.«arxiv-2307.15489».convexOn_smoothedPrimalObj`,
  `Papers.«arxiv-2307.15489».isGreatest_tvUlogObj_dual`,
  `Papers.«arxiv-2307.15489».isGreatest_smoothedPrimalObj`,
  `Papers.«arxiv-2307.15489».smoothedPrimalObj_le_tvUlogObj`,
  `Papers.«arxiv-2307.15489».tvUlogObj_le_smoothedPrimalObj_add`,
  `Papers.«arxiv-2307.15489».smoothedPrimalGrad`,
  `Papers.«arxiv-2307.15489».hasLipschitzGrad_smoothedPrimalObj`,
  `Papers.«arxiv-2307.15489».IsSmoothedPrimalMinimizer`,
  `Papers.«arxiv-2307.15489».exists_isSmoothedPrimalMinimizer`,
  `Papers.«arxiv-2307.15489».tvUlogObj_le_min_add_of_isSmoothedPrimalMin`,
  `Papers.«arxiv-2307.15489».smoothedPrimalObj_fgpX_sub_le`.

## Source correspondence

Anchored to `ParKirSch23_preprint.tex` (`arXiv:2307.15489v1`):

- Discrete ULoG & time decoupling (`\eqref{eq:old_cost_function}`, lines 413–418, 1084–1088):
  `discreteUlogObj`, `continuous_discreteUlogObj`, `convexOn_discreteUlogObj`,
  `exists_isDiscreteULoGMinimizer`, `sliceImage`, `sliceLaplacian2D`,
  `discreteUlogObj_discreteNormLaplacian_eq_sum_slice`,
  `isDiscreteULoGMinimizer_discreteNormLaplacian_iff_forall_slice`.
- Primal smoothing & FGP (`\label{sssec:primal_smoothing}`, `\label{pro:smoothed_primal}`,
  `\eqref{eq:huber}`, `\eqref{eq:smoothed_primal}`, `\eqref{eq:nesterov_smoothed_primal}`,
  `\eqref{eq:max_is_huber}`, `\eqref{eq:nesterov_bound}`, lines 626, 817, 1098): `huberNorm`,
  `huberNorm_eq_huberLoss_norm`, `isGreatest_huberNorm`, `hasLipschitzGrad_huberNorm`,
  `preprintHuber`, `erratum_preprintHuber_ne_max`, `erratum_preprintHuber_not_continuousAt`,
  `smoothedPrimalObj`, `isGreatest_smoothedPrimalObj`, `tvUlogObj_le_smoothedPrimalObj_add`,
  `hasLipschitzGrad_smoothedPrimalObj`, `smoothedPrimalObj_fgpX_sub_le`.
-/

@[expose] public section

namespace Papers.arxiv_2307_15489

open Filter Metric Set
open scoped InnerProduct InnerProductSpace NNReal Topology

/-! ### 1. Discrete ULoG Baseline -/

section DiscreteULoG

section

variable {κ : Type*} [Fintype κ] {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- Squared `L²` discrete ULoG objective `‖L u‖ ^ 2` for a bounded linear operator
`L : H →L[ℝ] EuclideanSpace ℝ κ`. -/
noncomputable def discreteUlogObj (L : H →L[ℝ] EuclideanSpace ℝ κ) (u : H) : ℝ :=
  ‖L u‖ ^ 2

/-- Definitional unfolding of `Papers.«arxiv-2307.15489».discreteUlogObj`. -/
theorem discreteUlogObj_def (L : H →L[ℝ] EuclideanSpace ℝ κ) (u : H) :
    discreteUlogObj L u = ‖L u‖ ^ 2 := rfl

/-- Coordinate sum formula `discreteUlogObj L u = ∑ p, (L u p) ^ 2`. -/
theorem discreteUlogObj_eq_sum (L : H →L[ℝ] EuclideanSpace ℝ κ) (u : H) :
    discreteUlogObj L u = ∑ p, (L u p) ^ 2 := by
  rw [discreteUlogObj_def, PiLp.norm_sq_eq_of_L2]
  simp only [Real.norm_eq_abs, sq_abs]

/-- Global continuity of `Papers.«arxiv-2307.15489».discreteUlogObj`. -/
theorem continuous_discreteUlogObj (L : H →L[ℝ] EuclideanSpace ℝ κ) :
    Continuous (discreteUlogObj L) := by
  rw [show discreteUlogObj L = fun u ↦ ‖L u‖ ^ 2 from funext (discreteUlogObj_def L)]
  fun_prop

/-- Global convexity of `Papers.«arxiv-2307.15489».discreteUlogObj` on `H`. -/
theorem convexOn_discreteUlogObj (L : H →L[ℝ] EuclideanSpace ℝ κ) :
    ConvexOn ℝ Set.univ (discreteUlogObj L) := by
  refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
  simp only [discreteUlogObj_def, smul_eq_mul]
  have htri : ‖L (a • u + b • v)‖ ≤ a * ‖L u‖ + b * ‖L v‖ :=
    calc ‖L (a • u + b • v)‖
        = ‖a • L u + b • L v‖ := by simp only [map_add, map_smul]
      _ ≤ ‖a • L u‖ + ‖b • L v‖ := norm_add_le _ _
      _ = a * ‖L u‖ + b * ‖L v‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
  have hsq : ‖L (a • u + b • v)‖ ^ 2 ≤ (a * ‖L u‖ + b * ‖L v‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) htri 2
  have hdiff : a * ‖L u‖ ^ 2 + b * ‖L v‖ ^ 2 - (a * ‖L u‖ + b * ‖L v‖) ^ 2 =
      a * b * (‖L u‖ - ‖L v‖) ^ 2 := by rw [show a = 1 - b from by linarith]; ring
  linarith [show 0 ≤ a * b * (‖L u‖ - ‖L v‖) ^ 2 by positivity]

end

/-- Optimality predicate for a tube-constrained discrete ULoG minimizer. -/
def IsDiscreteULoGMinimizer {ι κ : Type*} [Fintype ι] [Fintype κ]
    (L : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ)
    (uLow uUpp : ι → ℝ) (uBar : EuclideanSpace ℝ ι) : Prop :=
  uBar ∈ discreteTube uLow uUpp ∧
    ∀ u ∈ discreteTube uLow uUpp, discreteUlogObj L uBar ≤ discreteUlogObj L u

/-- Definitional unfolding of `Papers.«arxiv-2307.15489».IsDiscreteULoGMinimizer`. -/
theorem isDiscreteULoGMinimizer_def {ι κ : Type*} [Fintype ι] [Fintype κ]
    (L : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ)
    (uLow uUpp : ι → ℝ) (uBar : EuclideanSpace ℝ ι) :
    IsDiscreteULoGMinimizer L uLow uUpp uBar =
      (uBar ∈ discreteTube uLow uUpp ∧
        ∀ u ∈ discreteTube uLow uUpp, discreteUlogObj L uBar ≤ discreteUlogObj L u) := rfl

/-- Equivalence characterizing `Papers.«arxiv-2307.15489».IsDiscreteULoGMinimizer`. -/
@[simp, grind =]
theorem isDiscreteULoGMinimizer_iff {ι κ : Type*} [Fintype ι] [Fintype κ]
    (L : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ)
    (uLow uUpp : ι → ℝ) (uBar : EuclideanSpace ℝ ι) :
    IsDiscreteULoGMinimizer L uLow uUpp uBar ↔
      uBar ∈ discreteTube uLow uUpp ∧
        ∀ u ∈ discreteTube uLow uUpp, discreteUlogObj L uBar ≤ discreteUlogObj L u := Iff.rfl

/-- Existence of a minimizer for the discrete ULoG problem whenever `uLow ≤ uUpp` pointwise. -/
theorem exists_isDiscreteULoGMinimizer {ι κ : Type*} [Fintype ι] [Fintype κ]
    (L : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ)
    {uLow uUpp : ι → ℝ} (h : ∀ p, uLow p ≤ uUpp p) :
    ∃ uBar, IsDiscreteULoGMinimizer L uLow uUpp uBar := by
  obtain ⟨uBar, huBar, hmin⟩ := (isCompact_discreteTube uLow uUpp).exists_isMinOn
    (nonempty_discreteTube_iff.mpr h) (continuous_discreteUlogObj L).continuousOn
  exact ⟨uBar, huBar, fun u hu ↦ hmin hu⟩

/-- Existence of a discrete ULoG minimizer for `Papers.«arxiv-2307.15489».discreteNormLaplacian`. -/
theorem exists_discreteNormLaplacian_ulog_minimizer (N₁ N₂ K : ℕ) (t : Fin K → ℝ) (w₁ w₂ : ℝ)
    {uLow uUpp : DiscreteGrid N₁ N₂ K → ℝ} (h : ∀ p, uLow p ≤ uUpp p) :
    ∃ uBar, IsDiscreteULoGMinimizer (discreteNormLaplacian N₁ N₂ K t w₁ w₂) uLow uUpp uBar :=
  exists_isDiscreteULoGMinimizer (discreteNormLaplacian N₁ N₂ K t w₁ w₂) h

/-- Extract the 2D spatial slice at scale index `k` from a 3D scale-space array `u`. -/
noncomputable def sliceImage {N₁ N₂ K : ℕ} (u : ImageSpace N₁ N₂ K) (k : Fin K) :
    EuclideanSpace ℝ (Fin N₁ × Fin N₂) :=
  WithLp.toLp 2 fun q ↦ u (q.1, q.2, k)

/-- Coordinate evaluation of `Papers.«arxiv-2307.15489».sliceImage`. -/
@[simp, grind =]
theorem sliceImage_apply {N₁ N₂ K : ℕ} (u : ImageSpace N₁ N₂ K) (k : Fin K)
    (q : Fin N₁ × Fin N₂) :
    sliceImage u k q = u (q.1, q.2, k) := rfl

/-- Scale-`k` spatial slice of `discreteNormLaplacian` acting on
`EuclideanSpace ℝ (Fin N₁ × Fin N₂)`. -/
noncomputable def sliceLaplacian2D (N₁ N₂ : ℕ) (tk w₁ w₂ : ℝ) :
    EuclideanSpace ℝ (Fin N₁ × Fin N₂) →L[ℝ] EuclideanSpace ℝ (Fin N₁ × Fin N₂) where
  toFun v := WithLp.toLp 2 fun q : Fin N₁ × Fin N₂ ↦
    tk * (w₁ * (v (mirrorRight q.1, q.2) - 2 * v q + v (mirrorLeft q.1, q.2)) +
      w₂ * (v (q.1, mirrorRight q.2) - 2 * v q + v (q.1, mirrorLeft q.2)))
  map_add' u v := by ext q; simp only [PiLp.add_apply]; ring
  map_smul' c u := by ext q; simp only [RingHom.id_apply, PiLp.smul_apply, smul_eq_mul]; ring
  cont := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ ↦ by fun_prop)

/-- Coordinate evaluation of `Papers.«arxiv-2307.15489».sliceLaplacian2D`. -/
@[simp, grind =]
theorem sliceLaplacian2D_apply (N₁ N₂ : ℕ) (tk w₁ w₂ : ℝ)
    (v : EuclideanSpace ℝ (Fin N₁ × Fin N₂)) (q : Fin N₁ × Fin N₂) :
    sliceLaplacian2D N₁ N₂ tk w₁ w₂ v q =
      tk * (w₁ * (v (mirrorRight q.1, q.2) - 2 * v q + v (mirrorLeft q.1, q.2)) +
        w₂ * (v (q.1, mirrorRight q.2) - 2 * v q + v (q.1, mirrorLeft q.2))) := rfl

/-- Scale-slice separability of the discrete ULoG objective:
`discreteUlogObj (discreteNormLaplacian ...)` splits as a sum over scale indices `k`. -/
theorem discreteUlogObj_discreteNormLaplacian_eq_sum_slice (N₁ N₂ K : ℕ) (t : Fin K → ℝ)
    (w₁ w₂ : ℝ) (u : ImageSpace N₁ N₂ K) :
    discreteUlogObj (discreteNormLaplacian N₁ N₂ K t w₁ w₂) u =
      ∑ k : Fin K, discreteUlogObj (sliceLaplacian2D N₁ N₂ (t k) w₁ w₂) (sliceImage u k) := by
  rw [discreteUlogObj_eq_sum]
  simp_rw [discreteUlogObj_eq_sum]
  have hswap : ∀ i : Fin N₁,
      (∑ j : Fin N₂, ∑ k : Fin K, (discreteNormLaplacian N₁ N₂ K t w₁ w₂ u (i, j, k)) ^ 2) =
        ∑ k : Fin K, ∑ j : Fin N₂, (discreteNormLaplacian N₁ N₂ K t w₁ w₂ u (i, j, k)) ^ 2 :=
    fun _ ↦ Finset.sum_comm
  calc ∑ p : DiscreteGrid N₁ N₂ K, (discreteNormLaplacian N₁ N₂ K t w₁ w₂ u p) ^ 2
      = ∑ i : Fin N₁, ∑ j : Fin N₂, ∑ k : Fin K,
          (discreteNormLaplacian N₁ N₂ K t w₁ w₂ u (i, j, k)) ^ 2 := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Fintype.sum_prod_type]
    _ = ∑ k : Fin K, ∑ q : Fin N₁ × Fin N₂,
          (sliceLaplacian2D N₁ N₂ (t k) w₁ w₂ (sliceImage u k) q) ^ 2 := by
        simp_rw [hswap]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        simp [discreteNormLaplacian_apply, sliceLaplacian2D_apply, sliceImage_apply]

/-- Time-decoupling equivalence for discrete ULoG minimization: `uBar` minimizes
`discreteUlogObj (discreteNormLaplacian ...)` over `discreteTube uLow uUpp` if and only if each
scale slice `sliceImage uBar k` independently minimizes the 2D bounded linear least-squares problem
at scale `k`. -/
theorem isDiscreteULoGMinimizer_discreteNormLaplacian_iff_forall_slice (N₁ N₂ K : ℕ)
    (t : Fin K → ℝ) (w₁ w₂ : ℝ) (uLow uUpp : DiscreteGrid N₁ N₂ K → ℝ)
    (uBar : ImageSpace N₁ N₂ K) :
    IsDiscreteULoGMinimizer (discreteNormLaplacian N₁ N₂ K t w₁ w₂) uLow uUpp uBar ↔
      ∀ k : Fin K, IsDiscreteULoGMinimizer (sliceLaplacian2D N₁ N₂ (t k) w₁ w₂)
        (fun q ↦ uLow (q.1, q.2, k)) (fun q ↦ uUpp (q.1, q.2, k)) (sliceImage uBar k) := by
  classical
  constructor
  · rintro ⟨huBar_mem, huBar_min⟩ k₀
    refine ⟨fun q ↦ huBar_mem (q.1, q.2, k₀), fun v hv ↦ ?_⟩
    let u : ImageSpace N₁ N₂ K := WithLp.toLp 2 fun p ↦
      if p.2.2 = k₀ then v (p.1, p.2.1) else uBar p
    have hu_mem : u ∈ discreteTube uLow uUpp := fun ⟨i, j, k⟩ ↦ by
      dsimp only [u, PiLp.toLp_apply]
      split_ifs with hk
      · subst hk; exact hv (i, j)
      · exact huBar_mem (i, j, k)
    have hle := huBar_min u hu_mem
    rw [discreteUlogObj_discreteNormLaplacian_eq_sum_slice,
      discreteUlogObj_discreteNormLaplacian_eq_sum_slice] at hle
    have hother : ∀ k : Fin K, k ≠ k₀ → sliceImage u k = sliceImage uBar k := fun k hk ↦ by
      ext q; simp [u, sliceImage_apply, hk]
    have hk₀ : sliceImage u k₀ = v := by ext q; simp [u, sliceImage_apply]
    have hsum_split : ∀ g : Fin K → ℝ, ∑ k : Fin K, g k =
        g k₀ + ∑ k ∈ Finset.univ.erase k₀, g k := fun g ↦
      (Finset.add_sum_erase Finset.univ g (Finset.mem_univ k₀)).symm
    rw [hsum_split, hsum_split] at hle
    have hrest : ∑ k ∈ Finset.univ.erase k₀,
          discreteUlogObj (sliceLaplacian2D N₁ N₂ (t k) w₁ w₂) (sliceImage u k) =
        ∑ k ∈ Finset.univ.erase k₀,
          discreteUlogObj (sliceLaplacian2D N₁ N₂ (t k) w₁ w₂) (sliceImage uBar k) :=
      Finset.sum_congr rfl fun k hk ↦ by
        rw [hother k (Finset.ne_of_mem_erase hk)]
    rw [hk₀, hrest] at hle
    linarith
  · intro hslice
    refine ⟨fun ⟨i, j, k⟩ ↦ (hslice k).1 (i, j), fun u hu ↦ ?_⟩
    rw [discreteUlogObj_discreteNormLaplacian_eq_sum_slice,
      discreteUlogObj_discreteNormLaplacian_eq_sum_slice]
    exact Finset.sum_le_sum fun k _ ↦ (hslice k).2 (sliceImage u k) fun q ↦ hu (q.1, q.2, k)

end DiscreteULoG

/-! ### 2. Repaired Huber Norm, Variational Maximization, & Primal Nesterov Smoothing -/

section HuberNorm

section

variable {E : Type*} [NormedAddCommGroup E]

/-- Huber loss on a normed space: `‖v‖ - μ / 2` for `μ ≤ ‖v‖` and `‖v‖ ^ 2 / (2 * μ)` for
`‖v‖ < μ`. -/
noncomputable def huberNorm (μ : ℝ) (v : E) : ℝ :=
  if μ ≤ ‖v‖ then ‖v‖ - μ / 2 else ‖v‖ ^ 2 / (2 * μ)

/-- Definitional unfolding of `Papers.«arxiv-2307.15489».huberNorm`. -/
theorem huberNorm_def (μ : ℝ) (v : E) :
    huberNorm μ v = if μ ≤ ‖v‖ then ‖v‖ - μ / 2 else ‖v‖ ^ 2 / (2 * μ) := rfl

/-- Linear regime formula for `Papers.«arxiv-2307.15489».huberNorm` when `μ ≤ ‖v‖`. -/
theorem huberNorm_of_le_norm {μ : ℝ} {v : E} (h : μ ≤ ‖v‖) : huberNorm μ v = ‖v‖ - μ / 2 := by
  rw [huberNorm_def, ite_eq_left_iff.mpr fun h' ↦ absurd h h']

/-- Quadratic regime formula for `Papers.«arxiv-2307.15489».huberNorm` when `‖v‖ < μ`. -/
theorem huberNorm_of_norm_lt {μ : ℝ} {v : E} (h : ‖v‖ < μ) :
    huberNorm μ v = ‖v‖ ^ 2 / (2 * μ) := by
  rw [huberNorm_def, ite_eq_right_iff.mpr fun h' ↦ absurd h' (not_le.mpr h)]

/-- Closed quadratic regime formula `huberNorm μ v = ‖v‖ ^ 2 / (2 * μ)` for `0 < μ`,
`‖v‖ ≤ μ`. -/
theorem huberNorm_of_norm_le {μ : ℝ} {v : E} (hμ : 0 < μ) (h : ‖v‖ ≤ μ) :
    huberNorm μ v = ‖v‖ ^ 2 / (2 * μ) := by
  rcases h.eq_or_lt with heq | hlt
  · rw [huberNorm_of_le_norm heq.symm.le, heq]; field_simp [hμ.ne']; ring
  · exact huberNorm_of_norm_lt hlt

/-- Symmetry `huberNorm μ (-v) = huberNorm μ v`. -/
@[simp, grind =]
theorem huberNorm_neg (μ : ℝ) (v : E) : huberNorm μ (-v) = huberNorm μ v := by
  simp [huberNorm_def]

/-- Vanishing at zero `huberNorm μ 0 = 0` when `0 < μ`. -/
@[simp, grind =]
theorem huberNorm_zero {μ : ℝ} (hμ : 0 < μ) : huberNorm μ (0 : E) = 0 := by
  rw [huberNorm_of_norm_lt (by simpa using hμ), norm_zero]; simp

/-- Nonnegativity of `Papers.«arxiv-2307.15489».huberNorm` for `0 < μ`. -/
theorem huberNorm_nonneg {μ : ℝ} (hμ : 0 < μ) (v : E) : 0 ≤ huberNorm μ v := by
  by_cases hv : μ ≤ ‖v‖
  · rw [huberNorm_of_le_norm hv]; linarith
  · rw [huberNorm_of_norm_lt (not_le.mp hv)]; positivity

/-- Upper bound `huberNorm μ v ≤ ‖v‖` for `0 < μ`. -/
theorem huberNorm_le_norm {μ : ℝ} (hμ : 0 < μ) (v : E) : huberNorm μ v ≤ ‖v‖ := by
  by_cases hv : μ ≤ ‖v‖
  · rw [huberNorm_of_le_norm hv]; linarith
  · rw [huberNorm_of_norm_lt (not_le.mp hv)]
    exact (div_le_iff₀ (by positivity)).mpr (by nlinarith [norm_nonneg v, not_le.mp hv])

/-- Uniform gap bound `‖v‖ ≤ huberNorm μ v + μ / 2` for `0 < μ`. -/
theorem norm_le_huberNorm_add {μ : ℝ} (hμ : 0 < μ) (v : E) : ‖v‖ ≤ huberNorm μ v + μ / 2 := by
  by_cases hv : μ ≤ ‖v‖
  · rw [huberNorm_of_le_norm hv]; linarith
  · rw [huberNorm_of_norm_lt (not_le.mp hv), ← sub_nonneg]
    rw [show ‖v‖ ^ 2 / (2 * μ) + μ / 2 - ‖v‖ = (‖v‖ - μ) ^ 2 / (2 * μ) by
      field_simp [hμ.ne']; ring]
    positivity

end

/-- On `ℝ`, `Papers.«arxiv-2307.15489».huberNorm μ x` agrees with
`VariationalAnalysis.huberLoss μ x` for `0 < μ`. -/
theorem huberNorm_real_eq_huberLoss {μ : ℝ} (hμ : 0 < μ) (x : ℝ) :
    huberNorm μ x = VariationalAnalysis.huberLoss μ x := by
  by_cases hx : |x| ≤ μ
  · rw [VariationalAnalysis.huberLoss_of_abs_le hx, huberNorm_of_norm_le hμ (by simpa using hx)]
    simp
  · have hlt : μ < |x| := lt_of_not_ge hx
    rw [VariationalAnalysis.huberLoss_of_lt_abs hlt, huberNorm_of_le_norm (by simpa using hlt.le)]
    simp

/-- On any normed additive group `E`, `huberNorm μ v` equals the scalar Huber loss
`VariationalAnalysis.huberLoss μ ‖v‖` for `0 < μ`. -/
theorem huberNorm_eq_huberLoss_norm {E : Type*} [NormedAddCommGroup E] {μ : ℝ} (hμ : 0 < μ)
    (v : E) : huberNorm μ v = VariationalAnalysis.huberLoss μ ‖v‖ := by
  rw [← huberNorm_real_eq_huberLoss hμ ‖v‖, huberNorm_def, huberNorm_def,
    Real.norm_of_nonneg (norm_nonneg v)]

private noncomputable def huberScalar (μ t : ℝ) : ℝ :=
  if μ ≤ t then t - μ / 2 else t ^ 2 / (2 * μ)

private lemma huberScalar_tangent_le {μ : ℝ} (hμ : 0 < μ) {u t : ℝ} :
    (if μ ≤ u then (1 : ℝ) else u / μ) * (t - u) ≤ huberScalar μ t - huberScalar μ u := by
  by_cases hu : μ ≤ u <;> by_cases htμ : μ ≤ t <;> simp only [huberScalar, hu, htμ, ↓reduceIte]
  · linarith
  · have hdiff : t ^ 2 / (2 * μ) - (u - μ / 2) - 1 * (t - u) = (t - μ) ^ 2 / (2 * μ) := by
      field_simp [hμ.ne']; ring
    linarith [show 0 ≤ (t - μ) ^ 2 / (2 * μ) by positivity]
  · have h1 : 0 ≤ (1 - u / μ) * (t - μ) :=
      mul_nonneg (sub_nonneg.mpr ((div_le_one hμ).mpr (not_le.mp hu).le)) (sub_nonneg.mpr htμ)
    have hdiff : t - μ / 2 - u ^ 2 / (2 * μ) - u / μ * (t - u) =
        (1 - u / μ) * (t - μ) + (u - μ) ^ 2 / (2 * μ) := by field_simp [hμ.ne']; ring
    linarith [show 0 ≤ (u - μ) ^ 2 / (2 * μ) by positivity]
  · have hdiff : t ^ 2 / (2 * μ) - u ^ 2 / (2 * μ) - u / μ * (t - u) =
        (t - u) ^ 2 / (2 * μ) := by field_simp [hμ.ne']; ring
    linarith [show 0 ≤ (t - u) ^ 2 / (2 * μ) by positivity]

/-- Global convexity of `Papers.«arxiv-2307.15489».huberNorm μ` on any real normed space when
`0 < μ`. -/
theorem convexOn_huberNorm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : ℝ} (hμ : 0 < μ) : ConvexOn ℝ Set.univ (huberNorm (E := E) μ) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  change huberScalar μ ‖a • x + b • y‖ ≤ a * huberScalar μ ‖x‖ + b * huberScalar μ ‖y‖
  have htri : ‖a • x + b • y‖ ≤ a * ‖x‖ + b * ‖y‖ :=
    (norm_add_le _ _).trans_eq (by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb])
  let u := a * ‖x‖ + b * ‖y‖
  let d := if μ ≤ u then (1 : ℝ) else u / μ
  have hmono : huberScalar μ ‖a • x + b • y‖ ≤ huberScalar μ u := by
    have htan0 := huberScalar_tangent_le hμ (u := ‖a • x + b • y‖) (t := u)
    have hd0 : 0 ≤ if μ ≤ ‖a • x + b • y‖ then (1 : ℝ) else ‖a • x + b • y‖ / μ := by
      split_ifs <;> positivity
    linarith [mul_nonneg hd0 (sub_nonneg.mpr htri)]
  have hcomb := add_le_add
    (mul_le_mul_of_nonneg_left (huberScalar_tangent_le hμ (u := u) (t := ‖x‖)) ha)
    (mul_le_mul_of_nonneg_left (huberScalar_tangent_le hμ (u := u) (t := ‖y‖)) hb)
  have hzero : a * (d * (‖x‖ - u)) + b * (d * (‖y‖ - u)) = 0 := by
    calc a * (d * (‖x‖ - u)) + b * (d * (‖y‖ - u)) = d * (u - (a + b) * u) := by ring
      _ = 0 := by rw [hab]; ring
  have heq : a * (huberScalar μ ‖x‖ - huberScalar μ u) +
      b * (huberScalar μ ‖y‖ - huberScalar μ u) =
      a * huberScalar μ ‖x‖ + b * huberScalar μ ‖y‖ - (a + b) * huberScalar μ u := by ring
  rw [heq, hab, one_mul] at hcomb; linarith

/-- Global continuity of `Papers.«arxiv-2307.15489».huberNorm μ` on any normed additive group when
`0 < μ`. -/
theorem continuous_huberNorm {E : Type*} [NormedAddCommGroup E] {μ : ℝ} (hμ : 0 < μ) :
    Continuous (huberNorm (E := E) μ) := by
  have hscalar : Continuous (huberScalar μ) := by
    refine Continuous.if (fun t ht ↦ ?_) (by fun_prop) (by fun_prop)
    have hfr : t ∈ frontier (Ici μ) := ht
    rw [frontier_Ici, mem_singleton_iff] at hfr
    rw [hfr]; field_simp [hμ.ne']; ring
  exact hscalar.comp continuous_norm

/-- Piecewise function using `+ μ / 2` in place of `- μ / 2` on the linear branch `μ ≤ ‖v‖`. -/
noncomputable def preprintHuber {E : Type*} [NormedAddCommGroup E] (μ : ℝ) (v : E) : ℝ :=
  if μ ≤ ‖v‖ then ‖v‖ + μ / 2 else ‖v‖ ^ 2 / (2 * μ)

/-- Definitional unfolding of `Papers.«arxiv-2307.15489».preprintHuber`. -/
theorem preprintHuber_def {E : Type*} [NormedAddCommGroup E] (μ : ℝ) (v : E) :
    preprintHuber μ v = if μ ≤ ‖v‖ then ‖v‖ + μ / 2 else ‖v‖ ^ 2 / (2 * μ) := rfl

/-- Counterexample showing that `preprintHuber μ` fails continuity at every `v : E` with `‖v‖ = μ`
when `0 < μ` (jump discontinuity of size `μ` from `μ / 2` to `3 * μ / 2`). -/
theorem erratum_preprintHuber_not_continuousAt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {μ : ℝ} (hμ : 0 < μ) {v : E} (hv : ‖v‖ = μ) :
    ¬ ContinuousAt (preprintHuber (E := E) μ) v := by
  intro hcont
  have hsmul : ContinuousAt (fun c : ℝ ↦ c • v) 1 :=
    (continuous_id.smul continuous_const).continuousAt
  have hcomp : ContinuousAt (fun c : ℝ ↦ preprintHuber μ (c • v)) 1 :=
    hcont.comp_of_eq hsmul (one_smul ℝ v)
  have htend1 : Tendsto (fun c : ℝ ↦ preprintHuber μ (c • v)) (𝓝[<] (1 : ℝ))
      (𝓝 (preprintHuber μ v)) := by
    have ht := hcomp.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[<] (1 : ℝ) ≤ 𝓝 1)
    rwa [one_smul] at ht
  have hev : (fun c : ℝ ↦ preprintHuber μ (c • v)) =ᶠ[𝓝[<] (1 : ℝ)]
      fun c ↦ (c * μ) ^ 2 / (2 * μ) := by
    filter_upwards [Ioo_mem_nhdsLT one_pos] with c ⟨hc0, hc1⟩
    have hnorm : ‖c • v‖ = c * μ := by
      rw [norm_smul, Real.norm_of_nonneg hc0.le, hv]
    have hlt : ‖c • v‖ < μ := by
      rw [hnorm]
      nlinarith
    rw [preprintHuber_def, ite_eq_right (not_le.mpr hlt), hnorm]
  have htend2 : Tendsto (fun c : ℝ ↦ (c * μ) ^ 2 / (2 * μ)) (𝓝[<] (1 : ℝ)) (𝓝 (μ / 2)) := by
    have hc : ContinuousAt (fun c : ℝ ↦ (c * μ) ^ 2 / (2 * μ)) 1 := by fun_prop
    have h1 : (1 * μ) ^ 2 / (2 * μ) = μ / 2 := by
      field_simp [hμ.ne']
    rw [← h1]
    exact hc.tendsto.mono_left nhdsWithin_le_nhds
  have heq : preprintHuber μ v = μ / 2 :=
    tendsto_nhds_unique htend1 (htend2.congr' hev.symm)
  have hge : μ ≤ ‖v‖ := hv.symm.le
  rw [preprintHuber_def, ite_eq_left hge, hv] at heq
  linarith

end HuberNorm

section HuberInnerProduct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma hasFDerivAt_of_quadratic_sandwich {f : E → ℝ} {g : E → E} {C : ℝ} (hC : 0 ≤ C)
    (hsand : ∀ x y : E, 0 ≤ f y - f x - ⟪g x, y - x⟫_ℝ ∧
      f y - f x - ⟪g x, y - x⟫_ℝ ≤ C * ‖y - x‖ ^ 2) (x : E) :
    HasFDerivAt f (innerSL ℝ (g x)) x := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  refine Asymptotics.isLittleO_iff.2 fun c hc ↦ ?_
  rcases eq_or_lt_of_le hC with rfl | hCpos
  · filter_upwards with h
    have hs := hsand x (x + h); simp only [add_sub_cancel_left, zero_mul] at hs
    rw [innerSL_apply_apply, Real.norm_of_nonneg hs.1]
    exact hs.2.trans (mul_nonneg hc.le (norm_nonneg h))
  · filter_upwards [Metric.ball_mem_nhds (0 : E) (div_pos hc hCpos)] with h hh
    rw [mem_ball_zero_iff] at hh
    have hs := hsand x (x + h); simp only [add_sub_cancel_left] at hs
    rw [innerSL_apply_apply, Real.norm_of_nonneg hs.1]
    have hch : C * ‖h‖ ≤ c := by have := (lt_div_iff₀' hCpos).mp hh; linarith
    calc f (x + h) - f x - ⟪g x, h⟫_ℝ ≤ C * ‖h‖ ^ 2 := hs.2
      _ = (C * ‖h‖) * ‖h‖ := by ring
      _ ≤ c * ‖h‖ := mul_le_mul_of_nonneg_right hch (norm_nonneg h)

/-- Dual variational norm identity `‖v‖ = max_{w ∈ closedBall 0 1} ⟪v, w⟫_ℝ` in any real inner
product space. -/
theorem norm_eq_isGreatest_inner_closedBall (v : E) :
    IsGreatest ((fun w : E ↦ ⟪v, w⟫_ℝ) '' Metric.closedBall 0 1) ‖v‖ := by
  constructor
  · by_cases hv : v = 0
    · exact ⟨0, Metric.mem_closedBall_self zero_le_one, by simp [hv]⟩
    · have hpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
      refine ⟨‖v‖⁻¹ • v, ?_, ?_⟩
      · rw [mem_closedBall_zero_iff, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne']
      · dsimp only; rw [real_inner_smul_right, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
          inv_mul_cancel₀ hpos.ne', one_mul]
  · rintro _ ⟨w, hw, rfl⟩
    rw [mem_closedBall_zero_iff] at hw
    exact (real_inner_le_norm v w).trans (mul_le_of_le_one_right (norm_nonneg v) hw)

/-- Explicit attainment of `Papers.«arxiv-2307.15489».huberNorm μ v` at
`TauCeti.projClosedBall 0 1 (μ⁻¹ • v)` for `0 < μ`. -/
theorem huberNorm_eq_inner_projClosedBall {μ : ℝ} (hμ : 0 < μ) (v : E) :
    huberNorm μ v =
      ⟪v, TauCeti.projClosedBall (0 : E) 1 (μ⁻¹ • v)⟫_ℝ -
        (μ / 2) * ‖TauCeti.projClosedBall (0 : E) 1 (μ⁻¹ • v)‖ ^ 2 := by
  have hnorm_smul : ‖μ⁻¹ • v‖ = μ⁻¹ * ‖v‖ := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hμ.le)]
  by_cases hv : ‖v‖ ≤ μ
  · have hle : ‖μ⁻¹ • v - 0‖ ≤ 1 := by rw [sub_zero, hnorm_smul, inv_mul_le_iff₀ hμ]; linarith
    rw [TauCeti.projClosedBall_of_norm_sub_le hle, huberNorm_of_norm_le hμ hv,
      real_inner_smul_right, real_inner_self_eq_norm_sq, hnorm_smul]
    field_simp [hμ.ne']; ring
  · have hlt : μ < ‖v‖ := lt_of_not_ge hv
    have hvpos : 0 < ‖v‖ := hμ.trans hlt
    have hgt : 1 < ‖μ⁻¹ • v - 0‖ := by rw [sub_zero, hnorm_smul, lt_inv_mul_iff₀ hμ]; linarith
    rw [TauCeti.projClosedBall_of_lt_norm_sub hgt, huberNorm_of_le_norm hlt.le]
    have hvec : (0 : E) + (1 / ‖μ⁻¹ • v - 0‖) • (μ⁻¹ • v - 0) = ‖v‖⁻¹ • v := by
      rw [zero_add, sub_zero, hnorm_smul, smul_smul]; congr 1; field_simp [hμ.ne', hvpos.ne']
    rw [hvec, real_inner_smul_right, real_inner_self_eq_norm_sq, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hvpos.le), inv_mul_cancel₀ hvpos.ne', one_pow,
      mul_one, sq, ← mul_assoc, inv_mul_cancel₀ hvpos.ne', one_mul]

/-- Variational maximization characterization: for `0 < μ` on any real inner product space `E`,
`huberNorm μ v` is the maximum of `⟪v, w⟫_ℝ - (μ / 2) * ‖w‖ ^ 2` over `Metric.closedBall 0 1`. -/
theorem isGreatest_huberNorm {μ : ℝ} (hμ : 0 < μ) (v : E) :
    IsGreatest ((fun w : E ↦ ⟪v, w⟫_ℝ - (μ / 2) * ‖w‖ ^ 2) '' Metric.closedBall 0 1)
      (huberNorm μ v) := by
  refine ⟨⟨TauCeti.projClosedBall (0 : E) 1 (μ⁻¹ • v),
    TauCeti.mem_closedBall_projClosedBall zero_le_one _,
    (huberNorm_eq_inner_projClosedBall hμ v).symm⟩, ?_⟩
  rintro _ ⟨w, hw, rfl⟩
  rw [mem_closedBall_zero_iff] at hw
  have hcs : ⟪v, w⟫_ℝ - (μ / 2) * ‖w‖ ^ 2 ≤ ‖v‖ * ‖w‖ - (μ / 2) * ‖w‖ ^ 2 := by
    linarith [real_inner_le_norm v w]
  by_cases hv : μ ≤ ‖v‖
  · rw [huberNorm_of_le_norm hv]
    have hdiff : ‖v‖ - μ / 2 - (‖v‖ * ‖w‖ - (μ / 2) * ‖w‖ ^ 2) =
        (‖v‖ - μ) * (1 - ‖w‖) + (μ / 2) * (1 - ‖w‖) ^ 2 := by ring
    linarith [add_nonneg (mul_nonneg (sub_nonneg.mpr hv) (sub_nonneg.mpr hw))
      (show 0 ≤ (μ / 2) * (1 - ‖w‖) ^ 2 by positivity)]
  · rw [huberNorm_of_norm_lt (not_le.mp hv)]
    have hdiff : ‖v‖ ^ 2 / (2 * μ) - (‖v‖ * ‖w‖ - (μ / 2) * ‖w‖ ^ 2) =
        (μ / 2) * (‖w‖ - ‖v‖ / μ) ^ 2 := by field_simp [hμ.ne']; ring
    linarith [show 0 ≤ (μ / 2) * (‖w‖ - ‖v‖ / μ) ^ 2 by positivity]

private lemma huberNorm_bregman_sandwich {μ : ℝ} (hμ : 0 < μ) (x y : E) :
    0 ≤ huberNorm μ y - huberNorm μ x -
        ⟪TauCeti.projClosedBall (0 : E) 1 (μ⁻¹ • x), y - x⟫_ℝ ∧
      huberNorm μ y - huberNorm μ x -
          ⟪TauCeti.projClosedBall (0 : E) 1 (μ⁻¹ • x), y - x⟫_ℝ ≤
        μ⁻¹ / 2 * ‖y - x‖ ^ 2 := by
  let gx := TauCeti.projClosedBall (0 : E) 1 (μ⁻¹ • x)
  let gy := TauCeti.projClosedBall (0 : E) 1 (μ⁻¹ • y)
  have hx_eq := huberNorm_eq_inner_projClosedBall hμ x
  have hy_eq := huberNorm_eq_inner_projClosedBall hμ y
  have hy_ge : ⟪y, gx⟫_ℝ - (μ / 2) * ‖gx‖ ^ 2 ≤ huberNorm μ y :=
    (isGreatest_huberNorm hμ y).2 ⟨gx, TauCeti.mem_closedBall_projClosedBall zero_le_one _, rfl⟩
  have hlow : 0 ≤ huberNorm μ y - huberNorm μ x - ⟪gx, y - x⟫_ℝ := by
    rw [show ⟪gx, y - x⟫_ℝ = ⟪y, gx⟫_ℝ - ⟪x, gx⟫_ℝ by rw [← inner_sub_left, real_inner_comm]]
    linarith
  have hvi : ⟪x - μ • gx, gy - gx⟫_ℝ ≤ 0 := by
    have hproj := TauCeti.inner_sub_projClosedBall_nonpos (0 : E) 1 (μ⁻¹ • x)
      (TauCeti.mem_closedBall_projClosedBall zero_le_one (μ⁻¹ • y))
    rw [show x - μ • gx = μ • (μ⁻¹ • x - gx) by rw [smul_sub, smul_inv_smul₀ hμ.ne'],
      real_inner_smul_left]
    exact mul_nonpos_of_nonneg_of_nonpos hμ.le hproj
  have hexp : huberNorm μ y - huberNorm μ x - ⟪gx, y - x⟫_ℝ =
      ⟪y - x, gy - gx⟫_ℝ + ⟪x - μ • gx, gy - gx⟫_ℝ - (μ / 2) * ‖gy - gx‖ ^ 2 := by
    have hsq : ‖gy‖ ^ 2 = ‖gy - gx‖ ^ 2 + 2 * ⟪gy - gx, gx⟫_ℝ + ‖gx‖ ^ 2 := by
      simpa only [sub_add_cancel] using norm_add_sq_real (gy - gx) gx
    rw [hx_eq, hy_eq]; change _ = _; rw [hsq]
    have h1 : ⟪y - x, gy - gx⟫_ℝ + ⟪x - μ • gx, gy - gx⟫_ℝ =
        ⟪y, gy - gx⟫_ℝ - μ * ⟪gx, gy - gx⟫_ℝ := by
      rw [inner_sub_left, inner_sub_left, real_inner_smul_left]; ring
    rw [h1, inner_sub_right, inner_sub_right, inner_sub_right, inner_sub_left,
      real_inner_comm gy gx, real_inner_comm gx y, real_inner_comm x gx]; ring
  have hsq_comp : ⟪y - x, gy - gx⟫_ℝ - (μ / 2) * ‖gy - gx‖ ^ 2 =
      μ⁻¹ / 2 * ‖y - x‖ ^ 2 - (μ / 2) * ‖(gy - gx) - μ⁻¹ • (y - x)‖ ^ 2 := by
    rw [norm_sub_sq_real (gy - gx) (μ⁻¹ • (y - x)), norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hμ.le), real_inner_smul_right,
      real_inner_comm (gy - gx) (y - x)]
    field_simp [hμ.ne']; ring
  exact ⟨hlow, by linarith [show 0 ≤ (μ / 2) * ‖(gy - gx) - μ⁻¹ • (y - x)‖ ^ 2 by positivity]⟩

/-- For `0 < μ`, `Papers.«arxiv-2307.15489».huberNorm μ` is `μ⁻¹`-smooth in the sense of
`TauCeti.HasLipschitzGrad`, with gradient `v ↦ TauCeti.projClosedBall 0 1 (μ⁻¹ • v)`. -/
theorem hasLipschitzGrad_huberNorm {μ : ℝ} (hμ : 0 < μ) :
    TauCeti.HasLipschitzGrad μ⁻¹ (huberNorm (E := E) μ)
      (fun v ↦ TauCeti.projClosedBall (0 : E) 1 (μ⁻¹ • v)) := by
  refine ⟨inv_nonneg.mpr hμ.le,
    hasFDerivAt_of_quadratic_sandwich (div_nonneg (inv_nonneg.mpr hμ.le) zero_le_two)
      (huberNorm_bregman_sandwich hμ), fun x y ↦ ?_⟩
  calc ‖TauCeti.projClosedBall (0 : E) 1 (μ⁻¹ • x) -
          TauCeti.projClosedBall (0 : E) 1 (μ⁻¹ • y)‖
      ≤ ‖μ⁻¹ • x - μ⁻¹ • y‖ :=
        TauCeti.norm_projClosedBall_sub_projClosedBall_le 0 zero_le_one (μ⁻¹ • x) (μ⁻¹ • y)
    _ = μ⁻¹ * ‖x - y‖ := by
        rw [← smul_sub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hμ.le)]

end HuberInnerProduct

/-- Counterexample showing that `preprintHuber μ v` disagrees with the unit-ball variational
maximum `sSup ((fun w ↦ ⟪v, w⟫_ℝ - (μ / 2) * ‖w‖ ^ 2) '' closedBall 0 1)` whenever `0 < μ` and
`μ ≤ ‖v‖`. -/
theorem erratum_preprintHuber_ne_max {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {μ : ℝ} (hμ : 0 < μ) {v : E} (hv : μ ≤ ‖v‖) :
    preprintHuber μ v ≠
      sSup ((fun w : E ↦ ⟪v, w⟫_ℝ - (μ / 2) * ‖w‖ ^ 2) '' Metric.closedBall 0 1) := by
  rw [(isGreatest_huberNorm hμ v).csSup_eq, preprintHuber_def, ite_eq_left hv,
    huberNorm_of_le_norm hv]
  intro h
  linarith

section SmoothedPrimal

section

variable {κ : Type*} [Fintype κ] {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
  (A : H →L[ℝ] PiLp 2 (fun _ : κ ↦ EuclideanSpace ℝ (Fin 3)))

/-- Primal Nesterov-smoothed TV-ULoG objective `∑ p : κ, huberNorm μ ((A u) p)`. -/
noncomputable def smoothedPrimalObj (μ : ℝ) (u : H) : ℝ :=
  ∑ p : κ, huberNorm μ ((A u) p)

/-- Definitional unfolding of `Papers.«arxiv-2307.15489».smoothedPrimalObj`. -/
theorem smoothedPrimalObj_def (μ : ℝ) (u : H) :
    smoothedPrimalObj A μ u = ∑ p : κ, huberNorm μ ((A u) p) := rfl

/-- Global continuity of `Papers.«arxiv-2307.15489».smoothedPrimalObj A μ` for `0 < μ`. -/
theorem continuous_smoothedPrimalObj {μ : ℝ} (hμ : 0 < μ) : Continuous (smoothedPrimalObj A μ) := by
  have hc : Continuous (huberNorm (E := EuclideanSpace ℝ (Fin 3)) μ) := continuous_huberNorm hμ
  rw [show smoothedPrimalObj A μ = fun u ↦ ∑ p : κ, huberNorm μ ((A u) p) from
    funext (smoothedPrimalObj_def A μ)]
  fun_prop

/-- Global convexity of `Papers.«arxiv-2307.15489».smoothedPrimalObj A μ` on `H` for `0 < μ`. -/
theorem convexOn_smoothedPrimalObj {μ : ℝ} (hμ : 0 < μ) :
    ConvexOn ℝ Set.univ (smoothedPrimalObj A μ) := by
  refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
  simp only [smoothedPrimalObj_def, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun p _ ↦ ?_
  rw [show (A (a • u + b • v)) p = a • (A u) p + b • (A v) p by
    simp only [map_add, map_smul, PiLp.add_apply, PiLp.smul_apply]]
  exact (convexOn_huberNorm hμ).2 (mem_univ _) (mem_univ _) ha hb hab

/-- Dual supremum representation of `Papers.«arxiv-2307.15489».tvUlogObj`:
`tvUlogObj A u = max_{∀ p, ‖w p‖ ≤ 1} ⟪w, A u⟫_ℝ`. -/
theorem isGreatest_tvUlogObj_dual (u : H) :
    IsGreatest
      ((fun w : PiLp 2 (fun _ : κ ↦ EuclideanSpace ℝ (Fin 3)) ↦ ⟪w, A u⟫_ℝ) ''
        {w | ∀ p, ‖w p‖ ≤ 1})
      (tvUlogObj A u) := by
  classical
  let w0 : κ → EuclideanSpace ℝ (Fin 3) := fun p ↦
    if (A u) p = 0 then 0 else ‖(A u) p‖⁻¹ • (A u) p
  have hw0_mem : WithLp.toLp 2 w0 ∈
      {w : PiLp 2 (fun _ : κ ↦ EuclideanSpace ℝ (Fin 3)) | ∀ p, ‖w p‖ ≤ 1} := fun p ↦ by
    dsimp only [PiLp.toLp_apply, w0]
    split_ifs with hp
    · simp
    · have hpos : 0 < ‖(A u) p‖ := norm_pos_iff.mpr hp
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne']
  refine ⟨⟨WithLp.toLp 2 w0, hw0_mem, ?_⟩, ?_⟩
  · dsimp only; rw [PiLp.inner_apply, tvUlogObj_def]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    dsimp only [PiLp.toLp_apply, w0]
    split_ifs with hp
    · simp [hp]
    · have hpos : 0 < ‖(A u) p‖ := norm_pos_iff.mpr hp
      rw [real_inner_smul_left, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
        inv_mul_cancel₀ hpos.ne', one_mul]
  · rintro _ ⟨w, hw, rfl⟩
    dsimp only; rw [PiLp.inner_apply, tvUlogObj_def]
    exact Finset.sum_le_sum fun p _ ↦ (real_inner_le_norm (w p) ((A u) p)).trans
      (by simpa [one_mul] using mul_le_mul_of_nonneg_right (hw p) (norm_nonneg ((A u) p)))

/-- Primal Nesterov smoothing variational formula: for `0 < μ`, `smoothedPrimalObj A μ u` equals
the maximum over `{w | ∀ p, ‖w p‖ ≤ 1}` of `⟪w, A u⟫_ℝ - (μ / 2) * ‖w‖ ^ 2`. -/
theorem isGreatest_smoothedPrimalObj {μ : ℝ} (hμ : 0 < μ) (u : H) :
    IsGreatest
      ((fun w : PiLp 2 (fun _ : κ ↦ EuclideanSpace ℝ (Fin 3)) ↦
          ⟪w, A u⟫_ℝ - (μ / 2) * ‖w‖ ^ 2) '' {w | ∀ p, ‖w p‖ ≤ 1})
      (smoothedPrimalObj A μ u) := by
  let g : κ → EuclideanSpace ℝ (Fin 3) := fun p ↦
    TauCeti.projClosedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 (μ⁻¹ • (A u) p)
  have hg_mem : WithLp.toLp 2 g ∈
      {w : PiLp 2 (fun _ : κ ↦ EuclideanSpace ℝ (Fin 3)) | ∀ p, ‖w p‖ ≤ 1} := fun p ↦ by
    simpa only [PiLp.toLp_apply, sub_zero] using
      TauCeti.norm_projClosedBall_sub_le (c := (0 : EuclideanSpace ℝ (Fin 3))) zero_le_one
        (μ⁻¹ • (A u) p)
  have hdecomp : ∀ w : PiLp 2 (fun _ : κ ↦ EuclideanSpace ℝ (Fin 3)),
      ⟪w, A u⟫_ℝ - (μ / 2) * ‖w‖ ^ 2 =
        ∑ p : κ, (⟪(A u) p, w p⟫_ℝ - (μ / 2) * ‖w p‖ ^ 2) := fun w ↦ by
    rw [PiLp.inner_apply, PiLp.norm_sq_eq_of_L2, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun p _ ↦ by rw [real_inner_comm]
  constructor
  · refine ⟨WithLp.toLp 2 g, hg_mem, ?_⟩
    change ⟪WithLp.toLp 2 g, A u⟫_ℝ - (μ / 2) * ‖WithLp.toLp 2 g‖ ^ 2 = smoothedPrimalObj A μ u
    rw [hdecomp, smoothedPrimalObj_def]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    change ⟪(A u) p, g p⟫_ℝ - (μ / 2) * ‖g p‖ ^ 2 = huberNorm μ ((A u) p)
    exact (huberNorm_eq_inner_projClosedBall hμ ((A u) p)).symm
  · rintro _ ⟨w, hw, rfl⟩
    change ⟪w, A u⟫_ℝ - (μ / 2) * ‖w‖ ^ 2 ≤ smoothedPrimalObj A μ u
    rw [hdecomp, smoothedPrimalObj_def]
    exact Finset.sum_le_sum fun p _ ↦
      (isGreatest_huberNorm hμ ((A u) p)).2
        ⟨w p, by simpa [mem_closedBall_zero_iff] using hw p, rfl⟩

/-- Lower uniform Nesterov bound `smoothedPrimalObj A μ u ≤ tvUlogObj A u` for `0 < μ`. -/
theorem smoothedPrimalObj_le_tvUlogObj {μ : ℝ} (hμ : 0 < μ) (u : H) :
    smoothedPrimalObj A μ u ≤ tvUlogObj A u := by
  rw [smoothedPrimalObj_def, tvUlogObj_def]
  exact Finset.sum_le_sum fun p _ ↦ huberNorm_le_norm hμ ((A u) p)

/-- Upper uniform Nesterov approximation bound
`tvUlogObj A u ≤ smoothedPrimalObj A μ u + (μ / 2) * (Fintype.card κ : ℝ)` for `0 < μ`. -/
theorem tvUlogObj_le_smoothedPrimalObj_add {μ : ℝ} (hμ : 0 < μ) (u : H) :
    tvUlogObj A u ≤ smoothedPrimalObj A μ u + (μ / 2) * (Fintype.card κ : ℝ) := by
  rw [tvUlogObj_def, smoothedPrimalObj_def]
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun p _ ↦ norm_le_huberNorm_add hμ ((A u) p)
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum; linarith

end

section

variable {κ : Type*} [Fintype κ] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H] (A : H →L[ℝ] PiLp 2 (fun _ : κ ↦ EuclideanSpace ℝ (Fin 3)))

/-- Explicit gradient field `u ↦ A† (p ↦ projClosedBall 0 1 (μ⁻¹ • (A u) p))` of
`Papers.«arxiv-2307.15489».smoothedPrimalObj A μ`. -/
noncomputable def smoothedPrimalGrad (μ : ℝ) (u : H) : H :=
  A.adjoint (WithLp.toLp 2 fun p ↦
    TauCeti.projClosedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 (μ⁻¹ • (A u) p))

/-- Definitional unfolding of `Papers.«arxiv-2307.15489».smoothedPrimalGrad`. -/
theorem smoothedPrimalGrad_def (μ : ℝ) (u : H) :
    smoothedPrimalGrad A μ u =
      A.adjoint (WithLp.toLp 2 fun p ↦
        TauCeti.projClosedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 (μ⁻¹ • (A u) p)) := rfl

/-- `Papers.«arxiv-2307.15489».smoothedPrimalObj A μ` has `(‖A‖ ^ 2 / μ)`-Lipschitz gradient
`Papers.«arxiv-2307.15489».smoothedPrimalGrad A μ` when `0 < μ`. -/
theorem hasLipschitzGrad_smoothedPrimalObj {μ : ℝ} (hμ : 0 < μ) :
    TauCeti.HasLipschitzGrad (‖A‖ ^ 2 / μ) (smoothedPrimalObj A μ) (smoothedPrimalGrad A μ) := by
  let w : H → PiLp 2 (fun _ : κ ↦ EuclideanSpace ℝ (Fin 3)) := fun u ↦
    WithLp.toLp 2 fun p ↦ TauCeti.projClosedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 (μ⁻¹ • (A u) p)
  have hsand : ∀ u v : H, 0 ≤ smoothedPrimalObj A μ v - smoothedPrimalObj A μ u -
        ⟪smoothedPrimalGrad A μ u, v - u⟫_ℝ ∧
      smoothedPrimalObj A μ v - smoothedPrimalObj A μ u -
          ⟪smoothedPrimalGrad A μ u, v - u⟫_ℝ ≤ (‖A‖ ^ 2 / μ) / 2 * ‖v - u‖ ^ 2 := by
    intro u v
    have hinner : ⟪smoothedPrimalGrad A μ u, v - u⟫_ℝ =
        ∑ p : κ, ⟪TauCeti.projClosedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 (μ⁻¹ • (A u) p),
          (A v) p - (A u) p⟫_ℝ := by
      rw [smoothedPrimalGrad_def, ContinuousLinearMap.adjoint_inner_left, PiLp.inner_apply]
      exact Finset.sum_congr rfl fun p _ ↦ by simp [map_sub]
    rw [smoothedPrimalObj_def, smoothedPrimalObj_def, hinner, ← Finset.sum_sub_distrib,
      ← Finset.sum_sub_distrib]
    refine ⟨Finset.sum_nonneg fun p _ ↦ (huberNorm_bregman_sandwich hμ ((A u) p) ((A v) p)).1, ?_⟩
    calc ∑ p : κ, (huberNorm μ ((A v) p) - huberNorm μ ((A u) p) -
            ⟪TauCeti.projClosedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 (μ⁻¹ • (A u) p),
              (A v) p - (A u) p⟫_ℝ)
        ≤ ∑ p : κ, (μ⁻¹ / 2 * ‖(A v) p - (A u) p‖ ^ 2) :=
          Finset.sum_le_sum fun p _ ↦ (huberNorm_bregman_sandwich hμ ((A u) p) ((A v) p)).2
      _ = μ⁻¹ / 2 * ‖A (v - u)‖ ^ 2 := by
          rw [← Finset.mul_sum, PiLp.norm_sq_eq_of_L2]; simp [map_sub]
      _ ≤ μ⁻¹ / 2 * (‖A‖ * ‖v - u‖) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (A.le_opNorm _) 2)
            (by positivity)
      _ = (‖A‖ ^ 2 / μ) / 2 * ‖v - u‖ ^ 2 := by ring
  refine ⟨by positivity, hasFDerivAt_of_quadratic_sandwich (by positivity) hsand, fun u v ↦ ?_⟩
  have hw_sq : ‖w u - w v‖ ^ 2 ≤ (μ⁻¹ * ‖A (u - v)‖) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    calc ∑ p : κ, ‖w u p - w v p‖ ^ 2
        ≤ ∑ p : κ, ‖μ⁻¹ • (A u) p - μ⁻¹ • (A v) p‖ ^ 2 :=
          Finset.sum_le_sum fun p _ ↦ pow_le_pow_left₀ (norm_nonneg _)
            (TauCeti.norm_projClosedBall_sub_projClosedBall_le 0 zero_le_one _ _) 2
      _ = μ⁻¹ ^ 2 * ‖A (u - v)‖ ^ 2 := by
          rw [PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          rw [← smul_sub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hμ.le), mul_pow]
          simp [map_sub]
      _ = (μ⁻¹ * ‖A (u - v)‖) ^ 2 := by ring
  have hw_lip : ‖w u - w v‖ ≤ μ⁻¹ * ‖A (u - v)‖ :=
    (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hw_sq
  calc ‖smoothedPrimalGrad A μ u - smoothedPrimalGrad A μ v‖
      = ‖A.adjoint (w u - w v)‖ := by rw [smoothedPrimalGrad_def, smoothedPrimalGrad_def, ← map_sub]
    _ ≤ ‖A.adjoint‖ * ‖w u - w v‖ := A.adjoint.le_opNorm _
    _ = ‖A‖ * ‖w u - w v‖ := by rw [LinearIsometryEquiv.norm_map]
    _ ≤ ‖A‖ * (μ⁻¹ * (‖A‖ * ‖u - v‖)) :=
        mul_le_mul_of_nonneg_left
          (hw_lip.trans (mul_le_mul_of_nonneg_left (A.le_opNorm _) (by positivity)))
          (norm_nonneg _)
    _ = ‖A‖ ^ 2 / μ * ‖u - v‖ := by ring

end

section

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
  (A : EuclideanSpace ℝ ι →L[ℝ] PiLp 2 (fun _ : κ ↦ EuclideanSpace ℝ (Fin 3)))

/-- Optimality predicate for a tube-constrained minimizer of
`Papers.«arxiv-2307.15489».smoothedPrimalObj A μ`. -/
def IsSmoothedPrimalMinimizer (μ : ℝ) (uLow uUpp : ι → ℝ)
    (uBar : EuclideanSpace ℝ ι) : Prop :=
  uBar ∈ discreteTube uLow uUpp ∧
    ∀ u ∈ discreteTube uLow uUpp, smoothedPrimalObj A μ uBar ≤ smoothedPrimalObj A μ u

/-- Definitional unfolding of `Papers.«arxiv-2307.15489».IsSmoothedPrimalMinimizer`. -/
theorem isSmoothedPrimalMinimizer_def (μ : ℝ) (uLow uUpp : ι → ℝ)
    (uBar : EuclideanSpace ℝ ι) :
    IsSmoothedPrimalMinimizer A μ uLow uUpp uBar =
      (uBar ∈ discreteTube uLow uUpp ∧
        ∀ u ∈ discreteTube uLow uUpp, smoothedPrimalObj A μ uBar ≤ smoothedPrimalObj A μ u) := rfl

/-- Equivalence characterizing `Papers.«arxiv-2307.15489».IsSmoothedPrimalMinimizer`. -/
@[simp, grind =]
theorem isSmoothedPrimalMinimizer_iff (μ : ℝ) (uLow uUpp : ι → ℝ)
    (uBar : EuclideanSpace ℝ ι) :
    IsSmoothedPrimalMinimizer A μ uLow uUpp uBar ↔
      uBar ∈ discreteTube uLow uUpp ∧
        ∀ u ∈ discreteTube uLow uUpp, smoothedPrimalObj A μ uBar ≤ smoothedPrimalObj A μ u :=
  Iff.rfl

/-- Existence of a minimizer for the primal Nesterov-smoothed problem (`0 < μ`, `uLow ≤ uUpp`). -/
theorem exists_isSmoothedPrimalMinimizer {μ : ℝ} (hμ : 0 < μ) {uLow uUpp : ι → ℝ}
    (h : ∀ p, uLow p ≤ uUpp p) :
    ∃ uBar, IsSmoothedPrimalMinimizer A μ uLow uUpp uBar := by
  obtain ⟨uBar, huBar, hmin⟩ := (isCompact_discreteTube uLow uUpp).exists_isMinOn
    (nonempty_discreteTube_iff.mpr h) (continuous_smoothedPrimalObj A hμ).continuousOn
  exact ⟨uBar, huBar, fun u hu ↦ hmin hu⟩

/-- Suboptimality transfer: a `μ`-smoothed minimizer approximates the TV-ULoG minimum within
`(μ / 2) * (Fintype.card κ : ℝ)`. -/
theorem tvUlogObj_le_min_add_of_isSmoothedPrimalMin {μ : ℝ} (hμ : 0 < μ) {uLow uUpp : ι → ℝ}
    {uSm uStar : EuclideanSpace ℝ ι} (hSm : IsSmoothedPrimalMinimizer A μ uLow uUpp uSm)
    (hStar : uStar ∈ discreteTube uLow uUpp) :
    tvUlogObj A uSm ≤ tvUlogObj A uStar + (μ / 2) * (Fintype.card κ : ℝ) := by
  linarith [tvUlogObj_le_smoothedPrimalObj_add A hμ uSm, hSm.2 uStar hStar,
    smoothedPrimalObj_le_tvUlogObj A hμ uStar]

/-- Fast gradient projection $O(1 / k^2)$ convergence rate for `smoothedPrimalObj A μ` over
`discreteTube uLow uUpp` with any step length `0 < β` satisfying `(β : ℝ) * (‖A‖ ^ 2 / μ) ≤ 1`. -/
theorem smoothedPrimalObj_fgpX_sub_le {uLow uUpp : ι → ℝ} (h : ∀ p, uLow p ≤ uUpp p)
    {μ : ℝ} (hμ : 0 < μ) {β : ℝ≥0} (hβ : 0 < β) (hβL : (β : ℝ) * (‖A‖ ^ 2 / μ) ≤ 1)
    (u₀ : EuclideanSpace ℝ ι) {uStar : EuclideanSpace ℝ ι}
    (huStar : uStar ∈ discreteTube uLow uUpp) {k : ℕ} (hk : 1 ≤ k) :
    fgpX (smoothedPrimalGrad A μ) (discreteTube uLow uUpp) β u₀ k ∈
        discreteTube uLow uUpp ∧
      smoothedPrimalObj A μ
          (fgpX (smoothedPrimalGrad A μ) (discreteTube uLow uUpp) β u₀ k) -
        smoothedPrimalObj A μ uStar ≤
        2 * ‖u₀ - uStar‖ ^ 2 / ((β : ℝ) * ((k : ℝ) + 1) ^ 2) :=
  fgp_sub_le (isClosed_discreteTube uLow uUpp) (convex_discreteTube uLow uUpp)
    (isConvexProj_discreteTube h) (convexOn_smoothedPrimalObj A hμ)
    (hasLipschitzGrad_smoothedPrimalObj A hμ) hβ hβL u₀ huStar hk

end

end SmoothedPrimal

end Papers.arxiv_2307_15489
