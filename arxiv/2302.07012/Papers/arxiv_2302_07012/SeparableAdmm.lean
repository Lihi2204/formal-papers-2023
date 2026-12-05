/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jasper M Everink, Yiqiu Dong, Martin S
   Andersen, "Sparse Bayesian inference with regularized Gaussian distributions *",
   arXiv:2302.07012, https://arxiv.org/abs/2302.07012, DOI:
   https://doi.org/10.1088/1361-6420/acf9c5. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.VariableMetricProx

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

/-!
# Separable ADMM Splitting, Gaussian Blur Operator, and MAP Equivalence

Separable Alternating Direction Method of Multipliers (ADMM) from Appendix A and one-dimensional
Gaussian deblurring and maximum a posteriori (MAP) equivalence from Sections 1 and 5.1 of Jasper M.
Everink, Yiqiu Dong, and Martin S. Andersen, *Sparse Bayesian Inference with Regularized Gaussian
Distributions* (`arXiv:2302.07012v1`).

## Main declarations

* `Papers.arxiv_2302_07012.separableCompositeObj`,
  `Papers.arxiv_2302_07012.consensusConstrainedObj`,
  `Papers.arxiv_2302_07012.isMin_separableCompositeObj_iff_consensus`: consensus splitting
  reformulation.
* `Papers.arxiv_2302_07012.isMin_sum_proxObj_iff_forall_block`,
  `Papers.arxiv_2302_07012.mem_variableMetricProxSet_indicator_iff_norm_le`,
  `Papers.arxiv_2302_07012.softThreshold`,
  `Papers.arxiv_2302_07012.variableMetricProx_smul_one_l1`: block
  decoupling, indicator Euclidean projection, and $\ell_1$ soft-thresholding optimality.
* `Papers.arxiv_2302_07012.admmPrimalMatrix`, `Papers.arxiv_2302_07012.admmPrimalRhs`,
  `Papers.arxiv_2302_07012.admmPrimalObj`, `Papers.arxiv_2302_07012.admmPrimalStep`,
  `Papers.arxiv_2302_07012.admmStep`, `Papers.arxiv_2302_07012.posDef_admmPrimalMatrix`,
  `Papers.arxiv_2302_07012.isMin_admmPrimalObj_iff_eq_inv`,
  `Papers.arxiv_2302_07012.admmPrimalStep_eq_inv`,
  `Papers.arxiv_2302_07012.isMin_separableCompositeObj_of_admmStep_eq_self`: scaled ADMM primal
  and
  fixed-point global optimality.
* `Papers.arxiv_2302_07012.gaussianBlurMatrix`,
  `Papers.arxiv_2302_07012.posDef_gaussianBlurMatrix`,
  `Papers.arxiv_2302_07012.det_gaussianBlurMatrix_ne_zero`,
  `Papers.arxiv_2302_07012.rank_gaussianBlurMatrix`,
  `Papers.arxiv_2302_07012.regLeastSquaresObj`, `Papers.arxiv_2302_07012.posteriorKernel`,
  `Papers.arxiv_2302_07012.isMin_regLeastSquares_iff_isMax_posteriorKernel`: Gaussian blur
  Toeplitz
  positive definiteness, full rank, and MAP equivalence.

## Source correspondence

Read against `main.tex` (`arXiv:2302.07012v1`):
* `\label{eq:MAP}`,
  `\label{eq:laplace_difference}`: `Papers.arxiv_2302_07012.regLeastSquaresObj`,
  `Papers.arxiv_2302_07012.posteriorKernel`,
  `Papers.arxiv_2302_07012.isMin_regLeastSquares_iff_isMax_posteriorKernel`.
* `\label{subsec:numex_reg}`: `Papers.arxiv_2302_07012.gaussianBlurMatrix`,
  `Papers.arxiv_2302_07012.posDef_gaussianBlurMatrix`,
  `Papers.arxiv_2302_07012.det_gaussianBlurMatrix_ne_zero`,
  `Papers.arxiv_2302_07012.rank_gaussianBlurMatrix`,
  `Papers.arxiv_2302_07012.posDef_gaussianBlurMatrix_128`.
* `\label{ap:algorithm}`, `\label{algo:ADMM}`:
  `Papers.arxiv_2302_07012.separableCompositeObj`,
  `Papers.arxiv_2302_07012.consensusConstrainedObj`,
  `Papers.arxiv_2302_07012.isMin_separableCompositeObj_iff_consensus`,
  `Papers.arxiv_2302_07012.isMin_sum_proxObj_iff_forall_block`,
  `Papers.arxiv_2302_07012.mem_variableMetricProxSet_indicator_iff_norm_le`,
  `Papers.arxiv_2302_07012.softThreshold`,
  `Papers.arxiv_2302_07012.variableMetricProx_smul_one_l1`,
  `Papers.arxiv_2302_07012.admmStep`, `Papers.arxiv_2302_07012.posDef_admmPrimalMatrix`,
  `Papers.arxiv_2302_07012.admmPrimalStep_eq_inv`,
  `Papers.arxiv_2302_07012.isMin_separableCompositeObj_of_admmStep_eq_self`.

## Formalization Notes

In `arXiv:2302.07012v1`, `\label{algo:ADMM}` writes $\vec{x}$ for the bound variable $\vec{z}$ on
line 3 and $\sigma / \rho$ on line 4 by carrying over $\sigma$ from the input list; under
`\label{def:regularized_Gaussian}`, the $\vec{y}_i$-update uses metric $M = \rho I$ (threshold
$\rho^{-1}$). Appendix A also writes $f_i : \mathbb{R}^{c_i} \to \mathbb{R}$ before specializing
$f_i$ to $+\infty$ set indicators; we use codomain `EReal`.
-/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set Topology
open scoped Matrix InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2302_07012

open ProbabilityTheory

section ConsensusReformulation
variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n] {k : ℕ} {c : Fin k → Type*}
  (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m)
/-- Separable composite objective `(1 / 2) * ‖A x - b‖ ^ 2 + ∑ i : Fin k, f i (L_i x)`. -/
def separableCompositeObj (L : ∀ i : Fin k, Matrix (c i) n ℝ)
    (f : ∀ i : Fin k, EuclideanSpace ℝ (c i) → EReal) (x : EuclideanSpace ℝ n) : EReal :=
  (((1 / 2 : ℝ) * ‖A.toEuclideanLin x - b‖ ^ 2 : ℝ) : EReal) +
    ∑ i : Fin k, f i ((L i).toEuclideanLin x)
theorem separableCompositeObj_def (L : ∀ i : Fin k, Matrix (c i) n ℝ) (f x) :
    separableCompositeObj A b L f x = (((1 / 2 : ℝ) * ‖A.toEuclideanLin x - b‖ ^ 2 : ℝ) : EReal) +
      ∑ i : Fin k, f i ((L i).toEuclideanLin x) := rfl
/-- Consensus-split objective `(1 / 2) * ‖A p.1 - b‖ ^ 2 + ∑ i : Fin k, f i (p.2 i)`. -/
def consensusConstrainedObj (f : ∀ i : Fin k, EuclideanSpace ℝ (c i) → EReal)
    (p : EuclideanSpace ℝ n × (∀ i : Fin k, EuclideanSpace ℝ (c i))) : EReal :=
  (((1 / 2 : ℝ) * ‖A.toEuclideanLin p.1 - b‖ ^ 2 : ℝ) : EReal) + ∑ i : Fin k, f i (p.2 i)
theorem consensusConstrainedObj_def (f : ∀ i : Fin k, EuclideanSpace ℝ (c i) → EReal) (p) :
    consensusConstrainedObj A b f p = (((1 / 2 : ℝ) * ‖A.toEuclideanLin p.1 - b‖ ^ 2 : ℝ) : EReal) +
      ∑ i : Fin k, f i (p.2 i) := rfl
@[simp] theorem consensusConstrainedObj_apply_toEuclideanLin (L : ∀ i : Fin k, Matrix (c i) n ℝ)
    (f : ∀ i : Fin k, EuclideanSpace ℝ (c i) → EReal) (x : EuclideanSpace ℝ n) :
    consensusConstrainedObj A b f (x, fun i ↦ (L i).toEuclideanLin x) =
      separableCompositeObj A b L f x := rfl
/-- Global-minimizer equivalence between `separableCompositeObj` and `consensusConstrainedObj`. -/
theorem isMin_separableCompositeObj_iff_consensus (L : ∀ i : Fin k, Matrix (c i) n ℝ)
    (f : ∀ i : Fin k, EuclideanSpace ℝ (c i) → EReal) (x : EuclideanSpace ℝ n) :
    (∀ x', separableCompositeObj A b L f x ≤ separableCompositeObj A b L f x') ↔
      ∃ y : ∀ i : Fin k, EuclideanSpace ℝ (c i), (∀ i, (L i).toEuclideanLin x - y i = 0) ∧
        ∀ (x' : EuclideanSpace ℝ n) (y' : ∀ i : Fin k, EuclideanSpace ℝ (c i)),
          (∀ i, (L i).toEuclideanLin x' - y' i = 0) →
          consensusConstrainedObj A b f (x, y) ≤ consensusConstrainedObj A b f (x', y') := by
  refine ⟨fun hmin ↦ ⟨fun i ↦ (L i).toEuclideanLin x, fun _ ↦ sub_self _, fun x' y' hy' ↦ ?_⟩,
    fun ⟨y, hy, hmin⟩ x' ↦ ?_⟩
  · rw [show y' = fun i ↦ (L i).toEuclideanLin x' from funext fun i ↦ (sub_eq_zero.mp (hy' i)).symm,
      consensusConstrainedObj_apply_toEuclideanLin, consensusConstrainedObj_apply_toEuclideanLin]
    exact hmin x'
  · have h := hmin x' (fun i ↦ (L i).toEuclideanLin x') (fun _ ↦ sub_self _)
    rwa [show y = fun i ↦ (L i).toEuclideanLin x from funext fun i ↦ (sub_eq_zero.mp (hy i)).symm,
      consensusConstrainedObj_apply_toEuclideanLin, consensusConstrainedObj_apply_toEuclideanLin]
      at h
end ConsensusReformulation

section ProximalSpecializations
private lemma posDef_smul_one {ι : Type*} [Finite ι] [DecidableEq ι] {σ : ℝ} (hσ : 0 < σ) :
    (σ • (1 : Matrix ι ι ℝ)).PosDef := by
  cases nonempty_fintype ι; rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨by simp [Matrix.IsHermitian], fun v hv ↦ ?_⟩; obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hv
  rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
  exact mul_pos hσ (Finset.sum_pos' (fun _ _ ↦ by simp only [star_trivial, mul_self_nonneg])
    ⟨i₀, Finset.mem_univ i₀, by simp only [star_trivial, mul_self_pos]; exact hi₀⟩)
private lemma finset_sum_ereal_ne_bot {α : Type*} (s : Finset α) {g : α → EReal}
    (hg : ∀ a ∈ s, g a ≠ ⊥) : ∑ a ∈ s, g a ≠ ⊥ :=
  Finset.sum_induction g (· ≠ ⊥) (fun _ _ ha hb ↦ EReal.add_ne_bot_iff.mpr ⟨ha, hb⟩)
    EReal.zero_ne_bot hg
private lemma finset_sum_ereal_ne_top {α : Type*} (s : Finset α) {g : α → EReal}
    (hg : ∀ a ∈ s, g a ≠ ⊤) : ∑ a ∈ s, g a ≠ ⊤ :=
  Finset.sum_induction g (· ≠ ⊤) (fun _ _ ↦ EReal.add_ne_top) EReal.zero_ne_top hg
private lemma sum_ereal_eq_coe_sum_toReal {α : Type*} (s : Finset α) {g : α → EReal}
    (htop : ∀ a ∈ s, g a ≠ ⊤) (hbot : ∀ a ∈ s, g a ≠ ⊥) :
    ∑ a ∈ s, g a = ((∑ a ∈ s, (g a).toReal : ℝ) : EReal) := by
  rw [← Finset.sum_congr rfl fun a ha ↦ EReal.coe_toReal (htop a ha) (hbot a ha)]
  exact (map_sum Real.toERealAddHom _ _).symm
/-- **Block-separable variable-metric proximal decoupling** for proper functionals `f i`. -/
theorem isMin_sum_proxObj_iff_forall_block {k : ℕ} {c : Fin k → Type*} [∀ i, Fintype (c i)]
    [∀ i, DecidableEq (c i)] {ρ : ℝ} {f : ∀ i : Fin k, EuclideanSpace ℝ (c i) → EReal}
    (hf : ∀ i, TauCeti.IsProper (f i)) (z y : ∀ i : Fin k, EuclideanSpace ℝ (c i)) :
    (∀ w : ∀ i : Fin k, EuclideanSpace ℝ (c i),
      (∑ i : Fin k, TauCeti.variableMetricProxObj (ρ • (1 : Matrix (c i) (c i) ℝ)) (f i) (z i)
        (y i)) ≤
      ∑ i : Fin k, TauCeti.variableMetricProxObj (ρ • (1 : Matrix (c i) (c i) ℝ)) (f i) (z i)
        (w i)) ↔
      ∀ i : Fin k, y i ∈ TauCeti.variableMetricProxSet (ρ • (1 : Matrix (c i) (c i) ℝ)) (f i)
        (z i) := by
  classical
  let g (i : Fin k) (u : EuclideanSpace ℝ (c i)) : EReal :=
    TauCeti.variableMetricProxObj (ρ • (1 : Matrix (c i) (c i) ℝ)) (f i) (z i) u
  have hg_bot (i : Fin k) (u : EuclideanSpace ℝ (c i)) : g i u ≠ ⊥ := by
    dsimp only [g]; rw [TauCeti.variableMetricProxObj_def]
    exact EReal.add_ne_bot_iff.mpr ⟨(hf i).ne_bot u, EReal.coe_ne_bot _⟩
  refine ⟨fun hmin i v ↦ ?_, fun hblk w ↦ Finset.sum_le_sum fun i _ ↦ hblk i (w i)⟩
  have hex (j : Fin k) : ∃ u₀, g j u₀ ≠ ⊤ := by
    obtain ⟨u₀, hu₀⟩ := (hf j).exists_ne_top; refine ⟨u₀, ?_⟩; dsimp only [g]
    rw [TauCeti.variableMetricProxObj_def]; exact EReal.add_ne_top hu₀ (EReal.coe_ne_top _)
  choose w₀ hw₀ using hex
  have hsum_top := ne_top_of_le_ne_top (finset_sum_ereal_ne_top Finset.univ fun j _ ↦ hw₀ j)
    (hmin w₀)
  have hrest_bot := finset_sum_ereal_ne_bot (Finset.univ.erase i) fun j _ ↦ hg_bot j (y j)
  have hrest_top : ∑ j ∈ Finset.univ.erase i, g j (y j) ≠ ⊤ := fun htop ↦ hsum_top <| by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), htop]
    exact EReal.add_top_of_ne_bot (hg_bot i (y i))
  set r : ℝ := (∑ j ∈ Finset.univ.erase i, g j (y j)).toReal
  have hupd : ∑ j : Fin k, g j (y j) ≤ ∑ j : Fin k, g j (Function.update y i v j) :=
    hmin (Function.update y i v)
  have herase : ∑ j ∈ Finset.univ.erase i, g j (Function.update y i v j) =
      ∑ j ∈ Finset.univ.erase i, g j (y j) :=
    Finset.sum_congr rfl fun j hj ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase _ (fun j ↦ g j (Function.update y i v j)) (Finset.mem_univ i),
    Function.update_self, herase, ← EReal.coe_toReal hrest_top hrest_bot] at hupd
  have hcancel := add_le_add hupd (le_refl ((-r : ℝ) : EReal))
  rwa [add_assoc, add_assoc, ← EReal.coe_add, add_neg_cancel, EReal.coe_zero, add_zero, add_zero]
    at hcancel
/-- Scalar soft-thresholding operator `if τ < t then t - τ else if t < -τ then t + τ else 0`. -/
def softThreshold (τ t : ℝ) : ℝ := if τ < t then t - τ else if t < -τ then t + τ else 0
theorem softThreshold_def (τ t : ℝ) :
    softThreshold τ t = if τ < t then t - τ else if t < -τ then t + τ else 0 := rfl
@[simp, grind =] theorem softThreshold_zero_left (t : ℝ) : softThreshold 0 t = t := by
  rw [softThreshold_def, neg_zero]; split_ifs <;> linarith
@[simp, grind =] theorem softThreshold_of_abs_le {τ t : ℝ} (h : |t| ≤ τ) :
    softThreshold τ t = 0 := by
  have h1 := (le_abs_self t).trans h; have h2 : -τ ≤ t := by linarith [neg_le_abs t]
  rw [softThreshold_def]; split_ifs <;> linarith
private lemma scalar_l1_prox_gap {σ : ℝ} (hσ : 0 < σ) (y₀ x₀ : ℝ) :
    |softThreshold σ⁻¹ y₀| + (σ / 2) * (softThreshold σ⁻¹ y₀ - y₀) ^ 2 +
        (σ / 2) * (x₀ - softThreshold σ⁻¹ y₀) ^ 2 ≤ |x₀| + (σ / 2) * (x₀ - y₀) ^ 2 := by
  set s := softThreshold σ⁻¹ y₀; suffices |s| + (x₀ - s) * (σ * (y₀ - s)) ≤ |x₀| by linarith
  have hστ : σ * σ⁻¹ = 1 := mul_inv_cancel₀ hσ.ne'; dsimp only [s]; rw [softThreshold_def]
  split_ifs with h1 h2
  · rw [abs_of_nonneg (sub_nonneg.mpr h1.le), show y₀ - (y₀ - σ⁻¹) = σ⁻¹ by ring, hστ, mul_one]
    linarith [le_abs_self x₀]
  · rw [abs_of_nonpos (by linarith), show y₀ - (y₀ + σ⁻¹) = -σ⁻¹ by ring, mul_neg, hστ]
    linarith [neg_le_abs x₀]
  · simp only [abs_zero, zero_add, sub_zero]
    have habs : |y₀| ≤ σ⁻¹ := abs_le.mpr ⟨by linarith, by linarith⟩
    refine (le_abs_self _).trans ?_; rw [abs_mul, abs_mul, abs_of_pos hσ]
    calc |x₀| * (σ * |y₀|) ≤ |x₀| * (σ * σ⁻¹) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left habs hσ.le) (abs_nonneg x₀)
      _ = |x₀| := by rw [hστ, mul_one]

section IsotropicProx
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
/-- Under `0 ≤ σ`, `TauCeti.variableMetricProxObj (σ • 1)` simplifies to `φ x + (σ/2) ‖x - y‖^2`. -/
theorem variableMetricProxObj_smul_one {σ : ℝ} (hσ : 0 ≤ σ)
    (φ : EuclideanSpace ℝ ι → EReal) (y x : EuclideanSpace ℝ ι) :
    TauCeti.variableMetricProxObj (σ • (1 : Matrix ι ι ℝ)) φ y x =
      φ x + (((σ / 2 : ℝ) * ‖x - y‖ ^ 2 : ℝ) : EReal) := by
  rw [TauCeti.variableMetricProxObj_def, Matrix.weightedNorm_def, map_smul, Matrix.toEuclideanLin,
    Matrix.toLpLin_one, LinearMap.smul_apply, LinearMap.id_apply, real_inner_smul_right,
    real_inner_self_eq_norm_sq, Real.sq_sqrt (mul_nonneg hσ (sq_nonneg _))]; congr 2; ring
/-- **Indicator proximal reduction to Euclidean metric projection** for `0 < σ` and nonempty `C`. -/
theorem mem_variableMetricProxSet_indicator_iff_norm_le {σ : ℝ} (hσ : 0 < σ)
    {C : Set (EuclideanSpace ℝ ι)} (hC : C.Nonempty) (y x : EuclideanSpace ℝ ι) :
    x ∈ TauCeti.variableMetricProxSet (σ • (1 : Matrix ι ι ℝ))
        (fun z ↦ by classical exact if z ∈ C then (0 : EReal) else ⊤) y ↔
      x ∈ C ∧ ∀ z ∈ C, ‖x - y‖ ≤ ‖z - y‖ := by
  classical
  rw [TauCeti.mem_variableMetricProxSet_iff]; simp_rw [variableMetricProxObj_smul_one hσ.le]
  refine ⟨fun hx ↦ ?_, fun ⟨hxC, hle⟩ z ↦ ?_⟩
  · obtain ⟨z₀, hz₀⟩ := hC; have hxC : x ∈ C := by
      by_contra hxC; have h0 := hx z₀
      simp only [hxC, hz₀, ↓reduceIte, zero_add, EReal.top_add_coe, top_le_iff] at h0
      exact EReal.coe_ne_top _ h0
    refine ⟨hxC, fun z hz ↦ ?_⟩; have hz_le := hx z
    simp only [hxC, hz, ↓reduceIte, zero_add, EReal.coe_le_coe_iff] at hz_le
    have hsq : ‖x - y‖ ^ 2 ≤ ‖z - y‖ ^ 2 := le_of_mul_le_mul_left hz_le (by positivity)
    nlinarith [norm_nonneg (x - y), norm_nonneg (z - y)]
  · by_cases hz : z ∈ C
    · simp only [hxC, hz, ↓reduceIte, zero_add, EReal.coe_le_coe_iff]
      exact mul_le_mul_of_nonneg_left
        (sq_le_sq.mpr (by simpa only [abs_norm] using hle z hz)) (by positivity)
    · simp only [hz, ↓reduceIte, EReal.top_add_coe, le_top]
/-- Exact characterization of the isotropic variable-metric $\ell_1$ proximal minimizer set. -/
theorem mem_variableMetricProxSet_smul_one_l1_iff {σ : ℝ} (hσ : 0 < σ) (y x : EuclideanSpace ℝ ι) :
    x ∈ TauCeti.variableMetricProxSet (σ • (1 : Matrix ι ι ℝ))
        (fun z ↦ ((∑ i : ι, ‖z i‖ : ℝ) : EReal)) y ↔
      x = WithLp.toLp 2 (fun i ↦ softThreshold σ⁻¹ (y i)) := by
  set s : EuclideanSpace ℝ ι := WithLp.toLp 2 (fun i ↦ softThreshold σ⁻¹ (y i))
  have hgap (w : EuclideanSpace ℝ ι) :
      (∑ i : ι, ‖s i‖) + (σ / 2) * ‖s - y‖ ^ 2 + (σ / 2) * ‖w - s‖ ^ 2 ≤
        (∑ i : ι, ‖w i‖) + (σ / 2) * ‖w - y‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
      EuclideanSpace.real_norm_sq_eq, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ ↦ by
      simpa only [s, Real.norm_eq_abs, WithLp.ofLp_sub, Pi.sub_apply] using
        scalar_l1_prox_gap hσ (y i) (w i)
  rw [TauCeti.mem_variableMetricProxSet_iff]
  simp_rw [variableMetricProxObj_smul_one hσ.le, ← EReal.coe_add, EReal.coe_le_coe_iff]
  refine ⟨fun hx ↦ ?_, fun h z ↦ ?_⟩
  · have hle := hx s; have hg := hgap x; have hsq : ‖x - s‖ ^ 2 ≤ 0 := by nlinarith
    exact sub_eq_zero.mp (norm_eq_zero.mp
      (le_antisymm (by nlinarith [norm_nonneg (x - s)]) (norm_nonneg _)))
  · subst h; have hg := hgap z; have hnn : 0 ≤ (σ / 2) * ‖z - s‖ ^ 2 := by positivity
    linarith
/-- Componentwise soft thresholding belongs to the isotropic $\ell_1$ proximal minimizer set. -/
theorem toLp_softThreshold_mem_variableMetricProxSet_l1 {σ : ℝ} (hσ : 0 < σ)
    (y : EuclideanSpace ℝ ι) : WithLp.toLp 2 (fun i ↦ softThreshold σ⁻¹ (y i)) ∈
      TauCeti.variableMetricProxSet (σ • (1 : Matrix ι ι ℝ))
        (fun x ↦ ((∑ i : ι, ‖x i‖ : ℝ) : EReal)) y :=
  (mem_variableMetricProxSet_smul_one_l1_iff hσ y _).mpr rfl
/-- Closed-form identity for the isotropic variable-metric $\ell_1$ proximal operator. -/
theorem variableMetricProx_smul_one_l1 {σ : ℝ} (hσ : 0 < σ) (y : EuclideanSpace ℝ ι) :
    TauCeti.variableMetricProx (σ • (1 : Matrix ι ι ℝ))
        (fun x ↦ ((∑ i : ι, ‖x i‖ : ℝ) : EReal)) y =
      WithLp.toLp 2 (fun i ↦ softThreshold σ⁻¹ (y i)) :=
  (mem_variableMetricProxSet_smul_one_l1_iff hσ y _).mp <|
    TauCeti.variableMetricProx_mem_of_nonempty
      ⟨_, toLp_softThreshold_mem_variableMetricProxSet_l1 hσ y⟩
end IsotropicProx
end ProximalSpecializations

section SeparableAdmm
section NormalDefs
variable {m n : Type*} [Fintype m] {k : ℕ} {c : Fin k → Type*} [∀ i, Fintype (c i)]
  (A : Matrix m n ℝ)
/-- Normal-equation Gram matrix `Aᵀ * A + ρ • ∑ i : Fin k, (L i)ᵀ * L i` of the primal step. -/
def admmPrimalMatrix (L : ∀ i : Fin k, Matrix (c i) n ℝ) (ρ : ℝ) : Matrix n n ℝ :=
  Aᵀ * A + ρ • ∑ i : Fin k, (L i)ᵀ * L i
theorem admmPrimalMatrix_def (L : ∀ i : Fin k, Matrix (c i) n ℝ) (ρ : ℝ) :
    admmPrimalMatrix A L ρ = Aᵀ * A + ρ • ∑ i : Fin k, (L i)ᵀ * L i := rfl
private lemma isSymm_admmPrimalMatrix (L : ∀ i : Fin k, Matrix (c i) n ℝ) (ρ : ℝ) :
    (admmPrimalMatrix A L ρ).IsSymm := by
  rw [Matrix.IsSymm, admmPrimalMatrix_def, Matrix.transpose_add, Matrix.transpose_mul,
    Matrix.transpose_transpose, Matrix.transpose_smul, Matrix.transpose_sum]; congr 2
  exact Finset.sum_congr rfl fun i _ ↦ by rw [Matrix.transpose_mul, Matrix.transpose_transpose]
/-- Right-hand side `Aᵀ b + ρ • ∑ i : Fin k, (L i)ᵀ (y i - u i)` of the primal normal equations. -/
def admmPrimalRhs (b : EuclideanSpace ℝ m) (L : ∀ i : Fin k, Matrix (c i) n ℝ) (ρ : ℝ)
    (y u : ∀ i : Fin k, EuclideanSpace ℝ (c i)) : EuclideanSpace ℝ n :=
  WithLp.toLp 2 (Aᵀ *ᵥ b.ofLp + ρ • ∑ i : Fin k, (L i)ᵀ *ᵥ (y i - u i).ofLp)
theorem admmPrimalRhs_def (b : EuclideanSpace ℝ m) (L : ∀ i : Fin k, Matrix (c i) n ℝ) (ρ y u) :
    admmPrimalRhs A b L ρ y u =
      WithLp.toLp 2 (Aᵀ *ᵥ b.ofLp + ρ • ∑ i : Fin k, (L i)ᵀ *ᵥ (y i - u i).ofLp) := rfl
end NormalDefs

section AdmmPrimalHelpers
variable {n : Type*} [Fintype n] [DecidableEq n] {ι : Type*} [Fintype ι] (M : Matrix ι n ℝ)
private lemma inner_toLp_transpose_mulVec (w : EuclideanSpace ℝ ι) (z : EuclideanSpace ℝ n) :
    ⟪(WithLp.toLp 2 (Mᵀ *ᵥ w.ofLp) : EuclideanSpace ℝ n), z⟫_ℝ = ⟪w, M.toEuclideanLin z⟫_ℝ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toEuclideanLin,
    Matrix.toLpLin_apply, dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.sum_mul,
    Finset.mul_sum]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
private lemma inner_transpose_mul_toEuclideanLin (x d : EuclideanSpace ℝ n) :
    ⟪(Mᵀ * M).toEuclideanLin x, d⟫_ℝ = ⟪M.toEuclideanLin x, M.toEuclideanLin d⟫_ℝ := by
  rw [← inner_toLp_transpose_mulVec]; congr 1; ext j
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
end AdmmPrimalHelpers

section AdmmPrimalCore
variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
  {k : ℕ} {c : Fin k → Type*} [∀ i, Fintype (c i)]
  (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) (L : ∀ i : Fin k, Matrix (c i) n ℝ)
/-- Primal `x`-update objective `(1/2) ‖A z - b‖^2 + (ρ/2) ∑ i, ‖L_i z - y i + u i‖^2`. -/
def admmPrimalObj (ρ : ℝ) (y u : ∀ i : Fin k, EuclideanSpace ℝ (c i)) (z : EuclideanSpace ℝ n) :
    ℝ := (1 / 2 : ℝ) * ‖A.toEuclideanLin z - b‖ ^ 2 +
      (ρ / 2 : ℝ) * ∑ i : Fin k, ‖(L i).toEuclideanLin z - y i + u i‖ ^ 2
theorem admmPrimalObj_def (ρ y u z) : admmPrimalObj A b L ρ y u z =
    (1 / 2 : ℝ) * ‖A.toEuclideanLin z - b‖ ^ 2 +
      (ρ / 2 : ℝ) * ∑ i : Fin k, ‖(L i).toEuclideanLin z - y i + u i‖ ^ 2 := rfl
/-- Primal `x`-update operator selecting a global minimizer of `admmPrimalObj A b L ρ y u`. -/
def admmPrimalStep (ρ : ℝ) (y u : ∀ i : Fin k, EuclideanSpace ℝ (c i)) : EuclideanSpace ℝ n := by
  classical exact
    if h : {x | ∀ z, admmPrimalObj A b L ρ y u x ≤ admmPrimalObj A b L ρ y u z}.Nonempty
    then h.choose else 0
theorem admmPrimalStep_def (ρ y u) : admmPrimalStep A b L ρ y u = @dite (EuclideanSpace ℝ n)
    {x | ∀ z, admmPrimalObj A b L ρ y u x ≤ admmPrimalObj A b L ρ y u z}.Nonempty
    (Classical.propDecidable _) (fun h ↦ h.choose) (fun _ ↦ 0) := rfl
private lemma inner_admmPrimalGrad (ρ y u x d) :
    ⟪(admmPrimalMatrix A L ρ).toEuclideanLin x - admmPrimalRhs A b L ρ y u, d⟫_ℝ =
      ⟪A.toEuclideanLin x - b, A.toEuclideanLin d⟫_ℝ +
        ρ * ∑ i : Fin k, ⟪(L i).toEuclideanLin x - y i + u i, (L i).toEuclideanLin d⟫_ℝ := by
  have hr : admmPrimalRhs A b L ρ y u = WithLp.toLp 2 (Aᵀ *ᵥ b.ofLp) +
      ρ • ∑ i : Fin k, (WithLp.toLp 2 ((L i)ᵀ *ᵥ (y i - u i).ofLp) : EuclideanSpace ℝ n) := by
    ext j; simp [admmPrimalRhs_def]
  rw [inner_sub_left, hr, admmPrimalMatrix_def, map_add, map_smul, map_sum, LinearMap.add_apply,
    LinearMap.smul_apply, LinearMap.sum_apply, inner_add_left, inner_add_left,
    real_inner_smul_left, real_inner_smul_left, sum_inner, sum_inner,
    inner_transpose_mul_toEuclideanLin, inner_toLp_transpose_mulVec]
  have hL : ∑ i : Fin k, ⟪((L i)ᵀ * L i).toEuclideanLin x, d⟫_ℝ -
      ∑ i : Fin k, ⟪(WithLp.toLp 2 ((L i)ᵀ *ᵥ (y i - u i).ofLp) : EuclideanSpace ℝ n), d⟫_ℝ =
      ∑ i : Fin k, ⟪(L i).toEuclideanLin x - y i + u i, (L i).toEuclideanLin d⟫_ℝ := by
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_transpose_mul_toEuclideanLin, inner_toLp_transpose_mulVec, ← inner_sub_left,
      sub_sub_eq_add_sub, add_sub_right_comm]
  rw [inner_sub_left (A.toEuclideanLin x) b, ← hL]; ring
end AdmmPrimalCore

section AdmmPrimalMatrixLemmas
variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
  {k : ℕ} {c : Fin k → Type*} [∀ i, Fintype (c i)]
  (A : Matrix m n ℝ) (L : ∀ i : Fin k, Matrix (c i) n ℝ)
private lemma inner_admmPrimalMatrix_self (ρ : ℝ) (v : EuclideanSpace ℝ n) :
    ⟪v, (admmPrimalMatrix A L ρ).toEuclideanLin v⟫_ℝ =
      ‖A.toEuclideanLin v‖ ^ 2 + ρ * ∑ i : Fin k, ‖(L i).toEuclideanLin v‖ ^ 2 := by
  rw [admmPrimalMatrix_def, map_add, map_smul, map_sum, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.sum_apply, inner_add_right, real_inner_smul_right, inner_sum,
    Matrix.inner_transpose_mul_self_toEuclideanLin]; congr 2
  exact Finset.sum_congr rfl fun i _ ↦ Matrix.inner_transpose_mul_self_toEuclideanLin (L i) v
private lemma eq_zero_of_admmQuad_nonpos {ρ : ℝ} (hρ : 0 ≤ ρ) {w : EuclideanSpace ℝ n}
    (hw : ‖A.toEuclideanLin w‖ ^ 2 + ρ * ∑ i : Fin k, ‖(L i).toEuclideanLin w‖ ^ 2 ≤ 0) :
    A.toEuclideanLin w = 0 ∧ ∀ i : Fin k, Real.sqrt ρ • (L i).toEuclideanLin w = 0 := by
  have h2 := mul_nonneg hρ (Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) ↦
    sq_nonneg ‖(L j).toEuclideanLin w‖)
  have hAw : A.toEuclideanLin w = 0 :=
    norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _)))
  have hA0 : ‖A.toEuclideanLin w‖ ^ 2 = 0 := by simp [hAw]
  have hsum0 : ∑ j : Fin k, ‖Real.sqrt ρ • (L j).toEuclideanLin w‖ ^ 2 = 0 := by
    simp_rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg ρ), mul_pow, ← Finset.mul_sum,
      Real.sq_sqrt hρ]; linarith
  exact ⟨hAw, fun i ↦ norm_eq_zero.mp <| sq_eq_zero_iff.mp <|
    (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hsum0 i (Finset.mem_univ i)⟩
end AdmmPrimalMatrixLemmas

section AdmmPrimalMin
variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
  {k : ℕ} {c : Fin k → Type*} [∀ i, Fintype (c i)]
  {ρ : ℝ} (hρ : 0 ≤ ρ) (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m)
  (L : ∀ i : Fin k, Matrix (c i) n ℝ)
private lemma admmPrimalObj_add (ρ : ℝ) (y u x d) :
    admmPrimalObj A b L ρ y u (x + d) - admmPrimalObj A b L ρ y u x =
      ⟪(admmPrimalMatrix A L ρ).toEuclideanLin x - admmPrimalRhs A b L ρ y u, d⟫_ℝ +
        (1 / 2 : ℝ) * ⟪d, (admmPrimalMatrix A L ρ).toEuclideanLin d⟫_ℝ := by
  have hA : ‖A.toEuclideanLin (x + d) - b‖ ^ 2 - ‖A.toEuclideanLin x - b‖ ^ 2 =
      2 * ⟪A.toEuclideanLin x - b, A.toEuclideanLin d⟫_ℝ + ‖A.toEuclideanLin d‖ ^ 2 := by
    rw [map_add, add_sub_right_comm, norm_add_sq_real]; ring
  have hsum : ∑ i : Fin k, ‖(L i).toEuclideanLin (x + d) - y i + u i‖ ^ 2 -
      ∑ i : Fin k, ‖(L i).toEuclideanLin x - y i + u i‖ ^ 2 =
      2 * ∑ i : Fin k, ⟪(L i).toEuclideanLin x - y i + u i, (L i).toEuclideanLin d⟫_ℝ +
        ∑ i : Fin k, ‖(L i).toEuclideanLin d‖ ^ 2 := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [show (L i).toEuclideanLin (x + d) - y i + u i =
      ((L i).toEuclideanLin x - y i + u i) + (L i).toEuclideanLin d by rw [map_add]; abel,
      norm_add_sq_real]; ring
  rw [admmPrimalObj_def, admmPrimalObj_def, inner_admmPrimalGrad, inner_admmPrimalMatrix_self]
  linear_combination (1 / 2 : ℝ) * hA + (ρ / 2 : ℝ) * hsum
include hρ in
private lemma isMin_admmPrimalObj_iff_normal (y u x) :
    (∀ z, admmPrimalObj A b L ρ y u x ≤ admmPrimalObj A b L ρ y u z) ↔
      (admmPrimalMatrix A L ρ).toEuclideanLin x = admmPrimalRhs A b L ρ y u := by
  let g := (admmPrimalMatrix A L ρ).toEuclideanLin x - admmPrimalRhs A b L ρ y u
  have hnn (d) : 0 ≤ ⟪d, (admmPrimalMatrix A L ρ).toEuclideanLin d⟫_ℝ := by
    rw [inner_admmPrimalMatrix_self]
    exact add_nonneg (sq_nonneg _) (mul_nonneg hρ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
  refine ⟨fun hmin ↦ ?_, fun hnorm z ↦ ?_⟩
  · by_contra hne
    have hg_pos : 0 < ‖g‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
    let q := ⟪g, (admmPrimalMatrix A L ρ).toEuclideanLin g⟫_ℝ; have hq_nn : 0 ≤ q := hnn g
    let t := ‖g‖ ^ 2 / (1 + q); have ht_pos : 0 < t := div_pos hg_pos (by linarith)
    have htq : t * (1 + q) = ‖g‖ ^ 2 := div_mul_cancel₀ _ (by linarith)
    have hstep := admmPrimalObj_add A b L ρ y u x (-(t • g))
    have hdiff := sub_nonneg.mpr (hmin (x + -(t • g)))
    change _ = ⟪g, -(t • g)⟫_ℝ + (1 / 2 : ℝ) * ⟪-(t • g), _⟫_ℝ at hstep
    rw [inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq, map_neg, map_smul,
      inner_neg_left, inner_neg_right, neg_neg, real_inner_smul_left, real_inner_smul_right]
      at hstep; change _ = -(t * ‖g‖ ^ 2) + 1 / 2 * (t * (t * q)) at hstep; nlinarith
  · have hdiff := admmPrimalObj_add A b L ρ y u x (z - x); have hq := hnn (z - x)
    rw [add_sub_cancel, sub_eq_zero.mpr hnorm, inner_zero_left, zero_add] at hdiff; linarith
include hρ in
private lemma exists_admmPrimalObj_min (y u) :
    {x | ∀ z, admmPrimalObj A b L ρ y u x ≤ admmPrimalObj A b L ρ y u z}.Nonempty := by
  let M := admmPrimalMatrix A L ρ; let r := admmPrimalRhs A b L ρ y u
  let R : Submodule ℝ (EuclideanSpace ℝ n) := LinearMap.range M.toEuclideanLin
  let p : EuclideanSpace ℝ n := R.starProjection r; let w : EuclideanSpace ℝ n := r - p
  have hw_orth : w ∈ Rᗮ := Submodule.sub_starProjection_mem_orthogonal r
  have hMw : M.toEuclideanLin w = 0 := ext_inner_left ℝ fun x ↦ by
    rw [inner_zero_right,
      ← Matrix.inner_toEuclideanLin_comm_of_isSymm (isSymm_admmPrimalMatrix A L ρ)]
    exact (Submodule.mem_orthogonal' R w).mp hw_orth _ ⟨x, rfl⟩
  obtain ⟨hAw, hLw⟩ := eq_zero_of_admmQuad_nonpos A L hρ
    (by rw [← inner_admmPrimalMatrix_self, hMw, inner_zero_right])
  have hrw : ⟪r, w⟫_ℝ = 0 := by
    have hg := inner_admmPrimalGrad A b L ρ y u 0 w
    rw [map_zero, zero_sub, inner_neg_left, hAw, inner_zero_right, zero_add] at hg
    rw [show r = admmPrimalRhs A b L ρ y u from rfl, neg_eq_iff_eq_neg.mp hg, ← Real.sq_sqrt hρ,
      sq, mul_assoc, Finset.mul_sum, Finset.sum_eq_zero fun i _ ↦ by
        rw [← real_inner_smul_right, hLw i, inner_zero_right], mul_zero, neg_zero]
  have hpw : ⟪p, w⟫_ℝ = 0 := by
    rw [real_inner_comm]
    exact (Submodule.mem_orthogonal' R w).mp hw_orth p (Submodule.starProjection_apply_mem R r)
  have hw0 : w = 0 := norm_eq_zero.mp <| sq_eq_zero_iff.mp <| by
    rw [← real_inner_self_eq_norm_sq, show ⟪w, w⟫_ℝ = ⟪r - p, w⟫_ℝ from rfl, inner_sub_left,
      hrw, hpw, sub_zero]
  obtain ⟨x₀, hx₀⟩ : r ∈ R := sub_eq_zero.mp hw0 ▸ Submodule.starProjection_apply_mem R r
  exact ⟨x₀, (isMin_admmPrimalObj_iff_normal hρ A b L y u x₀).mpr hx₀⟩
include hρ in
/-- Whenever `0 ≤ ρ`, `admmPrimalStep` globally minimizes `admmPrimalObj`. -/
theorem admmPrimalStep_isMin (y u z) :
    admmPrimalObj A b L ρ y u (admmPrimalStep A b L ρ y u) ≤ admmPrimalObj A b L ρ y u z := by
  have hne := exists_admmPrimalObj_min hρ A b L y u
  rw [admmPrimalStep_def]; simp only [hne, ↓reduceDIte]; exact hne.choose_spec z
end AdmmPrimalMin

section AdmmPrimalPosDef
variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
  {k : ℕ} {c : Fin k → Type*} [∀ i, Fintype (c i)]
  {ρ : ℝ} (hρ : 0 < ρ) {A : Matrix m n ℝ} {L : ∀ i : Fin k, Matrix (c i) n ℝ}
  (hker : LinearMap.ker A.toEuclideanLin ⊓
    (⨅ i : Fin k, LinearMap.ker (L i).toEuclideanLin) = ⊥)
include hρ hker
/-- **Positive definiteness of the ADMM primal normal matrix** under trivial joint kernel. -/
theorem posDef_admmPrimalMatrix : (admmPrimalMatrix A L ρ).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨by rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]; exact
    (isSymm_admmPrimalMatrix A L ρ).eq, fun v hv ↦ ?_⟩
  let x : EuclideanSpace ℝ n := WithLp.toLp 2 v
  have hx_ne : x ≠ 0 := fun h0 ↦ hv (congrArg WithLp.ofLp h0)
  rw [show star v ⬝ᵥ (admmPrimalMatrix A L ρ) *ᵥ v =
      ⟪x, (admmPrimalMatrix A L ρ).toEuclideanLin x⟫_ℝ by
    simp only [x, star_trivial, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
      Matrix.toEuclideanLin, Matrix.toLpLin_apply, dotProduct, Matrix.mulVec, mul_comm],
    inner_admmPrimalMatrix_self]; by_contra hnot_pos; push Not at hnot_pos
  obtain ⟨hAx0, hLx0⟩ := eq_zero_of_admmQuad_nonpos A L hρ.le hnot_pos
  have hx_mem : x ∈ LinearMap.ker A.toEuclideanLin ⊓
      (⨅ i : Fin k, LinearMap.ker (L i).toEuclideanLin) :=
    ⟨LinearMap.mem_ker.mpr hAx0, (Submodule.mem_iInf _).mpr fun i ↦ LinearMap.mem_ker.mpr
      ((smul_eq_zero_iff_right (Real.sqrt_pos.mpr hρ).ne').mp (hLx0 i))⟩
  rw [hker, Submodule.mem_bot] at hx_mem; exact hx_ne hx_mem
/-- **Unique closed-form minimizer of the ADMM primal `x`-subproblem.** -/
theorem isMin_admmPrimalObj_iff_eq_inv (b y u x) :
    (∀ z, admmPrimalObj A b L ρ y u x ≤ admmPrimalObj A b L ρ y u z) ↔
      x = (admmPrimalMatrix A L ρ)⁻¹.toEuclideanLin (admmPrimalRhs A b L ρ y u) := by
  have hdet : (admmPrimalMatrix A L ρ).det ≠ 0 := (posDef_admmPrimalMatrix hρ hker).det_pos.ne'
  rw [isMin_admmPrimalObj_iff_normal hρ.le, ← Matrix.toEuclideanCLE_apply _ hdet,
    ← Matrix.toEuclideanCLE_symm_apply _ hdet]
  exact ⟨fun h ↦ by rw [← h, ContinuousLinearEquiv.symm_apply_apply],
    fun h ↦ by rw [h, ContinuousLinearEquiv.apply_symm_apply]⟩
/-- Closed-form identity for `admmPrimalStep` when `0 < ρ` and `ker A ⊓ ⨅ i, ker (L i) = ⊥`. -/
theorem admmPrimalStep_eq_inv (b y u) : admmPrimalStep A b L ρ y u =
    (admmPrimalMatrix A L ρ)⁻¹.toEuclideanLin (admmPrimalRhs A b L ρ y u) :=
  (isMin_admmPrimalObj_iff_eq_inv hρ hker b y u _).mp (admmPrimalStep_isMin hρ.le A b L y u)
end AdmmPrimalPosDef

section AdmmStepAndFixedPoint
variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
  {k : ℕ} {c : Fin k → Type*} [∀ i, Fintype (c i)] [∀ i, DecidableEq (c i)]
/-- One iteration of separable ADMM on primal-auxiliary-dual triples `(x, y, u)`. -/
def admmStep (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) (L : ∀ i : Fin k, Matrix (c i) n ℝ)
    (f : ∀ i : Fin k, EuclideanSpace ℝ (c i) → EReal) (ρ : ℝ)
    (s : EuclideanSpace ℝ n × (∀ i : Fin k, EuclideanSpace ℝ (c i)) ×
      (∀ i : Fin k, EuclideanSpace ℝ (c i))) :
    EuclideanSpace ℝ n × (∀ i : Fin k, EuclideanSpace ℝ (c i)) ×
      (∀ i : Fin k, EuclideanSpace ℝ (c i)) :=
  let x' := admmPrimalStep A b L ρ s.2.1 s.2.2
  let y' := fun i ↦ TauCeti.variableMetricProx (ρ • (1 : Matrix (c i) (c i) ℝ)) (f i)
    ((L i).toEuclideanLin x' + s.2.2 i)
  (x', y', fun i ↦ s.2.2 i + (L i).toEuclideanLin x' - y' i)
theorem admmStep_def (A : Matrix m n ℝ) (b) (L : ∀ i : Fin k, Matrix (c i) n ℝ) (f ρ s) :
    admmStep A b L f ρ s =
      let x' := admmPrimalStep A b L ρ s.2.1 s.2.2
      let y' := fun i ↦ TauCeti.variableMetricProx (ρ • (1 : Matrix (c i) (c i) ℝ)) (f i)
        ((L i).toEuclideanLin x' + s.2.2 i)
      (x', y', fun i ↦ s.2.2 i + (L i).toEuclideanLin x' - y' i) := rfl
@[simp, grind =] theorem admmStep_fst (A : Matrix m n ℝ) (b)
    (L : ∀ i : Fin k, Matrix (c i) n ℝ) (f ρ s) :
    (admmStep A b L f ρ s).1 = admmPrimalStep A b L ρ s.2.1 s.2.2 := rfl
/-- **ADMM fixed-point global optimality.** Every fixed point `(x, y, u)` of `admmStep` for `0 < ρ`
and proper, lower semicontinuous `f i` with convex real epigraph satisfies consensus feasibility
`∀ i, y i = (L i).toEuclideanLin x` and globally minimizes `separableCompositeObj A b L f`. -/
theorem isMin_separableCompositeObj_of_admmStep_eq_self {A : Matrix m n ℝ}
    {b : EuclideanSpace ℝ m} {L : ∀ i : Fin k, Matrix (c i) n ℝ}
    {f : ∀ i : Fin k, EuclideanSpace ℝ (c i) → EReal} {ρ : ℝ} (hρ : 0 < ρ)
    (hprop : ∀ i, TauCeti.IsProper (f i))
    (hconv : ∀ i, Convex ℝ {p : EuclideanSpace ℝ (c i) × ℝ | f i p.1 ≤ p.2})
    (hlsc : ∀ i, LowerSemicontinuous (f i)) {x : EuclideanSpace ℝ n}
    {y u : ∀ i : Fin k, EuclideanSpace ℝ (c i)} (hfp : admmStep A b L f ρ (x, y, u) = (x, y, u)) :
    (∀ i, y i = (L i).toEuclideanLin x) ∧
      ∀ z, separableCompositeObj A b L f x ≤ separableCompositeObj A b L f z := by
  rw [admmStep_def] at hfp; dsimp only at hfp
  injection hfp with hx_eq hpair; injection hpair with hy_eq hu_eq
  have hyi_eq (i : Fin k) : y i = TauCeti.variableMetricProx (ρ • (1 : Matrix (c i) (c i) ℝ)) (f i)
      ((L i).toEuclideanLin x + u i) := by have := (congrFun hy_eq i).symm; rwa [hx_eq] at this
  have hfeas (i : Fin k) : y i = (L i).toEuclideanLin x := by
    have hi := congrFun hu_eq i; rw [hx_eq, ← hyi_eq i] at hi
    ext j; have hij := congrArg (fun w : EuclideanSpace ℝ (c i) ↦ w j) hi
    simp only [PiLp.sub_apply, PiLp.add_apply] at hij; linarith
  refine ⟨hfeas, fun z ↦ ?_⟩
  by_cases hz_top : ∃ i : Fin k, f i ((L i).toEuclideanLin z) = ⊤
  · obtain ⟨i₀, hi₀⟩ := hz_top
    rw [separableCompositeObj_def A b L f z, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), hi₀,
      EReal.top_add_of_ne_bot (finset_sum_ereal_ne_bot _ fun j _ ↦ (hprop j).ne_bot _),
      EReal.coe_add_top]; exact le_top
  push Not at hz_top
  have hx_norm := (isMin_admmPrimalObj_iff_normal hρ.le A b L y u x).mp
    (hx_eq ▸ admmPrimalStep_isMin hρ.le A b L y u)
  have hstat : ⟪A.toEuclideanLin x - b, A.toEuclideanLin (z - x)⟫_ℝ +
      ρ * ∑ i : Fin k, ⟪u i, (L i).toEuclideanLin (z - x)⟫_ℝ = 0 := by
    simpa only [hx_norm, sub_self, inner_zero_left, hfeas, zero_add, eq_comm] using
      inner_admmPrimalGrad A b L ρ y u x (z - x)
  have hsub (i : Fin k) : ρ • u i ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (c i))) (f i)
      ((L i).toEuclideanLin x) := by
    have hm := (TauCeti.eq_variableMetricProx_iff_mem_subdifferential (posDef_smul_one hρ)
      (hprop i) (hconv i) (hlsc i)).mp (hyi_eq i)
    rwa [hfeas i, add_sub_cancel_left, map_smul, Matrix.toEuclideanLin, Matrix.toLpLin_one,
      LinearMap.smul_apply, LinearMap.id_apply] at hm
  have hsum_real : ∑ i : Fin k, (f i ((L i).toEuclideanLin x)).toReal +
      ρ * ∑ i : Fin k, ⟪u i, (L i).toEuclideanLin (z - x)⟫_ℝ ≤
      ∑ i : Fin k, (f i ((L i).toEuclideanLin z)).toReal := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]; refine Finset.sum_le_sum fun i _ ↦ ?_
    have hi := TauCeti.toReal_add_le_toReal_of_mem_subdifferential
      (innerₗ (EuclideanSpace ℝ (c i))) (hsub i) (hz_top i)
    rwa [innerₗ_apply_apply, ← map_sub, real_inner_smul_right, real_inner_comm] at hi
  have hquad_real : (1 / 2 : ℝ) * ‖A.toEuclideanLin x - b‖ ^ 2 +
      ⟪A.toEuclideanLin x - b, A.toEuclideanLin (z - x)⟫_ℝ ≤
      (1 / 2 : ℝ) * ‖A.toEuclideanLin z - b‖ ^ 2 := by
    rw [show A.toEuclideanLin z - b = (A.toEuclideanLin x - b) + A.toEuclideanLin (z - x) by
      rw [map_sub]; abel, norm_add_sq_real]
    have : 0 ≤ ‖A.toEuclideanLin (z - x)‖ ^ 2 := sq_nonneg _; linarith
  rw [separableCompositeObj_def, separableCompositeObj_def,
    sum_ereal_eq_coe_sum_toReal _ (fun i _ ↦ TauCeti.ne_top_of_mem_subdifferential _ (hsub i))
      (fun i _ ↦ (hprop i).ne_bot _),
    sum_ereal_eq_coe_sum_toReal _ (fun i _ ↦ hz_top i) (fun i _ ↦ (hprop i).ne_bot _),
    ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]; linarith
end AdmmStepAndFixedPoint
end SeparableAdmm

section GaussianBlurAndMap
/-- One-dimensional `n × n` Gaussian blur Toeplitz matrix with grid step `h` and blur width `σ`. -/
def gaussianBlurMatrix (n : ℕ) (h σ : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j : Fin n ↦
    (h / (σ * Real.sqrt (2 * Real.pi))) * Real.exp (-(1 / 2) * (h * ((i : ℝ) - (j : ℝ)) / σ) ^ 2)
theorem gaussianBlurMatrix_def (n : ℕ) (h σ : ℝ) :
    gaussianBlurMatrix n h σ = Matrix.of fun i j : Fin n ↦ (h / (σ * Real.sqrt (2 * Real.pi))) *
      Real.exp (-(1 / 2) * (h * ((i : ℝ) - (j : ℝ)) / σ) ^ 2) := rfl
@[simp, grind =] theorem gaussianBlurMatrix_apply (n : ℕ) (h σ : ℝ) (i j : Fin n) :
    gaussianBlurMatrix n h σ i j = (h / (σ * Real.sqrt (2 * Real.pi))) *
      Real.exp (-(1 / 2) * (h * ((i : ℝ) - (j : ℝ)) / σ) ^ 2) := rfl
private lemma integrable_gaussian_cos (t : ℝ) :
    Integrable (fun ξ : ℝ ↦ Real.exp (-(1 / 2) * ξ ^ 2) * Real.cos (t * ξ)) ∧
    Real.sqrt (2 * Real.pi) * Real.exp (-(1 / 2) * t ^ 2) =
      ∫ ξ : ℝ, Real.exp (-(1 / 2) * ξ ^ 2) * Real.cos (t * ξ) := by
  have hint : Integrable (fun ξ : ℝ ↦
      Complex.exp (Complex.I * (t : ℂ) * ξ) * Complex.exp (-((1 / 2 : ℝ) : ℂ) * ξ ^ 2)) := by
    convert integrable_cexp_quadratic (show 0 < (((1 / 2 : ℝ) : ℂ)).re by norm_num) (Complex.I * t)
      0 using 2 with ξ; rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hpt (ξ : ℝ) : Complex.reCLM (Complex.exp (Complex.I * (t : ℂ) * ξ) *
      Complex.exp (-((1 / 2 : ℝ) : ℂ) * ξ ^ 2)) =
      Real.exp (-(1 / 2) * ξ ^ 2) * Real.cos (t * ξ) := by
    have hexp : Complex.exp (-((1 / 2 : ℝ) : ℂ) * (ξ : ℂ) ^ 2) =
        (Real.exp (-(1 / 2) * ξ ^ 2) : ℂ) := by
      rw [show -((1 / 2 : ℝ) : ℂ) * (ξ : ℂ) ^ 2 = ((-(1 / 2) * ξ ^ 2 : ℝ) : ℂ) by push_cast; ring,
        ← Complex.ofReal_exp]
    have hI : Complex.I * (t : ℂ) * (ξ : ℂ) = ((t * ξ : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [Complex.reCLM_apply, hexp, hI, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, sub_zero, Complex.exp_ofReal_mul_I_re, mul_comm]
  refine ⟨(Complex.reCLM.integrable_comp hint).congr (Eventually.of_forall hpt), ?_⟩
  have hfourier := fourierIntegral_gaussian (show 0 < ((1 / 2 : ℂ)).re by norm_num) (t : ℂ)
  rw [show (Real.pi : ℂ) / (1 / 2 : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; ring,
    show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring,
    ← Complex.ofReal_cpow (by positivity), ← Real.sqrt_eq_rpow,
    show -(t : ℂ) ^ 2 / (4 * ((1 / 2 : ℝ) : ℂ)) = ((-(1 / 2) * t ^ 2 : ℝ) : ℂ) by push_cast; ring,
    ← Complex.ofReal_exp, ← Complex.ofReal_mul] at hfourier
  have hre : (∫ ξ : ℝ, Complex.exp (Complex.I * (t : ℂ) * ξ) *
      Complex.exp (-((1 / 2 : ℝ) : ℂ) * ξ ^ 2)).re =
      Real.sqrt (2 * Real.pi) * Real.exp (-(1 / 2) * t ^ 2) := by
    simpa only [Complex.ofReal_re] using congrArg Complex.re hfourier
  exact hre.symm.trans ((Complex.reCLM.integral_comp_comm hint).symm.trans
    (integral_congr_ae (Eventually.of_forall hpt)))
private lemma exists_trigPoly_ne_zero {n : ℕ} {v : Fin n → ℝ} (hv : v ≠ 0) {h σ : ℝ}
    (hh : 0 < h) (hσ : 0 < σ) : ∃ ξ : ℝ,
      (∑ i : Fin n, (v i : ℂ) * Complex.exp (((h * (i : ℝ) / σ * ξ : ℝ) : ℂ) * Complex.I)) ≠ 0 := by
  classical obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hv
  let P : Polynomial ℂ := ∑ i : Fin n, Polynomial.C (v i : ℂ) * Polynomial.X ^ (i : ℕ)
  have hP_ne : P ≠ 0 := fun h0 ↦ hi₀ <| Complex.ofReal_eq_zero.mp <| by
    have hc := congrArg (fun q : Polynomial ℂ ↦ q.coeff (i₀ : ℕ)) h0
    simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_zero] at hc
    rw [Finset.sum_eq_single i₀ (fun j _ hj ↦ by
      simp [show (i₀ : ℕ) ≠ (j : ℕ) from fun heq ↦ hj (Fin.ext heq.symm)])
      (fun hm ↦ (hm (Finset.mem_univ i₀)).elim)] at hc; simpa using hc
  have hdeg : P.natDegree ≤ n := Polynomial.natDegree_sum_le_of_forall_le Finset.univ _ fun i _ ↦
    (Polynomial.natDegree_C_mul_X_pow_le (v i : ℂ) (i : ℕ)).trans i.isLt.le
  by_contra hall; push Not at hall
  let θ (m : Fin (n + 1)) : ℝ := (m : ℝ) / (n + 1 : ℝ)
  let φ (m : Fin (n + 1)) : ℂ := Complex.exp ((θ m : ℂ) * Complex.I)
  have hφ_inj : Function.Injective φ := fun m₁ m₂ hm ↦ by
    have hmem (m : Fin (n + 1)) : θ m ∈ Icc 0 Real.pi :=
      ⟨by dsimp [θ]; positivity, ((div_le_one (by positivity)).mpr
        (by exact_mod_cast m.isLt.le)).trans (by linarith [Real.two_le_pi])⟩
    have hcos : Real.cos (θ m₁) = Real.cos (θ m₂) := by
      simpa only [φ, Complex.exp_ofReal_mul_I_re] using congrArg Complex.re hm
    exact Fin.ext (Nat.cast_injective
      ((div_left_inj₀ (by positivity)).mp (Real.strictAntiOn_cos.injOn (hmem m₁) (hmem m₂) hcos)))
  let S : Finset ℂ := Finset.univ.image φ
  have hS_card : S.card = n + 1 := by rw [Finset.card_image_of_injective _ hφ_inj, Finset.card_fin]
  have hS_sub : S ⊆ P.roots.toFinset := fun w hw ↦ by
    obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp hw
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne, Polynomial.IsRoot.def]
    let ξ_m : ℝ := σ * θ m / h
    rw [show P.eval (φ m) = ∑ i : Fin n, (v i : ℂ) *
        Complex.exp (((h * (i : ℝ) / σ * ξ_m : ℝ) : ℂ) * Complex.I) by
      rw [Polynomial.eval_finsetSum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, φ,
        ← Complex.exp_nat_mul]; congr 2
      have hh' : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh.ne'
      have hσ' : (σ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hσ.ne'
      simp only [ξ_m]; push_cast; field_simp]; exact hall ξ_m
  have hle := (Finset.card_le_card hS_sub).trans
    ((Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' P).trans hdeg)); omega
/-- **Strict positive definiteness of the one-dimensional Gaussian blur Toeplitz matrix.** -/
theorem posDef_gaussianBlurMatrix (n : ℕ) {h σ : ℝ} (hh : 0 < h) (hσ : 0 < σ) :
    (gaussianBlurMatrix n h σ).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨by ext i j; simp only [Matrix.conjTranspose_apply, star_trivial, gaussianBlurMatrix_apply]
             congr 3; ring, fun v hv ↦ ?_⟩
  let ω (i : Fin n) : ℝ := h * (i : ℝ) / σ; let c : ℝ := h / (2 * Real.pi * σ)
  have hentry (i j : Fin n) : gaussianBlurMatrix n h σ i j =
      c * ∫ ξ : ℝ, Real.exp (-(1 / 2) * ξ ^ 2) * Real.cos ((ω i - ω j) * ξ) := by
    rw [gaussianBlurMatrix_apply, show h * ((i : ℝ) - (j : ℝ)) / σ = ω i - ω j by dsimp [ω]; ring,
      ← (integrable_gaussian_cos (ω i - ω j)).2]
    have h2pi_pos : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
    have hsq := Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 * Real.pi by positivity)
    dsimp only [c]; field_simp; linarith [hsq]
  let g (i j : Fin n) (ξ : ℝ) : ℝ :=
    (v i * v j) * (Real.exp (-(1 / 2) * ξ ^ 2) * Real.cos ((ω i - ω j) * ξ))
  have hint (i j : Fin n) : Integrable (g i j) :=
    (integrable_gaussian_cos (ω i - ω j)).1.const_mul (v i * v j)
  let F (ξ : ℝ) : ℝ := Real.exp (-(1 / 2) * ξ ^ 2) *
    Complex.normSq (∑ i : Fin n, (v i : ℂ) * Complex.exp (((ω i * ξ : ℝ) : ℂ) * Complex.I))
  have hF_eq (ξ : ℝ) : (∑ i : Fin n, ∑ j : Fin n, g i j ξ) = F ξ := by
    have hterm (i j : Fin n) : g i j ξ = Real.exp (-(1 / 2) * ξ ^ 2) *
        ((v i * Real.cos (ω i * ξ)) * (v j * Real.cos (ω j * ξ)) +
          (v i * Real.sin (ω i * ξ)) * (v j * Real.sin (ω j * ξ))) := by
      dsimp only [g]; rw [sub_mul, Real.cos_sub]; ring
    simp_rw [hterm, ← Finset.mul_sum]; dsimp only [F]; congr 1
    simp only [Complex.normSq_apply, Complex.re_sum, Complex.im_sum, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.sum_mul]
  have hquad : star v ⬝ᵥ gaussianBlurMatrix n h σ *ᵥ v = c * ∫ ξ : ℝ, F ξ := by
    have hsum : star v ⬝ᵥ gaussianBlurMatrix n h σ *ᵥ v =
        c * ∑ i : Fin n, ∑ j : Fin n, ∫ ξ : ℝ, g i j ξ := by
      simp only [dotProduct, Matrix.mulVec, star_trivial, hentry, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
        dsimp only [g]; rw [integral_const_mul]; ring
    rw [hsum]; congr 1; trans (∑ i : Fin n, ∫ ξ : ℝ, ∑ j : Fin n, g i j ξ)
    · exact Finset.sum_congr rfl fun i _ ↦ (integral_finsetSum Finset.univ fun j _ ↦ hint i j).symm
    · rw [← integral_finsetSum Finset.univ fun i _ ↦
        integrable_finsetSum Finset.univ fun j _ ↦ hint i j]; simp_rw [hF_eq]
  rw [hquad]; have hF_int : Integrable F := by
    rw [show F = fun ξ ↦ ∑ i : Fin n, ∑ j : Fin n, g i j ξ from funext fun ξ ↦ (hF_eq ξ).symm]
    exact integrable_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦ hint i j
  obtain ⟨ξ₀, hξ₀⟩ := exists_trigPoly_ne_zero hv hh hσ
  exact mul_pos (by positivity) (integral_pos_of_integrable_nonneg_ne_zero (by fun_prop) hF_int
    (fun _ ↦ mul_nonneg (Real.exp_nonneg _) (Complex.normSq_nonneg _))
    (mul_ne_zero (Real.exp_ne_zero _) (Complex.normSq_pos.mpr hξ₀).ne'))
/-- For `0 < h` and `0 < σ`, `gaussianBlurMatrix n h σ` has nonzero determinant. -/
theorem det_gaussianBlurMatrix_ne_zero (n : ℕ) {h σ : ℝ} (hh : 0 < h) (hσ : 0 < σ) :
    (gaussianBlurMatrix n h σ).det ≠ 0 := (posDef_gaussianBlurMatrix n hh hσ).det_pos.ne'
/-- For `0 < h` and `0 < σ`, `gaussianBlurMatrix n h σ` has full rank `n`. -/
theorem rank_gaussianBlurMatrix (n : ℕ) {h σ : ℝ} (hh : 0 < h) (hσ : 0 < σ) :
    (gaussianBlurMatrix n h σ).rank = n := by
  simpa only [Fintype.card_fin] using
    Matrix.rank_of_isUnit (gaussianBlurMatrix n h σ) (posDef_gaussianBlurMatrix n hh hσ).isUnit
/-- Concrete instantiation on `n = 128`, `h = 1 / 128`, `σ = 1 / 50` (`0.02`). -/
theorem posDef_gaussianBlurMatrix_128 : (gaussianBlurMatrix 128 (1 / 128) (1 / 50)).PosDef ∧
    (gaussianBlurMatrix 128 (1 / 128) (1 / 50)).rank = 128 :=
  ⟨posDef_gaussianBlurMatrix 128 (by norm_num) (by norm_num),
    rank_gaussianBlurMatrix 128 (by norm_num) (by norm_num)⟩

section MapEquivalence
variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
  (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) (lam : ℝ) (f : EuclideanSpace ℝ n → ℝ)
/-- Unperturbed regularized linear least-squares objective `(lam / 2) * ‖A x - b‖ ^ 2 + f x`. -/
def regLeastSquaresObj (x : EuclideanSpace ℝ n) : ℝ :=
  (lam / 2) * ‖A.toEuclideanLin x - b‖ ^ 2 + f x
theorem regLeastSquaresObj_def (x : EuclideanSpace ℝ n) :
    regLeastSquaresObj A b lam f x = (lam / 2) * ‖A.toEuclideanLin x - b‖ ^ 2 + f x := rfl
/-- Unnormalized Bayesian posterior density kernel `exp (-(lam / 2) * ‖A x - b‖ ^ 2 - f x)`. -/
def posteriorKernel (x : EuclideanSpace ℝ n) : ℝ :=
  Real.exp (-(lam / 2) * ‖A.toEuclideanLin x - b‖ ^ 2 - f x)
theorem posteriorKernel_def (x : EuclideanSpace ℝ n) :
    posteriorKernel A b lam f x = Real.exp (-(lam / 2) * ‖A.toEuclideanLin x - b‖ ^ 2 - f x) := rfl
@[simp, grind =] theorem posteriorKernel_eq_exp_neg_regLeastSquaresObj (x : EuclideanSpace ℝ n) :
    posteriorKernel A b lam f x = Real.exp (-regLeastSquaresObj A b lam f x) := by
  rw [posteriorKernel_def, regLeastSquaresObj_def]; congr 1; ring
/-- **MAP / unperturbed regularized least-squares equivalence.** -/
theorem isMin_regLeastSquares_iff_isMax_posteriorKernel (x : EuclideanSpace ℝ n) :
    IsMinOn (regLeastSquaresObj A b lam f) univ x ↔
      IsMaxOn (posteriorKernel A b lam f) univ x := by
  rw [isMinOn_univ_iff, isMaxOn_univ_iff]; refine forall_congr' fun z ↦ ?_
  rw [posteriorKernel_eq_exp_neg_regLeastSquaresObj, posteriorKernel_eq_exp_neg_regLeastSquaresObj,
    Real.exp_le_exp, neg_le_neg_iff]
end MapEquivalence
end GaussianBlurAndMap

end Papers.arxiv_2302_07012
end
end
