module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dimitri Rothermel, Thomas Schuster,
   "Development of a photothermal measurement model to determine layer thickness of
   multi-layered coating systems with unknown thermal properties", arXiv:2301.10050v1,
   https://arxiv.org/abs/2301.10050. Original paper Copyright (c) 2023 Dimitri Rothermel,
   Thomas Schuster, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties of any kind (Section 5 of CC BY 4.0; legal code:
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Order.LocalExtr
public import Papers.arxiv_2301_10050.ScalingSmoothness

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.Compact

/-!
# Forward and Inverse Operators for Multi-Layered Coating Thicknesses

Formalization of the packed thermophysical parameter space, the multi-frequency photothermal
forward phase operator, the nonlinear least-squares thickness-determination inverse operator, and
the all-at-once objective scaling symmetries from Sections 4.1 and 4.2 of Dimitri Rothermel and
Thomas Schuster, *"Development of a photothermal measurement model to determine layer thickness of
multi-layered coating systems with unknown thermal properties"* (`arXiv:2301.10050v1`):

1. **Parameter packing on the positive orthant**: `posOrthant`, `thermalDiffusivities`,
   `thermalEffusivities`, and `packThermalParams` combining coating diffusivities
   $\alpha \in \mathbb{R}^{m+1}$ and layer-plus-substrate effusivities $e \in \mathbb{R}^{m+2}$
   into $p \in \mathbb{R}^{2m+3}$.
2. **Multi-frequency forward and inverse operators**: `forwardOp` with $C^\infty$ smoothness
   (`forwardOp_contDiffAt`), `leastSquaresMisfit`, `IsInverseMinimizer`, `inverseOp`, noiseless
   residual vanishing (`eq_forwardOp_of_isInverseMinimizer_attained`), single-layer minimizer
   existence (`exists_isInverseMinimizer_oneLayer_of_gap`), and physical witness
   (`oneLayer_inverseMinimizer_witness`).
3. **All-at-once misfit and scaling symmetries**: `allAtOnceMisfit`, quotient scaling
   $L / \sqrt{\alpha} = (c L) / \sqrt{c^2 \alpha}$ (`div_sqrt_scale_eq`), iso-effusive
   diffusivity-thickness scaling (`forwardOp_diffusivity_thickness_scaling`,
   `allAtOnceMisfit_diffusivity_thickness_scaling`), joint air-and-stack scaling
   (`forwardOp_joint_scaling`), and adiabatic vacuum-limit scaling (`forwardOp_vacuum_scaling`).

## Main declarations

* `Papers.arxiv_2301_10050.posOrthant`, `Papers.arxiv_2301_10050.thermalDiffusivities`,
  `Papers.arxiv_2301_10050.thermalEffusivities`, `Papers.arxiv_2301_10050.packThermalParams`,
  `Papers.arxiv_2301_10050.packThermalParams_inj`,
  `Papers.arxiv_2301_10050.mem_posOrthant_packThermalParams_iff`.
* `Papers.arxiv_2301_10050.forwardOp`, `Papers.arxiv_2301_10050.forwardOp_contDiffAt`,
  `Papers.arxiv_2301_10050.leastSquaresMisfit`, `Papers.arxiv_2301_10050.IsInverseMinimizer`,
  `Papers.arxiv_2301_10050.inverseOp`, `Papers.arxiv_2301_10050.inverseOp_mem_posOrthant`,
  `Papers.arxiv_2301_10050.inverseOp_spec`,
  `Papers.arxiv_2301_10050.isInverseMinimizer_of_attained`,
  `Papers.arxiv_2301_10050.eq_forwardOp_of_isInverseMinimizer_attained`,
  `Papers.arxiv_2301_10050.exists_isInverseMinimizer_oneLayer_of_gap`,
  `Papers.arxiv_2301_10050.oneLayer_inverseMinimizer_witness`.
* `Papers.arxiv_2301_10050.allAtOnceMisfit`, `Papers.arxiv_2301_10050.div_sqrt_scale_eq`,
  `Papers.arxiv_2301_10050.exp_neg_two_mul_waveNumber_eq`,
  `Papers.arxiv_2301_10050.forwardOp_diffusivity_thickness_scaling`,
  `Papers.arxiv_2301_10050.allAtOnceMisfit_diffusivity_thickness_scaling`,
  `Papers.arxiv_2301_10050.forwardOp_joint_scaling`,
  `Papers.arxiv_2301_10050.forwardOp_vacuum_scaling`.

## Source correspondence

* `thermography_multi_layers_arXiv.tex` (`arXiv:2301.10050v1`):
  - Section 4.1: `posOrthant`,
    `thermalDiffusivities`, `thermalEffusivities`, `packThermalParams`, `forwardOp`,
    `forwardOp_contDiffAt`, `leastSquaresMisfit`, `IsInverseMinimizer`, `inverseOp`,
    `exists_isInverseMinimizer_oneLayer_of_gap`, `oneLayer_inverseMinimizer_witness`.
  - Section 4.2: `allAtOnceMisfit`, `div_sqrt_scale_eq`,
    `exp_neg_two_mul_waveNumber_eq`, `forwardOp_diffusivity_thickness_scaling`,
    `allAtOnceMisfit_diffusivity_thickness_scaling`, `forwardOp_joint_scaling`,
    `forwardOp_vacuum_scaling`.

## Formalization Notes

In Section 4.2, the unnumbered display following `\eqref{allatonceApproach}` writes
$\|F_n(p, L) - \varphi_{\mathrm{meas}}\|_2 = \|F_n(\tilde{c}^2 p, \tilde{c} L) -
\varphi_{\mathrm{meas}}\|_2$ for $\tilde{c} > 0$. Because the ambient air effusivity $e_0 > 0$ is
external to $p$, rescaling $e_1 \mapsto \tilde{c}^2 e_1$ alters the front reflection $R_0$ when
$e_0 > 0$ and $\tilde{c} \neq 1$. Exact invariance holds for all $e_0$ under iso-effusive scaling
$(\alpha, e, L) \mapsto (\tilde{c}^2 \alpha, e, \tilde{c} L)$, under joint scaling
$(e_0, p, L) \mapsto (\tilde{c}^2 e_0, \tilde{c}^2 p, \tilde{c} L)$, and for $e_0 = 0$; see
`Errata.lean`.
-/

public section

open Filter Topology

namespace Papers.arxiv_2301_10050

section ParameterPacking

/-- Strict positive orthant $\mathbb{R}_+^d = \{x \in \mathbb{R}^d \mid \forall i,\, 0 < x_i\}$. -/
def posOrthant (d : ℕ) : Set (Fin d → ℝ) := {x | ∀ i, 0 < x i}

theorem posOrthant_def (d : ℕ) : posOrthant d = {x | ∀ i, 0 < x i} := by rfl

@[simp]
theorem mem_posOrthant {d : ℕ} {x : Fin d → ℝ} : x ∈ posOrthant d ↔ ∀ i, 0 < x i := by rfl

/-- Positive scalar multiplication preserves membership in `posOrthant`. -/
theorem smul_mem_posOrthant {d : ℕ} {x : Fin d → ℝ} (hx : x ∈ posOrthant d)
    {c : ℝ} (hc : 0 < c) : c • x ∈ posOrthant d := by
  rw [mem_posOrthant] at hx ⊢; exact fun i ↦ mul_pos hc (hx i)

/-- Coating thermal diffusivity vector $(\alpha_1, \dots, \alpha_{m+1}) \in \mathbb{R}^{m+1}$
extracted from the packed thermal parameter vector $p \in \mathbb{R}^{2m+3}$. -/
def thermalDiffusivities {m : ℕ} (p : Fin (2 * m + 3) → ℝ) : Fin (m + 1) → ℝ :=
  fun i ↦ p ⟨i.1, by omega⟩

theorem thermalDiffusivities_def {m : ℕ} (p : Fin (2 * m + 3) → ℝ) :
    thermalDiffusivities p = fun i ↦ p ⟨i.1, by omega⟩ := by rfl

@[simp]
theorem thermalDiffusivities_apply {m : ℕ} (p : Fin (2 * m + 3) → ℝ) (i : Fin (m + 1)) :
    thermalDiffusivities p i = p ⟨i.1, by omega⟩ := by rfl

/-- Coating-and-substrate thermal effusivity vector $(e_1, \dots, e_{m+2}) \in \mathbb{R}^{m+2}$
extracted from the packed thermal parameter vector $p \in \mathbb{R}^{2m+3}$. -/
def thermalEffusivities {m : ℕ} (p : Fin (2 * m + 3) → ℝ) : Fin (m + 2) → ℝ :=
  fun i ↦ p ⟨m + 1 + i.1, by omega⟩

theorem thermalEffusivities_def {m : ℕ} (p : Fin (2 * m + 3) → ℝ) :
    thermalEffusivities p = fun i ↦ p ⟨m + 1 + i.1, by omega⟩ := by rfl

@[simp]
theorem thermalEffusivities_apply {m : ℕ} (p : Fin (2 * m + 3) → ℝ) (i : Fin (m + 2)) :
    thermalEffusivities p i = p ⟨m + 1 + i.1, by omega⟩ := by rfl

/-- Block packing of coating thermal diffusivities $\alpha \in \mathbb{R}^{m+1}$ and layer-plus-
substrate thermal effusivities $e \in \mathbb{R}^{m+2}$ into
$p = (\alpha_1, \dots, \alpha_{m+1}, e_1, \dots, e_{m+2})^T \in \mathbb{R}^{2m+3}$. -/
def packThermalParams {m : ℕ} (α : Fin (m + 1) → ℝ) (e : Fin (m + 2) → ℝ) :
    Fin (2 * m + 3) → ℝ :=
  fun k ↦ if hk : k.1 < m + 1 then α ⟨k.1, hk⟩ else e ⟨k.1 - (m + 1), by omega⟩

theorem packThermalParams_def {m : ℕ} (α : Fin (m + 1) → ℝ) (e : Fin (m + 2) → ℝ) :
    packThermalParams α e =
      fun k ↦ if hk : k.1 < m + 1 then α ⟨k.1, hk⟩ else e ⟨k.1 - (m + 1), by omega⟩ := by rfl

@[simp]
theorem packThermalParams_apply_left {m : ℕ} (α : Fin (m + 1) → ℝ) (e : Fin (m + 2) → ℝ)
    (i : Fin (m + 1)) : packThermalParams α e ⟨i.1, by omega⟩ = α i := by
  rw [packThermalParams_def]; dsimp only
  split_ifs with h
  · rfl
  · exact absurd i.isLt h

@[simp]
theorem packThermalParams_apply_right {m : ℕ} (α : Fin (m + 1) → ℝ) (e : Fin (m + 2) → ℝ)
    (i : Fin (m + 2)) : packThermalParams α e ⟨m + 1 + i.1, by omega⟩ = e i := by
  rw [packThermalParams_def]; dsimp only
  split_ifs with h
  · change m + 1 + i.1 < m + 1 at h; omega
  · congr 1; ext; change m + 1 + i.1 - (m + 1) = i.1; omega

@[simp]
theorem thermalDiffusivities_packThermalParams {m : ℕ}
    (α : Fin (m + 1) → ℝ) (e : Fin (m + 2) → ℝ) :
    thermalDiffusivities (packThermalParams α e) = α := by ext i; simp

@[simp]
theorem thermalEffusivities_packThermalParams {m : ℕ}
    (α : Fin (m + 1) → ℝ) (e : Fin (m + 2) → ℝ) :
    thermalEffusivities (packThermalParams α e) = e := by ext i; simp

@[simp]
theorem packThermalParams_eta {m : ℕ} (p : Fin (2 * m + 3) → ℝ) :
    packThermalParams (thermalDiffusivities p) (thermalEffusivities p) = p := by
  ext k
  by_cases hk : k.1 < m + 1
  · exact packThermalParams_apply_left (thermalDiffusivities p)
      (thermalEffusivities p) ⟨k.1, hk⟩
  · have h := packThermalParams_apply_right (thermalDiffusivities p)
      (thermalEffusivities p) ⟨k.1 - (m + 1), by omega⟩
    have hk_eq : (⟨m + 1 + (k.1 - (m + 1)), by omega⟩ : Fin (2 * m + 3)) = k :=
      Fin.ext (by dsimp only; omega)
    rw [thermalEffusivities_apply, hk_eq] at h; exact h

/-- Joint injectivity of `packThermalParams` in the diffusivity-effusivity pair $(\alpha, e)$. -/
theorem packThermalParams_inj {m : ℕ} {α α' : Fin (m + 1) → ℝ} {e e' : Fin (m + 2) → ℝ}
    (h : packThermalParams α e = packThermalParams α' e') : α = α' ∧ e = e' := by
  refine ⟨?_, ?_⟩
  · simpa using congrArg thermalDiffusivities h
  · simpa using congrArg thermalEffusivities h

/-- Positive-orthant membership equivalence for packed thermal parameter vectors. -/
theorem mem_posOrthant_packThermalParams_iff {m : ℕ}
    {α : Fin (m + 1) → ℝ} {e : Fin (m + 2) → ℝ} :
    packThermalParams α e ∈ posOrthant (2 * m + 3) ↔
      α ∈ posOrthant (m + 1) ∧ e ∈ posOrthant (m + 2) := by
  rw [mem_posOrthant, mem_posOrthant, mem_posOrthant]
  refine ⟨fun hp ↦ ⟨fun i ↦ by simpa using hp ⟨i.1, by omega⟩,
    fun i ↦ by simpa using hp ⟨m + 1 + i.1, by omega⟩⟩, ?_⟩
  rintro ⟨hα, he⟩ k
  by_cases hk : k.1 < m + 1
  · rw [packThermalParams_apply_left α e ⟨k.1, hk⟩]; exact hα ⟨k.1, hk⟩
  · have h := packThermalParams_apply_right α e ⟨k.1 - (m + 1), by omega⟩
    have hk_eq : (⟨m + 1 + (k.1 - (m + 1)), by omega⟩ : Fin (2 * m + 3)) = k :=
      Fin.ext (by dsimp only; omega)
    rw [hk_eq] at h; rw [h]; exact he ⟨k.1 - (m + 1), by omega⟩

/-- Positive-orthant preservation for `thermalDiffusivities`. -/
theorem thermalDiffusivities_mem_posOrthant {m : ℕ} {p : Fin (2 * m + 3) → ℝ}
    (hp : p ∈ posOrthant (2 * m + 3)) : thermalDiffusivities p ∈ posOrthant (m + 1) := by
  rw [mem_posOrthant] at hp ⊢; exact fun i ↦ hp ⟨i.1, by omega⟩

/-- Positive-orthant preservation for `thermalEffusivities`. -/
theorem thermalEffusivities_mem_posOrthant {m : ℕ} {p : Fin (2 * m + 3) → ℝ}
    (hp : p ∈ posOrthant (2 * m + 3)) : thermalEffusivities p ∈ posOrthant (m + 2) := by
  rw [mem_posOrthant] at hp ⊢; exact fun i ↦ hp ⟨m + 1 + i.1, by omega⟩

/-- Scalar multiplication distributes over `packThermalParams`. -/
theorem smul_packThermalParams {m : ℕ} (s : ℝ)
    (α : Fin (m + 1) → ℝ) (e : Fin (m + 2) → ℝ) :
    s • packThermalParams α e = packThermalParams (s • α) (s • e) := by
  ext k; simp only [Pi.smul_apply, smul_eq_mul, packThermalParams_def]; split_ifs <;> rfl

@[simp]
theorem thermalDiffusivities_smul {m : ℕ} (s : ℝ) (p : Fin (2 * m + 3) → ℝ) :
    thermalDiffusivities (s • p) = s • thermalDiffusivities p := by rfl

@[simp]
theorem thermalEffusivities_smul {m : ℕ} (s : ℝ) (p : Fin (2 * m + 3) → ℝ) :
    thermalEffusivities (s • p) = s • thermalEffusivities p := by rfl

end ParameterPacking

section ForwardAndInverseOperator

/-- Multi-frequency photothermal forward operator $F_{m+1} \colon \mathbb{R}^{m+1} \to
\mathbb{R}^q$ mapping coating layer thicknesses $L = (L_1, \dots, L_{m+1})$ to the Euclidean
vector of surface temperature phase angles across frequencies $\omega_1, \dots, \omega_q$. -/
noncomputable def forwardOp (m q : ℕ) (e₀ : ℝ) (p : Fin (2 * m + 3) → ℝ)
    (ω : Fin q → ℝ) (L : Fin (m + 1) → ℝ) : EuclideanSpace ℝ (Fin q) :=
  (WithLp.equiv 2 (Fin q → ℝ)).symm fun r ↦
    surfacePhase m e₀ (thermalEffusivities p) (thermalDiffusivities p) L (ω r)

theorem forwardOp_def (m q : ℕ) (e₀ : ℝ) (p : Fin (2 * m + 3) → ℝ)
    (ω : Fin q → ℝ) (L : Fin (m + 1) → ℝ) :
    forwardOp m q e₀ p ω L = (WithLp.equiv 2 (Fin q → ℝ)).symm fun r ↦
      surfacePhase m e₀ (thermalEffusivities p) (thermalDiffusivities p) L (ω r) := by rfl

@[simp]
theorem forwardOp_apply (m q : ℕ) (e₀ : ℝ) (p : Fin (2 * m + 3) → ℝ)
    (ω : Fin q → ℝ) (L : Fin (m + 1) → ℝ) (r : Fin q) :
    forwardOp m q e₀ p ω L r =
      surfacePhase m e₀ (thermalEffusivities p) (thermalDiffusivities p) L (ω r) := by rfl

/-- Real-analytic ($C^\infty$) smoothness of `forwardOp` in the coating thickness vector
$L \in \mathbb{R}^{m+1}$ at any positive parameter and thickness configuration. -/
theorem forwardOp_contDiffAt (m q : ℕ) {e₀ : ℝ} {p : Fin (2 * m + 3) → ℝ}
    {ω : Fin q → ℝ} {L : Fin (m + 1) → ℝ}
    (he₀ : 0 < e₀) (hp : p ∈ posOrthant (2 * m + 3))
    (hω : ∀ r, 0 < ω r) (hL : L ∈ posOrthant (m + 1)) :
    ContDiffAt ℝ ⊤ (fun L' : Fin (m + 1) → ℝ ↦ forwardOp m q e₀ p ω L') L := by
  have he := mem_posOrthant.mp (thermalEffusivities_mem_posOrthant hp)
  have hα := mem_posOrthant.mp (thermalDiffusivities_mem_posOrthant hp)
  have hpi : ContDiffAt ℝ ⊤
      (fun (L' : Fin (m + 1) → ℝ) (r : Fin q) ↦
        surfacePhase m e₀ (thermalEffusivities p) (thermalDiffusivities p) L' (ω r)) L :=
    contDiffAt_pi.mpr fun r ↦ contDiffAt_surfacePhase m he₀ he hα (mem_posOrthant.mp hL) (hω r)
  let eLp : (Fin q → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin q) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin q ↦ ℝ)).symm.toContinuousLinearMap
  have hcomp := eLp.contDiff.contDiffAt.comp L hpi
  have hfn : (⇑eLp ∘ fun L' r ↦
      surfacePhase m e₀ (thermalEffusivities p) (thermalDiffusivities p) L' (ω r)) =
      fun L' : Fin (m + 1) → ℝ ↦ forwardOp m q e₀ p ω L' := by
    ext L' r; rw [Function.comp_apply, forwardOp_apply]; rfl
  rwa [hfn] at hcomp

/-- Nonlinear least-squares misfit functional
$L \mapsto \|F_{m+1}(L) - \varphi_{\tilde{T},\mathrm{meas}}\|_2^2$ for coating layer thickness
determination at fixed thermal parameters $p$. -/
noncomputable def leastSquaresMisfit (m q : ℕ) (e₀ : ℝ) (p : Fin (2 * m + 3) → ℝ)
    (ω : Fin q → ℝ) (φ_meas : EuclideanSpace ℝ (Fin q)) (L : Fin (m + 1) → ℝ) : ℝ :=
  ‖forwardOp m q e₀ p ω L - φ_meas‖ ^ 2

theorem leastSquaresMisfit_def (m q : ℕ) (e₀ : ℝ) (p : Fin (2 * m + 3) → ℝ)
    (ω : Fin q → ℝ) (φ_meas : EuclideanSpace ℝ (Fin q)) (L : Fin (m + 1) → ℝ) :
    leastSquaresMisfit m q e₀ p ω φ_meas L = ‖forwardOp m q e₀ p ω L - φ_meas‖ ^ 2 := by rfl

/-- Coordinate sum-of-squares expansion of `leastSquaresMisfit`. -/
theorem leastSquaresMisfit_eq_sum (m q : ℕ) (e₀ : ℝ) (p : Fin (2 * m + 3) → ℝ)
    (ω : Fin q → ℝ) (φ_meas : EuclideanSpace ℝ (Fin q)) (L : Fin (m + 1) → ℝ) :
    leastSquaresMisfit m q e₀ p ω φ_meas L =
      ∑ r : Fin q, (forwardOp m q e₀ p ω L r - φ_meas r) ^ 2 := by
  rw [leastSquaresMisfit_def, EuclideanSpace.real_norm_sq_eq]; simp [PiLp.sub_apply]

/-- Non-negativity of `leastSquaresMisfit`. -/
theorem leastSquaresMisfit_nonneg (m q : ℕ) (e₀ : ℝ) (p : Fin (2 * m + 3) → ℝ)
    (ω : Fin q → ℝ) (φ_meas : EuclideanSpace ℝ (Fin q)) (L : Fin (m + 1) → ℝ) :
    0 ≤ leastSquaresMisfit m q e₀ p ω φ_meas L := by
  rw [leastSquaresMisfit_def]; positivity

/-- Vanishing characterization of `leastSquaresMisfit`. -/
theorem leastSquaresMisfit_eq_zero_iff (m q : ℕ) (e₀ : ℝ) (p : Fin (2 * m + 3) → ℝ)
    (ω : Fin q → ℝ) (φ_meas : EuclideanSpace ℝ (Fin q)) (L : Fin (m + 1) → ℝ) :
    leastSquaresMisfit m q e₀ p ω φ_meas L = 0 ↔ forwardOp m q e₀ p ω L = φ_meas := by
  rw [leastSquaresMisfit_def, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero]

/-- Global optimality predicate characterizing a coating thickness vector $L \in \mathbb{R}_+^{m+1}$
minimizing `leastSquaresMisfit` over the positive orthant $\mathbb{R}_+^{m+1}$. -/
def IsInverseMinimizer (m q : ℕ) (e₀ : ℝ) (p : Fin (2 * m + 3) → ℝ)
    (ω : Fin q → ℝ) (φ_meas : EuclideanSpace ℝ (Fin q)) (L : Fin (m + 1) → ℝ) : Prop :=
  L ∈ posOrthant (m + 1) ∧ IsMinOn (leastSquaresMisfit m q e₀ p ω φ_meas) (posOrthant (m + 1)) L

theorem isInverseMinimizer_def (m q : ℕ) (e₀ : ℝ) (p : Fin (2 * m + 3) → ℝ)
    (ω : Fin q → ℝ) (φ_meas : EuclideanSpace ℝ (Fin q)) (L : Fin (m + 1) → ℝ) :
    IsInverseMinimizer m q e₀ p ω φ_meas L ↔
      L ∈ posOrthant (m + 1) ∧
        IsMinOn (leastSquaresMisfit m q e₀ p ω φ_meas) (posOrthant (m + 1)) L := by rfl

/-- Nonlinear least-squares inverse operator $G_{m+1} \colon \mathbb{R}^q \to \mathbb{R}_+^{m+1}$
selecting a global minimizer of `leastSquaresMisfit` on $\mathbb{R}_+^{m+1}$ whenever one exists,
and defaulting to the positive unit thickness vector $(1, \dots, 1) \in \mathbb{R}_+^{m+1}$
otherwise. -/
noncomputable def inverseOp (m q : ℕ) (e₀ : ℝ) (p : Fin (2 * m + 3) → ℝ)
    (ω : Fin q → ℝ) (φ_meas : EuclideanSpace ℝ (Fin q)) : Fin (m + 1) → ℝ := by
  classical
  exact if h : ∃ L, IsInverseMinimizer m q e₀ p ω φ_meas L then h.choose else fun _ ↦ 1

private theorem inverseOp_eq_ite (m q : ℕ) (e₀ : ℝ) (p : Fin (2 * m + 3) → ℝ)
    (ω : Fin q → ℝ) (φ_meas : EuclideanSpace ℝ (Fin q)) :
    inverseOp m q e₀ p ω φ_meas =
      @dite _ (∃ L, IsInverseMinimizer m q e₀ p ω φ_meas L) (Classical.propDecidable _)
        (fun h ↦ h.choose) (fun _ ↦ fun _ ↦ 1) := by rfl

/-- The thickness vector selected by `inverseOp` always belongs to $\mathbb{R}_+^{m+1}$. -/
theorem inverseOp_mem_posOrthant (m q : ℕ) (e₀ : ℝ) (p : Fin (2 * m + 3) → ℝ)
    (ω : Fin q → ℝ) (φ_meas : EuclideanSpace ℝ (Fin q)) :
    inverseOp m q e₀ p ω φ_meas ∈ posOrthant (m + 1) := by
  rw [inverseOp_eq_ite]; split_ifs with h
  · exact (isInverseMinimizer_def m q e₀ p ω φ_meas h.choose).mp h.choose_spec |>.1
  · rw [mem_posOrthant]; exact fun _ ↦ one_pos

/-- Selection specification for `inverseOp`: whenever a global minimizer exists on
$\mathbb{R}_+^{m+1}$, `inverseOp` returns a global minimizer. -/
theorem inverseOp_spec {m q : ℕ} {e₀ : ℝ} {p : Fin (2 * m + 3) → ℝ}
    {ω : Fin q → ℝ} {φ_meas : EuclideanSpace ℝ (Fin q)}
    (h : ∃ L, IsInverseMinimizer m q e₀ p ω φ_meas L) :
    IsInverseMinimizer m q e₀ p ω φ_meas (inverseOp m q e₀ p ω φ_meas) := by
  rw [inverseOp_eq_ite]; split_ifs; exact h.choose_spec

/-- Exact noiseless optimality: any positive thickness vector $L \in \mathbb{R}_+^{m+1}$ attaining
$\varphi_{\tilde{T},\mathrm{meas}} = F_{m+1}(L)$ is a global minimizer of `leastSquaresMisfit`. -/
theorem isInverseMinimizer_of_attained {m q : ℕ} {e₀ : ℝ} {p : Fin (2 * m + 3) → ℝ}
    {ω : Fin q → ℝ} {φ_meas : EuclideanSpace ℝ (Fin q)} {L : Fin (m + 1) → ℝ}
    (hL : L ∈ posOrthant (m + 1)) (hatt : forwardOp m q e₀ p ω L = φ_meas) :
    IsInverseMinimizer m q e₀ p ω φ_meas L := by
  rw [isInverseMinimizer_def]; refine ⟨hL, fun L' _ ↦ ?_⟩
  change leastSquaresMisfit m q e₀ p ω φ_meas L ≤ leastSquaresMisfit m q e₀ p ω φ_meas L'
  rw [(leastSquaresMisfit_eq_zero_iff m q e₀ p ω φ_meas L).mpr hatt]
  exact leastSquaresMisfit_nonneg m q e₀ p ω φ_meas L'

/-- Residual vanishing for noiseless data: when $\varphi_{\tilde{T},\mathrm{meas}} =
F_{m+1}(L_{\mathrm{true}})$ for $L_{\mathrm{true}} \in \mathbb{R}_+^{m+1}$, every global minimizer
$L'$ achieves zero misfit and reproduces $F_{m+1}(L') = \varphi_{\tilde{T},\mathrm{meas}}$. -/
theorem eq_forwardOp_of_isInverseMinimizer_attained {m q : ℕ} {e₀ : ℝ}
    {p : Fin (2 * m + 3) → ℝ} {ω : Fin q → ℝ} {φ_meas : EuclideanSpace ℝ (Fin q)}
    {L_true L' : Fin (m + 1) → ℝ}
    (hL_true : L_true ∈ posOrthant (m + 1)) (hatt : forwardOp m q e₀ p ω L_true = φ_meas)
    (hL' : IsInverseMinimizer m q e₀ p ω φ_meas L') :
    leastSquaresMisfit m q e₀ p ω φ_meas L' = 0 ∧ forwardOp m q e₀ p ω L' = φ_meas := by
  rw [isInverseMinimizer_def] at hL'
  have hle : leastSquaresMisfit m q e₀ p ω φ_meas L' ≤
      leastSquaresMisfit m q e₀ p ω φ_meas L_true := hL'.2 hL_true
  rw [(leastSquaresMisfit_eq_zero_iff m q e₀ p ω φ_meas L_true).mpr hatt] at hle
  have hzero := le_antisymm hle (leastSquaresMisfit_nonneg m q e₀ p ω φ_meas L')
  exact ⟨hzero, (leastSquaresMisfit_eq_zero_iff m q e₀ p ω φ_meas L').mp hzero⟩

private lemma tendsto_surfacePhase_oneLayer_zero {e₀ : ℝ} {e : Fin 2 → ℝ}
    (he₀ : 0 < e₀) (he : ∀ i, 0 < e i) (α : Fin 1 → ℝ) (ω₀ : ℝ) :
    Tendsto (fun x : ℝ ↦ surfacePhase 0 e₀ e α (fun _ ↦ x) ω₀) (𝓝 0) (𝓝 0) := by
  set r₀ : ℝ := reflectionCoeff (e 0) e₀
  set r₁ : ℝ := reflectionCoeff (e 0) (e 1)
  have hr₀ : |r₀| < 1 := abs_reflection_lt_one (he 0) he₀
  have hr₁ : |r₁| < 1 := abs_reflection_lt_one (he 0) (he 1)
  let g : ℝ → ℂ := fun x ↦ (r₁ : ℂ) * Complex.exp (-2 * waveNumber (α 0) ω₀ * (x : ℂ))
  have hg_cont : Continuous g := continuous_const.mul
    (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))
  have hg0 : g 0 = (r₁ : ℂ) := by simp [g]
  have hden0 : 1 - (r₀ : ℂ) * g 0 ≠ 0 := by
    rw [hg0]; exact one_sub_mul_ne_zero_of_lt_one hr₀ (by simpa using hr₁)
  let resp : ℝ → ℂ := fun x ↦ (1 + g x) / (1 - (r₀ : ℂ) * g x)
  have hresp_eq : ∀ x : ℝ, surfaceResponse 0 e₀ e α (fun _ ↦ x) ω₀ = resp x := fun x ↦ by
    rw [surfaceResponse_def, effectiveGamma_zero, surfaceTransfer_def]
  have hresp_cont : ContinuousAt resp 0 :=
    (continuousAt_const.add hg_cont.continuousAt).div
      (continuousAt_const.sub (continuousAt_const.mul hg_cont.continuousAt)) hden0
  have hresp0_cast : resp 0 = (((1 + r₁) / (1 - r₀ * r₁) : ℝ) : ℂ) := by
    dsimp only [resp]; rw [hg0]
    simp only [Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_one,
      Complex.ofReal_sub, Complex.ofReal_mul]
  have hre0 : (resp 0).re = (1 + r₁) / (1 - r₀ * r₁) := by rw [hresp0_cast, Complex.ofReal_re]
  have him0 : (resp 0).im = 0 := by rw [hresp0_cast, Complex.ofReal_im]
  have hre0_pos : 0 < (resp 0).re := by
    rw [hre0]; exact div_pos (by linarith [(abs_lt.mp hr₁).1])
      (by nlinarith [abs_nonneg r₀, abs_nonneg r₁, abs_lt.mp hr₀, abs_lt.mp hr₁])
  let phase : ℝ → ℝ := fun x ↦ Real.arctan ((resp x).im / (resp x).re)
  have hphase_eq : (fun x : ℝ ↦ surfacePhase 0 e₀ e α (fun _ ↦ x) ω₀) = phase := by
    ext x; rw [surfacePhase_def, hresp_eq x]
  have hphase_cont : ContinuousAt phase 0 := Real.continuous_arctan.continuousAt.comp
    ((Complex.continuous_im.continuousAt.comp hresp_cont).div
      (Complex.continuous_re.continuousAt.comp hresp_cont) hre0_pos.ne')
  have hphase0 : phase 0 = 0 := by dsimp only [phase]; rw [him0, zero_div, Real.arctan_zero]
  rw [hphase_eq]; have ht := hphase_cont.tendsto; rwa [hphase0] at ht

private lemma tendsto_leastSquaresMisfit_of_tendsto_phase (q : ℕ) (e₀ : ℝ) (p : Fin 3 → ℝ)
    (ω : Fin q → ℝ) (φ_meas : EuclideanSpace ℝ (Fin q)) {F : Filter ℝ}
    (hcoord : ∀ r : Fin q, Tendsto (fun x : ℝ ↦ surfacePhase 0 e₀
      (thermalEffusivities p) (thermalDiffusivities p) (fun _ ↦ x) (ω r)) F (𝓝 0)) :
    Tendsto (fun x : ℝ ↦ leastSquaresMisfit 0 q e₀ p ω φ_meas (fun _ ↦ x))
      F (𝓝 (‖φ_meas‖ ^ 2)) := by
  have hpi : Tendsto (fun (x : ℝ) (r : Fin q) ↦ surfacePhase 0 e₀
      (thermalEffusivities p) (thermalDiffusivities p) (fun _ ↦ x) (ω r)) F (𝓝 0) :=
    tendsto_pi_nhds.mpr hcoord
  let eLp := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin q ↦ ℝ)).symm
  have hfwd : Tendsto (fun x : ℝ ↦ forwardOp 0 q e₀ p ω (fun _ ↦ x)) F (𝓝 0) := by
    have hcomp := eLp.continuous.continuousAt.tendsto.comp hpi
    rw [map_zero] at hcomp
    have hfn : (⇑eLp ∘ fun x r ↦ surfacePhase 0 e₀
        (thermalEffusivities p) (thermalDiffusivities p) (fun _ ↦ x) (ω r)) =
        fun x : ℝ ↦ forwardOp 0 q e₀ p ω (fun _ ↦ x) := by
      ext x r; rw [Function.comp_apply, forwardOp_apply]; rfl
    rwa [hfn] at hcomp
  have hmis : Tendsto (fun x : ℝ ↦ ‖forwardOp 0 q e₀ p ω (fun _ ↦ x) - φ_meas‖ ^ 2)
      F (𝓝 (‖(0 : EuclideanSpace ℝ (Fin q)) - φ_meas‖ ^ 2)) :=
    ((continuous_id.sub continuous_const).norm.pow 2).continuousAt.tendsto.comp hfwd
  rw [zero_sub, norm_neg] at hmis
  simpa only [← leastSquaresMisfit_def] using hmis

/-- Existence of a global minimizer over $\mathbb{R}_+^1$ for the single-layer nonlinear
least-squares inverse problem whenever some positive thickness $L_0 \in \mathbb{R}_+^1$ achieves a
misfit strictly below the zero-phase boundary limit $\|\varphi_{\tilde{T},\mathrm{meas}}\|_2^2$. -/
theorem exists_isInverseMinimizer_oneLayer_of_gap (q : ℕ) {e₀ : ℝ} {p : Fin 3 → ℝ}
    {ω : Fin q → ℝ} {φ_meas : EuclideanSpace ℝ (Fin q)}
    (he₀ : 0 < e₀) (hp : p ∈ posOrthant 3) (hω : ∀ r, 0 < ω r)
    (hgap : ∃ L₀ ∈ posOrthant 1, leastSquaresMisfit 0 q e₀ p ω φ_meas L₀ < ‖φ_meas‖ ^ 2) :
    ∃ L, IsInverseMinimizer 0 q e₀ p ω φ_meas L := by
  obtain ⟨L₀, hL₀, hgap_lt⟩ := hgap
  let J₁ : ℝ → ℝ := fun x ↦ leastSquaresMisfit 0 q e₀ p ω φ_meas (fun _ ↦ x)
  have hL₀_eq : (fun _ : Fin 1 ↦ L₀ 0) = L₀ := by ext i; fin_cases i; rfl
  set x₀ : ℝ := L₀ 0
  have hx₀_pos : 0 < x₀ := mem_posOrthant.mp hL₀ 0
  have hJx₀_lt : J₁ x₀ < ‖φ_meas‖ ^ 2 := by dsimp only [J₁]; rwa [hL₀_eq]
  have he := mem_posOrthant.mp (thermalEffusivities_mem_posOrthant (m := 0) hp)
  have hα := mem_posOrthant.mp (thermalDiffusivities_mem_posOrthant (m := 0) hp)
  have hlim0 : Tendsto J₁ (𝓝 0) (𝓝 (‖φ_meas‖ ^ 2)) :=
    tendsto_leastSquaresMisfit_of_tendsto_phase q e₀ p ω φ_meas fun r ↦
      tendsto_surfacePhase_oneLayer_zero he₀ he (thermalDiffusivities (m := 0) p) (ω r)
  have hlim_top : Tendsto J₁ atTop (𝓝 (‖φ_meas‖ ^ 2)) := by
    refine tendsto_leastSquaresMisfit_of_tendsto_phase q e₀ p ω φ_meas fun r ↦ ?_
    have ht := tendsto_surfacePhase_topLayer_atTop 0 e₀ he hα (fun _ ↦ one_pos) (hω r)
    have hupd : (fun x : ℝ ↦ surfacePhase 0 e₀ (thermalEffusivities p) (thermalDiffusivities p)
        (Function.update (fun _ : Fin 1 ↦ (1 : ℝ)) 0 x) (ω r)) =
        fun x : ℝ ↦ surfacePhase 0 e₀ (thermalEffusivities p) (thermalDiffusivities p)
          (fun _ ↦ x) (ω r) := by ext x; congr 1; ext i; fin_cases i; rfl
    rwa [hupd] at ht
  set M : ℝ := (J₁ x₀ + ‖φ_meas‖ ^ 2) / 2
  have hx₀_lt_M : J₁ x₀ < M := by dsimp only [M]; linarith
  have hM_lt : M < ‖φ_meas‖ ^ 2 := by dsimp only [M]; linarith
  obtain ⟨δ, hδ_pos, hδ_ball⟩ :=
    Metric.tendsto_nhds_nhds.mp hlim0 (‖φ_meas‖ ^ 2 - M) (sub_pos.mpr hM_lt)
  obtain ⟨B, hB_top⟩ := eventually_atTop.mp (hlim_top (Ioi_mem_nhds hM_lt))
  set a : ℝ := min (δ / 2) x₀
  set b : ℝ := max B x₀
  have ha_pos : 0 < a := lt_min (half_pos hδ_pos) hx₀_pos
  have ha_le : a ≤ x₀ := min_le_right _ _
  have hle_b : x₀ ≤ b := le_max_right _ _
  have hcont_Icc : ContinuousOn J₁ (Set.Icc a b) := by
    intro x hx
    have hL_pos : (fun _ : Fin 1 ↦ x) ∈ posOrthant 1 :=
      mem_posOrthant.mpr fun _ ↦ lt_of_lt_of_le ha_pos hx.1
    have h1 : ContinuousAt (fun y : ℝ ↦ forwardOp 0 q e₀ p ω (fun _ ↦ y)) x :=
      ContinuousAt.comp (g := fun L' : Fin 1 → ℝ ↦ forwardOp 0 q e₀ p ω L')
        (forwardOp_contDiffAt 0 q he₀ hp hω hL_pos).continuousAt
        (continuous_pi fun _ ↦ continuous_id).continuousAt
    have h2 : ContinuousAt (fun y : ℝ ↦ ‖forwardOp 0 q e₀ p ω (fun _ ↦ y) - φ_meas‖ ^ 2) x :=
      ContinuousAt.comp (g := fun v : EuclideanSpace ℝ (Fin q) ↦ ‖v - φ_meas‖ ^ 2)
        ((continuous_id.sub continuous_const).norm.pow 2).continuousAt h1
    have hJ₁_eq : (fun y : ℝ ↦ ‖forwardOp 0 q e₀ p ω (fun _ ↦ y) - φ_meas‖ ^ 2) = J₁ := by
      ext y; dsimp only [J₁]; rw [leastSquaresMisfit_def]
    rw [hJ₁_eq] at h2; exact h2.continuousWithinAt
  obtain ⟨x_min, hx_min_mem, hx_min_isMin⟩ :=
    isCompact_Icc.exists_isMinOn ⟨x₀, ha_le, hle_b⟩ hcont_Icc
  refine ⟨fun _ ↦ x_min, ?_⟩
  rw [isInverseMinimizer_def]
  refine ⟨mem_posOrthant.mpr fun _ ↦ lt_of_lt_of_le ha_pos hx_min_mem.1, fun L' hL' ↦ ?_⟩
  have hL'_eq : (fun _ : Fin 1 ↦ L' 0) = L' := by ext i; fin_cases i; rfl
  rw [← hL'_eq]; change J₁ x_min ≤ J₁ (L' 0)
  have hmin_le_x₀ : J₁ x_min ≤ J₁ x₀ := hx_min_isMin ⟨ha_le, hle_b⟩
  rcases lt_or_ge (L' 0) a with hlt_a | hge_a
  · have hdist : dist (L' 0) 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos (mem_posOrthant.mp hL' 0)]
      exact lt_of_lt_of_le hlt_a (le_trans (min_le_left _ _) (half_lt_self hδ_pos).le)
    have hM_lt_J : M < J₁ (L' 0) := by linarith [(abs_lt.mp (hδ_ball hdist)).1]
    linarith
  · rcases le_or_gt (L' 0) b with hle_b' | hgt_b
    · exact hx_min_isMin ⟨hge_a, hle_b'⟩
    · have hM_lt_J : M < J₁ (L' 0) := hB_top (L' 0) (le_trans (le_max_left _ _) hgt_b.le)
      linarith

/-- Concrete non-vacuity witness on a physical single-layer coating system ($e_0 = 1$,
$e_1 = 1$, $e_2 = 2$, $\alpha_1 = 1$, $L_{\mathrm{true}} = (1)$, $\omega = (\pi^2 / 8)$),
proving strict positivity of $\|\varphi_{\mathrm{meas}}\|_2^2$, strict sub-baseline misfit gap
inhabiting `exists_isInverseMinimizer_oneLayer_of_gap`, and global optimality of `inverseOp`. -/
theorem oneLayer_inverseMinimizer_witness :
    let e₀ : ℝ := 1
    let α : Fin 1 → ℝ := ![1]
    let e : Fin 2 → ℝ := ![1, 2]
    let p : Fin 3 → ℝ := packThermalParams α e
    let L_true : Fin 1 → ℝ := ![1]
    let ω : Fin 1 → ℝ := ![Real.pi ^ 2 / 8]
    let φ_meas : EuclideanSpace ℝ (Fin 1) := forwardOp 0 1 e₀ p ω L_true
    p ∈ posOrthant 3 ∧ L_true ∈ posOrthant 1 ∧ (∀ r, 0 < ω r) ∧
      φ_meas 0 = Real.arctan (Real.exp (-(Real.pi / 2)) / 3) ∧ 0 < ‖φ_meas‖ ^ 2 ∧
      leastSquaresMisfit 0 1 e₀ p ω φ_meas L_true < ‖φ_meas‖ ^ 2 ∧
      IsInverseMinimizer 0 1 e₀ p ω φ_meas (inverseOp 0 1 e₀ p ω φ_meas) := by
  intro e₀ α e p L_true ω φ_meas
  have he₀ : 0 < e₀ := one_pos
  have hα : α ∈ posOrthant 1 := by
    rw [mem_posOrthant]; intro i; fin_cases i; dsimp only [α]; norm_num
  have he : e ∈ posOrthant 2 := by
    rw [mem_posOrthant]; intro i; fin_cases i <;> (dsimp only [e]; norm_num)
  have hp : p ∈ posOrthant 3 := mem_posOrthant_packThermalParams_iff.mpr ⟨hα, he⟩
  have hL : L_true ∈ posOrthant 1 := by
    rw [mem_posOrthant]; intro i; fin_cases i; dsimp only [L_true]; norm_num
  have hω : ∀ r, 0 < ω r := by
    intro r; rw [Subsingleton.elim r 0]; simp only [ω, Matrix.cons_val_zero]; positivity
  have hφ0 : φ_meas 0 = Real.arctan (Real.exp (-(Real.pi / 2)) / 3) := by
    dsimp only [φ_meas, p]
    rw [forwardOp_apply, thermalEffusivities_packThermalParams,
      thermalDiffusivities_packThermalParams, surfacePhase_def, surfaceResponse_def,
      effectiveGamma_zero, surfaceTransfer_def]
    have he0 : e 0 = 1 := by dsimp only [e]; norm_num
    have he1 : e 1 = 2 := by dsimp only [e]; norm_num
    have hα0 : α 0 = 1 := by dsimp only [α]; norm_num
    have hL0 : L_true 0 = 1 := by dsimp only [L_true]; norm_num
    have hω0 : ω 0 = Real.pi ^ 2 / 8 := by dsimp only [ω]; norm_num
    rw [he0, he1, hα0, hL0, hω0]
    have hr0 : reflectionCoeff 1 e₀ = 0 := reflectionCoeff_self one_ne_zero
    have hr1 : reflectionCoeff 1 2 = -1 / 3 := by
      rw [reflectionCoeff_eq_div one_ne_zero]; norm_num
    have hsqrt : Real.sqrt (Real.pi ^ 2 / 8 / (2 * 1)) = Real.pi / 4 := by
      have hsq : Real.pi ^ 2 / 8 / (2 * 1) = (Real.pi / 4) ^ 2 := by ring
      rw [hsq, Real.sqrt_sq (by positivity)]
    have hexp_arg : -2 * waveNumber 1 (Real.pi ^ 2 / 8) * ((1 : ℝ) : ℂ) =
        (-(Real.pi / 2) : ℝ) + ((-(Real.pi / 2) : ℝ) : ℂ) * Complex.I := by
      rw [waveNumber_def, hsqrt]; push_cast; ring
    have hexp : Complex.exp (-2 * waveNumber 1 (Real.pi ^ 2 / 8) * ((1 : ℝ) : ℂ)) =
        -(Real.exp (-(Real.pi / 2)) : ℂ) * Complex.I := by
      rw [hexp_arg, Complex.exp_add, ← Complex.ofReal_exp, Complex.exp_mul_I,
        ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg,
        Real.cos_pi_div_two, Real.sin_pi_div_two]
      push_cast; ring
    rw [hr0, hr1, hexp]
    have hresp :
        (1 + ((-1 / 3 : ℝ) : ℂ) * (-(Real.exp (-(Real.pi / 2)) : ℂ) * Complex.I)) /
          (1 - ((0 : ℝ) : ℂ) *
            (((-1 / 3 : ℝ) : ℂ) * (-(Real.exp (-(Real.pi / 2)) : ℂ) * Complex.I))) =
          1 + ((Real.exp (-(Real.pi / 2)) / 3 : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [hresp]
    simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re, Complex.I_re,
      mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im,
      Complex.one_im, Complex.mul_im, zero_add, div_one]
  have hφ0_pos : 0 < φ_meas 0 := by rw [hφ0]; exact Real.arctan_pos.mpr (by positivity)
  have hnorm_pos : 0 < ‖φ_meas‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one]; exact sq_pos_of_pos hφ0_pos
  have hmis_zero : leastSquaresMisfit 0 1 e₀ p ω φ_meas L_true = 0 :=
    (leastSquaresMisfit_eq_zero_iff 0 1 e₀ p ω φ_meas L_true).mpr rfl
  have hgap : leastSquaresMisfit 0 1 e₀ p ω φ_meas L_true < ‖φ_meas‖ ^ 2 := by
    rw [hmis_zero]; exact hnorm_pos
  exact ⟨hp, hL, hω, hφ0, hnorm_pos, hgap,
    inverseOp_spec (exists_isInverseMinimizer_oneLayer_of_gap 1 he₀ hp hω ⟨L_true, hL, hgap⟩)⟩

end ForwardAndInverseOperator

section AllAtOnceScaling

/-- All-at-once nonlinear least-squares misfit functional
$(p, L) \mapsto \|F_{m+1}(L, p, \omega) - \varphi_{\tilde{T},\mathrm{meas}}\|_2^2$ simultaneously
optimizing thermal parameters $p \in \mathbb{R}_+^{2m+3}$ and coating thicknesses
$L \in \mathbb{R}_+^{m+1}$. -/
noncomputable def allAtOnceMisfit (m q : ℕ) (e₀ : ℝ) (ω : Fin q → ℝ)
    (φ_meas : EuclideanSpace ℝ (Fin q)) (p : Fin (2 * m + 3) → ℝ) (L : Fin (m + 1) → ℝ) : ℝ :=
  ‖forwardOp m q e₀ p ω L - φ_meas‖ ^ 2

theorem allAtOnceMisfit_def (m q : ℕ) (e₀ : ℝ) (ω : Fin q → ℝ)
    (φ_meas : EuclideanSpace ℝ (Fin q)) (p : Fin (2 * m + 3) → ℝ) (L : Fin (m + 1) → ℝ) :
    allAtOnceMisfit m q e₀ ω φ_meas p L = ‖forwardOp m q e₀ p ω L - φ_meas‖ ^ 2 := by rfl

/-- Agreement between `allAtOnceMisfit` and `leastSquaresMisfit` at fixed parameters $p$. -/
theorem allAtOnceMisfit_eq_leastSquaresMisfit (m q : ℕ) (e₀ : ℝ) (ω : Fin q → ℝ)
    (φ_meas : EuclideanSpace ℝ (Fin q)) (p : Fin (2 * m + 3) → ℝ) (L : Fin (m + 1) → ℝ) :
    allAtOnceMisfit m q e₀ ω φ_meas p L = leastSquaresMisfit m q e₀ p ω φ_meas L := by
  rw [allAtOnceMisfit_def, leastSquaresMisfit_def]

/-- Non-negativity of `allAtOnceMisfit`. -/
theorem allAtOnceMisfit_nonneg (m q : ℕ) (e₀ : ℝ) (ω : Fin q → ℝ)
    (φ_meas : EuclideanSpace ℝ (Fin q)) (p : Fin (2 * m + 3) → ℝ) (L : Fin (m + 1) → ℝ) :
    0 ≤ allAtOnceMisfit m q e₀ ω φ_meas p L := by rw [allAtOnceMisfit_def]; positivity

/-- Quotient scaling identity $L / \sqrt{\alpha} = (c L) / \sqrt{c^2 \alpha}$ for $c > 0$
underlying the diffusivity-thickness ambiguity of thermal-wave round-trip attenuation factors. -/
theorem div_sqrt_scale_eq (L α : ℝ) {c : ℝ} (hc : 0 < c) :
    L / Real.sqrt α = (c * L) / Real.sqrt (c ^ 2 * α) := by
  rw [Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc.le, mul_div_mul_left L (Real.sqrt α) hc.ne']

/-- Factorization of the round-trip thermal-wave propagation factor $\exp(-2 \sigma L)$ through
the quotient $L / \sqrt{\alpha}$ for $\omega \ge 0$. -/
theorem exp_neg_two_mul_waveNumber_eq {α ω L : ℝ} (hω : 0 ≤ ω) :
    Complex.exp (-2 * waveNumber α ω * (L : ℂ)) =
      Complex.exp (-2 * (1 + Complex.I) * ((Real.sqrt (ω / 2) * (L / Real.sqrt α) : ℝ) : ℂ)) := by
  congr 1; rw [waveNumber_def]
  have hdiv : ω / (2 * α) = (ω / 2) / α := by ring
  rw [hdiv, Real.sqrt_div (by positivity)]; push_cast; ring

/-- Iso-effusive diffusivity-thickness scaling invariance of `forwardOp`: for every $c > 0$,
rescaling $(\alpha, e, L) \mapsto (c^2 \alpha, e, c L)$ leaves the forward phase operator
unchanged. -/
theorem forwardOp_diffusivity_thickness_scaling (m q : ℕ) (e₀ : ℝ)
    (α : Fin (m + 1) → ℝ) (e : Fin (m + 2) → ℝ) (ω : Fin q → ℝ)
    (L : Fin (m + 1) → ℝ) {c : ℝ} (hc : 0 < c) :
    forwardOp m q e₀ (packThermalParams (c ^ 2 • α) e) ω (c • L) =
      forwardOp m q e₀ (packThermalParams α e) ω L := by
  ext r
  simp only [forwardOp_apply, thermalEffusivities_packThermalParams,
    thermalDiffusivities_packThermalParams]
  exact surfacePhase_scale_diffusivity_thickness m e₀ e α L (ω r) hc

/-- Iso-effusive diffusivity-thickness scaling invariance of `allAtOnceMisfit`. -/
theorem allAtOnceMisfit_diffusivity_thickness_scaling (m q : ℕ) (e₀ : ℝ)
    (ω : Fin q → ℝ) (φ_meas : EuclideanSpace ℝ (Fin q))
    (α : Fin (m + 1) → ℝ) (e : Fin (m + 2) → ℝ)
    (L : Fin (m + 1) → ℝ) {c : ℝ} (hc : 0 < c) :
    allAtOnceMisfit m q e₀ ω φ_meas (packThermalParams (c ^ 2 • α) e) (c • L) =
      allAtOnceMisfit m q e₀ ω φ_meas (packThermalParams α e) L := by
  rw [allAtOnceMisfit_def, allAtOnceMisfit_def,
    forwardOp_diffusivity_thickness_scaling m q e₀ α e ω L hc]

/-- Joint air-and-stack scaling invariance of `forwardOp` under
$(e_0, p, L) \mapsto (c^2 e_0, c^2 p, c L)$ for $c > 0$. -/
theorem forwardOp_joint_scaling (m q : ℕ) (e₀ : ℝ) (p : Fin (2 * m + 3) → ℝ)
    (ω : Fin q → ℝ) (L : Fin (m + 1) → ℝ) {c : ℝ} (hc : 0 < c) :
    forwardOp m q (c ^ 2 * e₀) (c ^ 2 • p) ω (c • L) = forwardOp m q e₀ p ω L := by
  ext r
  simp only [forwardOp_apply, thermalEffusivities_smul, thermalDiffusivities_smul]
  have hc2 : c ^ 2 ≠ 0 := (sq_pos_of_pos hc).ne'
  have he_smul : c ^ 2 • thermalEffusivities p = fun i ↦ c ^ 2 * thermalEffusivities p i := by rfl
  have hα_smul : c ^ 2 • thermalDiffusivities p = fun i ↦ c ^ 2 * thermalDiffusivities p i := by
    rfl
  rw [he_smul, hα_smul, surfacePhase_scale_all_effusivities m hc2 e₀ (thermalEffusivities p)
    (fun i ↦ c ^ 2 * thermalDiffusivities p i) (c • L) (ω r)]
  exact surfacePhase_scale_diffusivity_thickness m e₀ (thermalEffusivities p)
    (thermalDiffusivities p) L (ω r) hc

/-- Adiabatic vacuum-limit ($e_0 = 0$) scaling invariance of `forwardOp` under
$(p, L) \mapsto (c^2 p, c L)$ for $c > 0$. -/
theorem forwardOp_vacuum_scaling (m q : ℕ) (p : Fin (2 * m + 3) → ℝ)
    (ω : Fin q → ℝ) (L : Fin (m + 1) → ℝ) {c : ℝ} (hc : 0 < c) :
    forwardOp m q 0 (c ^ 2 • p) ω (c • L) = forwardOp m q 0 p ω L := by
  simpa only [mul_zero] using forwardOp_joint_scaling m q 0 p ω L hc

end AllAtOnceScaling

end Papers.arxiv_2301_10050
