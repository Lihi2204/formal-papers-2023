module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mihailo Stojnic, "Generic proving of
   replica symmetry breaking", arXiv:2311.18106 (v1), https://arxiv.org/abs/2311.18106. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_18106.ParisiMatrices

import Mathlib.Analysis.Calculus.ParametricIntegral
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.Transforms

/-!
# Parisi Gaussian Cascades, Hubbard–Stratonovich Factorization, and Replica Free Energy Limits

Formalizes the step-weight sequences, vector and scalar Gaussian Parisi cascades, the exact
integer-replica Hubbard–Stratonovich factorization over hierarchical `ParisiTree` configurations,
two-sided exponential growth bounds and parametric $n_r \to 0$ replica-limit derivatives for
$I_P^{(r)}$ and $I_Q^{(r)}$, and the full replica-limit free energy estimates for Observations 1,
2, and 3 from Sections 2.2.1, 2.2.2, and 2.2.3 of Mihailo Stojnic, *Generic proving of replica
symmetry breaking*, `arXiv:2311.18106v1`.

All results are proved under standard Lean axioms.

## Main declarations

- `parisiAlphaStep`, `parisiTildeAlphaStep`, `alpha1RSB`, `tildeAlpha1RSB`, `alpha2RSB`,
  `tildeAlpha2RSB`:
  step weights $\alpha_k, \bar{\alpha}_k, \tilde{\alpha}_k$ for $1$-RSB, $2$-RSB, and general
  $r$-RSB schemes.
- `parisiTopBlock`, `parisiBasePartition`, `integral_inner_z0_unitNorm_eq`, `parisiZetaVec`,
  `parisiZetaVecReduced`, `parisiZetaVec_eq_exp_mul_reduced`, `parisiVecCascade`:
  nested vector Gaussian Parisi cascades $\zeta_{r, P}$, innermost $\mathbf{z}^{(0)}$ MGF
  evaluation, and normalized log-moment cascade.
- `parisiScalarZeta`, `parisiScalarCascade`, `parisiScalarZeta_eq_exp`,
  `parisiScalarCascade_eq_traceLimitCore`:
  scalar product-channel Gaussian Parisi cascade $\zeta_{r, P, Q}$ and closed-form MGF identity.
- `sum_exp_trace_parisiMatrixR_eq_integral_parisiZetaVec`:
  exact integer-replica Hubbard–Stratonovich factorization of
  $\sum_{I_2} \exp(\frac{\beta^2}{2} \mathrm{tr}(P^{(r)} Y^T Y))$ into the $k_0$-th Gaussian moment
  of `parisiZetaVec`.
- `parisiIpFiniteNr`, `parisiIpFiniteNr_at_natHierarchy`, `exists_exp_bounds_parisiZetaVec`,
  `continuous_parisiZetaVec`, `tendsto_parisiIp_nr_zero`:
  analytic continuation in $n_r$ of the normalized replica log-moment, agreement with the integer
  hierarchy at $n_r = \prod_j k_j$, two-sided exponential growth bounds, continuity, and rigorous
  $n_r \to 0$ limit $I_P^{(r)} = n^{-1} \cdot \mathrm{parisiVecCascade}$.
- `parisiFreeEnergyExpandedN`, `parisiFreeEnergyCompactN`, `parisiFreeEnergyExpanded`,
  `parisiFreeEnergyCompact`, `obs_rrsb_freeEnergyN_eq`, `obs_rrsb_freeEnergy_eq`,
  `obs_1rsb_freeEnergy_eq`, `obs_2rsb_freeEnergy_eq`, `parisiSaddleFreeEnergyNr`,
  `parisiSaddleFreeEnergyNr_at_natHierarchy`, `tendsto_parisiSaddleFreeEnergyNr_zero`,
  `tendsto_parisiSaddleFreeEnergyNr_one_zero`, `tendsto_parisiSaddleFreeEnergyNr_two_zero`:
  expanded and compact $1$-RSB, $2$-RSB, and $r$-RSB free energy estimates, connection to
  `BilinearModel.saddleAction` at integer replica hierarchies, and full $n_r \to 0$ limits for
  Observations 1, 2, and 3.

## Source correspondence

- Section 2.2.1: `\label{eq:saddleI3sqrt}`–`\label{obs:1rsbsqrt}`.
- Section 2.2.2:
  `\label{eq:2rsbsaddleI3sqrt}`–`\label{obs:2rsbsqrt}`.
- Section 2.2.3:
  `\label{eq:rrsbfinalsaddleI3sqrtcomp}`–`\label{obs:rrsbsqrt}`.

## Formalization Notes

Minor typographical slips in Sections 2.2.2–2.2.3 of `genprovrsb.tex` (`arXiv:2311.18106v1`)
corrected in the paper's immediately following equations and formalized in their sound form:
- Line 1403 prints $\tilde{\alpha}_2$ in place of
  $\tilde{\alpha}_1 = \beta\sqrt{\bar{q}_2 p_2 - \bar{q}_1 p_1}$.
- Lines 1563, 1577 print $\alpha_k$
  in place of $\bar{\alpha}_k$, and line 1592 prints
  $\mathbb{E}_{\mathbf{z}_Q^{(k)}}$ in place of $\mathbb{E}_{z_{P,Q}^{(k)}}$.
-/

@[expose] public section

open Filter Finset Matrix MeasureTheory ProbabilityTheory Real Set
open scoped NNReal Topology

namespace Papers.arxiv_2311_18106

/-! ### 1. Parisi Step Weights and Scalar & Vector Gaussian Cascades -/

/-- General $r$-RSB step weight sequence $\alpha_i = \beta \sqrt{p_{r+1-i} - p_{r-i}}$ for
$i \in \mathrm{Fin}\,(r + 2)$ with boundary conventions $p_{r+1} = 1$ and $p_{-1} = 0$. -/
noncomputable def parisiAlphaStep (r : ℕ) (β : ℝ) (p : Fin (r + 1) → ℝ) (i : Fin (r + 2)) : ℝ :=
  if h0 : i.val = 0 then β * √(1 - p (Fin.last r))
  else if hr : i.val ≤ r then β * √(p ⟨r + 1 - i.val, by omega⟩ - p ⟨r - i.val, by omega⟩)
  else β * √(p 0)
/-- Definitional expansion of `parisiAlphaStep`. -/
theorem parisiAlphaStep_def (r : ℕ) (β : ℝ) (p : Fin (r + 1) → ℝ) (i : Fin (r + 2)) :
    parisiAlphaStep r β p i =
      if h0 : i.val = 0 then β * √(1 - p (Fin.last r))
      else if hr : i.val ≤ r then β * √(p ⟨r + 1 - i.val, by omega⟩ - p ⟨r - i.val, by omega⟩)
      else β * √(p 0) := rfl
/-- Evaluation of `parisiAlphaStep` at $i = 0$: $\alpha_0 = \beta \sqrt{1 - p_r}$. -/
@[simp, grind =] theorem parisiAlphaStep_zero (r : ℕ) (β : ℝ) (p : Fin (r + 1) → ℝ) :
    parisiAlphaStep r β p 0 = β * √(1 - p (Fin.last r)) := by simp [parisiAlphaStep]
/-- Evaluation of `parisiAlphaStep` at $i = \mathrm{Fin.last}\,(r + 1)$:
$\alpha_{r+1} = \beta \sqrt{p_0}$. -/
@[simp, grind =] theorem parisiAlphaStep_last (r : ℕ) (β : ℝ) (p : Fin (r + 1) → ℝ) :
    parisiAlphaStep r β p (Fin.last (r + 1)) = β * √(p 0) := by simp [parisiAlphaStep, Fin.last]

/-- Evaluation of `parisiAlphaStep` at an interior index $r - k$ for $k \in \mathrm{Fin}\,r$. -/
theorem parisiAlphaStep_mid (r : ℕ) (β : ℝ) (p : Fin (r + 1) → ℝ) (k : Fin r) :
    parisiAlphaStep r β p ⟨r - k.val, by omega⟩ = β * √(p k.succ - p k.castSucc) := by
  have hk := k.isLt; have hne : r - k.val ≠ 0 := by omega
  have hle : r - k.val ≤ r := Nat.sub_le r k.val
  simp only [parisiAlphaStep, hne, hle, ↓reduceDIte]
  have h1 : (⟨r + 1 - (r - k.val), by omega⟩ : Fin (r + 1)) = k.succ := by ext; dsimp; omega
  have h2 : (⟨r - (r - k.val), by omega⟩ : Fin (r + 1)) = k.castSucc := by ext; dsimp; omega
  rw [h1, h2]

/-- Square of $\alpha_0 = \mathrm{parisiAlphaStep}\;r\;\beta\;p\;0$ when $p_r \le 1$. -/
theorem parisiAlphaStep_sq_zero (r : ℕ) (β : ℝ) {p : Fin (r + 1) → ℝ} (hp : p (Fin.last r) ≤ 1) :
    parisiAlphaStep r β p 0 ^ 2 = β ^ 2 * (1 - p (Fin.last r)) := by
  rw [parisiAlphaStep_zero, mul_pow, Real.sq_sqrt (sub_nonneg.mpr hp)]
/-- Square of $\alpha_{r+1}$ when $0 \le p_0$. -/
theorem parisiAlphaStep_sq_last (r : ℕ) (β : ℝ) {p : Fin (r + 1) → ℝ} (hp : 0 ≤ p 0) :
    parisiAlphaStep r β p (Fin.last (r + 1)) ^ 2 = β ^ 2 * p 0 := by
  rw [parisiAlphaStep_last, mul_pow, Real.sq_sqrt hp]
/-- Square of the interior step weight $\alpha_{r-k}$ when $p_k \le p_{k+1}$. -/
theorem parisiAlphaStep_sq_mid (r : ℕ) (β : ℝ) {p : Fin (r + 1) → ℝ} (k : Fin r)
    (hp : p k.castSucc ≤ p k.succ) :
    parisiAlphaStep r β p ⟨r - k.val, by omega⟩ ^ 2 = β ^ 2 * (p k.succ - p k.castSucc) := by
  rw [parisiAlphaStep_mid, mul_pow, Real.sq_sqrt (sub_nonneg.mpr hp)]

/-- Product-channel $r$-RSB step weight sequence
$\tilde{\alpha}_i = \beta \sqrt{\bar{q}_{r+1-i} p_{r+1-i} - \bar{q}_{r-i} p_{r-i}}$. -/
noncomputable def parisiTildeAlphaStep (r : ℕ) (β : ℝ) (q p : Fin (r + 1) → ℝ)
    (i : Fin (r + 2)) : ℝ := parisiAlphaStep r β (fun k ↦ q k * p k) i
/-- Definitional expansion of `parisiTildeAlphaStep`. -/
theorem parisiTildeAlphaStep_def (r : ℕ) (β : ℝ) (q p : Fin (r + 1) → ℝ) (i : Fin (r + 2)) :
    parisiTildeAlphaStep r β q p i = parisiAlphaStep r β (fun k ↦ q k * p k) i := rfl

/-- The $1$-RSB parameter triple $(\alpha_0, \alpha_1, \alpha_2)$. -/
noncomputable def alpha1RSB (β p₁ p₀ : ℝ) : Fin 3 → ℝ := parisiAlphaStep 1 β ![p₀, p₁]
/-- Definitional expansion of `alpha1RSB`. -/
theorem alpha1RSB_def (β p₁ p₀ : ℝ) : alpha1RSB β p₁ p₀ = parisiAlphaStep 1 β ![p₀, p₁] := rfl
/-- Evaluation of `alpha1RSB` at index `0`. -/
@[simp, grind =] theorem alpha1RSB_zero (β p₁ p₀ : ℝ) :
    alpha1RSB β p₁ p₀ 0 = β * √(1 - p₁) := by simp [alpha1RSB, parisiAlphaStep, Fin.last]
/-- Evaluation of `alpha1RSB` at index `1`. -/
@[simp, grind =] theorem alpha1RSB_one (β p₁ p₀ : ℝ) :
    alpha1RSB β p₁ p₀ 1 = β * √(p₁ - p₀) := by simp [alpha1RSB, parisiAlphaStep]
/-- Evaluation of `alpha1RSB` at index `2`. -/
@[simp, grind =] theorem alpha1RSB_two (β p₁ p₀ : ℝ) :
    alpha1RSB β p₁ p₀ 2 = β * √p₀ := by simp [alpha1RSB, parisiAlphaStep]

/-- The $1$-RSB product-channel parameter triple $(\tilde{\alpha}_0, \dots, \tilde{\alpha}_2)$. -/
noncomputable def tildeAlpha1RSB (β q₁ q₀ p₁ p₀ : ℝ) : Fin 3 → ℝ :=
  parisiTildeAlphaStep 1 β ![q₀, q₁] ![p₀, p₁]
/-- Definitional expansion of `tildeAlpha1RSB`. -/
theorem tildeAlpha1RSB_def (β q₁ q₀ p₁ p₀ : ℝ) :
    tildeAlpha1RSB β q₁ q₀ p₁ p₀ = parisiTildeAlphaStep 1 β ![q₀, q₁] ![p₀, p₁] := rfl
/-- Evaluation of `tildeAlpha1RSB` at index `0`. -/
@[simp, grind =] theorem tildeAlpha1RSB_zero (β q₁ q₀ p₁ p₀ : ℝ) :
    tildeAlpha1RSB β q₁ q₀ p₁ p₀ 0 = β * √(1 - q₁ * p₁) := by
  simp [tildeAlpha1RSB, parisiTildeAlphaStep, parisiAlphaStep, Fin.last]
/-- Evaluation of `tildeAlpha1RSB` at index `1`. -/
@[simp, grind =] theorem tildeAlpha1RSB_one (β q₁ q₀ p₁ p₀ : ℝ) :
    tildeAlpha1RSB β q₁ q₀ p₁ p₀ 1 = β * √(q₁ * p₁ - q₀ * p₀) := by
  simp [tildeAlpha1RSB, parisiTildeAlphaStep, parisiAlphaStep]
/-- Evaluation of `tildeAlpha1RSB` at index `2`. -/
@[simp, grind =] theorem tildeAlpha1RSB_two (β q₁ q₀ p₁ p₀ : ℝ) :
    tildeAlpha1RSB β q₁ q₀ p₁ p₀ 2 = β * √(q₀ * p₀) := by
  simp [tildeAlpha1RSB, parisiTildeAlphaStep, parisiAlphaStep]

/-- The $2$-RSB parameter 4-tuple $(\alpha_0, \alpha_1, \alpha_2, \alpha_3)$. -/
noncomputable def alpha2RSB (β p₂ p₁ p₀ : ℝ) : Fin 4 → ℝ := parisiAlphaStep 2 β ![p₀, p₁, p₂]
/-- Definitional expansion of `alpha2RSB`. -/
theorem alpha2RSB_def (β p₂ p₁ p₀ : ℝ) :
    alpha2RSB β p₂ p₁ p₀ = parisiAlphaStep 2 β ![p₀, p₁, p₂] := rfl
/-- Evaluation of `alpha2RSB` at index `0`. -/
@[simp, grind =] theorem alpha2RSB_zero (β p₂ p₁ p₀ : ℝ) :
    alpha2RSB β p₂ p₁ p₀ 0 = β * √(1 - p₂) := by simp [alpha2RSB, parisiAlphaStep, Fin.last]
/-- Evaluation of `alpha2RSB` at index `1`. -/
@[simp, grind =] theorem alpha2RSB_one (β p₂ p₁ p₀ : ℝ) :
    alpha2RSB β p₂ p₁ p₀ 1 = β * √(p₂ - p₁) := by simp [alpha2RSB, parisiAlphaStep]
/-- Evaluation of `alpha2RSB` at index `2`. -/
@[simp, grind =] theorem alpha2RSB_two (β p₂ p₁ p₀ : ℝ) :
    alpha2RSB β p₂ p₁ p₀ 2 = β * √(p₁ - p₀) := by simp [alpha2RSB, parisiAlphaStep]
/-- Evaluation of `alpha2RSB` at index `3`. -/
@[simp, grind =] theorem alpha2RSB_three (β p₂ p₁ p₀ : ℝ) :
    alpha2RSB β p₂ p₁ p₀ 3 = β * √p₀ := by simp [alpha2RSB, parisiAlphaStep]

/-- The $2$-RSB product-channel parameter 4-tuple $(\tilde{\alpha}_0, \dots, \tilde{\alpha}_3)$. -/
noncomputable def tildeAlpha2RSB (β q₂ q₁ q₀ p₂ p₁ p₀ : ℝ) : Fin 4 → ℝ :=
  parisiTildeAlphaStep 2 β ![q₀, q₁, q₂] ![p₀, p₁, p₂]
/-- Definitional expansion of `tildeAlpha2RSB`. -/
theorem tildeAlpha2RSB_def (β q₂ q₁ q₀ p₂ p₁ p₀ : ℝ) :
    tildeAlpha2RSB β q₂ q₁ q₀ p₂ p₁ p₀ =
      parisiTildeAlphaStep 2 β ![q₀, q₁, q₂] ![p₀, p₁, p₂] := rfl
/-- Evaluation of `tildeAlpha2RSB` at index `0`. -/
@[simp, grind =] theorem tildeAlpha2RSB_zero (β q₂ q₁ q₀ p₂ p₁ p₀ : ℝ) :
    tildeAlpha2RSB β q₂ q₁ q₀ p₂ p₁ p₀ 0 = β * √(1 - q₂ * p₂) := by
  simp [tildeAlpha2RSB, parisiTildeAlphaStep, parisiAlphaStep, Fin.last]
/-- Evaluation of `tildeAlpha2RSB` at index `1`. -/
@[simp, grind =] theorem tildeAlpha2RSB_one (β q₂ q₁ q₀ p₂ p₁ p₀ : ℝ) :
    tildeAlpha2RSB β q₂ q₁ q₀ p₂ p₁ p₀ 1 = β * √(q₂ * p₂ - q₁ * p₁) := by
  simp [tildeAlpha2RSB, parisiTildeAlphaStep, parisiAlphaStep]
/-- Evaluation of `tildeAlpha2RSB` at index `2`. -/
@[simp, grind =] theorem tildeAlpha2RSB_two (β q₂ q₁ q₀ p₂ p₁ p₀ : ℝ) :
    tildeAlpha2RSB β q₂ q₁ q₀ p₂ p₁ p₀ 2 = β * √(q₁ * p₁ - q₀ * p₀) := by
  simp [tildeAlpha2RSB, parisiTildeAlphaStep, parisiAlphaStep]
/-- Evaluation of `tildeAlpha2RSB` at index `3`. -/
@[simp, grind =] theorem tildeAlpha2RSB_three (β q₂ q₁ q₀ p₂ p₁ p₀ : ℝ) :
    tildeAlpha2RSB β q₂ q₁ q₀ p₂ p₁ p₀ 3 = β * √(q₀ * p₀) := by
  simp [tildeAlpha2RSB, parisiTildeAlphaStep, parisiAlphaStep]

/-- Top-level block size parameter $m_1$ for an $r$-RSB hierarchy. -/
def parisiTopBlock : (r : ℕ) → (Fin r → ℝ) → ℝ
  | 0, _ => 1
  | _ + 1, m => m 0
/-- At $r = 0$, `parisiTopBlock 0 m` equals `1`. -/
@[simp, grind =] theorem parisiTopBlock_zero (m : Fin 0 → ℝ) : parisiTopBlock 0 m = 1 := rfl
/-- At $r + 1$, `parisiTopBlock (r + 1) m` equals `m 0`. -/
@[simp, grind =] theorem parisiTopBlock_succ (r : ℕ) (m : Fin (r + 1) → ℝ) :
    parisiTopBlock (r + 1) m = m 0 := rfl
/-- Strict positivity of `parisiTopBlock r m` whenever `∀ k, 0 < m k`. -/
theorem parisiTopBlock_pos {r : ℕ} {m : Fin r → ℝ} (hm : ∀ k : Fin r, 0 < m k) :
    0 < parisiTopBlock r m := by
  cases r with
  | zero => exact zero_lt_one
  | succ r => exact hm 0
/-- Whenever every entry of `m : Fin r → ℝ` is nonzero, `parisiTopBlock r m ≠ 0`. -/
theorem parisiTopBlock_ne_zero {r : ℕ} {m : Fin r → ℝ} (hm : ∀ k : Fin r, m k ≠ 0) :
    parisiTopBlock r m ≠ 0 := by
  cases r with
  | zero => exact one_ne_zero
  | succ r => exact hm 0

/-- Base single-replica partition sum
$Z_{\mathbf{y}}(\mathbf{w}) = \sum_{i=1}^l \exp(\langle \mathbf{y}^{(i)}, \mathbf{w} \rangle)$. -/
noncomputable def parisiBasePartition {l M : ℕ} (y : Fin l → Fin M → ℝ) (w : Fin M → ℝ) : ℝ :=
  ∑ i : Fin l, Real.exp (vecDot (y i) w)
/-- Definitional expansion of `parisiBasePartition`. -/
theorem parisiBasePartition_def {l M : ℕ} (y : Fin l → Fin M → ℝ) (w : Fin M → ℝ) :
    parisiBasePartition y w = ∑ i : Fin l, Real.exp (vecDot (y i) w) := rfl
/-- Nonnegativity of `parisiBasePartition y w`. -/
theorem parisiBasePartition_nonneg {l M : ℕ} (y : Fin l → Fin M → ℝ) (w : Fin M → ℝ) :
    0 ≤ parisiBasePartition y w := Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le

private lemma exp_vecDot_shift_eq_prod {M : ℕ} (α : ℝ) (v w z : Fin M → ℝ) :
    Real.exp (vecDot v (fun j ↦ α * z j + w j)) =
      Real.exp (vecDot v w) * ∏ j : Fin M, Real.exp ((α * v j) * z j) := by
  rw [← Real.exp_sum, ← Real.exp_add]
  congr 1
  simp only [vecDot_def, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

private lemma integrable_exp_vecDot_shift {M : ℕ} (α : ℝ) (v w : Fin M → ℝ) :
    Integrable (fun z : Fin M → ℝ ↦ Real.exp (vecDot v (fun j ↦ α * z j + w j))) (gaussVec M) := by
  simp_rw [exp_vecDot_shift_eq_prod, gaussVec_def]
  exact (Integrable.fintype_prod (μ := fun _ : Fin M ↦ gaussianReal 0 1)
    fun j ↦ integrable_exp_mul_gaussianReal (α * v j)).const_mul _

private lemma integral_exp_vecDot_shift {M : ℕ} (α : ℝ) (v w : Fin M → ℝ) :
    (∫ z : Fin M → ℝ, Real.exp (vecDot v (fun j ↦ α * z j + w j)) ∂gaussVec M) =
      Real.exp ((α ^ 2 / 2) * vecNormSq v + vecDot v w) := by
  simp_rw [exp_vecDot_shift_eq_prod]
  rw [integral_const_mul, gaussVec_def,
    integral_fintype_prod_eq_prod (f := fun j z ↦ Real.exp ((α * v j) * z))]
  simp_rw [TauCeti.Probability.gaussian_exp_integral, ← Real.exp_sum]
  rw [← Real.exp_add]
  congr 1
  rw [vecNormSq_def, Finset.mul_sum, add_comm]
  congr 1
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Exact evaluation of the innermost $\mathbf{z}^{(0)} \sim \mathcal{N}(0, I_M)$ Gaussian
expectation of `parisiBasePartition y (fun j ↦ α₀ * z₀ j + w j)` for a unit-norm family `y`. -/
theorem integral_inner_z0_unitNorm_eq {l M : ℕ} {y : Fin l → Fin M → ℝ}
    (hy : IsUnitNormFamily y) (α₀ : ℝ) (w : Fin M → ℝ) :
    (∫ z₀ : Fin M → ℝ, parisiBasePartition y (fun j ↦ α₀ * z₀ j + w j) ∂gaussVec M) =
      Real.exp (α₀ ^ 2 / 2) * parisiBasePartition y w := by
  simp only [parisiBasePartition]
  rw [integral_finsetSum _ fun i _ ↦ integrable_exp_vecDot_shift α₀ (y i) w, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_exp_vecDot_shift, isUnitNormVec_iff_vecNormSq.mp (hy i), mul_one, Real.exp_add]

/-- Vector Gaussian Parisi cascade $\zeta_{r, P}(\mathbf{w})$ at hierarchy depth $r$. -/
noncomputable def parisiZetaVec {l M : ℕ} (y : Fin l → Fin M → ℝ) :
    (r : ℕ) → (β : ℝ) → (Fin r → ℝ) → (Fin (r + 1) → ℝ) → (Fin M → ℝ) → ℝ
  | 0, β, _, p, w =>
      ∫ z₀ : Fin M → ℝ,
        parisiBasePartition y (fun j ↦ β * √(1 - p 0) * z₀ j + w j) ∂gaussVec M
  | r + 1, β, m, p, w =>
      ∫ z : Fin M → ℝ,
        (parisiZetaVec y r β (fun i ↦ m i.succ) (fun i ↦ p i.succ)
          (fun j ↦ β * √(p 1 - p 0) * z j + w j)) ^
          (m 0 / parisiTopBlock r (fun i ↦ m i.succ)) ∂gaussVec M

/-- Base-level ($r = 0$) expansion of `parisiZetaVec`. -/
theorem parisiZetaVec_zero {l M : ℕ} (y : Fin l → Fin M → ℝ) (β : ℝ) (m : Fin 0 → ℝ)
    (p : Fin 1 → ℝ) (w : Fin M → ℝ) :
    parisiZetaVec y 0 β m p w =
      ∫ z₀ : Fin M → ℝ,
        parisiBasePartition y (fun j ↦ β * √(1 - p 0) * z₀ j + w j) ∂gaussVec M := rfl

/-- Recursive ($r + 1$) expansion of `parisiZetaVec`. -/
theorem parisiZetaVec_succ {l M : ℕ} (y : Fin l → Fin M → ℝ) (r : ℕ) (β : ℝ)
    (m : Fin (r + 1) → ℝ) (p : Fin (r + 2) → ℝ) (w : Fin M → ℝ) :
    parisiZetaVec y (r + 1) β m p w =
      ∫ z : Fin M → ℝ,
        (parisiZetaVec y r β (fun i ↦ m i.succ) (fun i ↦ p i.succ)
          (fun j ↦ β * √(p 1 - p 0) * z j + w j)) ^
          (m 0 / parisiTopBlock r (fun i ↦ m i.succ)) ∂gaussVec M := rfl

/-- Nonnegativity of `parisiZetaVec`. -/
theorem parisiZetaVec_nonneg {l M : ℕ} (y : Fin l → Fin M → ℝ)
    (r : ℕ) (β : ℝ) (m : Fin r → ℝ) (p : Fin (r + 1) → ℝ) (w : Fin M → ℝ) :
    0 ≤ parisiZetaVec y r β m p w := by
  induction r generalizing w with
  | zero =>
      exact integral_nonneg fun _ ↦ parisiBasePartition_nonneg y _
  | succ r ih =>
      exact integral_nonneg fun _ ↦
        Real.rpow_nonneg (ih (fun i ↦ m i.succ) (fun i ↦ p i.succ) _) _

/-- Reduced vector Gaussian Parisi cascade $\tilde{\zeta}_{r, P}(\mathbf{w})$ after integrating out
$\mathbf{z}^{(0)}$. -/
noncomputable def parisiZetaVecReduced {l M : ℕ} (y : Fin l → Fin M → ℝ) :
    (r : ℕ) → (β : ℝ) → (Fin r → ℝ) → (Fin (r + 1) → ℝ) → (Fin M → ℝ) → ℝ
  | 0, _, _, _, w => parisiBasePartition y w
  | r + 1, β, m, p, w =>
      ∫ z : Fin M → ℝ,
        (parisiZetaVecReduced y r β (fun i ↦ m i.succ) (fun i ↦ p i.succ)
          (fun j ↦ β * √(p 1 - p 0) * z j + w j)) ^
          (m 0 / parisiTopBlock r (fun i ↦ m i.succ)) ∂gaussVec M

/-- Nonnegativity of `parisiZetaVecReduced`. -/
theorem parisiZetaVecReduced_nonneg {l M : ℕ} (y : Fin l → Fin M → ℝ)
    (r : ℕ) (β : ℝ) (m : Fin r → ℝ) (p : Fin (r + 1) → ℝ) (w : Fin M → ℝ) :
    0 ≤ parisiZetaVecReduced y r β m p w := by
  induction r generalizing w with
  | zero => exact parisiBasePartition_nonneg y w
  | succ r ih =>
      simp only [parisiZetaVecReduced]
      exact integral_nonneg fun z ↦
        Real.rpow_nonneg (ih (fun i ↦ m i.succ) (fun i ↦ p i.succ) _) _

private lemma exp_rpow_eq (x y : ℝ) : (Real.exp x) ^ y = Real.exp (x * y) := by
  rw [Real.rpow_def_of_pos (Real.exp_pos x), Real.log_exp]

/-- Integrating out the innermost Gaussian vector $\mathbf{z}^{(0)}$ factors
$\exp(m_1 \beta^2 (1 - p_r) / 2)$ out of the $r$-level vector cascade `parisiZetaVec`. -/
theorem parisiZetaVec_eq_exp_mul_reduced {l M : ℕ} {y : Fin l → Fin M → ℝ}
    (hy : IsUnitNormFamily y) (r : ℕ) (β : ℝ) {m : Fin r → ℝ}
    (hm : ∀ k : Fin r, m k ≠ 0) {p : Fin (r + 1) → ℝ}
    (hp : p (Fin.last r) ≤ 1) (w : Fin M → ℝ) :
    parisiZetaVec y r β m p w =
      Real.exp (parisiTopBlock r m * (β ^ 2 * (1 - p (Fin.last r)) / 2)) *
        parisiZetaVecReduced y r β m p w := by
  induction r generalizing w with
  | zero =>
      simp only [parisiZetaVec, parisiZetaVecReduced, parisiTopBlock_zero, one_mul]
      rw [integral_inner_z0_unitNorm_eq hy (β * √(1 - p 0)) w]
      have h0 : p 0 ≤ 1 := hp
      rw [mul_pow, Real.sq_sqrt (sub_nonneg.mpr h0)]; rfl
  | succ r ih =>
      simp only [parisiZetaVec, parisiZetaVecReduced, parisiTopBlock_succ]
      set m' : Fin r → ℝ := fun i ↦ m i.succ
      set p' : Fin (r + 1) → ℝ := fun i ↦ p i.succ
      have hm' : ∀ k : Fin r, m' k ≠ 0 := fun k ↦ hm k.succ
      have hp' : p' (Fin.last r) ≤ 1 := hp
      have hM' : parisiTopBlock r m' ≠ 0 := parisiTopBlock_ne_zero hm'
      have hpoint : ∀ z : Fin M → ℝ,
          (parisiZetaVec y r β m' p' (fun j ↦ β * √(p 1 - p 0) * z j + w j)) ^
              (m 0 / parisiTopBlock r m') =
            Real.exp (m 0 * (β ^ 2 * (1 - p (Fin.last (r + 1))) / 2)) *
              (parisiZetaVecReduced y r β m' p' (fun j ↦ β * √(p 1 - p 0) * z j + w j)) ^
                (m 0 / parisiTopBlock r m') := fun z ↦ by
        rw [ih hm' hp' (fun j ↦ β * √(p 1 - p 0) * z j + w j),
          Real.mul_rpow (Real.exp_pos _).le (parisiZetaVecReduced_nonneg _ _ _ _ _ _), exp_rpow_eq]
        congr 2
        change (parisiTopBlock r m' * (β ^ 2 * (1 - p (Fin.last (r + 1))) / 2)) *
            (m 0 / parisiTopBlock r m') = m 0 * (β ^ 2 * (1 - p (Fin.last (r + 1))) / 2)
        field_simp [hM']
      simp_rw [hpoint, integral_const_mul]

/-- Full vector Gaussian Parisi log-moment cascade for a configuration family `y`. -/
noncomputable def parisiVecCascade {l M : ℕ} (y : Fin l → Fin M → ℝ)
    (r : ℕ) (β : ℝ) (m : Fin r → ℝ) (p : Fin (r + 1) → ℝ) : ℝ :=
  (parisiTopBlock r m)⁻¹ *
    ∫ z : Fin M → ℝ, Real.log (parisiZetaVec y r β m p (fun j ↦ β * √(p 0) * z j)) ∂gaussVec M
/-- Definitional expansion of `parisiVecCascade`. -/
theorem parisiVecCascade_def {l M : ℕ} (y : Fin l → Fin M → ℝ)
    (r : ℕ) (β : ℝ) (m : Fin r → ℝ) (p : Fin (r + 1) → ℝ) :
    parisiVecCascade y r β m p = (parisiTopBlock r m)⁻¹ *
      ∫ z : Fin M → ℝ, Real.log (parisiZetaVec y r β m p (fun j ↦ β * √(p 0) * z j)) ∂gaussVec M :=
  rfl

/-- Scalar Gaussian Parisi cascade $\zeta_{r, P, Q}(h)$ at hierarchy depth $r$. -/
noncomputable def parisiScalarZeta :
    (r : ℕ) → (β : ℝ) → (Fin r → ℝ) → (Fin (r + 1) → ℝ) → (Fin (r + 1) → ℝ) → ℝ → ℝ
  | 0, β, _, q, p, h =>
      ∫ z₀ : ℝ, Real.exp (β * √(1 - q 0 * p 0) * z₀ + h) ∂gaussianReal 0 1
  | r + 1, β, m, q, p, h =>
      ∫ z : ℝ,
        (parisiScalarZeta r β (fun i ↦ m i.succ) (fun i ↦ q i.succ) (fun i ↦ p i.succ)
          (β * √(q 1 * p 1 - q 0 * p 0) * z + h)) ^
          (m 0 / parisiTopBlock r (fun i ↦ m i.succ)) ∂gaussianReal 0 1

/-- Full scalar Gaussian Parisi log-moment cascade
$\frac{1}{m_1} \mathbb{E}_{z^{(r+1)}}[\log \zeta_{r, P, Q}(\tilde{\alpha}_{r+1} z^{(r+1)})]$. -/
noncomputable def parisiScalarCascade (r : ℕ) (β : ℝ) (m : Fin r → ℝ) (q p : Fin (r + 1) → ℝ) : ℝ :=
  (parisiTopBlock r m)⁻¹ *
    ∫ z : ℝ, Real.log (parisiScalarZeta r β m q p (β * √(q 0 * p 0) * z)) ∂gaussianReal 0 1
/-- Definitional expansion of `parisiScalarCascade`. -/
theorem parisiScalarCascade_def (r : ℕ) (β : ℝ) (m : Fin r → ℝ) (q p : Fin (r + 1) → ℝ) :
    parisiScalarCascade r β m q p = (parisiTopBlock r m)⁻¹ *
      ∫ z : ℝ, Real.log (parisiScalarZeta r β m q p (β * √(q 0 * p 0) * z)) ∂gaussianReal 0 1 :=
  rfl

private lemma integral_exp_linear_gaussianReal (a b : ℝ) :
    (∫ z : ℝ, Real.exp (a * z + b) ∂gaussianReal 0 1) = Real.exp (a ^ 2 / 2 + b) := by
  have hrew : (fun z : ℝ ↦ Real.exp (a * z + b)) =
      fun z : ℝ ↦ Real.exp b * Real.exp (a * z) := by ext z; rw [← Real.exp_add]; ring_nf
  rw [hrew, integral_const_mul, TauCeti.Probability.gaussian_exp_integral, ← Real.exp_add]; ring_nf

/-- Exact closed-form evaluation of `parisiScalarZeta r β m q p h` by induction on $r$. -/
theorem parisiScalarZeta_eq_exp (r : ℕ) (β : ℝ) {m : Fin r → ℝ}
    (hm : ∀ k : Fin r, m k ≠ 0) {q p : Fin (r + 1) → ℝ}
    (htop : q (Fin.last r) * p (Fin.last r) ≤ 1)
    (hmono : ∀ k : Fin r, q k.castSucc * p k.castSucc ≤ q k.succ * p k.succ) (h : ℝ) :
    parisiScalarZeta r β m q p h =
      Real.exp (parisiTopBlock r m * ((β ^ 2 / 2) * parisiTraceLimitCore r m q p + h)) := by
  induction r generalizing h with
  | zero =>
      simp only [parisiScalarZeta, parisiTopBlock_zero, parisiTraceLimitCore_zero, one_mul]
      rw [integral_exp_linear_gaussianReal]
      have h0 : q 0 * p 0 ≤ 1 := htop
      rw [mul_pow, Real.sq_sqrt (sub_nonneg.mpr h0)]; ring_nf
  | succ r ih =>
      simp only [parisiScalarZeta, parisiTopBlock_succ]
      set m' : Fin r → ℝ := fun i ↦ m i.succ
      set q' : Fin (r + 1) → ℝ := fun i ↦ q i.succ
      set p' : Fin (r + 1) → ℝ := fun i ↦ p i.succ
      have hm' : ∀ k : Fin r, m' k ≠ 0 := fun k ↦ hm k.succ
      have htop' : q' (Fin.last r) * p' (Fin.last r) ≤ 1 := htop
      have hmono' : ∀ k : Fin r, q' k.castSucc * p' k.castSucc ≤ q' k.succ * p' k.succ :=
        fun k ↦ hmono k.succ
      have hM' : parisiTopBlock r m' ≠ 0 := parisiTopBlock_ne_zero hm'
      have hpoint : ∀ z : ℝ,
          (parisiScalarZeta r β m' q' p' (β * √(q 1 * p 1 - q 0 * p 0) * z + h)) ^
              (m 0 / parisiTopBlock r m') =
            Real.exp ((m 0 * β * √(q 1 * p 1 - q 0 * p 0)) * z +
              m 0 * ((β ^ 2 / 2) * parisiTraceLimitCore r m' q' p' + h)) := fun z ↦ by
        rw [ih hm' htop' hmono' (β * √(q 1 * p 1 - q 0 * p 0) * z + h), exp_rpow_eq]
        congr 1; field_simp [hM']; ring
      simp_rw [hpoint, integral_exp_linear_gaussianReal]
      have h01 : q 0 * p 0 ≤ q 1 * p 1 := hmono 0
      have hsq : (m 0 * β * √(q 1 * p 1 - q 0 * p 0)) ^ 2 =
          m 0 ^ 2 * β ^ 2 * (q 1 * p 1 - q 0 * p 0) := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (sub_nonneg.mpr h01)]
      rw [hsq, parisiTraceLimitCore_succ]; congr 1; ring

/-- Exact closed-form evaluation of `parisiScalarCascade r β m q p`. -/
theorem parisiScalarCascade_eq_traceLimitCore (r : ℕ) (β : ℝ) {m : Fin r → ℝ}
    (hm : ∀ k : Fin r, m k ≠ 0) {q p : Fin (r + 1) → ℝ}
    (htop : q (Fin.last r) * p (Fin.last r) ≤ 1)
    (hmono : ∀ k : Fin r, q k.castSucc * p k.castSucc ≤ q k.succ * p k.succ) :
    parisiScalarCascade r β m q p = (β ^ 2 / 2) * parisiTraceLimitCore r m q p := by
  rw [parisiScalarCascade]
  have hM : parisiTopBlock r m ≠ 0 := parisiTopBlock_ne_zero hm
  have hpoint : (fun z : ℝ ↦ Real.log (parisiScalarZeta r β m q p (β * √(q 0 * p 0) * z))) =
      fun z : ℝ ↦ parisiTopBlock r m * ((β ^ 2 / 2) * parisiTraceLimitCore r m q p) +
        (parisiTopBlock r m * (β * √(q 0 * p 0))) * z := by
    ext z; rw [parisiScalarZeta_eq_exp r β hm htop hmono, Real.log_exp]; ring
  rw [hpoint]
  have hint_id : Integrable (fun z : ℝ ↦ z) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal' (μ := 0) (v := 1) 1 (by simp)).integrable le_rfl
  rw [integral_add (integrable_const _) (hint_id.const_mul _),
    integral_const, probReal_univ, one_smul, integral_const_mul,
    show (∫ z : ℝ, z ∂gaussianReal 0 1) = 0 from integral_id_gaussianReal,
    mul_zero, add_zero, inv_mul_cancel_left₀ hM]

/-! ### 2. Integer-Replica Hubbard–Stratonovich Factorization -/

private lemma prod_div_parisiTopBlock_natBlockSizes (r : ℕ) {k : Fin (r + 1) → ℕ}
    (hk : ∀ j : Fin (r + 1), 0 < k j) :
    (∏ j : Fin (r + 1), (k j : ℝ)) / parisiTopBlock r (parisiNatBlockSizes r k) = (k 0 : ℝ) := by
  cases r with
  | zero =>
      rw [parisiTopBlock_zero, div_one, Fin.prod_univ_one]
  | succ r =>
      have hm0 : parisiNatBlockSizes (r + 1) k 0 ≠ 0 := parisiNatBlockSizes_ne_zero hk 0
      rw [parisiTopBlock_succ, Fin.prod_univ_succ, ← parisiNatBlockSizes_zero]
      exact mul_div_cancel_right₀ (k 0 : ℝ) hm0

private lemma parisiNatBlockSizes_zero_div_topBlock (r : ℕ) {k : Fin (r + 2) → ℕ}
    (hk : ∀ j : Fin (r + 2), 0 < k j) :
    parisiNatBlockSizes (r + 1) k 0 /
        parisiTopBlock r (parisiNatBlockSizes r (fun i ↦ k i.succ)) =
      (k 1 : ℝ) := by
  have hk' : ∀ j : Fin (r + 1), 0 < k j.succ := fun j ↦ hk j.succ
  have h1 := prod_div_parisiTopBlock_natBlockSizes r hk'
  rw [← parisiNatBlockSizes_zero] at h1
  exact h1

private def replicaVecSum {ι : Type*} [Fintype ι] {l M : ℕ}
    (y : Fin l → Fin M → ℝ) (I₂ : ι → Fin l) : Fin M → ℝ :=
  fun j ↦ ∑ a : ι, y (I₂ a) j

private lemma replicaVecSum_def {ι : Type*} [Fintype ι] {l M : ℕ}
    (y : Fin l → Fin M → ℝ) (I₂ : ι → Fin l) :
    replicaVecSum y I₂ = fun j ↦ ∑ a : ι, y (I₂ a) j := rfl

private lemma vecDot_replicaVecSum {ι : Type*} [Fintype ι] {l M : ℕ}
    (y : Fin l → Fin M → ℝ) (I₂ : ι → Fin l) (u : Fin M → ℝ) :
    vecDot (replicaVecSum y I₂) u = ∑ a : ι, vecDot (y (I₂ a)) u := by
  simp only [vecDot_def, replicaVecSum, Finset.sum_mul]
  rw [Finset.sum_comm]

private lemma replicaVecSum_prod {κ τ : Type*} [Fintype κ] [Fintype τ] {l M : ℕ}
    (y : Fin l → Fin M → ℝ) (I₂ : κ × τ → Fin l) :
    replicaVecSum y I₂ = fun j ↦ ∑ u : κ, replicaVecSum y (fun a₂ ↦ I₂ (u, a₂)) j := by
  ext j
  simp only [replicaVecSum, Fintype.sum_prod_type]

private lemma vecDot_replicaVecSum_prod {κ τ : Type*} [Fintype κ] [Fintype τ] {l M : ℕ}
    (y : Fin l → Fin M → ℝ) (I₂ : κ × τ → Fin l) (w : Fin M → ℝ) :
    vecDot (replicaVecSum y I₂) w = ∑ u : κ, vecDot (replicaVecSum y (fun a₂ ↦ I₂ (u, a₂))) w := by
  rw [replicaVecSum_prod]
  simp only [vecDot_def, Finset.sum_mul]
  rw [Finset.sum_comm]

private lemma sum_exp_trace_parisiMatrixR_shifted {l M : ℕ}
    {y : Fin l → Fin M → ℝ} (hy : IsUnitNormFamily y) (r : ℕ) (β : ℝ)
    {k : Fin (r + 1) → ℕ} (hk : ∀ j : Fin (r + 1), 0 < k j)
    {p : Fin (r + 1) → ℝ} {p_base : ℝ} (hp_base : p_base ≤ p 0)
    (hmono : ∀ j : Fin r, p j.castSucc ≤ p j.succ) (htop : p (Fin.last r) ≤ 1)
    (w : Fin M → ℝ) :
    (∑ I₂ : ParisiTree r k → Fin l,
      Real.exp ((β ^ 2 / 2) * Matrix.trace (parisiMatrixR r k p * blockReplicaOverlap y I₂) -
        (β ^ 2 / 2) * p_base * vecNormSq (replicaVecSum y I₂) +
        vecDot (replicaVecSum y I₂) w)) =
    ∫ z : Fin M → ℝ,
      (parisiZetaVec y r β (parisiNatBlockSizes r k) p
        (fun j ↦ β * √(p 0 - p_base) * z j + w j)) ^ (k 0) ∂gaussVec M := by
  induction r generalizing p_base w with
  | zero =>
      let α : ℝ := β * √(p 0 - p_base)
      have hα_sq : α ^ 2 = β ^ 2 * (p 0 - p_base) := by
        dsimp [α]; rw [mul_pow, Real.sq_sqrt (sub_nonneg.mpr hp_base)]
      let c₀ : ℝ := β ^ 2 * (1 - p 0) / 2
      have hterm : ∀ I₂ : ParisiTree 0 k → Fin l,
          Real.exp ((β ^ 2 / 2) * Matrix.trace (parisiMatrixR 0 k p * blockReplicaOverlap y I₂) -
            (β ^ 2 / 2) * p_base * vecNormSq (replicaVecSum y I₂) +
            vecDot (replicaVecSum y I₂) w) =
          ∫ z : Fin M → ℝ,
            Real.exp ((k 0 : ℝ) * c₀) *
              Real.exp (vecDot (replicaVecSum y I₂) (fun j ↦ α * z j + w j)) ∂gaussVec M :=
        fun I₂ ↦ by
          rw [integral_const_mul, integral_exp_vecDot_shift, ← Real.exp_add,
            trace_parisiMatrixR_zero_mul_blockReplicaOverlap k p hy I₂, hα_sq, ← replicaVecSum_def]
          congr 1
          dsimp only [c₀]
          ring
      simp_rw [hterm]
      rw [← integral_finsetSum _ fun I₂ _ ↦
        (integrable_exp_vecDot_shift α (replicaVecSum y I₂) w).const_mul _]
      refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
      dsimp only
      rw [← Finset.mul_sum]
      have hpow_sum :
          (∑ I₂ : Fin (k 0) → Fin l,
              Real.exp (vecDot (replicaVecSum y I₂) (fun j ↦ α * z j + w j))) =
            (parisiBasePartition y (fun j ↦ α * z j + w j)) ^ (k 0) := by
        simp_rw [vecDot_replicaVecSum, Real.exp_sum]
        rw [← Fintype.sum_pow (fun i : Fin l ↦ Real.exp (vecDot (y i) (fun j ↦ α * z j + w j)))
          (k 0), parisiBasePartition_def]
      change Real.exp ((k 0 : ℝ) * c₀) *
          (∑ I₂ : Fin (k 0) → Fin l,
            Real.exp (vecDot (replicaVecSum y I₂) (fun j ↦ α * z j + w j))) = _
      rw [hpow_sum, Real.exp_nat_mul, ← mul_pow,
        parisiZetaVec_eq_exp_mul_reduced hy 0 β (fun s ↦ Fin.elim0 s) htop]
      simp only [parisiTopBlock_zero, one_mul, parisiZetaVecReduced, Fin.last_zero, c₀, α]
  | succ r ih =>
      let k' : Fin (r + 1) → ℕ := fun i ↦ k i.succ
      let p' : Fin (r + 1) → ℝ := fun i ↦ p i.succ
      have hk' : ∀ j : Fin (r + 1), 0 < k' j := fun j ↦ hk j.succ
      have hp01 : p 0 ≤ p' 0 := hmono 0
      have hmono' : ∀ j : Fin r, p' j.castSucc ≤ p' j.succ := fun j ↦ hmono j.succ
      have htop' : p' (Fin.last r) ≤ 1 := htop
      let α : ℝ := β * √(p 0 - p_base)
      have hα_sq : α ^ 2 = β ^ 2 * (p 0 - p_base) := by
        dsimp [α]; rw [mul_pow, Real.sq_sqrt (sub_nonneg.mpr hp_base)]
      let core : (ParisiTree r k' → Fin l) → ℝ := fun J ↦
        (β ^ 2 / 2) * Matrix.trace (parisiMatrixR r k' p' * blockReplicaOverlap y J) -
          (β ^ 2 / 2) * p 0 * vecNormSq (replicaVecSum y J)
      have hterm : ∀ I₂ : ParisiTree (r + 1) k → Fin l,
          Real.exp
            ((β ^ 2 / 2) * Matrix.trace (parisiMatrixR (r + 1) k p * blockReplicaOverlap y I₂) -
              (β ^ 2 / 2) * p_base * vecNormSq (replicaVecSum y I₂) +
              vecDot (replicaVecSum y I₂) w) =
          ∫ z : Fin M → ℝ,
            Real.exp (∑ u : Fin (k 0), core (fun a₂ ↦ I₂ (u, a₂))) *
              Real.exp (vecDot (replicaVecSum y I₂) (fun j ↦ α * z j + w j)) ∂gaussVec M :=
        fun I₂ ↦ by
          rw [integral_const_mul, integral_exp_vecDot_shift, ← Real.exp_add,
            trace_parisiMatrixR_succ_mul_blockReplicaOverlap r k p y I₂, hα_sq]
          congr 1
          have hcore_sum :
              (∑ u : Fin (k 0), core (fun a₂ ↦ I₂ (u, a₂))) =
                (β ^ 2 / 2) * ∑ u : Fin (k 0),
                  (Matrix.trace
                      (parisiMatrixR r k' p' * blockReplicaOverlap y (fun a₂ ↦ I₂ (u, a₂))) -
                    p 0 * vecNormSq (replicaVecSum y (fun a₂ ↦ I₂ (u, a₂)))) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun u _ ↦ by dsimp only [core]; ring
          rw [hcore_sum]
          simp_rw [← replicaVecSum_def]
          dsimp only [k', p']
          ring
      simp_rw [hterm]
      rw [← integral_finsetSum _ fun I₂ _ ↦
        (integrable_exp_vecDot_shift α (replicaVecSum y I₂) w).const_mul _]
      refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
      dsimp only
      let u_shift : Fin M → ℝ := fun j ↦ α * z j + w j
      let φ : (ParisiTree r k' → Fin l) → ℝ := fun J ↦
        Real.exp (core J + vecDot (replicaVecSum y J) u_shift)
      have hprod_term : ∀ I₂ : Fin (k 0) × ParisiTree r k' → Fin l,
          Real.exp (∑ u : Fin (k 0), core (fun a₂ ↦ I₂ (u, a₂))) *
              Real.exp (vecDot (replicaVecSum y I₂) u_shift) =
            ∏ u : Fin (k 0), φ (fun a₂ ↦ I₂ (u, a₂)) := fun I₂ ↦ by
        rw [← Real.exp_add, vecDot_replicaVecSum_prod, ← Finset.sum_add_distrib, Real.exp_sum]
      change (∑ I₂ : Fin (k 0) × ParisiTree r k' → Fin l,
          Real.exp (∑ u : Fin (k 0), core (fun a₂ ↦ I₂ (u, a₂))) *
            Real.exp (vecDot (replicaVecSum y I₂) u_shift)) = _
      simp_rw [hprod_term]
      let eCurry : (Fin (k 0) → ParisiTree r k' → Fin l) ≃
          (Fin (k 0) × ParisiTree r k' → Fin l) :=
        (Equiv.curry (Fin (k 0)) (ParisiTree r k') (Fin l)).symm
      rw [← eCurry.sum_comp]
      have hcurry :
          (∑ F : Fin (k 0) → ParisiTree r k' → Fin l,
              ∏ u : Fin (k 0), φ (fun a₂ ↦ eCurry F (u, a₂))) =
            (∑ J : ParisiTree r k' → Fin l, φ J) ^ (k 0) := by
        dsimp only [eCurry]
        exact (Fintype.sum_pow φ (k 0)).symm
      rw [hcurry]
      congr 1
      have hih := ih hk' hp01 hmono' htop' u_shift
      dsimp only [φ, core] at hih ⊢
      rw [hih, parisiZetaVec_succ]
      have hm_succ : (fun i : Fin r ↦ parisiNatBlockSizes (r + 1) k i.succ) =
          parisiNatBlockSizes r k' := funext (parisiNatBlockSizes_succ r k)
      have hdiv := parisiNatBlockSizes_zero_div_topBlock r hk
      have h01 : p' 0 = p 1 := rfl
      have hk01 : k' 0 = k 1 := rfl
      rw [hm_succ, hdiv, h01, hk01]
      refine integral_congr_ae (ae_of_all _ fun z' ↦ ?_)
      dsimp only [u_shift, α]
      rw [Real.rpow_natCast]

/-- Exact integer-replica Hubbard–Stratonovich factorization: for any unit-norm family `y`,
positive integer branching tuple `k : Fin (r + 1) → ℕ`, and ordered overlaps
$0 \le p_0 \le p_1 \le \dots \le p_r \le 1$, the replica configuration sum
$\sum_{I_2} \exp(\frac{\beta^2}{2} \mathrm{tr}(P^{(r)} Y^T Y))$ equals the $k_0$-th Gaussian moment
of `parisiZetaVec`. -/
theorem sum_exp_trace_parisiMatrixR_eq_integral_parisiZetaVec {l M : ℕ}
    {y : Fin l → Fin M → ℝ} (hy : IsUnitNormFamily y) (r : ℕ) (β : ℝ)
    {k : Fin (r + 1) → ℕ} (hk : ∀ j : Fin (r + 1), 0 < k j)
    {p : Fin (r + 1) → ℝ} (hp0 : 0 ≤ p 0)
    (hmono : ∀ j : Fin r, p j.castSucc ≤ p j.succ) (htop : p (Fin.last r) ≤ 1) :
    (∑ I₂ : ParisiTree r k → Fin l,
      Real.exp ((β ^ 2 / 2) * Matrix.trace (parisiMatrixR r k p * blockReplicaOverlap y I₂))) =
    ∫ z : Fin M → ℝ,
      (parisiZetaVec y r β (parisiNatBlockSizes r k) p (fun j ↦ β * √(p 0) * z j)) ^ (k 0)
        ∂gaussVec M := by
  have h0 := sum_exp_trace_parisiMatrixR_shifted hy r β hk hp0 hmono htop 0
  have hvec0 : ∀ v : Fin M → ℝ, vecDot v 0 = 0 := fun v ↦ by simp [vecDot_def]
  simpa only [mul_zero, zero_mul, sub_zero, hvec0, add_zero, Pi.zero_apply] using h0

/-! ### 3. Exponential Growth Bounds, Continuity, and $n_r \to 0$ Limit of $I_P^{(r)}$ -/

/-- Analytic continuation in `n_r : ℝ` of the normalized $r$-RSB replica log-moment
$(n \cdot n_r)^{-1} \log \mathbb{E}_{\mathbf{z}}[\zeta_{r, P}(\beta \sqrt{p_0}
\mathbf{z})^{n_r / m_1}]$. -/
noncomputable def parisiIpFiniteNr {l M : ℕ} (y : Fin l → Fin M → ℝ)
    (n r : ℕ) (β : ℝ) (m : Fin r → ℝ) (p : Fin (r + 1) → ℝ) (n_r : ℝ) : ℝ :=
  ((n : ℝ) * n_r)⁻¹ * Real.log (∫ z : Fin M → ℝ,
    (parisiZetaVec y r β m p (fun j ↦ β * √(p 0) * z j)) ^
      (n_r / parisiTopBlock r m) ∂gaussVec M)

/-- Definitional expansion of `parisiIpFiniteNr`. -/
theorem parisiIpFiniteNr_def {l M : ℕ} (y : Fin l → Fin M → ℝ)
    (n r : ℕ) (β : ℝ) (m : Fin r → ℝ) (p : Fin (r + 1) → ℝ) (n_r : ℝ) :
    parisiIpFiniteNr y n r β m p n_r =
      ((n : ℝ) * n_r)⁻¹ * Real.log (∫ z : Fin M → ℝ,
        (parisiZetaVec y r β m p (fun j ↦ β * √(p 0) * z j)) ^
          (n_r / parisiTopBlock r m) ∂gaussVec M) := rfl

/-- At an integer branching hierarchy `k : Fin (r + 1) → ℕ` (`∀ j, 0 < k j`), `parisiIpFiniteNr`
at $n_r = \prod_{j=0}^r k_j$ coincides with the normalized log-sum over `ParisiTree r k` replica
assignments. -/
theorem parisiIpFiniteNr_at_natHierarchy {l M : ℕ} {y : Fin l → Fin M → ℝ}
    (hy : IsUnitNormFamily y) (n r : ℕ) (β : ℝ)
    {k : Fin (r + 1) → ℕ} (hk : ∀ j : Fin (r + 1), 0 < k j)
    {p : Fin (r + 1) → ℝ} (hp0 : 0 ≤ p 0)
    (hmono : ∀ j : Fin r, p j.castSucc ≤ p j.succ) (htop : p (Fin.last r) ≤ 1) :
    parisiIpFiniteNr y n r β (parisiNatBlockSizes r k) p (∏ j : Fin (r + 1), (k j : ℝ)) =
      ((n : ℝ) * (∏ j : Fin (r + 1), (k j : ℝ)))⁻¹ *
        Real.log (∑ I₂ : ParisiTree r k → Fin l,
          Real.exp
            ((β ^ 2 / 2) * Matrix.trace (parisiMatrixR r k p * blockReplicaOverlap y I₂))) := by
  rw [parisiIpFiniteNr_def, prod_div_parisiTopBlock_natBlockSizes r hk,
    sum_exp_trace_parisiMatrixR_eq_integral_parisiZetaVec hy r β hk hp0 hmono htop]
  congr 2
  refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
  dsimp only
  rw [Real.rpow_natCast]

private lemma vecAbsSum_eq_sum {N : ℕ} (z : Fin N → ℝ) :
    vecAbsSum z = ∑ i : Fin N, |z i| := rfl

private lemma vecAbsSum_shift_le {M : ℕ} (α : ℝ) (z w : Fin M → ℝ) :
    vecAbsSum (fun j ↦ α * z j + w j) ≤ |α| * vecAbsSum z + vecAbsSum w := by
  simp only [vecAbsSum_eq_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  calc |α * z j + w j| ≤ |α * z j| + |w j| := abs_add_le _ _
    _ = |α| * |z j| + |w j| := by rw [abs_mul]

private lemma vecAbsSum_ball_le {M : ℕ} {w w₀ : Fin M → ℝ} (hw : w ∈ Metric.ball w₀ 1) :
    vecAbsSum w ≤ vecAbsSum w₀ + (M : ℝ) := by
  rw [Metric.mem_ball, dist_eq_norm] at hw
  have hcoord : ∀ j : Fin M, |w j| ≤ |w₀ j| + 1 := fun j ↦ by
    have hj : |w j - w₀ j| < 1 :=
      (Real.norm_eq_abs (w j - w₀ j)) ▸ (norm_le_pi_norm (w - w₀) j).trans_lt hw
    linarith [abs_sub_abs_le_abs_sub (w j) (w₀ j)]
  calc vecAbsSum w = ∑ j : Fin M, |w j| := vecAbsSum_eq_sum w
    _ ≤ ∑ j : Fin M, (|w₀ j| + 1) := Finset.sum_le_sum fun j _ ↦ hcoord j
    _ = vecAbsSum w₀ + (M : ℝ) := by
      rw [Finset.sum_add_distrib, ← vecAbsSum_eq_sum, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_one]

private lemma parisiBasePartition_bounds_and_continuous {l M : ℕ} [NeZero l]
    (y : Fin l → Fin M → ℝ) :
    (∃ A ≥ 0, ∃ B ≥ 0, ∀ w : Fin M → ℝ,
      Real.exp (-A - B * vecAbsSum w) ≤ parisiBasePartition y w ∧
        parisiBasePartition y w ≤ Real.exp (A + B * vecAbsSum w)) ∧
      Continuous (parisiBasePartition y) := by
  have hl_pos : 0 < l := NeZero.pos l
  have hl_one : (1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hl_pos
  set B : ℝ := ∑ i : Fin l, ∑ j : Fin M, |y i j|
  have hB : 0 ≤ B := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  set A : ℝ := Real.log (l : ℝ)
  have hA : 0 ≤ A := Real.log_nonneg hl_one
  have hdot : ∀ (i : Fin l) (w : Fin M → ℝ), |vecDot (y i) w| ≤ B * vecAbsSum w := fun i w ↦ by
    have hi_le : (∑ j : Fin M, |y i j|) ≤ B :=
      Finset.single_le_sum (f := fun r : Fin l ↦ ∑ j : Fin M, |y r j|)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)
    calc |vecDot (y i) w|
        ≤ ∑ j : Fin M, |y i j * w j| := by rw [vecDot_def]; exact Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j : Fin M, (∑ k : Fin M, |y i k|) * |w j| := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_right
            (Finset.single_le_sum (f := fun k : Fin M ↦ |y i k|)
              (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j))
            (abs_nonneg _)
      _ = (∑ k : Fin M, |y i k|) * vecAbsSum w := by
          rw [← Finset.mul_sum, ← vecAbsSum_eq_sum w]
      _ ≤ B * vecAbsSum w := mul_le_mul_of_nonneg_right hi_le (vecAbsSum_nonneg w)
  refine ⟨⟨A, hA, B, hB, fun w ↦ ⟨?_, ?_⟩⟩, ?_⟩
  · let i₀ : Fin l := ⟨0, hl_pos⟩
    have hsingle : Real.exp (vecDot (y i₀) w) ≤ parisiBasePartition y w := by
      rw [parisiBasePartition_def]
      exact Finset.single_le_sum (f := fun i : Fin l ↦ Real.exp (vecDot (y i) w))
        (fun _ _ ↦ (Real.exp_pos _).le) (Finset.mem_univ i₀)
    refine (Real.exp_le_exp.mpr ?_).trans hsingle
    linarith [neg_le_of_abs_le (hdot i₀ w)]
  · calc parisiBasePartition y w
        ≤ ∑ _ : Fin l, Real.exp (B * vecAbsSum w) :=
          Finset.sum_le_sum fun i _ ↦ Real.exp_le_exp.mpr ((le_abs_self _).trans (hdot i w))
      _ = (l : ℝ) * Real.exp (B * vecAbsSum w) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = Real.exp (A + B * vecAbsSum w) := by
          have hl_real : 0 < (l : ℝ) := Nat.cast_pos.mpr hl_pos
          rw [Real.exp_add, Real.exp_log hl_real]
  · unfold parisiBasePartition
    simp only [vecDot_def]
    fun_prop

private lemma gaussianPowerStep_bounds_and_continuous {M : ℕ} {f : (Fin M → ℝ) → ℝ}
    (hf_cont : Continuous f) {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hf_bnd : ∀ u : Fin M → ℝ,
      Real.exp (-A - B * vecAbsSum u) ≤ f u ∧ f u ≤ Real.exp (A + B * vecAbsSum u))
    (α : ℝ) {γ : ℝ} (hγ : 0 < γ) :
    (∃ A' ≥ 0, ∃ B' ≥ 0, ∀ w : Fin M → ℝ,
      Real.exp (-A' - B' * vecAbsSum w) ≤
          (∫ z : Fin M → ℝ, (f (fun j ↦ α * z j + w j)) ^ γ ∂gaussVec M) ∧
        (∫ z : Fin M → ℝ, (f (fun j ↦ α * z j + w j)) ^ γ ∂gaussVec M) ≤
          Real.exp (A' + B' * vecAbsSum w)) ∧
      Continuous (fun w : Fin M → ℝ ↦
        ∫ z : Fin M → ℝ, (f (fun j ↦ α * z j + w j)) ^ γ ∂gaussVec M) := by
  have hf_pos : ∀ u : Fin M → ℝ, 0 < f u := fun u ↦
    lt_of_lt_of_le (Real.exp_pos _) (hf_bnd u).1
  have hshift_cont : Continuous (fun p : (Fin M → ℝ) × (Fin M → ℝ) ↦
      (f (fun j ↦ α * p.2 j + p.1 j)) ^ γ) := by
    have hlin : Continuous
        (fun p : (Fin M → ℝ) × (Fin M → ℝ) ↦ fun j : Fin M ↦ α * p.2 j + p.1 j) :=
      continuous_pi fun j ↦
        (continuous_const.mul ((continuous_apply j).comp continuous_snd)).add
          ((continuous_apply j).comp continuous_fst)
    exact (hf_cont.comp hlin).rpow_const fun p ↦ Or.inl (hf_pos _).ne'
  have hhi_pt : ∀ (w z : Fin M → ℝ),
      (f (fun j ↦ α * z j + w j)) ^ γ ≤
        Real.exp (γ * A + γ * B * vecAbsSum w) * prodExpAbs (γ * B * |α|) z := fun w z ↦ by
    have h1 := Real.rpow_le_rpow (hf_pos _).le (hf_bnd (fun j ↦ α * z j + w j)).2 hγ.le
    rw [exp_rpow_eq] at h1
    refine h1.trans ?_
    rw [prodExpAbs_eq_exp, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hv := vecAbsSum_shift_le α z w
    nlinarith [mul_nonneg hγ.le hB]
  have hlo_pt : ∀ (w z : Fin M → ℝ),
      Real.exp (-γ * A - γ * B * vecAbsSum w) * prodExpAbs (-(γ * B * |α|)) z ≤
        (f (fun j ↦ α * z j + w j)) ^ γ := fun w z ↦ by
    have h1 := Real.rpow_le_rpow (Real.exp_pos _).le (hf_bnd (fun j ↦ α * z j + w j)).1 hγ.le
    rw [exp_rpow_eq] at h1
    refine le_trans ?_ h1
    rw [prodExpAbs_eq_exp, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hv := vecAbsSum_shift_le α z w
    nlinarith [mul_nonneg hγ.le hB]
  have hint_w : ∀ w : Fin M → ℝ,
      Integrable (fun z : Fin M → ℝ ↦ (f (fun j ↦ α * z j + w j)) ^ γ) (gaussVec M) := fun w ↦ by
    have hcont_z : Continuous (fun z : Fin M → ℝ ↦ (f (fun j ↦ α * z j + w j)) ^ γ) :=
      hshift_cont.comp (continuous_const.prodMk continuous_id)
    refine ((integrable_prodExpAbs (γ * B * |α|)).const_mul
      (Real.exp (γ * A + γ * B * vecAbsSum w))).mono' hcont_z.aestronglyMeasurable
      (ae_of_all _ fun z ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (hf_pos _).le _)]
    exact hhi_pt w z
  let I_lo : ℝ := ∫ z : Fin M → ℝ, prodExpAbs (-(γ * B * |α|)) z ∂gaussVec M
  let I_hi : ℝ := ∫ z : Fin M → ℝ, prodExpAbs (γ * B * |α|) z ∂gaussVec M
  have hI_lo_pos : 0 < I_lo := integral_prodExpAbs_pos _
  have hI_hi_pos : 0 < I_hi := integral_prodExpAbs_pos _
  set K : ℝ := max |Real.log I_lo| |Real.log I_hi|
  have hK : 0 ≤ K := le_max_of_le_left (abs_nonneg _)
  refine ⟨⟨γ * A + K, by positivity, γ * B, mul_nonneg hγ.le hB, fun w ↦ ⟨?_, ?_⟩⟩, ?_⟩
  · have hmono_int :
        Real.exp (-γ * A - γ * B * vecAbsSum w) * I_lo ≤
          ∫ z : Fin M → ℝ, (f (fun j ↦ α * z j + w j)) ^ γ ∂gaussVec M := by
      dsimp [I_lo]
      rw [← integral_const_mul]
      exact integral_mono ((integrable_prodExpAbs _).const_mul _) (hint_w w) (hlo_pt w)
    refine le_trans ?_ hmono_int
    rw [← Real.exp_log hI_lo_pos, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hk_le : -K ≤ Real.log I_lo := by
      linarith [neg_abs_le (Real.log I_lo), le_max_left |Real.log I_lo| |Real.log I_hi|]
    linarith
  · have hmono_int :
        (∫ z : Fin M → ℝ, (f (fun j ↦ α * z j + w j)) ^ γ ∂gaussVec M) ≤
          Real.exp (γ * A + γ * B * vecAbsSum w) * I_hi := by
      dsimp [I_hi]
      rw [← integral_const_mul]
      exact integral_mono (hint_w w) ((integrable_prodExpAbs _).const_mul _) (hhi_pt w)
    refine hmono_int.trans ?_
    rw [← Real.exp_log hI_hi_pos, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hk_le : Real.log I_hi ≤ K :=
      (le_abs_self _).trans (le_max_right |Real.log I_lo| |Real.log I_hi|)
    linarith
  · rw [continuous_iff_continuousAt]
    intro w₀
    refine continuousAt_of_dominated
      (bound := fun z ↦
        Real.exp (γ * A + γ * B * (vecAbsSum w₀ + (M : ℝ))) * prodExpAbs (γ * B * |α|) z)
      (Filter.Eventually.of_forall fun w ↦
        (hshift_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      ?_ ((integrable_prodExpAbs _).const_mul _) (ae_of_all _ fun z ↦ ?_)
    · filter_upwards [Metric.ball_mem_nhds w₀ zero_lt_one] with w hw
      have hwb := vecAbsSum_ball_le hw
      refine ae_of_all _ fun z ↦ ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (hf_pos _).le _)]
      refine (hhi_pt w z).trans ?_
      refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (prodExpAbs_pos _ _).le
      nlinarith [mul_nonneg hγ.le hB]
    · exact (hshift_cont.comp (continuous_id.prodMk continuous_const)).continuousAt

private lemma parisiZetaVec_bounds_and_continuous {l M : ℕ} [NeZero l]
    (y : Fin l → Fin M → ℝ) (r : ℕ) (β : ℝ) {m : Fin r → ℝ} (hm : ∀ i : Fin r, 0 < m i)
    (p : Fin (r + 1) → ℝ) :
    (∃ A ≥ 0, ∃ B ≥ 0, ∀ w : Fin M → ℝ,
      Real.exp (-A - B * vecAbsSum w) ≤ parisiZetaVec y r β m p w ∧
        parisiZetaVec y r β m p w ≤ Real.exp (A + B * vecAbsSum w)) ∧
      Continuous (parisiZetaVec y r β m p) := by
  induction r with
  | zero =>
      obtain ⟨⟨A, hA, B, hB, hbnd⟩, hcont⟩ := parisiBasePartition_bounds_and_continuous y
      have hstep := gaussianPowerStep_bounds_and_continuous hcont hA hB hbnd
        (β * √(1 - p 0)) zero_lt_one
      have heq : parisiZetaVec y 0 β m p = fun w : Fin M → ℝ ↦
          ∫ z₀ : Fin M → ℝ,
            (parisiBasePartition y (fun j ↦ β * √(1 - p 0) * z₀ j + w j)) ^ (1 : ℝ)
              ∂gaussVec M := by
        ext w; simp [parisiZetaVec_zero]
      rwa [heq]
  | succ r ih =>
      have hm' : ∀ i : Fin r, 0 < m i.succ := fun i ↦ hm i.succ
      obtain ⟨⟨A, hA, B, hB, hbnd⟩, hcont⟩ := ih hm' (fun i ↦ p i.succ)
      have hγ : 0 < m 0 / parisiTopBlock r (fun i ↦ m i.succ) :=
        div_pos (hm 0) (parisiTopBlock_pos hm')
      simpa only [← parisiZetaVec_succ] using
        gaussianPowerStep_bounds_and_continuous hcont hA hB hbnd (β * √(p 1 - p 0)) hγ

/-- Two-sided exponential growth bounds on `parisiZetaVec y r β m p w` when `[NeZero l]` and
`∀ i, 0 < m i`. -/
theorem exists_exp_bounds_parisiZetaVec {l M : ℕ} [NeZero l] (y : Fin l → Fin M → ℝ)
    (r : ℕ) (β : ℝ) {m : Fin r → ℝ} (hm : ∀ i : Fin r, 0 < m i) (p : Fin (r + 1) → ℝ) :
    ∃ A ≥ 0, ∃ B ≥ 0, ∀ w : Fin M → ℝ,
      Real.exp (-A - B * vecAbsSum w) ≤ parisiZetaVec y r β m p w ∧
        parisiZetaVec y r β m p w ≤ Real.exp (A + B * vecAbsSum w) :=
  (parisiZetaVec_bounds_and_continuous y r β hm p).1

/-- Continuity of `w ↦ parisiZetaVec y r β m p w` when `[NeZero l]` and `∀ i, 0 < m i`. -/
theorem continuous_parisiZetaVec {l M : ℕ} [NeZero l] (y : Fin l → Fin M → ℝ)
    (r : ℕ) (β : ℝ) {m : Fin r → ℝ} (hm : ∀ i : Fin r, 0 < m i) (p : Fin (r + 1) → ℝ) :
    Continuous (parisiZetaVec y r β m p) :=
  (parisiZetaVec_bounds_and_continuous y r β hm p).2

/-- Strict positivity of `parisiZetaVec y r β m p w` when `[NeZero l]` and `∀ i, 0 < m i`. -/
theorem parisiZetaVec_pos {l M : ℕ} [NeZero l] (y : Fin l → Fin M → ℝ)
    (r : ℕ) (β : ℝ) {m : Fin r → ℝ} (hm : ∀ i : Fin r, 0 < m i) (p : Fin (r + 1) → ℝ)
    (w : Fin M → ℝ) :
    0 < parisiZetaVec y r β m p w := by
  obtain ⟨A, _, B, _, hbnd⟩ := exists_exp_bounds_parisiZetaVec y r β hm p
  exact lt_of_lt_of_le (Real.exp_pos _) (hbnd w).1

/-- Exact derivative at $u = 0$ of the Gaussian log-moment
$u \mapsto \log \mathbb{E}_{\mathbf{z}}[\zeta_{r, P}(\beta \sqrt{p_0} \mathbf{z})^u]$. -/
theorem hasDerivAt_log_integral_parisiZetaVec_rpow_zero {l M : ℕ} [NeZero l]
    (y : Fin l → Fin M → ℝ) (r : ℕ) (β : ℝ) {m : Fin r → ℝ} (hm : ∀ i : Fin r, 0 < m i)
    (p : Fin (r + 1) → ℝ) :
    HasDerivAt
      (fun u : ℝ ↦ Real.log (∫ z : Fin M → ℝ,
        (parisiZetaVec y r β m p (fun j ↦ β * √(p 0) * z j)) ^ u ∂gaussVec M))
      (∫ z : Fin M → ℝ,
        Real.log (parisiZetaVec y r β m p (fun j ↦ β * √(p 0) * z j)) ∂gaussVec M) 0 := by
  let α : ℝ := β * √(p 0)
  let Z : (Fin M → ℝ) → ℝ := fun z ↦ parisiZetaVec y r β m p (fun j ↦ α * z j)
  let L : (Fin M → ℝ) → ℝ := fun z ↦ Real.log (Z z)
  have hlin_cont : Continuous (fun z : Fin M → ℝ ↦ fun j : Fin M ↦ α * z j) :=
    continuous_pi fun j ↦ continuous_const.mul (continuous_apply j)
  have hZ_cont : Continuous Z := (continuous_parisiZetaVec y r β hm p).comp hlin_cont
  have hZ_pos : ∀ z : Fin M → ℝ, 0 < Z z := fun z ↦ parisiZetaVec_pos y r β hm p _
  have hL_cont : Continuous L := hZ_cont.log fun z ↦ (hZ_pos z).ne'
  obtain ⟨A, _, B, _, hbnd⟩ := exists_exp_bounds_parisiZetaVec y r β hm p
  have hL_bnd : ∀ z : Fin M → ℝ, |L z| ≤ A + (B * |α|) * vecAbsSum z := fun z ↦ by
    have hlo := Real.log_le_log (Real.exp_pos _) (hbnd (fun j ↦ α * z j)).1
    have hhi := Real.log_le_log (hZ_pos z) (hbnd (fun j ↦ α * z j)).2
    rw [Real.log_exp] at hlo hhi
    have hscale : vecAbsSum (fun j ↦ α * z j) = |α| * vecAbsSum z := by
      simp only [vecAbsSum_eq_sum, Finset.mul_sum, abs_mul]
    rw [hscale] at hlo hhi
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  let bound : (Fin M → ℝ) → ℝ := fun z ↦ Real.exp (2 * A) * prodExpAbs (2 * (B * |α|)) z
  have hbound_int : Integrable bound (gaussVec M) :=
    (integrable_prodExpAbs _).const_mul (Real.exp (2 * A))
  have hF_deriv :
      HasDerivAt (fun u : ℝ ↦ ∫ z : Fin M → ℝ, (Z z) ^ u ∂gaussVec M)
        (∫ z : Fin M → ℝ, L z * (Z z) ^ (0 : ℝ) ∂gaussVec M) 0 := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun u z ↦ (Z z) ^ u)
      (F' := fun u z ↦ L z * (Z z) ^ u)
      (s := Metric.ball (0 : ℝ) 1)
      (bound := bound)
      (Metric.ball_mem_nhds 0 zero_lt_one)
      (Filter.Eventually.of_forall fun u ↦
        (hZ_cont.rpow_const fun z ↦ Or.inl (hZ_pos z).ne').aestronglyMeasurable)
      (by simp only [Real.rpow_zero]; exact integrable_const 1)
      (hL_cont.mul (hZ_cont.rpow_const fun z ↦ Or.inl (hZ_pos z).ne')).aestronglyMeasurable
      (ae_of_all _ fun z u hu ↦ ?_)
      hbound_int
      (ae_of_all _ fun z u _ ↦ ?_)).2
    · have hu_le : |u| ≤ 1 := by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hu
        exact hu.le
      rw [Real.norm_eq_abs, abs_mul, Real.rpow_def_of_pos (hZ_pos z),
        abs_of_pos (Real.exp_pos _), mul_comm (Real.log (Z z)) u]
      change |L z| * Real.exp (u * L z) ≤ bound z
      have h1 : |L z| ≤ Real.exp |L z| := by linarith [Real.add_one_le_exp |L z|]
      have h2 : u * L z ≤ |L z| := by
        calc u * L z ≤ |u * L z| := le_abs_self _
          _ = |u| * |L z| := abs_mul u (L z)
          _ ≤ 1 * |L z| := mul_le_mul_of_nonneg_right hu_le (abs_nonneg _)
          _ = |L z| := one_mul _
      have h3 := hL_bnd z
      calc |L z| * Real.exp (u * L z)
          ≤ Real.exp |L z| * Real.exp |L z| :=
            mul_le_mul h1 (Real.exp_le_exp.mpr h2) (Real.exp_pos _).le (Real.exp_pos _).le
        _ = Real.exp (2 * |L z|) := by rw [← Real.exp_add]; ring_nf
        _ ≤ Real.exp (2 * (A + (B * |α|) * vecAbsSum z)) := Real.exp_le_exp.mpr (by linarith)
        _ = bound z := by
            dsimp [bound]
            rw [prodExpAbs_eq_exp, ← Real.exp_add]
            congr 1; ring
    · simpa only [id_eq, mul_one, L] using (hasDerivAt_id u).const_rpow (hZ_pos z)
  have h0_val : ∫ z : Fin M → ℝ, (Z z) ^ (0 : ℝ) ∂gaussVec M = 1 := by
    simp
  have hL_eq : (fun z : Fin M → ℝ ↦ L z * (Z z) ^ (0 : ℝ)) = L := by
    ext z; simp
  rw [hL_eq] at hF_deriv
  have hlog := hF_deriv.log (by rw [h0_val]; exact one_ne_zero)
  rw [h0_val, div_one] at hlog
  exact hlog

/-- Replica limit $n_r \to 0$ of `parisiIpFiniteNr y n r β m p n_r` to
$(n : \mathbb{R})^{-1} \cdot \mathrm{parisiVecCascade}\;y\;r\;\beta\;m\;p$. -/
theorem tendsto_parisiIp_nr_zero {l M : ℕ} [NeZero l] (y : Fin l → Fin M → ℝ)
    (n r : ℕ) (β : ℝ) {m : Fin r → ℝ} (hm : ∀ i : Fin r, 0 < m i) (p : Fin (r + 1) → ℝ) :
    Tendsto (parisiIpFiniteNr y n r β m p) (𝓝[≠] 0)
      (𝓝 ((n : ℝ)⁻¹ * parisiVecCascade y r β m p)) := by
  let M₁ : ℝ := parisiTopBlock r m
  have hdiv_deriv : HasDerivAt (fun n_r : ℝ ↦ n_r / M₁) M₁⁻¹ 0 := by
    simpa [div_eq_mul_inv] using (hasDerivAt_id (0 : ℝ)).mul_const M₁⁻¹
  have hg := hasDerivAt_log_integral_parisiZetaVec_rpow_zero y r β hm p
  have hderiv_eq :
      (∫ z : Fin M → ℝ,
          Real.log (parisiZetaVec y r β m p (fun j ↦ β * √(p 0) * z j)) ∂gaussVec M) * M₁⁻¹ =
        parisiVecCascade y r β m p := by
    rw [parisiVecCascade_def, mul_comm]
  have hchain := (HasDerivAt.comp (0 : ℝ) (by simpa only [zero_div] using hg)
    hdiv_deriv).congr_deriv hderiv_eq
  rw [hasDerivAt_iff_tendsto_slope_zero] at hchain
  have hzero :
      Real.log (∫ z : Fin M → ℝ,
        (parisiZetaVec y r β m p (fun j ↦ β * √(p 0) * z j)) ^ ((0 : ℝ) / M₁) ∂gaussVec M) = 0 := by
    simp
  simp only [Function.comp_apply, zero_add, hzero, sub_zero, smul_eq_mul] at hchain
  refine (hchain.const_mul (n : ℝ)⁻¹).congr fun n_r ↦ ?_
  rw [parisiIpFiniteNr_def, mul_inv, mul_assoc]

/-! ### 4. Saddle-Action Replica Limits and Observations 1, 2, and 3 -/

/-- Finite-size expanded $r$-RSB free energy estimate $\bar{f}_{\mathrm{sq}, n}^{(r)}(\beta)$. -/
noncomputable def parisiFreeEnergyExpandedN {mDim n l : ℕ} (r : ℕ) (β : ℝ)
    (x : Fin l → Fin n → ℝ) (y : Fin l → Fin mDim → ℝ)
    (m : Fin r → ℝ) (q p : Fin (r + 1) → ℝ) : ℝ :=
  (β * √(n : ℝ))⁻¹ * (-(β ^ 2 / 2) * parisiTraceLimitCore r m q p +
    parisiVecCascade y r β m p + parisiVecCascade x r β m q)
/-- Definitional expansion of `parisiFreeEnergyExpandedN`. -/
theorem parisiFreeEnergyExpandedN_def {mDim n l : ℕ} (r : ℕ) (β : ℝ)
    (x : Fin l → Fin n → ℝ) (y : Fin l → Fin mDim → ℝ)
    (m : Fin r → ℝ) (q p : Fin (r + 1) → ℝ) :
    parisiFreeEnergyExpandedN r β x y m q p = (β * √(n : ℝ))⁻¹ *
      (-(β ^ 2 / 2) * parisiTraceLimitCore r m q p +
        parisiVecCascade y r β m p + parisiVecCascade x r β m q) := rfl

/-- Finite-size compact $r$-RSB free energy estimate $\bar{f}_{\mathrm{sq}, n}^{(r)}(\beta)$. -/
noncomputable def parisiFreeEnergyCompactN {mDim n l : ℕ} (r : ℕ) (β : ℝ)
    (x : Fin l → Fin n → ℝ) (y : Fin l → Fin mDim → ℝ)
    (m : Fin r → ℝ) (q p : Fin (r + 1) → ℝ) : ℝ :=
  (β * √(n : ℝ))⁻¹ * (-parisiScalarCascade r β m q p +
    parisiVecCascade y r β m p + parisiVecCascade x r β m q)
/-- Definitional expansion of `parisiFreeEnergyCompactN`. -/
theorem parisiFreeEnergyCompactN_def {mDim n l : ℕ} (r : ℕ) (β : ℝ)
    (x : Fin l → Fin n → ℝ) (y : Fin l → Fin mDim → ℝ)
    (m : Fin r → ℝ) (q p : Fin (r + 1) → ℝ) :
    parisiFreeEnergyCompactN r β x y m q p = (β * √(n : ℝ))⁻¹ *
      (-parisiScalarCascade r β m q p +
        parisiVecCascade y r β m p + parisiVecCascade x r β m q) := rfl

/-- Thermodynamic-limit expanded $r$-RSB free energy estimate $\bar{f}_{\mathrm{sq}}^{(r)}$. -/
noncomputable def parisiFreeEnergyExpanded (mSeq lSeq : ℕ → ℕ) (r : ℕ) (β : ℕ → ℝ)
    (x : (n : ℕ) → Fin (lSeq n) → Fin n → ℝ) (y : (n : ℕ) → Fin (lSeq n) → Fin (mSeq n) → ℝ)
    (m : Fin r → ℝ) (q p : Fin (r + 1) → ℝ) : ℝ :=
  limUnder atTop (fun n ↦ parisiFreeEnergyExpandedN r (β n) (x n) (y n) m q p)
/-- Definitional expansion of `parisiFreeEnergyExpanded`. -/
theorem parisiFreeEnergyExpanded_def (mSeq lSeq : ℕ → ℕ) (r : ℕ) (β : ℕ → ℝ)
    (x : (n : ℕ) → Fin (lSeq n) → Fin n → ℝ) (y : (n : ℕ) → Fin (lSeq n) → Fin (mSeq n) → ℝ)
    (m : Fin r → ℝ) (q p : Fin (r + 1) → ℝ) :
    parisiFreeEnergyExpanded mSeq lSeq r β x y m q p =
      limUnder atTop (fun n ↦ parisiFreeEnergyExpandedN r (β n) (x n) (y n) m q p) := rfl

/-- Thermodynamic-limit compact $r$-RSB free energy estimate $\bar{f}_{\mathrm{sq}}^{(r)}$. -/
noncomputable def parisiFreeEnergyCompact (mSeq lSeq : ℕ → ℕ) (r : ℕ) (β : ℕ → ℝ)
    (x : (n : ℕ) → Fin (lSeq n) → Fin n → ℝ) (y : (n : ℕ) → Fin (lSeq n) → Fin (mSeq n) → ℝ)
    (m : Fin r → ℝ) (q p : Fin (r + 1) → ℝ) : ℝ :=
  limUnder atTop (fun n ↦ parisiFreeEnergyCompactN r (β n) (x n) (y n) m q p)
/-- Definitional expansion of `parisiFreeEnergyCompact`. -/
theorem parisiFreeEnergyCompact_def (mSeq lSeq : ℕ → ℕ) (r : ℕ) (β : ℕ → ℝ)
    (x : (n : ℕ) → Fin (lSeq n) → Fin n → ℝ) (y : (n : ℕ) → Fin (lSeq n) → Fin (mSeq n) → ℝ)
    (m : Fin r → ℝ) (q p : Fin (r + 1) → ℝ) :
    parisiFreeEnergyCompact mSeq lSeq r β x y m q p =
      limUnder atTop (fun n ↦ parisiFreeEnergyCompactN r (β n) (x n) (y n) m q p) := rfl

/-- Equivalence of the expanded and compact finite-size $r$-RSB free energy estimates. -/
theorem obs_rrsb_freeEnergyN_eq {mDim n l : ℕ} (r : ℕ) (β : ℝ)
    (x : Fin l → Fin n → ℝ) (y : Fin l → Fin mDim → ℝ)
    {m : Fin r → ℝ} (hm : ∀ k : Fin r, m k ≠ 0) {q p : Fin (r + 1) → ℝ}
    (htop : q (Fin.last r) * p (Fin.last r) ≤ 1)
    (hmono : ∀ k : Fin r, q k.castSucc * p k.castSucc ≤ q k.succ * p k.succ) :
    parisiFreeEnergyExpandedN r β x y m q p = parisiFreeEnergyCompactN r β x y m q p := by
  rw [parisiFreeEnergyExpandedN, parisiFreeEnergyCompactN,
    parisiScalarCascade_eq_traceLimitCore r β hm htop hmono, neg_mul]

/-- Equivalence of the expanded and compact thermodynamic-limit $r$-RSB free energy estimates. -/
theorem obs_rrsb_freeEnergy_eq (mSeq lSeq : ℕ → ℕ) (r : ℕ) (β : ℕ → ℝ)
    (x : (n : ℕ) → Fin (lSeq n) → Fin n → ℝ) (y : (n : ℕ) → Fin (lSeq n) → Fin (mSeq n) → ℝ)
    {m : Fin r → ℝ} (hm : ∀ k : Fin r, m k ≠ 0) {q p : Fin (r + 1) → ℝ}
    (htop : q (Fin.last r) * p (Fin.last r) ≤ 1)
    (hmono : ∀ k : Fin r, q k.castSucc * p k.castSucc ≤ q k.succ * p k.succ) :
    parisiFreeEnergyExpanded mSeq lSeq r β x y m q p =
      parisiFreeEnergyCompact mSeq lSeq r β x y m q p := by
  simp_rw [parisiFreeEnergyExpanded, parisiFreeEnergyCompact,
    obs_rrsb_freeEnergyN_eq r _ _ _ hm htop hmono]

/-- Equivalence of the expanded and compact finite-size $1$-RSB free energy estimates. -/
theorem obs_1rsb_freeEnergyN_eq {mDim n l : ℕ} (β : ℝ)
    (x : Fin l → Fin n → ℝ) (y : Fin l → Fin mDim → ℝ)
    {m₁ q₁ q₀ p₁ p₀ : ℝ} (hm₁ : m₁ ≠ 0) (h01 : q₀ * p₀ ≤ q₁ * p₁) (h1 : q₁ * p₁ ≤ 1) :
    parisiFreeEnergyExpandedN 1 β x y ![m₁] ![q₀, q₁] ![p₀, p₁] =
      parisiFreeEnergyCompactN 1 β x y ![m₁] ![q₀, q₁] ![p₀, p₁] := by
  refine obs_rrsb_freeEnergyN_eq 1 β x y (fun k ↦ ?_) (by simpa [Fin.last] using h1) (fun k ↦ ?_)
  · fin_cases k; simpa using hm₁
  · fin_cases k; simpa using h01

/-- Equivalence of the expanded and compact thermodynamic-limit $1$-RSB free energy estimates. -/
theorem obs_1rsb_freeEnergy_eq (mSeq lSeq : ℕ → ℕ) (β : ℕ → ℝ)
    (x : (n : ℕ) → Fin (lSeq n) → Fin n → ℝ) (y : (n : ℕ) → Fin (lSeq n) → Fin (mSeq n) → ℝ)
    {m₁ q₁ q₀ p₁ p₀ : ℝ} (hm₁ : m₁ ≠ 0) (h01 : q₀ * p₀ ≤ q₁ * p₁) (h1 : q₁ * p₁ ≤ 1) :
    parisiFreeEnergyExpanded mSeq lSeq 1 β x y ![m₁] ![q₀, q₁] ![p₀, p₁] =
      parisiFreeEnergyCompact mSeq lSeq 1 β x y ![m₁] ![q₀, q₁] ![p₀, p₁] := by
  refine obs_rrsb_freeEnergy_eq mSeq lSeq 1 β x y (fun k ↦ ?_)
    (by simpa [Fin.last] using h1) (fun k ↦ ?_)
  · fin_cases k; simpa using hm₁
  · fin_cases k; simpa using h01

/-- Equivalence of the expanded and compact finite-size $2$-RSB free energy estimates. -/
theorem obs_2rsb_freeEnergyN_eq {mDim n l : ℕ} (β : ℝ)
    (x : Fin l → Fin n → ℝ) (y : Fin l → Fin mDim → ℝ)
    {m₂ m₁ q₂ q₁ q₀ p₂ p₁ p₀ : ℝ} (hm₂ : m₂ ≠ 0) (hm₁ : m₁ ≠ 0)
    (h01 : q₀ * p₀ ≤ q₁ * p₁) (h12 : q₁ * p₁ ≤ q₂ * p₂) (h2 : q₂ * p₂ ≤ 1) :
    parisiFreeEnergyExpandedN 2 β x y ![m₁, m₂] ![q₀, q₁, q₂] ![p₀, p₁, p₂] =
      parisiFreeEnergyCompactN 2 β x y ![m₁, m₂] ![q₀, q₁, q₂] ![p₀, p₁, p₂] := by
  refine obs_rrsb_freeEnergyN_eq 2 β x y (fun k ↦ ?_) (by simpa [Fin.last] using h2) (fun k ↦ ?_)
  · fin_cases k <;> [simpa using hm₁; simpa using hm₂]
  · fin_cases k <;> [simpa using h01; simpa using h12]

/-- Equivalence of the expanded and compact thermodynamic-limit $2$-RSB free energy estimates. -/
theorem obs_2rsb_freeEnergy_eq (mSeq lSeq : ℕ → ℕ) (β : ℕ → ℝ)
    (x : (n : ℕ) → Fin (lSeq n) → Fin n → ℝ) (y : (n : ℕ) → Fin (lSeq n) → Fin (mSeq n) → ℝ)
    {m₂ m₁ q₂ q₁ q₀ p₂ p₁ p₀ : ℝ} (hm₂ : m₂ ≠ 0) (hm₁ : m₁ ≠ 0)
    (h01 : q₀ * p₀ ≤ q₁ * p₁) (h12 : q₁ * p₁ ≤ q₂ * p₂) (h2 : q₂ * p₂ ≤ 1) :
    parisiFreeEnergyExpanded mSeq lSeq 2 β x y ![m₁, m₂] ![q₀, q₁, q₂] ![p₀, p₁, p₂] =
      parisiFreeEnergyCompact mSeq lSeq 2 β x y ![m₁, m₂] ![q₀, q₁, q₂] ![p₀, p₁, p₂] := by
  refine obs_rrsb_freeEnergy_eq mSeq lSeq 2 β x y (fun k ↦ ?_)
    (by simpa [Fin.last] using h2) (fun k ↦ ?_)
  · fin_cases k <;> [simpa using hm₁; simpa using hm₂]
  · fin_cases k <;> [simpa using h01; simpa using h12]

/-- Analytic continuation in `n_r : ℝ` of the normalized $r$-RSB saddle-point free energy
functional $(\beta / \sqrt{n})^{-1} (I_{Q, P}^{(r)}(n_r) + I_Q^{(r)}(n_r) + I_P^{(r)}(n_r))$. -/
noncomputable def parisiSaddleFreeEnergyNr {mDim n l : ℕ} (r : ℕ) (β : ℝ)
    (x : Fin l → Fin n → ℝ) (y : Fin l → Fin mDim → ℝ)
    (m : Fin r → ℝ) (q p : Fin (r + 1) → ℝ) (n_r : ℝ) : ℝ :=
  (β / √(n : ℝ))⁻¹ * (-(β ^ 2 / (2 * (n : ℝ) * n_r)) * parisiTraceSumRRSB r n_r m q p +
    parisiIpFiniteNr x n r β m q n_r + parisiIpFiniteNr y n r β m p n_r)

/-- Definitional expansion of `parisiSaddleFreeEnergyNr`. -/
theorem parisiSaddleFreeEnergyNr_def {mDim n l : ℕ} (r : ℕ) (β : ℝ)
    (x : Fin l → Fin n → ℝ) (y : Fin l → Fin mDim → ℝ)
    (m : Fin r → ℝ) (q p : Fin (r + 1) → ℝ) (n_r : ℝ) :
    parisiSaddleFreeEnergyNr r β x y m q p n_r =
      (β / √(n : ℝ))⁻¹ * (-(β ^ 2 / (2 * (n : ℝ) * n_r)) * parisiTraceSumRRSB r n_r m q p +
        parisiIpFiniteNr x n r β m q n_r + parisiIpFiniteNr y n r β m p n_r) := rfl

/-- At any positive integer replica hierarchy `k : Fin (r + 1) → ℕ` (`∀ j, 0 < k j`) with unit-norm
families `x, y` and ordered overlaps `q, p`, `parisiSaddleFreeEnergyNr` at
$n_r = \prod_{j=0}^r k_j$ coincides with $(\beta / \sqrt{n})^{-1} (s_{\mathrm{sq}}(\beta, P^{(r)},
Q^{(r)}) / n_r)$ evaluated via `BilinearModel.saddleAction` and `parisiMatrixRFin`. -/
theorem parisiSaddleFreeEnergyNr_at_natHierarchy {mDim n l : ℕ} (r : ℕ) (β : ℝ)
    {x : Fin l → Fin n → ℝ} (hx : IsUnitNormFamily x)
    {y : Fin l → Fin mDim → ℝ} (hy : IsUnitNormFamily y)
    {k : Fin (r + 1) → ℕ} (hk : ∀ j : Fin (r + 1), 0 < k j)
    {q : Fin (r + 1) → ℝ} (hq0 : 0 ≤ q 0)
    (hq_mono : ∀ j : Fin r, q j.castSucc ≤ q j.succ) (hq_top : q (Fin.last r) ≤ 1)
    {p : Fin (r + 1) → ℝ} (hp0 : 0 ≤ p 0)
    (hp_mono : ∀ j : Fin r, p j.castSucc ≤ p j.succ) (hp_top : p (Fin.last r) ≤ 1) :
    parisiSaddleFreeEnergyNr r β x y (parisiNatBlockSizes r k) q p
        (∏ j : Fin (r + 1), (k j : ℝ)) =
      (β / √(n : ℝ))⁻¹ *
        (saddleAction β x y (parisiMatrixRFin r k p) (parisiMatrixRFin r k q) /
          (∏ j : Fin (r + 1), (k j : ℝ))) := by
  have hPOverlap : ∀ I₁ : Fin (∏ j : Fin (r + 1), k j) → Fin l,
      replicaOverlapP x I₁ = replicaOverlapQ x I₁ := fun _ ↦ rfl
  rw [parisiSaddleFreeEnergyNr_def, saddleAction_def, trace_parisiMatrixRFin_mul,
    trace_parisiMatrixR_mul_eq_parisiTraceSumRRSB r hk q p,
    parisiIpFiniteNr_at_natHierarchy hx n r β hk hq0 hq_mono hq_top,
    parisiIpFiniteNr_at_natHierarchy hy n r β hk hp0 hp_mono hp_top]
  simp_rw [hPOverlap]
  rw [sum_exp_trace_parisiMatrixRFin_mul_replicaOverlapQ r k q (β ^ 2 / 2) x,
    sum_exp_trace_parisiMatrixRFin_mul_replicaOverlapQ r k p (β ^ 2 / 2) y]
  congr 1
  let N_r : ℝ := ∏ j : Fin (r + 1), (k j : ℝ)
  change -(β ^ 2 / (2 * (n : ℝ) * N_r)) * parisiTraceSumRRSB r N_r (parisiNatBlockSizes r k) q p +
      ((n : ℝ) * N_r)⁻¹ * _ + ((n : ℝ) * N_r)⁻¹ * _ =
    (-(β ^ 2 / (2 * (n : ℝ))) * parisiTraceSumRRSB r N_r (parisiNatBlockSizes r k) q p +
      (n : ℝ)⁻¹ * _ + (n : ℝ)⁻¹ * _) / N_r
  simp only [div_eq_mul_inv, mul_inv]
  ring

/-- Replica limit $n_r \to 0$ of `parisiSaddleFreeEnergyNr r β x y m q p n_r` to the expanded
finite-size $r$-RSB free energy estimate `parisiFreeEnergyExpandedN r β x y m q p`. -/
theorem tendsto_parisiSaddleFreeEnergyNr_zero_expanded {mDim n l : ℕ} [NeZero l]
    (r : ℕ) {β : ℝ} (hn : 0 < n) (hβ : β ≠ 0)
    (x : Fin l → Fin n → ℝ) (y : Fin l → Fin mDim → ℝ)
    {m : Fin r → ℝ} (hm : ∀ i : Fin r, 0 < m i) (q p : Fin (r + 1) → ℝ) :
    Tendsto (parisiSaddleFreeEnergyNr r β x y m q p) (𝓝[≠] 0)
      (𝓝 (parisiFreeEnergyExpandedN r β x y m q p)) := by
  have hm_ne : ∀ i : Fin r, m i ≠ 0 := fun i ↦ (hm i).ne'
  have h1 := tendsto_parisiIqpR_nr_zero n r β hm_ne q p
  have h2 := tendsto_parisiIp_nr_zero x n r β hm q
  have h3 := tendsto_parisiIp_nr_zero y n r β hm p
  have hsum := ((h1.add h2).add h3).const_mul (β / √(n : ℝ))⁻¹
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hsqrt_ne : √(n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
  have hlim_eq :
      (β / √(n : ℝ))⁻¹ * (parisiIqpR n r β m q p +
          (n : ℝ)⁻¹ * parisiVecCascade x r β m q +
          (n : ℝ)⁻¹ * parisiVecCascade y r β m p) =
        parisiFreeEnergyExpandedN r β x y m q p := by
    rw [parisiIqpR_def, parisiFreeEnergyExpandedN_def]
    have hsq : √(n : ℝ) * √(n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
    field_simp [hβ, hsqrt_ne, hn_pos.ne']
    rw [sq (√(n : ℝ)), hsq]
    ring
  rw [hlim_eq] at hsum
  exact hsum

/-- Replica limit $n_r \to 0$ of `parisiSaddleFreeEnergyNr r β x y m q p n_r` to the compact
finite-size $r$-RSB free energy estimate `parisiFreeEnergyCompactN r β x y m q p`. -/
theorem tendsto_parisiSaddleFreeEnergyNr_zero {mDim n l : ℕ} [NeZero l]
    (r : ℕ) {β : ℝ} (hn : 0 < n) (hβ : β ≠ 0)
    (x : Fin l → Fin n → ℝ) (y : Fin l → Fin mDim → ℝ)
    {m : Fin r → ℝ} (hm : ∀ i : Fin r, 0 < m i) {q p : Fin (r + 1) → ℝ}
    (htop : q (Fin.last r) * p (Fin.last r) ≤ 1)
    (hmono : ∀ k : Fin r, q k.castSucc * p k.castSucc ≤ q k.succ * p k.succ) :
    Tendsto (parisiSaddleFreeEnergyNr r β x y m q p) (𝓝[≠] 0)
      (𝓝 (parisiFreeEnergyCompactN r β x y m q p)) := by
  rw [← obs_rrsb_freeEnergyN_eq r β x y (fun i ↦ (hm i).ne') htop hmono]
  exact tendsto_parisiSaddleFreeEnergyNr_zero_expanded r hn hβ x y hm q p

/-- Replica limit $n_r \to 0$ of the $1$-RSB saddle-point free energy functional to
`parisiFreeEnergyCompactN 1 β x y ![m₁] ![q₀, q₁] ![p₀, p₁]`. -/
theorem tendsto_parisiSaddleFreeEnergyNr_one_zero {mDim n l : ℕ} [NeZero l]
    {β : ℝ} (hn : 0 < n) (hβ : β ≠ 0)
    (x : Fin l → Fin n → ℝ) (y : Fin l → Fin mDim → ℝ)
    {m₁ q₁ q₀ p₁ p₀ : ℝ} (hm₁ : 0 < m₁)
    (h01 : q₀ * p₀ ≤ q₁ * p₁) (h1 : q₁ * p₁ ≤ 1) :
    Tendsto (parisiSaddleFreeEnergyNr 1 β x y ![m₁] ![q₀, q₁] ![p₀, p₁]) (𝓝[≠] 0)
      (𝓝 (parisiFreeEnergyCompactN 1 β x y ![m₁] ![q₀, q₁] ![p₀, p₁])) := by
  refine tendsto_parisiSaddleFreeEnergyNr_zero 1 hn hβ x y (fun i ↦ ?_)
    (by simpa [Fin.last] using h1) (fun k ↦ ?_)
  · fin_cases i; simpa using hm₁
  · fin_cases k; simpa using h01

/-- Replica limit $n_r \to 0$ of the $2$-RSB saddle-point free energy functional to
`parisiFreeEnergyCompactN 2 β x y ![m₁, m₂] ![q₀, q₁, q₂] ![p₀, p₁, p₂]`. -/
theorem tendsto_parisiSaddleFreeEnergyNr_two_zero {mDim n l : ℕ} [NeZero l]
    {β : ℝ} (hn : 0 < n) (hβ : β ≠ 0)
    (x : Fin l → Fin n → ℝ) (y : Fin l → Fin mDim → ℝ)
    {m₂ m₁ q₂ q₁ q₀ p₂ p₁ p₀ : ℝ} (hm₂ : 0 < m₂) (hm₁ : 0 < m₁)
    (h01 : q₀ * p₀ ≤ q₁ * p₁) (h12 : q₁ * p₁ ≤ q₂ * p₂) (h2 : q₂ * p₂ ≤ 1) :
    Tendsto (parisiSaddleFreeEnergyNr 2 β x y ![m₁, m₂] ![q₀, q₁, q₂] ![p₀, p₁, p₂]) (𝓝[≠] 0)
      (𝓝 (parisiFreeEnergyCompactN 2 β x y ![m₁, m₂] ![q₀, q₁, q₂] ![p₀, p₁, p₂])) := by
  refine tendsto_parisiSaddleFreeEnergyNr_zero 2 hn hβ x y (fun i ↦ ?_)
    (by simpa [Fin.last] using h2) (fun k ↦ ?_)
  · fin_cases i <;> [simpa using hm₁; simpa using hm₂]
  · fin_cases k <;> [simpa using h01; simpa using h12]

end Papers.arxiv_2311_18106
