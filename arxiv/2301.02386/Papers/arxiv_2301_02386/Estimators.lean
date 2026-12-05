/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kevin Bui, Zichao Di, "A Stochastic ADMM
   Algorithm for Large-Scale Ptychography with Weighted Difference of Anisotropic and Isotropic
   Total Variation", arXiv:2301.02386 (v1), https://arxiv.org/abs/2301.02386, DOI:
   https://doi.org/10.1088/1361-6420/ad2cfa. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2301_02386.ProbabilityLemmas
public import Papers.arxiv_2301_02386.Prox

/-!
# Splitting Equivalence and Stochastic Gradient Estimators

Constrained splitting equivalences, exact and linearized subproblem characterizations, and
mini-batch stochastic gradient and PIE-weighted estimators for AITV-regularized blind and
non-blind phase retrieval (`arXiv:2301.02386v1`, `main.tex`,
Section 2):

1. **Constrained splitting and subproblem reformulations**: agreement of `augLagrangian` and
   `augLagrangianEReal` with `aitvBlindObjective` on feasible `(u, v)`, constrained minimizer
   equivalence, linearized `ω`-subproblem equivalence, and exact `z`-subproblem normal equation
   together with its `ω = 0` constant-mode kernel witness (`exists_zSubproblem_not_injective`).
2. **Mask kernel lemma and pixelwise scan sets**: `maskTransposeMul_apply_eq_zero_of_ker`,
   `probeMaskAdjMul_apply_eq_zero_of_ker`, `scanIndicesAtPixel`, `batchScanIndicesAtPixel`, and
   `nonempty_scanIndicesAtPixel_of_fullScanCoverage`.
3. **Stochastic SGD and PIE gradient estimators**: `gradOmegaScanTerm`, `omegaSGDEstimator`,
   `integral_omegaSGDEstimator`, `omegaIllumFactor`, `omegaPIEEstimator`, `zScanTermA`, `zRegTermB`,
   `gradZAugLagrangian_apply_eq_sum_scanIndices`, `zSGDEstimator`, `integral_zSGDEstimator_apply`,
   `zIllumFactor`, and `zPIEEstimator`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2301.02386v1`):
- Constrained splitting `\eqref{eq:blind_constrained}` (`lines 253–264`):
  `augLagrangian_eq_aitvBlindObjective_of_feasible`, `isMin_aitvBlindObjective_iff_feasible`.
- `ω`-subproblem estimators `\eqref{eq:full_omega_subprob}`–`\eqref{eq:omega_stochastic2}`
  (`lines 306–349`): `gradOmegaScanTerm`, `isMinOn_linearizedOmega_iff`, `omegaSGDEstimator`,
  `integral_omegaSGDEstimator`, `omegaIllumFactor`, `omegaPIEEstimator`.
- `z`-subproblem optimality `\eqref{eq:z_opt}` (`lines 388–402`): `isMinOn_zSubproblem_iff_opt_eq`,
  `exists_zSubproblem_not_injective`.
- Mask kernel `Lemma \ref{lemma:mask}` (`lines 413–439`) and `z`-estimators
  `\eqref{eq:z_sgd_estimator}`–`\eqref{eq:sgd_z_PIE}` (`lines 441–474`):
  `maskTransposeMul_apply_eq_zero_of_ker`, `zSGDEstimator`, `integral_zSGDEstimator_apply`,
  `zIllumFactor`, `zPIEEstimator`.
-/

@[expose] public section

open Filter Set Matrix MeasureTheory ProbabilityTheory
open scoped BigOperators InnerProductSpace Real Topology ENNReal NNReal

namespace Papers.arxiv_2301_02386

/-! ### Constrained Splitting Equivalence and Subproblem Characterizations -/

section SubproblemEquivalences

/-- On the feasible manifold `u_j = ℱ(ω ∘ S_j z)` and `v = ∇z`, the augmented Lagrangian
`augLagrangian` equals the blind objective `aitvBlindObjective`. -/
theorem augLagrangian_eq_aitvBlindObjective_of_feasible (m n N : ℕ) [NeZero m] [NeZero n]
    (metric : FidelityMetric) (S : Fin N → Matrix (Fin (m * m)) (Fin (n * n)) ℝ)
    (d : Fin N → Fin (m * m) → ℝ) (lam α β₁ β₂ : ℝ)
    {u : PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℂ (Fin (m * m)))}
    {ω : EuclideanSpace ℂ (Fin (m * m))}
    {v : PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℂ (Fin (n * n)))}
    {z : EuclideanSpace ℂ (Fin (n * n))}
    (Λ : PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℂ (Fin (m * m))))
    (y : PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℂ (Fin (n * n))))
    (hu : ∀ j : Fin N, u j = dftEquiv m (probeMaskMul (S j) ω z)) (hv : v = grad2D n z) :
    augLagrangian m n N metric S d lam α β₁ β₂ u ω v z Λ y =
      aitvBlindObjective m n N metric S d lam α ω z := by
  rw [augLagrangian_def, aitvBlindObjective_def, hv]
  simp only [sub_self, inner_zero_right, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, mul_zero, add_zero]
  exact congrArg (· + _) (Finset.sum_congr rfl fun j _ ↦ by rw [hu j]; simp)

/-- On the feasible manifold with IPM positivity guard, `augLagrangianEReal` equals the coerced
blind objective `aitvBlindObjective`. -/
theorem augLagrangianEReal_eq_aitvBlindObjective_of_feasible (m n N : ℕ) [NeZero m] [NeZero n]
    (metric : FidelityMetric) (S : Fin N → Matrix (Fin (m * m)) (Fin (n * n)) ℝ)
    (d : Fin N → Fin (m * m) → ℝ) (lam α β₁ β₂ : ℝ)
    {u : PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℂ (Fin (m * m)))}
    {ω : EuclideanSpace ℂ (Fin (m * m))}
    {v : PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℂ (Fin (n * n)))}
    {z : EuclideanSpace ℂ (Fin (n * n))}
    (Λ : PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℂ (Fin (m * m))))
    (y : PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℂ (Fin (n * n))))
    (hu : ∀ j : Fin N, u j = dftEquiv m (probeMaskMul (S j) ω z)) (hv : v = grad2D n z)
    (hguard : metric = .ipm → ∀ j k, 0 < d j k → u j k ≠ 0) :
    augLagrangianEReal m n N metric S d lam α β₁ β₂ u ω v z Λ y =
      ((aitvBlindObjective m n N metric S d lam α ω z : ℝ) : EReal) := by
  rw [augLagrangianEReal_eq_coe m n N metric S d lam α β₁ β₂ u ω v z Λ y hguard,
    augLagrangian_eq_aitvBlindObjective_of_feasible m n N metric S d lam α β₁ β₂ Λ y hu hv]

/-- Equivalence between unconstrained global minimizers `(ω*, z*)` of `aitvBlindObjective` and
constrained minimizers `(u*, ω*, v*, z*)` over `u_j = ℱ(ω ∘ S_j z)`, `v = ∇z`. -/
theorem isMin_aitvBlindObjective_iff_feasible (m n N : ℕ) [NeZero m] [NeZero n]
    (metric : FidelityMetric) (S : Fin N → Matrix (Fin (m * m)) (Fin (n * n)) ℝ)
    (d : Fin N → Fin (m * m) → ℝ) (lam α : ℝ)
    (ωStar : EuclideanSpace ℂ (Fin (m * m))) (zStar : EuclideanSpace ℂ (Fin (n * n))) :
    (∀ ω z, aitvBlindObjective m n N metric S d lam α ωStar zStar ≤
        aitvBlindObjective m n N metric S d lam α ω z) ↔
      let uStar : PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℂ (Fin (m * m))) :=
        WithLp.toLp 2 (fun j ↦ dftEquiv m (probeMaskMul (S j) ωStar zStar))
      let vStar := grad2D n zStar
      ∀ (u : PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℂ (Fin (m * m))))
        (ω : EuclideanSpace ℂ (Fin (m * m)))
        (v : PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℂ (Fin (n * n))))
        (z : EuclideanSpace ℂ (Fin (n * n))),
        (∀ j, u j = dftEquiv m (probeMaskMul (S j) ω z)) → v = grad2D n z →
        (∑ j : Fin N, fidelityTerm metric (d j) (uStar j)) + lam * aitvReg α vStar ≤
          (∑ j : Fin N, fidelityTerm metric (d j) (u j)) + lam * aitvReg α v := by
  dsimp only
  constructor
  · intro hmin u ω v z hu hv
    have h1 := hmin ω z
    rw [aitvBlindObjective_def, aitvBlindObjective_def] at h1
    simpa only [PiLp.toLp_apply, hu, hv] using h1
  · intro hmin ω z
    have h1 := hmin (WithLp.toLp 2 (fun j ↦ dftEquiv m (probeMaskMul (S j) ω z)))
      ω (grad2D n z) z (fun _ ↦ rfl) rfl
    rw [aitvBlindObjective_def, aitvBlindObjective_def]
    simpa only [PiLp.toLp_apply] using h1

/-- Per-scan gradient term `∇ G_j^t(ω) = -β₁ (S_j z)^* ∘ (ℱ⁻¹(u_j + β₁⁻¹ Λ_j) - ω ∘ S_j z)`. -/
noncomputable def gradOmegaScanTerm {m n : ℕ} [NeZero m]
    (S : Matrix (Fin (m * m)) (Fin (n * n)) ℝ) (β₁ : ℝ)
    (uj ω : EuclideanSpace ℂ (Fin (m * m)))
    (z : EuclideanSpace ℂ (Fin (n * n))) (Λj : EuclideanSpace ℂ (Fin (m * m))) :
    EuclideanSpace ℂ (Fin (m * m)) :=
  -(β₁ • vecMul (vecConj (maskMul S z))
    ((dftEquiv m).symm (uj + β₁⁻¹ • Λj) - probeMaskMul S ω z))

/-- Definitional unfolding of `gradOmegaScanTerm`. -/
theorem gradOmegaScanTerm_def {m n : ℕ} [NeZero m]
    (S : Matrix (Fin (m * m)) (Fin (n * n)) ℝ) (β₁ : ℝ)
    (uj ω : EuclideanSpace ℂ (Fin (m * m)))
    (z : EuclideanSpace ℂ (Fin (n * n))) (Λj : EuclideanSpace ℂ (Fin (m * m))) :
    gradOmegaScanTerm S β₁ uj ω z Λj =
      -(β₁ • vecMul (vecConj (maskMul S z))
        ((dftEquiv m).symm (uj + β₁⁻¹ • Λj) - probeMaskMul S ω z)) := rfl

/-- Exact decomposition `∇_ω ℒ = ∑ j, gradOmegaScanTerm (S j) β₁ (u j) ω z (Λ j)`. -/
theorem gradOmegaAugLagrangian_eq_sum_scanTerm (m n N : ℕ) [NeZero m]
    (S : Fin N → Matrix (Fin (m * m)) (Fin (n * n)) ℝ) (β₁ : ℝ)
    (u : PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℂ (Fin (m * m))))
    (ω : EuclideanSpace ℂ (Fin (m * m))) (z : EuclideanSpace ℂ (Fin (n * n)))
    (Λ : PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℂ (Fin (m * m)))) :
    gradOmegaAugLagrangian m n N S β₁ u ω z Λ =
      ∑ j : Fin N, gradOmegaScanTerm (S j) β₁ (u j) ω z (Λ j) := by
  rw [gradOmegaAugLagrangian_def, ← Finset.sum_neg_distrib]
  rfl

/-- Equivalence between minimizing the linearized `ω`-subproblem objective
`⟪g, ω - ω^t⟫_ℝ + 1/(2 δ) ‖ω - ω^t‖²` and the gradient-descent update `ω^t - δ • g` for `δ > 0`. -/
theorem isMinOn_linearizedOmega_iff {m : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (g ωt ωStar : EuclideanSpace ℂ (Fin (m * m))) :
    IsMinOn (fun ω ↦ ⟪g, ω - ωt⟫_ℝ + 1 / (2 * δ) * ‖ω - ωt‖ ^ 2) Set.univ ωStar ↔
      ωStar = ωt - δ • g := by
  have hid : ∀ ω : EuclideanSpace ℂ (Fin (m * m)),
      ⟪g, ω - ωt⟫_ℝ + 1 / (2 * δ) * ‖ω - ωt‖ ^ 2 =
        1 / (2 * δ) * ‖ω - (ωt - δ • g)‖ ^ 2 - δ / 2 * ‖g‖ ^ 2 := fun ω ↦ by
    have hcomp := complete_square_real (one_div_ne_zero hδ.ne') g (ω - ωt)
    have hinv : (1 / δ)⁻¹ = δ := by rw [one_div, inv_inv]
    have hdiv : (1 / δ) / 2 = 1 / (2 * δ) := by ring
    have hdiv2 : 1 / (2 * (1 / δ)) = δ / 2 := by field_simp [hδ.ne']
    rw [hdiv, hinv, hdiv2] at hcomp
    have hshift : ω - ωt + δ • g = ω - (ωt - δ • g) := by abel
    rw [hshift] at hcomp
    exact hcomp
  constructor
  · intro hmin
    have hle : ⟪g, ωStar - ωt⟫_ℝ + 1 / (2 * δ) * ‖ωStar - ωt‖ ^ 2 ≤
        ⟪g, (ωt - δ • g) - ωt⟫_ℝ + 1 / (2 * δ) * ‖(ωt - δ • g) - ωt‖ ^ 2 :=
      hmin (Set.mem_univ (ωt - δ • g))
    rw [hid ωStar, hid (ωt - δ • g), sub_self, norm_zero, zero_pow two_ne_zero, mul_zero] at hle
    have hnonpos : 1 / (2 * δ) * ‖ωStar - (ωt - δ • g)‖ ^ 2 ≤ 0 := by linarith
    have hpos : 0 < 1 / (2 * δ) := by positivity
    have hsq0 : ‖ωStar - (ωt - δ • g)‖ ^ 2 = 0 :=
      le_antisymm (by nlinarith) (sq_nonneg _)
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0))
  · rintro rfl ω _
    change ⟪g, (ωt - δ • g) - ωt⟫_ℝ + 1 / (2 * δ) * ‖(ωt - δ • g) - ωt‖ ^ 2 ≤
      ⟪g, ω - ωt⟫_ℝ + 1 / (2 * δ) * ‖ω - ωt‖ ^ 2
    rw [hid (ωt - δ • g), hid ω, sub_self, norm_zero, zero_pow two_ne_zero, mul_zero]
    have hnn : 0 ≤ 1 / (2 * δ) * ‖ω - (ωt - δ • g)‖ ^ 2 := by positivity
    linarith

/-- First-order normal-equation characterization of global minimizers of the `z`-subproblem:
for `β₁ > 0` and `β₂ > 0`, `zStar` minimizes `augLagrangian ... z` iff
`β₁ ∑ P_j^* (P_j zStar) - β₂ Δ zStar = ∑ β₁ P_j^* ℱ⁻¹(u_j + β₁⁻¹ Λ_j) + β₂ ∇^⊤ (v + β₂⁻¹ y)`. -/
theorem isMinOn_zSubproblem_iff_opt_eq (m n N : ℕ) [NeZero m] [NeZero n]
    (metric : FidelityMetric) (S : Fin N → Matrix (Fin (m * m)) (Fin (n * n)) ℝ)
    (d : Fin N → Fin (m * m) → ℝ) (lam α : ℝ) {β₁ β₂ : ℝ} (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂)
    (u : PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℂ (Fin (m * m))))
    (ω : EuclideanSpace ℂ (Fin (m * m)))
    (v : PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℂ (Fin (n * n))))
    (Λ : PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℂ (Fin (m * m))))
    (y : PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℂ (Fin (n * n))))
    (zStar : EuclideanSpace ℂ (Fin (n * n))) :
    IsMinOn (fun z ↦ augLagrangian m n N metric S d lam α β₁ β₂ u ω v z Λ y) Set.univ zStar ↔
      (∑ j : Fin N, β₁ • probeMaskAdjMul (S j) ω (probeMaskMul (S j) ω zStar)) -
          β₂ • laplacian2D n zStar =
        (∑ j : Fin N, β₁ • probeMaskAdjMul (S j) ω ((dftEquiv m).symm (u j + β₁⁻¹ • Λ j))) +
          β₂ • grad2DTranspose n (v + β₂⁻¹ • y) := by
  have hgrad_zero_iff :
      gradZAugLagrangian m n N S β₁ β₂ u ω v zStar Λ y = 0 ↔
        (∑ j : Fin N, β₁ • probeMaskAdjMul (S j) ω (probeMaskMul (S j) ω zStar)) -
            β₂ • laplacian2D n zStar =
          (∑ j : Fin N, β₁ • probeMaskAdjMul (S j) ω ((dftEquiv m).symm (u j + β₁⁻¹ • Λ j))) +
            β₂ • grad2DTranspose n (v + β₂⁻¹ • y) := by
    have hgrp : ∀ (a b c e : EuclideanSpace ℂ (Fin (n * n))),
        -(a - b) - (c + e) = 0 ↔ b - e = a + c := fun a b c e ↦ by
      constructor <;> intro h
      · refine sub_eq_iff_eq_add.mpr (eq_of_sub_eq_zero ?_)
        abel_nf at h ⊢
        exact h
      · rw [sub_eq_iff_eq_add.mp h]
        abel
    rw [gradZAugLagrangian_def]
    have hsplit : ∀ j : Fin N,
        β₁ • probeMaskAdjMul (S j) ω
            ((dftEquiv m).symm (u j + β₁⁻¹ • Λ j) - probeMaskMul (S j) ω zStar) =
          β₁ • probeMaskAdjMul (S j) ω ((dftEquiv m).symm (u j + β₁⁻¹ • Λ j)) -
            β₁ • probeMaskAdjMul (S j) ω (probeMaskMul (S j) ω zStar) := fun j ↦ by
      simp only [probeMaskAdjMul_def, vecMul_sub, map_sub, smul_sub]
    simp_rw [hsplit, Finset.sum_sub_distrib, smul_add]
    exact hgrp _ _ _ _
  rw [← hgrad_zero_iff]
  constructor
  · intro hmin
    set g := gradZAugLagrangian m n N S β₁ β₂ u ω v zStar Λ y
    by_contra hg
    have hg_pos : 0 < ‖g‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hg)
    let M : ℝ := β₁ / 2 * (∑ j : Fin N, ‖maskMul (S j)‖ ^ 2 * ‖ω‖ ^ 2) + β₂ / 2 * 8 + 1
    have hM_pos : 0 < M := by positivity
    let t : ℝ := 1 / (2 * M)
    have ht_pos : 0 < t := by positivity
    let z' := zStar - t • g
    have hle : augLagrangian m n N metric S d lam α β₁ β₂ u ω v zStar Λ y ≤
        augLagrangian m n N metric S d lam α β₁ β₂ u ω v z' Λ y := hmin (Set.mem_univ z')
    have hdiff := augLagrangian_z_sub_eq m n N metric S d lam α hβ₁.ne' hβ₂.ne' u ω v z' zStar Λ y
    have hstep : z' - zStar = -(t • g) := by simp [z']
    have hquad_le :
        β₁ / 2 * (∑ j : Fin N, ‖probeMaskMul (S j) ω (z' - zStar)‖ ^ 2) +
            β₂ / 2 * ‖grad2D n (z' - zStar)‖ ^ 2 ≤
          M * ‖z' - zStar‖ ^ 2 := by
      have h1 : ∀ j : Fin N,
          ‖probeMaskMul (S j) ω (z' - zStar)‖ ^ 2 ≤
            ‖maskMul (S j)‖ ^ 2 * ‖ω‖ ^ 2 * ‖z' - zStar‖ ^ 2 := fun j ↦ by
        rw [probeMaskMul_def]
        calc ‖vecMul ω (maskMul (S j) (z' - zStar))‖ ^ 2
            ≤ (linfNorm ω * ‖maskMul (S j) (z' - zStar)‖) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) (norm_vecMul_le_linfNorm_mul _ _) 2
          _ ≤ (‖ω‖ * (‖maskMul (S j)‖ * ‖z' - zStar‖)) ^ 2 := by
              refine pow_le_pow_left₀ (mul_nonneg (linfNorm_nonneg _) (norm_nonneg _)) ?_ 2
              exact mul_le_mul (linfNorm_le_norm ω) ((maskMul (S j)).le_opNorm _)
                (norm_nonneg _) (norm_nonneg _)
          _ = ‖maskMul (S j)‖ ^ 2 * ‖ω‖ ^ 2 * ‖z' - zStar‖ ^ 2 := by ring
      have h2 : ‖grad2D n (z' - zStar)‖ ^ 2 ≤ 8 * ‖z' - zStar‖ ^ 2 := by
        calc ‖grad2D n (z' - zStar)‖ ^ 2
            ≤ (Real.sqrt 8 * ‖z' - zStar‖) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) (norm_grad2D_le n _) 2
          _ = 8 * ‖z' - zStar‖ ^ 2 := by rw [mul_pow, Real.sq_sqrt (by norm_num)]
      have hsum_le := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ h1 j
      rw [← Finset.sum_mul] at hsum_le
      have hb1 := mul_le_mul_of_nonneg_left hsum_le (half_pos hβ₁).le
      have hb2 := mul_le_mul_of_nonneg_left h2 (half_pos hβ₂).le
      dsimp only [M]
      nlinarith [sq_nonneg ‖z' - zStar‖]
    have hinn : ⟪g, z' - zStar⟫_ℝ = -t * ‖g‖ ^ 2 := by
      rw [hstep, inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
      ring
    have hnsq : ‖z' - zStar‖ ^ 2 = t ^ 2 * ‖g‖ ^ 2 := by
      rw [hstep, norm_neg, norm_smul, Real.norm_of_nonneg ht_pos.le, mul_pow]
    rw [hinn] at hdiff
    rw [hnsq] at hquad_le
    have hMt : M * t ^ 2 = t / 2 := by
      dsimp only [t]
      field_simp [hM_pos.ne']
    nlinarith
  · intro hg z _
    change augLagrangian m n N metric S d lam α β₁ β₂ u ω v zStar Λ y ≤
      augLagrangian m n N metric S d lam α β₁ β₂ u ω v z Λ y
    have hdiff := augLagrangian_z_sub_eq m n N metric S d lam α hβ₁.ne' hβ₂.ne' u ω v z zStar Λ y
    rw [hg, inner_zero_left, zero_add] at hdiff
    have hnn1 : 0 ≤ β₁ / 2 * ∑ j : Fin N, ‖probeMaskMul (S j) ω (z - zStar)‖ ^ 2 :=
      mul_nonneg (half_pos hβ₁).le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have hnn2 : 0 ≤ β₂ / 2 * ‖grad2D n (z - zStar)‖ ^ 2 :=
      mul_nonneg (half_pos hβ₂).le (sq_nonneg _)
    linarith

/-- Degeneracy witness for the `z`-subproblem linear operator: when `ω = 0`, any nonzero constant
object vector `z ≠ 0` lies in the kernel of `β₁ ∑ P_j^* P_j - β₂ Δ`, showing that invertibility of
the `z`-subproblem normal matrix requires a non-degeneracy condition on `ω` and `{S_j}` on constant
modes. -/
theorem exists_zSubproblem_not_injective (m n N : ℕ) [NeZero n]
    (S : Fin N → Matrix (Fin (m * m)) (Fin (n * n)) ℝ) (β₁ β₂ : ℝ) :
    ∃ (ω : EuclideanSpace ℂ (Fin (m * m))) (z : EuclideanSpace ℂ (Fin (n * n))),
      z ≠ 0 ∧
      (∑ j : Fin N, β₁ • probeMaskAdjMul (S j) ω (probeMaskMul (S j) ω z)) -
        β₂ • laplacian2D n z = 0 := by
  let z : EuclideanSpace ℂ (Fin (n * n)) := WithLp.toLp 2 (fun _ ↦ 1)
  have hz_ne : z ≠ 0 := fun h0 ↦ by
    have h00 : z ⟨0, Nat.mul_pos (NeZero.pos n) (NeZero.pos n)⟩ = 0 := by simp [h0]
    simp [z] at h00
  have hgx : grad2DX n z = 0 := by
    ext i; rw [grad2DX_apply_formula]; dsimp only; split_ifs <;> simp [z]
  have hgy : grad2DY n z = 0 := by
    ext i; rw [grad2DY_apply_formula]; dsimp only; split_ifs <;> simp [z]
  have hgrad : grad2D n z = 0 := by
    ext c i; fin_cases c
    · change grad2DX n z i = 0; simp [hgx]
    · change grad2DY n z i = 0; simp [hgy]
  have hlap : laplacian2D n z = 0 := by
    rw [laplacian2D_eq_neg_gradTranspose_comp_grad2D, hgrad, map_zero, neg_zero]
  have hpma : ∀ j : Fin N, probeMaskAdjMul (S j) 0 (probeMaskMul (S j) 0 z) = 0 := fun j ↦ by
    have hv0 : vecMul (vecConj (0 : EuclideanSpace ℂ (Fin (m * m))))
        (probeMaskMul (S j) 0 z) = 0 := by ext p; simp
    rw [probeMaskAdjMul_def, hv0, map_zero]
  exact ⟨0, z, hz_ne, by simp [hpma, hlap]⟩

end SubproblemEquivalences

/-! ### Mask Kernel Lemma, Pixelwise Scan Sets, and Stochastic Estimators -/

section MaskAndEstimators

/-- If column `i` of `S` vanishes (`S · i = 0`, i.e., `e_i ∈ ker(S)`), then `(Sᵀ x)_i = 0` for
every complex vector `x`. -/
theorem maskTransposeMul_apply_eq_zero_of_ker {m n : ℕ}
    (S : Matrix (Fin (m * m)) (Fin (n * n)) ℝ) {i : Fin (n * n)}
    (hker : ∀ p : Fin (m * m), S p i = 0) (x : EuclideanSpace ℂ (Fin (m * m))) :
    maskTransposeMul S x i = 0 := by
  rw [maskTransposeMul_apply]
  simp [hker]

/-- If column `i` of `S` vanishes, then `(P^* x)_i = 0` for every probe `ω` and vector `x`. -/
theorem probeMaskAdjMul_apply_eq_zero_of_ker {m n : ℕ}
    (S : Matrix (Fin (m * m)) (Fin (n * n)) ℝ) {i : Fin (n * n)}
    (hker : ∀ p : Fin (m * m), S p i = 0) (ω x : EuclideanSpace ℂ (Fin (m * m))) :
    probeMaskAdjMul S ω x i = 0 := by
  rw [probeMaskAdjMul_def]
  exact maskTransposeMul_apply_eq_zero_of_ker S hker _

/-- Set `N_i ⊆ Fin N` of scan indices whose mask matrix `S j` has a nonzero entry in column `i`. -/
noncomputable def scanIndicesAtPixel {N m n : ℕ}
    (S : Fin N → Matrix (Fin (m * m)) (Fin (n * n)) ℝ) (i : Fin (n * n)) : Finset (Fin N) :=
  let _ := Classical.decPred (fun j : Fin N ↦ ∃ p : Fin (m * m), S j p i ≠ 0)
  Finset.univ.filter (fun j : Fin N ↦ ∃ p : Fin (m * m), S j p i ≠ 0)

/-- Definitional membership characterization of `scanIndicesAtPixel`. -/
@[simp, grind =]
theorem mem_scanIndicesAtPixel_iff {N m n : ℕ}
    (S : Fin N → Matrix (Fin (m * m)) (Fin (n * n)) ℝ) (i : Fin (n * n)) (j : Fin N) :
    j ∈ scanIndicesAtPixel S i ↔ ∃ p : Fin (m * m), S j p i ≠ 0 := by
  classical
  simp only [scanIndicesAtPixel]
  convert Finset.mem_filter.trans (and_iff_right (Finset.mem_univ j))

/-- Set `n_i^t = B ∩ N_i` of mini-batch scan indices in `B` that scan pixel `i`. -/
noncomputable def batchScanIndicesAtPixel {N m n : ℕ}
    (S : Fin N → Matrix (Fin (m * m)) (Fin (n * n)) ℝ) (B : Finset (Fin N))
    (i : Fin (n * n)) : Finset (Fin N) :=
  B ∩ scanIndicesAtPixel S i

/-- Definitional unfolding of `batchScanIndicesAtPixel`. -/
theorem batchScanIndicesAtPixel_def {N m n : ℕ}
    (S : Fin N → Matrix (Fin (m * m)) (Fin (n * n)) ℝ) (B : Finset (Fin N))
    (i : Fin (n * n)) :
    batchScanIndicesAtPixel S B i = B ∩ scanIndicesAtPixel S i := rfl

/-- Membership characterization of `batchScanIndicesAtPixel`. -/
@[simp, grind =]
theorem mem_batchScanIndicesAtPixel_iff {N m n : ℕ}
    (S : Fin N → Matrix (Fin (m * m)) (Fin (n * n)) ℝ) (B : Finset (Fin N))
    (i : Fin (n * n)) (j : Fin N) :
    j ∈ batchScanIndicesAtPixel S B i ↔ j ∈ B ∧ ∃ p : Fin (m * m), S j p i ≠ 0 := by
  rw [batchScanIndicesAtPixel_def, Finset.mem_inter, mem_scanIndicesAtPixel_iff]

/-- Under `FullScanCoverage S`, every pixel `i` is scanned by at least one index in `N_i`. -/
theorem nonempty_scanIndicesAtPixel_of_fullScanCoverage {N m n : ℕ}
    {S : Fin N → Matrix (Fin (m * m)) (Fin (n * n)) ℝ} (hcov : FullScanCoverage S)
    (i : Fin (n * n)) :
    (scanIndicesAtPixel S i).Nonempty := by
  obtain ⟨j, hj⟩ := hcov i
  refine ⟨j, (mem_scanIndicesAtPixel_iff S i j).mpr ?_⟩
  by_contra hall
  push Not at hall
  simp [hall] at hj

/-- Mini-batch SGD estimator `∇̃_ω^{SGD} ℒ = b⁻¹ • ∑_{j ∈ B} ∇ G_j^t(ω)` for the `ω`-subproblem. -/
noncomputable def omegaSGDEstimator (m n N : ℕ) [NeZero m]
    (S : Fin N → Matrix (Fin (m * m)) (Fin (n * n)) ℝ) (β₁ : ℝ) (b : ℕ)
    (B : Finset (Fin N))
    (u : PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℂ (Fin (m * m))))
    (ω : EuclideanSpace ℂ (Fin (m * m))) (z : EuclideanSpace ℂ (Fin (n * n)))
    (Λ : PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℂ (Fin (m * m)))) :
    EuclideanSpace ℂ (Fin (m * m)) :=
  ((b : ℝ)⁻¹) • ∑ j ∈ B, gradOmegaScanTerm (S j) β₁ (u j) ω z (Λ j)

/-- Definitional unfolding of `omegaSGDEstimator`. -/
theorem omegaSGDEstimator_def (m n N : ℕ) [NeZero m]
    (S : Fin N → Matrix (Fin (m * m)) (Fin (n * n)) ℝ) (β₁ : ℝ) (b : ℕ)
    (B : Finset (Fin N))
    (u : PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℂ (Fin (m * m))))
    (ω : EuclideanSpace ℂ (Fin (m * m))) (z : EuclideanSpace ℂ (Fin (n * n)))
    (Λ : PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℂ (Fin (m * m)))) :
    omegaSGDEstimator m n N S β₁ b B u ω z Λ =
      ((b : ℝ)⁻¹) • ∑ j ∈ B, gradOmegaScanTerm (S j) β₁ (u j) ω z (Λ j) := rfl

/-- Exact expectation of `omegaSGDEstimator` under `uniformBatchMeasure N b` for `0 < b ≤ N`:
`∫ B, omegaSGDEstimator ... = N⁻¹ • gradOmegaAugLagrangian ...`. -/
theorem integral_omegaSGDEstimator (m n N : ℕ) [NeZero m]
    (S : Fin N → Matrix (Fin (m * m)) (Fin (n * n)) ℝ) (β₁ : ℝ) {b : ℕ}
    (hb0 : 0 < b) (hbN : b ≤ N)
    (u : PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℂ (Fin (m * m))))
    (ω : EuclideanSpace ℂ (Fin (m * m))) (z : EuclideanSpace ℂ (Fin (n * n)))
    (Λ : PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℂ (Fin (m * m)))) :
    ∫ B, omegaSGDEstimator m n N S β₁ b B u ω z Λ ∂uniformBatchMeasure N b =
      ((N : ℝ)⁻¹) • gradOmegaAugLagrangian m n N S β₁ u ω z Λ := by
  simp_rw [omegaSGDEstimator_def]
  rw [integral_smul, integral_uniformBatchMeasure_sum hbN, smul_smul,
    ← gradOmegaAugLagrangian_eq_sum_scanTerm]
  congr 1
  have hb_ne : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hb0.ne'
  field_simp [hb_ne]

/-- Spatially varying PIE illumination preconditioning vector `Φ_j^t ∈ ℂ^{m²}` for the
`ω`-subproblem, with entries `1 / ((1 - γ_ω) |S_j z|_p² + γ_ω ‖S_j z‖_∞²)`. -/
noncomputable def omegaIllumFactor {m n : ℕ}
    (S : Matrix (Fin (m * m)) (Fin (n * n)) ℝ) (γω : ℝ)
    (z : EuclideanSpace ℂ (Fin (n * n))) : EuclideanSpace ℂ (Fin (m * m)) :=
  WithLp.toLp 2 fun p : Fin (m * m) ↦
    (((1 - γω) * ‖maskMul S z p‖ ^ 2 + γω * (linfNorm (maskMul S z)) ^ 2)⁻¹ : ℝ)

/-- Coordinate evaluation of `omegaIllumFactor`. -/
@[simp, grind =]
theorem omegaIllumFactor_apply {m n : ℕ}
    (S : Matrix (Fin (m * m)) (Fin (n * n)) ℝ) (γω : ℝ)
    (z : EuclideanSpace ℂ (Fin (n * n))) (p : Fin (m * m)) :
    omegaIllumFactor S γω z p =
      ((((1 - γω) * ‖maskMul S z p‖ ^ 2 + γω * (linfNorm (maskMul S z)) ^ 2)⁻¹ : ℝ) : ℂ) := rfl

/-- Strict positivity of the `omegaIllumFactor` denominator whenever `0 < γ_ω ≤ 1` and
`maskMul S z ≠ 0`. -/
theorem omegaIllumFactor_denom_pos {m n : ℕ}
    (S : Matrix (Fin (m * m)) (Fin (n * n)) ℝ) {γω : ℝ} (hγ0 : 0 < γω) (hγ1 : γω ≤ 1)
    {z : EuclideanSpace ℂ (Fin (n * n))} (hz : maskMul S z ≠ 0) (p : Fin (m * m)) :
    0 < (1 - γω) * ‖maskMul S z p‖ ^ 2 + γω * (linfNorm (maskMul S z)) ^ 2 := by
  have hlinf_pos : 0 < linfNorm (maskMul S z) := by
    by_contra hle
    have h0 : linfNorm (maskMul S z) = 0 :=
      le_antisymm (not_lt.mp hle) (linfNorm_nonneg _)
    have hall := (linfNorm_le_iff (maskMul S z) le_rfl).mp h0.le
    exact hz (by ext q; exact norm_le_zero_iff.mp (hall q))
  have h1 : 0 ≤ (1 - γω) * ‖maskMul S z p‖ ^ 2 :=
    mul_nonneg (sub_nonneg.mpr hγ1) (sq_nonneg _)
  have h2 : 0 < γω * (linfNorm (maskMul S z)) ^ 2 :=
    mul_pos hγ0 (sq_pos_of_pos hlinf_pos)
  linarith

/-- PIE-preconditioned mini-batch estimator `∇̃_ω^{PIE} ℒ` for the `ω`-subproblem. -/
noncomputable def omegaPIEEstimator (m n N : ℕ) [NeZero m]
    (S : Fin N → Matrix (Fin (m * m)) (Fin (n * n)) ℝ) (β₁ γω : ℝ) (b : ℕ)
    (B : Finset (Fin N))
    (u : PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℂ (Fin (m * m))))
    (ω : EuclideanSpace ℂ (Fin (m * m))) (z : EuclideanSpace ℂ (Fin (n * n)))
    (Λ : PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℂ (Fin (m * m)))) :
    EuclideanSpace ℂ (Fin (m * m)) :=
  ((b : ℝ)⁻¹) • ∑ j ∈ B,
    vecMul (omegaIllumFactor (S j) γω z) (gradOmegaScanTerm (S j) β₁ (u j) ω z (Λ j))

/-- Definitional unfolding of `omegaPIEEstimator`. -/
theorem omegaPIEEstimator_def (m n N : ℕ) [NeZero m]
    (S : Fin N → Matrix (Fin (m * m)) (Fin (n * n)) ℝ) (β₁ γω : ℝ) (b : ℕ)
    (B : Finset (Fin N))
    (u : PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℂ (Fin (m * m))))
    (ω : EuclideanSpace ℂ (Fin (m * m))) (z : EuclideanSpace ℂ (Fin (n * n)))
    (Λ : PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℂ (Fin (m * m)))) :
    omegaPIEEstimator m n N S β₁ γω b B u ω z Λ =
      ((b : ℝ)⁻¹) • ∑ j ∈ B,
        vecMul (omegaIllumFactor (S j) γω z) (gradOmegaScanTerm (S j) β₁ (u j) ω z (Λ j)) := rfl

/-- Per-scan `z`-gradient vector `A_j^t = -β₁ P_j^* (ℱ⁻¹(u_j + β₁⁻¹ Λ_j) - P_j z)`. -/
noncomputable def zScanTermA {m n : ℕ} [NeZero m]
    (S : Matrix (Fin (m * m)) (Fin (n * n)) ℝ) (β₁ : ℝ)
    (uj ω : EuclideanSpace ℂ (Fin (m * m)))
    (z : EuclideanSpace ℂ (Fin (n * n))) (Λj : EuclideanSpace ℂ (Fin (m * m))) :
    EuclideanSpace ℂ (Fin (n * n)) :=
  -(β₁ • probeMaskAdjMul S ω ((dftEquiv m).symm (uj + β₁⁻¹ • Λj) - probeMaskMul S ω z))

/-- Definitional unfolding of `zScanTermA`. -/
theorem zScanTermA_def {m n : ℕ} [NeZero m]
    (S : Matrix (Fin (m * m)) (Fin (n * n)) ℝ) (β₁ : ℝ)
    (uj ω : EuclideanSpace ℂ (Fin (m * m)))
    (z : EuclideanSpace ℂ (Fin (n * n))) (Λj : EuclideanSpace ℂ (Fin (m * m))) :
    zScanTermA S β₁ uj ω z Λj =
      -(β₁ • probeMaskAdjMul S ω ((dftEquiv m).symm (uj + β₁⁻¹ • Λj) - probeMaskMul S ω z)) := rfl

/-- Regularization `z`-gradient vector `B^t = -β₂ (∇^⊤(v + β₂⁻¹ y) + Δ z)`. -/
noncomputable def zRegTermB {n : ℕ} [NeZero n] (β₂ : ℝ)
    (v : PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℂ (Fin (n * n))))
    (z : EuclideanSpace ℂ (Fin (n * n)))
    (y : PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℂ (Fin (n * n)))) :
    EuclideanSpace ℂ (Fin (n * n)) :=
  -(β₂ • (grad2DTranspose n (v + β₂⁻¹ • y) + laplacian2D n z))

/-- Definitional unfolding of `zRegTermB`. -/
theorem zRegTermB_def {n : ℕ} [NeZero n] (β₂ : ℝ)
    (v : PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℂ (Fin (n * n))))
    (z : EuclideanSpace ℂ (Fin (n * n)))
    (y : PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℂ (Fin (n * n)))) :
    zRegTermB β₂ v z y = -(β₂ • (grad2DTranspose n (v + β₂⁻¹ • y) + laplacian2D n z)) := rfl

/-- Outside `scanIndicesAtPixel S i`, the `i`-th entry of `zScanTermA` vanishes. -/
theorem zScanTermA_apply_eq_zero_of_notMem {N m n : ℕ} [NeZero m]
    (S : Fin N → Matrix (Fin (m * m)) (Fin (n * n)) ℝ) (β₁ : ℝ)
    (u : PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℂ (Fin (m * m))))
    (ω : EuclideanSpace ℂ (Fin (m * m))) (z : EuclideanSpace ℂ (Fin (n * n)))
    (Λ : PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℂ (Fin (m * m))))
    {i : Fin (n * n)} {j : Fin N} (hj : j ∉ scanIndicesAtPixel S i) :
    zScanTermA (S j) β₁ (u j) ω z (Λ j) i = 0 := by
  have hker : ∀ p : Fin (m * m), S j p i = 0 := by
    intro p
    by_contra hp
    exact hj ((mem_scanIndicesAtPixel_iff S i j).mpr ⟨p, hp⟩)
  rw [zScanTermA_def, PiLp.neg_apply, PiLp.smul_apply,
    probeMaskAdjMul_apply_eq_zero_of_ker (S j) hker]
  simp

/-- Pixelwise decomposition `(∇_z ℒ)_i = (∑_{j ∈ N_i} (A_j^t)_i) + (B^t)_i`. -/
theorem gradZAugLagrangian_apply_eq_sum_scanIndices (m n N : ℕ) [NeZero m] [NeZero n]
    (S : Fin N → Matrix (Fin (m * m)) (Fin (n * n)) ℝ) (β₁ β₂ : ℝ)
    (u : PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℂ (Fin (m * m))))
    (ω : EuclideanSpace ℂ (Fin (m * m)))
    (v : PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℂ (Fin (n * n))))
    (z : EuclideanSpace ℂ (Fin (n * n)))
    (Λ : PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℂ (Fin (m * m))))
    (y : PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℂ (Fin (n * n))))
    (i : Fin (n * n)) :
    gradZAugLagrangian m n N S β₁ β₂ u ω v z Λ y i =
      (∑ j ∈ scanIndicesAtPixel S i, zScanTermA (S j) β₁ (u j) ω z (Λ j) i) +
        zRegTermB β₂ v z y i := by
  have hfull : gradZAugLagrangian m n N S β₁ β₂ u ω v z Λ y =
      (∑ j : Fin N, zScanTermA (S j) β₁ (u j) ω z (Λ j)) + zRegTermB β₂ v z y := by
    rw [gradZAugLagrangian_def, zRegTermB_def, ← sub_eq_add_neg, ← Finset.sum_neg_distrib]
    rfl
  rw [hfull, PiLp.add_apply]
  congr 1
  have hsum_apply : (∑ j : Fin N, zScanTermA (S j) β₁ (u j) ω z (Λ j)) i =
      ∑ j : Fin N, zScanTermA (S j) β₁ (u j) ω z (Λ j) i := by
    rw [WithLp.ofLp_sum, Finset.sum_apply]
  rw [hsum_apply]
  symm
  exact Finset.sum_subset (Finset.subset_univ _) fun _ _ hj ↦
    zScanTermA_apply_eq_zero_of_notMem S β₁ u ω z Λ hj

/-- Under `FullScanCoverage S`, `(∇_z ℒ)_i` equals the sum over `N_i` of
`(A_j^t)_i + |N_i|⁻¹ • (B^t)_i`. -/
theorem gradZAugLagrangian_apply_eq_avg_scanIndices (m n N : ℕ) [NeZero m] [NeZero n]
    {S : Fin N → Matrix (Fin (m * m)) (Fin (n * n)) ℝ} (hcov : FullScanCoverage S) (β₁ β₂ : ℝ)
    (u : PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℂ (Fin (m * m))))
    (ω : EuclideanSpace ℂ (Fin (m * m)))
    (v : PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℂ (Fin (n * n))))
    (z : EuclideanSpace ℂ (Fin (n * n)))
    (Λ : PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℂ (Fin (m * m))))
    (y : PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℂ (Fin (n * n)))) (i : Fin (n * n)) :
    gradZAugLagrangian m n N S β₁ β₂ u ω v z Λ y i =
      ∑ j ∈ scanIndicesAtPixel S i,
        (zScanTermA (S j) β₁ (u j) ω z (Λ j) i +
          (((scanIndicesAtPixel S i).card : ℝ)⁻¹ : ℂ) * zRegTermB β₂ v z y i) := by
  rw [gradZAugLagrangian_apply_eq_sum_scanIndices, Finset.sum_add_distrib, Finset.sum_const,
    nsmul_eq_mul]
  have hne : ((scanIndicesAtPixel S i).card : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (nonempty_scanIndicesAtPixel_of_fullScanCoverage hcov i).card_pos.ne'
  congr 1; push_cast; rw [← mul_assoc, mul_inv_cancel₀ hne, one_mul]

/-- Pixelwise mini-batch SGD estimator `∇̃_z^{SGD} ℒ` for the `z`-subproblem. -/
noncomputable def zSGDEstimator (m n N : ℕ) [NeZero m] [NeZero n]
    (S : Fin N → Matrix (Fin (m * m)) (Fin (n * n)) ℝ) (β₁ β₂ : ℝ) (B : Finset (Fin N))
    (u : PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℂ (Fin (m * m))))
    (ω : EuclideanSpace ℂ (Fin (m * m)))
    (v : PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℂ (Fin (n * n))))
    (z : EuclideanSpace ℂ (Fin (n * n)))
    (Λ : PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℂ (Fin (m * m))))
    (y : PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℂ (Fin (n * n)))) :
    EuclideanSpace ℂ (Fin (n * n)) :=
  WithLp.toLp 2 fun i : Fin (n * n) ↦
    let nit := batchScanIndicesAtPixel S B i
    let Ni := scanIndicesAtPixel S i
    if nit.card = 0 then 0
    else (((nit.card : ℝ)⁻¹ : ℂ) *
      ∑ j ∈ nit, (zScanTermA (S j) β₁ (u j) ω z (Λ j) i +
        (((Ni.card : ℝ)⁻¹ : ℂ) * zRegTermB β₂ v z y i)))

/-- Coordinate evaluation of `zSGDEstimator`. -/
@[simp, grind =]
theorem zSGDEstimator_apply (m n N : ℕ) [NeZero m] [NeZero n]
    (S : Fin N → Matrix (Fin (m * m)) (Fin (n * n)) ℝ) (β₁ β₂ : ℝ) (B : Finset (Fin N))
    (u : PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℂ (Fin (m * m))))
    (ω : EuclideanSpace ℂ (Fin (m * m)))
    (v : PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℂ (Fin (n * n))))
    (z : EuclideanSpace ℂ (Fin (n * n)))
    (Λ : PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℂ (Fin (m * m))))
    (y : PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℂ (Fin (n * n)))) (i : Fin (n * n)) :
    zSGDEstimator m n N S β₁ β₂ B u ω v z Λ y i =
      if (batchScanIndicesAtPixel S B i).card = 0 then 0
      else ((((batchScanIndicesAtPixel S B i).card : ℝ)⁻¹ : ℂ) *
        ∑ j ∈ batchScanIndicesAtPixel S B i,
          (zScanTermA (S j) β₁ (u j) ω z (Λ j) i +
            ((((scanIndicesAtPixel S i).card : ℝ)⁻¹ : ℂ) * zRegTermB β₂ v z y i))) := rfl

private lemma integral_uniformBatchMeasure_mem_inter_div {N b : ℕ} (A : Finset (Fin N))
    {j₁ j₂ : Fin N} (hj₁ : j₁ ∈ A) (hj₂ : j₂ ∈ A) :
    ∫ B, (if (B ∩ A).card = 0 then (0 : ℝ)
        else if j₁ ∈ B ∩ A then ((B ∩ A).card : ℝ)⁻¹ else 0) ∂uniformBatchMeasure N b =
      ∫ B, (if (B ∩ A).card = 0 then (0 : ℝ)
        else if j₂ ∈ B ∩ A then ((B ∩ A).card : ℝ)⁻¹ else 0) ∂uniformBatchMeasure N b := by
  let σ : Equiv.Perm (Fin N) := Equiv.swap j₁ j₂
  have hσ_self : ∀ x : Fin N, σ (σ x) = x := Equiv.swap_apply_self j₁ j₂
  let φ : Finset (Fin N) ≃ Finset (Fin N) :=
    { toFun := fun B ↦ B.map σ.toEmbedding
      invFun := fun B ↦ B.map σ.toEmbedding
      left_inv := fun B ↦ by
        ext x; simp only [Finset.mem_map, Equiv.coe_toEmbedding]
        exact ⟨fun ⟨y, ⟨z, hz, hzy⟩, hyx⟩ ↦ by rwa [← hyx, ← hzy, hσ_self],
          fun hx ↦ ⟨σ x, ⟨x, hx, rfl⟩, hσ_self x⟩⟩
      right_inv := fun B ↦ by
        ext x; simp only [Finset.mem_map, Equiv.coe_toEmbedding]
        exact ⟨fun ⟨y, ⟨z, hz, hzy⟩, hyx⟩ ↦ by rwa [← hyx, ← hzy, hσ_self],
          fun hx ↦ ⟨σ x, ⟨x, hx, rfl⟩, hσ_self x⟩⟩ }
  have hmap : Measure.map φ (uniformBatchMeasure N b) = uniformBatchMeasure N b := by
    refine Measure.ext_of_singleton fun B ↦ ?_
    rw [Measure.map_apply (Measurable.of_discrete) (MeasurableSet.of_discrete),
      show φ ⁻¹' {B} = {φ.symm B} by ext C; simp [Equiv.eq_symm_apply],
      uniformBatchMeasure_apply_singleton, uniformBatchMeasure_apply_singleton]
    have hcard : (φ.symm B).card = B.card := Finset.card_map _
    rw [hcard]
  have hA_fix : ∀ B : Finset (Fin N), (φ B ∩ A).card = (B ∩ A).card := fun B ↦ by
    have himg : φ B ∩ A = (B ∩ A).map σ.toEmbedding := by
      ext x
      simp only [φ, Equiv.coe_fn_mk, Finset.mem_inter, Finset.mem_map]
      constructor
      · rintro ⟨⟨y, hyB, rfl⟩, hxA⟩
        refine ⟨y, ⟨hyB, ?_⟩, rfl⟩
        dsimp only [σ, Equiv.coe_toEmbedding] at hxA
        by_cases h1 : y = j₁
        · subst h1; exact hj₁
        · by_cases h2 : y = j₂
          · subst h2; exact hj₂
          · rwa [Equiv.swap_apply_of_ne_of_ne h1 h2] at hxA
      · rintro ⟨y, ⟨hyB, hyA⟩, rfl⟩
        refine ⟨⟨y, hyB, rfl⟩, ?_⟩
        dsimp only [σ, Equiv.coe_toEmbedding]
        by_cases h1 : y = j₁
        · subst h1; simpa using hj₂
        · by_cases h2 : y = j₂
          · subst h2; simpa using hj₁
          · rwa [Equiv.swap_apply_of_ne_of_ne h1 h2]
    rw [himg, Finset.card_map]
  have hmem : ∀ B : Finset (Fin N), j₂ ∈ φ B ∩ A ↔ j₁ ∈ B ∩ A := fun B ↦ by
    simp only [φ, Equiv.coe_fn_mk, Finset.mem_map, Finset.mem_inter, hj₂, hj₁, and_true]
    constructor
    · rintro ⟨y, hyB, hy⟩
      dsimp only [σ, Equiv.coe_toEmbedding] at hy
      have hy1 : y = j₁ := by
        have h := congrArg (Equiv.swap j₁ j₂) hy
        simpa using h
      rwa [← hy1]
    · exact fun h1 ↦ ⟨j₁, h1, by simp [σ]⟩
  let g₂ : Finset (Fin N) → ℝ := fun B ↦
    if (B ∩ A).card = 0 then 0 else if j₂ ∈ B ∩ A then ((B ∩ A).card : ℝ)⁻¹ else 0
  have hcomp : (fun B ↦ g₂ (φ B)) = fun B ↦
      if (B ∩ A).card = 0 then (0 : ℝ) else if j₁ ∈ B ∩ A then ((B ∩ A).card : ℝ)⁻¹ else 0 := by
    ext B; dsimp only [g₂]; simp only [hA_fix B, hmem B]
  calc ∫ B, (if (B ∩ A).card = 0 then (0 : ℝ)
          else if j₁ ∈ B ∩ A then ((B ∩ A).card : ℝ)⁻¹ else 0) ∂uniformBatchMeasure N b
      = ∫ B, g₂ (φ B) ∂uniformBatchMeasure N b := by rw [hcomp]
    _ = ∫ B, g₂ B ∂Measure.map φ (uniformBatchMeasure N b) :=
        (integral_map (Measurable.of_discrete).aemeasurable
          (StronglyMeasurable.of_discrete).aestronglyMeasurable).symm
    _ = ∫ B, g₂ B ∂uniformBatchMeasure N b := by rw [hmap]

private lemma sum_integral_mem_inter_div {N b : ℕ} (A : Finset (Fin N)) :
    ∑ j ∈ A, (∫ B, (if (B ∩ A).card = 0 then (0 : ℝ)
        else if j ∈ B ∩ A then ((B ∩ A).card : ℝ)⁻¹ else 0) ∂uniformBatchMeasure N b) =
      (uniformBatchMeasure N b).real {B : Finset (Fin N) | (B ∩ A).Nonempty} := by
  rw [← integral_finsetSum A (fun _ _ ↦ Integrable.of_finite)]
  have hpt : ∀ B : Finset (Fin N),
      (∑ j ∈ A, (if (B ∩ A).card = 0 then (0 : ℝ)
        else if j ∈ B ∩ A then ((B ∩ A).card : ℝ)⁻¹ else 0)) =
      ({B' : Finset (Fin N) | (B' ∩ A).Nonempty}.indicator (fun _ ↦ (1 : ℝ)) B) := fun B ↦ by
    by_cases h0 : (B ∩ A).card = 0
    · have hne : B ∉ {B' : Finset (Fin N) | (B' ∩ A).Nonempty} := by
        change ¬ (B ∩ A).Nonempty
        rw [Finset.card_eq_zero.mp h0]
        exact Finset.not_nonempty_empty
      rw [Set.indicator_of_notMem hne]
      simp [h0]
    · have hne : B ∈ {B' : Finset (Fin N) | (B' ∩ A).Nonempty} :=
        Finset.card_pos.mp (Nat.pos_of_ne_zero h0)
      rw [Set.indicator_of_mem hne]
      simp only [h0, ↓reduceIte]
      rw [← Finset.sum_filter]
      have hfilt : A.filter (fun j ↦ j ∈ B ∩ A) = B ∩ A := by
        ext j; simp only [Finset.mem_filter, Finset.mem_inter]; tauto
      rw [hfilt, Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr h0)]
  simp_rw [hpt]
  rw [integral_indicator_const (1 : ℝ) (MeasurableSet.of_discrete), smul_eq_mul, mul_one]

/-- Exact pixelwise expectation of `zSGDEstimator` under `uniformBatchMeasure N b` for
`FullScanCoverage S`:
`∫ B, (zSGDEstimator ... B) i = ((ℙ.real(n_i^t ≠ ∅) / |N_i|) : ℂ) * (∇_z ℒ)_i`. -/
theorem integral_zSGDEstimator_apply (m n N : ℕ) [NeZero m] [NeZero n]
    {S : Fin N → Matrix (Fin (m * m)) (Fin (n * n)) ℝ} (hcov : FullScanCoverage S)
    (β₁ β₂ : ℝ) (b : ℕ)
    (u : PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℂ (Fin (m * m))))
    (ω : EuclideanSpace ℂ (Fin (m * m)))
    (v : PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℂ (Fin (n * n))))
    (z : EuclideanSpace ℂ (Fin (n * n)))
    (Λ : PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℂ (Fin (m * m))))
    (y : PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℂ (Fin (n * n))))
    (i : Fin (n * n)) :
    ∫ B, zSGDEstimator m n N S β₁ β₂ B u ω v z Λ y i ∂uniformBatchMeasure N b =
      ((((uniformBatchMeasure N b).real
          {B : Finset (Fin N) | (batchScanIndicesAtPixel S B i).Nonempty}) /
        ((scanIndicesAtPixel S i).card : ℝ) : ℝ) : ℂ) *
        gradZAugLagrangian m n N S β₁ β₂ u ω v z Λ y i := by
  let Ni := scanIndicesAtPixel S i
  have hNi_ne : Ni.Nonempty := nonempty_scanIndicesAtPixel_of_fullScanCoverage hcov i
  obtain ⟨j₀, hj₀⟩ := hNi_ne
  let c : Fin N → ℂ := fun j ↦
    zScanTermA (S j) β₁ (u j) ω z (Λ j) i + (((Ni.card : ℝ)⁻¹ : ℂ) * zRegTermB β₂ v z y i)
  let w : Fin N → Finset (Fin N) → ℝ := fun j B ↦
    if (B ∩ Ni).card = 0 then 0 else if j ∈ B ∩ Ni then ((B ∩ Ni).card : ℝ)⁻¹ else 0
  have hexpand : ∀ B : Finset (Fin N),
      zSGDEstimator m n N S β₁ β₂ B u ω v z Λ y i =
        ∑ j ∈ Ni, ((w j B : ℝ) : ℂ) * c j := fun B ↦ by
    rw [zSGDEstimator_apply, batchScanIndicesAtPixel_def]
    change (if (B ∩ Ni).card = 0 then 0
        else ((((B ∩ Ni).card : ℝ)⁻¹ : ℂ) * ∑ j ∈ B ∩ Ni, c j)) =
      ∑ j ∈ Ni, ((w j B : ℝ) : ℂ) * c j
    by_cases h0 : (B ∩ Ni).card = 0
    · have hw0 : ∀ j, w j B = 0 := fun j ↦ by simp [w, h0]
      simp [h0, hw0]
    · simp only [h0, ↓reduceIte, Finset.mul_sum]
      have hsub : B ∩ Ni ⊆ Ni := Finset.inter_subset_right
      rw [← Finset.sum_subset hsub (fun j _ hjnot ↦ by
        have hwj : w j B = 0 := by dsimp only [w]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h h0,
          ite_eq_right_iff.mpr fun h ↦ absurd h hjnot]
        rw [hwj, Complex.ofReal_zero, zero_mul])]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hwj : w j B = ((B ∩ Ni).card : ℝ)⁻¹ := by
        dsimp only [w]
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h h0, ite_eq_left_iff.mpr fun h ↦ absurd hj h]
      rw [hwj, Complex.ofReal_inv]
  simp_rw [hexpand]
  rw [integral_finsetSum Ni (fun _ _ ↦ Integrable.of_finite)]
  have hterm : ∀ j ∈ Ni,
      ∫ B, ((w j B : ℝ) : ℂ) * c j ∂uniformBatchMeasure N b =
        (((∫ B, w j₀ B ∂uniformBatchMeasure N b : ℝ) : ℂ) * c j) := fun j hj ↦ by
    have hsmul : (fun B ↦ ((w j B : ℝ) : ℂ) * c j) = fun B ↦ (w j B) • c j := by
      ext B; simp [Complex.real_smul]
    rw [hsmul, integral_smul_const, Complex.real_smul]
    congr 2
    exact integral_uniformBatchMeasure_mem_inter_div Ni hj hj₀
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  have hsum_w : (Ni.card : ℝ) * (∫ B, w j₀ B ∂uniformBatchMeasure N b) =
      (uniformBatchMeasure N b).real {B : Finset (Fin N) | (B ∩ Ni).Nonempty} := by
    have h1 := sum_integral_mem_inter_div (b := b) Ni
    have hconst : ∀ j ∈ Ni,
        ∫ B, w j B ∂uniformBatchMeasure N b = ∫ B, w j₀ B ∂uniformBatchMeasure N b :=
      fun j hj ↦ integral_uniformBatchMeasure_mem_inter_div Ni hj hj₀
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul] at h1
    exact h1
  have hNi_pos : 0 < Ni.card := Finset.card_pos.mpr ⟨j₀, hj₀⟩
  have hdiv_w : ∫ B, w j₀ B ∂uniformBatchMeasure N b =
      ((uniformBatchMeasure N b).real {B : Finset (Fin N) | (B ∩ Ni).Nonempty}) /
        (Ni.card : ℝ) := by
    rw [eq_div_iff (Nat.cast_ne_zero.mpr hNi_pos.ne'), mul_comm]
    exact hsum_w
  rw [hdiv_w]
  have hset_eq : {B : Finset (Fin N) | (batchScanIndicesAtPixel S B i).Nonempty} =
      {B : Finset (Fin N) | (B ∩ Ni).Nonempty} := rfl
  rw [hset_eq, gradZAugLagrangian_apply_eq_avg_scanIndices m n N hcov β₁ β₂ u ω v z Λ y i]

/-- Spatially varying PIE illumination factor
`Ψ_{i,j} = 1 / ((1 - γ_z) (∑_p |ω_p S_{j,p,i}|)² + γ_z ‖ω‖_∞²)` for the `z`-subproblem. -/
noncomputable def zIllumFactor {m n : ℕ}
    (S : Matrix (Fin (m * m)) (Fin (n * n)) ℝ) (γz : ℝ)
    (ω : EuclideanSpace ℂ (Fin (m * m))) (i : Fin (n * n)) : ℝ :=
  ((1 - γz) * (∑ p : Fin (m * m), ‖(S p i : ℂ) * ω p‖) ^ 2 + γz * (linfNorm ω) ^ 2)⁻¹

/-- Definitional unfolding of `zIllumFactor`. -/
theorem zIllumFactor_def {m n : ℕ}
    (S : Matrix (Fin (m * m)) (Fin (n * n)) ℝ) (γz : ℝ)
    (ω : EuclideanSpace ℂ (Fin (m * m))) (i : Fin (n * n)) :
    zIllumFactor S γz ω i =
      ((1 - γz) * (∑ p : Fin (m * m), ‖(S p i : ℂ) * ω p‖) ^ 2 + γz * (linfNorm ω) ^ 2)⁻¹ := rfl

/-- Strict positivity of the `zIllumFactor` denominator whenever `0 < γ_z ≤ 1` and `ω ≠ 0`. -/
theorem zIllumFactor_denom_pos {m n : ℕ}
    (S : Matrix (Fin (m * m)) (Fin (n * n)) ℝ) {γz : ℝ} (hγ0 : 0 < γz) (hγ1 : γz ≤ 1)
    {ω : EuclideanSpace ℂ (Fin (m * m))} (hω : ω ≠ 0) (i : Fin (n * n)) :
    0 < (1 - γz) * (∑ p : Fin (m * m), ‖(S p i : ℂ) * ω p‖) ^ 2 + γz * (linfNorm ω) ^ 2 := by
  have hlinf_pos : 0 < linfNorm ω := by
    by_contra hle
    have h0 : linfNorm ω = 0 := le_antisymm (not_lt.mp hle) (linfNorm_nonneg _)
    have hall := (linfNorm_le_iff ω le_rfl).mp h0.le
    exact hω (by ext p; exact norm_le_zero_iff.mp (hall p))
  have h1 : 0 ≤ (1 - γz) * (∑ p : Fin (m * m), ‖(S p i : ℂ) * ω p‖) ^ 2 :=
    mul_nonneg (sub_nonneg.mpr hγ1) (sq_nonneg _)
  have h2 : 0 < γz * (linfNorm ω) ^ 2 := mul_pos hγ0 (sq_pos_of_pos hlinf_pos)
  linarith

/-- PIE-preconditioned pixelwise mini-batch estimator `∇̃_z^{PIE} ℒ` for the `z`-subproblem. -/
noncomputable def zPIEEstimator (m n N : ℕ) [NeZero m] [NeZero n]
    (S : Fin N → Matrix (Fin (m * m)) (Fin (n * n)) ℝ) (β₁ β₂ γz : ℝ) (B : Finset (Fin N))
    (u : PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℂ (Fin (m * m))))
    (ω : EuclideanSpace ℂ (Fin (m * m)))
    (v : PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℂ (Fin (n * n))))
    (z : EuclideanSpace ℂ (Fin (n * n)))
    (Λ : PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℂ (Fin (m * m))))
    (y : PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℂ (Fin (n * n)))) :
    EuclideanSpace ℂ (Fin (n * n)) :=
  WithLp.toLp 2 fun i : Fin (n * n) ↦
    let nit := batchScanIndicesAtPixel S B i
    let Ni := scanIndicesAtPixel S i
    if nit.card = 0 then 0
    else (((nit.card : ℝ)⁻¹ : ℂ) *
      ∑ j ∈ nit, ((zIllumFactor (S j) γz ω i : ℂ) *
        (zScanTermA (S j) β₁ (u j) ω z (Λ j) i +
          (((Ni.card : ℝ)⁻¹ : ℂ) * zRegTermB β₂ v z y i))))

/-- Coordinate evaluation of `zPIEEstimator`. -/
@[simp, grind =]
theorem zPIEEstimator_apply (m n N : ℕ) [NeZero m] [NeZero n]
    (S : Fin N → Matrix (Fin (m * m)) (Fin (n * n)) ℝ) (β₁ β₂ γz : ℝ) (B : Finset (Fin N))
    (u : PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℂ (Fin (m * m))))
    (ω : EuclideanSpace ℂ (Fin (m * m)))
    (v : PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℂ (Fin (n * n))))
    (z : EuclideanSpace ℂ (Fin (n * n)))
    (Λ : PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℂ (Fin (m * m))))
    (y : PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℂ (Fin (n * n)))) (i : Fin (n * n)) :
    zPIEEstimator m n N S β₁ β₂ γz B u ω v z Λ y i =
      if (batchScanIndicesAtPixel S B i).card = 0 then 0
      else ((((batchScanIndicesAtPixel S B i).card : ℝ)⁻¹ : ℂ) *
        ∑ j ∈ batchScanIndicesAtPixel S B i,
          ((zIllumFactor (S j) γz ω i : ℂ) *
            (zScanTermA (S j) β₁ (u j) ω z (Λ j) i +
              ((((scanIndicesAtPixel S i).card : ℝ)⁻¹ : ℂ) * zRegTermB β₂ v z y i)))) := rfl

end MaskAndEstimators

end Papers.arxiv_2301_02386
