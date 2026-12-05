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

public import Papers.arxiv_2301_02386.Algorithm

/-!
# Intermediate Sub-σ-Algebras and Stochastic Gradient Assumptions

Sub-σ-algebras for intermediate stochastic ADMM updates, unbiasedness and expected smoothness
assumptions on stochastic gradient estimators, continuity/measurability of the augmented
Lagrangian and its gradients on `ADMMPoint`, and exact conditional unbiasedness of the rescaled
mini-batch SGD estimator (`arXiv:2301.02386v1`, `main.tex`,
Section 3):

1. **Intermediate sub-σ-algebras**: `omegaStepSigma` (`σ(ℱ_t, u^{t+1})`) and `zStepSigma`
   (`σ(ℱ_t, u^{t+1}, ω^{t+1}, v^{t+1})`), monotonicity inclusions into `batchFiltration (t + 1)`
   and `mΩ`, and measurability of intermediate iterates and estimators.
2. **Stochastic gradient assumption (`StochasticGradAssumption`)**: conditional unbiasedness and
   expected smoothness along `admmRun`.
3. **Regularity and unbiasedness**: `continuous_gradOmegaAugLagrangian_admmPoint`,
   `continuous_gradZAugLagrangian_admmPoint`, `measurable_augLagrangian_admmPoint`,
   `augLagrangian_omega_eq_of_blind_false`, and `condExp_batchFiltration_nsmul_omegaSGDEstimator`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2301.02386v1`):
- Stochastic gradient `Assumption \ref{assume:gradient_bound}` (`lines 529–543`):
  `omegaStepSigma`, `zStepSigma`, `StochasticGradAssumption`,
  `condExp_batchFiltration_nsmul_omegaSGDEstimator`.
- Non-blind fixed-probe invariance (`lines 488–493`): `augLagrangian_omega_eq_of_blind_false`.
-/

public section

open Filter Set Matrix MeasureTheory ProbabilityTheory
open scoped BigOperators InnerProductSpace Real Topology ENNReal NNReal

namespace Papers.arxiv_2301_02386

section Assumptions

private lemma secondCountable_complex : SecondCountableTopology ℂ :=
  Complex.equivRealProdCLM.toHomeomorph.secondCountableTopology

/-- Intermediate sub-σ-algebra `σ(ℱ_t, u^{t+1})` conditioning the `ω`-subproblem estimator at
iteration `t`. -/
@[instance_reducible]
noncomputable def omegaStepSigma {Ω₀ : Type*} [mΩ : MeasurableSpace Ω₀]
    (m n N : ℕ) [NeZero m] [NeZero n] (blind : Bool) (c₀ : ℂ) (metric : FidelityMetric)
    (S : Fin N → Matrix (Fin (m * m)) (Fin (n * n)) ℝ)
    (d : Fin N → Fin (m * m) → ℝ) (lam α β₁ β₂ : ℝ) (δω δz : ℕ → ℝ)
    (gOmega : ℕ → OmegaEstimator m n N) (gZ : ℕ → ZEstimator m n N)
    (batch : ℕ → Ω₀ → Finset (Fin N)) (hbatch : ∀ t, Measurable (batch t))
    (pt₀ : ADMMPoint m n N) (t : ℕ) : MeasurableSpace Ω₀ :=
  (batchFiltration batch hbatch t ⊔
    MeasurableSpace.comap
      (fun ω₀ ↦ (admmRun m n N blind c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀
        (t + 1) ω₀).u) inferInstance) ⊓ mΩ

/-- `omegaStepSigma` is a sub-σ-algebra of the ambient measurable space `mΩ`. -/
theorem omegaStepSigma_le {Ω₀ : Type*} [mΩ : MeasurableSpace Ω₀]
    (m n N : ℕ) [NeZero m] [NeZero n] (blind : Bool) (c₀ : ℂ) (metric : FidelityMetric)
    (S : Fin N → Matrix (Fin (m * m)) (Fin (n * n)) ℝ)
    (d : Fin N → Fin (m * m) → ℝ) (lam α β₁ β₂ : ℝ) (δω δz : ℕ → ℝ)
    (gOmega : ℕ → OmegaEstimator m n N) (gZ : ℕ → ZEstimator m n N)
    (batch : ℕ → Ω₀ → Finset (Fin N)) (hbatch : ∀ t, Measurable (batch t))
    (pt₀ : ADMMPoint m n N) (t : ℕ) :
    omegaStepSigma m n N blind c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch hbatch pt₀ t ≤
      mΩ := inf_le_right

/-- `batchFiltration batch hbatch t` is contained in `omegaStepSigma`. -/
theorem batchFiltration_le_omegaStepSigma {Ω₀ : Type*} [mΩ : MeasurableSpace Ω₀]
    (m n N : ℕ) [NeZero m] [NeZero n] (blind : Bool) (c₀ : ℂ) (metric : FidelityMetric)
    (S : Fin N → Matrix (Fin (m * m)) (Fin (n * n)) ℝ)
    (d : Fin N → Fin (m * m) → ℝ) (lam α β₁ β₂ : ℝ) (δω δz : ℕ → ℝ)
    (gOmega : ℕ → OmegaEstimator m n N) (gZ : ℕ → ZEstimator m n N)
    (batch : ℕ → Ω₀ → Finset (Fin N)) (hbatch : ∀ t, Measurable (batch t))
    (pt₀ : ADMMPoint m n N) (t : ℕ) :
    batchFiltration batch hbatch t ≤
      omegaStepSigma m n N blind c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch hbatch pt₀ t :=
  le_inf le_sup_left ((batchFiltration batch hbatch).le t)

/-- Intermediate sub-σ-algebra `σ(ℱ_t, u^{t+1}, ω^{t+1}, v^{t+1})` conditioning the `z`-subproblem
estimator at iteration `t`. -/
@[instance_reducible]
noncomputable def zStepSigma {Ω₀ : Type*} [mΩ : MeasurableSpace Ω₀]
    (m n N : ℕ) [NeZero m] [NeZero n] (blind : Bool) (c₀ : ℂ) (metric : FidelityMetric)
    (S : Fin N → Matrix (Fin (m * m)) (Fin (n * n)) ℝ)
    (d : Fin N → Fin (m * m) → ℝ) (lam α β₁ β₂ : ℝ) (δω δz : ℕ → ℝ)
    (gOmega : ℕ → OmegaEstimator m n N) (gZ : ℕ → ZEstimator m n N)
    (batch : ℕ → Ω₀ → Finset (Fin N)) (hbatch : ∀ t, Measurable (batch t))
    (pt₀ : ADMMPoint m n N) (t : ℕ) : MeasurableSpace Ω₀ :=
  (batchFiltration batch hbatch t ⊔
    MeasurableSpace.comap
      (fun ω₀ ↦ (admmRun m n N blind c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀
        (t + 1) ω₀).u) inferInstance ⊔
    MeasurableSpace.comap
      (fun ω₀ ↦ (admmRun m n N blind c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀
        (t + 1) ω₀).ω) inferInstance ⊔
    MeasurableSpace.comap
      (fun ω₀ ↦ (admmRun m n N blind c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀
        (t + 1) ω₀).v) inferInstance) ⊓ mΩ

/-- `zStepSigma` is a sub-σ-algebra of the ambient measurable space `mΩ`. -/
theorem zStepSigma_le {Ω₀ : Type*} [mΩ : MeasurableSpace Ω₀]
    (m n N : ℕ) [NeZero m] [NeZero n] (blind : Bool) (c₀ : ℂ) (metric : FidelityMetric)
    (S : Fin N → Matrix (Fin (m * m)) (Fin (n * n)) ℝ)
    (d : Fin N → Fin (m * m) → ℝ) (lam α β₁ β₂ : ℝ) (δω δz : ℕ → ℝ)
    (gOmega : ℕ → OmegaEstimator m n N) (gZ : ℕ → ZEstimator m n N)
    (batch : ℕ → Ω₀ → Finset (Fin N)) (hbatch : ∀ t, Measurable (batch t))
    (pt₀ : ADMMPoint m n N) (t : ℕ) :
    zStepSigma m n N blind c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch hbatch pt₀ t ≤ mΩ :=
  inf_le_right

/-- `omegaStepSigma` is contained in `zStepSigma`. -/
theorem omegaStepSigma_le_zStepSigma {Ω₀ : Type*} [mΩ : MeasurableSpace Ω₀]
    (m n N : ℕ) [NeZero m] [NeZero n] (blind : Bool) (c₀ : ℂ) (metric : FidelityMetric)
    (S : Fin N → Matrix (Fin (m * m)) (Fin (n * n)) ℝ)
    (d : Fin N → Fin (m * m) → ℝ) (lam α β₁ β₂ : ℝ) (δω δz : ℕ → ℝ)
    (gOmega : ℕ → OmegaEstimator m n N) (gZ : ℕ → ZEstimator m n N)
    (batch : ℕ → Ω₀ → Finset (Fin N)) (hbatch : ∀ t, Measurable (batch t))
    (pt₀ : ADMMPoint m n N) (t : ℕ) :
    omegaStepSigma m n N blind c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch hbatch pt₀ t ≤
      zStepSigma m n N blind c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch hbatch pt₀ t :=
  inf_le_inf_right _ (sup_le
    (le_sup_of_le_left (le_sup_of_le_left le_sup_left))
    (le_sup_of_le_left (le_sup_of_le_left le_sup_right)))

/-- `batchFiltration batch hbatch t` is contained in `zStepSigma`. -/
theorem batchFiltration_le_zStepSigma {Ω₀ : Type*} [mΩ : MeasurableSpace Ω₀]
    (m n N : ℕ) [NeZero m] [NeZero n] (blind : Bool) (c₀ : ℂ) (metric : FidelityMetric)
    (S : Fin N → Matrix (Fin (m * m)) (Fin (n * n)) ℝ)
    (d : Fin N → Fin (m * m) → ℝ) (lam α β₁ β₂ : ℝ) (δω δz : ℕ → ℝ)
    (gOmega : ℕ → OmegaEstimator m n N) (gZ : ℕ → ZEstimator m n N)
    (batch : ℕ → Ω₀ → Finset (Fin N)) (hbatch : ∀ t, Measurable (batch t))
    (pt₀ : ADMMPoint m n N) (t : ℕ) :
    batchFiltration batch hbatch t ≤
      zStepSigma m n N blind c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch hbatch pt₀ t :=
  (batchFiltration_le_omegaStepSigma m n N blind c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch
    hbatch pt₀ t).trans (omegaStepSigma_le_zStepSigma m n N blind c₀ metric S d lam α β₁ β₂ δω δz
      gOmega gZ batch hbatch pt₀ t)

/-- `zStepSigma` at iteration `t` is contained in `batchFiltration batch hbatch (t + 1)`. -/
theorem zStepSigma_le_batchFiltration_succ {Ω₀ : Type*} [MeasurableSpace Ω₀]
    (m n N : ℕ) [NeZero m] [NeZero n] (blind : Bool) (c₀ : ℂ) (metric : FidelityMetric)
    (S : Fin N → Matrix (Fin (m * m)) (Fin (n * n)) ℝ)
    (d : Fin N → Fin (m * m) → ℝ) (lam α β₁ β₂ : ℝ) (δω δz : ℕ → ℝ)
    {gOmega : ℕ → OmegaEstimator m n N} {gZ : ℕ → ZEstimator m n N}
    (hgOmega : ∀ t B,
      Measurable (fun pt : ADMMPoint m n N ↦ gOmega t B pt.u pt.ω pt.v pt.z pt.Λ pt.y))
    (hgZ : ∀ t B,
      Measurable (fun pt : ADMMPoint m n N ↦ gZ t B pt.u pt.ω pt.v pt.z pt.Λ pt.y))
    (batch : ℕ → Ω₀ → Finset (Fin N)) (hbatch : ∀ t, Measurable (batch t))
    (pt₀ : ADMMPoint m n N) (t : ℕ) :
    zStepSigma m n N blind c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch hbatch pt₀ t ≤
      batchFiltration batch hbatch (t + 1) := by
  have hrun := measurable_admmRun_batchFiltration m n N blind c₀ metric S d lam α β₁ β₂ δω δz
    hgOmega hgZ batch hbatch pt₀ (t + 1)
  have hu := (measurable_admmPoint_u.comp hrun).comap_le
  have hω := (measurable_admmPoint_ω.comp hrun).comap_le
  have hv := (measurable_admmPoint_v.comp hrun).comap_le
  have hF := (batchFiltration batch hbatch).mono (Nat.le_succ t)
  exact inf_le_left.trans (sup_le (sup_le (sup_le hF hu) hω) hv)

/-- `omegaStepSigma` at iteration `t` is contained in `batchFiltration batch hbatch (t + 1)`. -/
theorem omegaStepSigma_le_batchFiltration_succ {Ω₀ : Type*} [MeasurableSpace Ω₀]
    (m n N : ℕ) [NeZero m] [NeZero n] (blind : Bool) (c₀ : ℂ) (metric : FidelityMetric)
    (S : Fin N → Matrix (Fin (m * m)) (Fin (n * n)) ℝ)
    (d : Fin N → Fin (m * m) → ℝ) (lam α β₁ β₂ : ℝ) (δω δz : ℕ → ℝ)
    {gOmega : ℕ → OmegaEstimator m n N} {gZ : ℕ → ZEstimator m n N}
    (hgOmega : ∀ t B,
      Measurable (fun pt : ADMMPoint m n N ↦ gOmega t B pt.u pt.ω pt.v pt.z pt.Λ pt.y))
    (hgZ : ∀ t B,
      Measurable (fun pt : ADMMPoint m n N ↦ gZ t B pt.u pt.ω pt.v pt.z pt.Λ pt.y))
    (batch : ℕ → Ω₀ → Finset (Fin N)) (hbatch : ∀ t, Measurable (batch t))
    (pt₀ : ADMMPoint m n N) (t : ℕ) :
    omegaStepSigma m n N blind c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch hbatch pt₀ t ≤
      batchFiltration batch hbatch (t + 1) :=
  (omegaStepSigma_le_zStepSigma m n N blind c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch
    hbatch pt₀ t).trans (zStepSigma_le_batchFiltration_succ m n N blind c₀ metric S d lam α β₁ β₂
      δω δz hgOmega hgZ batch hbatch pt₀ t)

/-- Measurability of `u^{t+1}` with respect to `omegaStepSigma`. -/
theorem measurable_u_succ_omegaStepSigma {Ω₀ : Type*} [MeasurableSpace Ω₀]
    (m n N : ℕ) [NeZero m] [NeZero n] (blind : Bool) (c₀ : ℂ) (metric : FidelityMetric)
    (S : Fin N → Matrix (Fin (m * m)) (Fin (n * n)) ℝ)
    (d : Fin N → Fin (m * m) → ℝ) (lam α β₁ β₂ : ℝ) (δω δz : ℕ → ℝ)
    {gOmega : ℕ → OmegaEstimator m n N} {gZ : ℕ → ZEstimator m n N}
    (hgOmega : ∀ t B,
      Measurable (fun pt : ADMMPoint m n N ↦ gOmega t B pt.u pt.ω pt.v pt.z pt.Λ pt.y))
    (hgZ : ∀ t B,
      Measurable (fun pt : ADMMPoint m n N ↦ gZ t B pt.u pt.ω pt.v pt.z pt.Λ pt.y))
    (batch : ℕ → Ω₀ → Finset (Fin N)) (hbatch : ∀ t, Measurable (batch t))
    (pt₀ : ADMMPoint m n N) (t : ℕ) :
    Measurable[omegaStepSigma m n N blind c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch hbatch
        pt₀ t]
      (fun ω₀ ↦ (admmRun m n N blind c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀
        (t + 1) ω₀).u) := by
  have hm_amb : Measurable (fun ω₀ ↦
      (admmRun m n N blind c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ (t + 1) ω₀).u) :=
    measurable_admmPoint_u.comp ((measurable_admmRun_batchFiltration m n N blind c₀ metric S d
      lam α β₁ β₂ δω δz hgOmega hgZ batch hbatch pt₀ (t + 1)).mono
      ((batchFiltration batch hbatch).le (t + 1)) le_rfl)
  exact Measurable.of_comap_le (le_inf le_sup_right hm_amb.comap_le)

/-- Measurability of `u^{t+1}` with respect to `zStepSigma`. -/
theorem measurable_u_succ_zStepSigma {Ω₀ : Type*} [MeasurableSpace Ω₀]
    (m n N : ℕ) [NeZero m] [NeZero n] (blind : Bool) (c₀ : ℂ) (metric : FidelityMetric)
    (S : Fin N → Matrix (Fin (m * m)) (Fin (n * n)) ℝ)
    (d : Fin N → Fin (m * m) → ℝ) (lam α β₁ β₂ : ℝ) (δω δz : ℕ → ℝ)
    {gOmega : ℕ → OmegaEstimator m n N} {gZ : ℕ → ZEstimator m n N}
    (hgOmega : ∀ t B,
      Measurable (fun pt : ADMMPoint m n N ↦ gOmega t B pt.u pt.ω pt.v pt.z pt.Λ pt.y))
    (hgZ : ∀ t B,
      Measurable (fun pt : ADMMPoint m n N ↦ gZ t B pt.u pt.ω pt.v pt.z pt.Λ pt.y))
    (batch : ℕ → Ω₀ → Finset (Fin N)) (hbatch : ∀ t, Measurable (batch t))
    (pt₀ : ADMMPoint m n N) (t : ℕ) :
    Measurable[zStepSigma m n N blind c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch hbatch
        pt₀ t]
      (fun ω₀ ↦ (admmRun m n N blind c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀
        (t + 1) ω₀).u) :=
  (measurable_u_succ_omegaStepSigma m n N blind c₀ metric S d lam α β₁ β₂ δω δz hgOmega hgZ batch
    hbatch pt₀ t).mono (omegaStepSigma_le_zStepSigma m n N blind c₀ metric S d lam α β₁ β₂ δω δz
      gOmega gZ batch hbatch pt₀ t) le_rfl

/-- Measurability of `ω^{t+1}` with respect to `zStepSigma`. -/
theorem measurable_omega_succ_zStepSigma {Ω₀ : Type*} [MeasurableSpace Ω₀]
    (m n N : ℕ) [NeZero m] [NeZero n] (blind : Bool) (c₀ : ℂ) (metric : FidelityMetric)
    (S : Fin N → Matrix (Fin (m * m)) (Fin (n * n)) ℝ)
    (d : Fin N → Fin (m * m) → ℝ) (lam α β₁ β₂ : ℝ) (δω δz : ℕ → ℝ)
    {gOmega : ℕ → OmegaEstimator m n N} {gZ : ℕ → ZEstimator m n N}
    (hgOmega : ∀ t B,
      Measurable (fun pt : ADMMPoint m n N ↦ gOmega t B pt.u pt.ω pt.v pt.z pt.Λ pt.y))
    (hgZ : ∀ t B,
      Measurable (fun pt : ADMMPoint m n N ↦ gZ t B pt.u pt.ω pt.v pt.z pt.Λ pt.y))
    (batch : ℕ → Ω₀ → Finset (Fin N)) (hbatch : ∀ t, Measurable (batch t))
    (pt₀ : ADMMPoint m n N) (t : ℕ) :
    Measurable[zStepSigma m n N blind c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch hbatch
        pt₀ t]
      (fun ω₀ ↦ (admmRun m n N blind c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀
        (t + 1) ω₀).ω) := by
  have hm_amb : Measurable (fun ω₀ ↦
      (admmRun m n N blind c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ (t + 1) ω₀).ω) :=
    measurable_admmPoint_ω.comp ((measurable_admmRun_batchFiltration m n N blind c₀ metric S d
      lam α β₁ β₂ δω δz hgOmega hgZ batch hbatch pt₀ (t + 1)).mono
      ((batchFiltration batch hbatch).le (t + 1)) le_rfl)
  exact Measurable.of_comap_le (le_inf (le_sup_of_le_left le_sup_right) hm_amb.comap_le)

/-- Measurability of `v^{t+1}` with respect to `zStepSigma`. -/
theorem measurable_v_succ_zStepSigma {Ω₀ : Type*} [MeasurableSpace Ω₀]
    (m n N : ℕ) [NeZero m] [NeZero n] (blind : Bool) (c₀ : ℂ) (metric : FidelityMetric)
    (S : Fin N → Matrix (Fin (m * m)) (Fin (n * n)) ℝ)
    (d : Fin N → Fin (m * m) → ℝ) (lam α β₁ β₂ : ℝ) (δω δz : ℕ → ℝ)
    {gOmega : ℕ → OmegaEstimator m n N} {gZ : ℕ → ZEstimator m n N}
    (hgOmega : ∀ t B,
      Measurable (fun pt : ADMMPoint m n N ↦ gOmega t B pt.u pt.ω pt.v pt.z pt.Λ pt.y))
    (hgZ : ∀ t B,
      Measurable (fun pt : ADMMPoint m n N ↦ gZ t B pt.u pt.ω pt.v pt.z pt.Λ pt.y))
    (batch : ℕ → Ω₀ → Finset (Fin N)) (hbatch : ∀ t, Measurable (batch t))
    (pt₀ : ADMMPoint m n N) (t : ℕ) :
    Measurable[zStepSigma m n N blind c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch hbatch
        pt₀ t]
      (fun ω₀ ↦ (admmRun m n N blind c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀
        (t + 1) ω₀).v) := by
  have hm_amb : Measurable (fun ω₀ ↦
      (admmRun m n N blind c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ (t + 1) ω₀).v) :=
    measurable_admmPoint_v.comp ((measurable_admmRun_batchFiltration m n N blind c₀ metric S d
      lam α β₁ β₂ δω δz hgOmega hgZ batch hbatch pt₀ (t + 1)).mono
      ((batchFiltration batch hbatch).le (t + 1)) le_rfl)
  exact Measurable.of_comap_le (le_inf le_sup_right hm_amb.comap_le)

/-- Conditional unbiasedness and expected smoothness assumption on the stochastic gradient
estimators `(gOmega, gZ)` along an ADMM trajectory `admmRun`. -/
structure StochasticGradAssumption {Ω₀ : Type*} [MeasurableSpace Ω₀] (μ : Measure Ω₀)
    (m n N : ℕ) [NeZero m] [NeZero n] (blind : Bool) (c₀ : ℂ) (metric : FidelityMetric)
    (S : Fin N → Matrix (Fin (m * m)) (Fin (n * n)) ℝ)
    (d : Fin N → Fin (m * m) → ℝ) (lam α β₁ β₂ : ℝ) (δω δz : ℕ → ℝ)
    (gOmega : ℕ → OmegaEstimator m n N) (gZ : ℕ → ZEstimator m n N)
    (batch : ℕ → Ω₀ → Finset (Fin N)) (hbatch : ∀ t, Measurable (batch t))
    (pt₀ : ADMMPoint m n N) (A₁ A₂ A₃ : ℝ) : Prop where
  /-- Positivity of expected-smoothness parameter `A₁`. -/
  hA₁ : 0 < A₁
  /-- Positivity of expected-smoothness parameter `A₂`. -/
  hA₂ : 0 < A₂
  /-- Positivity of expected-smoothness parameter `A₃`. -/
  hA₃ : 0 < A₃
  /-- Pointwise measurability of `gOmega t B` on `ADMMPoint`. -/
  measurable_gOmega : ∀ t B,
    Measurable (fun pt : ADMMPoint m n N ↦ gOmega t B pt.u pt.ω pt.v pt.z pt.Λ pt.y)
  /-- Pointwise measurability of `gZ t B` on `ADMMPoint`. -/
  measurable_gZ : ∀ t B,
    Measurable (fun pt : ADMMPoint m n N ↦ gZ t B pt.u pt.ω pt.v pt.z pt.Λ pt.y)
  /-- Square-integrability of the evaluated `ω`-stochastic gradient at each step `t`. -/
  integrable_sq_gOmega : ∀ t, Integrable (fun ω₀ ↦
    let pt := admmRun m n N blind c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ t ω₀
    let pt1 := admmRun m n N blind c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ (t + 1) ω₀
    ‖gOmega t (batch t ω₀) pt1.u pt.ω pt.v pt.z pt.Λ pt.y‖ ^ 2) μ
  /-- Square-integrability of the evaluated `z`-stochastic gradient at each step `t`. -/
  integrable_sq_gZ : ∀ t, Integrable (fun ω₀ ↦
    let pt := admmRun m n N blind c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ t ω₀
    let pt1 := admmRun m n N blind c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ (t + 1) ω₀
    ‖gZ t (batch t ω₀) pt1.u pt1.ω pt1.v pt.z pt.Λ pt.y‖ ^ 2) μ
  /-- Conditional unbiasedness of the `ω`-estimator given `omegaStepSigma`. -/
  unbiased_omega : ∀ t,
    μ[fun ω₀ ↦
      let pt := admmRun m n N blind c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ t ω₀
      let pt1 := admmRun m n N blind c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ (t + 1) ω₀
      gOmega t (batch t ω₀) pt1.u pt.ω pt.v pt.z pt.Λ pt.y |
      omegaStepSigma m n N blind c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch hbatch pt₀ t]
      =ᵐ[μ]
    fun ω₀ ↦
      let pt := admmRun m n N blind c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ t ω₀
      let pt1 := admmRun m n N blind c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ (t + 1) ω₀
      gradOmegaAugLagrangian m n N S β₁ pt1.u pt.ω pt.z pt.Λ
  /-- Conditional unbiasedness of the `z`-estimator given `zStepSigma`. -/
  unbiased_z : ∀ t,
    μ[fun ω₀ ↦
      let pt := admmRun m n N blind c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ t ω₀
      let pt1 := admmRun m n N blind c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ (t + 1) ω₀
      gZ t (batch t ω₀) pt1.u pt1.ω pt1.v pt.z pt.Λ pt.y |
      zStepSigma m n N blind c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch hbatch pt₀ t]
      =ᵐ[μ]
    fun ω₀ ↦
      let pt := admmRun m n N blind c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ t ω₀
      let pt1 := admmRun m n N blind c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ (t + 1) ω₀
      gradZAugLagrangian m n N S β₁ β₂ pt1.u pt1.ω pt1.v pt.z pt.Λ pt.y
  /-- Expected smoothness bound for the `ω`-estimator given `omegaStepSigma`. -/
  smooth_omega : ∀ t,
    μ[fun ω₀ ↦
      let pt := admmRun m n N blind c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ t ω₀
      let pt1 := admmRun m n N blind c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ (t + 1) ω₀
      ‖gOmega t (batch t ω₀) pt1.u pt.ω pt.v pt.z pt.Λ pt.y‖ ^ 2 |
      omegaStepSigma m n N blind c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch hbatch pt₀ t]
      ≤ᵐ[μ]
    fun ω₀ ↦
      let pt := admmRun m n N blind c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ t ω₀
      let pt1 := admmRun m n N blind c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ (t + 1) ω₀
      A₁ * augLagrangian m n N metric S d lam α β₁ β₂ pt1.u pt.ω pt.v pt.z pt.Λ pt.y +
        (A₂ + 1) * ‖gradOmegaAugLagrangian m n N S β₁ pt1.u pt.ω pt.z pt.Λ‖ ^ 2 + A₃
  /-- Expected smoothness bound for the `z`-estimator given `zStepSigma`. -/
  smooth_z : ∀ t,
    μ[fun ω₀ ↦
      let pt := admmRun m n N blind c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ t ω₀
      let pt1 := admmRun m n N blind c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ (t + 1) ω₀
      ‖gZ t (batch t ω₀) pt1.u pt1.ω pt1.v pt.z pt.Λ pt.y‖ ^ 2 |
      zStepSigma m n N blind c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch hbatch pt₀ t]
      ≤ᵐ[μ]
    fun ω₀ ↦
      let pt := admmRun m n N blind c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ t ω₀
      let pt1 := admmRun m n N blind c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ (t + 1) ω₀
      A₁ * augLagrangian m n N metric S d lam α β₁ β₂ pt1.u pt1.ω pt1.v pt.z pt.Λ pt.y +
        (A₂ + 1) * ‖gradZAugLagrangian m n N S β₁ β₂ pt1.u pt1.ω pt1.v pt.z pt.Λ pt.y‖ ^ 2 + A₃

private lemma continuous_probeMaskMul_admmPoint {m n N : ℕ}
    (S : Matrix (Fin (m * m)) (Fin (n * n)) ℝ) :
    Continuous (fun q : ADMMPoint m n N ↦ probeMaskMul S q.ω q.z) := by
  have hfn : (fun q : ADMMPoint m n N ↦ probeMaskMul S q.ω q.z) =
      fun q ↦ WithLp.toLp 2 (fun k ↦ q.ω k * maskMul S q.z k) := by ext q k; rfl
  rw [hfn]
  exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun k ↦
    ((PiLp.continuous_apply 2 (fun _ ↦ ℂ) k).comp (continuous_admmPoint_ω (n := n))).mul
      ((PiLp.continuous_apply 2 (fun _ ↦ ℂ) k).comp
        ((maskMul S).continuous.comp (continuous_admmPoint_z (m := m)))))

private lemma continuous_vecMul_admmPoint {d N m n : ℕ}
    {f g : ADMMPoint m n N → EuclideanSpace ℂ (Fin d)}
    (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun q : ADMMPoint m n N ↦ vecMul (f q) (g q)) := by
  have hfn : (fun q : ADMMPoint m n N ↦ vecMul (f q) (g q)) =
      fun q ↦ WithLp.toLp 2 (fun k ↦ f q k * g q k) := by ext q k; rfl
  rw [hfn]
  exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun k ↦
    ((PiLp.continuous_apply 2 (fun _ ↦ ℂ) k).comp hf).mul
      ((PiLp.continuous_apply 2 (fun _ ↦ ℂ) k).comp hg))

private lemma continuous_vecConj_admmPoint {d N m n : ℕ}
    {f : ADMMPoint m n N → EuclideanSpace ℂ (Fin d)} (hf : Continuous f) :
    Continuous (fun q : ADMMPoint m n N ↦ vecConj (f q)) := by
  have hfn : (fun q : ADMMPoint m n N ↦ vecConj (f q)) =
      fun q ↦ WithLp.toLp 2 (fun k ↦ star (f q k)) := by ext q k; rfl
  rw [hfn]
  exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun k ↦
    continuous_star.comp ((PiLp.continuous_apply 2 (fun _ ↦ ℂ) k).comp hf))

private lemma continuous_gradOmegaScanTerm_admmPoint {m n N : ℕ} [NeZero m]
    (S : Fin N → Matrix (Fin (m * m)) (Fin (n * n)) ℝ) (β₁ : ℝ) (j : Fin N) :
    Continuous (fun q : ADMMPoint m n N ↦
      gradOmegaScanTerm (S j) β₁ (q.u j) q.ω q.z (q.Λ j)) := by
  simp_rw [gradOmegaScanTerm_def]
  have huj : Continuous (fun q : ADMMPoint m n N ↦ q.u j) :=
    (PiLp.continuous_apply 2 (fun _ : Fin N ↦ EuclideanSpace ℂ (Fin (m * m))) j).comp
      continuous_admmPoint_u
  have hΛj : Continuous (fun q : ADMMPoint m n N ↦ q.Λ j) :=
    (PiLp.continuous_apply 2 (fun _ : Fin N ↦ EuclideanSpace ℂ (Fin (m * m))) j).comp
      continuous_admmPoint_Λ
  have hcj := continuous_vecConj_admmPoint
    ((maskMul (S j)).continuous.comp (continuous_admmPoint_z (m := m) (N := N)))
  have hcβ₁ : Continuous (fun _ : ADMMPoint m n N ↦ β₁⁻¹) := continuous_const
  have hdiff := ((dftEquiv m).symm.continuous.comp (huj.add (hcβ₁.smul hΛj))).sub
    (continuous_probeMaskMul_admmPoint (S j))
  exact ((continuous_const : Continuous (fun _ : ADMMPoint m n N ↦ β₁)).smul
    (continuous_vecMul_admmPoint hcj hdiff)).neg

/-- Continuity of `gradOmegaAugLagrangian` on `ADMMPoint`. -/
theorem continuous_gradOmegaAugLagrangian_admmPoint (m n N : ℕ) [NeZero m]
    (S : Fin N → Matrix (Fin (m * m)) (Fin (n * n)) ℝ) (β₁ : ℝ) :
    Continuous (fun q : ADMMPoint m n N ↦ gradOmegaAugLagrangian m n N S β₁ q.u q.ω q.z q.Λ) := by
  have hfn : (fun q : ADMMPoint m n N ↦ gradOmegaAugLagrangian m n N S β₁ q.u q.ω q.z q.Λ) =
      fun q ↦ ∑ j : Fin N, gradOmegaScanTerm (S j) β₁ (q.u j) q.ω q.z (q.Λ j) :=
    funext fun q ↦ gradOmegaAugLagrangian_eq_sum_scanTerm m n N S β₁ q.u q.ω q.z q.Λ
  rw [hfn]
  exact continuous_finsetSum Finset.univ fun j _ ↦
    continuous_gradOmegaScanTerm_admmPoint S β₁ j

/-- Continuity of `gradZAugLagrangian` on `ADMMPoint`. -/
theorem continuous_gradZAugLagrangian_admmPoint (m n N : ℕ) [NeZero m] [NeZero n]
    (S : Fin N → Matrix (Fin (m * m)) (Fin (n * n)) ℝ) (β₁ β₂ : ℝ) :
    Continuous (fun q : ADMMPoint m n N ↦
      gradZAugLagrangian m n N S β₁ β₂ q.u q.ω q.v q.z q.Λ q.y) := by
  have hscan : ∀ j : Fin N, Continuous (fun q : ADMMPoint m n N ↦
      β₁ • probeMaskAdjMul (S j) q.ω
        ((dftEquiv m).symm (q.u j + β₁⁻¹ • q.Λ j) - probeMaskMul (S j) q.ω q.z)) := fun j ↦ by
    have huj : Continuous (fun q : ADMMPoint m n N ↦ q.u j) :=
      (PiLp.continuous_apply 2 (fun _ : Fin N ↦ EuclideanSpace ℂ (Fin (m * m))) j).comp
        continuous_admmPoint_u
    have hΛj : Continuous (fun q : ADMMPoint m n N ↦ q.Λ j) :=
      (PiLp.continuous_apply 2 (fun _ : Fin N ↦ EuclideanSpace ℂ (Fin (m * m))) j).comp
        continuous_admmPoint_Λ
    have hcj := continuous_vecConj_admmPoint (continuous_admmPoint_ω (m := m) (n := n) (N := N))
    have hcβ₁ : Continuous (fun _ : ADMMPoint m n N ↦ β₁⁻¹) := continuous_const
    have hdiff := ((dftEquiv m).symm.continuous.comp (huj.add (hcβ₁.smul hΛj))).sub
      (continuous_probeMaskMul_admmPoint (S j))
    simp_rw [probeMaskAdjMul_def]
    exact (continuous_const : Continuous (fun _ : ADMMPoint m n N ↦ β₁)).smul
      ((maskTransposeMul (S j)).continuous.comp (continuous_vecMul_admmPoint hcj hdiff))
  have h1 : Continuous (fun q : ADMMPoint m n N ↦
      -∑ j : Fin N, β₁ • probeMaskAdjMul (S j) q.ω
        ((dftEquiv m).symm (q.u j + β₁⁻¹ • q.Λ j) - probeMaskMul (S j) q.ω q.z)) :=
    (continuous_finsetSum Finset.univ fun j _ ↦ hscan j).neg
  have hcβ₂inv : Continuous (fun _ : ADMMPoint m n N ↦ β₂⁻¹) := continuous_const
  have hcβ₂ : Continuous (fun _ : ADMMPoint m n N ↦ β₂) := continuous_const
  have h2 : Continuous (fun q : ADMMPoint m n N ↦
      β₂ • (grad2DTranspose n (q.v + β₂⁻¹ • q.y) + laplacian2D n q.z)) :=
    hcβ₂.smul
      (((grad2DTranspose n).continuous.comp
          (continuous_admmPoint_v.add (hcβ₂inv.smul continuous_admmPoint_y))).add
        ((laplacian2D n).continuous.comp continuous_admmPoint_z))
  have hfn : (fun q : ADMMPoint m n N ↦
      gradZAugLagrangian m n N S β₁ β₂ q.u q.ω q.v q.z q.Λ q.y) =
      fun q ↦ (-∑ j : Fin N, β₁ • probeMaskAdjMul (S j) q.ω
        ((dftEquiv m).symm (q.u j + β₁⁻¹ • q.Λ j) - probeMaskMul (S j) q.ω q.z)) -
        β₂ • (grad2DTranspose n (q.v + β₂⁻¹ • q.y) + laplacian2D n q.z) :=
    funext fun q ↦ gradZAugLagrangian_def m n N S β₁ β₂ q.u q.ω q.v q.z q.Λ q.y
  rw [hfn]
  exact h1.sub h2

private lemma measurable_fidelityTerm_admmPoint (m n N : ℕ)
    (metric : FidelityMetric) (d : Fin N → Fin (m * m) → ℝ) (j : Fin N) :
    Measurable (fun pt : ADMMPoint m n N ↦ fidelityTerm metric (d j) (pt.u j)) := by
  have : SecondCountableTopology ℂ := secondCountable_complex
  have huj : Continuous (fun pt : ADMMPoint m n N ↦ pt.u j) :=
    (PiLp.continuous_apply 2 (fun _ : Fin N ↦ EuclideanSpace ℂ (Fin (m * m))) j).comp
      continuous_admmPoint_u
  cases metric with
  | agm =>
    have hfn : (fun pt : ADMMPoint m n N ↦ fidelityTerm .agm (d j) (pt.u j)) =
        fun pt ↦ ∑ k : Fin (m * m), agmScalar (d j k) ‖pt.u j k‖ := funext fun pt ↦ rfl
    rw [hfn]
    refine Finset.measurable_sum Finset.univ fun k _ ↦ ?_
    have hk := (continuous_norm.comp ((PiLp.continuous_apply 2 (fun _ ↦ ℂ) k).comp huj)).measurable
    exact ((hk.sub measurable_const).pow_const 2).const_mul _
  | ipm =>
    have hfn : (fun pt : ADMMPoint m n N ↦ fidelityTerm .ipm (d j) (pt.u j)) =
        fun pt ↦ ∑ k : Fin (m * m), ipmScalarReal (d j k) ‖pt.u j k‖ := funext fun pt ↦ rfl
    rw [hfn]
    refine Finset.measurable_sum Finset.univ fun k _ ↦ ?_
    have hk := (continuous_norm.comp ((PiLp.continuous_apply 2 (fun _ ↦ ℂ) k).comp huj)).measurable
    simp_rw [ipmScalarReal_def]
    by_cases hdk : d j k = 0
    · simp only [hdk, ↓reduceIte, sub_zero]
      exact (hk.pow_const 2).const_mul _
    · simp only [hdk, ↓reduceIte]
      exact ((hk.pow_const 2).sub
        ((Real.measurable_log.comp (hk.pow_const 2)).const_mul (d j k))).const_mul _

/-- Borel measurability of `augLagrangian` as a function on `ADMMPoint`. -/
theorem measurable_augLagrangian_admmPoint (m n N : ℕ) [NeZero m] [NeZero n]
    (metric : FidelityMetric) (S : Fin N → Matrix (Fin (m * m)) (Fin (n * n)) ℝ)
    (d : Fin N → Fin (m * m) → ℝ) (lam α β₁ β₂ : ℝ) :
    Measurable (fun pt : ADMMPoint m n N ↦
      augLagrangian m n N metric S d lam α β₁ β₂ pt.u pt.ω pt.v pt.z pt.Λ pt.y) := by
  have : SecondCountableTopology ℂ := secondCountable_complex
  have hcont_rest : ∀ j : Fin N, Continuous (fun pt : ADMMPoint m n N ↦
      ⟪pt.Λ j, pt.u j - dftEquiv m (probeMaskMul (S j) pt.ω pt.z)⟫_ℝ +
        β₁ / 2 * ‖pt.u j - dftEquiv m (probeMaskMul (S j) pt.ω pt.z)‖ ^ 2) := fun j ↦ by
    have huj : Continuous (fun pt : ADMMPoint m n N ↦ pt.u j) :=
      (PiLp.continuous_apply 2 (fun _ : Fin N ↦ EuclideanSpace ℂ (Fin (m * m))) j).comp
        continuous_admmPoint_u
    have hΛj : Continuous (fun pt : ADMMPoint m n N ↦ pt.Λ j) :=
      (PiLp.continuous_apply 2 (fun _ : Fin N ↦ EuclideanSpace ℂ (Fin (m * m))) j).comp
        continuous_admmPoint_Λ
    have hres := huj.sub ((dftEquiv m).continuous.comp (continuous_probeMaskMul_admmPoint (S j)))
    exact (hΛj.inner hres).add (continuous_const.mul ((continuous_norm.comp hres).pow 2))
  have hcont_tail : Continuous (fun pt : ADMMPoint m n N ↦
      lam * aitvReg α pt.v + ⟪pt.y, pt.v - grad2D n pt.z⟫_ℝ +
        β₂ / 2 * ‖pt.v - grad2D n pt.z‖ ^ 2) := by
    have hres := (continuous_admmPoint_v (m := m) (N := N)).sub
      ((grad2D n).continuous.comp (continuous_admmPoint_z (m := m) (N := N)))
    exact ((continuous_const.mul
        ((continuous_aitvReg α).comp (continuous_admmPoint_v (m := m) (N := N)))).add
      ((continuous_admmPoint_y (m := m) (N := N)).inner hres)).add
      (continuous_const.mul ((continuous_norm.comp hres).pow 2))
  have hsplit : (fun pt : ADMMPoint m n N ↦
        augLagrangian m n N metric S d lam α β₁ β₂ pt.u pt.ω pt.v pt.z pt.Λ pt.y) =
      fun pt ↦ (∑ j : Fin N, (fidelityTerm metric (d j) (pt.u j) +
        (⟪pt.Λ j, pt.u j - dftEquiv m (probeMaskMul (S j) pt.ω pt.z)⟫_ℝ +
          β₁ / 2 * ‖pt.u j - dftEquiv m (probeMaskMul (S j) pt.ω pt.z)‖ ^ 2))) +
        (lam * aitvReg α pt.v + ⟪pt.y, pt.v - grad2D n pt.z⟫_ℝ +
          β₂ / 2 * ‖pt.v - grad2D n pt.z‖ ^ 2) := by
    ext pt; rw [augLagrangian_def]; simp_rw [add_assoc]
  rw [hsplit]
  refine (Finset.measurable_sum Finset.univ fun j _ ↦ ?_).add hcont_tail.measurable
  exact (measurable_fidelityTerm_admmPoint m n N metric d j).add (hcont_rest j).measurable

/-- In the non-blind algorithm (`blind = false`), the probe iterate is stationary (`ω^{t+1} = ω^t`),
so `ℒ(u^{t+1}, ω^{t+1}, v^t, z^t, Λ^t, y^t) = ℒ(u^{t+1}, ω^t, v^t, z^t, Λ^t, y^t)`. -/
theorem augLagrangian_omega_eq_of_blind_false {Ω₀ : Type*} (m n N : ℕ) [NeZero m] [NeZero n]
    (c₀ : ℂ) (metric : FidelityMetric) (S : Fin N → Matrix (Fin (m * m)) (Fin (n * n)) ℝ)
    (d : Fin N → Fin (m * m) → ℝ) (lam α β₁ β₂ : ℝ) (δω δz : ℕ → ℝ)
    (gOmega : ℕ → OmegaEstimator m n N) (gZ : ℕ → ZEstimator m n N)
    (batch : ℕ → Ω₀ → Finset (Fin N)) (pt₀ : ADMMPoint m n N) (t : ℕ) (ω₀ : Ω₀) :
    let pt := admmRun m n N false c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ t ω₀
    let pt1 := admmRun m n N false c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ (t + 1) ω₀
    pt1.ω = pt.ω ∧
      augLagrangian m n N metric S d lam α β₁ β₂ pt1.u pt1.ω pt.v pt.z pt.Λ pt.y =
        augLagrangian m n N metric S d lam α β₁ β₂ pt1.u pt.ω pt.v pt.z pt.Λ pt.y := by
  dsimp only
  have hω : (admmRun m n N false c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀
      (t + 1) ω₀).ω =
      (admmRun m n N false c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ t ω₀).ω := rfl
  exact ⟨hω, by rw [hω]⟩

/-- Rescaled mini-batch estimator `(N : ℝ) • omegaSGDEstimator` is conditionally unbiased given
`batchFiltration batch h.measurable t` for any `ℱ_t`-measurable iterate tuple `(u, ω, z, Λ)`
under `IsIIDSample batch (uniformBatchMeasure N b) μ` with `0 < b ≤ N`. -/
theorem condExp_batchFiltration_nsmul_omegaSGDEstimator {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {μ : Measure Ω₀} (m n N : ℕ) [NeZero m]
    (S : Fin N → Matrix (Fin (m * m)) (Fin (n * n)) ℝ) (β₁ : ℝ) {b : ℕ}
    (hb0 : 0 < b) (hbN : b ≤ N) {batch : ℕ → Ω₀ → Finset (Fin N)}
    (h : IsIIDSample batch (uniformBatchMeasure N b) μ) (t : ℕ)
    {pt : Ω₀ → ADMMPoint m n N}
    (hpt : Measurable[batchFiltration batch h.measurable t] pt)
    (hint : Integrable (fun ω₀ ↦ (N : ℝ) • omegaSGDEstimator m n N S β₁ b (batch t ω₀)
      (pt ω₀).u (pt ω₀).ω (pt ω₀).z (pt ω₀).Λ) μ) :
    μ[fun ω₀ ↦ (N : ℝ) • omegaSGDEstimator m n N S β₁ b (batch t ω₀)
        (pt ω₀).u (pt ω₀).ω (pt ω₀).z (pt ω₀).Λ |
      batchFiltration batch h.measurable t] =ᵐ[μ]
      fun ω₀ ↦ gradOmegaAugLagrangian m n N S β₁ (pt ω₀).u (pt ω₀).ω (pt ω₀).z (pt ω₀).Λ := by
  have : IsProbabilityMeasure μ := h.isProbabilityMeasure_left
  have : SecondCountableTopology ℂ := secondCountable_complex
  have : SecondCountableTopology (EuclideanSpace ℂ (Fin (m * m))) := inferInstance
  have : BorelSpace (EuclideanSpace ℂ (Fin (m * m))) := inferInstance
  let f : ADMMPoint m n N × Finset (Fin N) → EuclideanSpace ℂ (Fin (m * m)) :=
    fun p ↦ (N : ℝ) • omegaSGDEstimator m n N S β₁ b p.2 p.1.u p.1.ω p.1.z p.1.Λ
  have hf_meas : Measurable f := by
    refine measurable_from_prod_countable_left fun B ↦ ?_
    change Measurable (fun q : ADMMPoint m n N ↦
      (N : ℝ) • omegaSGDEstimator m n N S β₁ b B q.u q.ω q.z q.Λ)
    have hcont : Continuous (fun q : ADMMPoint m n N ↦
        (N : ℝ) • omegaSGDEstimator m n N S β₁ b B q.u q.ω q.z q.Λ) := by
      have hfn : (fun q : ADMMPoint m n N ↦
          (N : ℝ) • omegaSGDEstimator m n N S β₁ b B q.u q.ω q.z q.Λ) =
          fun q ↦ (N : ℝ) • (((b : ℝ)⁻¹) • ∑ j ∈ B,
            gradOmegaScanTerm (S j) β₁ (q.u j) q.ω q.z (q.Λ j)) :=
        funext fun q ↦ by rw [omegaSGDEstimator_def]
      rw [hfn]
      have hcN : Continuous (fun _ : ADMMPoint m n N ↦ (N : ℝ)) := continuous_const
      have hcb : Continuous (fun _ : ADMMPoint m n N ↦ ((b : ℝ)⁻¹)) := continuous_const
      exact hcN.smul (hcb.smul (continuous_finsetSum B fun j _ ↦
        continuous_gradOmegaScanTerm_admmPoint S β₁ j))
    exact hcont.measurable
  have hce := condExp_batchFiltration_comp_ae_eq_integral batch h.measurable h.iIndepFun t hpt
    hf_meas.stronglyMeasurable hint
  filter_upwards [hce] with ω₀ hω₀
  rw [hω₀, h.map_eq t]
  dsimp only [f]
  rw [integral_smul, integral_omegaSGDEstimator m n N S β₁ hb0 hbN, smul_smul,
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (hb0.trans_le hbN).ne'), one_smul]

end Assumptions

end Papers.arxiv_2301_02386
