module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex Brown, Thomas M. Bendall, Ian Boutle,
   Thomas Melvin, Ben Shipway, "Physics-Dynamics-Chemistry Coupling Across Different Meshes in
   LFRic-Atmosphere: Formulation and Idealised Tests", arXiv:2310.01255,
   https://arxiv.org/abs/2310.01255. Original paper copyright (c) 2023 the author(s) and Crown
   Copyright, Met Office, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Basic
public import Papers.arxiv_2310_01255.RecoveryOperators
public import Papers.arxiv_2310_01255.ScalarAndWindOperators
public import Papers.arxiv_2310_01255.ShiftedMeshOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-!
# Moisture Density and Inter-Mesh Mixing-Ratio Mapping Operators

This module formalizes shifted-mesh moisture densities and column moist masses (Section 2.3),
the moisture mixing-ratio operators $\mathcal{A}_m$, $\mathcal{I}_m$, $\mathcal{B}_m^\dagger$,
and $\mathcal{B}_m$ (Section 4.5), reversibility (Requirement 1 and Property 1), constant
preservation (Property 6), and linear-correlation preservation (Property 8) from Brown, Bendall,
Boutle, Melvin, and Shipway (`arXiv:2310.01255`), using standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2310_01255.coarseMoistDensity`, `Papers.arxiv_2310_01255.fineMoistDensity`,
  `Papers.arxiv_2310_01255.coarseColumnMoistMass`,
  `Papers.arxiv_2310_01255.fineColumnMoistMass`: Shifted-mesh moisture densities and column
  moist masses (Section 2.3, Eq. (5) at `main.tex:250` and Eq. (6) at `main.tex:255-256`).
- `Papers.arxiv_2310_01255.moistureRestriction`,
  `Papers.arxiv_2310_01255.moistureIdentification`,
  `Papers.arxiv_2310_01255.moistureProlongationRaw`,
  `Papers.arxiv_2310_01255.moistureProlongation`: Moisture operators $\mathcal{A}_m$,
  $\mathcal{I}_m$, $\mathcal{B}_m^\dagger$, and $\mathcal{B}_m$.
- `Papers.arxiv_2310_01255.moistureRestriction_identification_of_eq`,
  `Papers.arxiv_2310_01255.moistureRestriction_identification`,
  `Papers.arxiv_2310_01255.moistureRestriction_prolongationRaw`,
  `Papers.arxiv_2310_01255.moistureRestriction_mul_col`,
  `Papers.arxiv_2310_01255.moistureRestriction_prolongation_of_col_const`,
  `Papers.arxiv_2310_01255.moistureRestriction_prolongation_int`: Reversibility
  (Requirement 1 and Property 1) — both unconditionally at strictly interior levels $0 < k < N_k$
  and globally under boundary-coupled $\lambda$.
- `Papers.arxiv_2310_01255.moistureRestriction_const`,
  `Papers.arxiv_2310_01255.moistureIdentification_const_of_eq`,
  `Papers.arxiv_2310_01255.moistureProlongationRaw_const`,
  `Papers.arxiv_2310_01255.moistureProlongation_const_of_eq`: Constant preservation
  (Property 6), including sharp conditions $\mathcal{Q}[\widehat{\rho}_d] =
  \mathcal{I}_\rho[\mathcal{Q}[\rho_d]]$.
- `Papers.arxiv_2310_01255.moistureRestriction_linear_corr`,
  `Papers.arxiv_2310_01255.moistureIdentification_linear_corr`,
  `Papers.arxiv_2310_01255.moistureIdentification_affine_corr_of_eq`,
  `Papers.arxiv_2310_01255.moistureIdentification_affine_corr`,
  `Papers.arxiv_2310_01255.moistureProlongationRaw_linear_corr`,
  `Papers.arxiv_2310_01255.moistureProlongation_linear_corr_homog`,
  `Papers.arxiv_2310_01255.moistureProlongation_linear_corr_of_eq`: Linear-correlation
  preservation (Property 8) with a shared limiter $\lambda$.

## Source correspondence

- Section 2.3 (Eq. (5) at `main.tex:250` and Eq. (6) at `main.tex:255-256`).
- Section 3: Properties 1, 6, and 8.
- Section 4.5 (`main.tex:697-748`): Requirement 1, Eq. (46).

## Formalization Notes

See Section 4.5 for conditions required by Properties 1, 6, and 8: $\mathcal{B}_m$ holds
unconditionally at strictly interior levels $0 < k < N_k$ and requires boundary-coupled $\lambda$
for all-level Property 1, while $\mathcal{Q}[\widehat{\rho}_d] =
\mathcal{I}_\rho[\mathcal{Q}[\rho_d]]$ is required for constant and affine-correlation
preservation under $\mathcal{I}_m$ and $\mathcal{B}_m$ with $\lambda \neq 0$.
Local moisture mass conservation, positivity limiting $\Lambda$, and Section 4.5 counterexamples
are formalized in downstream modules.
-/

public section

namespace Papers.arxiv_2310_01255

section MoistureDensityAndMass

variable {ι : Type*}

/-- Coarse-mesh shifted moisture density $\widetilde{\rho}_r = \mathcal{M}[m_r] \times
\mathcal{Q}[\rho_d]$ (Section 2.3, Eq. (5) at `main.tex:250`). -/
noncomputable def coarseMoistDensity {N_k : ℕ} (Vc : ι → Fin N_k → ℝ)
    (VcTilde : ι → Fin (N_k + 1) → ℝ) (rho_d : ι → Fin N_k → ℝ)
    (m : ι → Fin (N_k + 1) → ℝ) : ι → Fin (N_k + 1) → ℝ :=
  fun i k => shiftMixingRatioOp N_k m i k * shiftedDensityOp Vc VcTilde rho_d i k

theorem coarseMoistDensity_def {N_k : ℕ} (Vc : ι → Fin N_k → ℝ)
    (VcTilde : ι → Fin (N_k + 1) → ℝ) :
    (coarseMoistDensity Vc VcTilde :
      (ι → Fin N_k → ℝ) → (ι → Fin (N_k + 1) → ℝ) → (ι → Fin (N_k + 1) → ℝ)) =
      fun rho_d m i k =>
        shiftMixingRatioOp N_k m i k * shiftedDensityOp Vc VcTilde rho_d i k := by rfl

@[simp]
theorem coarseMoistDensity_apply {N_k : ℕ} (Vc : ι → Fin N_k → ℝ)
    (VcTilde : ι → Fin (N_k + 1) → ℝ) (rho_d : ι → Fin N_k → ℝ) (m : ι → Fin (N_k + 1) → ℝ)
    (i : ι) (k : Fin (N_k + 1)) :
    coarseMoistDensity Vc VcTilde rho_d m i k =
      shiftMixingRatioOp N_k m i k * shiftedDensityOp Vc VcTilde rho_d i k := by rfl

private theorem coarseMoistDensity_add {N_k : ℕ} (Vc : ι → Fin N_k → ℝ)
    (VcTilde : ι → Fin (N_k + 1) → ℝ) (rho_d : ι → Fin N_k → ℝ)
    (m₁ m₂ : ι → Fin (N_k + 1) → ℝ) :
    coarseMoistDensity Vc VcTilde rho_d (m₁ + m₂) =
      coarseMoistDensity Vc VcTilde rho_d m₁ + coarseMoistDensity Vc VcTilde rho_d m₂ := by
  ext i k; simp only [coarseMoistDensity_apply, map_add, Pi.add_apply, add_mul]

private theorem coarseMoistDensity_smul {N_k : ℕ} (Vc : ι → Fin N_k → ℝ)
    (VcTilde : ι → Fin (N_k + 1) → ℝ) (rho_d : ι → Fin N_k → ℝ) (c : ℝ)
    (m : ι → Fin (N_k + 1) → ℝ) :
    coarseMoistDensity Vc VcTilde rho_d (c • m) = c • coarseMoistDensity Vc VcTilde rho_d m := by
  ext i k; simp only [coarseMoistDensity_apply, map_smul, Pi.smul_apply, smul_eq_mul, mul_assoc]

/-- Fine-mesh shifted moisture density $\mathcal{M}[\widehat{m}_r] \times
\mathcal{Q}[\widehat{\rho}_d]$ on each fine column `(i, j)` (Section 2.3, Eq. (5) at
`main.tex:250`). -/
noncomputable def fineMoistDensity {N_j N_k : ℕ} (Vf : ι → Fin N_k → Fin N_j → ℝ)
    (VfTilde : ι → Fin (N_k + 1) → Fin N_j → ℝ) (rhoHat_d : ι → Fin N_k → Fin N_j → ℝ)
    (mHat : ι → Fin (N_k + 1) → Fin N_j → ℝ) : ι → Fin (N_k + 1) → Fin N_j → ℝ :=
  fun i k j =>
    coarseMoistDensity (fun (ij : ι × Fin N_j) r => Vf ij.1 r ij.2)
      (fun (ij : ι × Fin N_j) k' => VfTilde ij.1 k' ij.2)
      (fun (ij : ι × Fin N_j) r => rhoHat_d ij.1 r ij.2)
      (fun (ij : ι × Fin N_j) r => mHat ij.1 r ij.2) (i, j) k

theorem fineMoistDensity_def {N_j N_k : ℕ} (Vf : ι → Fin N_k → Fin N_j → ℝ)
    (VfTilde : ι → Fin (N_k + 1) → Fin N_j → ℝ) :
    (fineMoistDensity Vf VfTilde :
      (ι → Fin N_k → Fin N_j → ℝ) → (ι → Fin (N_k + 1) → Fin N_j → ℝ) →
        (ι → Fin (N_k + 1) → Fin N_j → ℝ)) =
      fun rhoHat_d mHat i k j =>
        shiftMixingRatioOp N_k (fun (ij : ι × Fin N_j) r => mHat ij.1 r ij.2) (i, j) k *
          shiftedDensityOp (fun (ij : ι × Fin N_j) r => Vf ij.1 r ij.2)
            (fun (ij : ι × Fin N_j) k' => VfTilde ij.1 k' ij.2)
            (fun (ij : ι × Fin N_j) r => rhoHat_d ij.1 r ij.2) (i, j) k := by rfl

@[simp]
theorem fineMoistDensity_apply {N_j N_k : ℕ} (Vf : ι → Fin N_k → Fin N_j → ℝ)
    (VfTilde : ι → Fin (N_k + 1) → Fin N_j → ℝ) (rhoHat_d : ι → Fin N_k → Fin N_j → ℝ)
    (mHat : ι → Fin (N_k + 1) → Fin N_j → ℝ) (i : ι) (k : Fin (N_k + 1)) (j : Fin N_j) :
    fineMoistDensity Vf VfTilde rhoHat_d mHat i k j =
      shiftMixingRatioOp N_k (fun (ij : ι × Fin N_j) r => mHat ij.1 r ij.2) (i, j) k *
        shiftedDensityOp (fun (ij : ι × Fin N_j) r => Vf ij.1 r ij.2)
          (fun (ij : ι × Fin N_j) k' => VfTilde ij.1 k' ij.2)
          (fun (ij : ι × Fin N_j) r => rhoHat_d ij.1 r ij.2) (i, j) k := by rfl

private theorem fineMoistDensity_add {N_j N_k : ℕ} (Vf : ι → Fin N_k → Fin N_j → ℝ)
    (VfTilde : ι → Fin (N_k + 1) → Fin N_j → ℝ) (rhoHat_d : ι → Fin N_k → Fin N_j → ℝ)
    (m₁ m₂ : ι → Fin (N_k + 1) → Fin N_j → ℝ) :
    fineMoistDensity Vf VfTilde rhoHat_d (m₁ + m₂) =
      fineMoistDensity Vf VfTilde rhoHat_d m₁ + fineMoistDensity Vf VfTilde rhoHat_d m₂ := by
  have hm : (fun (ij : ι × Fin N_j) r => (m₁ + m₂) ij.1 r ij.2) =
      (fun ij r => m₁ ij.1 r ij.2) + (fun ij r => m₂ ij.1 r ij.2) := rfl
  ext i k j
  dsimp only [Pi.add_apply]
  rw [fineMoistDensity_apply, fineMoistDensity_apply, fineMoistDensity_apply, hm, map_add]
  simp only [Pi.add_apply, add_mul]

private theorem fineMoistDensity_smul {N_j N_k : ℕ} (Vf : ι → Fin N_k → Fin N_j → ℝ)
    (VfTilde : ι → Fin (N_k + 1) → Fin N_j → ℝ) (rhoHat_d : ι → Fin N_k → Fin N_j → ℝ)
    (c : ℝ) (m : ι → Fin (N_k + 1) → Fin N_j → ℝ) :
    fineMoistDensity Vf VfTilde rhoHat_d (c • m) =
      c • fineMoistDensity Vf VfTilde rhoHat_d m := by
  have hm : (fun (ij : ι × Fin N_j) r => (c • m) ij.1 r ij.2) =
      c • (fun ij r => m ij.1 r ij.2) := rfl
  ext i k j
  dsimp only [Pi.smul_apply, smul_eq_mul]
  rw [fineMoistDensity_apply, fineMoistDensity_apply, hm, map_smul]
  simp only [Pi.smul_apply, smul_eq_mul, mul_assoc]

/-- Total coarse-column moist mass $\sum_{k=0}^{N_k} \widetilde{\rho}_r|_i^k \widetilde{V}_i^k$
(Section 2.3, Eq. (6)). -/
noncomputable def coarseColumnMoistMass {N_k : ℕ} (Vc : ι → Fin N_k → ℝ)
    (VcTilde : ι → Fin (N_k + 1) → ℝ) (rho_d : ι → Fin N_k → ℝ)
    (m : ι → Fin (N_k + 1) → ℝ) (i : ι) : ℝ :=
  ∑ k : Fin (N_k + 1), coarseMoistDensity Vc VcTilde rho_d m i k * VcTilde i k

theorem coarseColumnMoistMass_def {N_k : ℕ} (Vc : ι → Fin N_k → ℝ)
    (VcTilde : ι → Fin (N_k + 1) → ℝ) (rho_d : ι → Fin N_k → ℝ) (m : ι → Fin (N_k + 1) → ℝ) :
    coarseColumnMoistMass Vc VcTilde rho_d m = fun i =>
      ∑ k : Fin (N_k + 1), coarseMoistDensity Vc VcTilde rho_d m i k * VcTilde i k := by rfl

@[simp]
theorem coarseColumnMoistMass_apply {N_k : ℕ} (Vc : ι → Fin N_k → ℝ)
    (VcTilde : ι → Fin (N_k + 1) → ℝ) (rho_d : ι → Fin N_k → ℝ) (m : ι → Fin (N_k + 1) → ℝ)
    (i : ι) :
    coarseColumnMoistMass Vc VcTilde rho_d m i =
      ∑ k : Fin (N_k + 1), coarseMoistDensity Vc VcTilde rho_d m i k * VcTilde i k := by rfl

/-- Total fine-column moist mass $\sum_{k=0}^{N_k} \widetilde{\rho}_r|_{i,j}^k
\widetilde{V}_{i,j}^k$ on nested fine column `(i, j)` (Section 2.3, Eq. (6)). -/
noncomputable def fineColumnMoistMass {N_j N_k : ℕ} (Vf : ι → Fin N_k → Fin N_j → ℝ)
    (VfTilde : ι → Fin (N_k + 1) → Fin N_j → ℝ) (rhoHat_d : ι → Fin N_k → Fin N_j → ℝ)
    (mHat : ι → Fin (N_k + 1) → Fin N_j → ℝ) (i : ι) (j : Fin N_j) : ℝ :=
  ∑ k : Fin (N_k + 1), fineMoistDensity Vf VfTilde rhoHat_d mHat i k j * VfTilde i k j

theorem fineColumnMoistMass_def {N_j N_k : ℕ} (Vf : ι → Fin N_k → Fin N_j → ℝ)
    (VfTilde : ι → Fin (N_k + 1) → Fin N_j → ℝ) (rhoHat_d : ι → Fin N_k → Fin N_j → ℝ)
    (mHat : ι → Fin (N_k + 1) → Fin N_j → ℝ) :
    fineColumnMoistMass Vf VfTilde rhoHat_d mHat = fun i j =>
      ∑ k : Fin (N_k + 1), fineMoistDensity Vf VfTilde rhoHat_d mHat i k j * VfTilde i k j := by
  rfl

@[simp]
theorem fineColumnMoistMass_apply {N_j N_k : ℕ} (Vf : ι → Fin N_k → Fin N_j → ℝ)
    (VfTilde : ι → Fin (N_k + 1) → Fin N_j → ℝ) (rhoHat_d : ι → Fin N_k → Fin N_j → ℝ)
    (mHat : ι → Fin (N_k + 1) → Fin N_j → ℝ) (i : ι) (j : Fin N_j) :
    fineColumnMoistMass Vf VfTilde rhoHat_d mHat i j =
      ∑ k : Fin (N_k + 1), fineMoistDensity Vf VfTilde rhoHat_d mHat i k j * VfTilde i k j := by
  rfl

/-- For a constant coarse mixing ratio $m = C$, total coarse column moist mass equals $C$ times the
primary-mesh dry air column mass when $1 \le N_k$ and shifted volumes are nonzero. -/
theorem coarseColumnMoistMass_const {N_k : ℕ} (hN : 1 ≤ N_k) (Vc : ι → Fin N_k → ℝ)
    {VcTilde : ι → Fin (N_k + 1) → ℝ} (rho_d : ι → Fin N_k → ℝ) (c : ℝ) {i : ι}
    (hVcT : ∀ k : Fin (N_k + 1), VcTilde i k ≠ 0) :
    coarseColumnMoistMass Vc VcTilde rho_d (fun _ _ => c) i =
      c * ∑ r : Fin N_k, rho_d i r * Vc i r := by
  simp only [coarseColumnMoistMass_apply, coarseMoistDensity_apply, shiftMixingRatioOp_const,
    mul_assoc, ← Finset.mul_sum]
  rw [shiftedDensityOp_mass_conservation hN Vc rho_d hVcT]

end MoistureDensityAndMass

section MoistureOperators

variable {ι : Type*}

/-- Moisture mixing ratio restriction operator $\mathcal{A}_m$ (Section 4.5,
Eq. (42) at `main.tex:699-700`): $\mathcal{A}_m[\widehat{m}_r] = \mathcal{M}^{-1}\left[
\mathcal{A}_\rho[\mathcal{M}[\widehat{m}_r] \times \mathcal{Q}[\widehat{\rho}_d]] /
\mathcal{Q}[\mathcal{A}_\rho[\widehat{\rho}_d]]\right]$. -/
noncomputable def moistureRestriction {N_j N_k : ℕ}
    (Vc : ι → Fin N_k → ℝ) (VcTilde : ι → Fin (N_k + 1) → ℝ)
    (Vf : ι → Fin N_k → Fin N_j → ℝ) (VfTilde : ι → Fin (N_k + 1) → Fin N_j → ℝ)
    (rhoHat : ι → Fin N_k → Fin N_j → ℝ) :
    (ι → Fin (N_k + 1) → Fin N_j → ℝ) →ₗ[ℝ] (ι → Fin (N_k + 1) → ℝ) where
  toFun mHat := unShiftMixingRatioOp N_k (fun i k =>
    densityRestriction VcTilde VfTilde (fineMoistDensity Vf VfTilde rhoHat mHat) i k /
      shiftedDensityOp Vc VcTilde (densityRestriction Vc Vf rhoHat) i k)
  map_add' m₁ m₂ := by
    have harg : (fun i k => densityRestriction VcTilde VfTilde
        (fineMoistDensity Vf VfTilde rhoHat (m₁ + m₂)) i k /
        shiftedDensityOp Vc VcTilde (densityRestriction Vc Vf rhoHat) i k) =
        (fun i k => densityRestriction VcTilde VfTilde (fineMoistDensity Vf VfTilde rhoHat m₁)
          i k / shiftedDensityOp Vc VcTilde (densityRestriction Vc Vf rhoHat) i k) +
        (fun i k => densityRestriction VcTilde VfTilde (fineMoistDensity Vf VfTilde rhoHat m₂)
          i k / shiftedDensityOp Vc VcTilde (densityRestriction Vc Vf rhoHat) i k) := by
      ext i k; rw [fineMoistDensity_add, map_add]; simp only [Pi.add_apply, add_div]
    rw [harg, map_add]
  map_smul' c m := by
    have harg : (fun i k => densityRestriction VcTilde VfTilde
        (fineMoistDensity Vf VfTilde rhoHat (c • m)) i k /
        shiftedDensityOp Vc VcTilde (densityRestriction Vc Vf rhoHat) i k) =
        c • (fun i k => densityRestriction VcTilde VfTilde
          (fineMoistDensity Vf VfTilde rhoHat m) i k /
          shiftedDensityOp Vc VcTilde (densityRestriction Vc Vf rhoHat) i k) := by
      ext i k; rw [fineMoistDensity_smul, map_smul]; simp only [Pi.smul_apply, smul_eq_mul,
        mul_div_assoc]
    rw [harg, map_smul]; rfl

theorem moistureRestriction_def {N_j N_k : ℕ}
    (Vc : ι → Fin N_k → ℝ) (VcTilde : ι → Fin (N_k + 1) → ℝ)
    (Vf : ι → Fin N_k → Fin N_j → ℝ) (VfTilde : ι → Fin (N_k + 1) → Fin N_j → ℝ)
    (rhoHat : ι → Fin N_k → Fin N_j → ℝ) :
    (moistureRestriction Vc VcTilde Vf VfTilde rhoHat :
      (ι → Fin (N_k + 1) → Fin N_j → ℝ) → (ι → Fin (N_k + 1) → ℝ)) =
      fun mHat => unShiftMixingRatioOp N_k (fun i k =>
        densityRestriction VcTilde VfTilde (fineMoistDensity Vf VfTilde rhoHat mHat) i k /
          shiftedDensityOp Vc VcTilde (densityRestriction Vc Vf rhoHat) i k) := by rfl

theorem moistureRestriction_apply {N_j N_k : ℕ}
    (Vc : ι → Fin N_k → ℝ) (VcTilde : ι → Fin (N_k + 1) → ℝ)
    (Vf : ι → Fin N_k → Fin N_j → ℝ) (VfTilde : ι → Fin (N_k + 1) → Fin N_j → ℝ)
    (rhoHat : ι → Fin N_k → Fin N_j → ℝ) (mHat : ι → Fin (N_k + 1) → Fin N_j → ℝ)
    (i : ι) (k : Fin (N_k + 1)) :
    moistureRestriction Vc VcTilde Vf VfTilde rhoHat mHat i k =
      unShiftMixingRatioOp N_k (fun i' k' =>
        densityRestriction VcTilde VfTilde (fun i'' k'' j =>
          shiftMixingRatioOp N_k (fun (ij : ι × Fin N_j) r => mHat ij.1 r ij.2) (i'', j) k'' *
            shiftedDensityOp (fun (ij : ι × Fin N_j) r => Vf ij.1 r ij.2)
              (fun (ij : ι × Fin N_j) r => VfTilde ij.1 r ij.2)
              (fun (ij : ι × Fin N_j) r => rhoHat ij.1 r ij.2) (i'', j) k'') i' k' /
          shiftedDensityOp Vc VcTilde (densityRestriction Vc Vf rhoHat) i' k') i k := by
  rw [moistureRestriction_def]; rfl

/-- Moisture mixing ratio identification operator $\mathcal{I}_m$ (Section 4.5,
Eq. (43) at `main.tex:703-705`): $\mathcal{I}_m[m_r] = \mathcal{M}^{-1}\left[
\mathcal{I}_\rho[\mathcal{M}[m_r] \times \mathcal{Q}[\rho_d]] /
\mathcal{Q}[\widehat{\rho}_d]\right]$, where $\widehat{\rho}_d$ is typically
$\mathcal{B}_\rho[\rho_d]$ or $\mathcal{I}_\rho[\rho_d]$. -/
noncomputable def moistureIdentification (N_j : ℕ) {N_k : ℕ}
    (Vc : ι → Fin N_k → ℝ) (VcTilde : ι → Fin (N_k + 1) → ℝ)
    (Vf : ι → Fin N_k → Fin N_j → ℝ) (VfTilde : ι → Fin (N_k + 1) → Fin N_j → ℝ)
    (rho_d : ι → Fin N_k → ℝ) (rhoHat_d : ι → Fin N_k → Fin N_j → ℝ) :
    (ι → Fin (N_k + 1) → ℝ) →ₗ[ℝ] (ι → Fin (N_k + 1) → Fin N_j → ℝ) where
  toFun m i k j :=
    unShiftMixingRatioOp N_k (fun (ij : ι × Fin N_j) k' =>
      densityIdentification N_j VcTilde VfTilde
        (coarseMoistDensity Vc VcTilde rho_d m) ij.1 k' ij.2 /
        shiftedDensityOp (fun (ij' : ι × Fin N_j) r => Vf ij'.1 r ij'.2)
          (fun (ij' : ι × Fin N_j) r => VfTilde ij'.1 r ij'.2)
          (fun (ij' : ι × Fin N_j) r => rhoHat_d ij'.1 r ij'.2) ij k') (i, j) k
  map_add' m₁ m₂ := by
    let den : (ι × Fin N_j) → Fin (N_k + 1) → ℝ := fun ij k' =>
      shiftedDensityOp (fun ij' r => Vf ij'.1 r ij'.2) (fun ij' r => VfTilde ij'.1 r ij'.2)
        (fun ij' r => rhoHat_d ij'.1 r ij'.2) ij k'
    have harg : (fun (ij : ι × Fin N_j) k' => densityIdentification N_j VcTilde VfTilde
        (coarseMoistDensity Vc VcTilde rho_d (m₁ + m₂)) ij.1 k' ij.2 / den ij k') =
        (fun ij k' => densityIdentification N_j VcTilde VfTilde
          (coarseMoistDensity Vc VcTilde rho_d m₁) ij.1 k' ij.2 / den ij k') +
        (fun ij k' => densityIdentification N_j VcTilde VfTilde
          (coarseMoistDensity Vc VcTilde rho_d m₂) ij.1 k' ij.2 / den ij k') := by
      ext ij k'; rw [coarseMoistDensity_add, map_add]; simp only [Pi.add_apply, add_div]
    ext i k j; rw [harg, map_add]; rfl
  map_smul' c m := by
    let den : (ι × Fin N_j) → Fin (N_k + 1) → ℝ := fun ij k' =>
      shiftedDensityOp (fun ij' r => Vf ij'.1 r ij'.2) (fun ij' r => VfTilde ij'.1 r ij'.2)
        (fun ij' r => rhoHat_d ij'.1 r ij'.2) ij k'
    have harg : (fun (ij : ι × Fin N_j) k' => densityIdentification N_j VcTilde VfTilde
        (coarseMoistDensity Vc VcTilde rho_d (c • m)) ij.1 k' ij.2 / den ij k') =
        c • (fun ij k' => densityIdentification N_j VcTilde VfTilde
          (coarseMoistDensity Vc VcTilde rho_d m) ij.1 k' ij.2 / den ij k') := by
      ext ij k'; rw [coarseMoistDensity_smul, map_smul]; simp only [Pi.smul_apply, smul_eq_mul,
        mul_div_assoc]
    ext i k j; rw [harg, map_smul]; rfl

theorem moistureIdentification_def (N_j : ℕ) {N_k : ℕ}
    (Vc : ι → Fin N_k → ℝ) (VcTilde : ι → Fin (N_k + 1) → ℝ)
    (Vf : ι → Fin N_k → Fin N_j → ℝ) (VfTilde : ι → Fin (N_k + 1) → Fin N_j → ℝ)
    (rho_d : ι → Fin N_k → ℝ) (rhoHat_d : ι → Fin N_k → Fin N_j → ℝ) :
    (moistureIdentification N_j Vc VcTilde Vf VfTilde rho_d rhoHat_d :
      (ι → Fin (N_k + 1) → ℝ) → (ι → Fin (N_k + 1) → Fin N_j → ℝ)) =
      fun m i k j => unShiftMixingRatioOp N_k (fun (ij : ι × Fin N_j) k' =>
        densityIdentification N_j VcTilde VfTilde
          (coarseMoistDensity Vc VcTilde rho_d m) ij.1 k' ij.2 /
          shiftedDensityOp (fun (ij' : ι × Fin N_j) r => Vf ij'.1 r ij'.2)
            (fun (ij' : ι × Fin N_j) r => VfTilde ij'.1 r ij'.2)
            (fun (ij' : ι × Fin N_j) r => rhoHat_d ij'.1 r ij'.2) ij k') (i, j) k := by rfl

theorem moistureIdentification_apply (N_j : ℕ) {N_k : ℕ}
    (Vc : ι → Fin N_k → ℝ) (VcTilde : ι → Fin (N_k + 1) → ℝ)
    (Vf : ι → Fin N_k → Fin N_j → ℝ) (VfTilde : ι → Fin (N_k + 1) → Fin N_j → ℝ)
    (rho_d : ι → Fin N_k → ℝ) (rhoHat_d : ι → Fin N_k → Fin N_j → ℝ)
    (m : ι → Fin (N_k + 1) → ℝ) (i : ι) (k : Fin (N_k + 1)) (j : Fin N_j) :
    moistureIdentification N_j Vc VcTilde Vf VfTilde rho_d rhoHat_d m i k j =
      unShiftMixingRatioOp N_k (fun (ij : ι × Fin N_j) k' =>
        densityIdentification N_j VcTilde VfTilde (fun i' k'' =>
          shiftMixingRatioOp N_k m i' k'' * shiftedDensityOp Vc VcTilde rho_d i' k'')
          ij.1 k' ij.2 /
          shiftedDensityOp (fun (ij' : ι × Fin N_j) r => Vf ij'.1 r ij'.2)
            (fun (ij' : ι × Fin N_j) r => VfTilde ij'.1 r ij'.2)
            (fun (ij' : ι × Fin N_j) r => rhoHat_d ij'.1 r ij'.2) ij k') (i, j) k := by
  rw [moistureIdentification_def]; rfl

/-- Initial moisture prolongation operator $\mathcal{B}_m^\dagger$ (Section 4.5,
Eq. (45) at `main.tex:723-726`): $\mathcal{B}_m^\dagger[m_r] = \mathcal{R}_\theta[m_r] -
\mathcal{I}_m[\mathcal{A}_m[\mathcal{R}_\theta[m_r]]] + \mathcal{I}_m[m_r]$. -/
noncomputable def moistureProlongationRaw (N_j : ℕ) {N_k : ℕ}
    (Vc : ι → Fin N_k → ℝ) (VcTilde : ι → Fin (N_k + 1) → ℝ)
    (Vf : ι → Fin N_k → Fin N_j → ℝ) (VfTilde : ι → Fin (N_k + 1) → Fin N_j → ℝ)
    (rho_d : ι → Fin N_k → ℝ) (rhoHat_d : ι → Fin N_k → Fin N_j → ℝ)
    (R_theta : (ι → Fin (N_k + 1) → ℝ) →ₗ[ℝ] (ι → Fin (N_k + 1) → Fin N_j → ℝ)) :
    (ι → Fin (N_k + 1) → ℝ) →ₗ[ℝ] (ι → Fin (N_k + 1) → Fin N_j → ℝ) :=
  recoveryProlongation (moistureRestriction Vc VcTilde Vf VfTilde rhoHat_d)
    (moistureIdentification N_j Vc VcTilde Vf VfTilde rho_d rhoHat_d) R_theta

theorem moistureProlongationRaw_def (N_j : ℕ) {N_k : ℕ}
    (Vc : ι → Fin N_k → ℝ) (VcTilde : ι → Fin (N_k + 1) → ℝ)
    (Vf : ι → Fin N_k → Fin N_j → ℝ) (VfTilde : ι → Fin (N_k + 1) → Fin N_j → ℝ)
    (rho_d : ι → Fin N_k → ℝ) (rhoHat_d : ι → Fin N_k → Fin N_j → ℝ)
    (R_theta : (ι → Fin (N_k + 1) → ℝ) →ₗ[ℝ] (ι → Fin (N_k + 1) → Fin N_j → ℝ)) :
    moistureProlongationRaw N_j Vc VcTilde Vf VfTilde rho_d rhoHat_d R_theta =
      recoveryProlongation (moistureRestriction Vc VcTilde Vf VfTilde rhoHat_d)
        (moistureIdentification N_j Vc VcTilde Vf VfTilde rho_d rhoHat_d) R_theta := by rfl

@[simp]
theorem moistureProlongationRaw_apply (N_j : ℕ) {N_k : ℕ}
    (Vc : ι → Fin N_k → ℝ) (VcTilde : ι → Fin (N_k + 1) → ℝ)
    (Vf : ι → Fin N_k → Fin N_j → ℝ) (VfTilde : ι → Fin (N_k + 1) → Fin N_j → ℝ)
    (rho_d : ι → Fin N_k → ℝ) (rhoHat_d : ι → Fin N_k → Fin N_j → ℝ)
    (R_theta : (ι → Fin (N_k + 1) → ℝ) →ₗ[ℝ] (ι → Fin (N_k + 1) → Fin N_j → ℝ))
    (m : ι → Fin (N_k + 1) → ℝ) (i : ι) (k : Fin (N_k + 1)) (j : Fin N_j) :
    moistureProlongationRaw N_j Vc VcTilde Vf VfTilde rho_d rhoHat_d R_theta m i k j =
      R_theta m i k j -
        moistureIdentification N_j Vc VcTilde Vf VfTilde rho_d rhoHat_d
          (moistureRestriction Vc VcTilde Vf VfTilde rhoHat_d (R_theta m)) i k j +
        moistureIdentification N_j Vc VcTilde Vf VfTilde rho_d rhoHat_d m i k j := by
  rw [moistureProlongationRaw_def]; rfl

/-- Modified moisture prolongation operator $\mathcal{B}_m$ (Section 4.5,
Eq. (46) and `main.tex:739`): $\mathcal{B}_m[m_r] = (1 - \lambda)
\mathcal{B}_m^\dagger[m_r] + \lambda \mathcal{I}_m[m_r]$. -/
noncomputable def moistureProlongation (N_j : ℕ) {N_k : ℕ}
    (Vc : ι → Fin N_k → ℝ) (VcTilde : ι → Fin (N_k + 1) → ℝ)
    (Vf : ι → Fin N_k → Fin N_j → ℝ) (VfTilde : ι → Fin (N_k + 1) → Fin N_j → ℝ)
    (rho_d : ι → Fin N_k → ℝ) (rhoHat_d : ι → Fin N_k → Fin N_j → ℝ)
    (R_theta : (ι → Fin (N_k + 1) → ℝ) →ₗ[ℝ] (ι → Fin (N_k + 1) → Fin N_j → ℝ))
    (lam : ι → Fin (N_k + 1) → ℝ) :
    (ι → Fin (N_k + 1) → ℝ) →ₗ[ℝ] (ι → Fin (N_k + 1) → Fin N_j → ℝ) where
  toFun m i k j := (1 - lam i k) *
      moistureProlongationRaw N_j Vc VcTilde Vf VfTilde rho_d rhoHat_d R_theta m i k j +
    lam i k * moistureIdentification N_j Vc VcTilde Vf VfTilde rho_d rhoHat_d m i k j
  map_add' m₁ m₂ := by ext i k j; simp only [Pi.add_apply, map_add]; ring
  map_smul' c m := by
    ext i k j; simp only [Pi.smul_apply, smul_eq_mul, map_smul, RingHom.id_apply]; ring

theorem moistureProlongation_def (N_j : ℕ) {N_k : ℕ}
    (Vc : ι → Fin N_k → ℝ) (VcTilde : ι → Fin (N_k + 1) → ℝ)
    (Vf : ι → Fin N_k → Fin N_j → ℝ) (VfTilde : ι → Fin (N_k + 1) → Fin N_j → ℝ)
    (rho_d : ι → Fin N_k → ℝ) (rhoHat_d : ι → Fin N_k → Fin N_j → ℝ)
    (R_theta : (ι → Fin (N_k + 1) → ℝ) →ₗ[ℝ] (ι → Fin (N_k + 1) → Fin N_j → ℝ))
    (lam : ι → Fin (N_k + 1) → ℝ) :
    (moistureProlongation N_j Vc VcTilde Vf VfTilde rho_d rhoHat_d R_theta lam :
      (ι → Fin (N_k + 1) → ℝ) → (ι → Fin (N_k + 1) → Fin N_j → ℝ)) = fun m i k j =>
        (1 - lam i k) *
            moistureProlongationRaw N_j Vc VcTilde Vf VfTilde rho_d rhoHat_d R_theta m i k j +
          lam i k * moistureIdentification N_j Vc VcTilde Vf VfTilde rho_d rhoHat_d m i k j := by
  rfl

@[simp]
theorem moistureProlongation_apply (N_j : ℕ) {N_k : ℕ}
    (Vc : ι → Fin N_k → ℝ) (VcTilde : ι → Fin (N_k + 1) → ℝ)
    (Vf : ι → Fin N_k → Fin N_j → ℝ) (VfTilde : ι → Fin (N_k + 1) → Fin N_j → ℝ)
    (rho_d : ι → Fin N_k → ℝ) (rhoHat_d : ι → Fin N_k → Fin N_j → ℝ)
    (R_theta : (ι → Fin (N_k + 1) → ℝ) →ₗ[ℝ] (ι → Fin (N_k + 1) → Fin N_j → ℝ))
    (lam : ι → Fin (N_k + 1) → ℝ) (m : ι → Fin (N_k + 1) → ℝ)
    (i : ι) (k : Fin (N_k + 1)) (j : Fin N_j) :
    moistureProlongation N_j Vc VcTilde Vf VfTilde rho_d rhoHat_d R_theta lam m i k j =
      (1 - lam i k) *
          moistureProlongationRaw N_j Vc VcTilde Vf VfTilde rho_d rhoHat_d R_theta m i k j +
        lam i k * moistureIdentification N_j Vc VcTilde Vf VfTilde rho_d rhoHat_d m i k j := by
  rw [moistureProlongation_def]

/-- Expanded formula (Eq. (46)): $\mathcal{B}_m[m_r] = (1 - \lambda)
\mathcal{R}_\theta[m_r] - (1 - \lambda)\mathcal{I}_m[\mathcal{A}_m[\mathcal{R}_\theta[m_r]]] +
\mathcal{I}_m[m_r]$. -/
theorem moistureProlongation_apply_expanded (N_j : ℕ) {N_k : ℕ}
    (Vc : ι → Fin N_k → ℝ) (VcTilde : ι → Fin (N_k + 1) → ℝ)
    (Vf : ι → Fin N_k → Fin N_j → ℝ) (VfTilde : ι → Fin (N_k + 1) → Fin N_j → ℝ)
    (rho_d : ι → Fin N_k → ℝ) (rhoHat_d : ι → Fin N_k → Fin N_j → ℝ)
    (R_theta : (ι → Fin (N_k + 1) → ℝ) →ₗ[ℝ] (ι → Fin (N_k + 1) → Fin N_j → ℝ))
    (lam : ι → Fin (N_k + 1) → ℝ) (m : ι → Fin (N_k + 1) → ℝ)
    (i : ι) (k : Fin (N_k + 1)) (j : Fin N_j) :
    moistureProlongation N_j Vc VcTilde Vf VfTilde rho_d rhoHat_d R_theta lam m i k j =
      (1 - lam i k) * R_theta m i k j -
        (1 - lam i k) * moistureIdentification N_j Vc VcTilde Vf VfTilde rho_d rhoHat_d
          (moistureRestriction Vc VcTilde Vf VfTilde rhoHat_d (R_theta m)) i k j +
        moistureIdentification N_j Vc VcTilde Vf VfTilde rho_d rhoHat_d m i k j := by
  simp only [moistureProlongation_apply, moistureProlongationRaw_apply]; ring

end MoistureOperators

section ReversibilityAndConsistency

variable {ι : Type*}

/-- Simple reversibility of moisture operators (Requirement 1, `main.tex:707`) when
fine dry density `rhoHat_d` restricts to `rho_d` (`densityRestriction Vc Vf rhoHat_d = rho_d`). -/
theorem moistureRestriction_identification_of_eq {N_j N_k : ℕ} (hNk : 2 ≤ N_k) (hNj : 0 < N_j)
    {Vc : ι → Fin N_k → ℝ} {VcTilde : ι → Fin (N_k + 1) → ℝ}
    {Vf : ι → Fin N_k → Fin N_j → ℝ} {VfTilde : ι → Fin (N_k + 1) → Fin N_j → ℝ}
    (hVcT : ∀ i k, VcTilde i k ≠ 0) (hVfT : ∀ i k j, VfTilde i k j ≠ 0)
    {rho_d : ι → Fin N_k → ℝ} {rhoHat_d : ι → Fin N_k → Fin N_j → ℝ}
    (hRho : densityRestriction Vc Vf rhoHat_d = rho_d)
    (hQrhoC : ∀ i k, shiftedDensityOp Vc VcTilde rho_d i k ≠ 0)
    (hQrhoF : ∀ i k j, shiftedDensityOp (fun (ij : ι × Fin N_j) r => Vf ij.1 r ij.2)
      (fun (ij : ι × Fin N_j) k' => VfTilde ij.1 k' ij.2)
      (fun (ij : ι × Fin N_j) r => rhoHat_d ij.1 r ij.2) (i, j) k ≠ 0)
    (m : ι → Fin (N_k + 1) → ℝ) :
    moistureRestriction Vc VcTilde Vf VfTilde rhoHat_d
      (moistureIdentification N_j Vc VcTilde Vf VfTilde rho_d rhoHat_d m) = m := by
  ext i k; rw [moistureRestriction_apply]
  have h1 : (fun i' k' j => shiftMixingRatioOp N_k (fun (ij : ι × Fin N_j) r =>
      moistureIdentification N_j Vc VcTilde Vf VfTilde rho_d rhoHat_d m ij.1 r ij.2) (i', j) k' *
      shiftedDensityOp (fun (ij : ι × Fin N_j) r => Vf ij.1 r ij.2)
        (fun (ij : ι × Fin N_j) r => VfTilde ij.1 r ij.2)
        (fun (ij : ι × Fin N_j) r => rhoHat_d ij.1 r ij.2) (i', j) k') =
      densityIdentification N_j VcTilde VfTilde (fun i' k'' =>
        shiftMixingRatioOp N_k m i' k'' * shiftedDensityOp Vc VcTilde rho_d i' k'') := by
    ext i' k' j
    have hm := congrFun (congrFun (shiftMixingRatioOp_unShiftMixingRatioOp hNk
      (fun (ij : ι × Fin N_j) r => densityIdentification N_j VcTilde VfTilde (fun i'' k'' =>
          shiftMixingRatioOp N_k m i'' k'' * shiftedDensityOp Vc VcTilde rho_d i'' k'')
          ij.1 r ij.2 / shiftedDensityOp (fun (ij' : ι × Fin N_j) r => Vf ij'.1 r ij'.2)
            (fun (ij' : ι × Fin N_j) r => VfTilde ij'.1 r ij'.2)
            (fun (ij' : ι × Fin N_j) r => rhoHat_d ij'.1 r ij'.2) ij r)) (i', j)) k'
    have hmf : (fun (ij : ι × Fin N_j) r =>
          moistureIdentification N_j Vc VcTilde Vf VfTilde rho_d rhoHat_d m ij.1 r ij.2) =
        unShiftMixingRatioOp N_k (fun (ij : ι × Fin N_j) r =>
          densityIdentification N_j VcTilde VfTilde (fun i'' k'' =>
            shiftMixingRatioOp N_k m i'' k'' * shiftedDensityOp Vc VcTilde rho_d i'' k'')
            ij.1 r ij.2 / shiftedDensityOp (fun (ij' : ι × Fin N_j) r => Vf ij'.1 r ij'.2)
              (fun (ij' : ι × Fin N_j) r => VfTilde ij'.1 r ij'.2)
              (fun (ij' : ι × Fin N_j) r => rhoHat_d ij'.1 r ij'.2) ij r) := by
      ext ij' r'; exact moistureIdentification_apply ..
    rw [hmf, hm]; exact div_mul_cancel₀ _ (hQrhoF i' k' j)
  rw [h1, hRho, densityRestriction_identification hNj hVcT hVfT]
  have h2 : (fun i' k' => (shiftMixingRatioOp N_k m i' k' * shiftedDensityOp Vc VcTilde rho_d i' k')
      / shiftedDensityOp Vc VcTilde rho_d i' k') = shiftMixingRatioOp N_k m := by
    ext i' k'; exact mul_div_cancel_right₀ _ (hQrhoC i' k')
  rw [h2, unShiftMixingRatioOp_shiftMixingRatioOp hNk]

/-- Requirement 1 (`main.tex:707`): $\mathcal{A}_m[\mathcal{I}_m[m]] = m$ when fine dry density is
$\mathcal{B}_\rho[\rho_d]$ (`densityProlongation`). -/
theorem moistureRestriction_identification {N_j N_k : ℕ} (hNk : 2 ≤ N_k) (hNj : 0 < N_j)
    {Vc : ι → Fin N_k → ℝ} {VcTilde : ι → Fin (N_k + 1) → ℝ}
    {Vf : ι → Fin N_k → Fin N_j → ℝ} {VfTilde : ι → Fin (N_k + 1) → Fin N_j → ℝ}
    (hVc : ∀ i r, Vc i r ≠ 0) (hVf : ∀ i r j, Vf i r j ≠ 0)
    (hVcT : ∀ i k, VcTilde i k ≠ 0) (hVfT : ∀ i k j, VfTilde i k j ≠ 0)
    (R_rho : (ι → Fin N_k → ℝ) →ₗ[ℝ] (ι → Fin N_k → Fin N_j → ℝ)) {rho_d : ι → Fin N_k → ℝ}
    (hQrhoC : ∀ i k, shiftedDensityOp Vc VcTilde rho_d i k ≠ 0)
    (hQrhoF : ∀ i k j, shiftedDensityOp (fun (ij : ι × Fin N_j) r => Vf ij.1 r ij.2)
      (fun (ij : ι × Fin N_j) k' => VfTilde ij.1 k' ij.2)
      (fun (ij : ι × Fin N_j) r => densityProlongation N_j Vc Vf R_rho rho_d ij.1 r ij.2)
      (i, j) k ≠ 0) (m : ι → Fin (N_k + 1) → ℝ) :
    moistureRestriction Vc VcTilde Vf VfTilde (densityProlongation N_j Vc Vf R_rho rho_d)
      (moistureIdentification N_j Vc VcTilde Vf VfTilde rho_d
        (densityProlongation N_j Vc Vf R_rho rho_d) m) = m :=
  moistureRestriction_identification_of_eq hNk hNj hVcT hVfT
    (densityRestriction_prolongation hNj hVc hVf R_rho rho_d) hQrhoC hQrhoF m

/-- Property 1 for $\mathcal{B}_m^\dagger$:
$\mathcal{A}_m[\mathcal{B}_m^\dagger[m]] = m$. -/
theorem moistureRestriction_prolongationRaw {N_j N_k : ℕ} (hNk : 2 ≤ N_k) (hNj : 0 < N_j)
    {Vc : ι → Fin N_k → ℝ} {VcTilde : ι → Fin (N_k + 1) → ℝ}
    {Vf : ι → Fin N_k → Fin N_j → ℝ} {VfTilde : ι → Fin (N_k + 1) → Fin N_j → ℝ}
    (hVcT : ∀ i k, VcTilde i k ≠ 0) (hVfT : ∀ i k j, VfTilde i k j ≠ 0)
    {rho_d : ι → Fin N_k → ℝ} {rhoHat_d : ι → Fin N_k → Fin N_j → ℝ}
    (hRho : densityRestriction Vc Vf rhoHat_d = rho_d)
    (hQrhoC : ∀ i k, shiftedDensityOp Vc VcTilde rho_d i k ≠ 0)
    (hQrhoF : ∀ i k j, shiftedDensityOp (fun (ij : ι × Fin N_j) r => Vf ij.1 r ij.2)
      (fun (ij : ι × Fin N_j) k' => VfTilde ij.1 k' ij.2)
      (fun (ij : ι × Fin N_j) r => rhoHat_d ij.1 r ij.2) (i, j) k ≠ 0)
    (R_theta : (ι → Fin (N_k + 1) → ℝ) →ₗ[ℝ] (ι → Fin (N_k + 1) → Fin N_j → ℝ))
    (m : ι → Fin (N_k + 1) → ℝ) :
    moistureRestriction Vc VcTilde Vf VfTilde rhoHat_d
      (moistureProlongationRaw N_j Vc VcTilde Vf VfTilde rho_d rhoHat_d R_theta m) = m :=
  recoveryProlongation_reversibility
    (moistureRestriction_identification_of_eq hNk hNj hVcT hVfT hRho hQrhoC hQrhoF) R_theta m

/-- Boundary-coupled vertical scaling commutation for `moistureRestriction`: a weight `lam`
constant across coupled boundary levels `0, 1` and `N_k - 1, N_k` pulls out of $\mathcal{A}_m$.
-/
theorem moistureRestriction_mul_col {N_j N_k : ℕ} (hNk : 2 ≤ N_k)
    (Vc : ι → Fin N_k → ℝ) (VcTilde : ι → Fin (N_k + 1) → ℝ)
    (Vf : ι → Fin N_k → Fin N_j → ℝ) (VfTilde : ι → Fin (N_k + 1) → Fin N_j → ℝ)
    (rhoHat : ι → Fin N_k → Fin N_j → ℝ) (lam : ι → Fin (N_k + 1) → ℝ)
    (hlam0 : ∀ i, lam i ⟨0, Nat.succ_pos N_k⟩ = lam i ⟨1, by omega⟩)
    (hlamN : ∀ i, lam i ⟨N_k - 1, by omega⟩ = lam i ⟨N_k, Nat.lt_succ_self N_k⟩)
    (mHat : ι → Fin (N_k + 1) → Fin N_j → ℝ) :
    moistureRestriction Vc VcTilde Vf VfTilde rhoHat (fun i k j => lam i k * mHat i k j) =
      fun i k => lam i k * moistureRestriction Vc VcTilde Vf VfTilde rhoHat mHat i k := by
  ext i k; rw [moistureRestriction_apply, moistureRestriction_apply]
  have hm :
      (fun i' k' => densityRestriction VcTilde VfTilde (fun i'' k'' j =>
        shiftMixingRatioOp N_k (fun (ij : ι × Fin N_j) r => lam ij.1 r * mHat ij.1 r ij.2)
          (i'', j) k'' * shiftedDensityOp (fun (ij : ι × Fin N_j) r => Vf ij.1 r ij.2)
          (fun (ij : ι × Fin N_j) r => VfTilde ij.1 r ij.2)
          (fun (ij : ι × Fin N_j) r => rhoHat ij.1 r ij.2) (i'', j) k'') i' k' /
        shiftedDensityOp Vc VcTilde (densityRestriction Vc Vf rhoHat) i' k') =
      fun i' k' => lam i' k' * (densityRestriction VcTilde VfTilde (fun i'' k'' j =>
        shiftMixingRatioOp N_k (fun (ij : ι × Fin N_j) r => mHat ij.1 r ij.2) (i'', j) k'' *
          shiftedDensityOp (fun (ij : ι × Fin N_j) r => Vf ij.1 r ij.2)
            (fun (ij : ι × Fin N_j) r => VfTilde ij.1 r ij.2)
            (fun (ij : ι × Fin N_j) r => rhoHat ij.1 r ij.2) (i'', j) k'') i' k' /
        shiftedDensityOp Vc VcTilde (densityRestriction Vc Vf rhoHat) i' k') := by
    ext i' k'
    have hsm : ∀ j, shiftMixingRatioOp N_k
        (fun (ij : ι × Fin N_j) r => lam ij.1 r * mHat ij.1 r ij.2) (i', j) k' =
        lam i' k' * shiftMixingRatioOp N_k (fun (ij : ι × Fin N_j) r => mHat ij.1 r ij.2)
          (i', j) k' := fun j =>
      shiftMixingRatioOp_mul_col (fun (ij : ι × Fin N_j) => lam ij.1) (fun _ ij => hlam0 ij.1)
        (fun _ ij => hlamN ij.1) _ (i', j) k'
    rw [densityRestriction_apply, densityRestriction_apply]
    simp_rw [hsm, mul_assoc, ← Finset.mul_sum]; ring
  rw [hm]; exact unShiftMixingRatioOp_mul_col lam (fun _ => hlam0) (fun _ => hlamN) _ i k

/-- Property 1 for $\mathcal{B}_m$ when $\lambda$ is constant across vertically coupled boundary
levels (`lam i 0 = lam i 1` and `lam i (N_k - 1) = lam i N_k`). -/
theorem moistureRestriction_prolongation_of_col_const {N_j N_k : ℕ} (hNk : 2 ≤ N_k) (hNj : 0 < N_j)
    {Vc : ι → Fin N_k → ℝ} {VcTilde : ι → Fin (N_k + 1) → ℝ}
    {Vf : ι → Fin N_k → Fin N_j → ℝ} {VfTilde : ι → Fin (N_k + 1) → Fin N_j → ℝ}
    (hVcT : ∀ i k, VcTilde i k ≠ 0) (hVfT : ∀ i k j, VfTilde i k j ≠ 0)
    {rho_d : ι → Fin N_k → ℝ} {rhoHat_d : ι → Fin N_k → Fin N_j → ℝ}
    (hRho : densityRestriction Vc Vf rhoHat_d = rho_d)
    (hQrhoC : ∀ i k, shiftedDensityOp Vc VcTilde rho_d i k ≠ 0)
    (hQrhoF : ∀ i k j, shiftedDensityOp (fun (ij : ι × Fin N_j) r => Vf ij.1 r ij.2)
      (fun (ij : ι × Fin N_j) k' => VfTilde ij.1 k' ij.2)
      (fun (ij : ι × Fin N_j) r => rhoHat_d ij.1 r ij.2) (i, j) k ≠ 0)
    (R_theta : (ι → Fin (N_k + 1) → ℝ) →ₗ[ℝ] (ι → Fin (N_k + 1) → Fin N_j → ℝ))
    {lam : ι → Fin (N_k + 1) → ℝ}
    (hlam0 : ∀ i, lam i ⟨0, Nat.succ_pos N_k⟩ = lam i ⟨1, by omega⟩)
    (hlamN : ∀ i, lam i ⟨N_k - 1, by omega⟩ = lam i ⟨N_k, Nat.lt_succ_self N_k⟩)
    (m : ι → Fin (N_k + 1) → ℝ) :
    moistureRestriction Vc VcTilde Vf VfTilde rhoHat_d
      (moistureProlongation N_j Vc VcTilde Vf VfTilde rho_d rhoHat_d R_theta lam m) = m := by
  have hsplit : moistureProlongation N_j Vc VcTilde Vf VfTilde rho_d rhoHat_d R_theta lam m =
      (fun i k j => (1 - lam i k) *
        moistureProlongationRaw N_j Vc VcTilde Vf VfTilde rho_d rhoHat_d R_theta m i k j) +
      (fun i k j => lam i k *
        moistureIdentification N_j Vc VcTilde Vf VfTilde rho_d rhoHat_d m i k j) := by
    ext i k j; exact moistureProlongation_apply ..
  rw [hsplit, LinearMap.map_add,
    moistureRestriction_mul_col hNk Vc VcTilde Vf VfTilde rhoHat_d (fun i k => 1 - lam i k)
      (fun i => congrArg (1 - ·) (hlam0 i)) (fun i => congrArg (1 - ·) (hlamN i)),
    moistureRestriction_mul_col hNk Vc VcTilde Vf VfTilde rhoHat_d lam hlam0 hlamN,
    moistureRestriction_prolongationRaw hNk hNj hVcT hVfT hRho hQrhoC hQrhoF R_theta m,
    moistureRestriction_identification_of_eq hNk hNj hVcT hVfT hRho hQrhoC hQrhoF m]
  ext i k; dsimp only [Pi.add_apply]; ring

/-- Pointwise interior vertical scaling commutation for `moistureRestriction`: at every strictly
interior level $0 < k < N_k$, an arbitrary vertical weight `lam` pulls out of $\mathcal{A}_m$. -/
theorem moistureRestriction_mul_col_int {N_j N_k : ℕ}
    (Vc : ι → Fin N_k → ℝ) (VcTilde : ι → Fin (N_k + 1) → ℝ)
    (Vf : ι → Fin N_k → Fin N_j → ℝ) (VfTilde : ι → Fin (N_k + 1) → Fin N_j → ℝ)
    (rhoHat : ι → Fin N_k → Fin N_j → ℝ) (lam : ι → Fin (N_k + 1) → ℝ)
    (mHat : ι → Fin (N_k + 1) → Fin N_j → ℝ) {i : ι} {k : Fin (N_k + 1)}
    (hk0 : 0 < k.val) (hkN : k.val < N_k) :
    moistureRestriction Vc VcTilde Vf VfTilde rhoHat
        (fun i' k' j => lam i' k' * mHat i' k' j) i k =
      lam i k * moistureRestriction Vc VcTilde Vf VfTilde rhoHat mHat i k := by
  rw [moistureRestriction_apply, moistureRestriction_apply,
    unShiftMixingRatioOp_int_k _ i hk0 hkN, unShiftMixingRatioOp_int_k _ i hk0 hkN]
  simp only [densityRestriction_apply]
  have hsm : ∀ j : Fin N_j,
      shiftMixingRatioOp N_k (fun (ij : ι × Fin N_j) r => lam ij.1 r * mHat ij.1 r ij.2)
          (i, j) k =
        lam i k * shiftMixingRatioOp N_k (fun (ij : ι × Fin N_j) r => mHat ij.1 r ij.2)
          (i, j) k := by
    intro j
    rw [shiftMixingRatioOp_int_k _ (i, j) hk0 hkN, shiftMixingRatioOp_int_k _ (i, j) hk0 hkN]
  simp_rw [hsm, mul_assoc, ← Finset.mul_sum]
  ring

/-- Interior Property 1 (reversibility) for $\mathcal{B}_m$: at every strictly interior level
$0 < k < N_k$, $\mathcal{A}_m[\mathcal{B}_m[m]]|_i^k = m|_i^k$ holds unconditionally for any
vertically varying limiter $\lambda$. -/
theorem moistureRestriction_prolongation_int {N_j N_k : ℕ} (hNj : 0 < N_j)
    {Vc : ι → Fin N_k → ℝ} {VcTilde : ι → Fin (N_k + 1) → ℝ}
    {Vf : ι → Fin N_k → Fin N_j → ℝ} {VfTilde : ι → Fin (N_k + 1) → Fin N_j → ℝ}
    (hVcT : ∀ i k, VcTilde i k ≠ 0) (hVfT : ∀ i k j, VfTilde i k j ≠ 0)
    {rho_d : ι → Fin N_k → ℝ} {rhoHat_d : ι → Fin N_k → Fin N_j → ℝ}
    (hRho : densityRestriction Vc Vf rhoHat_d = rho_d)
    (hQrhoC : ∀ i k, shiftedDensityOp Vc VcTilde rho_d i k ≠ 0)
    (hQrhoF : ∀ i k j, shiftedDensityOp (fun (ij : ι × Fin N_j) r => Vf ij.1 r ij.2)
      (fun (ij : ι × Fin N_j) k' => VfTilde ij.1 k' ij.2)
      (fun (ij : ι × Fin N_j) r => rhoHat_d ij.1 r ij.2) (i, j) k ≠ 0)
    (R_theta : (ι → Fin (N_k + 1) → ℝ) →ₗ[ℝ] (ι → Fin (N_k + 1) → Fin N_j → ℝ))
    (lam : ι → Fin (N_k + 1) → ℝ) (m : ι → Fin (N_k + 1) → ℝ)
    {i : ι} {k : Fin (N_k + 1)} (hk0 : 0 < k.val) (hkN : k.val < N_k) :
    moistureRestriction Vc VcTilde Vf VfTilde rhoHat_d
      (moistureProlongation N_j Vc VcTilde Vf VfTilde rho_d rhoHat_d R_theta lam m) i k =
      m i k := by
  have hNk : 2 ≤ N_k := by omega
  have hsplit : moistureProlongation N_j Vc VcTilde Vf VfTilde rho_d rhoHat_d R_theta lam m =
      (fun i' k' j => (1 - lam i' k') *
        moistureProlongationRaw N_j Vc VcTilde Vf VfTilde rho_d rhoHat_d R_theta m i' k' j) +
      (fun i' k' j => lam i' k' *
        moistureIdentification N_j Vc VcTilde Vf VfTilde rho_d rhoHat_d m i' k' j) := by
    ext i' k' j; exact moistureProlongation_apply ..
  rw [hsplit, LinearMap.map_add, Pi.add_apply, Pi.add_apply,
    moistureRestriction_mul_col_int Vc VcTilde Vf VfTilde rhoHat_d (fun i' k' => 1 - lam i' k')
      _ hk0 hkN,
    moistureRestriction_mul_col_int Vc VcTilde Vf VfTilde rhoHat_d lam _ hk0 hkN,
    congrFun (congrFun (moistureRestriction_prolongationRaw hNk hNj hVcT hVfT hRho hQrhoC hQrhoF
      R_theta m) i) k,
    congrFun (congrFun (moistureRestriction_identification_of_eq hNk hNj hVcT hVfT hRho hQrhoC
      hQrhoF m) i) k]
  ring

/-- Constant mixing ratio preservation for $\mathcal{A}_m$ (Property 6, lines 712–715):
$\mathcal{A}_m[C] = C$. -/
theorem moistureRestriction_const {N_j N_k : ℕ}
    {Vc : ι → Fin N_k → ℝ} {VcTilde : ι → Fin (N_k + 1) → ℝ}
    {Vf : ι → Fin N_k → Fin N_j → ℝ} {VfTilde : ι → Fin (N_k + 1) → Fin N_j → ℝ}
    (hVc : ∀ i r, Vc i r ≠ 0) (hVcT : ∀ i k, VcTilde i k ≠ 0)
    (hVfT : ∀ i k j, VfTilde i k j ≠ 0) (rhoHat_d : ι → Fin N_k → Fin N_j → ℝ)
    (hQrho : ∀ i k, shiftedDensityOp Vc VcTilde (densityRestriction Vc Vf rhoHat_d) i k ≠ 0)
    (c : ℝ) :
    moistureRestriction Vc VcTilde Vf VfTilde rhoHat_d (fun _ _ _ => c) = fun _ _ => c := by
  ext i k; rw [moistureRestriction_apply]
  have hM : (fun i' k' j =>
      shiftMixingRatioOp N_k (fun (_ : ι × Fin N_j) (_ : Fin (N_k + 1)) => c) (i', j) k' *
        shiftedDensityOp (fun (ij : ι × Fin N_j) r => Vf ij.1 r ij.2)
          (fun (ij : ι × Fin N_j) r => VfTilde ij.1 r ij.2)
          (fun (ij : ι × Fin N_j) r => rhoHat_d ij.1 r ij.2) (i', j) k') =
      c • fun i' k' j => shiftedDensityOp (fun (ij : ι × Fin N_j) r => Vf ij.1 r ij.2)
        (fun (ij : ι × Fin N_j) k'' => VfTilde ij.1 k'' ij.2)
        (fun (ij : ι × Fin N_j) r => rhoHat_d ij.1 r ij.2) (i', j) k' := by
    ext i' k' j; rw [shiftMixingRatioOp_const]; rfl
  have hdiv : (fun i' k' => densityRestriction VcTilde VfTilde (fun i'' k'' j =>
      shiftMixingRatioOp N_k (fun (_ : ι × Fin N_j) (_ : Fin (N_k + 1)) => c) (i'', j) k'' *
        shiftedDensityOp (fun (ij : ι × Fin N_j) r => Vf ij.1 r ij.2)
          (fun (ij : ι × Fin N_j) r => VfTilde ij.1 r ij.2)
          (fun (ij : ι × Fin N_j) r => rhoHat_d ij.1 r ij.2) (i'', j) k'') i' k' /
      shiftedDensityOp Vc VcTilde (densityRestriction Vc Vf rhoHat_d) i' k') = fun _ _ => c := by
    ext i' k'
    rw [hM, LinearMap.map_smul, ← shiftedDensityOp_comm_densityRestriction Vc VcTilde Vf VfTilde
      hVc hVcT hVfT rhoHat_d]
    dsimp only [Pi.smul_apply, smul_eq_mul]; exact mul_div_cancel_right₀ c (hQrho i' k')
  rw [hdiv, unShiftMixingRatioOp_const]

/-- Constant mixing ratio preservation for $\mathcal{I}_m$ (Property 6): whenever fine shifted
dry density equals $\mathcal{I}_\rho[\mathcal{Q}[\rho_d]]$ and is nonzero,
$\mathcal{I}_m[C] = C$. -/
theorem moistureIdentification_const_of_eq {N_j N_k : ℕ}
    (Vc : ι → Fin N_k → ℝ) (VcTilde : ι → Fin (N_k + 1) → ℝ)
    (Vf : ι → Fin N_k → Fin N_j → ℝ) (VfTilde : ι → Fin (N_k + 1) → Fin N_j → ℝ)
    (rho_d : ι → Fin N_k → ℝ) (rhoHat_d : ι → Fin N_k → Fin N_j → ℝ)
    (hQrhoEq : (fun i k j => shiftedDensityOp (fun (ij : ι × Fin N_j) r => Vf ij.1 r ij.2)
        (fun (ij : ι × Fin N_j) k' => VfTilde ij.1 k' ij.2)
        (fun (ij : ι × Fin N_j) r => rhoHat_d ij.1 r ij.2) (i, j) k) =
      densityIdentification N_j VcTilde VfTilde (shiftedDensityOp Vc VcTilde rho_d))
    (hQrhoF : ∀ i k j, shiftedDensityOp (fun (ij : ι × Fin N_j) r => Vf ij.1 r ij.2)
      (fun (ij : ι × Fin N_j) k' => VfTilde ij.1 k' ij.2)
      (fun (ij : ι × Fin N_j) r => rhoHat_d ij.1 r ij.2) (i, j) k ≠ 0) (c : ℝ) :
    moistureIdentification N_j Vc VcTilde Vf VfTilde rho_d rhoHat_d (fun _ _ => c) =
      fun _ _ _ => c := by
  ext i k j; rw [moistureIdentification_apply]
  have hnum : (fun i' k'' => shiftMixingRatioOp N_k (fun (_ : ι) (_ : Fin (N_k + 1)) => c) i' k'' *
      shiftedDensityOp Vc VcTilde rho_d i' k'') = c • shiftedDensityOp Vc VcTilde rho_d := by
    ext i' k''; rw [shiftMixingRatioOp_const]; rfl
  have hdiv : (fun (ij : ι × Fin N_j) k' => densityIdentification N_j VcTilde VfTilde (fun i' k'' =>
        shiftMixingRatioOp N_k (fun (_ : ι) (_ : Fin (N_k + 1)) => c) i' k'' *
          shiftedDensityOp Vc VcTilde rho_d i' k'') ij.1 k' ij.2 /
        shiftedDensityOp (fun (ij' : ι × Fin N_j) r => Vf ij'.1 r ij'.2)
          (fun (ij' : ι × Fin N_j) r => VfTilde ij'.1 r ij'.2)
          (fun (ij' : ι × Fin N_j) r => rhoHat_d ij'.1 r ij'.2) ij k') = fun _ _ => c := by
    ext ij k'; rw [hnum, LinearMap.map_smul]; simp only [Pi.smul_apply, smul_eq_mul]
    rw [← congrFun (congrFun (congrFun hQrhoEq ij.1) k') ij.2]
    exact mul_div_cancel_right₀ c (hQrhoF ij.1 k' ij.2)
  rw [hdiv, unShiftMixingRatioOp_const]

private theorem shiftedDensityOp_densityIdentification_ne_zero {N_j N_k : ℕ} (hNj : 0 < N_j)
    {Vc : ι → Fin N_k → ℝ} {VcTilde : ι → Fin (N_k + 1) → ℝ}
    {Vf : ι → Fin N_k → Fin N_j → ℝ} {VfTilde : ι → Fin (N_k + 1) → Fin N_j → ℝ}
    (hVf : ∀ i r j, Vf i r j ≠ 0) (hVcT : ∀ i k, VcTilde i k ≠ 0)
    (hVfT : ∀ i k j, VfTilde i k j ≠ 0) {rho_d : ι → Fin N_k → ℝ}
    (hQrhoC : ∀ i k, shiftedDensityOp Vc VcTilde rho_d i k ≠ 0) (i : ι) (k : Fin (N_k + 1))
    (j : Fin N_j) :
    shiftedDensityOp (fun (ij : ι × Fin N_j) r => Vf ij.1 r ij.2)
      (fun (ij : ι × Fin N_j) k' => VfTilde ij.1 k' ij.2)
      (fun (ij : ι × Fin N_j) r => densityIdentification N_j Vc Vf rho_d ij.1 r ij.2)
      (i, j) k ≠ 0 := by
  rw [congrFun (congrFun (congrFun
    (shiftedDensityOp_comm_densityIdentification Vc VcTilde Vf VfTilde hVf hVcT rho_d) i) k) j,
    densityIdentification_apply]
  exact mul_ne_zero
    (div_ne_zero (hVcT i k) (mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hNj)) (hVfT i k j)))
    (hQrhoC i k)

/-- Constant mixing ratio preservation for $\mathcal{I}_m$ (Property 6) when
$\widehat{\rho}_d = \mathcal{I}_\rho[\rho_d]$. -/
theorem moistureIdentification_const {N_j N_k : ℕ} (hNj : 0 < N_j)
    {Vc : ι → Fin N_k → ℝ} {VcTilde : ι → Fin (N_k + 1) → ℝ}
    {Vf : ι → Fin N_k → Fin N_j → ℝ} {VfTilde : ι → Fin (N_k + 1) → Fin N_j → ℝ}
    (hVf : ∀ i r j, Vf i r j ≠ 0) (hVcT : ∀ i k, VcTilde i k ≠ 0)
    (hVfT : ∀ i k j, VfTilde i k j ≠ 0) (rho_d : ι → Fin N_k → ℝ)
    (hQrhoC : ∀ i k, shiftedDensityOp Vc VcTilde rho_d i k ≠ 0) (c : ℝ) :
    moistureIdentification N_j Vc VcTilde Vf VfTilde rho_d
      (densityIdentification N_j Vc Vf rho_d) (fun _ _ => c) = fun _ _ _ => c :=
  moistureIdentification_const_of_eq Vc VcTilde Vf VfTilde rho_d
    (densityIdentification N_j Vc Vf rho_d)
    (shiftedDensityOp_comm_densityIdentification Vc VcTilde Vf VfTilde hVf hVcT rho_d)
    (shiftedDensityOp_densityIdentification_ne_zero hNj hVf hVcT hVfT hQrhoC) c

/-- Constant mixing ratio preservation for $\mathcal{B}_m^\dagger$ (Property 6, line 745):
$\mathcal{B}_m^\dagger[C] = C$. -/
theorem moistureProlongationRaw_const {N_j N_k : ℕ}
    {Vc : ι → Fin N_k → ℝ} {VcTilde : ι → Fin (N_k + 1) → ℝ}
    {Vf : ι → Fin N_k → Fin N_j → ℝ} {VfTilde : ι → Fin (N_k + 1) → Fin N_j → ℝ}
    (hVc : ∀ i r, Vc i r ≠ 0) (hVcT : ∀ i k, VcTilde i k ≠ 0)
    (hVfT : ∀ i k j, VfTilde i k j ≠ 0) (rho_d : ι → Fin N_k → ℝ)
    (rhoHat_d : ι → Fin N_k → Fin N_j → ℝ)
    (hQrho : ∀ i k, shiftedDensityOp Vc VcTilde (densityRestriction Vc Vf rhoHat_d) i k ≠ 0)
    (R_theta : (ι → Fin (N_k + 1) → ℝ) →ₗ[ℝ] (ι → Fin (N_k + 1) → Fin N_j → ℝ))
    {c : ℝ} (hR : R_theta (fun _ _ => c) = fun _ _ _ => c) :
    moistureProlongationRaw N_j Vc VcTilde Vf VfTilde rho_d rhoHat_d R_theta (fun _ _ => c) =
      fun _ _ _ => c :=
  recoveryProlongation_exact_of_reproduction hR
    (moistureRestriction_const hVc hVcT hVfT rhoHat_d hQrho c)

/-- Constant mixing ratio preservation for $\mathcal{B}_m$ with arbitrary limiter $\lambda$
(Property 6, line 748) under $\mathcal{Q}[\widehat{\rho}_d] =
\mathcal{I}_\rho[\mathcal{Q}[\rho_d]]$. -/
theorem moistureProlongation_const_of_eq {N_j N_k : ℕ}
    {Vc : ι → Fin N_k → ℝ} {VcTilde : ι → Fin (N_k + 1) → ℝ}
    {Vf : ι → Fin N_k → Fin N_j → ℝ} {VfTilde : ι → Fin (N_k + 1) → Fin N_j → ℝ}
    (hVc : ∀ i r, Vc i r ≠ 0) (hVcT : ∀ i k, VcTilde i k ≠ 0)
    (hVfT : ∀ i k j, VfTilde i k j ≠ 0) (rho_d : ι → Fin N_k → ℝ)
    (rhoHat_d : ι → Fin N_k → Fin N_j → ℝ)
    (hQrho : ∀ i k, shiftedDensityOp Vc VcTilde (densityRestriction Vc Vf rhoHat_d) i k ≠ 0)
    (hQrhoEq : (fun i k j => shiftedDensityOp (fun (ij : ι × Fin N_j) r => Vf ij.1 r ij.2)
        (fun (ij : ι × Fin N_j) k' => VfTilde ij.1 k' ij.2)
        (fun (ij : ι × Fin N_j) r => rhoHat_d ij.1 r ij.2) (i, j) k) =
      densityIdentification N_j VcTilde VfTilde (shiftedDensityOp Vc VcTilde rho_d))
    (hQrhoF : ∀ i k j, shiftedDensityOp (fun (ij : ι × Fin N_j) r => Vf ij.1 r ij.2)
      (fun (ij : ι × Fin N_j) k' => VfTilde ij.1 k' ij.2)
      (fun (ij : ι × Fin N_j) r => rhoHat_d ij.1 r ij.2) (i, j) k ≠ 0)
    (R_theta : (ι → Fin (N_k + 1) → ℝ) →ₗ[ℝ] (ι → Fin (N_k + 1) → Fin N_j → ℝ))
    (lam : ι → Fin (N_k + 1) → ℝ) {c : ℝ} (hR : R_theta (fun _ _ => c) = fun _ _ _ => c) :
    moistureProlongation N_j Vc VcTilde Vf VfTilde rho_d rhoHat_d R_theta lam (fun _ _ => c) =
      fun _ _ _ => c := by
  ext i k j
  rw [moistureProlongation_apply,
    moistureProlongationRaw_const hVc hVcT hVfT rho_d rhoHat_d hQrho R_theta hR,
    moistureIdentification_const_of_eq Vc VcTilde Vf VfTilde rho_d rhoHat_d hQrhoEq hQrhoF c]
  ring

/-- Constant mixing ratio preservation for $\mathcal{B}_m$ with arbitrary limiter $\lambda$
(Property 6, line 748) when $\widehat{\rho}_d = \mathcal{I}_\rho[\rho_d]$. -/
theorem moistureProlongation_const {N_j N_k : ℕ} (hNj : 0 < N_j)
    {Vc : ι → Fin N_k → ℝ} {VcTilde : ι → Fin (N_k + 1) → ℝ}
    {Vf : ι → Fin N_k → Fin N_j → ℝ} {VfTilde : ι → Fin (N_k + 1) → Fin N_j → ℝ}
    (hVc : ∀ i r, Vc i r ≠ 0) (hVf : ∀ i r j, Vf i r j ≠ 0)
    (hVcT : ∀ i k, VcTilde i k ≠ 0) (hVfT : ∀ i k j, VfTilde i k j ≠ 0)
    (rho_d : ι → Fin N_k → ℝ) (hQrhoC : ∀ i k, shiftedDensityOp Vc VcTilde rho_d i k ≠ 0)
    (R_theta : (ι → Fin (N_k + 1) → ℝ) →ₗ[ℝ] (ι → Fin (N_k + 1) → Fin N_j → ℝ))
    (lam : ι → Fin (N_k + 1) → ℝ) {c : ℝ} (hR : R_theta (fun _ _ => c) = fun _ _ _ => c) :
    moistureProlongation N_j Vc VcTilde Vf VfTilde rho_d
      (densityIdentification N_j Vc Vf rho_d) R_theta lam (fun _ _ => c) = fun _ _ _ => c :=
  moistureProlongation_const_of_eq hVc hVcT hVfT rho_d (densityIdentification N_j Vc Vf rho_d)
    (fun i k => by rw [densityRestriction_identification hNj hVc hVf]; exact hQrhoC i k)
    (shiftedDensityOp_comm_densityIdentification Vc VcTilde Vf VfTilde hVf hVcT rho_d)
    (shiftedDensityOp_densityIdentification_ne_zero hNj hVf hVcT hVfT hQrhoC) R_theta lam hR

/-- Affine linear-correlation preservation for $\mathcal{A}_m$ (Property 8, line 710). -/
theorem moistureRestriction_linear_corr {N_j N_k : ℕ}
    {Vc : ι → Fin N_k → ℝ} {VcTilde : ι → Fin (N_k + 1) → ℝ}
    {Vf : ι → Fin N_k → Fin N_j → ℝ} {VfTilde : ι → Fin (N_k + 1) → Fin N_j → ℝ}
    (hVc : ∀ i r, Vc i r ≠ 0) (hVcT : ∀ i k, VcTilde i k ≠ 0)
    (hVfT : ∀ i k j, VfTilde i k j ≠ 0) (rhoHat_d : ι → Fin N_k → Fin N_j → ℝ)
    (hQrho : ∀ i k, shiftedDensityOp Vc VcTilde (densityRestriction Vc Vf rhoHat_d) i k ≠ 0)
    {mHat₁ mHat₂ : ι → Fin (N_k + 1) → Fin N_j → ℝ} {α β : ℝ}
    (hcorr : mHat₁ = fun i k j => α * mHat₂ i k j + β) :
    moistureRestriction Vc VcTilde Vf VfTilde rhoHat_d mHat₁ =
      fun i k => α * moistureRestriction Vc VcTilde Vf VfTilde rhoHat_d mHat₂ i k + β := by
  have hm : mHat₁ = α • mHat₂ + fun _ _ _ => β := by ext i k j; simp [hcorr, smul_eq_mul]
  rw [hm, map_add, map_smul, moistureRestriction_const hVc hVcT hVfT rhoHat_d hQrho β]; rfl

/-- Homogeneous linear-correlation preservation for $\mathcal{I}_m$ (Property 8, line 710). -/
theorem moistureIdentification_linear_corr {N_j N_k : ℕ}
    (Vc : ι → Fin N_k → ℝ) (VcTilde : ι → Fin (N_k + 1) → ℝ)
    (Vf : ι → Fin N_k → Fin N_j → ℝ) (VfTilde : ι → Fin (N_k + 1) → Fin N_j → ℝ)
    (rho_d : ι → Fin N_k → ℝ) (rhoHat_d : ι → Fin N_k → Fin N_j → ℝ)
    {m₁ m₂ : ι → Fin (N_k + 1) → ℝ} {α : ℝ} (hcorr : m₁ = fun i k => α * m₂ i k) :
    moistureIdentification N_j Vc VcTilde Vf VfTilde rho_d rhoHat_d m₁ = fun i k j =>
      α * moistureIdentification N_j Vc VcTilde Vf VfTilde rho_d rhoHat_d m₂ i k j := by
  have hm : m₁ = α • m₂ := by ext i k; simp [hcorr, smul_eq_mul]
  rw [hm, map_smul]; rfl

/-- Affine linear-correlation preservation for $\mathcal{I}_m$ (Property 8) under
$\mathcal{Q}[\widehat{\rho}_d] = \mathcal{I}_\rho[\mathcal{Q}[\rho_d]]$. -/
theorem moistureIdentification_affine_corr_of_eq {N_j N_k : ℕ}
    (Vc : ι → Fin N_k → ℝ) (VcTilde : ι → Fin (N_k + 1) → ℝ)
    (Vf : ι → Fin N_k → Fin N_j → ℝ) (VfTilde : ι → Fin (N_k + 1) → Fin N_j → ℝ)
    (rho_d : ι → Fin N_k → ℝ) (rhoHat_d : ι → Fin N_k → Fin N_j → ℝ)
    (hQrhoEq : (fun i k j => shiftedDensityOp (fun (ij : ι × Fin N_j) r => Vf ij.1 r ij.2)
        (fun (ij : ι × Fin N_j) k' => VfTilde ij.1 k' ij.2)
        (fun (ij : ι × Fin N_j) r => rhoHat_d ij.1 r ij.2) (i, j) k) =
      densityIdentification N_j VcTilde VfTilde (shiftedDensityOp Vc VcTilde rho_d))
    (hQrhoF : ∀ i k j, shiftedDensityOp (fun (ij : ι × Fin N_j) r => Vf ij.1 r ij.2)
      (fun (ij : ι × Fin N_j) k' => VfTilde ij.1 k' ij.2)
      (fun (ij : ι × Fin N_j) r => rhoHat_d ij.1 r ij.2) (i, j) k ≠ 0)
    {m₁ m₂ : ι → Fin (N_k + 1) → ℝ} {α β : ℝ}
    (hcorr : m₁ = fun i k => α * m₂ i k + β) :
    moistureIdentification N_j Vc VcTilde Vf VfTilde rho_d rhoHat_d m₁ = fun i k j =>
      α * moistureIdentification N_j Vc VcTilde Vf VfTilde rho_d rhoHat_d m₂ i k j + β := by
  have hm : m₁ = α • m₂ + fun _ _ => β := by ext i k; simp [hcorr, smul_eq_mul]
  rw [hm, map_add, map_smul,
    moistureIdentification_const_of_eq Vc VcTilde Vf VfTilde rho_d rhoHat_d hQrhoEq hQrhoF β]
  rfl

/-- Affine linear-correlation preservation for $\mathcal{I}_m$ (Property 8) when
$\widehat{\rho}_d = \mathcal{I}_\rho[\rho_d]$. -/
theorem moistureIdentification_affine_corr {N_j N_k : ℕ} (hNj : 0 < N_j)
    {Vc : ι → Fin N_k → ℝ} {VcTilde : ι → Fin (N_k + 1) → ℝ}
    {Vf : ι → Fin N_k → Fin N_j → ℝ} {VfTilde : ι → Fin (N_k + 1) → Fin N_j → ℝ}
    (hVf : ∀ i r j, Vf i r j ≠ 0) (hVcT : ∀ i k, VcTilde i k ≠ 0)
    (hVfT : ∀ i k j, VfTilde i k j ≠ 0) (rho_d : ι → Fin N_k → ℝ)
    (hQrhoC : ∀ i k, shiftedDensityOp Vc VcTilde rho_d i k ≠ 0)
    {m₁ m₂ : ι → Fin (N_k + 1) → ℝ} {α β : ℝ}
    (hcorr : m₁ = fun i k => α * m₂ i k + β) :
    moistureIdentification N_j Vc VcTilde Vf VfTilde rho_d
      (densityIdentification N_j Vc Vf rho_d) m₁ = fun i k j =>
      α * moistureIdentification N_j Vc VcTilde Vf VfTilde rho_d
        (densityIdentification N_j Vc Vf rho_d) m₂ i k j + β :=
  moistureIdentification_affine_corr_of_eq Vc VcTilde Vf VfTilde rho_d
    (densityIdentification N_j Vc Vf rho_d)
    (shiftedDensityOp_comm_densityIdentification Vc VcTilde Vf VfTilde hVf hVcT rho_d)
    (shiftedDensityOp_densityIdentification_ne_zero hNj hVf hVcT hVfT hQrhoC) hcorr

/-- Affine linear-correlation preservation for $\mathcal{B}_m^\dagger$ (Property 8). -/
theorem moistureProlongationRaw_linear_corr {N_j N_k : ℕ}
    {Vc : ι → Fin N_k → ℝ} {VcTilde : ι → Fin (N_k + 1) → ℝ}
    {Vf : ι → Fin N_k → Fin N_j → ℝ} {VfTilde : ι → Fin (N_k + 1) → Fin N_j → ℝ}
    (hVc : ∀ i r, Vc i r ≠ 0) (hVcT : ∀ i k, VcTilde i k ≠ 0)
    (hVfT : ∀ i k j, VfTilde i k j ≠ 0) (rho_d : ι → Fin N_k → ℝ)
    (rhoHat_d : ι → Fin N_k → Fin N_j → ℝ)
    (hQrho : ∀ i k, shiftedDensityOp Vc VcTilde (densityRestriction Vc Vf rhoHat_d) i k ≠ 0)
    (R_theta : (ι → Fin (N_k + 1) → ℝ) →ₗ[ℝ] (ι → Fin (N_k + 1) → Fin N_j → ℝ))
    {m₁ m₂ : ι → Fin (N_k + 1) → ℝ} {α β : ℝ}
    (hR : R_theta (fun _ _ => β) = fun _ _ _ => β)
    (hcorr : m₁ = fun i k => α * m₂ i k + β) :
    moistureProlongationRaw N_j Vc VcTilde Vf VfTilde rho_d rhoHat_d R_theta m₁ = fun i k j =>
      α * moistureProlongationRaw N_j Vc VcTilde Vf VfTilde rho_d rhoHat_d R_theta m₂ i k j +
        β := by
  have hm : m₁ = α • m₂ + fun _ _ => β := by ext i k; simp [hcorr, smul_eq_mul]
  rw [hm, map_add, map_smul,
    moistureProlongationRaw_const hVc hVcT hVfT rho_d rhoHat_d hQrho R_theta hR]; rfl

/-- Homogeneous linear-correlation preservation for $\mathcal{B}_m$ with a shared limiter
$\lambda$ across moisture species (Property 8, line 786). -/
theorem moistureProlongation_linear_corr_homog {N_j N_k : ℕ}
    (Vc : ι → Fin N_k → ℝ) (VcTilde : ι → Fin (N_k + 1) → ℝ)
    (Vf : ι → Fin N_k → Fin N_j → ℝ) (VfTilde : ι → Fin (N_k + 1) → Fin N_j → ℝ)
    (rho_d : ι → Fin N_k → ℝ) (rhoHat_d : ι → Fin N_k → Fin N_j → ℝ)
    (R_theta : (ι → Fin (N_k + 1) → ℝ) →ₗ[ℝ] (ι → Fin (N_k + 1) → Fin N_j → ℝ))
    (lam : ι → Fin (N_k + 1) → ℝ)
    {m₁ m₂ : ι → Fin (N_k + 1) → ℝ} {α : ℝ} (hcorr : m₁ = fun i k => α * m₂ i k) :
    moistureProlongation N_j Vc VcTilde Vf VfTilde rho_d rhoHat_d R_theta lam m₁ = fun i k j =>
      α * moistureProlongation N_j Vc VcTilde Vf VfTilde rho_d rhoHat_d R_theta lam m₂ i k j := by
  have hm : m₁ = α • m₂ := by ext i k; simp [hcorr, smul_eq_mul]
  rw [hm, map_smul]; rfl

/-- Affine linear-correlation preservation for $\mathcal{B}_m$ with shared limiter $\lambda$
(Property 8, line 786) under $\mathcal{Q}[\widehat{\rho}_d] =
\mathcal{I}_\rho[\mathcal{Q}[\rho_d]]$. -/
theorem moistureProlongation_linear_corr_of_eq {N_j N_k : ℕ}
    {Vc : ι → Fin N_k → ℝ} {VcTilde : ι → Fin (N_k + 1) → ℝ}
    {Vf : ι → Fin N_k → Fin N_j → ℝ} {VfTilde : ι → Fin (N_k + 1) → Fin N_j → ℝ}
    (hVc : ∀ i r, Vc i r ≠ 0) (hVcT : ∀ i k, VcTilde i k ≠ 0)
    (hVfT : ∀ i k j, VfTilde i k j ≠ 0) (rho_d : ι → Fin N_k → ℝ)
    (rhoHat_d : ι → Fin N_k → Fin N_j → ℝ)
    (hQrho : ∀ i k, shiftedDensityOp Vc VcTilde (densityRestriction Vc Vf rhoHat_d) i k ≠ 0)
    (hQrhoEq : (fun i k j => shiftedDensityOp (fun (ij : ι × Fin N_j) r => Vf ij.1 r ij.2)
        (fun (ij : ι × Fin N_j) k' => VfTilde ij.1 k' ij.2)
        (fun (ij : ι × Fin N_j) r => rhoHat_d ij.1 r ij.2) (i, j) k) =
      densityIdentification N_j VcTilde VfTilde (shiftedDensityOp Vc VcTilde rho_d))
    (hQrhoF : ∀ i k j, shiftedDensityOp (fun (ij : ι × Fin N_j) r => Vf ij.1 r ij.2)
      (fun (ij : ι × Fin N_j) k' => VfTilde ij.1 k' ij.2)
      (fun (ij : ι × Fin N_j) r => rhoHat_d ij.1 r ij.2) (i, j) k ≠ 0)
    (R_theta : (ι → Fin (N_k + 1) → ℝ) →ₗ[ℝ] (ι → Fin (N_k + 1) → Fin N_j → ℝ))
    (lam : ι → Fin (N_k + 1) → ℝ) {m₁ m₂ : ι → Fin (N_k + 1) → ℝ} {α β : ℝ}
    (hR : R_theta (fun _ _ => β) = fun _ _ _ => β)
    (hcorr : m₁ = fun i k => α * m₂ i k + β) :
    moistureProlongation N_j Vc VcTilde Vf VfTilde rho_d rhoHat_d R_theta lam m₁ = fun i k j =>
      α * moistureProlongation N_j Vc VcTilde Vf VfTilde rho_d rhoHat_d R_theta lam m₂ i k j +
        β := by
  have hm : m₁ = α • m₂ + fun _ _ => β := by ext i k; simp [hcorr, smul_eq_mul]
  rw [hm, map_add, map_smul, moistureProlongation_const_of_eq hVc hVcT hVfT rho_d rhoHat_d hQrho
    hQrhoEq hQrhoF R_theta lam hR]; rfl

/-- Affine linear-correlation preservation for $\mathcal{B}_m$ with shared limiter $\lambda$
(Property 8, line 786) when $\widehat{\rho}_d = \mathcal{I}_\rho[\rho_d]$. -/
theorem moistureProlongation_linear_corr {N_j N_k : ℕ} (hNj : 0 < N_j)
    {Vc : ι → Fin N_k → ℝ} {VcTilde : ι → Fin (N_k + 1) → ℝ}
    {Vf : ι → Fin N_k → Fin N_j → ℝ} {VfTilde : ι → Fin (N_k + 1) → Fin N_j → ℝ}
    (hVc : ∀ i r, Vc i r ≠ 0) (hVf : ∀ i r j, Vf i r j ≠ 0)
    (hVcT : ∀ i k, VcTilde i k ≠ 0) (hVfT : ∀ i k j, VfTilde i k j ≠ 0)
    (rho_d : ι → Fin N_k → ℝ) (hQrhoC : ∀ i k, shiftedDensityOp Vc VcTilde rho_d i k ≠ 0)
    (R_theta : (ι → Fin (N_k + 1) → ℝ) →ₗ[ℝ] (ι → Fin (N_k + 1) → Fin N_j → ℝ))
    (lam : ι → Fin (N_k + 1) → ℝ) {m₁ m₂ : ι → Fin (N_k + 1) → ℝ} {α β : ℝ}
    (hR : R_theta (fun _ _ => β) = fun _ _ _ => β)
    (hcorr : m₁ = fun i k => α * m₂ i k + β) :
    moistureProlongation N_j Vc VcTilde Vf VfTilde rho_d
      (densityIdentification N_j Vc Vf rho_d) R_theta lam m₁ = fun i k j =>
      α * moistureProlongation N_j Vc VcTilde Vf VfTilde rho_d
        (densityIdentification N_j Vc Vf rho_d) R_theta lam m₂ i k j + β :=
  moistureProlongation_linear_corr_of_eq hVc hVcT hVfT rho_d
    (densityIdentification N_j Vc Vf rho_d)
    (fun i k => by rw [densityRestriction_identification hNj hVc hVf]; exact hQrhoC i k)
    (shiftedDensityOp_comm_densityIdentification Vc VcTilde Vf VfTilde hVf hVcT rho_d)
    (shiftedDensityOp_densityIdentification_ne_zero hNj hVf hVcT hVfT hQrhoC) R_theta lam hR hcorr

end ReversibilityAndConsistency

end Papers.arxiv_2310_01255
