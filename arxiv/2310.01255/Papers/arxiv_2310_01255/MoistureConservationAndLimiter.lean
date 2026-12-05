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
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Basic
public import Papers.arxiv_2310_01255.RecoveryOperators
public import Papers.arxiv_2310_01255.ScalarAndWindOperators
public import Papers.arxiv_2310_01255.ShiftedMeshOperators
public import Papers.arxiv_2310_01255.MoistureOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Local Moisture Mass Conservation and Positivity-Preserving Limiting

This module formalizes local and column moisture mass conservation (Property 5), zero preservation
(Requirement 2), the positivity limiter $\Lambda$ with cellwise positivity factor $\lambda$,
shared multi-species correlation preservation under limiting (Property 8), and the fine- and
coarse-mesh moisture physical parametrisation steps (Properties 2 and 7) from Section 3 and
Section 4.5 (, Figure `\ref{fig:moisture_mapping}`) of Brown, Bendall,
Boutle, Melvin, and Shipway (`arXiv:2310.01255`), using standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2310_01255.moistureRestriction_local_mass_conservation`,
  `Papers.arxiv_2310_01255.moistureIdentification_local_mass_conservation`,
  `Papers.arxiv_2310_01255.moistureProlongationRaw_local_mass_conservation`,
  `Papers.arxiv_2310_01255.moistureProlongation_local_mass_conservation_int`,
  `Papers.arxiv_2310_01255.moistureProlongation_local_mass_conservation_of_col_const`:
  Shifted-mesh local moisture mass conservation (Property 5) and column-total mass identities.
- `Papers.arxiv_2310_01255.positivityFactor`,
  `Papers.arxiv_2310_01255.positivityBlend`,
  `Papers.arxiv_2310_01255.sharedPositivityFactor`: Positivity factor Eq.
  (`\ref{eqn:positivity factor}`), blending operator $\Lambda$ Eq. (`\ref{eqn:Lambda}`), and
  shared multi-species cellwise maximum factor.
- `Papers.arxiv_2310_01255.moistureProlongationLimited`,
  `Papers.arxiv_2310_01255.moistureProlongationShared`: Limited fine moisture prolongation and
  multi-species correlation-preserving limited prolongation.
- `Papers.arxiv_2310_01255.fineMoisturePhysicsStep`,
  `Papers.arxiv_2310_01255.coarseMoisturePhysicsStep`: Fine- and coarse-mesh moisture
  parametrisation updates with positivity (Property 7), steady-state preservation (Property 2),
  and local mass conservation.

## Source correspondence

- Section 2.3 (, Eq. `\ref{eqn:moist mass}`).
- Section 3: Properties 2, 5, 6, 7, and 8.
- Section 4: Requirement 2 (`\ref{req:zero preservation}`).
- Section 4.5 (, lines 709, 741–742) and Section 4.5.3
  (, Eqs. `\ref{eqn:Lambda}`, `\ref{eqn:positivity factor}`, lines
  749–814, Figure `\ref{fig:moisture_mapping}`).
-/

public section

namespace Papers.arxiv_2310_01255

section LocalAndColumnMoistureMassConservation

variable {ι : Type*}

/-- Requirement 2 (`\ref{req:zero preservation}`): `moistureRestriction` maps zero to zero. -/
theorem moistureRestriction_zero {N_j N_k : ℕ}
    (Vc : ι → Fin N_k → ℝ) (VcTilde : ι → Fin (N_k + 1) → ℝ)
    (Vf : ι → Fin N_k → Fin N_j → ℝ) (VfTilde : ι → Fin (N_k + 1) → Fin N_j → ℝ)
    (rhoHat : ι → Fin N_k → Fin N_j → ℝ) :
    moistureRestriction Vc VcTilde Vf VfTilde rhoHat 0 = 0 := map_zero _

/-- Requirement 2 (`\ref{req:zero preservation}`): `moistureIdentification` maps zero to zero. -/
theorem moistureIdentification_zero (N_j : ℕ) {N_k : ℕ}
    (Vc : ι → Fin N_k → ℝ) (VcTilde : ι → Fin (N_k + 1) → ℝ)
    (Vf : ι → Fin N_k → Fin N_j → ℝ) (VfTilde : ι → Fin (N_k + 1) → Fin N_j → ℝ)
    (rho_d : ι → Fin N_k → ℝ) (rhoHat_d : ι → Fin N_k → Fin N_j → ℝ) :
    moistureIdentification N_j Vc VcTilde Vf VfTilde rho_d rhoHat_d 0 = 0 := map_zero _

/-- Requirement 2 (`\ref{req:zero preservation}`): `moistureProlongationRaw` maps zero to zero. -/
theorem moistureProlongationRaw_zero (N_j : ℕ) {N_k : ℕ}
    (Vc : ι → Fin N_k → ℝ) (VcTilde : ι → Fin (N_k + 1) → ℝ)
    (Vf : ι → Fin N_k → Fin N_j → ℝ) (VfTilde : ι → Fin (N_k + 1) → Fin N_j → ℝ)
    (rho_d : ι → Fin N_k → ℝ) (rhoHat_d : ι → Fin N_k → Fin N_j → ℝ)
    (R_theta : (ι → Fin (N_k + 1) → ℝ) →ₗ[ℝ] (ι → Fin (N_k + 1) → Fin N_j → ℝ)) :
    moistureProlongationRaw N_j Vc VcTilde Vf VfTilde rho_d rhoHat_d R_theta 0 = 0 := map_zero _

/-- Requirement 2 (`\ref{req:zero preservation}`): `moistureProlongation` maps zero to zero. -/
theorem moistureProlongation_zero (N_j : ℕ) {N_k : ℕ}
    (Vc : ι → Fin N_k → ℝ) (VcTilde : ι → Fin (N_k + 1) → ℝ)
    (Vf : ι → Fin N_k → Fin N_j → ℝ) (VfTilde : ι → Fin (N_k + 1) → Fin N_j → ℝ)
    (rho_d : ι → Fin N_k → ℝ) (rhoHat_d : ι → Fin N_k → Fin N_j → ℝ)
    (R_theta : (ι → Fin (N_k + 1) → ℝ) →ₗ[ℝ] (ι → Fin (N_k + 1) → Fin N_j → ℝ))
    (lam : ι → Fin (N_k + 1) → ℝ) :
    moistureProlongation N_j Vc VcTilde Vf VfTilde rho_d rhoHat_d R_theta lam 0 = 0 := map_zero _

/-- Local moisture mass conservation for $\mathcal{A}_m$ (Property 5, `\ref{prop:moisture
conservation}`, Section 4.5 line 709): shifted coarse moisture mass equals the sum of shifted fine
moisture masses in coarse cell `(i, k)`. -/
theorem moistureRestriction_local_mass_conservation {N_j N_k : ℕ} (hNk : 2 ≤ N_k)
    {Vc : ι → Fin N_k → ℝ} {VcTilde : ι → Fin (N_k + 1) → ℝ}
    {Vf : ι → Fin N_k → Fin N_j → ℝ} (VfTilde : ι → Fin (N_k + 1) → Fin N_j → ℝ)
    (rhoHat_d : ι → Fin N_k → Fin N_j → ℝ) (mHat : ι → Fin (N_k + 1) → Fin N_j → ℝ)
    {i : ι} {k : Fin (N_k + 1)} (hVcT : VcTilde i k ≠ 0)
    (hQrho : shiftedDensityOp Vc VcTilde (densityRestriction Vc Vf rhoHat_d) i k ≠ 0) :
    coarseMoistDensity Vc VcTilde (densityRestriction Vc Vf rhoHat_d)
        (moistureRestriction Vc VcTilde Vf VfTilde rhoHat_d mHat) i k * VcTilde i k =
      ∑ j : Fin N_j, fineMoistDensity Vf VfTilde rhoHat_d mHat i k j * VfTilde i k j := by
  rw [coarseMoistDensity_apply]
  have hm :
      shiftMixingRatioOp N_k (moistureRestriction Vc VcTilde Vf VfTilde rhoHat_d mHat) i k =
        densityRestriction VcTilde VfTilde (fineMoistDensity Vf VfTilde rhoHat_d mHat) i k /
          shiftedDensityOp Vc VcTilde (densityRestriction Vc Vf rhoHat_d) i k := by
    rw [moistureRestriction_def]
    exact congrFun (congrFun (shiftMixingRatioOp_unShiftMixingRatioOp hNk _) i) k
  rw [hm]
  have hcons := densityRestriction_local_mass_conservation VfTilde
    (fineMoistDensity Vf VfTilde rhoHat_d mHat) hVcT
  rw [← hcons]
  field_simp [hQrho]

/-- Total column moisture mass conservation for $\mathcal{A}_m$ (Eq. `\ref{eqn:moist mass}`). -/
theorem moistureRestriction_column_mass_conservation {N_j N_k : ℕ} (hNk : 2 ≤ N_k)
    {Vc : ι → Fin N_k → ℝ} {VcTilde : ι → Fin (N_k + 1) → ℝ}
    {Vf : ι → Fin N_k → Fin N_j → ℝ} (VfTilde : ι → Fin (N_k + 1) → Fin N_j → ℝ)
    (rhoHat_d : ι → Fin N_k → Fin N_j → ℝ) (mHat : ι → Fin (N_k + 1) → Fin N_j → ℝ)
    {i : ι} (hVcT : ∀ k, VcTilde i k ≠ 0)
    (hQrho : ∀ k, shiftedDensityOp Vc VcTilde (densityRestriction Vc Vf rhoHat_d) i k ≠ 0) :
    coarseColumnMoistMass Vc VcTilde (densityRestriction Vc Vf rhoHat_d)
        (moistureRestriction Vc VcTilde Vf VfTilde rhoHat_d mHat) i =
      ∑ j : Fin N_j, fineColumnMoistMass Vf VfTilde rhoHat_d mHat i j := by
  simp only [coarseColumnMoistMass_apply, fineColumnMoistMass_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  exact moistureRestriction_local_mass_conservation hNk VfTilde rhoHat_d mHat (hVcT k) (hQrho k)

/-- Local moisture mass conservation for $\mathcal{I}_m$ (Property 5, `\ref{prop:moisture
conservation}`, Section 4.5 line 709). -/
theorem moistureIdentification_local_mass_conservation {N_j N_k : ℕ} (hNk : 2 ≤ N_k) (hNj : 0 < N_j)
    (Vc : ι → Fin N_k → ℝ) (VcTilde : ι → Fin (N_k + 1) → ℝ)
    (Vf : ι → Fin N_k → Fin N_j → ℝ) {VfTilde : ι → Fin (N_k + 1) → Fin N_j → ℝ}
    (rho_d : ι → Fin N_k → ℝ) (rhoHat_d : ι → Fin N_k → Fin N_j → ℝ)
    (m : ι → Fin (N_k + 1) → ℝ) {i : ι} {k : Fin (N_k + 1)}
    (hVfT : ∀ j : Fin N_j, VfTilde i k j ≠ 0)
    (hQrhoF : ∀ j : Fin N_j,
      shiftedDensityOp (fun (ij : ι × Fin N_j) r => Vf ij.1 r ij.2)
        (fun (ij : ι × Fin N_j) k' => VfTilde ij.1 k' ij.2)
        (fun (ij : ι × Fin N_j) r => rhoHat_d ij.1 r ij.2) (i, j) k ≠ 0) :
    ∑ j : Fin N_j,
      fineMoistDensity Vf VfTilde rhoHat_d
        (moistureIdentification N_j Vc VcTilde Vf VfTilde rho_d rhoHat_d m) i k j * VfTilde i k j =
      coarseMoistDensity Vc VcTilde rho_d m i k * VcTilde i k := by
  have hterm : ∀ j : Fin N_j,
      fineMoistDensity Vf VfTilde rhoHat_d
          (moistureIdentification N_j Vc VcTilde Vf VfTilde rho_d rhoHat_d m) i k j *
          VfTilde i k j =
        densityIdentification N_j VcTilde VfTilde (coarseMoistDensity Vc VcTilde rho_d m) i k j *
          VfTilde i k j := by
    intro j
    rw [fineMoistDensity_apply]
    have hcmd : (fun i' k'' =>
        shiftMixingRatioOp N_k m i' k'' * shiftedDensityOp Vc VcTilde rho_d i' k'') =
        coarseMoistDensity Vc VcTilde rho_d m := by
      ext i' k''; exact (coarseMoistDensity_apply Vc VcTilde rho_d m i' k'').symm
    have hm : (fun (ij : ι × Fin N_j) r =>
        moistureIdentification N_j Vc VcTilde Vf VfTilde rho_d rhoHat_d m ij.1 r ij.2) =
      unShiftMixingRatioOp N_k (fun (ij : ι × Fin N_j) k' =>
        densityIdentification N_j VcTilde VfTilde
          (coarseMoistDensity Vc VcTilde rho_d m) ij.1 k' ij.2 /
          shiftedDensityOp (fun (ij' : ι × Fin N_j) r => Vf ij'.1 r ij'.2)
            (fun (ij' : ι × Fin N_j) k' => VfTilde ij'.1 k' ij'.2)
            (fun (ij' : ι × Fin N_j) r => rhoHat_d ij'.1 r ij'.2) ij k') := by
      ext ij' r'
      rw [moistureIdentification_apply, hcmd]
    rw [hm, shiftMixingRatioOp_unShiftMixingRatioOp hNk, div_mul_cancel₀ _ (hQrhoF j)]
  rw [Finset.sum_congr rfl (fun j _ => hterm j)]
  exact densityIdentification_local_mass_conservation hNj VcTilde
    (coarseMoistDensity Vc VcTilde rho_d m) hVfT

/-- Total column moisture mass conservation for $\mathcal{I}_m$ (Eq. `\ref{eqn:moist mass}`). -/
theorem moistureIdentification_column_mass_conservation {N_j N_k : ℕ} (hNk : 2 ≤ N_k)
    (hNj : 0 < N_j) (Vc : ι → Fin N_k → ℝ) (VcTilde : ι → Fin (N_k + 1) → ℝ)
    (Vf : ι → Fin N_k → Fin N_j → ℝ) {VfTilde : ι → Fin (N_k + 1) → Fin N_j → ℝ}
    (rho_d : ι → Fin N_k → ℝ) (rhoHat_d : ι → Fin N_k → Fin N_j → ℝ)
    (m : ι → Fin (N_k + 1) → ℝ) {i : ι}
    (hVfT : ∀ k j, VfTilde i k j ≠ 0)
    (hQrhoF : ∀ k j,
      shiftedDensityOp (fun (ij : ι × Fin N_j) r => Vf ij.1 r ij.2)
        (fun (ij : ι × Fin N_j) k' => VfTilde ij.1 k' ij.2)
        (fun (ij : ι × Fin N_j) r => rhoHat_d ij.1 r ij.2) (i, j) k ≠ 0) :
    ∑ j : Fin N_j, fineColumnMoistMass Vf VfTilde rhoHat_d
        (moistureIdentification N_j Vc VcTilde Vf VfTilde rho_d rhoHat_d m) i j =
      coarseColumnMoistMass Vc VcTilde rho_d m i := by
  simp only [fineColumnMoistMass_apply, coarseColumnMoistMass_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  exact moistureIdentification_local_mass_conservation hNk hNj Vc VcTilde Vf rho_d rhoHat_d m
    (hVfT k) (hQrhoF k)

private lemma fineMoistDensity_add_sub_cancel {N_j N_k : ℕ}
    (Vf : ι → Fin N_k → Fin N_j → ℝ) (VfTilde : ι → Fin (N_k + 1) → Fin N_j → ℝ)
    (rhoHat_d : ι → Fin N_k → Fin N_j → ℝ)
    (f g h : ι → Fin (N_k + 1) → Fin N_j → ℝ) (i : ι) (k : Fin (N_k + 1)) (j : Fin N_j) :
    fineMoistDensity Vf VfTilde rhoHat_d (f - g + h) i k j =
      fineMoistDensity Vf VfTilde rhoHat_d f i k j -
        fineMoistDensity Vf VfTilde rhoHat_d g i k j +
        fineMoistDensity Vf VfTilde rhoHat_d h i k j := by
  simp only [fineMoistDensity_apply]
  have hm : (fun (ij : ι × Fin N_j) r => (f - g + h) ij.1 r ij.2) =
      (fun ij r => f ij.1 r ij.2) - (fun ij r => g ij.1 r ij.2) +
        (fun ij r => h ij.1 r ij.2) := rfl
  rw [hm, map_add, map_sub]
  simp only [Pi.add_apply, Pi.sub_apply]
  ring

/-- Local moisture mass conservation for $\mathcal{B}_m^\dagger$ (Property 5, `\ref{prop:moisture
conservation}`). -/
theorem moistureProlongationRaw_local_mass_conservation {N_j N_k : ℕ} (hNk : 2 ≤ N_k)
    (hNj : 0 < N_j)
    {Vc : ι → Fin N_k → ℝ} {VcTilde : ι → Fin (N_k + 1) → ℝ}
    {Vf : ι → Fin N_k → Fin N_j → ℝ} {VfTilde : ι → Fin (N_k + 1) → Fin N_j → ℝ}
    {rho_d : ι → Fin N_k → ℝ} {rhoHat_d : ι → Fin N_k → Fin N_j → ℝ}
    (hRho : densityRestriction Vc Vf rhoHat_d = rho_d)
    (R_theta : (ι → Fin (N_k + 1) → ℝ) →ₗ[ℝ] (ι → Fin (N_k + 1) → Fin N_j → ℝ))
    (m : ι → Fin (N_k + 1) → ℝ) {i : ι} {k : Fin (N_k + 1)}
    (hVcT : VcTilde i k ≠ 0) (hVfT : ∀ j : Fin N_j, VfTilde i k j ≠ 0)
    (hQrhoC : shiftedDensityOp Vc VcTilde rho_d i k ≠ 0)
    (hQrhoF : ∀ j : Fin N_j,
      shiftedDensityOp (fun (ij : ι × Fin N_j) r => Vf ij.1 r ij.2)
        (fun (ij : ι × Fin N_j) k' => VfTilde ij.1 k' ij.2)
        (fun (ij : ι × Fin N_j) r => rhoHat_d ij.1 r ij.2) (i, j) k ≠ 0) :
    ∑ j : Fin N_j,
      fineMoistDensity Vf VfTilde rhoHat_d
        (moistureProlongationRaw N_j Vc VcTilde Vf VfTilde rho_d rhoHat_d R_theta m) i k j *
        VfTilde i k j =
      coarseMoistDensity Vc VcTilde rho_d m i k * VcTilde i k := by
  have hfun :
      moistureProlongationRaw N_j Vc VcTilde Vf VfTilde rho_d rhoHat_d R_theta m =
        R_theta m -
          moistureIdentification N_j Vc VcTilde Vf VfTilde rho_d rhoHat_d
            (moistureRestriction Vc VcTilde Vf VfTilde rhoHat_d (R_theta m)) +
          moistureIdentification N_j Vc VcTilde Vf VfTilde rho_d rhoHat_d m := by
    ext i' k' j'; exact moistureProlongationRaw_apply ..
  have hsum :
      ∑ j : Fin N_j,
        fineMoistDensity Vf VfTilde rhoHat_d
          (moistureProlongationRaw N_j Vc VcTilde Vf VfTilde rho_d rhoHat_d R_theta m) i k j *
          VfTilde i k j =
      (∑ j : Fin N_j, fineMoistDensity Vf VfTilde rhoHat_d (R_theta m) i k j * VfTilde i k j) -
      (∑ j : Fin N_j, fineMoistDensity Vf VfTilde rhoHat_d
        (moistureIdentification N_j Vc VcTilde Vf VfTilde rho_d rhoHat_d
          (moistureRestriction Vc VcTilde Vf VfTilde rhoHat_d (R_theta m))) i k j *
        VfTilde i k j) +
      (∑ j : Fin N_j, fineMoistDensity Vf VfTilde rhoHat_d
        (moistureIdentification N_j Vc VcTilde Vf VfTilde rho_d rhoHat_d m) i k j *
        VfTilde i k j) := by
    rw [hfun]
    simp_rw [fineMoistDensity_add_sub_cancel, add_mul, sub_mul, Finset.sum_add_distrib,
      Finset.sum_sub_distrib]
  rw [hsum,
    moistureIdentification_local_mass_conservation hNk hNj Vc VcTilde Vf rho_d rhoHat_d
      (moistureRestriction Vc VcTilde Vf VfTilde rhoHat_d (R_theta m)) hVfT hQrhoF,
    moistureIdentification_local_mass_conservation hNk hNj Vc VcTilde Vf rho_d rhoHat_d m hVfT
      hQrhoF]
  have hrest := moistureRestriction_local_mass_conservation hNk VfTilde rhoHat_d (R_theta m) hVcT
    (by rw [hRho]; exact hQrhoC)
  rw [hRho] at hrest
  rw [hrest, sub_self, zero_add]

/-- Total column moisture mass conservation for $\mathcal{B}_m^\dagger$
(Eq. `\ref{eqn:moist mass}`). -/
theorem moistureProlongationRaw_column_mass_conservation {N_j N_k : ℕ} (hNk : 2 ≤ N_k)
    (hNj : 0 < N_j) {Vc : ι → Fin N_k → ℝ} {VcTilde : ι → Fin (N_k + 1) → ℝ}
    {Vf : ι → Fin N_k → Fin N_j → ℝ} {VfTilde : ι → Fin (N_k + 1) → Fin N_j → ℝ}
    {rho_d : ι → Fin N_k → ℝ} {rhoHat_d : ι → Fin N_k → Fin N_j → ℝ}
    (hRho : densityRestriction Vc Vf rhoHat_d = rho_d)
    (R_theta : (ι → Fin (N_k + 1) → ℝ) →ₗ[ℝ] (ι → Fin (N_k + 1) → Fin N_j → ℝ))
    (m : ι → Fin (N_k + 1) → ℝ) {i : ι}
    (hVcT : ∀ k, VcTilde i k ≠ 0) (hVfT : ∀ k j, VfTilde i k j ≠ 0)
    (hQrhoC : ∀ k, shiftedDensityOp Vc VcTilde rho_d i k ≠ 0)
    (hQrhoF : ∀ k j,
      shiftedDensityOp (fun (ij : ι × Fin N_j) r => Vf ij.1 r ij.2)
        (fun (ij : ι × Fin N_j) k' => VfTilde ij.1 k' ij.2)
        (fun (ij : ι × Fin N_j) r => rhoHat_d ij.1 r ij.2) (i, j) k ≠ 0) :
    ∑ j : Fin N_j, fineColumnMoistMass Vf VfTilde rhoHat_d
        (moistureProlongationRaw N_j Vc VcTilde Vf VfTilde rho_d rhoHat_d R_theta m) i j =
      coarseColumnMoistMass Vc VcTilde rho_d m i := by
  simp only [fineColumnMoistMass_apply, coarseColumnMoistMass_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  exact moistureProlongationRaw_local_mass_conservation hNk hNj hRho R_theta m (hVcT k) (hVfT k)
    (hQrhoC k) (hQrhoF k)

/-- Interior-level local moisture mass conservation for $\mathcal{B}_m$ (Property 5): at any
strictly interior shifted level $0 < k < N_k$, $\mathcal{B}_m$ conserves local moisture mass even
when the limiter $\lambda$ varies vertically across levels. -/
theorem moistureProlongation_local_mass_conservation_int {N_j N_k : ℕ} (hNk : 2 ≤ N_k)
    (hNj : 0 < N_j) {Vc : ι → Fin N_k → ℝ} {VcTilde : ι → Fin (N_k + 1) → ℝ}
    {Vf : ι → Fin N_k → Fin N_j → ℝ} {VfTilde : ι → Fin (N_k + 1) → Fin N_j → ℝ}
    {rho_d : ι → Fin N_k → ℝ} {rhoHat_d : ι → Fin N_k → Fin N_j → ℝ}
    (hRho : densityRestriction Vc Vf rhoHat_d = rho_d)
    (R_theta : (ι → Fin (N_k + 1) → ℝ) →ₗ[ℝ] (ι → Fin (N_k + 1) → Fin N_j → ℝ))
    (lam : ι → Fin (N_k + 1) → ℝ) (m : ι → Fin (N_k + 1) → ℝ) {i : ι} {k : Fin (N_k + 1)}
    (hk0 : 0 < k.val) (hkN : k.val < N_k)
    (hVcT : VcTilde i k ≠ 0) (hVfT : ∀ j : Fin N_j, VfTilde i k j ≠ 0)
    (hQrhoC : shiftedDensityOp Vc VcTilde rho_d i k ≠ 0)
    (hQrhoF : ∀ j : Fin N_j,
      shiftedDensityOp (fun (ij : ι × Fin N_j) r => Vf ij.1 r ij.2)
        (fun (ij : ι × Fin N_j) k' => VfTilde ij.1 k' ij.2)
        (fun (ij : ι × Fin N_j) r => rhoHat_d ij.1 r ij.2) (i, j) k ≠ 0) :
    ∑ j : Fin N_j,
      fineMoistDensity Vf VfTilde rhoHat_d
        (moistureProlongation N_j Vc VcTilde Vf VfTilde rho_d rhoHat_d R_theta lam m) i k j *
        VfTilde i k j =
      coarseMoistDensity Vc VcTilde rho_d m i k * VcTilde i k := by
  have hraw := moistureProlongationRaw_local_mass_conservation hNk hNj hRho R_theta m hVcT hVfT
    hQrhoC hQrhoF
  have hid := moistureIdentification_local_mass_conservation hNk hNj Vc VcTilde Vf rho_d rhoHat_d
    m hVfT hQrhoF
  have hint : ∀ (f : ι → Fin (N_k + 1) → Fin N_j → ℝ) (j : Fin N_j),
      fineMoistDensity Vf VfTilde rhoHat_d f i k j =
        f i k j * shiftedDensityOp (fun (ij : ι × Fin N_j) r => Vf ij.1 r ij.2)
          (fun (ij : ι × Fin N_j) k' => VfTilde ij.1 k' ij.2)
          (fun (ij : ι × Fin N_j) r => rhoHat_d ij.1 r ij.2) (i, j) k := by
    intro f j
    rw [fineMoistDensity_apply,
      shiftMixingRatioOp_int_k (fun (ij : ι × Fin N_j) r => f ij.1 r ij.2) (i, j) hk0 hkN]
  have hterm : ∀ j : Fin N_j,
      fineMoistDensity Vf VfTilde rhoHat_d
          (moistureProlongation N_j Vc VcTilde Vf VfTilde rho_d rhoHat_d R_theta lam m) i k j *
          VfTilde i k j =
        (1 - lam i k) * (fineMoistDensity Vf VfTilde rhoHat_d
          (moistureProlongationRaw N_j Vc VcTilde Vf VfTilde rho_d rhoHat_d R_theta m) i k j *
          VfTilde i k j) +
        lam i k * (fineMoistDensity Vf VfTilde rhoHat_d
          (moistureIdentification N_j Vc VcTilde Vf VfTilde rho_d rhoHat_d m) i k j *
          VfTilde i k j) := by
    intro j
    rw [hint, hint, hint, moistureProlongation_apply]
    ring
  rw [Finset.sum_congr rfl (fun j _ => hterm j), Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, hraw, hid]
  ring

private lemma fineMoistDensity_mul_col_sum {N_j N_k : ℕ}
    (Vf : ι → Fin N_k → Fin N_j → ℝ) (VfTilde : ι → Fin (N_k + 1) → Fin N_j → ℝ)
    (rhoHat_d : ι → Fin N_k → Fin N_j → ℝ) (lam : ι → Fin (N_k + 1) → ℝ)
    (hlam0 : ∀ (hN : 1 ≤ N_k) i, lam i ⟨0, Nat.succ_pos N_k⟩ = lam i ⟨1, by omega⟩)
    (hlamN : ∀ (hN : 1 ≤ N_k) i,
      lam i ⟨N_k - 1, by omega⟩ = lam i ⟨N_k, Nat.lt_succ_self N_k⟩)
    (f g : ι → Fin (N_k + 1) → Fin N_j → ℝ) (i : ι) (k : Fin (N_k + 1)) (j : Fin N_j) :
    fineMoistDensity Vf VfTilde rhoHat_d
        (fun i' k' j' => (1 - lam i' k') * f i' k' j' + lam i' k' * g i' k' j') i k j =
      (1 - lam i k) * fineMoistDensity Vf VfTilde rhoHat_d f i k j +
        lam i k * fineMoistDensity Vf VfTilde rhoHat_d g i k j := by
  simp only [fineMoistDensity_apply]
  have hfun :
      (fun (ij : ι × Fin N_j) r =>
        (1 - lam ij.1 r) * f ij.1 r ij.2 + lam ij.1 r * g ij.1 r ij.2) =
      (fun (ij : ι × Fin N_j) r => (1 - lam ij.1 r) * f ij.1 r ij.2) +
        (fun (ij : ι × Fin N_j) r => lam ij.1 r * g ij.1 r ij.2) := rfl
  rw [hfun, map_add]; dsimp only [Pi.add_apply]
  rw [shiftMixingRatioOp_mul_col (fun (ij : ι × Fin N_j) k' => 1 - lam ij.1 k')
      (fun hN ij => congrArg (1 - ·) (hlam0 hN ij.1))
      (fun hN ij => congrArg (1 - ·) (hlamN hN ij.1)),
    shiftMixingRatioOp_mul_col (fun (ij : ι × Fin N_j) k' => lam ij.1 k')
      (fun hN ij => hlam0 hN ij.1) (fun hN ij => hlamN hN ij.1)]
  ring

/-- Local moisture mass conservation for $\mathcal{B}_m$ (Property 5) across all vertical levels
when $\lambda$ is constant across vertically coupled boundary levels (`lam i 0 = lam i 1` and
`lam i (N_k - 1) = lam i N_k`). -/
theorem moistureProlongation_local_mass_conservation_of_col_const {N_j N_k : ℕ}
    (hNk : 2 ≤ N_k) (hNj : 0 < N_j)
    {Vc : ι → Fin N_k → ℝ} {VcTilde : ι → Fin (N_k + 1) → ℝ}
    {Vf : ι → Fin N_k → Fin N_j → ℝ} {VfTilde : ι → Fin (N_k + 1) → Fin N_j → ℝ}
    {rho_d : ι → Fin N_k → ℝ} {rhoHat_d : ι → Fin N_k → Fin N_j → ℝ}
    (hRho : densityRestriction Vc Vf rhoHat_d = rho_d)
    (R_theta : (ι → Fin (N_k + 1) → ℝ) →ₗ[ℝ] (ι → Fin (N_k + 1) → Fin N_j → ℝ))
    {lam : ι → Fin (N_k + 1) → ℝ}
    (hlam0 : ∀ i, lam i ⟨0, Nat.succ_pos N_k⟩ = lam i ⟨1, by omega⟩)
    (hlamN : ∀ i, lam i ⟨N_k - 1, by omega⟩ = lam i ⟨N_k, Nat.lt_succ_self N_k⟩)
    (m : ι → Fin (N_k + 1) → ℝ) {i : ι} {k : Fin (N_k + 1)}
    (hVcT : VcTilde i k ≠ 0) (hVfT : ∀ j : Fin N_j, VfTilde i k j ≠ 0)
    (hQrhoC : shiftedDensityOp Vc VcTilde rho_d i k ≠ 0)
    (hQrhoF : ∀ j : Fin N_j,
      shiftedDensityOp (fun (ij : ι × Fin N_j) r => Vf ij.1 r ij.2)
        (fun (ij : ι × Fin N_j) k' => VfTilde ij.1 k' ij.2)
        (fun (ij : ι × Fin N_j) r => rhoHat_d ij.1 r ij.2) (i, j) k ≠ 0) :
    ∑ j : Fin N_j,
      fineMoistDensity Vf VfTilde rhoHat_d
        (moistureProlongation N_j Vc VcTilde Vf VfTilde rho_d rhoHat_d R_theta lam m) i k j *
        VfTilde i k j =
      coarseMoistDensity Vc VcTilde rho_d m i k * VcTilde i k := by
  have hbm :
      moistureProlongation N_j Vc VcTilde Vf VfTilde rho_d rhoHat_d R_theta lam m =
        fun i' k' j' =>
          (1 - lam i' k') *
            moistureProlongationRaw N_j Vc VcTilde Vf VfTilde rho_d rhoHat_d R_theta m i' k' j' +
          lam i' k' *
            moistureIdentification N_j Vc VcTilde Vf VfTilde rho_d rhoHat_d m i' k' j' := by
    ext i' k' j'; exact moistureProlongation_apply ..
  have hsum :
      ∑ j : Fin N_j,
        fineMoistDensity Vf VfTilde rhoHat_d
          (moistureProlongation N_j Vc VcTilde Vf VfTilde rho_d rhoHat_d R_theta lam m) i k j *
          VfTilde i k j =
      (1 - lam i k) * ∑ j : Fin N_j, fineMoistDensity Vf VfTilde rhoHat_d
        (moistureProlongationRaw N_j Vc VcTilde Vf VfTilde rho_d rhoHat_d R_theta m) i k j *
        VfTilde i k j +
      lam i k * ∑ j : Fin N_j, fineMoistDensity Vf VfTilde rhoHat_d
        (moistureIdentification N_j Vc VcTilde Vf VfTilde rho_d rhoHat_d m) i k j *
        VfTilde i k j := by
    rw [hbm]
    simp_rw [fineMoistDensity_mul_col_sum Vf VfTilde rhoHat_d lam (fun _ => hlam0)
        (fun _ => hlamN), add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
  rw [hsum,
    moistureProlongationRaw_local_mass_conservation hNk hNj hRho R_theta m hVcT hVfT hQrhoC hQrhoF,
    moistureIdentification_local_mass_conservation hNk hNj Vc VcTilde Vf rho_d rhoHat_d m hVfT
      hQrhoF]
  ring

/-- Total column moisture mass conservation for $\mathcal{B}_m$ under boundary-coupled
$\lambda$ (Eq. `\ref{eqn:moist mass}`). -/
theorem moistureProlongation_column_mass_conservation_of_col_const {N_j N_k : ℕ}
    (hNk : 2 ≤ N_k) (hNj : 0 < N_j)
    {Vc : ι → Fin N_k → ℝ} {VcTilde : ι → Fin (N_k + 1) → ℝ}
    {Vf : ι → Fin N_k → Fin N_j → ℝ} {VfTilde : ι → Fin (N_k + 1) → Fin N_j → ℝ}
    {rho_d : ι → Fin N_k → ℝ} {rhoHat_d : ι → Fin N_k → Fin N_j → ℝ}
    (hRho : densityRestriction Vc Vf rhoHat_d = rho_d)
    (R_theta : (ι → Fin (N_k + 1) → ℝ) →ₗ[ℝ] (ι → Fin (N_k + 1) → Fin N_j → ℝ))
    {lam : ι → Fin (N_k + 1) → ℝ}
    (hlam0 : ∀ i, lam i ⟨0, Nat.succ_pos N_k⟩ = lam i ⟨1, by omega⟩)
    (hlamN : ∀ i, lam i ⟨N_k - 1, by omega⟩ = lam i ⟨N_k, Nat.lt_succ_self N_k⟩)
    (m : ι → Fin (N_k + 1) → ℝ) {i : ι}
    (hVcT : ∀ k, VcTilde i k ≠ 0) (hVfT : ∀ k j, VfTilde i k j ≠ 0)
    (hQrhoC : ∀ k, shiftedDensityOp Vc VcTilde rho_d i k ≠ 0)
    (hQrhoF : ∀ k j,
      shiftedDensityOp (fun (ij : ι × Fin N_j) r => Vf ij.1 r ij.2)
        (fun (ij : ι × Fin N_j) k' => VfTilde ij.1 k' ij.2)
        (fun (ij : ι × Fin N_j) r => rhoHat_d ij.1 r ij.2) (i, j) k ≠ 0) :
    ∑ j : Fin N_j, fineColumnMoistMass Vf VfTilde rhoHat_d
        (moistureProlongation N_j Vc VcTilde Vf VfTilde rho_d rhoHat_d R_theta lam m) i j =
      coarseColumnMoistMass Vc VcTilde rho_d m i := by
  simp only [fineColumnMoistMass_apply, coarseColumnMoistMass_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  exact moistureProlongation_local_mass_conservation_of_col_const hNk hNj hRho R_theta hlam0 hlamN
    m (hVcT k) (hVfT k) (hQrhoC k) (hQrhoF k)

end LocalAndColumnMoistureMassConservation

section PositivityLimiterAndPhysicsSteps

variable {ι κ : Type*}

/-- Cellwise positivity factor $\lambda|_i^k$ (, Eq.
`\ref{eqn:positivity factor}`, lines 773–778): `0` when all `mMinus i k j ≥ 0`, and otherwise the
maximum of `-mMinus i k l / (mPlus i k l - mMinus i k l)` over indices `l` where `mMinus i k l < 0`.
-/
noncomputable def positivityFactor {N_j : ℕ} (mMinus mPlus : ι → κ → Fin N_j → ℝ)
    (i : ι) (k : κ) : ℝ := by
  classical
  exact
    let sNeg := Finset.univ.filter (fun j : Fin N_j => mMinus i k j < 0)
    if hs : sNeg.Nonempty then
      sNeg.sup' hs (fun l => (-mMinus i k l) / (mPlus i k l - mMinus i k l))
    else 0

/-- Evaluates `positivityFactor` in terms of any `DecidablePred` on `mMinus i k j < 0`. -/
theorem positivityFactor_eq_ite {N_j : ℕ} (mMinus mPlus : ι → κ → Fin N_j → ℝ) (i : ι) (k : κ)
    [DecidablePred (fun j : Fin N_j => mMinus i k j < 0)] :
    positivityFactor mMinus mPlus i k =
      let sNeg := Finset.univ.filter (fun j : Fin N_j => mMinus i k j < 0)
      if hs : sNeg.Nonempty then
        sNeg.sup' hs (fun l => (-mMinus i k l) / (mPlus i k l - mMinus i k l))
      else 0 := by
  classical
  dsimp only [positivityFactor]
  congr!

/-- When all subcell values of `mMinus` in `(i, k)` are nonnegative, `positivityFactor` is `0`. -/
theorem positivityFactor_eq_zero_of_nonneg {N_j : ℕ} {mMinus mPlus : ι → κ → Fin N_j → ℝ}
    {i : ι} {k : κ} (hmMinus : ∀ j : Fin N_j, 0 ≤ mMinus i k j) :
    positivityFactor mMinus mPlus i k = 0 := by
  classical
  rw [positivityFactor_eq_ite]
  have hempty : ¬ (Finset.univ.filter (fun l : Fin N_j => mMinus i k l < 0)).Nonempty := by
    rintro ⟨l, hl⟩; exact not_lt_of_ge (hmMinus l) (Finset.mem_filter.mp hl).2
  simp [hempty]

/-- Every negative entry of `mMinus` in cell `(i, k)` bounds `positivityFactor` from below by the
cancellation ratio `-mMinus / (mPlus - mMinus)`. -/
theorem le_positivityFactor_of_neg {N_j : ℕ} {mMinus mPlus : ι → κ → Fin N_j → ℝ}
    {i : ι} {k : κ} {j : Fin N_j} (hneg : mMinus i k j < 0) :
    (-mMinus i k j) / (mPlus i k j - mMinus i k j) ≤ positivityFactor mMinus mPlus i k := by
  classical
  rw [positivityFactor_eq_ite]
  have hj_mem : j ∈ Finset.univ.filter (fun l : Fin N_j => mMinus i k l < 0) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ j, hneg⟩
  have hs : (Finset.univ.filter (fun l : Fin N_j => mMinus i k l < 0)).Nonempty := ⟨j, hj_mem⟩
  dsimp only
  split_ifs
  exact Finset.le_sup' (fun l => (-mMinus i k l) / (mPlus i k l - mMinus i k l)) hj_mem

/-- If `0 ≤ c` and every negative entry of `mMinus` has ratio at most `c`, then
`positivityFactor mMinus mPlus i k ≤ c`. -/
theorem positivityFactor_le_of_forall_neg {N_j : ℕ} {mMinus mPlus : ι → κ → Fin N_j → ℝ}
    {i : ι} {k : κ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ j : Fin N_j, mMinus i k j < 0 → (-mMinus i k j) / (mPlus i k j - mMinus i k j) ≤ c) :
    positivityFactor mMinus mPlus i k ≤ c := by
  classical
  rw [positivityFactor_eq_ite]
  dsimp only
  split_ifs with hs
  · refine Finset.sup'_le hs _ (fun l hl => ?_)
    exact h l (Finset.mem_filter.mp hl).2
  · exact hc

/-- The positivity factor $\lambda|_i^k$ lies in $[0, 1]$ whenever $m_r^+|_{i,j}^k \ge 0$. -/
theorem positivityFactor_mem_Icc {N_j : ℕ} {mMinus mPlus : ι → κ → Fin N_j → ℝ}
    {i : ι} {k : κ} (hmPlus : ∀ j : Fin N_j, 0 ≤ mPlus i k j) :
    positivityFactor mMinus mPlus i k ∈ Set.Icc 0 1 := by
  classical
  rw [positivityFactor_eq_ite]
  dsimp only
  split_ifs with hs
  · refine ⟨?_, ?_⟩
    · obtain ⟨l, hl⟩ := hs
      have hneg : mMinus i k l < 0 := (Finset.mem_filter.mp hl).2
      have hden : 0 < mPlus i k l - mMinus i k l := by linarith [hmPlus l]
      have hle : 0 ≤ (-mMinus i k l) / (mPlus i k l - mMinus i k l) :=
        div_nonneg (by linarith) hden.le
      exact le_trans hle
        (Finset.le_sup' (fun j => (-mMinus i k j) / (mPlus i k j - mMinus i k j)) hl)
    · refine Finset.sup'_le hs _ (fun l hl => ?_)
      have hneg : mMinus i k l < 0 := (Finset.mem_filter.mp hl).2
      have hden : 0 < mPlus i k l - mMinus i k l := by linarith [hmPlus l]
      rw [div_le_one hden]
      linarith [hmPlus l]
  · exact ⟨le_rfl, zero_le_one⟩

/-- Positivity blending operator $\Lambda[m^-, m^+]$ (, Eq.
`\ref{eqn:Lambda}`, line 761): $(1 - \lambda) m^- + \lambda m^+$. -/
def positivityBlend {N_j : ℕ} (lam : ι → κ → ℝ) (mMinus mPlus : ι → κ → Fin N_j → ℝ)
    (i : ι) (k : κ) (j : Fin N_j) : ℝ :=
  (1 - lam i k) * mMinus i k j + lam i k * mPlus i k j

theorem positivityBlend_def {N_j : ℕ} (lam : ι → κ → ℝ) (mMinus mPlus : ι → κ → Fin N_j → ℝ) :
    positivityBlend lam mMinus mPlus = fun i k j =>
      (1 - lam i k) * mMinus i k j + lam i k * mPlus i k j := by rfl

@[simp]
theorem positivityBlend_apply {N_j : ℕ} (lam : ι → κ → ℝ) (mMinus mPlus : ι → κ → Fin N_j → ℝ)
    (i : ι) (k : κ) (j : Fin N_j) :
    positivityBlend lam mMinus mPlus i k j =
      (1 - lam i k) * mMinus i k j + lam i k * mPlus i k j := by rfl

/-- Any limiter $\lambda \in [\lambda_*, 1]$ above `positivityFactor` yields nonnegative blended
values when $m^+ \ge 0$ (supporting shared multi-species $\lambda$, line 786). -/
theorem positivityBlend_nonneg_of_ge {N_j : ℕ} {lam : ι → κ → ℝ}
    {mMinus mPlus : ι → κ → Fin N_j → ℝ} {i : ι} {k : κ}
    (hge : positivityFactor mMinus mPlus i k ≤ lam i k) (hle : lam i k ≤ 1)
    (hmPlus : ∀ j : Fin N_j, 0 ≤ mPlus i k j) (j : Fin N_j) :
    0 ≤ positivityBlend lam mMinus mPlus i k j := by
  rw [positivityBlend_apply]
  have h0 : 0 ≤ lam i k := le_trans (positivityFactor_mem_Icc hmPlus).1 hge
  by_cases hj : 0 ≤ mMinus i k j
  · exact add_nonneg (mul_nonneg (sub_nonneg.mpr hle) hj) (mul_nonneg h0 (hmPlus j))
  · have hneg : mMinus i k j < 0 := lt_of_not_ge hj
    have hsup : (-mMinus i k j) / (mPlus i k j - mMinus i k j) ≤ lam i k :=
      le_trans (le_positivityFactor_of_neg hneg) hge
    have hden : 0 < mPlus i k j - mMinus i k j := by linarith [hmPlus j]
    rw [div_le_iff₀ hden] at hsup
    linarith

/-- Property 7 (`\ref{prop:moisture positivity}`, Eq. `\ref{eqn:Lambda}`): $\Lambda[m^-, m^+] \ge 0$
with the positivity factor Eq. (`\ref{eqn:positivity factor}`) whenever $m^+ \ge 0$. -/
theorem positivityBlend_nonneg {N_j : ℕ} {mMinus mPlus : ι → κ → Fin N_j → ℝ} {i : ι} {k : κ}
    (hmPlus : ∀ j : Fin N_j, 0 ≤ mPlus i k j) (j : Fin N_j) :
    0 ≤ positivityBlend (positivityFactor mMinus mPlus) mMinus mPlus i k j :=
  positivityBlend_nonneg_of_ge le_rfl (positivityFactor_mem_Icc hmPlus).2 hmPlus j

/-- When $m^-$ is already nonnegative in coarse cell `(i, k)`, `positivityFactor` vanishes and
$\Lambda[m^-, m^+]$ equals $m^-$. -/
theorem positivityBlend_eq_fst_of_nonneg {N_j : ℕ} (mMinus mPlus : ι → κ → Fin N_j → ℝ)
    {i : ι} {k : κ} (hmMinus : ∀ j : Fin N_j, 0 ≤ mMinus i k j) (j : Fin N_j) :
    positivityBlend (positivityFactor mMinus mPlus) mMinus mPlus i k j = mMinus i k j := by
  simp [positivityBlend_apply, positivityFactor_eq_zero_of_nonneg hmMinus]

/-- Shared multi-species positivity factor (Section 4.5.3, line 786): the maximum of the
individual species positivity factors in cell `(i, k)`, used across all moisture species to preserve
linear correlations. -/
noncomputable def sharedPositivityFactor {N_r N_j : ℕ}
    (mMinus mPlus : Fin N_r → ι → κ → Fin N_j → ℝ) (i : ι) (k : κ) : ℝ :=
  if hr : 0 < N_r then
    have hne : (Finset.univ : Finset (Fin N_r)).Nonempty :=
      Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hr)
    Finset.univ.sup' hne (fun r => positivityFactor (mMinus r) (mPlus r) i k)
  else 0

theorem sharedPositivityFactor_def {N_r N_j : ℕ}
    (mMinus mPlus : Fin N_r → ι → κ → Fin N_j → ℝ) :
    sharedPositivityFactor mMinus mPlus = fun i k =>
      if hr : 0 < N_r then
        have hne : (Finset.univ : Finset (Fin N_r)).Nonempty :=
          Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hr)
        Finset.univ.sup' hne (fun r => positivityFactor (mMinus r) (mPlus r) i k)
      else 0 := by rfl

/-- Each species' individual positivity factor is bounded by `sharedPositivityFactor`. -/
theorem positivityFactor_le_sharedPositivityFactor {N_r N_j : ℕ}
    (mMinus mPlus : Fin N_r → ι → κ → Fin N_j → ℝ) (i : ι) (k : κ) (r : Fin N_r) :
    positivityFactor (mMinus r) (mPlus r) i k ≤ sharedPositivityFactor mMinus mPlus i k := by
  have hr : 0 < N_r := Fin.pos r
  rw [sharedPositivityFactor_def]
  dsimp only
  split_ifs
  exact Finset.le_sup' (fun r' => positivityFactor (mMinus r') (mPlus r') i k) (Finset.mem_univ r)

/-- The shared multi-species positivity factor lies in `[0, 1]` whenever all species satisfy
`0 ≤ mPlus r i k j`. -/
theorem sharedPositivityFactor_mem_Icc {N_r N_j : ℕ}
    {mMinus mPlus : Fin N_r → ι → κ → Fin N_j → ℝ} {i : ι} {k : κ}
    (hmPlus : ∀ (r : Fin N_r) (j : Fin N_j), 0 ≤ mPlus r i k j) :
    sharedPositivityFactor mMinus mPlus i k ∈ Set.Icc 0 1 := by
  rw [sharedPositivityFactor_def]
  dsimp only
  split_ifs with hr
  · set hne : (Finset.univ : Finset (Fin N_r)).Nonempty :=
      Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hr)
    let r0 : Fin N_r := ⟨0, hr⟩
    refine ⟨le_trans (positivityFactor_mem_Icc (hmPlus r0)).1
        (Finset.le_sup' (fun r => positivityFactor (mMinus r) (mPlus r) i k)
          (Finset.mem_univ r0)),
      Finset.sup'_le hne _ (fun r _ => (positivityFactor_mem_Icc (hmPlus r)).2)⟩
  · exact ⟨le_rfl, zero_le_one⟩

/-- Blending with `sharedPositivityFactor` ensures nonnegativity for every species `r` (Property 7
+ line 786). -/
theorem positivityBlend_shared_nonneg {N_r N_j : ℕ}
    {mMinus mPlus : Fin N_r → ι → κ → Fin N_j → ℝ} {i : ι} {k : κ}
    (hmPlus : ∀ (r : Fin N_r) (j : Fin N_j), 0 ≤ mPlus r i k j)
    (r : Fin N_r) (j : Fin N_j) :
    0 ≤ positivityBlend (sharedPositivityFactor mMinus mPlus) (mMinus r) (mPlus r) i k j :=
  positivityBlend_nonneg_of_ge (positivityFactor_le_sharedPositivityFactor mMinus mPlus i k r)
    (sharedPositivityFactor_mem_Icc hmPlus).2 (hmPlus r) j

/-- Blending with any shared limiter `lam` preserves affine linear correlations (Property 8,
line 786). -/
theorem positivityBlend_shared_linear_corr {N_j : ℕ} (lam : ι → κ → ℝ)
    {mMinus₁ mMinus₂ mPlus₁ mPlus₂ : ι → κ → Fin N_j → ℝ} {α β : ℝ}
    (hMinus : mMinus₁ = fun i k j => α * mMinus₂ i k j + β)
    (hPlus : mPlus₁ = fun i k j => α * mPlus₂ i k j + β) :
    positivityBlend lam mMinus₁ mPlus₁ =
      fun i k j => α * positivityBlend lam mMinus₂ mPlus₂ i k j + β := by
  ext i k j
  simp only [positivityBlend_apply, hMinus, hPlus]
  ring

/-- Limited moisture prolongation $\mathcal{B}_m$ using the cellwise positivity factor
(Eqs. `\ref{eqn:positivity factor}` and line 782). -/
noncomputable def moistureProlongationLimited (N_j : ℕ) {N_k : ℕ}
    (Vc : ι → Fin N_k → ℝ) (VcTilde : ι → Fin (N_k + 1) → ℝ)
    (Vf : ι → Fin N_k → Fin N_j → ℝ) (VfTilde : ι → Fin (N_k + 1) → Fin N_j → ℝ)
    (rho_d : ι → Fin N_k → ℝ) (rhoHat_d : ι → Fin N_k → Fin N_j → ℝ)
    (R_theta : (ι → Fin (N_k + 1) → ℝ) →ₗ[ℝ] (ι → Fin (N_k + 1) → Fin N_j → ℝ))
    (m : ι → Fin (N_k + 1) → ℝ) : ι → Fin (N_k + 1) → Fin N_j → ℝ :=
  let mMinus := moistureProlongationRaw N_j Vc VcTilde Vf VfTilde rho_d rhoHat_d R_theta m
  let mPlus := moistureIdentification N_j Vc VcTilde Vf VfTilde rho_d rhoHat_d m
  moistureProlongation N_j Vc VcTilde Vf VfTilde rho_d rhoHat_d R_theta
    (positivityFactor mMinus mPlus) m

theorem moistureProlongationLimited_def (N_j : ℕ) {N_k : ℕ}
    (Vc : ι → Fin N_k → ℝ) (VcTilde : ι → Fin (N_k + 1) → ℝ)
    (Vf : ι → Fin N_k → Fin N_j → ℝ) (VfTilde : ι → Fin (N_k + 1) → Fin N_j → ℝ)
    (rho_d : ι → Fin N_k → ℝ) (rhoHat_d : ι → Fin N_k → Fin N_j → ℝ)
    (R_theta : (ι → Fin (N_k + 1) → ℝ) →ₗ[ℝ] (ι → Fin (N_k + 1) → Fin N_j → ℝ))
    (m : ι → Fin (N_k + 1) → ℝ) :
    moistureProlongationLimited N_j Vc VcTilde Vf VfTilde rho_d rhoHat_d R_theta m =
      let mMinus := moistureProlongationRaw N_j Vc VcTilde Vf VfTilde rho_d rhoHat_d R_theta m
      let mPlus := moistureIdentification N_j Vc VcTilde Vf VfTilde rho_d rhoHat_d m
      moistureProlongation N_j Vc VcTilde Vf VfTilde rho_d rhoHat_d R_theta
        (positivityFactor mMinus mPlus) m := by rfl

@[simp]
theorem moistureProlongationLimited_apply (N_j : ℕ) {N_k : ℕ}
    (Vc : ι → Fin N_k → ℝ) (VcTilde : ι → Fin (N_k + 1) → ℝ)
    (Vf : ι → Fin N_k → Fin N_j → ℝ) (VfTilde : ι → Fin (N_k + 1) → Fin N_j → ℝ)
    (rho_d : ι → Fin N_k → ℝ) (rhoHat_d : ι → Fin N_k → Fin N_j → ℝ)
    (R_theta : (ι → Fin (N_k + 1) → ℝ) →ₗ[ℝ] (ι → Fin (N_k + 1) → Fin N_j → ℝ))
    (m : ι → Fin (N_k + 1) → ℝ) (i : ι) (k : Fin (N_k + 1)) (j : Fin N_j) :
    moistureProlongationLimited N_j Vc VcTilde Vf VfTilde rho_d rhoHat_d R_theta m i k j =
      positivityBlend
        (positivityFactor
          (moistureProlongationRaw N_j Vc VcTilde Vf VfTilde rho_d rhoHat_d R_theta m)
          (moistureIdentification N_j Vc VcTilde Vf VfTilde rho_d rhoHat_d m))
        (moistureProlongationRaw N_j Vc VcTilde Vf VfTilde rho_d rhoHat_d R_theta m)
        (moistureIdentification N_j Vc VcTilde Vf VfTilde rho_d rhoHat_d m) i k j := by
  rw [moistureProlongationLimited_def]
  dsimp only
  rw [moistureProlongation_apply]
  rfl

/-- Zero preservation for `moistureProlongationLimited` (Requirement 2). -/
theorem moistureProlongationLimited_zero (N_j : ℕ) {N_k : ℕ}
    (Vc : ι → Fin N_k → ℝ) (VcTilde : ι → Fin (N_k + 1) → ℝ)
    (Vf : ι → Fin N_k → Fin N_j → ℝ) (VfTilde : ι → Fin (N_k + 1) → Fin N_j → ℝ)
    (rho_d : ι → Fin N_k → ℝ) (rhoHat_d : ι → Fin N_k → Fin N_j → ℝ)
    (R_theta : (ι → Fin (N_k + 1) → ℝ) →ₗ[ℝ] (ι → Fin (N_k + 1) → Fin N_j → ℝ)) :
    moistureProlongationLimited N_j Vc VcTilde Vf VfTilde rho_d rhoHat_d R_theta 0 = 0 := by
  ext i k j
  simp [moistureProlongationLimited_apply, positivityBlend_apply, map_zero]

/-- Positivity preservation for `moistureProlongationLimited` (Eq. (52) at line 782, Property 7)
whenever `moistureIdentification ... m` is nonnegative. -/
theorem moistureProlongationLimited_nonneg (N_j : ℕ) {N_k : ℕ}
    (Vc : ι → Fin N_k → ℝ) (VcTilde : ι → Fin (N_k + 1) → ℝ)
    (Vf : ι → Fin N_k → Fin N_j → ℝ) (VfTilde : ι → Fin (N_k + 1) → Fin N_j → ℝ)
    (rho_d : ι → Fin N_k → ℝ) (rhoHat_d : ι → Fin N_k → Fin N_j → ℝ)
    (R_theta : (ι → Fin (N_k + 1) → ℝ) →ₗ[ℝ] (ι → Fin (N_k + 1) → Fin N_j → ℝ))
    (m : ι → Fin (N_k + 1) → ℝ) {i : ι} {k : Fin (N_k + 1)}
    (hmPlus : ∀ j : Fin N_j,
      0 ≤ moistureIdentification N_j Vc VcTilde Vf VfTilde rho_d rhoHat_d m i k j)
    (j : Fin N_j) :
    0 ≤ moistureProlongationLimited N_j Vc VcTilde Vf VfTilde rho_d rhoHat_d R_theta m i k j := by
  rw [moistureProlongationLimited_apply]
  exact positivityBlend_nonneg hmPlus j

/-- Property 6 for nonnegative constants $C \ge 0$ under `moistureProlongationLimited`: since
$\mathcal{B}_m^\dagger[C] = C \ge 0$, the positivity factor vanishes ($\lambda = 0$) and
`moistureProlongationLimited` preserves $C$ identically. -/
theorem moistureProlongationLimited_const_of_nonneg {N_j N_k : ℕ}
    {Vc : ι → Fin N_k → ℝ} {VcTilde : ι → Fin (N_k + 1) → ℝ}
    {Vf : ι → Fin N_k → Fin N_j → ℝ} {VfTilde : ι → Fin (N_k + 1) → Fin N_j → ℝ}
    (hVc : ∀ i r, Vc i r ≠ 0) (hVcT : ∀ i k, VcTilde i k ≠ 0)
    (hVfT : ∀ i k j, VfTilde i k j ≠ 0)
    (rho_d : ι → Fin N_k → ℝ) (rhoHat_d : ι → Fin N_k → Fin N_j → ℝ)
    (hQrho : ∀ i k, shiftedDensityOp Vc VcTilde (densityRestriction Vc Vf rhoHat_d) i k ≠ 0)
    (R_theta : (ι → Fin (N_k + 1) → ℝ) →ₗ[ℝ] (ι → Fin (N_k + 1) → Fin N_j → ℝ))
    {c : ℝ} (hc : 0 ≤ c) (hR : R_theta (fun _ _ => c) = fun _ _ _ => c) :
    moistureProlongationLimited N_j Vc VcTilde Vf VfTilde rho_d rhoHat_d R_theta
      (fun _ _ => c) = fun _ _ _ => c := by
  ext i k j
  rw [moistureProlongationLimited_apply,
    moistureProlongationRaw_const hVc hVcT hVfT rho_d rhoHat_d hQrho R_theta hR]
  exact positivityBlend_eq_fst_of_nonneg _ _ (fun _ => hc) j

/-- Multi-species limited moisture prolongation (Section 4.5.3, line 786) applying a common
cellwise maximum positivity factor across all $N_r$ moisture species `mSpecies`. -/
noncomputable def moistureProlongationShared (N_r N_j : ℕ) {N_k : ℕ}
    (Vc : ι → Fin N_k → ℝ) (VcTilde : ι → Fin (N_k + 1) → ℝ)
    (Vf : ι → Fin N_k → Fin N_j → ℝ) (VfTilde : ι → Fin (N_k + 1) → Fin N_j → ℝ)
    (rho_d : ι → Fin N_k → ℝ) (rhoHat_d : ι → Fin N_k → Fin N_j → ℝ)
    (R_theta : (ι → Fin (N_k + 1) → ℝ) →ₗ[ℝ] (ι → Fin (N_k + 1) → Fin N_j → ℝ))
    (mSpecies : Fin N_r → ι → Fin (N_k + 1) → ℝ) (r : Fin N_r) :
    ι → Fin (N_k + 1) → Fin N_j → ℝ :=
  let mMinus := fun r' =>
    moistureProlongationRaw N_j Vc VcTilde Vf VfTilde rho_d rhoHat_d R_theta (mSpecies r')
  let mPlus := fun r' =>
    moistureIdentification N_j Vc VcTilde Vf VfTilde rho_d rhoHat_d (mSpecies r')
  moistureProlongation N_j Vc VcTilde Vf VfTilde rho_d rhoHat_d R_theta
    (sharedPositivityFactor mMinus mPlus) (mSpecies r)

theorem moistureProlongationShared_def (N_r N_j : ℕ) {N_k : ℕ}
    (Vc : ι → Fin N_k → ℝ) (VcTilde : ι → Fin (N_k + 1) → ℝ)
    (Vf : ι → Fin N_k → Fin N_j → ℝ) (VfTilde : ι → Fin (N_k + 1) → Fin N_j → ℝ)
    (rho_d : ι → Fin N_k → ℝ) (rhoHat_d : ι → Fin N_k → Fin N_j → ℝ)
    (R_theta : (ι → Fin (N_k + 1) → ℝ) →ₗ[ℝ] (ι → Fin (N_k + 1) → Fin N_j → ℝ))
    (mSpecies : Fin N_r → ι → Fin (N_k + 1) → ℝ) (r : Fin N_r) :
    moistureProlongationShared N_r N_j Vc VcTilde Vf VfTilde rho_d rhoHat_d R_theta mSpecies r =
      let mMinus := fun r' =>
        moistureProlongationRaw N_j Vc VcTilde Vf VfTilde rho_d rhoHat_d R_theta (mSpecies r')
      let mPlus := fun r' =>
        moistureIdentification N_j Vc VcTilde Vf VfTilde rho_d rhoHat_d (mSpecies r')
      moistureProlongation N_j Vc VcTilde Vf VfTilde rho_d rhoHat_d R_theta
        (sharedPositivityFactor mMinus mPlus) (mSpecies r) := by rfl

/-- Multi-species positivity preservation (Property 7, line 786) for
`moistureProlongationShared`. -/
theorem moistureProlongationShared_nonneg (N_r N_j : ℕ) {N_k : ℕ}
    (Vc : ι → Fin N_k → ℝ) (VcTilde : ι → Fin (N_k + 1) → ℝ)
    (Vf : ι → Fin N_k → Fin N_j → ℝ) (VfTilde : ι → Fin (N_k + 1) → Fin N_j → ℝ)
    (rho_d : ι → Fin N_k → ℝ) (rhoHat_d : ι → Fin N_k → Fin N_j → ℝ)
    (R_theta : (ι → Fin (N_k + 1) → ℝ) →ₗ[ℝ] (ι → Fin (N_k + 1) → Fin N_j → ℝ))
    (mSpecies : Fin N_r → ι → Fin (N_k + 1) → ℝ) {i : ι} {k : Fin (N_k + 1)}
    (hmPlus : ∀ r j,
      0 ≤ moistureIdentification N_j Vc VcTilde Vf VfTilde rho_d rhoHat_d (mSpecies r) i k j)
    (r : Fin N_r) (j : Fin N_j) :
    0 ≤ moistureProlongationShared N_r N_j Vc VcTilde Vf VfTilde rho_d rhoHat_d R_theta
      mSpecies r i k j := by
  rw [moistureProlongationShared_def]
  dsimp only
  rw [moistureProlongation_apply]
  exact positivityBlend_shared_nonneg hmPlus r j

/-- Simultaneous Property 7 + Property 8 (line 786): with the shared multi-species positivity
factor and $\widehat{\rho}_d = \mathcal{I}_\rho[\rho_d]$, `moistureProlongationShared` preserves
affine linear correlations between any two species `r₁, r₂`. -/
theorem moistureProlongationShared_linear_corr {N_r N_j N_k : ℕ} (hNj : 0 < N_j)
    {Vc : ι → Fin N_k → ℝ} {VcTilde : ι → Fin (N_k + 1) → ℝ}
    {Vf : ι → Fin N_k → Fin N_j → ℝ} {VfTilde : ι → Fin (N_k + 1) → Fin N_j → ℝ}
    (hVc : ∀ i r, Vc i r ≠ 0) (hVf : ∀ i r j, Vf i r j ≠ 0)
    (hVcT : ∀ i k, VcTilde i k ≠ 0) (hVfT : ∀ i k j, VfTilde i k j ≠ 0)
    (rho_d : ι → Fin N_k → ℝ) (hQrhoC : ∀ i k, shiftedDensityOp Vc VcTilde rho_d i k ≠ 0)
    (R_theta : (ι → Fin (N_k + 1) → ℝ) →ₗ[ℝ] (ι → Fin (N_k + 1) → Fin N_j → ℝ))
    (mSpecies : Fin N_r → ι → Fin (N_k + 1) → ℝ) {r₁ r₂ : Fin N_r} {α β : ℝ}
    (hR : R_theta (fun _ _ => β) = fun _ _ _ => β)
    (hcorr : mSpecies r₁ = fun i k => α * mSpecies r₂ i k + β) :
    moistureProlongationShared N_r N_j Vc VcTilde Vf VfTilde rho_d
        (densityIdentification N_j Vc Vf rho_d) R_theta mSpecies r₁ = fun i k j =>
      α * moistureProlongationShared N_r N_j Vc VcTilde Vf VfTilde rho_d
        (densityIdentification N_j Vc Vf rho_d) R_theta mSpecies r₂ i k j + β :=
  moistureProlongation_linear_corr hNj hVc hVf hVcT hVfT rho_d hQrhoC R_theta _ hR hcorr

/-- Fine-mesh physical parametrisation moisture update (Figure `\ref{fig:moisture_mapping}`, upper
branch): $m_r^{n+1} = m_r^n + \mathcal{A}_m[\Delta\widehat{\mathcal{P}}[\mathcal{B}_m^{\mathrm{lim}}
[m_r^n]]]$. -/
noncomputable def fineMoisturePhysicsStep (N_j : ℕ) {N_k : ℕ}
    (Vc : ι → Fin N_k → ℝ) (VcTilde : ι → Fin (N_k + 1) → ℝ)
    (Vf : ι → Fin N_k → Fin N_j → ℝ) (VfTilde : ι → Fin (N_k + 1) → Fin N_j → ℝ)
    (rho_d : ι → Fin N_k → ℝ) (rhoHat_d : ι → Fin N_k → Fin N_j → ℝ)
    (R_theta : (ι → Fin (N_k + 1) → ℝ) →ₗ[ℝ] (ι → Fin (N_k + 1) → Fin N_j → ℝ))
    (Pf : (ι → Fin (N_k + 1) → Fin N_j → ℝ) → (ι → Fin (N_k + 1) → Fin N_j → ℝ))
    (m_n : ι → Fin (N_k + 1) → ℝ) : ι → Fin (N_k + 1) → ℝ :=
  let mHat_n := moistureProlongationLimited N_j Vc VcTilde Vf VfTilde rho_d rhoHat_d R_theta m_n
  m_n + moistureRestriction Vc VcTilde Vf VfTilde rhoHat_d (paramIncrement Pf mHat_n)

theorem fineMoisturePhysicsStep_def (N_j : ℕ) {N_k : ℕ}
    (Vc : ι → Fin N_k → ℝ) (VcTilde : ι → Fin (N_k + 1) → ℝ)
    (Vf : ι → Fin N_k → Fin N_j → ℝ) (VfTilde : ι → Fin (N_k + 1) → Fin N_j → ℝ)
    (rho_d : ι → Fin N_k → ℝ) (rhoHat_d : ι → Fin N_k → Fin N_j → ℝ)
    (R_theta : (ι → Fin (N_k + 1) → ℝ) →ₗ[ℝ] (ι → Fin (N_k + 1) → Fin N_j → ℝ))
    (Pf : (ι → Fin (N_k + 1) → Fin N_j → ℝ) → (ι → Fin (N_k + 1) → Fin N_j → ℝ))
    (m_n : ι → Fin (N_k + 1) → ℝ) :
    fineMoisturePhysicsStep N_j Vc VcTilde Vf VfTilde rho_d rhoHat_d R_theta Pf m_n =
      let mHat_n := moistureProlongationLimited N_j Vc VcTilde Vf VfTilde rho_d rhoHat_d R_theta m_n
      m_n + moistureRestriction Vc VcTilde Vf VfTilde rhoHat_d (paramIncrement Pf mHat_n) := by rfl

@[simp]
theorem fineMoisturePhysicsStep_apply (N_j : ℕ) {N_k : ℕ}
    (Vc : ι → Fin N_k → ℝ) (VcTilde : ι → Fin (N_k + 1) → ℝ)
    (Vf : ι → Fin N_k → Fin N_j → ℝ) (VfTilde : ι → Fin (N_k + 1) → Fin N_j → ℝ)
    (rho_d : ι → Fin N_k → ℝ) (rhoHat_d : ι → Fin N_k → Fin N_j → ℝ)
    (R_theta : (ι → Fin (N_k + 1) → ℝ) →ₗ[ℝ] (ι → Fin (N_k + 1) → Fin N_j → ℝ))
    (Pf : (ι → Fin (N_k + 1) → Fin N_j → ℝ) → (ι → Fin (N_k + 1) → Fin N_j → ℝ))
    (m_n : ι → Fin (N_k + 1) → ℝ) (i : ι) (k : Fin (N_k + 1)) :
    fineMoisturePhysicsStep N_j Vc VcTilde Vf VfTilde rho_d rhoHat_d R_theta Pf m_n i k =
      m_n i k + moistureRestriction Vc VcTilde Vf VfTilde rhoHat_d
        (paramIncrement Pf
          (moistureProlongationLimited N_j Vc VcTilde Vf VfTilde rho_d rhoHat_d R_theta m_n))
        i k := by rfl

/-- Steady-state preservation (Property 2, `\ref{prop:steady-state}`) for
`fineMoisturePhysicsStep`. -/
theorem fineMoisturePhysicsStep_steady_state (N_j : ℕ) {N_k : ℕ}
    (Vc : ι → Fin N_k → ℝ) (VcTilde : ι → Fin (N_k + 1) → ℝ)
    (Vf : ι → Fin N_k → Fin N_j → ℝ) (VfTilde : ι → Fin (N_k + 1) → Fin N_j → ℝ)
    (rho_d : ι → Fin N_k → ℝ) (rhoHat_d : ι → Fin N_k → Fin N_j → ℝ)
    (R_theta : (ι → Fin (N_k + 1) → ℝ) →ₗ[ℝ] (ι → Fin (N_k + 1) → Fin N_j → ℝ))
    (Pf : (ι → Fin (N_k + 1) → Fin N_j → ℝ) → (ι → Fin (N_k + 1) → Fin N_j → ℝ))
    (m_n : ι → Fin (N_k + 1) → ℝ)
    (hPf : Pf (moistureProlongationLimited N_j Vc VcTilde Vf VfTilde rho_d rhoHat_d R_theta m_n) =
      moistureProlongationLimited N_j Vc VcTilde Vf VfTilde rho_d rhoHat_d R_theta m_n) :
    fineMoisturePhysicsStep N_j Vc VcTilde Vf VfTilde rho_d rhoHat_d R_theta Pf m_n = m_n := by
  rw [fineMoisturePhysicsStep_def]
  dsimp only
  rw [paramIncrement_eq_zero_of_fixed hPf, map_zero, add_zero]

/-- Coarse-mesh physical parametrisation moisture update (, Eqs. at lines
791, 796, and 801; Figure `\ref{fig:moisture_mapping}`, lower branch): blends
$m_r^\dagger = m_r^n + \mathcal{B}_m^\dagger[\Delta\overline{\mathcal{P}}[\mathcal{A}_m[m_r^n]]]$
with $m_r^I = \mathcal{I}_m[\mathcal{A}_m[m_r^n] + \Delta\overline{\mathcal{P}}
[\mathcal{A}_m[m_r^n]]]$ via $\Lambda$. -/
noncomputable def coarseMoisturePhysicsStep (N_j : ℕ) {N_k : ℕ}
    (Vc : ι → Fin N_k → ℝ) (VcTilde : ι → Fin (N_k + 1) → ℝ)
    (Vf : ι → Fin N_k → Fin N_j → ℝ) (VfTilde : ι → Fin (N_k + 1) → Fin N_j → ℝ)
    (rho_d : ι → Fin N_k → ℝ) (rhoHat_d : ι → Fin N_k → Fin N_j → ℝ)
    (R_theta : (ι → Fin (N_k + 1) → ℝ) →ₗ[ℝ] (ι → Fin (N_k + 1) → Fin N_j → ℝ))
    (Pc : (ι → Fin (N_k + 1) → ℝ) → (ι → Fin (N_k + 1) → ℝ))
    (m_n : ι → Fin (N_k + 1) → Fin N_j → ℝ) : ι → Fin (N_k + 1) → Fin N_j → ℝ :=
  let mBar := moistureRestriction Vc VcTilde Vf VfTilde rhoHat_d m_n
  let mDagger := m_n + moistureProlongationRaw N_j Vc VcTilde Vf VfTilde rho_d rhoHat_d R_theta
    (paramIncrement Pc mBar)
  let mI := moistureIdentification N_j Vc VcTilde Vf VfTilde rho_d rhoHat_d
    (mBar + paramIncrement Pc mBar)
  positivityBlend (positivityFactor mDagger mI) mDagger mI

theorem coarseMoisturePhysicsStep_def (N_j : ℕ) {N_k : ℕ}
    (Vc : ι → Fin N_k → ℝ) (VcTilde : ι → Fin (N_k + 1) → ℝ)
    (Vf : ι → Fin N_k → Fin N_j → ℝ) (VfTilde : ι → Fin (N_k + 1) → Fin N_j → ℝ)
    (rho_d : ι → Fin N_k → ℝ) (rhoHat_d : ι → Fin N_k → Fin N_j → ℝ)
    (R_theta : (ι → Fin (N_k + 1) → ℝ) →ₗ[ℝ] (ι → Fin (N_k + 1) → Fin N_j → ℝ))
    (Pc : (ι → Fin (N_k + 1) → ℝ) → (ι → Fin (N_k + 1) → ℝ))
    (m_n : ι → Fin (N_k + 1) → Fin N_j → ℝ) :
    coarseMoisturePhysicsStep N_j Vc VcTilde Vf VfTilde rho_d rhoHat_d R_theta Pc m_n =
      let mBar := moistureRestriction Vc VcTilde Vf VfTilde rhoHat_d m_n
      let mDagger := m_n + moistureProlongationRaw N_j Vc VcTilde Vf VfTilde rho_d rhoHat_d R_theta
        (paramIncrement Pc mBar)
      let mI := moistureIdentification N_j Vc VcTilde Vf VfTilde rho_d rhoHat_d
        (mBar + paramIncrement Pc mBar)
      positivityBlend (positivityFactor mDagger mI) mDagger mI := by rfl

@[simp]
theorem coarseMoisturePhysicsStep_apply (N_j : ℕ) {N_k : ℕ}
    (Vc : ι → Fin N_k → ℝ) (VcTilde : ι → Fin (N_k + 1) → ℝ)
    (Vf : ι → Fin N_k → Fin N_j → ℝ) (VfTilde : ι → Fin (N_k + 1) → Fin N_j → ℝ)
    (rho_d : ι → Fin N_k → ℝ) (rhoHat_d : ι → Fin N_k → Fin N_j → ℝ)
    (R_theta : (ι → Fin (N_k + 1) → ℝ) →ₗ[ℝ] (ι → Fin (N_k + 1) → Fin N_j → ℝ))
    (Pc : (ι → Fin (N_k + 1) → ℝ) → (ι → Fin (N_k + 1) → ℝ))
    (m_n : ι → Fin (N_k + 1) → Fin N_j → ℝ) (i : ι) (k : Fin (N_k + 1)) (j : Fin N_j) :
    coarseMoisturePhysicsStep N_j Vc VcTilde Vf VfTilde rho_d rhoHat_d R_theta Pc m_n i k j =
      let mBar := moistureRestriction Vc VcTilde Vf VfTilde rhoHat_d m_n
      let mDagger := m_n + moistureProlongationRaw N_j Vc VcTilde Vf VfTilde rho_d rhoHat_d R_theta
        (paramIncrement Pc mBar)
      let mI := moistureIdentification N_j Vc VcTilde Vf VfTilde rho_d rhoHat_d
        (mBar + paramIncrement Pc mBar)
      positivityBlend (positivityFactor mDagger mI) mDagger mI i k j := by
  rw [coarseMoisturePhysicsStep_def]

/-- Positivity preservation for `coarseMoisturePhysicsStep` (Eq. (55) at line 801, Property 7)
whenever $m_r^I \ge 0$. -/
theorem coarseMoisturePhysicsStep_nonneg (N_j : ℕ) {N_k : ℕ}
    (Vc : ι → Fin N_k → ℝ) (VcTilde : ι → Fin (N_k + 1) → ℝ)
    (Vf : ι → Fin N_k → Fin N_j → ℝ) (VfTilde : ι → Fin (N_k + 1) → Fin N_j → ℝ)
    (rho_d : ι → Fin N_k → ℝ) (rhoHat_d : ι → Fin N_k → Fin N_j → ℝ)
    (R_theta : (ι → Fin (N_k + 1) → ℝ) →ₗ[ℝ] (ι → Fin (N_k + 1) → Fin N_j → ℝ))
    (Pc : (ι → Fin (N_k + 1) → ℝ) → (ι → Fin (N_k + 1) → ℝ))
    (m_n : ι → Fin (N_k + 1) → Fin N_j → ℝ) {i : ι} {k : Fin (N_k + 1)}
    (hmI : ∀ j : Fin N_j, 0 ≤ moistureIdentification N_j Vc VcTilde Vf VfTilde rho_d rhoHat_d
      (moistureRestriction Vc VcTilde Vf VfTilde rhoHat_d m_n +
        paramIncrement Pc (moistureRestriction Vc VcTilde Vf VfTilde rhoHat_d m_n)) i k j)
    (j : Fin N_j) :
    0 ≤ coarseMoisturePhysicsStep N_j Vc VcTilde Vf VfTilde rho_d rhoHat_d R_theta Pc m_n
      i k j := by
  rw [coarseMoisturePhysicsStep_apply]
  exact positivityBlend_nonneg hmI j

/-- Steady-state preservation (Property 2, `\ref{prop:steady-state}`) for
`coarseMoisturePhysicsStep` on nonnegative `m_n`. -/
theorem coarseMoisturePhysicsStep_steady_state (N_j : ℕ) {N_k : ℕ}
    (Vc : ι → Fin N_k → ℝ) (VcTilde : ι → Fin (N_k + 1) → ℝ)
    (Vf : ι → Fin N_k → Fin N_j → ℝ) (VfTilde : ι → Fin (N_k + 1) → Fin N_j → ℝ)
    (rho_d : ι → Fin N_k → ℝ) (rhoHat_d : ι → Fin N_k → Fin N_j → ℝ)
    (R_theta : (ι → Fin (N_k + 1) → ℝ) →ₗ[ℝ] (ι → Fin (N_k + 1) → Fin N_j → ℝ))
    (Pc : (ι → Fin (N_k + 1) → ℝ) → (ι → Fin (N_k + 1) → ℝ))
    (m_n : ι → Fin (N_k + 1) → Fin N_j → ℝ)
    (hPc : Pc (moistureRestriction Vc VcTilde Vf VfTilde rhoHat_d m_n) =
      moistureRestriction Vc VcTilde Vf VfTilde rhoHat_d m_n)
    (hm_n : ∀ i k j, 0 ≤ m_n i k j) :
    coarseMoisturePhysicsStep N_j Vc VcTilde Vf VfTilde rho_d rhoHat_d R_theta Pc m_n = m_n := by
  ext i k j
  rw [coarseMoisturePhysicsStep_apply]
  dsimp only
  rw [paramIncrement_eq_zero_of_fixed hPc, map_zero, add_zero]
  exact positivityBlend_eq_fst_of_nonneg _ _ (hm_n i k) j

/-- Interior-level local moisture mass conservation for `coarseMoisturePhysicsStep`: at any
strictly interior shifted level $0 < k < N_k$, the fine-mesh shifted moisture mass after the
limited coarse-physics update equals the shifted moisture mass of `Pc (A_m m_n)`. -/
theorem coarseMoisturePhysicsStep_local_mass_conservation_int {N_j N_k : ℕ}
    (hNk : 2 ≤ N_k) (hNj : 0 < N_j)
    {Vc : ι → Fin N_k → ℝ} {VcTilde : ι → Fin (N_k + 1) → ℝ}
    {Vf : ι → Fin N_k → Fin N_j → ℝ} {VfTilde : ι → Fin (N_k + 1) → Fin N_j → ℝ}
    {rho_d : ι → Fin N_k → ℝ} {rhoHat_d : ι → Fin N_k → Fin N_j → ℝ}
    (hRho : densityRestriction Vc Vf rhoHat_d = rho_d)
    (R_theta : (ι → Fin (N_k + 1) → ℝ) →ₗ[ℝ] (ι → Fin (N_k + 1) → Fin N_j → ℝ))
    (Pc : (ι → Fin (N_k + 1) → ℝ) → (ι → Fin (N_k + 1) → ℝ))
    (m_n : ι → Fin (N_k + 1) → Fin N_j → ℝ) {i : ι} {k : Fin (N_k + 1)}
    (hk0 : 0 < k.val) (hkN : k.val < N_k)
    (hVcT : VcTilde i k ≠ 0) (hVfT : ∀ j : Fin N_j, VfTilde i k j ≠ 0)
    (hQrhoC : shiftedDensityOp Vc VcTilde rho_d i k ≠ 0)
    (hQrhoF : ∀ j : Fin N_j,
      shiftedDensityOp (fun (ij : ι × Fin N_j) r => Vf ij.1 r ij.2)
        (fun (ij : ι × Fin N_j) k' => VfTilde ij.1 k' ij.2)
        (fun (ij : ι × Fin N_j) r => rhoHat_d ij.1 r ij.2) (i, j) k ≠ 0) :
    ∑ j : Fin N_j,
      fineMoistDensity Vf VfTilde rhoHat_d
        (coarseMoisturePhysicsStep N_j Vc VcTilde Vf VfTilde rho_d rhoHat_d R_theta Pc m_n)
        i k j * VfTilde i k j =
      coarseMoistDensity Vc VcTilde rho_d
        (Pc (moistureRestriction Vc VcTilde Vf VfTilde rhoHat_d m_n)) i k * VcTilde i k := by
  set mBar := moistureRestriction Vc VcTilde Vf VfTilde rhoHat_d m_n
  set mRaw := moistureProlongationRaw N_j Vc VcTilde Vf VfTilde rho_d rhoHat_d R_theta
    (paramIncrement Pc mBar)
  set mDagger := m_n + mRaw
  set mI := moistureIdentification N_j Vc VcTilde Vf VfTilde rho_d rhoHat_d
    (mBar + paramIncrement Pc mBar)
  set lam := positivityFactor mDagger mI
  have hmBar_pc : mBar + paramIncrement Pc mBar = Pc mBar := by
    ext i' k'; simp [paramIncrement_def]
  have hM_pc : coarseMoistDensity Vc VcTilde rho_d (Pc mBar) i k =
      coarseMoistDensity Vc VcTilde rho_d mBar i k +
        coarseMoistDensity Vc VcTilde rho_d (paramIncrement Pc mBar) i k := by
    have hsum_fn : Pc mBar = mBar + paramIncrement Pc mBar := hmBar_pc.symm
    rw [hsum_fn, coarseMoistDensity_apply, coarseMoistDensity_apply, coarseMoistDensity_apply,
      map_add]
    simp only [Pi.add_apply]
    ring
  have hm_n : ∑ j : Fin N_j, fineMoistDensity Vf VfTilde rhoHat_d m_n i k j * VfTilde i k j =
      coarseMoistDensity Vc VcTilde rho_d mBar i k * VcTilde i k := by
    have h := moistureRestriction_local_mass_conservation hNk VfTilde rhoHat_d m_n hVcT
      (by rw [hRho]; exact hQrhoC)
    rw [hRho] at h
    exact h.symm
  have hm_raw := moistureProlongationRaw_local_mass_conservation hNk hNj hRho R_theta
    (paramIncrement Pc mBar) hVcT hVfT hQrhoC hQrhoF
  have hm_I : ∑ j : Fin N_j, fineMoistDensity Vf VfTilde rhoHat_d mI i k j * VfTilde i k j =
      coarseMoistDensity Vc VcTilde rho_d (Pc mBar) i k * VcTilde i k := by
    dsimp only [mI]
    rw [hmBar_pc]
    exact moistureIdentification_local_mass_conservation hNk hNj Vc VcTilde Vf rho_d rhoHat_d
      (Pc mBar) hVfT hQrhoF
  have hint : ∀ (f : ι → Fin (N_k + 1) → Fin N_j → ℝ) (j : Fin N_j),
      fineMoistDensity Vf VfTilde rhoHat_d f i k j =
        f i k j * shiftedDensityOp (fun (ij : ι × Fin N_j) r => Vf ij.1 r ij.2)
          (fun (ij : ι × Fin N_j) k' => VfTilde ij.1 k' ij.2)
          (fun (ij : ι × Fin N_j) r => rhoHat_d ij.1 r ij.2) (i, j) k := by
    intro f j
    rw [fineMoistDensity_apply,
      shiftMixingRatioOp_int_k (fun (ij : ι × Fin N_j) r => f ij.1 r ij.2) (i, j) hk0 hkN]
  have hm_dagger :
      ∑ j : Fin N_j, fineMoistDensity Vf VfTilde rhoHat_d mDagger i k j * VfTilde i k j =
        coarseMoistDensity Vc VcTilde rho_d (Pc mBar) i k * VcTilde i k := by
    have hsplit : ∀ j : Fin N_j,
        fineMoistDensity Vf VfTilde rhoHat_d mDagger i k j * VfTilde i k j =
          fineMoistDensity Vf VfTilde rhoHat_d m_n i k j * VfTilde i k j +
            fineMoistDensity Vf VfTilde rhoHat_d mRaw i k j * VfTilde i k j := by
      intro j; rw [hint, hint, hint]; dsimp only [mDagger, Pi.add_apply]; ring
    rw [Finset.sum_congr rfl (fun j _ => hsplit j), Finset.sum_add_distrib, hm_n, hm_raw, hM_pc]
    ring
  have hterm : ∀ j : Fin N_j,
      fineMoistDensity Vf VfTilde rhoHat_d
          (coarseMoisturePhysicsStep N_j Vc VcTilde Vf VfTilde rho_d rhoHat_d R_theta Pc m_n)
          i k j * VfTilde i k j =
        (1 - lam i k) * (fineMoistDensity Vf VfTilde rhoHat_d mDagger i k j * VfTilde i k j) +
          lam i k * (fineMoistDensity Vf VfTilde rhoHat_d mI i k j * VfTilde i k j) := by
    intro j
    rw [hint, hint, hint, coarseMoisturePhysicsStep_apply]
    dsimp only [positivityBlend, lam, mDagger, mI, mRaw, mBar]
    ring
  rw [Finset.sum_congr rfl (fun j _ => hterm j), Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, hm_dagger, hm_I]
  ring

end PositivityLimiterAndPhysicsSteps

end Papers.arxiv_2310_01255
