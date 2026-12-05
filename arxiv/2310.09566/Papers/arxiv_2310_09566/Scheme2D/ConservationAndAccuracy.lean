module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Deepak Bhoriya, Biswarup Biswas, Harish
   Kumar, Praveen Chandrashekhar, "Entropy Stable Discontinuous Galerkin Schemes for Two-Fluid
   Relativistic Plasma Flow Equations", arXiv:2310.09566, https://arxiv.org/abs/2310.09566v1, DOI:
   https://doi.org/10.1007/s10915-023-02387-z. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_09566.Scheme2D.Defs
public import Papers.arxiv_2310_09566.NumericalFluxes

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Basic.Real.Basic
import TauCeti.Analysis.Calculus.Taylor.Basic

/-!
# Two-Dimensional Conservation and Volume Flux-Differencing Accuracy (`arXiv:2310.09566v1`)

Formalizes single-cell, multi-cell coupled, and doubly-periodic conservation balances (including
exact conservation of the six source-free components) as well as `k`-th order directional volume
flux-differencing accuracy for the 2D scheme `\eqref{scheme_2D}` (`main.tex`, lines 1134–1139)
under standard Lean axioms.

## Main declarations
- **2D Conservation**: `scheme2D_cell_conservation`, `scheme2D_global_conservation`,
  `scheme2D_periodic_conservation`, `scheme2D_periodic_sourceFreeComponents_conserved`.
- **2D `k`-th Order Volume Accuracy**: `gllVolumeFlux2D_accuracy_on_open`,
  `scheme2D_volume_accuracy`.

## Source correspondence & errata
- `main.tex` Section 3.2 (1134–1139). Errata: none.
-/

public section

namespace Papers.arxiv_2310_09566

open NumericalAnalysis NumericalAnalysis.SummationByParts
open scoped ContDiff Matrix Topology

/-! ### 1. 2D Conservation Balances -/
section Conservation2D

private lemma plasmaSource_sourceFree_component (γi γe ri re χ : ℝ) (U : Fin 18 → ℝ)
    {c : Fin 18} (hc : c = 0 ∨ c = 5 ∨ c = 10 ∨ c = 11 ∨ c = 12 ∨ c = 17) :
    plasmaSource γi γe ri re χ U c = 0 := by
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [plasmaSource_apply, fin18OfBlocks_apply]

private lemma sum_coupled_sub_eq {A : Type*} [AddCommGroup A] :
    ∀ {n : ℕ} (gL gR : Fin (n + 1) → A),
      (∀ r : Fin n, gR ⟨r.1, by omega⟩ = gL ⟨r.1 + 1, by omega⟩) →
      ∑ i : Fin (n + 1), (gL i - gR i) = gL ⟨0, by omega⟩ - gR ⟨n, by omega⟩
  | 0, _, _, _ => by simp
  | n + 1, gL, gR, hmatch => by
    rw [Fin.sum_univ_castSucc]
    have ih := sum_coupled_sub_eq (fun i : Fin (n + 1) ↦ gL i.castSucc)
      (fun i : Fin (n + 1) ↦ gR i.castSucc) (fun r ↦ hmatch ⟨r.1, by omega⟩)
    have hlast : gR ⟨n, by omega⟩ = gL ⟨n + 1, by omega⟩ := hmatch ⟨n, by omega⟩
    simp only [Fin.castSucc_mk, Fin.last] at ih ⊢
    rw [ih, hlast]; abel

private lemma sum_coupledFluxDiffRHS_mass {N k : ℕ} (hN : 0 < N) (hk : 1 ≤ k) (M : Mesh1D N)
    {Ω : Set (Fin 18 → ℝ)} {f : (Fin 18 → ℝ) → Fin 18 → ℝ}
    {fVol fSurf : (Fin 18 → ℝ) → (Fin 18 → ℝ) → Fin 18 → ℝ}
    {fBdyL fBdyR : Fin 18 → ℝ} (u : Fin N → Fin (k + 1) → Fin 18 → ℝ)
    (hcons : IsConsistentFlux Ω f fVol) (hsym : IsSymmetricFlux Ω fVol) (hu : ∀ i p, u i p ∈ Ω) :
    ∑ i : Fin N, ∑ p : Fin (k + 1), gllCellWeights (M.cellStep i) k p •
      coupledFluxDiffRHS (fun r ↦ gllCellWeights (M.cellStep r) k)
        (fun r ↦ gllCellDiffMatrix (M.cellStep r) k) f fVol fSurf fBdyL fBdyR u i p =
      fBdyL - fBdyR := by
  have hcell (i : Fin N) :
      ∑ p : Fin (k + 1), gllCellWeights (M.cellStep i) k p •
        coupledFluxDiffRHS (fun r ↦ gllCellWeights (M.cellStep r) k)
          (fun r ↦ gllCellDiffMatrix (M.cellStep r) k) f fVol fSurf fBdyL fBdyR u i p =
      coupledSurfaceFluxLeft fSurf fBdyL u i - coupledSurfaceFluxRight fSurf fBdyR u i := by
    simp only [coupledFluxDiffRHS_apply]
    exact sum_weight_smul_fluxDiffRHS (by omega) (Internal.isFSBP_mesh1DCell hk M i) hcons hsym
      (hu i)
  simp_rw [hcell]
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, N = n + 1 := ⟨N - 1, by omega⟩
  rw [sum_coupled_sub_eq (coupledSurfaceFluxLeft fSurf fBdyL u)
      (coupledSurfaceFluxRight fSurf fBdyR u)
      (fun r ↦ coupledSurfaceFluxRight_eq_coupledSurfaceFluxLeft fSurf fBdyL fBdyR u r),
    coupledSurfaceFluxLeft_zero hN,
    show (⟨n, by omega⟩ : Fin (n + 1)) = ⟨n + 1 - 1, by omega⟩ from rfl,
    coupledSurfaceFluxRight_last hN]

/-- Single-cell 2D semi-discrete conservation balance on `[xL, xR] × [yB, yT]`. -/
theorem scheme2D_cell_conservation {k : ℕ} (hk : 1 ≤ k) {xL xR yB yT : ℝ}
    (hx : xL < xR) (hy : yB < yT) {Ω : Set (Fin 18 → ℝ)}
    {fx fy : (Fin 18 → ℝ) → Fin 18 → ℝ}
    {fVolX fVolY : (Fin 18 → ℝ) → (Fin 18 → ℝ) → Fin 18 → ℝ}
    {S : (Fin 18 → ℝ) → Fin 18 → ℝ}
    {fHatXL fHatXR fHatYB fHatYT : Fin (k + 1) → Fin 18 → ℝ}
    {U : ℝ → Fin (k + 1) → Fin (k + 1) → Fin 18 → ℝ} {t : ℝ}
    (hconsX : IsConsistentFlux Ω fx fVolX) (hsymX : IsSymmetricFlux Ω fVolX)
    (hconsY : IsConsistentFlux Ω fy fVolY) (hsymY : IsSymmetricFlux Ω fVolY)
    (hU : ∀ p q, U t p q ∈ Ω)
    (hode : ∀ p q, HasDerivAt (fun τ ↦ U τ p q)
      (scheme2DCellRHS k (xR - xL) (yT - yB) fx fy fVolX fVolY S
        fHatXL fHatXR fHatYB fHatYT (U t) p q) t) :
    HasDerivAt (fun τ ↦ cellDiscreteIntegral2D (xR - xL) (yT - yB) k (U τ))
      ((∑ q : Fin (k + 1), gllCellWeights (yT - yB) k q • (fHatXL q - fHatXR q)) +
        (∑ p : Fin (k + 1), gllCellWeights (xR - xL) k p • (fHatYB p - fHatYT p)) +
        ∑ q : Fin (k + 1), ∑ p : Fin (k + 1),
          (gllCellWeights (xR - xL) k p * gllCellWeights (yT - yB) k q) • S (U t p q)) t := by
  have hΔx : xR - xL ≠ 0 := (sub_pos.mpr hx).ne'
  have hΔy : yT - yB ≠ 0 := (sub_pos.mpr hy).ne'
  have hderiv : HasDerivAt (fun τ ↦ cellDiscreteIntegral2D (xR - xL) (yT - yB) k (U τ))
      (∑ q : Fin (k + 1), ∑ p : Fin (k + 1),
        (gllCellWeights (xR - xL) k p * gllCellWeights (yT - yB) k q) •
          scheme2DCellRHS k (xR - xL) (yT - yB) fx fy fVolX fVolY S
            fHatXL fHatXR fHatYB fHatYT (U t) p q) t := by
    rw [hasDerivAt_pi]; intro c
    have hc : ∀ q p, HasDerivAt
        (fun τ ↦ gllCellWeights (xR - xL) k p * gllCellWeights (yT - yB) k q * U τ p q c)
        (gllCellWeights (xR - xL) k p * gllCellWeights (yT - yB) k q *
          scheme2DCellRHS k (xR - xL) (yT - yB) fx fy fVolX fVolY S
            fHatXL fHatXR fHatYB fHatYT (U t) p q c) t := fun q p ↦
      (hasDerivAt_pi.mp (hode p q) c).const_mul _
    have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun q _ ↦
      HasDerivAt.fun_sum (u := Finset.univ) fun p _ ↦ hc q p
    refine (hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun τ ↦ ?_)).congr_deriv ?_
    · simp only [cellDiscreteIntegral2D_apply, gllCellWeights_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun p _ ↦ by ring
    · simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have hsum_eq :
      (∑ q : Fin (k + 1), ∑ p : Fin (k + 1),
        (gllCellWeights (xR - xL) k p * gllCellWeights (yT - yB) k q) •
          scheme2DCellRHS k (xR - xL) (yT - yB) fx fy fVolX fVolY S
            fHatXL fHatXR fHatYB fHatYT (U t) p q) =
      (∑ q : Fin (k + 1), gllCellWeights (yT - yB) k q • (fHatXL q - fHatXR q)) +
        (∑ p : Fin (k + 1), gllCellWeights (xR - xL) k p • (fHatYB p - fHatYT p)) +
        ∑ q : Fin (k + 1), ∑ p : Fin (k + 1),
          (gllCellWeights (xR - xL) k p * gllCellWeights (yT - yB) k q) • S (U t p q) := by
    simp_rw [scheme2DCellRHS_eq_fluxDiffRHS hk hΔx hΔy, smul_add, Finset.sum_add_distrib]
    congr 1; congr 1
    · refine Finset.sum_congr rfl fun q _ ↦ ?_
      calc (∑ p : Fin (k + 1), (gllCellWeights (xR - xL) k p * gllCellWeights (yT - yB) k q) •
              fluxDiffRHS (gllCellWeights (xR - xL) k) (gllCellDiffMatrix (xR - xL) k) fx fVolX
                (fHatXL q) (fHatXR q) (fun p' ↦ U t p' q) p)
          = gllCellWeights (yT - yB) k q • ∑ p : Fin (k + 1), gllCellWeights (xR - xL) k p •
              fluxDiffRHS (gllCellWeights (xR - xL) k) (gllCellDiffMatrix (xR - xL) k) fx fVolX
                (fHatXL q) (fHatXR q) (fun p' ↦ U t p' q) p := by
            rw [Finset.smul_sum]
            exact Finset.sum_congr rfl fun p _ ↦ by rw [mul_smul, smul_comm]
        _ = gllCellWeights (yT - yB) k q • (fHatXL q - fHatXR q) := by
            rw [sum_weight_smul_fluxDiffRHS (by omega) (isFSBPOperator_gllCell hk hx) hconsX hsymX
              (fun p ↦ hU p q)]
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      calc (∑ q : Fin (k + 1), (gllCellWeights (xR - xL) k p * gllCellWeights (yT - yB) k q) •
              fluxDiffRHS (gllCellWeights (yT - yB) k) (gllCellDiffMatrix (yT - yB) k) fy fVolY
                (fHatYB p) (fHatYT p) (fun q' ↦ U t p q') q)
          = gllCellWeights (xR - xL) k p • ∑ q : Fin (k + 1), gllCellWeights (yT - yB) k q •
              fluxDiffRHS (gllCellWeights (yT - yB) k) (gllCellDiffMatrix (yT - yB) k) fy fVolY
                (fHatYB p) (fHatYT p) (fun q' ↦ U t p q') q := by
            rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun q _ ↦ by rw [mul_smul]
        _ = gllCellWeights (xR - xL) k p • (fHatYB p - fHatYT p) := by
            rw [sum_weight_smul_fluxDiffRHS (by omega) (isFSBPOperator_gllCell hk hy) hconsY hsymY
              (fun q ↦ hU p q)]
  exact hsum_eq ▸ hderiv

/-- Multi-cell coupled 2D semi-discrete conservation balance on `M : Mesh2D Nx Ny`. -/
theorem scheme2D_global_conservation {Nx Ny k : ℕ} (hNx : 0 < Nx) (hNy : 0 < Ny) (hk : 1 ≤ k)
    (M : Mesh2D Nx Ny) {Ω : Set (Fin 18 → ℝ)} {fx fy : (Fin 18 → ℝ) → Fin 18 → ℝ}
    {fVolX fVolY fSurfX fSurfY : (Fin 18 → ℝ) → (Fin 18 → ℝ) → Fin 18 → ℝ}
    {S : (Fin 18 → ℝ) → Fin 18 → ℝ}
    {fBdyXL fBdyXR : Fin Ny → Fin (k + 1) → Fin 18 → ℝ}
    {fBdyYB fBdyYT : Fin Nx → Fin (k + 1) → Fin 18 → ℝ}
    {U : ℝ → Fin Nx → Fin Ny → Fin (k + 1) → Fin (k + 1) → Fin 18 → ℝ} {t : ℝ}
    (hconsX : IsConsistentFlux Ω fx fVolX) (hsymX : IsSymmetricFlux Ω fVolX)
    (hconsY : IsConsistentFlux Ω fy fVolY) (hsymY : IsSymmetricFlux Ω fVolY)
    (hU : ∀ i j p q, U t i j p q ∈ Ω)
    (hode : ∀ i j p q, HasDerivAt (fun τ ↦ U τ i j p q)
      (scheme2DCoupledRHS M k fx fy fVolX fVolY fSurfX fSurfY S
        fBdyXL fBdyXR fBdyYB fBdyYT (U t) i j p q) t) :
    HasDerivAt (fun τ ↦ totalDiscreteIntegral2D M k (U τ))
      ((∑ j : Fin Ny, ∑ q : Fin (k + 1), gllCellWeights (M.cellStepY j) k q •
          (fBdyXL j q - fBdyXR j q)) +
        (∑ i : Fin Nx, ∑ p : Fin (k + 1), gllCellWeights (M.cellStepX i) k p •
          (fBdyYB i p - fBdyYT i p)) +
        ∑ j : Fin Ny, ∑ i : Fin Nx, ∑ q : Fin (k + 1), ∑ p : Fin (k + 1),
          (gllCellWeights (M.cellStepX i) k p * gllCellWeights (M.cellStepY j) k q) •
            S (U t i j p q)) t := by
  have hderiv : HasDerivAt (fun τ ↦ totalDiscreteIntegral2D M k (U τ))
      (∑ j : Fin Ny, ∑ i : Fin Nx, ∑ q : Fin (k + 1), ∑ p : Fin (k + 1),
        (gllCellWeights (M.cellStepX i) k p * gllCellWeights (M.cellStepY j) k q) •
          scheme2DCoupledRHS M k fx fy fVolX fVolY fSurfX fSurfY S
            fBdyXL fBdyXR fBdyYB fBdyYT (U t) i j p q) t := by
    rw [hasDerivAt_pi]; intro c
    have hc : ∀ j i q p, HasDerivAt
        (fun τ ↦ gllCellWeights (M.cellStepX i) k p * gllCellWeights (M.cellStepY j) k q *
          U τ i j p q c)
        (gllCellWeights (M.cellStepX i) k p * gllCellWeights (M.cellStepY j) k q *
          scheme2DCoupledRHS M k fx fy fVolX fVolY fSurfX fSurfY S
            fBdyXL fBdyXR fBdyYB fBdyYT (U t) i j p q c) t := fun j i q p ↦
      (hasDerivAt_pi.mp (hode i j p q) c).const_mul _
    have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun j _ ↦
      HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦
        HasDerivAt.fun_sum (u := Finset.univ) fun q _ ↦
          HasDerivAt.fun_sum (u := Finset.univ) fun p _ ↦ hc j i q p
    refine (hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun τ ↦ ?_)).congr_deriv ?_
    · simp only [totalDiscreteIntegral2D_apply, cellDiscreteIntegral2D_apply, gllCellWeights_apply,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦
        Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun p _ ↦ by ring
    · simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have hsum_eq :
      (∑ j : Fin Ny, ∑ i : Fin Nx, ∑ q : Fin (k + 1), ∑ p : Fin (k + 1),
        (gllCellWeights (M.cellStepX i) k p * gllCellWeights (M.cellStepY j) k q) •
          scheme2DCoupledRHS M k fx fy fVolX fVolY fSurfX fSurfY S
            fBdyXL fBdyXR fBdyYB fBdyYT (U t) i j p q) =
      (∑ j : Fin Ny, ∑ q : Fin (k + 1), gllCellWeights (M.cellStepY j) k q •
          (fBdyXL j q - fBdyXR j q)) +
        (∑ i : Fin Nx, ∑ p : Fin (k + 1), gllCellWeights (M.cellStepX i) k p •
          (fBdyYB i p - fBdyYT i p)) +
        ∑ j : Fin Ny, ∑ i : Fin Nx, ∑ q : Fin (k + 1), ∑ p : Fin (k + 1),
          (gllCellWeights (M.cellStepX i) k p * gllCellWeights (M.cellStepY j) k q) •
            S (U t i j p q) := by
    simp_rw [scheme2DCoupledRHS_eq_coupledFluxDiffRHS hk, smul_add, Finset.sum_add_distrib]
    congr 1; congr 1
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      calc (∑ i : Fin Nx, ∑ q : Fin (k + 1), ∑ p : Fin (k + 1),
            (gllCellWeights (M.cellStepX i) k p * gllCellWeights (M.cellStepY j) k q) •
              coupledFluxDiffRHS (fun r ↦ gllCellWeights (M.cellStepX r) k)
                (fun r ↦ gllCellDiffMatrix (M.cellStepX r) k) fx fVolX fSurfX
                (fBdyXL j q) (fBdyXR j q) (fun i' p' ↦ U t i' j p' q) i p)
          = ∑ q : Fin (k + 1), gllCellWeights (M.cellStepY j) k q • ∑ i : Fin Nx, ∑ p : Fin (k + 1),
              gllCellWeights (M.cellStepX i) k p •
                coupledFluxDiffRHS (fun r ↦ gllCellWeights (M.cellStepX r) k)
                  (fun r ↦ gllCellDiffMatrix (M.cellStepX r) k) fx fVolX fSurfX
                  (fBdyXL j q) (fBdyXR j q) (fun i' p' ↦ U t i' j p' q) i p := by
            simp_rw [Finset.smul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
            exact Finset.sum_congr rfl fun p _ ↦ by rw [mul_smul, smul_comm]
        _ = ∑ q : Fin (k + 1), gllCellWeights (M.cellStepY j) k q • (fBdyXL j q - fBdyXR j q) := by
            refine Finset.sum_congr rfl fun q _ ↦ ?_
            simp_rw [Mesh2D.cellStepX_apply]
            rw [sum_coupledFluxDiffRHS_mass hNx hk M.meshX (fun i p ↦ U t i j p q) hconsX hsymX
              (fun i p ↦ hU i j p q)]
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      calc (∑ j : Fin Ny, ∑ q : Fin (k + 1), ∑ p : Fin (k + 1),
            (gllCellWeights (M.cellStepX i) k p * gllCellWeights (M.cellStepY j) k q) •
              coupledFluxDiffRHS (fun s ↦ gllCellWeights (M.cellStepY s) k)
                (fun s ↦ gllCellDiffMatrix (M.cellStepY s) k) fy fVolY fSurfY
                (fBdyYB i p) (fBdyYT i p) (fun j' q' ↦ U t i j' p q') j q)
          = ∑ p : Fin (k + 1), gllCellWeights (M.cellStepX i) k p • ∑ j : Fin Ny, ∑ q : Fin (k + 1),
              gllCellWeights (M.cellStepY j) k q •
                coupledFluxDiffRHS (fun s ↦ gllCellWeights (M.cellStepY s) k)
                  (fun s ↦ gllCellDiffMatrix (M.cellStepY s) k) fy fVolY fSurfY
                  (fBdyYB i p) (fBdyYT i p) (fun j' q' ↦ U t i j' p q') j q := by
            conv_lhs =>
              arg 2; ext j
              rw [Finset.sum_comm]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun p _ ↦ ?_
            rw [Finset.smul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Finset.smul_sum]
            exact Finset.sum_congr rfl fun q _ ↦ by rw [mul_smul]
        _ = ∑ p : Fin (k + 1), gllCellWeights (M.cellStepX i) k p • (fBdyYB i p - fBdyYT i p) := by
            refine Finset.sum_congr rfl fun p _ ↦ ?_
            simp_rw [Mesh2D.cellStepY_apply]
            rw [sum_coupledFluxDiffRHS_mass hNy hk M.meshY (fun j q ↦ U t i j p q) hconsY hsymY
              (fun j q ↦ hU i j p q)]
  exact hsum_eq ▸ hderiv

/-- Doubly-periodic 2D semi-discrete conservation balance on `M : Mesh2D Nx Ny`. -/
theorem scheme2D_periodic_conservation {Nx Ny k : ℕ} (hNx : 0 < Nx) (hNy : 0 < Ny) (hk : 1 ≤ k)
    (M : Mesh2D Nx Ny) {Ω : Set (Fin 18 → ℝ)} {fx fy : (Fin 18 → ℝ) → Fin 18 → ℝ}
    {fVolX fVolY fSurfX fSurfY : (Fin 18 → ℝ) → (Fin 18 → ℝ) → Fin 18 → ℝ}
    {S : (Fin 18 → ℝ) → Fin 18 → ℝ}
    {U : ℝ → Fin Nx → Fin Ny → Fin (k + 1) → Fin (k + 1) → Fin 18 → ℝ} {t : ℝ}
    (hconsX : IsConsistentFlux Ω fx fVolX) (hsymX : IsSymmetricFlux Ω fVolX)
    (hconsY : IsConsistentFlux Ω fy fVolY) (hsymY : IsSymmetricFlux Ω fVolY)
    (hU : ∀ i j p q, U t i j p q ∈ Ω)
    (hode : ∀ i j p q, HasDerivAt (fun τ ↦ U τ i j p q)
      (scheme2DPeriodicRHS M k fx fy fVolX fVolY fSurfX fSurfY S (U t) i j p q) t) :
    HasDerivAt (fun τ ↦ totalDiscreteIntegral2D M k (U τ))
      (∑ j : Fin Ny, ∑ i : Fin Nx, ∑ q : Fin (k + 1), ∑ p : Fin (k + 1),
        (gllCellWeights (M.cellStepX i) k p * gllCellWeights (M.cellStepY j) k q) •
          S (U t i j p q)) t := by
  simp only [scheme2DPeriodicRHS_apply] at hode
  simpa only [sub_self, smul_zero, Finset.sum_const_zero, zero_add] using
    scheme2D_global_conservation hNx hNy hk M hconsX hsymX hconsY hsymY hU hode

/-- Exact doubly-periodic conservation of the six source-free plasma components (`0, 5, 10, 11, 12,
17`) in the 2D DG scheme. -/
theorem scheme2D_periodic_sourceFreeComponents_conserved {γi γe : ℝ} (ri re χ κ : ℝ)
    {Nx Ny k : ℕ} (hNx : 0 < Nx) (hNy : 0 < Ny) (hk : 1 ≤ k) (M : Mesh2D Nx Ny)
    {fVolX fVolY fSurfX fSurfY : (Fin 18 → ℝ) → (Fin 18 → ℝ) → Fin 18 → ℝ}
    {U : ℝ → Fin Nx → Fin Ny → Fin (k + 1) → Fin (k + 1) → Fin 18 → ℝ} {t : ℝ}
    (hconsX : IsConsistentFlux (admissiblePlasmaConsSet γi γe) (plasmaFluxX γi γe χ κ) fVolX)
    (hsymX : IsSymmetricFlux (admissiblePlasmaConsSet γi γe) fVolX)
    (hconsY : IsConsistentFlux (admissiblePlasmaConsSet γi γe) (plasmaFluxY γi γe χ κ) fVolY)
    (hsymY : IsSymmetricFlux (admissiblePlasmaConsSet γi γe) fVolY)
    (hU : ∀ i j p q, U t i j p q ∈ admissiblePlasmaConsSet γi γe)
    (hode : ∀ i j p q, HasDerivAt (fun τ ↦ U τ i j p q)
      (scheme2DPeriodicRHS M k (plasmaFluxX γi γe χ κ) (plasmaFluxY γi γe χ κ)
        fVolX fVolY fSurfX fSurfY (plasmaSource γi γe ri re χ) (U t) i j p q) t) :
    ∀ c : Fin 18, (c = 0 ∨ c = 5 ∨ c = 10 ∨ c = 11 ∨ c = 12 ∨ c = 17) →
      HasDerivAt (fun τ ↦ totalDiscreteIntegral2D M k (U τ) c) 0 t := by
  intro c hc
  have hvec := hasDerivAt_pi.mp
    (scheme2D_periodic_conservation hNx hNy hk M hconsX hsymX hconsY hsymY hU hode) c
  have hzero : (∑ j : Fin Ny, ∑ i : Fin Nx, ∑ q : Fin (k + 1), ∑ p : Fin (k + 1),
      (gllCellWeights (M.cellStepX i) k p * gllCellWeights (M.cellStepY j) k q) •
        plasmaSource γi γe ri re χ (U t i j p q)) c = 0 := by
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      plasmaSource_sourceFree_component γi γe ri re χ _ hc, mul_zero, Finset.sum_const_zero]
  rwa [hzero] at hvec

end Conservation2D

/-! ### 2. 2D `k`-th Order Directional Volume Accuracy -/
section Accuracy2D

private noncomputable def partialLast {E : Type*} (G : E × ℝ → ℝ) (q : E × ℝ) : ℝ :=
  deriv (fun ξ ↦ G (q.1, ξ)) q.2

private lemma partialLast_iterate_eq_iteratedDeriv {E : Type*} (n : ℕ) (G : E × ℝ → ℝ)
    (p : E) (y : ℝ) : (partialLast^[n] G) (p, y) = iteratedDeriv n (fun ξ ↦ G (p, ξ)) y := by
  induction n generalizing y with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', partialLast, iteratedDeriv_succ]
    exact congrArg (fun h ↦ deriv h y) (funext fun ξ ↦ ih ξ)

private lemma contDiffOn_partialLast_of_isOpen {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {W : Set (E × ℝ)} (hW : IsOpen W) {m : ℕ} {G : E × ℝ → ℝ}
    (hG : ContDiffOn ℝ ((m + 1 : ℕ) : ℕ∞ω) G W) :
    ContDiffOn ℝ (m : ℕ∞ω) (partialLast G) W := by
  have hev : ContDiffOn ℝ (m : ℕ∞ω) (fun q : E × ℝ ↦ fderiv ℝ G q (0, 1)) W :=
    (ContinuousLinearMap.apply ℝ ℝ ((0 : E), (1 : ℝ))).contDiff.comp_contDiffOn
      (hG.fderiv_of_isOpen hW (by norm_cast))
  refine hev.congr fun q hq ↦ ?_
  have hd : DifferentiableAt ℝ G q :=
    (hG.contDiffAt (hW.mem_nhds hq)).differentiableAt (by norm_cast)
  have hcurve : HasDerivAt (fun ξ : ℝ ↦ (q.1, ξ)) (0, 1) q.2 :=
    (hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id q.2)
  change deriv (G ∘ fun ξ ↦ (q.1, ξ)) q.2 = _
  exact (hd.hasFDerivAt.comp_hasDerivAt q.2 hcurve).deriv

private lemma continuousOn_partialLast_iterate_of_isOpen {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {W : Set (E × ℝ)} (hW : IsOpen W) :
    ∀ (n : ℕ) {G : E × ℝ → ℝ}, ContDiffOn ℝ (n : ℕ∞ω) G W → ContinuousOn (partialLast^[n] G) W
  | 0, _, hG => hG.continuousOn
  | n + 1, G, hG => by
    rw [Function.iterate_succ]
    exact continuousOn_partialLast_iterate_of_isOpen hW n (contDiffOn_partialLast_of_isOpen hW hG)

private lemma gllCell_scalar_diff_accuracy {k : ℕ} (hk : 1 ≤ k) {xL xR M : ℝ}
    (h : xL < xR) (hM0 : 0 ≤ M) {g : ℝ → ℝ}
    (hg : ∀ y ∈ Set.Icc xL xR, ContDiffAt ℝ (k + 1) g y)
    (hM : ∀ y ∈ Set.Icc xL xR, |iteratedDeriv (k + 1) g y| ≤ M) (j : Fin (k + 1)) :
    |(2 / (xR - xL)) * (∑ r : Fin (k + 1), gllDiffMatrix k j r * g (gllCellNodes xL xR k r)) -
        deriv g (gllCellNodes xL xR k j)| ≤
      (2 * matrixLinftyNorm (gllDiffMatrix k) / ((k + 1).factorial : ℝ)) * M *
        (xR - xL) ^ k := by
  have hΔx : 0 < xR - xL := sub_pos.mpr h
  have hgrid := isClosedGrid_gllCellNodes hk h
  set x₀ := gllCellNodes xL xR k j
  let P : Polynomial ℝ := ∑ n ∈ Finset.range (k + 1),
    Polynomial.C ((n.factorial : ℝ)⁻¹ * iteratedDeriv n g x₀) *
      (Polynomial.X - Polynomial.C x₀) ^ n
  have hP_deg : P.natDegree ≤ k :=
    (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun n hn ↦
      (Polynomial.natDegree_C_mul_le _ _).trans (by
        rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
        exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)))
  have hP_eval (x : ℝ) : P.eval x = taylorWithinEval g k Set.univ x₀ x := by
    rw [taylor_within_apply]; simp only [P, ← Polynomial.coe_evalRingHom, map_sum]
    simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, iteratedDerivWithin_univ,
      smul_eq_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hP_deriv : deriv (fun x ↦ P.eval x) x₀ = deriv g x₀ := by
    have hk_eq : k = (k - 1) + 1 := (Nat.sub_add_cancel hk).symm
    have hd := hasDerivAt_taylorWithinEval_succ g (k - 1) (s := Set.univ) (x₀ := x₀) (x := x₀)
    rw [← hk_eq, taylorWithinEval_self, derivWithin_univ] at hd
    simp_rw [hP_eval]; exact hd.deriv
  have hexact := congrFun
    ((isFSBPOperator_gllCell hk h).exact ((mem_polySubmodule_iff k _).mpr ⟨P, hP_deg, rfl⟩)) j
  rw [nodalDeriv_apply, hP_deriv, gllCellDiffMatrix_def, Matrix.smul_mulVec, Pi.smul_apply,
    smul_eq_mul] at hexact
  have hdiff_eq : (2 / (xR - xL)) *
        (∑ r : Fin (k + 1), gllDiffMatrix k j r * g (gllCellNodes xL xR k r)) - deriv g x₀ =
      (2 / (xR - xL)) * ((gllDiffMatrix k *ᵥ fun r ↦ g (gllCellNodes xL xR k r) -
        P.eval (gllCellNodes xL xR k r)) j) := by
    rw [← hexact, ← mul_sub]; congr 1
    simp only [Matrix.mulVec, dotProduct, nodalEval_apply, ← Finset.sum_sub_distrib, mul_sub]
  have herr_bound : ∀ r : Fin (k + 1),
      |g (gllCellNodes xL xR k r) - P.eval (gllCellNodes xL xR k r)| ≤
        M * (xR - xL) ^ (k + 1) / ((k + 1).factorial : ℝ) := fun r ↦ by
    have hsub_Icc := Set.uIcc_subset_Icc (hgrid.mem_Icc j) (hgrid.mem_Icc r)
    have hrem := TauCeti.abs_sub_taylorWithinEval_le (f := g) (n := k) (M := M)
      (x₀ := x₀) (x := gllCellNodes xL xR k r) (fun t ht ↦ hg t (hsub_Icc ht))
      (fun t ht ↦ hM t (hsub_Icc (Set.Ioo_subset_Icc_self ht)))
    rw [hP_eval]
    exact hrem.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (abs_nonneg _) (hgrid.abs_sub_le r j) (k + 1)) hM0) (Nat.cast_nonneg _))
  have hmv := abs_mulVec_le_matrixLinftyNorm (gllDiffMatrix k) (by positivity) herr_bound j
  rw [hdiff_eq, abs_mul, abs_of_pos (div_pos two_pos hΔx)]
  calc (2 / (xR - xL)) * |(gllDiffMatrix k *ᵥ fun r ↦ g (gllCellNodes xL xR k r) -
          P.eval (gllCellNodes xL xR k r)) j|
      ≤ (2 / (xR - xL)) * (matrixLinftyNorm (gllDiffMatrix k) *
          (M * (xR - xL) ^ (k + 1) / ((k + 1).factorial : ℝ))) :=
        mul_le_mul_of_nonneg_left hmv (div_pos two_pos hΔx).le
    _ = (2 * matrixLinftyNorm (gllDiffMatrix k) / ((k + 1).factorial : ℝ)) * M *
          (xR - xL) ^ k := by
        have hfac : ((k + 1).factorial : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k + 1))
        rw [pow_succ]; field_simp [hΔx.ne', hfac]

private lemma gllVolumeFlux_accuracy_slice_fst {m k : ℕ} (hk : 1 ≤ k)
    {Ω : Set (Fin m → ℝ)} (hΩ : IsOpen Ω)
    {f : (Fin m → ℝ) → Fin m → ℝ} {fVol : (Fin m → ℝ) → (Fin m → ℝ) → Fin m → ℝ}
    (hcons : IsConsistentFlux Ω f fVol) (hsym : IsSymmetricFlux Ω fVol)
    (hfVol : ContDiffOn ℝ (k + 1) (Function.uncurry fVol) (Ω ×ˢ Ω))
    {ax bx ay by' : ℝ} {U_dom : Set (ℝ × ℝ)} (hU : IsOpen U_dom)
    (habU : Set.Icc ax bx ×ˢ Set.Icc ay by' ⊆ U_dom) {u : ℝ × ℝ → Fin m → ℝ}
    (hu : ContDiffOn ℝ (k + 1) u U_dom)
    (huΩ : ∀ z ∈ Set.Icc ax bx ×ˢ Set.Icc ay by', u z ∈ Ω) :
    ∃ C ≥ 0, ∀ y ∈ Set.Icc ay by', ∀ xL xR : ℝ, ax ≤ xL → xL < xR → xR ≤ bx →
      ∀ p : Fin (k + 1), ∀ c : Fin m,
        |(2 / (xR - xL)) * (2 * ∑ r : Fin (k + 1), gllDiffMatrix k p r *
            fVol (u (gllCellNodes xL xR k p, y)) (u (gllCellNodes xL xR k r, y)) c) -
          deriv (fun ξ ↦ f (u (ξ, y)) c) (gllCellNodes xL xR k p)| ≤
          C * (xR - xL) ^ k := by
  let V : Set (ℝ × ℝ) := U_dom ∩ u ⁻¹' Ω
  have hV_open : IsOpen V := hu.continuousOn.isOpen_inter_preimage hU hΩ
  have habV : Set.Icc ax bx ×ˢ Set.Icc ay by' ⊆ V := fun z hz ↦ ⟨habU hz, huΩ z hz⟩
  have huV : ContDiffOn ℝ (k + 1) u V := hu.mono Set.inter_subset_left
  let π₁ : (ℝ × ℝ) × ℝ → ℝ × ℝ := fun q ↦ (q.1.2, q.1.1)
  let π₂ : (ℝ × ℝ) × ℝ → ℝ × ℝ := fun q ↦ (q.2, q.1.1)
  have hπ₁_cd : ContDiff ℝ (k + 1) π₁ :=
    (contDiff_fst.snd).prodMk (contDiff_fst.fst)
  have hπ₂_cd : ContDiff ℝ (k + 1) π₂ := contDiff_snd.prodMk (contDiff_fst.fst)
  let W : Set ((ℝ × ℝ) × ℝ) := (π₁ ⁻¹' V) ∩ (π₂ ⁻¹' V)
  have hW_open : IsOpen W :=
    (hV_open.preimage hπ₁_cd.continuous).inter (hV_open.preimage hπ₂_cd.continuous)
  let Fc (c : Fin m) (q : (ℝ × ℝ) × ℝ) : ℝ := 2 * fVol (u (π₁ q)) (u (π₂ q)) c
  have hFc (c : Fin m) : ContDiffOn ℝ ((k + 1 : ℕ) : ℕ∞ω) (Fc c) W := by
    have hu₁ : ContDiffOn ℝ (k + 1) (fun q ↦ u (π₁ q)) W :=
      huV.comp hπ₁_cd.contDiffOn fun _ hq ↦ hq.1
    have hu₂ : ContDiffOn ℝ (k + 1) (fun q ↦ u (π₂ q)) W :=
      huV.comp hπ₂_cd.contDiffOn fun _ hq ↦ hq.2
    have hfcomp : ContDiffOn ℝ (k + 1) (fun q ↦ fVol (u (π₁ q)) (u (π₂ q))) W :=
      hfVol.comp (hu₁.prodMk hu₂) fun _ hq ↦ ⟨hq.1.2, hq.2.2⟩
    simpa using (contDiffOn_const (c := (2 : ℝ))).mul (contDiffOn_pi.mp hfcomp c)
  let K : Set ((ℝ × ℝ) × ℝ) := (Set.Icc ay by' ×ˢ Set.Icc ax bx) ×ˢ Set.Icc ax bx
  have hKW : K ⊆ W := fun q hq ↦ ⟨habV ⟨hq.1.2, hq.1.1⟩, habV ⟨hq.2, hq.1.1⟩⟩
  have hex_c (c : Fin m) : ∃ Mc : ℝ, ∀ q ∈ K, |(partialLast^[k + 1] (Fc c)) q| ≤ Mc := by
    have hcont : ContinuousOn (partialLast^[k + 1] (Fc c)) K :=
      (continuousOn_partialLast_iterate_of_isOpen hW_open (k + 1) (hFc c)).mono hKW
    obtain ⟨Mc, hMc⟩ :=
      ((isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc).exists_bound_of_continuousOn
        (E := ℝ) hcont
    exact ⟨Mc, fun q hq ↦ Real.norm_eq_abs _ ▸ hMc q hq⟩
  let M : ℝ := ∑ c : Fin m, max (Classical.choose (hex_c c)) 0
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun _ _ ↦ le_max_right _ _
  have hMc_le (c : Fin m) {q : (ℝ × ℝ) × ℝ} (hq : q ∈ K) :
      |(partialLast^[k + 1] (Fc c)) q| ≤ M :=
    ((Classical.choose_spec (hex_c c) q hq).trans (le_max_left _ _)).trans
      (Finset.single_le_sum (fun d _ ↦ le_max_right (Classical.choose (hex_c d)) 0)
        (Finset.mem_univ c))
  let C : ℝ := (2 * matrixLinftyNorm (gllDiffMatrix k) / ((k + 1).factorial : ℝ)) * M
  have hC0 : 0 ≤ C := mul_nonneg
    (div_nonneg (mul_nonneg zero_le_two (matrixLinftyNorm_nonneg _)) (Nat.cast_nonneg _)) hM0
  refine ⟨C, hC0, fun y hy xL xR haxL hxLR hxRb p c ↦ ?_⟩
  have hcell_sub : Set.Icc xL xR ⊆ Set.Icc ax bx := Set.Icc_subset_Icc haxL hxRb
  set x₀ := gllCellNodes xL xR k p
  have hx₀_ab : x₀ ∈ Set.Icc ax bx := hcell_sub ((isClosedGrid_gllCellNodes hk hxLR).mem_Icc p)
  let gx : ℝ → ℝ := fun ξ ↦ Fc c ((y, x₀), ξ)
  have hgx_smooth : ∀ z ∈ Set.Icc xL xR, ContDiffAt ℝ (k + 1) gx z := fun z hz ↦ by
    have hAt : ContDiffAt ℝ (k + 1) (Fc c) ((y, x₀), z) := by
      simpa using (hFc c).contDiffAt (hW_open.mem_nhds (hKW ⟨⟨hy, hx₀_ab⟩, hcell_sub hz⟩))
    exact hAt.comp z ((contDiff_const.prodMk contDiff_id).contDiffAt)
  have hgx_bound : ∀ z ∈ Set.Icc xL xR, |iteratedDeriv (k + 1) gx z| ≤ M := fun z hz ↦ by
    rw [← partialLast_iterate_eq_iteratedDeriv (k + 1) (Fc c) (y, x₀) z]
    exact hMc_le c ⟨⟨hy, hx₀_ab⟩, hcell_sub hz⟩
  have hpos_exp : ((k : ℕ∞ω) + 1) ≠ 0 := by simp
  have huslice_diff : DifferentiableAt ℝ (fun ξ ↦ u (ξ, y)) x₀ :=
    ((hu.contDiffAt (hU.mem_nhds (habU ⟨hx₀_ab, hy⟩))).comp x₀
      ((contDiff_id.prodMk contDiff_const).contDiffAt)).differentiableAt hpos_exp
  have hfVol_diff : DifferentiableAt ℝ (Function.uncurry fVol) (u (x₀, y), u (x₀, y)) :=
    (hfVol.contDiffAt ((hΩ.prod hΩ).mem_nhds
      ⟨huΩ (x₀, y) ⟨hx₀_ab, hy⟩, huΩ (x₀, y) ⟨hx₀_ab, hy⟩⟩)).differentiableAt hpos_exp
  have hderiv_eq : deriv gx x₀ = deriv (fun ξ ↦ f (u (ξ, y)) c) x₀ :=
    deriv_two_mul_flux_right_apply_eq_deriv huslice_diff
      (hΩ.mem_nhds (huΩ (x₀, y) ⟨hx₀_ab, hy⟩)) hcons hsym hfVol_diff c
  have hsum_eq : 2 * ∑ r : Fin (k + 1), gllDiffMatrix k p r *
        fVol (u (x₀, y)) (u (gllCellNodes xL xR k r, y)) c =
      ∑ r : Fin (k + 1), gllDiffMatrix k p r * gx (gllCellNodes xL xR k r) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun r _ ↦ by simp only [gx, Fc, π₁, π₂]; ring
  rw [hsum_eq, ← hderiv_eq]
  exact gllCell_scalar_diff_accuracy hk hxLR hM0 hgx_smooth hgx_bound p

/-- General `k`-th order directional volume flux-differencing accuracy bound on a 2D rectangle
`[ax, bx] × [ay, by]` for any consistent, symmetric, `C^{k+1}` fluxes `fVolX, fVolY` and
`C^{k+1}` 2D profile `u`. -/
theorem gllVolumeFlux2D_accuracy_on_open {m k : ℕ} (hk : 1 ≤ k)
    {Ω : Set (Fin m → ℝ)} (hΩ : IsOpen Ω) {fx fy : (Fin m → ℝ) → Fin m → ℝ}
    {fVolX fVolY : (Fin m → ℝ) → (Fin m → ℝ) → Fin m → ℝ}
    (hconsX : IsConsistentFlux Ω fx fVolX) (hsymX : IsSymmetricFlux Ω fVolX)
    (hconsY : IsConsistentFlux Ω fy fVolY) (hsymY : IsSymmetricFlux Ω fVolY)
    (hfVolX : ContDiffOn ℝ (k + 1) (Function.uncurry fVolX) (Ω ×ˢ Ω))
    (hfVolY : ContDiffOn ℝ (k + 1) (Function.uncurry fVolY) (Ω ×ˢ Ω))
    {ax bx ay by' : ℝ} {U_dom : Set (ℝ × ℝ)} (hU : IsOpen U_dom)
    (habU : Set.Icc ax bx ×ˢ Set.Icc ay by' ⊆ U_dom) {u : ℝ × ℝ → Fin m → ℝ}
    (hu : ContDiffOn ℝ (k + 1) u U_dom)
    (huΩ : ∀ z ∈ Set.Icc ax bx ×ˢ Set.Icc ay by', u z ∈ Ω) :
    ∃ C ≥ 0, ∀ xL xR yB yT : ℝ, ax ≤ xL → xL < xR → xR ≤ bx → ay ≤ yB → yB < yT → yT ≤ by' →
      ∀ p q : Fin (k + 1), ∀ c : Fin m,
        |((2 / (xR - xL)) * (2 * ∑ r : Fin (k + 1), gllDiffMatrix k p r *
              fVolX (u (gllCellNodes xL xR k p, gllCellNodes yB yT k q))
                (u (gllCellNodes xL xR k r, gllCellNodes yB yT k q)) c) +
            (2 / (yT - yB)) * (2 * ∑ r : Fin (k + 1), gllDiffMatrix k q r *
              fVolY (u (gllCellNodes xL xR k p, gllCellNodes yB yT k q))
                (u (gllCellNodes xL xR k p, gllCellNodes yB yT k r)) c)) -
          (deriv (fun ξ ↦ fx (u (ξ, gllCellNodes yB yT k q)) c) (gllCellNodes xL xR k p) +
            deriv (fun η ↦ fy (u (gllCellNodes xL xR k p, η)) c) (gllCellNodes yB yT k q))| ≤
          C * ((xR - xL) ^ k + (yT - yB) ^ k) := by
  obtain ⟨Cx, hCx0, hCx⟩ := gllVolumeFlux_accuracy_slice_fst hk hΩ hconsX hsymX hfVolX
    hU habU hu huΩ
  let U_swap : Set (ℝ × ℝ) := Prod.swap ⁻¹' U_dom
  have hswap_cd : ContDiff ℝ (k + 1) (Prod.swap : ℝ × ℝ → ℝ × ℝ) :=
    contDiff_snd.prodMk contDiff_fst
  have hU_swap : IsOpen U_swap := hU.preimage hswap_cd.continuous
  have habU_swap : Set.Icc ay by' ×ˢ Set.Icc ax bx ⊆ U_swap := fun z hz ↦ habU ⟨hz.2, hz.1⟩
  have hu_swap : ContDiffOn ℝ (k + 1) (u ∘ Prod.swap) U_swap :=
    hu.comp hswap_cd.contDiffOn fun _ hz ↦ hz
  have huΩ_swap : ∀ z ∈ Set.Icc ay by' ×ˢ Set.Icc ax bx, (u ∘ Prod.swap) z ∈ Ω :=
    fun z hz ↦ huΩ z.swap ⟨hz.2, hz.1⟩
  obtain ⟨Cy, hCy0, hCy⟩ := gllVolumeFlux_accuracy_slice_fst hk hΩ hconsY hsymY hfVolY
    hU_swap habU_swap hu_swap huΩ_swap
  refine ⟨max Cx Cy, le_max_of_le_left hCx0,
    fun xL xR yB yT haxL hxLR hxRb hayB hyBT hyTb p q c ↦ ?_⟩
  have hxp : gllCellNodes xL xR k p ∈ Set.Icc ax bx :=
    Set.Icc_subset_Icc haxL hxRb ((isClosedGrid_gllCellNodes hk hxLR).mem_Icc p)
  have hyq : gllCellNodes yB yT k q ∈ Set.Icc ay by' :=
    Set.Icc_subset_Icc hayB hyTb ((isClosedGrid_gllCellNodes hk hyBT).mem_Icc q)
  have hx := hCx (gllCellNodes yB yT k q) hyq xL xR haxL hxLR hxRb p c
  have hy := hCy (gllCellNodes xL xR k p) hxp yB yT hayB hyBT hyTb q c
  dsimp only [Function.comp_apply, Prod.swap_prod_mk] at hy
  have hsplit : ((2 / (xR - xL)) * (2 * ∑ r : Fin (k + 1), gllDiffMatrix k p r *
          fVolX (u (gllCellNodes xL xR k p, gllCellNodes yB yT k q))
            (u (gllCellNodes xL xR k r, gllCellNodes yB yT k q)) c) +
        (2 / (yT - yB)) * (2 * ∑ r : Fin (k + 1), gllDiffMatrix k q r *
          fVolY (u (gllCellNodes xL xR k p, gllCellNodes yB yT k q))
            (u (gllCellNodes xL xR k p, gllCellNodes yB yT k r)) c)) -
      (deriv (fun ξ ↦ fx (u (ξ, gllCellNodes yB yT k q)) c) (gllCellNodes xL xR k p) +
        deriv (fun η ↦ fy (u (gllCellNodes xL xR k p, η)) c) (gllCellNodes yB yT k q)) =
      ((2 / (xR - xL)) * (2 * ∑ r : Fin (k + 1), gllDiffMatrix k p r *
          fVolX (u (gllCellNodes xL xR k p, gllCellNodes yB yT k q))
            (u (gllCellNodes xL xR k r, gllCellNodes yB yT k q)) c) -
        deriv (fun ξ ↦ fx (u (ξ, gllCellNodes yB yT k q)) c) (gllCellNodes xL xR k p)) +
      ((2 / (yT - yB)) * (2 * ∑ r : Fin (k + 1), gllDiffMatrix k q r *
          fVolY (u (gllCellNodes xL xR k p, gllCellNodes yB yT k q))
            (u (gllCellNodes xL xR k p, gllCellNodes yB yT k r)) c) -
        deriv (fun η ↦ fy (u (gllCellNodes xL xR k p, η)) c) (gllCellNodes yB yT k q)) := by ring
  rw [hsplit]
  calc |_ + _|
      ≤ |_| + |_| := abs_add_le _ _
    _ ≤ Cx * (xR - xL) ^ k + Cy * (yT - yB) ^ k := add_le_add hx hy
    _ ≤ max Cx Cy * (xR - xL) ^ k + max Cx Cy * (yT - yB) ^ k :=
        add_le_add
          (mul_le_mul_of_nonneg_right (le_max_left Cx Cy) (pow_nonneg (sub_pos.mpr hxLR).le k))
          (mul_le_mul_of_nonneg_right (le_max_right Cx Cy) (pow_nonneg (sub_pos.mpr hyBT).le k))
    _ = max Cx Cy * ((xR - xL) ^ k + (yT - yB) ^ k) := by ring

/-- `k`-th order directional volume flux-differencing accuracy of `\eqref{scheme_2D}` instantiated
with `plasmaECFluxX` and `plasmaECFluxY` on `admissiblePlasmaConsSet γi γe`. -/
theorem scheme2D_volume_accuracy {γi γe : ℝ} (hγi : γi ∈ Set.Ioc 1 2) (hγe : γe ∈ Set.Ioc 1 2)
    (χ κ : ℝ) {k : ℕ} (hk : 1 ≤ k) {ax bx ay by' : ℝ} {U_dom : Set (ℝ × ℝ)} (hU : IsOpen U_dom)
    (habU : Set.Icc ax bx ×ˢ Set.Icc ay by' ⊆ U_dom) {u : ℝ × ℝ → Fin 18 → ℝ}
    (hu : ContDiffOn ℝ (k + 1) u U_dom)
    (hu_adm : ∀ z ∈ Set.Icc ax bx ×ˢ Set.Icc ay by', u z ∈ admissiblePlasmaConsSet γi γe) :
    ∃ C ≥ 0, ∀ xL xR yB yT : ℝ, ax ≤ xL → xL < xR → xR ≤ bx → ay ≤ yB → yB < yT → yT ≤ by' →
      ∀ p q : Fin (k + 1), ∀ c : Fin 18,
        |((2 / (xR - xL)) * (2 * ∑ m : Fin (k + 1), gllDiffMatrix k p m *
              plasmaECFluxX γi γe χ κ (u (gllCellNodes xL xR k p, gllCellNodes yB yT k q))
                (u (gllCellNodes xL xR k m, gllCellNodes yB yT k q)) c) +
            (2 / (yT - yB)) * (2 * ∑ m : Fin (k + 1), gllDiffMatrix k q m *
              plasmaECFluxY γi γe χ κ (u (gllCellNodes xL xR k p, gllCellNodes yB yT k q))
                (u (gllCellNodes xL xR k p, gllCellNodes yB yT k m)) c)) -
          (deriv (fun ξ ↦ plasmaFluxX γi γe χ κ (u (ξ, gllCellNodes yB yT k q)) c)
              (gllCellNodes xL xR k p) +
            deriv (fun η ↦ plasmaFluxY γi γe χ κ (u (gllCellNodes xL xR k p, η)) c)
              (gllCellNodes yB yT k q))| ≤
          C * ((xR - xL) ^ k + (yT - yB) ^ k) :=
  gllVolumeFlux2D_accuracy_on_open hk (isOpen_admissiblePlasmaConsSet hγi hγe)
    (isConsistentFlux_plasmaECFluxX hγi hγe χ κ) (isSymmetricFlux_plasmaECFluxX γi γe χ κ)
    (isConsistentFlux_plasmaECFluxY hγi hγe χ κ) (isSymmetricFlux_plasmaECFluxY γi γe χ κ)
    ((contDiffOn_plasmaECFluxX hγi hγe χ κ).of_le (by simp))
    ((contDiffOn_plasmaECFluxY hγi hγe χ κ).of_le (by simp))
    hU habU hu hu_adm

end Accuracy2D

end Papers.arxiv_2310_09566
