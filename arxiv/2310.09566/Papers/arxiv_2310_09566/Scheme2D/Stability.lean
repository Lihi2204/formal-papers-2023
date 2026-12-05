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

/-!
# Two-Dimensional Entropy Conservation, Entropy Stability, and Theorem 5 (`arXiv:2310.09566v1`)

Formalizes the local and global discrete entropy-conservation and entropy-stability balances and
Theorem 5 for the 2D flux-differencing discontinuous Galerkin (DG) scheme `\eqref{scheme_2D}` of
Bhoriya, Biswas, Kumar, and Chandrashekhar (`arXiv:2310.09566v1`,
`main.tex` lines 1134–1139) under standard Lean axioms.

## Main declarations
- **General EC / ES 2D Balances**: `scheme2D_periodic_fluidEntropy_conservation`,
  `scheme2D_periodic_totalEntropy_balance`, `scheme2D_periodic_totalEntropy_conservation`,
  `scheme2D_periodic_fluidEntropy_stable`, `scheme2D_compactSupport_fluidEntropy_stable`,
  `scheme2D_periodic_totalEntropy_es_balance`, `scheme2D_periodic_totalEntropy_stable_neutral`.
- **Theorem 5 (`plasmaECFluxX/Y` + LLF / matrix dissipation)**:
  `thm5_plasmaLLF_fluidEntropy_stable_2D`, `thm5_compactSupport_plasmaLLF_fluidEntropy_stable_2D`,
  `thm5_plasmaLLF_totalEntropy_balance_2D`, `thm5_plasmaLLF_totalEntropy_stable_neutral_2D`,
  `thm5_interfaceWaveSpeed_entropy_stable_2D`, `thm5_plasmaMatrixES_totalEntropy_balance_2D`.

## Source correspondence & errata
- `main.tex` Section 3.2 (1134–1139).
- Per Erratum E2 (`main.tex` lines 482–484, 868), `\mathcal{V}_f \cdot \mathcal{S} = 0` holds
  unconditionally for `plasmaFluidEntropy`, whereas `plasmaEntropy` retains the Maxwell–fluid source
  coupling `-\mathbf{E} \cdot \mathbf{j} + \chi \phi \rho_c` and decays (`≤ 0`) when
  `r_i = r_e = 0`.
- Per Erratum E4 (`main.tex` lines 1016–1020), Theorem 5 uses EC interior fluxes `plasmaECFluxX/Y`
  paired with EC-based LLF (`plasmaLLFECFluxX/Y`) or matrix (`plasmaMatrixESFluxX/Y`) interface
  fluxes.
-/

public section

namespace Papers.arxiv_2310_09566

open NumericalAnalysis NumericalAnalysis.SummationByParts
open scoped ContDiff Matrix Topology

/-! ### 1. 2D Entropy Balances and Theorem 5 (`main.tex` lines 1134–1139) -/
section EntropyAndTheorem5

private lemma sum_coupled_interface_split :
    ∀ {n : ℕ} (a b : Fin (n + 1) → ℝ),
      ∑ i : Fin (n + 1), (b i - a i) =
        (b ⟨n, by omega⟩ - a ⟨0, by omega⟩) +
          ∑ r : Fin n, (b ⟨r.1, by omega⟩ - a ⟨r.1 + 1, by omega⟩)
  | 0, _, _ => by simp
  | n + 1, a, b => by
    rw [Fin.sum_univ_castSucc (f := fun i : Fin (n + 2) ↦ b i - a i),
      Fin.sum_univ_castSucc (f := fun r : Fin (n + 1) ↦ b ⟨r.1, by omega⟩ - a ⟨r.1 + 1, by omega⟩)]
    have ih := sum_coupled_interface_split (fun i : Fin (n + 1) ↦ a i.castSucc)
      (fun i : Fin (n + 1) ↦ b i.castSucc)
    simp only [Fin.castSucc_mk, Fin.last] at ih ⊢
    rw [ih]
    have hsum : ∑ r : Fin n, (b ⟨(r.castSucc : Fin (n + 1)).1, by omega⟩ -
        a ⟨(r.castSucc : Fin (n + 1)).1 + 1, by omega⟩) =
        ∑ r : Fin n, (b ⟨r.1, by omega⟩ - a ⟨r.1 + 1, by omega⟩) := rfl
    rw [hsum]; ring

private lemma sum_coupledFluxDiffRHS_entropy {N k : ℕ} (hN : 0 < N) (hk : 1 ≤ k) (M : Mesh1D N)
    {Ω : Set (Fin 18 → ℝ)} {f : (Fin 18 → ℝ) → Fin 18 → ℝ}
    {F_ent : (Fin 18 → ℝ) → ℝ} {w : (Fin 18 → ℝ) → Fin 18 → ℝ}
    {fVol fSurf : (Fin 18 → ℝ) → (Fin 18 → ℝ) → Fin 18 → ℝ}
    {fBdyL fBdyR : Fin 18 → ℝ} (u : Fin N → Fin (k + 1) → Fin 18 → ℝ)
    (hEC : IsEntropyConservativeFlux Ω f F_ent w fVol) (hu : ∀ i p, u i p ∈ Ω) :
    ∑ i : Fin N, ∑ p : Fin (k + 1), gllCellWeights (M.cellStep i) k p * (w (u i p) ⬝ᵥ
        coupledFluxDiffRHS (fun r ↦ gllCellWeights (M.cellStep r) k)
          (fun r ↦ gllCellDiffMatrix (M.cellStep r) k) f fVol fSurf fBdyL fBdyR u i p) =
      (fluxPotential f F_ent w (u ⟨N - 1, by omega⟩ (Fin.last k)) -
          w (u ⟨N - 1, by omega⟩ (Fin.last k)) ⬝ᵥ fBdyR) -
        (fluxPotential f F_ent w (u ⟨0, hN⟩ 0) - w (u ⟨0, hN⟩ 0) ⬝ᵥ fBdyL) +
        ∑ r : Fin (N - 1), interfaceEntropyProd f F_ent w fSurf
          (u ⟨r.1, by omega⟩ (Fin.last k)) (u ⟨r.1 + 1, by omega⟩ 0) := by
  have hlast : (⟨k + 1 - 1, by omega⟩ : Fin (k + 1)) = Fin.last k :=
    Fin.ext (Nat.add_sub_cancel k 1)
  have hzero : (⟨0, by omega⟩ : Fin (k + 1)) = 0 := rfl
  have helem (i : Fin N) :
      ∑ p : Fin (k + 1), gllCellWeights (M.cellStep i) k p * (w (u i p) ⬝ᵥ
        coupledFluxDiffRHS (fun r ↦ gllCellWeights (M.cellStep r) k)
          (fun r ↦ gllCellDiffMatrix (M.cellStep r) k) f fVol fSurf fBdyL fBdyR u i p) =
      (fluxPotential f F_ent w (u i (Fin.last k)) -
          w (u i (Fin.last k)) ⬝ᵥ coupledSurfaceFluxRight fSurf fBdyR u i) -
        (fluxPotential f F_ent w (u i 0) -
          w (u i 0) ⬝ᵥ coupledSurfaceFluxLeft fSurf fBdyL u i) := by
    have h := sum_weight_mul_dotProduct_fluxDiffRHS (by omega) (Internal.isFSBP_mesh1DCell hk M i)
      (const_mem_polySubmodule k 1) hEC (hu i)
      (fSurfL := coupledSurfaceFluxLeft fSurf fBdyL u i)
      (fSurfR := coupledSurfaceFluxRight fSurf fBdyR u i)
    rwa [hlast, hzero] at h
  simp_rw [helem]
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, N = n + 1 := ⟨N - 1, by omega⟩
  rw [sum_coupled_interface_split
    (fun i ↦ fluxPotential f F_ent w (u i 0) - w (u i 0) ⬝ᵥ coupledSurfaceFluxLeft fSurf fBdyL u i)
    (fun i ↦ fluxPotential f F_ent w (u i (Fin.last k)) -
      w (u i (Fin.last k)) ⬝ᵥ coupledSurfaceFluxRight fSurf fBdyR u i)]
  have hL : coupledSurfaceFluxLeft fSurf fBdyL u ⟨0, hN⟩ = fBdyL :=
    coupledSurfaceFluxLeft_zero hN ..
  have hR : coupledSurfaceFluxRight fSurf fBdyR u ⟨n, by omega⟩ = fBdyR := by
    simpa [Nat.add_sub_cancel] using coupledSurfaceFluxRight_last hN fSurf fBdyR u
  rw [hL, hR]
  congr 1
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hr_eq := coupledSurfaceFluxRight_eq_coupledSurfaceFluxLeft fSurf fBdyL fBdyR u r
  have hr_val : coupledSurfaceFluxRight fSurf fBdyR u ⟨r.1, by omega⟩ =
      fSurf (u ⟨r.1, by omega⟩ (Fin.last k)) (u ⟨r.1 + 1, by omega⟩ 0) := by
    rw [coupledSurfaceFluxRight_of_lt (fun _ ↦ Nat.succ_pos k)]
    simp only [hlast, hzero]
  rw [← hr_eq, hr_val, interfaceEntropyProd_apply]

namespace Internal

/-- Semi-discrete time derivative of `totalDiscreteEntropy2D` under `scheme2DCoupledRHS` with
entropy-conservative interior volume fluxes `fVolX, fVolY`. -/
lemma hasDerivAt_totalDiscreteEntropy2D_coupled
    {Nx Ny k : ℕ} (hNx : 0 < Nx) (hNy : 0 < Ny) (hk : 1 ≤ k) (M : Mesh2D Nx Ny)
    {Ω : Set (Fin 18 → ℝ)} {fx fy : (Fin 18 → ℝ) → Fin 18 → ℝ}
    {η Fx_ent Fy_ent : (Fin 18 → ℝ) → ℝ} {w S : (Fin 18 → ℝ) → Fin 18 → ℝ}
    {fVolX fVolY fSurfX fSurfY : (Fin 18 → ℝ) → (Fin 18 → ℝ) → Fin 18 → ℝ}
    {fBdyXL fBdyXR : Fin Ny → Fin (k + 1) → Fin 18 → ℝ}
    {fBdyYB fBdyYT : Fin Nx → Fin (k + 1) → Fin 18 → ℝ}
    {U : ℝ → Fin Nx → Fin Ny → Fin (k + 1) → Fin (k + 1) → Fin 18 → ℝ} {t : ℝ}
    (hECX : IsEntropyConservativeFlux Ω fx Fx_ent w fVolX)
    (hECY : IsEntropyConservativeFlux Ω fy Fy_ent w fVolY)
    (hη : ∀ u ∈ Ω, HasFDerivAt η (dotProductCLM (w u)) u)
    (hU : ∀ i j p q, U t i j p q ∈ Ω)
    (hode : ∀ i j p q, HasDerivAt (fun τ ↦ U τ i j p q)
      (scheme2DCoupledRHS M k fx fy fVolX fVolY fSurfX fSurfY S
        fBdyXL fBdyXR fBdyYB fBdyYT (U t) i j p q) t) :
    HasDerivAt (fun τ ↦ totalDiscreteEntropy2D M k η (U τ))
      ((∑ j : Fin Ny, ∑ q : Fin (k + 1), gllCellWeights (M.cellStepY j) k q *
          ((fluxPotential fx Fx_ent w (U t ⟨Nx - 1, by omega⟩ j (Fin.last k) q) -
              w (U t ⟨Nx - 1, by omega⟩ j (Fin.last k) q) ⬝ᵥ fBdyXR j q) -
            (fluxPotential fx Fx_ent w (U t ⟨0, hNx⟩ j 0 q) -
              w (U t ⟨0, hNx⟩ j 0 q) ⬝ᵥ fBdyXL j q) +
            ∑ r : Fin (Nx - 1), interfaceEntropyProd fx Fx_ent w fSurfX
              (U t ⟨r.1, by omega⟩ j (Fin.last k) q) (U t ⟨r.1 + 1, by omega⟩ j 0 q))) +
        (∑ i : Fin Nx, ∑ p : Fin (k + 1), gllCellWeights (M.cellStepX i) k p *
          ((fluxPotential fy Fy_ent w (U t i ⟨Ny - 1, by omega⟩ p (Fin.last k)) -
              w (U t i ⟨Ny - 1, by omega⟩ p (Fin.last k)) ⬝ᵥ fBdyYT i p) -
            (fluxPotential fy Fy_ent w (U t i ⟨0, hNy⟩ p 0) -
              w (U t i ⟨0, hNy⟩ p 0) ⬝ᵥ fBdyYB i p) +
            ∑ s : Fin (Ny - 1), interfaceEntropyProd fy Fy_ent w fSurfY
              (U t i ⟨s.1, by omega⟩ p (Fin.last k)) (U t i ⟨s.1 + 1, by omega⟩ p 0))) +
        ∑ i : Fin Nx, ∑ j : Fin Ny, ∑ q : Fin (k + 1), ∑ p : Fin (k + 1),
          gllCellWeights (M.cellStepX i) k p * gllCellWeights (M.cellStepY j) k q *
            (w (U t i j p q) ⬝ᵥ S (U t i j p q))) t := by
  have hc : ∀ j i q p, HasDerivAt
      (fun τ ↦ gllCellWeights (M.cellStepX i) k p * gllCellWeights (M.cellStepY j) k q *
        η (U τ i j p q))
      (gllCellWeights (M.cellStepX i) k p * gllCellWeights (M.cellStepY j) k q *
        (w (U t i j p q) ⬝ᵥ scheme2DCoupledRHS M k fx fy fVolX fVolY fSurfX fSurfY S
          fBdyXL fBdyXR fBdyYB fBdyYT (U t) i j p q)) t := fun j i q p ↦ by
    have hcomp := (hη (U t i j p q) (hU i j p q)).comp_hasDerivAt t (hode i j p q)
    simpa only [Function.comp_def, dotProductCLM_apply] using hcomp.const_mul _
  have hderiv : HasDerivAt (fun τ ↦ totalDiscreteEntropy2D M k η (U τ))
      (∑ j : Fin Ny, ∑ i : Fin Nx, ∑ q : Fin (k + 1), ∑ p : Fin (k + 1),
        gllCellWeights (M.cellStepX i) k p * gllCellWeights (M.cellStepY j) k q *
          (w (U t i j p q) ⬝ᵥ scheme2DCoupledRHS M k fx fy fVolX fVolY fSurfX fSurfY S
            fBdyXL fBdyXR fBdyYB fBdyYT (U t) i j p q)) t := by
    have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun j _ ↦
      HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦
        HasDerivAt.fun_sum (u := Finset.univ) fun q _ ↦
          HasDerivAt.fun_sum (u := Finset.univ) fun p _ ↦ hc j i q p
    refine hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun τ ↦ ?_)
    simp only [totalDiscreteEntropy2D_apply, cellDiscreteEntropy2D_apply, gllCellWeights_apply,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦
      Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun p _ ↦ by ring
  have hsum_eq :
      (∑ j : Fin Ny, ∑ i : Fin Nx, ∑ q : Fin (k + 1), ∑ p : Fin (k + 1),
        gllCellWeights (M.cellStepX i) k p * gllCellWeights (M.cellStepY j) k q *
          (w (U t i j p q) ⬝ᵥ scheme2DCoupledRHS M k fx fy fVolX fVolY fSurfX fSurfY S
            fBdyXL fBdyXR fBdyYB fBdyYT (U t) i j p q)) =
      (∑ j : Fin Ny, ∑ q : Fin (k + 1), gllCellWeights (M.cellStepY j) k q *
          ((fluxPotential fx Fx_ent w (U t ⟨Nx - 1, by omega⟩ j (Fin.last k) q) -
              w (U t ⟨Nx - 1, by omega⟩ j (Fin.last k) q) ⬝ᵥ fBdyXR j q) -
            (fluxPotential fx Fx_ent w (U t ⟨0, hNx⟩ j 0 q) -
              w (U t ⟨0, hNx⟩ j 0 q) ⬝ᵥ fBdyXL j q) +
            ∑ r : Fin (Nx - 1), interfaceEntropyProd fx Fx_ent w fSurfX
              (U t ⟨r.1, by omega⟩ j (Fin.last k) q) (U t ⟨r.1 + 1, by omega⟩ j 0 q))) +
        (∑ i : Fin Nx, ∑ p : Fin (k + 1), gllCellWeights (M.cellStepX i) k p *
          ((fluxPotential fy Fy_ent w (U t i ⟨Ny - 1, by omega⟩ p (Fin.last k)) -
              w (U t i ⟨Ny - 1, by omega⟩ p (Fin.last k)) ⬝ᵥ fBdyYT i p) -
            (fluxPotential fy Fy_ent w (U t i ⟨0, hNy⟩ p 0) -
              w (U t i ⟨0, hNy⟩ p 0) ⬝ᵥ fBdyYB i p) +
            ∑ s : Fin (Ny - 1), interfaceEntropyProd fy Fy_ent w fSurfY
              (U t i ⟨s.1, by omega⟩ p (Fin.last k)) (U t i ⟨s.1 + 1, by omega⟩ p 0))) +
        ∑ i : Fin Nx, ∑ j : Fin Ny, ∑ q : Fin (k + 1), ∑ p : Fin (k + 1),
          gllCellWeights (M.cellStepX i) k p * gllCellWeights (M.cellStepY j) k q *
            (w (U t i j p q) ⬝ᵥ S (U t i j p q)) := by
    conv_lhs =>
      simp only [scheme2DCoupledRHS_eq_coupledFluxDiffRHS hk, dotProduct_add, mul_add,
        Finset.sum_add_distrib]
    congr 1; swap
    · exact Finset.sum_comm
    congr 1
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      simp_rw [Mesh2D.cellStepX_apply]
      rw [← sum_coupledFluxDiffRHS_entropy hNx hk M.meshX (fun i p ↦ U t i j p q) hECX
        (fun i p ↦ hU i j p q), Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ ↦ by ring
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      conv_lhs => arg 2; ext j; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      simp_rw [Mesh2D.cellStepY_apply]
      rw [← sum_coupledFluxDiffRHS_entropy hNy hk M.meshY (fun j q ↦ U t i j p q) hECY
        (fun j q ↦ hU i j p q), Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ ↦ by ring
  exact hsum_eq ▸ hderiv

end Internal

private lemma hasDerivAt_totalDiscreteEntropy2D_periodic_ec
    {Nx Ny k : ℕ} (hNx : 0 < Nx) (hNy : 0 < Ny) (hk : 1 ≤ k) (M : Mesh2D Nx Ny)
    {Ω : Set (Fin 18 → ℝ)} {fx fy : (Fin 18 → ℝ) → Fin 18 → ℝ}
    {η Fx_ent Fy_ent : (Fin 18 → ℝ) → ℝ} {w S : (Fin 18 → ℝ) → Fin 18 → ℝ}
    {fVolX fVolY fSurfX fSurfY : (Fin 18 → ℝ) → (Fin 18 → ℝ) → Fin 18 → ℝ}
    {U : ℝ → Fin Nx → Fin Ny → Fin (k + 1) → Fin (k + 1) → Fin 18 → ℝ} {t : ℝ}
    (hECX : IsEntropyConservativeFlux Ω fx Fx_ent w fVolX)
    (hECY : IsEntropyConservativeFlux Ω fy Fy_ent w fVolY)
    (hSurfECX : IsEntropyConservativeFlux Ω fx Fx_ent w fSurfX)
    (hSurfECY : IsEntropyConservativeFlux Ω fy Fy_ent w fSurfY)
    (hη : ∀ u ∈ Ω, HasFDerivAt η (dotProductCLM (w u)) u)
    (hU : ∀ i j p q, U t i j p q ∈ Ω)
    (hode : ∀ i j p q, HasDerivAt (fun τ ↦ U τ i j p q)
      (scheme2DPeriodicRHS M k fx fy fVolX fVolY fSurfX fSurfY S (U t) i j p q) t) :
    HasDerivAt (fun τ ↦ totalDiscreteEntropy2D M k η (U τ))
      (∑ i : Fin Nx, ∑ j : Fin Ny, ∑ q : Fin (k + 1), ∑ p : Fin (k + 1),
        gllCellWeights (M.cellStepX i) k p * gllCellWeights (M.cellStepY j) k q *
          (w (U t i j p q) ⬝ᵥ S (U t i j p q))) t := by
  simp only [scheme2DPeriodicRHS_apply] at hode
  have hd := Internal.hasDerivAt_totalDiscreteEntropy2D_coupled hNx hNy hk M hECX hECY hη hU hode
  have hx_zero : ∀ j q, ((fluxPotential fx Fx_ent w (U t ⟨Nx - 1, by omega⟩ j (Fin.last k) q) -
        w (U t ⟨Nx - 1, by omega⟩ j (Fin.last k) q) ⬝ᵥ periodicBoundaryFlux2DX fSurfX (U t) j q) -
      (fluxPotential fx Fx_ent w (U t ⟨0, hNx⟩ j 0 q) -
        w (U t ⟨0, hNx⟩ j 0 q) ⬝ᵥ periodicBoundaryFlux2DX fSurfX (U t) j q) +
      ∑ r : Fin (Nx - 1), interfaceEntropyProd fx Fx_ent w fSurfX
        (U t ⟨r.1, by omega⟩ j (Fin.last k) q) (U t ⟨r.1 + 1, by omega⟩ j 0 q)) = 0 := by
    intro j q
    rw [periodicBoundaryFlux2DX_of_pos hNx, ← interfaceEntropyProd_apply,
      interfaceEntropyProd_eq_zero_of_isEntropyConservative hSurfECX (hU _ _ _ _) (hU _ _ _ _),
      Finset.sum_eq_zero (fun r _ ↦
        interfaceEntropyProd_eq_zero_of_isEntropyConservative hSurfECX (hU _ _ _ _) (hU _ _ _ _)),
      add_zero]
  have hy_zero : ∀ i p, ((fluxPotential fy Fy_ent w (U t i ⟨Ny - 1, by omega⟩ p (Fin.last k)) -
        w (U t i ⟨Ny - 1, by omega⟩ p (Fin.last k)) ⬝ᵥ periodicBoundaryFlux2DY fSurfY (U t) i p) -
      (fluxPotential fy Fy_ent w (U t i ⟨0, hNy⟩ p 0) -
        w (U t i ⟨0, hNy⟩ p 0) ⬝ᵥ periodicBoundaryFlux2DY fSurfY (U t) i p) +
      ∑ s : Fin (Ny - 1), interfaceEntropyProd fy Fy_ent w fSurfY
        (U t i ⟨s.1, by omega⟩ p (Fin.last k)) (U t i ⟨s.1 + 1, by omega⟩ p 0)) = 0 := by
    intro i p
    rw [periodicBoundaryFlux2DY_of_pos hNy, ← interfaceEntropyProd_apply,
      interfaceEntropyProd_eq_zero_of_isEntropyConservative hSurfECY (hU _ _ _ _) (hU _ _ _ _),
      Finset.sum_eq_zero (fun s _ ↦
        interfaceEntropyProd_eq_zero_of_isEntropyConservative hSurfECY (hU _ _ _ _) (hU _ _ _ _)),
      add_zero]
  simp_rw [hx_zero, hy_zero, mul_zero, Finset.sum_const_zero, zero_add] at hd
  exact hd

private lemma deriv_totalDiscreteEntropy2D_periodic_es_le
    {Nx Ny k : ℕ} (hNx : 0 < Nx) (hNy : 0 < Ny) (hk : 1 ≤ k) (M : Mesh2D Nx Ny)
    {Ω : Set (Fin 18 → ℝ)} {fx fy : (Fin 18 → ℝ) → Fin 18 → ℝ}
    {η Fx_ent Fy_ent : (Fin 18 → ℝ) → ℝ} {w S : (Fin 18 → ℝ) → Fin 18 → ℝ}
    {fVolX fVolY fSurfX fSurfY : (Fin 18 → ℝ) → (Fin 18 → ℝ) → Fin 18 → ℝ}
    {U : ℝ → Fin Nx → Fin Ny → Fin (k + 1) → Fin (k + 1) → Fin 18 → ℝ} {t : ℝ}
    (hECX : IsEntropyConservativeFlux Ω fx Fx_ent w fVolX)
    (hECY : IsEntropyConservativeFlux Ω fy Fy_ent w fVolY)
    (hSurfESX : IsEntropyStableFlux Ω fx Fx_ent w fSurfX)
    (hSurfESY : IsEntropyStableFlux Ω fy Fy_ent w fSurfY)
    (hη : ∀ u ∈ Ω, HasFDerivAt η (dotProductCLM (w u)) u)
    (hU : ∀ i j p q, U t i j p q ∈ Ω)
    (hode : ∀ i j p q, HasDerivAt (fun τ ↦ U τ i j p q)
      (scheme2DPeriodicRHS M k fx fy fVolX fVolY fSurfX fSurfY S (U t) i j p q) t) :
    deriv (fun τ ↦ totalDiscreteEntropy2D M k η (U τ)) t ≤
      ∑ i : Fin Nx, ∑ j : Fin Ny, ∑ q : Fin (k + 1), ∑ p : Fin (k + 1),
        gllCellWeights (M.cellStepX i) k p * gllCellWeights (M.cellStepY j) k q *
          (w (U t i j p q) ⬝ᵥ S (U t i j p q)) := by
  simp only [scheme2DPeriodicRHS_apply] at hode
  rw [(Internal.hasDerivAt_totalDiscreteEntropy2D_coupled
    hNx hNy hk M hECX hECY hη hU hode).deriv]
  have hwx (i : Fin Nx) (p : Fin (k + 1)) : 0 ≤ gllCellWeights (M.cellStepX i) k p := by
    rw [gllCellWeights_apply]
    exact mul_nonneg (div_pos (M.cellStepX_pos i) two_pos).le
      (DiscontinuousGalerkin.gllRefWeights_pos hk p).le
  have hwy (j : Fin Ny) (q : Fin (k + 1)) : 0 ≤ gllCellWeights (M.cellStepY j) k q := by
    rw [gllCellWeights_apply]
    exact mul_nonneg (div_pos (M.cellStepY_pos j) two_pos).le
      (DiscontinuousGalerkin.gllRefWeights_pos hk q).le
  have hx_le : (∑ j : Fin Ny, ∑ q : Fin (k + 1), gllCellWeights (M.cellStepY j) k q *
      ((fluxPotential fx Fx_ent w (U t ⟨Nx - 1, by omega⟩ j (Fin.last k) q) -
          w (U t ⟨Nx - 1, by omega⟩ j (Fin.last k) q) ⬝ᵥ
            periodicBoundaryFlux2DX fSurfX (U t) j q) -
        (fluxPotential fx Fx_ent w (U t ⟨0, hNx⟩ j 0 q) -
          w (U t ⟨0, hNx⟩ j 0 q) ⬝ᵥ periodicBoundaryFlux2DX fSurfX (U t) j q) +
        ∑ r : Fin (Nx - 1), interfaceEntropyProd fx Fx_ent w fSurfX
          (U t ⟨r.1, by omega⟩ j (Fin.last k) q) (U t ⟨r.1 + 1, by omega⟩ j 0 q))) ≤ 0 := by
    refine Finset.sum_nonpos fun j _ ↦ Finset.sum_nonpos fun q _ ↦ mul_nonpos_of_nonneg_of_nonpos
      (hwy j q) (add_nonpos ?_ (Finset.sum_nonpos fun r _ ↦
        interfaceEntropyProd_nonpos_of_isEntropyStable hSurfESX (hU _ _ _ _) (hU _ _ _ _)))
    rw [periodicBoundaryFlux2DX_of_pos hNx, ← interfaceEntropyProd_apply]
    exact interfaceEntropyProd_nonpos_of_isEntropyStable hSurfESX (hU _ _ _ _) (hU _ _ _ _)
  have hy_le : (∑ i : Fin Nx, ∑ p : Fin (k + 1), gllCellWeights (M.cellStepX i) k p *
      ((fluxPotential fy Fy_ent w (U t i ⟨Ny - 1, by omega⟩ p (Fin.last k)) -
          w (U t i ⟨Ny - 1, by omega⟩ p (Fin.last k)) ⬝ᵥ
            periodicBoundaryFlux2DY fSurfY (U t) i p) -
        (fluxPotential fy Fy_ent w (U t i ⟨0, hNy⟩ p 0) -
          w (U t i ⟨0, hNy⟩ p 0) ⬝ᵥ periodicBoundaryFlux2DY fSurfY (U t) i p) +
        ∑ s : Fin (Ny - 1), interfaceEntropyProd fy Fy_ent w fSurfY
          (U t i ⟨s.1, by omega⟩ p (Fin.last k)) (U t i ⟨s.1 + 1, by omega⟩ p 0))) ≤ 0 := by
    refine Finset.sum_nonpos fun i _ ↦ Finset.sum_nonpos fun p _ ↦ mul_nonpos_of_nonneg_of_nonpos
      (hwx i p) (add_nonpos ?_ (Finset.sum_nonpos fun s _ ↦
        interfaceEntropyProd_nonpos_of_isEntropyStable hSurfESY (hU _ _ _ _) (hU _ _ _ _)))
    rw [periodicBoundaryFlux2DY_of_pos hNy, ← interfaceEntropyProd_apply]
    exact interfaceEntropyProd_nonpos_of_isEntropyStable hSurfESY (hU _ _ _ _) (hU _ _ _ _)
  linarith

/-- Unconditional doubly-periodic fluid-entropy conservation (`plasmaFluidEntropy`) of the 2D DG
scheme for any entropy-conservative interior and interface fluxes. -/
theorem scheme2D_periodic_fluidEntropy_conservation {γi γe : ℝ}
    (hγi : γi ∈ Set.Ioc 1 2) (hγe : γe ∈ Set.Ioc 1 2) (ri re χ κ : ℝ)
    {Nx Ny k : ℕ} (hNx : 0 < Nx) (hNy : 0 < Ny) (hk : 1 ≤ k) (M : Mesh2D Nx Ny)
    {fECX fECY : (Fin 18 → ℝ) → (Fin 18 → ℝ) → Fin 18 → ℝ}
    {U : ℝ → Fin Nx → Fin Ny → Fin (k + 1) → Fin (k + 1) → Fin 18 → ℝ} {t : ℝ}
    (hECX : IsEntropyConservativeFlux (admissiblePlasmaConsSet γi γe) (plasmaFluxX γi γe χ κ)
      (plasmaFluidEntropyFluxX γi γe) (plasmaFluidEntropyVar γi γe) fECX)
    (hECY : IsEntropyConservativeFlux (admissiblePlasmaConsSet γi γe) (plasmaFluxY γi γe χ κ)
      (plasmaFluidEntropyFluxY γi γe) (plasmaFluidEntropyVar γi γe) fECY)
    (hU : ∀ i j p q, U t i j p q ∈ admissiblePlasmaConsSet γi γe)
    (hode : ∀ i j p q, HasDerivAt (fun τ ↦ U τ i j p q)
      (scheme2DPeriodicRHS M k (plasmaFluxX γi γe χ κ) (plasmaFluxY γi γe χ κ)
        fECX fECY fECX fECY (plasmaSource γi γe ri re χ) (U t) i j p q) t) :
    HasDerivAt
      (fun τ ↦ totalDiscreteEntropy2D M k (plasmaFluidEntropy γi γe) (U τ)) 0 t := by
  have hd := hasDerivAt_totalDiscreteEntropy2D_periodic_ec hNx hNy hk M hECX hECY hECX hECY
    (fun _ hu ↦ hasFDerivAt_plasmaFluidEntropy hγi hγe hu) hU hode
  simpa only [dotProduct_plasmaFluidEntropyVar_plasmaSource_eq_zero, mul_zero,
    Finset.sum_const_zero] using hd

/-- Doubly-periodic total plasma entropy balance (`plasmaEntropy`) for general entropy-conservative
2D fluxes. -/
theorem scheme2D_periodic_totalEntropy_balance {γi γe : ℝ}
    (hγi : γi ∈ Set.Ioc 1 2) (hγe : γe ∈ Set.Ioc 1 2) (ri re χ κ : ℝ)
    {Nx Ny k : ℕ} (hNx : 0 < Nx) (hNy : 0 < Ny) (hk : 1 ≤ k) (M : Mesh2D Nx Ny)
    {fECX fECY : (Fin 18 → ℝ) → (Fin 18 → ℝ) → Fin 18 → ℝ}
    {U : ℝ → Fin Nx → Fin Ny → Fin (k + 1) → Fin (k + 1) → Fin 18 → ℝ} {t : ℝ}
    (hECX : IsEntropyConservativeFlux (admissiblePlasmaConsSet γi γe) (plasmaFluxX γi γe χ κ)
      (plasmaEntropyFluxX γi γe χ κ) (plasmaEntropyVar γi γe) fECX)
    (hECY : IsEntropyConservativeFlux (admissiblePlasmaConsSet γi γe) (plasmaFluxY γi γe χ κ)
      (plasmaEntropyFluxY γi γe χ κ) (plasmaEntropyVar γi γe) fECY)
    (hU : ∀ i j p q, U t i j p q ∈ admissiblePlasmaConsSet γi γe)
    (hode : ∀ i j p q, HasDerivAt (fun τ ↦ U τ i j p q)
      (scheme2DPeriodicRHS M k (plasmaFluxX γi γe χ κ) (plasmaFluxY γi γe χ κ)
        fECX fECY fECX fECY (plasmaSource γi γe ri re χ) (U t) i j p q) t) :
    HasDerivAt (fun τ ↦ totalDiscreteEntropy2D M k (plasmaEntropy γi γe) (U τ))
      (∑ i : Fin Nx, ∑ j : Fin Ny, ∑ q : Fin (k + 1), ∑ p : Fin (k + 1),
        gllCellWeights (M.cellStepX i) k p * gllCellWeights (M.cellStepY j) k q *
          (plasmaEntropyVar γi γe (U t i j p q) ⬝ᵥ plasmaSource γi γe ri re χ (U t i j p q))) t :=
  hasDerivAt_totalDiscreteEntropy2D_periodic_ec hNx hNy hk M hECX hECY hECX hECY
    (fun _ hu ↦ hasFDerivAt_plasmaEntropy hγi hγe hu) hU hode

/-- Doubly-periodic total plasma entropy conservation (`HasDerivAt ... 0`) for EC fluxes when
`ri = 0 ∧ re = 0` or the nodal entropy-source pairing vanishes. -/
theorem scheme2D_periodic_totalEntropy_conservation {γi γe ri re : ℝ}
    (hγi : γi ∈ Set.Ioc 1 2) (hγe : γe ∈ Set.Ioc 1 2) (χ κ : ℝ)
    {Nx Ny k : ℕ} (hNx : 0 < Nx) (hNy : 0 < Ny) (hk : 1 ≤ k) (M : Mesh2D Nx Ny)
    {fECX fECY : (Fin 18 → ℝ) → (Fin 18 → ℝ) → Fin 18 → ℝ}
    {U : ℝ → Fin Nx → Fin Ny → Fin (k + 1) → Fin (k + 1) → Fin 18 → ℝ} {t : ℝ}
    (hECX : IsEntropyConservativeFlux (admissiblePlasmaConsSet γi γe) (plasmaFluxX γi γe χ κ)
      (plasmaEntropyFluxX γi γe χ κ) (plasmaEntropyVar γi γe) fECX)
    (hECY : IsEntropyConservativeFlux (admissiblePlasmaConsSet γi γe) (plasmaFluxY γi γe χ κ)
      (plasmaEntropyFluxY γi γe χ κ) (plasmaEntropyVar γi γe) fECY)
    (hU : ∀ i j p q, U t i j p q ∈ admissiblePlasmaConsSet γi γe)
    (hsrc : (ri = 0 ∧ re = 0) ∨ ∀ i j p q,
      plasmaEntropyVar γi γe (U t i j p q) ⬝ᵥ plasmaSource γi γe ri re χ (U t i j p q) = 0)
    (hode : ∀ i j p q, HasDerivAt (fun τ ↦ U τ i j p q)
      (scheme2DPeriodicRHS M k (plasmaFluxX γi γe χ κ) (plasmaFluxY γi γe χ κ)
        fECX fECY fECX fECY (plasmaSource γi γe ri re χ) (U t) i j p q) t) :
    HasDerivAt (fun τ ↦ totalDiscreteEntropy2D M k (plasmaEntropy γi γe) (U τ)) 0 t := by
  have hd := scheme2D_periodic_totalEntropy_balance hγi hγe ri re χ κ hNx hNy hk M
    hECX hECY hU hode
  have hzero : ∑ i : Fin Nx, ∑ j : Fin Ny, ∑ q : Fin (k + 1), ∑ p : Fin (k + 1),
      gllCellWeights (M.cellStepX i) k p * gllCellWeights (M.cellStepY j) k q *
        (plasmaEntropyVar γi γe (U t i j p q) ⬝ᵥ plasmaSource γi γe ri re χ (U t i j p q)) = 0 := by
    rcases hsrc with ⟨rfl, rfl⟩ | hdot
    · simp [Internal.plasmaSource_zero_of_neutral]
    · simp [hdot]
  rwa [hzero] at hd

/-- Doubly-periodic fluid-entropy stability (`deriv ≤ 0`) for general EC interior fluxes
`fECX, fECY` and ES interface fluxes `fSurfX, fSurfY`. -/
theorem scheme2D_periodic_fluidEntropy_stable {γi γe : ℝ}
    (hγi : γi ∈ Set.Ioc 1 2) (hγe : γe ∈ Set.Ioc 1 2) (ri re χ κ : ℝ)
    {Nx Ny k : ℕ} (hNx : 0 < Nx) (hNy : 0 < Ny) (hk : 1 ≤ k) (M : Mesh2D Nx Ny)
    {fECX fECY fSurfX fSurfY : (Fin 18 → ℝ) → (Fin 18 → ℝ) → Fin 18 → ℝ}
    {U : ℝ → Fin Nx → Fin Ny → Fin (k + 1) → Fin (k + 1) → Fin 18 → ℝ} {t : ℝ}
    (hECX : IsEntropyConservativeFlux (admissiblePlasmaConsSet γi γe) (plasmaFluxX γi γe χ κ)
      (plasmaFluidEntropyFluxX γi γe) (plasmaFluidEntropyVar γi γe) fECX)
    (hECY : IsEntropyConservativeFlux (admissiblePlasmaConsSet γi γe) (plasmaFluxY γi γe χ κ)
      (plasmaFluidEntropyFluxY γi γe) (plasmaFluidEntropyVar γi γe) fECY)
    (hSurfESX : IsEntropyStableFlux (admissiblePlasmaConsSet γi γe) (plasmaFluxX γi γe χ κ)
      (plasmaFluidEntropyFluxX γi γe) (plasmaFluidEntropyVar γi γe) fSurfX)
    (hSurfESY : IsEntropyStableFlux (admissiblePlasmaConsSet γi γe) (plasmaFluxY γi γe χ κ)
      (plasmaFluidEntropyFluxY γi γe) (plasmaFluidEntropyVar γi γe) fSurfY)
    (hU : ∀ i j p q, U t i j p q ∈ admissiblePlasmaConsSet γi γe)
    (hode : ∀ i j p q, HasDerivAt (fun τ ↦ U τ i j p q)
      (scheme2DPeriodicRHS M k (plasmaFluxX γi γe χ κ) (plasmaFluxY γi γe χ κ)
        fECX fECY fSurfX fSurfY (plasmaSource γi γe ri re χ) (U t) i j p q) t) :
    deriv (fun τ ↦ totalDiscreteEntropy2D M k (plasmaFluidEntropy γi γe) (U τ)) t ≤ 0 := by
  have hle := deriv_totalDiscreteEntropy2D_periodic_es_le hNx hNy hk M hECX hECY hSurfESX hSurfESY
    (fun _ hu ↦ hasFDerivAt_plasmaFluidEntropy hγi hγe hu) hU hode
  simpa only [dotProduct_plasmaFluidEntropyVar_plasmaSource_eq_zero, mul_zero,
    Finset.sum_const_zero] using hle

/-- Compact-support / homogeneous-boundary fluid-entropy stability (`deriv ≤ 0`) in 2D when all
four outer boundaries share a common ambient state `uBdy` with physical boundary fluxes. -/
theorem scheme2D_compactSupport_fluidEntropy_stable {γi γe : ℝ}
    (hγi : γi ∈ Set.Ioc 1 2) (hγe : γe ∈ Set.Ioc 1 2) (ri re χ κ : ℝ)
    {Nx Ny k : ℕ} (hNx : 0 < Nx) (hNy : 0 < Ny) (hk : 1 ≤ k) (M : Mesh2D Nx Ny)
    {fECX fECY fSurfX fSurfY : (Fin 18 → ℝ) → (Fin 18 → ℝ) → Fin 18 → ℝ}
    {uBdy : Fin 18 → ℝ}
    {U : ℝ → Fin Nx → Fin Ny → Fin (k + 1) → Fin (k + 1) → Fin 18 → ℝ} {t : ℝ}
    (hECX : IsEntropyConservativeFlux (admissiblePlasmaConsSet γi γe) (plasmaFluxX γi γe χ κ)
      (plasmaFluidEntropyFluxX γi γe) (plasmaFluidEntropyVar γi γe) fECX)
    (hECY : IsEntropyConservativeFlux (admissiblePlasmaConsSet γi γe) (plasmaFluxY γi γe χ κ)
      (plasmaFluidEntropyFluxY γi γe) (plasmaFluidEntropyVar γi γe) fECY)
    (hSurfESX : IsEntropyStableFlux (admissiblePlasmaConsSet γi γe) (plasmaFluxX γi γe χ κ)
      (plasmaFluidEntropyFluxX γi γe) (plasmaFluidEntropyVar γi γe) fSurfX)
    (hSurfESY : IsEntropyStableFlux (admissiblePlasmaConsSet γi γe) (plasmaFluxY γi γe χ κ)
      (plasmaFluidEntropyFluxY γi γe) (plasmaFluidEntropyVar γi γe) fSurfY)
    (hU : ∀ i j p q, U t i j p q ∈ admissiblePlasmaConsSet γi γe)
    (huXL : ∀ j q, U t ⟨0, hNx⟩ j 0 q = uBdy)
    (huXR : ∀ j q, U t ⟨Nx - 1, by omega⟩ j (Fin.last k) q = uBdy)
    (huYB : ∀ i p, U t i ⟨0, hNy⟩ p 0 = uBdy)
    (huYT : ∀ i p, U t i ⟨Ny - 1, by omega⟩ p (Fin.last k) = uBdy)
    (hode : ∀ i j p q, HasDerivAt (fun τ ↦ U τ i j p q)
      (scheme2DCoupledRHS M k (plasmaFluxX γi γe χ κ) (plasmaFluxY γi γe χ κ)
        fECX fECY fSurfX fSurfY (plasmaSource γi γe ri re χ)
        (fun _ _ ↦ plasmaFluxX γi γe χ κ uBdy) (fun _ _ ↦ plasmaFluxX γi γe χ κ uBdy)
        (fun _ _ ↦ plasmaFluxY γi γe χ κ uBdy) (fun _ _ ↦ plasmaFluxY γi γe χ κ uBdy)
        (U t) i j p q) t) :
    deriv (fun τ ↦ totalDiscreteEntropy2D M k (plasmaFluidEntropy γi γe) (U τ)) t ≤ 0 := by
  rw [(Internal.hasDerivAt_totalDiscreteEntropy2D_coupled hNx hNy hk M hECX hECY
    (fun _ hu ↦ hasFDerivAt_plasmaFluidEntropy hγi hγe hu) hU hode).deriv]
  have hwx (i : Fin Nx) (p : Fin (k + 1)) : 0 ≤ gllCellWeights (M.cellStepX i) k p := by
    rw [gllCellWeights_apply]
    exact mul_nonneg (div_pos (M.cellStepX_pos i) two_pos).le
      (DiscontinuousGalerkin.gllRefWeights_pos hk p).le
  have hwy (j : Fin Ny) (q : Fin (k + 1)) : 0 ≤ gllCellWeights (M.cellStepY j) k q := by
    rw [gllCellWeights_apply]
    exact mul_nonneg (div_pos (M.cellStepY_pos j) two_pos).le
      (DiscontinuousGalerkin.gllRefWeights_pos hk q).le
  have hx_le : (∑ j : Fin Ny, ∑ q : Fin (k + 1), gllCellWeights (M.cellStepY j) k q *
      ((fluxPotential (plasmaFluxX γi γe χ κ) (plasmaFluidEntropyFluxX γi γe)
            (plasmaFluidEntropyVar γi γe) (U t ⟨Nx - 1, by omega⟩ j (Fin.last k) q) -
          plasmaFluidEntropyVar γi γe (U t ⟨Nx - 1, by omega⟩ j (Fin.last k) q) ⬝ᵥ
            plasmaFluxX γi γe χ κ uBdy) -
        (fluxPotential (plasmaFluxX γi γe χ κ) (plasmaFluidEntropyFluxX γi γe)
            (plasmaFluidEntropyVar γi γe) (U t ⟨0, hNx⟩ j 0 q) -
          plasmaFluidEntropyVar γi γe (U t ⟨0, hNx⟩ j 0 q) ⬝ᵥ
            plasmaFluxX γi γe χ κ uBdy) +
        ∑ r : Fin (Nx - 1), interfaceEntropyProd (plasmaFluxX γi γe χ κ)
          (plasmaFluidEntropyFluxX γi γe) (plasmaFluidEntropyVar γi γe) fSurfX
          (U t ⟨r.1, by omega⟩ j (Fin.last k) q) (U t ⟨r.1 + 1, by omega⟩ j 0 q))) ≤ 0 :=
    Finset.sum_nonpos fun j _ ↦ Finset.sum_nonpos fun q _ ↦ mul_nonpos_of_nonneg_of_nonpos
      (hwy j q) (by
        rw [huXR j q, huXL j q, sub_self, zero_add]
        exact Finset.sum_nonpos fun r _ ↦
          interfaceEntropyProd_nonpos_of_isEntropyStable hSurfESX (hU _ _ _ _) (hU _ _ _ _))
  have hy_le : (∑ i : Fin Nx, ∑ p : Fin (k + 1), gllCellWeights (M.cellStepX i) k p *
      ((fluxPotential (plasmaFluxY γi γe χ κ) (plasmaFluidEntropyFluxY γi γe)
            (plasmaFluidEntropyVar γi γe) (U t i ⟨Ny - 1, by omega⟩ p (Fin.last k)) -
          plasmaFluidEntropyVar γi γe (U t i ⟨Ny - 1, by omega⟩ p (Fin.last k)) ⬝ᵥ
            plasmaFluxY γi γe χ κ uBdy) -
        (fluxPotential (plasmaFluxY γi γe χ κ) (plasmaFluidEntropyFluxY γi γe)
            (plasmaFluidEntropyVar γi γe) (U t i ⟨0, hNy⟩ p 0) -
          plasmaFluidEntropyVar γi γe (U t i ⟨0, hNy⟩ p 0) ⬝ᵥ
            plasmaFluxY γi γe χ κ uBdy) +
        ∑ s : Fin (Ny - 1), interfaceEntropyProd (plasmaFluxY γi γe χ κ)
          (plasmaFluidEntropyFluxY γi γe) (plasmaFluidEntropyVar γi γe) fSurfY
          (U t i ⟨s.1, by omega⟩ p (Fin.last k)) (U t i ⟨s.1 + 1, by omega⟩ p 0))) ≤ 0 :=
    Finset.sum_nonpos fun i _ ↦ Finset.sum_nonpos fun p _ ↦ mul_nonpos_of_nonneg_of_nonpos
      (hwx i p) (by
        rw [huYT i p, huYB i p, sub_self, zero_add]
        exact Finset.sum_nonpos fun s _ ↦
          interfaceEntropyProd_nonpos_of_isEntropyStable hSurfESY (hU _ _ _ _) (hU _ _ _ _))
  have hsrc : ∑ i : Fin Nx, ∑ j : Fin Ny, ∑ q : Fin (k + 1), ∑ p : Fin (k + 1),
      gllCellWeights (M.cellStepX i) k p * gllCellWeights (M.cellStepY j) k q *
        (plasmaFluidEntropyVar γi γe (U t i j p q) ⬝ᵥ
          plasmaSource γi γe ri re χ (U t i j p q)) = 0 := by
    simp [dotProduct_plasmaFluidEntropyVar_plasmaSource_eq_zero]
  linarith

/-- Doubly-periodic total-entropy dissipation bound for general EC interior fluxes `fECX, fECY`
and ES interface fluxes `fSurfX, fSurfY`. -/
theorem scheme2D_periodic_totalEntropy_es_balance {γi γe : ℝ}
    (hγi : γi ∈ Set.Ioc 1 2) (hγe : γe ∈ Set.Ioc 1 2) (ri re χ κ : ℝ)
    {Nx Ny k : ℕ} (hNx : 0 < Nx) (hNy : 0 < Ny) (hk : 1 ≤ k) (M : Mesh2D Nx Ny)
    {fECX fECY fSurfX fSurfY : (Fin 18 → ℝ) → (Fin 18 → ℝ) → Fin 18 → ℝ}
    {U : ℝ → Fin Nx → Fin Ny → Fin (k + 1) → Fin (k + 1) → Fin 18 → ℝ} {t : ℝ}
    (hECX : IsEntropyConservativeFlux (admissiblePlasmaConsSet γi γe) (plasmaFluxX γi γe χ κ)
      (plasmaEntropyFluxX γi γe χ κ) (plasmaEntropyVar γi γe) fECX)
    (hECY : IsEntropyConservativeFlux (admissiblePlasmaConsSet γi γe) (plasmaFluxY γi γe χ κ)
      (plasmaEntropyFluxY γi γe χ κ) (plasmaEntropyVar γi γe) fECY)
    (hSurfESX : IsEntropyStableFlux (admissiblePlasmaConsSet γi γe) (plasmaFluxX γi γe χ κ)
      (plasmaEntropyFluxX γi γe χ κ) (plasmaEntropyVar γi γe) fSurfX)
    (hSurfESY : IsEntropyStableFlux (admissiblePlasmaConsSet γi γe) (plasmaFluxY γi γe χ κ)
      (plasmaEntropyFluxY γi γe χ κ) (plasmaEntropyVar γi γe) fSurfY)
    (hU : ∀ i j p q, U t i j p q ∈ admissiblePlasmaConsSet γi γe)
    (hode : ∀ i j p q, HasDerivAt (fun τ ↦ U τ i j p q)
      (scheme2DPeriodicRHS M k (plasmaFluxX γi γe χ κ) (plasmaFluxY γi γe χ κ)
        fECX fECY fSurfX fSurfY (plasmaSource γi γe ri re χ) (U t) i j p q) t) :
    deriv (fun τ ↦ totalDiscreteEntropy2D M k (plasmaEntropy γi γe) (U τ)) t ≤
      ∑ i : Fin Nx, ∑ j : Fin Ny, ∑ q : Fin (k + 1), ∑ p : Fin (k + 1),
        gllCellWeights (M.cellStepX i) k p * gllCellWeights (M.cellStepY j) k q *
          (plasmaEntropyVar γi γe (U t i j p q) ⬝ᵥ plasmaSource γi γe ri re χ (U t i j p q)) :=
  deriv_totalDiscreteEntropy2D_periodic_es_le hNx hNy hk M hECX hECY hSurfESX hSurfESY
    (fun _ hu ↦ hasFDerivAt_plasmaEntropy hγi hγe hu) hU hode

/-- Doubly-periodic total-entropy stability (`deriv ≤ 0`) for general EC interior fluxes and ES
interface fluxes when `ri = 0` and `re = 0`. -/
theorem scheme2D_periodic_totalEntropy_stable_neutral {γi γe ri re : ℝ}
    (hγi : γi ∈ Set.Ioc 1 2) (hγe : γe ∈ Set.Ioc 1 2) (hri : ri = 0) (hre : re = 0) (χ κ : ℝ)
    {Nx Ny k : ℕ} (hNx : 0 < Nx) (hNy : 0 < Ny) (hk : 1 ≤ k) (M : Mesh2D Nx Ny)
    {fECX fECY fSurfX fSurfY : (Fin 18 → ℝ) → (Fin 18 → ℝ) → Fin 18 → ℝ}
    {U : ℝ → Fin Nx → Fin Ny → Fin (k + 1) → Fin (k + 1) → Fin 18 → ℝ} {t : ℝ}
    (hECX : IsEntropyConservativeFlux (admissiblePlasmaConsSet γi γe) (plasmaFluxX γi γe χ κ)
      (plasmaEntropyFluxX γi γe χ κ) (plasmaEntropyVar γi γe) fECX)
    (hECY : IsEntropyConservativeFlux (admissiblePlasmaConsSet γi γe) (plasmaFluxY γi γe χ κ)
      (plasmaEntropyFluxY γi γe χ κ) (plasmaEntropyVar γi γe) fECY)
    (hSurfESX : IsEntropyStableFlux (admissiblePlasmaConsSet γi γe) (plasmaFluxX γi γe χ κ)
      (plasmaEntropyFluxX γi γe χ κ) (plasmaEntropyVar γi γe) fSurfX)
    (hSurfESY : IsEntropyStableFlux (admissiblePlasmaConsSet γi γe) (plasmaFluxY γi γe χ κ)
      (plasmaEntropyFluxY γi γe χ κ) (plasmaEntropyVar γi γe) fSurfY)
    (hU : ∀ i j p q, U t i j p q ∈ admissiblePlasmaConsSet γi γe)
    (hode : ∀ i j p q, HasDerivAt (fun τ ↦ U τ i j p q)
      (scheme2DPeriodicRHS M k (plasmaFluxX γi γe χ κ) (plasmaFluxY γi γe χ κ)
        fECX fECY fSurfX fSurfY (plasmaSource γi γe ri re χ) (U t) i j p q) t) :
    deriv (fun τ ↦ totalDiscreteEntropy2D M k (plasmaEntropy γi γe) (U τ)) t ≤ 0 := by
  subst hri; subst hre
  simpa only [Internal.plasmaSource_zero_of_neutral, dotProduct_zero, mul_zero,
    Finset.sum_const_zero] using
    scheme2D_periodic_totalEntropy_es_balance hγi hγe 0 0 χ κ hNx hNy hk M
      hECX hECY hSurfESX hSurfESY hU hode

/-- **Theorem 5** (part 1, fluid entropy): unconditional doubly-periodic fluid-entropy stability
(`deriv ≤ 0`) of `\eqref{scheme_2D}` with `plasmaECFluxX/Y` interior fluxes and LLF interface
fluxes `plasmaLLFECFluxX/Y` (`αx, αy ≥ 0`). -/
theorem thm5_plasmaLLF_fluidEntropy_stable_2D {γi γe : ℝ}
    (hγi : γi ∈ Set.Ioc 1 2) (hγe : γe ∈ Set.Ioc 1 2) (ri re χ κ : ℝ)
    {Nx Ny k : ℕ} (hNx : 0 < Nx) (hNy : 0 < Ny) (hk : 1 ≤ k) (M : Mesh2D Nx Ny)
    {αx αy : (Fin 18 → ℝ) → (Fin 18 → ℝ) → ℝ}
    (hαx : ∀ UL ∈ admissiblePlasmaConsSet γi γe, ∀ UR ∈ admissiblePlasmaConsSet γi γe,
      0 ≤ αx UL UR)
    (hαy : ∀ UL ∈ admissiblePlasmaConsSet γi γe, ∀ UR ∈ admissiblePlasmaConsSet γi γe,
      0 ≤ αy UL UR)
    {U : ℝ → Fin Nx → Fin Ny → Fin (k + 1) → Fin (k + 1) → Fin 18 → ℝ} {t : ℝ}
    (hU : ∀ i j p q, U t i j p q ∈ admissiblePlasmaConsSet γi γe)
    (hode : ∀ i j p q, HasDerivAt (fun τ ↦ U τ i j p q)
      (scheme2DPeriodicRHS M k (plasmaFluxX γi γe χ κ) (plasmaFluxY γi γe χ κ)
        (plasmaECFluxX γi γe χ κ) (plasmaECFluxY γi γe χ κ)
        (plasmaLLFECFluxX γi γe χ κ αx) (plasmaLLFECFluxY γi γe χ κ αy)
        (plasmaSource γi γe ri re χ) (U t) i j p q) t) :
    deriv (fun τ ↦ totalDiscreteEntropy2D M k (plasmaFluidEntropy γi γe) (U τ)) t ≤ 0 :=
  scheme2D_periodic_fluidEntropy_stable hγi hγe ri re χ κ hNx hNy hk M
    (isEntropyConservativeFlux_plasmaECFluxX_fluidOnly hγi hγe χ κ)
    (isEntropyConservativeFlux_plasmaECFluxY_fluidOnly hγi hγe χ κ)
    (isEntropyStableFlux_plasmaLLFECFluxX_fluidOnly hγi hγe χ κ hαx)
    (isEntropyStableFlux_plasmaLLFECFluxY_fluidOnly hγi hγe χ κ hαy) hU hode

/-- **Theorem 5** (compact-support / homogeneous-boundary fluid entropy): unconditional
fluid-entropy stability (`deriv ≤ 0`) of `\eqref{scheme_2D}` with `plasmaECFluxX/Y` and
`plasmaLLFECFluxX/Y` under homogeneous far-field boundary state `uBdy`. -/
theorem thm5_compactSupport_plasmaLLF_fluidEntropy_stable_2D {γi γe : ℝ}
    (hγi : γi ∈ Set.Ioc 1 2) (hγe : γe ∈ Set.Ioc 1 2) (ri re χ κ : ℝ)
    {Nx Ny k : ℕ} (hNx : 0 < Nx) (hNy : 0 < Ny) (hk : 1 ≤ k) (M : Mesh2D Nx Ny)
    {αx αy : (Fin 18 → ℝ) → (Fin 18 → ℝ) → ℝ}
    (hαx : ∀ UL ∈ admissiblePlasmaConsSet γi γe, ∀ UR ∈ admissiblePlasmaConsSet γi γe,
      0 ≤ αx UL UR)
    (hαy : ∀ UL ∈ admissiblePlasmaConsSet γi γe, ∀ UR ∈ admissiblePlasmaConsSet γi γe,
      0 ≤ αy UL UR)
    {uBdy : Fin 18 → ℝ}
    {U : ℝ → Fin Nx → Fin Ny → Fin (k + 1) → Fin (k + 1) → Fin 18 → ℝ} {t : ℝ}
    (hU : ∀ i j p q, U t i j p q ∈ admissiblePlasmaConsSet γi γe)
    (huXL : ∀ j q, U t ⟨0, hNx⟩ j 0 q = uBdy)
    (huXR : ∀ j q, U t ⟨Nx - 1, by omega⟩ j (Fin.last k) q = uBdy)
    (huYB : ∀ i p, U t i ⟨0, hNy⟩ p 0 = uBdy)
    (huYT : ∀ i p, U t i ⟨Ny - 1, by omega⟩ p (Fin.last k) = uBdy)
    (hode : ∀ i j p q, HasDerivAt (fun τ ↦ U τ i j p q)
      (scheme2DCoupledRHS M k (plasmaFluxX γi γe χ κ) (plasmaFluxY γi γe χ κ)
        (plasmaECFluxX γi γe χ κ) (plasmaECFluxY γi γe χ κ)
        (plasmaLLFECFluxX γi γe χ κ αx) (plasmaLLFECFluxY γi γe χ κ αy)
        (plasmaSource γi γe ri re χ)
        (fun _ _ ↦ plasmaFluxX γi γe χ κ uBdy) (fun _ _ ↦ plasmaFluxX γi γe χ κ uBdy)
        (fun _ _ ↦ plasmaFluxY γi γe χ κ uBdy) (fun _ _ ↦ plasmaFluxY γi γe χ κ uBdy)
        (U t) i j p q) t) :
    deriv (fun τ ↦ totalDiscreteEntropy2D M k (plasmaFluidEntropy γi γe) (U τ)) t ≤ 0 :=
  scheme2D_compactSupport_fluidEntropy_stable hγi hγe ri re χ κ hNx hNy hk M
    (isEntropyConservativeFlux_plasmaECFluxX_fluidOnly hγi hγe χ κ)
    (isEntropyConservativeFlux_plasmaECFluxY_fluidOnly hγi hγe χ κ)
    (isEntropyStableFlux_plasmaLLFECFluxX_fluidOnly hγi hγe χ κ hαx)
    (isEntropyStableFlux_plasmaLLFECFluxY_fluidOnly hγi hγe χ κ hαy)
    hU huXL huXR huYB huYT hode

/-- **Theorem 5** (part 2, total-entropy source balance): doubly-periodic total plasma entropy
dissipation bound for `\eqref{scheme_2D}` with `plasmaECFluxX/Y` and `plasmaLLFECFluxX/Y`. -/
theorem thm5_plasmaLLF_totalEntropy_balance_2D {γi γe : ℝ}
    (hγi : γi ∈ Set.Ioc 1 2) (hγe : γe ∈ Set.Ioc 1 2) (ri re χ κ : ℝ)
    {Nx Ny k : ℕ} (hNx : 0 < Nx) (hNy : 0 < Ny) (hk : 1 ≤ k) (M : Mesh2D Nx Ny)
    {αx αy : (Fin 18 → ℝ) → (Fin 18 → ℝ) → ℝ}
    (hαx : ∀ UL ∈ admissiblePlasmaConsSet γi γe, ∀ UR ∈ admissiblePlasmaConsSet γi γe,
      0 ≤ αx UL UR)
    (hαy : ∀ UL ∈ admissiblePlasmaConsSet γi γe, ∀ UR ∈ admissiblePlasmaConsSet γi γe,
      0 ≤ αy UL UR)
    {U : ℝ → Fin Nx → Fin Ny → Fin (k + 1) → Fin (k + 1) → Fin 18 → ℝ} {t : ℝ}
    (hU : ∀ i j p q, U t i j p q ∈ admissiblePlasmaConsSet γi γe)
    (hode : ∀ i j p q, HasDerivAt (fun τ ↦ U τ i j p q)
      (scheme2DPeriodicRHS M k (plasmaFluxX γi γe χ κ) (plasmaFluxY γi γe χ κ)
        (plasmaECFluxX γi γe χ κ) (plasmaECFluxY γi γe χ κ)
        (plasmaLLFECFluxX γi γe χ κ αx) (plasmaLLFECFluxY γi γe χ κ αy)
        (plasmaSource γi γe ri re χ) (U t) i j p q) t) :
    deriv (fun τ ↦ totalDiscreteEntropy2D M k (plasmaEntropy γi γe) (U τ)) t ≤
      ∑ i : Fin Nx, ∑ j : Fin Ny, ∑ q : Fin (k + 1), ∑ p : Fin (k + 1),
        gllCellWeights (M.cellStepX i) k p * gllCellWeights (M.cellStepY j) k q *
          (plasmaEntropyVar γi γe (U t i j p q) ⬝ᵥ plasmaSource γi γe ri re χ (U t i j p q)) :=
  scheme2D_periodic_totalEntropy_es_balance hγi hγe ri re χ κ hNx hNy hk M
    (isEntropyConservativeFlux_plasmaECFluxX hγi hγe χ κ)
    (isEntropyConservativeFlux_plasmaECFluxY hγi hγe χ κ)
    (isEntropyStableFlux_plasmaLLFECFluxX hγi hγe χ κ hαx)
    (isEntropyStableFlux_plasmaLLFECFluxY hγi hγe χ κ hαy) hU hode

/-- **Theorem 5** (neutral species total-entropy decay): doubly-periodic total-entropy stability
(`deriv ≤ 0`) for `\eqref{scheme_2D}` with `plasmaECFluxX/Y` and `plasmaLLFECFluxX/Y` when
`ri = 0` and `re = 0`. -/
theorem thm5_plasmaLLF_totalEntropy_stable_neutral_2D {γi γe ri re : ℝ}
    (hγi : γi ∈ Set.Ioc 1 2) (hγe : γe ∈ Set.Ioc 1 2) (hri : ri = 0) (hre : re = 0) (χ κ : ℝ)
    {Nx Ny k : ℕ} (hNx : 0 < Nx) (hNy : 0 < Ny) (hk : 1 ≤ k) (M : Mesh2D Nx Ny)
    {αx αy : (Fin 18 → ℝ) → (Fin 18 → ℝ) → ℝ}
    (hαx : ∀ UL ∈ admissiblePlasmaConsSet γi γe, ∀ UR ∈ admissiblePlasmaConsSet γi γe,
      0 ≤ αx UL UR)
    (hαy : ∀ UL ∈ admissiblePlasmaConsSet γi γe, ∀ UR ∈ admissiblePlasmaConsSet γi γe,
      0 ≤ αy UL UR)
    {U : ℝ → Fin Nx → Fin Ny → Fin (k + 1) → Fin (k + 1) → Fin 18 → ℝ} {t : ℝ}
    (hU : ∀ i j p q, U t i j p q ∈ admissiblePlasmaConsSet γi γe)
    (hode : ∀ i j p q, HasDerivAt (fun τ ↦ U τ i j p q)
      (scheme2DPeriodicRHS M k (plasmaFluxX γi γe χ κ) (plasmaFluxY γi γe χ κ)
        (plasmaECFluxX γi γe χ κ) (plasmaECFluxY γi γe χ κ)
        (plasmaLLFECFluxX γi γe χ κ αx) (plasmaLLFECFluxY γi γe χ κ αy)
        (plasmaSource γi γe ri re χ) (U t) i j p q) t) :
    deriv (fun τ ↦ totalDiscreteEntropy2D M k (plasmaEntropy γi γe) (U τ)) t ≤ 0 :=
  scheme2D_periodic_totalEntropy_stable_neutral hγi hγe hri hre χ κ hNx hNy hk M
    (isEntropyConservativeFlux_plasmaECFluxX hγi hγe χ κ)
    (isEntropyConservativeFlux_plasmaECFluxY hγi hγe χ κ)
    (isEntropyStableFlux_plasmaLLFECFluxX hγi hγe χ κ hαx)
    (isEntropyStableFlux_plasmaLLFECFluxY hγi hγe χ κ hαy) hU hode

/-- **Theorem 5** instantiated directly with the physical maximum characteristic wave speeds
`interfaceWaveSpeedX γi γe χ κ` and `interfaceWaveSpeedY γi γe χ κ`: unconditional fluid-entropy
decay (`≤ 0`) and source-bounded total-entropy decay. -/
theorem thm5_interfaceWaveSpeed_entropy_stable_2D {γi γe : ℝ}
    (hγi : γi ∈ Set.Ioc 1 2) (hγe : γe ∈ Set.Ioc 1 2) (ri re χ κ : ℝ)
    {Nx Ny k : ℕ} (hNx : 0 < Nx) (hNy : 0 < Ny) (hk : 1 ≤ k) (M : Mesh2D Nx Ny)
    {U : ℝ → Fin Nx → Fin Ny → Fin (k + 1) → Fin (k + 1) → Fin 18 → ℝ} {t : ℝ}
    (hU : ∀ i j p q, U t i j p q ∈ admissiblePlasmaConsSet γi γe)
    (hode : ∀ i j p q, HasDerivAt (fun τ ↦ U τ i j p q)
      (scheme2DPeriodicRHS M k (plasmaFluxX γi γe χ κ) (plasmaFluxY γi γe χ κ)
        (plasmaECFluxX γi γe χ κ) (plasmaECFluxY γi γe χ κ)
        (plasmaLLFECFluxX γi γe χ κ (interfaceWaveSpeedX γi γe χ κ))
        (plasmaLLFECFluxY γi γe χ κ (interfaceWaveSpeedY γi γe χ κ))
        (plasmaSource γi γe ri re χ) (U t) i j p q) t) :
    deriv (fun τ ↦ totalDiscreteEntropy2D M k (plasmaFluidEntropy γi γe) (U τ)) t ≤ 0 ∧
      deriv (fun τ ↦ totalDiscreteEntropy2D M k (plasmaEntropy γi γe) (U τ)) t ≤
        ∑ i : Fin Nx, ∑ j : Fin Ny, ∑ q : Fin (k + 1), ∑ p : Fin (k + 1),
          gllCellWeights (M.cellStepX i) k p * gllCellWeights (M.cellStepY j) k q *
            (plasmaEntropyVar γi γe (U t i j p q) ⬝ᵥ plasmaSource γi γe ri re χ (U t i j p q)) :=
  ⟨thm5_plasmaLLF_fluidEntropy_stable_2D hγi hγe ri re χ κ hNx hNy hk M
      (fun UL _ UR _ ↦ interfaceWaveSpeedX_nonneg γi γe χ κ UL UR)
      (fun UL _ UR _ ↦ interfaceWaveSpeedY_nonneg γi γe χ κ UL UR) hU hode,
    thm5_plasmaLLF_totalEntropy_balance_2D hγi hγe ri re χ κ hNx hNy hk M
      (fun UL _ UR _ ↦ interfaceWaveSpeedX_nonneg γi γe χ κ UL UR)
      (fun UL _ UR _ ↦ interfaceWaveSpeedY_nonneg γi γe χ κ UL UR) hU hode⟩

/-- Matrix-dissipation corollary of Theorem 5: doubly-periodic total-entropy dissipation bound for
`plasmaMatrixESFluxX` and `plasmaMatrixESFluxY` with positive semidefinite `Λx, Λy`. -/
theorem thm5_plasmaMatrixES_totalEntropy_balance_2D {γi γe : ℝ}
    (hγi : γi ∈ Set.Ioc 1 2) (hγe : γe ∈ Set.Ioc 1 2) (ri re χ κ : ℝ)
    {Nx Ny k : ℕ} (hNx : 0 < Nx) (hNy : 0 < Ny) (hk : 1 ≤ k) (M : Mesh2D Nx Ny)
    {Λx Λy : (Fin 18 → ℝ) → (Fin 18 → ℝ) → Matrix (Fin 18) (Fin 18) ℝ}
    (hΛx : ∀ UL ∈ admissiblePlasmaConsSet γi γe, ∀ UR ∈ admissiblePlasmaConsSet γi γe,
      (Λx UL UR).PosSemidef)
    (hΛy : ∀ UL ∈ admissiblePlasmaConsSet γi γe, ∀ UR ∈ admissiblePlasmaConsSet γi γe,
      (Λy UL UR).PosSemidef)
    {U : ℝ → Fin Nx → Fin Ny → Fin (k + 1) → Fin (k + 1) → Fin 18 → ℝ} {t : ℝ}
    (hU : ∀ i j p q, U t i j p q ∈ admissiblePlasmaConsSet γi γe)
    (hode : ∀ i j p q, HasDerivAt (fun τ ↦ U τ i j p q)
      (scheme2DPeriodicRHS M k (plasmaFluxX γi γe χ κ) (plasmaFluxY γi γe χ κ)
        (plasmaECFluxX γi γe χ κ) (plasmaECFluxY γi γe χ κ)
        (plasmaMatrixESFluxX γi γe χ κ Λx) (plasmaMatrixESFluxY γi γe χ κ Λy)
        (plasmaSource γi γe ri re χ) (U t) i j p q) t) :
    deriv (fun τ ↦ totalDiscreteEntropy2D M k (plasmaEntropy γi γe) (U τ)) t ≤
      ∑ i : Fin Nx, ∑ j : Fin Ny, ∑ q : Fin (k + 1), ∑ p : Fin (k + 1),
        gllCellWeights (M.cellStepX i) k p * gllCellWeights (M.cellStepY j) k q *
          (plasmaEntropyVar γi γe (U t i j p q) ⬝ᵥ plasmaSource γi γe ri re χ (U t i j p q)) :=
  scheme2D_periodic_totalEntropy_es_balance hγi hγe ri re χ κ hNx hNy hk M
    (isEntropyConservativeFlux_plasmaECFluxX hγi hγe χ κ)
    (isEntropyConservativeFlux_plasmaECFluxY hγi hγe χ κ)
    (isEntropyStableFlux_plasmaMatrixESFluxX hγi hγe χ κ hΛx)
    (isEntropyStableFlux_plasmaMatrixESFluxY hγi hγe χ κ hΛy) hU hode

end EntropyAndTheorem5

end Papers.arxiv_2310_09566
