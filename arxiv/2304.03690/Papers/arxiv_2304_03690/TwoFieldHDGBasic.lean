module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jau-Uei Chen, Shinhoo Kang, Tan Bui-Thanh,
   John N. Shadid, "Unified $hp$-HDG Frameworks for Friedrichs' PDE systems", arXiv:2304.03690,
   https://arxiv.org/abs/2304.03690v1, DOI: https://doi.org/10.1016/j.camwa.2023.12.009. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_03690.DiscreteSpaces

import TauCeti.Geometry.Euclidean.Volume.Measure

/-!
# Two-Field $hp$-HDG Formulation, Variational Equivalence, and Conservation

This module formalizes the two-field $hp$-HDG discrete formulation for abstract two-field
Friedrichs' PDE systems on split-sided mortar meshes:

1. **Two-field HDG numerical flux**: `twoFieldHDGFlux`, `twoFieldHDGFluxSigma`, and
   `twoFieldHDGFluxU`, with identification against `twoFieldReducedFlux`.
2. **Boundary condition equivalences**: reduction of `(A_n - M) *ᵥ (σ̂, û) = (A_n - M) *ᵥ g` to
   the two-field Dirichlet (`α = 1`, `ϱ = 1 / 2`, including `twoField_dirichlet_bc_top_eq_zero`)
   and Neumann/Robin (`α = -1`) equations.
3. **Global primal bilinear form and system equivalence**: `twoFieldPrimalSpace`,
   `twoFieldCellLocal1`, `twoFieldCellLocal2`, `twoFieldPrimalBilin`, `twoFieldPrimalRhs`,
   and `twoFieldPrimalBilin_iff_equations`.
4. **Local and global conservation**: `twoField_local_conservation_sigma`,
   `twoField_local_conservation_u`, and `twoField_global_conservation`, proved under standard
   Lean axioms.

## Source correspondence

Corresponds to `arXiv:2304.03690v1`, Section 3.3.2 (`eq:Fds_two_hdg_flux`--`eq:Fds_two_hp_hdg`,
`eq:Fds_two_hp_hdg_local1`, `eq:Fds_two_hp_hdg_local2`, `eq:Fds_two_hp_hdg_bc_Dir`,
`eq:Fds_two_hp_hdg_bc_Nmn_and_Rb`, and `lem:Fds_two_local_consrv`).

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory Module Set TauCeti
open scoped MatrixOrder Topology Matrix.Norms.Elementwise

namespace Papers.arxiv_2304_03690

open Matrix

/-! ### 1. Two-Field HDG Numerical Flux -/

section NumericalFlux

variable {mSigma mU : ℕ}

/-- Auxiliary `σ`-component `B *ᵥ uHat` of the two-field HDG numerical flux. -/
def twoFieldHDGFluxSigma (B : Matrix (Fin mSigma) (Fin mU) ℝ) (uHat : Fin mU → ℝ) :
    Fin mSigma → ℝ := B *ᵥ uHat

theorem twoFieldHDGFluxSigma_def (B : Matrix (Fin mSigma) (Fin mU) ℝ) (uHat : Fin mU → ℝ) :
    twoFieldHDGFluxSigma B uHat = B *ᵥ uHat := by rfl

@[simp] theorem twoFieldHDGFluxSigma_zero (B : Matrix (Fin mSigma) (Fin mU) ℝ) :
    twoFieldHDGFluxSigma B 0 = 0 := by simp [twoFieldHDGFluxSigma_def]

@[simp] theorem twoFieldHDGFluxSigma_add (B : Matrix (Fin mSigma) (Fin mU) ℝ)
    (uHat₁ uHat₂ : Fin mU → ℝ) :
    twoFieldHDGFluxSigma B (uHat₁ + uHat₂) =
      twoFieldHDGFluxSigma B uHat₁ + twoFieldHDGFluxSigma B uHat₂ := by
  simp [twoFieldHDGFluxSigma_def, Matrix.mulVec_add]

@[simp] theorem twoFieldHDGFluxSigma_smul (B : Matrix (Fin mSigma) (Fin mU) ℝ) (c : ℝ)
    (uHat : Fin mU → ℝ) :
    twoFieldHDGFluxSigma B (c • uHat) = c • twoFieldHDGFluxSigma B uHat := by
  simp [twoFieldHDGFluxSigma_def, Matrix.mulVec_smul]

/-- Primary `u`-component `Bᵀ *ᵥ σ + C *ᵥ u + T *ᵥ (u - uHat)` of the two-field HDG flux. -/
def twoFieldHDGFluxU (B : Matrix (Fin mSigma) (Fin mU) ℝ) (C T : Matrix (Fin mU) (Fin mU) ℝ)
    (σ : Fin mSigma → ℝ) (u uHat : Fin mU → ℝ) : Fin mU → ℝ :=
  Bᵀ *ᵥ σ + C *ᵥ u + T *ᵥ (u - uHat)

theorem twoFieldHDGFluxU_def (B : Matrix (Fin mSigma) (Fin mU) ℝ) (C T : Matrix (Fin mU) (Fin mU) ℝ)
    (σ : Fin mSigma → ℝ) (u uHat : Fin mU → ℝ) :
    twoFieldHDGFluxU B C T σ u uHat = Bᵀ *ᵥ σ + C *ᵥ u + T *ᵥ (u - uHat) := by rfl

@[simp] theorem twoFieldHDGFluxU_zero (B : Matrix (Fin mSigma) (Fin mU) ℝ)
    (C T : Matrix (Fin mU) (Fin mU) ℝ) : twoFieldHDGFluxU B C T 0 0 0 = 0 := by
  simp [twoFieldHDGFluxU_def]

@[simp] theorem twoFieldHDGFluxU_add (B : Matrix (Fin mSigma) (Fin mU) ℝ)
    (C T : Matrix (Fin mU) (Fin mU) ℝ) (σ₁ σ₂ : Fin mSigma → ℝ) (u₁ u₂ uHat₁ uHat₂ : Fin mU → ℝ) :
    twoFieldHDGFluxU B C T (σ₁ + σ₂) (u₁ + u₂) (uHat₁ + uHat₂) =
      twoFieldHDGFluxU B C T σ₁ u₁ uHat₁ + twoFieldHDGFluxU B C T σ₂ u₂ uHat₂ := by
  simp only [twoFieldHDGFluxU_def, Matrix.mulVec_add, add_sub_add_comm, Matrix.mulVec_sub]; abel

@[simp] theorem twoFieldHDGFluxU_smul (B : Matrix (Fin mSigma) (Fin mU) ℝ)
    (C T : Matrix (Fin mU) (Fin mU) ℝ) (c : ℝ) (σ : Fin mSigma → ℝ) (u uHat : Fin mU → ℝ) :
    twoFieldHDGFluxU B C T (c • σ) (c • u) (c • uHat) = c • twoFieldHDGFluxU B C T σ u uHat := by
  simp only [twoFieldHDGFluxU_def, ← smul_sub, Matrix.mulVec_smul, smul_add]

/-- Two-field upwind-based HDG numerical flux combining auxiliary and primary components. -/
def twoFieldHDGFlux (B : Matrix (Fin mSigma) (Fin mU) ℝ) (C T : Matrix (Fin mU) (Fin mU) ℝ)
    (σ : Fin mSigma → ℝ) (u uHat : Fin mU → ℝ) : Fin mSigma ⊕ Fin mU → ℝ :=
  Sum.elim (twoFieldHDGFluxSigma B uHat) (twoFieldHDGFluxU B C T σ u uHat)

theorem twoFieldHDGFlux_def (B : Matrix (Fin mSigma) (Fin mU) ℝ) (C T : Matrix (Fin mU) (Fin mU) ℝ)
    (σ : Fin mSigma → ℝ) (u uHat : Fin mU → ℝ) :
    twoFieldHDGFlux B C T σ u uHat =
      Sum.elim (B *ᵥ uHat) (Bᵀ *ᵥ σ + C *ᵥ u + T *ᵥ (u - uHat)) := by rfl

@[simp] theorem twoFieldHDGFlux_inl (B : Matrix (Fin mSigma) (Fin mU) ℝ)
    (C T : Matrix (Fin mU) (Fin mU) ℝ) (σ : Fin mSigma → ℝ) (u uHat : Fin mU → ℝ)
    (i : Fin mSigma) : twoFieldHDGFlux B C T σ u uHat (Sum.inl i) = (B *ᵥ uHat) i := by rfl

@[simp] theorem twoFieldHDGFlux_inr (B : Matrix (Fin mSigma) (Fin mU) ℝ)
    (C T : Matrix (Fin mU) (Fin mU) ℝ) (σ : Fin mSigma → ℝ) (u uHat : Fin mU → ℝ) (j : Fin mU) :
    twoFieldHDGFlux B C T σ u uHat (Sum.inr j) = (Bᵀ *ᵥ σ + C *ᵥ u + T *ᵥ (u - uHat)) j := by rfl

/-- `twoFieldHDGFlux` coincides with `twoFieldReducedFlux` from the reduced Godunov derivation. -/
theorem twoFieldHDGFlux_eq_twoFieldReducedFlux (B : Matrix (Fin mSigma) (Fin mU) ℝ)
    (C T : Matrix (Fin mU) (Fin mU) ℝ) (σ : Fin mSigma → ℝ) (u uHat : Fin mU → ℝ) :
    twoFieldHDGFlux B C T σ u uHat = twoFieldReducedFlux B C T σ u uHat := by
  rw [twoFieldHDGFlux_def, twoFieldReducedFlux_def]

end NumericalFlux

/-! ### 2. Boundary Condition Equivalences -/

section BoundaryConditions

variable {mSigma mU : ℕ}

/-- Action of the Dirichlet boundary operator `A_n - M` (`α = 1`, `Muu = 1 + C`). -/
theorem twoFieldDirichletBdryOp_mulVec (B : Matrix (Fin mSigma) (Fin mU) ℝ)
    (C : Matrix (Fin mU) (Fin mU) ℝ) (σ : Fin mSigma → ℝ) (u : Fin mU → ℝ) :
    (twoFieldNormalOp B C - twoFieldBdryOp 1 B (1 + C)) *ᵥ Sum.elim σ u =
      Sum.elim ((2 : ℝ) • (B *ᵥ u)) (-u) := by
  rw [Matrix.sub_mulVec, twoFieldNormalOp_mulVec, twoFieldBdryOp_mulVec]
  ext (i | j) <;> simp [two_smul, Matrix.add_mulVec, Matrix.one_mulVec]

/-- On Dirichlet boundaries (`α = 1`, `ϱ = 1 / 2`), `(A_n - M) *ᵥ (σ̂, û) = (A_n - M) *ᵥ (g_σ, g_D)`
is equivalent to `û = g_D`. -/
theorem twoField_dirichlet_bc_iff (B : Matrix (Fin mSigma) (Fin mU) ℝ)
    (C : Matrix (Fin mU) (Fin mU) ℝ) (σHat gσ : Fin mSigma → ℝ) (uHat gD : Fin mU → ℝ) :
    (twoFieldNormalOp B C - twoFieldBdryOp 1 B (1 + C)) *ᵥ Sum.elim σHat uHat =
        (twoFieldNormalOp B C - twoFieldBdryOp 1 B (1 + C)) *ᵥ Sum.elim gσ gD ↔
      uHat = gD := by
  rw [twoFieldDirichletBdryOp_mulVec, twoFieldDirichletBdryOp_mulVec]
  exact ⟨fun h ↦ funext fun j ↦ by simpa using congrFun h (Sum.inr j), fun h ↦ by subst h; rfl⟩

/-- Automated top-row consistency `2 • (B *ᵥ (uHat - gD)) = 0` from the Dirichlet equation. -/
theorem twoField_dirichlet_bc_top_eq_zero (B : Matrix (Fin mSigma) (Fin mU) ℝ)
    (C : Matrix (Fin mU) (Fin mU) ℝ) {σHat gσ : Fin mSigma → ℝ} {uHat gD : Fin mU → ℝ}
    (h : (twoFieldNormalOp B C - twoFieldBdryOp 1 B (1 + C)) *ᵥ Sum.elim σHat uHat =
      (twoFieldNormalOp B C - twoFieldBdryOp 1 B (1 + C)) *ᵥ Sum.elim gσ gD) :
    (2 : ℝ) • (B *ᵥ (uHat - gD)) = 0 := by
  rw [(twoField_dirichlet_bc_iff B C σHat gσ uHat gD).1 h, sub_self, Matrix.mulVec_zero, smul_zero]

/-- Mortar variational Dirichlet boundary equation tested against `wHat`. -/
theorem twoField_dirichlet_bc_mortar {d : ℕ} {Cell IntMortar BdryMortar : Type*}
    (M : MortarMesh d Cell IntMortar BdryMortar) (e : BdryMortar)
    {B : M.mortarGeom (Sum.inr e) → Matrix (Fin mSigma) (Fin mU) ℝ}
    {C : M.mortarGeom (Sum.inr e) → Matrix (Fin mU) (Fin mU) ℝ}
    {σHat gσ : M.mortarGeom (Sum.inr e) → Fin mSigma → ℝ}
    {uHat : M.TraceSpace (Sum.inr e) mU} {gD : EuclideanSpace ℝ (Fin d) → Fin mU → ℝ}
    (hbc : ∀ x : M.mortarGeom (Sum.inr e),
      (twoFieldNormalOp (B x) (C x) - twoFieldBdryOp 1 (B x) (1 + C x)) *ᵥ
          Sum.elim (σHat x) (uHat.1 x) =
        (twoFieldNormalOp (B x) (C x) - twoFieldBdryOp 1 (B x) (1 + C x)) *ᵥ
          Sum.elim (gσ x) (gD x.1))
    (wHat : M.TraceSpace (Sum.inr e) mU) :
    M.mortarL2Inner (Sum.inr e) uHat.1 wHat.1 =
      M.mortarL2Inner (Sum.inr e) (fun x ↦ gD x.1) wHat.1 := by
  rw [show uHat.1 = fun x ↦ gD x.1 from funext fun x ↦
    (twoField_dirichlet_bc_iff (B x) (C x) (σHat x) (gσ x) (uHat.1 x) (gD x.1)).1 (hbc x)]

/-- Action of the Neumann/Robin boundary operator `A_n - M` (`α = -1`, `Muu = (2 * ρ) • 1 + C`). -/
theorem twoFieldNeumannRobinBdryOp_mulVec (ρ : ℝ) (B : Matrix (Fin mSigma) (Fin mU) ℝ)
    (C : Matrix (Fin mU) (Fin mU) ℝ) (σ : Fin mSigma → ℝ) (u : Fin mU → ℝ) :
    (twoFieldNormalOp B C - twoFieldBdryOp (-1) B ((2 * ρ) • 1 + C)) *ᵥ Sum.elim σ u =
      Sum.elim (0 : Fin mSigma → ℝ) ((2 : ℝ) • (Bᵀ *ᵥ σ - ρ • u)) := by
  rw [Matrix.sub_mulVec, twoFieldNormalOp_mulVec, twoFieldBdryOp_mulVec]
  ext (i | j)
  · simp
  · simp only [Sum.elim_inr, Pi.sub_apply, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, neg_smul, one_smul]; ring

/-- Combining the Godunov flux identity and Neumann/Robin boundary equation yields
`twoFieldHDGFluxU B C T σ u û = (ρ • 1 + C) *ᵥ û + g_NR`. -/
theorem twoField_neumannRobin_flux_eq (ρ : ℝ) (B : Matrix (Fin mSigma) (Fin mU) ℝ)
    (C T : Matrix (Fin mU) (Fin mU) ℝ) (σ σHat : Fin mSigma → ℝ) (u uHat gNR : Fin mU → ℝ)
    (hGod : twoFieldNormalOp B C *ᵥ Sum.elim σHat uHat = twoFieldHDGFlux B C T σ u uHat)
    (hbc : (twoFieldNormalOp B C - twoFieldBdryOp (-1) B ((2 * ρ) • 1 + C)) *ᵥ
        Sum.elim σHat uHat = Sum.elim (0 : Fin mSigma → ℝ) ((2 : ℝ) • gNR)) :
    twoFieldHDGFluxU B C T σ u uHat = (ρ • 1 + C) *ᵥ uHat + gNR := by
  rw [twoFieldNeumannRobinBdryOp_mulVec] at hbc
  have hflux_u : Bᵀ *ᵥ σHat + C *ᵥ uHat = twoFieldHDGFluxU B C T σ u uHat := by
    ext j
    simpa [twoFieldNormalOp_mulVec, twoFieldHDGFlux_inr, twoFieldHDGFluxU_def] using
      congrFun hGod (Sum.inr j)
  ext j
  have hbc_j : 2 * ((Bᵀ *ᵥ σHat) j - ρ * uHat j) = 2 * gNR j := by
    simpa using congrFun hbc (Sum.inr j)
  have hfj := congrFun hflux_u j
  simp only [Pi.add_apply, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    Pi.smul_apply, smul_eq_mul] at hfj ⊢; linarith

/-- Mortar variational Neumann/Robin boundary equation tested against `wHat`. -/
theorem twoField_neumannRobin_bc_mortar {d : ℕ} {Cell IntMortar BdryMortar : Type*}
    (M : MortarMesh d Cell IntMortar BdryMortar) (e : BdryMortar)
    {ρ : M.mortarGeom (Sum.inr e) → ℝ}
    {B : M.mortarGeom (Sum.inr e) → Matrix (Fin mSigma) (Fin mU) ℝ}
    {C T : M.mortarGeom (Sum.inr e) → Matrix (Fin mU) (Fin mU) ℝ}
    {σ σHat : M.mortarGeom (Sum.inr e) → Fin mSigma → ℝ}
    {u gNR : M.mortarGeom (Sum.inr e) → Fin mU → ℝ} {uHat : M.TraceSpace (Sum.inr e) mU}
    (hGod : ∀ x : M.mortarGeom (Sum.inr e),
      twoFieldNormalOp (B x) (C x) *ᵥ Sum.elim (σHat x) (uHat.1 x) =
        twoFieldHDGFlux (B x) (C x) (T x) (σ x) (u x) (uHat.1 x))
    (hbc : ∀ x : M.mortarGeom (Sum.inr e),
      (twoFieldNormalOp (B x) (C x) - twoFieldBdryOp (-1) (B x) ((2 * ρ x) • 1 + C x)) *ᵥ
        Sum.elim (σHat x) (uHat.1 x) = Sum.elim (0 : Fin mSigma → ℝ) ((2 : ℝ) • gNR x))
    (wHat : M.TraceSpace (Sum.inr e) mU) :
    M.mortarL2Inner (Sum.inr e)
        (fun x ↦ twoFieldHDGFluxU (B x) (C x) (T x) (σ x) (u x) (uHat.1 x)) wHat.1 =
      M.mortarL2Inner (Sum.inr e) (fun x ↦ (ρ x • 1 + C x) *ᵥ uHat.1 x + gNR x) wHat.1 := by
  rw [show (fun x ↦ twoFieldHDGFluxU (B x) (C x) (T x) (σ x) (u x) (uHat.1 x)) =
      (fun x ↦ (ρ x • 1 + C x) *ᵥ uHat.1 x + gNR x) from funext fun x ↦
    twoField_neumannRobin_flux_eq (ρ x) (B x) (C x) (T x) (σ x) (σHat x) (u x) (uHat.1 x)
      (gNR x) (hGod x) (hbc x)]

end BoundaryConditions

/-! ### 3. Two-Field Primal Space, Bilinear Form, and System Equivalence -/

section PrimalSystem

variable {d mSigma mU : ℕ} {Cell IntMortar BdryMortar : Type*}

/-- Global discrete primal space `Σ_h × U_h × Û_h` for the two-field $hp$-HDG scheme. -/
abbrev twoFieldPrimalSpace (M : MortarMesh d Cell IntMortar BdryMortar) (mSigma mU : ℕ) : Type _ :=
  VolumeSpace M mSigma × VolumeSpace M mU × TraceProductSpace M mU

theorem finiteDimensional_twoFieldPrimalSpace [Finite Cell] [Finite IntMortar]
    [Finite BdryMortar] (M : MortarMesh d Cell IntMortar BdryMortar) (mSigma mU : ℕ) :
    FiniteDimensional ℝ (twoFieldPrimalSpace M mSigma mU) := by
  have := finiteDimensional_volumeSpace M mSigma
  have := finiteDimensional_volumeSpace M mU
  have := finiteDimensional_traceProductSpace M mU
  infer_instance

/-- Normal coupling matrix `B_n(x) = ∑ k, n_k B_k(x)` for a two-field Friedrichs' system. -/
abbrev twoFieldNormalB (sys : TwoFieldFriedrichs d mSigma mU) (n : Fin d → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : Matrix (Fin mSigma) (Fin mU) ℝ :=
  normalFluxOp (fun k ↦ sys.B k x) n

theorem twoFieldNormalB_def (sys : TwoFieldFriedrichs d mSigma mU) (n : Fin d → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    twoFieldNormalB sys n x = normalFluxOp (fun k ↦ sys.B k x) n := by rfl

/-- Normal advection matrix `C_n(x) = ∑ k, n_k C_k(x)` for a two-field Friedrichs' system. -/
abbrev twoFieldNormalC (sys : TwoFieldFriedrichs d mSigma mU) (n : Fin d → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : Matrix (Fin mU) (Fin mU) ℝ :=
  normalFluxOp (fun k ↦ sys.C k x) n

theorem twoFieldNormalC_def (sys : TwoFieldFriedrichs d mSigma mU) (n : Fin d → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    twoFieldNormalC sys n x = normalFluxOp (fun k ↦ sys.C k x) n := by rfl

/-- Cell-facet `u`-component numerical flux evaluated at cell polynomials `(σ, u)` and trace
value `uHat`. -/
abbrev twoFieldFacetFluxU (M : MortarMesh d Cell IntMortar BdryMortar)
    (sys : TwoFieldFriedrichs d mSigma mU)
    (T : ∀ K : Cell, Fin (M.cell K).numFacets → EuclideanSpace ℝ (Fin d) →
      Matrix (Fin mU) (Fin mU) ℝ)
    (K : Cell) (f : Fin (M.cell K).numFacets) (σ : PolyVec d (M.cellDeg K) mSigma)
    (u : PolyVec d (M.cellDeg K) mU) (uHat : Fin mU → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    Fin mU → ℝ :=
  twoFieldHDGFluxU (twoFieldNormalB sys ((M.cell K).normal f) x)
    (twoFieldNormalC sys ((M.cell K).normal f) x) (T K f x) (evalPolyVec σ x) (evalPolyVec u x) uHat

theorem twoFieldFacetFluxU_def (M : MortarMesh d Cell IntMortar BdryMortar)
    (sys : TwoFieldFriedrichs d mSigma mU)
    (T : ∀ K : Cell, Fin (M.cell K).numFacets → EuclideanSpace ℝ (Fin d) →
      Matrix (Fin mU) (Fin mU) ℝ)
    (K : Cell) (f : Fin (M.cell K).numFacets) (σ : PolyVec d (M.cellDeg K) mSigma)
    (u : PolyVec d (M.cellDeg K) mU) (uHat : Fin mU → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    twoFieldFacetFluxU M sys T K f σ u uHat x =
      twoFieldHDGFluxU (twoFieldNormalB sys ((M.cell K).normal f) x)
        (twoFieldNormalC sys ((M.cell K).normal f) x) (T K f x)
        (evalPolyVec σ x) (evalPolyVec u x) uHat := by rfl

section Helpers

variable {M : MortarMesh d Cell IntMortar BdryMortar} {sys : TwoFieldFriedrichs d mSigma mU}
  {T : ∀ K : Cell, Fin (M.cell K).numFacets → EuclideanSpace ℝ (Fin d) → Matrix (Fin mU) (Fin mU) ℝ}

private lemma continuousOn_evalPolyVec {deg m : ℕ} (K : PolyhedralCell d) (u : PolyVec d deg m) :
    ContinuousOn (evalPolyVec u) K.closedSet :=
  (contDiff_evalPolyVec (n := 0) u).continuous.continuousOn

private lemma partialDeriv_evalPolyVec_eq {deg m : ℕ} (k : Fin d) (w : PolyVec d deg m) :
    partialDeriv k (evalPolyVec w) = evalPolyVec (pderivPolyVec k w) :=
  funext fun x ↦ partialDeriv_evalPolyVec k w x

private lemma partialDeriv_zero {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] (k : Fin d) :
    partialDeriv k (0 : EuclideanSpace ℝ (Fin d) → G) = 0 := by ext x; simp [partialDeriv_def]

private lemma continuousOn_partialDeriv_evalPolyVec {deg m : ℕ} (K : PolyhedralCell d)
    (k : Fin d) (w : PolyVec d deg m) :
    ContinuousOn (partialDeriv k (evalPolyVec w)) K.closedSet := by
  rw [partialDeriv_evalPolyVec_eq]; exact continuousOn_evalPolyVec K _

private lemma partialDeriv_evalPolyVec_add {deg m : ℕ} (k : Fin d) (u v : PolyVec d deg m) :
    partialDeriv k (evalPolyVec (u + v)) =
      partialDeriv k (evalPolyVec u) + partialDeriv k (evalPolyVec v) := by
  simp_rw [partialDeriv_evalPolyVec_eq]; ext x j; simp [pderivPolyVec_def]

private lemma partialDeriv_evalPolyVec_smul {deg m : ℕ} (k : Fin d) (c : ℝ) (u : PolyVec d deg m) :
    partialDeriv k (evalPolyVec (c • u)) = c • partialDeriv k (evalPolyVec u) := by
  simp_rw [partialDeriv_evalPolyVec_eq]; ext x j; simp [pderivPolyVec_def]

private lemma continuousOn_matMul {m n : ℕ} {s : Set (EuclideanSpace ℝ (Fin d))}
    {A : EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin n) ℝ}
    {u : EuclideanSpace ℝ (Fin d) → Fin n → ℝ}
    (hA : ContinuousOn A s) (hu : ContinuousOn u s) : ContinuousOn (fun x ↦ A x *ᵥ u x) s :=
  continuousOn_pi.2 fun i ↦ continuousOn_finsetSum Finset.univ fun j _ ↦
    ((continuousOn_pi.1 ((continuousOn_pi.1 hA) i) j).mul (continuousOn_pi.1 hu j))

private lemma continuousOn_transpose_field {m n : ℕ} {s : Set (EuclideanSpace ℝ (Fin d))}
    {A : EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin n) ℝ} (hA : ContinuousOn A s) :
    ContinuousOn (fun x ↦ (A x)ᵀ) s :=
  continuousOn_pi.2 fun i ↦ continuousOn_pi.2 fun j ↦
    continuousOn_pi.1 ((continuousOn_pi.1 hA) j) i

private lemma continuousOn_dot {m : ℕ} {s : Set (EuclideanSpace ℝ (Fin d))}
    {f g : EuclideanSpace ℝ (Fin d) → Fin m → ℝ}
    (hf : ContinuousOn f s) (hg : ContinuousOn g s) : ContinuousOn (fun x ↦ f x ⬝ᵥ g x) s :=
  continuousOn_finsetSum Finset.univ fun i _ ↦ (continuousOn_pi.1 hf i).mul (continuousOn_pi.1 hg i)

private lemma continuousOn_facetFluxU_poly
    (hB : IsCellwiseC1On M sys.Ω sys.B) (hC : IsCellwiseC1On M sys.Ω sys.C)
    (hT : ∀ K f, ContinuousOn (T K f) (M.cell K).closedSet)
    (K : Cell) (f : Fin (M.cell K).numFacets) (σ : PolyVec d (M.cellDeg K) mSigma)
    (u : PolyVec d (M.cellDeg K) mU) {deg : ℕ} (pHat : PolyVec d deg mU) :
    ContinuousOn (fun x ↦ twoFieldFacetFluxU M sys T K f σ u (evalPolyVec pHat x) x)
      (M.cell K).closedSet := by
  have hu := continuousOn_evalPolyVec (M.cell K) u
  exact ((continuousOn_matMul (continuousOn_transpose_field (hB.continuousOn_normalFlux K f))
      (continuousOn_evalPolyVec (M.cell K) σ)).add
    (continuousOn_matMul (hC.continuousOn_normalFlux K f) hu)).add
    (continuousOn_matMul (hT K f) (hu.sub (continuousOn_evalPolyVec (M.cell K) pHat)))

private lemma integrable_mortar_dot {m : ℕ} (K : Cell) (f : Fin (M.cell K).numFacets)
    (e : IntMortar ⊕ BdryMortar) (hsub : M.mortarGeom e ⊆ (M.cell K).facet f)
    {φ ψ : EuclideanSpace ℝ (Fin d) → Fin m → ℝ}
    (hφ : ContinuousOn φ (M.cell K).closedSet) (hψ : ContinuousOn ψ (M.cell K).closedSet) :
    Integrable (fun x : M.mortarGeom e ↦ φ x.1 ⬝ᵥ ψ x.1) (μHE[d - 1].comap Subtype.val) :=
  (integrableOn_iff_comap_subtypeVal (M.mortarGeom_measurable e)).1
    (((M.cell K).integrableOn_facet_of_continuousOn (continuousOn_dot hφ hψ) f).mono_set hsub)

private lemma integrable_mortar_trace_eval {m : ℕ} (K : Cell) (f : Fin (M.cell K).numFacets)
    (e : IntMortar ⊕ BdryMortar) (hsub : M.mortarGeom e ⊆ (M.cell K).facet f)
    {A : EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin mU) ℝ}
    (hA : ContinuousOn A (M.cell K).closedSet) (uHat : M.TraceSpace e mU)
    {ψ : EuclideanSpace ℝ (Fin d) → Fin m → ℝ} (hψ : ContinuousOn ψ (M.cell K).closedSet) :
    Integrable (fun x : M.mortarGeom e ↦ (A x.1 *ᵥ uHat.1 x) ⬝ᵥ ψ x.1)
      (μHE[d - 1].comap Subtype.val) := by
  obtain ⟨p, hp⟩ := (M.mem_traceSpace_iff).1 uHat.2
  rw [show (fun x : M.mortarGeom e ↦ (A x.1 *ᵥ uHat.1 x) ⬝ᵥ ψ x.1) =
    fun x ↦ (A x.1 *ᵥ evalPolyVec p x.1) ⬝ᵥ ψ x.1 by ext x; rw [hp x]]
  exact integrable_mortar_dot K f e hsub (continuousOn_matMul hA (continuousOn_evalPolyVec _ p)) hψ

private lemma integrable_mortar_fluxU_cont
    (hB : IsCellwiseC1On M sys.Ω sys.B) (hC : IsCellwiseC1On M sys.Ω sys.C)
    (hT : ∀ K f, ContinuousOn (T K f) (M.cell K).closedSet)
    (K : Cell) (f : Fin (M.cell K).numFacets) (e : IntMortar ⊕ BdryMortar)
    (hsub : M.mortarGeom e ⊆ (M.cell K).facet f)
    (σ : PolyVec d (M.cellDeg K) mSigma) (u : PolyVec d (M.cellDeg K) mU)
    (uHat : M.TraceSpace e mU) {ψ : EuclideanSpace ℝ (Fin d) → Fin mU → ℝ}
    (hψ : ContinuousOn ψ (M.cell K).closedSet) :
    Integrable (fun x : M.mortarGeom e ↦
      twoFieldFacetFluxU M sys T K f σ u (uHat.1 x) x.1 ⬝ᵥ ψ x.1)
      (μHE[d - 1].comap Subtype.val) := by
  obtain ⟨p, hp⟩ := (M.mem_traceSpace_iff).1 uHat.2
  rw [show (fun x : M.mortarGeom e ↦ twoFieldFacetFluxU M sys T K f σ u (uHat.1 x) x.1 ⬝ᵥ ψ x.1) =
    fun x ↦ twoFieldFacetFluxU M sys T K f σ u (evalPolyVec p x.1) x.1 ⬝ᵥ ψ x.1 by
      ext x; rw [hp x]]
  exact integrable_mortar_dot K f e hsub (continuousOn_facetFluxU_poly hB hC hT K f σ u p) hψ

private lemma integrable_mortar_fluxU_trace
    (hB : IsCellwiseC1On M sys.Ω sys.B) (hC : IsCellwiseC1On M sys.Ω sys.C)
    (hT : ∀ K f, ContinuousOn (T K f) (M.cell K).closedSet)
    (K : Cell) (f : Fin (M.cell K).numFacets) (e : IntMortar ⊕ BdryMortar)
    (hsub : M.mortarGeom e ⊆ (M.cell K).facet f)
    (σ : PolyVec d (M.cellDeg K) mSigma) (u : PolyVec d (M.cellDeg K) mU)
    (uHat wHat : M.TraceSpace e mU) :
    Integrable (fun x : M.mortarGeom e ↦
      twoFieldFacetFluxU M sys T K f σ u (uHat.1 x) x.1 ⬝ᵥ wHat.1 x)
      (μHE[d - 1].comap Subtype.val) := by
  obtain ⟨pw, hpw⟩ := (M.mem_traceSpace_iff).1 wHat.2
  rw [show (fun x : M.mortarGeom e ↦
      twoFieldFacetFluxU M sys T K f σ u (uHat.1 x) x.1 ⬝ᵥ wHat.1 x) =
    fun x ↦ twoFieldFacetFluxU M sys T K f σ u (uHat.1 x) x.1 ⬝ᵥ evalPolyVec pw x.1 by
      ext x; rw [hpw x]]
  exact integrable_mortar_fluxU_cont hB hC hT K f e hsub σ u uHat (continuousOn_evalPolyVec _ pw)

private lemma integrableOn_dot_of_integrableOn {m : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin d))}
    {s : Set (EuclideanSpace ℝ (Fin d))} {K : PolyhedralCell d} (hs_meas : MeasurableSet s)
    (hs : s ⊆ K.closedSet) {f : EuclideanSpace ℝ (Fin d) → Fin m → ℝ} (hf : IntegrableOn f s μ)
    {g : EuclideanSpace ℝ (Fin d) → Fin m → ℝ} (hg : Continuous g) :
    IntegrableOn (fun x ↦ f x ⬝ᵥ g x) s μ := by
  obtain ⟨C, hC⟩ := K.isCompact_closedSet.exists_bound_of_continuousOn hg.continuousOn
  refine integrable_finsetSum Finset.univ fun j _ ↦ ?_
  refine (hf.norm.const_mul (max C 0)).mono
    (((continuous_apply j).comp_aestronglyMeasurable hf.aestronglyMeasurable).mul
      ((continuous_apply j).comp hg).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem hs_meas] with x hx
  rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (le_max_right C 0) (norm_nonneg _)), mul_comm (max C 0)]
  exact mul_le_mul (norm_le_pi_norm (f x) j)
    ((norm_le_pi_norm (g x) j).trans ((hC x (hs hx)).trans (le_max_left C 0)))
    (abs_nonneg _) (norm_nonneg (f x))

private lemma integrableOn_add_dot {m : ℕ} {s : Set (EuclideanSpace ℝ (Fin d))}
    {f₁ f₂ g : EuclideanSpace ℝ (Fin d) → Fin m → ℝ}
    (h₁ : IntegrableOn (fun x ↦ f₁ x ⬝ᵥ g x) s) (h₂ : IntegrableOn (fun x ↦ f₂ x ⬝ᵥ g x) s) :
    IntegrableOn (fun x ↦ (f₁ x + f₂ x) ⬝ᵥ g x) s := by
  have h := h₁.add h₂
  rwa [Pi.add_def, ← funext fun x ↦ add_dotProduct (f₁ x) (f₂ x) (g x)] at h

private lemma integrable_mortar_add_dot {m : ℕ} {e : IntMortar ⊕ BdryMortar}
    {f₁ f₂ g : M.mortarGeom e → Fin m → ℝ}
    (h₁ : Integrable (fun x ↦ f₁ x ⬝ᵥ g x) (μHE[d - 1].comap Subtype.val))
    (h₂ : Integrable (fun x ↦ f₂ x ⬝ᵥ g x) (μHE[d - 1].comap Subtype.val)) :
    Integrable (fun x ↦ (f₁ x + f₂ x) ⬝ᵥ g x) (μHE[d - 1].comap Subtype.val) := by
  have h := h₁.add h₂
  rwa [Pi.add_def, ← funext fun x ↦ add_dotProduct (f₁ x) (f₂ x) (g x)] at h

private lemma mortarL2Inner_fun_zero_left {m : ℕ} (e : IntMortar ⊕ BdryMortar)
    (v : M.mortarGeom e → Fin m → ℝ) : M.mortarL2Inner e (fun _ ↦ 0) v = 0 :=
  M.mortarL2Inner_zero_left e v

private lemma mortarL2Inner_fun_zero_right {m : ℕ} (e : IntMortar ⊕ BdryMortar)
    (u : M.mortarGeom e → Fin m → ℝ) : M.mortarL2Inner e u (fun _ ↦ 0) = 0 :=
  M.mortarL2Inner_zero_right e u

private lemma cellL2Inner_add_left_int {m : ℕ} (K : PolyhedralCell d)
    {f₁ f₂ g : EuclideanSpace ℝ (Fin d) → Fin m → ℝ}
    (h₁ : IntegrableOn (fun x ↦ f₁ x ⬝ᵥ g x) K.openSet)
    (h₂ : IntegrableOn (fun x ↦ f₂ x ⬝ᵥ g x) K.openSet) :
    cellL2Inner K (f₁ + f₂) g = cellL2Inner K f₁ g + cellL2Inner K f₂ g := by
  simp only [cellL2Inner_def, Pi.add_apply, add_dotProduct]; exact integral_add h₁ h₂

private lemma cellL2Inner_add_left_congr {m : ℕ} (K : PolyhedralCell d)
    {f f₁ f₂ g : EuclideanSpace ℝ (Fin d) → Fin m → ℝ} (hf : ∀ x, f x = f₁ x + f₂ x)
    (hf₁ : ContinuousOn f₁ K.closedSet) (hf₂ : ContinuousOn f₂ K.closedSet)
    (hg : ContinuousOn g K.closedSet) :
    cellL2Inner K f g = cellL2Inner K f₁ g + cellL2Inner K f₂ g := by
  rw [show f = f₁ + f₂ from funext hf]; exact cellL2Inner_add_left K hf₁ hf₂ hg

private lemma cellL2Inner_add_right_int {m : ℕ} (K : PolyhedralCell d)
    {f g₁ g₂ : EuclideanSpace ℝ (Fin d) → Fin m → ℝ}
    (h₁ : IntegrableOn (fun x ↦ f x ⬝ᵥ g₁ x) K.openSet)
    (h₂ : IntegrableOn (fun x ↦ f x ⬝ᵥ g₂ x) K.openSet) :
    cellL2Inner K f (g₁ + g₂) = cellL2Inner K f g₁ + cellL2Inner K f g₂ := by
  simp only [cellL2Inner_def, Pi.add_apply, dotProduct_add]; exact integral_add h₁ h₂

private lemma mortarL2Inner_add_left_int {m : ℕ} {e : IntMortar ⊕ BdryMortar}
    {f₁ f₂ g : M.mortarGeom e → Fin m → ℝ}
    (h₁ : Integrable (fun x ↦ f₁ x ⬝ᵥ g x) (μHE[d - 1].comap Subtype.val))
    (h₂ : Integrable (fun x ↦ f₂ x ⬝ᵥ g x) (μHE[d - 1].comap Subtype.val)) :
    M.mortarL2Inner e (f₁ + f₂) g = M.mortarL2Inner e f₁ g + M.mortarL2Inner e f₂ g := by
  simp only [MortarMesh.mortarL2Inner_def, Pi.add_apply, add_dotProduct]; exact integral_add h₁ h₂

private lemma mortarL2Inner_add_left_congr {m : ℕ} {e : IntMortar ⊕ BdryMortar}
    {f f₁ f₂ g : M.mortarGeom e → Fin m → ℝ} (hf : ∀ x, f x = f₁ x + f₂ x)
    (h₁ : Integrable (fun x ↦ f₁ x ⬝ᵥ g x) (μHE[d - 1].comap Subtype.val))
    (h₂ : Integrable (fun x ↦ f₂ x ⬝ᵥ g x) (μHE[d - 1].comap Subtype.val)) :
    M.mortarL2Inner e f g = M.mortarL2Inner e f₁ g + M.mortarL2Inner e f₂ g := by
  rw [show f = f₁ + f₂ from funext hf]; exact mortarL2Inner_add_left_int h₁ h₂

private lemma mortarL2Inner_add_right_int {m : ℕ} {e : IntMortar ⊕ BdryMortar}
    {f g₁ g₂ : M.mortarGeom e → Fin m → ℝ}
    (h₁ : Integrable (fun x ↦ f x ⬝ᵥ g₁ x) (μHE[d - 1].comap Subtype.val))
    (h₂ : Integrable (fun x ↦ f x ⬝ᵥ g₂ x) (μHE[d - 1].comap Subtype.val)) :
    M.mortarL2Inner e f (g₁ + g₂) = M.mortarL2Inner e f g₁ + M.mortarL2Inner e f g₂ := by
  simp only [MortarMesh.mortarL2Inner_def, Pi.add_apply, dotProduct_add]; exact integral_add h₁ h₂

private lemma mortarL2Inner_add_right_congr {m : ℕ} {e : IntMortar ⊕ BdryMortar}
    {f g g₁ g₂ : M.mortarGeom e → Fin m → ℝ} (hg : ∀ x, g x = g₁ x + g₂ x)
    (h₁ : Integrable (fun x ↦ f x ⬝ᵥ g₁ x) (μHE[d - 1].comap Subtype.val))
    (h₂ : Integrable (fun x ↦ f x ⬝ᵥ g₂ x) (μHE[d - 1].comap Subtype.val)) :
    M.mortarL2Inner e f g = M.mortarL2Inner e f g₁ + M.mortarL2Inner e f g₂ := by
  rw [show g = g₁ + g₂ from funext hg]; exact mortarL2Inner_add_right_int h₁ h₂

private lemma cellFacetSumMortars_add [Fintype IntMortar] [Fintype BdryMortar]
    (M : MortarMesh d Cell IntMortar BdryMortar) (K : Cell)
    {aI bI cI : Fin (M.cell K).numFacets → IntMortar → ℝ}
    {aB bB cB : Fin (M.cell K).numFacets → BdryMortar → ℝ}
    (hI : ∀ f, ∀ e ∈ M.facetIntMortars K f, aI f e = bI f e + cI f e)
    (hB : ∀ f, ∀ e ∈ M.facetBdryMortars K f, aB f e = bB f e + cB f e) :
    cellFacetSumMortars M K aI aB =
      cellFacetSumMortars M K bI bB + cellFacetSumMortars M K cI cB := by
  simp only [cellFacetSumMortars_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  rw [Finset.sum_congr rfl (hI f), Finset.sum_congr rfl (hB f),
    Finset.sum_add_distrib, Finset.sum_add_distrib]; ring

end Helpers

/-- Cell-level first local variational form on cell `K` for the auxiliary variable `σ`. -/
def twoFieldCellLocal1 [Fintype IntMortar] [Fintype BdryMortar]
    (M : MortarMesh d Cell IntMortar BdryMortar) (sys : TwoFieldFriedrichs d mSigma mU) (K : Cell)
    (σ : PolyVec d (M.cellDeg K) mSigma) (u : PolyVec d (M.cellDeg K) mU)
    (uHat : TraceProductSpace M mU) (wσ : PolyVec d (M.cellDeg K) mSigma) : ℝ :=
  -∑ k : Fin d, cellL2Inner (M.cell K) (fun x ↦ sys.B k x *ᵥ evalPolyVec u x)
      (partialDeriv k (evalPolyVec wσ)) +
    cellL2Inner (M.cell K)
      (fun x ↦ sys.Gss x *ᵥ evalPolyVec σ x + sys.Gsu x *ᵥ evalPolyVec u x) (evalPolyVec wσ) +
    cellFacetSumMortars M K
      (fun f e ↦ M.mortarL2Inner (Sum.inl e)
        (fun x ↦ twoFieldNormalB sys ((M.cell K).normal f) x.1 *ᵥ (uHat (Sum.inl e)).1 x)
        (fun x ↦ evalPolyVec wσ x.1))
      (fun f e ↦ M.mortarL2Inner (Sum.inr e)
        (fun x ↦ twoFieldNormalB sys ((M.cell K).normal f) x.1 *ᵥ (uHat (Sum.inr e)).1 x)
        (fun x ↦ evalPolyVec wσ x.1))

theorem twoFieldCellLocal1_def [Fintype IntMortar] [Fintype BdryMortar]
    (M : MortarMesh d Cell IntMortar BdryMortar) (sys : TwoFieldFriedrichs d mSigma mU) (K : Cell)
    (σ : PolyVec d (M.cellDeg K) mSigma) (u : PolyVec d (M.cellDeg K) mU)
    (uHat : TraceProductSpace M mU) (wσ : PolyVec d (M.cellDeg K) mSigma) :
    twoFieldCellLocal1 M sys K σ u uHat wσ =
      -∑ k : Fin d, cellL2Inner (M.cell K) (fun x ↦ sys.B k x *ᵥ evalPolyVec u x)
          (partialDeriv k (evalPolyVec wσ)) +
        cellL2Inner (M.cell K)
          (fun x ↦ sys.Gss x *ᵥ evalPolyVec σ x + sys.Gsu x *ᵥ evalPolyVec u x) (evalPolyVec wσ) +
        cellFacetSumMortars M K
          (fun f e ↦ M.mortarL2Inner (Sum.inl e)
            (fun x ↦ twoFieldNormalB sys ((M.cell K).normal f) x.1 *ᵥ (uHat (Sum.inl e)).1 x)
            (fun x ↦ evalPolyVec wσ x.1))
          (fun f e ↦ M.mortarL2Inner (Sum.inr e)
            (fun x ↦ twoFieldNormalB sys ((M.cell K).normal f) x.1 *ᵥ (uHat (Sum.inr e)).1 x)
            (fun x ↦ evalPolyVec wσ x.1)) := by rfl

@[simp] theorem twoFieldCellLocal1_zero_right [Fintype IntMortar] [Fintype BdryMortar]
    (M : MortarMesh d Cell IntMortar BdryMortar) (sys : TwoFieldFriedrichs d mSigma mU) (K : Cell)
    (σ : PolyVec d (M.cellDeg K) mSigma) (u : PolyVec d (M.cellDeg K) mU)
    (uHat : TraceProductSpace M mU) : twoFieldCellLocal1 M sys K σ u uHat 0 = 0 := by
  simp only [twoFieldCellLocal1_def, cellFacetSumMortars_def, evalPolyVec_zero, partialDeriv_zero,
    cellL2Inner_zero_right, Pi.zero_apply, mortarL2Inner_fun_zero_right,
    Finset.sum_const_zero, neg_zero, add_zero]

/-- Cell-level second local variational form on cell `K` for the primary variable `u`. -/
def twoFieldCellLocal2 [Fintype IntMortar] [Fintype BdryMortar]
    (M : MortarMesh d Cell IntMortar BdryMortar) (sys : TwoFieldFriedrichs d mSigma mU)
    (T : ∀ K : Cell, Fin (M.cell K).numFacets → EuclideanSpace ℝ (Fin d) →
      Matrix (Fin mU) (Fin mU) ℝ)
    (K : Cell) (σ : PolyVec d (M.cellDeg K) mSigma) (u : PolyVec d (M.cellDeg K) mU)
    (uHat : TraceProductSpace M mU) (wu : PolyVec d (M.cellDeg K) mU) : ℝ :=
  -∑ k : Fin d, cellL2Inner (M.cell K)
      (fun x ↦ (sys.B k x)ᵀ *ᵥ evalPolyVec σ x + sys.C k x *ᵥ evalPolyVec u x)
      (partialDeriv k (evalPolyVec wu)) +
    cellL2Inner (M.cell K)
      (fun x ↦ sys.Gus x *ᵥ evalPolyVec σ x + sys.Guu x *ᵥ evalPolyVec u x) (evalPolyVec wu) +
    cellFacetSumMortars M K
      (fun f e ↦ M.mortarL2Inner (Sum.inl e)
        (fun x ↦ twoFieldFacetFluxU M sys T K f σ u ((uHat (Sum.inl e)).1 x) x.1)
        (fun x ↦ evalPolyVec wu x.1))
      (fun f e ↦ M.mortarL2Inner (Sum.inr e)
        (fun x ↦ twoFieldFacetFluxU M sys T K f σ u ((uHat (Sum.inr e)).1 x) x.1)
        (fun x ↦ evalPolyVec wu x.1))

theorem twoFieldCellLocal2_def [Fintype IntMortar] [Fintype BdryMortar]
    (M : MortarMesh d Cell IntMortar BdryMortar) (sys : TwoFieldFriedrichs d mSigma mU)
    (T : ∀ K : Cell, Fin (M.cell K).numFacets → EuclideanSpace ℝ (Fin d) →
      Matrix (Fin mU) (Fin mU) ℝ)
    (K : Cell) (σ : PolyVec d (M.cellDeg K) mSigma) (u : PolyVec d (M.cellDeg K) mU)
    (uHat : TraceProductSpace M mU) (wu : PolyVec d (M.cellDeg K) mU) :
    twoFieldCellLocal2 M sys T K σ u uHat wu =
      -∑ k : Fin d, cellL2Inner (M.cell K)
          (fun x ↦ (sys.B k x)ᵀ *ᵥ evalPolyVec σ x + sys.C k x *ᵥ evalPolyVec u x)
          (partialDeriv k (evalPolyVec wu)) +
        cellL2Inner (M.cell K)
          (fun x ↦ sys.Gus x *ᵥ evalPolyVec σ x + sys.Guu x *ᵥ evalPolyVec u x) (evalPolyVec wu) +
        cellFacetSumMortars M K
          (fun f e ↦ M.mortarL2Inner (Sum.inl e)
            (fun x ↦ twoFieldFacetFluxU M sys T K f σ u ((uHat (Sum.inl e)).1 x) x.1)
            (fun x ↦ evalPolyVec wu x.1))
          (fun f e ↦ M.mortarL2Inner (Sum.inr e)
            (fun x ↦ twoFieldFacetFluxU M sys T K f σ u ((uHat (Sum.inr e)).1 x) x.1)
            (fun x ↦ evalPolyVec wu x.1)) := by rfl

@[simp] theorem twoFieldCellLocal2_zero_right [Fintype IntMortar] [Fintype BdryMortar]
    (M : MortarMesh d Cell IntMortar BdryMortar) (sys : TwoFieldFriedrichs d mSigma mU)
    (T : ∀ K : Cell, Fin (M.cell K).numFacets → EuclideanSpace ℝ (Fin d) →
      Matrix (Fin mU) (Fin mU) ℝ)
    (K : Cell) (σ : PolyVec d (M.cellDeg K) mSigma) (u : PolyVec d (M.cellDeg K) mU)
    (uHat : TraceProductSpace M mU) : twoFieldCellLocal2 M sys T K σ u uHat 0 = 0 := by
  simp only [twoFieldCellLocal2_def, cellFacetSumMortars_def, evalPolyVec_zero, partialDeriv_zero,
    cellL2Inner_zero_right, Pi.zero_apply, mortarL2Inner_fun_zero_right,
    Finset.sum_const_zero, neg_zero, add_zero]

/-- Interior mortar jump pairing `⟨⟦flux_u⟧_e, wHat_e⟩_e` on `e : IntMortar`. -/
def twoFieldIntJumpTerm (M : MortarMesh d Cell IntMortar BdryMortar)
    (sys : TwoFieldFriedrichs d mSigma mU)
    (T : ∀ K : Cell, Fin (M.cell K).numFacets → EuclideanSpace ℝ (Fin d) →
      Matrix (Fin mU) (Fin mU) ℝ)
    (σ : VolumeSpace M mSigma) (u : VolumeSpace M mU) (uHat : TraceProductSpace M mU)
    (e : IntMortar) (wHat : M.TraceSpace (Sum.inl e) mU) : ℝ :=
  M.mortarL2Inner (Sum.inl e) (fun x ↦
    twoFieldFacetFluxU M sys T (M.intLeftCell e) (M.intLeftFacet e)
      (σ (M.intLeftCell e)) (u (M.intLeftCell e)) ((uHat (Sum.inl e)).1 x) x.1 +
    twoFieldFacetFluxU M sys T (M.intRightCell e) (M.intRightFacet e)
      (σ (M.intRightCell e)) (u (M.intRightCell e)) ((uHat (Sum.inl e)).1 x) x.1) wHat.1

theorem twoFieldIntJumpTerm_def (M : MortarMesh d Cell IntMortar BdryMortar)
    (sys : TwoFieldFriedrichs d mSigma mU)
    (T : ∀ K : Cell, Fin (M.cell K).numFacets → EuclideanSpace ℝ (Fin d) →
      Matrix (Fin mU) (Fin mU) ℝ)
    (σ : VolumeSpace M mSigma) (u : VolumeSpace M mU) (uHat : TraceProductSpace M mU)
    (e : IntMortar) (wHat : M.TraceSpace (Sum.inl e) mU) :
    twoFieldIntJumpTerm M sys T σ u uHat e wHat =
      M.mortarL2Inner (Sum.inl e) (fun x ↦
        twoFieldFacetFluxU M sys T (M.intLeftCell e) (M.intLeftFacet e)
          (σ (M.intLeftCell e)) (u (M.intLeftCell e)) ((uHat (Sum.inl e)).1 x) x.1 +
        twoFieldFacetFluxU M sys T (M.intRightCell e) (M.intRightFacet e)
          (σ (M.intRightCell e)) (u (M.intRightCell e)) ((uHat (Sum.inl e)).1 x) x.1)
        wHat.1 := by rfl

@[simp] theorem twoFieldIntJumpTerm_zero_right (M : MortarMesh d Cell IntMortar BdryMortar)
    (sys : TwoFieldFriedrichs d mSigma mU)
    (T : ∀ K : Cell, Fin (M.cell K).numFacets → EuclideanSpace ℝ (Fin d) →
      Matrix (Fin mU) (Fin mU) ℝ)
    (σ : VolumeSpace M mSigma) (u : VolumeSpace M mU) (uHat : TraceProductSpace M mU)
    (e : IntMortar) : twoFieldIntJumpTerm M sys T σ u uHat e 0 = 0 :=
  M.mortarL2Inner_zero_right (Sum.inl e) _

/-- Neumann/Robin boundary mortar residual `⟨flux_u - (ρ • 1 + C_n) *ᵥ uHat, wHat⟩_e`. -/
def twoFieldNRBdryTerm (M : MortarMesh d Cell IntMortar BdryMortar)
    (sys : TwoFieldFriedrichs d mSigma mU)
    (T : ∀ K : Cell, Fin (M.cell K).numFacets → EuclideanSpace ℝ (Fin d) →
      Matrix (Fin mU) (Fin mU) ℝ)
    (ρ : BdryMortar → EuclideanSpace ℝ (Fin d) → ℝ)
    (σ : VolumeSpace M mSigma) (u : VolumeSpace M mU) (uHat : TraceProductSpace M mU)
    (e : BdryMortar) (wHat : M.TraceSpace (Sum.inr e) mU) : ℝ :=
  M.mortarL2Inner (Sum.inr e) (fun x ↦
    twoFieldFacetFluxU M sys T (M.bdryCell e) (M.bdryFacet e)
      (σ (M.bdryCell e)) (u (M.bdryCell e)) ((uHat (Sum.inr e)).1 x) x.1 -
    (ρ e x.1 • (1 : Matrix (Fin mU) (Fin mU) ℝ) +
      twoFieldNormalC sys ((M.cell (M.bdryCell e)).normal (M.bdryFacet e)) x.1) *ᵥ
      ((uHat (Sum.inr e)).1 x)) wHat.1

theorem twoFieldNRBdryTerm_def (M : MortarMesh d Cell IntMortar BdryMortar)
    (sys : TwoFieldFriedrichs d mSigma mU)
    (T : ∀ K : Cell, Fin (M.cell K).numFacets → EuclideanSpace ℝ (Fin d) →
      Matrix (Fin mU) (Fin mU) ℝ)
    (ρ : BdryMortar → EuclideanSpace ℝ (Fin d) → ℝ)
    (σ : VolumeSpace M mSigma) (u : VolumeSpace M mU) (uHat : TraceProductSpace M mU)
    (e : BdryMortar) (wHat : M.TraceSpace (Sum.inr e) mU) :
    twoFieldNRBdryTerm M sys T ρ σ u uHat e wHat =
      M.mortarL2Inner (Sum.inr e) (fun x ↦
        twoFieldFacetFluxU M sys T (M.bdryCell e) (M.bdryFacet e)
          (σ (M.bdryCell e)) (u (M.bdryCell e)) ((uHat (Sum.inr e)).1 x) x.1 -
        (ρ e x.1 • (1 : Matrix (Fin mU) (Fin mU) ℝ) +
          twoFieldNormalC sys ((M.cell (M.bdryCell e)).normal (M.bdryFacet e)) x.1) *ᵥ
          ((uHat (Sum.inr e)).1 x)) wHat.1 := by rfl

@[simp] theorem twoFieldNRBdryTerm_zero_right (M : MortarMesh d Cell IntMortar BdryMortar)
    (sys : TwoFieldFriedrichs d mSigma mU)
    (T : ∀ K : Cell, Fin (M.cell K).numFacets → EuclideanSpace ℝ (Fin d) →
      Matrix (Fin mU) (Fin mU) ℝ)
    (ρ : BdryMortar → EuclideanSpace ℝ (Fin d) → ℝ)
    (σ : VolumeSpace M mSigma) (u : VolumeSpace M mU) (uHat : TraceProductSpace M mU)
    (e : BdryMortar) : twoFieldNRBdryTerm M sys T ρ σ u uHat e 0 = 0 :=
  M.mortarL2Inner_zero_right (Sum.inr e) _

/-- Underlying scalar pairing for the complete global two-field $hp$-HDG system. -/
def twoFieldPrimalBilinFun [Fintype Cell] [Fintype IntMortar] [Fintype BdryMortar]
    (M : MortarMesh d Cell IntMortar BdryMortar) (sys : TwoFieldFriedrichs d mSigma mU)
    (T : ∀ K : Cell, Fin (M.cell K).numFacets → EuclideanSpace ℝ (Fin d) →
      Matrix (Fin mU) (Fin mU) ℝ)
    (ρ : BdryMortar → EuclideanSpace ℝ (Fin d) → ℝ) (z w : twoFieldPrimalSpace M mSigma mU) : ℝ :=
  (∑ K : Cell, twoFieldCellLocal1 M sys K (z.1 K) (z.2.1 K) z.2.2 (w.1 K)) +
    (∑ K : Cell, twoFieldCellLocal2 M sys T K (z.1 K) (z.2.1 K) z.2.2 (w.2.1 K)) -
    (∑ e : IntMortar, twoFieldIntJumpTerm M sys T z.1 z.2.1 z.2.2 e (w.2.2 (Sum.inl e))) -
    (∑ e : BdryMortar, if M.bdryKind e = .dirichlet then 0 else
      twoFieldNRBdryTerm M sys T ρ z.1 z.2.1 z.2.2 e (w.2.2 (Sum.inr e))) +
    (∑ e : BdryMortar, if M.bdryKind e = .dirichlet then
      M.mortarL2Inner (Sum.inr e) (z.2.2 (Sum.inr e)).1 (w.2.2 (Sum.inr e)).1 else 0)

theorem twoFieldPrimalBilinFun_def [Fintype Cell] [Fintype IntMortar] [Fintype BdryMortar]
    (M : MortarMesh d Cell IntMortar BdryMortar) (sys : TwoFieldFriedrichs d mSigma mU)
    (T : ∀ K : Cell, Fin (M.cell K).numFacets → EuclideanSpace ℝ (Fin d) →
      Matrix (Fin mU) (Fin mU) ℝ)
    (ρ : BdryMortar → EuclideanSpace ℝ (Fin d) → ℝ) (z w : twoFieldPrimalSpace M mSigma mU) :
    twoFieldPrimalBilinFun M sys T ρ z w =
      (∑ K : Cell, twoFieldCellLocal1 M sys K (z.1 K) (z.2.1 K) z.2.2 (w.1 K)) +
        (∑ K : Cell, twoFieldCellLocal2 M sys T K (z.1 K) (z.2.1 K) z.2.2 (w.2.1 K)) -
        (∑ e : IntMortar, twoFieldIntJumpTerm M sys T z.1 z.2.1 z.2.2 e (w.2.2 (Sum.inl e))) -
        (∑ e : BdryMortar, if M.bdryKind e = .dirichlet then 0 else
          twoFieldNRBdryTerm M sys T ρ z.1 z.2.1 z.2.2 e (w.2.2 (Sum.inr e))) +
        (∑ e : BdryMortar, if M.bdryKind e = .dirichlet then
          M.mortarL2Inner (Sum.inr e) (z.2.2 (Sum.inr e)).1 (w.2.2 (Sum.inr e)).1 else 0) := by
  rfl

section BilinHelpers

private lemma neg_sum_add_add_eq {α : Type*} [Fintype α] {f f₁ f₂ : α → ℝ} {g g₁ g₂ m m₁ m₂ : ℝ}
    (hf : ∀ k, f k = f₁ k + f₂ k) (hg : g = g₁ + g₂) (hm : m = m₁ + m₂) :
    (-∑ k, f k + g + m) = (-∑ k, f₁ k + g₁ + m₁) + (-∑ k, f₂ k + g₂ + m₂) := by
  rw [Finset.sum_congr rfl fun k _ ↦ hf k, Finset.sum_add_distrib, hg, hm]; ring

private lemma primal_add_split {a a₁ a₂ b b₁ b₂ c c₁ c₂ d d₁ d₂ e e₁ e₂ : ℝ}
    (ha : a = a₁ + a₂) (hb : b = b₁ + b₂) (hc : c = c₁ + c₂) (hd : d = d₁ + d₂)
    (he : e = e₁ + e₂) :
    (a + b - c - d + e) = (a₁ + b₁ - c₁ - d₁ + e₁) + (a₂ + b₂ - c₂ - d₂ + e₂) := by
  rw [ha, hb, hc, hd, he]; ring

private lemma cellL2_G_add_left {m₁ m₂ m deg : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (K : PolyhedralCell d) (hK : K.openSet ⊆ Ω)
    {G₁ : EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m₁) ℝ}
    (hG₁m : AEStronglyMeasurable G₁ (volume.restrict Ω))
    (hG₁b : ∃ C, ∀ᵐ x ∂volume.restrict Ω, ‖G₁ x‖ ≤ C)
    {G₂ : EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m₂) ℝ}
    (hG₂m : AEStronglyMeasurable G₂ (volume.restrict Ω))
    (hG₂b : ∃ C, ∀ᵐ x ∂volume.restrict Ω, ‖G₂ x‖ ≤ C)
    (a₁ a₂ : PolyVec d deg m₁) (b₁ b₂ : PolyVec d deg m₂) (w : PolyVec d deg m) :
    cellL2Inner K (fun x ↦ G₁ x *ᵥ evalPolyVec (a₁ + a₂) x + G₂ x *ᵥ evalPolyVec (b₁ + b₂) x)
        (evalPolyVec w) =
      cellL2Inner K (fun x ↦ G₁ x *ᵥ evalPolyVec a₁ x + G₂ x *ᵥ evalPolyVec b₁ x) (evalPolyVec w) +
      cellL2Inner K (fun x ↦ G₁ x *ᵥ evalPolyVec a₂ x + G₂ x *ᵥ evalPolyVec b₂ x)
        (evalPolyVec w) := by
  rw [show (fun x ↦ G₁ x *ᵥ evalPolyVec (a₁ + a₂) x + G₂ x *ᵥ evalPolyVec (b₁ + b₂) x) =
      (fun x ↦ G₁ x *ᵥ evalPolyVec a₁ x + G₂ x *ᵥ evalPolyVec b₁ x) +
      fun x ↦ G₁ x *ᵥ evalPolyVec a₂ x + G₂ x *ᵥ evalPolyVec b₂ x from
    funext fun _ ↦ by simp only [evalPolyVec_add, Pi.add_apply, Matrix.mulVec_add]; abel]
  exact cellL2Inner_add_left_int K
    (integrableOn_add_dot (integrableOn_matMul_evalPolyVec K hK hG₁m hG₁b a₁ w)
      (integrableOn_matMul_evalPolyVec K hK hG₂m hG₂b b₁ w))
    (integrableOn_add_dot (integrableOn_matMul_evalPolyVec K hK hG₁m hG₁b a₂ w)
      (integrableOn_matMul_evalPolyVec K hK hG₂m hG₂b b₂ w))

private lemma cellL2_G_add_right {m₁ m₂ m deg : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (K : PolyhedralCell d) (hK : K.openSet ⊆ Ω)
    {G₁ : EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m₁) ℝ}
    (hG₁m : AEStronglyMeasurable G₁ (volume.restrict Ω))
    (hG₁b : ∃ C, ∀ᵐ x ∂volume.restrict Ω, ‖G₁ x‖ ≤ C)
    {G₂ : EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m₂) ℝ}
    (hG₂m : AEStronglyMeasurable G₂ (volume.restrict Ω))
    (hG₂b : ∃ C, ∀ᵐ x ∂volume.restrict Ω, ‖G₂ x‖ ≤ C)
    (a : PolyVec d deg m₁) (b : PolyVec d deg m₂) (w₁ w₂ : PolyVec d deg m) :
    cellL2Inner K (fun x ↦ G₁ x *ᵥ evalPolyVec a x + G₂ x *ᵥ evalPolyVec b x)
        (evalPolyVec (w₁ + w₂)) =
      cellL2Inner K (fun x ↦ G₁ x *ᵥ evalPolyVec a x + G₂ x *ᵥ evalPolyVec b x) (evalPolyVec w₁) +
      cellL2Inner K (fun x ↦ G₁ x *ᵥ evalPolyVec a x + G₂ x *ᵥ evalPolyVec b x)
        (evalPolyVec w₂) := by
  rw [evalPolyVec_add]
  exact cellL2Inner_add_right_int K
    (integrableOn_add_dot (integrableOn_matMul_evalPolyVec K hK hG₁m hG₁b a w₁)
      (integrableOn_matMul_evalPolyVec K hK hG₂m hG₂b b w₁))
    (integrableOn_add_dot (integrableOn_matMul_evalPolyVec K hK hG₁m hG₁b a w₂)
      (integrableOn_matMul_evalPolyVec K hK hG₂m hG₂b b w₂))

private lemma sum_ite_add {ι : Type*} [Fintype ι] (p : ι → Prop) [DecidablePred p] {a b c : ι → ℝ}
    (h : ∀ i, p i → a i = b i + c i) :
    (∑ i : ι, if p i then a i else 0) =
      (∑ i : ι, if p i then b i else 0) + ∑ i : ι, if p i then c i else 0 := by
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by by_cases hi : p i <;> simp [hi, h]

private lemma sum_ite_zero_add {ι : Type*} [Fintype ι] (p : ι → Prop) [DecidablePred p]
    {a b c : ι → ℝ} (h : ∀ i, ¬p i → a i = b i + c i) :
    (∑ i : ι, if p i then 0 else a i) =
      (∑ i : ι, if p i then 0 else b i) + ∑ i : ι, if p i then 0 else c i := by
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by by_cases hi : p i <;> simp [hi, h]

section MeshVars

variable {M : MortarMesh d Cell IntMortar BdryMortar} {sys : TwoFieldFriedrichs d mSigma mU}
  {T : ∀ K : Cell, Fin (M.cell K).numFacets → EuclideanSpace ℝ (Fin d) →
    Matrix (Fin mU) (Fin mU) ℝ}
  {ρ : BdryMortar → EuclideanSpace ℝ (Fin d) → ℝ}

private lemma twoFieldCellLocal1_add_left [Fintype IntMortar] [Fintype BdryMortar]
    (hB : IsCellwiseC1On M sys.Ω sys.B) (K : Cell)
    (σ₁ σ₂ : PolyVec d (M.cellDeg K) mSigma) (u₁ u₂ : PolyVec d (M.cellDeg K) mU)
    (uHat₁ uHat₂ : TraceProductSpace M mU) (wσ : PolyVec d (M.cellDeg K) mSigma) :
    twoFieldCellLocal1 M sys K (σ₁ + σ₂) (u₁ + u₂) (uHat₁ + uHat₂) wσ =
      twoFieldCellLocal1 M sys K σ₁ u₁ uHat₁ wσ + twoFieldCellLocal1 M sys K σ₂ u₂ uHat₂ wσ := by
  have hw := continuousOn_evalPolyVec (M.cell K) wσ
  rw [twoFieldCellLocal1_def, twoFieldCellLocal1_def, twoFieldCellLocal1_def]
  refine neg_sum_add_add_eq (fun k ↦ ?_)
    (cellL2_G_add_left (M.cell K) (hB.cell_subset K) sys.Gss_meas sys.Gss_bdd sys.Gsu_meas
      sys.Gsu_bdd σ₁ σ₂ u₁ u₂ wσ) ?_
  · exact cellL2Inner_add_left_congr (M.cell K) (fun _ ↦ by simp [Matrix.mulVec_add])
      (continuousOn_matMul (hB.continuousOn_comp K k) (continuousOn_evalPolyVec _ u₁))
      (continuousOn_matMul (hB.continuousOn_comp K k) (continuousOn_evalPolyVec _ u₂))
      (continuousOn_partialDeriv_evalPolyVec (M.cell K) k wσ)
  · refine cellFacetSumMortars_add M K (fun f e he ↦ ?_) (fun f e he ↦ ?_)
    · refine mortarL2Inner_add_left_congr
        (fun _ ↦ by simp only [Pi.add_apply, Submodule.coe_add, Matrix.mulVec_add])
        (integrable_mortar_trace_eval K f (Sum.inl e)
          (M.intGeom_subset_of_mem_facetIntMortars he) (hB.continuousOn_normalFlux K f) _ hw)
        (integrable_mortar_trace_eval K f (Sum.inl e)
          (M.intGeom_subset_of_mem_facetIntMortars he) (hB.continuousOn_normalFlux K f) _ hw)
    · refine mortarL2Inner_add_left_congr
        (fun _ ↦ by simp only [Pi.add_apply, Submodule.coe_add, Matrix.mulVec_add])
        (integrable_mortar_trace_eval K f (Sum.inr e)
          (M.bdryGeom_subset_of_mem_facetBdryMortars he) (hB.continuousOn_normalFlux K f) _ hw)
        (integrable_mortar_trace_eval K f (Sum.inr e)
          (M.bdryGeom_subset_of_mem_facetBdryMortars he) (hB.continuousOn_normalFlux K f) _ hw)

private lemma twoFieldCellLocal1_add_right [Fintype IntMortar] [Fintype BdryMortar]
    (hB : IsCellwiseC1On M sys.Ω sys.B) (K : Cell)
    (σ : PolyVec d (M.cellDeg K) mSigma) (u : PolyVec d (M.cellDeg K) mU)
    (uHat : TraceProductSpace M mU) (w₁ w₂ : PolyVec d (M.cellDeg K) mSigma) :
    twoFieldCellLocal1 M sys K σ u uHat (w₁ + w₂) =
      twoFieldCellLocal1 M sys K σ u uHat w₁ + twoFieldCellLocal1 M sys K σ u uHat w₂ := by
  rw [twoFieldCellLocal1_def, twoFieldCellLocal1_def, twoFieldCellLocal1_def]
  refine neg_sum_add_add_eq (fun k ↦ ?_)
    (cellL2_G_add_right (M.cell K) (hB.cell_subset K) sys.Gss_meas sys.Gss_bdd sys.Gsu_meas
      sys.Gsu_bdd σ u w₁ w₂) ?_
  · rw [partialDeriv_evalPolyVec_add]
    exact cellL2Inner_add_right (M.cell K)
      (continuousOn_matMul (hB.continuousOn_comp K k) (continuousOn_evalPolyVec _ u))
      (continuousOn_partialDeriv_evalPolyVec (M.cell K) k w₁)
      (continuousOn_partialDeriv_evalPolyVec (M.cell K) k w₂)
  · refine cellFacetSumMortars_add M K (fun f e he ↦ ?_) (fun f e he ↦ ?_)
    · refine mortarL2Inner_add_right_congr (fun _ ↦ by simp only [evalPolyVec_add, Pi.add_apply])
        (integrable_mortar_trace_eval K f (Sum.inl e)
          (M.intGeom_subset_of_mem_facetIntMortars he) (hB.continuousOn_normalFlux K f) _
          (continuousOn_evalPolyVec _ w₁))
        (integrable_mortar_trace_eval K f (Sum.inl e)
          (M.intGeom_subset_of_mem_facetIntMortars he) (hB.continuousOn_normalFlux K f) _
          (continuousOn_evalPolyVec _ w₂))
    · refine mortarL2Inner_add_right_congr (fun _ ↦ by simp only [evalPolyVec_add, Pi.add_apply])
        (integrable_mortar_trace_eval K f (Sum.inr e)
          (M.bdryGeom_subset_of_mem_facetBdryMortars he) (hB.continuousOn_normalFlux K f) _
          (continuousOn_evalPolyVec _ w₁))
        (integrable_mortar_trace_eval K f (Sum.inr e)
          (M.bdryGeom_subset_of_mem_facetBdryMortars he) (hB.continuousOn_normalFlux K f) _
          (continuousOn_evalPolyVec _ w₂))

private lemma twoFieldCellLocal2_add_left [Fintype IntMortar] [Fintype BdryMortar]
    (hB : IsCellwiseC1On M sys.Ω sys.B) (hC : IsCellwiseC1On M sys.Ω sys.C)
    (hT : ∀ K f, ContinuousOn (T K f) (M.cell K).closedSet) (K : Cell)
    (σ₁ σ₂ : PolyVec d (M.cellDeg K) mSigma) (u₁ u₂ : PolyVec d (M.cellDeg K) mU)
    (uHat₁ uHat₂ : TraceProductSpace M mU) (wu : PolyVec d (M.cellDeg K) mU) :
    twoFieldCellLocal2 M sys T K (σ₁ + σ₂) (u₁ + u₂) (uHat₁ + uHat₂) wu =
      twoFieldCellLocal2 M sys T K σ₁ u₁ uHat₁ wu +
        twoFieldCellLocal2 M sys T K σ₂ u₂ uHat₂ wu := by
  have hw := continuousOn_evalPolyVec (M.cell K) wu
  rw [twoFieldCellLocal2_def, twoFieldCellLocal2_def, twoFieldCellLocal2_def]
  refine neg_sum_add_add_eq (fun k ↦ ?_)
    (cellL2_G_add_left (M.cell K) (hB.cell_subset K) sys.Gus_meas sys.Gus_bdd sys.Guu_meas
      sys.Guu_bdd σ₁ σ₂ u₁ u₂ wu) ?_
  · have hBt := continuousOn_transpose_field (hB.continuousOn_comp K k)
    exact cellL2Inner_add_left_congr (M.cell K)
      (fun _ ↦ by simp only [evalPolyVec_add, Pi.add_apply, Matrix.mulVec_add]; abel)
      ((continuousOn_matMul hBt (continuousOn_evalPolyVec _ σ₁)).add
        (continuousOn_matMul (hC.continuousOn_comp K k) (continuousOn_evalPolyVec _ u₁)))
      ((continuousOn_matMul hBt (continuousOn_evalPolyVec _ σ₂)).add
        (continuousOn_matMul (hC.continuousOn_comp K k) (continuousOn_evalPolyVec _ u₂)))
      (continuousOn_partialDeriv_evalPolyVec (M.cell K) k wu)
  · refine cellFacetSumMortars_add M K (fun f e he ↦ ?_) (fun f e he ↦ ?_)
    · refine mortarL2Inner_add_left_congr (fun _ ↦ by
          simp only [twoFieldFacetFluxU_def, Pi.add_apply, evalPolyVec_add, Submodule.coe_add,
            twoFieldHDGFluxU_add])
        (integrable_mortar_fluxU_cont hB hC hT K f (Sum.inl e)
          (M.intGeom_subset_of_mem_facetIntMortars he) σ₁ u₁ _ hw)
        (integrable_mortar_fluxU_cont hB hC hT K f (Sum.inl e)
          (M.intGeom_subset_of_mem_facetIntMortars he) σ₂ u₂ _ hw)
    · refine mortarL2Inner_add_left_congr (fun _ ↦ by
          simp only [twoFieldFacetFluxU_def, Pi.add_apply, evalPolyVec_add, Submodule.coe_add,
            twoFieldHDGFluxU_add])
        (integrable_mortar_fluxU_cont hB hC hT K f (Sum.inr e)
          (M.bdryGeom_subset_of_mem_facetBdryMortars he) σ₁ u₁ _ hw)
        (integrable_mortar_fluxU_cont hB hC hT K f (Sum.inr e)
          (M.bdryGeom_subset_of_mem_facetBdryMortars he) σ₂ u₂ _ hw)

private lemma twoFieldCellLocal2_add_right [Fintype IntMortar] [Fintype BdryMortar]
    (hB : IsCellwiseC1On M sys.Ω sys.B) (hC : IsCellwiseC1On M sys.Ω sys.C)
    (hT : ∀ K f, ContinuousOn (T K f) (M.cell K).closedSet) (K : Cell)
    (σ : PolyVec d (M.cellDeg K) mSigma) (u : PolyVec d (M.cellDeg K) mU)
    (uHat : TraceProductSpace M mU) (w₁ w₂ : PolyVec d (M.cellDeg K) mU) :
    twoFieldCellLocal2 M sys T K σ u uHat (w₁ + w₂) =
      twoFieldCellLocal2 M sys T K σ u uHat w₁ + twoFieldCellLocal2 M sys T K σ u uHat w₂ := by
  rw [twoFieldCellLocal2_def, twoFieldCellLocal2_def, twoFieldCellLocal2_def]
  refine neg_sum_add_add_eq (fun k ↦ ?_)
    (cellL2_G_add_right (M.cell K) (hB.cell_subset K) sys.Gus_meas sys.Gus_bdd sys.Guu_meas
      sys.Guu_bdd σ u w₁ w₂) ?_
  · rw [partialDeriv_evalPolyVec_add]
    exact cellL2Inner_add_right (M.cell K)
      ((continuousOn_matMul (continuousOn_transpose_field (hB.continuousOn_comp K k))
        (continuousOn_evalPolyVec _ σ)).add
        (continuousOn_matMul (hC.continuousOn_comp K k) (continuousOn_evalPolyVec _ u)))
      (continuousOn_partialDeriv_evalPolyVec (M.cell K) k w₁)
      (continuousOn_partialDeriv_evalPolyVec (M.cell K) k w₂)
  · refine cellFacetSumMortars_add M K (fun f e he ↦ ?_) (fun f e he ↦ ?_)
    · refine mortarL2Inner_add_right_congr (fun _ ↦ by simp only [evalPolyVec_add, Pi.add_apply])
        (integrable_mortar_fluxU_cont hB hC hT K f (Sum.inl e)
          (M.intGeom_subset_of_mem_facetIntMortars he) σ u _ (continuousOn_evalPolyVec _ w₁))
        (integrable_mortar_fluxU_cont hB hC hT K f (Sum.inl e)
          (M.intGeom_subset_of_mem_facetIntMortars he) σ u _ (continuousOn_evalPolyVec _ w₂))
    · refine mortarL2Inner_add_right_congr (fun _ ↦ by simp only [evalPolyVec_add, Pi.add_apply])
        (integrable_mortar_fluxU_cont hB hC hT K f (Sum.inr e)
          (M.bdryGeom_subset_of_mem_facetBdryMortars he) σ u _ (continuousOn_evalPolyVec _ w₁))
        (integrable_mortar_fluxU_cont hB hC hT K f (Sum.inr e)
          (M.bdryGeom_subset_of_mem_facetBdryMortars he) σ u _ (continuousOn_evalPolyVec _ w₂))

private lemma integrable_mortar_nrBdry
    (hB : IsCellwiseC1On M sys.Ω sys.B) (hC : IsCellwiseC1On M sys.Ω sys.C)
    (hT : ∀ K f, ContinuousOn (T K f) (M.cell K).closedSet)
    (hρ : ∀ e, M.bdryKind e ≠ .dirichlet → ContinuousOn (ρ e) (M.cell (M.bdryCell e)).closedSet)
    (e : BdryMortar) (he : M.bdryKind e ≠ .dirichlet)
    (σ : PolyVec d (M.cellDeg (M.bdryCell e)) mSigma) (u : PolyVec d (M.cellDeg (M.bdryCell e)) mU)
    (uHat wHat : M.TraceSpace (Sum.inr e) mU) :
    Integrable (fun x : M.mortarGeom (Sum.inr e) ↦
      (twoFieldFacetFluxU M sys T (M.bdryCell e) (M.bdryFacet e) σ u (uHat.1 x) x.1 -
        (ρ e x.1 • (1 : Matrix (Fin mU) (Fin mU) ℝ) +
          twoFieldNormalC sys ((M.cell (M.bdryCell e)).normal (M.bdryFacet e)) x.1) *ᵥ
          uHat.1 x) ⬝ᵥ wHat.1 x) (μHE[d - 1].comap Subtype.val) := by
  obtain ⟨pw, hpw⟩ := (M.mem_traceSpace_iff).1 wHat.2
  simp_rw [show wHat.1 = fun x ↦ evalPolyVec pw x.1 from funext fun x ↦ hpw x, sub_dotProduct]
  exact (integrable_mortar_fluxU_cont hB hC hT (M.bdryCell e) (M.bdryFacet e) (Sum.inr e)
      (M.bdryGeom_subset e) σ u uHat (continuousOn_evalPolyVec _ pw)).sub
    (integrable_mortar_trace_eval (M.bdryCell e) (M.bdryFacet e) (Sum.inr e) (M.bdryGeom_subset e)
      (((hρ e he).smul continuousOn_const).add (hC.continuousOn_normalFlux _ _))
      uHat (continuousOn_evalPolyVec _ pw))

private lemma twoFieldIntJumpTerm_add_left
    (hB : IsCellwiseC1On M sys.Ω sys.B) (hC : IsCellwiseC1On M sys.Ω sys.C)
    (hT : ∀ K f, ContinuousOn (T K f) (M.cell K).closedSet)
    (σ₁ σ₂ : VolumeSpace M mSigma) (u₁ u₂ : VolumeSpace M mU)
    (uHat₁ uHat₂ : TraceProductSpace M mU) (e : IntMortar) (wHat : M.TraceSpace (Sum.inl e) mU) :
    twoFieldIntJumpTerm M sys T (σ₁ + σ₂) (u₁ + u₂) (uHat₁ + uHat₂) e wHat =
      twoFieldIntJumpTerm M sys T σ₁ u₁ uHat₁ e wHat +
        twoFieldIntJumpTerm M sys T σ₂ u₂ uHat₂ e wHat := by
  simp only [twoFieldIntJumpTerm_def]
  exact mortarL2Inner_add_left_congr
    (fun _ ↦ by simp only [twoFieldFacetFluxU_def, Pi.add_apply, evalPolyVec_add,
      Submodule.coe_add, twoFieldHDGFluxU_add]; abel)
    (integrable_mortar_add_dot
      (integrable_mortar_fluxU_trace hB hC hT _ _ (Sum.inl e) (M.intGeom_subset_left e) _ _ _
        wHat)
      (integrable_mortar_fluxU_trace hB hC hT _ _ (Sum.inl e) (M.intGeom_subset_right e) _ _ _
        wHat))
    (integrable_mortar_add_dot
      (integrable_mortar_fluxU_trace hB hC hT _ _ (Sum.inl e) (M.intGeom_subset_left e) _ _ _
        wHat)
      (integrable_mortar_fluxU_trace hB hC hT _ _ (Sum.inl e) (M.intGeom_subset_right e) _ _ _
        wHat))

private lemma twoFieldIntJumpTerm_add_right
    (hB : IsCellwiseC1On M sys.Ω sys.B) (hC : IsCellwiseC1On M sys.Ω sys.C)
    (hT : ∀ K f, ContinuousOn (T K f) (M.cell K).closedSet)
    (σ : VolumeSpace M mSigma) (u : VolumeSpace M mU) (uHat : TraceProductSpace M mU)
    (e : IntMortar) (w₁ w₂ : M.TraceSpace (Sum.inl e) mU) :
    twoFieldIntJumpTerm M sys T σ u uHat e (w₁ + w₂) =
      twoFieldIntJumpTerm M sys T σ u uHat e w₁ + twoFieldIntJumpTerm M sys T σ u uHat e w₂ := by
  rw [twoFieldIntJumpTerm_def, twoFieldIntJumpTerm_def, twoFieldIntJumpTerm_def, Submodule.coe_add]
  exact mortarL2Inner_add_right_int
    (integrable_mortar_add_dot
      (integrable_mortar_fluxU_trace hB hC hT _ _ (Sum.inl e) (M.intGeom_subset_left e) _ _ _ w₁)
      (integrable_mortar_fluxU_trace hB hC hT _ _ (Sum.inl e) (M.intGeom_subset_right e) _ _ _
        w₁))
    (integrable_mortar_add_dot
      (integrable_mortar_fluxU_trace hB hC hT _ _ (Sum.inl e) (M.intGeom_subset_left e) _ _ _ w₂)
      (integrable_mortar_fluxU_trace hB hC hT _ _ (Sum.inl e) (M.intGeom_subset_right e) _ _ _
        w₂))

private lemma twoFieldNRBdryTerm_add_left
    (hB : IsCellwiseC1On M sys.Ω sys.B) (hC : IsCellwiseC1On M sys.Ω sys.C)
    (hT : ∀ K f, ContinuousOn (T K f) (M.cell K).closedSet)
    (hρ : ∀ e, M.bdryKind e ≠ .dirichlet → ContinuousOn (ρ e) (M.cell (M.bdryCell e)).closedSet)
    (σ₁ σ₂ : VolumeSpace M mSigma) (u₁ u₂ : VolumeSpace M mU)
    (uHat₁ uHat₂ : TraceProductSpace M mU) (e : BdryMortar) (he : M.bdryKind e ≠ .dirichlet)
    (wHat : M.TraceSpace (Sum.inr e) mU) :
    twoFieldNRBdryTerm M sys T ρ (σ₁ + σ₂) (u₁ + u₂) (uHat₁ + uHat₂) e wHat =
      twoFieldNRBdryTerm M sys T ρ σ₁ u₁ uHat₁ e wHat +
        twoFieldNRBdryTerm M sys T ρ σ₂ u₂ uHat₂ e wHat := by
  simp only [twoFieldNRBdryTerm_def]
  exact mortarL2Inner_add_left_congr
    (fun _ ↦ by simp only [twoFieldFacetFluxU_def, Pi.add_apply, evalPolyVec_add,
      Submodule.coe_add, twoFieldHDGFluxU_add, Matrix.mulVec_add]; abel)
    (integrable_mortar_nrBdry hB hC hT hρ e he (σ₁ _) (u₁ _) (uHat₁ _) wHat)
    (integrable_mortar_nrBdry hB hC hT hρ e he (σ₂ _) (u₂ _) (uHat₂ _) wHat)

private lemma twoFieldNRBdryTerm_add_right
    (hB : IsCellwiseC1On M sys.Ω sys.B) (hC : IsCellwiseC1On M sys.Ω sys.C)
    (hT : ∀ K f, ContinuousOn (T K f) (M.cell K).closedSet)
    (hρ : ∀ e, M.bdryKind e ≠ .dirichlet → ContinuousOn (ρ e) (M.cell (M.bdryCell e)).closedSet)
    (σ : VolumeSpace M mSigma) (u : VolumeSpace M mU) (uHat : TraceProductSpace M mU)
    (e : BdryMortar) (he : M.bdryKind e ≠ .dirichlet) (w₁ w₂ : M.TraceSpace (Sum.inr e) mU) :
    twoFieldNRBdryTerm M sys T ρ σ u uHat e (w₁ + w₂) =
      twoFieldNRBdryTerm M sys T ρ σ u uHat e w₁ + twoFieldNRBdryTerm M sys T ρ σ u uHat e w₂ := by
  rw [twoFieldNRBdryTerm_def, twoFieldNRBdryTerm_def, twoFieldNRBdryTerm_def, Submodule.coe_add]
  exact mortarL2Inner_add_right_int
    (integrable_mortar_nrBdry hB hC hT hρ e he (σ _) (u _) (uHat _) w₁)
    (integrable_mortar_nrBdry hB hC hT hρ e he (σ _) (u _) (uHat _) w₂)

end MeshVars

end BilinHelpers

/-- Global two-field $hp$-HDG bilinear form on `twoFieldPrimalSpace`. -/
def twoFieldPrimalBilin [Fintype Cell] [Fintype IntMortar] [Fintype BdryMortar]
    (M : MortarMesh d Cell IntMortar BdryMortar) (sys : TwoFieldFriedrichs d mSigma mU)
    (T : ∀ K : Cell, Fin (M.cell K).numFacets → EuclideanSpace ℝ (Fin d) →
      Matrix (Fin mU) (Fin mU) ℝ)
    (ρ : BdryMortar → EuclideanSpace ℝ (Fin d) → ℝ)
    (hB : IsCellwiseC1On M sys.Ω sys.B) (hC : IsCellwiseC1On M sys.Ω sys.C)
    (hT : ∀ K f, ContinuousOn (T K f) (M.cell K).closedSet)
    (hρ : ∀ e, M.bdryKind e ≠ .dirichlet → ContinuousOn (ρ e) (M.cell (M.bdryCell e)).closedSet) :
    LinearMap.BilinForm ℝ (twoFieldPrimalSpace M mSigma mU) where
  toFun z :=
    { toFun := twoFieldPrimalBilinFun M sys T ρ z
      map_add' := fun w₁ w₂ ↦ by
        simp only [twoFieldPrimalBilinFun_def, Prod.fst_add, Prod.snd_add, Pi.add_apply]
        refine primal_add_split
          ((Finset.sum_congr rfl fun K _ ↦ twoFieldCellLocal1_add_right hB K _ _ _ _ _).trans
            Finset.sum_add_distrib)
          ((Finset.sum_congr rfl fun K _ ↦ twoFieldCellLocal2_add_right hB hC hT K _ _ _ _ _).trans
            Finset.sum_add_distrib)
          ((Finset.sum_congr rfl fun e _ ↦
            twoFieldIntJumpTerm_add_right hB hC hT z.1 z.2.1 z.2.2 e _ _).trans
            Finset.sum_add_distrib)
          (sum_ite_zero_add _ fun e he ↦
            twoFieldNRBdryTerm_add_right hB hC hT hρ z.1 z.2.1 z.2.2 e he _ _)
          (sum_ite_add _ fun e _ ↦ by
            rw [Submodule.coe_add]
            exact mortarL2Inner_add_right M (Sum.inr e) (z.2.2 _).2 (w₁.2.2 _).2 (w₂.2.2 _).2)
      map_smul' := fun c w ↦ by
        rcases w with ⟨wσ, wu, wHat⟩
        simp only [RingHom.id_apply, twoFieldPrimalBilinFun_def, twoFieldCellLocal1_def,
          twoFieldCellLocal2_def, twoFieldIntJumpTerm_def, twoFieldNRBdryTerm_def,
          cellFacetSumMortars_def, MortarMesh.mortarL2Inner_def, Prod.smul_mk]
        simp_rw [Pi.smul_apply, partialDeriv_evalPolyVec_smul]
        simp only [evalPolyVec_smul, Pi.smul_apply, Submodule.coe_smul, cellL2Inner_smul_right,
          dotProduct_smul, integral_const_mul, smul_eq_mul, mul_add, mul_sub, mul_neg,
          Finset.mul_sum, apply_ite (c * ·), mul_zero] }
  map_add' z₁ z₂ := LinearMap.ext fun w ↦ by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, twoFieldPrimalBilinFun_def,
      Prod.fst_add, Prod.snd_add, Pi.add_apply]
    refine primal_add_split
      ((Finset.sum_congr rfl fun K _ ↦ twoFieldCellLocal1_add_left hB K _ _ _ _ _ _ _).trans
        Finset.sum_add_distrib)
      ((Finset.sum_congr rfl fun K _ ↦ twoFieldCellLocal2_add_left hB hC hT K _ _ _ _ _ _ _).trans
        Finset.sum_add_distrib)
      ((Finset.sum_congr rfl fun e _ ↦
        twoFieldIntJumpTerm_add_left hB hC hT z₁.1 z₂.1 z₁.2.1 z₂.2.1 z₁.2.2 z₂.2.2 e _).trans
        Finset.sum_add_distrib)
      (sum_ite_zero_add _ fun e he ↦
        twoFieldNRBdryTerm_add_left hB hC hT hρ z₁.1 z₂.1 z₁.2.1 z₂.2.1 z₁.2.2 z₂.2.2 e he _)
      (sum_ite_add _ fun e _ ↦ by
        rw [Submodule.coe_add]
        exact M.mortarL2Inner_add_left (Sum.inr e) (z₁.2.2 _).2 (z₂.2.2 _).2 (w.2.2 _).2)
  map_smul' c z := LinearMap.ext fun w ↦ by
    rcases z with ⟨σ, u, uHat⟩
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply,
      twoFieldPrimalBilinFun_def, twoFieldCellLocal1_def, twoFieldCellLocal2_def,
      twoFieldIntJumpTerm_def, twoFieldNRBdryTerm_def, cellFacetSumMortars_def,
      cellL2Inner_def, MortarMesh.mortarL2Inner_def, Prod.smul_mk, Pi.smul_apply,
      evalPolyVec_smul, Submodule.coe_smul, Matrix.mulVec_smul, twoFieldFacetFluxU_def,
      twoFieldHDGFluxU_smul, ← smul_add, ← smul_sub, smul_dotProduct, smul_eq_mul,
      integral_const_mul, mul_add, mul_sub, mul_neg, Finset.mul_sum, apply_ite (c * ·), mul_zero]

@[simp] theorem twoFieldPrimalBilin_apply [Fintype Cell] [Fintype IntMortar] [Fintype BdryMortar]
    (M : MortarMesh d Cell IntMortar BdryMortar) (sys : TwoFieldFriedrichs d mSigma mU)
    (T : ∀ K : Cell, Fin (M.cell K).numFacets → EuclideanSpace ℝ (Fin d) →
      Matrix (Fin mU) (Fin mU) ℝ)
    (ρ : BdryMortar → EuclideanSpace ℝ (Fin d) → ℝ)
    (hB : IsCellwiseC1On M sys.Ω sys.B) (hC : IsCellwiseC1On M sys.Ω sys.C)
    (hT : ∀ K f, ContinuousOn (T K f) (M.cell K).closedSet)
    (hρ : ∀ e, M.bdryKind e ≠ .dirichlet → ContinuousOn (ρ e) (M.cell (M.bdryCell e)).closedSet)
    (z w : twoFieldPrimalSpace M mSigma mU) :
    twoFieldPrimalBilin M sys T ρ hB hC hT hρ z w = twoFieldPrimalBilinFun M sys T ρ z w := by rfl

/-- Scalar right-hand side pairing for the global two-field $hp$-HDG scheme. -/
def twoFieldPrimalRhsFun [Fintype Cell] [Fintype BdryMortar]
    (M : MortarMesh d Cell IntMortar BdryMortar) (fσ : EuclideanSpace ℝ (Fin d) → Fin mSigma → ℝ)
    (fU gD gNR : EuclideanSpace ℝ (Fin d) → Fin mU → ℝ) (w : twoFieldPrimalSpace M mSigma mU) : ℝ :=
  (∑ K : Cell, cellL2Inner (M.cell K) fσ (evalPolyVec (w.1 K))) +
    (∑ K : Cell, cellL2Inner (M.cell K) fU (evalPolyVec (w.2.1 K))) -
    (∑ e : BdryMortar, if M.bdryKind e = .dirichlet then 0 else
      M.mortarL2Inner (Sum.inr e) (fun x ↦ gNR x.1) (w.2.2 (Sum.inr e)).1) +
    (∑ e : BdryMortar, if M.bdryKind e = .dirichlet then
      M.mortarL2Inner (Sum.inr e) (fun x ↦ gD x.1) (w.2.2 (Sum.inr e)).1 else 0)

theorem twoFieldPrimalRhsFun_def [Fintype Cell] [Fintype BdryMortar]
    (M : MortarMesh d Cell IntMortar BdryMortar) (fσ : EuclideanSpace ℝ (Fin d) → Fin mSigma → ℝ)
    (fU gD gNR : EuclideanSpace ℝ (Fin d) → Fin mU → ℝ) (w : twoFieldPrimalSpace M mSigma mU) :
    twoFieldPrimalRhsFun M fσ fU gD gNR w =
      (∑ K : Cell, cellL2Inner (M.cell K) fσ (evalPolyVec (w.1 K))) +
        (∑ K : Cell, cellL2Inner (M.cell K) fU (evalPolyVec (w.2.1 K))) -
        (∑ e : BdryMortar, if M.bdryKind e = .dirichlet then 0 else
          M.mortarL2Inner (Sum.inr e) (fun x ↦ gNR x.1) (w.2.2 (Sum.inr e)).1) +
        (∑ e : BdryMortar, if M.bdryKind e = .dirichlet then
          M.mortarL2Inner (Sum.inr e) (fun x ↦ gD x.1) (w.2.2 (Sum.inr e)).1 else 0) := by rfl

theorem twoFieldPrimalRhsFun_zero [Fintype Cell] [Fintype BdryMortar]
    (M : MortarMesh d Cell IntMortar BdryMortar) (w : twoFieldPrimalSpace M mSigma mU) :
    twoFieldPrimalRhsFun M 0 0 0 0 w = 0 := by
  simp only [twoFieldPrimalRhsFun_def, cellL2Inner_zero_left, Pi.zero_apply,
    mortarL2Inner_fun_zero_left, ite_self, Finset.sum_const_zero, add_zero, sub_zero]

private lemma integrable_mortar_bdry_trace {m : ℕ}
    (M : MortarMesh d Cell IntMortar BdryMortar) (e : BdryMortar)
    {g : EuclideanSpace ℝ (Fin d) → Fin m → ℝ}
    (hg : IntegrableOn g (M.bdryGeom e) μHE[d - 1]) (w : M.TraceSpace (Sum.inr e) m) :
    Integrable (fun x : M.mortarGeom (Sum.inr e) ↦ g x.1 ⬝ᵥ w.1 x)
      (μHE[d - 1].comap Subtype.val) := by
  obtain ⟨pw, hpw⟩ := (M.mem_traceSpace_iff).1 w.2
  have heq : (fun x : M.mortarGeom (Sum.inr e) ↦ g x.1 ⬝ᵥ w.1 x) =
      (fun x ↦ g x ⬝ᵥ evalPolyVec pw x) ∘ Subtype.val := by
    ext x; simp only [Function.comp_apply, hpw x]
  rw [heq, ← integrableOn_iff_comap_subtypeVal (M.mortarGeom_measurable (Sum.inr e))]
  exact integrableOn_dot_of_integrableOn (M.bdryGeom_measurable e)
    (fun _ hx ↦ (M.cell (M.bdryCell e)).facet_subset_closedSet _ (M.bdryGeom_subset e hx))
    hg (contDiff_evalPolyVec (n := 0) pw).continuous

/-- Global right-hand side linear functional `twoFieldPrimalRhs` (`Module.Dual ℝ`). -/
def twoFieldPrimalRhs [Fintype Cell] [Fintype BdryMortar]
    (M : MortarMesh d Cell IntMortar BdryMortar) (fσ : EuclideanSpace ℝ (Fin d) → Fin mSigma → ℝ)
    (fU gD gNR : EuclideanSpace ℝ (Fin d) → Fin mU → ℝ)
    (hfσ : ∀ K : Cell, IntegrableOn fσ (M.cell K).openSet)
    (hfU : ∀ K : Cell, IntegrableOn fU (M.cell K).openSet)
    (hgD : ∀ e : BdryMortar, M.bdryKind e = .dirichlet → IntegrableOn gD (M.bdryGeom e) μHE[d - 1])
    (hgNR : ∀ e : BdryMortar, M.bdryKind e ≠ .dirichlet →
      IntegrableOn gNR (M.bdryGeom e) μHE[d - 1]) :
    Module.Dual ℝ (twoFieldPrimalSpace M mSigma mU) where
  toFun := twoFieldPrimalRhsFun M fσ fU gD gNR
  map_add' w₁ w₂ := by
    have hc : ∀ {m} (K : Cell) (f : EuclideanSpace ℝ (Fin d) → Fin m → ℝ)
        (hf : IntegrableOn f (M.cell K).openSet) (a b : PolyVec d (M.cellDeg K) m),
        cellL2Inner (M.cell K) f (evalPolyVec (a + b)) =
          cellL2Inner (M.cell K) f (evalPolyVec a) + cellL2Inner (M.cell K) f (evalPolyVec b) :=
      fun K f hf a b ↦ by
        rw [evalPolyVec_add]
        exact cellL2Inner_add_right_int (M.cell K)
          (integrableOn_dot_of_integrableOn (M.cell K).isOpen_openSet.measurableSet
            (M.cell K).openSet_subset_closedSet hf (contDiff_evalPolyVec (n := 0) a).continuous)
          (integrableOn_dot_of_integrableOn (M.cell K).isOpen_openSet.measurableSet
            (M.cell K).openSet_subset_closedSet hf (contDiff_evalPolyVec (n := 0) b).continuous)
    simp only [twoFieldPrimalRhsFun_def, Prod.fst_add, Prod.snd_add, Pi.add_apply]
    rw [Finset.sum_congr rfl fun K _ ↦ hc K fσ (hfσ K) (w₁.1 K) (w₂.1 K),
      Finset.sum_congr rfl fun K _ ↦ hc K fU (hfU K) (w₁.2.1 K) (w₂.2.1 K),
      sum_ite_zero_add (b := fun e ↦ M.mortarL2Inner _ (fun x ↦ gNR x.1) (w₁.2.2 _).1)
        (c := fun e ↦ M.mortarL2Inner _ (fun x ↦ gNR x.1) (w₂.2.2 _).1) _ fun e he ↦ by
          rw [Submodule.coe_add]
          exact mortarL2Inner_add_right_int
            (integrable_mortar_bdry_trace M e (hgNR e he) (w₁.2.2 (Sum.inr e)))
            (integrable_mortar_bdry_trace M e (hgNR e he) (w₂.2.2 (Sum.inr e))),
      sum_ite_add (b := fun e ↦ M.mortarL2Inner _ (fun x ↦ gD x.1) (w₁.2.2 _).1)
        (c := fun e ↦ M.mortarL2Inner _ (fun x ↦ gD x.1) (w₂.2.2 _).1) _ fun e he ↦ by
          rw [Submodule.coe_add]
          exact mortarL2Inner_add_right_int
            (integrable_mortar_bdry_trace M e (hgD e he) (w₁.2.2 (Sum.inr e)))
            (integrable_mortar_bdry_trace M e (hgD e he) (w₂.2.2 (Sum.inr e))),
      Finset.sum_add_distrib, Finset.sum_add_distrib]; ring
  map_smul' c w := by
    rcases w with ⟨wσ, wu, wHat⟩
    simp only [RingHom.id_apply, twoFieldPrimalRhsFun_def, Prod.smul_mk, Pi.smul_apply,
      evalPolyVec_smul, Submodule.coe_smul, cellL2Inner_smul_right, mortarL2Inner_smul_right,
      smul_eq_mul, mul_add, mul_sub, Finset.mul_sum, apply_ite (c * ·), mul_zero]

@[simp] theorem twoFieldPrimalRhs_apply [Fintype Cell] [Fintype BdryMortar]
    (M : MortarMesh d Cell IntMortar BdryMortar) (fσ : EuclideanSpace ℝ (Fin d) → Fin mSigma → ℝ)
    (fU gD gNR : EuclideanSpace ℝ (Fin d) → Fin mU → ℝ)
    (hfσ : ∀ K : Cell, IntegrableOn fσ (M.cell K).openSet)
    (hfU : ∀ K : Cell, IntegrableOn fU (M.cell K).openSet)
    (hgD : ∀ e : BdryMortar, M.bdryKind e = .dirichlet → IntegrableOn gD (M.bdryGeom e) μHE[d - 1])
    (hgNR : ∀ e : BdryMortar, M.bdryKind e ≠ .dirichlet →
      IntegrableOn gNR (M.bdryGeom e) μHE[d - 1])
    (w : twoFieldPrimalSpace M mSigma mU) :
    twoFieldPrimalRhs M fσ fU gD gNR hfσ hfU hgD hgNR w =
      twoFieldPrimalRhsFun M fσ fU gD gNR w := by rfl

/-- **Variational equivalence**: solving the global primal pairing for all test functions
`(wσ, wu, wHat)` is equivalent to solving the elementwise local equations, the interior flux jump
equation, the Neumann/Robin boundary equation, and the Dirichlet trace equation. -/
theorem twoFieldPrimalBilin_iff_equations [Fintype Cell] [Fintype IntMortar] [Fintype BdryMortar]
    (M : MortarMesh d Cell IntMortar BdryMortar) (sys : TwoFieldFriedrichs d mSigma mU)
    (T : ∀ K : Cell, Fin (M.cell K).numFacets → EuclideanSpace ℝ (Fin d) →
      Matrix (Fin mU) (Fin mU) ℝ)
    (ρ : BdryMortar → EuclideanSpace ℝ (Fin d) → ℝ)
    (fσ : EuclideanSpace ℝ (Fin d) → Fin mSigma → ℝ)
    (fU gD gNR : EuclideanSpace ℝ (Fin d) → Fin mU → ℝ)
    (σ : VolumeSpace M mSigma) (u : VolumeSpace M mU) (uHat : TraceProductSpace M mU) :
    (∀ w : twoFieldPrimalSpace M mSigma mU,
      twoFieldPrimalBilinFun M sys T ρ (σ, u, uHat) w = twoFieldPrimalRhsFun M fσ fU gD gNR w) ↔
      (∀ K : Cell, ∀ wσ : PolyVec d (M.cellDeg K) mSigma,
        twoFieldCellLocal1 M sys K (σ K) (u K) uHat wσ =
          cellL2Inner (M.cell K) fσ (evalPolyVec wσ)) ∧
      (∀ K : Cell, ∀ wu : PolyVec d (M.cellDeg K) mU,
        twoFieldCellLocal2 M sys T K (σ K) (u K) uHat wu =
          cellL2Inner (M.cell K) fU (evalPolyVec wu)) ∧
      (∀ e : IntMortar, ∀ wHat : M.TraceSpace (Sum.inl e) mU,
        twoFieldIntJumpTerm M sys T σ u uHat e wHat = 0) ∧
      (∀ e : BdryMortar, M.bdryKind e ≠ .dirichlet → ∀ wHat : M.TraceSpace (Sum.inr e) mU,
        twoFieldNRBdryTerm M sys T ρ σ u uHat e wHat =
          M.mortarL2Inner (Sum.inr e) (fun x ↦ gNR x.1) wHat.1) ∧
      (∀ e : BdryMortar, M.bdryKind e = .dirichlet → ∀ wHat : M.TraceSpace (Sum.inr e) mU,
        M.mortarL2Inner (Sum.inr e) (uHat (Sum.inr e)).1 wHat.1 =
          M.mortarL2Inner (Sum.inr e) (fun x ↦ gD x.1) wHat.1) := by
  classical
  have hz1 : ∀ K, twoFieldCellLocal1 M sys K (σ K) (u K) uHat 0 = 0 := fun K ↦
    twoFieldCellLocal1_zero_right M sys K (σ K) (u K) uHat
  have hz2 : ∀ K, twoFieldCellLocal2 M sys T K (σ K) (u K) uHat 0 = 0 := fun K ↦
    twoFieldCellLocal2_zero_right M sys T K (σ K) (u K) uHat
  have hzI : ∀ e, twoFieldIntJumpTerm M sys T σ u uHat e 0 = 0 := fun e ↦
    M.mortarL2Inner_zero_right (Sum.inl e) _
  have hzNR : ∀ e, twoFieldNRBdryTerm M sys T ρ σ u uHat e 0 = 0 := fun e ↦
    M.mortarL2Inner_zero_right (Sum.inr e) _
  have hBdryTest : ∀ (e : BdryMortar) (wHat : M.TraceSpace (Sum.inr e) mU),
      twoFieldPrimalBilinFun M sys T ρ (σ, u, uHat) (0, 0, Pi.single (Sum.inr e) wHat) =
      twoFieldPrimalRhsFun M fσ fU gD gNR (0, 0, Pi.single (Sum.inr e) wHat) →
      (if M.bdryKind e = .dirichlet then
          M.mortarL2Inner (Sum.inr e) (uHat (Sum.inr e)).1 wHat.1
        else -twoFieldNRBdryTerm M sys T ρ σ u uHat e wHat) =
      if M.bdryKind e = .dirichlet then M.mortarL2Inner (Sum.inr e) (fun x ↦ gD x.1) wHat.1
        else -M.mortarL2Inner (Sum.inr e) (fun x ↦ gNR x.1) wHat.1 := by
    intro e wHat h0
    let wT : TraceProductSpace M mU := Pi.single (Sum.inr e) wHat
    change twoFieldPrimalBilinFun M sys T ρ (σ, u, uHat) (0, 0, wT) =
      twoFieldPrimalRhsFun M fσ fU gD gNR (0, 0, wT) at h0
    have hI0 : ∀ e' : IntMortar, wT (Sum.inl e') = 0 := fun e' ↦ by
      dsimp only [wT]; exact Pi.single_eq_of_ne (by simp : Sum.inl e' ≠ Sum.inr e) wHat
    simp only [twoFieldPrimalBilinFun_def, twoFieldPrimalRhsFun_def, Pi.zero_apply, hz1, hz2,
      hI0, hzI, evalPolyVec_zero, cellL2Inner_zero_right, Finset.sum_const_zero, add_zero,
      sub_zero, zero_sub] at h0
    have hs : ∀ (g : ∀ e' : BdryMortar, M.TraceSpace (Sum.inr e') mU → ℝ),
        (∀ e', g e' 0 = 0) →
        ∑ e' : BdryMortar, g e' (wT (Sum.inr e')) = g e wHat := fun g hg0 ↦ by
      rw [Finset.sum_eq_single e (fun e' _ hne ↦ by
        simp [wT, Pi.single_eq_of_ne (Sum.inr_injective.ne hne), hg0])
        (fun hm ↦ absurd (Finset.mem_univ e) hm)]
      simp [wT, Pi.single_eq_same]
    have hsNR := hs (fun e' v ↦ if M.bdryKind e' = .dirichlet then 0 else
        twoFieldNRBdryTerm M sys T ρ σ u uHat e' v) (fun _ ↦ by simp [hzNR])
    have hsDL := hs (fun e' v ↦ if M.bdryKind e' = .dirichlet then
        M.mortarL2Inner (Sum.inr e') (uHat (Sum.inr e')).1 v.1 else 0) (fun e' ↦ by
      by_cases h : M.bdryKind e' = .dirichlet <;>
        [simp only [h, ↓reduceIte, Submodule.coe_zero, M.mortarL2Inner_zero_right]; simp [h]])
    have hsRN := hs (fun e' v ↦ if M.bdryKind e' = .dirichlet then 0 else
        M.mortarL2Inner (Sum.inr e') (fun x ↦ gNR x.1) v.1) (fun e' ↦ by
      by_cases h : M.bdryKind e' = .dirichlet <;>
        [simp [h]; simp only [h, ↓reduceIte, Submodule.coe_zero, M.mortarL2Inner_zero_right]])
    have hsRD := hs (fun e' v ↦ if M.bdryKind e' = .dirichlet then
        M.mortarL2Inner (Sum.inr e') (fun x ↦ gD x.1) v.1 else 0) (fun e' ↦ by
      by_cases h : M.bdryKind e' = .dirichlet <;>
        [simp only [h, ↓reduceIte, Submodule.coe_zero, M.mortarL2Inner_zero_right]; simp [h]])
    rw [hsNR, hsDL, hsRN, hsRD] at h0
    by_cases he : M.bdryKind e = .dirichlet <;> simp only [he, ↓reduceIte] at h0 ⊢ <;> linarith
  constructor
  · intro h
    refine ⟨fun K wσ ↦ ?_, fun K wu ↦ ?_, fun e wHat ↦ ?_, fun e he wHat ↦ ?_, fun e he wHat ↦ ?_⟩
    · have h0 := h (Pi.single K wσ, 0, 0)
      simp only [twoFieldPrimalBilinFun_def, twoFieldPrimalRhsFun_def, Pi.zero_apply, hz2, hzI,
        hzNR, Submodule.coe_zero, M.mortarL2Inner_zero_right, ite_self, evalPolyVec_zero,
        cellL2Inner_zero_right, Finset.sum_const_zero, add_zero, sub_zero] at h0
      rw [Finset.sum_eq_single K (fun _ _ hne ↦ by simp [Pi.single_eq_of_ne hne, hz1])
          (fun hm ↦ absurd (Finset.mem_univ K) hm),
        Finset.sum_eq_single K (fun _ _ hne ↦ by simp [Pi.single_eq_of_ne hne])
          (fun hm ↦ absurd (Finset.mem_univ K) hm)] at h0
      simpa [Pi.single_eq_same] using h0
    · have h0 := h (0, Pi.single K wu, 0)
      simp only [twoFieldPrimalBilinFun_def, twoFieldPrimalRhsFun_def, Pi.zero_apply, hz1, hzI,
        hzNR, Submodule.coe_zero, M.mortarL2Inner_zero_right, ite_self, evalPolyVec_zero,
        cellL2Inner_zero_right, Finset.sum_const_zero, zero_add, add_zero, sub_zero] at h0
      rw [Finset.sum_eq_single K (fun _ _ hne ↦ by simp [Pi.single_eq_of_ne hne, hz2])
          (fun hm ↦ absurd (Finset.mem_univ K) hm),
        Finset.sum_eq_single K (fun _ _ hne ↦ by simp [Pi.single_eq_of_ne hne])
          (fun hm ↦ absurd (Finset.mem_univ K) hm)] at h0
      simpa [Pi.single_eq_same] using h0
    · let wT : TraceProductSpace M mU := Pi.single (Sum.inl e) wHat
      have h0 := h (0, 0, wT)
      have hB0 : ∀ e' : BdryMortar, wT (Sum.inr e') = 0 := fun e' ↦ by
        dsimp only [wT]; exact Pi.single_eq_of_ne (by simp : Sum.inr e' ≠ Sum.inl e) wHat
      simp only [twoFieldPrimalBilinFun_def, twoFieldPrimalRhsFun_def, Pi.zero_apply, hz1, hz2,
        hB0, hzNR, Submodule.coe_zero, M.mortarL2Inner_zero_right, ite_self, evalPolyVec_zero,
        cellL2Inner_zero_right, Finset.sum_const_zero, add_zero, sub_zero] at h0
      rw [Finset.sum_eq_single e (fun _ _ hne ↦ by
        simp [wT, Pi.single_eq_of_ne (Sum.inl_injective.ne hne), hzI])
        (fun hm ↦ absurd (Finset.mem_univ e) hm)] at h0
      simpa [wT, Pi.single_eq_same] using h0
    · have h0 := hBdryTest e wHat (h _)
      simp only [he, ↓reduceIte] at h0; linarith
    · have h0 := hBdryTest e wHat (h _)
      simpa only [he, ↓reduceIte] using h0
  · rintro ⟨h1, h2, hI, hNR, hD⟩ w
    simp only [twoFieldPrimalBilinFun_def, twoFieldPrimalRhsFun_def]
    rw [Finset.sum_congr rfl fun K _ ↦ h1 K (w.1 K),
      Finset.sum_congr rfl fun K _ ↦ h2 K (w.2.1 K),
      Finset.sum_congr rfl fun e _ ↦ hI e (w.2.2 (Sum.inl e)),
      Finset.sum_const_zero, sub_zero]
    refine congrArg₂ (· + ·) (congrArg₂ (· - ·) rfl (Finset.sum_congr rfl fun e _ ↦ ?_))
      (Finset.sum_congr rfl fun e _ ↦ ?_)
    · by_cases he : M.bdryKind e = .dirichlet <;> simp [he, hNR]
    · by_cases he : M.bdryKind e = .dirichlet <;> simp [he, hD]

end PrimalSystem

end Papers.arxiv_2304_03690

end
