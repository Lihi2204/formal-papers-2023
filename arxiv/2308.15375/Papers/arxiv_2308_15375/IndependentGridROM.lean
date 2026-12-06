/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph M. Coale, Dmitriy Y. Anistratov, "A
   Reduced-Order Model for Nonlinear Radiative Transfer Problems Based on Moment Equations and
   POD-Petrov-Galerkin Projection of the Normalized Boltzmann Transport Equation",
   arXiv:2308.15375, https://arxiv.org/abs/2308.15375, DOI:
   https://doi.org/10.1016/j.jcp.2024.113044. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2308_15375.ROMCoupling

/-!
# Independent-Grid $\mathbf{\Phi}$ Coupling and Nested Outer–Inner Loops (Algorithms 1 & 2)

This module formalizes in Lean with standard Lean axioms the independent-grid zeroth-moment
coupling, full $p = (X + X_f) G$ high-order snapshot extraction, and nested outer–inner iteration
structure for both the ROM (Algorithm 1) and FOM (Algorithm 2) of Coale and Anistratov
(`arXiv:2308.15375v1`, Sections 6 and 8):

1. **Independent-Grid $\mathbf{\Phi}$ Coupling (Section 6, lines 1062–1084; Section 8)**:
   allows the high-order normalized Boltzmann transport equation (NBTE) grid zeroth moments
   $(\boldsymbol{\phi}_{ho}^{n-1}, \boldsymbol{\phi}_{ho}^n)$ (`φ_nbte_prev`, `φ_nbte_curr`) to
   differ from the low-order finite-volume cell energies $c E_{fv,g,i}$, formalizing the coupled
   time-step predicate `SatisfiesROMTimeStepWithPhi`, closed-form outer Petrov–Galerkin NBTE solve
   `romNBTEUpdateWithPhi` (with definitional unfolding `romNBTEUpdateWithPhi_def` and reduction
   `romNBTEUpdate_eq_romNBTEUpdateWithPhi`), outer iteration transition `IsROMOuterStepWithPhi`,
   consistent-grid equivalence `satisfiesROMTimeStepWithPhi_eq_consistent`, and exact FOM–ROM
   reproduction and uniqueness on $\mathrm{range}(\mathbf{U}_k)$
   (`independentGrid_rom_reproduces_fom_of_mem_podRange`).
2. **Algorithm 1 Inner-Iteration State & Nested Fixed-Point Theory (Algorithm 1,
   lines 1278–1308)**: formalizes the inner-loop iterate `ROMInnerState`
   $(\boldsymbol{\varphi}_{h,g}^{n(p,s)}, \hat{\boldsymbol{\varphi}}_h^{n(p,s)}, T^{n(p,s)})$
   and single inner Picard/Newton step `IsROMInnerStep` (solving multigroup FV LOQD
   Eq. (102) at $T_{\mathrm{in}}$ for `state_out.fvUnknowns`, followed by coupled
   effective grey FV LOQD Eq. (103), grey MEB Eq. (104), and Stefan–Boltzmann
   at `(state_out.fvUnknowns, state_out.temp)` for `(state_out.greyUnknowns, state_out.temp)`),
   proves `isROMInnerStep_consistentFixedPoint_iff_satisfiesLowOrderFVStep` and
   `satisfiesLowOrderFVStep_of_isROMInnerStep_fixedPoint_of_uniqueGrey`, and establishes
   `satisfiesROMTimeStep_of_fixedPoint_isROMInnerStep` and
   `satisfiesROMTimeStep_of_fixedPoint_isROMInnerStep_of_uniqueGrey`.
3. **Full $p = (X + X_f) G$ High-Order Snapshot Matrix $\mathbf{\Phi}$ (Section 6, lines 877
   and 1079)**: formalizes `fullPhiSnapshotMatrix`, cell- and face-moment extractors
   `fullPhiCellMoments` and `fullPhiFaceMoments`, history packer `packFullPhiHistory`, and
   `romNBTEUpdateWithPhi_fromFullPhi` showing how the outer NBTE solve extracts cell moments at
   `(n_prev, n_curr)`.
4. **Algorithm 2 FOM Outer Iteration & Fixed-Point Theory (Algorithm 2,
   lines 1329–1366)**: formalizes `FOMOuterState`, outer iteration step `IsFOMOuterStep`, and
   fixed-point equivalences `satisfiesFOMTimeStep_iff_fixedPoint_isFOMOuterStep` and
   `satisfiesFOMTimeStep_of_fixedPoint_isROMInnerStep`.

## Main declarations

- Independent-grid $\mathbf{\Phi}$ coupling & ROM outer step:
  `Papers.arxiv_2308_15375.SatisfiesROMTimeStepWithPhi`,
  `Papers.arxiv_2308_15375.romNBTEUpdateWithPhi`,
  `Papers.arxiv_2308_15375.romNBTEUpdateWithPhi_def`,
  `Papers.arxiv_2308_15375.romNBTEUpdate_eq_romNBTEUpdateWithPhi`,
  `Papers.arxiv_2308_15375.IsROMOuterStepWithPhi`,
  `Papers.arxiv_2308_15375.satisfiesROMTimeStepWithPhi_eq_consistent`,
  `Papers.arxiv_2308_15375.independentGrid_rom_reproduces_fom_of_mem_podRange`.
- Algorithm 1 inner iteration & nested fixed points:
  `Papers.arxiv_2308_15375.ROMInnerState`, `Papers.arxiv_2308_15375.IsROMInnerStep`,
  `Papers.arxiv_2308_15375.isROMInnerStep_consistentFixedPoint_iff_satisfiesLowOrderFVStep`,
  `Papers.arxiv_2308_15375.satisfiesLowOrderFVStep_of_isROMInnerStep_fixedPoint_of_uniqueGrey`,
  `Papers.arxiv_2308_15375.satisfiesROMTimeStep_of_fixedPoint_isROMInnerStep`,
  `Papers.arxiv_2308_15375.satisfiesROMTimeStep_of_fixedPoint_isROMInnerStep_of_uniqueGrey`.
- Full $p = G (X + X_f)$ high-order snapshot matrix $\mathbf{\Phi}$:
  `Papers.arxiv_2308_15375.fullPhiSnapshotMatrix`,
  `Papers.arxiv_2308_15375.fullPhiSnapshotMatrix_def`,
  `Papers.arxiv_2308_15375.fullPhiSnapshotMatrix_apply`,
  `Papers.arxiv_2308_15375.fullPhiCellMoments`, `Papers.arxiv_2308_15375.fullPhiCellMoments_def`,
  `Papers.arxiv_2308_15375.fullPhiCellMoments_apply`,
  `Papers.arxiv_2308_15375.fullPhiFaceMoments`, `Papers.arxiv_2308_15375.fullPhiFaceMoments_def`,
  `Papers.arxiv_2308_15375.fullPhiFaceMoments_apply`, `Papers.arxiv_2308_15375.packFullPhiHistory`,
  `Papers.arxiv_2308_15375.fullPhiCellMoments_fullPhiSnapshotMatrix_pack`,
  `Papers.arxiv_2308_15375.fullPhiFaceMoments_fullPhiSnapshotMatrix_pack`,
  `Papers.arxiv_2308_15375.romNBTEUpdateWithPhi_fromFullPhi`,
  `Papers.arxiv_2308_15375.romNBTEUpdateWithPhi_fromPackedFullPhi`.
- Algorithm 2 FOM outer iteration & fixed points:
  `Papers.arxiv_2308_15375.FOMOuterState`, `Papers.arxiv_2308_15375.IsFOMOuterStep`,
  `Papers.arxiv_2308_15375.satisfiesFOMTimeStep_iff_fixedPoint_isFOMOuterStep`,
  `Papers.arxiv_2308_15375.satisfiesFOMTimeStep_of_fixedPoint_isROMInnerStep`.
- Non-degenerate intended-domain witness:
  `Papers.arxiv_2308_15375.exists_nontrivial_independentGrid_rom_and_fom_witness`.

## Source correspondence

- `jmc-dya-nbte-podpg-Arxiv.tex` (`arXiv:2308.15375v1`):
  - Section 6 (lines 875–878 and 1062–1084): independent-grid
    zeroth-moment normalization $\boldsymbol{\phi}_{ho}$ and full $p = (X + X_f) G$ snapshot
    matrix $\mathbf{\Phi} = [\boldsymbol{\phi}_h^1 \dots \boldsymbol{\phi}_h^N]$.
  - Section 8 (lines 1278–1308): inner-iteration loop
    $p \to p + 1$ inside outer step $s$ coupling multigroup FV LOQD (Eq. (102)),
    effective grey FV LOQD (Eq. (103)), and effective grey MEB (Eq. (104)).
  - Section 8 (Algorithm 2, lines 1329–1366): full-order coupled outer–inner FOM
    iteration solving unprojected discrete NBTE (Eq. (67)) and low-order FV system.
-/

public section
noncomputable section

namespace Papers.arxiv_2308_15375

open scoped InnerProductSpace Matrix

section IndependentGridAndInnerLoop

/-- Coupled discrete ROM time-step hierarchy with independent-grid zeroth-moment normalization
`\boldsymbol{\phi}_{ho}` (`φ_nbte_prev`, `φ_nbte_curr`, Section 6, lines 1062–1084) in the NBTE
and low-order FV unknowns `(U_fv_prev, U_fv_curr)` in the multigroup/grey LOQD + MEB system. -/
structure SatisfiesROMTimeStepWithPhi {G M Nx Ny k : ℕ} (mesh : CornerCellMesh (Nx * Ny) 4)
    (c aR dt dx dy : ℝ) (w : Fin M → ℝ) (Ω : Fin M → EuclideanSpace ℝ (Fin 3))
    (κ_fn B_fn : Fin G → ℝ → ℝ)
    (I_inPlus I_inMinus : Fin G → Fin M → Fin (Nx * Ny) → Fin 4 → ℝ)
    (W : Matrix (Fin G × Fin M × Fin (Nx * Ny) × Fin 4)
      (Fin G × Fin M × Fin (Nx * Ny) × Fin 4) ℝ)
    (U_k : Matrix (Fin G × Fin M × Fin (Nx * Ny) × Fin 4) (Fin k) ℝ)
    (Ibar_prev : (Fin G × Fin M × Fin (Nx * Ny) × Fin 4) → ℝ)
    (φ_nbte_prev φ_nbte_curr : Fin G → Fin (Nx * Ny) → ℝ)
    (T_prev T_curr : Fin (Nx * Ny) → ℝ) (ε : ℝ → ℝ)
    (U_fv_prev U_fv_curr : Fin G → Fin (Nx * Ny) → FVCellUnknowns)
    (Λ : Fin k → ℝ) : Prop where
  /-- Petrov–Galerkin projected NBTE normalized by `φ_nbte_prev`,
  `φ_nbte_curr` and evaluated at `T_curr`. -/
  nbte_proj :
    let κ := fun g i ↦ κ_fn g (T_curr i)
    let B := fun g i ↦ B_fn g (T_curr i)
    let Ω₂ := fun m ↦ projDir2D (Ω m)
    let T_h := scbTimeMatrix (G := G) (M := M) mesh c dt
    let Tbar_h := nbteTimePrevMatrix (G := G) (M := M) mesh c dt φ_nbte_prev φ_nbte_curr
    let Lbar_h := nbteTransportMatrix mesh Ω₂ κ φ_nbte_curr
    let Qbar_h :=
      nbteSourceVec mesh Ω₂ κ (normCellPlanck φ_nbte_curr B) φ_nbte_curr I_inPlus I_inMinus
    SatisfiesProjectedNBTE W (pgTestMatrix T_h Lbar_h U_k) T_h Tbar_h Lbar_h Qbar_h Ibar_prev U_k Λ
  /-- Coupled low-order 2D FV multilevel system closed by POD Eddington & boundary expansions. -/
  lowOrder :
    SatisfiesLowOrderFVStep c aR dt dx dy κ_fn B_fn U_fv_prev U_fv_curr
      (fvEddingtonGridOfCorner (fun g i α ↦ podEddingtonExpansion w Ω U_k Λ g i α))
      (fvBoundaryGridOfPod w Ω U_k Λ) (fvInflowGridOfCorner w Ω I_inPlus I_inMinus)
      T_prev T_curr ε

/-- Closed-form Petrov–Galerkin NBTE outer solve driven by independent-grid zeroth moments
`(φ_nbte_prev, φ_nbte_in)` and temperature estimate `T_in`. -/
@[expose] noncomputable def romNBTEUpdateWithPhi {G M Nx Ny k : ℕ}
    (mesh : CornerCellMesh (Nx * Ny) 4)
    (c dt : ℝ) (Ω : Fin M → EuclideanSpace ℝ (Fin 3)) (κ_fn B_fn : Fin G → ℝ → ℝ)
    (I_inPlus I_inMinus : Fin G → Fin M → Fin (Nx * Ny) → Fin 4 → ℝ)
    (W : Matrix (Fin G × Fin M × Fin (Nx * Ny) × Fin 4)
      (Fin G × Fin M × Fin (Nx * Ny) × Fin 4) ℝ)
    (U_k : Matrix (Fin G × Fin M × Fin (Nx * Ny) × Fin 4) (Fin k) ℝ)
    (Ibar_prev : (Fin G × Fin M × Fin (Nx * Ny) × Fin 4) → ℝ)
    (φ_nbte_prev φ_nbte_in : Fin G → Fin (Nx * Ny) → ℝ)
    (T_in : Fin (Nx * Ny) → ℝ) : Fin k → ℝ :=
  let κ := fun g i ↦ κ_fn g (T_in i)
  let B := fun g i ↦ B_fn g (T_in i)
  let Ω₂ := fun m ↦ projDir2D (Ω m)
  let T_h := scbTimeMatrix (G := G) (M := M) mesh c dt
  let Tbar_h := nbteTimePrevMatrix (G := G) (M := M) mesh c dt φ_nbte_prev φ_nbte_in
  let Lbar_h := nbteTransportMatrix mesh Ω₂ κ φ_nbte_in
  let Qbar_h :=
    nbteSourceVec mesh Ω₂ κ (normCellPlanck φ_nbte_in B) φ_nbte_in I_inPlus I_inMinus
  pgOptimalCoords W T_h Tbar_h Lbar_h Qbar_h Ibar_prev U_k

theorem romNBTEUpdateWithPhi_def {G M Nx Ny k : ℕ} (mesh : CornerCellMesh (Nx * Ny) 4)
    (c dt : ℝ) (Ω : Fin M → EuclideanSpace ℝ (Fin 3)) (κ_fn B_fn : Fin G → ℝ → ℝ)
    (I_inPlus I_inMinus : Fin G → Fin M → Fin (Nx * Ny) → Fin 4 → ℝ)
    (W : Matrix (Fin G × Fin M × Fin (Nx * Ny) × Fin 4)
      (Fin G × Fin M × Fin (Nx * Ny) × Fin 4) ℝ)
    (U_k : Matrix (Fin G × Fin M × Fin (Nx * Ny) × Fin 4) (Fin k) ℝ)
    (Ibar_prev : (Fin G × Fin M × Fin (Nx * Ny) × Fin 4) → ℝ)
    (φ_nbte_prev φ_nbte_in : Fin G → Fin (Nx * Ny) → ℝ)
    (T_in : Fin (Nx * Ny) → ℝ) :
    romNBTEUpdateWithPhi mesh c dt Ω κ_fn B_fn I_inPlus I_inMinus W U_k Ibar_prev
        φ_nbte_prev φ_nbte_in T_in =
      pgOptimalCoords W (scbTimeMatrix (G := G) (M := M) mesh c dt)
        (nbteTimePrevMatrix (G := G) (M := M) mesh c dt φ_nbte_prev φ_nbte_in)
        (nbteTransportMatrix mesh (fun m ↦ projDir2D (Ω m)) (fun g i ↦ κ_fn g (T_in i))
          φ_nbte_in)
        (nbteSourceVec mesh (fun m ↦ projDir2D (Ω m)) (fun g i ↦ κ_fn g (T_in i))
          (normCellPlanck φ_nbte_in (fun g i ↦ B_fn g (T_in i))) φ_nbte_in
          I_inPlus I_inMinus)
        Ibar_prev U_k := by rfl

/-- When `φ_nbte_prev = c E_{fv,prev}` and `φ_nbte_in = c E_{fv,in}`, `romNBTEUpdateWithPhi`
reduces identically to `romNBTEUpdate`. -/
theorem romNBTEUpdate_eq_romNBTEUpdateWithPhi {G M Nx Ny k : ℕ}
    (mesh : CornerCellMesh (Nx * Ny) 4) (c dt : ℝ) (Ω : Fin M → EuclideanSpace ℝ (Fin 3))
    (κ_fn B_fn : Fin G → ℝ → ℝ)
    (I_inPlus I_inMinus : Fin G → Fin M → Fin (Nx * Ny) → Fin 4 → ℝ)
    (W : Matrix (Fin G × Fin M × Fin (Nx * Ny) × Fin 4)
      (Fin G × Fin M × Fin (Nx * Ny) × Fin 4) ℝ)
    (U_k : Matrix (Fin G × Fin M × Fin (Nx * Ny) × Fin 4) (Fin k) ℝ)
    (Ibar_prev : (Fin G × Fin M × Fin (Nx * Ny) × Fin 4) → ℝ)
    (U_fv_prev U_fv_in : Fin G → Fin (Nx * Ny) → FVCellUnknowns)
    (T_in : Fin (Nx * Ny) → ℝ) :
    romNBTEUpdate mesh c dt Ω κ_fn B_fn I_inPlus I_inMinus W U_k Ibar_prev
        U_fv_prev U_fv_in T_in =
      romNBTEUpdateWithPhi mesh c dt Ω κ_fn B_fn I_inPlus I_inMinus W U_k Ibar_prev
        (fun g i ↦ c * (U_fv_prev g i).energyCell)
        (fun g i ↦ c * (U_fv_in g i).energyCell) T_in := by rfl

/-- Outer iteration step `s` of **Algorithm 1** using independent-grid
high-order zeroth moments `(φ_nbte_prev, φ_nbte_curr)` in the projected NBTE solve. -/
def IsROMOuterStepWithPhi {G M Nx Ny k : ℕ} (mesh : CornerCellMesh (Nx * Ny) 4)
    (c aR dt dx dy : ℝ) (w : Fin M → ℝ) (Ω : Fin M → EuclideanSpace ℝ (Fin 3))
    (κ_fn B_fn : Fin G → ℝ → ℝ)
    (I_inPlus I_inMinus : Fin G → Fin M → Fin (Nx * Ny) → Fin 4 → ℝ)
    (W : Matrix (Fin G × Fin M × Fin (Nx * Ny) × Fin 4)
      (Fin G × Fin M × Fin (Nx * Ny) × Fin 4) ℝ)
    (U_k : Matrix (Fin G × Fin M × Fin (Nx * Ny) × Fin 4) (Fin k) ℝ)
    (Ibar_prev : (Fin G × Fin M × Fin (Nx * Ny) × Fin 4) → ℝ)
    (φ_nbte_prev φ_nbte_curr : Fin G → Fin (Nx * Ny) → ℝ)
    (T_prev : Fin (Nx * Ny) → ℝ) (U_fv_prev : Fin G → Fin (Nx * Ny) → FVCellUnknowns)
    (ε : ℝ → ℝ) (s : ℕ) (state_in state_out : ROMOuterState G Nx Ny k) : Prop :=
  (if s = 0 then state_out.coords = state_in.coords
   else
     let κ := fun g i ↦ κ_fn g (state_in.temp i)
     let B := fun g i ↦ B_fn g (state_in.temp i)
     let Ω₂ := fun m ↦ projDir2D (Ω m)
     let T_h := scbTimeMatrix (G := G) (M := M) mesh c dt
     let Tbar_h := nbteTimePrevMatrix (G := G) (M := M) mesh c dt φ_nbte_prev φ_nbte_curr
     let Lbar_h := nbteTransportMatrix mesh Ω₂ κ φ_nbte_curr
     let Qbar_h :=
       nbteSourceVec mesh Ω₂ κ (normCellPlanck φ_nbte_curr B) φ_nbte_curr I_inPlus I_inMinus
     SatisfiesProjectedNBTE W (pgTestMatrix T_h Lbar_h U_k) T_h Tbar_h Lbar_h Qbar_h
       Ibar_prev U_k state_out.coords) ∧
  SatisfiesLowOrderFVStep c aR dt dx dy κ_fn B_fn U_fv_prev state_out.fvUnknowns
    (fvEddingtonGridOfCorner (fun g i α ↦ podEddingtonExpansion w Ω U_k state_out.coords g i α))
    (fvBoundaryGridOfPod w Ω U_k state_out.coords) (fvInflowGridOfCorner w Ω I_inPlus I_inMinus)
    T_prev state_out.temp ε

/-- Inner-iteration state
`(\boldsymbol{\varphi}_{h,g}^{n(p,s)}, \hat{\boldsymbol{\varphi}}_h^{n(p+1,s)}, T^{n(p+1,s)})`
inside outer iteration `s` of **Algorithm 1 (lines 1278–1308)**. -/
@[ext]
structure ROMInnerState (G Nx Ny : ℕ) where
  /-- Multigroup 2D FV radiation energy and flux grid unknowns
  `\boldsymbol{\varphi}_{h,g}^{n(p,s)}`. -/
  fvUnknowns : Fin G → Fin (Nx * Ny) → FVCellUnknowns
  /-- Effective grey 2D FV radiation energy and flux grid unknowns
  `\hat{\boldsymbol{\varphi}}_h^{n(p,s)}`. -/
  greyUnknowns : Fin (Nx * Ny) → FVCellUnknowns
  /-- Cell-average material temperature estimate `T^{n(p,s)}`. -/
  temp : Fin (Nx * Ny) → ℝ

/-- One inner iteration `p → p + 1` of **Algorithm 1 (lines 1286–1306)**
for fixed outer Eddington tensor `F_ed_s`, boundary factor `β_s`, and inflow `F_in_fv`:
1. Evaluates `\kappa(T_{\mathrm{in}})` and `B(T_{\mathrm{in}})` and solves the multigroup FV LOQD
   system (Eq. (102)) for `state_out.fvUnknowns`;
2. Forms spectrum-averaged grey opacities and closures from `(state_out.fvUnknowns, state_out.temp)`
   and solves the coupled effective grey FV LOQD (Eq. (103)), effective grey MEB
   (Eq. (104)), and Stefan–Boltzmann consistency for
   `(state_out.greyUnknowns, state_out.temp)`. -/
def IsROMInnerStep {G Nx Ny : ℕ} (c aR dt dx dy : ℝ)
    (κ_fn B_fn : Fin G → ℝ → ℝ) (U_fv_prev : Fin G → Fin (Nx * Ny) → FVCellUnknowns)
    (F_ed_s : Fin G → Fin (Nx * Ny) → FVEddingtonGrid)
    (β_s : Fin G → Fin (Nx * Ny) → FVBoundaryGrid)
    (F_in_fv : Fin G → Fin (Nx * Ny) → FVInflowGrid)
    (T_prev : Fin (Nx * Ny) → ℝ) (ε : ℝ → ℝ)
    (state_in state_out : ROMInnerState G Nx Ny) : Prop :=
  SatisfiesMultigroupFVLOQD Nx Ny c dt dx dy
      (fun g i ↦ κ_fn g (state_in.temp i)) (fun g i ↦ B_fn g (state_in.temp i))
      U_fv_prev state_out.fvUnknowns F_ed_s β_s F_in_fv ∧
    (∀ i : Fin (Nx * Ny),
      4 * Real.pi * ∑ g : Fin G, B_fn g (state_out.temp i) = c * aR * state_out.temp i ^ 4) ∧
    (let κ_out := fun g i ↦ κ_fn g (state_out.temp i)
     let B_out := fun g i ↦ B_fn g (state_out.temp i)
     let U_grey_prev := fun i ↦ sumFVCellUnknowns (fun g ↦ U_fv_prev g i)
     let κFxL := fvGreyOpacityFlux κ_out (fun g i ↦ (state_out.fvUnknowns g i).fluxXL)
     let κFxR := fvGreyOpacityFlux κ_out (fun g i ↦ (state_out.fvUnknowns g i).fluxXR)
     let κFyB := fvGreyOpacityFlux κ_out (fun g i ↦ (state_out.fvUnknowns g i).fluxYB)
     let κFyT := fvGreyOpacityFlux κ_out (fun g i ↦ (state_out.fvUnknowns g i).fluxYT)
     SatisfiesGreyFVLOQD Nx Ny c dt dx dy
       (fvGreyOpacityE κ_out state_out.fvUnknowns) (fvGreyOpacityB κ_out B_out)
       κFxL κFxR κFyB κFyT
       (fvGreyCompensation κ_out κFxL (fun g i ↦ (state_out.fvUnknowns g i).fluxXL)
         state_out.fvUnknowns)
       (fvGreyCompensation κ_out κFxR (fun g i ↦ (state_out.fvUnknowns g i).fluxXR)
         state_out.fvUnknowns)
       (fvGreyCompensation κ_out κFyB (fun g i ↦ (state_out.fvUnknowns g i).fluxYB)
         state_out.fvUnknowns)
       (fvGreyCompensation κ_out κFyT (fun g i ↦ (state_out.fvUnknowns g i).fluxYT)
         state_out.fvUnknowns)
       U_grey_prev state_out.greyUnknowns (fvGreyEddingtonGrid state_out.fvUnknowns F_ed_s)
       (fvGreyBoundaryGrid state_out.fvUnknowns β_s) (fvGreyInflowGrid F_in_fv)
       (fun i ↦ ∑ g, B_out g i) ∧
     SatisfiesDiscreteGreyMEBOp dt (fun T i ↦ ε (T i))
       (fun φ i ↦ c * fvGreyOpacityE κ_out state_out.fvUnknowns i * φ (i, 0))
       (fun i ↦ -(c * fvGreyOpacityB κ_out B_out i * aR * state_out.temp i ^ 4))
       T_prev state_out.temp (fvMomentState state_out.greyUnknowns))

/-- **Consistent-Grid Reduction (`\boldsymbol{\phi}_{ho} = \boldsymbol{\phi}_{lo}`)**: when the
NBTE normalization moments equal `c * (U_fv_prev g i).energyCell` and
`c * (U_fv_curr g i).energyCell`, `SatisfiesROMTimeStepWithPhi` coincides with
`SatisfiesROMTimeStep`. -/
theorem satisfiesROMTimeStepWithPhi_eq_consistent {G M Nx Ny k : ℕ}
    (mesh : CornerCellMesh (Nx * Ny) 4) (c aR dt dx dy : ℝ) (w : Fin M → ℝ)
    (Ω : Fin M → EuclideanSpace ℝ (Fin 3)) (κ_fn B_fn : Fin G → ℝ → ℝ)
    (I_inPlus I_inMinus : Fin G → Fin M → Fin (Nx * Ny) → Fin 4 → ℝ)
    (W : Matrix (Fin G × Fin M × Fin (Nx * Ny) × Fin 4)
      (Fin G × Fin M × Fin (Nx * Ny) × Fin 4) ℝ)
    (U_k : Matrix (Fin G × Fin M × Fin (Nx * Ny) × Fin 4) (Fin k) ℝ)
    (Ibar_prev : (Fin G × Fin M × Fin (Nx * Ny) × Fin 4) → ℝ)
    (T_prev T_curr : Fin (Nx * Ny) → ℝ) (ε : ℝ → ℝ)
    (U_fv_prev U_fv_curr : Fin G → Fin (Nx * Ny) → FVCellUnknowns)
    (Λ : Fin k → ℝ) :
    SatisfiesROMTimeStepWithPhi mesh c aR dt dx dy w Ω κ_fn B_fn I_inPlus I_inMinus W U_k
        Ibar_prev (fun g i ↦ c * (U_fv_prev g i).energyCell)
        (fun g i ↦ c * (U_fv_curr g i).energyCell) T_prev T_curr ε U_fv_prev U_fv_curr Λ ↔
      SatisfiesROMTimeStep mesh c aR dt dx dy w Ω κ_fn B_fn I_inPlus I_inMinus W U_k
        Ibar_prev T_prev T_curr ε U_fv_prev U_fv_curr Λ :=
  ⟨fun h ↦ ⟨h.nbte_proj, h.lowOrder⟩, fun h ↦ ⟨h.nbte_proj, h.lowOrder⟩⟩

/-- **Independent-Grid FOM–ROM Exactness and Uniqueness on `range(U_k)`**: even when the
low-order FV zeroth moments `c * (U_fv g i).energyCell` differ from the high-order grid moments
`(φ_nbte_prev, φ_nbte_curr)` (Section 6, lines 1062–1084), if the FOM satisfies the discrete NBTE
with `(φ_nbte_prev, φ_nbte_curr)` and the low-order FV hierarchy with `(U_fv_prev, U_fv_curr)`,
and `Ibar_curr = U_k *ᵥ Λ`, then `Λ` is the unique solution of `SatisfiesROMTimeStepWithPhi`,
gives zero NBTE residual, and reproduces the exact Eddington tensor and boundary factor. -/
theorem independentGrid_rom_reproduces_fom_of_mem_podRange {G M Nx Ny k : ℕ}
    (mesh : CornerCellMesh (Nx * Ny) 4) {c aR dt dx dy : ℝ} {w : Fin M → ℝ}
    {Ω : Fin M → EuclideanSpace ℝ (Fin 3)} (nΓ : Fin (Nx * Ny) → Fin 4 → EuclideanSpace ℝ (Fin 3))
    {κ_fn B_fn : Fin G → ℝ → ℝ}
    {I_inPlus I_inMinus : Fin G → Fin M → Fin (Nx * Ny) → Fin 4 → ℝ}
    {W : Matrix (Fin G × Fin M × Fin (Nx * Ny) × Fin 4)
      (Fin G × Fin M × Fin (Nx * Ny) × Fin 4) ℝ}
    (hW : W.PosDef)
    {U_k : Matrix (Fin G × Fin M × Fin (Nx * Ny) × Fin 4) (Fin k) ℝ}
    (hU : Matrix.IsQOrthonormal W U_k)
    {Ibar_prev Ibar_curr : (Fin G × Fin M × Fin (Nx * Ny) × Fin 4) → ℝ}
    {φ_nbte_prev φ_nbte_curr : Fin G → Fin (Nx * Ny) → ℝ}
    {T_prev T_curr : Fin (Nx * Ny) → ℝ} {ε : ℝ → ℝ}
    {U_fv_prev U_fv_curr : Fin G → Fin (Nx * Ny) → FVCellUnknowns}
    (hTL : IsUnit (scbTimeMatrix (G := G) (M := M) mesh c dt +
      nbteTransportMatrix mesh (fun m ↦ projDir2D (Ω m))
        (fun g i ↦ κ_fn g (T_curr i)) φ_nbte_curr))
    (hfom_nbte : SatisfiesDiscreteNBTEOp mesh c dt (fun m ↦ projDir2D (Ω m))
      (fun g i ↦ κ_fn g (T_curr i))
      (normCellPlanck φ_nbte_curr (fun g i ↦ B_fn g (T_curr i)))
      φ_nbte_prev φ_nbte_curr I_inPlus I_inMinus Ibar_prev Ibar_curr)
    (hfom_lo : SatisfiesLowOrderFVStep c aR dt dx dy κ_fn B_fn U_fv_prev U_fv_curr
      (fvEddingtonGridOfCorner (fun g i α ↦ discreteEddingtonOp w Ω Ibar_curr g i α))
      (fvBoundaryGridOfHo w Ω Ibar_curr) (fvInflowGridOfCorner w Ω I_inPlus I_inMinus)
      T_prev T_curr ε)
    {Λ : Fin k → ℝ} (hmem : Ibar_curr = U_k *ᵥ Λ) :
    let κ := fun g i ↦ κ_fn g (T_curr i)
    let B := fun g i ↦ B_fn g (T_curr i)
    let Ω₂ := fun m ↦ projDir2D (Ω m)
    let T_h := scbTimeMatrix (G := G) (M := M) mesh c dt
    let Tbar_h := nbteTimePrevMatrix (G := G) (M := M) mesh c dt φ_nbte_prev φ_nbte_curr
    let Lbar_h := nbteTransportMatrix mesh Ω₂ κ φ_nbte_curr
    let Qbar_h :=
      nbteSourceVec mesh Ω₂ κ (normCellPlanck φ_nbte_curr B) φ_nbte_curr I_inPlus I_inMinus
    SatisfiesROMTimeStepWithPhi mesh c aR dt dx dy w Ω κ_fn B_fn I_inPlus I_inMinus W U_k
        Ibar_prev φ_nbte_prev φ_nbte_curr T_prev T_curr ε U_fv_prev U_fv_curr Λ ∧
      nbteResidual T_h Tbar_h Lbar_h Qbar_h Ibar_prev (U_k *ᵥ Λ) = 0 ∧
      (∀ g i α, podEddingtonExpansion w Ω U_k Λ g i α =
        discreteEddingtonOp w Ω Ibar_curr g i α) ∧
      (∀ g i α, podBoundaryExpansion w Ω nΓ U_k Λ g i α =
        discreteBoundaryFactorOp w Ω nΓ Ibar_curr g i α) ∧
      (∀ Λ' : Fin k → ℝ,
        SatisfiesProjectedNBTE W (pgTestMatrix T_h Lbar_h U_k)
          T_h Tbar_h Lbar_h Qbar_h Ibar_prev U_k Λ' → Λ' = Λ) ∧
      (∀ Λ' : Fin k → ℝ,
        SatisfiesROMTimeStepWithPhi mesh c aR dt dx dy w Ω κ_fn B_fn I_inPlus I_inMinus W U_k
          Ibar_prev φ_nbte_prev φ_nbte_curr T_prev T_curr ε U_fv_prev U_fv_curr Λ' → Λ' = Λ) := by
  intro κ B Ω₂ T_h Tbar_h Lbar_h Qbar_h
  have hres0 : nbteResidual T_h Tbar_h Lbar_h Qbar_h Ibar_prev (U_k *ᵥ Λ) = 0 := by
    rw [← hmem, nbteResidual_scb_eq_zero_iff]; exact hfom_nbte
  have hproj : SatisfiesProjectedNBTE W (pgTestMatrix T_h Lbar_h U_k)
      T_h Tbar_h Lbar_h Qbar_h Ibar_prev U_k Λ := by
    rw [satisfiesProjectedNBTE_iff, hres0, Matrix.mulVec_zero]
  have hlo : SatisfiesLowOrderFVStep c aR dt dx dy κ_fn B_fn U_fv_prev U_fv_curr
      (fvEddingtonGridOfCorner (fun g i α ↦ podEddingtonExpansion w Ω U_k Λ g i α))
      (fvBoundaryGridOfPod w Ω U_k Λ) (fvInflowGridOfCorner w Ω I_inPlus I_inMinus)
      T_prev T_curr ε := by
    have hed_eq :
        fvEddingtonGridOfCorner (fun g i α ↦ podEddingtonExpansion w Ω U_k Λ g i α) =
          fvEddingtonGridOfCorner (fun g i α ↦ discreteEddingtonOp w Ω Ibar_curr g i α) :=
      congrArg fvEddingtonGridOfCorner
        (funext fun g ↦ funext fun i ↦ funext fun α ↦
          (podClosure_exact_of_mem_range w Ω nΓ U_k hmem g i α).1)
    have hbf_eq := fvBoundaryGridOfPod_eq_fvBoundaryGridOfHo_of_mem_range w Ω U_k hmem
    rw [hed_eq, hbf_eq]; exact hfom_lo
  have huniq_proj : ∀ Λ' : Fin k → ℝ,
      SatisfiesProjectedNBTE W (pgTestMatrix T_h Lbar_h U_k)
        T_h Tbar_h Lbar_h Qbar_h Ibar_prev U_k Λ' → Λ' = Λ := fun Λ' hΛ' ↦
    ((existsUnique_satisfiesProjectedNBTE Tbar_h Qbar_h Ibar_prev hW hTL hU).unique hΛ' hproj)
  refine ⟨⟨hproj, hlo⟩, hres0,
    fun g i α ↦ (podClosure_exact_of_mem_range w Ω nΓ U_k hmem g i α).1,
    fun g i α ↦ (podClosure_exact_of_mem_range w Ω nΓ U_k hmem g i α).2,
    huniq_proj, fun Λ' hΛ' ↦ huniq_proj Λ' hΛ'.nbte_proj⟩

/-- **Consistent Inner-Loop Fixed-Point Characterization**: when an inner state
`inner = ⟨U_fv, U_grey, T⟩` satisfies `U_grey = ∑_g U_{fv,g}`, `inner` is a fixed point of
`IsROMInnerStep` if and only if `(U_fv, T)` satisfies the coupled low-order FV multilevel system
`SatisfiesLowOrderFVStep`. -/
theorem isROMInnerStep_consistentFixedPoint_iff_satisfiesLowOrderFVStep {G Nx Ny : ℕ}
    (c aR dt dx dy : ℝ) (κ_fn B_fn : Fin G → ℝ → ℝ)
    (U_fv_prev : Fin G → Fin (Nx * Ny) → FVCellUnknowns)
    (F_ed_s : Fin G → Fin (Nx * Ny) → FVEddingtonGrid)
    (β_s : Fin G → Fin (Nx * Ny) → FVBoundaryGrid)
    (F_in_fv : Fin G → Fin (Nx * Ny) → FVInflowGrid)
    (T_prev : Fin (Nx * Ny) → ℝ) (ε : ℝ → ℝ) (inner : ROMInnerState G Nx Ny)
    (hgrey : inner.greyUnknowns = fun i ↦ sumFVCellUnknowns (fun g ↦ inner.fvUnknowns g i)) :
    IsROMInnerStep c aR dt dx dy κ_fn B_fn U_fv_prev F_ed_s β_s F_in_fv T_prev ε
        inner inner ↔
      SatisfiesLowOrderFVStep c aR dt dx dy κ_fn B_fn U_fv_prev inner.fvUnknowns
        F_ed_s β_s F_in_fv T_prev inner.temp ε := by
  constructor
  · rintro ⟨hml, hsb, hglo, hmeb⟩; rw [hgrey] at hglo hmeb; exact ⟨hsb, hml, hglo, hmeb⟩
  · intro h; refine ⟨h.fv_mloqd, h.planck_sb, ?_, ?_⟩
    · rw [hgrey]; exact h.fv_gloqd
    · rw [hgrey]; exact h.grey_meb

/-- **Automatic Multigroup–Grey Consistency & Low-Order Satisfaction at an Inner Fixed Point**:
if `inner = ⟨U_fv, U_grey, T⟩` is a fixed point of `IsROMInnerStep` with nonzero group-summed
cell/face radiation energies and nonzero cell Planckian sums, and the Stage-2 effective grey
FV LOQD problem admits a unique solution, then
`U_grey = fun i ↦ sumFVCellUnknowns (fun g ↦ U_fv g i)` and `(U_fv, T)` satisfies
`SatisfiesLowOrderFVStep`. -/
theorem satisfiesLowOrderFVStep_of_isROMInnerStep_fixedPoint_of_uniqueGrey {G Nx Ny : ℕ}
    (c aR dt dx dy : ℝ) (κ_fn B_fn : Fin G → ℝ → ℝ)
    (U_fv_prev : Fin G → Fin (Nx * Ny) → FVCellUnknowns)
    (F_ed_s : Fin G → Fin (Nx * Ny) → FVEddingtonGrid)
    (β_s : Fin G → Fin (Nx * Ny) → FVBoundaryGrid)
    (F_in_fv : Fin G → Fin (Nx * Ny) → FVInflowGrid)
    (T_prev : Fin (Nx * Ny) → ℝ) (ε : ℝ → ℝ) (inner : ROMInnerState G Nx Ny)
    (hinner : IsROMInnerStep c aR dt dx dy κ_fn B_fn U_fv_prev F_ed_s β_s F_in_fv T_prev ε
      inner inner)
    (hEc : ∀ i, (sumFVCellUnknowns (fun g ↦ inner.fvUnknowns g i)).energyCell ≠ 0)
    (hEL : ∀ i, (sumFVCellUnknowns (fun g ↦ inner.fvUnknowns g i)).energyL ≠ 0)
    (hER : ∀ i, (sumFVCellUnknowns (fun g ↦ inner.fvUnknowns g i)).energyR ≠ 0)
    (hEB : ∀ i, (sumFVCellUnknowns (fun g ↦ inner.fvUnknowns g i)).energyB ≠ 0)
    (hET : ∀ i, (sumFVCellUnknowns (fun g ↦ inner.fvUnknowns g i)).energyT ≠ 0)
    (hB : ∀ i, ∑ g : Fin G, B_fn g (inner.temp i) ≠ 0)
    (huniq :
      let κ_out := fun g i ↦ κ_fn g (inner.temp i)
      let B_out := fun g i ↦ B_fn g (inner.temp i)
      let U_grey_prev := fun i ↦ sumFVCellUnknowns (fun g ↦ U_fv_prev g i)
      let κFxL := fvGreyOpacityFlux κ_out (fun g i ↦ (inner.fvUnknowns g i).fluxXL)
      let κFxR := fvGreyOpacityFlux κ_out (fun g i ↦ (inner.fvUnknowns g i).fluxXR)
      let κFyB := fvGreyOpacityFlux κ_out (fun g i ↦ (inner.fvUnknowns g i).fluxYB)
      let κFyT := fvGreyOpacityFlux κ_out (fun g i ↦ (inner.fvUnknowns g i).fluxYT)
      ∃! U_grey : Fin (Nx * Ny) → FVCellUnknowns,
        SatisfiesGreyFVLOQD Nx Ny c dt dx dy
          (fvGreyOpacityE κ_out inner.fvUnknowns) (fvGreyOpacityB κ_out B_out)
          κFxL κFxR κFyB κFyT
          (fvGreyCompensation κ_out κFxL (fun g i ↦ (inner.fvUnknowns g i).fluxXL)
            inner.fvUnknowns)
          (fvGreyCompensation κ_out κFxR (fun g i ↦ (inner.fvUnknowns g i).fluxXR)
            inner.fvUnknowns)
          (fvGreyCompensation κ_out κFyB (fun g i ↦ (inner.fvUnknowns g i).fluxYB)
            inner.fvUnknowns)
          (fvGreyCompensation κ_out κFyT (fun g i ↦ (inner.fvUnknowns g i).fluxYT)
            inner.fvUnknowns)
          U_grey_prev U_grey (fvGreyEddingtonGrid inner.fvUnknowns F_ed_s)
          (fvGreyBoundaryGrid inner.fvUnknowns β_s) (fvGreyInflowGrid F_in_fv)
          (fun i ↦ ∑ g, B_out g i)) :
    inner.greyUnknowns = (fun i ↦ sumFVCellUnknowns (fun g ↦ inner.fvUnknowns g i)) ∧
      SatisfiesLowOrderFVStep c aR dt dx dy κ_fn B_fn U_fv_prev inner.fvUnknowns
        F_ed_s β_s F_in_fv T_prev inner.temp ε := by
  rcases hinner with ⟨hml, hsb, hglo, hmeb⟩
  let κ_out := fun g i ↦ κ_fn g (inner.temp i)
  have hsum_glo := satisfiesGreyFVLOQD_of_multigroup hml hEc hEL hER hEB hET hB
    (fvGreyOpacityFlux κ_out (fun g i ↦ (inner.fvUnknowns g i).fluxXL))
    (fvGreyOpacityFlux κ_out (fun g i ↦ (inner.fvUnknowns g i).fluxXR))
    (fvGreyOpacityFlux κ_out (fun g i ↦ (inner.fvUnknowns g i).fluxYB))
    (fvGreyOpacityFlux κ_out (fun g i ↦ (inner.fvUnknowns g i).fluxYT))
  have hgrey : inner.greyUnknowns = fun i ↦ sumFVCellUnknowns (fun g ↦ inner.fvUnknowns g i) :=
    huniq.unique hglo hsum_glo
  exact ⟨hgrey, (isROMInnerStep_consistentFixedPoint_iff_satisfiesLowOrderFVStep c aR dt dx dy
    κ_fn B_fn U_fv_prev F_ed_s β_s F_in_fv T_prev ε inner hgrey).mp ⟨hml, hsb, hglo, hmeb⟩⟩

/-- **Nested Outer–Inner Fixed-Point Theorem for Algorithm 1**: if
`Λ = romNBTEUpdateWithPhi ...` and `inner = ⟨U_fv, U_grey, T⟩` is a fixed point of
`IsROMInnerStep` evaluated at the POD closures generated by `Λ` with `U_grey = ∑_g U_{fv,g}`,
then `⟨Λ, U_fv, T⟩` satisfies the coupled independent-grid ROM step
`SatisfiesROMTimeStepWithPhi` (and, when `φ_nbte = c E_fv`, the consistent-grid ROM step
`SatisfiesROMTimeStep`). -/
theorem satisfiesROMTimeStep_of_fixedPoint_isROMInnerStep {G M Nx Ny k : ℕ}
    (mesh : CornerCellMesh (Nx * Ny) 4) (c aR dt dx dy : ℝ) (w : Fin M → ℝ)
    (Ω : Fin M → EuclideanSpace ℝ (Fin 3)) (κ_fn B_fn : Fin G → ℝ → ℝ)
    (I_inPlus I_inMinus : Fin G → Fin M → Fin (Nx * Ny) → Fin 4 → ℝ)
    {W : Matrix (Fin G × Fin M × Fin (Nx * Ny) × Fin 4)
      (Fin G × Fin M × Fin (Nx * Ny) × Fin 4) ℝ} (hW : W.PosDef)
    {U_k : Matrix (Fin G × Fin M × Fin (Nx * Ny) × Fin 4) (Fin k) ℝ}
    (hU : Matrix.IsQOrthonormal W U_k)
    (Ibar_prev : (Fin G × Fin M × Fin (Nx * Ny) × Fin 4) → ℝ)
    (φ_nbte_prev φ_nbte_curr : Fin G → Fin (Nx * Ny) → ℝ)
    (T_prev : Fin (Nx * Ny) → ℝ) (U_fv_prev : Fin G → Fin (Nx * Ny) → FVCellUnknowns)
    (ε : ℝ → ℝ) (Λ : Fin k → ℝ) (inner : ROMInnerState G Nx Ny)
    (hTL : IsUnit (scbTimeMatrix (G := G) (M := M) mesh c dt +
      nbteTransportMatrix mesh (fun m ↦ projDir2D (Ω m))
        (fun g i ↦ κ_fn g (inner.temp i)) φ_nbte_curr))
    (houter : Λ = romNBTEUpdateWithPhi mesh c dt Ω κ_fn B_fn I_inPlus I_inMinus W U_k Ibar_prev
      φ_nbte_prev φ_nbte_curr inner.temp)
    (hinner : IsROMInnerStep c aR dt dx dy κ_fn B_fn U_fv_prev
      (fvEddingtonGridOfCorner (fun g i α ↦ podEddingtonExpansion w Ω U_k Λ g i α))
      (fvBoundaryGridOfPod w Ω U_k Λ) (fvInflowGridOfCorner w Ω I_inPlus I_inMinus)
      T_prev ε inner inner)
    (hgrey : inner.greyUnknowns = fun i ↦ sumFVCellUnknowns (fun g ↦ inner.fvUnknowns g i)) :
    SatisfiesROMTimeStepWithPhi mesh c aR dt dx dy w Ω κ_fn B_fn I_inPlus I_inMinus W U_k
        Ibar_prev φ_nbte_prev φ_nbte_curr T_prev inner.temp ε U_fv_prev inner.fvUnknowns Λ := by
  have hG := isUnit_pgReducedMatrix_of_isUnit_of_isQOrthonormal hW hTL hU
  have hproj : SatisfiesProjectedNBTE W
      (pgTestMatrix (scbTimeMatrix (G := G) (M := M) mesh c dt)
        (nbteTransportMatrix mesh (fun m ↦ projDir2D (Ω m))
          (fun g i ↦ κ_fn g (inner.temp i)) φ_nbte_curr) U_k)
      (scbTimeMatrix (G := G) (M := M) mesh c dt)
      (nbteTimePrevMatrix (G := G) (M := M) mesh c dt φ_nbte_prev φ_nbte_curr)
      (nbteTransportMatrix mesh (fun m ↦ projDir2D (Ω m))
        (fun g i ↦ κ_fn g (inner.temp i)) φ_nbte_curr)
      (nbteSourceVec mesh (fun m ↦ projDir2D (Ω m)) (fun g i ↦ κ_fn g (inner.temp i))
        (normCellPlanck φ_nbte_curr (fun g i ↦ B_fn g (inner.temp i))) φ_nbte_curr
        I_inPlus I_inMinus)
      Ibar_prev U_k Λ :=
    (satisfiesProjectedNBTE_iff_eq_pgOptimalCoords _ _ _ hG Λ).mpr houter
  have hlo := (isROMInnerStep_consistentFixedPoint_iff_satisfiesLowOrderFVStep c aR dt dx dy
    κ_fn B_fn U_fv_prev _ _ _ T_prev ε inner hgrey).mp hinner
  exact ⟨hproj, hlo⟩

/-- **Nested Outer–Inner Fixed-Point Theorem for Algorithm 1 via Stage-2 Uniqueness**: derives
`inner.greyUnknowns = ∑_g inner.fvUnknowns g` automatically from nonzero cell/face energy and
Planckian denominators together with Stage-2 `SatisfiesGreyFVLOQD` uniqueness. -/
theorem satisfiesROMTimeStep_of_fixedPoint_isROMInnerStep_of_uniqueGrey {G M Nx Ny k : ℕ}
    (mesh : CornerCellMesh (Nx * Ny) 4) (c aR dt dx dy : ℝ) (w : Fin M → ℝ)
    (Ω : Fin M → EuclideanSpace ℝ (Fin 3)) (κ_fn B_fn : Fin G → ℝ → ℝ)
    (I_inPlus I_inMinus : Fin G → Fin M → Fin (Nx * Ny) → Fin 4 → ℝ)
    {W : Matrix (Fin G × Fin M × Fin (Nx * Ny) × Fin 4)
      (Fin G × Fin M × Fin (Nx * Ny) × Fin 4) ℝ} (hW : W.PosDef)
    {U_k : Matrix (Fin G × Fin M × Fin (Nx * Ny) × Fin 4) (Fin k) ℝ}
    (hU : Matrix.IsQOrthonormal W U_k)
    (Ibar_prev : (Fin G × Fin M × Fin (Nx * Ny) × Fin 4) → ℝ)
    (φ_nbte_prev φ_nbte_curr : Fin G → Fin (Nx * Ny) → ℝ)
    (T_prev : Fin (Nx * Ny) → ℝ) (U_fv_prev : Fin G → Fin (Nx * Ny) → FVCellUnknowns)
    (ε : ℝ → ℝ) (Λ : Fin k → ℝ) (inner : ROMInnerState G Nx Ny)
    (hTL : IsUnit (scbTimeMatrix (G := G) (M := M) mesh c dt +
      nbteTransportMatrix mesh (fun m ↦ projDir2D (Ω m))
        (fun g i ↦ κ_fn g (inner.temp i)) φ_nbte_curr))
    (houter : Λ = romNBTEUpdateWithPhi mesh c dt Ω κ_fn B_fn I_inPlus I_inMinus W U_k Ibar_prev
      φ_nbte_prev φ_nbte_curr inner.temp)
    (hinner : IsROMInnerStep c aR dt dx dy κ_fn B_fn U_fv_prev
      (fvEddingtonGridOfCorner (fun g i α ↦ podEddingtonExpansion w Ω U_k Λ g i α))
      (fvBoundaryGridOfPod w Ω U_k Λ) (fvInflowGridOfCorner w Ω I_inPlus I_inMinus)
      T_prev ε inner inner)
    (hEc : ∀ i, (sumFVCellUnknowns (fun g ↦ inner.fvUnknowns g i)).energyCell ≠ 0)
    (hEL : ∀ i, (sumFVCellUnknowns (fun g ↦ inner.fvUnknowns g i)).energyL ≠ 0)
    (hER : ∀ i, (sumFVCellUnknowns (fun g ↦ inner.fvUnknowns g i)).energyR ≠ 0)
    (hEB : ∀ i, (sumFVCellUnknowns (fun g ↦ inner.fvUnknowns g i)).energyB ≠ 0)
    (hET : ∀ i, (sumFVCellUnknowns (fun g ↦ inner.fvUnknowns g i)).energyT ≠ 0)
    (hB : ∀ i, ∑ g : Fin G, B_fn g (inner.temp i) ≠ 0)
    (huniq :
      let κ_out := fun g i ↦ κ_fn g (inner.temp i)
      let B_out := fun g i ↦ B_fn g (inner.temp i)
      let U_grey_prev := fun i ↦ sumFVCellUnknowns (fun g ↦ U_fv_prev g i)
      let κFxL := fvGreyOpacityFlux κ_out (fun g i ↦ (inner.fvUnknowns g i).fluxXL)
      let κFxR := fvGreyOpacityFlux κ_out (fun g i ↦ (inner.fvUnknowns g i).fluxXR)
      let κFyB := fvGreyOpacityFlux κ_out (fun g i ↦ (inner.fvUnknowns g i).fluxYB)
      let κFyT := fvGreyOpacityFlux κ_out (fun g i ↦ (inner.fvUnknowns g i).fluxYT)
      ∃! U_grey : Fin (Nx * Ny) → FVCellUnknowns,
        SatisfiesGreyFVLOQD Nx Ny c dt dx dy
          (fvGreyOpacityE κ_out inner.fvUnknowns) (fvGreyOpacityB κ_out B_out)
          κFxL κFxR κFyB κFyT
          (fvGreyCompensation κ_out κFxL (fun g i ↦ (inner.fvUnknowns g i).fluxXL)
            inner.fvUnknowns)
          (fvGreyCompensation κ_out κFxR (fun g i ↦ (inner.fvUnknowns g i).fluxXR)
            inner.fvUnknowns)
          (fvGreyCompensation κ_out κFyB (fun g i ↦ (inner.fvUnknowns g i).fluxYB)
            inner.fvUnknowns)
          (fvGreyCompensation κ_out κFyT (fun g i ↦ (inner.fvUnknowns g i).fluxYT)
            inner.fvUnknowns)
          U_grey_prev U_grey (fvGreyEddingtonGrid inner.fvUnknowns
            (fvEddingtonGridOfCorner (fun g i α ↦ podEddingtonExpansion w Ω U_k Λ g i α)))
          (fvGreyBoundaryGrid inner.fvUnknowns (fvBoundaryGridOfPod w Ω U_k Λ))
          (fvGreyInflowGrid (fvInflowGridOfCorner w Ω I_inPlus I_inMinus))
          (fun i ↦ ∑ g, B_out g i)) :
    SatisfiesROMTimeStepWithPhi mesh c aR dt dx dy w Ω κ_fn B_fn I_inPlus I_inMinus W U_k
        Ibar_prev φ_nbte_prev φ_nbte_curr T_prev inner.temp ε U_fv_prev inner.fvUnknowns Λ :=
  satisfiesROMTimeStep_of_fixedPoint_isROMInnerStep mesh c aR dt dx dy w Ω κ_fn B_fn
    I_inPlus I_inMinus hW hU Ibar_prev φ_nbte_prev φ_nbte_curr T_prev U_fv_prev ε Λ inner
    hTL houter hinner
    (satisfiesLowOrderFVStep_of_isROMInnerStep_fixedPoint_of_uniqueGrey c aR dt dx dy κ_fn B_fn
      U_fv_prev _ _ _ T_prev ε inner hinner hEc hEL hER hEB hET hB huniq).1

end IndependentGridAndInnerLoop

/-! ### 2. Full `p = G * (X + X_f)` High-Order Zeroth-Moment Snapshot Matrix -/

section FullPhiSnapshotMatrix

/-- Full high-order zeroth-moment snapshot matrix `\mathbf{\Phi} \in \mathbb{R}^{p \times N}`
with `p = G * (X + X_f)` combining cell-average (`X`) and face-average (`X_f`) multigroup
zeroth moments across `N` time steps (Section 6, lines 877 and 1079). -/
def fullPhiSnapshotMatrix {G X X_f N : ℕ}
    (φ_hist : Fin N → Fin (G * (X + X_f)) → ℝ) :
    Matrix (Fin (G * (X + X_f))) (Fin N) ℝ :=
  phiSnapshotMatrix φ_hist

/-- Definitional expansion of `Papers.arxiv_2308_15375.fullPhiSnapshotMatrix`. -/
theorem fullPhiSnapshotMatrix_def {G X X_f N : ℕ}
    (φ_hist : Fin N → Fin (G * (X + X_f)) → ℝ) :
    fullPhiSnapshotMatrix φ_hist = Matrix.of fun r n ↦ φ_hist n r := by rfl

@[simp, grind =]
theorem fullPhiSnapshotMatrix_apply {G X X_f N : ℕ}
    (φ_hist : Fin N → Fin (G * (X + X_f)) → ℝ)
    (r : Fin (G * (X + X_f))) (n : Fin N) :
    fullPhiSnapshotMatrix φ_hist r n = φ_hist n r := by rfl

/-- Extract the cell-average zeroth moments `\boldsymbol{\phi}_{h,c}^n : Fin G → Fin X → ℝ`
at snapshot index `n` from the full `G * (X + X_f) × N` snapshot matrix `Φ`. -/
def fullPhiCellMoments {G X X_f N : ℕ}
    (Φ : Matrix (Fin (G * (X + X_f))) (Fin N) ℝ) (n : Fin N) :
    Fin G → Fin X → ℝ :=
  fun g i ↦ Φ (finProdFinEquiv (g, Fin.castAdd X_f i)) n

/-- Definitional expansion of `Papers.arxiv_2308_15375.fullPhiCellMoments`. -/
theorem fullPhiCellMoments_def {G X X_f N : ℕ}
    (Φ : Matrix (Fin (G * (X + X_f))) (Fin N) ℝ) (n : Fin N) :
    fullPhiCellMoments Φ n = fun g i ↦ Φ (finProdFinEquiv (g, Fin.castAdd X_f i)) n := by rfl

@[simp, grind =]
theorem fullPhiCellMoments_apply {G X X_f N : ℕ}
    (Φ : Matrix (Fin (G * (X + X_f))) (Fin N) ℝ) (n : Fin N) (g : Fin G) (i : Fin X) :
    fullPhiCellMoments Φ n g i = Φ (finProdFinEquiv (g, Fin.castAdd X_f i)) n := by rfl

/-- Extract the face-average zeroth moments `\boldsymbol{\phi}_{h,f}^n : Fin G → Fin X_f → ℝ`
at snapshot index `n` from the full `G * (X + X_f) × N` snapshot matrix `Φ`. -/
def fullPhiFaceMoments {G X X_f N : ℕ}
    (Φ : Matrix (Fin (G * (X + X_f))) (Fin N) ℝ) (n : Fin N) :
    Fin G → Fin X_f → ℝ :=
  fun g f ↦ Φ (finProdFinEquiv (g, Fin.natAdd X f)) n

/-- Definitional expansion of `Papers.arxiv_2308_15375.fullPhiFaceMoments`. -/
theorem fullPhiFaceMoments_def {G X X_f N : ℕ}
    (Φ : Matrix (Fin (G * (X + X_f))) (Fin N) ℝ) (n : Fin N) :
    fullPhiFaceMoments Φ n = fun g f ↦ Φ (finProdFinEquiv (g, Fin.natAdd X f)) n := by rfl

@[simp, grind =]
theorem fullPhiFaceMoments_apply {G X X_f N : ℕ}
    (Φ : Matrix (Fin (G * (X + X_f))) (Fin N) ℝ) (n : Fin N) (g : Fin G) (f : Fin X_f) :
    fullPhiFaceMoments Φ n g f = Φ (finProdFinEquiv (g, Fin.natAdd X f)) n := by rfl

/-- Pack cell-average (`Fin X`) and face-average (`Fin X_f`) multigroup zeroth-moment
histories into a flat snapshot history `Fin N → Fin (G * (X + X_f)) → ℝ`. -/
def packFullPhiHistory {G X X_f N : ℕ}
    (φ_cell : Fin N → Fin G → Fin X → ℝ)
    (φ_face : Fin N → Fin G → Fin X_f → ℝ) :
    Fin N → Fin (G * (X + X_f)) → ℝ :=
  fun n r ↦
    match ((Equiv.prodCongr (Equiv.refl (Fin G)) finSumFinEquiv).trans
      finProdFinEquiv).symm r with
    | (g, Sum.inl i) => φ_cell n g i
    | (g, Sum.inr f) => φ_face n g f

@[simp, grind =]
theorem fullPhiCellMoments_fullPhiSnapshotMatrix_pack {G X X_f N : ℕ}
    (φ_cell : Fin N → Fin G → Fin X → ℝ)
    (φ_face : Fin N → Fin G → Fin X_f → ℝ) (n : Fin N) :
    fullPhiCellMoments (fullPhiSnapshotMatrix (packFullPhiHistory φ_cell φ_face)) n =
      φ_cell n := by
  ext g i; rw [fullPhiCellMoments_apply, fullPhiSnapshotMatrix_apply, packFullPhiHistory]
  have hidx : finProdFinEquiv (g, Fin.castAdd X_f i) =
      ((Equiv.prodCongr (Equiv.refl (Fin G)) finSumFinEquiv).trans finProdFinEquiv)
        (g, Sum.inl i) := by rfl
  rw [hidx, Equiv.symm_apply_apply]

@[simp, grind =]
theorem fullPhiFaceMoments_fullPhiSnapshotMatrix_pack {G X X_f N : ℕ}
    (φ_cell : Fin N → Fin G → Fin X → ℝ)
    (φ_face : Fin N → Fin G → Fin X_f → ℝ) (n : Fin N) :
    fullPhiFaceMoments (fullPhiSnapshotMatrix (packFullPhiHistory φ_cell φ_face)) n =
      φ_face n := by
  ext g f; rw [fullPhiFaceMoments_apply, fullPhiSnapshotMatrix_apply, packFullPhiHistory]
  have hidx : finProdFinEquiv (g, Fin.natAdd X f) =
      ((Equiv.prodCongr (Equiv.refl (Fin G)) finSumFinEquiv).trans finProdFinEquiv)
        (g, Sum.inr f) := by rfl
  rw [hidx, Equiv.symm_apply_apply]

/-- **NBTE Outer Solve from Full `(X + X_f) * G` Snapshot Matrix**: given a full snapshot
history `φ_hist : Fin N → Fin (G * (Nx * Ny + X_f)) → ℝ` forming
`Φ = fullPhiSnapshotMatrix φ_hist`, if time slices `n_prev` and `n_curr` match cell-average
zeroth moments `φ_cell_prev` and `φ_cell_curr` on cell rows (for any face-moment entries),
then `romNBTEUpdateWithPhi` driven by `(fullPhiCellMoments Φ n_prev, fullPhiCellMoments Φ n_curr)`
coincides with `romNBTEUpdateWithPhi ... φ_cell_prev φ_cell_curr`. -/
theorem romNBTEUpdateWithPhi_fromFullPhi {G M Nx Ny X_f k N : ℕ}
    (mesh : CornerCellMesh (Nx * Ny) 4) (c dt : ℝ)
    (Ω : Fin M → EuclideanSpace ℝ (Fin 3)) (κ_fn B_fn : Fin G → ℝ → ℝ)
    (I_inPlus I_inMinus : Fin G → Fin M → Fin (Nx * Ny) → Fin 4 → ℝ)
    (W : Matrix (Fin G × Fin M × Fin (Nx * Ny) × Fin 4)
      (Fin G × Fin M × Fin (Nx * Ny) × Fin 4) ℝ)
    (U_k : Matrix (Fin G × Fin M × Fin (Nx * Ny) × Fin 4) (Fin k) ℝ)
    (Ibar_prev : (Fin G × Fin M × Fin (Nx * Ny) × Fin 4) → ℝ)
    (φ_hist : Fin N → Fin (G * (Nx * Ny + X_f)) → ℝ)
    (n_prev n_curr : Fin N)
    (φ_cell_prev φ_cell_curr : Fin G → Fin (Nx * Ny) → ℝ)
    (hprev : ∀ g i,
      φ_hist n_prev (finProdFinEquiv (g, Fin.castAdd X_f i)) = φ_cell_prev g i)
    (hcurr : ∀ g i,
      φ_hist n_curr (finProdFinEquiv (g, Fin.castAdd X_f i)) = φ_cell_curr g i)
    (T_in : Fin (Nx * Ny) → ℝ) :
    let Φ := fullPhiSnapshotMatrix φ_hist
    romNBTEUpdateWithPhi mesh c dt Ω κ_fn B_fn I_inPlus I_inMinus W U_k Ibar_prev
        (fullPhiCellMoments Φ n_prev) (fullPhiCellMoments Φ n_curr) T_in =
      romNBTEUpdateWithPhi mesh c dt Ω κ_fn B_fn I_inPlus I_inMinus W U_k Ibar_prev
        φ_cell_prev φ_cell_curr T_in := by
  intro Φ
  have hp : fullPhiCellMoments Φ n_prev = φ_cell_prev :=
    funext fun g ↦ funext fun i ↦ hprev g i
  have hc : fullPhiCellMoments Φ n_curr = φ_cell_curr :=
    funext fun g ↦ funext fun i ↦ hcurr g i
  rw [hp, hc]

/-- Specialization of `romNBTEUpdateWithPhi_fromFullPhi` to `packFullPhiHistory`. -/
theorem romNBTEUpdateWithPhi_fromPackedFullPhi {G M Nx Ny X_f k N : ℕ}
    (mesh : CornerCellMesh (Nx * Ny) 4) (c dt : ℝ)
    (Ω : Fin M → EuclideanSpace ℝ (Fin 3)) (κ_fn B_fn : Fin G → ℝ → ℝ)
    (I_inPlus I_inMinus : Fin G → Fin M → Fin (Nx * Ny) → Fin 4 → ℝ)
    (W : Matrix (Fin G × Fin M × Fin (Nx * Ny) × Fin 4)
      (Fin G × Fin M × Fin (Nx * Ny) × Fin 4) ℝ)
    (U_k : Matrix (Fin G × Fin M × Fin (Nx * Ny) × Fin 4) (Fin k) ℝ)
    (Ibar_prev : (Fin G × Fin M × Fin (Nx * Ny) × Fin 4) → ℝ)
    (φ_cell : Fin N → Fin G → Fin (Nx * Ny) → ℝ)
    (φ_face : Fin N → Fin G → Fin X_f → ℝ)
    (n_prev n_curr : Fin N) (T_in : Fin (Nx * Ny) → ℝ) :
    let Φ := fullPhiSnapshotMatrix (packFullPhiHistory φ_cell φ_face)
    romNBTEUpdateWithPhi mesh c dt Ω κ_fn B_fn I_inPlus I_inMinus W U_k Ibar_prev
        (fullPhiCellMoments Φ n_prev) (fullPhiCellMoments Φ n_curr) T_in =
      romNBTEUpdateWithPhi mesh c dt Ω κ_fn B_fn I_inPlus I_inMinus W U_k Ibar_prev
        (φ_cell n_prev) (φ_cell n_curr) T_in := by
  intro Φ
  rw [fullPhiCellMoments_fullPhiSnapshotMatrix_pack,
    fullPhiCellMoments_fullPhiSnapshotMatrix_pack]

end FullPhiSnapshotMatrix

/-! ### 3. Algorithm 2 Outer Iteration and Fixed-Point Characterization -/

section FOMOuterIteration

/-- Coupled online FOM outer-iteration state
`(\bar{\mathbf{I}}_h^{n(s)}, U_{\mathrm{fv}}^{n(s)}, T^{n(s)})` in Algorithm 2 (lines 1329–1366). -/
@[ext]
structure FOMOuterState (G M Nx Ny : ℕ) where
  /-- Full-order corner normalized angular intensity `\bar{\mathbf{I}}_h^{n(s)}`. -/
  intensity : (Fin G × Fin M × Fin (Nx * Ny) × Fin 4) → ℝ
  /-- Multigroup 2D FV radiation energy and flux grid unknowns `U_{\mathrm{fv}}^{n(s)}`. -/
  fvUnknowns : Fin G → Fin (Nx * Ny) → FVCellUnknowns
  /-- Cell-average material temperature `T^{n(s)}`. -/
  temp : Fin (Nx * Ny) → ℝ

/-- One full coupled outer-inner iteration step of **Algorithm 2** (lines 1329–1366)
transforming `(Ibar, U_fv, T)` into `(Ibar', U_fv', T')`: for `s = 0` it holds `Ibar' = Ibar` and
solves the coupled low-order FV LOQD + grey MEB system; for `s > 0`
it solves the unprojected discrete NBTE (Eq. (67)) at `(U_fv, T)`, updates exact
FOM Eddington and boundary closures (`discreteEddingtonOp`, `discreteBoundaryFactorOp` via
`fvBoundaryGridOfHo`) from `Ibar'`, and solves the coupled low-order FV LOQD + grey MEB system
for `(U_fv', T')`. -/
def IsFOMOuterStep {G M Nx Ny : ℕ} (mesh : CornerCellMesh (Nx * Ny) 4)
    (c aR dt dx dy : ℝ) (w : Fin M → ℝ) (Ω : Fin M → EuclideanSpace ℝ (Fin 3))
    (κ_fn B_fn : Fin G → ℝ → ℝ)
    (I_inPlus I_inMinus : Fin G → Fin M → Fin (Nx * Ny) → Fin 4 → ℝ)
    (Ibar_prev : (Fin G × Fin M × Fin (Nx * Ny) × Fin 4) → ℝ)
    (T_prev : Fin (Nx * Ny) → ℝ) (U_fv_prev : Fin G → Fin (Nx * Ny) → FVCellUnknowns)
    (ε : ℝ → ℝ) (s : ℕ) (state_in state_out : FOMOuterState G M Nx Ny) : Prop :=
  (if s = 0 then state_out.intensity = state_in.intensity
   else
     let κ := fun g i ↦ κ_fn g (state_in.temp i)
     let B := fun g i ↦ B_fn g (state_in.temp i)
     let φ_prev := fun g i ↦ c * (U_fv_prev g i).energyCell
     let φ_in := fun g i ↦ c * (state_in.fvUnknowns g i).energyCell
     SatisfiesDiscreteNBTEOp mesh c dt (fun m ↦ projDir2D (Ω m)) κ
       (normCellPlanck φ_in B) φ_prev φ_in I_inPlus I_inMinus Ibar_prev state_out.intensity) ∧
  SatisfiesLowOrderFVStep c aR dt dx dy κ_fn B_fn U_fv_prev state_out.fvUnknowns
    (fvEddingtonGridOfCorner (fun g i α ↦ discreteEddingtonOp w Ω state_out.intensity g i α))
    (fvBoundaryGridOfHo w Ω state_out.intensity) (fvInflowGridOfCorner w Ω I_inPlus I_inMinus)
    T_prev state_out.temp ε

/-- **Coupled Fixed-Point Equivalence for Algorithm 2** (`s > 0`):
a coupled FOM state `(Ibar, U_fv, T)` satisfies `SatisfiesFOMTimeStep` if and only if it is a
fixed point of `IsFOMOuterStep`. -/
theorem satisfiesFOMTimeStep_iff_fixedPoint_isFOMOuterStep {G M Nx Ny : ℕ}
    (mesh : CornerCellMesh (Nx * Ny) 4) (c aR dt dx dy : ℝ) (w : Fin M → ℝ)
    (Ω : Fin M → EuclideanSpace ℝ (Fin 3)) (κ_fn B_fn : Fin G → ℝ → ℝ)
    (I_inPlus I_inMinus : Fin G → Fin M → Fin (Nx * Ny) → Fin 4 → ℝ)
    (Ibar_prev : (Fin G × Fin M × Fin (Nx * Ny) × Fin 4) → ℝ)
    (T_prev : Fin (Nx * Ny) → ℝ) (U_fv_prev : Fin G → Fin (Nx * Ny) → FVCellUnknowns)
    (ε : ℝ → ℝ) {s : ℕ} (hs : 0 < s) (state : FOMOuterState G M Nx Ny) :
    SatisfiesFOMTimeStep mesh c aR dt dx dy w Ω κ_fn B_fn I_inPlus I_inMinus
        Ibar_prev state.intensity T_prev state.temp ε U_fv_prev state.fvUnknowns ↔
      IsFOMOuterStep mesh c aR dt dx dy w Ω κ_fn B_fn I_inPlus I_inMinus
        Ibar_prev T_prev U_fv_prev ε s state state := by
  simp only [IsFOMOuterStep, hs.ne', ↓reduceIte]
  exact ⟨fun h ↦ ⟨h.nbte_fom, h.lowOrder⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩⟩

/-- **Nested Outer–Inner Fixed-Point Theorem for Algorithm 2**: if
`Ibar_curr` solves the unprojected discrete NBTE at `(U_fv, T)` and `inner = ⟨U_fv, U_grey, T⟩`
is a consistent fixed point of `IsROMInnerStep` evaluated at the exact FOM closures of
`Ibar_curr`, then `(Ibar_curr, U_fv, T)` satisfies `SatisfiesFOMTimeStep`. -/
theorem satisfiesFOMTimeStep_of_fixedPoint_isROMInnerStep {G M Nx Ny : ℕ}
    (mesh : CornerCellMesh (Nx * Ny) 4) (c aR dt dx dy : ℝ) (w : Fin M → ℝ)
    (Ω : Fin M → EuclideanSpace ℝ (Fin 3)) (κ_fn B_fn : Fin G → ℝ → ℝ)
    (I_inPlus I_inMinus : Fin G → Fin M → Fin (Nx * Ny) → Fin 4 → ℝ)
    (Ibar_prev Ibar_curr : (Fin G × Fin M × Fin (Nx * Ny) × Fin 4) → ℝ)
    (T_prev : Fin (Nx * Ny) → ℝ) (U_fv_prev : Fin G → Fin (Nx * Ny) → FVCellUnknowns)
    (ε : ℝ → ℝ) (inner : ROMInnerState G Nx Ny)
    (hnbte :
      let κ := fun g i ↦ κ_fn g (inner.temp i)
      let B := fun g i ↦ B_fn g (inner.temp i)
      let φ_prev := fun g i ↦ c * (U_fv_prev g i).energyCell
      let φ_curr := fun g i ↦ c * (inner.fvUnknowns g i).energyCell
      SatisfiesDiscreteNBTEOp mesh c dt (fun m ↦ projDir2D (Ω m)) κ
        (normCellPlanck φ_curr B) φ_prev φ_curr I_inPlus I_inMinus Ibar_prev Ibar_curr)
    (hinner : IsROMInnerStep c aR dt dx dy κ_fn B_fn U_fv_prev
      (fvEddingtonGridOfCorner (fun g i α ↦ discreteEddingtonOp w Ω Ibar_curr g i α))
      (fvBoundaryGridOfHo w Ω Ibar_curr) (fvInflowGridOfCorner w Ω I_inPlus I_inMinus)
      T_prev ε inner inner)
    (hgrey : inner.greyUnknowns = fun i ↦ sumFVCellUnknowns (fun g ↦ inner.fvUnknowns g i)) :
    SatisfiesFOMTimeStep mesh c aR dt dx dy w Ω κ_fn B_fn I_inPlus I_inMinus
      Ibar_prev Ibar_curr T_prev inner.temp ε U_fv_prev inner.fvUnknowns :=
  ⟨hnbte, (isROMInnerStep_consistentFixedPoint_iff_satisfiesLowOrderFVStep c aR dt dx dy
    κ_fn B_fn U_fv_prev _ _ _ T_prev ε inner hgrey).mp hinner⟩

end FOMOuterIteration

/-! ### 4. Non-Degenerate Intended-Domain Witness for Algorithms 1 & 2 and Full $\mathbf{\Phi}$ -/

section NontrivialIndependentGridWitness

private def witnessW : Fin 4 → ℝ := fun _ ↦ Real.pi

private def witnessOmega : Fin 4 → EuclideanSpace ℝ (Fin 3) :=
  ![EuclideanSpace.single 0 1, -EuclideanSpace.single 0 1,
    EuclideanSpace.single 1 1, -EuclideanSpace.single 1 1]

private def witnessKappaFn : Fin 2 → ℝ → ℝ := fun g _ ↦ (g : ℝ) + 1

private def witnessBFn : Fin 2 → ℝ → ℝ := fun g θ ↦ (((g : ℝ) + 1) / 3) * θ ^ 4

private def witnessT0 : Fin (1 * 1) → ℝ := fun _ ↦ (3 : ℝ) ^ (1 / 4 : ℝ)

private def witnessInflow : Fin 2 → Fin 4 → Fin (1 * 1) → Fin 4 → ℝ :=
  fun g m _ _ ↦ if m.1 = 0 ∨ m.1 = 2 then (3 / 2 : ℝ) * ((g : ℝ) + 1)
    else (1 / 2 : ℝ) * ((g : ℝ) + 1)

private def witnessPhiPrev : Fin 2 → Fin (1 * 1) → ℝ :=
  fun g _ ↦ 4 * Real.pi * ((g : ℝ) + 1)

private def witnessPhiCurr : Fin 2 → Fin (1 * 1) → ℝ :=
  fun g _ ↦ 8 * Real.pi * ((g : ℝ) + 1)

private def witnessPhiHist : Fin 2 → Fin (2 * (1 * 1 + 4)) → ℝ :=
  packFullPhiHistory (fun n ↦ if n.1 = 0 then witnessPhiPrev else witnessPhiCurr)
    (fun _ g _ ↦ 3 * Real.pi * ((g : ℝ) + 1))

private abbrev witnessHasInflow (m α : Fin 4) : Prop :=
  (m.1 = 0 ∧ (α.1 = 2 ∨ α.1 = 3)) ∨ (m.1 = 1 ∧ (α.1 = 0 ∨ α.1 = 1)) ∨
  (m.1 = 2 ∧ (α.1 = 0 ∨ α.1 = 3)) ∨ (m.1 = 3 ∧ (α.1 = 1 ∨ α.1 = 2))

private def witnessIRaw : (Fin 2 × Fin 4 × Fin (1 * 1) × Fin 4) → ℝ
  | (g, m, _, α) =>
      let B := (g : ℝ) + 1
      let κ := (g : ℝ) + 1
      let δ := ((g : ℝ) + 1) / 2
      let denom := (1 + κ) ^ 2 + 1
      let a := 2 * (1 + κ) / denom
      let b := 2 / denom
      if m.1 = 0 then B + (if α.1 = 2 ∨ α.1 = 3 then a else b) * δ
      else if m.1 = 1 then B - (if α.1 = 0 ∨ α.1 = 1 then a else b) * δ
      else if m.1 = 2 then B + (if α.1 = 0 ∨ α.1 = 3 then a else b) * δ
      else B - (if α.1 = 1 ∨ α.1 = 2 then a else b) * δ

private def witnessIRawPrev : (Fin 2 × Fin 4 × Fin (1 * 1) × Fin 4) → ℝ := fun p ↦
  2 * witnessIRaw p + ((p.1 : ℝ) + 1) ^ 2 +
    if witnessHasInflow p.2.1 p.2.2.2 then 2 * witnessInflow p.1 p.2.1 p.2.2.1 p.2.2.2 else 0

private def witnessIbarPrev : (Fin 2 × Fin 4 × Fin (1 * 1) × Fin 4) → ℝ :=
  normCornerIntensity witnessPhiPrev witnessIRawPrev

private def witnessIbar : (Fin 2 × Fin 4 × Fin (1 * 1) × Fin 4) → ℝ :=
  normCornerIntensity witnessPhiPrev witnessIRaw

private def witnessNormW : ℝ :=
  Real.sqrt (Matrix.qNormSq
    (scbWeightMatrix 2 witnessW (rectCornerCellMesh 1 1 1 1).area) witnessIbar)

private def witnessU1 : Matrix (Fin 2 × Fin 4 × Fin (1 * 1) × Fin 4) (Fin 1) ℝ :=
  fun p _ ↦ witnessIbar p / witnessNormW

private def witnessLambda : Fin 1 → ℝ := fun _ ↦ witnessNormW

private def witnessUfv : Fin 2 → Fin (1 * 1) → FVCellUnknowns := fun g _ ↦
  if g.1 = 0 then
    { energyCell := 4 * Real.pi, energyL := (140 / 33 : ℝ) * Real.pi,
      energyR := (100 / 27 : ℝ) * Real.pi, energyB := (140 / 33 : ℝ) * Real.pi,
      energyT := (100 / 27 : ℝ) * Real.pi, fluxXL := (2 / 3 : ℝ) * Real.pi,
      fluxXR := (2 / 3 : ℝ) * Real.pi, fluxYB := (2 / 3 : ℝ) * Real.pi,
      fluxYT := (2 / 3 : ℝ) * Real.pi }
  else
    { energyCell := 8 * Real.pi, energyL := (100 / 11 : ℝ) * Real.pi,
      energyR := (20 / 3 : ℝ) * Real.pi, energyB := (100 / 11 : ℝ) * Real.pi,
      energyT := (20 / 3 : ℝ) * Real.pi, fluxXL := Real.pi, fluxXR := Real.pi,
      fluxYB := Real.pi, fluxYT := Real.pi }

private lemma witnessT0_pow_four (i : Fin (1 * 1)) : witnessT0 i ^ 4 = 3 := by
  dsimp [witnessT0]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num

private lemma witnessB_eval (g : Fin 2) (i : Fin (1 * 1)) :
    witnessBFn g (witnessT0 i) = (g : ℝ) + 1 := by
  dsimp [witnessBFn]; rw [witnessT0_pow_four i]; ring

private lemma witnessIRaw_pos (p : Fin 2 × Fin 4 × Fin (1 * 1) × Fin 4) : 0 < witnessIRaw p := by
  rcases p with ⟨g, m, i, α⟩
  fin_cases g <;> fin_cases m <;> fin_cases α <;> dsimp [witnessIRaw] <;> norm_num

private lemma witnessIbar_pos (p : Fin 2 × Fin 4 × Fin (1 * 1) × Fin 4) : 0 < witnessIbar p := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hpos := witnessIRaw_pos p; rw [witnessIbar, normCornerIntensity_apply]
  exact div_pos hpos (by dsimp [witnessPhiPrev]; positivity)

private lemma witnessNormW_pos : 0 < witnessNormW := by
  have hw_mesh := isWellFormed_rectCornerCellMesh 1 1 zero_lt_one zero_lt_one
  have hW : (scbWeightMatrix 2 witnessW (rectCornerCellMesh 1 1 1 1).area).PosDef :=
    posDef_scbWeightMatrix 2 (fun _ ↦ Real.pi_pos) hw_mesh.area_pos
  have hne : witnessIbar ≠ 0 := fun h ↦
    (witnessIbar_pos (0, 0, 0, 0)).ne' (congrFun h (0, 0, 0, 0))
  exact Real.sqrt_pos.mpr (Matrix.qNormSq_pos hW hne)

private lemma witness_isQOrthonormal :
    Matrix.IsQOrthonormal
      (scbWeightMatrix 2 witnessW (rectCornerCellMesh 1 1 1 1).area) witnessU1 := by
  let W := scbWeightMatrix 2 witnessW (rectCornerCellMesh 1 1 1 1).area
  have hW : W.PosDef :=
    posDef_scbWeightMatrix 2 (fun _ ↦ Real.pi_pos)
      (isWellFormed_rectCornerCellMesh 1 1 zero_lt_one zero_lt_one).area_pos
  have hnorm_sq : Matrix.qNormSq W witnessIbar = witnessNormW ^ 2 :=
    (Real.sq_sqrt (Matrix.qNormSq_nonneg hW.posSemidef witnessIbar)).symm
  rw [Matrix.isQOrthonormal_def]; ext a b
  have ha0 : a = 0 := Fin.ext (by omega)
  have hb0 : b = 0 := Fin.ext (by omega)
  subst ha0 hb0
  have hmul : (witnessU1ᵀ * W * witnessU1) 0 0 =
      Matrix.qInner W (witnessNormW⁻¹ • witnessIbar) (witnessNormW⁻¹ • witnessIbar) := by
    rw [Matrix.qInner_def, Matrix.mul_assoc, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    simp [witnessU1, Matrix.mul_apply, Matrix.mulVec, dotProduct, div_eq_mul_inv, Finset.mul_sum,
      mul_comm, mul_left_comm, mul_assoc]
  rw [hmul, Matrix.qInner_smul_left, Matrix.qInner_smul_right, ← Matrix.qNormSq_def, hnorm_sq,
    Matrix.one_apply_eq]
  field_simp [witnessNormW_pos.ne']

private def witnessNormalVal : Fin 4 → Fin 2 → ℝ
  | 0, 0 => 1 | 0, 1 => 0 | 1, 0 => 0 | 1, 1 => 1
  | 2, 0 => -1 | 2, 1 => 0 | 3, 0 => 0 | 3, 1 => -1

private def witnessSwap12 : Fin 4 → Fin 4
  | 0 => 0 | 1 => 2 | 2 => 1 | 3 => 3

private lemma witness_projDir2D (m' : Fin 4) (j : Fin 2) :
    projDir2D (witnessOmega m') j = witnessNormalVal (witnessSwap12 m') j := by
  fin_cases m' <;> fin_cases j <;> first | rfl | (change -(0 : ℝ) = 0; norm_num)

private lemma witness_rectCornerVecs (α' : Fin 4) (j : Fin 2) :
    (rectCornerCellMesh 1 1 1 1).edgeVecPlus 0 α' j = (1 / 2 : ℝ) * witnessNormalVal α' j ∧
    (rectCornerCellMesh 1 1 1 1).edgeVecMinus 0 α' j =
      (1 / 2 : ℝ) * witnessNormalVal ⟨(α'.1 + 3) % 4, by omega⟩ j ∧
    (rectCornerCellMesh 1 1 1 1).edgeVecHalfPlus 0 α' j =
      (1 / 2 : ℝ) * witnessNormalVal ⟨(α'.1 + 1) % 4, by omega⟩ j ∧
    (rectCornerCellMesh 1 1 1 1).edgeVecHalfMinus 0 α' j =
      (1 / 2 : ℝ) * witnessNormalVal ⟨(α'.1 + 2) % 4, by omega⟩ j ∧
    (rectCornerCellMesh 1 1 1 1).normalPlus 0 α' j = witnessNormalVal α' j ∧
    (rectCornerCellMesh 1 1 1 1).normalMinus 0 α' j =
      witnessNormalVal ⟨(α'.1 + 3) % 4, by omega⟩ j := by
  fin_cases α' <;> fin_cases j <;>
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    first | rfl | (change -(0 : ℝ) = 0; norm_num) |
      (change (1 / 2 : ℝ) * -(0 : ℝ) = 1 / 2 * 0; norm_num)

private lemma rectMesh1_nextCorner (α' : Fin 4) :
    (rectCornerCellMesh 1 1 1 1).nextCorner α' = ⟨(α'.1 + 1) % 4, by omega⟩ := by
  fin_cases α' <;> rfl

private lemma rectMesh1_prevCorner (α' : Fin 4) :
    (rectCornerCellMesh 1 1 1 1).prevCorner α' = ⟨(α'.1 + 3) % 4, by omega⟩ := by
  fin_cases α' <;> rfl

private lemma witness_nbte_indep :
    SatisfiesDiscreteNBTEOp (rectCornerCellMesh 1 1 1 1) 1 1 (fun m ↦ projDir2D (witnessOmega m))
      (fun g i ↦ witnessKappaFn g (witnessT0 i))
      (normCellPlanck witnessPhiCurr (fun g i ↦ witnessBFn g (witnessT0 i)))
      witnessPhiPrev witnessPhiCurr witnessInflow witnessInflow witnessIbarPrev witnessIbar := by
  have h4pi : 0 < 4 * Real.pi := by positivity
  let I_raw_curr : (Fin 2 × Fin 4 × Fin (1 * 1) × Fin 4) → ℝ := fun p ↦ 2 * witnessIRaw p
  have hφ_prev_ne : ∀ g i, witnessPhiPrev g i ≠ 0 := fun g i ↦ by dsimp [witnessPhiPrev]; positivity
  have hφ_curr_ne : ∀ g i, witnessPhiCurr g i ≠ 0 := fun g i ↦ by dsimp [witnessPhiCurr]; positivity
  have hIeq_curr : normCornerIntensity witnessPhiCurr I_raw_curr = witnessIbar := by
    ext ⟨g, m, i, α⟩; simp only [witnessIbar, normCornerIntensity_apply]
    have hg1 : ((g : ℝ) + 1) ≠ 0 := by positivity
    dsimp [I_raw_curr, witnessPhiCurr, witnessPhiPrev]; field_simp [h4pi.ne', hg1]; ring
  have hB_eq : (fun g i ↦ witnessBFn g (witnessT0 i)) =
      (fun (g : Fin 2) (_ : Fin (1 * 1)) ↦ (g : ℝ) + 1) :=
    funext fun g ↦ funext fun i ↦ witnessB_eval g i
  rw [hB_eq, ← hIeq_curr, show witnessIbarPrev = normCornerIntensity witnessPhiPrev witnessIRawPrev
      from rfl,
    satisfiesDiscreteNBTEOp_normCornerIntensity_iff_satisfiesSCBScheme
      (rectCornerCellMesh 1 1 1 1) 1 1 (fun m ↦ projDir2D (witnessOmega m))
      (fun g i ↦ witnessKappaFn g (witnessT0 i)) (fun (g : Fin 2) (_ : Fin (1 * 1)) ↦ (g : ℝ) + 1)
      witnessPhiPrev witnessPhiCurr witnessInflow witnessInflow
      witnessIRawPrev I_raw_curr hφ_curr_ne hφ_prev_ne,
    satisfiesSCBScheme_iff]
  intro g m i α; have hi0 : i = 0 := Fin.ext (by omega); subst hi0
  rw [satisfiesSCBCornerEq_iff, scbUpstreamPlus_def, scbUpstreamMinus_def,
    scbInternalHalfPlus_def, scbInternalHalfMinus_def,
    rectCornerCellMesh_neighborPlus_singleCell 1 1 0 α,
    rectCornerCellMesh_neighborMinus_singleCell 1 1 0 α]
  have harea0 : (rectCornerCellMesh 1 1 1 1).area 0 α = (1 / 4 : ℝ) := by
    change (1 : ℝ) * 1 / 4 = 1 / 4; norm_num
  rw [harea0]
  simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, witness_projDir2D,
    rectMesh1_nextCorner, rectMesh1_prevCorner,
    fun α' j ↦ (witness_rectCornerVecs α' j).1, fun α' j ↦ (witness_rectCornerVecs α' j).2.1,
    fun α' j ↦ (witness_rectCornerVecs α' j).2.2.1,
    fun α' j ↦ (witness_rectCornerVecs α' j).2.2.2.1,
    fun α' j ↦ (witness_rectCornerVecs α' j).2.2.2.2.1,
    fun α' j ↦ (witness_rectCornerVecs α' j).2.2.2.2.2]
  fin_cases g <;> fin_cases m <;> fin_cases α <;>
    simp [I_raw_curr, witnessIRawPrev, witnessIRaw, witnessInflow, witnessKappaFn, witnessSwap12,
      witnessNormalVal, witnessHasInflow] <;> norm_num

private lemma witness_nbte_fom :
    SatisfiesDiscreteNBTEOp (rectCornerCellMesh 1 1 1 1) 1 1 (fun m ↦ projDir2D (witnessOmega m))
      (fun g i ↦ witnessKappaFn g (witnessT0 i))
      (normCellPlanck (fun g i ↦ 1 * (witnessUfv g i).energyCell)
        (fun g i ↦ witnessBFn g (witnessT0 i)))
      (fun g i ↦ 1 * (witnessUfv g i).energyCell)
      (fun g i ↦ 1 * (witnessUfv g i).energyCell)
      witnessInflow witnessInflow witnessIbar witnessIbar := by
  let φ_fv : Fin 2 → Fin (1 * 1) → ℝ := fun g i ↦ 1 * (witnessUfv g i).energyCell
  have hφ_eq : φ_fv = witnessPhiPrev := funext fun g ↦ funext fun i ↦ by
    fin_cases g <;> simp [φ_fv, witnessUfv, witnessPhiPrev]; ring
  have hφ_ne : ∀ g i, φ_fv g i ≠ 0 := fun g i ↦ by rw [hφ_eq]; dsimp [witnessPhiPrev]; positivity
  have hB_eq : (fun g i ↦ witnessBFn g (witnessT0 i)) =
      (fun (g : Fin 2) (_ : Fin (1 * 1)) ↦ (g : ℝ) + 1) :=
    funext fun g ↦ funext fun i ↦ witnessB_eval g i
  change SatisfiesDiscreteNBTEOp (rectCornerCellMesh 1 1 1 1) 1 1
    (fun m ↦ projDir2D (witnessOmega m)) (fun g i ↦ witnessKappaFn g (witnessT0 i))
    (normCellPlanck φ_fv (fun g i ↦ witnessBFn g (witnessT0 i)))
    φ_fv φ_fv witnessInflow witnessInflow witnessIbar witnessIbar
  rw [hB_eq, show witnessIbar = normCornerIntensity φ_fv witnessIRaw by rw [hφ_eq, witnessIbar],
    satisfiesDiscreteNBTEOp_normCornerIntensity_iff_satisfiesSCBScheme
      (rectCornerCellMesh 1 1 1 1) 1 1 (fun m ↦ projDir2D (witnessOmega m))
      (fun g i ↦ witnessKappaFn g (witnessT0 i)) (fun (g : Fin 2) (_ : Fin (1 * 1)) ↦ (g : ℝ) + 1)
      φ_fv φ_fv witnessInflow witnessInflow witnessIRaw witnessIRaw hφ_ne hφ_ne,
    satisfiesSCBScheme_iff]
  intro g m i α; have hi0 : i = 0 := Fin.ext (by omega); subst hi0
  rw [satisfiesSCBCornerEq_iff, scbUpstreamPlus_def, scbUpstreamMinus_def,
    scbInternalHalfPlus_def, scbInternalHalfMinus_def,
    rectCornerCellMesh_neighborPlus_singleCell 1 1 0 α,
    rectCornerCellMesh_neighborMinus_singleCell 1 1 0 α]
  have harea0 : (rectCornerCellMesh 1 1 1 1).area 0 α = (1 / 4 : ℝ) := by
    change (1 : ℝ) * 1 / 4 = 1 / 4; norm_num
  rw [harea0]
  simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, witness_projDir2D,
    rectMesh1_nextCorner, rectMesh1_prevCorner,
    fun α' j ↦ (witness_rectCornerVecs α' j).1, fun α' j ↦ (witness_rectCornerVecs α' j).2.1,
    fun α' j ↦ (witness_rectCornerVecs α' j).2.2.1,
    fun α' j ↦ (witness_rectCornerVecs α' j).2.2.2.1,
    fun α' j ↦ (witness_rectCornerVecs α' j).2.2.2.2.1,
    fun α' j ↦ (witness_rectCornerVecs α' j).2.2.2.2.2]
  fin_cases g <;> fin_cases m <;> fin_cases α <;>
    simp [witnessIRaw, witnessInflow, witnessKappaFn, witnessSwap12, witnessNormalVal] <;>
    norm_num

private lemma witness_eddington_boundary_inflow :
    fvEddingtonGridOfCorner
        (fun g i α ↦ discreteEddingtonOp witnessW witnessOmega witnessIbar g i α) =
      (fun _ _ ↦
        { fxxCell := 1 / 2, fyyCell := 1 / 2, fxxL := 11 / 20, fxyL := 0,
          fxxR := 9 / 20, fxyR := 0, fyyB := 11 / 20, fxyB := 0,
          fyyT := 9 / 20, fxyT := 0 }) ∧
    fvBoundaryGridOfHo witnessW witnessOmega witnessIbar =
      (fun _ _ ↦ { βL := 11 / 20, βR := 9 / 20, βB := 11 / 20, βT := 9 / 20 }) ∧
    fvInflowGridOfCorner witnessW witnessOmega witnessInflow witnessInflow =
      (fun g _ ↦
        { inL := -(3 / 2 : ℝ) * Real.pi * ((g : ℝ) + 1),
          inR := -(1 / 2 : ℝ) * Real.pi * ((g : ℝ) + 1),
          inB := -(3 / 2 : ℝ) * Real.pi * ((g : ℝ) + 1),
          inT := -(1 / 2 : ℝ) * Real.pi * ((g : ℝ) + 1) }) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hed_val : ∀ g i α,
      (discreteEddingtonOp witnessW witnessOmega witnessIbar g i α 0 0 =
        (witnessIRaw (g, 0, i, α) + witnessIRaw (g, 1, i, α)) / (4 * ((g : ℝ) + 1))) ∧
      (discreteEddingtonOp witnessW witnessOmega witnessIbar g i α 1 1 =
        (witnessIRaw (g, 2, i, α) + witnessIRaw (g, 3, i, α)) / (4 * ((g : ℝ) + 1))) ∧
      (discreteEddingtonOp witnessW witnessOmega witnessIbar g i α 0 1 = 0) ∧
      (discreteEddingtonOp witnessW witnessOmega witnessIbar g i α 1 0 = 0) := by
    intro g i α
    have hφ : witnessPhiPrev g i ≠ 0 := by dsimp [witnessPhiPrev]; positivity
    have hg1 : ((g : ℝ) + 1) ≠ 0 := by positivity
    simp only [discreteEddingtonOp_apply, Fin.sum_univ_four, witnessOmega, witnessW, witnessIbar,
      normCornerIntensity_apply]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp
    · field_simp [hpi.ne', hφ, hg1]; dsimp only [witnessPhiPrev]; ring
    · field_simp [hpi.ne', hφ, hg1]; dsimp only [witnessPhiPrev]; ring
  have hed_num : ∀ g i,
      discreteEddingtonOp witnessW witnessOmega witnessIbar g i 0 0 0 = 9 / 20 ∧
      discreteEddingtonOp witnessW witnessOmega witnessIbar g i 1 0 0 = 9 / 20 ∧
      discreteEddingtonOp witnessW witnessOmega witnessIbar g i 2 0 0 = 11 / 20 ∧
      discreteEddingtonOp witnessW witnessOmega witnessIbar g i 3 0 0 = 11 / 20 ∧
      discreteEddingtonOp witnessW witnessOmega witnessIbar g i 0 1 1 = 11 / 20 ∧
      discreteEddingtonOp witnessW witnessOmega witnessIbar g i 1 1 1 = 9 / 20 ∧
      discreteEddingtonOp witnessW witnessOmega witnessIbar g i 2 1 1 = 9 / 20 ∧
      discreteEddingtonOp witnessW witnessOmega witnessIbar g i 3 1 1 = 11 / 20 := fun g i ↦ by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      (first | rw [(hed_val g i _).1] | rw [(hed_val g i _).2.1]) <;>
      fin_cases g <;> simp [witnessIRaw] <;> norm_num
  have hed_grid_eq :
      fvEddingtonGridOfCorner
          (fun g i α ↦ discreteEddingtonOp witnessW witnessOmega witnessIbar g i α) =
        fun _ _ ↦
          { fxxCell := 1 / 2, fyyCell := 1 / 2, fxxL := 11 / 20, fxyL := 0,
            fxxR := 9 / 20, fxyR := 0, fyyB := 11 / 20, fxyB := 0,
            fyyT := 9 / 20, fxyT := 0 } := by
    ext g i <;>
      simp only [fvEddingtonGridOfCorner_fxxCell, fvEddingtonGridOfCorner_fyyCell,
        fvEddingtonGridOfCorner_fxxL, fvEddingtonGridOfCorner_fxyL,
        fvEddingtonGridOfCorner_fxxR, fvEddingtonGridOfCorner_fxyR,
        fvEddingtonGridOfCorner_fyyB, fvEddingtonGridOfCorner_fxyB,
        fvEddingtonGridOfCorner_fyyT, fvEddingtonGridOfCorner_fxyT,
        Fin.sum_univ_four, Fin.isValue, (hed_num g i).1, (hed_num g i).2.1, (hed_num g i).2.2.1,
        (hed_num g i).2.2.2.1, (hed_num g i).2.2.2.2.1, (hed_num g i).2.2.2.2.2.1,
        (hed_num g i).2.2.2.2.2.2.1, (hed_num g i).2.2.2.2.2.2.2, (hed_val g i _).2.2.1] <;>
      norm_num
  have hbf_axis : ∀ (j : Fin 2) (n_f : EuclideanSpace ℝ (Fin 3)),
      (∀ m, ‖witnessOmega m‖ = 1 → |⟪witnessOmega m, n_f⟫_ℝ| =
        |(witnessOmega m).ofLp j.castSucc|) → ∀ g i α,
      discreteBoundaryFactorOp witnessW witnessOmega (fun _ _ ↦ n_f) witnessIbar g i α =
        discreteEddingtonOp witnessW witnessOmega witnessIbar g i α j.castSucc j.castSucc :=
    fun j n_f hn g i α ↦ by
    rw [discreteBoundaryFactorOp_def, discreteEddingtonOp_apply]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hnorm : ‖witnessOmega m‖ = 1 := by fin_cases m <;> simp [witnessOmega]
    have hsq : |⟪n_f, witnessOmega m⟫_ℝ| =
        (witnessOmega m).ofLp j.castSucc * (witnessOmega m).ofLp j.castSucc := by
      rw [real_inner_comm, hn m hnorm]; fin_cases m <;> fin_cases j <;> simp [witnessOmega]
    rw [hsq]; ring
  have hbf_x : ∀ n_f, n_f = fvUnitX ∨ n_f = -fvUnitX → ∀ g i α,
      discreteBoundaryFactorOp witnessW witnessOmega (fun _ _ ↦ n_f) witnessIbar g i α =
        discreteEddingtonOp witnessW witnessOmega witnessIbar g i α 0 0 := fun n_f hn g i α ↦
    hbf_axis 0 n_f (fun m _ ↦ by
      rcases hn with rfl | rfl <;> fin_cases m <;>
        simp [fvUnitX_def, witnessOmega, EuclideanSpace.inner_single_left]) g i α
  have hbf_y : ∀ n_f, n_f = fvUnitY ∨ n_f = -fvUnitY → ∀ g i α,
      discreteBoundaryFactorOp witnessW witnessOmega (fun _ _ ↦ n_f) witnessIbar g i α =
        discreteEddingtonOp witnessW witnessOmega witnessIbar g i α 1 1 := fun n_f hn g i α ↦
    hbf_axis 1 n_f (fun m _ ↦ by
      rcases hn with rfl | rfl <;> fin_cases m <;>
        simp [fvUnitY_def, witnessOmega, EuclideanSpace.inner_single_left]) g i α
  have hbf_grid_eq : fvBoundaryGridOfHo witnessW witnessOmega witnessIbar =
      fun _ _ ↦ { βL := 11 / 20, βR := 9 / 20, βB := 11 / 20, βT := 9 / 20 } := by
    ext g i <;> rw [fvBoundaryGridOfHo_def] <;> dsimp
    · rw [hbf_x _ (Or.inr rfl), hbf_x _ (Or.inr rfl),
        (hed_num g i).2.2.1, (hed_num g i).2.2.2.1]; norm_num
    · rw [hbf_x _ (Or.inl rfl), hbf_x _ (Or.inl rfl),
        (hed_num g i).1, (hed_num g i).2.1]; norm_num
    · rw [hbf_y _ (Or.inr rfl), hbf_y _ (Or.inr rfl),
        (hed_num g i).2.2.2.2.1, (hed_num g i).2.2.2.2.2.2.2]; norm_num
    · rw [hbf_y _ (Or.inl rfl), hbf_y _ (Or.inl rfl),
        (hed_num g i).2.2.2.2.2.1, (hed_num g i).2.2.2.2.2.2.1]; norm_num
  have hin_grid_eq : fvInflowGridOfCorner witnessW witnessOmega witnessInflow witnessInflow =
      fun g _ ↦
        { inL := -(3 / 2 : ℝ) * Real.pi * ((g : ℝ) + 1),
          inR := -(1 / 2 : ℝ) * Real.pi * ((g : ℝ) + 1),
          inB := -(3 / 2 : ℝ) * Real.pi * ((g : ℝ) + 1),
          inT := -(1 / 2 : ℝ) * Real.pi * ((g : ℝ) + 1) } := by
    ext g i <;> rw [fvInflowGridOfCorner_def] <;> dsimp <;>
      simp [discreteInflowFluxOp_def, Fin.sum_univ_four, fvUnitX_def, fvUnitY_def,
        witnessOmega, witnessW, witnessInflow, EuclideanSpace.inner_single_left] <;>
      norm_num <;> ring
  exact ⟨hed_grid_eq, hbf_grid_eq, hin_grid_eq⟩

private lemma sumFVCellUnknowns_fin2 (U : Fin 2 → FVCellUnknowns) :
    sumFVCellUnknowns U =
      { energyCell := (U 0).energyCell + (U 1).energyCell,
        energyL := (U 0).energyL + (U 1).energyL, energyR := (U 0).energyR + (U 1).energyR,
        energyB := (U 0).energyB + (U 1).energyB, energyT := (U 0).energyT + (U 1).energyT,
        fluxXL := (U 0).fluxXL + (U 1).fluxXL, fluxXR := (U 0).fluxXR + (U 1).fluxXR,
        fluxYB := (U 0).fluxYB + (U 1).fluxYB, fluxYT := (U 0).fluxYT + (U 1).fluxYT } :=
  FVCellUnknowns.ext (Fin.sum_univ_two fun g ↦ (U g).energyCell)
    (Fin.sum_univ_two fun g ↦ (U g).energyL) (Fin.sum_univ_two fun g ↦ (U g).energyR)
    (Fin.sum_univ_two fun g ↦ (U g).energyB) (Fin.sum_univ_two fun g ↦ (U g).energyT)
    (Fin.sum_univ_two fun g ↦ (U g).fluxXL) (Fin.sum_univ_two fun g ↦ (U g).fluxXR)
    (Fin.sum_univ_two fun g ↦ (U g).fluxYB) (Fin.sum_univ_two fun g ↦ (U g).fluxYT)

private lemma fvGreyEddingtonGrid_const {G X : ℕ} (U : Fin G → Fin X → FVCellUnknowns)
    (F₀ : FVEddingtonGrid) (i : Fin X)
    (hc : (sumFVCellUnknowns (fun g ↦ U g i)).energyCell ≠ 0)
    (hL : (sumFVCellUnknowns (fun g ↦ U g i)).energyL ≠ 0)
    (hR : (sumFVCellUnknowns (fun g ↦ U g i)).energyR ≠ 0)
    (hB : (sumFVCellUnknowns (fun g ↦ U g i)).energyB ≠ 0)
    (hT : (sumFVCellUnknowns (fun g ↦ U g i)).energyT ≠ 0) :
    fvGreyEddingtonGrid U (fun _ _ ↦ F₀) i = F₀ := by
  ext <;> refine (div_eq_iff ?_).mpr (Finset.mul_sum _ _ _).symm <;>
    first | exact hc | exact hL | exact hR | exact hB | exact hT

private lemma fvGreyBoundaryGrid_const {G X : ℕ} (U : Fin G → Fin X → FVCellUnknowns)
    (β₀ : FVBoundaryGrid) (i : Fin X)
    (hL : (sumFVCellUnknowns (fun g ↦ U g i)).energyL ≠ 0)
    (hR : (sumFVCellUnknowns (fun g ↦ U g i)).energyR ≠ 0)
    (hB : (sumFVCellUnknowns (fun g ↦ U g i)).energyB ≠ 0)
    (hT : (sumFVCellUnknowns (fun g ↦ U g i)).energyT ≠ 0) :
    fvGreyBoundaryGrid U (fun _ _ ↦ β₀) i = β₀ := by
  ext <;> refine (div_eq_iff ?_).mpr (Finset.mul_sum _ _ _).symm <;>
    first | exact hL | exact hR | exact hB | exact hT

private lemma fvGreyInflowGrid_fin2 (F : Fin 2 → Fin 1 → FVInflowGrid) :
    fvGreyInflowGrid F 0 =
      { inL := (F 0 0).inL + (F 1 0).inL, inR := (F 0 0).inR + (F 1 0).inR,
        inB := (F 0 0).inB + (F 1 0).inB, inT := (F 0 0).inT + (F 1 0).inT } :=
  FVInflowGrid.ext (Fin.sum_univ_two fun g ↦ (F g 0).inL) (Fin.sum_univ_two fun g ↦ (F g 0).inR)
    (Fin.sum_univ_two fun g ↦ (F g 0).inB) (Fin.sum_univ_two fun g ↦ (F g 0).inT)

private lemma witnessUfv_sum (i : Fin (1 * 1)) :
    sumFVCellUnknowns (fun g ↦ witnessUfv g i) =
      { energyCell := 12 * Real.pi, energyL := (40 / 3 : ℝ) * Real.pi,
        energyR := (280 / 27 : ℝ) * Real.pi, energyB := (40 / 3 : ℝ) * Real.pi,
        energyT := (280 / 27 : ℝ) * Real.pi, fluxXL := (5 / 3 : ℝ) * Real.pi,
        fluxXR := (5 / 3 : ℝ) * Real.pi, fluxYB := (5 / 3 : ℝ) * Real.pi,
        fluxYT := (5 / 3 : ℝ) * Real.pi } := by
  rw [sumFVCellUnknowns_fin2]; ext <;> simp [witnessUfv] <;> ring

private lemma witness_κEB (i : Fin (1 * 1)) :
    fvGreyOpacityE (fun g i ↦ witnessKappaFn g (witnessT0 i)) witnessUfv i = 5 / 3 ∧
    fvGreyOpacityB (fun g i ↦ witnessKappaFn g (witnessT0 i))
      (fun g i ↦ witnessBFn g (witnessT0 i)) i = 5 / 3 := by
  have hpi : 0 < Real.pi := Real.pi_pos
  refine ⟨?_, ?_⟩
  · rw [fvGreyOpacityE_def, witnessUfv_sum i, Fin.sum_univ_two]
    simp [witnessUfv, witnessKappaFn]; field_simp [hpi.ne']; ring
  · rw [fvGreyOpacityB_def, Fin.sum_univ_two, Fin.sum_univ_two,
      witnessB_eval 0 i, witnessB_eval 1 i]; dsimp [witnessKappaFn]; norm_num

private lemma witness_pod_grids :
    fvEddingtonGridOfCorner
        (fun g i α ↦ podEddingtonExpansion witnessW witnessOmega witnessU1 witnessLambda g i α) =
      fvEddingtonGridOfCorner
        (fun g i α ↦ discreteEddingtonOp witnessW witnessOmega witnessIbar g i α) ∧
    fvBoundaryGridOfPod witnessW witnessOmega witnessU1 witnessLambda =
      fvBoundaryGridOfHo witnessW witnessOmega witnessIbar := by
  have hΛ_mem : witnessIbar = witnessU1 *ᵥ witnessLambda := by
    ext p; simp only [witnessU1, witnessLambda, Matrix.mulVec, dotProduct, Finset.univ_unique,
      Fin.default_eq_zero, Finset.sum_singleton, div_mul_cancel₀ _ witnessNormW_pos.ne']
  let nΓ : Fin (1 * 1) → Fin 4 → EuclideanSpace ℝ (Fin 3) :=
    fun _ _ ↦ EuclideanSpace.single 0 1
  refine ⟨congrArg fvEddingtonGridOfCorner (funext fun g ↦ funext fun i ↦ funext fun α ↦
    (podClosure_exact_of_mem_range witnessW witnessOmega nΓ witnessU1 hΛ_mem g i α).1),
    fvBoundaryGridOfPod_eq_fvBoundaryGridOfHo_of_mem_range witnessW witnessOmega witnessU1 hΛ_mem⟩

/-- **Non-degenerate intended-domain witness** (`G = 2, M = 4, Nx = 1, Ny = 1, X_f = 4, N = 2,
k = 1`): there exist distinct positive opacities `κ_fn 0 (T₀ 0) ≠ κ_fn 1 (T₀ 0)`, distinct
Planckians `B_fn 0 (T₀ 0) ≠ B_fn 1 (T₀ 0)` obeying `4π ∑_g B_g(T₀) = c a_R T₀^4`, positive
quadrature weights summing to `4π`, unit 3D directions `Ω m`, strictly positive anisotropic
multigroup face fluxes `(fluxXL, fluxXR, fluxYB, fluxYT)` avoiding `0 / 0` in `fvGreyOpacityFlux`,
a `W`-orthonormal rank-1 POD basis `U_1`, a full `(Nx * Ny + X_f) * G × N` snapshot matrix `Φ`
with independent-grid cell moments `fullPhiCellMoments Φ 1 g 0 ≠ c * (U_fv g 0).energyCell`, an
Algorithm 1 inner fixed point `inner` with unique Stage-2 `SatisfiesGreyFVLOQD` solution, a
coupled `SatisfiesROMTimeStepWithPhi` solution, and an Algorithm 2 `IsFOMOuterStep` fixed point
solving `SatisfiesFOMTimeStep`. -/
theorem exists_nontrivial_independentGrid_rom_and_fom_witness :
    ∃ (w : Fin 4 → ℝ) (Ω : Fin 4 → EuclideanSpace ℝ (Fin 3))
      (κ_fn B_fn : Fin 2 → ℝ → ℝ)
      (I_inPlus I_inMinus : Fin 2 → Fin 4 → Fin (1 * 1) → Fin 4 → ℝ)
      (Ibar_prev Ibar : (Fin 2 × Fin 4 × Fin (1 * 1) × Fin 4) → ℝ)
      (T₀ : Fin (1 * 1) → ℝ) (ε : ℝ → ℝ)
      (U_1 : Matrix (Fin 2 × Fin 4 × Fin (1 * 1) × Fin 4) (Fin 1) ℝ)
      (φ_hist : Fin 2 → Fin (2 * (1 * 1 + 4)) → ℝ)
      (U_fv : Fin 2 → Fin (1 * 1) → FVCellUnknowns) (Λ : Fin 1 → ℝ),
      let mesh := rectCornerCellMesh 1 1 1 1
      let W := scbWeightMatrix 2 w mesh.area
      let Φ := fullPhiSnapshotMatrix φ_hist
      let F_ed := fvEddingtonGridOfCorner (fun g i α ↦ podEddingtonExpansion w Ω U_1 Λ g i α)
      let β := fvBoundaryGridOfPod w Ω U_1 Λ
      let F_in := fvInflowGridOfCorner w Ω I_inPlus I_inMinus
      let inner : ROMInnerState 2 1 1 :=
        ⟨U_fv, fun i ↦ sumFVCellUnknowns (fun g ↦ U_fv g i), T₀⟩
      let fomState : FOMOuterState 2 4 1 1 := ⟨Ibar, U_fv, T₀⟩
      (∀ m, 0 < w m) ∧ (∑ m, w m = 4 * Real.pi) ∧ (∀ m, ‖Ω m‖ = 1) ∧
      κ_fn 0 (T₀ 0) ≠ κ_fn 1 (T₀ 0) ∧ B_fn 0 (T₀ 0) ≠ B_fn 1 (T₀ 0) ∧
      (∀ g i, 0 < κ_fn g (T₀ i)) ∧ (∀ p, 0 < Ibar_prev p) ∧ (∀ p, 0 < Ibar p) ∧
      (∀ g i, 0 < (U_fv g i).fluxXL ∧ 0 < (U_fv g i).fluxXR ∧
        0 < (U_fv g i).fluxYB ∧ 0 < (U_fv g i).fluxYT) ∧
      (∀ g, fullPhiCellMoments Φ 1 g 0 ≠ 1 * (U_fv g 0).energyCell) ∧
      Matrix.IsQOrthonormal W U_1 ∧ Λ ≠ 0 ∧
      IsROMInnerStep 1 (4 * Real.pi) 1 1 1 κ_fn B_fn U_fv F_ed β F_in T₀ ε inner inner ∧
      (let κ_out := fun g i ↦ κ_fn g (inner.temp i)
       let B_out := fun g i ↦ B_fn g (inner.temp i)
       let U_grey_prev := fun i ↦ sumFVCellUnknowns (fun g ↦ U_fv g i)
       let κFxL := fvGreyOpacityFlux κ_out (fun g i ↦ (inner.fvUnknowns g i).fluxXL)
       let κFxR := fvGreyOpacityFlux κ_out (fun g i ↦ (inner.fvUnknowns g i).fluxXR)
       let κFyB := fvGreyOpacityFlux κ_out (fun g i ↦ (inner.fvUnknowns g i).fluxYB)
       let κFyT := fvGreyOpacityFlux κ_out (fun g i ↦ (inner.fvUnknowns g i).fluxYT)
       ∃! U_grey : Fin (1 * 1) → FVCellUnknowns,
         SatisfiesGreyFVLOQD 1 1 1 1 1 1
           (fvGreyOpacityE κ_out inner.fvUnknowns) (fvGreyOpacityB κ_out B_out)
           κFxL κFxR κFyB κFyT
           (fvGreyCompensation κ_out κFxL (fun g i ↦ (inner.fvUnknowns g i).fluxXL)
             inner.fvUnknowns)
           (fvGreyCompensation κ_out κFxR (fun g i ↦ (inner.fvUnknowns g i).fluxXR)
             inner.fvUnknowns)
           (fvGreyCompensation κ_out κFyB (fun g i ↦ (inner.fvUnknowns g i).fluxYB)
             inner.fvUnknowns)
           (fvGreyCompensation κ_out κFyT (fun g i ↦ (inner.fvUnknowns g i).fluxYT)
             inner.fvUnknowns)
           U_grey_prev U_grey (fvGreyEddingtonGrid inner.fvUnknowns F_ed)
           (fvGreyBoundaryGrid inner.fvUnknowns β) (fvGreyInflowGrid F_in)
           (fun i ↦ ∑ g, B_out g i)) ∧
      SatisfiesROMTimeStepWithPhi mesh 1 (4 * Real.pi) 1 1 1 w Ω κ_fn B_fn
        I_inPlus I_inMinus W U_1 Ibar_prev
        (fullPhiCellMoments Φ 0) (fullPhiCellMoments Φ 1) T₀ T₀ ε U_fv U_fv Λ ∧
      IsFOMOuterStep mesh 1 (4 * Real.pi) 1 1 1 w Ω κ_fn B_fn
        I_inPlus I_inMinus Ibar T₀ U_fv ε 1 fomState fomState ∧
      SatisfiesFOMTimeStep mesh 1 (4 * Real.pi) 1 1 1 w Ω κ_fn B_fn
        I_inPlus I_inMinus Ibar Ibar T₀ T₀ ε U_fv U_fv := by
  have hpi : 0 < Real.pi := Real.pi_pos
  let mesh := rectCornerCellMesh 1 1 1 1; let Φ := fullPhiSnapshotMatrix witnessPhiHist
  let κ := fun g i ↦ witnessKappaFn g (witnessT0 i); let B := fun g i ↦ witnessBFn g (witnessT0 i)
  rcases witness_pod_grids with ⟨hed_pod_eq, hbf_pod_eq⟩
  rcases witness_eddington_boundary_inflow with ⟨hed_grid_eq, hbf_grid_eq, hin_grid_eq⟩
  have hΦ_cell_0 : fullPhiCellMoments Φ 0 = witnessPhiPrev := by
    dsimp [Φ, witnessPhiHist]; rw [fullPhiCellMoments_fullPhiSnapshotMatrix_pack _ _ 0]; rfl
  have hΦ_cell_1 : fullPhiCellMoments Φ 1 = witnessPhiCurr := by
    dsimp [Φ, witnessPhiHist]; rw [fullPhiCellMoments_fullPhiSnapshotMatrix_pack _ _ 1]; rfl
  have hΦ_ne_fv : ∀ g, fullPhiCellMoments Φ 1 g 0 ≠ 1 * (witnessUfv g 0).energyCell := fun g ↦ by
    rw [hΦ_cell_1]; fin_cases g <;> simp [witnessPhiCurr, witnessUfv]
  have hflux_pos : ∀ g i, 0 < (witnessUfv g i).fluxXL ∧ 0 < (witnessUfv g i).fluxXR ∧
      0 < (witnessUfv g i).fluxYB ∧ 0 < (witnessUfv g i).fluxYT := fun g i ↦ by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> fin_cases g <;> (dsimp [witnessUfv]; positivity)
  have hΛ_mem : witnessIbar = witnessU1 *ᵥ witnessLambda := by
    ext p; simp only [witnessU1, witnessLambda, Matrix.mulVec, dotProduct, Finset.univ_unique,
      Fin.default_eq_zero, Finset.sum_singleton, div_mul_cancel₀ _ witnessNormW_pos.ne']
  have hfv_mloqd : SatisfiesMultigroupFVLOQD 1 1 1 1 1 1 κ B witnessUfv witnessUfv
      (fvEddingtonGridOfCorner
        (fun g i α ↦ discreteEddingtonOp witnessW witnessOmega witnessIbar g i α))
      (fvBoundaryGridOfHo witnessW witnessOmega witnessIbar)
      (fvInflowGridOfCorner witnessW witnessOmega witnessInflow witnessInflow) := by
    rw [satisfiesMultigroupFVLOQD_def, hed_grid_eq, hbf_grid_eq, hin_grid_eq]
    refine ⟨fun g i ↦ ?_, fun _ ↦ ⟨fun ix iy hx ↦ absurd hx (by omega),
      fun ix iy hy ↦ absurd hy (by omega)⟩, fun g ix iy ↦ ?_⟩
    · dsimp [B]; rw [witnessB_eval g i]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> fin_cases g <;> simp [witnessUfv, κ, witnessKappaFn] <;> ring
    · refine ⟨fun _ ↦ ?_, fun _ ↦ ?_, fun _ ↦ ?_, fun _ ↦ ?_⟩ <;>
        fin_cases g <;> simp [witnessUfv] <;> ring
  have hplanck_sb : ∀ i : Fin (1 * 1),
      4 * Real.pi * ∑ g : Fin 2, witnessBFn g (witnessT0 i) =
        1 * (4 * Real.pi) * witnessT0 i ^ 4 := fun i ↦ by
    rw [Fin.sum_univ_two, witnessT0_pow_four i]; dsimp [witnessBFn]; rw [witnessT0_pow_four i]; ring
  have hmeb : SatisfiesDiscreteGreyMEBOp 1 (fun T i ↦ id (T i))
      (fun φ i ↦ 1 * fvGreyOpacityE κ witnessUfv i * φ (i, 0))
      (fun i ↦ -(1 * fvGreyOpacityB κ B i * (4 * Real.pi) * witnessT0 i ^ 4))
      witnessT0 witnessT0 (fvMomentState (fun i ↦ sumFVCellUnknowns (fun g ↦ witnessUfv g i))) := by
    ext i; dsimp only [κ, B]
    simp only [id_eq, Pi.smul_apply, smul_eq_mul, sub_self, Pi.zero_apply, Pi.add_apply,
      fvMomentState_zero, witnessT0_pow_four i, (witness_κEB i).1, (witness_κEB i).2,
      witnessUfv_sum i]; ring
  have hgloqd := satisfiesGreyFVLOQD_of_multigroup hfv_mloqd
    (fun i ↦ by rw [witnessUfv_sum i]; positivity) (fun i ↦ by rw [witnessUfv_sum i]; positivity)
    (fun i ↦ by rw [witnessUfv_sum i]; positivity) (fun i ↦ by rw [witnessUfv_sum i]; positivity)
    (fun i ↦ by rw [witnessUfv_sum i]; positivity)
    (fun i ↦ by
      rw [Fin.sum_univ_two]; dsimp [B]; rw [witnessB_eval 0 i, witnessB_eval 1 i]; norm_num)
    (fvGreyOpacityFlux κ (fun g i ↦ (witnessUfv g i).fluxXL))
    (fvGreyOpacityFlux κ (fun g i ↦ (witnessUfv g i).fluxXR))
    (fvGreyOpacityFlux κ (fun g i ↦ (witnessUfv g i).fluxYB))
    (fvGreyOpacityFlux κ (fun g i ↦ (witnessUfv g i).fluxYT))
  have hlo_fom : SatisfiesLowOrderFVStep 1 (4 * Real.pi) 1 1 1 witnessKappaFn witnessBFn
      witnessUfv witnessUfv
      (fvEddingtonGridOfCorner
        (fun g i α ↦ discreteEddingtonOp witnessW witnessOmega witnessIbar g i α))
      (fvBoundaryGridOfHo witnessW witnessOmega witnessIbar)
      (fvInflowGridOfCorner witnessW witnessOmega witnessInflow witnessInflow)
      witnessT0 witnessT0 id := ⟨hplanck_sb, hfv_mloqd, hgloqd, hmeb⟩
  have hlo_pod : SatisfiesLowOrderFVStep 1 (4 * Real.pi) 1 1 1 witnessKappaFn witnessBFn
      witnessUfv witnessUfv (fvEddingtonGridOfCorner
        (fun g i α ↦ podEddingtonExpansion witnessW witnessOmega witnessU1 witnessLambda g i α))
      (fvBoundaryGridOfPod witnessW witnessOmega witnessU1 witnessLambda)
      (fvInflowGridOfCorner witnessW witnessOmega witnessInflow witnessInflow)
      witnessT0 witnessT0 id := by rw [hed_pod_eq, hbf_pod_eq]; exact hlo_fom
  have hrom_phi : SatisfiesROMTimeStepWithPhi mesh 1 (4 * Real.pi) 1 1 1 witnessW witnessOmega
      witnessKappaFn witnessBFn witnessInflow witnessInflow
      (scbWeightMatrix 2 witnessW mesh.area) witnessU1 witnessIbarPrev
      (fullPhiCellMoments Φ 0) (fullPhiCellMoments Φ 1)
      witnessT0 witnessT0 id witnessUfv witnessUfv witnessLambda := by
    rw [hΦ_cell_0, hΦ_cell_1]; refine ⟨?_, hlo_pod⟩; rw [satisfiesProjectedNBTE_iff]
    have hres0 : nbteResidual (scbTimeMatrix (G := 2) (M := 4) mesh 1 1)
        (nbteTimePrevMatrix (G := 2) (M := 4) mesh 1 1 witnessPhiPrev witnessPhiCurr)
        (nbteTransportMatrix mesh (fun m ↦ projDir2D (witnessOmega m))
          (fun g i ↦ witnessKappaFn g (witnessT0 i)) witnessPhiCurr)
        (nbteSourceVec mesh (fun m ↦ projDir2D (witnessOmega m))
          (fun g i ↦ witnessKappaFn g (witnessT0 i))
          (normCellPlanck witnessPhiCurr (fun g i ↦ witnessBFn g (witnessT0 i)))
          witnessPhiCurr witnessInflow witnessInflow)
        witnessIbarPrev (witnessU1 *ᵥ witnessLambda) = 0 := by
      rw [← hΛ_mem, nbteResidual_scb_eq_zero_iff]; exact witness_nbte_indep
    change ((pgTestMatrix _ _ witnessU1)ᵀ * scbWeightMatrix 2 witnessW mesh.area) *ᵥ _ = 0
    rw [hres0, Matrix.mulVec_zero]
  have hfom : SatisfiesFOMTimeStep mesh 1 (4 * Real.pi) 1 1 1 witnessW witnessOmega witnessKappaFn
      witnessBFn witnessInflow witnessInflow witnessIbar witnessIbar witnessT0 witnessT0 id
      witnessUfv witnessUfv := ⟨witness_nbte_fom, hlo_fom⟩
  have hfom_step := (satisfiesFOMTimeStep_iff_fixedPoint_isFOMOuterStep mesh 1 (4 * Real.pi) 1 1 1
    witnessW witnessOmega witnessKappaFn witnessBFn witnessInflow witnessInflow witnessIbar
    witnessT0 witnessUfv id zero_lt_one ⟨witnessIbar, witnessUfv, witnessT0⟩).mp hfom
  refine ⟨witnessW, witnessOmega, witnessKappaFn, witnessBFn, witnessInflow, witnessInflow,
    witnessIbarPrev, witnessIbar, witnessT0, id, witnessU1, witnessPhiHist, witnessUfv,
    witnessLambda, (fun _ ↦ hpi), (by simp [witnessW]),
    (fun m ↦ by fin_cases m <;> simp [witnessOmega]), (by simp [witnessKappaFn]),
    (by rw [witnessB_eval 0 0, witnessB_eval 1 0]; norm_num),
    (fun g _ ↦ by fin_cases g <;> simp [witnessKappaFn]),
    (fun ⟨g, m, i, α⟩ ↦ by
      rw [witnessIbarPrev, normCornerIntensity_apply]
      refine div_pos ?_ (by dsimp [witnessPhiPrev]; positivity)
      have hpos := witnessIRaw_pos (g, m, i, α)
      dsimp [witnessIRawPrev, witnessInflow]; split_ifs <;> positivity),
    witnessIbar_pos, hflux_pos, hΦ_ne_fv, witness_isQOrthonormal,
    (fun h0 ↦ witnessNormW_pos.ne' (congrFun h0 0)), ?_, ?_, hrom_phi, hfom_step, hfom⟩
  · rw [hed_pod_eq, hbf_pod_eq]; exact ⟨hfv_mloqd, hplanck_sb, hgloqd, hmeb⟩
  · dsimp only; rw [hed_pod_eq, hbf_pod_eq]
    refine ⟨fun i ↦ sumFVCellUnknowns (fun g ↦ witnessUfv g i), hgloqd, fun U_grey hU_grey ↦ ?_⟩
    funext i; have hi0 : i = 0 := Fin.ext (by omega); subst hi0
    dsimp only at hU_grey
    have hcell := hU_grey.1 0; have hbc := hU_grey.2.2 0 0
    have hBsum_eq : ∑ g : Fin 2, witnessBFn g (witnessT0 0) = 3 := by
      rw [Fin.sum_univ_two, witnessB_eval 0 0, witnessB_eval 1 0]; norm_num
    let wf : Fin 2 → Fin (1 * 1) → ℝ := fun g _ ↦ if g.1 = 0 then (2 / 3 : ℝ) * Real.pi else Real.pi
    have hκF : fvGreyOpacityFlux κ wf 0 = 8 / 5 := by
      change (∑ g : Fin 2, witnessKappaFn g (witnessT0 0) * |wf g 0|) / (∑ g : Fin 2, |wf g 0|) = _
      rw [Fin.sum_univ_two, Fin.sum_univ_two]
      simp only [wf, Fin.val_zero, ↓reduceIte, Fin.val_one, one_ne_zero,
        abs_of_pos (by positivity : 0 < (2 / 3 : ℝ) * Real.pi), abs_of_pos hpi, witnessKappaFn]
      field_simp [hpi.ne']; ring
    have hcomp : fvGreyCompensation κ (fvGreyOpacityFlux κ wf) wf witnessUfv 0 = 0 := by
      change (∑ g : Fin 2, (witnessKappaFn g (witnessT0 0) - _) * wf g 0) /
        (sumFVCellUnknowns (fun g ↦ witnessUfv g 0)).energyCell = 0
      rw [hκF, Fin.sum_univ_two]; dsimp [wf, witnessKappaFn]; ring_nf
    have hed_grey_eq : fvGreyEddingtonGrid witnessUfv (fvEddingtonGridOfCorner
        (fun g i α ↦ discreteEddingtonOp witnessW witnessOmega witnessIbar g i α)) 0 =
        { fxxCell := 1 / 2, fyyCell := 1 / 2, fxxL := 11 / 20, fxyL := 0,
          fxxR := 9 / 20, fxyR := 0, fyyB := 11 / 20, fxyB := 0, fyyT := 9 / 20, fxyT := 0 } := by
      rw [hed_grid_eq]
      exact fvGreyEddingtonGrid_const witnessUfv _ 0 (by rw [witnessUfv_sum 0]; positivity)
        (by rw [witnessUfv_sum 0]; positivity) (by rw [witnessUfv_sum 0]; positivity)
        (by rw [witnessUfv_sum 0]; positivity) (by rw [witnessUfv_sum 0]; positivity)
    have hbf_grey_eq :
        fvGreyBoundaryGrid witnessUfv (fvBoundaryGridOfHo witnessW witnessOmega witnessIbar) 0 =
        { βL := 11 / 20, βR := 9 / 20, βB := 11 / 20, βT := 9 / 20 } := by
      rw [hbf_grid_eq]
      exact fvGreyBoundaryGrid_const witnessUfv _ 0 (by rw [witnessUfv_sum 0]; positivity)
        (by rw [witnessUfv_sum 0]; positivity) (by rw [witnessUfv_sum 0]; positivity)
        (by rw [witnessUfv_sum 0]; positivity)
    have hin_grey_eq :
        fvGreyInflowGrid
          (fvInflowGridOfCorner witnessW witnessOmega witnessInflow witnessInflow) 0 =
        { inL := -(9 / 2 : ℝ) * Real.pi, inR := -(3 / 2 : ℝ) * Real.pi,
          inB := -(9 / 2 : ℝ) * Real.pi, inT := -(3 / 2 : ℝ) * Real.pi } := by
      rw [hin_grid_eq, fvGreyInflowGrid_fin2]; ext <;> (norm_num; ring)
    have hflXL : (fun g i ↦ (witnessUfv g i).fluxXL) = wf := by ext g _; fin_cases g <;> rfl
    have hflXR : (fun g i ↦ (witnessUfv g i).fluxXR) = wf := by ext g _; fin_cases g <;> rfl
    have hflYB : (fun g i ↦ (witnessUfv g i).fluxYB) = wf := by ext g _; fin_cases g <;> rfl
    have hflYT : (fun g i ↦ (witnessUfv g i).fluxYT) = wf := by ext g _; fin_cases g <;> rfl
    dsimp only at hcell hbc ⊢; rw [hed_grey_eq, witnessUfv_sum 0] at hcell; rw [witnessUfv_sum 0]
    rw [hflXL, hflXR, hflYB, hflYT, (witness_κEB 0).1, (witness_κEB 0).2, hBsum_eq, hκF, hcomp]
      at hcell
    rw [show finProdFinEquiv (0, 0) = (0 : Fin (1 * 1)) from rfl, hbf_grey_eq, hin_grey_eq] at hbc
    rcases hcell with ⟨hc0, hc1, hc2, hc3, hc4⟩; rcases hbc with ⟨hbL, hbR, hbB, hbT⟩
    have hb1 := hbL rfl; have hb2 := hbR rfl; have hb3 := hbB rfl; have hb4 := hbT rfl
    rcases hU0 : U_grey 0 with ⟨eC, eL, eR, eB, eT, fXL, fXR, fYB, fYT⟩
    simp only [hU0] at hc0 hc1 hc2 hc3 hc4 hb1 hb2 hb3 hb4 ⊢
    ring_nf at hc0 hc1 hc2 hc3 hc4 hb1 hb2 hb3 hb4
    congr 1 <;> linarith

end NontrivialIndependentGridWitness

attribute [nolint defsWithUnderscore] romNBTEUpdateWithPhi IsROMOuterStepWithPhi
  ROMInnerState.fvUnknowns ROMInnerState.greyUnknowns ROMInnerState.temp IsROMInnerStep
  fullPhiSnapshotMatrix fullPhiCellMoments fullPhiFaceMoments packFullPhiHistory
  FOMOuterState.intensity FOMOuterState.fvUnknowns FOMOuterState.temp IsFOMOuterStep

end Papers.arxiv_2308_15375
