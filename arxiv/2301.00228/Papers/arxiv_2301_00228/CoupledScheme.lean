module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Alexander Schlüter, Henning Müller, Sikang Yan, Erik Faust, Ralf Müller, "A Lattice Boltzmann
Method for Elastic Solids Under Plane Strain Deformation", arXiv:2301.00228 (v1),
https://arxiv.org/abs/2301.00228v1. Original paper copyright (c) 2022 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2301_00228.BoundaryAndSync
public import Papers.arxiv_2301_00228.D2Q5LatticeBoltzmann
public import Papers.arxiv_2301_00228.ContinuumElasticity

/-!
# Coupled Plane-Strain Lattice Boltzmann Time-Stepping Scheme and Wave-Speed Realization

End-to-end discrete Lattice Boltzmann time-stepping loop, consistency-error guarantees, periodic
torus Laplacian bridge, and continuum-to-discrete elastic wave-speed realization unifying the
continuum plane strain wave equations (`ContinuumElasticity`), the D2Q5 coupled LBM
parameterization (`D2Q5LatticeBoltzmann`), and the Newmark/boundary/synchronization update
(`BoundaryAndSync`), matching Figure `fig:algorithm` and Section 3 of Schlüter, Müller, Yan,
Faust, and Müller (`arXiv:2301.00228v1`).

## Main declarations

- `Papers.arxiv_2301_00228.computeGridAcc`, `Papers.arxiv_2301_00228.computeGridAcc_def`,
  `Papers.arxiv_2301_00228.initGridState`, `Papers.arxiv_2301_00228.initGridState_def`,
  `Papers.arxiv_2301_00228.initGridState_consistencyError_eq_zero`:
  interior wave-speed Navier–Cauchy / boundary acceleration and equilibrium initialization
  (`fig:algorithm`, equation (8)), proving zero initial consistency error at every node.
- `Papers.arxiv_2301_00228.coupledAlgorithmStep`,
  `Papers.arxiv_2301_00228.coupledAlgorithmStep_def`,
  `Papers.arxiv_2301_00228.coupledMultiStep`,
  `Papers.arxiv_2301_00228.coupledMultiStep_zero`,
  `Papers.arxiv_2301_00228.coupledMultiStep_succ`,
  `Papers.arxiv_2301_00228.boundaryStep_consistencyError_eq_zero`,
  `Papers.arxiv_2301_00228.syncStep_consistencyError_eq_zero`,
  `Papers.arxiv_2301_00228.coupledMultiStep_sync_consistencyError_eq_zero`:
  single and multi-step time loop following `fig:algorithm` with periodic synchronization every
  `syncPeriod` steps, proving zero boundary consistency error at every step and zero global
  consistency error after every synchronized step and every `syncPeriod`-divisible run.
- `Papers.arxiv_2301_00228.periodic_discreteLaplacian2D_eq_neg_periodicLaplacian2D`,
  `Papers.arxiv_2301_00228.coupledLBM_reproduces_elastic_wave_speeds`:
  periodic $N \times N$ torus Laplacian bridge to `-Matrix.periodicLaplacian2D N` and end-to-end
  realization of both continuum elastic wave speeds $c_d = \sqrt{(\lambda + 2\mu)/\rho}$ and
  $c_s = \sqrt{\mu/\rho}$ with CFL stability $c_d \Delta t / \Delta h \le 1$.

## Source correspondence

Corresponds to `templateArxiv.tex` (`arXiv:2301.00228v1`),
Section 3 (`fig:algorithm`, `eq:wave-eqs`, `eq:conditions-parameters`, lines 262–330, 394–483,
565):
- Algorithm and initialization (`\label{fig:algorithm}`, equation (8), lines 277–318):
  `computeGridAcc`, `initGridState`, `initGridState_consistencyError_eq_zero`,
  `coupledAlgorithmStep`, `coupledMultiStep`.
- Boundary reconciliation and periodic synchronization (lines 394–483, 565):
  `boundaryStep_consistencyError_eq_zero`, `syncStep_consistencyError_eq_zero`,
  `coupledMultiStep_sync_consistencyError_eq_zero`.
- Coupled wave-speed realization (`eq:wave-eqs`, `eq:conditions-parameters`, lines 262–275):
  `periodic_discreteLaplacian2D_eq_neg_periodicLaplacian2D`,
  `coupledLBM_reproduces_elastic_wave_speeds`.

## Formalization notes

All proofs in this module rely only on standard Lean axioms. For collegial notes on source-equation
conventions and minor typographical discrepancies in `fig:algorithm` (such as `∇ × u` for `∇ · u`
in the initialization box on line 288 and the omitted $\nabla^\perp$ / $\mathbf{e}_z$ notation on
line 293), see `Papers/arxiv_2301_00228/README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2301_00228

open Elasticity InnerProductSpace Matrix

/-! ### 1. Complete Discrete Solver Initialization and Coupled Time Loop -/

section CoupledSolver

/-- Nodal acceleration combining `lat.boundaryAcc` at boundary nodes with the interior wave-speed
Navier–Cauchy law $\ddot{\mathbf{u}} = c_d^2 \nabla_h \phi - c_s^2 \nabla_h^\perp \psi$. -/
noncomputable def computeGridAcc {Node : Type*} (lat : DiscreteElasticLattice Node)
    (P : PlaneStrainLBMParams) (st : PlaneStrainGridState Node) (k : Node) :
    EuclideanSpace ℝ (Fin 2) :=
  if lat.isBoundary k then lat.boundaryAcc k st.u st.uDot
  else P.cDil ^ 2 • lat.fdGrad st.phi k - P.cShear ^ 2 • lat.fdRotGrad st.psi k

/-- Definitional unfolding of `computeGridAcc`. -/
theorem computeGridAcc_def {Node : Type*} (lat : DiscreteElasticLattice Node)
    (P : PlaneStrainLBMParams) (st : PlaneStrainGridState Node) (k : Node) :
    computeGridAcc lat P st k =
      if lat.isBoundary k then lat.boundaryAcc k st.u st.uDot
      else P.cDil ^ 2 • lat.fdGrad st.phi k - P.cShear ^ 2 • lat.fdRotGrad st.psi k := by
  rfl

/-- Equilibrium initialization of `PlaneStrainGridState` from initial displacement `u0` and initial
velocity `uDot0`: computes $\psi_0 = \nabla_h \times \mathbf{u}_0$ and
$\phi_0 = \nabla_h \cdot \mathbf{u}_0$ by finite differences, initializes $f_\psi, f_\phi$ to
zero-flux equilibrium distributions $f^{\mathrm{eq}}(\psi_0, 0)$ and $f^{\mathrm{eq}}(\phi_0, 0)$,
and evaluates the corresponding initial nodal accelerations. -/
noncomputable def initGridState {Node : Type*} (lat : DiscreteElasticLattice Node)
    (P : PlaneStrainLBMParams) (u0 uDot0 : Node → EuclideanSpace ℝ (Fin 2)) :
    PlaneStrainGridState Node :=
  let psi0 : Node → ℝ := lat.fdCurl u0
  let phi0 : Node → ℝ := lat.fdDiv u0
  { u := u0
    uDot := uDot0
    uDDot := fun k ↦
      if lat.isBoundary k then lat.boundaryAcc k u0 uDot0
      else P.cDil ^ 2 • lat.fdGrad phi0 k - P.cShear ^ 2 • lat.fdRotGrad psi0 k
    psi := psi0
    phi := phi0
    fPsi := fun k ↦ eqDist P.a0Psi P.aPsi 1 P.latticeSpeed (psi0 k) 0
    fPhi := fun k ↦ eqDist P.a0Phi P.aPhi 1 P.latticeSpeed (phi0 k) 0 }

/-- Definitional unfolding of `initGridState`. -/
theorem initGridState_def {Node : Type*} (lat : DiscreteElasticLattice Node)
    (P : PlaneStrainLBMParams) (u0 uDot0 : Node → EuclideanSpace ℝ (Fin 2)) :
    initGridState lat P u0 uDot0 =
      { u := u0
        uDot := uDot0
        uDDot := fun k ↦
          if lat.isBoundary k then lat.boundaryAcc k u0 uDot0
          else P.cDil ^ 2 • lat.fdGrad (lat.fdDiv u0) k -
            P.cShear ^ 2 • lat.fdRotGrad (lat.fdCurl u0) k
        psi := lat.fdCurl u0
        phi := lat.fdDiv u0
        fPsi := fun k ↦ eqDist P.a0Psi P.aPsi 1 P.latticeSpeed (lat.fdCurl u0 k) 0
        fPhi := fun k ↦ eqDist P.a0Phi P.aPhi 1 P.latticeSpeed (lat.fdDiv u0 k) 0 } := by
  rfl

/-- Equilibrium initialization produces identically zero consistency error at every lattice node. -/
theorem initGridState_consistencyError_eq_zero {Node : Type*} (lat : DiscreteElasticLattice Node)
    (P : PlaneStrainLBMParams) (u0 uDot0 : Node → EuclideanSpace ℝ (Fin 2)) (k : Node) :
    let st0 := initGridState lat P u0 uDot0
    consistencyError (st0.fPsi k) (st0.fPhi k) (lat.fdCurl st0.u k) (lat.fdDiv st0.u k) = 0 := by
  intro st0
  rw [consistencyError_eq_zero_iff, isConsistentDist_iff]
  simp only [st0, initGridState_def]
  exact ⟨by rw [macroMoment_eqDist, P.isAdmissible_psi.weight_sum, one_mul],
    by rw [macroMoment_eqDist, P.isAdmissible_phi.weight_sum, one_mul]⟩

/-- Single coupled time step of the plane-strain lattice Boltzmann scheme:
1. Compute nodal accelerations `acc` via `computeGridAcc`.
2. Advance displacement `uNext` and velocity `uDotNext` by explicit Newmark integration.
3. Compute finite-difference rotation `psiFD` and dilatation `phiFD` from `uNext` and reconcile
   boundary distributions via `boundaryDistReset`.
4. Stream and collide interior distributions via `modifiedBGKCollision` (using time-averaged
   distributions when streaming from a boundary node and standard BGK collision otherwise) along
   each upwind link `predNode k α`.
5. When `doSync` is `true`, overwrite `psi`, `phi`, `fPsi`, and `fPhi` globally via
   `boundaryDistReset`. -/
noncomputable def coupledAlgorithmStep {Node : Type*} (lat : DiscreteElasticLattice Node)
    (P : PlaneStrainLBMParams) (predNode : Node → D2Q5Dir → Option Node) (doSync : Bool)
    (st : PlaneStrainGridState Node) : PlaneStrainGridState Node :=
  let acc : Node → EuclideanSpace ℝ (Fin 2) := fun k ↦ computeGridAcc lat P st k
  let uNext : Node → EuclideanSpace ℝ (Fin 2) :=
    fun k ↦ newmarkDispStep P.dt (st.u k) (st.uDot k) (acc k)
  let uDotNext : Node → EuclideanSpace ℝ (Fin 2) :=
    fun k ↦ newmarkVelStep P.dt (st.uDot k) (acc k)
  let psiFD : Node → ℝ := lat.fdCurl uNext
  let phiFD : Node → ℝ := lat.fdDiv uNext
  let fPsiBound : Node → D2Q5Dir → ℝ := fun k ↦
    if lat.isBoundary k then
      boundaryDistReset P.a0Psi P.aPsi 1 P.latticeSpeed (psiFD k) (st.fPsi k)
    else st.fPsi k
  let fPhiBound : Node → D2Q5Dir → ℝ := fun k ↦
    if lat.isBoundary k then
      boundaryDistReset P.a0Phi P.aPhi 1 P.latticeSpeed (phiFD k) (st.fPhi k)
    else st.fPhi k
  let fPsiStream : Node → D2Q5Dir → ℝ := fun k α ↦
    if lat.isBoundary k then fPsiBound k α
    else match predNode k α with
      | some src => modifiedBGKCollision P.dt (P.dt / 2) P.a0Psi P.aPsi 1 P.latticeSpeed
          (lat.isBoundary src) (fPsiBound src) (st.fPsi src) α
      | none => st.fPsi k α
  let fPhiStream : Node → D2Q5Dir → ℝ := fun k α ↦
    if lat.isBoundary k then fPhiBound k α
    else match predNode k α with
      | some src => modifiedBGKCollision P.dt (P.dt / 2) P.a0Phi P.aPhi 1 P.latticeSpeed
          (lat.isBoundary src) (fPhiBound src) (st.fPhi src) α
      | none => st.fPhi k α
  if doSync then
    let fPsiSync : Node → D2Q5Dir → ℝ := fun k ↦
      boundaryDistReset P.a0Psi P.aPsi 1 P.latticeSpeed (psiFD k) (fPsiStream k)
    let fPhiSync : Node → D2Q5Dir → ℝ := fun k ↦
      boundaryDistReset P.a0Phi P.aPhi 1 P.latticeSpeed (phiFD k) (fPhiStream k)
    { u := uNext
      uDot := uDotNext
      uDDot := acc
      psi := psiFD
      phi := phiFD
      fPsi := fPsiSync
      fPhi := fPhiSync }
  else
    { u := uNext
      uDot := uDotNext
      uDDot := acc
      psi := fun k ↦ macroMoment (fPsiStream k)
      phi := fun k ↦ macroMoment (fPhiStream k)
      fPsi := fPsiStream
      fPhi := fPhiStream }

/-- Definitional unfolding of `coupledAlgorithmStep`. -/
theorem coupledAlgorithmStep_def {Node : Type*} (lat : DiscreteElasticLattice Node)
    (P : PlaneStrainLBMParams) (predNode : Node → D2Q5Dir → Option Node) (doSync : Bool)
    (st : PlaneStrainGridState Node) :
    coupledAlgorithmStep lat P predNode doSync st =
      let acc : Node → EuclideanSpace ℝ (Fin 2) := fun k ↦ computeGridAcc lat P st k
      let uNext : Node → EuclideanSpace ℝ (Fin 2) :=
        fun k ↦ newmarkDispStep P.dt (st.u k) (st.uDot k) (acc k)
      let uDotNext : Node → EuclideanSpace ℝ (Fin 2) :=
        fun k ↦ newmarkVelStep P.dt (st.uDot k) (acc k)
      let psiFD : Node → ℝ := lat.fdCurl uNext
      let phiFD : Node → ℝ := lat.fdDiv uNext
      let fPsiBound : Node → D2Q5Dir → ℝ := fun k ↦
        if lat.isBoundary k then
          boundaryDistReset P.a0Psi P.aPsi 1 P.latticeSpeed (psiFD k) (st.fPsi k)
        else st.fPsi k
      let fPhiBound : Node → D2Q5Dir → ℝ := fun k ↦
        if lat.isBoundary k then
          boundaryDistReset P.a0Phi P.aPhi 1 P.latticeSpeed (phiFD k) (st.fPhi k)
        else st.fPhi k
      let fPsiStream : Node → D2Q5Dir → ℝ := fun k α ↦
        if lat.isBoundary k then fPsiBound k α
        else match predNode k α with
          | some src => modifiedBGKCollision P.dt (P.dt / 2) P.a0Psi P.aPsi 1 P.latticeSpeed
              (lat.isBoundary src) (fPsiBound src) (st.fPsi src) α
          | none => st.fPsi k α
      let fPhiStream : Node → D2Q5Dir → ℝ := fun k α ↦
        if lat.isBoundary k then fPhiBound k α
        else match predNode k α with
          | some src => modifiedBGKCollision P.dt (P.dt / 2) P.a0Phi P.aPhi 1 P.latticeSpeed
              (lat.isBoundary src) (fPhiBound src) (st.fPhi src) α
          | none => st.fPhi k α
      if doSync then
        { u := uNext
          uDot := uDotNext
          uDDot := acc
          psi := psiFD
          phi := phiFD
          fPsi := fun k ↦ boundaryDistReset P.a0Psi P.aPsi 1 P.latticeSpeed (psiFD k) (fPsiStream k)
          fPhi := fun k ↦
            boundaryDistReset P.a0Phi P.aPhi 1 P.latticeSpeed (phiFD k) (fPhiStream k) }
      else
        { u := uNext
          uDot := uDotNext
          uDDot := acc
          psi := fun k ↦ macroMoment (fPsiStream k)
          phi := fun k ↦ macroMoment (fPhiStream k)
          fPsi := fPsiStream
          fPhi := fPhiStream } := by
  rfl

/-- On boundary nodes (`lat.isBoundary k = true`), every coupled algorithm step (with or without
periodic synchronization) reconciles `fPsi` and `fPhi` so that the consistency error vanishes
identically. -/
theorem boundaryStep_consistencyError_eq_zero {Node : Type*} (lat : DiscreteElasticLattice Node)
    (P : PlaneStrainLBMParams) (predNode : Node → D2Q5Dir → Option Node) (doSync : Bool)
    (st : PlaneStrainGridState Node) {k : Node} (hk : lat.isBoundary k = true) :
    let st' := coupledAlgorithmStep lat P predNode doSync st
    consistencyError (st'.fPsi k) (st'.fPhi k) (lat.fdCurl st'.u k) (lat.fdDiv st'.u k) = 0 := by
  have hpsi := P.isAdmissible_psi.weight_sum
  have hphi := P.isAdmissible_phi.weight_sum
  cases doSync <;>
    simp only [coupledAlgorithmStep_def, hk, ↓reduceIte, Bool.false_eq_true] <;>
    exact consistencyError_after_sync_eq_zero hpsi hphi 1 P.latticeSpeed _ _ _ _

/-- When periodic synchronization (`doSync = true`) is executed, the consistency error vanishes
identically at every lattice node (boundary, second-row, and interior). -/
theorem syncStep_consistencyError_eq_zero {Node : Type*} (lat : DiscreteElasticLattice Node)
    (P : PlaneStrainLBMParams) (predNode : Node → D2Q5Dir → Option Node)
    (st : PlaneStrainGridState Node) (k : Node) :
    let st' := coupledAlgorithmStep lat P predNode true st
    consistencyError (st'.fPsi k) (st'.fPhi k) (lat.fdCurl st'.u k) (lat.fdDiv st'.u k) = 0 := by
  have hpsi := P.isAdmissible_psi.weight_sum
  have hphi := P.isAdmissible_phi.weight_sum
  simp only [coupledAlgorithmStep_def, ↓reduceIte]
  exact consistencyError_after_sync_eq_zero hpsi hphi 1 P.latticeSpeed _ _ _ _

/-- Multi-step execution of the coupled plane-strain lattice Boltzmann loop for `steps` time steps
with time-varying lattice specification `latStep` (allowing time-dependent Dirichlet or Neumann
loads) and periodic synchronization every `syncPeriod` completed steps (`syncPeriod = 0` disables
synchronization). -/
noncomputable def coupledMultiStep {Node : Type*} (latStep : ℕ → DiscreteElasticLattice Node)
    (P : PlaneStrainLBMParams) (predNode : Node → D2Q5Dir → Option Node)
    (syncPeriod : ℕ) : ℕ → PlaneStrainGridState Node → PlaneStrainGridState Node
  | 0, st => st
  | m + 1, st =>
      let stPrev := coupledMultiStep latStep P predNode syncPeriod m st
      let doSync := decide (0 < syncPeriod ∧ syncPeriod ∣ (m + 1))
      coupledAlgorithmStep (latStep m) P predNode doSync stPrev

/-- Zero-step unfolding of `coupledMultiStep`. -/
@[simp]
theorem coupledMultiStep_zero {Node : Type*} (latStep : ℕ → DiscreteElasticLattice Node)
    (P : PlaneStrainLBMParams) (predNode : Node → D2Q5Dir → Option Node)
    (syncPeriod : ℕ) (st : PlaneStrainGridState Node) :
    coupledMultiStep latStep P predNode syncPeriod 0 st = st := by
  rfl

/-- Successor-step unfolding of `coupledMultiStep`. -/
theorem coupledMultiStep_succ {Node : Type*} (latStep : ℕ → DiscreteElasticLattice Node)
    (P : PlaneStrainLBMParams) (predNode : Node → D2Q5Dir → Option Node)
    (syncPeriod m : ℕ) (st : PlaneStrainGridState Node) :
    coupledMultiStep latStep P predNode syncPeriod (m + 1) st =
      coupledAlgorithmStep (latStep m) P predNode
        (decide (0 < syncPeriod ∧ syncPeriod ∣ (m + 1)))
        (coupledMultiStep latStep P predNode syncPeriod m st) := by
  rfl

/-- Whenever `0 < syncPeriod`, `0 < steps`, and `syncPeriod ∣ steps`, the state after `steps`
iterations of `coupledMultiStep` has identically zero consistency error at every lattice node. -/
theorem coupledMultiStep_sync_consistencyError_eq_zero {Node : Type*}
    (latStep : ℕ → DiscreteElasticLattice Node) (P : PlaneStrainLBMParams)
    (predNode : Node → D2Q5Dir → Option Node) {syncPeriod steps : ℕ}
    (hsync : 0 < syncPeriod) (hsteps : 0 < steps) (hdvd : syncPeriod ∣ steps)
    (st : PlaneStrainGridState Node) (k : Node) :
    let stFinal := coupledMultiStep latStep P predNode syncPeriod steps st
    let latLast := latStep (steps - 1)
    consistencyError (stFinal.fPsi k) (stFinal.fPhi k)
      (latLast.fdCurl stFinal.u k) (latLast.fdDiv stFinal.u k) = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hsteps.ne'
  intro stFinal latLast
  have hdec : decide (0 < syncPeriod ∧ syncPeriod ∣ (m + 1)) = true :=
    decide_eq_true ⟨hsync, hdvd⟩
  have hfin : stFinal = coupledAlgorithmStep (latStep m) P predNode true
      (coupledMultiStep latStep P predNode syncPeriod m st) := by
    dsimp only [stFinal]
    rw [coupledMultiStep_succ, hdec]
  have hlat : latLast = latStep m := rfl
  rw [hfin, hlat]
  exact syncStep_consistencyError_eq_zero (latStep m) P predNode _ k

end CoupledSolver

/-! ### 2. Periodic $N \times N$ Lattice Bridge and End-to-End Wave-Speed Realization -/

section EndToEndWaveRealization

/-- Equivalence between `discreteLaplacian2D` on periodic `ℤ × ℤ` sequences and
`-Matrix.periodicLaplacian2D N` from `PaperLib.NumericalAnalysis.FiniteDifference`. -/
theorem periodic_discreteLaplacian2D_eq_neg_periodicLaplacian2D {N : ℕ} [NeZero N]
    (u : ZMod N × ZMod N → ℝ) (p : ZMod N × ZMod N) :
    discreteLaplacian2D (fun z : ℤ × ℤ ↦ u ((z.1 : ZMod N), (z.2 : ZMod N)))
        ((p.1.val : ℤ), (p.2.val : ℤ)) =
      -(Matrix.periodicLaplacian2D N *ᵥ u) p := by
  rw [discreteLaplacian2D_def, Matrix.periodicLaplacian2D_mulVec]
  have hp1 : ((p.1.val : ℤ) : ZMod N) = p.1 := by simp
  have hp2 : ((p.2.val : ℤ) : ZMod N) = p.2 := by simp
  simp only [Int.cast_add, Int.cast_sub, Int.cast_one, hp1, hp2]
  ring

/-- End-to-end continuum-to-discrete theorem connecting isotropic linear plane strain elasticity
(`IsPlanarEnergyCoercive lam mu`, `0 < rho`) to the coupled D2Q5 lattice Boltzmann scheme:
given Lamé parameters $(\lambda, \mu)$, mass density $\rho > 0$, lattice spacing $\Delta h > 0$,
and stability parameter $a_\phi \in (0, 1/4]$, the coupled parameter bundle
`P : PlaneStrainLBMParams` realizes both continuum wave speeds $c_d = \sqrt{(\lambda + 2\mu)/\rho}$
and $c_s = \sqrt{\mu/\rho}$ on the same lattice spacing $\Delta h$ and time step $\Delta t$,
guarantees the CFL stability condition $c_d \Delta t / \Delta h \le 1$, and implies that any
coupled lattice Boltzmann solutions $F_\phi, F_\psi$ satisfy the exact discrete dilatational and
rotational wave equations with wave speeds $c_d$ and $c_s$. -/
theorem coupledLBM_reproduces_elastic_wave_speeds {lam mu rho dh aPhi : ℝ}
    (hrho : 0 < rho) (hcoerc : IsPlanarEnergyCoercive lam mu)
    (hdh : 0 < dh) (haPhiPos : 0 < aPhi) (haPhiLe : aPhi ≤ (1 : ℝ) / 4) :
    let cDil := pWaveSpeed lam mu rho
    let cShear := sWaveSpeed mu rho
    ∃ P : PlaneStrainLBMParams,
      P.cDil = cDil ∧ P.cShear = cShear ∧ P.dh = dh ∧ P.aPhi = aPhi ∧
      P.cDil * P.dt / P.dh ≤ 1 ∧
      (∀ fPhiSol : ℕ → ℤ × ℤ → D2Q5Dir → ℝ,
        IsLBMSolution P.dt (P.dt / 2) P.a0Phi P.aPhi 1 P.latticeSpeed fPhiSol →
        ∀ n x,
          (macroMoment (fPhiSol (n + 2) x) - 2 * macroMoment (fPhiSol (n + 1) x) +
            macroMoment (fPhiSol n x)) / P.dt ^ 2 =
          cDil ^ 2 *
            (discreteLaplacian2D (fun y ↦ macroMoment (fPhiSol (n + 1) y)) x / P.dh ^ 2)) ∧
      (∀ fPsiSol : ℕ → ℤ × ℤ → D2Q5Dir → ℝ,
        IsLBMSolution P.dt (P.dt / 2) P.a0Psi P.aPsi 1 P.latticeSpeed fPsiSol →
        ∀ n x,
          (macroMoment (fPsiSol (n + 2) x) - 2 * macroMoment (fPsiSol (n + 1) x) +
            macroMoment (fPsiSol n x)) / P.dt ^ 2 =
          cShear ^ 2 *
            (discreteLaplacian2D (fun y ↦ macroMoment (fPsiSol (n + 1) y)) x / P.dh ^ 2)) := by
  let P : PlaneStrainLBMParams :=
    { cDil := pWaveSpeed lam mu rho
      cShear := sWaveSpeed mu rho
      dh := dh
      aPhi := aPhi
      cShear_pos := sWaveSpeed_pos hrho hcoerc.1
      cShear_lt_cDil := sWaveSpeed_lt_pWaveSpeed hrho hcoerc
      dh_pos := hdh
      aPhi_pos := haPhiPos
      aPhi_le_quarter := haPhiLe }
  refine ⟨P, rfl, rfl, rfl, rfl, P.cfl_dilatation_le_one, ?_, ?_⟩
  · intro fPhiSol hF n x
    have hscaled := chopard_discrete_wave_equation_scaled P.dh_pos.ne' P.dt_pos.ne'
      P.aPhi_pos.le P.isAdmissible_phi.weight_sum hF n x
    change _ = (waveSpeedFromParam P.dh P.dt P.aPhi) ^ 2 * _ at hscaled
    rwa [P.waveSpeed_phi_eq] at hscaled
  · intro fPsiSol hF n x
    have hscaled := chopard_discrete_wave_equation_scaled P.dh_pos.ne' P.dt_pos.ne'
      P.aPsi_pos.le P.isAdmissible_psi.weight_sum hF n x
    change _ = (waveSpeedFromParam P.dh P.dt P.aPsi) ^ 2 * _ at hscaled
    rwa [P.waveSpeed_psi_eq] at hscaled

end EndToEndWaveRealization

end Papers.arxiv_2301_00228
