module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rylan C. Paye, Dmitriy Y. Anistratov, Jim
   E. Morel, James S. Warsa, "Reduced-Memory Methods for Linear Discontinuous Discretization of
   the Time-Dependent Boltzmann Transport Equation", arXiv:2305.08983 (arXiv:2305.08983v1),
   https://arxiv.org/abs/2305.08983. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2305_08983.Discretization
public import Papers.arxiv_2305_08983.SlopeReconstruction

/-!
# Coupled Reduced-Memory Time Steps, Nonlinear $\beta$-Coupling, and Step-1 Error

Complete formalization under standard Lean axioms of the coupled reduced-memory LD-BE time-step
schemes in Section 4, the nonlinear coupling analysis of the rate-of-change $\beta$ approximations
in Sections 4.3 and 6, and the discrete 2-norm relative error and first-time-step exactness in
Section 5.1 of Paye, Anistratov, Morel, and Warsa (`arXiv:2305.08983v1`).

## Main declarations

* `Papers.arxiv_2305_08983.IsZeroSlopeStep`, `Papers.arxiv_2305_08983.IsP1Step`,
  `Papers.arxiv_2305_08983.IsSRSLStep`: coupled time-step predicates for the zero-slope, $P_1$,
  and SR-SL reduced-memory schemes, unconditional unique solvability, zero-slope homogeneous
  $L^2$ contractivity depending only on `psiBarPrev`, and exact zero-defect scalar and current
  discrete FSM conservation for `IsP1Step`.
* `Papers.arxiv_2305_08983.IsBetaPhiBarSweep`, `Papers.arxiv_2305_08983.IsBetaPhiBarStep`,
  `Papers.arxiv_2305_08983.isBetaPhiBarSweep_iff_one_sub_beta`,
  `Papers.arxiv_2305_08983.isBetaPhiBarStep_iff_one_sub_beta`,
  `Papers.arxiv_2305_08983.existsUnique_isBetaPhiBarSweep`: coupled $\beta_{\bar{\phi}}$ sweep
  and step predicates, exact equivalence with Eq. (28), and multi-cell sweep solvability.
* `Papers.arxiv_2305_08983.IsBetaLRSweep`, `Papers.arxiv_2305_08983.IsBetaLRStep`,
  `Papers.arxiv_2305_08983.existsUnique_isBetaLRSweep`,
  `Papers.arxiv_2305_08983.betaLRStep_scalar_fsm_conservation`: coupled $\beta_{LR}$ sweep and
  step predicates, multi-cell sweep solvability under corner-factor bounds, and exact zero-defect
  discrete scalar-flux FSM conservation.
* `Papers.arxiv_2305_08983.fixedSourceSweepSolve`,
  `Papers.arxiv_2305_08983.fixedSourceSweepSolve_affine`,
  `Papers.arxiv_2305_08983.exists_not_midpoint_affine_betaPhiBarSweep`,
  `Papers.arxiv_2305_08983.exists_not_midpoint_affine_betaLRSweep`: affineness of linear RMM
  sweeps versus genuine failure of midpoint affineness for $\beta_{\bar{\phi}}$ and $\beta_{LR}$.
* `Papers.arxiv_2305_08983.l2GridVec`, `Papers.arxiv_2305_08983.relL2GridError`,
  `Papers.arxiv_2305_08983.first_step_relL2GridError_eq_zero`,
  `Papers.arxiv_2305_08983.constant_init_all_linear_schemes_coincide_step1`: Euclidean 2-norm
  relative grid error, zero error on the first time step, and exact coincidence of all linear
  reduced-memory schemes under spatially constant initial conditions.

## Source correspondence

* Section 4.1, Eqs. (15)–(16) (lines 376–393): `IsZeroSlopeStep`, `IsP1Step`,
  `existsUnique_isZeroSlopeStep`, `weighted_l2_le_of_isZeroSlopeStep_homogeneous`,
  `existsUnique_isP1Step`, `p1Step_scalar_fsm_conservation`, `p1Step_current_fsm_conservation`.
* Section 4.2, Eqs. (17)–(25) (lines 395–480): `IsSRSLStep`, `existsUnique_isSRSLStep`.
* Section 4.3, Eqs. (26)–(29), and lines
  518–520: `IsBetaPhiBarSweep`, `IsBetaPhiBarStep`, `isBetaPhiBarSweep_iff_one_sub_beta`,
  `isBetaPhiBarStep_iff_one_sub_beta`, `existsUnique_isBetaPhiBarSweep`, `IsBetaLRSweep`,
  `IsBetaLRStep`, `existsUnique_isBetaLRSweep`, `betaLRStep_scalar_fsm_conservation`,
  `fixedSourceSweepSolve_affine`, `exists_not_midpoint_affine_betaPhiBarSweep`,
  `exists_not_midpoint_affine_betaLRSweep`.
* Section 5.1 (lines 549–553): `l2GridVec`, `relL2GridError`,
  `first_step_relL2GridError_eq_zero`, `constant_init_all_linear_schemes_coincide_step1`.
* Section 6 (lines 644–647): nonlinear coupling of $\beta_{\bar{\phi}}$ and $\beta_{LR}$
  transport sweeps.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2305_08983

/-! ### Section 4.1 & 4.2: Coupled time steps for linear reduced-memory schemes -/

/-- Coupled LD-BE time-step predicate using the zero-slope FSM approximation
$\hat{\psi}_{m,i}^{\star,n-1} = 0$. -/
def IsZeroSlopeStep {I M : ℕ} (mesh : SlabMesh I) (quad : AngularQuadrature M)
    (coeff : CellStepCoeff I M) (psiBarPrev psiBar psiHat : Fin M → Fin I → ℝ)
    (psiEdge : Fin M → Fin (I + 1) → ℝ) : Prop :=
  IsModifiedLDBEStep mesh quad coeff psiBarPrev zeroSlopeFSM psiBar psiHat psiEdge

theorem isZeroSlopeStep_def {I M : ℕ} (mesh : SlabMesh I) (quad : AngularQuadrature M)
    (coeff : CellStepCoeff I M) (psiBarPrev psiBar psiHat : Fin M → Fin I → ℝ)
    (psiEdge : Fin M → Fin (I + 1) → ℝ) :
    IsZeroSlopeStep mesh quad coeff psiBarPrev psiBar psiHat psiEdge =
      IsModifiedLDBEStep mesh quad coeff psiBarPrev zeroSlopeFSM psiBar psiHat psiEdge := rfl

@[simp, grind =] theorem isZeroSlopeStep_iff {I M : ℕ} (mesh : SlabMesh I)
    (quad : AngularQuadrature M) (coeff : CellStepCoeff I M)
    (psiBarPrev psiBar psiHat : Fin M → Fin I → ℝ) (psiEdge : Fin M → Fin (I + 1) → ℝ) :
    IsZeroSlopeStep mesh quad coeff psiBarPrev psiBar psiHat psiEdge ↔
      IsModifiedLDBEStep mesh quad coeff psiBarPrev zeroSlopeFSM psiBar psiHat psiEdge := Iff.rfl

/-- Unconditional existence and uniqueness of the coupled zero-slope LD-BE time step. -/
theorem existsUnique_isZeroSlopeStep {I M : ℕ} (mesh : SlabMesh I) (quad : AngularQuadrature M)
    (coeff : CellStepCoeff I M) (psiBarPrev : Fin M → Fin I → ℝ) :
    ∃! sol : (Fin M → Fin I → ℝ) × (Fin M → Fin I → ℝ) × (Fin M → Fin (I + 1) → ℝ),
      IsZeroSlopeStep mesh quad coeff psiBarPrev sol.1 sol.2.1 sol.2.2 :=
  existsUnique_isModifiedLDBEStep mesh quad coeff psiBarPrev zeroSlopeFSM

/-- Homogeneous discrete modal $L^2$ stability bound for `IsZeroSlopeStep`: the output modal energy
is bounded strictly by the previous cell-average energy with zero previous-FSM contribution. -/
theorem weighted_l2_le_of_isZeroSlopeStep_homogeneous {I M : ℕ} {mesh : SlabMesh I}
    {quad : AngularQuadrature M} {coeff : CellStepCoeff I M}
    {psiBarPrev psiBar psiHat : Fin M → Fin I → ℝ} {psiEdge : Fin M → Fin (I + 1) → ℝ}
    (h : IsZeroSlopeStep mesh quad coeff psiBarPrev psiBar psiHat psiEdge)
    (hsrcBar : coeff.sourceBar = 0) (hsrcHat : coeff.sourceHat = 0)
    (hinL : coeff.inflowLeft = 0) (hinR : coeff.inflowRight = 0) :
    (∑ i : Fin I, mesh.cellWidth i *
      ∑ m : Fin M, quad.weight m * ((psiBar m i) ^ 2 + (1 / 3) * (psiHat m i) ^ 2)) ≤
    ∑ i : Fin I, mesh.cellWidth i *
      ∑ m : Fin M, quad.weight m * (psiBarPrev m i) ^ 2 := by
  have hle := weighted_l2_le_of_isModifiedLDBEStep_homogeneous
    ((isZeroSlopeStep_iff mesh quad coeff psiBarPrev psiBar psiHat psiEdge).mp h)
    hsrcBar hsrcHat hinL hinR
  simpa only [zeroSlopeFSM_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    mul_zero, add_zero] using hle

/-- Exact discrete scalar-FSM residual of `IsZeroSlopeStep` against the previous LOSM scalar
moment `phiHatPrev`. -/
theorem zeroSlopeStep_scalar_fsm_defect {I M : ℕ} {mesh : SlabMesh I}
    {quad : AngularQuadrature M} {coeff : CellStepCoeff I M}
    {psiBarPrev psiBar psiHat : Fin M → Fin I → ℝ} {psiEdge : Fin M → Fin (I + 1) → ℝ}
    (phiHatPrev : Fin I → ℝ)
    (h : IsZeroSlopeStep mesh quad coeff psiBarPrev psiBar psiHat psiEdge) (i : Fin I) :
    let phiHat := discScalarMoment quad (fun m ↦ psiHat m i)
    let JBar := discCurrentMoment quad (fun m ↦ psiBar m i)
    let JEdgeR := discCurrentMoment quad (fun m ↦ psiEdge m i.succ)
    let JEdgeL := discCurrentMoment quad (fun m ↦ psiEdge m i.castSucc)
    ((mesh.cellWidth i / (coeff.speed * coeff.dt)) * (phiHat - phiHatPrev i) +
      3 * (JEdgeR + JEdgeL - 2 * JBar) +
      coeff.sigmaA i * mesh.cellWidth i * phiHat) -
      mesh.cellWidth i * coeff.sourceHat i =
      -(mesh.cellWidth i / (coeff.speed * coeff.dt)) * phiHatPrev i := by
  have hdef := modifiedLDBE_scalar_fsm_defect phiHatPrev
    ((isZeroSlopeStep_iff mesh quad coeff psiBarPrev psiBar psiHat psiEdge).mp h) i
  rw [discScalarMoment_zeroSlopeFSM] at hdef
  dsimp only at hdef ⊢; linarith

/-- Coupled LD-BE time-step predicate using the $P_1$ angular-flux FSM reconstruction from stored
LOSM moments `(phiHatPrev, JHatPrev)`. -/
def IsP1Step {I M : ℕ} (mesh : SlabMesh I) (quad : AngularQuadrature M)
    (coeff : CellStepCoeff I M) (psiBarPrev : Fin M → Fin I → ℝ)
    (phiHatPrev JHatPrev : Fin I → ℝ) (psiBar psiHat : Fin M → Fin I → ℝ)
    (psiEdge : Fin M → Fin (I + 1) → ℝ) : Prop :=
  IsModifiedLDBEStep mesh quad coeff psiBarPrev (p1FSM quad phiHatPrev JHatPrev)
    psiBar psiHat psiEdge

theorem isP1Step_def {I M : ℕ} (mesh : SlabMesh I) (quad : AngularQuadrature M)
    (coeff : CellStepCoeff I M) (psiBarPrev : Fin M → Fin I → ℝ)
    (phiHatPrev JHatPrev : Fin I → ℝ) (psiBar psiHat : Fin M → Fin I → ℝ)
    (psiEdge : Fin M → Fin (I + 1) → ℝ) :
    IsP1Step mesh quad coeff psiBarPrev phiHatPrev JHatPrev psiBar psiHat psiEdge =
      IsModifiedLDBEStep mesh quad coeff psiBarPrev (p1FSM quad phiHatPrev JHatPrev)
        psiBar psiHat psiEdge := rfl

@[simp, grind =] theorem isP1Step_iff {I M : ℕ} (mesh : SlabMesh I)
    (quad : AngularQuadrature M) (coeff : CellStepCoeff I M)
    (psiBarPrev : Fin M → Fin I → ℝ) (phiHatPrev JHatPrev : Fin I → ℝ)
    (psiBar psiHat : Fin M → Fin I → ℝ) (psiEdge : Fin M → Fin (I + 1) → ℝ) :
    IsP1Step mesh quad coeff psiBarPrev phiHatPrev JHatPrev psiBar psiHat psiEdge ↔
      IsModifiedLDBEStep mesh quad coeff psiBarPrev (p1FSM quad phiHatPrev JHatPrev)
        psiBar psiHat psiEdge := Iff.rfl

/-- Unconditional existence and uniqueness of the coupled $P_1$ reduced-memory LD-BE time step. -/
theorem existsUnique_isP1Step {I M : ℕ} (mesh : SlabMesh I) (quad : AngularQuadrature M)
    (coeff : CellStepCoeff I M) (psiBarPrev : Fin M → Fin I → ℝ)
    (phiHatPrev JHatPrev : Fin I → ℝ) :
    ∃! sol : (Fin M → Fin I → ℝ) × (Fin M → Fin I → ℝ) × (Fin M → Fin (I + 1) → ℝ),
      IsP1Step mesh quad coeff psiBarPrev phiHatPrev JHatPrev sol.1 sol.2.1 sol.2.2 :=
  existsUnique_isModifiedLDBEStep mesh quad coeff psiBarPrev (p1FSM quad phiHatPrev JHatPrev)

/-- **Exact discrete scalar-flux FSM balance of `IsP1Step`**: replacing $\hat{\psi}_{m,i}^{n-1}$ by
its $P_1$ projection from $(\hat{\phi}_i^{n-1}, \hat{J}_i^{n-1})$ produces zero defect in the
discrete LOSM scalar-flux FSM balance equation. -/
theorem p1Step_scalar_fsm_conservation {I M : ℕ} {mesh : SlabMesh I}
    {quad : AngularQuadrature M} {coeff : CellStepCoeff I M}
    {psiBarPrev : Fin M → Fin I → ℝ} {phiHatPrev JHatPrev : Fin I → ℝ}
    {psiBar psiHat : Fin M → Fin I → ℝ} {psiEdge : Fin M → Fin (I + 1) → ℝ}
    (h : IsP1Step mesh quad coeff psiBarPrev phiHatPrev JHatPrev psiBar psiHat psiEdge)
    (i : Fin I) :
    let phiHat := discScalarMoment quad (fun m ↦ psiHat m i)
    let JBar := discCurrentMoment quad (fun m ↦ psiBar m i)
    let JEdgeR := discCurrentMoment quad (fun m ↦ psiEdge m i.succ)
    let JEdgeL := discCurrentMoment quad (fun m ↦ psiEdge m i.castSucc)
    (mesh.cellWidth i / (coeff.speed * coeff.dt)) * (phiHat - phiHatPrev i) +
      3 * (JEdgeR + JEdgeL - 2 * JBar) +
      coeff.sigmaA i * mesh.cellWidth i * phiHat =
      mesh.cellWidth i * coeff.sourceHat i := by
  have hdef := modifiedLDBE_scalar_fsm_defect phiHatPrev
    ((isP1Step_iff mesh quad coeff psiBarPrev phiHatPrev JHatPrev psiBar psiHat psiEdge).mp h) i
  rw [discScalarMoment_p1FSM, sub_self, mul_zero] at hdef
  dsimp only at hdef ⊢; linarith

/-- **Exact discrete current-FSM balance of `IsP1Step`**: the first discrete angular moment of the
FSM equation under `p1FSM` recovers the exact discrete LOSM current-FSM balance with zero defect
against $\hat{J}_i^{n-1}$. -/
theorem p1Step_current_fsm_conservation {I M : ℕ} {mesh : SlabMesh I}
    {quad : AngularQuadrature M} {coeff : CellStepCoeff I M}
    {psiBarPrev : Fin M → Fin I → ℝ} {phiHatPrev JHatPrev : Fin I → ℝ}
    {psiBar psiHat : Fin M → Fin I → ℝ} {psiEdge : Fin M → Fin (I + 1) → ℝ}
    (h : IsP1Step mesh quad coeff psiBarPrev phiHatPrev JHatPrev psiBar psiHat psiEdge)
    (i : Fin I) :
    let JHat := discCurrentMoment quad (fun m ↦ psiHat m i)
    let phiBar := discScalarMoment quad (fun m ↦ psiBar m i)
    let phiEdgeR := discScalarMoment quad (fun m ↦ psiEdge m i.succ)
    let phiEdgeL := discScalarMoment quad (fun m ↦ psiEdge m i.castSucc)
    let FBar := discSecondMomentFactor quad (fun m ↦ psiBar m i)
    let FEdgeR := discSecondMomentFactor quad (fun m ↦ psiEdge m i.succ)
    let FEdgeL := discSecondMomentFactor quad (fun m ↦ psiEdge m i.castSucc)
    (mesh.cellWidth i / (coeff.speed * coeff.dt)) * (JHat - JHatPrev i) +
      (phiEdgeR + phiEdgeL - 2 * phiBar) +
      coeff.sigmaT i * mesh.cellWidth i * JHat =
      3 * (FEdgeR + FEdgeL - 2 * FBar) := by
  have hlosm :=
    (isDiscreteLOSMStep_of_isLDBEStep
      ((isP1Step_iff mesh quad coeff psiBarPrev phiHatPrev JHatPrev
        psiBar psiHat psiEdge).mp h)).2.2.2 i
  dsimp only at hlosm ⊢
  rw [discCurrentMoment_p1FSM] at hlosm
  exact hlosm

/-- Every `IsP1Step` solution yields an exact solution of `IsDiscreteLOSMStep` with previous FSM
moments `(phiHatPrev, JHatPrev)`. -/
theorem isDiscreteLOSMStep_of_isP1Step {I M : ℕ} {mesh : SlabMesh I}
    {quad : AngularQuadrature M} {coeff : CellStepCoeff I M}
    {psiBarPrev : Fin M → Fin I → ℝ} {phiHatPrev JHatPrev : Fin I → ℝ}
    {psiBar psiHat : Fin M → Fin I → ℝ} {psiEdge : Fin M → Fin (I + 1) → ℝ}
    (h : IsP1Step mesh quad coeff psiBarPrev phiHatPrev JHatPrev psiBar psiHat psiEdge) :
    IsDiscreteLOSMStep mesh coeff
      (fun i ↦ discScalarMoment quad (fun m ↦ psiBarPrev m i))
      phiHatPrev
      (fun i ↦ discCurrentMoment quad (fun m ↦ psiBarPrev m i))
      JHatPrev
      (fun i ↦ discSecondMomentFactor quad (fun m ↦ psiBar m i))
      (fun k ↦ discSecondMomentFactor quad (fun m ↦ psiEdge m k))
      (fun i ↦ discScalarMoment quad (fun m ↦ psiBar m i))
      (fun i ↦ discScalarMoment quad (fun m ↦ psiHat m i))
      (fun i ↦ discCurrentMoment quad (fun m ↦ psiBar m i))
      (fun i ↦ discCurrentMoment quad (fun m ↦ psiHat m i))
      (fun k ↦ discScalarMoment quad (fun m ↦ psiEdge m k))
      (fun k ↦ discCurrentMoment quad (fun m ↦ psiEdge m k)) := by
  have hlosm := isDiscreteLOSMStep_of_isLDBEStep
    ((isP1Step_iff mesh quad coeff psiBarPrev phiHatPrev JHatPrev psiBar psiHat psiEdge).mp h)
  simpa only [discScalarMoment_p1FSM, discCurrentMoment_p1FSM] using hlosm

/-- Coupled LD-BE time-step predicate using the minmod slope-reconstructed, slope-limited (SR-SL)
FSM approximation from previous cell averages and incoming boundary fluxes. -/
def IsSRSLStep {I M : ℕ} (mesh : SlabMesh I) (quad : AngularQuadrature M)
    (coeff : CellStepCoeff I M) (inflowLeftPrev inflowRightPrev : Fin M → ℝ)
    (psiBarPrev psiBar psiHat : Fin M → Fin I → ℝ)
    (psiEdge : Fin M → Fin (I + 1) → ℝ) : Prop :=
  IsModifiedLDBEStep mesh quad coeff psiBarPrev
    (srSlFSM quad inflowLeftPrev inflowRightPrev psiBarPrev) psiBar psiHat psiEdge

theorem isSRSLStep_def {I M : ℕ} (mesh : SlabMesh I) (quad : AngularQuadrature M)
    (coeff : CellStepCoeff I M) (inflowLeftPrev inflowRightPrev : Fin M → ℝ)
    (psiBarPrev psiBar psiHat : Fin M → Fin I → ℝ)
    (psiEdge : Fin M → Fin (I + 1) → ℝ) :
    IsSRSLStep mesh quad coeff inflowLeftPrev inflowRightPrev psiBarPrev psiBar psiHat psiEdge =
      IsModifiedLDBEStep mesh quad coeff psiBarPrev
        (srSlFSM quad inflowLeftPrev inflowRightPrev psiBarPrev) psiBar psiHat psiEdge := rfl

@[simp, grind =] theorem isSRSLStep_iff {I M : ℕ} (mesh : SlabMesh I)
    (quad : AngularQuadrature M) (coeff : CellStepCoeff I M)
    (inflowLeftPrev inflowRightPrev : Fin M → ℝ)
    (psiBarPrev psiBar psiHat : Fin M → Fin I → ℝ) (psiEdge : Fin M → Fin (I + 1) → ℝ) :
    IsSRSLStep mesh quad coeff inflowLeftPrev inflowRightPrev psiBarPrev psiBar psiHat psiEdge ↔
      IsModifiedLDBEStep mesh quad coeff psiBarPrev
        (srSlFSM quad inflowLeftPrev inflowRightPrev psiBarPrev)
        psiBar psiHat psiEdge := Iff.rfl

/-- Unconditional existence and uniqueness of the coupled SR-SL reduced-memory LD-BE time step. -/
theorem existsUnique_isSRSLStep {I M : ℕ} (mesh : SlabMesh I) (quad : AngularQuadrature M)
    (coeff : CellStepCoeff I M) (inflowLeftPrev inflowRightPrev : Fin M → ℝ)
    (psiBarPrev : Fin M → Fin I → ℝ) :
    ∃! sol : (Fin M → Fin I → ℝ) × (Fin M → Fin I → ℝ) × (Fin M → Fin (I + 1) → ℝ),
      IsSRSLStep mesh quad coeff inflowLeftPrev inflowRightPrev psiBarPrev
        sol.1 sol.2.1 sol.2.2 :=
  existsUnique_isModifiedLDBEStep mesh quad coeff psiBarPrev
    (srSlFSM quad inflowLeftPrev inflowRightPrev psiBarPrev)

/-! ### Section 4.3: Rate-of-change $\beta_{\bar{\phi}}$ and $\beta_{LR}$ coupled steps -/

/-- Fixed-source high-order transport sweep under the $\beta_{\bar{\phi}}$ FSM approximation for
prescribed low-order scalar moments `(phiBar, phiHat)` and stored previous cell-average scalar
flux `phiBarPrev`. -/
def IsBetaPhiBarSweep {I M : ℕ} (mesh : SlabMesh I) (quad : AngularQuadrature M)
    (coeff : CellStepCoeff I M) (phiBarPrev phiBar phiHat : Fin I → ℝ)
    (psiBarPrev psiBar psiHat : Fin M → Fin I → ℝ)
    (psiEdge : Fin M → Fin (I + 1) → ℝ) : Prop :=
  IsFixedSourceSweep mesh quad coeff phiBar phiHat psiBarPrev
    (betaPhiBarFSM phiBarPrev phiBar psiHat) psiBar psiHat psiEdge

theorem isBetaPhiBarSweep_def {I M : ℕ} (mesh : SlabMesh I) (quad : AngularQuadrature M)
    (coeff : CellStepCoeff I M) (phiBarPrev phiBar phiHat : Fin I → ℝ)
    (psiBarPrev psiBar psiHat : Fin M → Fin I → ℝ)
    (psiEdge : Fin M → Fin (I + 1) → ℝ) :
    IsBetaPhiBarSweep mesh quad coeff phiBarPrev phiBar phiHat psiBarPrev psiBar psiHat psiEdge =
      IsFixedSourceSweep mesh quad coeff phiBar phiHat psiBarPrev
        (betaPhiBarFSM phiBarPrev phiBar psiHat) psiBar psiHat psiEdge := rfl

@[simp, grind =] theorem isBetaPhiBarSweep_iff {I M : ℕ} (mesh : SlabMesh I)
    (quad : AngularQuadrature M) (coeff : CellStepCoeff I M)
    (phiBarPrev phiBar phiHat : Fin I → ℝ)
    (psiBarPrev psiBar psiHat : Fin M → Fin I → ℝ) (psiEdge : Fin M → Fin (I + 1) → ℝ) :
    IsBetaPhiBarSweep mesh quad coeff phiBarPrev phiBar phiHat psiBarPrev psiBar psiHat psiEdge ↔
      IsFixedSourceSweep mesh quad coeff phiBar phiHat psiBarPrev
        (betaPhiBarFSM phiBarPrev phiBar psiHat) psiBar psiHat psiEdge := Iff.rfl

/-- Fully coupled $\beta_{\bar{\phi}}$ reduced-memory LD-BE time-step predicate where the
rate-of-change factor uses the self-consistent cell-average scalar flux of `psiBar`. -/
def IsBetaPhiBarStep {I M : ℕ} (mesh : SlabMesh I) (quad : AngularQuadrature M)
    (coeff : CellStepCoeff I M) (phiBarPrev : Fin I → ℝ)
    (psiBarPrev psiBar psiHat : Fin M → Fin I → ℝ)
    (psiEdge : Fin M → Fin (I + 1) → ℝ) : Prop :=
  IsModifiedLDBEStep mesh quad coeff psiBarPrev
    (betaPhiBarFSM phiBarPrev (fun i ↦ discScalarMoment quad (fun m ↦ psiBar m i)) psiHat)
    psiBar psiHat psiEdge

theorem isBetaPhiBarStep_def {I M : ℕ} (mesh : SlabMesh I) (quad : AngularQuadrature M)
    (coeff : CellStepCoeff I M) (phiBarPrev : Fin I → ℝ)
    (psiBarPrev psiBar psiHat : Fin M → Fin I → ℝ)
    (psiEdge : Fin M → Fin (I + 1) → ℝ) :
    IsBetaPhiBarStep mesh quad coeff phiBarPrev psiBarPrev psiBar psiHat psiEdge =
      IsModifiedLDBEStep mesh quad coeff psiBarPrev
        (betaPhiBarFSM phiBarPrev (fun i ↦ discScalarMoment quad (fun m ↦ psiBar m i)) psiHat)
        psiBar psiHat psiEdge := rfl

@[simp, grind =] theorem isBetaPhiBarStep_iff {I M : ℕ} (mesh : SlabMesh I)
    (quad : AngularQuadrature M) (coeff : CellStepCoeff I M) (phiBarPrev : Fin I → ℝ)
    (psiBarPrev psiBar psiHat : Fin M → Fin I → ℝ) (psiEdge : Fin M → Fin (I + 1) → ℝ) :
    IsBetaPhiBarStep mesh quad coeff phiBarPrev psiBarPrev psiBar psiHat psiEdge ↔
      IsModifiedLDBEStep mesh quad coeff psiBarPrev
        (betaPhiBarFSM phiBarPrev (fun i ↦ discScalarMoment quad (fun m ↦ psiBar m i)) psiHat)
        psiBar psiHat psiEdge := Iff.rfl

/-- Exact reduction of `IsBetaPhiBarSweep` to the cell-average equation, the $(1 - \beta_i^n)$
FSM equation, upwind corner conditions, and inflow boundary conditions. -/
theorem isBetaPhiBarSweep_iff_one_sub_beta {I M : ℕ} (mesh : SlabMesh I)
    (quad : AngularQuadrature M) (coeff : CellStepCoeff I M)
    (phiBarPrev phiBar phiHat : Fin I → ℝ) (psiBarPrev psiBar psiHat : Fin M → Fin I → ℝ)
    (psiEdge : Fin M → Fin (I + 1) → ℝ) :
    IsBetaPhiBarSweep mesh quad coeff phiBarPrev phiBar phiHat psiBarPrev psiBar psiHat psiEdge ↔
      (∀ m i, (mesh.cellWidth i / (coeff.speed * coeff.dt)) * (psiBar m i - psiBarPrev m i) +
        quad.ordinate m * (psiEdge m i.succ - psiEdge m i.castSucc) +
        coeff.sigmaT i * mesh.cellWidth i * psiBar m i =
          (mesh.cellWidth i / 2) * (coeff.sigmaS i * phiBar i + coeff.sourceBar i)) ∧
      (∀ m i, (mesh.cellWidth i / (coeff.speed * coeff.dt)) *
          (1 - betaPhiBarFactor phiBarPrev phiBar i) * psiHat m i +
        3 * quad.ordinate m * (psiEdge m i.succ + psiEdge m i.castSucc - 2 * psiBar m i) +
        coeff.sigmaT i * mesh.cellWidth i * psiHat m i =
          (mesh.cellWidth i / 2) * (coeff.sigmaS i * phiHat i + coeff.sourceHat i)) ∧
      (∀ m i, (quad.ordinate m < 0 → psiEdge m i.castSucc = cornerLeft (psiBar m i) (psiHat m i)) ∧
        (0 < quad.ordinate m → psiEdge m i.succ = cornerRight (psiBar m i) (psiHat m i))) ∧
      (∀ m, (0 < quad.ordinate m → psiEdge m 0 = coeff.inflowLeft m) ∧
        (quad.ordinate m < 0 → psiEdge m (Fin.last I) = coeff.inflowRight m)) := by
  rw [isBetaPhiBarSweep_iff, isFixedSourceSweep_def]
  refine and_congr Iff.rfl (and_congr (forall₂_congr fun m i ↦ ?_) Iff.rfl)
  rw [sub_betaPhiBarFSM_eq, ← mul_assoc]

/-- Exact reduction of `IsBetaPhiBarStep` to the coupled $(1 - \beta_i^n)$ FSM system with
self-consistent discrete scalar moments. -/
theorem isBetaPhiBarStep_iff_one_sub_beta {I M : ℕ} (mesh : SlabMesh I)
    (quad : AngularQuadrature M) (coeff : CellStepCoeff I M) (phiBarPrev : Fin I → ℝ)
    (psiBarPrev psiBar psiHat : Fin M → Fin I → ℝ)
    (psiEdge : Fin M → Fin (I + 1) → ℝ) :
    IsBetaPhiBarStep mesh quad coeff phiBarPrev psiBarPrev psiBar psiHat psiEdge ↔
      let phiBar := fun i ↦ discScalarMoment quad (fun m ↦ psiBar m i)
      let phiHat := fun i ↦ discScalarMoment quad (fun m ↦ psiHat m i)
      (∀ m i, (mesh.cellWidth i / (coeff.speed * coeff.dt)) * (psiBar m i - psiBarPrev m i) +
        quad.ordinate m * (psiEdge m i.succ - psiEdge m i.castSucc) +
        coeff.sigmaT i * mesh.cellWidth i * psiBar m i =
          (mesh.cellWidth i / 2) * (coeff.sigmaS i * phiBar i + coeff.sourceBar i)) ∧
      (∀ m i, (mesh.cellWidth i / (coeff.speed * coeff.dt)) *
          (1 - betaPhiBarFactor phiBarPrev phiBar i) * psiHat m i +
        3 * quad.ordinate m * (psiEdge m i.succ + psiEdge m i.castSucc - 2 * psiBar m i) +
        coeff.sigmaT i * mesh.cellWidth i * psiHat m i =
          (mesh.cellWidth i / 2) * (coeff.sigmaS i * phiHat i + coeff.sourceHat i)) ∧
      (∀ m i, (quad.ordinate m < 0 → psiEdge m i.castSucc = cornerLeft (psiBar m i) (psiHat m i)) ∧
        (0 < quad.ordinate m → psiEdge m i.succ = cornerRight (psiBar m i) (psiHat m i))) ∧
      (∀ m, (0 < quad.ordinate m → psiEdge m 0 = coeff.inflowLeft m) ∧
        (quad.ordinate m < 0 → psiEdge m (Fin.last I) = coeff.inflowRight m)) := by
  rw [isBetaPhiBarStep_iff, isModifiedLDBEStep_iff]
  simpa using isBetaPhiBarSweep_iff_one_sub_beta mesh quad coeff phiBarPrev
    (fun i ↦ discScalarMoment quad (fun m ↦ psiBar m i))
    (fun i ↦ discScalarMoment quad (fun m ↦ psiHat m i))
    psiBarPrev psiBar psiHat psiEdge

private noncomputable def fwdCellEdge {I : ℕ} (solveBar solveHat : Fin I → ℝ → ℝ)
    (inL : ℝ) : ℕ → ℝ
  | 0 => inL
  | k + 1 =>
    if hk : k < I then
      let i : Fin I := ⟨k, hk⟩
      let uIn := fwdCellEdge solveBar solveHat inL k
      cornerRight (solveBar i uIn) (solveHat i uIn)
    else 0

private noncomputable def bwdCellEdge {I : ℕ} (solveBar solveHat : Fin I → ℝ → ℝ)
    (inR : ℝ) : ℕ → ℝ
  | 0 => inR
  | d + 1 =>
    if hd : d < I then
      let i : Fin I := ⟨I - 1 - d, by omega⟩
      let uIn := bwdCellEdge solveBar solveHat inR d
      cornerLeft (solveBar i uIn) (solveHat i uIn)
    else 0

private theorem existsUnique_upwindCellSweep {I M : ℕ} (quad : AngularQuadrature M)
    (eq0 eq1 : Fin M → Fin I → ℝ → ℝ → ℝ → ℝ → Prop)
    (solveBar solveHat : Fin M → Fin I → ℝ → ℝ) (inL inR : Fin M → ℝ)
    (hpos_iff : ∀ m, 0 < quad.ordinate m → ∀ i psiIn uBar uHat,
      (eq0 m i uBar uHat psiIn (cornerRight uBar uHat) ∧
        eq1 m i uBar uHat psiIn (cornerRight uBar uHat)) ↔
        (uBar = solveBar m i psiIn ∧ uHat = solveHat m i psiIn))
    (hneg_iff : ∀ m, quad.ordinate m < 0 → ∀ i psiIn uBar uHat,
      (eq0 m i uBar uHat (cornerLeft uBar uHat) psiIn ∧
        eq1 m i uBar uHat (cornerLeft uBar uHat) psiIn) ↔
        (uBar = solveBar m i psiIn ∧ uHat = solveHat m i psiIn)) :
    ∃! sol : (Fin M → Fin I → ℝ) × (Fin M → Fin I → ℝ) × (Fin M → Fin (I + 1) → ℝ),
      (∀ m i, eq0 m i (sol.1 m i) (sol.2.1 m i) (sol.2.2 m i.castSucc) (sol.2.2 m i.succ)) ∧
      (∀ m i, eq1 m i (sol.1 m i) (sol.2.1 m i) (sol.2.2 m i.castSucc) (sol.2.2 m i.succ)) ∧
      (∀ m i,
        (quad.ordinate m < 0 → sol.2.2 m i.castSucc = cornerLeft (sol.1 m i) (sol.2.1 m i)) ∧
        (0 < quad.ordinate m → sol.2.2 m i.succ = cornerRight (sol.1 m i) (sol.2.1 m i))) ∧
      (∀ m, (0 < quad.ordinate m → sol.2.2 m 0 = inL m) ∧
        (quad.ordinate m < 0 → sol.2.2 m (Fin.last I) = inR m)) := by
  let edge : Fin M → Fin (I + 1) → ℝ := fun m k ↦
    if 0 < quad.ordinate m then fwdCellEdge (solveBar m) (solveHat m) (inL m) k.val
    else bwdCellEdge (solveBar m) (solveHat m) (inR m) (I - k.val)
  let bar : Fin M → Fin I → ℝ := fun m i ↦
    if 0 < quad.ordinate m then solveBar m i (edge m i.castSucc) else solveBar m i (edge m i.succ)
  let hat : Fin M → Fin I → ℝ := fun m i ↦
    if 0 < quad.ordinate m then solveHat m i (edge m i.castSucc) else solveHat m i (edge m i.succ)
  have hedge_succ_pos : ∀ (m : Fin M) (hm : 0 < quad.ordinate m) (i : Fin I),
      edge m i.succ = cornerRight (bar m i) (hat m i) := by
    intro m hm i; have hi : i.val < I := i.isLt
    simp only [edge, bar, hat, hm, ↓reduceIte, Fin.val_succ, fwdCellEdge, hi, ↓reduceDIte]; rfl
  have hedge_cast_neg : ∀ (m : Fin M) (hm : quad.ordinate m < 0) (i : Fin I),
      edge m i.castSucc = cornerLeft (bar m i) (hat m i) := by
    intro m hm i; have hnot : ¬ (0 < quad.ordinate m) := not_lt.mpr hm.le
    set d := I - 1 - i.val; have hd : d < I := by omega
    have hi_lt : I - 1 - d < I := by omega
    have hi_eq : (⟨I - 1 - d, hi_lt⟩ : Fin I) = i := Fin.ext (by dsimp only [d]; omega)
    simp only [edge, bar, hat, hnot, ↓reduceIte, Fin.val_castSucc, Fin.val_succ,
      show I - i.val = d + 1 by omega, show I - (i.val + 1) = d by omega, bwdCellEdge, hd,
      ↓reduceDIte, hi_eq]
  have hbar_pos : ∀ m (hm : 0 < quad.ordinate m) i,
      bar m i = solveBar m i (edge m i.castSucc) := fun m hm i ↦ by
    dsimp only [bar]; rw [ite_eq_left hm]
  have hhat_pos : ∀ m (hm : 0 < quad.ordinate m) i,
      hat m i = solveHat m i (edge m i.castSucc) := fun m hm i ↦ by
    dsimp only [hat]; rw [ite_eq_left hm]
  have hbar_neg : ∀ m (hm : quad.ordinate m < 0) i,
      bar m i = solveBar m i (edge m i.succ) := fun m hm i ↦ by
    dsimp only [bar]; rw [ite_eq_right (not_lt.mpr hm.le)]
  have hhat_neg : ∀ m (hm : quad.ordinate m < 0) i,
      hat m i = solveHat m i (edge m i.succ) := fun m hm i ↦ by
    dsimp only [hat]; rw [ite_eq_right (not_lt.mpr hm.le)]
  have heq_pos : ∀ m (hm : 0 < quad.ordinate m) i,
      eq0 m i (bar m i) (hat m i) (edge m i.castSucc) (edge m i.succ) ∧
        eq1 m i (bar m i) (hat m i) (edge m i.castSucc) (edge m i.succ) := fun m hm i ↦ by
    rw [hedge_succ_pos m hm i]
    exact (hpos_iff m hm i (edge m i.castSucc) (bar m i) (hat m i)).mpr
      ⟨hbar_pos m hm i, hhat_pos m hm i⟩
  have heq_neg : ∀ m (hm : quad.ordinate m < 0) i,
      eq0 m i (bar m i) (hat m i) (edge m i.castSucc) (edge m i.succ) ∧
        eq1 m i (bar m i) (hat m i) (edge m i.castSucc) (edge m i.succ) := fun m hm i ↦ by
    rw [hedge_cast_neg m hm i]
    exact (hneg_iff m hm i (edge m i.succ) (bar m i) (hat m i)).mpr
      ⟨hbar_neg m hm i, hhat_neg m hm i⟩
  refine ⟨(bar, hat, edge), ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro m i; rcases lt_trichotomy (quad.ordinate m) 0 with hneg | hzero | hpos
    · exact (heq_neg m hneg i).1
    · exact absurd hzero (quad.ordinate_ne_zero m)
    · exact (heq_pos m hpos i).1
  · intro m i; rcases lt_trichotomy (quad.ordinate m) 0 with hneg | hzero | hpos
    · exact (heq_neg m hneg i).2
    · exact absurd hzero (quad.ordinate_ne_zero m)
    · exact (heq_pos m hpos i).2
  · intro m i; exact ⟨fun hm ↦ hedge_cast_neg m hm i, fun hm ↦ hedge_succ_pos m hm i⟩
  · intro m; constructor
    · intro hm; simp [edge, hm, fwdCellEdge]
    · intro hm; have hnot : ¬ (0 < quad.ordinate m) := not_lt.mpr hm.le
      simp [edge, hnot, bwdCellEdge]
  · rintro ⟨bar', hat', edge'⟩ ⟨h0', h1', haux', hbc'⟩
    dsimp only at h0' h1' haux' hbc'
    have hedge_eq : edge' = edge := by
      ext m k
      rcases lt_trichotomy (quad.ordinate m) 0 with hneg | hzero | hpos
      · have hnot : ¬ (0 < quad.ordinate m) := not_lt.mpr hneg.le
        have hbwd : ∀ d : ℕ, ∀ hd : d ≤ I,
            edge' m ⟨I - d, by omega⟩ = edge m ⟨I - d, by omega⟩ := by
          intro d; induction d with
          | zero =>
            intro _; simp only [Nat.sub_zero]
            have hlast : (⟨I, by omega⟩ : Fin (I + 1)) = Fin.last I := Fin.ext rfl
            rw [hlast, (hbc' m).2 hneg]; simp [edge, hnot, bwdCellEdge]
          | succ d ih =>
            intro hd
            let i : Fin I := ⟨I - 1 - d, by omega⟩
            have hcs : (⟨I - (d + 1), by omega⟩ : Fin (I + 1)) = i.castSucc :=
              Fin.ext (by simp [i]; omega)
            have hsc : (⟨I - d, by omega⟩ : Fin (I + 1)) = i.succ :=
              Fin.ext (by simp [i]; omega)
            have hih := ih (by omega); rw [hsc] at hih
            have he0 := h0' m i; have he1 := h1' m i
            rw [(haux' m i).1 hneg] at he0 he1
            obtain ⟨hb, hh⟩ := (hneg_iff m hneg i (edge' m i.succ) (bar' m i) (hat' m i)).mp
              ⟨he0, he1⟩
            rw [hcs, (haux' m i).1 hneg, hb, hh, hih, hedge_cast_neg m hneg i,
              hbar_neg m hneg i, hhat_neg m hneg i]
        have hk := hbwd (I - k.val) (by omega)
        have heq : (⟨I - (I - k.val), by omega⟩ : Fin (I + 1)) = k := Fin.ext (by simp; omega)
        rwa [heq] at hk
      · exact absurd hzero (quad.ordinate_ne_zero m)
      · have hfwd : ∀ k : ℕ, ∀ hk : k ≤ I,
            edge' m ⟨k, by omega⟩ = edge m ⟨k, by omega⟩ := by
          intro k; induction k with
          | zero =>
            intro _; have h0 : (⟨0, by omega⟩ : Fin (I + 1)) = 0 := Fin.ext rfl
            rw [h0, (hbc' m).1 hpos]; simp [edge, hpos, fwdCellEdge]
          | succ k ih =>
            intro hk
            let i : Fin I := ⟨k, by omega⟩
            have hcs : (⟨k, by omega⟩ : Fin (I + 1)) = i.castSucc := Fin.ext rfl
            have hsc : (⟨k + 1, by omega⟩ : Fin (I + 1)) = i.succ := Fin.ext rfl
            have hih := ih (by omega); rw [hcs] at hih
            have he0 := h0' m i; have he1 := h1' m i
            rw [(haux' m i).2 hpos] at he0 he1
            obtain ⟨hb, hh⟩ := (hpos_iff m hpos i (edge' m i.castSucc) (bar' m i) (hat' m i)).mp
              ⟨he0, he1⟩
            rw [hsc, (haux' m i).2 hpos, hb, hh, hih, hedge_succ_pos m hpos i,
              hbar_pos m hpos i, hhat_pos m hpos i]
        have hk := hfwd k.val (Nat.le_of_lt_succ k.isLt)
        have heq : (⟨k.val, by omega⟩ : Fin (I + 1)) = k := Fin.ext rfl
        rwa [heq] at hk
    subst hedge_eq
    have hbh : ∀ m i, bar' m i = bar m i ∧ hat' m i = hat m i := fun m i ↦ by
      rcases lt_trichotomy (quad.ordinate m) 0 with hneg | hzero | hpos
      · have he0 := h0' m i; have he1 := h1' m i
        rw [(haux' m i).1 hneg] at he0 he1
        obtain ⟨hb, hh⟩ := (hneg_iff m hneg i (edge m i.succ) (bar' m i) (hat' m i)).mp
          ⟨he0, he1⟩
        exact ⟨hb.trans (hbar_neg m hneg i).symm, hh.trans (hhat_neg m hneg i).symm⟩
      · exact absurd hzero (quad.ordinate_ne_zero m)
      · have he0 := h0' m i; have he1 := h1' m i
        rw [(haux' m i).2 hpos] at he0 he1
        obtain ⟨hb, hh⟩ := (hpos_iff m hpos i (edge m i.castSucc) (bar' m i) (hat' m i)).mp
          ⟨he0, he1⟩
        exact ⟨hb.trans (hbar_pos m hpos i).symm, hh.trans (hhat_pos m hpos i).symm⟩
    have hbar_eq : bar' = bar := funext fun m ↦ funext fun i ↦ (hbh m i).1
    have hhat_eq : hat' = hat := funext fun m ↦ funext fun i ↦ (hbh m i).2
    subst hbar_eq; subst hhat_eq; rfl

/-- **Unique solvability of the `IsBetaPhiBarSweep` transport sweep** across the entire $I$-cell
mesh whenever the effective diagonal FSM coefficient
$\frac{\Delta x_i}{v \Delta t^n}(1 - \beta_i^n) + \sigma_{t,i}^n \Delta x_i$ is nonnegative in
every cell. -/
theorem existsUnique_isBetaPhiBarSweep {I M : ℕ} (mesh : SlabMesh I) (quad : AngularQuadrature M)
    (coeff : CellStepCoeff I M) (phiBarPrev phiBar phiHat : Fin I → ℝ)
    (psiBarPrev : Fin M → Fin I → ℝ)
    (hnonneg : ∀ i, 0 ≤ (mesh.cellWidth i / (coeff.speed * coeff.dt)) *
      (1 - betaPhiBarFactor phiBarPrev phiBar i) + coeff.sigmaT i * mesh.cellWidth i) :
    ∃! sol : (Fin M → Fin I → ℝ) × (Fin M → Fin I → ℝ) × (Fin M → Fin (I + 1) → ℝ),
      IsBetaPhiBarSweep mesh quad coeff phiBarPrev phiBar phiHat psiBarPrev
        sol.1 sol.2.1 sol.2.2 := by
  let α₀ : Fin I → ℝ := fun i ↦
    mesh.cellWidth i / (coeff.speed * coeff.dt) + coeff.sigmaT i * mesh.cellWidth i
  let α₁ : Fin I → ℝ := fun i ↦
    (mesh.cellWidth i / (coeff.speed * coeff.dt)) * (1 - betaPhiBarFactor phiBarPrev phiBar i) +
      coeff.sigmaT i * mesh.cellWidth i
  let b₀ : Fin M → Fin I → ℝ := fun m i ↦
    (mesh.cellWidth i / (coeff.speed * coeff.dt)) * psiBarPrev m i +
      (mesh.cellWidth i / 2) * (coeff.sigmaS i * phiBar i + coeff.sourceBar i)
  let b₁ : Fin M → Fin I → ℝ := fun _ i ↦
    (mesh.cellWidth i / 2) * (coeff.sigmaS i * phiHat i + coeff.sourceHat i)
  have hα₀ : ∀ i, 0 < α₀ i := fun i ↦
    add_pos_of_pos_of_nonneg (div_pos (mesh.cellWidth_pos i) coeff.speed_mul_dt_pos)
      (mul_nonneg (coeff.sigmaT_nonneg i) (mesh.cellWidth_pos i).le)
  have hdet : ∀ m i, ldCellDet (α₀ i) (α₁ i) (quad.ordinate m) ≠ 0 := fun m i ↦
    (ldCellDet_pos (hα₀ i) (hnonneg i) (quad.ordinate_ne_zero m)).ne'
  let eq0 : Fin M → Fin I → ℝ → ℝ → ℝ → ℝ → Prop := fun m i uBar _ eL eR ↦
    α₀ i * uBar + quad.ordinate m * (eR - eL) = b₀ m i
  let eq1 : Fin M → Fin I → ℝ → ℝ → ℝ → ℝ → Prop := fun m i uBar uHat eL eR ↦
    α₁ i * uHat + 3 * quad.ordinate m * (eR + eL - 2 * uBar) = b₁ m i
  have heqv : ∀ sol : (Fin M → Fin I → ℝ) × (Fin M → Fin I → ℝ) × (Fin M → Fin (I + 1) → ℝ),
      IsBetaPhiBarSweep mesh quad coeff phiBarPrev phiBar phiHat psiBarPrev
        sol.1 sol.2.1 sol.2.2 ↔
      (∀ m i, eq0 m i (sol.1 m i) (sol.2.1 m i) (sol.2.2 m i.castSucc) (sol.2.2 m i.succ)) ∧
      (∀ m i, eq1 m i (sol.1 m i) (sol.2.1 m i) (sol.2.2 m i.castSucc) (sol.2.2 m i.succ)) ∧
      (∀ m i,
        (quad.ordinate m < 0 → sol.2.2 m i.castSucc = cornerLeft (sol.1 m i) (sol.2.1 m i)) ∧
        (0 < quad.ordinate m → sol.2.2 m i.succ = cornerRight (sol.1 m i) (sol.2.1 m i))) ∧
      (∀ m, (0 < quad.ordinate m → sol.2.2 m 0 = coeff.inflowLeft m) ∧
        (quad.ordinate m < 0 → sol.2.2 m (Fin.last I) = coeff.inflowRight m)) := by
    intro ⟨bar, hat, edge⟩
    rw [isBetaPhiBarSweep_iff_one_sub_beta]
    refine and_congr (forall₂_congr fun m i ↦ ?_) (and_congr (forall₂_congr fun m i ↦ ?_) Iff.rfl)
    · dsimp only [eq0, α₀, b₀]; constructor <;> intro h <;> linarith
    · dsimp only [eq1, α₁, b₁]; constructor <;> intro h <;> linarith
  simpa only [heqv] using existsUnique_upwindCellSweep quad eq0 eq1
    (fun m i psiIn ↦ ldCellSolveBar (α₀ i) (α₁ i) (quad.ordinate m) psiIn (b₀ m i) (b₁ m i))
    (fun m i psiIn ↦ ldCellSolveHat (α₀ i) (α₁ i) (quad.ordinate m) psiIn (b₀ m i) (b₁ m i))
    coeff.inflowLeft coeff.inflowRight
    (fun m hm i psiIn uBar uHat ↦ ldCellSolve_iff_of_pos hm (hdet m i))
    (fun m hm i psiIn uBar uHat ↦ ldCellSolve_iff_of_neg hm (hdet m i))

/-- Unique solvability of `IsBetaPhiBarSweep` whenever the cellwise rate-of-change factor satisfies
$\beta_i^n \le 1$ in every cell. -/
theorem existsUnique_isBetaPhiBarSweep_of_beta_le_one {I M : ℕ} (mesh : SlabMesh I)
    (quad : AngularQuadrature M) (coeff : CellStepCoeff I M)
    (phiBarPrev phiBar phiHat : Fin I → ℝ) (psiBarPrev : Fin M → Fin I → ℝ)
    (hbeta : ∀ i, betaPhiBarFactor phiBarPrev phiBar i ≤ 1) :
    ∃! sol : (Fin M → Fin I → ℝ) × (Fin M → Fin I → ℝ) × (Fin M → Fin (I + 1) → ℝ),
      IsBetaPhiBarSweep mesh quad coeff phiBarPrev phiBar phiHat psiBarPrev
        sol.1 sol.2.1 sol.2.2 := by
  refine existsUnique_isBetaPhiBarSweep mesh quad coeff phiBarPrev phiBar phiHat psiBarPrev
    fun i ↦ add_nonneg
      (mul_nonneg (div_pos (mesh.cellWidth_pos i) coeff.speed_mul_dt_pos).le
        (sub_nonneg.mpr (hbeta i)))
      (mul_nonneg (coeff.sigmaT_nonneg i) (mesh.cellWidth_pos i).le)

/-- Fixed-source high-order transport sweep under the $\beta_{LR}$ FSM approximation using stored
previous LOSM moments `(phiBarPrev, phiHatPrev)` and current iterate moments `(phiBar, phiHat)`. -/
def IsBetaLRSweep {I M : ℕ} (mesh : SlabMesh I) (quad : AngularQuadrature M)
    (coeff : CellStepCoeff I M) (phiBarPrev phiHatPrev phiBar phiHat : Fin I → ℝ)
    (psiBarPrev psiBar psiHat : Fin M → Fin I → ℝ)
    (psiEdge : Fin M → Fin (I + 1) → ℝ) : Prop :=
  let phiLPrev := fun i ↦ cornerLeft (phiBarPrev i) (phiHatPrev i)
  let phiLCurr := fun i ↦ cornerLeft (phiBar i) (phiHat i)
  let phiRPrev := fun i ↦ cornerRight (phiBarPrev i) (phiHatPrev i)
  let phiRCurr := fun i ↦ cornerRight (phiBar i) (phiHat i)
  IsFixedSourceSweep mesh quad coeff phiBar phiHat psiBarPrev
    (betaLRFSM phiLPrev phiLCurr phiRPrev phiRCurr psiBar psiHat) psiBar psiHat psiEdge

theorem isBetaLRSweep_def {I M : ℕ} (mesh : SlabMesh I) (quad : AngularQuadrature M)
    (coeff : CellStepCoeff I M) (phiBarPrev phiHatPrev phiBar phiHat : Fin I → ℝ)
    (psiBarPrev psiBar psiHat : Fin M → Fin I → ℝ)
    (psiEdge : Fin M → Fin (I + 1) → ℝ) :
    IsBetaLRSweep mesh quad coeff phiBarPrev phiHatPrev phiBar phiHat psiBarPrev
        psiBar psiHat psiEdge =
      IsFixedSourceSweep mesh quad coeff phiBar phiHat psiBarPrev
        (betaLRFSM (fun i ↦ cornerLeft (phiBarPrev i) (phiHatPrev i))
          (fun i ↦ cornerLeft (phiBar i) (phiHat i))
          (fun i ↦ cornerRight (phiBarPrev i) (phiHatPrev i))
          (fun i ↦ cornerRight (phiBar i) (phiHat i)) psiBar psiHat)
        psiBar psiHat psiEdge := rfl

@[simp, grind =] theorem isBetaLRSweep_iff {I M : ℕ} (mesh : SlabMesh I)
    (quad : AngularQuadrature M) (coeff : CellStepCoeff I M)
    (phiBarPrev phiHatPrev phiBar phiHat : Fin I → ℝ)
    (psiBarPrev psiBar psiHat : Fin M → Fin I → ℝ) (psiEdge : Fin M → Fin (I + 1) → ℝ) :
    IsBetaLRSweep mesh quad coeff phiBarPrev phiHatPrev phiBar phiHat psiBarPrev
        psiBar psiHat psiEdge ↔
      IsFixedSourceSweep mesh quad coeff phiBar phiHat psiBarPrev
        (betaLRFSM (fun i ↦ cornerLeft (phiBarPrev i) (phiHatPrev i))
          (fun i ↦ cornerLeft (phiBar i) (phiHat i))
          (fun i ↦ cornerRight (phiBarPrev i) (phiHatPrev i))
          (fun i ↦ cornerRight (phiBar i) (phiHat i)) psiBar psiHat)
        psiBar psiHat psiEdge := Iff.rfl

/-- Fully coupled $\beta_{LR}$ reduced-memory LD-BE time-step predicate using stored previous
LOSM moments `(phiBarPrev, phiHatPrev)` and self-consistent current scalar corner moments from
`(psiBar, psiHat)`. -/
def IsBetaLRStep {I M : ℕ} (mesh : SlabMesh I) (quad : AngularQuadrature M)
    (coeff : CellStepCoeff I M) (phiBarPrev phiHatPrev : Fin I → ℝ)
    (psiBarPrev psiBar psiHat : Fin M → Fin I → ℝ)
    (psiEdge : Fin M → Fin (I + 1) → ℝ) : Prop :=
  let phiLPrev := fun i ↦ cornerLeft (phiBarPrev i) (phiHatPrev i)
  let phiLCurr := fun i ↦ discScalarMoment quad (fun m ↦ cornerLeft (psiBar m i) (psiHat m i))
  let phiRPrev := fun i ↦ cornerRight (phiBarPrev i) (phiHatPrev i)
  let phiRCurr := fun i ↦ discScalarMoment quad (fun m ↦ cornerRight (psiBar m i) (psiHat m i))
  IsModifiedLDBEStep mesh quad coeff psiBarPrev
    (betaLRFSM phiLPrev phiLCurr phiRPrev phiRCurr psiBar psiHat) psiBar psiHat psiEdge

theorem isBetaLRStep_def {I M : ℕ} (mesh : SlabMesh I) (quad : AngularQuadrature M)
    (coeff : CellStepCoeff I M) (phiBarPrev phiHatPrev : Fin I → ℝ)
    (psiBarPrev psiBar psiHat : Fin M → Fin I → ℝ)
    (psiEdge : Fin M → Fin (I + 1) → ℝ) :
    IsBetaLRStep mesh quad coeff phiBarPrev phiHatPrev psiBarPrev psiBar psiHat psiEdge =
      IsModifiedLDBEStep mesh quad coeff psiBarPrev
        (betaLRFSM (fun i ↦ cornerLeft (phiBarPrev i) (phiHatPrev i))
          (fun i ↦ discScalarMoment quad (fun m ↦ cornerLeft (psiBar m i) (psiHat m i)))
          (fun i ↦ cornerRight (phiBarPrev i) (phiHatPrev i))
          (fun i ↦ discScalarMoment quad (fun m ↦ cornerRight (psiBar m i) (psiHat m i)))
          psiBar psiHat)
        psiBar psiHat psiEdge := rfl

@[simp, grind =] theorem isBetaLRStep_iff {I M : ℕ} (mesh : SlabMesh I)
    (quad : AngularQuadrature M) (coeff : CellStepCoeff I M)
    (phiBarPrev phiHatPrev : Fin I → ℝ)
    (psiBarPrev psiBar psiHat : Fin M → Fin I → ℝ) (psiEdge : Fin M → Fin (I + 1) → ℝ) :
    IsBetaLRStep mesh quad coeff phiBarPrev phiHatPrev psiBarPrev psiBar psiHat psiEdge ↔
      IsModifiedLDBEStep mesh quad coeff psiBarPrev
        (betaLRFSM (fun i ↦ cornerLeft (phiBarPrev i) (phiHatPrev i))
          (fun i ↦ discScalarMoment quad (fun m ↦ cornerLeft (psiBar m i) (psiHat m i)))
          (fun i ↦ cornerRight (phiBarPrev i) (phiHatPrev i))
          (fun i ↦ discScalarMoment quad (fun m ↦ cornerRight (psiBar m i) (psiHat m i)))
          psiBar psiHat)
        psiBar psiHat psiEdge := Iff.rfl

private theorem discScalarMoment_cornerLeft {M : ℕ} (quad : AngularQuadrature M)
    (uBar uHat : Fin M → ℝ) :
    discScalarMoment quad (fun m ↦ cornerLeft (uBar m) (uHat m)) =
      cornerLeft (discScalarMoment quad uBar) (discScalarMoment quad uHat) := by
  simp only [discScalarMoment_apply, cornerLeft_apply, mul_sub, Finset.sum_sub_distrib]

private theorem discScalarMoment_cornerRight {M : ℕ} (quad : AngularQuadrature M)
    (uBar uHat : Fin M → ℝ) :
    discScalarMoment quad (fun m ↦ cornerRight (uBar m) (uHat m)) =
      cornerRight (discScalarMoment quad uBar) (discScalarMoment quad uHat) := by
  simp only [discScalarMoment_apply, cornerRight_apply, mul_add, Finset.sum_add_distrib]

/-- Equivalence between `IsBetaLRStep` and `IsBetaLRSweep` evaluated at the self-consistent
scalar moments of `(psiBar, psiHat)`. -/
theorem isBetaLRStep_iff_isBetaLRSweep {I M : ℕ} (mesh : SlabMesh I) (quad : AngularQuadrature M)
    (coeff : CellStepCoeff I M) (phiBarPrev phiHatPrev : Fin I → ℝ)
    (psiBarPrev psiBar psiHat : Fin M → Fin I → ℝ)
    (psiEdge : Fin M → Fin (I + 1) → ℝ) :
    IsBetaLRStep mesh quad coeff phiBarPrev phiHatPrev psiBarPrev psiBar psiHat psiEdge ↔
      IsBetaLRSweep mesh quad coeff phiBarPrev phiHatPrev
        (fun i ↦ discScalarMoment quad (fun m ↦ psiBar m i))
        (fun i ↦ discScalarMoment quad (fun m ↦ psiHat m i))
        psiBarPrev psiBar psiHat psiEdge := by
  have hL : (fun i ↦ discScalarMoment quad (fun m ↦ cornerLeft (psiBar m i) (psiHat m i))) =
      fun i ↦ cornerLeft (discScalarMoment quad (fun m ↦ psiBar m i))
        (discScalarMoment quad (fun m ↦ psiHat m i)) :=
    funext fun i ↦ discScalarMoment_cornerLeft quad (fun m ↦ psiBar m i) (fun m ↦ psiHat m i)
  have hR : (fun i ↦ discScalarMoment quad (fun m ↦ cornerRight (psiBar m i) (psiHat m i))) =
      fun i ↦ cornerRight (discScalarMoment quad (fun m ↦ psiBar m i))
        (discScalarMoment quad (fun m ↦ psiHat m i)) :=
    funext fun i ↦ discScalarMoment_cornerRight quad (fun m ↦ psiBar m i) (fun m ↦ psiHat m i)
  rw [isBetaLRStep_iff, isModifiedLDBEStep_iff, isBetaLRSweep_iff, hL, hR]

/-- When both previous and current scalar FSMs vanish (`phiHatPrev = 0`, `phiHat = 0`),
`IsBetaLRSweep` coincides identically with `IsBetaPhiBarSweep`. -/
theorem isBetaLRSweep_eq_isBetaPhiBarSweep_of_uniform {I M : ℕ} (mesh : SlabMesh I)
    (quad : AngularQuadrature M) (coeff : CellStepCoeff I M)
    (phiBarPrev phiBar : Fin I → ℝ) (psiBarPrev psiBar psiHat : Fin M → Fin I → ℝ)
    (psiEdge : Fin M → Fin (I + 1) → ℝ) :
    IsBetaLRSweep mesh quad coeff phiBarPrev 0 phiBar 0 psiBarPrev psiBar psiHat psiEdge ↔
      IsBetaPhiBarSweep mesh quad coeff phiBarPrev phiBar 0 psiBarPrev psiBar psiHat psiEdge := by
  have hfsm : betaLRFSM (fun i ↦ cornerLeft (phiBarPrev i) ((0 : Fin I → ℝ) i))
      (fun i ↦ cornerLeft (phiBar i) ((0 : Fin I → ℝ) i))
      (fun i ↦ cornerRight (phiBarPrev i) ((0 : Fin I → ℝ) i))
      (fun i ↦ cornerRight (phiBar i) ((0 : Fin I → ℝ) i)) psiBar psiHat =
      betaPhiBarFSM phiBarPrev phiBar psiHat := by
    ext m i
    refine betaLRFSM_eq_betaPhiBarFSM psiBar psiHat m ?_ ?_
    · rw [betaLeftFactor_apply, betaPhiBarFactor_apply, cornerLeft_apply, cornerLeft_apply,
        Pi.zero_apply, sub_zero, sub_zero]
    · rw [betaRightFactor_apply, betaPhiBarFactor_apply, cornerRight_apply, cornerRight_apply,
        Pi.zero_apply, add_zero, add_zero]
  rw [isBetaLRSweep_iff, isBetaPhiBarSweep_iff]
  exact iff_of_eq (by
    simpa only [Pi.zero_apply] using congrArg
      (fun f ↦ IsFixedSourceSweep mesh quad coeff phiBar 0 psiBarPrev f psiBar psiHat psiEdge)
      hfsm)

private noncomputable def coupledCellDet (α₀ α₁ c μ : ℝ) : ℝ :=
  α₀ * α₁ + 3 * |μ| * α₀ + |μ| * (α₁ - Real.sign μ * c) + 6 * μ ^ 2

private theorem coupledCellDet_pos {α₀ α₁ c μ : ℝ} (hα₀ : 0 < α₀)
    (hL : 0 ≤ α₁ - c) (hR : 0 ≤ α₁ + c) (hμ : μ ≠ 0) :
    0 < coupledCellDet α₀ α₁ c μ := by
  dsimp only [coupledCellDet]
  have hα₁ : 0 ≤ α₁ := by linarith
  have hterm : 0 ≤ α₁ - Real.sign μ * c := by
    rcases lt_trichotomy μ 0 with hneg | hzero | hpos
    · rw [Real.sign_of_neg hneg]; linarith
    · exact absurd hzero hμ
    · rw [Real.sign_of_pos hpos]; linarith
  linarith [mul_nonneg hα₀.le hα₁,
    mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) (abs_nonneg μ)) hα₀.le,
    mul_nonneg (abs_nonneg μ) hterm, mul_pos (by norm_num : (0 : ℝ) < 6) (sq_pos_of_ne_zero hμ)]

private noncomputable def coupledCellSolveBar (α₀ α₁ c μ psiIn b₀ b₁ : ℝ) : ℝ :=
  ((α₁ + 3 * |μ|) * (b₀ + |μ| * psiIn) - μ * (b₁ - 3 * μ * psiIn)) / coupledCellDet α₀ α₁ c μ

private noncomputable def coupledCellSolveHat (α₀ α₁ c μ psiIn b₀ b₁ : ℝ) : ℝ :=
  ((3 * μ - c) * (b₀ + |μ| * psiIn) + (α₀ + |μ|) * (b₁ - 3 * μ * psiIn)) /
    coupledCellDet α₀ α₁ c μ

private theorem coupledCellSolve_iff_of_pos {α₀ α₁ c μ psiIn b₀ b₁ uBar uHat : ℝ}
    (hμ : 0 < μ) (hdet : coupledCellDet α₀ α₁ c μ ≠ 0) :
    (α₀ * uBar + μ * (cornerRight uBar uHat - psiIn) = b₀ ∧
      α₁ * uHat + c * uBar + 3 * μ * (cornerRight uBar uHat + psiIn - 2 * uBar) = b₁) ↔
      (uBar = coupledCellSolveBar α₀ α₁ c μ psiIn b₀ b₁ ∧
        uHat = coupledCellSolveHat α₀ α₁ c μ psiIn b₀ b₁) := by
  have habs : |μ| = μ := abs_of_pos hμ
  have hsign : Real.sign μ = 1 := Real.sign_of_pos hμ
  have hdet_eq : coupledCellDet α₀ α₁ c μ =
      α₀ * α₁ + 3 * μ * α₀ + μ * (α₁ - c) + 6 * μ ^ 2 := by
    dsimp only [coupledCellDet]; rw [habs, hsign]; ring
  constructor
  · rintro ⟨h0, h1⟩
    rw [cornerRight_apply] at h0 h1
    dsimp only [coupledCellSolveBar, coupledCellSolveHat]; rw [habs]
    refine ⟨?_, ?_⟩ <;> apply eq_div_of_mul_eq hdet <;> rw [hdet_eq]
    · linear_combination (α₁ + 3 * μ) * h0 - μ * h1
    · linear_combination (3 * μ - c) * h0 + (α₀ + μ) * h1
  · rintro ⟨rfl, rfl⟩
    rw [cornerRight_apply]
    dsimp only [coupledCellSolveBar, coupledCellSolveHat]; rw [habs]
    exact ⟨by field_simp [hdet]; rw [hdet_eq]; ring, by field_simp [hdet]; rw [hdet_eq]; ring⟩

private theorem coupledCellSolve_iff_of_neg {α₀ α₁ c μ psiIn b₀ b₁ uBar uHat : ℝ}
    (hμ : μ < 0) (hdet : coupledCellDet α₀ α₁ c μ ≠ 0) :
    (α₀ * uBar + μ * (psiIn - cornerLeft uBar uHat) = b₀ ∧
      α₁ * uHat + c * uBar + 3 * μ * (psiIn + cornerLeft uBar uHat - 2 * uBar) = b₁) ↔
      (uBar = coupledCellSolveBar α₀ α₁ c μ psiIn b₀ b₁ ∧
        uHat = coupledCellSolveHat α₀ α₁ c μ psiIn b₀ b₁) := by
  have habs : |μ| = -μ := abs_of_neg hμ
  have hsign : Real.sign μ = -1 := Real.sign_of_neg hμ
  have hdet_eq : coupledCellDet α₀ α₁ c μ =
      α₀ * α₁ - 3 * μ * α₀ - μ * (α₁ + c) + 6 * μ ^ 2 := by
    dsimp only [coupledCellDet]; rw [habs, hsign]; ring
  constructor
  · rintro ⟨h0, h1⟩
    rw [cornerLeft_apply] at h0 h1
    dsimp only [coupledCellSolveBar, coupledCellSolveHat]; rw [habs]
    refine ⟨?_, ?_⟩ <;> apply eq_div_of_mul_eq hdet <;> rw [hdet_eq]
    · linear_combination (α₁ - 3 * μ) * h0 - μ * h1
    · linear_combination (3 * μ - c) * h0 + (α₀ - μ) * h1
  · rintro ⟨rfl, rfl⟩
    rw [cornerLeft_apply]
    dsimp only [coupledCellSolveBar, coupledCellSolveHat]; rw [habs]
    exact ⟨by field_simp [hdet]; rw [hdet_eq]; ring, by field_simp [hdet]; rw [hdet_eq]; ring⟩

/-- **Unique solvability of the `IsBetaLRSweep` transport sweep** across the entire $I$-cell mesh
whenever both corner-rate diagonal coefficients
$\frac{\Delta x_i}{v \Delta t^n}(1 - \beta_{L,i}^n) + \sigma_{t,i}^n \Delta x_i$ and
$\frac{\Delta x_i}{v \Delta t^n}(1 - \beta_{R,i}^n) + \sigma_{t,i}^n \Delta x_i$ are nonnegative
in every cell. -/
theorem existsUnique_isBetaLRSweep {I M : ℕ} (mesh : SlabMesh I) (quad : AngularQuadrature M)
    (coeff : CellStepCoeff I M) (phiBarPrev phiHatPrev phiBar phiHat : Fin I → ℝ)
    (psiBarPrev : Fin M → Fin I → ℝ)
    (hL : ∀ i, 0 ≤ (mesh.cellWidth i / (coeff.speed * coeff.dt)) *
      (1 - betaLeftFactor (fun j ↦ cornerLeft (phiBarPrev j) (phiHatPrev j))
        (fun j ↦ cornerLeft (phiBar j) (phiHat j)) i) + coeff.sigmaT i * mesh.cellWidth i)
    (hR : ∀ i, 0 ≤ (mesh.cellWidth i / (coeff.speed * coeff.dt)) *
      (1 - betaRightFactor (fun j ↦ cornerRight (phiBarPrev j) (phiHatPrev j))
        (fun j ↦ cornerRight (phiBar j) (phiHat j)) i) + coeff.sigmaT i * mesh.cellWidth i) :
    ∃! sol : (Fin M → Fin I → ℝ) × (Fin M → Fin I → ℝ) × (Fin M → Fin (I + 1) → ℝ),
      IsBetaLRSweep mesh quad coeff phiBarPrev phiHatPrev phiBar phiHat psiBarPrev
        sol.1 sol.2.1 sol.2.2 := by
  let phiLPrev : Fin I → ℝ := fun i ↦ cornerLeft (phiBarPrev i) (phiHatPrev i)
  let phiLCurr : Fin I → ℝ := fun i ↦ cornerLeft (phiBar i) (phiHat i)
  let phiRPrev : Fin I → ℝ := fun i ↦ cornerRight (phiBarPrev i) (phiHatPrev i)
  let phiRCurr : Fin I → ℝ := fun i ↦ cornerRight (phiBar i) (phiHat i)
  let α₀ : Fin I → ℝ := fun i ↦
    mesh.cellWidth i / (coeff.speed * coeff.dt) + coeff.sigmaT i * mesh.cellWidth i
  let α₁ : Fin I → ℝ := fun i ↦
    (mesh.cellWidth i / (coeff.speed * coeff.dt)) *
      (1 - (betaRightFactor phiRPrev phiRCurr i + betaLeftFactor phiLPrev phiLCurr i) / 2) +
      coeff.sigmaT i * mesh.cellWidth i
  let c : Fin I → ℝ := fun i ↦
    -(mesh.cellWidth i / (coeff.speed * coeff.dt)) *
      ((betaRightFactor phiRPrev phiRCurr i - betaLeftFactor phiLPrev phiLCurr i) / 2)
  let b₀ : Fin M → Fin I → ℝ := fun m i ↦
    (mesh.cellWidth i / (coeff.speed * coeff.dt)) * psiBarPrev m i +
      (mesh.cellWidth i / 2) * (coeff.sigmaS i * phiBar i + coeff.sourceBar i)
  let b₁ : Fin M → Fin I → ℝ := fun _ i ↦
    (mesh.cellWidth i / 2) * (coeff.sigmaS i * phiHat i + coeff.sourceHat i)
  have hα₀ : ∀ i, 0 < α₀ i := fun i ↦
    add_pos_of_pos_of_nonneg (div_pos (mesh.cellWidth_pos i) coeff.speed_mul_dt_pos)
      (mul_nonneg (coeff.sigmaT_nonneg i) (mesh.cellWidth_pos i).le)
  have hL' : ∀ i, 0 ≤ α₁ i - c i := fun i ↦ by
    have hi := hL i; dsimp only [α₁, c, phiLPrev, phiLCurr] at hi ⊢; linarith
  have hR' : ∀ i, 0 ≤ α₁ i + c i := fun i ↦ by
    have hi := hR i; dsimp only [α₁, c, phiRPrev, phiRCurr] at hi ⊢; linarith
  have hdet : ∀ m i, coupledCellDet (α₀ i) (α₁ i) (c i) (quad.ordinate m) ≠ 0 := fun m i ↦
    (coupledCellDet_pos (hα₀ i) (hL' i) (hR' i) (quad.ordinate_ne_zero m)).ne'
  let eq0 : Fin M → Fin I → ℝ → ℝ → ℝ → ℝ → Prop := fun m i uBar _ eL eR ↦
    α₀ i * uBar + quad.ordinate m * (eR - eL) = b₀ m i
  let eq1 : Fin M → Fin I → ℝ → ℝ → ℝ → ℝ → Prop := fun m i uBar uHat eL eR ↦
    α₁ i * uHat + c i * uBar + 3 * quad.ordinate m * (eR + eL - 2 * uBar) = b₁ m i
  have heqv : ∀ sol : (Fin M → Fin I → ℝ) × (Fin M → Fin I → ℝ) × (Fin M → Fin (I + 1) → ℝ),
      IsBetaLRSweep mesh quad coeff phiBarPrev phiHatPrev phiBar phiHat psiBarPrev
        sol.1 sol.2.1 sol.2.2 ↔
      (∀ m i, eq0 m i (sol.1 m i) (sol.2.1 m i) (sol.2.2 m i.castSucc) (sol.2.2 m i.succ)) ∧
      (∀ m i, eq1 m i (sol.1 m i) (sol.2.1 m i) (sol.2.2 m i.castSucc) (sol.2.2 m i.succ)) ∧
      (∀ m i,
        (quad.ordinate m < 0 → sol.2.2 m i.castSucc = cornerLeft (sol.1 m i) (sol.2.1 m i)) ∧
        (0 < quad.ordinate m → sol.2.2 m i.succ = cornerRight (sol.1 m i) (sol.2.1 m i))) ∧
      (∀ m, (0 < quad.ordinate m → sol.2.2 m 0 = coeff.inflowLeft m) ∧
        (quad.ordinate m < 0 → sol.2.2 m (Fin.last I) = coeff.inflowRight m)) := by
    intro ⟨bar, hat, edge⟩
    rw [isBetaLRSweep_iff, isFixedSourceSweep_def]
    refine and_congr (forall₂_congr fun m i ↦ ?_) (and_congr (forall₂_congr fun m i ↦ ?_) Iff.rfl)
    · dsimp only [eq0, α₀, b₀]; constructor <;> intro h <;> linarith
    · rw [betaLRFSM_eq_modal]; dsimp only [eq1, α₁, c, b₁, phiLPrev, phiLCurr, phiRPrev, phiRCurr]
      constructor <;> intro h <;> linarith
  simpa only [heqv] using existsUnique_upwindCellSweep quad eq0 eq1
    (fun m i psiIn ↦
      coupledCellSolveBar (α₀ i) (α₁ i) (c i) (quad.ordinate m) psiIn (b₀ m i) (b₁ m i))
    (fun m i psiIn ↦
      coupledCellSolveHat (α₀ i) (α₁ i) (c i) (quad.ordinate m) psiIn (b₀ m i) (b₁ m i))
    coeff.inflowLeft coeff.inflowRight
    (fun m hm i psiIn uBar uHat ↦ coupledCellSolve_iff_of_pos hm (hdet m i))
    (fun m hm i psiIn uBar uHat ↦ coupledCellSolve_iff_of_neg hm (hdet m i))

/-- Unique solvability of `IsBetaLRSweep` whenever $\beta_{L,i}^n \le 1$ and
$\beta_{R,i}^n \le 1$ in every cell. -/
theorem existsUnique_isBetaLRSweep_of_betas_le_one {I M : ℕ} (mesh : SlabMesh I)
    (quad : AngularQuadrature M) (coeff : CellStepCoeff I M)
    (phiBarPrev phiHatPrev phiBar phiHat : Fin I → ℝ) (psiBarPrev : Fin M → Fin I → ℝ)
    (hL : ∀ i, betaLeftFactor (fun j ↦ cornerLeft (phiBarPrev j) (phiHatPrev j))
      (fun j ↦ cornerLeft (phiBar j) (phiHat j)) i ≤ 1)
    (hR : ∀ i, betaRightFactor (fun j ↦ cornerRight (phiBarPrev j) (phiHatPrev j))
      (fun j ↦ cornerRight (phiBar j) (phiHat j)) i ≤ 1) :
    ∃! sol : (Fin M → Fin I → ℝ) × (Fin M → Fin I → ℝ) × (Fin M → Fin (I + 1) → ℝ),
      IsBetaLRSweep mesh quad coeff phiBarPrev phiHatPrev phiBar phiHat psiBarPrev
        sol.1 sol.2.1 sol.2.2 :=
  existsUnique_isBetaLRSweep mesh quad coeff phiBarPrev phiHatPrev phiBar phiHat psiBarPrev
    (fun i ↦ add_nonneg
      (mul_nonneg (div_pos (mesh.cellWidth_pos i) coeff.speed_mul_dt_pos).le
        (sub_nonneg.mpr (hL i)))
      (mul_nonneg (coeff.sigmaT_nonneg i) (mesh.cellWidth_pos i).le))
    (fun i ↦ add_nonneg
      (mul_nonneg (div_pos (mesh.cellWidth_pos i) coeff.speed_mul_dt_pos).le
        (sub_nonneg.mpr (hR i)))
      (mul_nonneg (coeff.sigmaT_nonneg i) (mesh.cellWidth_pos i).le))

/-- **Exact discrete scalar-flux FSM balance of `IsBetaLRStep`**: whenever every cell has nonzero
current scalar corner fluxes $\phi_{L,i}^n, \phi_{R,i}^n \ne 0$, any solution of `IsBetaLRStep`
satisfies the discrete LOSM scalar-flux FSM equation with zero defect against $\hat{\phi}_i^{n-1}$.
-/
theorem betaLRStep_scalar_fsm_conservation {I M : ℕ} {mesh : SlabMesh I}
    {quad : AngularQuadrature M} {coeff : CellStepCoeff I M}
    {phiBarPrev phiHatPrev : Fin I → ℝ} {psiBarPrev psiBar psiHat : Fin M → Fin I → ℝ}
    {psiEdge : Fin M → Fin (I + 1) → ℝ}
    (h : IsBetaLRStep mesh quad coeff phiBarPrev phiHatPrev psiBarPrev psiBar psiHat psiEdge)
    (hLne : ∀ i, discScalarMoment quad (fun m ↦ cornerLeft (psiBar m i) (psiHat m i)) ≠ 0)
    (hRne : ∀ i, discScalarMoment quad (fun m ↦ cornerRight (psiBar m i) (psiHat m i)) ≠ 0)
    (i : Fin I) :
    let phiHat := discScalarMoment quad (fun m ↦ psiHat m i)
    let JBar := discCurrentMoment quad (fun m ↦ psiBar m i)
    let JEdgeR := discCurrentMoment quad (fun m ↦ psiEdge m i.succ)
    let JEdgeL := discCurrentMoment quad (fun m ↦ psiEdge m i.castSucc)
    (mesh.cellWidth i / (coeff.speed * coeff.dt)) * (phiHat - phiHatPrev i) +
      3 * (JEdgeR + JEdgeL - 2 * JBar) +
      coeff.sigmaA i * mesh.cellWidth i * phiHat =
      mesh.cellWidth i * coeff.sourceHat i := by
  have hdef := modifiedLDBE_scalar_fsm_defect phiHatPrev
    ((isBetaLRStep_iff mesh quad coeff phiBarPrev phiHatPrev psiBarPrev psiBar psiHat psiEdge).mp
      h)
    i
  have hmom := discScalarMoment_betaLRFSM_eq_phiHatPrev quad
    (phiBarPrev := phiBarPrev) (phiHatPrev := phiHatPrev)
    (phiLPrev := fun j ↦ cornerLeft (phiBarPrev j) (phiHatPrev j))
    (phiLCurr := fun j ↦ discScalarMoment quad (fun m ↦ cornerLeft (psiBar m j) (psiHat m j)))
    (phiRPrev := fun j ↦ cornerRight (phiBarPrev j) (phiHatPrev j))
    (phiRCurr := fun j ↦ discScalarMoment quad (fun m ↦ cornerRight (psiBar m j) (psiHat m j)))
    (psiBarCurr := psiBar) (psiHatCurr := psiHat) (i := i)
    (hLne i) (hRne i) rfl rfl rfl rfl
  rw [hmom, sub_self, mul_zero] at hdef
  dsimp only at hdef ⊢; linarith

/-! ### Section 4.3 & 6: Affineness of linear sweeps vs. nonlinearity of $\beta$ schemes -/

/-- Canonical solution operator returning the unique `(psiBar, psiHat, psiEdge)` satisfying
`IsFixedSourceSweep`. -/
noncomputable def fixedSourceSweepSolve {I M : ℕ} (mesh : SlabMesh I)
    (quad : AngularQuadrature M) (coeff : CellStepCoeff I M) (phiBar phiHat : Fin I → ℝ)
    (psiBarPrev psiHatStar : Fin M → Fin I → ℝ) :
    (Fin M → Fin I → ℝ) × (Fin M → Fin I → ℝ) × (Fin M → Fin (I + 1) → ℝ) :=
  (existsUnique_isFixedSourceSweep mesh quad coeff phiBar phiHat psiBarPrev psiHatStar).choose

/-- `fixedSourceSweepSolve` satisfies `IsFixedSourceSweep`. -/
theorem fixedSourceSweepSolve_spec {I M : ℕ} (mesh : SlabMesh I) (quad : AngularQuadrature M)
    (coeff : CellStepCoeff I M) (phiBar phiHat : Fin I → ℝ)
    (psiBarPrev psiHatStar : Fin M → Fin I → ℝ) :
    let sol := fixedSourceSweepSolve mesh quad coeff phiBar phiHat psiBarPrev psiHatStar
    IsFixedSourceSweep mesh quad coeff phiBar phiHat psiBarPrev psiHatStar
      sol.1 sol.2.1 sol.2.2 :=
  (existsUnique_isFixedSourceSweep mesh quad coeff phiBar phiHat psiBarPrev
    psiHatStar).choose_spec.1

/-- Uniqueness characterization of `fixedSourceSweepSolve`. -/
theorem fixedSourceSweepSolve_unique {I M : ℕ} {mesh : SlabMesh I} {quad : AngularQuadrature M}
    {coeff : CellStepCoeff I M} {phiBar phiHat : Fin I → ℝ}
    {psiBarPrev psiHatStar psiBar psiHat : Fin M → Fin I → ℝ}
    {psiEdge : Fin M → Fin (I + 1) → ℝ}
    (h : IsFixedSourceSweep mesh quad coeff phiBar phiHat psiBarPrev psiHatStar
      psiBar psiHat psiEdge) :
    (psiBar, psiHat, psiEdge) =
      fixedSourceSweepSolve mesh quad coeff phiBar phiHat psiBarPrev psiHatStar :=
  (existsUnique_isFixedSourceSweep mesh quad coeff phiBar phiHat psiBarPrev
    psiHatStar).choose_spec.2 (psiBar, psiHat, psiEdge) h

/-- **Exact affineness of fixed-source linear transport sweeps**: when `(psiBarPrev, psiHatStar)` is
independent of the low-order iterate `(phiBar, phiHat)` (covering reference LD-BE, zero-slope,
$P_1$, and SR-SL), `fixedSourceSweepSolve` preserves every affine combination in
`(phiBar, phiHat)`. -/
theorem fixedSourceSweepSolve_affine {I M : ℕ} (mesh : SlabMesh I) (quad : AngularQuadrature M)
    (coeff : CellStepCoeff I M) (psiBarPrev psiHatStar : Fin M → Fin I → ℝ)
    (phiBar₁ phiHat₁ phiBar₂ phiHat₂ : Fin I → ℝ) (θ : ℝ) :
    let sol₁ := fixedSourceSweepSolve mesh quad coeff phiBar₁ phiHat₁ psiBarPrev psiHatStar
    let sol₂ := fixedSourceSweepSolve mesh quad coeff phiBar₂ phiHat₂ psiBarPrev psiHatStar
    fixedSourceSweepSolve mesh quad coeff
        ((1 - θ) • phiBar₁ + θ • phiBar₂) ((1 - θ) • phiHat₁ + θ • phiHat₂)
        psiBarPrev psiHatStar =
      ((1 - θ) • sol₁.1 + θ • sol₂.1, (1 - θ) • sol₁.2.1 + θ • sol₂.2.1,
        (1 - θ) • sol₁.2.2 + θ • sol₂.2.2) := by
  intro sol₁ sol₂
  have h1 := fixedSourceSweepSolve_spec mesh quad coeff phiBar₁ phiHat₁ psiBarPrev psiHatStar
  have h2 := fixedSourceSweepSolve_spec mesh quad coeff phiBar₂ phiHat₂ psiBarPrev psiHatStar
  rw [isFixedSourceSweep_def] at h1 h2
  symm; apply fixedSourceSweepSolve_unique; rw [isFixedSourceSweep_def]
  refine ⟨fun m i ↦ ?_, fun m i ↦ ?_, fun m i ↦ ⟨fun hm ↦ ?_, fun hm ↦ ?_⟩,
    fun m ↦ ⟨fun hm ↦ ?_, fun hm ↦ ?_⟩⟩
  · have h1m := h1.1 m i; have h2m := h2.1 m i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination (1 - θ) * h1m + θ * h2m
  · have h1m := h1.2.1 m i; have h2m := h2.2.1 m i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination (1 - θ) * h1m + θ * h2m
  · have h1m := (h1.2.2.1 m i).1 hm; have h2m := (h2.2.2.1 m i).1 hm
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, cornerLeft_apply] at h1m h2m ⊢
    linear_combination (1 - θ) * h1m + θ * h2m
  · have h1m := (h1.2.2.1 m i).2 hm; have h2m := (h2.2.2.1 m i).2 hm
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, cornerRight_apply] at h1m h2m ⊢
    linear_combination (1 - θ) * h1m + θ * h2m
  · have h1m := (h1.2.2.2 m).1 hm; have h2m := (h2.2.2.2 m).1 hm
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination (1 - θ) * h1m + θ * h2m
  · have h1m := (h1.2.2.2 m).2 hm; have h2m := (h2.2.2.2 m).2 hm
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination (1 - θ) * h1m + θ * h2m

private theorem betaPhiBarSweep_not_midpoint_affine_witness :
    let coeff : CellStepCoeff 1 8 := {
      speed := 1, dt := 1, sigmaT := 0, sigmaS := 0
      sourceBar := 0, sourceHat := 0, inflowLeft := fun _ ↦ 1, inflowRight := 0
      speed_pos := zero_lt_one, dt_pos := zero_lt_one
      sigmaS_nonneg := fun _ ↦ le_rfl, sigmaS_le_sigmaT := fun _ ↦ le_rfl }
    let psiBarPrev : Fin 8 → Fin 1 → ℝ := fun _ _ ↦ 1 / 2
    let mesh := uniformSlabMesh 1 (by omega) 1 zero_lt_one
    (∀ m, 0 < coeff.inflowLeft m) ∧
    (∀ m i, 0 < psiBarPrev m i) ∧
    (∀ i, discScalarMoment doubleS4Quadrature (fun m ↦ psiBarPrev m i) = (1 : ℝ)) ∧
    (∃! sol₁ : (Fin 8 → Fin 1 → ℝ) × (Fin 8 → Fin 1 → ℝ) × (Fin 8 → Fin 2 → ℝ),
      IsBetaPhiBarSweep mesh doubleS4Quadrature coeff (fun _ ↦ 1) (fun _ ↦ 1) 0
        psiBarPrev sol₁.1 sol₁.2.1 sol₁.2.2) ∧
    (∃! sol₂ : (Fin 8 → Fin 1 → ℝ) × (Fin 8 → Fin 1 → ℝ) × (Fin 8 → Fin 2 → ℝ),
      IsBetaPhiBarSweep mesh doubleS4Quadrature coeff (fun _ ↦ 1) (fun _ ↦ 2) 0
        psiBarPrev sol₂.1 sol₂.2.1 sol₂.2.2) ∧
    (∃! solMid : (Fin 8 → Fin 1 → ℝ) × (Fin 8 → Fin 1 → ℝ) × (Fin 8 → Fin 2 → ℝ),
      IsBetaPhiBarSweep mesh doubleS4Quadrature coeff (fun _ ↦ 1)
        ((1 / 2 : ℝ) • (fun _ ↦ 1) + (1 / 2 : ℝ) • (fun _ ↦ 2)) 0
        psiBarPrev solMid.1 solMid.2.1 solMid.2.2) ∧
    (∀ sol₁ sol₂ solMid :
        (Fin 8 → Fin 1 → ℝ) × (Fin 8 → Fin 1 → ℝ) × (Fin 8 → Fin 2 → ℝ),
      IsBetaPhiBarSweep mesh doubleS4Quadrature coeff (fun _ ↦ 1) (fun _ ↦ 1) 0
        psiBarPrev sol₁.1 sol₁.2.1 sol₁.2.2 →
      IsBetaPhiBarSweep mesh doubleS4Quadrature coeff (fun _ ↦ 1) (fun _ ↦ 2) 0
        psiBarPrev sol₂.1 sol₂.2.1 sol₂.2.2 →
      IsBetaPhiBarSweep mesh doubleS4Quadrature coeff (fun _ ↦ 1)
        ((1 / 2 : ℝ) • (fun _ ↦ 1) + (1 / 2 : ℝ) • (fun _ ↦ 2)) 0
        psiBarPrev solMid.1 solMid.2.1 solMid.2.2 →
      solMid.2.1 ≠ (1 / 2 : ℝ) • sol₁.2.1 + (1 / 2 : ℝ) • sol₂.2.1) := by
  intro coeff psiBarPrev mesh
  let phiBarPrev : Fin 1 → ℝ := fun _ ↦ 1
  let phiBar₁ : Fin 1 → ℝ := fun _ ↦ 1
  let phiBar₂ : Fin 1 → ℝ := fun _ ↦ 2
  let phiBarMid : Fin 1 → ℝ := (1 / 2 : ℝ) • phiBar₁ + (1 / 2 : ℝ) • phiBar₂
  have hmid0 : phiBarMid 0 = 3 / 2 := by
    simp only [phiBarMid, Pi.add_apply, Pi.smul_apply, smul_eq_mul, phiBar₁, phiBar₂]
    norm_num
  have hu₁ : ∃! sol₁ : (Fin 8 → Fin 1 → ℝ) × (Fin 8 → Fin 1 → ℝ) × (Fin 8 → Fin 2 → ℝ),
      IsBetaPhiBarSweep mesh doubleS4Quadrature coeff phiBarPrev phiBar₁ 0
        psiBarPrev sol₁.1 sol₁.2.1 sol₁.2.2 :=
    existsUnique_isBetaPhiBarSweep_of_beta_le_one mesh doubleS4Quadrature coeff
      phiBarPrev phiBar₁ 0 psiBarPrev fun _ ↦ by
        rw [betaPhiBarFactor_apply]; norm_num [phiBarPrev, phiBar₁]
  have hu₂ : ∃! sol₂ : (Fin 8 → Fin 1 → ℝ) × (Fin 8 → Fin 1 → ℝ) × (Fin 8 → Fin 2 → ℝ),
      IsBetaPhiBarSweep mesh doubleS4Quadrature coeff phiBarPrev phiBar₂ 0
        psiBarPrev sol₂.1 sol₂.2.1 sol₂.2.2 :=
    existsUnique_isBetaPhiBarSweep_of_beta_le_one mesh doubleS4Quadrature coeff
      phiBarPrev phiBar₂ 0 psiBarPrev fun _ ↦ by
        rw [betaPhiBarFactor_apply]; norm_num [phiBarPrev, phiBar₂]
  have huMid : ∃! solMid : (Fin 8 → Fin 1 → ℝ) × (Fin 8 → Fin 1 → ℝ) × (Fin 8 → Fin 2 → ℝ),
      IsBetaPhiBarSweep mesh doubleS4Quadrature coeff phiBarPrev phiBarMid 0
        psiBarPrev solMid.1 solMid.2.1 solMid.2.2 :=
    existsUnique_isBetaPhiBarSweep_of_beta_le_one mesh doubleS4Quadrature coeff
      phiBarPrev phiBarMid 0 psiBarPrev fun i ↦ by
        rw [Subsingleton.elim i 0, betaPhiBarFactor_apply, hmid0]; norm_num [phiBarPrev]
  refine ⟨fun _ ↦ zero_lt_one, fun _ _ ↦ by norm_num, fun _ ↦ ?_,
    hu₁, hu₂, huMid, fun sol₁ sol₂ solMid hs₁ hs₂ hsMid haff ↦ ?_⟩
  · rw [discScalarMoment_apply, ← Finset.sum_mul, doubleS4Quadrature.sum_weight]
    norm_num [psiBarPrev]
  · set m₀ : Fin 8 := ⟨4, by omega⟩
    have hm₀ : 0 < doubleS4Quadrature.ordinate m₀ := doubleS4Quadrature_ordinate_four_pos
    set μ := doubleS4Quadrature.ordinate m₀
    have hw : mesh.cellWidth 0 = 1 := by rw [uniformSlabMesh_cellWidth]; norm_num
    have hsolve : ∀ (phiBar : Fin 1 → ℝ) (α₁ : ℝ)
        (sol : (Fin 8 → Fin 1 → ℝ) × (Fin 8 → Fin 1 → ℝ) × (Fin 8 → Fin 2 → ℝ)),
        1 - betaPhiBarFactor phiBarPrev phiBar 0 = α₁ → 0 ≤ α₁ →
        IsBetaPhiBarSweep mesh doubleS4Quadrature coeff phiBarPrev phiBar 0
          psiBarPrev sol.1 sol.2.1 sol.2.2 →
        sol.2.1 m₀ 0 = -(3 / 2) * μ / ldCellDet 1 α₁ μ := by
      intro phiBar α₁ sol hα₁ hα₁_nn hsol
      rw [isBetaPhiBarSweep_iff_one_sub_beta] at hsol
      have he0 := hsol.1 m₀ 0; have he1 := hsol.2.1 m₀ 0
      have hin0 : sol.2.2 m₀ 0 = 1 := (hsol.2.2.2 m₀).1 hm₀
      have hout : sol.2.2 m₀ 1 = cornerRight (sol.1 m₀ 0) (sol.2.1 m₀ 0) :=
        (hsol.2.2.1 m₀ 0).2 hm₀
      rw [hw] at he0 he1; rw [hα₁] at he1
      change (1 / (1 * 1)) * (sol.1 m₀ 0 - 1 / 2) +
        μ * (sol.2.2 m₀ 1 - sol.2.2 m₀ 0) + 0 * 1 * sol.1 m₀ 0 =
        (1 / 2) * (0 * phiBar 0 + 0) at he0
      change (1 / (1 * 1)) * α₁ * sol.2.1 m₀ 0 +
        3 * μ * (sol.2.2 m₀ 1 + sol.2.2 m₀ 0 - 2 * sol.1 m₀ 0) + 0 * 1 * sol.2.1 m₀ 0 =
        (1 / 2) * (0 * 0 + 0) at he1
      rw [hin0, hout] at he0 he1
      have hdet_pos : 0 < ldCellDet 1 α₁ μ := ldCellDet_pos zero_lt_one hα₁_nn hm₀.ne'
      obtain ⟨_, hh⟩ := (ldCellSolve_iff_of_pos hm₀ hdet_pos.ne').mp
        ⟨show 1 * sol.1 m₀ 0 + μ * (cornerRight (sol.1 m₀ 0) (sol.2.1 m₀ 0) - 1) = 1 / 2 by
          linarith,
         show α₁ * sol.2.1 m₀ 0 +
            3 * μ * (cornerRight (sol.1 m₀ 0) (sol.2.1 m₀ 0) + 1 - 2 * sol.1 m₀ 0) = 0 by
          linarith⟩
      rw [hh, ldCellSolveHat_apply, abs_of_pos hm₀]; ring
    have hhat₁ : sol₁.2.1 m₀ 0 = -(3 / 2) * μ / ldCellDet 1 0 μ :=
      hsolve phiBar₁ 0 sol₁ (by rw [betaPhiBarFactor_apply]; norm_num [phiBarPrev, phiBar₁])
        le_rfl hs₁
    have hhat₂ : sol₂.2.1 m₀ 0 = -(3 / 2) * μ / ldCellDet 1 (1 / 2) μ :=
      hsolve phiBar₂ (1 / 2) sol₂
        (by rw [betaPhiBarFactor_apply]; norm_num [phiBarPrev, phiBar₂]) (by norm_num) hs₂
    have hhatMid : solMid.2.1 m₀ 0 = -(3 / 2) * μ / ldCellDet 1 (1 / 3) μ :=
      hsolve phiBarMid (1 / 3) solMid
        (by rw [betaPhiBarFactor_apply, hmid0]; norm_num [phiBarPrev]) (by norm_num) hsMid
    have hpt := congr_fun (congr_fun haff m₀) 0
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hhat₁, hhat₂, hhatMid] at hpt
    have hd0 : 0 < ldCellDet 1 0 μ := ldCellDet_pos zero_lt_one le_rfl hm₀.ne'
    have hd2 : 0 < ldCellDet 1 (1 / 2) μ := ldCellDet_pos zero_lt_one (by norm_num) hm₀.ne'
    have hd3 : 0 < ldCellDet 1 (1 / 3) μ := ldCellDet_pos zero_lt_one (by norm_num) hm₀.ne'
    have hA : 0 < 3 * μ + 6 * μ ^ 2 := by nlinarith [hm₀, sq_pos_of_ne_zero hm₀.ne']
    have hB : 0 < 1 + μ := by linarith
    have hdiff : ldCellDet 1 0 μ * ldCellDet 1 (1 / 2) μ -
        (1 / 2) * ldCellDet 1 (1 / 3) μ * (ldCellDet 1 (1 / 2) μ + ldCellDet 1 0 μ) =
        -(1 / 12) * ((3 * μ + 6 * μ ^ 2) * (1 + μ) + (1 + μ) ^ 2) := by
      simp only [ldCellDet_apply, abs_of_pos hm₀]; ring
    have hnum_neg : ldCellDet 1 0 μ * ldCellDet 1 (1 / 2) μ -
        (1 / 2) * ldCellDet 1 (1 / 3) μ * (ldCellDet 1 (1 / 2) μ + ldCellDet 1 0 μ) < 0 := by
      rw [hdiff]; nlinarith [mul_pos hA hB, sq_pos_of_pos hB]
    have hcancel :
        (1 / ldCellDet 1 (1 / 3) μ -
          (1 / 2) * (1 / ldCellDet 1 0 μ + 1 / ldCellDet 1 (1 / 2) μ)) *
          (-(3 / 2) * μ) = 0 := by linear_combination hpt
    have hrecip := (mul_eq_zero.mp hcancel).resolve_right (by linarith [hm₀])
    field_simp [hd0.ne', hd2.ne', hd3.ne'] at hrecip
    linarith

/-- **Genuine nonlinearity of the $\beta_{\bar{\phi}}$ transport sweep**: on a 1-cell uniform slab
mesh with `doubleS4Quadrature`, strictly positive previous flux $\bar{\phi}^{n-1} = 1$, positive
inflow, and positive iterates $\bar{\phi}^{(1)} = 1$, $\bar{\phi}^{(2)} = 2$, and
$\bar{\phi}^{\mathrm{mid}} = \frac{1}{2}\bar{\phi}^{(1)} + \frac{1}{2}\bar{\phi}^{(2)} = 3/2$,
the unique `IsBetaPhiBarSweep` solutions exist and fail midpoint affineness in $\hat{\psi}$. -/
theorem exists_not_midpoint_affine_betaPhiBarSweep :
    let mesh := uniformSlabMesh 1 (by omega) 1 zero_lt_one
    let phiBarPrev : Fin 1 → ℝ := fun _ ↦ 1
    let phiBar₁ : Fin 1 → ℝ := fun _ ↦ 1
    let phiBar₂ : Fin 1 → ℝ := fun _ ↦ 2
    let phiBarMid : Fin 1 → ℝ := (1 / 2 : ℝ) • phiBar₁ + (1 / 2 : ℝ) • phiBar₂
    ∃ (coeff : CellStepCoeff 1 8) (psiBarPrev : Fin 8 → Fin 1 → ℝ) (phiHat : Fin 1 → ℝ),
      (∀ m, 0 < coeff.inflowLeft m) ∧
      (∀ m i, 0 < psiBarPrev m i) ∧
      (∀ i, discScalarMoment doubleS4Quadrature (fun m ↦ psiBarPrev m i) = phiBarPrev i) ∧
      (∃! sol₁ : (Fin 8 → Fin 1 → ℝ) × (Fin 8 → Fin 1 → ℝ) × (Fin 8 → Fin 2 → ℝ),
        IsBetaPhiBarSweep mesh doubleS4Quadrature coeff phiBarPrev phiBar₁ phiHat
          psiBarPrev sol₁.1 sol₁.2.1 sol₁.2.2) ∧
      (∃! sol₂ : (Fin 8 → Fin 1 → ℝ) × (Fin 8 → Fin 1 → ℝ) × (Fin 8 → Fin 2 → ℝ),
        IsBetaPhiBarSweep mesh doubleS4Quadrature coeff phiBarPrev phiBar₂ phiHat
          psiBarPrev sol₂.1 sol₂.2.1 sol₂.2.2) ∧
      (∃! solMid : (Fin 8 → Fin 1 → ℝ) × (Fin 8 → Fin 1 → ℝ) × (Fin 8 → Fin 2 → ℝ),
        IsBetaPhiBarSweep mesh doubleS4Quadrature coeff phiBarPrev phiBarMid phiHat
          psiBarPrev solMid.1 solMid.2.1 solMid.2.2) ∧
      (∀ sol₁ sol₂ solMid :
          (Fin 8 → Fin 1 → ℝ) × (Fin 8 → Fin 1 → ℝ) × (Fin 8 → Fin 2 → ℝ),
        IsBetaPhiBarSweep mesh doubleS4Quadrature coeff phiBarPrev phiBar₁ phiHat
          psiBarPrev sol₁.1 sol₁.2.1 sol₁.2.2 →
        IsBetaPhiBarSweep mesh doubleS4Quadrature coeff phiBarPrev phiBar₂ phiHat
          psiBarPrev sol₂.1 sol₂.2.1 sol₂.2.2 →
        IsBetaPhiBarSweep mesh doubleS4Quadrature coeff phiBarPrev phiBarMid phiHat
          psiBarPrev solMid.1 solMid.2.1 solMid.2.2 →
        solMid.2.1 ≠ (1 / 2 : ℝ) • sol₁.2.1 + (1 / 2 : ℝ) • sol₂.2.1) := by
  exact ⟨_, _, 0, betaPhiBarSweep_not_midpoint_affine_witness⟩

/-- **Genuine nonlinearity of the $\beta_{LR}$ transport sweep**: with spatially uniform scalar
corners ($\phi_{L,i} = \phi_{R,i} = \bar{\phi}_i$, $\hat{\phi} = 0$), the unique `IsBetaLRSweep`
solutions at $\bar{\phi}^{(1)} = 1$, $\bar{\phi}^{(2)} = 2$, and
$\bar{\phi}^{\mathrm{mid}} = 3/2$ exist and fail midpoint affineness in $\hat{\psi}$. -/
theorem exists_not_midpoint_affine_betaLRSweep :
    let mesh := uniformSlabMesh 1 (by omega) 1 zero_lt_one
    let phiBarPrev : Fin 1 → ℝ := fun _ ↦ 1
    let phiBar₁ : Fin 1 → ℝ := fun _ ↦ 1
    let phiBar₂ : Fin 1 → ℝ := fun _ ↦ 2
    let phiBarMid : Fin 1 → ℝ := (1 / 2 : ℝ) • phiBar₁ + (1 / 2 : ℝ) • phiBar₂
    ∃ (coeff : CellStepCoeff 1 8) (psiBarPrev : Fin 8 → Fin 1 → ℝ),
      (∀ m, 0 < coeff.inflowLeft m) ∧
      (∀ m i, 0 < psiBarPrev m i) ∧
      (∀ i, discScalarMoment doubleS4Quadrature (fun m ↦ psiBarPrev m i) = phiBarPrev i) ∧
      (∃! sol₁ : (Fin 8 → Fin 1 → ℝ) × (Fin 8 → Fin 1 → ℝ) × (Fin 8 → Fin 2 → ℝ),
        IsBetaLRSweep mesh doubleS4Quadrature coeff phiBarPrev 0 phiBar₁ 0
          psiBarPrev sol₁.1 sol₁.2.1 sol₁.2.2) ∧
      (∃! sol₂ : (Fin 8 → Fin 1 → ℝ) × (Fin 8 → Fin 1 → ℝ) × (Fin 8 → Fin 2 → ℝ),
        IsBetaLRSweep mesh doubleS4Quadrature coeff phiBarPrev 0 phiBar₂ 0
          psiBarPrev sol₂.1 sol₂.2.1 sol₂.2.2) ∧
      (∃! solMid : (Fin 8 → Fin 1 → ℝ) × (Fin 8 → Fin 1 → ℝ) × (Fin 8 → Fin 2 → ℝ),
        IsBetaLRSweep mesh doubleS4Quadrature coeff phiBarPrev 0 phiBarMid 0
          psiBarPrev solMid.1 solMid.2.1 solMid.2.2) ∧
      (∀ sol₁ sol₂ solMid :
          (Fin 8 → Fin 1 → ℝ) × (Fin 8 → Fin 1 → ℝ) × (Fin 8 → Fin 2 → ℝ),
        IsBetaLRSweep mesh doubleS4Quadrature coeff phiBarPrev 0 phiBar₁ 0
          psiBarPrev sol₁.1 sol₁.2.1 sol₁.2.2 →
        IsBetaLRSweep mesh doubleS4Quadrature coeff phiBarPrev 0 phiBar₂ 0
          psiBarPrev sol₂.1 sol₂.2.1 sol₂.2.2 →
        IsBetaLRSweep mesh doubleS4Quadrature coeff phiBarPrev 0 phiBarMid 0
          psiBarPrev solMid.1 solMid.2.1 solMid.2.2 →
        solMid.2.1 ≠ (1 / 2 : ℝ) • sol₁.2.1 + (1 / 2 : ℝ) • sol₂.2.1) := by
  intro mesh phiBarPrev phiBar₁ phiBar₂ phiBarMid
  obtain ⟨hin, hpos, hmom, hu₁, hu₂, huMid, hnot⟩ := betaPhiBarSweep_not_midpoint_affine_witness
  refine ⟨_, _, hin, hpos, hmom, ?_, ?_, ?_, fun sol₁ sol₂ solMid hs₁ hs₂ hsMid ↦ ?_⟩
  · simpa only [isBetaLRSweep_eq_isBetaPhiBarSweep_of_uniform] using hu₁
  · simpa only [isBetaLRSweep_eq_isBetaPhiBarSweep_of_uniform] using hu₂
  · simpa only [isBetaLRSweep_eq_isBetaPhiBarSweep_of_uniform] using huMid
  · exact hnot sol₁ sol₂ solMid
      ((isBetaLRSweep_eq_isBetaPhiBarSweep_of_uniform _ _ _ _ _ _ _ _ _).mp hs₁)
      ((isBetaLRSweep_eq_isBetaPhiBarSweep_of_uniform _ _ _ _ _ _ _ _ _).mp hs₂)
      ((isBetaLRSweep_eq_isBetaPhiBarSweep_of_uniform _ _ _ _ _ _ _ _ _).mp hsMid)

/-! ### Section 5.1: Euclidean 2-norm relative grid error and step-1 exactness -/

/-- Canonical embedding of a grid vector `Fin I → ℝ` into `EuclideanSpace ℝ (Fin I)`. -/
def l2GridVec {I : ℕ} (u : Fin I → ℝ) : EuclideanSpace ℝ (Fin I) :=
  WithLp.toLp 2 u

theorem l2GridVec_def {I : ℕ} (u : Fin I → ℝ) :
    l2GridVec u = WithLp.toLp 2 u := rfl

@[simp, grind =] theorem l2GridVec_apply {I : ℕ} (u : Fin I → ℝ) (i : Fin I) :
    l2GridVec u i = u i := rfl

/-- Injectivity characterization of `l2GridVec`: `l2GridVec u = l2GridVec v ↔ u = v`. -/
theorem l2GridVec_inj {I : ℕ} {u v : Fin I → ℝ} :
    l2GridVec u = l2GridVec v ↔ u = v :=
  ⟨fun h ↦ funext fun i ↦ by simpa [l2GridVec_apply] using congrFun (congrArg WithLp.ofLp h) i,
   fun h ↦ h ▸ rfl⟩

/-- Vanishing characterization of `l2GridVec`. -/
@[simp, grind =] theorem l2GridVec_eq_zero_iff {I : ℕ} (u : Fin I → ℝ) :
    l2GridVec u = 0 ↔ u = 0 := by
  have h0 : l2GridVec (0 : Fin I → ℝ) = 0 := by ext i; rfl
  rw [← h0, l2GridVec_inj]

/-- Euclidean 2-norm relative error $\|u - u_{\mathrm{ref}}\|_2 / \|u_{\mathrm{ref}}\|_2$ on
an $I$-cell grid. -/
noncomputable def relL2GridError {I : ℕ} (u uRef : Fin I → ℝ) : ℝ :=
  ‖l2GridVec u - l2GridVec uRef‖ / ‖l2GridVec uRef‖

theorem relL2GridError_def {I : ℕ} (u uRef : Fin I → ℝ) :
    relL2GridError u uRef = ‖l2GridVec u - l2GridVec uRef‖ / ‖l2GridVec uRef‖ := rfl

@[simp, grind =] theorem relL2GridError_apply {I : ℕ} (u uRef : Fin I → ℝ) :
    relL2GridError u uRef = ‖l2GridVec u - l2GridVec uRef‖ / ‖l2GridVec uRef‖ := rfl

/-- Nonnegativity of `relL2GridError`. -/
theorem relL2GridError_nonneg {I : ℕ} (u uRef : Fin I → ℝ) :
    0 ≤ relL2GridError u uRef := by
  rw [relL2GridError_apply]; exact div_nonneg (norm_nonneg _) (norm_nonneg _)

/-- Exact zero relative error when `u = uRef`. -/
theorem relL2GridError_self {I : ℕ} (uRef : Fin I → ℝ) :
    relL2GridError uRef uRef = 0 := by
  rw [relL2GridError_apply, sub_self, norm_zero, zero_div]

/-- Zero-error characterization: for any nonzero reference vector `uRef ≠ 0`,
`relL2GridError u uRef = 0 ↔ u = uRef`. -/
theorem relL2GridError_eq_zero_iff {I : ℕ} {u uRef : Fin I → ℝ} (href : uRef ≠ 0) :
    relL2GridError u uRef = 0 ↔ u = uRef := by
  have hnorm : ‖l2GridVec uRef‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (mt (l2GridVec_eq_zero_iff uRef).mp href)
  rw [relL2GridError_apply, div_eq_zero_iff, or_iff_left hnorm, norm_eq_zero, sub_eq_zero,
    l2GridVec_inj]

/-- **First-time-step exactness**: when initialized on step 1 with the exact initial angular FSM
`psiHatStar = psiHat0`, any solution of `IsModifiedLDBEStep` coincides identically with the
reference `IsLDBEStep` solution, yielding zero relative 2-norm error in both $\bar{\phi}$ and
$\hat{\phi}$. -/
theorem first_step_relL2GridError_eq_zero {I M : ℕ} {mesh : SlabMesh I}
    {quad : AngularQuadrature M} {coeff : CellStepCoeff I M}
    {psiBar0 psiHat0 psiHatStar psiBar psiHat psiBarRef psiHatRef : Fin M → Fin I → ℝ}
    {psiEdge psiEdgeRef : Fin M → Fin (I + 1) → ℝ}
    (hinit : psiHatStar = psiHat0)
    (hMod : IsModifiedLDBEStep mesh quad coeff psiBar0 psiHatStar psiBar psiHat psiEdge)
    (hRef : IsLDBEStep mesh quad coeff psiBar0 psiHat0 psiBarRef psiHatRef psiEdgeRef) :
    (psiBar, psiHat, psiEdge) = (psiBarRef, psiHatRef, psiEdgeRef) ∧
    relL2GridError (fun i ↦ discScalarMoment quad (fun m ↦ psiBar m i))
      (fun i ↦ discScalarMoment quad (fun m ↦ psiBarRef m i)) = 0 ∧
    relL2GridError (fun i ↦ discScalarMoment quad (fun m ↦ psiHat m i))
      (fun i ↦ discScalarMoment quad (fun m ↦ psiHatRef m i)) = 0 := by
  subst hinit
  have hEq : (psiBar, psiHat, psiEdge) = (psiBarRef, psiHatRef, psiEdgeRef) :=
    (modifiedLDBESolve_unique hMod).trans
      (modifiedLDBESolve_unique ((isLDBEStep_iff _ _ _ _ _ _ _ _).mp hRef)).symm
  rcases Prod.mk.inj hEq with ⟨hBar, hRest⟩
  rcases Prod.mk.inj hRest with ⟨hHat, _⟩
  refine ⟨hEq, ?_, ?_⟩
  · rw [hBar, relL2GridError_self]
  · rw [hHat, relL2GridError_self]

/-- **Step-1 coincidence under spatially constant initialization**: when the initial condition is
spatially constant $\psi_0(x, \mu) = c_0$ (`psiBar0 = fun _ _ ↦ c₀`, `psiHat0 = 0`, `phiHat0 = 0`,
`JHat0 = 0`, `inflowLeft0 = fun _ ↦ c₀`, `inflowRight0 = fun _ ↦ c₀`), `IsZeroSlopeStep`,
`IsP1Step`, and `IsSRSLStep` on step 1 all produce the exact reference `IsLDBEStep` solution with
zero relative 2-norm error in both $\bar{\phi}$ and $\hat{\phi}$. -/
theorem constant_init_all_linear_schemes_coincide_step1 {I M : ℕ} {mesh : SlabMesh I}
    {quad : AngularQuadrature M} {coeff : CellStepCoeff I M} (c₀ : ℝ)
    {psiBarZ psiHatZ psiBarP psiHatP psiBarS psiHatS psiBarRef psiHatRef : Fin M → Fin I → ℝ}
    {psiEdgeZ psiEdgeP psiEdgeS psiEdgeRef : Fin M → Fin (I + 1) → ℝ}
    (hZ : IsZeroSlopeStep mesh quad coeff (fun _ _ ↦ c₀) psiBarZ psiHatZ psiEdgeZ)
    (hP : IsP1Step mesh quad coeff (fun _ _ ↦ c₀) 0 0 psiBarP psiHatP psiEdgeP)
    (hS : IsSRSLStep mesh quad coeff (fun _ ↦ c₀) (fun _ ↦ c₀) (fun _ _ ↦ c₀)
      psiBarS psiHatS psiEdgeS)
    (hRef : IsLDBEStep mesh quad coeff (fun _ _ ↦ c₀) 0 psiBarRef psiHatRef psiEdgeRef) :
    (psiBarZ, psiHatZ, psiEdgeZ) = (psiBarRef, psiHatRef, psiEdgeRef) ∧
    (psiBarP, psiHatP, psiEdgeP) = (psiBarRef, psiHatRef, psiEdgeRef) ∧
    (psiBarS, psiHatS, psiEdgeS) = (psiBarRef, psiHatRef, psiEdgeRef) ∧
    relL2GridError (fun i ↦ discScalarMoment quad (fun m ↦ psiBarZ m i))
      (fun i ↦ discScalarMoment quad (fun m ↦ psiBarRef m i)) = 0 ∧
    relL2GridError (fun i ↦ discScalarMoment quad (fun m ↦ psiHatZ m i))
      (fun i ↦ discScalarMoment quad (fun m ↦ psiHatRef m i)) = 0 ∧
    relL2GridError (fun i ↦ discScalarMoment quad (fun m ↦ psiBarP m i))
      (fun i ↦ discScalarMoment quad (fun m ↦ psiBarRef m i)) = 0 ∧
    relL2GridError (fun i ↦ discScalarMoment quad (fun m ↦ psiHatP m i))
      (fun i ↦ discScalarMoment quad (fun m ↦ psiHatRef m i)) = 0 ∧
    relL2GridError (fun i ↦ discScalarMoment quad (fun m ↦ psiBarS m i))
      (fun i ↦ discScalarMoment quad (fun m ↦ psiBarRef m i)) = 0 ∧
    relL2GridError (fun i ↦ discScalarMoment quad (fun m ↦ psiHatS m i))
      (fun i ↦ discScalarMoment quad (fun m ↦ psiHatRef m i)) = 0 := by
  have hz_eq : zeroSlopeFSM (M := M) (I := I) = 0 := by ext m i; rfl
  have hp_eq : p1FSM quad (0 : Fin I → ℝ) 0 = 0 := by
    ext m i; simp [p1FSM_apply]
  have hs_eq : srSlFSM (I := I) quad (fun _ ↦ c₀) (fun _ ↦ c₀) (fun _ _ ↦ c₀) = 0 := by
    ext m i; exact srSlFSM_const quad (fun _ ↦ c₀) m i
  obtain ⟨hzSol, hzBar, hzHat⟩ := first_step_relL2GridError_eq_zero hz_eq
    ((isZeroSlopeStep_iff _ _ _ _ _ _ _).mp hZ) hRef
  obtain ⟨hpSol, hpBar, hpHat⟩ := first_step_relL2GridError_eq_zero hp_eq
    ((isP1Step_iff _ _ _ _ _ _ _ _ _).mp hP) hRef
  obtain ⟨hsSol, hsBar, hsHat⟩ := first_step_relL2GridError_eq_zero hs_eq
    ((isSRSLStep_iff _ _ _ _ _ _ _ _ _).mp hS) hRef
  exact ⟨hzSol, hpSol, hsSol, hzBar, hzHat, hpBar, hpHat, hsBar, hsHat⟩

end Papers.arxiv_2305_08983
