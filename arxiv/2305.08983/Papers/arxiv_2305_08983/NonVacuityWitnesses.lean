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

public import Papers.arxiv_2305_08983.ReducedMemoryStep
public import Papers.arxiv_2305_08983.BenchmarksAndDiffusion

/-!
# Two-Level SM Iteration Step and Intended-Domain Non-Vacuity Witnesses

Formalization under standard Lean axioms of the two-level Second-Moment (SM) iteration step from
Algorithm 1 and unconditional non-vacuity witnesses for the coupled nonlinear $\beta_{\bar{\phi}}$
and $\beta_{LR}$ time-step predicates and the Test B thick-diffusion family in Paye, Anistratov,
Morel, and Warsa (`arXiv:2305.08983v1`).

## Main declarations

* `Papers.arxiv_2305_08983.IsTwoLevelSMSweepStep`,
  `Papers.arxiv_2305_08983.isTwoLevelSMSweepStep_of_isLDBEStep`: coupled high-order fixed-source
  transport sweep and low-order LOSM update forming one two-level SM iteration step, and exact
  fixed-point consistency of any reference `IsLDBEStep` solution.
* `Papers.arxiv_2305_08983.exists_nondegenerate_isBetaPhiBarStep_and_isBetaLRStep`,
  `Papers.arxiv_2305_08983.exists_coupled_nonzero_beta_step`: unconditional non-vacuity witnesses
  for `IsBetaPhiBarStep` and `IsBetaLRStep` with strictly positive scalar and corner moments, and a
  2-cell `doubleS4Quadrature` steady-state pure-absorber witness simultaneously solving
  `IsLDBEStep`, `IsBetaPhiBarStep`, and `IsBetaLRStep` with strictly positive scalar and corner
  moments, nonzero scalar first spatial moment $\hat{\phi}_0 \ne 0$, and genuinely nonzero
  `betaPhiBarFSM` and `betaLRFSM` reconstructions.
* `Papers.arxiv_2305_08983.exists_nonzero_testB_diffusive_family`,
  `Papers.arxiv_2305_08983.exists_nonzero_testB_diffusive_step`: non-vacuity of the canonical
  Test B thick-diffusion family across all admissible scales $\varepsilon$ (and in particular at
  $\varepsilon = 10^{-2}$).

## Source correspondence

* Section 3, Algorithm 1 `\label{SM-algorithm}` (lines 343–347): `IsTwoLevelSMSweepStep`,
  `isTwoLevelSMSweepStep_of_isLDBEStep`.
* Section 4.3, Eqs. (26)–(29) (lines 482–521):
  `exists_nondegenerate_isBetaPhiBarStep_and_isBetaLRStep`,
  `exists_coupled_nonzero_beta_step`.
* Section 5.2, Test B and thick-diffusion limit (lines 596–635):
  `exists_nonzero_testB_diffusive_family`, `exists_nonzero_testB_diffusive_step`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2305_08983

/-! ### Two-level SM iteration step and fixed-point consistency -/

/-- One coupled two-level Second-Moment (SM) iteration step: given low-order iterate moments
`(phiBarCurr, phiHatCurr)` and reconstructed/previous FSM `psiHatStar`, the high-order half-step
`(psiBarHalf, psiHatHalf, psiEdgeHalf)` solves `IsFixedSourceSweep` and supplies the discrete
second-moment closure factors `(FBarHalf, FEdgeHalf)` to `IsDiscreteLOSMStep` for the next
low-order iterate `(phiBarNext, phiHatNext, JBarNext, JHatNext, phiEdgeNext, JEdgeNext)`. -/
def IsTwoLevelSMSweepStep {I M : ℕ} (mesh : SlabMesh I) (quad : AngularQuadrature M)
    (coeff : CellStepCoeff I M) (phiBarPrev phiHatPrev JBarPrev JHatPrev : Fin I → ℝ)
    (psiBarPrev psiHatStar : Fin M → Fin I → ℝ) (phiBarCurr phiHatCurr : Fin I → ℝ)
    (psiBarHalf psiHatHalf : Fin M → Fin I → ℝ) (psiEdgeHalf : Fin M → Fin (I + 1) → ℝ)
    (phiBarNext phiHatNext JBarNext JHatNext : Fin I → ℝ)
    (phiEdgeNext JEdgeNext : Fin (I + 1) → ℝ) : Prop :=
  let FBarHalf : Fin I → ℝ := fun i ↦ discSecondMomentFactor quad (fun m ↦ psiBarHalf m i)
  let FEdgeHalf : Fin (I + 1) → ℝ := fun k ↦ discSecondMomentFactor quad (fun m ↦ psiEdgeHalf m k)
  IsFixedSourceSweep mesh quad coeff phiBarCurr phiHatCurr psiBarPrev psiHatStar
    psiBarHalf psiHatHalf psiEdgeHalf ∧
  IsDiscreteLOSMStep mesh coeff phiBarPrev phiHatPrev JBarPrev JHatPrev FBarHalf FEdgeHalf
    phiBarNext phiHatNext JBarNext JHatNext phiEdgeNext JEdgeNext

theorem isTwoLevelSMSweepStep_def {I M : ℕ} (mesh : SlabMesh I) (quad : AngularQuadrature M)
    (coeff : CellStepCoeff I M) (phiBarPrev phiHatPrev JBarPrev JHatPrev : Fin I → ℝ)
    (psiBarPrev psiHatStar : Fin M → Fin I → ℝ) (phiBarCurr phiHatCurr : Fin I → ℝ)
    (psiBarHalf psiHatHalf : Fin M → Fin I → ℝ) (psiEdgeHalf : Fin M → Fin (I + 1) → ℝ)
    (phiBarNext phiHatNext JBarNext JHatNext : Fin I → ℝ)
    (phiEdgeNext JEdgeNext : Fin (I + 1) → ℝ) :
    IsTwoLevelSMSweepStep mesh quad coeff phiBarPrev phiHatPrev JBarPrev JHatPrev
        psiBarPrev psiHatStar phiBarCurr phiHatCurr psiBarHalf psiHatHalf psiEdgeHalf
        phiBarNext phiHatNext JBarNext JHatNext phiEdgeNext JEdgeNext =
      (IsFixedSourceSweep mesh quad coeff phiBarCurr phiHatCurr psiBarPrev psiHatStar
          psiBarHalf psiHatHalf psiEdgeHalf ∧
        IsDiscreteLOSMStep mesh coeff phiBarPrev phiHatPrev JBarPrev JHatPrev
          (fun i ↦ discSecondMomentFactor quad (fun m ↦ psiBarHalf m i))
          (fun k ↦ discSecondMomentFactor quad (fun m ↦ psiEdgeHalf m k))
          phiBarNext phiHatNext JBarNext JHatNext phiEdgeNext JEdgeNext) := rfl

@[simp, grind =] theorem isTwoLevelSMSweepStep_iff {I M : ℕ} (mesh : SlabMesh I)
    (quad : AngularQuadrature M) (coeff : CellStepCoeff I M)
    (phiBarPrev phiHatPrev JBarPrev JHatPrev : Fin I → ℝ)
    (psiBarPrev psiHatStar : Fin M → Fin I → ℝ) (phiBarCurr phiHatCurr : Fin I → ℝ)
    (psiBarHalf psiHatHalf : Fin M → Fin I → ℝ) (psiEdgeHalf : Fin M → Fin (I + 1) → ℝ)
    (phiBarNext phiHatNext JBarNext JHatNext : Fin I → ℝ)
    (phiEdgeNext JEdgeNext : Fin (I + 1) → ℝ) :
    IsTwoLevelSMSweepStep mesh quad coeff phiBarPrev phiHatPrev JBarPrev JHatPrev
        psiBarPrev psiHatStar phiBarCurr phiHatCurr psiBarHalf psiHatHalf psiEdgeHalf
        phiBarNext phiHatNext JBarNext JHatNext phiEdgeNext JEdgeNext ↔
      IsFixedSourceSweep mesh quad coeff phiBarCurr phiHatCurr psiBarPrev psiHatStar
        psiBarHalf psiHatHalf psiEdgeHalf ∧
      IsDiscreteLOSMStep mesh coeff phiBarPrev phiHatPrev JBarPrev JHatPrev
        (fun i ↦ discSecondMomentFactor quad (fun m ↦ psiBarHalf m i))
        (fun k ↦ discSecondMomentFactor quad (fun m ↦ psiEdgeHalf m k))
        phiBarNext phiHatNext JBarNext JHatNext phiEdgeNext JEdgeNext := Iff.rfl

/-- Any reference `IsLDBEStep` solution `(psiBar, psiHat, psiEdge)` is an exact fixed point of
`IsTwoLevelSMSweepStep` when `psiHatStar = psiHatPrev` and the low-order moments are the discrete
zeroth and first angular moments of `(psiBar, psiHat, psiEdge)`. -/
theorem isTwoLevelSMSweepStep_of_isLDBEStep {I M : ℕ} {mesh : SlabMesh I}
    {quad : AngularQuadrature M} {coeff : CellStepCoeff I M}
    {psiBarPrev psiHatPrev psiBar psiHat : Fin M → Fin I → ℝ}
    {psiEdge : Fin M → Fin (I + 1) → ℝ}
    (h : IsLDBEStep mesh quad coeff psiBarPrev psiHatPrev psiBar psiHat psiEdge) :
    IsTwoLevelSMSweepStep mesh quad coeff
      (fun i ↦ discScalarMoment quad (fun m ↦ psiBarPrev m i))
      (fun i ↦ discScalarMoment quad (fun m ↦ psiHatPrev m i))
      (fun i ↦ discCurrentMoment quad (fun m ↦ psiBarPrev m i))
      (fun i ↦ discCurrentMoment quad (fun m ↦ psiHatPrev m i))
      psiBarPrev psiHatPrev
      (fun i ↦ discScalarMoment quad (fun m ↦ psiBar m i))
      (fun i ↦ discScalarMoment quad (fun m ↦ psiHat m i))
      psiBar psiHat psiEdge
      (fun i ↦ discScalarMoment quad (fun m ↦ psiBar m i))
      (fun i ↦ discScalarMoment quad (fun m ↦ psiHat m i))
      (fun i ↦ discCurrentMoment quad (fun m ↦ psiBar m i))
      (fun i ↦ discCurrentMoment quad (fun m ↦ psiHat m i))
      (fun k ↦ discScalarMoment quad (fun m ↦ psiEdge m k))
      (fun k ↦ discCurrentMoment quad (fun m ↦ psiEdge m k)) :=
  ⟨h, isDiscreteLOSMStep_of_isLDBEStep h⟩

/-! ### Non-vacuity witnesses for coupled nonlinear $\beta_{\bar{\phi}}$ and $\beta_{LR}$ steps -/

/-- Non-degenerate pure-absorber decay witness on any slab mesh and angular quadrature: starting
from `psiBarPrev = 1, phiBarPrev = 2, phiHatPrev = 0`, the nonzero state `(1/2, 0, 1/2)` satisfies
both `IsBetaPhiBarStep` and `IsBetaLRStep` with nonzero cell-average and corner scalar fluxes. -/
theorem exists_nondegenerate_isBetaPhiBarStep_and_isBetaLRStep {I M : ℕ}
    (mesh : SlabMesh I) (quad : AngularQuadrature M) :
    let coeff : CellStepCoeff I M := {
      speed := 1, dt := 1, sigmaT := fun _ ↦ 1, sigmaS := 0
      sourceBar := 0, sourceHat := 0, inflowLeft := fun _ ↦ 1 / 2, inflowRight := fun _ ↦ 1 / 2
      speed_pos := zero_lt_one, dt_pos := zero_lt_one
      sigmaS_nonneg := fun _ ↦ le_rfl, sigmaS_le_sigmaT := fun _ ↦ zero_le_one }
    let psiBarPrev : Fin M → Fin I → ℝ := fun _ _ ↦ 1
    let phiBarPrev : Fin I → ℝ := fun _ ↦ 2
    let phiHatPrev : Fin I → ℝ := 0
    let psiBar : Fin M → Fin I → ℝ := fun _ _ ↦ 1 / 2
    let psiHat : Fin M → Fin I → ℝ := 0
    let psiEdge : Fin M → Fin (I + 1) → ℝ := fun _ _ ↦ 1 / 2
    IsBetaPhiBarStep mesh quad coeff phiBarPrev psiBarPrev psiBar psiHat psiEdge ∧
      IsBetaLRStep mesh quad coeff phiBarPrev phiHatPrev psiBarPrev psiBar psiHat psiEdge ∧
      discScalarMoment quad (fun _ ↦ (1 / 2 : ℝ)) = 1 ∧
      (1 : ℝ) ≠ 0 ∧
      (∀ i : Fin I,
        discScalarMoment quad (fun m ↦ cornerLeft (psiBar m i) (psiHat m i)) = 1 ∧
        discScalarMoment quad (fun m ↦ cornerRight (psiBar m i) (psiHat m i)) = 1 ∧
        discScalarMoment quad (fun m ↦ cornerLeft (psiBar m i) (psiHat m i)) ≠ 0 ∧
        discScalarMoment quad (fun m ↦ cornerRight (psiBar m i) (psiHat m i)) ≠ 0) := by
  intro coeff psiBarPrev phiBarPrev phiHatPrev psiBar psiHat psiEdge
  have hmom_half : discScalarMoment quad (fun _ ↦ (1 / 2 : ℝ)) = 1 := by
    rw [discScalarMoment_apply, ← Finset.sum_mul, quad.sum_weight]; norm_num
  have hsweep : IsFixedSourceSweep mesh quad coeff
      (fun i ↦ discScalarMoment quad (fun m ↦ psiBar m i))
      (fun i ↦ discScalarMoment quad (fun m ↦ psiHat m i))
      psiBarPrev 0 psiBar psiHat psiEdge := by
    refine ⟨fun m i ↦ ?_, fun m i ↦ ?_, fun _ _ ↦ ⟨fun _ ↦ by rw [cornerLeft_apply]; norm_num,
      fun _ ↦ by rw [cornerRight_apply]; norm_num⟩, fun _ ↦ ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩⟩
    · dsimp only [coeff, psiBarPrev, psiBar, psiEdge, Pi.zero_apply]; ring
    · dsimp only [coeff, psiBar, psiHat, psiEdge, Pi.zero_apply]; ring
  have hbetaPhi :
      betaPhiBarFSM phiBarPrev (fun i ↦ discScalarMoment quad (fun m ↦ psiBar m i)) psiHat = 0 := by
    ext m i; simp [betaPhiBarFSM_apply, psiHat]
  have hbetaLR :
      betaLRFSM (fun i ↦ cornerLeft (phiBarPrev i) (phiHatPrev i))
        (fun i ↦ discScalarMoment quad (fun m ↦ cornerLeft (psiBar m i) (psiHat m i)))
        (fun i ↦ cornerRight (phiBarPrev i) (phiHatPrev i))
        (fun i ↦ discScalarMoment quad (fun m ↦ cornerRight (psiBar m i) (psiHat m i)))
        psiBar psiHat = 0 := by
    ext m i
    simp [betaLRFSM_apply, betaRightFactor_apply, betaLeftFactor_apply, cornerRight_apply,
      cornerLeft_apply, phiBarPrev, phiHatPrev, psiBar, psiHat]
  refine ⟨?_, ?_, hmom_half, one_ne_zero, fun i ↦ ?_⟩
  · rw [isBetaPhiBarStep_iff, isModifiedLDBEStep_iff, hbetaPhi]; exact hsweep
  · rw [isBetaLRStep_iff, isModifiedLDBEStep_iff, hbetaLR]; exact hsweep
  · have hL : discScalarMoment quad (fun m ↦ cornerLeft (psiBar m i) (psiHat m i)) = 1 := by
      simpa [psiBar, psiHat, cornerLeft_apply] using hmom_half
    have hR : discScalarMoment quad (fun m ↦ cornerRight (psiBar m i) (psiHat m i)) = 1 := by
      simpa [psiBar, psiHat, cornerRight_apply] using hmom_half
    exact ⟨hL, hR, by rw [hL]; exact one_ne_zero, by rw [hR]; exact one_ne_zero⟩

/-- Coupled 2-cell steady-state pure-absorber witness on `doubleS4Quadrature`: simultaneously
solves `IsLDBEStep`, `IsBetaPhiBarStep`, and `IsBetaLRStep` with strictly positive cell-average and
corner scalar moments on both cells, nonzero scalar first spatial moment `phiHat 0 ≠ 0`, and
genuinely nonzero `psiHat m 0`, `betaPhiBarFSM`, and `betaLRFSM` values. -/
theorem exists_coupled_nonzero_beta_step :
    let mesh := uniformSlabMesh 2 (by omega) 2 (by norm_num)
    let coeff : CellStepCoeff 2 8 := {
      speed := 1, dt := 1, sigmaT := fun _ ↦ 1, sigmaS := 0
      sourceBar := fun _ ↦ 2, sourceHat := 0
      inflowLeft := fun _ ↦ 2, inflowRight := fun _ ↦ 1
      speed_pos := zero_lt_one, dt_pos := zero_lt_one
      sigmaS_nonneg := fun _ ↦ le_rfl, sigmaS_le_sigmaT := fun _ ↦ zero_le_one }
    ∃ (psiBar psiHat : Fin 8 → Fin 2 → ℝ) (psiEdge : Fin 8 → Fin 3 → ℝ),
      let phiBar : Fin 2 → ℝ := fun i ↦ discScalarMoment doubleS4Quadrature (fun m ↦ psiBar m i)
      let phiHat : Fin 2 → ℝ := fun i ↦ discScalarMoment doubleS4Quadrature (fun m ↦ psiHat m i)
      let phiL : Fin 2 → ℝ := fun i ↦
        discScalarMoment doubleS4Quadrature (fun m ↦ cornerLeft (psiBar m i) (psiHat m i))
      let phiR : Fin 2 → ℝ := fun i ↦
        discScalarMoment doubleS4Quadrature (fun m ↦ cornerRight (psiBar m i) (psiHat m i))
      IsLDBEStep mesh doubleS4Quadrature coeff psiBar psiHat psiBar psiHat psiEdge ∧
      IsBetaPhiBarStep mesh doubleS4Quadrature coeff phiBar psiBar psiBar psiHat psiEdge ∧
      IsBetaLRStep mesh doubleS4Quadrature coeff phiBar phiHat psiBar psiBar psiHat psiEdge ∧
      (∀ i : Fin 2, 0 < phiBar i ∧ 0 < phiL i ∧ 0 < phiR i) ∧
      phiHat 0 ≠ 0 ∧
      ∃ m : Fin 8, psiHat m 0 ≠ 0 ∧
        betaPhiBarFSM phiBar phiBar psiHat m 0 ≠ 0 ∧
        betaLRFSM phiL phiL phiR phiR psiBar psiHat m 0 ≠ 0 := by
  intro mesh coeff
  let d : ℝ → ℝ := fun μ ↦ 1 + 4 * μ + 6 * μ ^ 2
  let r : ℝ → ℝ := fun μ ↦ (6 * μ ^ 2 - 2 * μ) / d μ
  let a : ℝ → ℝ := fun μ ↦ (μ + 6 * μ ^ 2) / d μ
  let b : ℝ → ℝ := fun μ ↦ (-3 * μ) / d μ
  let psiBar : Fin 8 → Fin 2 → ℝ := fun m i ↦
    let μ := doubleS4Quadrature.ordinate m
    if 0 < μ then if i = 0 then 1 + a μ else 1 + r μ * a μ else 1
  let psiHat : Fin 8 → Fin 2 → ℝ := fun m i ↦
    let μ := doubleS4Quadrature.ordinate m
    if 0 < μ then if i = 0 then b μ else r μ * b μ else 0
  let psiEdge : Fin 8 → Fin 3 → ℝ :=
    upwindEdgeFlux doubleS4Quadrature coeff.inflowLeft coeff.inflowRight psiBar psiHat
  let phiBar : Fin 2 → ℝ := fun i ↦ discScalarMoment doubleS4Quadrature (fun m ↦ psiBar m i)
  let phiHat : Fin 2 → ℝ := fun i ↦ discScalarMoment doubleS4Quadrature (fun m ↦ psiHat m i)
  let phiL : Fin 2 → ℝ := fun i ↦
    discScalarMoment doubleS4Quadrature (fun m ↦ cornerLeft (psiBar m i) (psiHat m i))
  let phiR : Fin 2 → ℝ := fun i ↦
    discScalarMoment doubleS4Quadrature (fun m ↦ cornerRight (psiBar m i) (psiHat m i))
  have hd_pos : ∀ {μ : ℝ}, 0 < μ → 0 < d μ := fun {μ} hμ ↦ by dsimp only [d]; positivity
  have hw : ∀ i : Fin 2, mesh.cellWidth i = 1 := fun i ↦ by
    rw [uniformSlabMesh_cellWidth]; norm_num
  have hfin2 : ∀ i : Fin 2, i = 0 ∨ i = 1 := fun i ↦ by fin_cases i <;> simp
  have h1ne0 : (1 : Fin 2) ≠ 0 := by decide
  have hldbe : IsLDBEStep mesh doubleS4Quadrature coeff psiBar psiHat psiBar psiHat psiEdge := by
    refine ⟨fun m i ↦ ?_, fun m i ↦ ?_, fun m i ↦ ?_, fun m ↦ ?_⟩
    · rw [hw i]
      set μ := doubleS4Quadrature.ordinate m
      rcases lt_trichotomy μ 0 with hneg | hzero | hpos
      · have hnot : ¬ (0 < μ) := not_lt.mpr hneg.le
        have hbar : psiBar m i = 1 := by simp only [psiBar, μ, hnot, ↓reduceIte]
        have heL : psiEdge m i.castSucc = 1 := by
          dsimp only [psiEdge]
          rw [upwindEdgeFlux_castSucc_of_neg _ _ _ _ _ hneg i, cornerLeft_apply]
          simp only [psiBar, psiHat, μ, hnot, ↓reduceIte, sub_zero]
        have heR : psiEdge m i.succ = 1 := by
          rcases hfin2 i with rfl | rfl
          · change upwindEdgeFlux doubleS4Quadrature coeff.inflowLeft coeff.inflowRight
              psiBar psiHat m (1 : Fin 2).castSucc = 1
            rw [upwindEdgeFlux_castSucc_of_neg _ _ _ _ _ hneg 1, cornerLeft_apply]
            simp only [psiBar, psiHat, μ, hnot, ↓reduceIte, sub_zero]
          · change upwindEdgeFlux doubleS4Quadrature coeff.inflowLeft coeff.inflowRight
              psiBar psiHat m (Fin.last 2) = 1
            rw [upwindEdgeFlux_last_of_neg _ _ _ _ _ hneg]
        rw [hbar, heL, heR]; dsimp only [coeff, Pi.zero_apply]; ring
      · exact absurd hzero (doubleS4Quadrature.ordinate_ne_zero m)
      · have hd : d μ ≠ 0 := (hd_pos hpos).ne'
        have hab : a μ + b μ = r μ := by dsimp only [a, b, r]; field_simp [hd]; ring
        rcases hfin2 i with rfl | rfl
        · have he0 : psiEdge m (0 : Fin 2).castSucc = 2 :=
            upwindEdgeFlux_zero_of_pos _ _ _ _ _ hpos
          have he1 : psiEdge m (0 : Fin 2).succ = 1 + r μ := by
            dsimp only [psiEdge]
            rw [upwindEdgeFlux_succ_of_pos _ _ _ _ _ hpos 0, cornerRight_apply]
            simp only [psiBar, psiHat, μ, hpos, ↓reduceIte]; linarith
          have hbar0 : psiBar m 0 = 1 + a μ := by simp only [psiBar, μ, hpos, ↓reduceIte]
          rw [he0, he1, hbar0]; dsimp only [coeff, Pi.zero_apply, r, a, d] at hd ⊢
          field_simp [hd]; ring
        · have he1 : psiEdge m (1 : Fin 2).castSucc = 1 + r μ := by
            change upwindEdgeFlux doubleS4Quadrature coeff.inflowLeft coeff.inflowRight
              psiBar psiHat m (0 : Fin 2).succ = 1 + r μ
            rw [upwindEdgeFlux_succ_of_pos _ _ _ _ _ hpos 0, cornerRight_apply]
            simp only [psiBar, psiHat, μ, hpos, ↓reduceIte]; linarith
          have he2 : psiEdge m (1 : Fin 2).succ = 1 + r μ * r μ := by
            dsimp only [psiEdge]
            rw [upwindEdgeFlux_succ_of_pos _ _ _ _ _ hpos 1, cornerRight_apply]
            simp only [psiBar, psiHat, μ, hpos, h1ne0, ↓reduceIte]
            calc 1 + r μ * a μ + r μ * b μ = 1 + r μ * (a μ + b μ) := by ring
              _ = 1 + r μ * r μ := by rw [hab]
          have hbar1 : psiBar m 1 = 1 + r μ * a μ := by
            simp only [psiBar, μ, hpos, h1ne0, ↓reduceIte]
          rw [he1, he2, hbar1]; dsimp only [coeff, Pi.zero_apply, r, a, d] at hd ⊢
          field_simp [hd]; ring
    · rw [hw i]
      set μ := doubleS4Quadrature.ordinate m
      rcases lt_trichotomy μ 0 with hneg | hzero | hpos
      · have hnot : ¬ (0 < μ) := not_lt.mpr hneg.le
        have hbar : psiBar m i = 1 := by simp only [psiBar, μ, hnot, ↓reduceIte]
        have hhat : psiHat m i = 0 := by simp only [psiHat, μ, hnot, ↓reduceIte]
        have heL : psiEdge m i.castSucc = 1 := by
          dsimp only [psiEdge]
          rw [upwindEdgeFlux_castSucc_of_neg _ _ _ _ _ hneg i, cornerLeft_apply]
          simp only [psiBar, psiHat, μ, hnot, ↓reduceIte, sub_zero]
        have heR : psiEdge m i.succ = 1 := by
          rcases hfin2 i with rfl | rfl
          · change upwindEdgeFlux doubleS4Quadrature coeff.inflowLeft coeff.inflowRight
              psiBar psiHat m (1 : Fin 2).castSucc = 1
            rw [upwindEdgeFlux_castSucc_of_neg _ _ _ _ _ hneg 1, cornerLeft_apply]
            simp only [psiBar, psiHat, μ, hnot, ↓reduceIte, sub_zero]
          · change upwindEdgeFlux doubleS4Quadrature coeff.inflowLeft coeff.inflowRight
              psiBar psiHat m (Fin.last 2) = 1
            rw [upwindEdgeFlux_last_of_neg _ _ _ _ _ hneg]
        rw [hbar, hhat, heL, heR]; dsimp only [coeff, Pi.zero_apply]; ring
      · exact absurd hzero (doubleS4Quadrature.ordinate_ne_zero m)
      · have hd : d μ ≠ 0 := (hd_pos hpos).ne'
        have hab : a μ + b μ = r μ := by dsimp only [a, b, r]; field_simp [hd]; ring
        rcases hfin2 i with rfl | rfl
        · have he0 : psiEdge m (0 : Fin 2).castSucc = 2 :=
            upwindEdgeFlux_zero_of_pos _ _ _ _ _ hpos
          have he1 : psiEdge m (0 : Fin 2).succ = 1 + r μ := by
            dsimp only [psiEdge]
            rw [upwindEdgeFlux_succ_of_pos _ _ _ _ _ hpos 0, cornerRight_apply]
            simp only [psiBar, psiHat, μ, hpos, ↓reduceIte]; linarith
          have hbar0 : psiBar m 0 = 1 + a μ := by simp only [psiBar, μ, hpos, ↓reduceIte]
          have hhat0 : psiHat m 0 = b μ := by simp only [psiHat, μ, hpos, ↓reduceIte]
          rw [he0, he1, hbar0, hhat0]; dsimp only [coeff, Pi.zero_apply, r, a, b, d] at hd ⊢
          field_simp [hd]; ring
        · have he1 : psiEdge m (1 : Fin 2).castSucc = 1 + r μ := by
            change upwindEdgeFlux doubleS4Quadrature coeff.inflowLeft coeff.inflowRight
              psiBar psiHat m (0 : Fin 2).succ = 1 + r μ
            rw [upwindEdgeFlux_succ_of_pos _ _ _ _ _ hpos 0, cornerRight_apply]
            simp only [psiBar, psiHat, μ, hpos, ↓reduceIte]; linarith
          have he2 : psiEdge m (1 : Fin 2).succ = 1 + r μ * r μ := by
            dsimp only [psiEdge]
            rw [upwindEdgeFlux_succ_of_pos _ _ _ _ _ hpos 1, cornerRight_apply]
            simp only [psiBar, psiHat, μ, hpos, h1ne0, ↓reduceIte]
            calc 1 + r μ * a μ + r μ * b μ = 1 + r μ * (a μ + b μ) := by ring
              _ = 1 + r μ * r μ := by rw [hab]
          have hbar1 : psiBar m 1 = 1 + r μ * a μ := by
            simp only [psiBar, μ, hpos, h1ne0, ↓reduceIte]
          have hhat1 : psiHat m 1 = r μ * b μ := by
            simp only [psiHat, μ, hpos, h1ne0, ↓reduceIte]
          rw [he1, he2, hbar1, hhat1]; dsimp only [coeff, Pi.zero_apply, r, a, b, d] at hd ⊢
          field_simp [hd]; ring
    · exact ⟨fun hneg ↦ upwindEdgeFlux_castSucc_of_neg _ _ _ _ _ hneg i,
        fun hpos ↦ upwindEdgeFlux_succ_of_pos _ _ _ _ _ hpos i⟩
    · exact ⟨fun hpos ↦ upwindEdgeFlux_zero_of_pos _ _ _ _ _ hpos,
        fun hneg ↦ upwindEdgeFlux_last_of_neg _ _ _ _ _ hneg⟩
  have hpoint_pos : ∀ m : Fin 8, ∀ i : Fin 2,
      0 < psiBar m i ∧ 0 < cornerLeft (psiBar m i) (psiHat m i) ∧
        0 < cornerRight (psiBar m i) (psiHat m i) := by
    intro m i
    set μ := doubleS4Quadrature.ordinate m
    by_cases hpos : 0 < μ
    · have hd0 : 0 < d μ := hd_pos hpos
      have hr_abs : |r μ| < 1 := by
        rw [abs_lt, div_lt_one hd0, lt_div_iff₀ hd0]; dsimp only [d]; constructor <;> nlinarith
      have ha_pos : 0 < a μ := div_pos (by positivity) hd0
      have ha_lt : a μ < 1 := by rw [div_lt_one hd0]; dsimp only [d]; linarith
      have hab_pos : 0 < a μ - b μ := by
        have : a μ - b μ = (4 * μ + 6 * μ ^ 2) / d μ := by
          dsimp only [a, b]; field_simp [hd0.ne']; ring
        rw [this]; positivity
      have hab_lt : a μ - b μ < 1 := by
        have : a μ - b μ = (4 * μ + 6 * μ ^ 2) / d μ := by
          dsimp only [a, b]; field_simp [hd0.ne']; ring
        rw [this, div_lt_one hd0]; dsimp only [d]; linarith
      have hab_sum : a μ + b μ = r μ := by dsimp only [a, b, r]; field_simp [hd0.ne']; ring
      rcases hfin2 i with rfl | rfl
      · simp only [psiBar, psiHat, μ, hpos, ↓reduceIte, cornerLeft_apply, cornerRight_apply]
        refine ⟨by linarith, by linarith, ?_⟩
        have hr_gt : -1 < r μ := (abs_lt.mp hr_abs).1
        linarith
      · simp only [psiBar, psiHat, μ, hpos, h1ne0, ↓reduceIte, cornerLeft_apply, cornerRight_apply]
        have hra : |r μ * a μ| < 1 := by
          rw [abs_mul, abs_of_pos ha_pos]; nlinarith [abs_nonneg (r μ)]
        have hrab : |r μ * (a μ - b μ)| < 1 := by
          rw [abs_mul, abs_of_pos hab_pos]; nlinarith [abs_nonneg (r μ)]
        refine ⟨by linarith [(abs_lt.mp hra).1], by linarith [(abs_lt.mp hrab).1], ?_⟩
        have hsq : 1 + r μ * a μ + r μ * b μ = 1 + (r μ) ^ 2 := by
          calc 1 + r μ * a μ + r μ * b μ = 1 + r μ * (a μ + b μ) := by ring
            _ = 1 + (r μ) ^ 2 := by rw [hab_sum]; ring
        rw [hsq]; positivity
    · simp only [psiBar, psiHat, μ, hpos, ↓reduceIte, cornerLeft_apply, cornerRight_apply,
        sub_zero, add_zero]
      exact ⟨zero_lt_one, zero_lt_one, zero_lt_one⟩
  have hmom_pos : ∀ f : Fin 8 → ℝ, (∀ m, 0 < f m) → 0 < discScalarMoment doubleS4Quadrature f := by
    intro f hf
    rw [discScalarMoment_apply]
    exact Finset.sum_pos (fun m _ ↦ mul_pos (doubleS4Quadrature.weight_pos m) (hf m))
      Finset.univ_nonempty
  have hphi_pos : ∀ i : Fin 2, 0 < phiBar i ∧ 0 < phiL i ∧ 0 < phiR i := fun i ↦
    ⟨hmom_pos _ fun m ↦ (hpoint_pos m i).1, hmom_pos _ fun m ↦ (hpoint_pos m i).2.1,
      hmom_pos _ fun m ↦ (hpoint_pos m i).2.2⟩
  have hbetaPhi_eq : betaPhiBarFSM phiBar phiBar psiHat = psiHat := by
    ext m i; exact betaPhiBarFSM_steady psiHat m rfl (hphi_pos i).1.ne'
  have hphiL_eq : ∀ i : Fin 2, cornerLeft (phiBar i) (phiHat i) = phiL i := fun i ↦ by
    simp only [phiBar, phiHat, phiL, cornerLeft_apply, discScalarMoment_apply, mul_sub,
      Finset.sum_sub_distrib]
  have hphiR_eq : ∀ i : Fin 2, cornerRight (phiBar i) (phiHat i) = phiR i := fun i ↦ by
    simp only [phiBar, phiHat, phiR, cornerRight_apply, discScalarMoment_apply, mul_add,
      Finset.sum_add_distrib]
  have hbetaLR_eq : betaLRFSM (fun i ↦ cornerLeft (phiBar i) (phiHat i)) phiL
      (fun i ↦ cornerRight (phiBar i) (phiHat i)) phiR psiBar psiHat = psiHat := by
    ext m i
    exact betaLRFSM_steady psiBar psiHat m (hphiL_eq i) (hphi_pos i).2.1.ne'
      (hphiR_eq i) (hphi_pos i).2.2.ne'
  have hbetaLR_self : betaLRFSM phiL phiL phiR phiR psiBar psiHat = psiHat := by
    ext m i
    exact betaLRFSM_steady psiBar psiHat m rfl (hphi_pos i).2.1.ne' rfl (hphi_pos i).2.2.ne'
  let m₀ : Fin 8 := ⟨4, by omega⟩
  have hm₀ : 0 < doubleS4Quadrature.ordinate m₀ := doubleS4Quadrature_ordinate_four_pos
  have hhat_m₀_neg : psiHat m₀ 0 < 0 := by
    simp only [psiHat, hm₀, ↓reduceIte, b]
    exact div_neg_of_neg_of_pos (by linarith) (hd_pos hm₀)
  have hphiHat0_neg : phiHat 0 < 0 := by
    rw [show phiHat 0 = ∑ m : Fin 8, doubleS4Quadrature.weight m * psiHat m 0 from rfl]
    calc ∑ m : Fin 8, doubleS4Quadrature.weight m * psiHat m 0
        < ∑ _m : Fin 8, (0 : ℝ) := by
          refine Finset.sum_lt_sum (fun m _ ↦ ?_) ⟨m₀, Finset.mem_univ m₀, ?_⟩
          · by_cases hpos : 0 < doubleS4Quadrature.ordinate m
            · have hneg : psiHat m 0 < 0 := by
                simp only [psiHat, hpos, ↓reduceIte, b]
                exact div_neg_of_neg_of_pos (by linarith) (hd_pos hpos)
              exact (mul_neg_of_pos_of_neg (doubleS4Quadrature.weight_pos m) hneg).le
            · simp only [psiHat, hpos, ↓reduceIte, mul_zero, le_rfl]
          · exact mul_neg_of_pos_of_neg (doubleS4Quadrature.weight_pos m₀) hhat_m₀_neg
      _ = 0 := Finset.sum_const_zero
  refine ⟨psiBar, psiHat, psiEdge, hldbe, ?_, ?_, hphi_pos, hphiHat0_neg.ne,
    ⟨m₀, hhat_m₀_neg.ne, ?_, ?_⟩⟩
  · rw [isBetaPhiBarStep_iff]
    change IsModifiedLDBEStep _ _ _ _ (betaPhiBarFSM phiBar phiBar psiHat) _ _ _
    rw [hbetaPhi_eq]; exact hldbe
  · rw [isBetaLRStep_iff]
    change IsModifiedLDBEStep _ _ _ _
      (betaLRFSM (fun i ↦ cornerLeft (phiBar i) (phiHat i)) phiL
        (fun i ↦ cornerRight (phiBar i) (phiHat i)) phiR psiBar psiHat) _ _ _
    rw [hbetaLR_eq]; exact hldbe
  · rw [congrFun (congrFun hbetaPhi_eq m₀) 0]; exact hhat_m₀_neg.ne
  · rw [congrFun (congrFun hbetaLR_self m₀) 0]; exact hhat_m₀_neg.ne

/-! ### Non-vacuity witnesses for Test B and the thick-diffusion asymptotic limit -/

/-- Non-vacuity of the canonical Test B thick-diffusion family across all admissible scales
$\varepsilon$: `diffusiveRefSol testBMesh doubleS4Quadrature testBDiffusiveBase 0 0 ε` satisfies
`IsModifiedLDBEStep` with uniformly bounded zero-slope FSM matching the zero previous scalar moment,
while remaining strictly nonzero (`(sol ε).1 ≠ 0`) for every admissible $\varepsilon$. -/
theorem exists_nonzero_testB_diffusive_family :
    let sol := fun ε ↦ diffusiveRefSol testBMesh doubleS4Quadrature testBDiffusiveBase 0 0 ε
    let psiHatStar : ℝ → Fin 8 → Fin 25 → ℝ := 0
    (∀ ε, IsAdmissibleDiffusiveScale testBDiffusiveBase ε → (sol ε).1 ≠ 0) ∧
      IsUniformlyBoundedFSM psiHatStar ∧
      (∀ ε (hε : IsAdmissibleDiffusiveScale testBDiffusiveBase ε),
        IsModifiedLDBEStep testBMesh doubleS4Quadrature
          (diffusiveStepCoeff 8 testBDiffusiveBase hε)
          0 (psiHatStar ε) (sol ε).1 (sol ε).2.1 (sol ε).2.2) ∧
      (∀ ε, IsAdmissibleDiffusiveScale testBDiffusiveBase ε →
        ∀ i : Fin 25, discScalarMoment doubleS4Quadrature (fun m ↦ psiHatStar ε m i) =
          discScalarMoment doubleS4Quadrature (fun m ↦ (0 : Fin 8 → Fin 25 → ℝ) m i)) := by
  intro sol psiHatStar
  have hstep : ∀ ε (hε : IsAdmissibleDiffusiveScale testBDiffusiveBase ε),
      IsModifiedLDBEStep testBMesh doubleS4Quadrature
        (diffusiveStepCoeff 8 testBDiffusiveBase hε)
        0 (psiHatStar ε) (sol ε).1 (sol ε).2.1 (sol ε).2.2 := fun ε hε ↦ by
    have hsol_eq : sol ε = modifiedLDBESolve testBMesh doubleS4Quadrature
        (diffusiveStepCoeff 8 testBDiffusiveBase hε) 0 0 :=
      diffusiveRefSol_eq_of_admissible testBMesh doubleS4Quadrature testBDiffusiveBase 0 0 hε
    simpa only [psiHatStar, Pi.zero_apply, hsol_eq] using
      modifiedLDBESolve_spec testBMesh doubleS4Quadrature
        (diffusiveStepCoeff 8 testBDiffusiveBase hε) 0 0
  refine ⟨fun ε hε hbar0 ↦ ?_, isUniformlyBoundedFSM_zeroSlope, hstep, fun _ _ _ ↦ rfl⟩
  have hs := hstep ε hε
  have hε0 : 0 < ε := hε.1
  let i₀ : Fin 25 := 0
  have hw0 : testBMesh.cellWidth i₀ = 1 / 5 := testBMesh_cellWidth i₀
  let α : ℝ := (1 / 5 : ℝ) / ((3 / 10 / ε) * (1 / 50)) + (1 / ε) * (1 / 5)
  have hα_pos : 0 < α := by dsimp only [α]; positivity
  have hrel : ∀ m : Fin 8, 0 < doubleS4Quadrature.ordinate m →
      doubleS4Quadrature.ordinate m * (sol ε).2.1 m i₀ = ε / 10 ∧
      (α + 3 * doubleS4Quadrature.ordinate m) * (sol ε).2.1 m i₀ =
        ((1 / 5 : ℝ) / 2) * ((1 / ε - ε * 1) *
          discScalarMoment doubleS4Quadrature (fun m' ↦ (sol ε).2.1 m' i₀)) := by
    intro m hm
    have he0 : (sol ε).2.2 m i₀.castSucc = 0 := by
      have hbc := (hs.2.2.2 m).1 hm; rw [diffusiveStepCoeff_def] at hbc; exact hbc
    have he1 : (sol ε).2.2 m i₀.succ = (sol ε).2.1 m i₀ := by
      have hcr := (hs.2.2.1 m i₀).2 hm
      rw [cornerRight_apply, hbar0] at hcr; simpa using hcr
    have hc0 := hs.1 m i₀; have hc1 := hs.2.1 m i₀
    rw [hw0, he0, he1, hbar0, diffusiveStepCoeff_def] at hc0 hc1
    change ((1 / 5 : ℝ) / ((3 / 10 / ε) * (1 / 50))) * (0 - 0) +
      doubleS4Quadrature.ordinate m * ((sol ε).2.1 m i₀ - 0) + (1 / ε) * (1 / 5) * 0 =
      ((1 / 5 : ℝ) / 2) * ((1 / ε - ε * 1) *
        discScalarMoment doubleS4Quadrature (fun _ ↦ (0 : ℝ)) + ε * 1) at hc0
    change ((1 / 5 : ℝ) / ((3 / 10 / ε) * (1 / 50))) * ((sol ε).2.1 m i₀ - 0) +
      3 * doubleS4Quadrature.ordinate m * ((sol ε).2.1 m i₀ + 0 - 2 * 0) +
      (1 / ε) * (1 / 5) * (sol ε).2.1 m i₀ =
      ((1 / 5 : ℝ) / 2) * ((1 / ε - ε * 1) *
        discScalarMoment doubleS4Quadrature (fun m' ↦ (sol ε).2.1 m' i₀) + ε * 0) at hc1
    simp only [discScalarMoment_apply, mul_zero, Finset.sum_const_zero] at hc0
    refine ⟨by linarith, ?_⟩
    dsimp only [α]; linarith
  have hmono : StrictMono doubleS4Quadrature.ordinate := by
    rw [doubleS4Quadrature_def]; exact strictMono_ordinate_doubleGaussLegendre 3 (by omega)
  let m₄ : Fin 8 := ⟨4, by omega⟩
  let m₅ : Fin 8 := ⟨5, by omega⟩
  have hm₄ : 0 < doubleS4Quadrature.ordinate m₄ := doubleS4Quadrature_ordinate_four_pos
  have hlt₄₅ : doubleS4Quadrature.ordinate m₄ < doubleS4Quadrature.ordinate m₅ :=
    hmono (by decide : m₄ < m₅)
  have hm₅ : 0 < doubleS4Quadrature.ordinate m₅ := lt_trans hm₄ hlt₄₅
  obtain ⟨h4a, h4b⟩ := hrel m₄ hm₄
  obtain ⟨h5a, h5b⟩ := hrel m₅ hm₅
  set μ₄ := doubleS4Quadrature.ordinate m₄
  set μ₅ := doubleS4Quadrature.ordinate m₅
  set u₄ := (sol ε).2.1 m₄ i₀
  set u₅ := (sol ε).2.1 m₅ i₀
  have heq : α * u₄ = α * u₅ := by linarith
  have hu_eq : u₄ = u₅ := mul_left_cancel₀ hα_pos.ne' heq
  have hu₅_ne : u₅ ≠ 0 := by intro hu0; rw [hu0, mul_zero] at h5a; linarith
  have hμ_eq : μ₄ * u₅ = μ₅ * u₅ := by rw [← hu_eq, h4a, ← h5a, hu_eq]
  have hμ₄₅ : μ₄ = μ₅ := mul_right_cancel₀ hu₅_ne hμ_eq
  linarith

/-- Non-vacuity of the Test B thick-diffusion benchmark at $\varepsilon = 1 / 100$:
`diffusiveRefSol testBMesh doubleS4Quadrature testBDiffusiveBase 0 0 (1 / 100)` solves
`IsLDBEStep testBMesh doubleS4Quadrature testBStepCoeff 0 0` and has nonzero cell-average angular
flux `sol.1 ≠ 0`. -/
theorem exists_nonzero_testB_diffusive_step :
    let sol := diffusiveRefSol testBMesh doubleS4Quadrature testBDiffusiveBase 0 0 (1 / 100)
    IsLDBEStep testBMesh doubleS4Quadrature testBStepCoeff 0 0 sol.1 sol.2.1 sol.2.2 ∧
      sol.1 ≠ 0 := by
  intro sol
  have hadm := testBDiffusiveBase_admissible
  obtain ⟨hne, _, hstep, _⟩ := exists_nonzero_testB_diffusive_family
  refine ⟨?_, hne (1 / 100) hadm⟩
  rw [isLDBEStep_iff, ← diffusiveStepCoeff_realizes_testB hadm]
  exact hstep (1 / 100) hadm

end Papers.arxiv_2305_08983
