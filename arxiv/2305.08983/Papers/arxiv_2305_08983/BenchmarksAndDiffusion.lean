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

public import Papers.arxiv_2305_08983.Discretization
public import Papers.arxiv_2305_08983.SlopeReconstruction

/-!
# Benchmark Instantiations (Tests A and B) and Asymptotic Thick-Diffusion Limit

Formalization under standard Lean axioms of the Section 5 numerical test problems (Tests A and B)
and the asymptotic thick-diffusion ($\varepsilon \to 0^+$) limit analysis for the reduced-memory
LD-BE methods of Paye, Anistratov, Morel, and Warsa (arXiv:2305.08983v1).

## Main declarations

* `Papers.arxiv_2305_08983.discreteChangeRate`,
  `Papers.arxiv_2305_08983.discreteChangeRate_eq_one_sub_betaPhiBarFactor`: discrete relative
  temporal change rate $\lambda = (\phi^n - \phi^{n-1}) / (\Delta t\,\phi^n)$ and its algebraic
  relation to the $\beta_{\bar{\phi}}$ factor.
* `Papers.arxiv_2305_08983.testAMesh`, `Papers.arxiv_2305_08983.testAProblem`,
  `Papers.arxiv_2305_08983.testAStepCoeff`,
  `Papers.arxiv_2305_08983.testA_joint_solvability_and_memory`: Section 5.1 Test A benchmark
  ($I = 100$, $M = 8$, $v = 30\text{ cm/ns}$, $\Delta t = 0.02\text{ ns}$) with factor-of-two state
  dimension reduction and simultaneous unique solvability across the reference and reduced-memory
  schemes.
* `Papers.arxiv_2305_08983.testBMesh`, `Papers.arxiv_2305_08983.testBProblem`,
  `Papers.arxiv_2305_08983.testBStepCoeff`,
  `Papers.arxiv_2305_08983.testB_joint_solvability_and_memory`: Section 5.2 Test B diffusive
  benchmark ($I = 25$, $M = 8$, $\sigma_t = 100\,\mathrm{cm}^{-1}$,
  $\sigma_a = 10^{-2}\,\mathrm{cm}^{-1}$) and its realization `diffusiveStepCoeff_realizes_testB`
  under `testBDiffusiveBase` at $\varepsilon = 10^{-2}$.
* `Papers.arxiv_2305_08983.DiffusiveBaseCoeff`,
  `Papers.arxiv_2305_08983.IsAdmissibleDiffusiveScale`,
  `Papers.arxiv_2305_08983.diffusiveStepCoeff`,
  `Papers.arxiv_2305_08983.IsUniformlyBoundedFSM`: thick-diffusion parameter scaling, uniform
  boundedness predicate for previous-step FSM approximations, and instantiations for all five
  reduced-memory schemes (`zeroSlopeFSM`, `p1FSM`, `srSlFSM`, `betaPhiBarFSM`, `betaLRFSM`).
* `Papers.arxiv_2305_08983.diffusive_modal_l2_bounded`,
  `Papers.arxiv_2305_08983.tendsto_diffusive_anisotropy_zero`,
  `Papers.arxiv_2305_08983.tendsto_diffusive_interior_jump_zero`,
  `Papers.arxiv_2305_08983.tendsto_diffusive_ficks_law`,
  `Papers.arxiv_2305_08983.tendsto_diffusive_sub_ref_zero`: uniform $O(1)$ modal $L^2$
  boundedness, $O(\varepsilon)$ angular isotropy and interior interface continuity, discrete Fick's
  law diffusion limit independent of $\hat{\psi}^{\star,n-1}$, and $O(\varepsilon)$ asymptotic
  coincidence with reference LD-BE for scalar-moment-consistent schemes (`p1FSM` and `betaLRFSM`).

## Source correspondence

* Section 5 (lines 523–635), discrete relative change rate (lines 547, 557, 613):
  `discreteChangeRate`, `discreteChangeRate_eq_one_sub_betaPhiBarFactor`.
* Section 5.1, Test A (lines 530–593): `testAMesh`, `testAProblem`, `testAStepCoeff`,
  `testA_joint_solvability_and_memory`.
* Section 5.2, Test B (lines 596–635): `testBMesh`, `testBProblem`, `testBStepCoeff`,
  `testB_joint_solvability_and_memory`, `testBDiffusiveBase`, `diffusiveStepCoeff_realizes_testB`.
* Section 5.2, thick-diffusion limit (line 621): `DiffusiveBaseCoeff`,
  `IsAdmissibleDiffusiveScale`, `diffusiveStepCoeff`, `IsUniformlyBoundedFSM`,
  `diffusive_modal_l2_bounded`, `tendsto_diffusive_anisotropy_zero`,
  `tendsto_diffusive_interior_jump_zero`, `tendsto_diffusive_ficks_law`,
  `tendsto_diffusive_sub_ref_zero`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2305_08983

/-! ### Discrete relative change rate and benchmark instantiations (Tests A and B) -/

/-- Discrete relative temporal change rate $\lambda_i = (\phi_i^n - \phi_i^{n-1}) /
(\Delta t\,\phi_i^n)$ on an `I`-cell slab mesh. -/
noncomputable def discreteChangeRate {I : ℕ} (dt : ℝ) (phiPrev phiCurr : Fin I → ℝ)
    (i : Fin I) : ℝ :=
  (phiCurr i - phiPrev i) / (dt * phiCurr i)

theorem discreteChangeRate_def {I : ℕ} (dt : ℝ) (phiPrev phiCurr : Fin I → ℝ) :
    discreteChangeRate dt phiPrev phiCurr =
      fun i ↦ (phiCurr i - phiPrev i) / (dt * phiCurr i) := rfl

@[simp, grind =] theorem discreteChangeRate_apply {I : ℕ} (dt : ℝ) (phiPrev phiCurr : Fin I → ℝ)
    (i : Fin I) :
    discreteChangeRate dt phiPrev phiCurr i = (phiCurr i - phiPrev i) / (dt * phiCurr i) := rfl

/-- Algebraic relation between `discreteChangeRate` and `betaPhiBarFactor`:
$\lambda_i = (1 - \beta_i^n) / \Delta t$ whenever $\Delta t \ne 0$ and $\phi_i^n \ne 0$. -/
theorem discreteChangeRate_eq_one_sub_betaPhiBarFactor {I : ℕ} {dt : ℝ}
    {phiPrev phiCurr : Fin I → ℝ} {i : Fin I} (hdt : dt ≠ 0) (hphi : phiCurr i ≠ 0) :
    discreteChangeRate dt phiPrev phiCurr i =
      (1 - betaPhiBarFactor phiPrev phiCurr i) / dt := by
  rw [discreteChangeRate_apply, betaPhiBarFactor_apply]; field_simp [hdt, hphi]

/-- Uniform 100-cell spatial mesh on $[0, 5]\,\mathrm{cm}$ for the high-energy photon transport
benchmark (Test A). -/
noncomputable def testAMesh : SlabMesh 100 := uniformSlabMesh 100 (by omega) 5 (by norm_num)

theorem testAMesh_def : testAMesh = uniformSlabMesh 100 (by omega) 5 (by norm_num) := rfl

/-- Total slab length $X = 5\,\mathrm{cm}$ of `testAMesh`. -/
theorem testAMesh_slabLength : testAMesh.slabLength = 5 := by
  rw [testAMesh_def, uniformSlabMesh_slabLength]

/-- Uniform cell width $\Delta x_i = 1/20\,\mathrm{cm}$ of `testAMesh`. -/
theorem testAMesh_cellWidth (i : Fin 100) : testAMesh.cellWidth i = 1 / 20 := by
  rw [testAMesh_def, uniformSlabMesh_cellWidth]; norm_num

/-- Continuous 1D slab transport parameters for Test A in $\mathrm{cm}/\mathrm{ns}$ units
($v = 30\,\mathrm{cm}/\mathrm{ns}$, $X = 5\,\mathrm{cm}$, $\sigma_t = 0.1\,\mathrm{cm}^{-1}$,
$\sigma_s = 0.05\,\mathrm{cm}^{-1}$, $q = 0$, $\psi_{\mathrm{in}}^+ = 100$,
$\psi_{\mathrm{in}}^- = 0$, $\psi_0 = 10^{-3}$). -/
noncomputable def testAProblem : SlabTransportProblem :=
  { speed := 30, length := 5, sigmaT := fun _ _ ↦ 1 / 10, sigmaS := fun _ _ ↦ 1 / 20,
    source := fun _ _ ↦ 0, inflowLeft := fun _ _ ↦ 100, inflowRight := fun _ _ ↦ 0,
    initFlux := fun _ _ ↦ 1 / 1000, speed_pos := by norm_num, length_pos := by norm_num,
    sigmaS_nonneg := fun _ _ ↦ by norm_num, sigmaS_le_sigmaT := fun _ _ ↦ by norm_num }

/-- Absorption cross section $\sigma_a = 1/20\,\mathrm{cm}^{-1}$ of `testAProblem`. -/
theorem testAProblem_sigmaA (x t : ℝ) : testAProblem.sigmaA x t = 1 / 20 := by
  rw [SlabTransportProblem.sigmaA_apply]; change (1 / 10 : ℝ) - 1 / 20 = 1 / 20; norm_num

/-- Single-step LD-BE coefficient bundle for Test A ($I = 100$, $M = 8$,
$v = 30\,\mathrm{cm}/\mathrm{ns}$, $\Delta t = 0.02\,\mathrm{ns}$). -/
noncomputable def testAStepCoeff : CellStepCoeff 100 8 :=
  { speed := 30, dt := 1 / 50, sigmaT := fun _ ↦ 1 / 10, sigmaS := fun _ ↦ 1 / 20,
    sourceBar := fun _ ↦ 0, sourceHat := fun _ ↦ 0, inflowLeft := fun _ ↦ 100,
    inflowRight := fun _ ↦ 0, speed_pos := by norm_num, dt_pos := by norm_num,
    sigmaS_nonneg := fun _ ↦ by norm_num, sigmaS_le_sigmaT := fun _ ↦ by norm_num }

/-- Cell-wise absorption cross section $\sigma_{a,i} = 1/20\,\mathrm{cm}^{-1}$ of `testAStepCoeff`.
-/
theorem testAStepCoeff_sigmaA (i : Fin 100) : testAStepCoeff.sigmaA i = 1 / 20 := by
  rw [CellStepCoeff.sigmaA_apply]; change (1 / 10 : ℝ) - 1 / 20 = 1 / 20; norm_num

/-- Joint intended-domain non-vacuity and factor-of-two memory reduction on Test A ($I = 100$,
$M = 8$): the full angular state has dimension $1600$ versus $800$ for the reduced state, and for
arbitrary previous-step data the Test A step admits unique `IsLDBEStep` and `IsModifiedLDBEStep`
solutions simultaneously for `zeroSlopeFSM`, `p1FSM`, and `srSlFSM`. -/
theorem testA_joint_solvability_and_memory
    (psiBarPrev psiHatPrev : Fin 8 → Fin 100 → ℝ)
    (phiHatPrev JHatPrev : Fin 100 → ℝ) :
    Module.finrank ℝ (FullAngularState 8 100) = 1600 ∧
      Module.finrank ℝ (ReducedAngularState 8 100) = 800 ∧
      (∃! sol : (Fin 8 → Fin 100 → ℝ) × (Fin 8 → Fin 100 → ℝ) × (Fin 8 → Fin 101 → ℝ),
        IsLDBEStep testAMesh doubleS4Quadrature testAStepCoeff
          psiBarPrev psiHatPrev sol.1 sol.2.1 sol.2.2) ∧
      (∃! sol : (Fin 8 → Fin 100 → ℝ) × (Fin 8 → Fin 100 → ℝ) × (Fin 8 → Fin 101 → ℝ),
        IsModifiedLDBEStep testAMesh doubleS4Quadrature testAStepCoeff
          psiBarPrev (zeroSlopeFSM (M := 8) (I := 100)) sol.1 sol.2.1 sol.2.2) ∧
      (∃! sol : (Fin 8 → Fin 100 → ℝ) × (Fin 8 → Fin 100 → ℝ) × (Fin 8 → Fin 101 → ℝ),
        IsModifiedLDBEStep testAMesh doubleS4Quadrature testAStepCoeff
          psiBarPrev (p1FSM doubleS4Quadrature phiHatPrev JHatPrev) sol.1 sol.2.1 sol.2.2) ∧
      (∃! sol : (Fin 8 → Fin 100 → ℝ) × (Fin 8 → Fin 100 → ℝ) × (Fin 8 → Fin 101 → ℝ),
        IsModifiedLDBEStep testAMesh doubleS4Quadrature testAStepCoeff
          psiBarPrev (srSlFSM doubleS4Quadrature testAStepCoeff.inflowLeft
            testAStepCoeff.inflowRight psiBarPrev) sol.1 sol.2.1 sol.2.2) :=
  ⟨by rw [finrank_fullAngularState], by rw [finrank_reducedAngularState],
    existsUnique_isLDBEStep _ _ _ _ _, existsUnique_isModifiedLDBEStep _ _ _ _ _,
    existsUnique_isModifiedLDBEStep _ _ _ _ _, existsUnique_isModifiedLDBEStep _ _ _ _ _⟩

/-- Uniform 25-cell spatial mesh on $[0, 5]\,\mathrm{cm}$ for the thick diffusive benchmark
(Test B). -/
noncomputable def testBMesh : SlabMesh 25 := uniformSlabMesh 25 (by omega) 5 (by norm_num)

theorem testBMesh_def : testBMesh = uniformSlabMesh 25 (by omega) 5 (by norm_num) := rfl

/-- Total slab length $X = 5\,\mathrm{cm}$ of `testBMesh`. -/
theorem testBMesh_slabLength : testBMesh.slabLength = 5 := by
  rw [testBMesh_def, uniformSlabMesh_slabLength]

/-- Uniform cell width $\Delta x_i = 1/5\,\mathrm{cm}$ of `testBMesh`. -/
theorem testBMesh_cellWidth (i : Fin 25) : testBMesh.cellWidth i = 1 / 5 := by
  rw [testBMesh_def, uniformSlabMesh_cellWidth]; norm_num

/-- Continuous 1D slab transport parameters for Test B in $\mathrm{cm}/\mathrm{ns}$ units
($v = 30\,\mathrm{cm}/\mathrm{ns}$, $X = 5\,\mathrm{cm}$, $\sigma_t = 100\,\mathrm{cm}^{-1}$,
$\sigma_a = 10^{-2}\,\mathrm{cm}^{-1}$, $q = 10^{-2}$, zero boundary inflows,
$\psi_0 = 10^{-3}$). -/
noncomputable def testBProblem : SlabTransportProblem :=
  { speed := 30, length := 5, sigmaT := fun _ _ ↦ 100, sigmaS := fun _ _ ↦ 100 - 1 / 100,
    source := fun _ _ ↦ 1 / 100, inflowLeft := fun _ _ ↦ 0, inflowRight := fun _ _ ↦ 0,
    initFlux := fun _ _ ↦ 1 / 1000, speed_pos := by norm_num, length_pos := by norm_num,
    sigmaS_nonneg := fun _ _ ↦ by norm_num, sigmaS_le_sigmaT := fun _ _ ↦ by norm_num }

/-- Absorption cross section $\sigma_a = 1/100\,\mathrm{cm}^{-1}$ of `testBProblem`. -/
theorem testBProblem_sigmaA (x t : ℝ) : testBProblem.sigmaA x t = 1 / 100 := by
  rw [SlabTransportProblem.sigmaA_apply]; change (100 : ℝ) - (100 - 1 / 100) = 1 / 100; norm_num

/-- Single-step LD-BE coefficient bundle for Test B ($I = 25$, $M = 8$,
$v = 30\,\mathrm{cm}/\mathrm{ns}$, $\Delta t = 0.02\,\mathrm{ns}$,
$\sigma_t = 100\,\mathrm{cm}^{-1}$, $\sigma_s = 100 - 1/100\,\mathrm{cm}^{-1}$,
$\bar{q} = 1/100$, $\hat{q} = 0$). -/
noncomputable def testBStepCoeff : CellStepCoeff 25 8 :=
  { speed := 30, dt := 1 / 50, sigmaT := fun _ ↦ 100, sigmaS := fun _ ↦ 100 - 1 / 100,
    sourceBar := fun _ ↦ 1 / 100, sourceHat := fun _ ↦ 0, inflowLeft := fun _ ↦ 0,
    inflowRight := fun _ ↦ 0, speed_pos := by norm_num, dt_pos := by norm_num,
    sigmaS_nonneg := fun _ ↦ by norm_num, sigmaS_le_sigmaT := fun _ ↦ by norm_num }

/-- Cell-wise absorption cross section $\sigma_{a,i} = 1/100\,\mathrm{cm}^{-1}$ of `testBStepCoeff`.
-/
theorem testBStepCoeff_sigmaA (i : Fin 25) : testBStepCoeff.sigmaA i = 1 / 100 := by
  rw [CellStepCoeff.sigmaA_apply]; change (100 : ℝ) - (100 - 1 / 100) = 1 / 100; norm_num

/-- Joint intended-domain non-vacuity and factor-of-two memory reduction on Test B ($I = 25$,
$M = 8$): the full angular state has dimension $400$ versus $200$ for the reduced state, and for
arbitrary previous-step data the Test B step admits unique `IsLDBEStep` and `IsModifiedLDBEStep`
solutions simultaneously for `zeroSlopeFSM`, `p1FSM`, and `srSlFSM`. -/
theorem testB_joint_solvability_and_memory
    (psiBarPrev psiHatPrev : Fin 8 → Fin 25 → ℝ)
    (phiHatPrev JHatPrev : Fin 25 → ℝ) :
    Module.finrank ℝ (FullAngularState 8 25) = 400 ∧
      Module.finrank ℝ (ReducedAngularState 8 25) = 200 ∧
      (∃! sol : (Fin 8 → Fin 25 → ℝ) × (Fin 8 → Fin 25 → ℝ) × (Fin 8 → Fin 26 → ℝ),
        IsLDBEStep testBMesh doubleS4Quadrature testBStepCoeff
          psiBarPrev psiHatPrev sol.1 sol.2.1 sol.2.2) ∧
      (∃! sol : (Fin 8 → Fin 25 → ℝ) × (Fin 8 → Fin 25 → ℝ) × (Fin 8 → Fin 26 → ℝ),
        IsModifiedLDBEStep testBMesh doubleS4Quadrature testBStepCoeff
          psiBarPrev (zeroSlopeFSM (M := 8) (I := 25)) sol.1 sol.2.1 sol.2.2) ∧
      (∃! sol : (Fin 8 → Fin 25 → ℝ) × (Fin 8 → Fin 25 → ℝ) × (Fin 8 → Fin 26 → ℝ),
        IsModifiedLDBEStep testBMesh doubleS4Quadrature testBStepCoeff
          psiBarPrev (p1FSM doubleS4Quadrature phiHatPrev JHatPrev) sol.1 sol.2.1 sol.2.2) ∧
      (∃! sol : (Fin 8 → Fin 25 → ℝ) × (Fin 8 → Fin 25 → ℝ) × (Fin 8 → Fin 26 → ℝ),
        IsModifiedLDBEStep testBMesh doubleS4Quadrature testBStepCoeff
          psiBarPrev (srSlFSM doubleS4Quadrature testBStepCoeff.inflowLeft
            testBStepCoeff.inflowRight psiBarPrev) sol.1 sol.2.1 sol.2.2) :=
  ⟨by rw [finrank_fullAngularState], by rw [finrank_reducedAngularState],
    existsUnique_isLDBEStep _ _ _ _ _, existsUnique_isModifiedLDBEStep _ _ _ _ _,
    existsUnique_isModifiedLDBEStep _ _ _ _ _, existsUnique_isModifiedLDBEStep _ _ _ _ _⟩

/-! ### Thick-diffusion scaling parameters, admissibility, and uniform FSM bounds -/

/-- Unscaled physical parameters for the asymptotic thick-diffusion scaling
$v_\varepsilon = v / \varepsilon$, $\sigma_{t,\varepsilon} = \sigma_t / \varepsilon$,
$\sigma_{s,\varepsilon} = \sigma_t / \varepsilon - \varepsilon \sigma_a$,
$q_\varepsilon = \varepsilon q$, with zero incoming boundary flux. -/
@[ext]
structure DiffusiveBaseCoeff (I : ℕ) where
  /-- Unscaled particle speed $v > 0$. -/
  speed : ℝ
  /-- Time-step size $\Delta t > 0$. -/
  dt : ℝ
  /-- Unscaled cell-wise total cross section $\sigma_{t,i} > 0$. -/
  sigmaT : Fin I → ℝ
  /-- Unscaled cell-wise absorption cross section $\sigma_{a,i} \ge 0$. -/
  sigmaA : Fin I → ℝ
  /-- Unscaled cell-average source moment $\bar{q}_i$. -/
  sourceBar : Fin I → ℝ
  /-- Unscaled first spatial source moment $\hat{q}_i$. -/
  sourceHat : Fin I → ℝ
  /-- Strict positivity of particle speed. -/
  speed_pos : 0 < speed
  /-- Strict positivity of the time step. -/
  dt_pos : 0 < dt
  /-- Strict positivity of every cell total cross section. -/
  sigmaT_pos : ∀ i, 0 < sigmaT i
  /-- Nonnegativity of every cell absorption cross section. -/
  sigmaA_nonneg : ∀ i, 0 ≤ sigmaA i

/-- Strict positivity of $v \Delta t$ for `DiffusiveBaseCoeff`. -/
theorem DiffusiveBaseCoeff.speed_mul_dt_pos {I : ℕ} (base : DiffusiveBaseCoeff I) :
    0 < base.speed * base.dt := mul_pos base.speed_pos base.dt_pos

/-- Admissibility condition on the asymptotic small parameter $\varepsilon > 0$ ensuring
$\sigma_{s,i}^\varepsilon = \sigma_{t,i}/\varepsilon - \varepsilon\sigma_{a,i} \ge 0$ on all
cells. -/
def IsAdmissibleDiffusiveScale {I : ℕ} (base : DiffusiveBaseCoeff I) (ε : ℝ) : Prop :=
  0 < ε ∧ ∀ i, ε ^ 2 * base.sigmaA i ≤ base.sigmaT i

theorem isAdmissibleDiffusiveScale_def {I : ℕ} (base : DiffusiveBaseCoeff I) (ε : ℝ) :
    IsAdmissibleDiffusiveScale base ε = (0 < ε ∧ ∀ i, ε ^ 2 * base.sigmaA i ≤ base.sigmaT i) := rfl

@[simp, grind =] theorem isAdmissibleDiffusiveScale_iff {I : ℕ}
    (base : DiffusiveBaseCoeff I) (ε : ℝ) :
    IsAdmissibleDiffusiveScale base ε ↔
      0 < ε ∧ ∀ i, ε ^ 2 * base.sigmaA i ≤ base.sigmaT i := Iff.rfl

private theorem eventually_forall_two_mul_sq_sigmaA_le {I : ℕ} (base : DiffusiveBaseCoeff I) :
    ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      0 < ε ∧ ∀ i : Fin I, 2 * ε ^ 2 * base.sigmaA i ≤ base.sigmaT i := by
  refine Filter.Eventually.and self_mem_nhdsWithin (Filter.eventually_all.mpr fun i ↦ ?_)
  have hcont : Filter.Tendsto (fun ε : ℝ ↦ 2 * ε ^ 2 * base.sigmaA i)
      (nhds 0) (nhds (2 * (0 : ℝ) ^ 2 * base.sigmaA i)) := Continuous.tendsto (by fun_prop) 0
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
    zero_mul] at hcont
  exact ((hcont.mono_left nhdsWithin_le_nhds).eventually
    (Iio_mem_nhds (base.sigmaT_pos i))).mono fun _ h ↦ h.le

/-- Every `DiffusiveBaseCoeff` satisfies `IsAdmissibleDiffusiveScale` eventually as
$\varepsilon \to 0^+$. -/
theorem eventually_isAdmissibleDiffusiveScale {I : ℕ} (base : DiffusiveBaseCoeff I) :
    ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), IsAdmissibleDiffusiveScale base ε := by
  filter_upwards [eventually_forall_two_mul_sq_sigmaA_le base] with ε ⟨hε0, hε2⟩
  refine ⟨hε0, fun i ↦ le_trans ?_ (hε2 i)⟩
  linarith [mul_nonneg (sq_nonneg ε) (base.sigmaA_nonneg i)]

/-- Scaled single-step LD-BE coefficients in the thick-diffusion regime at admissible scale
$\varepsilon$. -/
noncomputable def diffusiveStepCoeff {I : ℕ} (M : ℕ) (base : DiffusiveBaseCoeff I)
    {ε : ℝ} (hε : IsAdmissibleDiffusiveScale base ε) : CellStepCoeff I M :=
  { speed := base.speed / ε, dt := base.dt, sigmaT := fun i ↦ base.sigmaT i / ε,
    sigmaS := fun i ↦ base.sigmaT i / ε - ε * base.sigmaA i,
    sourceBar := fun i ↦ ε * base.sourceBar i, sourceHat := fun i ↦ ε * base.sourceHat i,
    inflowLeft := 0, inflowRight := 0, speed_pos := div_pos base.speed_pos hε.1,
    dt_pos := base.dt_pos,
    sigmaS_nonneg := fun i ↦ by rw [sub_nonneg, le_div_iff₀ hε.1]; linarith [hε.2 i],
    sigmaS_le_sigmaT := fun i ↦ sub_le_self _ (mul_nonneg hε.1.le (base.sigmaA_nonneg i)) }

theorem diffusiveStepCoeff_def {I : ℕ} (M : ℕ) (base : DiffusiveBaseCoeff I)
    {ε : ℝ} (hε : IsAdmissibleDiffusiveScale base ε) : diffusiveStepCoeff M base hε =
      { speed := base.speed / ε, dt := base.dt, sigmaT := fun i ↦ base.sigmaT i / ε,
        sigmaS := fun i ↦ base.sigmaT i / ε - ε * base.sigmaA i,
        sourceBar := fun i ↦ ε * base.sourceBar i, sourceHat := fun i ↦ ε * base.sourceHat i,
        inflowLeft := 0, inflowRight := 0, speed_pos := div_pos base.speed_pos hε.1,
        dt_pos := base.dt_pos,
        sigmaS_nonneg := fun i ↦ by rw [sub_nonneg, le_div_iff₀ hε.1]; linarith [hε.2 i],
        sigmaS_le_sigmaT := fun i ↦ sub_le_self _ (mul_nonneg hε.1.le (base.sigmaA_nonneg i)) } :=
  rfl

/-- Cell-wise absorption cross section of `diffusiveStepCoeff` equals
$\varepsilon\,\sigma_{a,i}$. -/
theorem diffusiveStepCoeff_sigmaA {I : ℕ} (M : ℕ) (base : DiffusiveBaseCoeff I)
    {ε : ℝ} (hε : IsAdmissibleDiffusiveScale base ε) (i : Fin I) :
    (diffusiveStepCoeff M base hε).sigmaA i = ε * base.sigmaA i := by
  rw [CellStepCoeff.sigmaA_apply]
  change base.sigmaT i / ε - (base.sigmaT i / ε - ε * base.sigmaA i) = ε * base.sigmaA i; ring

/-- Base diffusive parameter collection whose $\varepsilon = 1/100$ scaling reproduces
`testBStepCoeff`. -/
noncomputable def testBDiffusiveBase : DiffusiveBaseCoeff 25 :=
  { speed := 3 / 10, dt := 1 / 50, sigmaT := fun _ ↦ 1, sigmaA := fun _ ↦ 1,
    sourceBar := fun _ ↦ 1, sourceHat := 0, speed_pos := by norm_num, dt_pos := by norm_num,
    sigmaT_pos := fun _ ↦ by norm_num, sigmaA_nonneg := fun _ ↦ by norm_num }

/-- Admissibility of $\varepsilon = 1/100$ for `testBDiffusiveBase`. -/
theorem testBDiffusiveBase_admissible :
    IsAdmissibleDiffusiveScale testBDiffusiveBase (1 / 100) := by
  rw [isAdmissibleDiffusiveScale_iff]; refine ⟨by norm_num, fun _ ↦ ?_⟩
  change (1 / 100 : ℝ) ^ 2 * 1 ≤ 1; norm_num

/-- Exact realization of `testBStepCoeff` as `diffusiveStepCoeff 8 testBDiffusiveBase` at
$\varepsilon = 10^{-2}$. -/
theorem diffusiveStepCoeff_realizes_testB
    (hε : IsAdmissibleDiffusiveScale testBDiffusiveBase (1 / 100)) :
    diffusiveStepCoeff 8 testBDiffusiveBase hε = testBStepCoeff := by
  ext <;> simp only [diffusiveStepCoeff, testBDiffusiveBase, testBStepCoeff, Pi.zero_apply] <;>
    norm_num

/-- Uniform $\varepsilon$-independent $L^\infty$ boundedness predicate for a family of
reduced-memory previous-step angular FSM arrays $\hat{\psi}^{\star,n-1}_\varepsilon$. -/
def IsUniformlyBoundedFSM {M I : ℕ} (psiHatStar : ℝ → Fin M → Fin I → ℝ) : Prop :=
  ∃ C, 0 ≤ C ∧ ∀ ε, 0 < ε → ∀ m i, |psiHatStar ε m i| ≤ C

theorem isUniformlyBoundedFSM_def {M I : ℕ} (psiHatStar : ℝ → Fin M → Fin I → ℝ) :
    IsUniformlyBoundedFSM psiHatStar =
      (∃ C, 0 ≤ C ∧ ∀ ε, 0 < ε → ∀ m i, |psiHatStar ε m i| ≤ C) := rfl

@[simp, grind =] theorem isUniformlyBoundedFSM_iff {M I : ℕ}
    (psiHatStar : ℝ → Fin M → Fin I → ℝ) :
    IsUniformlyBoundedFSM psiHatStar ↔
      ∃ C, 0 ≤ C ∧ ∀ ε, 0 < ε → ∀ m i, |psiHatStar ε m i| ≤ C := Iff.rfl

/-- `zeroSlopeFSM` is trivially uniformly bounded by $0$. -/
theorem isUniformlyBoundedFSM_zeroSlope {M I : ℕ} :
    IsUniformlyBoundedFSM (fun (_ : ℝ) ↦ zeroSlopeFSM (M := M) (I := I)) :=
  ⟨0, le_rfl, fun _ _ m i ↦ by dsimp only; rw [zeroSlopeFSM_apply, abs_zero]⟩

/-- For fixed previous-step scalar moments `(phiHatPrev, JHatPrev)`, `p1FSM` is uniformly
bounded. -/
theorem isUniformlyBoundedFSM_p1 {M I : ℕ} (quad : AngularQuadrature M)
    (phiHatPrev JHatPrev : Fin I → ℝ) :
    IsUniformlyBoundedFSM (fun (_ : ℝ) ↦ p1FSM quad phiHatPrev JHatPrev) := by
  refine ⟨∑ i : Fin I, (1 / 2) * (|phiHatPrev i| + 3 * |JHatPrev i|),
    Finset.sum_nonneg fun i _ ↦ by positivity, fun _ _ m i ↦ ?_⟩
  exact (abs_p1FSM_le quad phiHatPrev JHatPrev m i).trans
    (Finset.single_le_sum (f := fun j : Fin I ↦ (1 / 2) * (|phiHatPrev j| + 3 * |JHatPrev j|))
      (fun j _ ↦ by positivity) (Finset.mem_univ i))

/-- For fixed previous-step cell-average angular flux and incoming boundary fluxes, `srSlFSM` is
uniformly bounded. -/
theorem isUniformlyBoundedFSM_srSl {M I : ℕ} (quad : AngularQuadrature M)
    (inflowLeft inflowRight : Fin M → ℝ) (psiBarPrev : Fin M → Fin I → ℝ) :
    IsUniformlyBoundedFSM (fun (_ : ℝ) ↦ srSlFSM quad inflowLeft inflowRight psiBarPrev) := by
  let B : ℝ := (∑ m : Fin M, (|inflowLeft m| + |inflowRight m|)) +
    ∑ m : Fin M, ∑ j : Fin I, |psiBarPrev m j|
  have hB1 : 0 ≤ ∑ m : Fin M, (|inflowLeft m| + |inflowRight m|) :=
    Finset.sum_nonneg fun _ _ ↦ by positivity
  have hB2 : 0 ≤ ∑ m : Fin M, ∑ j : Fin I, |psiBarPrev m j| :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hB : 0 ≤ B := add_nonneg hB1 hB2
  have hin_le : ∀ m : Fin M, |inflowLeft m| ≤ B ∧ |inflowRight m| ≤ B := fun m ↦ by
    have hsm := (Finset.single_le_sum (f := fun m' : Fin M ↦ |inflowLeft m'| + |inflowRight m'|)
      (fun m' _ ↦ by positivity) (Finset.mem_univ m)).trans (le_add_of_nonneg_right hB2)
    exact ⟨(le_add_of_nonneg_right (abs_nonneg _)).trans hsm,
      (le_add_of_nonneg_left (abs_nonneg _)).trans hsm⟩
  have hpsi_le : ∀ m : Fin M, ∀ j : Fin I, |psiBarPrev m j| ≤ B := fun m j ↦
    (Finset.single_le_sum (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j)).trans
      ((Finset.single_le_sum (f := fun m' : Fin M ↦ ∑ j' : Fin I, |psiBarPrev m' j'|)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ m)).trans
        (le_add_of_nonneg_left hB1))
  have hext : ∀ m k, |extCellAvg quad inflowLeft inflowRight psiBarPrev m k| ≤ B := fun m k ↦ by
    rw [extCellAvg_apply]; split_ifs <;>
      first | exact (hin_le m).1 | exact (hin_le m).2 | exact hpsi_le m _ |
        simpa [abs_zero] using hB
  refine ⟨B, hB, fun _ _ m i ↦ ?_⟩
  have hmin : min |extCellAvg quad inflowLeft inflowRight psiBarPrev m ⟨i.val, by omega⟩|
      |extCellAvg quad inflowLeft inflowRight psiBarPrev m ⟨i.val + 2, by omega⟩| ≤ B :=
    (min_le_left _ _).trans (hext m _)
  linarith [abs_srSlFSM_le quad inflowLeft inflowRight psiBarPrev m i, hpsi_le m i]

/-- Uniform boundedness of `betaPhiBarFSM` under uniform bounds on `betaPhiBarFactor` and
`psiHatCurr`. -/
theorem isUniformlyBoundedFSM_betaPhiBar {M I : ℕ} (phiBarPrev : Fin I → ℝ)
    (phiBarCurr : ℝ → Fin I → ℝ) (psiHatCurr : ℝ → Fin M → Fin I → ℝ) {B H : ℝ}
    (hbeta : ∀ ε > 0, ∀ i, |betaPhiBarFactor phiBarPrev (phiBarCurr ε) i| ≤ B)
    (hhat : ∀ ε > 0, ∀ m i, |psiHatCurr ε m i| ≤ H) :
    IsUniformlyBoundedFSM (fun ε ↦ betaPhiBarFSM phiBarPrev (phiBarCurr ε) (psiHatCurr ε)) := by
  refine ⟨max B 0 * max H 0, mul_nonneg (le_max_right _ _) (le_max_right _ _),
    fun ε hε m i ↦ ?_⟩
  dsimp only; rw [betaPhiBarFSM_apply, ← betaPhiBarFactor_apply, abs_mul]
  exact mul_le_mul ((hbeta ε hε i).trans (le_max_left _ _))
    ((hhat ε hε m i).trans (le_max_left _ _)) (abs_nonneg _) (le_max_right _ _)

private theorem abs_betaLRFSM_le {M I : ℕ}
    {phiLPrev phiLCurr phiRPrev phiRCurr : Fin I → ℝ} {psiBarCurr psiHatCurr : Fin M → Fin I → ℝ}
    {B H : ℝ} (hB : 0 ≤ B)
    (hL : ∀ i, |betaLeftFactor phiLPrev phiLCurr i| ≤ B)
    (hR : ∀ i, |betaRightFactor phiRPrev phiRCurr i| ≤ B)
    (hbar : ∀ m i, |psiBarCurr m i| ≤ H) (hhat : ∀ m i, |psiHatCurr m i| ≤ H)
    (m : Fin M) (i : Fin I) :
    |betaLRFSM phiLPrev phiLCurr phiRPrev phiRCurr psiBarCurr psiHatCurr m i| ≤ 2 * B * H := by
  rw [betaLRFSM_apply, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have h3 : |cornerRight (psiBarCurr m i) (psiHatCurr m i)| ≤ H + H := by
    rw [cornerRight_apply]; exact (abs_add_le _ _).trans (add_le_add (hbar m i) (hhat m i))
  have h4 : |cornerLeft (psiBarCurr m i) (psiHatCurr m i)| ≤ H + H := by
    rw [cornerLeft_apply]; exact (abs_sub _ _).trans (add_le_add (hbar m i) (hhat m i))
  have htri : |betaRightFactor phiRPrev phiRCurr i *
      cornerRight (psiBarCurr m i) (psiHatCurr m i) -
      betaLeftFactor phiLPrev phiLCurr i * cornerLeft (psiBarCurr m i) (psiHatCurr m i)| ≤
      B * (H + H) + B * (H + H) := (abs_sub _ _).trans (add_le_add
    (by rw [abs_mul]; exact mul_le_mul (hR i) h3 (abs_nonneg _) hB)
    (by rw [abs_mul]; exact mul_le_mul (hL i) h4 (abs_nonneg _) hB))
  linarith

/-- Uniform boundedness of `betaLRFSM` under uniform bounds on `betaLeftFactor`,
`betaRightFactor`, `psiBarCurr`, and `psiHatCurr`. -/
theorem isUniformlyBoundedFSM_betaLR {M I : ℕ}
    (phiLPrev phiRPrev : Fin I → ℝ) (phiLCurr phiRCurr : ℝ → Fin I → ℝ)
    (psiBarCurr psiHatCurr : ℝ → Fin M → Fin I → ℝ) {B H : ℝ}
    (hL : ∀ ε > 0, ∀ i, |betaLeftFactor phiLPrev (phiLCurr ε) i| ≤ B)
    (hR : ∀ ε > 0, ∀ i, |betaRightFactor phiRPrev (phiRCurr ε) i| ≤ B)
    (hbar : ∀ ε > 0, ∀ m i, |psiBarCurr ε m i| ≤ H)
    (hhat : ∀ ε > 0, ∀ m i, |psiHatCurr ε m i| ≤ H) :
    IsUniformlyBoundedFSM (fun ε ↦
      betaLRFSM phiLPrev (phiLCurr ε) phiRPrev (phiRCurr ε) (psiBarCurr ε) (psiHatCurr ε)) :=
  ⟨2 * max B 0 * max H 0, by positivity, fun ε hε m i ↦ abs_betaLRFSM_le (le_max_right B 0)
    (fun j ↦ (hL ε hε j).trans (le_max_left _ _)) (fun j ↦ (hR ε hε j).trans (le_max_left _ _))
    (fun m' j ↦ (hbar ε hε m' j).trans (le_max_left _ _))
    (fun m' j ↦ (hhat ε hε m' j).trans (le_max_left _ _)) m i⟩

/-! ### Core thick-diffusion energy bounds, isotropy, Fick's law, and reference coincidence -/

private theorem quad_modal_sq_nonneg {M : ℕ} (quad : AngularQuadrature M) (f g : Fin M → ℝ) :
    0 ≤ ∑ m : Fin M, quad.weight m * ((f m) ^ 2 + (1 / 3) * (g m) ^ 2) :=
  Finset.sum_nonneg fun m _ ↦ mul_nonneg (quad.weight_pos m).le
    (add_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) (sq_nonneg _)))

private theorem tendsto_sum_univ {M : ℕ} {f : Fin M → ℝ → ℝ} {a : Fin M → ℝ}
    {l : Filter ℝ} (hf : ∀ m, Filter.Tendsto (f m) l (nhds (a m))) :
    Filter.Tendsto (fun x ↦ ∑ m : Fin M, f m x) l (nhds (∑ m : Fin M, a m)) := by
  induction M with
  | zero => simp [tendsto_const_nhds]
  | succ M ih => simp_rw [Fin.sum_univ_succ]; exact (hf 0).add (ih (fun m ↦ hf m.succ))

private theorem diffusive_sigmaS_ge_half {I M : ℕ} (base : DiffusiveBaseCoeff I) {ε : ℝ}
    (hε : IsAdmissibleDiffusiveScale base ε) (hε2 : ∀ i, 2 * ε ^ 2 * base.sigmaA i ≤ base.sigmaT i)
    (i : Fin I) :
    base.sigmaT i / (2 * ε) ≤ (diffusiveStepCoeff M base hε).sigmaS i := by
  change base.sigmaT i / (2 * ε) ≤ base.sigmaT i / ε - ε * base.sigmaA i
  rw [le_sub_iff_add_le, ← sub_nonneg]
  have h : base.sigmaT i / ε - (base.sigmaT i / (2 * ε) + ε * base.sigmaA i) =
      (base.sigmaT i - 2 * ε ^ 2 * base.sigmaA i) / (2 * ε) := by
    field_simp [hε.1.ne']; ring
  rw [h]; exact div_nonneg (sub_nonneg.mpr (hε2 i)) (by positivity [hε.1])

private theorem diffusive_time_factor_eq {I M : ℕ} (mesh : SlabMesh I)
    (base : DiffusiveBaseCoeff I) {ε : ℝ} (hε : IsAdmissibleDiffusiveScale base ε) (i : Fin I) :
    mesh.cellWidth i / ((diffusiveStepCoeff M base hε).speed *
        (diffusiveStepCoeff M base hε).dt) =
      ε * (mesh.cellWidth i / (base.speed * base.dt)) := by
  change mesh.cellWidth i / ((base.speed / ε) * base.dt) = _
  field_simp [hε.1.ne', base.speed_pos.ne', base.dt_pos.ne']

private theorem abs_pair_le_of_weighted_modal_sq {I M : ℕ}
    (w : Fin I → Fin M → ℝ) (hw : ∀ j m', 0 < w j m') {R ε a b : ℝ}
    (hR : 0 ≤ R) (hε : 0 ≤ ε) (i : Fin I) (m : Fin M)
    (hle : w i m * (a ^ 2 + (1 / 3) * b ^ 2) ≤ R * ε ^ 2) :
    |a| ≤ (∑ j : Fin I, ∑ m' : Fin M, Real.sqrt (3 * R / w j m')) * ε ∧
    |b| ≤ (∑ j : Fin I, ∑ m' : Fin M, Real.sqrt (3 * R / w j m')) * ε := by
  set d := 3 * R / w i m; have hw_pos := hw i m
  have hd : 0 ≤ d := div_nonneg (mul_nonneg (by norm_num) hR) hw_pos.le
  have hsqrt_le : Real.sqrt d ≤ ∑ j : Fin I, ∑ m' : Fin M, Real.sqrt (3 * R / w j m') :=
    (Finset.single_le_sum (f := fun m' : Fin M ↦ Real.sqrt (3 * R / w i m'))
      (fun _ _ ↦ Real.sqrt_nonneg _) (Finset.mem_univ m)).trans
      (Finset.single_le_sum (f := fun j : Fin I ↦ ∑ m' : Fin M, Real.sqrt (3 * R / w j m'))
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _) (Finset.mem_univ i))
  have from_mul : ∀ x : ℝ, w i m * x ^ 2 ≤ 3 * R * ε ^ 2 →
      |x| ≤ (∑ j : Fin I, ∑ m' : Fin M, Real.sqrt (3 * R / w j m')) * ε := fun x hx ↦ by
    have hx2 : x ^ 2 ≤ d * ε ^ 2 := by
      rw [show d * ε ^ 2 = (3 * R * ε ^ 2) / w i m by simp only [d]; ring, le_div_iff₀ hw_pos]
      linarith
    have hs : |x| ≤ Real.sqrt d * ε := by
      rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq hε, ← Real.sqrt_mul hd]
      exact Real.sqrt_le_sqrt hx2
    exact hs.trans (mul_le_mul_of_nonneg_right hsqrt_le hε)
  exact ⟨from_mul a (by have := sq_nonneg b; nlinarith [hw_pos, hR, sq_nonneg ε]),
    from_mul b (by have := sq_nonneg a; nlinarith [hw_pos])⟩

private theorem modal_young_pointwise {c w : ℝ} (hc : 0 ≤ c) (hw : 0 ≤ w)
    (a b d e b' e' : ℝ) (hb : b ^ 2 ≤ b') (he : e ^ 2 ≤ e') :
    w * (a * (c * b) + (1 / 3) * d * (c * e)) ≤
      (1 / 2) * c * w * (a ^ 2 + (1 / 3) * d ^ 2) +
        (1 / 2) * c * w * (b' + (1 / 3) * e') := by
  have h1 := sq_nonneg (a - b); have h2 := sq_nonneg (d - e)
  have hmul := mul_le_mul_of_nonneg_left (show a * b + (1 / 3) * (d * e) ≤
      (1 / 2) * (a ^ 2 + (1 / 3) * d ^ 2) + (1 / 2) * (b' + (1 / 3) * e') by linarith)
    (mul_nonneg hc hw)
  linarith [show w * (a * (c * b) + (1 / 3) * d * (c * e)) =
      (c * w) * (a * b + (1 / 3) * (d * e)) by ring,
    show (c * w) * ((1 / 2) * (a ^ 2 + (1 / 3) * d ^ 2) + (1 / 2) * (b' + (1 / 3) * e')) =
      (1 / 2) * c * w * (a ^ 2 + (1 / 3) * d ^ 2) + (1 / 2) * c * w * (b' + (1 / 3) * e') by ring]

private noncomputable def diffusiveEnergyBound {I M : ℕ} (mesh : SlabMesh I)
    (quad : AngularQuadrature M) (base : DiffusiveBaseCoeff I)
    (psiBarPrev : Fin M → Fin I → ℝ) (C : ℝ) : ℝ :=
  ∑ i : Fin I, mesh.cellWidth i * ∑ m : Fin M, quad.weight m *
    ((|psiBarPrev m i| + (base.speed * base.dt / 2) * |base.sourceBar i|) ^ 2 +
      (1 / 3) * (C + (base.speed * base.dt / 2) * |base.sourceHat i|) ^ 2)

private theorem diffusiveEnergyBound_nonneg {I M : ℕ} (mesh : SlabMesh I)
    (quad : AngularQuadrature M) (base : DiffusiveBaseCoeff I)
    (psiBarPrev : Fin M → Fin I → ℝ) (C : ℝ) :
    0 ≤ diffusiveEnergyBound mesh quad base psiBarPrev C :=
  Finset.sum_nonneg fun i _ ↦ mul_nonneg (mesh.cellWidth_pos i).le (quad_modal_sq_nonneg quad _ _)

private theorem diffusive_step_energy_ineq {I M : ℕ} (mesh : SlabMesh I)
    (quad : AngularQuadrature M) (base : DiffusiveBaseCoeff I)
    (psiBarPrev : Fin M → Fin I → ℝ) {ε C : ℝ} (hε : IsAdmissibleDiffusiveScale base ε)
    (_hC : 0 ≤ C) {psiHatStar psiBar psiHat : Fin M → Fin I → ℝ}
    {psiEdge : Fin M → Fin (I + 1) → ℝ}
    (hstar : ∀ m i, |psiHatStar m i| ≤ C)
    (hSol : IsModifiedLDBEStep mesh quad (diffusiveStepCoeff M base hε)
      psiBarPrev psiHatStar psiBar psiHat psiEdge) :
    let coeff := diffusiveStepCoeff M base hε
    let B := diffusiveEnergyBound mesh quad base psiBarPrev C
    (∑ i : Fin I, mesh.cellWidth i *
      ∑ m : Fin M, quad.weight m * ((psiBar m i) ^ 2 + (1 / 3) * (psiHat m i) ^ 2)) ≤ B ∧
    ((∑ i : Fin I, coeff.sigmaS i * mesh.cellWidth i * ∑ m : Fin M, quad.weight m *
        ((psiBar m i - (1 / 2) * discScalarMoment quad (fun m' ↦ psiBar m' i)) ^ 2 +
          (1 / 3) * (psiHat m i -
            (1 / 2) * discScalarMoment quad (fun m' ↦ psiHat m' i)) ^ 2)) +
      upwindStreamingEnergy quad psiBar psiHat) ≤ (B / (2 * base.speed * base.dt)) * ε := by
  set coeff := diffusiveStepCoeff M base hε
  set B := diffusiveEnergyBound mesh quad base psiBarPrev C
  have hvdt_pos := base.speed_mul_dt_pos; have hvdt0 := hvdt_pos.ne'; have hε_pos := hε.1
  have hedge : psiEdge = upwindEdgeFlux quad 0 0 psiBar psiHat := hSol.psiEdge_eq
  have hSol' := hSol; rw [isModifiedLDBEStep_iff, isFixedSourceSweep_def] at hSol'
  have hdt_eq : ∀ i, mesh.cellWidth i / (coeff.speed * coeff.dt) =
      ε * (mesh.cellWidth i / (base.speed * base.dt)) :=
    fun i ↦ diffusive_time_factor_eq mesh base hε i
  have hsrc : ∀ (q : ℝ) (i : Fin I), (mesh.cellWidth i / 2) * (ε * q) =
      ε * (mesh.cellWidth i / (base.speed * base.dt)) * ((base.speed * base.dt / 2) * q) :=
    fun q i ↦ by field_simp [base.speed_pos.ne', base.dt_pos.ne']
  have hopBar : ∀ m i, ldStepOpBar mesh quad coeff (psiBar, psiHat) m i =
      ε * (mesh.cellWidth i / (base.speed * base.dt)) *
        (psiBarPrev m i + (base.speed * base.dt / 2) * base.sourceBar i) := fun m i ↦ by
    have h0 := hSol'.1 m i; rw [hedge, hdt_eq i, mul_sub, mul_add] at h0
    rw [show (mesh.cellWidth i / 2) * coeff.sourceBar i = ε * (mesh.cellWidth i /
      (base.speed * base.dt)) * ((base.speed * base.dt / 2) * base.sourceBar i) from
      hsrc _ i] at h0; rw [ldStepOpBar_apply, hdt_eq i]; dsimp only; linarith
  have hopHat : ∀ m i, ldStepOpHat mesh quad coeff (psiBar, psiHat) m i =
      ε * (mesh.cellWidth i / (base.speed * base.dt)) *
        (psiHatStar m i + (base.speed * base.dt / 2) * base.sourceHat i) := fun m i ↦ by
    have h1 := hSol'.2.1 m i; rw [hedge, hdt_eq i, mul_sub, mul_add] at h1
    rw [show (mesh.cellWidth i / 2) * coeff.sourceHat i = ε * (mesh.cellWidth i /
      (base.speed * base.dt)) * ((base.speed * base.dt / 2) * base.sourceHat i) from
      hsrc _ i] at h1; rw [ldStepOpHat_apply, hdt_eq i]; dsimp only; linarith
  let M_norm := ∑ i : Fin I, (mesh.cellWidth i / (base.speed * base.dt)) *
    ∑ m : Fin M, quad.weight m * ((psiBar m i) ^ 2 + (1 / 3) * (psiHat m i) ^ 2)
  let A_norm := ∑ i : Fin I, base.sigmaA i * mesh.cellWidth i *
    ∑ m : Fin M, quad.weight m * ((psiBar m i) ^ 2 + (1 / 3) * (psiHat m i) ^ 2)
  let S_norm := ∑ i : Fin I, coeff.sigmaS i * mesh.cellWidth i *
    ∑ m : Fin M, quad.weight m *
      ((psiBar m i - (1 / 2) * discScalarMoment quad (fun m' ↦ psiBar m' i)) ^ 2 +
        (1 / 3) * (psiHat m i - (1 / 2) * discScalarMoment quad (fun m' ↦ psiHat m' i)) ^ 2)
  let U_norm := upwindStreamingEnergy quad psiBar psiHat
  have hA_nn : 0 ≤ A_norm := Finset.sum_nonneg fun i _ ↦ mul_nonneg
    (mul_nonneg (base.sigmaA_nonneg i) (mesh.cellWidth_pos i).le) (quad_modal_sq_nonneg quad _ _)
  have hS_nn : 0 ≤ S_norm := Finset.sum_nonneg fun i _ ↦ mul_nonneg
    (mul_nonneg (coeff.sigmaS_nonneg i) (mesh.cellWidth_pos i).le) (quad_modal_sq_nonneg quad _ _)
  have hU_nn : 0 ≤ U_norm := upwindStreamingEnergy_nonneg quad psiBar psiHat
  have hM_nn : 0 ≤ M_norm := Finset.sum_nonneg fun i _ ↦ mul_nonneg
    (div_pos (mesh.cellWidth_pos i) hvdt_pos).le (quad_modal_sq_nonneg quad _ _)
  have hσA : ∀ i, coeff.sigmaA i = ε * base.sigmaA i :=
    fun i ↦ diffusiveStepCoeff_sigmaA M base hε i
  have hpair := sum_ldStepOp_pairing_eq mesh quad coeff psiBar psiHat
  simp_rw [hopBar, hopHat, hdt_eq, hσA] at hpair
  have hrhs_eq : (∑ i : Fin I, (ε * (mesh.cellWidth i / (base.speed * base.dt)) +
      ε * base.sigmaA i * mesh.cellWidth i) *
      ∑ m : Fin M, quad.weight m * ((psiBar m i) ^ 2 + (1 / 3) * (psiHat m i) ^ 2)) =
      ε * M_norm + ε * A_norm := by
    simp only [M_norm, A_norm, Finset.mul_sum]; rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun m _ ↦ by ring
  rw [hrhs_eq] at hpair
  have hyoung : (∑ i : Fin I, ∑ m : Fin M, quad.weight m *
      (psiBar m i * (ε * (mesh.cellWidth i / (base.speed * base.dt)) *
          (psiBarPrev m i + (base.speed * base.dt / 2) * base.sourceBar i)) +
        (1 / 3) * psiHat m i * (ε * (mesh.cellWidth i / (base.speed * base.dt)) *
          (psiHatStar m i + (base.speed * base.dt / 2) * base.sourceHat i)))) ≤
      (1 / 2) * (ε * M_norm) + (1 / 2) * (ε * (B / (base.speed * base.dt))) := by
    have hB_eq : (1 / 2) * (ε * (B / (base.speed * base.dt))) =
        ∑ i : Fin I, ∑ m : Fin M, (1 / 2) * (ε * (mesh.cellWidth i / (base.speed * base.dt))) *
          quad.weight m *
            ((|psiBarPrev m i| + (base.speed * base.dt / 2) * |base.sourceBar i|) ^ 2 +
              (1 / 3) * (C + (base.speed * base.dt / 2) * |base.sourceHat i|) ^ 2) := by
      simp only [B, diffusiveEnergyBound, Finset.sum_div, Finset.mul_sum]
      refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_; field_simp [hvdt0]
    have hM_eq : (1 / 2) * (ε * M_norm) =
        ∑ i : Fin I, ∑ m : Fin M, (1 / 2) * (ε * (mesh.cellWidth i / (base.speed * base.dt))) *
          quad.weight m * ((psiBar m i) ^ 2 + (1 / 3) * (psiHat m i) ^ 2) := by
      simp only [M_norm, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hM_eq, hB_eq, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_; rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun m _ ↦ modal_young_pointwise
      (mul_nonneg hε_pos.le (div_pos (mesh.cellWidth_pos i) hvdt_pos).le) (quad.weight_pos m).le
      (psiBar m i) _ (psiHat m i) _ _ _ ?_ ?_ <;>
    · rw [← sq_abs (_ + _)]; refine pow_le_pow_left₀ (abs_nonneg _)
        ((abs_add_le _ _).trans (add_le_add (by first | exact hstar m i | exact le_rfl) ?_)) 2
      rw [abs_mul, abs_of_pos (by positivity : 0 < base.speed * base.dt / 2)]
  change _ = ε * M_norm + ε * A_norm + S_norm + U_norm at hpair
  have hM_le2 : M_norm ≤ B / (base.speed * base.dt) := le_of_mul_le_mul_left
    (le_of_mul_le_mul_left (by linarith [mul_nonneg hε_pos.le hA_nn, hS_nn, hU_nn])
      (by norm_num : (0 : ℝ) < 1 / 2)) hε_pos
  have hmul := mul_le_mul_of_nonneg_left hM_le2 hvdt_pos.le
  rw [mul_div_cancel₀ _ hvdt0] at hmul
  refine ⟨?_, ?_⟩
  · rwa [show (base.speed * base.dt) * M_norm = ∑ i : Fin I, mesh.cellWidth i *
        ∑ m : Fin M, quad.weight m * ((psiBar m i) ^ 2 + (1 / 3) * (psiHat m i) ^ 2) by
      dsimp only [M_norm]; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [← mul_assoc, mul_div_cancel₀ _ hvdt0]] at hmul
  · linarith [mul_nonneg hε_pos.le hM_nn, mul_nonneg hε_pos.le hA_nn,
      show (1 / 2) * (ε * (B / (base.speed * base.dt))) =
        (B / (2 * base.speed * base.dt)) * ε by ring]

/-- **Uniform $O(1)$ modal $L^2$ boundedness**: for any uniformly bounded FSM approximation family
`psiHatStar`, every family of `IsModifiedLDBEStep` solutions in the diffusive scaling satisfies an
$\varepsilon$-independent cell-weighted modal $L^2$ bound. -/
theorem diffusive_modal_l2_bounded {I M : ℕ} (mesh : SlabMesh I)
    (quad : AngularQuadrature M) (base : DiffusiveBaseCoeff I)
    (psiBarPrev : Fin M → Fin I → ℝ) (psiHatStar : ℝ → Fin M → Fin I → ℝ)
    (psiBar psiHat : ℝ → Fin M → Fin I → ℝ) (psiEdge : ℝ → Fin M → Fin (I + 1) → ℝ)
    (hBdd : IsUniformlyBoundedFSM psiHatStar)
    (hSol : ∀ ε (hε : IsAdmissibleDiffusiveScale base ε),
      IsModifiedLDBEStep mesh quad (diffusiveStepCoeff M base hε)
        psiBarPrev (psiHatStar ε) (psiBar ε) (psiHat ε) (psiEdge ε)) :
    ∃ B ≥ 0, ∀ ε (_hε : IsAdmissibleDiffusiveScale base ε),
      ∑ i : Fin I, mesh.cellWidth i *
        ∑ m : Fin M, quad.weight m * ((psiBar ε m i) ^ 2 + (1 / 3) * (psiHat ε m i) ^ 2) ≤ B := by
  obtain ⟨C, hC, hstar⟩ := hBdd
  exact ⟨diffusiveEnergyBound mesh quad base psiBarPrev C,
    diffusiveEnergyBound_nonneg mesh quad base psiBarPrev C, fun ε hε ↦
    (diffusive_step_energy_ineq mesh quad base psiBarPrev hε hC (hstar ε hε.1) (hSol ε hε)).1⟩

/-- Quantitative $O(\varepsilon)$ angular anisotropy bound in the thick-diffusion regime whenever
$2\varepsilon^2\sigma_{a,i} \le \sigma_{t,i}$ for all cells $i$. -/
theorem diffusive_anisotropy_bound {I M : ℕ} (mesh : SlabMesh I)
    (quad : AngularQuadrature M) (base : DiffusiveBaseCoeff I)
    (psiBarPrev : Fin M → Fin I → ℝ) (psiHatStar : ℝ → Fin M → Fin I → ℝ)
    (psiBar psiHat : ℝ → Fin M → Fin I → ℝ) (psiEdge : ℝ → Fin M → Fin (I + 1) → ℝ)
    (hBdd : IsUniformlyBoundedFSM psiHatStar)
    (hSol : ∀ ε (hε : IsAdmissibleDiffusiveScale base ε),
      IsModifiedLDBEStep mesh quad (diffusiveStepCoeff M base hε)
        psiBarPrev (psiHatStar ε) (psiBar ε) (psiHat ε) (psiEdge ε)) :
    ∃ D ≥ 0, ∀ ε (_hε : IsAdmissibleDiffusiveScale base ε),
      (∀ i, 2 * ε ^ 2 * base.sigmaA i ≤ base.sigmaT i) →
      ∀ m i,
        |psiBar ε m i - (1 / 2) * discScalarMoment quad (fun m' ↦ psiBar ε m' i)| ≤ D * ε ∧
        |psiHat ε m i - (1 / 2) * discScalarMoment quad (fun m' ↦ psiHat ε m' i)| ≤ D * ε := by
  obtain ⟨C, hC, hstar⟩ := hBdd
  set B := diffusiveEnergyBound mesh quad base psiBarPrev C; set K := B / (2 * base.speed * base.dt)
  have hK_nn : 0 ≤ K := div_nonneg (diffusiveEnergyBound_nonneg mesh quad base psiBarPrev C)
    (by positivity [base.speed_pos, base.dt_pos])
  let wTbl : Fin I → Fin M → ℝ := fun j m' ↦ base.sigmaT j * mesh.cellWidth j * quad.weight m'
  have hw_pos : ∀ j m', 0 < wTbl j m' := fun j m' ↦
    mul_pos (mul_pos (base.sigmaT_pos j) (mesh.cellWidth_pos j)) (quad.weight_pos m')
  refine ⟨∑ j : Fin I, ∑ m' : Fin M, Real.sqrt (3 * (2 * K) / wTbl j m'),
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _,
    fun ε hε hε2 m i ↦ ?_⟩
  have hSU :=
    (diffusive_step_energy_ineq mesh quad base psiBarPrev hε hC (hstar ε hε.1) (hSol ε hε)).2
  have hU_nn := upwindStreamingEnergy_nonneg quad (psiBar ε) (psiHat ε)
  have hσ_pos : 0 < base.sigmaT i / (2 * ε) * mesh.cellWidth i :=
    mul_pos (div_pos (base.sigmaT_pos i) (by have h := hε.1; positivity)) (mesh.cellWidth_pos i)
  let f := fun m' ↦ psiBar ε m' i - (1 / 2) * discScalarMoment quad (fun m'' ↦ psiBar ε m'' i)
  let g := fun m' ↦ psiHat ε m' i - (1 / 2) * discScalarMoment quad (fun m'' ↦ psiHat ε m'' i)
  have hterm_i := Finset.single_le_sum (f := fun j : Fin I ↦
      (diffusiveStepCoeff M base hε).sigmaS j * mesh.cellWidth j *
        ∑ m' : Fin M, quad.weight m' * ((psiBar ε m' j -
          (1 / 2) * discScalarMoment quad (fun m'' ↦ psiBar ε m'' j)) ^ 2 + (1 / 3) *
          (psiHat ε m' j - (1 / 2) * discScalarMoment quad (fun m'' ↦ psiHat ε m'' j)) ^ 2))
    (fun j _ ↦ mul_nonneg (mul_nonneg ((diffusiveStepCoeff M base hε).sigmaS_nonneg j)
      (mesh.cellWidth_pos j).le) (quad_modal_sq_nonneg quad _ _)) (Finset.mem_univ i)
  have hterm_m := Finset.single_le_sum (f := fun m' : Fin M ↦
      quad.weight m' * ((f m') ^ 2 + (1 / 3) * (g m') ^ 2))
    (fun m' _ ↦ mul_nonneg (quad.weight_pos m').le
      (add_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) (sq_nonneg _)))) (Finset.mem_univ m)
  have hsingle : (base.sigmaT i / (2 * ε) * mesh.cellWidth i) *
      (quad.weight m * ((f m) ^ 2 + (1 / 3) * (g m) ^ 2)) ≤ K * ε := by
    have h1 := mul_le_mul_of_nonneg_left hterm_m hσ_pos.le
    have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (diffusive_sigmaS_ge_half (M := M) base hε hε2 i) (mesh.cellWidth_pos i).le)
      (quad_modal_sq_nonneg quad f g); linarith
  have hprod : wTbl i m * ((f m) ^ 2 + (1 / 3) * (g m) ^ 2) ≤ (2 * K) * ε ^ 2 := by
    have hdiv : (wTbl i m * ((f m) ^ 2 + (1 / 3) * (g m) ^ 2)) / (2 * ε) ≤ K * ε := by
      rwa [show (wTbl i m * ((f m) ^ 2 + (1 / 3) * (g m) ^ 2)) / (2 * ε) =
          (base.sigmaT i / (2 * ε) * mesh.cellWidth i) *
            (quad.weight m * ((f m) ^ 2 + (1 / 3) * (g m) ^ 2)) by
        simp only [wTbl]; field_simp [hε.1.ne']]
    rw [div_le_iff₀ (by have h := hε.1; positivity)] at hdiv; linarith
  exact abs_pair_le_of_weighted_modal_sq wTbl hw_pos (by positivity) hε.1.le i m hprod

private theorem eventually_admissible_two_sq {I : ℕ} (base : DiffusiveBaseCoeff I) :
    ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      IsAdmissibleDiffusiveScale base ε ∧ ∀ j, 2 * ε ^ 2 * base.sigmaA j ≤ base.sigmaT j :=
  (eventually_isAdmissibleDiffusiveScale base).and
    ((eventually_forall_two_mul_sq_sigmaA_le base).mono fun _ h ↦ h.2)

private theorem tendsto_of_abs_le_const_mul_eventually {f : ℝ → ℝ} (C : ℝ)
    (hf : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), |f ε| ≤ C * ε) :
    Filter.Tendsto f (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds 0) := by
  have ht2 : Filter.Tendsto (fun ε : ℝ ↦ C * ε) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    simpa using (Continuous.tendsto (by fun_prop : Continuous fun ε : ℝ ↦ C * ε) 0).mono_left
      nhdsWithin_le_nhds
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using ht2.neg) ht2
    (hf.mono fun _ h ↦ (abs_le.mp h).1) (hf.mono fun _ h ↦ (abs_le.mp h).2)

/-- **Leading-order isotropy**: as $\varepsilon \to 0^+$, both the cell-average angular flux
$\bar{\psi}_{m,i}^\varepsilon$ and the angular FSM $\hat{\psi}_{m,i}^\varepsilon$ converge to
their isotropic $P_0$ averages $\frac{1}{2}\bar{\phi}_i^\varepsilon$ and
$\frac{1}{2}\hat{\phi}_i^\varepsilon$. -/
theorem tendsto_diffusive_anisotropy_zero {I M : ℕ} (mesh : SlabMesh I)
    (quad : AngularQuadrature M) (base : DiffusiveBaseCoeff I)
    (psiBarPrev : Fin M → Fin I → ℝ) (psiHatStar : ℝ → Fin M → Fin I → ℝ)
    (psiBar psiHat : ℝ → Fin M → Fin I → ℝ) (psiEdge : ℝ → Fin M → Fin (I + 1) → ℝ)
    (hBdd : IsUniformlyBoundedFSM psiHatStar)
    (hSol : ∀ ε (hε : IsAdmissibleDiffusiveScale base ε),
      IsModifiedLDBEStep mesh quad (diffusiveStepCoeff M base hε)
        psiBarPrev (psiHatStar ε) (psiBar ε) (psiHat ε) (psiEdge ε))
    (m : Fin M) (i : Fin I) :
    Filter.Tendsto
      (fun ε ↦ psiBar ε m i - (1 / 2) * discScalarMoment quad (fun m' ↦ psiBar ε m' i))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) ∧
    Filter.Tendsto
      (fun ε ↦ psiHat ε m i - (1 / 2) * discScalarMoment quad (fun m' ↦ psiHat ε m' i))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  obtain ⟨D, _, hD⟩ := diffusive_anisotropy_bound mesh quad base psiBarPrev psiHatStar
    psiBar psiHat psiEdge hBdd hSol
  have hev := eventually_admissible_two_sq base
  exact ⟨tendsto_of_abs_le_const_mul_eventually D (hev.mono fun ε ⟨hε, hε2⟩ ↦ (hD ε hε hε2 m i).1),
    tendsto_of_abs_le_const_mul_eventually D (hev.mono fun ε ⟨hε, hε2⟩ ↦ (hD ε hε hε2 m i).2)⟩

private theorem tendsto_of_sq_le_const_mul_eventually {f : ℝ → ℝ} (C : ℝ)
    (hf : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), 0 ≤ ε ∧ f ε ^ 2 ≤ C * ε) :
    Filter.Tendsto f (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds 0) := by
  have habs : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      -Real.sqrt (C * ε) ≤ f ε ∧ f ε ≤ Real.sqrt (C * ε) :=
    hf.mono fun _ ⟨_, hsq⟩ ↦ by rw [← abs_le, ← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hsq
  have hsqrt : Filter.Tendsto (fun ε : ℝ ↦ Real.sqrt (C * ε))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have hcont : Continuous fun ε : ℝ ↦ Real.sqrt (C * ε) := by fun_prop
    simpa [mul_zero, Real.sqrt_zero] using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using hsqrt.neg) hsqrt
    (habs.mono fun _ h ↦ h.1) (habs.mono fun _ h ↦ h.2)

private theorem diffusive_upwindStreamingEnergy_bound {I M : ℕ} (mesh : SlabMesh I)
    (quad : AngularQuadrature M) (base : DiffusiveBaseCoeff I)
    (psiBarPrev : Fin M → Fin I → ℝ) (psiHatStar : ℝ → Fin M → Fin I → ℝ)
    (psiBar psiHat : ℝ → Fin M → Fin I → ℝ) (psiEdge : ℝ → Fin M → Fin (I + 1) → ℝ)
    (hBdd : IsUniformlyBoundedFSM psiHatStar)
    (hSol : ∀ ε (hε : IsAdmissibleDiffusiveScale base ε),
      IsModifiedLDBEStep mesh quad (diffusiveStepCoeff M base hε)
        psiBarPrev (psiHatStar ε) (psiBar ε) (psiHat ε) (psiEdge ε)) :
    ∃ K ≥ 0, ∀ ε (_hε : IsAdmissibleDiffusiveScale base ε),
      upwindStreamingEnergy quad (psiBar ε) (psiHat ε) ≤ K * ε := by
  obtain ⟨C, hC, hstar⟩ := hBdd; set B := diffusiveEnergyBound mesh quad base psiBarPrev C
  refine ⟨B / (2 * base.speed * base.dt),
    div_nonneg (diffusiveEnergyBound_nonneg mesh quad base psiBarPrev C)
      (by positivity [base.speed_pos, base.dt_pos]), fun ε hε ↦ ?_⟩
  exact le_trans (le_add_of_nonneg_left (Finset.sum_nonneg fun i _ ↦ mul_nonneg
    (mul_nonneg ((diffusiveStepCoeff M base hε).sigmaS_nonneg i) (mesh.cellWidth_pos i).le)
    (quad_modal_sq_nonneg quad _ _)))
    (diffusive_step_energy_ineq mesh quad base psiBarPrev hε hC (hstar ε hε.1) (hSol ε hε)).2

/-- **Interior interface continuity of the angular flux**: for every ordinate $m$ and interior
cell interface $j + 1 < I$, the LD angular-flux corner jump vanishes as $\varepsilon \to 0^+$. -/
theorem tendsto_diffusive_angular_interior_jump_zero {I M : ℕ} (mesh : SlabMesh I)
    (quad : AngularQuadrature M) (base : DiffusiveBaseCoeff I)
    (psiBarPrev : Fin M → Fin I → ℝ) (psiHatStar : ℝ → Fin M → Fin I → ℝ)
    (psiBar psiHat : ℝ → Fin M → Fin I → ℝ) (psiEdge : ℝ → Fin M → Fin (I + 1) → ℝ)
    (hBdd : IsUniformlyBoundedFSM psiHatStar)
    (hSol : ∀ ε (hε : IsAdmissibleDiffusiveScale base ε),
      IsModifiedLDBEStep mesh quad (diffusiveStepCoeff M base hε)
        psiBarPrev (psiHatStar ε) (psiBar ε) (psiHat ε) (psiEdge ε))
    (m : Fin M) {j : ℕ} (hj : j + 1 < I) :
    Filter.Tendsto (fun ε ↦
      cornerLeft (psiBar ε m ⟨j + 1, hj⟩) (psiHat ε m ⟨j + 1, hj⟩) -
        cornerRight (psiBar ε m ⟨j, by omega⟩) (psiHat ε m ⟨j, by omega⟩))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  obtain ⟨K, _, hU⟩ := diffusive_upwindStreamingEnergy_bound mesh quad base psiBarPrev psiHatStar
    psiBar psiHat psiEdge hBdd hSol
  have hc_pos : 0 < (1 / 2) * quad.weight m * |quad.ordinate m| :=
    mul_pos (mul_pos (by norm_num) (quad.weight_pos m)) (abs_pos.mpr (quad.ordinate_ne_zero m))
  refine tendsto_of_sq_le_const_mul_eventually
    (K / ((1 / 2) * quad.weight m * |quad.ordinate m|)) ?_
  filter_upwards [eventually_isAdmissibleDiffusiveScale base] with ε hε; refine ⟨hε.1.le, ?_⟩
  have h1 := jump_sq_le_upwindStreamingEnergy quad (psiBar ε) (psiHat ε) m hj
  have h2 := hU ε hε; rw [div_mul_eq_mul_div, le_div_iff₀ hc_pos]; linarith

/-- **Interior interface continuity of the scalar flux**: for every interior cell interface
$j + 1 < I$, the LD scalar-flux corner jump vanishes as $\varepsilon \to 0^+$. -/
theorem tendsto_diffusive_interior_jump_zero {I M : ℕ} (mesh : SlabMesh I)
    (quad : AngularQuadrature M) (base : DiffusiveBaseCoeff I)
    (psiBarPrev : Fin M → Fin I → ℝ) (psiHatStar : ℝ → Fin M → Fin I → ℝ)
    (psiBar psiHat : ℝ → Fin M → Fin I → ℝ) (psiEdge : ℝ → Fin M → Fin (I + 1) → ℝ)
    (hBdd : IsUniformlyBoundedFSM psiHatStar)
    (hSol : ∀ ε (hε : IsAdmissibleDiffusiveScale base ε),
      IsModifiedLDBEStep mesh quad (diffusiveStepCoeff M base hε)
        psiBarPrev (psiHatStar ε) (psiBar ε) (psiHat ε) (psiEdge ε))
    {j : ℕ} (hj : j + 1 < I) :
    Filter.Tendsto (fun ε ↦
      cornerLeft (discScalarMoment quad (fun m ↦ psiBar ε m ⟨j + 1, hj⟩))
        (discScalarMoment quad (fun m ↦ psiHat ε m ⟨j + 1, hj⟩)) -
      cornerRight (discScalarMoment quad (fun m ↦ psiBar ε m ⟨j, by omega⟩))
        (discScalarMoment quad (fun m ↦ psiHat ε m ⟨j, by omega⟩)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  simp_rw [fun ε ↦ show cornerLeft (discScalarMoment quad (fun m ↦ psiBar ε m ⟨j + 1, hj⟩))
        (discScalarMoment quad (fun m ↦ psiHat ε m ⟨j + 1, hj⟩)) -
      cornerRight (discScalarMoment quad (fun m ↦ psiBar ε m ⟨j, by omega⟩))
        (discScalarMoment quad (fun m ↦ psiHat ε m ⟨j, by omega⟩)) =
      ∑ m : Fin M, quad.weight m * (cornerLeft (psiBar ε m ⟨j + 1, hj⟩) (psiHat ε m ⟨j + 1, hj⟩) -
        cornerRight (psiBar ε m ⟨j, by omega⟩) (psiHat ε m ⟨j, by omega⟩)) by
    simp only [cornerLeft_apply, cornerRight_apply, discScalarMoment_apply, mul_sub, mul_add,
      Finset.sum_sub_distrib, Finset.sum_add_distrib]]
  have hsum := tendsto_sum_univ (a := fun _ ↦ (0 : ℝ)) fun m ↦ by
    simpa only [mul_zero] using
      (tendsto_diffusive_angular_interior_jump_zero mesh quad base psiBarPrev psiHatStar
        psiBar psiHat psiEdge hBdd hSol m hj).const_mul (quad.weight m)
  rwa [Finset.sum_const_zero] at hsum

/-- **Zero-inflow boundary corner vanishing**: as $\varepsilon \to 0^+$, incoming boundary
corner angular fluxes vanish at the left boundary ($i = 0$, $\mu_m > 0$) and right boundary
($i = I - 1$, $\mu_m < 0$). -/
theorem tendsto_diffusive_boundary_corner_zero {I M : ℕ} (mesh : SlabMesh I)
    (quad : AngularQuadrature M) (base : DiffusiveBaseCoeff I)
    (psiBarPrev : Fin M → Fin I → ℝ) (psiHatStar : ℝ → Fin M → Fin I → ℝ)
    (psiBar psiHat : ℝ → Fin M → Fin I → ℝ) (psiEdge : ℝ → Fin M → Fin (I + 1) → ℝ)
    (hBdd : IsUniformlyBoundedFSM psiHatStar)
    (hSol : ∀ ε (hε : IsAdmissibleDiffusiveScale base ε),
      IsModifiedLDBEStep mesh quad (diffusiveStepCoeff M base hε)
        psiBarPrev (psiHatStar ε) (psiBar ε) (psiHat ε) (psiEdge ε)) (m : Fin M) :
    (0 < quad.ordinate m → ∀ hI : 0 < I,
      Filter.Tendsto (fun ε ↦ cornerLeft (psiBar ε m ⟨0, hI⟩) (psiHat ε m ⟨0, hI⟩))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)) ∧
    (quad.ordinate m < 0 → ∀ (i : Fin I), ¬ i.val + 1 < I →
      Filter.Tendsto (fun ε ↦ cornerRight (psiBar ε m i) (psiHat ε m i))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)) := by
  obtain ⟨K, _, hU⟩ := diffusive_upwindStreamingEnergy_bound mesh quad base psiBarPrev psiHatStar
    psiBar psiHat psiEdge hBdd hSol
  have hc_pos : 0 < (1 / 2) * quad.weight m * |quad.ordinate m| :=
    mul_pos (mul_pos (by norm_num) (quad.weight_pos m)) (abs_pos.mpr (quad.ordinate_ne_zero m))
  have hwμ : 0 ≤ quad.weight m * |quad.ordinate m| :=
    mul_nonneg (quad.weight_pos m).le (abs_nonneg _)
  have hsum_m_le : ∀ (uBar uHat : Fin M → Fin I → ℝ), let uEdge := upwindEdgeFlux quad 0 0 uBar uHat
      quad.weight m * |quad.ordinate m| * (if 0 < quad.ordinate m then
        (1 / 2) * (uEdge m (Fin.last I)) ^ 2 + (1 / 2) * ∑ i : Fin I,
          (cornerLeft (uBar m i) (uHat m i) - uEdge m i.castSucc) ^ 2
      else (1 / 2) * (uEdge m 0) ^ 2 + (1 / 2) * ∑ i : Fin I,
          (cornerRight (uBar m i) (uHat m i) - uEdge m i.succ) ^ 2) ≤
        upwindStreamingEnergy quad uBar uHat := fun uBar uHat ↦ by
    rw [upwindStreamingEnergy_def]; set uEdge := upwindEdgeFlux quad 0 0 uBar uHat
    refine Finset.single_le_sum (f := fun m' : Fin M ↦ quad.weight m' * |quad.ordinate m'| *
      (if 0 < quad.ordinate m' then (1 / 2) * (uEdge m' (Fin.last I)) ^ 2 + (1 / 2) * ∑ i : Fin I,
          (cornerLeft (uBar m' i) (uHat m' i) - uEdge m' i.castSucc) ^ 2
      else (1 / 2) * (uEdge m' 0) ^ 2 + (1 / 2) * ∑ i : Fin I,
          (cornerRight (uBar m' i) (uHat m' i) - uEdge m' i.succ) ^ 2))
      (fun m' _ ↦ mul_nonneg (mul_nonneg (quad.weight_pos m').le (abs_nonneg _))
        (by split_ifs <;> positivity)) (Finset.mem_univ m)
  refine ⟨fun hm hI ↦ tendsto_of_sq_le_const_mul_eventually
      (K / ((1 / 2) * quad.weight m * |quad.ordinate m|)) ?_,
    fun hm i hi ↦ tendsto_of_sq_le_const_mul_eventually
      (K / ((1 / 2) * quad.weight m * |quad.ordinate m|)) ?_⟩
  · filter_upwards [eventually_isAdmissibleDiffusiveScale base] with ε hε; refine ⟨hε.1.le, ?_⟩
    set uEdge := upwindEdgeFlux quad 0 0 (psiBar ε) (psiHat ε)
    have hm_le := hsum_m_le (psiBar ε) (psiHat ε); simp only [hm, ↓reduceIte] at hm_le
    have h0 : uEdge m (⟨0, hI⟩ : Fin I).castSucc = 0 := by
      rw [show (⟨0, hI⟩ : Fin I).castSucc = 0 by ext; rfl]
      exact upwindEdgeFlux_zero_of_pos quad 0 0 (psiBar ε) (psiHat ε) hm
    have hi_le := Finset.single_le_sum (f := fun i : Fin I ↦
      (cornerLeft (psiBar ε m i) (psiHat ε m i) - uEdge m i.castSucc) ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ (⟨0, hI⟩ : Fin I))
    rw [h0, sub_zero] at hi_le
    have hterm := mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_left hi_le (by norm_num : (0 : ℝ) ≤ 1 / 2)).trans
        (le_add_of_nonneg_left (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)
          (sq_nonneg (uEdge m (Fin.last I)))))) hwμ
    have h2 := hU ε hε; rw [div_mul_eq_mul_div, le_div_iff₀ hc_pos]; linarith
  · filter_upwards [eventually_isAdmissibleDiffusiveScale base] with ε hε; refine ⟨hε.1.le, ?_⟩
    set uEdge := upwindEdgeFlux quad 0 0 (psiBar ε) (psiHat ε)
    have hm_le := hsum_m_le (psiBar ε) (psiHat ε); simp only [not_lt.mpr hm.le, ↓reduceIte] at hm_le
    have hlast : uEdge m i.succ = 0 := by
      rw [show i.succ = Fin.last I by ext; simp; omega]
      exact upwindEdgeFlux_last_of_neg quad 0 0 (psiBar ε) (psiHat ε) hm
    have hi_le := Finset.single_le_sum (f := fun i' : Fin I ↦
      (cornerRight (psiBar ε m i') (psiHat ε m i') - uEdge m i'.succ) ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
    rw [hlast, sub_zero] at hi_le
    have hterm := mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_left hi_le (by norm_num : (0 : ℝ) ≤ 1 / 2)).trans
        (le_add_of_nonneg_left (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)
          (sq_nonneg (uEdge m 0))))) hwμ
    have h2 := hU ε hε; rw [div_mul_eq_mul_div, le_div_iff₀ hc_pos]; linarith

/-- **Discrete Fick's diffusion law limit**: along any $\varepsilon \to 0^+$ limit of scalar-flux
moments $(\bar{\phi}^\varepsilon, \hat{\phi}^\varepsilon) \to (\bar{\phi}^0, \hat{\phi}^0)$, the
rescaled cell-average angular current $\frac{1}{\varepsilon}\bar{J}_i^\varepsilon$ converges to
$-\frac{1}{3\sigma_{t,i}\Delta x_i}(\phi_{R,i}^0 - \phi_{L,i}^0)$, completely independent of the
reduced-memory FSM choice $\hat{\psi}^{\star,n-1}$. -/
theorem tendsto_diffusive_ficks_law {I M : ℕ} (mesh : SlabMesh I)
    (quad : AngularQuadrature M) (base : DiffusiveBaseCoeff I)
    (psiBarPrev : Fin M → Fin I → ℝ) (psiHatStar : ℝ → Fin M → Fin I → ℝ)
    (psiBar psiHat : ℝ → Fin M → Fin I → ℝ) (psiEdge : ℝ → Fin M → Fin (I + 1) → ℝ)
    (phiBar0 phiHat0 : Fin I → ℝ)
    (hBdd : IsUniformlyBoundedFSM psiHatStar)
    (hSol : ∀ ε (hε : IsAdmissibleDiffusiveScale base ε),
      IsModifiedLDBEStep mesh quad (diffusiveStepCoeff M base hε)
        psiBarPrev (psiHatStar ε) (psiBar ε) (psiHat ε) (psiEdge ε))
    (hphiBar : ∀ j, Filter.Tendsto (fun ε ↦ discScalarMoment quad (fun m ↦ psiBar ε m j))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (phiBar0 j)))
    (hphiHat : ∀ j, Filter.Tendsto (fun ε ↦ discScalarMoment quad (fun m ↦ psiHat ε m j))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (phiHat0 j)))
    (i : Fin I) :
    Filter.Tendsto (fun ε ↦ (1 / ε) * discCurrentMoment quad (fun m ↦ psiBar ε m i))
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (-(1 / (3 * base.sigmaT i * mesh.cellWidth i)) *
        (cornerRight (phiBar0 i) (phiHat0 i) - cornerLeft (phiBar0 i) (phiHat0 i)))) := by
  have : Filter.NeBot (nhdsWithin (0 : ℝ) (Set.Ioi 0)) :=
    mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioi]; exact le_rfl)
  have hbar_lim : ∀ m j, Filter.Tendsto (fun ε ↦ psiBar ε m j)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds ((1 / 2) * phiBar0 j)) := fun m j ↦ by
    simpa [zero_add] using ((tendsto_diffusive_anisotropy_zero mesh quad base psiBarPrev
      psiHatStar psiBar psiHat psiEdge hBdd hSol m j).1.add
      ((hphiBar j).const_mul (1 / 2))).congr (fun _ ↦ sub_add_cancel _ _)
  have hhat_lim : ∀ m j, Filter.Tendsto (fun ε ↦ psiHat ε m j)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds ((1 / 2) * phiHat0 j)) := fun m j ↦ by
    simpa [zero_add] using ((tendsto_diffusive_anisotropy_zero mesh quad base psiBarPrev
      psiHatStar psiBar psiHat psiEdge hBdd hSol m j).2.add
      ((hphiHat j).const_mul (1 / 2))).congr (fun _ ↦ sub_add_cancel _ _)
  have hcr_lim : ∀ m j, Filter.Tendsto (fun ε ↦ cornerRight (psiBar ε m j) (psiHat ε m j))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds ((1 / 2) * cornerRight (phiBar0 j) (phiHat0 j))) :=
    fun m j ↦ by
      simp only [cornerRight_apply]; simpa [mul_add] using (hbar_lim m j).add (hhat_lim m j)
  have hcl_lim : ∀ m j, Filter.Tendsto (fun ε ↦ cornerLeft (psiBar ε m j) (psiHat ε m j))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds ((1 / 2) * cornerLeft (phiBar0 j) (phiHat0 j))) :=
    fun m j ↦ by
      simp only [cornerLeft_apply]; simpa [mul_sub] using (hbar_lim m j).sub (hhat_lim m j)
  have hsol_ev : ∀ᶠ ε in nhdsWithin 0 (Set.Ioi 0),
      ∃ hε : IsAdmissibleDiffusiveScale base ε,
        IsFixedSourceSweep mesh quad (diffusiveStepCoeff M base hε)
          (fun j ↦ discScalarMoment quad (fun m ↦ psiBar ε m j))
          (fun j ↦ discScalarMoment quad (fun m ↦ psiHat ε m j))
          psiBarPrev (psiHatStar ε) (psiBar ε) (psiHat ε) (psiEdge ε) :=
    (eventually_isAdmissibleDiffusiveScale base).mono fun ε hε ↦
      ⟨hε, (isModifiedLDBEStep_iff _ _ _ _ _ _ _ _).mp (hSol ε hε)⟩
  have hedgeR : ∀ m, Filter.Tendsto (fun ε ↦ psiEdge ε m i.succ)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds ((1 / 2) * cornerRight (phiBar0 i) (phiHat0 i))) := by
    intro m; rcases lt_trichotomy (quad.ordinate m) 0 with hneg | hzero | hpos
    · by_cases hi : i.val + 1 < I
      · let iNext : Fin I := ⟨i.val + 1, hi⟩
        have hjmp := tendsto_diffusive_angular_interior_jump_zero mesh quad base psiBarPrev
          psiHatStar psiBar psiHat psiEdge hBdd hSol m hi
        have hfin : (⟨i.val, by omega⟩ : Fin I) = i := Fin.ext rfl
        have hlim : Filter.Tendsto (fun ε ↦ cornerLeft (psiBar ε m iNext) (psiHat ε m iNext))
            (nhdsWithin 0 (Set.Ioi 0)) (nhds ((1 / 2) * cornerRight (phiBar0 i) (phiHat0 i))) := by
          simpa [iNext, hfin, sub_add_cancel, zero_add] using hjmp.add (hcr_lim m i)
        refine hlim.congr' (hsol_ev.mono fun ε ⟨_, hs⟩ ↦ ?_)
        rw [isFixedSourceSweep_def] at hs; rw [show i.succ = iNext.castSucc by ext; simp [iNext]]
        exact ((hs.2.2.1 m iNext).1 hneg).symm
      · have hzero_lim : (0 : ℝ) = (1 / 2) * cornerRight (phiBar0 i) (phiHat0 i) :=
          tendsto_nhds_unique ((tendsto_diffusive_boundary_corner_zero mesh quad base psiBarPrev
            psiHatStar psiBar psiHat psiEdge hBdd hSol m).2 hneg i hi) (hcr_lim m i)
        rw [← hzero_lim]; refine tendsto_const_nhds.congr' (hsol_ev.mono fun ε ⟨_, hs⟩ ↦ ?_)
        rw [isFixedSourceSweep_def] at hs; rw [show i.succ = Fin.last I by ext; simp; omega]
        exact ((hs.2.2.2 m).2 hneg).symm
    · exact absurd hzero (quad.ordinate_ne_zero m)
    · refine (hcr_lim m i).congr' (hsol_ev.mono fun ε ⟨_, hs⟩ ↦ ?_)
      rw [isFixedSourceSweep_def] at hs; exact ((hs.2.2.1 m i).2 hpos).symm
  have hedgeL : ∀ m, Filter.Tendsto (fun ε ↦ psiEdge ε m i.castSucc)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds ((1 / 2) * cornerLeft (phiBar0 i) (phiHat0 i))) := by
    intro m; rcases lt_trichotomy (quad.ordinate m) 0 with hneg | hzero | hpos
    · refine (hcl_lim m i).congr' (hsol_ev.mono fun ε ⟨_, hs⟩ ↦ ?_)
      rw [isFixedSourceSweep_def] at hs; exact ((hs.2.2.1 m i).1 hneg).symm
    · exact absurd hzero (quad.ordinate_ne_zero m)
    · by_cases hi : 0 < i.val
      · let iPrev : Fin I := ⟨i.val - 1, by omega⟩
        have hjmp := tendsto_diffusive_angular_interior_jump_zero mesh quad base psiBarPrev
          psiHatStar psiBar psiHat psiEdge hBdd hSol m (j := i.val - 1) (by omega)
        rw [show (⟨(i.val - 1) + 1, by omega⟩ : Fin I) = i by ext; simp; omega] at hjmp
        have hlim : Filter.Tendsto (fun ε ↦ cornerRight (psiBar ε m iPrev) (psiHat ε m iPrev))
            (nhdsWithin 0 (Set.Ioi 0)) (nhds ((1 / 2) * cornerLeft (phiBar0 i) (phiHat0 i))) := by
          simpa [iPrev] using (hcl_lim m i).sub hjmp
        refine hlim.congr' (hsol_ev.mono fun ε ⟨_, hs⟩ ↦ ?_)
        rw [isFixedSourceSweep_def] at hs
        rw [show i.castSucc = iPrev.succ by ext; simp [iPrev]; omega]
        exact ((hs.2.2.1 m iPrev).2 hpos).symm
      · have hI : 0 < I := lt_of_le_of_lt (Nat.zero_le _) i.isLt
        have hi0 : i = ⟨0, hI⟩ := Fin.ext (by simp; omega)
        have hzero_lim : (0 : ℝ) = (1 / 2) * cornerLeft (phiBar0 i) (phiHat0 i) := by
          rw [hi0]
          exact tendsto_nhds_unique ((tendsto_diffusive_boundary_corner_zero mesh quad base
            psiBarPrev psiHatStar psiBar psiHat psiEdge hBdd hSol m).1 hpos hI) (hcl_lim m ⟨0, hI⟩)
        rw [← hzero_lim]; refine tendsto_const_nhds.congr' (hsol_ev.mono fun ε ⟨_, hs⟩ ↦ ?_)
        rw [isFixedSourceSweep_def] at hs; rw [show i.castSucc = 0 by rw [hi0]; ext; rfl]
        exact ((hs.2.2.2 m).1 hpos).symm
  have hcur_lim : Filter.Tendsto (fun ε ↦ discCurrentMoment quad (fun m ↦ psiBar ε m i))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    simp only [discCurrentMoment_apply]
    have hsum_lim := tendsto_sum_univ fun m ↦
      (hbar_lim m i).const_mul (quad.weight m * quad.ordinate m)
    rwa [show ∑ m : Fin M, quad.weight m * quad.ordinate m * ((1 / 2) * phiBar0 i) = 0 by
      rw [← Finset.sum_mul, quad.sum_weight_mul_ordinate, zero_mul]] at hsum_lim
  have hmom_eq : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      (1 / ε) * discCurrentMoment quad (fun m ↦ psiBar ε m i) =
        -(1 / (base.sigmaT i * mesh.cellWidth i)) *
          (ε * (mesh.cellWidth i / (base.speed * base.dt)) *
            (discCurrentMoment quad (fun m ↦ psiBar ε m i) -
              discCurrentMoment quad (fun m ↦ psiBarPrev m i)) +
            ∑ m : Fin M, quad.weight m * (quad.ordinate m) ^ 2 *
              (psiEdge ε m i.succ - psiEdge ε m i.castSucc)) := by
    filter_upwards [hsol_ev] with ε ⟨hε, hs⟩; rw [isFixedSourceSweep_def] at hs
    set L : ℝ := ∑ m : Fin M, (quad.weight m * quad.ordinate m) *
      ((mesh.cellWidth i / ((base.speed / ε) * base.dt)) * (psiBar ε m i - psiBarPrev m i) +
        quad.ordinate m * (psiEdge ε m i.succ - psiEdge ε m i.castSucc) +
        (base.sigmaT i / ε) * mesh.cellWidth i * psiBar ε m i)
    have hsum : L = 0 := by
      calc L = ∑ m : Fin M, (quad.weight m * quad.ordinate m) *
            ((mesh.cellWidth i / 2) * ((base.sigmaT i / ε - ε * base.sigmaA i) *
              discScalarMoment quad (fun m' ↦ psiBar ε m' i) + ε * base.sourceBar i)) :=
          Finset.sum_congr rfl fun m _ ↦ by
            have h0 := hs.1 m i; dsimp only [diffusiveStepCoeff] at h0; rw [h0]
        _ = 0 := by rw [← Finset.sum_mul, quad.sum_weight_mul_ordinate, zero_mul]
    have hL_eq : L = ε * (mesh.cellWidth i / (base.speed * base.dt)) *
        (discCurrentMoment quad (fun m ↦ psiBar ε m i) -
          discCurrentMoment quad (fun m ↦ psiBarPrev m i)) +
        (∑ m : Fin M, quad.weight m * (quad.ordinate m) ^ 2 *
          (psiEdge ε m i.succ - psiEdge ε m i.castSucc)) +
        ((1 / ε) * discCurrentMoment quad (fun m ↦ psiBar ε m i)) *
          (base.sigmaT i * mesh.cellWidth i) := by
      simp only [L, discCurrentMoment_apply, Finset.mul_sum, Finset.sum_mul,
        ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      field_simp [hε.1.ne', base.speed_pos.ne', base.dt_pos.ne']
    have hdiv := eq_div_of_mul_eq (mul_ne_zero (base.sigmaT_pos i).ne' (mesh.cellWidth_pos i).ne')
      (show ((1 / ε) * discCurrentMoment quad (fun m ↦ psiBar ε m i)) *
          (base.sigmaT i * mesh.cellWidth i) = -(ε * (mesh.cellWidth i / (base.speed * base.dt)) *
          (discCurrentMoment quad (fun m ↦ psiBar ε m i) -
            discCurrentMoment quad (fun m ↦ psiBarPrev m i)) +
          ∑ m : Fin M, quad.weight m * (quad.ordinate m) ^ 2 *
            (psiEdge ε m i.succ - psiEdge ε m i.castSucc)) by linarith)
    rw [hdiv]; ring
  have hdt_lim : Filter.Tendsto (fun ε : ℝ ↦
      ε * (mesh.cellWidth i / (base.speed * base.dt)) *
        (discCurrentMoment quad (fun m ↦ psiBar ε m i) -
          discCurrentMoment quad (fun m ↦ psiBarPrev m i)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    simpa using ((Filter.tendsto_id.mono_left nhdsWithin_le_nhds).mul_const
      (mesh.cellWidth i / (base.speed * base.dt))).mul (hcur_lim.sub tendsto_const_nhds)
  have hstr_lim : Filter.Tendsto (fun ε ↦ ∑ m : Fin M, quad.weight m * (quad.ordinate m) ^ 2 *
      (psiEdge ε m i.succ - psiEdge ε m i.castSucc)) (nhdsWithin 0 (Set.Ioi 0))
      (nhds ((1 / 3) * (cornerRight (phiBar0 i) (phiHat0 i) -
        cornerLeft (phiBar0 i) (phiHat0 i)))) := by
    have hsum := tendsto_sum_univ fun m ↦
      ((hedgeR m).sub (hedgeL m)).const_mul (quad.weight m * (quad.ordinate m) ^ 2)
    have hlim_eq : (∑ m : Fin M, quad.weight m * (quad.ordinate m) ^ 2 *
        ((1 / 2) * cornerRight (phiBar0 i) (phiHat0 i) -
          (1 / 2) * cornerLeft (phiBar0 i) (phiHat0 i))) =
        (1 / 3) * (cornerRight (phiBar0 i) (phiHat0 i) -
          cornerLeft (phiBar0 i) (phiHat0 i)) := by
      simp_rw [← mul_sub, ← mul_assoc, ← Finset.sum_mul, quad.sum_weight_mul_ordinate_sq]; ring
    rwa [hlim_eq] at hsum
  have htot := (hdt_lim.add hstr_lim).const_mul (-(1 / (base.sigmaT i * mesh.cellWidth i)))
  rw [show -(1 / (base.sigmaT i * mesh.cellWidth i)) * (0 + (1 / 3) *
      (cornerRight (phiBar0 i) (phiHat0 i) - cornerLeft (phiBar0 i) (phiHat0 i))) =
      -(1 / (3 * base.sigmaT i * mesh.cellWidth i)) *
        (cornerRight (phiBar0 i) (phiHat0 i) - cornerLeft (phiBar0 i) (phiHat0 i)) by ring] at htot
  exact htot.congr' (hmom_eq.mono fun _ h ↦ h.symm)

/-- Modal form of the discrete Fick's diffusion law limit:
$\frac{1}{\varepsilon}\bar{J}_i^\varepsilon \to
-\frac{2}{3\sigma_{t,i}\Delta x_i^2}\,\Delta x_i\,\hat{\phi}_i^0$. -/
theorem tendsto_diffusive_ficks_law_modal {I M : ℕ} (mesh : SlabMesh I)
    (quad : AngularQuadrature M) (base : DiffusiveBaseCoeff I)
    (psiBarPrev : Fin M → Fin I → ℝ) (psiHatStar : ℝ → Fin M → Fin I → ℝ)
    (psiBar psiHat : ℝ → Fin M → Fin I → ℝ) (psiEdge : ℝ → Fin M → Fin (I + 1) → ℝ)
    (phiBar0 phiHat0 : Fin I → ℝ)
    (hBdd : IsUniformlyBoundedFSM psiHatStar)
    (hSol : ∀ ε (hε : IsAdmissibleDiffusiveScale base ε),
      IsModifiedLDBEStep mesh quad (diffusiveStepCoeff M base hε)
        psiBarPrev (psiHatStar ε) (psiBar ε) (psiHat ε) (psiEdge ε))
    (hphiBar : ∀ j, Filter.Tendsto (fun ε ↦ discScalarMoment quad (fun m ↦ psiBar ε m j))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (phiBar0 j)))
    (hphiHat : ∀ j, Filter.Tendsto (fun ε ↦ discScalarMoment quad (fun m ↦ psiHat ε m j))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (phiHat0 j)))
    (i : Fin I) :
    Filter.Tendsto (fun ε ↦ (1 / ε) * discCurrentMoment quad (fun m ↦ psiBar ε m i))
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (-(2 / (3 * base.sigmaT i * (mesh.cellWidth i) ^ 2)) *
        mesh.cellWidth i * phiHat0 i)) := by
  have h := tendsto_diffusive_ficks_law mesh quad base psiBarPrev psiHatStar psiBar psiHat
    psiEdge phiBar0 phiHat0 hBdd hSol hphiBar hphiHat i
  rwa [← show -(1 / (3 * base.sigmaT i * mesh.cellWidth i)) *
      (cornerRight (phiBar0 i) (phiHat0 i) - cornerLeft (phiBar0 i) (phiHat0 i)) =
      -(2 / (3 * base.sigmaT i * (mesh.cellWidth i) ^ 2)) * mesh.cellWidth i * phiHat0 i by
    rw [cornerRight_sub_cornerLeft]; field_simp [(mesh.cellWidth_pos i).ne']]

/-- Canonical reference LD-BE solution family at scale $\varepsilon$, defined via
`modifiedLDBESolve` on admissible scales and `0` elsewhere. -/
noncomputable def diffusiveRefSol {I M : ℕ} (mesh : SlabMesh I) (quad : AngularQuadrature M)
    (base : DiffusiveBaseCoeff I) (psiBarPrev psiHatPrev : Fin M → Fin I → ℝ) (ε : ℝ) :
    (Fin M → Fin I → ℝ) × (Fin M → Fin I → ℝ) × (Fin M → Fin (I + 1) → ℝ) := by
  classical
  exact if hε : IsAdmissibleDiffusiveScale base ε then
    modifiedLDBESolve mesh quad (diffusiveStepCoeff M base hε) psiBarPrev psiHatPrev else (0, 0, 0)

/-- Unfolds `diffusiveRefSol` to `modifiedLDBESolve` on any admissible diffusive scale. -/
theorem diffusiveRefSol_eq_of_admissible {I M : ℕ} (mesh : SlabMesh I)
    (quad : AngularQuadrature M) (base : DiffusiveBaseCoeff I)
    (psiBarPrev psiHatPrev : Fin M → Fin I → ℝ) {ε : ℝ}
    (hε : IsAdmissibleDiffusiveScale base ε) :
    diffusiveRefSol mesh quad base psiBarPrev psiHatPrev ε =
      modifiedLDBESolve mesh quad (diffusiveStepCoeff M base hε) psiBarPrev psiHatPrev := by
  classical rw [diffusiveRefSol]; split_ifs; rfl

/-- Unfolds `diffusiveRefSol` to `(0, 0, 0)` outside admissible diffusive scales. -/
theorem diffusiveRefSol_eq_zero_of_not_admissible {I M : ℕ} (mesh : SlabMesh I)
    (quad : AngularQuadrature M) (base : DiffusiveBaseCoeff I)
    (psiBarPrev psiHatPrev : Fin M → Fin I → ℝ) {ε : ℝ}
    (hε : ¬ IsAdmissibleDiffusiveScale base ε) :
    diffusiveRefSol mesh quad base psiBarPrev psiHatPrev ε = (0, 0, 0) := by
  classical rw [diffusiveRefSol]; split_ifs; rfl

private theorem diffusive_young_cell_pairing {M : ℕ} (quad : AngularQuadrature M)
    {σt Δx vdt σs ε : ℝ} (hσt : 0 < σt) (hΔx : 0 < Δx) (hε : 0 < ε)
    (hσs : σt * Δx / (2 * ε) ≤ σs * Δx) (u δ : Fin M → ℝ)
    (hδ : discScalarMoment quad δ = 0) :
    (∑ m : Fin M, quad.weight m * ((1 / 3) * u m * (ε * (Δx / vdt) * δ m))) ≤
      σs * Δx * ∑ m : Fin M, quad.weight m *
        ((1 / 3) * (u m - (1 / 2) * discScalarMoment quad u) ^ 2) +
      ε ^ 3 * ((Δx / vdt) ^ 2 / (6 * σt * Δx)) * ∑ m : Fin M, quad.weight m * (δ m) ^ 2 := by
  set phiU := discScalarMoment quad u
  have hctr : (∑ m : Fin M, quad.weight m * ((1 / 3) * u m * (ε * (Δx / vdt) * δ m))) =
      ∑ m : Fin M, quad.weight m *
        ((1 / 3) * (u m - (1 / 2) * phiU) * (ε * (Δx / vdt) * δ m)) := by
    have hsub : ∀ m : Fin M, quad.weight m * ((1 / 3) * (u m - (1 / 2) * phiU) *
        (ε * (Δx / vdt) * δ m)) = quad.weight m * ((1 / 3) * u m * (ε * (Δx / vdt) * δ m)) -
        ((1 / 6) * phiU * (ε * (Δx / vdt))) * (quad.weight m * δ m) := fun _ ↦ by ring
    simp_rw [hsub, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [discScalarMoment_apply] at hδ; rw [hδ, mul_zero, sub_zero]
  rw [hctr]; set α := σt * Δx / (2 * ε)
  have hα_pos : 0 < α := div_pos (mul_pos hσt hΔx) (by positivity)
  have hsum_le : (∑ m : Fin M, quad.weight m *
      ((1 / 3) * (u m - (1 / 2) * phiU) * (ε * (Δx / vdt) * δ m))) ≤
      ∑ m : Fin M, (α * quad.weight m * ((1 / 3) * (u m - (1 / 2) * phiU) ^ 2) +
        ε ^ 3 * ((Δx / vdt) ^ 2 / (6 * σt * Δx)) * quad.weight m * (δ m) ^ 2) := by
    refine Finset.sum_le_sum fun m _ ↦ ?_
    set a := u m - (1 / 2) * phiU; set b := ε * (Δx / vdt) * δ m
    have hab : a * b ≤ α * a ^ 2 + b ^ 2 / (4 * α) := by
      rw [← sub_nonneg, show α * a ^ 2 + b ^ 2 / (4 * α) - a * b =
          (2 * α * a - b) ^ 2 / (4 * α) by field_simp [hα_pos.ne']; ring]; positivity
    have hmul := mul_le_mul_of_nonneg_left hab
      (mul_nonneg (quad.weight_pos m).le (by norm_num : (0 : ℝ) ≤ 1 / 3))
    have hb_eq : (quad.weight m * (1 / 3)) * (b ^ 2 / (4 * α)) =
        ε ^ 3 * ((Δx / vdt) ^ 2 / (6 * σt * Δx)) * quad.weight m * (δ m) ^ 2 := by
      simp only [α, b]; field_simp [hε.ne', hσt.ne', hΔx.ne']; ring
    linarith [show quad.weight m * ((1 / 3) * a * b) = (quad.weight m * (1 / 3)) * (a * b) by ring,
      show (quad.weight m * (1 / 3)) * (α * a ^ 2) = α * quad.weight m * ((1 / 3) * a ^ 2) by ring]
  rw [Finset.sum_add_distrib] at hsum_le
  have h1 : (∑ m : Fin M, α * quad.weight m * ((1 / 3) * (u m - (1 / 2) * phiU) ^ 2)) =
      α * ∑ m : Fin M, quad.weight m * ((1 / 3) * (u m - (1 / 2) * phiU) ^ 2) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have h2 : (∑ m : Fin M, ε ^ 3 * ((Δx / vdt) ^ 2 / (6 * σt * Δx)) * quad.weight m *
      (δ m) ^ 2) = ε ^ 3 * ((Δx / vdt) ^ 2 / (6 * σt * Δx)) *
      ∑ m : Fin M, quad.weight m * (δ m) ^ 2 := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hsum_nn : 0 ≤ ∑ m : Fin M, quad.weight m * ((1 / 3 : ℝ) * (u m - (1 / 2) * phiU) ^ 2) :=
    Finset.sum_nonneg fun m _ ↦
      mul_nonneg (quad.weight_pos m).le (mul_nonneg (by norm_num) (sq_nonneg _))
  linarith [mul_le_mul_of_nonneg_right hσs hsum_nn]

private theorem diffusive_sub_ref_pointwise {I M : ℕ} (mesh : SlabMesh I)
    (quad : AngularQuadrature M) (base : DiffusiveBaseCoeff I)
    (psiBarPrev psiHatPrev psiHatStar psiBar psiHat : Fin M → Fin I → ℝ)
    (psiEdge : Fin M → Fin (I + 1) → ℝ)
    {ε C CPrev : ℝ} (hε : IsAdmissibleDiffusiveScale base ε)
    (hC : 0 ≤ C) (hCPrev : 0 ≤ CPrev)
    (hstar : ∀ m i, |psiHatStar m i| ≤ C) (hprev : ∀ m i, |psiHatPrev m i| ≤ CPrev)
    (hMom : ∀ i, discScalarMoment quad (fun m ↦ psiHatStar m i) =
      discScalarMoment quad (fun m ↦ psiHatPrev m i))
    (hSol : IsModifiedLDBEStep mesh quad (diffusiveStepCoeff M base hε)
      psiBarPrev psiHatStar psiBar psiHat psiEdge)
    (hε2 : ∀ i, 2 * ε ^ 2 * base.sigmaA i ≤ base.sigmaT i) :
    let R : ℝ := ∑ j : Fin I,
      ((mesh.cellWidth j / (base.speed * base.dt)) ^ 2 / (6 * base.sigmaT j * mesh.cellWidth j)) *
        ∑ m : Fin M, quad.weight m * (C + CPrev) ^ 2
    let wTbl : Fin I → Fin M → ℝ :=
      fun j m' ↦ (mesh.cellWidth j / (base.speed * base.dt)) * quad.weight m'
    let D : ℝ := ∑ j : Fin I, ∑ m' : Fin M, Real.sqrt (3 * R / wTbl j m')
    let ref := modifiedLDBESolve mesh quad (diffusiveStepCoeff M base hε) psiBarPrev psiHatPrev
    ∀ m i, |psiBar m i - ref.1 m i| ≤ D * ε ∧ |psiHat m i - ref.2.1 m i| ≤ D * ε := by
  intro R wTbl D ref m i
  have hR_nn : 0 ≤ R := Finset.sum_nonneg fun j _ ↦ mul_nonneg
    (div_nonneg (sq_nonneg _) (by positivity [base.sigmaT_pos j, mesh.cellWidth_pos j]))
    (Finset.sum_nonneg fun m' _ ↦
      mul_nonneg (quad.weight_pos m').le (pow_nonneg (add_nonneg hC hCPrev) 2))
  have hw_pos : ∀ j m', 0 < wTbl j m' := fun j m' ↦
    mul_pos (div_pos (mesh.cellWidth_pos j) base.speed_mul_dt_pos) (quad.weight_pos m')
  set coeff := diffusiveStepCoeff M base hε
  have href := modifiedLDBESolve_spec mesh quad coeff psiBarPrev psiHatPrev
  have hcur := hSol; have hvdt_pos := base.speed_mul_dt_pos; have hε_pos := hε.1
  set uBar : Fin M → Fin I → ℝ := fun m' j ↦ psiBar m' j - ref.1 m' j
  set uHat : Fin M → Fin I → ℝ := fun m' j ↦ psiHat m' j - ref.2.1 m' j
  set δ : Fin M → Fin I → ℝ := fun m' j ↦ psiHatStar m' j - psiHatPrev m' j
  have hedge_cur : psiEdge = upwindEdgeFlux quad 0 0 psiBar psiHat := hcur.psiEdge_eq
  have hedge_ref : ref.2.2 = upwindEdgeFlux quad 0 0 ref.1 ref.2.1 := href.psiEdge_eq
  have hedge_diff : ∀ m' k, psiEdge m' k - ref.2.2 m' k =
      upwindEdgeFlux quad 0 0 uBar uHat m' k := fun m' k ↦ by
    have hadd := upwindEdgeFlux_add quad 0 0 0 0 uBar ref.1 uHat ref.2.1 m' k
    rw [show uBar + ref.1 = psiBar by ext a b; simp [uBar],
      show uHat + ref.2.1 = psiHat by ext a b; simp [uHat],
      show (0 : Fin M → ℝ) + 0 = 0 by simp] at hadd
    rw [hedge_cur, hedge_ref, hadd]; ring
  rw [isModifiedLDBEStep_iff, isFixedSourceSweep_def] at hcur href
  have hmom_sub : ∀ f g : Fin M → ℝ, discScalarMoment quad (fun m' ↦ f m' - g m') =
      discScalarMoment quad f - discScalarMoment quad g := fun f g ↦ by
    simp only [discScalarMoment_apply, mul_sub, Finset.sum_sub_distrib]
  have hopBar : ∀ m' j, ldStepOpBar mesh quad coeff (uBar, uHat) m' j = 0 := fun m' j ↦ by
    have h1 := hcur.1 m' j; have h2 := href.1 m' j
    rw [ldStepOpBar_apply, hmom_sub (fun m'' ↦ psiBar m'' j) (fun m'' ↦ ref.1 m'' j),
      ← hedge_diff m' j.succ, ← hedge_diff m' j.castSucc]
    dsimp only [uBar] at h1 h2 ⊢; simp only [mul_add, mul_sub, mul_assoc] at h1 h2 ⊢; linarith
  have hopHat : ∀ m' j, ldStepOpHat mesh quad coeff (uBar, uHat) m' j =
      ε * (mesh.cellWidth j / (base.speed * base.dt)) * δ m' j := fun m' j ↦ by
    have h1 := hcur.2.1 m' j; have h2 := href.2.1 m' j
    have hdt := diffusive_time_factor_eq (M := M) mesh base hε j
    rw [ldStepOpHat_apply, hmom_sub (fun m'' ↦ psiHat m'' j) (fun m'' ↦ ref.2.1 m'' j),
      ← hedge_diff m' j.succ, ← hedge_diff m' j.castSucc]
    dsimp only [uBar, uHat, δ] at h1 h2 ⊢; rw [hdt] at h1 h2 ⊢
    simp only [mul_add, mul_sub, mul_assoc] at h1 h2 ⊢; linarith
  have hpair := sum_ldStepOp_pairing_eq mesh quad coeff uBar uHat
  simp_rw [hopBar, hopHat, mul_zero, zero_add] at hpair
  have hyoung : ∀ j,
      (∑ m' : Fin M, quad.weight m' * ((1 / 3) * uHat m' j *
        (ε * (mesh.cellWidth j / (base.speed * base.dt)) * δ m' j))) ≤
      coeff.sigmaS j * mesh.cellWidth j * ∑ m' : Fin M, quad.weight m' *
        ((uBar m' j - (1 / 2) * discScalarMoment quad (fun m'' ↦ uBar m'' j)) ^ 2 +
          (1 / 3) * (uHat m' j - (1 / 2) * discScalarMoment quad (fun m'' ↦ uHat m'' j)) ^ 2) +
      ε ^ 3 * ((mesh.cellWidth j / (base.speed * base.dt)) ^ 2 /
        (6 * base.sigmaT j * mesh.cellWidth j)) *
        ∑ m' : Fin M, quad.weight m' * (δ m' j) ^ 2 := fun j ↦ by
    have hσs_le : base.sigmaT j * mesh.cellWidth j / (2 * ε) ≤
        coeff.sigmaS j * mesh.cellWidth j := by
      simpa only [div_mul_eq_mul_div] using mul_le_mul_of_nonneg_right
        (diffusive_sigmaS_ge_half (M := M) base hε hε2 j) (mesh.cellWidth_pos j).le
    have hy := diffusive_young_cell_pairing quad (base.sigmaT_pos j) (mesh.cellWidth_pos j)
      (vdt := base.speed * base.dt) hε_pos hσs_le (fun m' ↦ uHat m' j) (fun m' ↦ δ m' j)
      (by rw [show (fun m' ↦ δ m' j) = fun m' ↦ psiHatStar m' j - psiHatPrev m' j from rfl,
        hmom_sub, hMom j, sub_self])
    exact hy.trans (add_le_add (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m' _ ↦
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sq_nonneg _)) (quad.weight_pos m').le)
      (mul_nonneg (coeff.sigmaS_nonneg j) (mesh.cellWidth_pos j).le)) le_rfl)
  have hmass_lb : ε * ∑ j : Fin I, (mesh.cellWidth j / (base.speed * base.dt)) *
      ∑ m' : Fin M, quad.weight m' * ((uBar m' j) ^ 2 + (1 / 3) * (uHat m' j) ^ 2) ≤
      ∑ j : Fin I, (mesh.cellWidth j / (coeff.speed * coeff.dt) +
          coeff.sigmaA j * mesh.cellWidth j) *
        ∑ m' : Fin M, quad.weight m' * ((uBar m' j) ^ 2 + (1 / 3) * (uHat m' j) ^ 2) := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j _ ↦ ?_; rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (quad_modal_sq_nonneg quad _ _)
    linarith [diffusive_time_factor_eq (M := M) mesh base hε j,
      mul_nonneg (coeff.sigmaA_nonneg j) (mesh.cellWidth_pos j).le]
  have hR_bound : (∑ j : Fin I, ε ^ 3 * ((mesh.cellWidth j / (base.speed * base.dt)) ^ 2 /
      (6 * base.sigmaT j * mesh.cellWidth j)) * ∑ m' : Fin M, quad.weight m' * (δ m' j) ^ 2) ≤
      ε ^ 3 * R := by
    dsimp only [R]; rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j _ ↦ ?_; rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m' _ ↦
      mul_le_mul_of_nonneg_left ?_ (quad.weight_pos m').le) (mul_nonneg (pow_nonneg hε_pos.le 3)
        (div_nonneg (sq_nonneg _) (by positivity [base.sigmaT_pos j, mesh.cellWidth_pos j])))
    rw [← sq_abs (δ m' j)]; exact pow_le_pow_left₀ (abs_nonneg _)
      ((abs_sub _ _).trans (add_le_add (hstar m' j) (hprev m' j))) 2
  have hsum_young := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ hyoung j
  rw [Finset.sum_add_distrib] at hsum_young
  have hU_nn := upwindStreamingEnergy_nonneg quad uBar uHat
  have hmass_le : ∑ j : Fin I, (mesh.cellWidth j / (base.speed * base.dt)) *
      ∑ m' : Fin M, quad.weight m' * ((uBar m' j) ^ 2 + (1 / 3) * (uHat m' j) ^ 2) ≤
      ε ^ 2 * R := le_of_mul_le_mul_left
    (by rw [show ε * (ε ^ 2 * R) = ε ^ 3 * R by ring]; linarith) hε_pos
  have hcell_le : wTbl i m * ((uBar m i) ^ 2 + (1 / 3) * (uHat m i) ^ 2) ≤ R * ε ^ 2 := by
    have h1 := Finset.single_le_sum (f := fun j : Fin I ↦
        (mesh.cellWidth j / (base.speed * base.dt)) *
          ∑ m' : Fin M, quad.weight m' * ((uBar m' j) ^ 2 + (1 / 3) * (uHat m' j) ^ 2))
      (fun j _ ↦ mul_nonneg (div_pos (mesh.cellWidth_pos j) hvdt_pos).le
        (quad_modal_sq_nonneg quad _ _)) (Finset.mem_univ i)
    have h2 := mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := fun m' : Fin M ↦
        quad.weight m' * ((uBar m' i) ^ 2 + (1 / 3) * (uHat m' i) ^ 2))
      (fun m' _ ↦ mul_nonneg (quad.weight_pos m').le (by positivity)) (Finset.mem_univ m))
      (div_pos (mesh.cellWidth_pos i) hvdt_pos).le
    dsimp only [wTbl]; linarith
  exact abs_pair_le_of_weighted_modal_sq wTbl hw_pos hR_nn hε_pos.le i m hcell_le

/-- Quantitative $O(\varepsilon)$ error bound between any scalar-moment-consistent modified LD-BE
step solution and the reference LD-BE solution in the thick-diffusion regime whenever
$2\varepsilon^2\sigma_{a,i} \le \sigma_{t,i}$ for all cells $i$. -/
theorem diffusive_sub_ref_bound {I M : ℕ} (mesh : SlabMesh I) (quad : AngularQuadrature M)
    (base : DiffusiveBaseCoeff I) (psiBarPrev psiHatPrev : Fin M → Fin I → ℝ)
    (psiHatStar : ℝ → Fin M → Fin I → ℝ)
    (psiBar psiHat : ℝ → Fin M → Fin I → ℝ) (psiEdge : ℝ → Fin M → Fin (I + 1) → ℝ)
    (hBdd : IsUniformlyBoundedFSM psiHatStar)
    (hMom : ∀ ε, IsAdmissibleDiffusiveScale base ε →
      ∀ i, discScalarMoment quad (fun m ↦ psiHatStar ε m i) =
        discScalarMoment quad (fun m ↦ psiHatPrev m i))
    (hSol : ∀ ε (hε : IsAdmissibleDiffusiveScale base ε),
      IsModifiedLDBEStep mesh quad (diffusiveStepCoeff M base hε)
        psiBarPrev (psiHatStar ε) (psiBar ε) (psiHat ε) (psiEdge ε)) :
    ∃ D ≥ 0, ∀ ε (hε : IsAdmissibleDiffusiveScale base ε),
      (∀ i, 2 * ε ^ 2 * base.sigmaA i ≤ base.sigmaT i) →
      let ref := modifiedLDBESolve mesh quad (diffusiveStepCoeff M base hε) psiBarPrev psiHatPrev
      ∀ m i, |psiBar ε m i - ref.1 m i| ≤ D * ε ∧ |psiHat ε m i - ref.2.1 m i| ≤ D * ε := by
  obtain ⟨C, hC, hstar⟩ := hBdd
  let CPrev : ℝ := ∑ j : Fin I, ∑ m : Fin M, |psiHatPrev m j|
  have hCPrev : 0 ≤ CPrev := by positivity
  have hprev : ∀ m i, |psiHatPrev m i| ≤ CPrev := fun m i ↦
    (Finset.single_le_sum (f := fun m' : Fin M ↦ |psiHatPrev m' i|)
      (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ m)).trans
      (Finset.single_le_sum (f := fun j : Fin I ↦ ∑ m' : Fin M, |psiHatPrev m' j|)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i))
  let R : ℝ := ∑ j : Fin I,
    ((mesh.cellWidth j / (base.speed * base.dt)) ^ 2 / (6 * base.sigmaT j * mesh.cellWidth j)) *
      ∑ m : Fin M, quad.weight m * (C + CPrev) ^ 2
  let wTbl := fun j m' ↦ (mesh.cellWidth j / (base.speed * base.dt)) * quad.weight m'
  let D : ℝ := ∑ j : Fin I, ∑ m' : Fin M, Real.sqrt (3 * R / wTbl j m')
  exact ⟨D, Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _,
    fun ε hε hε2 m i ↦ diffusive_sub_ref_pointwise mesh quad base psiBarPrev psiHatPrev
      (psiHatStar ε) (psiBar ε) (psiHat ε) (psiEdge ε) hε hC hCPrev (hstar ε hε.1) hprev
      (hMom ε hε) (hSol ε hε) hε2 m i⟩

/-- **Asymptotic coincidence with reference LD-BE**: whenever the reduced-memory FSM approximation
preserves the previous-step scalar FSM moment
$\sum_m w_m \hat{\psi}_{m,i}^{\star,n-1} = \sum_m w_m \hat{\psi}_{m,i}^{n-1}$ and is uniformly
bounded, both $\bar{\psi}^\varepsilon$ and $\hat{\psi}^\varepsilon$ converge at rate
$O(\varepsilon)$ to the reference LD-BE solution `diffusiveRefSol` as $\varepsilon \to 0^+$. -/
theorem tendsto_diffusive_sub_ref_zero {I M : ℕ} (mesh : SlabMesh I)
    (quad : AngularQuadrature M) (base : DiffusiveBaseCoeff I)
    (psiBarPrev psiHatPrev : Fin M → Fin I → ℝ) (psiHatStar : ℝ → Fin M → Fin I → ℝ)
    (psiBar psiHat : ℝ → Fin M → Fin I → ℝ) (psiEdge : ℝ → Fin M → Fin (I + 1) → ℝ)
    (hBdd : IsUniformlyBoundedFSM psiHatStar)
    (hMom : ∀ ε, IsAdmissibleDiffusiveScale base ε →
      ∀ i, discScalarMoment quad (fun m ↦ psiHatStar ε m i) =
        discScalarMoment quad (fun m ↦ psiHatPrev m i))
    (hSol : ∀ ε (hε : IsAdmissibleDiffusiveScale base ε),
      IsModifiedLDBEStep mesh quad (diffusiveStepCoeff M base hε)
        psiBarPrev (psiHatStar ε) (psiBar ε) (psiHat ε) (psiEdge ε)) :
    let ref := diffusiveRefSol mesh quad base psiBarPrev psiHatPrev
    (∀ m i, Filter.Tendsto (fun ε ↦ psiBar ε m i - (ref ε).1 m i)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)) ∧
    (∀ m i, Filter.Tendsto (fun ε ↦ psiHat ε m i - (ref ε).2.1 m i)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)) := by
  obtain ⟨D, _, hD⟩ := diffusive_sub_ref_bound mesh quad base psiBarPrev psiHatPrev psiHatStar
    psiBar psiHat psiEdge hBdd hMom hSol
  have hev := eventually_admissible_two_sq base
  refine ⟨fun m i ↦ tendsto_of_abs_le_const_mul_eventually D (hev.mono fun ε ⟨hε, hε2⟩ ↦ ?_),
    fun m i ↦ tendsto_of_abs_le_const_mul_eventually D (hev.mono fun ε ⟨hε, hε2⟩ ↦ ?_)⟩ <;>
  · rw [diffusiveRefSol_eq_of_admissible mesh quad base psiBarPrev psiHatPrev hε]
    first | exact (hD ε hε hε2 m i).1 | exact (hD ε hε hε2 m i).2

/-- Explicit instantiation of `tendsto_diffusive_sub_ref_zero` for the $P_1$ reduced-memory scheme
`p1FSM`: converges to the reference LD-BE solution at rate $O(\varepsilon)$ as
$\varepsilon \to 0^+$. -/
theorem tendsto_diffusive_p1_sub_ref_zero {I M : ℕ} (mesh : SlabMesh I)
    (quad : AngularQuadrature M) (base : DiffusiveBaseCoeff I)
    (psiBarPrev psiHatPrev : Fin M → Fin I → ℝ) (phiHatPrev JHatPrev : Fin I → ℝ)
    (psiBar psiHat : ℝ → Fin M → Fin I → ℝ) (psiEdge : ℝ → Fin M → Fin (I + 1) → ℝ)
    (hphi : ∀ i, phiHatPrev i = discScalarMoment quad (fun m ↦ psiHatPrev m i))
    (hSol : ∀ ε (hε : IsAdmissibleDiffusiveScale base ε),
      IsModifiedLDBEStep mesh quad (diffusiveStepCoeff M base hε)
        psiBarPrev (p1FSM quad phiHatPrev JHatPrev) (psiBar ε) (psiHat ε) (psiEdge ε)) :
    let ref := diffusiveRefSol mesh quad base psiBarPrev psiHatPrev
    (∀ m i, Filter.Tendsto (fun ε ↦ psiBar ε m i - (ref ε).1 m i)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)) ∧
    (∀ m i, Filter.Tendsto (fun ε ↦ psiHat ε m i - (ref ε).2.1 m i)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)) :=
  tendsto_diffusive_sub_ref_zero mesh quad base psiBarPrev psiHatPrev
    (fun _ ↦ p1FSM quad phiHatPrev JHatPrev) psiBar psiHat psiEdge
    (isUniformlyBoundedFSM_p1 quad phiHatPrev JHatPrev)
    (fun _ _ i ↦ by rw [discScalarMoment_p1FSM, hphi i]) hSol

/-- **Asymptotic coincidence for the $\beta_{LR}$ reduced-memory scheme** `betaLRFSM`: even with
$\varepsilon$-dependent previous-step data, if the $\beta_L, \beta_R$ factors and flux moments
remain eventually uniformly bounded and corner moments are nonvanishing, both
$\bar{\psi}^\varepsilon$ and $\hat{\psi}^\varepsilon$ converge at rate $O(\varepsilon)$ to the
reference LD-BE solution `diffusiveRefSol` as $\varepsilon \to 0^+$. -/
theorem tendsto_diffusive_betaLR_sub_ref_zero {I M : ℕ} (mesh : SlabMesh I)
    (quad : AngularQuadrature M) (base : DiffusiveBaseCoeff I)
    (psiBarPrev psiHatPrev : ℝ → Fin M → Fin I → ℝ)
    (phiBarPrev phiHatPrev phiLPrev phiRPrev : ℝ → Fin I → ℝ)
    (phiLCurr phiRCurr : ℝ → Fin I → ℝ)
    (psiBar psiHat : ℝ → Fin M → Fin I → ℝ) (psiEdge : ℝ → Fin M → Fin (I + 1) → ℝ)
    {B H CPrev : ℝ} (hB : 0 ≤ B) (hH : 0 ≤ H) (hCPrev : 0 ≤ CPrev)
    (hprev_bdd : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), ∀ m i, |psiHatPrev ε m i| ≤ CPrev)
    (hphiHat : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), ∀ i,
      phiHatPrev ε i = discScalarMoment quad (fun m ↦ psiHatPrev ε m i))
    (hLPrev : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), ∀ i,
      phiLPrev ε i = cornerLeft (phiBarPrev ε i) (phiHatPrev ε i))
    (hRPrev : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), ∀ i,
      phiRPrev ε i = cornerRight (phiBarPrev ε i) (phiHatPrev ε i))
    (hLCons : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), ∀ i,
      discScalarMoment quad (fun m ↦ cornerLeft (psiBar ε m i) (psiHat ε m i)) = phiLCurr ε i)
    (hRCons : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), ∀ i,
      discScalarMoment quad (fun m ↦ cornerRight (psiBar ε m i) (psiHat ε m i)) = phiRCurr ε i)
    (hLne : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), ∀ i, phiLCurr ε i ≠ 0)
    (hRne : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), ∀ i, phiRCurr ε i ≠ 0)
    (hL_bdd : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), ∀ i,
      |betaLeftFactor (phiLPrev ε) (phiLCurr ε) i| ≤ B)
    (hR_bdd : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), ∀ i,
      |betaRightFactor (phiRPrev ε) (phiRCurr ε) i| ≤ B)
    (hbar_bdd : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), ∀ m i, |psiBar ε m i| ≤ H)
    (hhat_bdd : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), ∀ m i, |psiHat ε m i| ≤ H)
    (hSol : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), ∀ (hε : IsAdmissibleDiffusiveScale base ε),
      IsModifiedLDBEStep mesh quad (diffusiveStepCoeff M base hε) (psiBarPrev ε)
        (betaLRFSM (phiLPrev ε) (phiLCurr ε) (phiRPrev ε) (phiRCurr ε) (psiBar ε) (psiHat ε))
        (psiBar ε) (psiHat ε) (psiEdge ε)) :
    let ref := fun ε ↦ diffusiveRefSol mesh quad base (psiBarPrev ε) (psiHatPrev ε) ε
    (∀ m i, Filter.Tendsto (fun ε ↦ psiBar ε m i - (ref ε).1 m i)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)) ∧
    (∀ m i, Filter.Tendsto (fun ε ↦ psiHat ε m i - (ref ε).2.1 m i)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)) := by
  let C : ℝ := 2 * B * H; have hC : 0 ≤ C := by positivity
  let R : ℝ := ∑ j : Fin I,
    ((mesh.cellWidth j / (base.speed * base.dt)) ^ 2 / (6 * base.sigmaT j * mesh.cellWidth j)) *
      ∑ m : Fin M, quad.weight m * (C + CPrev) ^ 2
  let wTbl := fun j m' ↦ (mesh.cellWidth j / (base.speed * base.dt)) * quad.weight m'
  let D : ℝ := ∑ j : Fin I, ∑ m' : Fin M, Real.sqrt (3 * R / wTbl j m')
  have hev : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      let ref := diffusiveRefSol mesh quad base (psiBarPrev ε) (psiHatPrev ε) ε
      ∀ m i, |psiBar ε m i - ref.1 m i| ≤ D * ε ∧ |psiHat ε m i - ref.2.1 m i| ≤ D * ε := by
    filter_upwards [eventually_admissible_two_sq base, hprev_bdd, hphiHat, hLPrev, hRPrev,
      hLCons, hRCons, hLne, hRne, hL_bdd, hR_bdd, hbar_bdd, hhat_bdd, hSol] with
      ε ⟨hε, hε2⟩ hprev' hphiHat' hLPrev' hRPrev' hLCons' hRCons' hLne' hRne' hL' hR' hbar' hhat'
      hSol'
    have hbound := diffusive_sub_ref_pointwise mesh quad base (psiBarPrev ε) (psiHatPrev ε)
      (betaLRFSM (phiLPrev ε) (phiLCurr ε) (phiRPrev ε) (phiRCurr ε) (psiBar ε) (psiHat ε))
      (psiBar ε) (psiHat ε) (psiEdge ε) hε hC hCPrev (abs_betaLRFSM_le hB hL' hR' hbar' hhat')
      hprev' (fun i ↦ by rw [discScalarMoment_betaLRFSM_eq_phiHatPrev quad (hLne' i) (hRne' i)
        (hLCons' i) (hRCons' i) (hLPrev' i) (hRPrev' i), hphiHat' i]) (hSol' hε) hε2
    exact fun m i ↦ by
      rw [diffusiveRefSol_eq_of_admissible mesh quad base (psiBarPrev ε) (psiHatPrev ε) hε]
      exact hbound m i
  exact ⟨fun m i ↦ tendsto_of_abs_le_const_mul_eventually D (hev.mono fun _ h ↦ (h m i).1),
    fun m i ↦ tendsto_of_abs_le_const_mul_eventually D (hev.mono fun _ h ↦ (h m i).2)⟩

end Papers.arxiv_2305_08983
