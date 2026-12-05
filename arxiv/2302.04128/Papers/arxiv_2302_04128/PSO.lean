module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Grant R. Hecht, Eleonora M. Botta,
   "Particle Swarm Optimization-Based Co-State Initialization for Low-Thrust Minimum-Fuel
   Trajectory Optimization", arXiv:2302.04128, https://arxiv.org/abs/2302.04128. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_04128.ShootingAndSTM
public import PaperLib.Optimization.GlobalOptimization.ParticleSwarm
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Order.Filter.Extr

import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.FinCases

/-!
# PSO Co-State Initialization, Residual Equivalence, and Stationary-Point Dichotomy

Formalizes the minimum-energy endpoint ($\epsilon = 1$), Earth–Moon non-dimensionalization and
surface-safety domain bounds, diagonal weighted PSO objective $J_{\mathrm{PSO}}$ and its
$\ell_\infty$ residual equivalence, the PSO stationary-point rank-deficiency dichotomy and Newton
step obstruction, and bounded Hilbert-projected co-state particle swarm trajectories from
Sections 2–4 of Hecht and Botta (`arXiv:2302.04128`) under standard Lean axioms.

## Main declarations

- `homotopyRunningCost_one`, `homotopyCost_one`, `exhaustVelocityDim`, `nonDimExhaustVel`,
  `nonDimThrust`, `nonDimTOF`, `propellantMass`, `propellantMass_eq_mi_mul_minFuelCost`,
  `isSurfaceSafe`, `cr3bpPosDomain_of_isSurfaceSafe`: minimum-energy running and integral costs at
  $\epsilon = 1$, non-dimensionalization formulas, propellant mass conservation, and primary-surface
  safety domain inclusion.
- `psoWeightVec`, `psoWeightMat`, `psoCost`, `residualInfNorm`, `tpbvpConvergedTol`,
  `isTPBVPConverged`, `residualInfNorm_sq_le_psoCost`,
  `psoCost_le_thirtyfour_mul_residualInfNorm_sq`, `isTPBVPConverged_of_psoCost_lt`,
  `psoCost_lt_of_isTPBVPConverged`: diagonal PSO weighting matrix
  $\mathbf{W} = \mathrm{diag}(10,10,10,1,1,1,1)$, quadratic objective $J_{\mathrm{PSO}}$, smooth
  Fréchet differentiability, and tight equivalence with the $\ell_\infty$ shooting residual norm.
- `hasFDerivAt_psoCost_comp`, `hasFDerivAt_psoCost_shooting`, `isMinOn_psoCost_of_eq_zero`,
  `psoStationary_dichotomy`, `fderiv_psoCost_eq_zero_dichotomy`,
  `not_exists_newton_step_of_psoStationary_ne_zero`: exact gradient $\nabla_{\boldsymbol{\lambda}}
  J_{\mathrm{PSO}} = 2 (\partial \mathbf{e}/\partial\boldsymbol{\lambda})^T \mathbf{W}\mathbf{e}$,
  stationary-point dichotomy ($\mathbf{e} = 0$ or rank-deficient shooting Jacobian with
  $\mathbf{W}\mathbf{e} \in \ker J^T$), and absence of a Newton step $J\Delta\boldsymbol{\lambda}
  = -\mathbf{e}$ at nonzero stationary points.
- `coStateInitBox`, `coStateSearchBox`, `hilbertProjection_coStateSearchBox_eq`,
  `coStatePSOTrajectory`, `coStatePSOBestVal`, `psoTolTerminated`,
  `psoTolTerminated_of_isTerminated`: initialization and search boxes in $\mathbb{R}^7$, exact
  coordinatewise clamping under Hilbert projection, projected PSO feasibility persistence and
  antitone descent, and tolerance-based stagnation termination.

## Source correspondence

- Section 2.1 (`ms.tex:115`) & Section 2.2, Eq. (7) (`ms.tex:137-139`): `exhaustVelocityDim`,
  `homotopyRunningCost_one`, `homotopyCost_one`.
- Section 3.2, Eqs. (28)–(31) (`ms.tex:237-256`): `psoWeightVec`, `psoWeightMat`, `psoCost`,
  `isSurfaceSafe`, `cr3bpPosDomain_of_isSurfaceSafe`.
- Section 4, Eq. (41) (`ms.tex:319-336`): `nonDimExhaustVel`, `nonDimThrust`, `nonDimTOF`,
  `coStateInitBox`, `coStateSearchBox`, `psoStagnationWindow`, `psoImproveTol`, `psoMaxTimeMin`,
  `psoMinAdaptiveNeighFrac`, `psoTrialCount`, `psoSwarmSizes`.
- Section 4.1 (`ms.tex:355-442`): `propellantMass_eq_mi_mul_minFuelCost`, `residualInfNorm`,
  `tpbvpConvergedTol`, `isTPBVPConverged`.
- Section 4.2, Eq. (42) (`ms.tex:517-670`): `psoStationary_dichotomy`,
  `not_exists_newton_step_of_psoStationary_ne_zero`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2302_04128

open PaperLib
open scoped ContDiff Interval Matrix RealInnerProductSpace

noncomputable section

/-! ### Minimum-Energy Endpoint ($\epsilon = 1$), Non-Dimensionalization, and Surface Safety -/

/-- At $\epsilon = 1$, the homotopy running cost reduces to the quadratic minimum-energy integrand
$(T_{\max}/c) u^2$. -/
theorem homotopyRunningCost_one (Tmax c t : ℝ) (x : EuclideanSpace ℝ (Fin 7))
    (ctrl : EuclideanSpace ℝ (Fin 3) × ℝ) :
    homotopyRunningCost Tmax c 1 t x ctrl = (Tmax / c) * ctrl.2 ^ 2 := by
  rw [homotopyRunningCost_apply]
  ring

/-- At $\epsilon = 1$, the homotopy cost functional reduces to the minimum-energy integral
$\frac{T_{\max}}{c}\int_{t_i}^{t_f} u(t)^2\,dt$. -/
theorem homotopyCost_one (Tmax c ti tf : ℝ) (x : ℝ → EuclideanSpace ℝ (Fin 7))
    (ctrl : ℝ → EuclideanSpace ℝ (Fin 3) × ℝ) :
    homotopyCost Tmax c 1 ti tf x ctrl = ∫ t in ti..tf, (Tmax / c) * (ctrl t).2 ^ 2 := by
  rw [homotopyCost_apply]
  refine intervalIntegral.integral_congr fun t _ => ?_
  ring

/-- Dimensional propellant exhaust velocity $c = I_{sp} g_0$ in $\mathrm{m}/\mathrm{s}$. -/
def exhaustVelocityDim (Isp : ℝ) : ℝ := Isp * standardGravity

theorem exhaustVelocityDim_def (Isp : ℝ) :
    exhaustVelocityDim Isp = Isp * standardGravity := rfl

theorem exhaustVelocityDim_pos {Isp : ℝ} (hIsp : 0 < Isp) : 0 < exhaustVelocityDim Isp := by
  rw [exhaustVelocityDim_def]
  exact mul_pos hIsp standardGravity_pos

/-- Non-dimensional propellant exhaust velocity $c / (1000 \cdot \mathrm{VU})$ scaled by the
Earth–Moon velocity unit in $\mathrm{m}/\mathrm{s}$. -/
def nonDimExhaustVel (Isp : ℝ) : ℝ :=
  exhaustVelocityDim Isp / (1000 * earthMoonVelocityUnit)

theorem nonDimExhaustVel_def (Isp : ℝ) :
    nonDimExhaustVel Isp = exhaustVelocityDim Isp / (1000 * earthMoonVelocityUnit) := rfl

theorem nonDimExhaustVel_pos {Isp : ℝ} (hIsp : 0 < Isp) : 0 < nonDimExhaustVel Isp := by
  rw [nonDimExhaustVel_def]
  exact div_pos (exhaustVelocityDim_pos hIsp) (mul_pos (by norm_num) earthMoonVelocityUnit_pos)

/-- Non-dimensional maximum thrust $T_{\max} \cdot \mathrm{TU} / (1000 \, m_i \, \mathrm{VU})$
for initial mass `mi` in $\mathrm{kg}$ and thrust `TmaxN` in $\mathrm{N}$. -/
def nonDimThrust (mi TmaxN : ℝ) : ℝ :=
  TmaxN * earthMoonTimeUnit / (1000 * mi * earthMoonVelocityUnit)

theorem nonDimThrust_def (mi TmaxN : ℝ) :
    nonDimThrust mi TmaxN = TmaxN * earthMoonTimeUnit / (1000 * mi * earthMoonVelocityUnit) := rfl

theorem nonDimThrust_pos {mi TmaxN : ℝ} (hmi : 0 < mi) (hT : 0 < TmaxN) :
    0 < nonDimThrust mi TmaxN := by
  rw [nonDimThrust_def]
  exact div_pos (mul_pos hT earthMoonTimeUnit_pos)
    (mul_pos (mul_pos (by norm_num) hmi) earthMoonVelocityUnit_pos)

/-- Non-dimensional time of flight $\mathrm{TOF} \cdot 86400 / \mathrm{TU}$ converting days into
Earth–Moon time units. -/
def nonDimTOF (tofDays : ℝ) : ℝ := tofDays * 86400 / earthMoonTimeUnit

theorem nonDimTOF_def (tofDays : ℝ) :
    nonDimTOF tofDays = tofDays * 86400 / earthMoonTimeUnit := rfl

theorem nonDimTOF_pos {tofDays : ℝ} (htof : 0 < tofDays) : 0 < nonDimTOF tofDays := by
  rw [nonDimTOF_def]
  exact div_pos (mul_pos htof (by norm_num)) earthMoonTimeUnit_pos

/-- Dimensional propellant mass $\Delta m = (1 - m_f) m_i$ consumed along a transfer with scaled
final mass $m_f$ and initial mass $m_i$. -/
def propellantMass (mi m_f : ℝ) : ℝ := (1 - m_f) * mi

theorem propellantMass_def (mi m_f : ℝ) : propellantMass mi m_f = (1 - m_f) * mi := rfl

/-- Exact bridge relating dimensional propellant mass $\Delta m = (1 - m(t_f)) m_i$ to the
minimum-fuel cost functional $J_{mf}$. -/
theorem propellantMass_eq_mi_mul_minFuelCost {mi Tmax c ti tf : ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin 7)} {alpha : ℝ → EuclideanSpace ℝ (Fin 3)} {u : ℝ → ℝ}
    {F : Finset ℝ} (htitf : ti ≤ tf)
    (hcont : ContinuousOn (massPart ∘ x) (Set.Icc ti tf)) (hinit : massPart (x ti) = 1)
    (hint : IntervalIntegrable u MeasureTheory.volume ti tf)
    (hderiv : ∀ t ∈ Set.Ioo ti tf \ (F : Set ℝ),
      HasDerivAt (massPart ∘ x) (-(u t * Tmax / c)) t) :
    propellantMass mi (massPart (x tf)) =
      mi * minFuelCost Tmax c ti tf x (fun t => (alpha t, u t)) := by
  rw [propellantMass_def, minFuelCost_eq_one_sub_final_mass htitf hcont hinit hint hderiv, mul_comm]

/-- Primary-surface collision avoidance predicate requiring spacecraft distances $r_1 \ge R_1$ and
$r_2 \ge R_2$ from the two primaries. -/
def isSurfaceSafe (μ R₁ R₂ : ℝ) (r : EuclideanSpace ℝ (Fin 3)) : Prop :=
  R₁ ≤ distPrimary1 μ r ∧ R₂ ≤ distPrimary2 μ r

theorem isSurfaceSafe_def (μ R₁ R₂ : ℝ) (r : EuclideanSpace ℝ (Fin 3)) :
    isSurfaceSafe μ R₁ R₂ r = (R₁ ≤ distPrimary1 μ r ∧ R₂ ≤ distPrimary2 μ r) := rfl

@[simp, grind =]
theorem isSurfaceSafe_iff {μ R₁ R₂ : ℝ} {r : EuclideanSpace ℝ (Fin 3)} :
    isSurfaceSafe μ R₁ R₂ r ↔ R₁ ≤ distPrimary1 μ r ∧ R₂ ≤ distPrimary2 μ r := Iff.rfl

/-- Any position avoiding the positive primary radii $R_1, R_2 > 0$ lies in `cr3bpPosDomain μ`. -/
theorem cr3bpPosDomain_of_isSurfaceSafe {μ R₁ R₂ : ℝ} {r : EuclideanSpace ℝ (Fin 3)}
    (hR₁ : 0 < R₁) (hR₂ : 0 < R₂) (hsafe : isSurfaceSafe μ R₁ R₂ r) :
    r ∈ cr3bpPosDomain μ := by
  rw [mem_cr3bpPosDomain_iff]
  obtain ⟨h1, h2⟩ := isSurfaceSafe_iff.mp hsafe
  exact ⟨lt_of_lt_of_le hR₁ h1, lt_of_lt_of_le hR₂ h2⟩

/-! ### PSO Cost Function, Diagonal Weights, and $\ell_\infty$ Residual Bridge -/

/-- Diagonal weight vector $[10, 10, 10, 1, 1, 1, 1]^T$ emphasizing position residuals in
$J_{\mathrm{PSO}}$. -/
def psoWeightVec : EuclideanSpace ℝ (Fin 7) := packState (vec3 10 10 10) (vec3 1 1 1) 1

theorem psoWeightVec_def :
    psoWeightVec = packState (vec3 10 10 10) (vec3 1 1 1) 1 := rfl

@[simp, grind =] theorem psoWeightVec_apply_zero : psoWeightVec 0 = 10 := rfl
@[simp, grind =] theorem psoWeightVec_apply_one : psoWeightVec 1 = 10 := rfl
@[simp, grind =] theorem psoWeightVec_apply_two : psoWeightVec 2 = 10 := rfl
@[simp, grind =] theorem psoWeightVec_apply_three : psoWeightVec 3 = 1 := rfl
@[simp, grind =] theorem psoWeightVec_apply_four : psoWeightVec 4 = 1 := rfl
@[simp, grind =] theorem psoWeightVec_apply_five : psoWeightVec 5 = 1 := rfl
@[simp, grind =] theorem psoWeightVec_apply_six : psoWeightVec 6 = 1 := rfl

theorem posPart_psoWeightVec : posPart psoWeightVec = vec3 10 10 10 := by
  rw [psoWeightVec_def, posPart_packState]

theorem velPart_psoWeightVec : velPart psoWeightVec = vec3 1 1 1 := by
  rw [psoWeightVec_def, velPart_packState]

theorem massPart_psoWeightVec : massPart psoWeightVec = 1 := by
  rw [psoWeightVec_def, massPart_packState]

theorem one_le_psoWeightVec (i : Fin 7) : 1 ≤ psoWeightVec i := by
  fin_cases i <;> dsimp only <;> simp

theorem psoWeightVec_le_ten (i : Fin 7) : psoWeightVec i ≤ 10 := by
  fin_cases i <;> dsimp only <;> simp

theorem sum_psoWeightVec : ∑ i : Fin 7, psoWeightVec i = 34 := by
  simp only [Fin.sum_univ_seven, psoWeightVec_apply_zero, psoWeightVec_apply_one,
    psoWeightVec_apply_two, psoWeightVec_apply_three, psoWeightVec_apply_four,
    psoWeightVec_apply_five, psoWeightVec_apply_six]
  norm_num

/-- Diagonal $7 \times 7$ PSO weighting matrix $\mathbf{W} = \mathrm{diag}(10,10,10,1,1,1,1)$. -/
def psoWeightMat : Matrix (Fin 7) (Fin 7) ℝ := Matrix.diagonal (⇑psoWeightVec)

theorem psoWeightMat_def : psoWeightMat = Matrix.diagonal (⇑psoWeightVec) := rfl

@[simp, grind =] theorem psoWeightMat_apply (i j : Fin 7) :
    psoWeightMat i j = if i = j then psoWeightVec i else 0 := by
  rw [psoWeightMat_def, Matrix.diagonal_apply]

theorem psoWeightMat_transpose : psoWeightMatᵀ = psoWeightMat := by
  rw [psoWeightMat_def, Matrix.diagonal_transpose]

theorem psoWeightMat_det : psoWeightMat.det = 1000 := by
  rw [psoWeightMat_def, Matrix.det_diagonal, Fin.prod_univ_seven]
  simp only [psoWeightVec_apply_zero, psoWeightVec_apply_one, psoWeightVec_apply_two,
    psoWeightVec_apply_three, psoWeightVec_apply_four, psoWeightVec_apply_five,
    psoWeightVec_apply_six]
  norm_num

theorem psoWeightMat_isUnit : IsUnit psoWeightMat := by
  rw [Matrix.isUnit_iff_isUnit_det, psoWeightMat_det]
  exact isUnit_iff_ne_zero.mpr (by norm_num)

theorem psoWeightMat_toEuclideanLin_apply (e : EuclideanSpace ℝ (Fin 7)) (i : Fin 7) :
    psoWeightMat.toEuclideanLin e i = psoWeightVec i * e i := by
  change (psoWeightMat *ᵥ e.ofLp) i = psoWeightVec i * e i
  rw [psoWeightMat_def, Matrix.mulVec_diagonal]

/-- Weighted quadratic PSO residual cost $J_{\mathrm{PSO}} = \mathbf{e}^T \mathbf{W} \mathbf{e}$. -/
def psoCost (e : EuclideanSpace ℝ (Fin 7)) : ℝ :=
  inner ℝ e (psoWeightMat.toEuclideanLin e)

theorem psoCost_def (e : EuclideanSpace ℝ (Fin 7)) :
    psoCost e = inner ℝ e (psoWeightMat.toEuclideanLin e) := rfl

theorem psoCost_eq_sum (e : EuclideanSpace ℝ (Fin 7)) :
    psoCost e = ∑ i : Fin 7, psoWeightVec i * e i ^ 2 := by
  rw [psoCost_def, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [RCLike.inner_apply, conj_trivial, psoWeightMat_toEuclideanLin_apply]
  ring

theorem psoCost_apply (e : EuclideanSpace ℝ (Fin 7)) :
    psoCost e = 10 * e 0 ^ 2 + 10 * e 1 ^ 2 + 10 * e 2 ^ 2 +
      e 3 ^ 2 + e 4 ^ 2 + e 5 ^ 2 + e 6 ^ 2 := by
  rw [psoCost_eq_sum, Fin.sum_univ_seven]
  simp only [psoWeightVec_apply_zero, psoWeightVec_apply_one, psoWeightVec_apply_two,
    psoWeightVec_apply_three, psoWeightVec_apply_four, psoWeightVec_apply_five,
    psoWeightVec_apply_six]
  ring

@[simp] theorem psoCost_zero : psoCost 0 = 0 := by
  simp [psoCost_def]

theorem psoCost_nonneg (e : EuclideanSpace ℝ (Fin 7)) : 0 ≤ psoCost e := by
  rw [psoCost_apply]
  positivity

theorem psoCost_eq_zero_iff (e : EuclideanSpace ℝ (Fin 7)) : psoCost e = 0 ↔ e = 0 := by
  constructor
  · intro h
    ext i
    have hi_le : e i ^ 2 ≤ psoCost e := by
      rw [psoCost_eq_sum]
      refine le_trans (le_mul_of_one_le_left (sq_nonneg _) (one_le_psoWeightVec i)) ?_
      exact Finset.single_le_sum
        (fun j _ => mul_nonneg (by linarith [one_le_psoWeightVec j]) (sq_nonneg _))
        (Finset.mem_univ i)
    have hi : e i ^ 2 = 0 := le_antisymm (h ▸ hi_le) (sq_nonneg _)
    simp only [PiLp.zero_apply]
    exact sq_eq_zero_iff.mp hi
  · rintro rfl
    exact psoCost_zero

theorem psoCost_pos_iff (e : EuclideanSpace ℝ (Fin 7)) : 0 < psoCost e ↔ e ≠ 0 := by
  rw [lt_iff_le_and_ne, ne_comm, ne_eq, psoCost_eq_zero_iff, ← ne_eq]
  exact ⟨fun h => h.2, fun h => ⟨psoCost_nonneg e, h⟩⟩

theorem norm_sq_le_psoCost (e : EuclideanSpace ℝ (Fin 7)) : ‖e‖ ^ 2 ≤ psoCost e := by
  rw [EuclideanSpace.norm_sq_eq, psoCost_eq_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Real.norm_eq_abs, sq_abs]
  exact le_mul_of_one_le_left (sq_nonneg _) (one_le_psoWeightVec i)

theorem psoCost_le_ten_mul_norm_sq (e : EuclideanSpace ℝ (Fin 7)) :
    psoCost e ≤ 10 * ‖e‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, psoCost_eq_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Real.norm_eq_abs, sq_abs]
  exact mul_le_mul_of_nonneg_right (psoWeightVec_le_ten i) (sq_nonneg _)

/-- Exact Fréchet derivative of $J_{\mathrm{PSO}}$ at `e`, given by the dual of
$2\mathbf{W}\mathbf{e}$. -/
theorem hasFDerivAt_psoCost (e : EuclideanSpace ℝ (Fin 7)) :
    HasFDerivAt psoCost
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 7))
        (2 • psoWeightMat.toEuclideanLin e)) e := by
  let W : EuclideanSpace ℝ (Fin 7) →L[ℝ] EuclideanSpace ℝ (Fin 7) :=
    psoWeightMat.toEuclideanLin.toContinuousLinearMap
  have hinner : HasFDerivAt psoCost
      ((fderivInnerCLM ℝ (e, W e)).comp ((ContinuousLinearMap.id ℝ _).prod W)) e :=
    (hasFDerivAt_id e).inner ℝ W.hasFDerivAt
  refine hinner.congr_fderiv ?_
  ext δ
  simp only [W, InnerProductSpace.toDual_apply_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply, fderivInnerCLM_apply,
    LinearMap.coe_toContinuousLinearMap', two_smul, inner_add_left]
  have hsymm : inner ℝ e (psoWeightMat.toEuclideanLin δ) =
      inner ℝ (psoWeightMat.toEuclideanLin e) δ := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
      psoWeightMat_toEuclideanLin_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [hsymm, real_inner_comm δ (psoWeightMat.toEuclideanLin e)]

theorem contDiff_psoCost : ContDiff ℝ ∞ psoCost := by
  let W : EuclideanSpace ℝ (Fin 7) →L[ℝ] EuclideanSpace ℝ (Fin 7) :=
    psoWeightMat.toEuclideanLin.toContinuousLinearMap
  exact (contDiff_id.inner ℝ W.contDiff : ContDiff ℝ ∞ fun x => inner ℝ x (W x))

/-- Infinity norm $\|\mathbf{e}\|_{\infty} = \max_{i} |e_i|$ of a 7D shooting residual vector. -/
def residualInfNorm (e : EuclideanSpace ℝ (Fin 7)) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun i => |e i|

theorem residualInfNorm_def (e : EuclideanSpace ℝ (Fin 7)) :
    residualInfNorm e = Finset.univ.sup' Finset.univ_nonempty fun i => |e i| := rfl

/-- TPBVP convergence tolerance $10^{-10}$ on the residual $\ell_\infty$ norm. -/
def tpbvpConvergedTol : ℝ := 1e-10

theorem tpbvpConvergedTol_def : tpbvpConvergedTol = 1e-10 := rfl

/-- Convergence criterion $\|\mathbf{e}(t_f)\|_\infty < 10^{-10}$ for the indirect TPBVP. -/
def isTPBVPConverged (e : EuclideanSpace ℝ (Fin 7)) : Prop :=
  residualInfNorm e < tpbvpConvergedTol

theorem isTPBVPConverged_def (e : EuclideanSpace ℝ (Fin 7)) :
    isTPBVPConverged e = (residualInfNorm e < tpbvpConvergedTol) := rfl

@[simp, grind =]
theorem isTPBVPConverged_iff {e : EuclideanSpace ℝ (Fin 7)} :
    isTPBVPConverged e ↔ residualInfNorm e < tpbvpConvergedTol := Iff.rfl

theorem abs_apply_le_residualInfNorm (e : EuclideanSpace ℝ (Fin 7)) (i : Fin 7) :
    |e i| ≤ residualInfNorm e :=
  Finset.le_sup' (fun j => |e j|) (Finset.mem_univ i)

theorem residualInfNorm_nonneg (e : EuclideanSpace ℝ (Fin 7)) : 0 ≤ residualInfNorm e :=
  (abs_nonneg (e 0)).trans (abs_apply_le_residualInfNorm e 0)

theorem residualInfNorm_eq_zero_iff (e : EuclideanSpace ℝ (Fin 7)) :
    residualInfNorm e = 0 ↔ e = 0 := by
  constructor
  · intro h
    ext i
    have hi : |e i| ≤ 0 := h ▸ abs_apply_le_residualInfNorm e i
    exact abs_nonpos_iff.mp hi
  · rintro rfl
    apply le_antisymm _ (residualInfNorm_nonneg 0)
    exact Finset.sup'_le Finset.univ_nonempty (fun i : Fin 7 => |(0 : EuclideanSpace ℝ (Fin 7)) i|)
      fun _ _ => by simp

theorem residualInfNorm_sq_le_psoCost (e : EuclideanSpace ℝ (Fin 7)) :
    residualInfNorm e ^ 2 ≤ psoCost e := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun j => |e j|)
  rw [← residualInfNorm_def] at hi
  rw [hi, sq_abs]
  have hterm : e i ^ 2 ≤ psoWeightVec i * e i ^ 2 :=
    le_mul_of_one_le_left (sq_nonneg _) (one_le_psoWeightVec i)
  have hsum : psoWeightVec i * e i ^ 2 ≤ ∑ j : Fin 7, psoWeightVec j * e j ^ 2 :=
    Finset.single_le_sum (fun j _ => mul_nonneg (by linarith [one_le_psoWeightVec j]) (sq_nonneg _))
      (Finset.mem_univ i)
  rw [psoCost_eq_sum]
  exact hterm.trans hsum

theorem psoCost_le_thirtyfour_mul_residualInfNorm_sq (e : EuclideanSpace ℝ (Fin 7)) :
    psoCost e ≤ 34 * residualInfNorm e ^ 2 := by
  rw [psoCost_eq_sum, ← sum_psoWeightVec, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  have hw : 0 ≤ psoWeightVec i := by linarith [one_le_psoWeightVec i]
  have hsq : e i ^ 2 ≤ residualInfNorm e ^ 2 := by
    rw [← sq_abs (e i)]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_apply_le_residualInfNorm e i) 2
  exact mul_le_mul_of_nonneg_left hsq hw

theorem isTPBVPConverged_of_psoCost_lt {e : EuclideanSpace ℝ (Fin 7)} (h : psoCost e < 1e-20) :
    isTPBVPConverged e := by
  rw [isTPBVPConverged_iff, tpbvpConvergedTol_def]
  have hsq : residualInfNorm e ^ 2 < (1e-10 : ℝ) ^ 2 := by
    linarith [residualInfNorm_sq_le_psoCost e]
  nlinarith [residualInfNorm_nonneg e]

theorem psoCost_lt_of_isTPBVPConverged {e : EuclideanSpace ℝ (Fin 7)}
    (h : isTPBVPConverged e) : psoCost e < 34 * 1e-20 := by
  rw [isTPBVPConverged_iff, tpbvpConvergedTol_def] at h
  have hsq : residualInfNorm e ^ 2 < 1e-20 := by
    nlinarith [residualInfNorm_nonneg e]
  linarith [psoCost_le_thirtyfour_mul_residualInfNorm_sq e]

/-! ### PSO Gradient, Stationary-Point Rank-Deficiency Dichotomy, and Newton Obstruction -/

private lemma inner_toEuclideanLin_eq_transpose {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    (u v : EuclideanSpace ℝ (Fin d)) :
    inner ℝ u (M.toEuclideanLin v) = inner ℝ (Mᵀ.toEuclideanLin u) v := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
    Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-- Chain rule for the gradient of $J_{\mathrm{PSO}}(\mathbf{F}(\boldsymbol{\lambda}))$, yielding
$2 J^T \mathbf{W} \mathbf{F}(\boldsymbol{\lambda})$. -/
theorem hasFDerivAt_psoCost_comp
    {F : EuclideanSpace ℝ (Fin 7) → EuclideanSpace ℝ (Fin 7)}
    {J_lin : EuclideanSpace ℝ (Fin 7) →L[ℝ] EuclideanSpace ℝ (Fin 7)}
    {lam : EuclideanSpace ℝ (Fin 7)} (hF : HasFDerivAt F J_lin lam) :
    HasFDerivAt (fun z => psoCost (F z))
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 7))
        (2 • (matOfCLM J_lin)ᵀ.toEuclideanLin (psoWeightMat.toEuclideanLin (F lam)))) lam := by
  have hcomp : HasFDerivAt (fun z => psoCost (F z))
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 7))
        (2 • psoWeightMat.toEuclideanLin (F lam))).comp J_lin) lam :=
    (hasFDerivAt_psoCost (F lam)).comp lam hF
  refine hcomp.congr_fderiv ?_
  ext δ
  rw [ContinuousLinearMap.comp_apply, InnerProductSpace.toDual_apply_apply,
    InnerProductSpace.toDual_apply_apply, two_smul, two_smul, inner_add_left, inner_add_left]
  congr 1 <;>
  · rw [← inner_toEuclideanLin_eq_transpose]
    have hJ : (matOfCLM J_lin).toEuclideanLin δ = J_lin δ := by
      change (matOfCLM J_lin).toEuclideanLin.toContinuousLinearMap δ = J_lin δ
      rw [toContinuousLinearMap_matOfCLM]
    rw [hJ]

/-- Composition of the PSO cost gradient with the 14D shooting residual and STM Jacobian
$\partial\mathbf{e}/\partial\boldsymbol{\lambda}(t_i)$. -/
theorem hasFDerivAt_psoCost_shooting
    {flow : EuclideanSpace ℝ (Fin 14) → EuclideanSpace ℝ (Fin 14)}
    {Φ_lin : EuclideanSpace ℝ (Fin 14) →L[ℝ] EuclideanSpace ℝ (Fin 14)}
    {r_i v_i r_f v_f : EuclideanSpace ℝ (Fin 3)} {lam_i : EuclideanSpace ℝ (Fin 7)}
    (hflow : HasFDerivAt flow Φ_lin (initFullState r_i v_i lam_i)) :
    HasFDerivAt
      (fun lam => psoCost (terminalResidual r_f v_f (flow (initFullState r_i v_i lam))))
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 7))
        (2 • (shootingJacOfSTM (matOfCLM Φ_lin))ᵀ.toEuclideanLin
          (psoWeightMat.toEuclideanLin
            (terminalResidual r_f v_f (flow (initFullState r_i v_i lam_i))))))
      lam_i := by
  have hcomp := hasFDerivAt_psoCost_comp
    (hasFDerivAt_shootingResidual (r_f := r_f) (v_f := v_f) hflow)
  simpa only [matOfCLM_toEuclideanLin] using hcomp

/-- Any zero of the residual $\mathbf{F}(\boldsymbol{\lambda}) = 0$ is a global minimizer of
$J_{\mathrm{PSO}} \circ \mathbf{F}$ on any set `s`. -/
theorem isMinOn_psoCost_of_eq_zero
    {F : EuclideanSpace ℝ (Fin 7) → EuclideanSpace ℝ (Fin 7)}
    {s : Set (EuclideanSpace ℝ (Fin 7))} {lam : EuclideanSpace ℝ (Fin 7)}
    (hzero : F lam = 0) :
    IsMinOn (fun z => psoCost (F z)) s lam := by
  intro z _
  dsimp only
  simp only [hzero, psoCost_zero]
  exact psoCost_nonneg (F z)

/-- Stationary-point dichotomy for the PSO optimality condition: if
$2 J^T \mathbf{W}\mathbf{e} = 0$, then either $\mathbf{e} = 0$ or $\mathbf{e} \ne 0$,
$\mathbf{W}\mathbf{e} \in \ker(J^T) \setminus \{0\}$, $\det J = 0$, and $J, J^T$ are rank
deficient (`rank < 7`). -/
theorem psoStationary_dichotomy {J : Matrix (Fin 7) (Fin 7) ℝ} {e : EuclideanSpace ℝ (Fin 7)}
    (hstat : 2 • Jᵀ.toEuclideanLin (psoWeightMat.toEuclideanLin e) = 0) :
    e = 0 ∨
      (e ≠ 0 ∧ psoWeightMat.toEuclideanLin e ≠ 0 ∧
        psoWeightMat.toEuclideanLin e ∈ LinearMap.ker Jᵀ.toEuclideanLin ∧
        J.det = 0 ∧ Jᵀ.rank < 7 ∧ J.rank < 7) := by
  by_cases he : e = 0
  · exact Or.inl he
  · right
    have hWe_ne : psoWeightMat.toEuclideanLin e ≠ 0 := by
      intro hWe
      have hcost : psoCost e = 0 := by
        rw [psoCost_def, hWe, inner_zero_right]
      exact he ((psoCost_eq_zero_iff e).mp hcost)
    have hker_vec : Jᵀ.toEuclideanLin (psoWeightMat.toEuclideanLin e) = 0 := by
      rw [two_smul, ← two_smul ℝ] at hstat
      exact (smul_eq_zero_iff_right (by norm_num : (2 : ℝ) ≠ 0)).mp hstat
    have hker : psoWeightMat.toEuclideanLin e ∈ LinearMap.ker Jᵀ.toEuclideanLin :=
      LinearMap.mem_ker.mpr hker_vec
    have hmul_zero : Jᵀ *ᵥ (psoWeightMat.toEuclideanLin e).ofLp = 0 := by
      have h0 := congrArg WithLp.ofLp hker_vec
      exact h0
    have hdet : J.det = 0 := by
      by_contra hdet_ne
      have hdetT : Jᵀ.det ≠ 0 := by rwa [Matrix.det_transpose]
      obtain ⟨u, hu⟩ := (Matrix.isUnit_iff_isUnit_det Jᵀ).mpr (isUnit_iff_ne_zero.mpr hdetT)
      have h1 : (↑(u⁻¹) : Matrix (Fin 7) (Fin 7) ℝ) * Jᵀ = 1 := by
        rw [← hu]; exact Units.inv_mul u
      have hzero : (psoWeightMat.toEuclideanLin e).ofLp = 0 := by
        calc (psoWeightMat.toEuclideanLin e).ofLp
            = ((1 : Matrix (Fin 7) (Fin 7) ℝ) *ᵥ (psoWeightMat.toEuclideanLin e).ofLp) := by
                simp
          _ = ((↑(u⁻¹) : Matrix (Fin 7) (Fin 7) ℝ) * Jᵀ) *ᵥ
                (psoWeightMat.toEuclideanLin e).ofLp := by rw [h1]
          _ = (↑(u⁻¹) : Matrix (Fin 7) (Fin 7) ℝ) *ᵥ
                (Jᵀ *ᵥ (psoWeightMat.toEuclideanLin e).ofLp) := by
                rw [Matrix.mulVec_mulVec]
          _ = 0 := by rw [hmul_zero, Matrix.mulVec_zero]
      exact hWe_ne (by ext i; exact congrFun hzero i)
    have hrankT : Jᵀ.rank < 7 := by
      have hfin := Jᵀ.mulVecLin.finrank_range_add_finrank_ker
      rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hfin
      have hker_pos : 0 < Module.finrank ℝ (LinearMap.ker Jᵀ.mulVecLin) := by
        rw [Module.finrank_pos_iff_exists_ne_zero]
        refine ⟨⟨(psoWeightMat.toEuclideanLin e).ofLp, LinearMap.mem_ker.mpr hmul_zero⟩, ?_⟩
        intro hc
        apply hWe_ne
        ext i
        exact congrFun (congrArg Subtype.val hc) i
      change Module.finrank ℝ (LinearMap.range Jᵀ.mulVecLin) < 7
      omega
    have hrank : J.rank < 7 := by
      rwa [Matrix.rank_transpose] at hrankT
    exact ⟨he, hWe_ne, hker, hdet, hrankT, hrank⟩

/-- Fréchet-derivative form of the PSO stationary-point dichotomy. -/
theorem fderiv_psoCost_eq_zero_dichotomy
    {F : EuclideanSpace ℝ (Fin 7) → EuclideanSpace ℝ (Fin 7)}
    {J_lin : EuclideanSpace ℝ (Fin 7) →L[ℝ] EuclideanSpace ℝ (Fin 7)}
    {lam : EuclideanSpace ℝ (Fin 7)}
    (hF : HasFDerivAt F J_lin lam)
    (hfderiv : fderiv ℝ (fun z => psoCost (F z)) lam = 0) :
    F lam = 0 ∨
      (F lam ≠ 0 ∧ psoWeightMat.toEuclideanLin (F lam) ≠ 0 ∧
        psoWeightMat.toEuclideanLin (F lam) ∈
          LinearMap.ker (matOfCLM J_lin)ᵀ.toEuclideanLin ∧
        (matOfCLM J_lin).det = 0 ∧
        (matOfCLM J_lin)ᵀ.rank < 7 ∧ (matOfCLM J_lin).rank < 7) := by
  have hgrad : 2 • (matOfCLM J_lin)ᵀ.toEuclideanLin
      (psoWeightMat.toEuclideanLin (F lam)) = 0 := by
    have heq := (hasFDerivAt_psoCost_comp hF).fderiv
    rw [hfderiv] at heq
    exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 7))).injective
      (heq.symm.trans (map_zero _).symm)
  exact psoStationary_dichotomy hgrad

/-- **Newton obstruction**: at any nonzero PSO stationary point ($2 J^T \mathbf{W}\mathbf{e} = 0$,
$\mathbf{e} \ne 0$), the linear Newton system $J \Delta\boldsymbol{\lambda} = -\mathbf{e}$ has
no solution. -/
theorem not_exists_newton_step_of_psoStationary_ne_zero
    {J : Matrix (Fin 7) (Fin 7) ℝ} {e : EuclideanSpace ℝ (Fin 7)}
    (hstat : 2 • Jᵀ.toEuclideanLin (psoWeightMat.toEuclideanLin e) = 0) (hne : e ≠ 0) :
    ∀ Δlam : EuclideanSpace ℝ (Fin 7), J.toEuclideanLin Δlam ≠ -e := by
  intro Δlam hnewton
  have hker : Jᵀ.toEuclideanLin (psoWeightMat.toEuclideanLin e) = 0 := by
    rcases psoStationary_dichotomy hstat with h0 | ⟨_, _, hk, _⟩
    · exact absurd h0 hne
    · exact LinearMap.mem_ker.mp hk
  have hzero : inner ℝ (psoWeightMat.toEuclideanLin e) (J.toEuclideanLin Δlam) = 0 := by
    rw [inner_toEuclideanLin_eq_transpose, hker, inner_zero_left]
  have hpos : 0 < psoCost e := (psoCost_pos_iff e).mpr hne
  have hneg : inner ℝ (psoWeightMat.toEuclideanLin e) (-e) = -psoCost e := by
    rw [inner_neg_right, real_inner_comm, psoCost_def]
  rw [hnewton, hneg] at hzero
  linarith

/-! ### Co-State Boxes, Hilbert Projection, and Particle Swarm Trajectory -/

/-- Uniform initialization box $\boldsymbol{\lambda}_r(t_i) \in [-40, 40]^3$,
$\boldsymbol{\lambda}_v(t_i) \in [-2, 2]^3$, $\lambda_m(t_i) \in [0, 2]$. -/
def coStateInitBox : Set (EuclideanSpace ℝ (Fin 7)) :=
  {lam | (∀ j : Fin 3, posPart lam j ∈ Set.Icc (-40 : ℝ) 40) ∧
    (∀ j : Fin 3, velPart lam j ∈ Set.Icc (-2 : ℝ) 2) ∧
    massPart lam ∈ Set.Icc (0 : ℝ) 2}

theorem coStateInitBox_def :
    coStateInitBox =
      {lam | (∀ j : Fin 3, posPart lam j ∈ Set.Icc (-40 : ℝ) 40) ∧
        (∀ j : Fin 3, velPart lam j ∈ Set.Icc (-2 : ℝ) 2) ∧
        massPart lam ∈ Set.Icc (0 : ℝ) 2} := rfl

theorem mem_coStateInitBox_iff {lam : EuclideanSpace ℝ (Fin 7)} :
    lam ∈ coStateInitBox ↔
      (∀ j : Fin 3, posPart lam j ∈ Set.Icc (-40 : ℝ) 40) ∧
        (∀ j : Fin 3, velPart lam j ∈ Set.Icc (-2 : ℝ) 2) ∧
        massPart lam ∈ Set.Icc (0 : ℝ) 2 := Iff.rfl

theorem mem_coStateInitBox_coords_iff {lam : EuclideanSpace ℝ (Fin 7)} :
    lam ∈ coStateInitBox ↔
      lam 0 ∈ Set.Icc (-40 : ℝ) 40 ∧ lam 1 ∈ Set.Icc (-40 : ℝ) 40 ∧
        lam 2 ∈ Set.Icc (-40 : ℝ) 40 ∧ lam 3 ∈ Set.Icc (-2 : ℝ) 2 ∧
        lam 4 ∈ Set.Icc (-2 : ℝ) 2 ∧ lam 5 ∈ Set.Icc (-2 : ℝ) 2 ∧
        lam 6 ∈ Set.Icc (0 : ℝ) 2 := by
  rw [mem_coStateInitBox_iff]
  simp only [Fin.forall_fin_succ, Fin.isValue, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
    posPart_apply_zero, posPart_apply_one, posPart_apply_two, velPart_apply_zero,
    velPart_apply_one, velPart_apply_two, massPart_apply, IsEmpty.forall_iff, and_true,
    and_assoc]

/-- Bounded PSO search box $\boldsymbol{\lambda}_r(t_i) \in [-100, 100]^3$,
$\boldsymbol{\lambda}_v(t_i) \in [-10, 10]^3$, $\lambda_m(t_i) \in [0, 10]$. -/
def coStateSearchBox : Set (EuclideanSpace ℝ (Fin 7)) :=
  {lam | (∀ j : Fin 3, posPart lam j ∈ Set.Icc (-100 : ℝ) 100) ∧
    (∀ j : Fin 3, velPart lam j ∈ Set.Icc (-10 : ℝ) 10) ∧
    massPart lam ∈ Set.Icc (0 : ℝ) 10}

theorem coStateSearchBox_def :
    coStateSearchBox =
      {lam | (∀ j : Fin 3, posPart lam j ∈ Set.Icc (-100 : ℝ) 100) ∧
        (∀ j : Fin 3, velPart lam j ∈ Set.Icc (-10 : ℝ) 10) ∧
        massPart lam ∈ Set.Icc (0 : ℝ) 10} := rfl

theorem mem_coStateSearchBox_iff {lam : EuclideanSpace ℝ (Fin 7)} :
    lam ∈ coStateSearchBox ↔
      (∀ j : Fin 3, posPart lam j ∈ Set.Icc (-100 : ℝ) 100) ∧
        (∀ j : Fin 3, velPart lam j ∈ Set.Icc (-10 : ℝ) 10) ∧
        massPart lam ∈ Set.Icc (0 : ℝ) 10 := Iff.rfl

theorem mem_coStateSearchBox_coords_iff {lam : EuclideanSpace ℝ (Fin 7)} :
    lam ∈ coStateSearchBox ↔
      lam 0 ∈ Set.Icc (-100 : ℝ) 100 ∧ lam 1 ∈ Set.Icc (-100 : ℝ) 100 ∧
        lam 2 ∈ Set.Icc (-100 : ℝ) 100 ∧ lam 3 ∈ Set.Icc (-10 : ℝ) 10 ∧
        lam 4 ∈ Set.Icc (-10 : ℝ) 10 ∧ lam 5 ∈ Set.Icc (-10 : ℝ) 10 ∧
        lam 6 ∈ Set.Icc (0 : ℝ) 10 := by
  rw [mem_coStateSearchBox_iff]
  simp only [Fin.forall_fin_succ, Fin.isValue, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
    posPart_apply_zero, posPart_apply_one, posPart_apply_two, velPart_apply_zero,
    velPart_apply_one, velPart_apply_two, massPart_apply, IsEmpty.forall_iff, and_true,
    and_assoc]

theorem coStateInitBox_subset_coStateSearchBox : coStateInitBox ⊆ coStateSearchBox := by
  intro lam h
  rw [mem_coStateInitBox_coords_iff] at h
  rw [mem_coStateSearchBox_coords_iff]
  rcases h with ⟨h0, h1, h2, h3, h4, h5, h6⟩
  refine ⟨⟨by linarith [h0.1], by linarith [h0.2]⟩,
    ⟨by linarith [h1.1], by linarith [h1.2]⟩,
    ⟨by linarith [h2.1], by linarith [h2.2]⟩,
    ⟨by linarith [h3.1], by linarith [h3.2]⟩,
    ⟨by linarith [h4.1], by linarith [h4.2]⟩,
    ⟨by linarith [h5.1], by linarith [h5.2]⟩,
    ⟨h6.1, by linarith [h6.2]⟩⟩

private lemma isCompact_fin7_box (lo hi : Fin 7 → ℝ) :
    IsCompact {x : EuclideanSpace ℝ (Fin 7) | ∀ i : Fin 7, x i ∈ Set.Icc (lo i) (hi i)} := by
  let S : Set (EuclideanSpace ℝ (Fin 7)) :=
    {x | ∀ i : Fin 7, x i ∈ Set.Icc (lo i) (hi i)}
  have hS_closed : IsClosed S := by
    have heq : S = ⋂ i : Fin 7, (fun x : EuclideanSpace ℝ (Fin 7) => x i) ⁻¹'
        Set.Icc (lo i) (hi i) := by ext x; simp [S]
    rw [heq]
    exact isClosed_iInter fun i => isClosed_Icc.preimage (PiLp.continuous_apply 2 _ i)
  have hS_bdd : Bornology.IsBounded S := by
    let R : ℝ := Real.sqrt (∑ i : Fin 7, (max |lo i| |hi i|) ^ 2)
    refine isBounded_iff_forall_norm_le.mpr ⟨R, fun x hx => ?_⟩
    have hcoord : ∀ i : Fin 7, |x i| ≤ max |lo i| |hi i| := fun i => by
      have hxi := hx i
      rw [abs_le]
      exact ⟨by linarith [hxi.1, neg_le_abs (lo i), le_max_left |lo i| |hi i|],
        by linarith [hxi.2, le_abs_self (hi i), le_max_right |lo i| |hi i|]⟩
    have hsq : ‖x‖ ^ 2 ≤ ∑ i : Fin 7, (max |lo i| |hi i|) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_le_sum fun i _ => ?_
      exact pow_le_pow_left₀ (abs_nonneg _) (hcoord i) 2
    exact Real.le_sqrt_of_sq_le hsq
  exact Metric.isCompact_of_isClosed_isBounded hS_closed hS_bdd

theorem coStateInitBox_nonempty : coStateInitBox.Nonempty := by
  refine ⟨0, ?_⟩
  rw [mem_coStateInitBox_coords_iff]
  norm_num

theorem coStateInitBox_isCompact : IsCompact coStateInitBox := by
  let lo : Fin 7 → ℝ := fun i => if (i : ℕ) < 3 then -40 else if (i : ℕ) < 6 then -2 else 0
  let hi : Fin 7 → ℝ := fun i => if (i : ℕ) < 3 then 40 else if (i : ℕ) < 6 then 2 else 2
  have heq : coStateInitBox =
      {x : EuclideanSpace ℝ (Fin 7) | ∀ i : Fin 7, x i ∈ Set.Icc (lo i) (hi i)} := by
    ext lam
    rw [mem_coStateInitBox_coords_iff]
    simp only [lo, hi, Set.mem_ofPred_eq, Fin.forall_fin_succ, Fin.isValue, Fin.val_zero,
      Fin.val_succ, IsEmpty.forall_iff, and_true]
    norm_num
  rw [heq]
  exact isCompact_fin7_box lo hi

theorem coStateInitBox_isComplete : IsComplete coStateInitBox :=
  coStateInitBox_isCompact.isComplete

theorem coStateInitBox_convex : Convex ℝ coStateInitBox := by
  intro x hx y hy a b ha hb hab
  rw [mem_coStateInitBox_coords_iff] at hx hy ⊢
  refine ⟨convex_Icc (-40) 40 hx.1 hy.1 ha hb hab,
    convex_Icc (-40) 40 hx.2.1 hy.2.1 ha hb hab,
    convex_Icc (-40) 40 hx.2.2.1 hy.2.2.1 ha hb hab,
    convex_Icc (-2) 2 hx.2.2.2.1 hy.2.2.2.1 ha hb hab,
    convex_Icc (-2) 2 hx.2.2.2.2.1 hy.2.2.2.2.1 ha hb hab,
    convex_Icc (-2) 2 hx.2.2.2.2.2.1 hy.2.2.2.2.2.1 ha hb hab,
    convex_Icc 0 2 hx.2.2.2.2.2.2 hy.2.2.2.2.2.2 ha hb hab⟩

theorem coStateSearchBox_nonempty : coStateSearchBox.Nonempty := by
  refine ⟨0, ?_⟩
  rw [mem_coStateSearchBox_coords_iff]
  norm_num

theorem coStateSearchBox_isCompact : IsCompact coStateSearchBox := by
  let lo : Fin 7 → ℝ := fun i => if (i : ℕ) < 3 then -100 else if (i : ℕ) < 6 then -10 else 0
  let hi : Fin 7 → ℝ := fun i => if (i : ℕ) < 3 then 100 else if (i : ℕ) < 6 then 10 else 10
  have heq : coStateSearchBox =
      {x : EuclideanSpace ℝ (Fin 7) | ∀ i : Fin 7, x i ∈ Set.Icc (lo i) (hi i)} := by
    ext lam
    rw [mem_coStateSearchBox_coords_iff]
    simp only [lo, hi, Set.mem_ofPred_eq, Fin.forall_fin_succ, Fin.isValue, Fin.val_zero,
      Fin.val_succ, IsEmpty.forall_iff, and_true]
    norm_num
  rw [heq]
  exact isCompact_fin7_box lo hi

theorem coStateSearchBox_isComplete : IsComplete coStateSearchBox :=
  coStateSearchBox_isCompact.isComplete

theorem coStateSearchBox_convex : Convex ℝ coStateSearchBox := by
  intro x hx y hy a b ha hb hab
  rw [mem_coStateSearchBox_coords_iff] at hx hy ⊢
  refine ⟨convex_Icc (-100) 100 hx.1 hy.1 ha hb hab,
    convex_Icc (-100) 100 hx.2.1 hy.2.1 ha hb hab,
    convex_Icc (-100) 100 hx.2.2.1 hy.2.2.1 ha hb hab,
    convex_Icc (-10) 10 hx.2.2.2.1 hy.2.2.2.1 ha hb hab,
    convex_Icc (-10) 10 hx.2.2.2.2.1 hy.2.2.2.2.1 ha hb hab,
    convex_Icc (-10) 10 hx.2.2.2.2.2.1 hy.2.2.2.2.2.1 ha hb hab,
    convex_Icc 0 10 hx.2.2.2.2.2.2 hy.2.2.2.2.2.2 ha hb hab⟩

private lemma boxClamp_ineq {a b t y : ℝ} (hab : a ≤ b) (hy : y ∈ Set.Icc a b) :
    (t - max a (min b t)) * (y - max a (min b t)) ≤ 0 := by
  rcases le_total t a with hta | hta
  · rw [min_eq_right (hta.trans hab), max_eq_left hta]
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hta) (sub_nonneg.mpr hy.1)
  · rcases le_total t b with htb | htb
    · rw [min_eq_right htb, max_eq_right hta, sub_self, zero_mul]
    · rw [min_eq_left htb, max_eq_right hab]
      exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr htb) (sub_nonpos.mpr hy.2)

/-- Exact coordinatewise clamping formula for `GameTheory.hilbertProjection` onto
`coStateSearchBox`. -/
theorem hilbertProjection_coStateSearchBox_eq (z : EuclideanSpace ℝ (Fin 7)) :
    GameTheory.hilbertProjection coStateSearchBox coStateSearchBox_nonempty
        coStateSearchBox_isComplete coStateSearchBox_convex z =
      !₂[max (-100) (min 100 (z 0)), max (-100) (min 100 (z 1)),
        max (-100) (min 100 (z 2)), max (-10) (min 10 (z 3)),
        max (-10) (min 10 (z 4)), max (-10) (min 10 (z 5)), max 0 (min 10 (z 6))] := by
  symm
  rw [GameTheory.eq_hilbertProjection_iff]
  refine ⟨?_, fun y hy => ?_⟩
  · rw [mem_coStateSearchBox_coords_iff]
    refine ⟨⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩,
      ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩,
      ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩,
      ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩,
      ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩,
      ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩,
      ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩⟩
  · rw [mem_coStateSearchBox_coords_iff] at hy
    rcases hy with ⟨hy0, hy1, hy2, hy3, hy4, hy5, hy6⟩
    have h0 := boxClamp_ineq (by norm_num : (-100 : ℝ) ≤ 100) hy0 (t := z 0)
    have h1 := boxClamp_ineq (by norm_num : (-100 : ℝ) ≤ 100) hy1 (t := z 1)
    have h2 := boxClamp_ineq (by norm_num : (-100 : ℝ) ≤ 100) hy2 (t := z 2)
    have h3 := boxClamp_ineq (by norm_num : (-10 : ℝ) ≤ 10) hy3 (t := z 3)
    have h4 := boxClamp_ineq (by norm_num : (-10 : ℝ) ≤ 10) hy4 (t := z 4)
    have h5 := boxClamp_ineq (by norm_num : (-10 : ℝ) ≤ 10) hy5 (t := z 5)
    have h6 := boxClamp_ineq (by norm_num : (0 : ℝ) ≤ 10) hy6 (t := z 6)
    rw [PiLp.inner_apply, Fin.sum_univ_seven]
    simp only [RCLike.inner_apply, conj_trivial, PiLp.sub_apply]
    change (y 0 - max (-100) (min 100 (z 0))) * (z 0 - max (-100) (min 100 (z 0))) +
        (y 1 - max (-100) (min 100 (z 1))) * (z 1 - max (-100) (min 100 (z 1))) +
        (y 2 - max (-100) (min 100 (z 2))) * (z 2 - max (-100) (min 100 (z 2))) +
        (y 3 - max (-10) (min 10 (z 3))) * (z 3 - max (-10) (min 10 (z 3))) +
        (y 4 - max (-10) (min 10 (z 4))) * (z 4 - max (-10) (min 10 (z 4))) +
        (y 5 - max (-10) (min 10 (z 5))) * (z 5 - max (-10) (min 10 (z 5))) +
        (y 6 - max 0 (min 10 (z 6))) * (z 6 - max 0 (min 10 (z 6))) ≤ 0
    linarith

/-- Hilbert-projected particle swarm trajectory on `coStateSearchBox` minimizing
`psoCost (F lam)`. -/
def coStatePSOTrajectory {ι : Type*} [Fintype ι] [Nonempty ι] [LinearOrder ι]
    (F : EuclideanSpace ℝ (Fin 7) → EuclideanSpace ℝ (Fin 7))
    (c : ParticleSwarm.SwarmCoeffs ι) (X₀ V₀ : ι → EuclideanSpace ℝ (Fin 7)) (k : ℕ) :
    ParticleSwarm.SwarmState ι (EuclideanSpace ℝ (Fin 7)) :=
  ParticleSwarm.hilbertSwarmTrajectory (fun lam => psoCost (F lam))
    coStateSearchBox coStateSearchBox_nonempty coStateSearchBox_isComplete
    coStateSearchBox_convex c X₀ V₀ k

theorem coStatePSOTrajectory_def {ι : Type*} [Fintype ι] [Nonempty ι] [LinearOrder ι]
    (F : EuclideanSpace ℝ (Fin 7) → EuclideanSpace ℝ (Fin 7))
    (c : ParticleSwarm.SwarmCoeffs ι) (X₀ V₀ : ι → EuclideanSpace ℝ (Fin 7)) (k : ℕ) :
    coStatePSOTrajectory F c X₀ V₀ k =
      ParticleSwarm.hilbertSwarmTrajectory (fun lam => psoCost (F lam))
        coStateSearchBox coStateSearchBox_nonempty coStateSearchBox_isComplete
        coStateSearchBox_convex c X₀ V₀ k := rfl

/-- Global-best PSO cost sequence along `coStatePSOTrajectory`. -/
def coStatePSOBestVal {ι : Type*} [Fintype ι] [Nonempty ι] [LinearOrder ι]
    (F : EuclideanSpace ℝ (Fin 7) → EuclideanSpace ℝ (Fin 7))
    (c : ParticleSwarm.SwarmCoeffs ι) (X₀ V₀ : ι → EuclideanSpace ℝ (Fin 7)) (k : ℕ) : ℝ :=
  psoCost (F (coStatePSOTrajectory F c X₀ V₀ k).gbest)

theorem coStatePSOBestVal_def {ι : Type*} [Fintype ι] [Nonempty ι] [LinearOrder ι]
    (F : EuclideanSpace ℝ (Fin 7) → EuclideanSpace ℝ (Fin 7))
    (c : ParticleSwarm.SwarmCoeffs ι) (X₀ V₀ : ι → EuclideanSpace ℝ (Fin 7)) (k : ℕ) :
    coStatePSOBestVal F c X₀ V₀ k = psoCost (F (coStatePSOTrajectory F c X₀ V₀ k).gbest) := rfl

theorem coStatePSOBestVal_apply {ι : Type*} [Fintype ι] [Nonempty ι] [LinearOrder ι]
    (F : EuclideanSpace ℝ (Fin 7) → EuclideanSpace ℝ (Fin 7))
    (c : ParticleSwarm.SwarmCoeffs ι) (X₀ V₀ : ι → EuclideanSpace ℝ (Fin 7)) (k : ℕ) :
    coStatePSOBestVal F c X₀ V₀ k =
      ParticleSwarm.swarmBestVal (fun lam => psoCost (F lam))
        (GameTheory.hilbertProjection coStateSearchBox coStateSearchBox_nonempty
          coStateSearchBox_isComplete coStateSearchBox_convex) c X₀ V₀ k := by
  rw [coStatePSOBestVal_def, coStatePSOTrajectory_def, ParticleSwarm.hilbertSwarmTrajectory_def,
    ParticleSwarm.swarmBestVal_apply]

theorem coStatePSOTrajectory_pos_mem_succ {ι : Type*} [Fintype ι] [Nonempty ι] [LinearOrder ι]
    (F : EuclideanSpace ℝ (Fin 7) → EuclideanSpace ℝ (Fin 7))
    (c : ParticleSwarm.SwarmCoeffs ι) (X₀ V₀ : ι → EuclideanSpace ℝ (Fin 7)) (k : ℕ) (i : ι) :
    (coStatePSOTrajectory F c X₀ V₀ (k + 1)).pos i ∈ coStateSearchBox :=
  ParticleSwarm.hilbertSwarmTrajectory_pos_mem_succ (fun lam => psoCost (F lam))
    coStateSearchBox_nonempty coStateSearchBox_isComplete coStateSearchBox_convex c X₀ V₀ k i

theorem coStatePSOTrajectory_pos_mem {ι : Type*} [Fintype ι] [Nonempty ι] [LinearOrder ι]
    (F : EuclideanSpace ℝ (Fin 7) → EuclideanSpace ℝ (Fin 7))
    (c : ParticleSwarm.SwarmCoeffs ι) {X₀ : ι → EuclideanSpace ℝ (Fin 7)}
    (hX₀ : ∀ i, X₀ i ∈ coStateSearchBox) (V₀ : ι → EuclideanSpace ℝ (Fin 7)) (k : ℕ) (i : ι) :
    (coStatePSOTrajectory F c X₀ V₀ k).pos i ∈ coStateSearchBox :=
  ParticleSwarm.hilbertSwarmTrajectory_pos_mem (fun lam => psoCost (F lam))
    coStateSearchBox_nonempty coStateSearchBox_isComplete coStateSearchBox_convex c hX₀ V₀ k i

theorem coStatePSOTrajectory_gbest_mem {ι : Type*} [Fintype ι] [Nonempty ι] [LinearOrder ι]
    (F : EuclideanSpace ℝ (Fin 7) → EuclideanSpace ℝ (Fin 7))
    (c : ParticleSwarm.SwarmCoeffs ι) {X₀ : ι → EuclideanSpace ℝ (Fin 7)}
    (hX₀ : ∀ i, X₀ i ∈ coStateSearchBox) (V₀ : ι → EuclideanSpace ℝ (Fin 7)) (k : ℕ) :
    (coStatePSOTrajectory F c X₀ V₀ k).gbest ∈ coStateSearchBox :=
  ParticleSwarm.hilbertSwarmTrajectory_gbest_mem (fun lam => psoCost (F lam))
    coStateSearchBox_nonempty coStateSearchBox_isComplete coStateSearchBox_convex c hX₀ V₀ k

theorem coStatePSOBestVal_antitone {ι : Type*} [Fintype ι] [Nonempty ι] [LinearOrder ι]
    (F : EuclideanSpace ℝ (Fin 7) → EuclideanSpace ℝ (Fin 7))
    (c : ParticleSwarm.SwarmCoeffs ι) (X₀ V₀ : ι → EuclideanSpace ℝ (Fin 7)) :
    Antitone (coStatePSOBestVal F c X₀ V₀) := by
  have heq : coStatePSOBestVal F c X₀ V₀ =
      ParticleSwarm.swarmBestVal (fun lam => psoCost (F lam))
        (GameTheory.hilbertProjection coStateSearchBox coStateSearchBox_nonempty
          coStateSearchBox_isComplete coStateSearchBox_convex) c X₀ V₀ :=
    funext fun k => coStatePSOBestVal_apply F c X₀ V₀ k
  rw [heq]
  exact ParticleSwarm.swarmBestVal_antitone _ _ c X₀ V₀

/-- PSO stagnation window length of 50 iterations. -/
def psoStagnationWindow : ℕ := 50
theorem psoStagnationWindow_def : psoStagnationWindow = 50 := rfl

/-- PSO objective improvement tolerance $10^{-6}$. -/
def psoImproveTol : ℝ := 1e-6
theorem psoImproveTol_def : psoImproveTol = 1e-6 := rfl

/-- PSO maximum wall-clock budget of 30 minutes per trial. -/
def psoMaxTimeMin : ℝ := 30
theorem psoMaxTimeMin_def : psoMaxTimeMin = 30 := rfl

/-- Minimum adaptive neighborhood size fraction `0.05`. -/
def psoMinAdaptiveNeighFrac : ℝ := 0.05
theorem psoMinAdaptiveNeighFrac_def : psoMinAdaptiveNeighFrac = 0.05 := rfl

/-- Number of stochastic PSO co-state initialization trials (`100`) per swarm size. -/
def psoTrialCount : ℕ := 100
theorem psoTrialCount_def : psoTrialCount = 100 := rfl

/-- Benchmark swarm sizes tested across Scenarios 1 and 2. -/
def psoSwarmSizes : List ℕ := [250, 500, 750, 1000, 2000, 3000, 4000, 5000]
theorem psoSwarmSizes_def : psoSwarmSizes = [250, 500, 750, 1000, 2000, 3000, 4000, 5000] := rfl

/-- Tolerance-guarded PSO stopping criterion: terminates at step `k` when `Kmax ≤ k` or when `M ≤ k`
and improvement `g (k - M) - g k` over the window of length `M` is at most `tol`. -/
def psoTolTerminated (M : ℕ) (tol : ℝ) (Kmax : ℕ) (g : ℕ → ℝ) (k : ℕ) : Prop :=
  Kmax ≤ k ∨ (M ≤ k ∧ g (k - M) - g k ≤ tol)

theorem psoTolTerminated_def (M : ℕ) (tol : ℝ) (Kmax : ℕ) (g : ℕ → ℝ) (k : ℕ) :
    psoTolTerminated M tol Kmax g k = (Kmax ≤ k ∨ (M ≤ k ∧ g (k - M) - g k ≤ tol)) := rfl

@[simp, grind =]
theorem psoTolTerminated_iff {M : ℕ} {tol : ℝ} {Kmax : ℕ} {g : ℕ → ℝ} {k : ℕ} :
    psoTolTerminated M tol Kmax g k ↔ Kmax ≤ k ∨ (M ≤ k ∧ g (k - M) - g k ≤ tol) := Iff.rfl

/-- Exact-stagnation `ParticleSwarm.IsTerminated` implies tolerance-based `psoTolTerminated`
for any nonnegative tolerance `0 ≤ tol`. -/
theorem psoTolTerminated_of_isTerminated {M Kmax k : ℕ} {tol : ℝ} {g : ℕ → ℝ}
    (htol : 0 ≤ tol) (h : ParticleSwarm.IsTerminated M Kmax g k) :
    psoTolTerminated M tol Kmax g k := by
  rw [ParticleSwarm.isTerminated_iff] at h
  rcases h with hk | ⟨hM, heq⟩
  · exact Or.inl hk
  · exact Or.inr ⟨hM, by rw [heq, sub_self]; exact htol⟩

end

end Papers.arxiv_2302_04128
