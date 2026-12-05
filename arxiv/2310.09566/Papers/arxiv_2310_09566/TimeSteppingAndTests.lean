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

public import PaperLib.NumericalAnalysis.TimeIntegration.ExplicitHeun
public import Papers.arxiv_2310_09566.Hyperbolicity
public import TauCeti.Analysis.SpecialFunctions.Erf.Basic

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# SSP-RK Time Stepping, CFL Bounds, Resistive Sources, and Benchmark Tests (`arXiv:2310.09566`)

Formalizes Sections 4–5 of `arXiv:2310.09566` (`main.tex`, 1141–1799):
- **Sec. 4–5**: `sspRK2/3/4*`, `plasmaMaxWaveSpeedX/Y`, `plasmaCellMaxSpeedX/Y`, `cflTimeStep1D*`,
  `cflTimeStep2DLiteral/Repaired*`, `resistive*`, and benchmark tests (`5.1`–`5.2`).

## Formalization Notes
1. Line 1239 (`cflTimeStep2DLiteral`): `\Delta x/\Lambda^x+\Delta y/\Lambda^y` ->
   `cflTimeStep2DRepaired`.
2. Line 1209 (`sspRK4Step`): 14-digit weights sum to `1 - 10^{-14}`.
3. Lines 1665–1687 (`test:2d_gem`): `B_0\tan(y/d)`, `p_e<0`, `(m_e/m_p)n`, no `\psi_0` ->
   `gemInitRepairedState`. -/

@[expose] public section

namespace Papers.arxiv_2310_09566

/-! ### Section 4: SSP-RK Time Integration (`sec:full_disc`) -/
section TimeStepping

/-- Convex-combination coefficients `\alpha_{im}` of the 2-stage, 2nd-order SSP-RK scheme. -/
noncomputable def sspRK2Alpha : ℕ → ℕ → ℝ
  | 1, 0 => 1 | 2, 0 => 1 / 2 | 2, 1 => 1 / 2 | _, _ => 0
lemma sspRK2Alpha_def : sspRK2Alpha = fun i k ↦ match i, k with
  | 1, 0 => 1 | 2, 0 => 1 / 2 | 2, 1 => 1 / 2 | _, _ => 0 := rfl
@[simp, grind =] lemma sspRK2Alpha_one_zero : sspRK2Alpha 1 0 = 1 := rfl
@[simp, grind =] lemma sspRK2Alpha_two_zero : sspRK2Alpha 2 0 = 1 / 2 := rfl
@[simp, grind =] lemma sspRK2Alpha_two_one : sspRK2Alpha 2 1 = 1 / 2 := rfl

/-- Forward-Euler coefficients `\beta_{im}` of the 2-stage, 2nd-order SSP-RK scheme. -/
noncomputable def sspRK2Beta : ℕ → ℕ → ℝ | 1, 0 => 1 | 2, 1 => 1 / 2 | _, _ => 0
lemma sspRK2Beta_def : sspRK2Beta = fun i k ↦ match i, k with
  | 1, 0 => 1 | 2, 1 => 1 / 2 | _, _ => 0 := rfl
@[simp, grind =] lemma sspRK2Beta_one_zero : sspRK2Beta 1 0 = 1 := rfl
@[simp, grind =] lemma sspRK2Beta_two_zero : sspRK2Beta 2 0 = 0 := rfl
@[simp, grind =] lemma sspRK2Beta_two_one : sspRK2Beta 2 1 = 1 / 2 := rfl
private lemma sspRK2_coeff_props (i k : ℕ) :
    0 ≤ sspRK2Alpha i k ∧ 0 ≤ sspRK2Beta i k ∧ sspRK2Beta i k ≤ sspRK2Alpha i k := by
  match i, k with
  | 1, 0 | 2, 0 | 2, 1 => norm_num [sspRK2Alpha_def, sspRK2Beta_def]
  | 0, _ | 1, _ + 1 | 2, _ + 2 | _ + 3, _ => simp [sspRK2Alpha_def, sspRK2Beta_def]
private lemma sspRK2Alpha_sum_eq_one {i : ℕ} (hi1 : 1 ≤ i) (hi2 : i ≤ 2) :
    (∑ k : Fin i, sspRK2Alpha i k) = 1 := by
  interval_cases i
  · simp [sspRK2Alpha_one_zero]
  · simp [Fin.sum_univ_two, sspRK2Alpha_two_zero, sspRK2Alpha_two_one]; norm_num
/-- The 2-stage SSP-RK Shu–Osher step coincides identically with `heunStep`. -/
theorem shuOsherStages_sspRK2_eq_heunStep {V : Type*} [AddCommGroup V] [Module ℝ V]
    (L : V → V) (Δt : ℝ) (u₀ : V) :
    shuOsherStages sspRK2Alpha sspRK2Beta L Δt u₀ 2 = heunStep L Δt u₀ := by
  have h1 : shuOsherStages sspRK2Alpha sspRK2Beta L Δt u₀ 1 = u₀ + Δt • L u₀ := by
    rw [shuOsherStages_succ, Fin.sum_univ_one]
    simp [sspRK2Alpha_one_zero, sspRK2Beta_one_zero, shuOsherStages_zero]
  rw [shuOsherStages_succ, Fin.sum_univ_two, Fin.val_zero, Fin.val_one, shuOsherStages_zero, h1,
    heunStep_apply, sspRK2Alpha_two_zero, sspRK2Alpha_two_one, sspRK2Beta_two_zero,
    sspRK2Beta_two_one]
  module
/-- Strong stability preservation for the 2-stage SSP-RK scheme (and `heunStep`). -/
theorem sspRK2_strong_stability {V : Type*} [AddCommGroup V] [Module ℝ V]
    {J : V → ℝ} {L : V → V} {τ_FE Δt : ℝ} (u₀ : V) (hJ : ConvexOn ℝ Set.univ J)
    (hFE : ∀ τ ∈ Set.Icc 0 τ_FE, ∀ u : V, J (forwardEulerStep L τ u) ≤ J u)
    (hΔt_nonneg : 0 ≤ Δt) (hΔt_le : Δt ≤ τ_FE) :
    (∀ i ≤ 2, J (shuOsherStages sspRK2Alpha sspRK2Beta L Δt u₀ i) ≤ J u₀) ∧
      J (heunStep L Δt u₀) ≤ J u₀ := by
  have hall := gottlieb_shu_osher_ssp (α := sspRK2Alpha) (β := sspRK2Beta) (s := 2) u₀ hJ hFE
    (fun i _ _ k ↦ (sspRK2_coeff_props i k).1) (fun _ h1 h2 ↦ sspRK2Alpha_sum_eq_one h1 h2)
    (fun i _ _ k ↦ (sspRK2_coeff_props i k).2.1) hΔt_nonneg
    (fun i _ _ k ↦ (mul_le_mul_of_nonneg_right hΔt_le (sspRK2_coeff_props i k).2.1).trans
      (mul_le_mul_of_nonneg_left (sspRK2_coeff_props i k).2.2 (hΔt_nonneg.trans hΔt_le)))
  exact ⟨hall, shuOsherStages_sspRK2_eq_heunStep L Δt u₀ ▸ hall 2 le_rfl⟩
/-- The 2-stage SSP-RK scheme matches `heunTableau` (`IsOrderTwo` and `explicitStep`). -/
theorem sspRK2_matches_heunTableau {V : Type*} [AddCommGroup V] [Module ℝ V]
    (L : V → V) (Δt : ℝ) (u₀ : V) : heunTableau.IsOrderTwo ∧
      shuOsherStages sspRK2Alpha sspRK2Beta L Δt u₀ 2 = heunTableau.explicitStep L Δt u₀ :=
  ⟨heunTableau_isOrderTwo, (shuOsherStages_sspRK2_eq_heunStep L Δt u₀).trans
    (heunTableau_explicitStep_eq_heunStep L Δt u₀).symm⟩
/-- `PaperLib`'s `shuOsherRK3Alpha` and `shuOsherRK3Beta` match the 3rd-order SSP-RK table. -/
theorem sspRK3_matches_table : shuOsherRK3Alpha 1 0 = 1 ∧ shuOsherRK3Alpha 2 0 = 3 / 4 ∧
    shuOsherRK3Alpha 2 1 = 1 / 4 ∧ shuOsherRK3Alpha 3 0 = 1 / 3 ∧ shuOsherRK3Alpha 3 1 = 0 ∧
    shuOsherRK3Alpha 3 2 = 2 / 3 ∧ shuOsherRK3Beta 1 0 = 1 ∧ shuOsherRK3Beta 2 0 = 0 ∧
    shuOsherRK3Beta 2 1 = 1 / 4 ∧ shuOsherRK3Beta 3 0 = 0 ∧ shuOsherRK3Beta 3 1 = 0 ∧
    shuOsherRK3Beta 3 2 = 2 / 3 := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
/-- The 3-stage SSP-RK scheme is order-3, matches `shuOsherRK3Tableau.explicitStep`, and is SSP. -/
theorem sspRK3_orderThree_and_ssp {V : Type*} [AddCommGroup V] [Module ℝ V]
    {J : V → ℝ} {L : V → V} {τ_FE Δt : ℝ} (u₀ : V) (hJ : ConvexOn ℝ Set.univ J)
    (hFE : ∀ τ ∈ Set.Icc 0 τ_FE, ∀ u : V, J (forwardEulerStep L τ u) ≤ J u)
    (hΔt_nonneg : 0 ≤ Δt) (hΔt_le : Δt ≤ τ_FE) : shuOsherRK3Tableau.IsOrderThree ∧
      shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L Δt u₀ 3 =
        shuOsherRK3Tableau.explicitStep L Δt u₀ ∧
      (∀ i ≤ 3, J (shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L Δt u₀ i) ≤ J u₀) := by
  refine ⟨shuOsherRK3Tableau_isOrderThree, ?_,
    (shuOsherRK3_strong_stability u₀ hJ hFE hΔt_nonneg hΔt_le).1⟩
  rw [shuOsherStages_three_eq_stageOut, ButcherTableau.explicitStep_apply,
    ← shuOsherRK3Tableau.eq_explicitStages_of_isStageSolution shuOsherRK3Tableau_isExplicit
      (shuOsherRK3Tableau_isStageSolution L Δt u₀)]
/-- Five-stage 4th-order Spiteri–Ruuth SSP-RK step (`main.tex` lines 1192–1216). -/
noncomputable def sspRK4Step {V : Type*} [AddCommMonoid V] [Module ℝ V]
    (L : V → V) (Δt : ℝ) (u₀ : V) : V :=
  let u1 := u₀ + (0.39175222700392 * Δt) • L u₀
  let u2 := (0.44437049406734 : ℝ) • u₀ + (0.55562950593266 : ℝ) • u1 +
    (0.36841059262959 * Δt) • L u1
  let u3 := (0.62010185138540 : ℝ) • u₀ + (0.37989814861460 : ℝ) • u2 +
    (0.25189177424738 * Δt) • L u2
  let u4 := (0.17807995410773 : ℝ) • u₀ + (0.82192004589227 : ℝ) • u3 +
    (0.54497475021237 * Δt) • L u3
  (0.00683325884039 : ℝ) • u₀ + (0.51723167208978 : ℝ) • u2 + (0.12759831133288 : ℝ) • u3 +
    (0.34833675773694 : ℝ) • u4 + (0.08460416338212 * Δt) • L u3 + (0.22600748319395 * Δt) • L u4
lemma sspRK4Step_def {V : Type*} [AddCommMonoid V] [Module ℝ V] (L : V → V) (Δt : ℝ) (u₀ : V) :
    sspRK4Step L Δt u₀ = let u1 := u₀ + (0.39175222700392 * Δt) • L u₀
      let u2 := (0.44437049406734 : ℝ) • u₀ + (0.55562950593266 : ℝ) • u1 +
        (0.36841059262959 * Δt) • L u1
      let u3 := (0.62010185138540 : ℝ) • u₀ + (0.37989814861460 : ℝ) • u2 +
        (0.25189177424738 * Δt) • L u2
      let u4 := (0.17807995410773 : ℝ) • u₀ + (0.82192004589227 : ℝ) • u3 +
        (0.54497475021237 * Δt) • L u3
      (0.00683325884039 : ℝ) • u₀ + (0.51723167208978 : ℝ) • u2 + (0.12759831133288 : ℝ) • u3 +
        (0.34833675773694 : ℝ) • u4 + (0.08460416338212 * Δt) • L u3 +
        (0.22600748319395 * Δt) • L u4 := rfl
/-- Exact stage-combination weight sums for `sspRK4Step` (`1, 1, 1`, and `1 - 10⁻¹⁴`). -/
theorem sspRK4_stage_coeff_sums : (0.44437049406734 + 0.55562950593266 : ℝ) = 1 ∧
    (0.62010185138540 + 0.37989814861460 : ℝ) = 1 ∧ (0.17807995410773 + 0.82192004589227 : ℝ) = 1 ∧
    (0.00683325884039 + 0.51723167208978 + 0.12759831133288 + 0.34833675773694 : ℝ) = 1 - 1e-14 :=
  by norm_num
/-- On a vanishing right-hand side `L = 0`, `sspRK4Step` scales `u₀` by `1 - 10⁻¹⁴`. -/
@[simp, grind =] theorem sspRK4Step_zero_rhs {V : Type*} [AddCommMonoid V] [Module ℝ V]
    (Δt : ℝ) (u₀ : V) : sspRK4Step (fun _ ↦ (0 : V)) Δt u₀ = (1 - 1e-14 : ℝ) • u₀ := by
  obtain ⟨h2, h3, h4, h5⟩ := sspRK4_stage_coeff_sums
  rw [sspRK4Step_def]; simp only [smul_zero, add_zero]
  rw [show (0.44437049406734 : ℝ) • u₀ + (0.55562950593266 : ℝ) • u₀ = u₀ by
      rw [← add_smul, h2, one_smul],
    show (0.62010185138540 : ℝ) • u₀ + (0.37989814861460 : ℝ) • u₀ = u₀ by
      rw [← add_smul, h3, one_smul],
    show (0.17807995410773 : ℝ) • u₀ + (0.82192004589227 : ℝ) • u₀ = u₀ by
      rw [← add_smul, h4, one_smul], ← add_smul, ← add_smul, ← add_smul, h5]
end TimeStepping

/-! ### Section 5: CFL Time Step and Resistive Source Terms -/
section CFLAndResistive

/-- Maximum `x`-directional wave speed `\max_{1 \le l \le 18} |\Lambda_l^x(U)|` at `U`. -/
noncomputable def plasmaMaxWaveSpeedX (γi γe χ κ : ℝ) (U : Fin 18 → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun l : Fin 18 ↦ |plasmaEigvalsX γi γe χ κ U l|
lemma plasmaMaxWaveSpeedX_def : plasmaMaxWaveSpeedX = fun γi γe χ κ U ↦
    Finset.univ.sup' Finset.univ_nonempty fun l : Fin 18 ↦ |plasmaEigvalsX γi γe χ κ U l| := rfl
@[simp, grind =] lemma plasmaMaxWaveSpeedX_apply (γi γe χ κ : ℝ) (U : Fin 18 → ℝ) :
    plasmaMaxWaveSpeedX γi γe χ κ U = Finset.univ.sup' Finset.univ_nonempty
      fun l : Fin 18 ↦ |plasmaEigvalsX γi γe χ κ U l| := rfl
/-- Maximum `y`-directional wave speed `\max_{1 \le l \le 18} |\Lambda_l^y(U)|` at `U`. -/
noncomputable def plasmaMaxWaveSpeedY (γi γe χ κ : ℝ) (U : Fin 18 → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun l : Fin 18 ↦ |plasmaEigvalsY γi γe χ κ U l|
lemma plasmaMaxWaveSpeedY_def : plasmaMaxWaveSpeedY = fun γi γe χ κ U ↦
    Finset.univ.sup' Finset.univ_nonempty fun l : Fin 18 ↦ |plasmaEigvalsY γi γe χ κ U l| := rfl
@[simp, grind =] lemma plasmaMaxWaveSpeedY_apply (γi γe χ κ : ℝ) (U : Fin 18 → ℝ) :
    plasmaMaxWaveSpeedY γi γe χ κ U = Finset.univ.sup' Finset.univ_nonempty
      fun l : Fin 18 ↦ |plasmaEigvalsY γi γe χ κ U l| := rfl
private lemma one_le_maxwell_eigval_sup (χ κ : ℝ) (f : Fin 18 → ℝ)
    (hf : ∀ m : Fin 8, f ⟨m.1 + 10, by omega⟩ = maxwellEigvals χ κ m) :
    1 ≤ Finset.univ.sup' Finset.univ_nonempty (fun l : Fin 18 ↦ |f l|) := by
  have hm := hf 4; rw [maxwellEigvals_four] at hm
  exact (le_of_eq (by rw [hm, abs_one])).trans (Finset.le_sup' (fun l ↦ |f l|) (Finset.mem_univ _))
private lemma plasmaMaxWaveSpeed_eq_aux {ev : Fin 18 → ℝ} {fi fe : Fin 5 → ℝ} {χ κ : ℝ}
    (hχ : 0 < χ) (hκ : 0 < κ) (hi : ∀ k, |fi k| < 1) (he : ∀ k, |fe k| < 1)
    (hev : ev = fin18OfBlocks fi fe (maxwellEigvals χ κ)) :
    Finset.univ.sup' Finset.univ_nonempty (fun l : Fin 18 ↦ |ev l|) = max 1 (max χ κ) := by
  refine le_antisymm (Finset.sup'_le Finset.univ_nonempty _ fun l _ ↦ ?_) ?_
  · rw [hev, fin18OfBlocks_apply]; split_ifs
    · exact (hi _).le.trans (le_max_left _ _)
    · exact (he _).le.trans (le_max_left _ _)
    · have hm (m : Fin 8) : |maxwellEigvals χ κ m| ≤ max 1 (max χ κ) := by
        fin_cases m <;> simp [maxwellEigvals_zero, maxwellEigvals_one, maxwellEigvals_two,
          maxwellEigvals_three, maxwellEigvals_four, maxwellEigvals_five, maxwellEigvals_six,
          maxwellEigvals_seven, abs_of_pos hχ, abs_of_pos hκ]
      exact hm _
  · have hmax (m : Fin 8) : |ev ⟨m.1 + 10, by omega⟩| = |maxwellEigvals χ κ m| := by
      rw [hev, fin18OfBlocks_apply]
      simp only [show ¬ (m.1 + 10 < 5) by omega, show ¬ (m.1 + 10 < 10) by omega, ↓reduceDIte]
      exact congrArg (fun x ↦ |maxwellEigvals χ κ x|) (Fin.ext (by dsimp; omega))
    have hle (i : Fin 8) := Finset.le_sup' (fun l : Fin 18 ↦ |ev l|)
      (Finset.mem_univ (⟨i.1 + 10, by omega⟩ : Fin 18))
    exact max_le (le_trans (by rw [hmax 4, maxwellEigvals_four, abs_one]) (hle 4))
      (max_le (le_trans (by rw [hmax 7, maxwellEigvals_seven, abs_of_pos hχ]) (hle 7))
        (le_trans (by rw [hmax 6, maxwellEigvals_six, abs_of_pos hκ]) (hle 6)))
/-- The `x`-directional maximum wave speed is unconditionally at least `1` (the speed of light). -/
theorem one_le_plasmaMaxWaveSpeedX (γi γe χ κ : ℝ) (U : Fin 18 → ℝ) :
    1 ≤ plasmaMaxWaveSpeedX γi γe χ κ U := by
  refine one_le_maxwell_eigval_sup χ κ _ fun m ↦ ?_
  rw [plasmaEigvalsX_apply, fin18OfBlocks_apply]
  simp only [show ¬ (m.1 + 10 < 5) by omega, show ¬ (m.1 + 10 < 10) by omega, ↓reduceDIte]
  exact congrArg (maxwellEigvals χ κ) (Fin.ext (by dsimp; omega))
/-- The `y`-directional maximum wave speed is unconditionally at least `1` (the speed of light). -/
theorem one_le_plasmaMaxWaveSpeedY (γi γe χ κ : ℝ) (U : Fin 18 → ℝ) :
    1 ≤ plasmaMaxWaveSpeedY γi γe χ κ U := by
  refine one_le_maxwell_eigval_sup χ κ _ fun m ↦ ?_
  rw [plasmaEigvalsY_apply, fin18OfBlocks_apply]
  simp only [show ¬ (m.1 + 10 < 5) by omega, show ¬ (m.1 + 10 < 10) by omega, ↓reduceDIte]
  exact congrArg (maxwellEigvals χ κ) (Fin.ext (by dsimp; omega))
/-- On admissible states (`\gamma_i, \gamma_e \in (1, 2]`, `\chi, \kappa > 0`),
`plasmaMaxWaveSpeedX` equals `\max(1, \chi, \kappa)`. -/
theorem plasmaMaxWaveSpeedX_eq_of_admissible {γi γe χ κ : ℝ} (hγi : γi ∈ Set.Ioc 1 2)
    (hγe : γe ∈ Set.Ioc 1 2) (hχ : 0 < χ) (hκ : 0 < κ) {U : Fin 18 → ℝ}
    (hU : U ∈ admissiblePlasmaConsSet γi γe) :
    plasmaMaxWaveSpeedX γi γe χ κ U = max 1 (max χ κ) :=
  plasmaMaxWaveSpeed_eq_aux hχ hκ
    (abs_fluidEigvalsX_lt_one hγi (admissibleFluidPrim_fluidPrimOfCons hU.1))
    (abs_fluidEigvalsX_lt_one hγe (admissibleFluidPrim_fluidPrimOfCons hU.2))
    (by rw [plasmaEigvalsX_def])
/-- On admissible states (`\gamma_i, \gamma_e \in (1, 2]`, `\chi, \kappa > 0`),
`plasmaMaxWaveSpeedY` equals `\max(1, \chi, \kappa)`. -/
theorem plasmaMaxWaveSpeedY_eq_of_admissible {γi γe χ κ : ℝ} (hγi : γi ∈ Set.Ioc 1 2)
    (hγe : γe ∈ Set.Ioc 1 2) (hχ : 0 < χ) (hκ : 0 < κ) {U : Fin 18 → ℝ}
    (hU : U ∈ admissiblePlasmaConsSet γi γe) :
    plasmaMaxWaveSpeedY γi γe χ κ U = max 1 (max χ κ) :=
  plasmaMaxWaveSpeed_eq_aux hχ hκ
    (abs_fluidEigvalsY_lt_one hγi (admissibleFluidPrim_fluidPrimOfCons hU.1))
    (abs_fluidEigvalsY_lt_one hγe (admissibleFluidPrim_fluidPrimOfCons hU.2))
    (by rw [plasmaEigvalsY_def])
/-- Cell-wise maximum `x`-wave speed `\max_{p} \Lambda_{\max}^x(U_p)` over a finite node index. -/
noncomputable def plasmaCellMaxSpeedX {ι : Type*} [Fintype ι] [Nonempty ι]
    (γi γe χ κ : ℝ) (U : ι → Fin 18 → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun p ↦ plasmaMaxWaveSpeedX γi γe χ κ (U p)
lemma plasmaCellMaxSpeedX_def {ι : Type*} [Fintype ι] [Nonempty ι] :
    (plasmaCellMaxSpeedX (ι := ι)) = fun γi γe χ κ U ↦
      Finset.univ.sup' Finset.univ_nonempty fun p ↦ plasmaMaxWaveSpeedX γi γe χ κ (U p) := rfl
@[simp, grind =] lemma plasmaCellMaxSpeedX_apply {ι : Type*} [Fintype ι] [Nonempty ι]
    (γi γe χ κ : ℝ) (U : ι → Fin 18 → ℝ) : plasmaCellMaxSpeedX γi γe χ κ U =
    Finset.univ.sup' Finset.univ_nonempty fun p ↦ plasmaMaxWaveSpeedX γi γe χ κ (U p) := rfl
/-- Cell-wise maximum `y`-wave speed `\max_{p} \Lambda_{\max}^y(U_p)` over a finite node index. -/
noncomputable def plasmaCellMaxSpeedY {ι : Type*} [Fintype ι] [Nonempty ι]
    (γi γe χ κ : ℝ) (U : ι → Fin 18 → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun p ↦ plasmaMaxWaveSpeedY γi γe χ κ (U p)
lemma plasmaCellMaxSpeedY_def {ι : Type*} [Fintype ι] [Nonempty ι] :
    (plasmaCellMaxSpeedY (ι := ι)) = fun γi γe χ κ U ↦
      Finset.univ.sup' Finset.univ_nonempty fun p ↦ plasmaMaxWaveSpeedY γi γe χ κ (U p) := rfl
@[simp, grind =] lemma plasmaCellMaxSpeedY_apply {ι : Type*} [Fintype ι] [Nonempty ι]
    (γi γe χ κ : ℝ) (U : ι → Fin 18 → ℝ) : plasmaCellMaxSpeedY γi γe χ κ U =
    Finset.univ.sup' Finset.univ_nonempty fun p ↦ plasmaMaxWaveSpeedY γi γe χ κ (U p) := rfl
private lemma one_le_plasmaCellMaxSpeedX {ι : Type*} [Fintype ι] [Nonempty ι]
    (γi γe χ κ : ℝ) (U : ι → Fin 18 → ℝ) : 1 ≤ plasmaCellMaxSpeedX γi γe χ κ U :=
  (one_le_plasmaMaxWaveSpeedX γi γe χ κ (U (Classical.arbitrary ι))).trans
    (Finset.le_sup' (fun p ↦ plasmaMaxWaveSpeedX γi γe χ κ (U p)) (Finset.mem_univ _))
private lemma one_le_plasmaCellMaxSpeedY {ι : Type*} [Fintype ι] [Nonempty ι]
    (γi γe χ κ : ℝ) (U : ι → Fin 18 → ℝ) : 1 ≤ plasmaCellMaxSpeedY γi γe χ κ U :=
  (one_le_plasmaMaxWaveSpeedY γi γe χ κ (U (Classical.arbitrary ι))).trans
    (Finset.le_sup' (fun p ↦ plasmaMaxWaveSpeedY γi γe χ κ (U p)) (Finset.mem_univ _))

/-- One-dimensional CFL time step (`\eqref{dt_1d}`) over nonempty cell grid `Fin Nx`. -/
noncomputable def cflTimeStep1D {Nx : ℕ} [NeZero Nx] (k : ℕ) (γi γe χ κ CFL : ℝ)
    (Δx : Fin Nx → ℝ) (U : Fin Nx → Fin (k + 1) → Fin 18 → ℝ) : ℝ :=
  CFL * Finset.univ.inf' Finset.univ_nonempty fun i ↦ Δx i / plasmaCellMaxSpeedX γi γe χ κ (U i)
lemma cflTimeStep1D_def {Nx : ℕ} [NeZero Nx] : (cflTimeStep1D (Nx := Nx)) =
    fun _ γi γe χ κ CFL Δx U ↦ CFL * Finset.univ.inf' Finset.univ_nonempty fun i ↦
      Δx i / plasmaCellMaxSpeedX γi γe χ κ (U i) := rfl
@[simp, grind =] lemma cflTimeStep1D_apply {Nx : ℕ} [NeZero Nx] (k : ℕ) (γi γe χ κ CFL : ℝ)
    (Δx : Fin Nx → ℝ) (U : Fin Nx → Fin (k + 1) → Fin 18 → ℝ) : cflTimeStep1D k γi γe χ κ CFL Δx U =
    CFL * Finset.univ.inf' Finset.univ_nonempty fun i ↦
      Δx i / plasmaCellMaxSpeedX γi γe χ κ (U i) := rfl
/-- Positivity of `cflTimeStep1D` for positive `CFL` and positive step sizes `\Delta x_i`. -/
theorem cflTimeStep1D_pos {Nx : ℕ} [NeZero Nx] (k : ℕ) (γi γe χ κ CFL : ℝ)
    (Δx : Fin Nx → ℝ) (U : Fin Nx → Fin (k + 1) → Fin 18 → ℝ)
    (hCFL : 0 < CFL) (hΔx : ∀ i, 0 < Δx i) : 0 < cflTimeStep1D k γi γe χ κ CFL Δx U :=
  mul_pos hCFL ((Finset.lt_inf'_iff Finset.univ_nonempty).2 fun i _ ↦
    div_pos (hΔx i) (zero_lt_one.trans_le (one_le_plasmaCellMaxSpeedX γi γe χ κ (U i))))
/-- The 1D CFL time step satisfies
`\Delta t \cdot \Lambda^x(U_i^p) / \Delta x_i \le \mathrm{CFL}`. -/
theorem cflTimeStep1D_bound {Nx : ℕ} [NeZero Nx] (k : ℕ) (γi γe χ κ CFL : ℝ)
    (Δx : Fin Nx → ℝ) (U : Fin Nx → Fin (k + 1) → Fin 18 → ℝ)
    (hCFL : 0 ≤ CFL) (hΔx : ∀ i, 0 < Δx i) (i : Fin Nx) (p : Fin (k + 1)) :
    cflTimeStep1D k γi γe χ κ CFL Δx U * plasmaMaxWaveSpeedX γi γe χ κ (U i p) / Δx i ≤ CFL := by
  set Λ := plasmaCellMaxSpeedX γi γe χ κ (U i)
  have hΛ : 0 < Λ := zero_lt_one.trans_le (one_le_plasmaCellMaxSpeedX γi γe χ κ (U i))
  have hdt : 0 ≤ cflTimeStep1D k γi γe χ κ CFL Δx U := mul_nonneg hCFL
    (Finset.le_inf' Finset.univ_nonempty _ fun m _ ↦ div_nonneg (hΔx m).le
      (zero_le_one.trans (one_le_plasmaCellMaxSpeedX γi γe χ κ (U m))))
  calc _ ≤ cflTimeStep1D k γi γe χ κ CFL Δx U * Λ / Δx i :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (Finset.le_sup' (fun q : Fin (k + 1) ↦
          plasmaMaxWaveSpeedX γi γe χ κ (U i q)) (Finset.mem_univ p)) hdt) (hΔx i).le
    _ ≤ (CFL * (Δx i / Λ)) * Λ / Δx i := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Finset.inf'_le (fun m ↦ Δx m /
          plasmaCellMaxSpeedX γi γe χ κ (U m)) (Finset.mem_univ i)) hCFL) hΛ.le) (hΔx i).le
    _ = CFL := by field_simp [(hΔx i).ne', hΛ.ne']
/-- Literal 2D CFL formula (`main.tex` line 1239; Erratum E1). -/
noncomputable def cflTimeStep2DLiteral {Nx Ny : ℕ} [NeZero Nx] [NeZero Ny] (k : ℕ)
    (γi γe χ κ CFL : ℝ) (Δx : Fin Nx → ℝ) (Δy : Fin Ny → ℝ)
    (U : Fin Nx → Fin Ny → Fin (k + 1) → Fin (k + 1) → Fin 18 → ℝ) : ℝ :=
  CFL * Finset.univ.inf' Finset.univ_nonempty fun ij : Fin Nx × Fin Ny ↦
    Δx ij.1 / plasmaCellMaxSpeedX γi γe χ κ (Function.uncurry (U ij.1 ij.2)) +
    Δy ij.2 / plasmaCellMaxSpeedY γi γe χ κ (Function.uncurry (U ij.1 ij.2))
lemma cflTimeStep2DLiteral_def {Nx Ny : ℕ} [NeZero Nx] [NeZero Ny] (k : ℕ)
    (γi γe χ κ CFL : ℝ) (Δx : Fin Nx → ℝ) (Δy : Fin Ny → ℝ)
    (U : Fin Nx → Fin Ny → Fin (k + 1) → Fin (k + 1) → Fin 18 → ℝ) :
    cflTimeStep2DLiteral k γi γe χ κ CFL Δx Δy U = CFL * Finset.univ.inf' Finset.univ_nonempty
      fun ij : Fin Nx × Fin Ny ↦ Δx ij.1 / plasmaCellMaxSpeedX γi γe χ κ (Function.uncurry
        (U ij.1 ij.2)) + Δy ij.2 / plasmaCellMaxSpeedY γi γe χ κ (Function.uncurry
        (U ij.1 ij.2)) := rfl
/-- Counterexample showing `cflTimeStep2DLiteral` violates the directional CFL bound. -/
theorem cflTimeStep2DLiteral_violates_cflX :
    let Δx : Fin 1 → ℝ := fun _ ↦ 1 / 10; let Δy : Fin 1 → ℝ := fun _ ↦ 1
    let U : Fin 1 → Fin 1 → Fin 1 → Fin 1 → Fin 18 → ℝ := fun _ _ _ _ ↦ samplePlasmaCons
    (0.15 : ℝ) < cflTimeStep2DLiteral 0 (4 / 3) (4 / 3) 1 1 0.15 Δx Δy U *
      plasmaMaxWaveSpeedX (4 / 3) (4 / 3) 1 1 (U 0 0 0 0) / Δx 0 := by
  intro Δx Δy U; have hγ : (4 / 3 : ℝ) ∈ Set.Ioc 1 2 := by norm_num
  have hsx : plasmaMaxWaveSpeedX (4 / 3) (4 / 3) 1 1 samplePlasmaCons = 1 := by
    simpa using plasmaMaxWaveSpeedX_eq_of_admissible hγ hγ zero_lt_one zero_lt_one
      samplePlasmaCons_mem_admissiblePlasmaConsSet
  have hsy : plasmaMaxWaveSpeedY (4 / 3) (4 / 3) 1 1 samplePlasmaCons = 1 := by
    simpa using plasmaMaxWaveSpeedY_eq_of_admissible hγ hγ zero_lt_one zero_lt_one
      samplePlasmaCons_mem_admissiblePlasmaConsSet
  have hinf : (11 / 10 : ℝ) ≤ Finset.univ.inf' Finset.univ_nonempty fun ij : Fin 1 × Fin 1 ↦
      Δx ij.1 / plasmaCellMaxSpeedX (4 / 3) (4 / 3) 1 1 (Function.uncurry (U ij.1 ij.2)) +
      Δy ij.2 / plasmaCellMaxSpeedY (4 / 3) (4 / 3) 1 1 (Function.uncurry (U ij.1 ij.2)) :=
    Finset.le_inf' Finset.univ_nonempty _ fun ⟨i, j⟩ _ ↦ by
      fin_cases i; fin_cases j
      rw [show plasmaCellMaxSpeedX (4 / 3) (4 / 3) 1 1 (Function.uncurry (U 0 0)) = 1 from
          Finset.sup'_eq_of_forall Finset.univ_nonempty _ fun _ _ ↦ by
            dsimp only [U, Function.uncurry]; exact hsx,
        show plasmaCellMaxSpeedY (4 / 3) (4 / 3) 1 1 (Function.uncurry (U 0 0)) = 1 from
          Finset.sup'_eq_of_forall Finset.univ_nonempty _ fun _ _ ↦ by
            dsimp only [U, Function.uncurry]; exact hsy]
      dsimp only [Δx, Δy]; norm_num
  rw [cflTimeStep2DLiteral_def]; dsimp only [Δx, U]; rw [hsx]
  linarith [mul_le_mul_of_nonneg_left hinf (by norm_num : (0 : ℝ) ≤ 0.15)]
/-- Repaired 2D CFL time step. -/
noncomputable def cflTimeStep2DRepaired {Nx Ny : ℕ} [NeZero Nx] [NeZero Ny] (k : ℕ)
    (γi γe χ κ CFL : ℝ) (Δx : Fin Nx → ℝ) (Δy : Fin Ny → ℝ)
    (U : Fin Nx → Fin Ny → Fin (k + 1) → Fin (k + 1) → Fin 18 → ℝ) : ℝ :=
  CFL * Finset.univ.inf' Finset.univ_nonempty fun ij : Fin Nx × Fin Ny ↦
    (plasmaCellMaxSpeedX γi γe χ κ (Function.uncurry (U ij.1 ij.2)) / Δx ij.1 +
      plasmaCellMaxSpeedY γi γe χ κ (Function.uncurry (U ij.1 ij.2)) / Δy ij.2)⁻¹
lemma cflTimeStep2DRepaired_def {Nx Ny : ℕ} [NeZero Nx] [NeZero Ny] (k : ℕ)
    (γi γe χ κ CFL : ℝ) (Δx : Fin Nx → ℝ) (Δy : Fin Ny → ℝ)
    (U : Fin Nx → Fin Ny → Fin (k + 1) → Fin (k + 1) → Fin 18 → ℝ) :
    cflTimeStep2DRepaired k γi γe χ κ CFL Δx Δy U = CFL * Finset.univ.inf' Finset.univ_nonempty
      fun ij : Fin Nx × Fin Ny ↦ (plasmaCellMaxSpeedX γi γe χ κ (Function.uncurry (U ij.1 ij.2)) /
        Δx ij.1 + plasmaCellMaxSpeedY γi γe χ κ (Function.uncurry (U ij.1 ij.2)) / Δy ij.2)⁻¹ :=
  rfl
private lemma cfl2D_cell_sum_pos {Nx Ny : ℕ} (k : ℕ) (γi γe χ κ : ℝ) (Δx : Fin Nx → ℝ)
    (Δy : Fin Ny → ℝ) (U : Fin Nx → Fin Ny → Fin (k + 1) → Fin (k + 1) → Fin 18 → ℝ)
    (hΔx : ∀ i, 0 < Δx i) (hΔy : ∀ j, 0 < Δy j) (ij : Fin Nx × Fin Ny) :
    0 < plasmaCellMaxSpeedX γi γe χ κ (Function.uncurry (U ij.1 ij.2)) / Δx ij.1 +
      plasmaCellMaxSpeedY γi γe χ κ (Function.uncurry (U ij.1 ij.2)) / Δy ij.2 :=
  add_pos (div_pos (zero_lt_one.trans_le (one_le_plasmaCellMaxSpeedX _ _ _ _ _)) (hΔx ij.1))
    (div_pos (zero_lt_one.trans_le (one_le_plasmaCellMaxSpeedY _ _ _ _ _)) (hΔy ij.2))
private lemma cflTimeStep2DRepaired_nonneg {Nx Ny : ℕ} [NeZero Nx] [NeZero Ny] (k : ℕ)
    (γi γe χ κ CFL : ℝ) (Δx : Fin Nx → ℝ) (Δy : Fin Ny → ℝ)
    (U : Fin Nx → Fin Ny → Fin (k + 1) → Fin (k + 1) → Fin 18 → ℝ)
    (hCFL : 0 ≤ CFL) (hΔx : ∀ i, 0 < Δx i) (hΔy : ∀ j, 0 < Δy j) :
    0 ≤ cflTimeStep2DRepaired k γi γe χ κ CFL Δx Δy U :=
  mul_nonneg hCFL (Finset.le_inf' Finset.univ_nonempty _ fun ij _ ↦
    inv_nonneg.mpr (cfl2D_cell_sum_pos k γi γe χ κ Δx Δy U hΔx hΔy ij).le)
/-- Positivity of `cflTimeStep2DRepaired` for positive `CFL` and positive mesh sizes. -/
theorem cflTimeStep2DRepaired_pos {Nx Ny : ℕ} [NeZero Nx] [NeZero Ny] (k : ℕ)
    (γi γe χ κ CFL : ℝ) (Δx : Fin Nx → ℝ) (Δy : Fin Ny → ℝ)
    (U : Fin Nx → Fin Ny → Fin (k + 1) → Fin (k + 1) → Fin 18 → ℝ)
    (hCFL : 0 < CFL) (hΔx : ∀ i, 0 < Δx i) (hΔy : ∀ j, 0 < Δy j) :
    0 < cflTimeStep2DRepaired k γi γe χ κ CFL Δx Δy U :=
  mul_pos hCFL ((Finset.lt_inf'_iff Finset.univ_nonempty).2 fun ij _ ↦
    inv_pos.mpr (cfl2D_cell_sum_pos k γi γe χ κ Δx Δy U hΔx hΔy ij))
private lemma cfl2D_repaired_sum_bound {Nx Ny : ℕ} [NeZero Nx] [NeZero Ny] (k : ℕ)
    (γi γe χ κ CFL : ℝ) (Δx : Fin Nx → ℝ) (Δy : Fin Ny → ℝ)
    (U : Fin Nx → Fin Ny → Fin (k + 1) → Fin (k + 1) → Fin 18 → ℝ)
    (hCFL : 0 ≤ CFL) (hΔx : ∀ i, 0 < Δx i) (hΔy : ∀ j, 0 < Δy j)
    (i : Fin Nx) (j : Fin Ny) (p q : Fin (k + 1)) :
    cflTimeStep2DRepaired k γi γe χ κ CFL Δx Δy U *
      (plasmaMaxWaveSpeedX γi γe χ κ (U i j p q) / Δx i +
        plasmaMaxWaveSpeedY γi γe χ κ (U i j p q) / Δy j) ≤ CFL := by
  set Λx := plasmaCellMaxSpeedX γi γe χ κ (Function.uncurry (U i j))
  set Λy := plasmaCellMaxSpeedY γi γe χ κ (Function.uncurry (U i j))
  have hsum := cfl2D_cell_sum_pos k γi γe χ κ Δx Δy U hΔx hΔy (i, j)
  have hinf := mul_le_mul_of_nonneg_left (Finset.inf'_le (fun ij : Fin Nx × Fin Ny ↦
    (plasmaCellMaxSpeedX γi γe χ κ (Function.uncurry (U ij.1 ij.2)) / Δx ij.1 +
      plasmaCellMaxSpeedY γi γe χ κ (Function.uncurry (U ij.1 ij.2)) / Δy ij.2)⁻¹)
    (Finset.mem_univ (i, j))) hCFL
  calc _ ≤ cflTimeStep2DRepaired k γi γe χ κ CFL Δx Δy U * (Λx / Δx i + Λy / Δy j) :=
        mul_le_mul_of_nonneg_left (add_le_add (div_le_div_of_nonneg_right (Finset.le_sup'
          (fun pq : Fin (k + 1) × Fin (k + 1) ↦ plasmaMaxWaveSpeedX γi γe χ κ (U i j pq.1 pq.2))
          (Finset.mem_univ (p, q))) (hΔx i).le) (div_le_div_of_nonneg_right (Finset.le_sup'
          (fun pq : Fin (k + 1) × Fin (k + 1) ↦ plasmaMaxWaveSpeedY γi γe χ κ (U i j pq.1 pq.2))
          (Finset.mem_univ (p, q))) (hΔy j).le))
          (cflTimeStep2DRepaired_nonneg k γi γe χ κ CFL Δx Δy U hCFL hΔx hΔy)
    _ ≤ (CFL * (Λx / Δx i + Λy / Δy j)⁻¹) * (Λx / Δx i + Λy / Δy j) :=
        mul_le_mul_of_nonneg_right hinf hsum.le
    _ = CFL := by rw [mul_assoc, inv_mul_cancel₀ hsum.ne', mul_one]
/-- Repaired 2D CFL time step satisfies the `x`-directional CFL bound at every cell and node. -/
theorem cflTimeStep2DRepaired_cflX {Nx Ny : ℕ} [NeZero Nx] [NeZero Ny] (k : ℕ)
    (γi γe χ κ CFL : ℝ) (Δx : Fin Nx → ℝ) (Δy : Fin Ny → ℝ)
    (U : Fin Nx → Fin Ny → Fin (k + 1) → Fin (k + 1) → Fin 18 → ℝ)
    (hCFL : 0 ≤ CFL) (hΔx : ∀ i, 0 < Δx i) (hΔy : ∀ j, 0 < Δy j)
    (i : Fin Nx) (j : Fin Ny) (p q : Fin (k + 1)) :
    cflTimeStep2DRepaired k γi γe χ κ CFL Δx Δy U *
      plasmaMaxWaveSpeedX γi γe χ κ (U i j p q) / Δx i ≤ CFL := by
  rw [mul_div_assoc]; exact (le_add_of_nonneg_right (mul_nonneg
    (cflTimeStep2DRepaired_nonneg k γi γe χ κ CFL Δx Δy U hCFL hΔx hΔy)
    (div_nonneg (zero_le_one.trans (one_le_plasmaMaxWaveSpeedY _ _ _ _ _)) (hΔy j).le))).trans
      (by simpa [mul_add] using (cfl2D_repaired_sum_bound k γi γe χ κ CFL Δx Δy U hCFL hΔx hΔy
        i j p q))
/-- Repaired 2D CFL time step satisfies the `y`-directional CFL bound at every cell and node. -/
theorem cflTimeStep2DRepaired_cflY {Nx Ny : ℕ} [NeZero Nx] [NeZero Ny] (k : ℕ)
    (γi γe χ κ CFL : ℝ) (Δx : Fin Nx → ℝ) (Δy : Fin Ny → ℝ)
    (U : Fin Nx → Fin Ny → Fin (k + 1) → Fin (k + 1) → Fin 18 → ℝ)
    (hCFL : 0 ≤ CFL) (hΔx : ∀ i, 0 < Δx i) (hΔy : ∀ j, 0 < Δy j)
    (i : Fin Nx) (j : Fin Ny) (p q : Fin (k + 1)) :
    cflTimeStep2DRepaired k γi γe χ κ CFL Δx Δy U *
      plasmaMaxWaveSpeedY γi γe χ κ (U i j p q) / Δy j ≤ CFL := by
  rw [mul_div_assoc]; exact (le_add_of_nonneg_left (mul_nonneg
    (cflTimeStep2DRepaired_nonneg k γi γe χ κ CFL Δx Δy U hCFL hΔx hΔy)
    (div_nonneg (zero_le_one.trans (one_le_plasmaMaxWaveSpeedX _ _ _ _ _)) (hΔx i).le))).trans
      (by simpa [mul_add] using (cfl2D_repaired_sum_bound k γi γe χ κ CFL Δx Δy U hCFL hΔx hΔy
        i j p q))
/-- Exact closed form of `cflTimeStep2DRepaired` on admissible states. -/
theorem cflTimeStep2DRepaired_eq_of_admissible {Nx Ny : ℕ} [NeZero Nx] [NeZero Ny] (k : ℕ)
    {γi γe χ κ : ℝ} (hγi : γi ∈ Set.Ioc 1 2) (hγe : γe ∈ Set.Ioc 1 2) (hχ : 0 < χ) (hκ : 0 < κ)
    (CFL : ℝ) (Δx : Fin Nx → ℝ) (Δy : Fin Ny → ℝ)
    (U : Fin Nx → Fin Ny → Fin (k + 1) → Fin (k + 1) → Fin 18 → ℝ)
    (hU : ∀ i j p q, U i j p q ∈ admissiblePlasmaConsSet γi γe) :
    cflTimeStep2DRepaired k γi γe χ κ CFL Δx Δy U = CFL * Finset.univ.inf' Finset.univ_nonempty
      fun ij : Fin Nx × Fin Ny ↦ (max 1 (max χ κ) / Δx ij.1 + max 1 (max χ κ) / Δy ij.2)⁻¹ := by
  rw [cflTimeStep2DRepaired_def]; congr 2; ext ij
  rw [show plasmaCellMaxSpeedX γi γe χ κ (Function.uncurry (U ij.1 ij.2)) = max 1 (max χ κ) from
      Finset.sup'_eq_of_forall Finset.univ_nonempty _ fun pq _ ↦
        plasmaMaxWaveSpeedX_eq_of_admissible hγi hγe hχ hκ (hU ij.1 ij.2 pq.1 pq.2),
    show plasmaCellMaxSpeedY γi γe χ κ (Function.uncurry (U ij.1 ij.2)) = max 1 (max χ κ) from
      Finset.sup'_eq_of_forall Finset.univ_nonempty _ fun pq _ ↦
        plasmaMaxWaveSpeedY_eq_of_admissible hγi hγe hχ hκ (hU ij.1 ij.2 pq.1 pq.2)]
/-- Total squared plasma frequency `\omega_p^2 = r_i^2 \rho_i + r_e^2 \rho_e`. -/
def resistivePlasmaFrequencySq (ri re : ℝ) (Wi We : Fin 5 → ℝ) : ℝ :=
  ri ^ 2 * Wi 0 + re ^ 2 * We 0
lemma resistivePlasmaFrequencySq_def :
    resistivePlasmaFrequencySq = fun ri re Wi We ↦ ri ^ 2 * Wi 0 + re ^ 2 * We 0 := rfl
@[simp, grind =] lemma resistivePlasmaFrequencySq_apply (ri re : ℝ) (Wi We : Fin 5 → ℝ) :
    resistivePlasmaFrequencySq ri re Wi We = ri ^ 2 * Wi 0 + re ^ 2 * We 0 := rfl
/-- Strict positivity `0 < \omega_p^2` for nonzero charge-to-mass ratios on admissible states. -/
theorem resistivePlasmaFrequencySq_pos {ri re : ℝ} (hri : ri ≠ 0) (hre : re ≠ 0)
    {Wi We : Fin 5 → ℝ} (hWi : AdmissibleFluidPrim Wi) (hWe : AdmissibleFluidPrim We) :
    0 < resistivePlasmaFrequencySq ri re Wi We :=
  add_pos (mul_pos (sq_pos_of_ne_zero hri) hWi.rho_pos) (mul_pos (sq_pos_of_ne_zero hre)
    hWe.rho_pos)
/-- Resistive velocity-average vector `\bm{\Phi}` (`main.tex` line 1271). -/
noncomputable def resistivePhi (ri re : ℝ) (Wi We : Fin 5 → ℝ) : Fin 3 → ℝ :=
  let wp2 := resistivePlasmaFrequencySq ri re Wi We; let j := currentDensity ri re Wi We
  ![j 0 / wp2, j 1 / wp2, j 2 / wp2]
lemma resistivePhi_def : resistivePhi = fun ri re Wi We ↦
    let wp2 := resistivePlasmaFrequencySq ri re Wi We; let j := currentDensity ri re Wi We
    ![j 0 / wp2, j 1 / wp2, j 2 / wp2] := rfl
@[simp, grind =] lemma resistivePhi_apply (ri re : ℝ) (Wi We : Fin 5 → ℝ) (k : Fin 3) :
    resistivePhi ri re Wi We k =
      currentDensity ri re Wi We k / resistivePlasmaFrequencySq ri re Wi We := by
  fin_cases k <;> rfl
/-- Resistive Lorentz-weighted factor `\Lambda`. -/
noncomputable def resistiveLambda (ri re : ℝ) (Wi We : Fin 5 → ℝ) : ℝ :=
  (ri ^ 2 * Wi 0 * lorentzFactor Wi + re ^ 2 * We 0 * lorentzFactor We) /
    resistivePlasmaFrequencySq ri re Wi We
lemma resistiveLambda_def : resistiveLambda = fun ri re Wi We ↦
    (ri ^ 2 * Wi 0 * lorentzFactor Wi + re ^ 2 * We 0 * lorentzFactor We) /
      resistivePlasmaFrequencySq ri re Wi We := rfl
@[simp, grind =] lemma resistiveLambda_apply (ri re : ℝ) (Wi We : Fin 5 → ℝ) :
    resistiveLambda ri re Wi We = (ri ^ 2 * Wi 0 * lorentzFactor Wi +
      re ^ 2 * We 0 * lorentzFactor We) / resistivePlasmaFrequencySq ri re Wi We := rfl
/-- Resistive comoving charge scalar `\rho_0 = \Lambda \rho_c - \mathbf{j} \cdot \bm{\Phi}`. -/
noncomputable def resistiveRho0 (ri re : ℝ) (Wi We : Fin 5 → ℝ) : ℝ :=
  resistiveLambda ri re Wi We * chargeDensity ri re Wi We -
    currentDensity ri re Wi We ⬝ᵥ resistivePhi ri re Wi We
lemma resistiveRho0_def : resistiveRho0 = fun ri re Wi We ↦
    resistiveLambda ri re Wi We * chargeDensity ri re Wi We -
      currentDensity ri re Wi We ⬝ᵥ resistivePhi ri re Wi We := rfl
@[simp, grind =] lemma resistiveRho0_apply (ri re : ℝ) (Wi We : Fin 5 → ℝ) :
    resistiveRho0 ri re Wi We = resistiveLambda ri re Wi We * chargeDensity ri re Wi We -
      currentDensity ri re Wi We ⬝ᵥ resistivePhi ri re Wi We := rfl
/-- Ion resistive momentum source vector `\mathbf{R}_i`. -/
noncomputable def resistiveForceI (η ri re : ℝ) (Wi We : Fin 5 → ℝ) : Fin 3 → ℝ :=
  let c := -η * (resistivePlasmaFrequencySq ri re Wi We / (ri - re))
  let j := currentDensity ri re Wi We
  let ρ0 := resistiveRho0 ri re Wi We; let φ := resistivePhi ri re Wi We
  ![c * (j 0 - ρ0 * φ 0), c * (j 1 - ρ0 * φ 1), c * (j 2 - ρ0 * φ 2)]
lemma resistiveForceI_def : resistiveForceI = fun η ri re Wi We ↦
    let c := -η * (resistivePlasmaFrequencySq ri re Wi We / (ri - re))
    let j := currentDensity ri re Wi We; let ρ0 := resistiveRho0 ri re Wi We
    let φ := resistivePhi ri re Wi We
    ![c * (j 0 - ρ0 * φ 0), c * (j 1 - ρ0 * φ 1), c * (j 2 - ρ0 * φ 2)] := rfl
@[simp, grind =] lemma resistiveForceI_apply (η ri re : ℝ) (Wi We : Fin 5 → ℝ) (k : Fin 3) :
    resistiveForceI η ri re Wi We k = (-η * (resistivePlasmaFrequencySq ri re Wi We / (ri - re))) *
      (currentDensity ri re Wi We k - resistiveRho0 ri re Wi We * resistivePhi ri re Wi We k) := by
  fin_cases k <;> rfl
/-- Ion resistive energy source scalar `R_i^0`. -/
noncomputable def resistivePowerI (η ri re : ℝ) (Wi We : Fin 5 → ℝ) : ℝ :=
  -η * (resistivePlasmaFrequencySq ri re Wi We / (ri - re)) *
    (chargeDensity ri re Wi We - resistiveRho0 ri re Wi We * resistiveLambda ri re Wi We)
lemma resistivePowerI_def : resistivePowerI = fun η ri re Wi We ↦
    -η * (resistivePlasmaFrequencySq ri re Wi We / (ri - re)) *
      (chargeDensity ri re Wi We - resistiveRho0 ri re Wi We * resistiveLambda ri re Wi We) := rfl
@[simp, grind =] lemma resistivePowerI_apply (η ri re : ℝ) (Wi We : Fin 5 → ℝ) :
    resistivePowerI η ri re Wi We = -η * (resistivePlasmaFrequencySq ri re Wi We / (ri - re)) *
      (chargeDensity ri re Wi We - resistiveRho0 ri re Wi We * resistiveLambda ri re Wi We) := rfl
/-- Complete 18-component resistive plasma source `\mathcal{S}(\mathbf{U}) +
(\mathbf{R}_i^{5}, -\mathbf{R}_i^{5}, \mathbf{0}_8)`. -/
noncomputable def resistivePlasmaSource (γi γe ri re χ η : ℝ) (U : Fin 18 → ℝ) : Fin 18 → ℝ :=
  let Wi := fluidPrimOfCons γi (fluidIonBlock U)
  let We := fluidPrimOfCons γe (fluidElectronBlock U)
  let Ri := resistiveForceI η ri re Wi We
  let Rvec : Fin 5 → ℝ := ![0, Ri 0, Ri 1, Ri 2, resistivePowerI η ri re Wi We]
  plasmaSource γi γe ri re χ U + fin18OfBlocks Rvec (-Rvec) 0
lemma resistivePlasmaSource_def (γi γe ri re χ η : ℝ) (U : Fin 18 → ℝ) :
    resistivePlasmaSource γi γe ri re χ η U =
      let Wi := fluidPrimOfCons γi (fluidIonBlock U)
      let We := fluidPrimOfCons γe (fluidElectronBlock U); let Ri := resistiveForceI η ri re Wi We
      let Rvec : Fin 5 → ℝ := ![0, Ri 0, Ri 1, Ri 2, resistivePowerI η ri re Wi We]
      plasmaSource γi γe ri re χ U + fin18OfBlocks Rvec (-Rvec) 0 := rfl
@[simp, grind =] lemma maxwellBlock_resistivePlasmaSource (γi γe ri re χ η : ℝ) (U : Fin 18 → ℝ) :
    maxwellBlock (resistivePlasmaSource γi γe ri re χ η U) =
      maxwellBlock (plasmaSource γi γe ri re χ U) := by
  rw [resistivePlasmaSource_def]; ext k
  simp [maxwellBlock_apply, fin18OfBlocks_apply, show ¬ (k.1 + 10 < 5) by omega,
    show ¬ (k.1 + 10 < 10) by omega]
/-- Exact ion+electron total momentum and energy conservation under the antisymmetric resistive
coupling `(\mathbf{R}_e, R_e^0) = (-\mathbf{R}_i, -R_i^0)`. -/
theorem resistivePlasmaSource_momentum_energy_conservation (γi γe ri re χ η : ℝ)
    (U : Fin 18 → ℝ) :
    (fluidIonBlock (resistivePlasmaSource γi γe ri re χ η U) -
        fluidIonBlock (plasmaSource γi γe ri re χ U)) +
      (fluidElectronBlock (resistivePlasmaSource γi γe ri re χ η U) -
        fluidElectronBlock (plasmaSource γi γe ri re χ U)) = 0 ∧
      fluidIonBlock (resistivePlasmaSource γi γe ri re χ η U) +
        fluidElectronBlock (resistivePlasmaSource γi γe ri re χ η U) =
      fluidIonBlock (plasmaSource γi γe ri re χ U) +
        fluidElectronBlock (plasmaSource γi γe ri re χ U) ∧
      maxwellBlock (resistivePlasmaSource γi γe ri re χ η U) =
        maxwellBlock (plasmaSource γi γe ri re χ U) := by
  rw [resistivePlasmaSource_def]
  set Wi := fluidPrimOfCons γi (fluidIonBlock U)
  set We := fluidPrimOfCons γe (fluidElectronBlock U)
  set Ri := resistiveForceI η ri re Wi We
  set Rvec : Fin 5 → ℝ := ![0, Ri 0, Ri 1, Ri 2, resistivePowerI η ri re Wi We]
  have hi : fluidIonBlock (plasmaSource γi γe ri re χ U + fin18OfBlocks Rvec (-Rvec) 0) =
      fluidIonBlock (plasmaSource γi γe ri re χ U) + Rvec := by
    ext k; simp [fluidIonBlock_apply, fin18OfBlocks_apply, k.2]
  have he : fluidElectronBlock (plasmaSource γi γe ri re χ U + fin18OfBlocks Rvec (-Rvec) 0) =
      fluidElectronBlock (plasmaSource γi γe ri re χ U) - Rvec := by
    ext k; simp only [fluidElectronBlock_apply, Pi.add_apply, Pi.sub_apply, fin18OfBlocks_apply,
      show ¬ (k.1 + 5 < 5) by omega, show k.1 + 5 < 10 by omega, ↓reduceDIte, Pi.neg_apply,
      sub_eq_add_neg]; congr 2
  rw [hi, he, show maxwellBlock (plasmaSource γi γe ri re χ U + fin18OfBlocks Rvec (-Rvec) 0) =
    maxwellBlock (plasmaSource γi γe ri re χ U) by
      rw [← resistivePlasmaSource_def, maxwellBlock_resistivePlasmaSource]]
  exact ⟨by abel, by abel, rfl⟩
end CFLAndResistive

/-! ### Section 5.1–5.2: Benchmark Test Cases -/
section BenchmarkTests

private lemma fin5_ext {f g : Fin 5 → ℝ} (h0 : f 0 = g 0) (h1 : f 1 = g 1)
    (h2 : f 2 = g 2) (h3 : f 3 = g 3) (h4 : f 4 = g 4) : f = g := by
  ext i; fin_cases i <;> assumption
private lemma fin8_ext {f g : Fin 8 → ℝ} (h0 : f 0 = g 0) (h1 : f 1 = g 1) (h2 : f 2 = g 2)
    (h3 : f 3 = g 3) (h4 : f 4 = g 4) (h5 : f 5 = g 5) (h6 : f 6 = g 6) (h7 : f 7 = g 7) :
    f = g := by ext i; fin_cases i <;> assumption
private lemma fin18OfBlocks_mem_admissiblePlasmaConsSet {γi γe : ℝ}
    {Wi We : Fin 5 → ℝ} {Um : Fin 8 → ℝ}
    (hWi : AdmissibleFluidPrim Wi) (hWe : AdmissibleFluidPrim We) :
    fin18OfBlocks (fluidConsOfPrim γi Wi) (fluidConsOfPrim γe We) Um ∈
      admissiblePlasmaConsSet γi γe := by
  rw [mem_admissiblePlasmaConsSet, fluidIonBlock_fin18OfBlocks, fluidElectronBlock_fin18OfBlocks,
    mem_admissibleFluidConsSet, mem_admissibleFluidConsSet]
  exact ⟨⟨Wi, hWi, rfl⟩, ⟨We, hWe, rfl⟩⟩
private lemma plasmaFluxX_fin18OfBlocks_cons {γi γe : ℝ} (hγi : γi ∈ Set.Ioc 1 2)
    (hγe : γe ∈ Set.Ioc 1 2) (χ κ : ℝ) {Wi We : Fin 5 → ℝ} {Um : Fin 8 → ℝ}
    (hWi : AdmissibleFluidPrim Wi) (hWe : AdmissibleFluidPrim We) :
    plasmaFluxX γi γe χ κ (fin18OfBlocks (fluidConsOfPrim γi Wi) (fluidConsOfPrim γe We) Um) =
      fin18OfBlocks (fluidFluxPrimX γi Wi) (fluidFluxPrimX γe We) (maxwellFluxX χ κ Um) := by
  rw [plasmaFluxX_def]; dsimp only
  rw [fluidIonBlock_fin18OfBlocks, fluidElectronBlock_fin18OfBlocks, maxwellBlock_fin18OfBlocks,
    fluidFluxX_fluidConsOfPrim hγi hWi, fluidFluxX_fluidConsOfPrim hγe hWe]
private lemma plasmaSource_fin18OfBlocks_cons {γi γe : ℝ} (hγi : γi ∈ Set.Ioc 1 2)
    (hγe : γe ∈ Set.Ioc 1 2) (ri re χ : ℝ) {Wi We : Fin 5 → ℝ} {Um : Fin 8 → ℝ}
    (hWi : AdmissibleFluidPrim Wi) (hWe : AdmissibleFluidPrim We) :
    plasmaSource γi γe ri re χ (fin18OfBlocks (fluidConsOfPrim γi Wi) (fluidConsOfPrim γe We) Um) =
      fin18OfBlocks (fluidSourcePrim ri Wi Um) (fluidSourcePrim re We Um)
        (maxwellSourcePrim ri re χ Wi We) := by
  rw [plasmaSource_def]; dsimp only; rw [fluidIonBlock_fin18OfBlocks,
    fluidElectronBlock_fin18OfBlocks, maxwellBlock_fin18OfBlocks, fluidSource_fluidConsOfPrim ri Um
    hγi hWi, fluidSource_fluidConsOfPrim re Um hγe hWe, maxwellSource_fluidConsOfPrim ri re χ hγi
    hγe hWi hWe]
private lemma hasDerivAt_fin5 {f0 f1 f2 f3 f4 : ℝ → ℝ} {d0 d1 d2 d3 d4 s : ℝ}
    (h0 : HasDerivAt f0 d0 s) (h1 : HasDerivAt f1 d1 s) (h2 : HasDerivAt f2 d2 s)
    (h3 : HasDerivAt f3 d3 s) (h4 : HasDerivAt f4 d4 s) :
    HasDerivAt (fun τ ↦ ![f0 τ, f1 τ, f2 τ, f3 τ, f4 τ]) ![d0, d1, d2, d3, d4] s := by
  rw [hasDerivAt_pi]; intro k; fin_cases k <;> assumption
private lemma hasDerivAt_fin8 {f0 f1 f2 f3 f4 f5 f6 f7 : ℝ → ℝ} {d0 d1 d2 d3 d4 d5 d6 d7 s : ℝ}
    (h0 : HasDerivAt f0 d0 s) (h1 : HasDerivAt f1 d1 s) (h2 : HasDerivAt f2 d2 s)
    (h3 : HasDerivAt f3 d3 s) (h4 : HasDerivAt f4 d4 s) (h5 : HasDerivAt f5 d5 s)
    (h6 : HasDerivAt f6 d6 s) (h7 : HasDerivAt f7 d7 s) :
    HasDerivAt (fun τ ↦ ![f0 τ, f1 τ, f2 τ, f3 τ, f4 τ, f5 τ, f6 τ, f7 τ])
      ![d0, d1, d2, d3, d4, d5, d6, d7] s := by
  rw [hasDerivAt_pi]; intro k; fin_cases k <;> assumption
private lemma hasDerivAt_fin18OfBlocks {fi fe : ℝ → Fin 5 → ℝ} {fm : ℝ → Fin 8 → ℝ}
    {di de : Fin 5 → ℝ} {dm : Fin 8 → ℝ} {s : ℝ}
    (hi : HasDerivAt fi di s) (he : HasDerivAt fe de s) (hm : HasDerivAt fm dm s) :
    HasDerivAt (fun τ ↦ fin18OfBlocks (fi τ) (fe τ) (fm τ)) (fin18OfBlocks di de dm) s := by
  rw [hasDerivAt_pi]; intro k; by_cases h1 : k.1 < 5
  · simpa [fin18OfBlocks_apply, h1] using (hasDerivAt_pi.mp hi) ⟨k.1, h1⟩
  · by_cases h2 : k.1 < 10
    · simpa [fin18OfBlocks_apply, h1, h2] using (hasDerivAt_pi.mp he) ⟨k.1 - 5, by omega⟩
    · simpa [fin18OfBlocks_apply, h1, h2] using (hasDerivAt_pi.mp hm) ⟨k.1 - 10, by omega⟩
private lemma hasDerivAt_sin_sub {k ω x₀ : ℝ} :
    HasDerivAt (fun τ ↦ Real.sin (k - ω * τ)) (-ω * Real.cos (k - ω * x₀)) x₀ := by
  have h : HasDerivAt (fun τ ↦ k - ω * τ) (-ω) x₀ := by
    simpa using (hasDerivAt_const x₀ k).fun_sub ((hasDerivAt_id x₀).const_mul ω)
  simpa [mul_comm] using h.sin
private lemma hasDerivAt_cos_sub {k ω x₀ : ℝ} :
    HasDerivAt (fun τ ↦ Real.cos (k - ω * τ)) (ω * Real.sin (k - ω * x₀)) x₀ := by
  have h : HasDerivAt (fun τ ↦ k - ω * τ) (-ω) x₀ := by
    simpa using (hasDerivAt_const x₀ k).fun_sub ((hasDerivAt_id x₀).const_mul ω)
  simpa [mul_comm, neg_mul] using h.cos
private lemma hasDerivAt_sin_sub_const {k c x₀ : ℝ} :
    HasDerivAt (fun ξ ↦ Real.sin (k * ξ - c)) (k * Real.cos (k * x₀ - c)) x₀ := by
  simpa [mul_comm] using (by simpa using ((hasDerivAt_id x₀).const_mul k).sub_const c :
    HasDerivAt (fun ξ ↦ k * ξ - c) k x₀).sin
private lemma hasDerivAt_cos_sub_const {k c x₀ : ℝ} :
    HasDerivAt (fun ξ ↦ Real.cos (k * ξ - c)) (-k * Real.sin (k * x₀ - c)) x₀ := by
  simpa [mul_comm, neg_mul] using (by simpa using ((hasDerivAt_id x₀).const_mul k).sub_const c :
    HasDerivAt (fun ξ ↦ k * ξ - c) k x₀).cos
/-! #### 5.1.1 Order of accuracy test (`test:1d_smooth`, lines 1286–1302) -/
/-- Exact primitive fluid profile `W_i = W_e` for `test:1d_smooth`. -/
noncomputable def smoothForcedPrim (x t : ℝ) : Fin 5 → ℝ :=
  ![2 + Real.sin (2 * Real.pi * (x - 0.5 * t)), 0.5, 0, 0, 1]
lemma smoothForcedPrim_def : smoothForcedPrim = fun x t ↦
    ![2 + Real.sin (2 * Real.pi * (x - 0.5 * t)), 0.5, 0, 0, 1] := rfl
@[simp, grind =] lemma smoothForcedPrim_zero (x t : ℝ) :
    smoothForcedPrim x t 0 = 2 + Real.sin (2 * Real.pi * (x - 0.5 * t)) := rfl
@[simp, grind =] lemma smoothForcedPrim_one (x t : ℝ) : smoothForcedPrim x t 1 = 0.5 := rfl
@[simp, grind =] lemma smoothForcedPrim_two (x t : ℝ) : smoothForcedPrim x t 2 = 0 := rfl
@[simp, grind =] lemma smoothForcedPrim_three (x t : ℝ) : smoothForcedPrim x t 3 = 0 := rfl
@[simp, grind =] lemma smoothForcedPrim_four (x t : ℝ) : smoothForcedPrim x t 4 = 1 := rfl
/-- Extra forcing source vector `\bm{\mathcal{R}}(x, t)` for `test:1d_smooth`. -/
noncomputable def smoothForcedExtraSource (χ x t : ℝ) : Fin 18 → ℝ :=
  let s := 2 + Real.sin (2 * Real.pi * (x - 0.5 * t))
  let c := Real.cos (2 * Real.pi * (x - 0.5 * t))
  fin18OfBlocks 0 0 ![0, 0, 0, -(1 / Real.sqrt 3) * s, 0, -3 * Real.pi * c,
    2 * χ / Real.sqrt 3 * s, 0]
lemma smoothForcedExtraSource_def (χ x t : ℝ) : smoothForcedExtraSource χ x t =
    let s := 2 + Real.sin (2 * Real.pi * (x - 0.5 * t))
    let c := Real.cos (2 * Real.pi * (x - 0.5 * t))
    fin18OfBlocks 0 0 ![0, 0, 0, -(1 / Real.sqrt 3) * s, 0, -3 * Real.pi * c,
      2 * χ / Real.sqrt 3 * s, 0] := rfl
@[simp, grind =] lemma maxwellBlock_smoothForcedExtraSource (χ x t : ℝ) :
    maxwellBlock (smoothForcedExtraSource χ x t) =
      ![0, 0, 0, -(1 / Real.sqrt 3) * (2 + Real.sin (2 * Real.pi * (x - 0.5 * t))), 0,
        -3 * Real.pi * Real.cos (2 * Real.pi * (x - 0.5 * t)),
        2 * χ / Real.sqrt 3 * (2 + Real.sin (2 * Real.pi * (x - 0.5 * t))), 0] := by
  rw [smoothForcedExtraSource_def, maxwellBlock_fin18OfBlocks]
/-- Exact 18-component conservative manufactured solution for `test:1d_smooth` (`\gamma = 5/3`). -/
noncomputable def smoothForcedState (x t : ℝ) : Fin 18 → ℝ :=
  let s := Real.sin (2 * Real.pi * (x - 0.5 * t))
  fin18OfBlocks (fluidConsOfPrim (5 / 3) (smoothForcedPrim x t))
    (fluidConsOfPrim (5 / 3) (smoothForcedPrim x t)) ![0, 2 * s, 0, 0, 0, -s, 0, 0]
lemma smoothForcedState_def (x t : ℝ) : smoothForcedState x t =
    let s := Real.sin (2 * Real.pi * (x - 0.5 * t))
    fin18OfBlocks (fluidConsOfPrim (5 / 3) (smoothForcedPrim x t))
      (fluidConsOfPrim (5 / 3) (smoothForcedPrim x t)) ![0, 2 * s, 0, 0, 0, -s, 0, 0] := rfl
@[simp, grind =] lemma fluidIonBlock_smoothForcedState (x t : ℝ) :
    fluidIonBlock (smoothForcedState x t) = fluidConsOfPrim (5 / 3) (smoothForcedPrim x t) := by
  rw [smoothForcedState_def, fluidIonBlock_fin18OfBlocks]
private lemma admissibleFluidPrim_smoothForcedPrim (x t : ℝ) :
    AdmissibleFluidPrim (smoothForcedPrim x t) := by
  rw [admissibleFluidPrim_iff, fluidVelSq_apply, smoothForcedPrim_zero, smoothForcedPrim_one,
    smoothForcedPrim_two, smoothForcedPrim_three, smoothForcedPrim_four]
  exact ⟨by linarith [Real.neg_one_le_sin (2 * Real.pi * (x - 0.5 * t))], by norm_num, by norm_num⟩
/-- For all `x, t : ℝ`, `smoothForcedState x t` lies in `admissiblePlasmaConsSet (5/3) (5/3)`. -/
theorem smoothForcedState_mem_admissiblePlasmaConsSet (x t : ℝ) :
    smoothForcedState x t ∈ admissiblePlasmaConsSet (5 / 3) (5 / 3) := by
  rw [smoothForcedState_def]
  exact fin18OfBlocks_mem_admissiblePlasmaConsSet
    (admissibleFluidPrim_smoothForcedPrim x t) (admissibleFluidPrim_smoothForcedPrim x t)
private lemma fluidConsOfPrim_smoothForcedPrim_eq (x t : ℝ) :
    (fluidConsOfPrim (5 / 3) (smoothForcedPrim x t) =
      let s := Real.sin (2 * Real.pi * (x - 0.5 * t))
      ![(2 + s) * (2 / Real.sqrt 3), 3 + (2 / 3) * s, 0, 0, 5 + (4 / 3) * s]) ∧
      lorentzFactor (smoothForcedPrim x t) = 2 / Real.sqrt 3 := by
  have hΓ : lorentzFactor (smoothForcedPrim x t) = 2 / Real.sqrt 3 := by
    rw [lorentzFactor_apply, fluidVelSq_apply, smoothForcedPrim_one, smoothForcedPrim_two,
      smoothForcedPrim_three, show (1 : ℝ) - ((0.5 : ℝ) ^ 2 + 0 ^ 2 + 0 ^ 2) = 3 / 4 by norm_num,
      Real.sqrt_div (by norm_num), show (Real.sqrt 4 : ℝ) = 2 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)], inv_div]
  have hΓ2 : lorentzFactor (smoothForcedPrim x t) ^ 2 = 4 / 3 := by
    rw [hΓ, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hh : (2 + Real.sin (2 * Real.pi * (x - 0.5 * t))) *
      fluidEnthalpy (5 / 3) (smoothForcedPrim x t) =
      9 / 2 + Real.sin (2 * Real.pi * (x - 0.5 * t)) := by
    rw [fluidEnthalpy_apply, fluidAdiabaticRatio_apply, smoothForcedPrim_zero,
      smoothForcedPrim_four]
    have hpos : (2 + Real.sin (2 * Real.pi * (x - 0.5 * t))) ≠ 0 := by
      linarith [Real.neg_one_le_sin (2 * Real.pi * (x - 0.5 * t))]
    field_simp; ring
  refine ⟨fin5_ext (by rw [fluidConsOfPrim_zero, smoothForcedPrim_zero, hΓ]; rfl)
    (by rw [fluidConsOfPrim_one, smoothForcedPrim_zero, smoothForcedPrim_one, hΓ2, hh]; dsimp; ring)
    (by rw [fluidConsOfPrim_two, smoothForcedPrim_two, mul_zero]; rfl)
    (by rw [fluidConsOfPrim_three, smoothForcedPrim_three, mul_zero]; rfl)
    (by rw [fluidConsOfPrim_four, smoothForcedPrim_zero, smoothForcedPrim_four, hΓ2, hh];
        dsimp; ring), hΓ⟩
private lemma hasDerivAt_smoothForced_t (x t : ℝ) :
    HasDerivAt (fun τ ↦ smoothForcedState x τ) (let c := Real.cos (2 * Real.pi * (x - 0.5 * t))
      let df : Fin 5 → ℝ := ![-(Real.pi * c) * (2 / Real.sqrt 3), -(2 / 3) * Real.pi * c, 0, 0,
        -(4 / 3) * Real.pi * c]
      fin18OfBlocks df df ![0, -2 * Real.pi * c, 0, 0, 0, Real.pi * c, 0, 0]) t := by
  have heq : (fun τ ↦ smoothForcedState x τ) = fun τ ↦
      let s := Real.sin (2 * Real.pi * x - Real.pi * τ)
      let f : Fin 5 → ℝ := ![(2 + s) * (2 / Real.sqrt 3), 3 + (2 / 3) * s, 0, 0, 5 + (4 / 3) * s]
      fin18OfBlocks f f ![0, 2 * s, 0, 0, 0, -s, 0, 0] := by
    funext τ; rw [smoothForcedState_def, (fluidConsOfPrim_smoothForcedPrim_eq x τ).1,
      show 2 * Real.pi * (x - 0.5 * τ) = 2 * Real.pi * x - Real.pi * τ by ring]
  have hs : HasDerivAt (fun τ ↦ Real.sin (2 * Real.pi * x - Real.pi * τ))
      (-Real.pi * Real.cos (2 * Real.pi * (x - 0.5 * t))) t := by
    simpa [show 2 * Real.pi * x - Real.pi * t = 2 * Real.pi * (x - 0.5 * t) by ring] using
      (hasDerivAt_sin_sub (k := 2 * Real.pi * x) (ω := Real.pi) (x₀ := t))
  set c := Real.cos (2 * Real.pi * (x - 0.5 * t))
  have hf : HasDerivAt (fun τ ↦ ![(2 + Real.sin (2 * Real.pi * x - Real.pi * τ)) *
      (2 / Real.sqrt 3), 3 + (2 / 3) * Real.sin (2 * Real.pi * x - Real.pi * τ), 0, 0,
      5 + (4 / 3) * Real.sin (2 * Real.pi * x - Real.pi * τ)]) ![-(Real.pi * c) * (2 / Real.sqrt 3),
      -(2 / 3) * Real.pi * c, 0, 0, -(4 / 3) * Real.pi * c] t :=
    hasDerivAt_fin5 ((((hasDerivAt_const t 2).add hs).mul_const _).congr_deriv (by ring))
      (((hasDerivAt_const t 3).add (hs.const_mul (2 / 3))).congr_deriv (by ring))
      (hasDerivAt_const t 0) (hasDerivAt_const t 0)
      (((hasDerivAt_const t 5).add (hs.const_mul (4 / 3))).congr_deriv (by ring))
  rw [heq]; exact hasDerivAt_fin18OfBlocks hf hf (hasDerivAt_fin8 (hasDerivAt_const t 0)
    ((hs.const_mul 2).congr_deriv (by ring)) (hasDerivAt_const t 0) (hasDerivAt_const t 0)
    (hasDerivAt_const t 0) (hs.neg.congr_deriv (by ring))
    (hasDerivAt_const t 0) (hasDerivAt_const t 0))
private lemma hasDerivAt_smoothForced_flux_x (χ κ x t : ℝ) :
    HasDerivAt (fun ξ ↦ plasmaFluxX (5 / 3) (5 / 3) χ κ (smoothForcedState ξ t))
      (let c := Real.cos (2 * Real.pi * (x - 0.5 * t))
      let df : Fin 5 → ℝ := ![2 * Real.pi * c / Real.sqrt 3, (2 / 3) * Real.pi * c, 0, 0,
        (4 / 3) * Real.pi * c]
      fin18OfBlocks df df ![0, 2 * Real.pi * c, 0, 0, 0, -4 * Real.pi * c, 0, 0]) x := by
  have heq : (fun ξ ↦ plasmaFluxX (5 / 3) (5 / 3) χ κ (smoothForcedState ξ t)) = fun ξ ↦
      let s := Real.sin (2 * Real.pi * ξ - Real.pi * t)
      let f : Fin 5 → ℝ := ![(2 + s) / Real.sqrt 3, (3 + (2 / 3) * s) / 2 + 1, 0, 0,
        3 + (2 / 3) * s]
      fin18OfBlocks f f ![0, s, 0, 0, 0, -2 * s, 0, 0] := by
    funext ξ; rw [smoothForcedState_def, plasmaFluxX_fin18OfBlocks_cons (by norm_num) (by norm_num)
      χ κ (admissibleFluidPrim_smoothForcedPrim ξ t) (admissibleFluidPrim_smoothForcedPrim ξ t)]
    have hc := (fluidConsOfPrim_smoothForcedPrim_eq ξ t).1
    rw [show 2 * Real.pi * (ξ - 0.5 * t) = 2 * Real.pi * ξ - Real.pi * t by ring] at hc ⊢
    rw [show fluidFluxPrimX (5 / 3) (smoothForcedPrim ξ t) =
        let s := Real.sin (2 * Real.pi * ξ - Real.pi * t)
        ![(2 + s) / Real.sqrt 3, (3 + (2 / 3) * s) / 2 + 1, 0, 0, 3 + (2 / 3) * s] from by
      ext k; fin_cases k <;> simp [fluidFluxPrimX_zero, fluidFluxPrimX_one, fluidFluxPrimX_two,
        fluidFluxPrimX_three, fluidFluxPrimX_four, smoothForcedPrim_one, smoothForcedPrim_four,
        congrFun hc 0, congrFun hc 1, congrFun hc 2, congrFun hc 3] <;> ring]
    congr 1; ext k; fin_cases k <;> simp
  have hs : HasDerivAt (fun ξ ↦ Real.sin (2 * Real.pi * ξ - Real.pi * t))
      (2 * Real.pi * Real.cos (2 * Real.pi * (x - 0.5 * t))) x := by
    simpa [show 2 * Real.pi * x - Real.pi * t = 2 * Real.pi * (x - 0.5 * t) by ring] using
      (hasDerivAt_sin_sub_const (k := 2 * Real.pi) (c := Real.pi * t) (x₀ := x))
  set c := Real.cos (2 * Real.pi * (x - 0.5 * t))
  have hf : HasDerivAt (fun ξ ↦ ![(2 + Real.sin (2 * Real.pi * ξ - Real.pi * t)) / Real.sqrt 3,
      (3 + (2 / 3) * Real.sin (2 * Real.pi * ξ - Real.pi * t)) / 2 + 1, 0, 0,
      3 + (2 / 3) * Real.sin (2 * Real.pi * ξ - Real.pi * t)])
      ![2 * Real.pi * c / Real.sqrt 3, (2 / 3) * Real.pi * c, 0, 0, (4 / 3) * Real.pi * c] x :=
    hasDerivAt_fin5 ((((hasDerivAt_const x 2).add hs).div_const _).congr_deriv (by ring))
      (((((hasDerivAt_const x 3).add (hs.const_mul (2 / 3))).div_const 2).add_const 1).congr_deriv
        (by ring)) (hasDerivAt_const x 0) (hasDerivAt_const x 0)
      (((hasDerivAt_const x 3).add (hs.const_mul (2 / 3))).congr_deriv (by ring))
  rw [heq]; exact hasDerivAt_fin18OfBlocks hf hf (hasDerivAt_fin8 (hasDerivAt_const x 0) hs
    (hasDerivAt_const x 0) (hasDerivAt_const x 0) (hasDerivAt_const x 0)
    ((hs.const_mul (-2)).congr_deriv (by ring)) (hasDerivAt_const x 0) (hasDerivAt_const x 0))
/-- Exact 18-component forced balance law PDE verification for `test:1d_smooth` (`\gamma = 5/3`,
`r_i = 1`, `r_e = -2`) at all `x, t, \chi, \kappa : ℝ`. -/
theorem smoothForcedState_satisfies_pde (χ κ x t : ℝ) :
    deriv (fun τ ↦ smoothForcedState x τ) t +
        deriv (fun ξ ↦ plasmaFluxX (5 / 3) (5 / 3) χ κ (smoothForcedState ξ t)) x =
      plasmaSource (5 / 3) (5 / 3) 1 (-2) χ (smoothForcedState x t) +
        smoothForcedExtraSource χ x t := by
  rw [(hasDerivAt_smoothForced_t x t).deriv, (hasDerivAt_smoothForced_flux_x χ κ x t).deriv,
    smoothForcedState_def, plasmaSource_fin18OfBlocks_cons (by norm_num) (by norm_num) 1 (-2) χ
      (admissibleFluidPrim_smoothForcedPrim x t) (admissibleFluidPrim_smoothForcedPrim x t),
    smoothForcedExtraSource_def, fin18OfBlocks_add, fin18OfBlocks_add]
  have hΓ := (fluidConsOfPrim_smoothForcedPrim_eq x t).2
  have hcd : chargeDensity 1 (-2) (smoothForcedPrim x t) (smoothForcedPrim x t) =
      -(2 / Real.sqrt 3) * (2 + Real.sin (2 * Real.pi * (x - 0.5 * t))) := by
    rw [chargeDensity_apply, smoothForcedPrim_zero, hΓ]; ring
  have hjd0 : currentDensity 1 (-2) (smoothForcedPrim x t) (smoothForcedPrim x t) 0 =
      -(1 / Real.sqrt 3) * (2 + Real.sin (2 * Real.pi * (x - 0.5 * t))) := by
    rw [currentDensity_zero, smoothForcedPrim_zero, smoothForcedPrim_one, hΓ]; ring
  have hm5 : (![0, 2 * Real.sin (2 * Real.pi * (x - 0.5 * t)), 0, 0, 0,
      -Real.sin (2 * Real.pi * (x - 0.5 * t)), 0, 0] : Fin 8 → ℝ) 5 =
      -Real.sin (2 * Real.pi * (x - 0.5 * t)) := rfl
  refine fin18OfBlocks_inj.mpr ⟨?_, ?_, ?_⟩
  · refine fin5_ext ?_ ?_ ?_ ?_ ?_
    all_goals rw [Pi.add_apply, Pi.add_apply]; simp only [fluidSourcePrim_zero, fluidSourcePrim_one,
      fluidSourcePrim_two, fluidSourcePrim_three, fluidSourcePrim_four, smoothForcedPrim_one,
      smoothForcedPrim_two, smoothForcedPrim_three, hm5, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons,
      Matrix.tail_cons, Pi.zero_apply]
    all_goals ring
  · refine fin5_ext ?_ ?_ ?_ ?_ ?_
    all_goals rw [Pi.add_apply, Pi.add_apply]; simp only [fluidSourcePrim_zero, fluidSourcePrim_one,
      fluidSourcePrim_two, fluidSourcePrim_three, fluidSourcePrim_four, smoothForcedPrim_one,
      smoothForcedPrim_two, smoothForcedPrim_three, hm5, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons,
      Matrix.tail_cons, Pi.zero_apply]
    all_goals ring
  · refine fin8_ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals rw [Pi.add_apply, Pi.add_apply]; simp only [maxwellSourcePrim_zero,
      maxwellSourcePrim_one, maxwellSourcePrim_two, maxwellSourcePrim_three, maxwellSourcePrim_four,
      maxwellSourcePrim_five, maxwellSourcePrim_six, maxwellSourcePrim_seven, currentDensity_one,
      currentDensity_two, smoothForcedPrim_two, smoothForcedPrim_three, hcd, hjd0,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.cons_val_four, Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons]
    all_goals ring

/-! #### 5.1.2 Circularly polarized superluminal waves (`test:CP_smooth`, lines 1340–1361) -/
/-- Exact ion primitive profile `W_i(x, t)` for `test:CP_smooth`. -/
noncomputable def cpWavePrim (x t : ℝ) : Fin 5 → ℝ :=
  let θ := 2 * Real.pi * x - 2 * Real.pi * Real.sqrt 2 * t; let V0 := -(1 / Real.sqrt 5)
  ![1, 0, V0 * Real.cos θ, -V0 * Real.sin θ, 1 / 4]
lemma cpWavePrim_def : cpWavePrim = fun x t ↦
    let θ := 2 * Real.pi * x - 2 * Real.pi * Real.sqrt 2 * t; let V0 := -(1 / Real.sqrt 5)
    ![1, 0, V0 * Real.cos θ, -V0 * Real.sin θ, 1 / 4] := rfl
@[simp, grind =] lemma cpWavePrim_zero (x t : ℝ) : cpWavePrim x t 0 = 1 := rfl
@[simp, grind =] lemma cpWavePrim_one (x t : ℝ) : cpWavePrim x t 1 = 0 := rfl
@[simp, grind =] lemma cpWavePrim_two (x t : ℝ) : cpWavePrim x t 2 =
    -(1 / Real.sqrt 5) * Real.cos (2 * Real.pi * x - 2 * Real.pi * Real.sqrt 2 * t) := rfl
@[simp, grind =] lemma cpWavePrim_three (x t : ℝ) : cpWavePrim x t 3 =
    -(-(1 / Real.sqrt 5)) * Real.sin (2 * Real.pi * x - 2 * Real.pi * Real.sqrt 2 * t) := rfl
@[simp, grind =] lemma cpWavePrim_four (x t : ℝ) : cpWavePrim x t 4 = 1 / 4 := rfl
/-- Exact 18-component conservative state for `test:CP_smooth` (`\gamma = 4/3`). -/
noncomputable def cpWaveState (x t : ℝ) : Fin 18 → ℝ :=
  let θ := 2 * Real.pi * x - 2 * Real.pi * Real.sqrt 2 * t; let Wi := cpWavePrim x t
  let E0 := -(2 * Real.pi * Real.sqrt 2 / (2 * Real.pi))
  fin18OfBlocks (fluidConsOfPrim (4 / 3) Wi) (fluidConsOfPrim (4 / 3) ![Wi 0, -Wi 1, -Wi 2, -Wi 3,
    Wi 4]) ![0, Real.cos θ, -Real.sin θ, 0, E0 * Real.sin θ, E0 * Real.cos θ, 0, 0]
lemma cpWaveState_def (x t : ℝ) : cpWaveState x t =
    let θ := 2 * Real.pi * x - 2 * Real.pi * Real.sqrt 2 * t; let Wi := cpWavePrim x t
    let E0 := -(2 * Real.pi * Real.sqrt 2 / (2 * Real.pi))
    fin18OfBlocks (fluidConsOfPrim (4 / 3) Wi) (fluidConsOfPrim (4 / 3) ![Wi 0, -Wi 1, -Wi 2, -Wi 3,
      Wi 4]) ![0, Real.cos θ, -Real.sin θ, 0, E0 * Real.sin θ, E0 * Real.cos θ, 0, 0] := rfl
@[simp, grind =] lemma fluidIonBlock_cpWaveState (x t : ℝ) :
    fluidIonBlock (cpWaveState x t) = fluidConsOfPrim (4 / 3) (cpWavePrim x t) := by
  rw [cpWaveState_def, fluidIonBlock_fin18OfBlocks]
private lemma cpWavePrim_eq_s1 (x t : ℝ) : cpWavePrim x t = ![1, 0,
    1 * (-(1 / Real.sqrt 5) * Real.cos (2 * Real.pi * x - 2 * Real.pi * Real.sqrt 2 * t)),
    1 * (-(-(1 / Real.sqrt 5)) * Real.sin (2 * Real.pi * x - 2 * Real.pi * Real.sqrt 2 * t)),
    1 / 4] :=
  fin5_ext rfl rfl (by rw [cpWavePrim_two]; dsimp; ring) (by rw [cpWavePrim_three]; dsimp; ring) rfl
private lemma cpWavePrim_neg (x t : ℝ) : ![cpWavePrim x t 0, -cpWavePrim x t 1, -cpWavePrim x t 2,
    -cpWavePrim x t 3, cpWavePrim x t 4] = ![1, 0, (-1) * (-(1 / Real.sqrt 5) *
    Real.cos (2 * Real.pi * x - 2 * Real.pi * Real.sqrt 2 * t)), (-1) * (-(-(1 / Real.sqrt 5)) *
    Real.sin (2 * Real.pi * x - 2 * Real.pi * Real.sqrt 2 * t)), 1 / 4] :=
  fin5_ext rfl (by rw [cpWavePrim_one, neg_zero]; dsimp) (by rw [cpWavePrim_two]; dsimp; ring)
    (by rw [cpWavePrim_three]; dsimp; ring) rfl
private lemma cpWave_block_lorentz (s x t : ℝ) (hs : s = 1 ∨ s = -1) :
    let θ := 2 * Real.pi * x - 2 * Real.pi * Real.sqrt 2 * t
    let W := ![1, 0, s * (-(1 / Real.sqrt 5) * Real.cos θ),
      s * (-(-(1 / Real.sqrt 5)) * Real.sin θ), 1 / 4]
    fluidVelSq W = 1 / 5 ∧ lorentzFactor W = Real.sqrt 5 / 2 := by
  intro θ W; have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hv : fluidVelSq W = 1 / 5 := by
    rw [fluidVelSq_apply]; dsimp [W]
    calc 0 ^ 2 + (s * (-(1 / Real.sqrt 5) * Real.cos θ)) ^ 2 + (s * (-(-(1 / Real.sqrt 5)) *
          Real.sin θ)) ^ 2 = s ^ 2 * (1 / Real.sqrt 5 ^ 2) * (Real.cos θ ^ 2 +
          Real.sin θ ^ 2) := by ring
      _ = 1 / 5 := by rw [hs2, h5, Real.cos_sq_add_sin_sq, mul_one, one_mul]
  refine ⟨hv, ?_⟩
  rw [lorentzFactor_apply, hv, show (1 : ℝ) - 1 / 5 = 4 / 5 by norm_num,
    Real.sqrt_div (by norm_num), show (Real.sqrt 4 : ℝ) = 2 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)], inv_div]
private lemma cpWave_admissible_pair (x t : ℝ) :
    let Wi := cpWavePrim x t; let We : Fin 5 → ℝ := ![Wi 0, -Wi 1, -Wi 2, -Wi 3, Wi 4]
    AdmissibleFluidPrim Wi ∧ AdmissibleFluidPrim We := by
  have hvi := (cpWave_block_lorentz 1 x t (Or.inl rfl)).1
  have hve := (cpWave_block_lorentz (-1) x t (Or.inr rfl)).1
  rw [← cpWavePrim_eq_s1 x t] at hvi; rw [← cpWavePrim_neg x t] at hve
  exact ⟨⟨by simp, by linarith, by simp⟩, ⟨by simp, by linarith, by simp⟩⟩
/-- For all `x, t : ℝ`, `cpWaveState x t` lies in `admissiblePlasmaConsSet (4/3) (4/3)`. -/
theorem cpWaveState_mem_admissiblePlasmaConsSet (x t : ℝ) :
    cpWaveState x t ∈ admissiblePlasmaConsSet (4 / 3) (4 / 3) := by
  rw [cpWaveState_def]
  exact fin18OfBlocks_mem_admissiblePlasmaConsSet
    (cpWave_admissible_pair x t).1 (cpWave_admissible_pair x t).2
private lemma cpWave_cons_block_eq (s : ℝ) (hs : s = 1 ∨ s = -1) (x t : ℝ) :
    let θ := 2 * Real.pi * x - 2 * Real.pi * Real.sqrt 2 * t
    fluidConsOfPrim (4 / 3) ![1, 0, s * (-(1 / Real.sqrt 5) * Real.cos θ),
      s * (-(-(1 / Real.sqrt 5)) * Real.sin θ), 1 / 4] = ![Real.sqrt 5 / 2, 0,
      s * (-(Real.sqrt 5 / 2) * Real.cos θ), s * ((Real.sqrt 5 / 2) * Real.sin θ), 9 / 4] := by
  intro θ; set W := ![1, 0, s * (-(1 / Real.sqrt 5) * Real.cos θ),
    s * (-(-(1 / Real.sqrt 5)) * Real.sin θ), 1 / 4]
  have hΓ := (cpWave_block_lorentz s x t hs).2
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h5ne : Real.sqrt 5 ≠ 0 := by positivity
  have hΓ2 : lorentzFactor W ^ 2 = 5 / 4 := by rw [hΓ, div_pow, h5]; norm_num
  have hh : fluidEnthalpy (4 / 3) W = 2 := by
    rw [fluidEnthalpy_apply, fluidAdiabaticRatio_apply]; dsimp [W]; norm_num
  have h5div : (5 : ℝ) / Real.sqrt 5 = Real.sqrt 5 := (div_eq_iff h5ne).mpr (by rw [← sq, h5])
  refine fin5_ext (by rw [fluidConsOfPrim_zero, hΓ]; dsimp [W]; ring)
    (by rw [fluidConsOfPrim_one]; dsimp [W]; ring)
    (by rw [fluidConsOfPrim_two, hh, hΓ2]; dsimp [W]
        rw [show (1 : ℝ) * 2 * (5 / 4) * (s * (-(1 / Real.sqrt 5) * Real.cos θ)) =
          s * (-((5 : ℝ) / Real.sqrt 5 / 2) * Real.cos θ) by ring, h5div])
    (by rw [fluidConsOfPrim_three, hh, hΓ2]; dsimp [W]
        rw [show (1 : ℝ) * 2 * (5 / 4) * (s * (-(-(1 / Real.sqrt 5)) * Real.sin θ)) =
          s * (((5 : ℝ) / Real.sqrt 5 / 2) * Real.sin θ) by ring, h5div])
    (by rw [fluidConsOfPrim_four, hh, hΓ2]; dsimp [W]; norm_num)
private lemma hasDerivAt_cpWave_t (x t : ℝ) :
    let θ := 2 * Real.pi * x - 2 * Real.pi * Real.sqrt 2 * t
    let di : Fin 5 → ℝ :=
      ![0, 0, -Real.pi * Real.sqrt 10 * Real.sin θ, -Real.pi * Real.sqrt 10 * Real.cos θ, 0]
    let de : Fin 5 → ℝ :=
      ![0, 0, Real.pi * Real.sqrt 10 * Real.sin θ, Real.pi * Real.sqrt 10 * Real.cos θ, 0]
    HasDerivAt (fun τ ↦ cpWaveState x τ) (fin18OfBlocks di de
      ![0, 2 * Real.pi * Real.sqrt 2 * Real.sin θ, 2 * Real.pi * Real.sqrt 2 * Real.cos θ, 0,
        4 * Real.pi * Real.cos θ, -4 * Real.pi * Real.sin θ, 0, 0]) t := by
  have hpi : (2 * Real.pi * Real.sqrt 2 / (2 * Real.pi)) = Real.sqrt 2 := by
    field_simp [Real.pi_ne_zero]
  have heq : (fun τ ↦ cpWaveState x τ) = fun τ ↦
      let θ := 2 * Real.pi * x - 2 * Real.pi * Real.sqrt 2 * τ
      fin18OfBlocks ![Real.sqrt 5 / 2, 0, 1 * (-(Real.sqrt 5 / 2) * Real.cos θ),
          1 * ((Real.sqrt 5 / 2) * Real.sin θ), 9 / 4]
        ![Real.sqrt 5 / 2, 0, (-1) * (-(Real.sqrt 5 / 2) * Real.cos θ),
          (-1) * ((Real.sqrt 5 / 2) * Real.sin θ), 9 / 4]
        ![0, Real.cos θ, -Real.sin θ, 0, -Real.sqrt 2 * Real.sin θ, -Real.sqrt 2 * Real.cos θ, 0,
          0] := by
    funext τ; rw [cpWaveState_def]; dsimp only
    have hi := cpWave_cons_block_eq 1 (Or.inl rfl) x τ
    have he := cpWave_cons_block_eq (-1) (Or.inr rfl) x τ
    dsimp only at hi he; rw [← cpWavePrim_eq_s1 x τ] at hi; rw [← cpWavePrim_neg x τ] at he
    rw [hi, he, hpi]
  have h10 : Real.sqrt 5 * Real.sqrt 2 = Real.sqrt 10 := by
    rw [← Real.sqrt_mul (by norm_num)]; norm_num
  have hcos := hasDerivAt_cos_sub (k := 2 * Real.pi * x) (ω := 2 * Real.pi * Real.sqrt 2) (x₀ := t)
  have hsin := hasDerivAt_sin_sub (k := 2 * Real.pi * x) (ω := 2 * Real.pi * Real.sqrt 2) (x₀ := t)
  have hblk (s : ℝ) : HasDerivAt (fun τ ↦ ![Real.sqrt 5 / 2, 0, s * (-(Real.sqrt 5 / 2) *
      Real.cos (2 * Real.pi * x - 2 * Real.pi * Real.sqrt 2 * τ)), s * ((Real.sqrt 5 / 2) *
      Real.sin (2 * Real.pi * x - 2 * Real.pi * Real.sqrt 2 * τ)), 9 / 4]) ![0, 0, s * (-Real.pi *
        Real.sqrt 10 * Real.sin (2 * Real.pi * x - 2 * Real.pi * Real.sqrt 2 * t)), s * (-Real.pi *
        Real.sqrt 10 * Real.cos (2 * Real.pi * x - 2 * Real.pi * Real.sqrt 2 * t)), 0] t :=
    hasDerivAt_fin5 (hasDerivAt_const t _) (hasDerivAt_const t _)
      (((hcos.const_mul _).const_mul s).congr_deriv (by rw [← h10]; ring))
      (((hsin.const_mul _).const_mul s).congr_deriv (by rw [← h10]; ring)) (hasDerivAt_const t _)
  rw [heq]; refine hasDerivAt_fin18OfBlocks ?_ ?_ ?_
  · exact (hblk 1).congr_deriv (fin5_ext rfl rfl (by dsimp; ring) (by dsimp; ring) rfl)
  · exact (hblk (-1)).congr_deriv (fin5_ext rfl rfl (by dsimp; ring) (by dsimp; ring) rfl)
  · refine hasDerivAt_fin8 (hasDerivAt_const t _) hcos (hsin.neg.congr_deriv (by ring))
      (hasDerivAt_const t _) ?_ ?_ (hasDerivAt_const t _) (hasDerivAt_const t _)
    · exact (hsin.const_mul (-Real.sqrt 2)).congr_deriv
        (by ring_nf; rw [Real.sq_sqrt (by norm_num)]; ring)
    · exact (hcos.const_mul (-Real.sqrt 2)).congr_deriv
        (by ring_nf; rw [Real.sq_sqrt (by norm_num)]; ring)
private lemma hasDerivAt_cpWave_flux_x (χ κ x t : ℝ) :
    let θ := 2 * Real.pi * x - 2 * Real.pi * Real.sqrt 2 * t
    HasDerivAt (fun ξ ↦ plasmaFluxX (4 / 3) (4 / 3) χ κ (cpWaveState ξ t)) (fin18OfBlocks 0 0
      ![0, -2 * Real.pi * Real.sqrt 2 * Real.sin θ, -2 * Real.pi * Real.sqrt 2 * Real.cos θ, 0,
        -2 * Real.pi * Real.cos θ, 2 * Real.pi * Real.sin θ, 0, 0]) x := by
  have hpi : (2 * Real.pi * Real.sqrt 2 / (2 * Real.pi)) = Real.sqrt 2 := by
    field_simp [Real.pi_ne_zero]
  have heq : (fun ξ ↦ plasmaFluxX (4 / 3) (4 / 3) χ κ (cpWaveState ξ t)) = fun ξ ↦
      let θ := 2 * Real.pi * ξ - 2 * Real.pi * Real.sqrt 2 * t
      fin18OfBlocks ![0, 1 / 4, 0, 0, 0] ![0, 1 / 4, 0, 0, 0]
        ![0, Real.sqrt 2 * Real.cos θ, -Real.sqrt 2 * Real.sin θ, 0, -Real.sin θ, -Real.cos θ,
          0, 0] := by
    funext ξ; rw [cpWaveState_def, plasmaFluxX_fin18OfBlocks_cons (by norm_num) (by norm_num) χ κ
      (cpWave_admissible_pair ξ t).1 (cpWave_admissible_pair ξ t).2]
    rw [show fluidFluxPrimX (4 / 3) (cpWavePrim ξ t) = ![0, 1 / 4, 0, 0, 0] by
        ext k; fin_cases k <;> simp [cpWavePrim_one, cpWavePrim_four, fluidConsOfPrim_one],
      show fluidFluxPrimX (4 / 3) ![cpWavePrim ξ t 0, -cpWavePrim ξ t 1, -cpWavePrim ξ t 2,
        -cpWavePrim ξ t 3, cpWavePrim ξ t 4] = ![0, 1 / 4, 0, 0, 0] by
        ext k; fin_cases k <;> simp [cpWavePrim_one, cpWavePrim_four]]
    congr 1; ext k; fin_cases k <;> simp [hpi]
  have hcos := hasDerivAt_cos_sub_const (k := 2 * Real.pi) (c := 2 * Real.pi * Real.sqrt 2 * t)
    (x₀ := x)
  have hsin := hasDerivAt_sin_sub_const (k := 2 * Real.pi) (c := 2 * Real.pi * Real.sqrt 2 * t)
    (x₀ := x)
  rw [heq]; exact hasDerivAt_fin18OfBlocks (hasDerivAt_const x _) (hasDerivAt_const x _)
    (hasDerivAt_fin8 (hasDerivAt_const x _) ((hcos.const_mul (Real.sqrt 2)).congr_deriv (by ring))
      ((hsin.const_mul (-Real.sqrt 2)).congr_deriv (by ring)) (hasDerivAt_const x _)
      (hsin.neg.congr_deriv (by ring)) (hcos.neg.congr_deriv (by ring))
      (hasDerivAt_const x _) (hasDerivAt_const x _))
/-- Exact 18-component PDE verification for `test:CP_smooth` (`\gamma = 4/3`, `r_i = 2\pi`,
`r_e = -2\pi`) at all `x, t, \chi, \kappa : ℝ`. -/
theorem cpWaveState_satisfies_pde (χ κ x t : ℝ) :
    deriv (fun τ ↦ cpWaveState x τ) t +
        deriv (fun ξ ↦ plasmaFluxX (4 / 3) (4 / 3) χ κ (cpWaveState ξ t)) x =
      plasmaSource (4 / 3) (4 / 3) (2 * Real.pi) (-2 * Real.pi) χ (cpWaveState x t) := by
  rw [(hasDerivAt_cpWave_t x t).deriv, (hasDerivAt_cpWave_flux_x χ κ x t).deriv,
    cpWaveState_def, plasmaSource_fin18OfBlocks_cons (by norm_num) (by norm_num)
      (2 * Real.pi) (-2 * Real.pi) χ (cpWave_admissible_pair x t).1
      (cpWave_admissible_pair x t).2, fin18OfBlocks_add]
  have hΓi : lorentzFactor (cpWavePrim x t) = Real.sqrt 5 / 2 := by
    rw [cpWavePrim_eq_s1 x t]; exact (cpWave_block_lorentz 1 x t (Or.inl rfl)).2
  have hΓe : lorentzFactor ![cpWavePrim x t 0, -cpWavePrim x t 1, -cpWavePrim x t 2,
      -cpWavePrim x t 3, cpWavePrim x t 4] = Real.sqrt 5 / 2 := by
    rw [← hΓi, lorentzFactor_apply, lorentzFactor_apply, fluidVelSq_apply, fluidVelSq_apply]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, cpWavePrim_one, neg_zero, neg_sq]
  have hpi : (2 * Real.pi * Real.sqrt 2 / (2 * Real.pi)) = Real.sqrt 2 := by
    field_simp [Real.pi_ne_zero]
  have h10 : Real.sqrt 5 * Real.sqrt 2 = Real.sqrt 10 := by
    rw [← Real.sqrt_mul (by norm_num)]; norm_num
  have h5ne : Real.sqrt 5 ≠ 0 := by positivity
  set θ := 2 * Real.pi * x - 2 * Real.pi * Real.sqrt 2 * t
  have hWi : cpWavePrim x t = ![1, 0, -(1 / Real.sqrt 5) * Real.cos θ,
      -(-(1 / Real.sqrt 5)) * Real.sin θ, 1 / 4] := rfl
  rw [hWi] at hΓi hΓe ⊢
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons] at hΓe
  have hm5 : (![0, Real.cos θ, -Real.sin θ, 0, -Real.sqrt 2 * Real.sin θ,
      -Real.sqrt 2 * Real.cos θ, 0, 0] : Fin 8 → ℝ) 5 = -Real.sqrt 2 * Real.cos θ := rfl
  refine fin18OfBlocks_inj.mpr ⟨?_, ?_, ?_⟩
  · refine fin5_ext ?_ ?_ ?_ ?_ ?_
    all_goals rw [Pi.add_apply]; simp only [fluidSourcePrim_zero, fluidSourcePrim_one,
      fluidSourcePrim_two, fluidSourcePrim_three, fluidSourcePrim_four, hpi, hm5,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Pi.zero_apply, hΓi, ← h10]; ring
  · refine fin5_ext ?_ ?_ ?_ ?_ ?_
    all_goals rw [Pi.add_apply]; simp only [fluidSourcePrim_zero, fluidSourcePrim_one,
      fluidSourcePrim_two, fluidSourcePrim_three, fluidSourcePrim_four, hpi, hm5,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Pi.zero_apply, hΓe, ← h10]; ring
  · refine fin8_ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals rw [Pi.add_apply]; simp only [maxwellSourcePrim_zero, maxwellSourcePrim_one,
      maxwellSourcePrim_two, maxwellSourcePrim_three, maxwellSourcePrim_four,
      maxwellSourcePrim_five, maxwellSourcePrim_six, maxwellSourcePrim_seven, currentDensity_zero,
      currentDensity_one, currentDensity_two, chargeDensity_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
      Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons, hΓi, hΓe]
    all_goals first
      | (rw [show 4 * Real.pi * Real.cos θ + -2 * Real.pi * Real.cos θ = 2 * Real.pi * Real.cos θ *
          (Real.sqrt 5 * (Real.sqrt 5)⁻¹) by rw [mul_inv_cancel₀ h5ne, mul_one]; ring]
         simp only [one_div]; ring)
      | (rw [show -4 * Real.pi * Real.sin θ + 2 * Real.pi * Real.sin θ = -2 * Real.pi * Real.sin θ *
          (Real.sqrt 5 * (Real.sqrt 5)⁻¹) by rw [mul_inv_cancel₀ h5ne, mul_one]; ring]
         simp only [one_div]; ring)
      | ring

/-! #### 5.1.3 Self-similar current sheet with finite resistivity (`test:1d_sheet`, 1460–1474) -/
/-- Exact self-similar magnetic profile `B_y(x, t) = B_0 \mathrm{erf}(x / (2\sqrt{Dt}))`. -/
noncomputable def currentSheetBy (D B0 x t : ℝ) : ℝ :=
  B0 * TauCeti.Real.erf (x / (2 * Real.sqrt (D * t)))
lemma currentSheetBy_def :
    currentSheetBy = fun D B0 x t ↦ B0 * TauCeti.Real.erf (x / (2 * Real.sqrt (D * t))) := rfl
@[simp, grind =] lemma currentSheetBy_apply (D B0 x t : ℝ) :
    currentSheetBy D B0 x t = B0 * TauCeti.Real.erf (x / (2 * Real.sqrt (D * t))) := rfl
/-- Initial ion primitive profile at `t = 1` for `test:1d_sheet`. -/
noncomputable def currentSheetInitPrim (x : ℝ) : Fin 5 → ℝ := ![0.5, 0, 0,
  (1 / (1000 * 0.5 * Real.sqrt (Real.pi * 0.01))) * Real.exp (-(x ^ 2 / (4 * 0.01))), 25]
lemma currentSheetInitPrim_def : currentSheetInitPrim = fun x ↦ ![0.5, 0, 0,
    (1 / (1000 * 0.5 * Real.sqrt (Real.pi * 0.01))) * Real.exp (-(x ^ 2 / (4 * 0.01))), 25] := rfl
@[simp, grind =] lemma currentSheetInitPrim_zero (x : ℝ) : currentSheetInitPrim x 0 = 0.5 := rfl
@[simp, grind =] lemma currentSheetInitPrim_one (x : ℝ) : currentSheetInitPrim x 1 = 0 := rfl
@[simp, grind =] lemma currentSheetInitPrim_two (x : ℝ) : currentSheetInitPrim x 2 = 0 := rfl
@[simp, grind =] lemma currentSheetInitPrim_three (x : ℝ) : currentSheetInitPrim x 3 =
    (1 / (1000 * 0.5 * Real.sqrt (Real.pi * 0.01))) * Real.exp (-(x ^ 2 / (4 * 0.01))) := rfl
@[simp, grind =] lemma currentSheetInitPrim_four (x : ℝ) : currentSheetInitPrim x 4 = 25 := rfl
/-- Initial 18-component conservative state at `t = 1` for `test:1d_sheet` (`\gamma = 4/3`). -/
noncomputable def currentSheetInitState (x : ℝ) : Fin 18 → ℝ := let Wi := currentSheetInitPrim x
  fin18OfBlocks (fluidConsOfPrim (4 / 3) Wi) (fluidConsOfPrim (4 / 3) ![Wi 0, 0, 0, -Wi 3, Wi 4])
    ![0, currentSheetBy 0.01 1 x 1, 0, 0, 0, 0, 0, 0]
lemma currentSheetInitState_def (x : ℝ) : currentSheetInitState x = let Wi := currentSheetInitPrim x
    fin18OfBlocks (fluidConsOfPrim (4 / 3) Wi) (fluidConsOfPrim (4 / 3) ![Wi 0, 0, 0, -Wi 3,
      Wi 4]) ![0, currentSheetBy 0.01 1 x 1, 0, 0, 0, 0, 0, 0] := rfl
@[simp, grind =] lemma fluidIonBlock_currentSheetInitState (x : ℝ) :
    fluidIonBlock (currentSheetInitState x) = fluidConsOfPrim (4 / 3) (currentSheetInitPrim x) := by
  rw [currentSheetInitState_def, fluidIonBlock_fin18OfBlocks]
private lemma hasDerivAt_currentSheetBy_x {D : ℝ} (hD : 0 < D) (B0 ξ : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun η ↦ currentSheetBy D B0 η t)
      ((B0 / Real.sqrt (Real.pi * (D * t))) * Real.exp (-(ξ ^ 2 / (4 * (D * t))))) ξ := by
  have hdt : 0 < D * t := mul_pos hD ht
  refine (((TauCeti.Real.hasDerivAt_erf (ξ / (2 * Real.sqrt (D * t)))).comp ξ (((hasDerivAt_id
    ξ).div_const (2 * Real.sqrt (D * t))).congr_deriv (one_div _))).const_mul B0).congr_deriv ?_
  rw [show (ξ / (2 * Real.sqrt (D * t))) ^ 2 = ξ ^ 2 / (4 * (D * t)) by
    rw [div_pow, mul_pow, Real.sq_sqrt hdt.le]; ring, Real.sqrt_mul Real.pi_pos.le (D * t)]
  field_simp [(Real.sqrt_pos.mpr hdt).ne', (Real.sqrt_pos.mpr Real.pi_pos).ne']
/-- The self-similar current sheet profile `currentSheetBy` solves the magnetic diffusion PDE
`\partial_t B_y - D \partial_{xx} B_y = 0` for all `D > 0` and `t > 0`. -/
theorem currentSheetBy_satisfies_heat_pde {D : ℝ} (hD : 0 < D) (B0 x : ℝ) {t : ℝ} (ht : 0 < t) :
    deriv (fun τ ↦ currentSheetBy D B0 x τ) t -
      D * deriv (fun ξ ↦ deriv (fun η ↦ currentSheetBy D B0 η t) ξ) x = 0 := by
  have hdt : 0 < D * t := mul_pos hD ht; have hsdt : 0 < Real.sqrt (D * t) := Real.sqrt_pos.mpr hdt
  have hπ : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hden : Real.sqrt (Real.pi * (D * t)) ≠ 0 := (Real.sqrt_pos.mpr (mul_pos Real.pi_pos hdt)).ne'
  have hdxx : HasDerivAt (fun ξ ↦ deriv (fun η ↦ currentSheetBy D B0 η t) ξ) (-(B0 * x) /
      (2 * D * t * Real.sqrt (Real.pi * (D * t))) * Real.exp (-(x ^ 2 / (4 * (D * t))))) x := by
    rw [show (fun ξ ↦ deriv (fun η ↦ currentSheetBy D B0 η t) ξ) = fun ξ ↦
      (B0 / Real.sqrt (Real.pi * (D * t))) * Real.exp (-(ξ ^ 2 / (4 * (D * t)))) from
      funext fun ξ ↦ (hasDerivAt_currentSheetBy_x hD B0 ξ ht).deriv]
    have hpow : HasDerivAt (fun ξ : ℝ ↦ -(ξ ^ 2 / (4 * (D * t)))) (-(2 * x / (4 * (D * t)))) x :=
      (((hasDerivAt_pow 2 x).div_const (4 * (D * t))).neg).congr_deriv (by ring)
    refine (hpow.exp.const_mul (B0 / Real.sqrt (Real.pi * (D * t)))).congr_deriv ?_
    field_simp; ring
  have hsqrt : HasDerivAt (fun τ ↦ Real.sqrt (D * τ)) (D / (2 * Real.sqrt (D * t))) t :=
    (((by simpa using (hasDerivAt_id t).const_mul D : HasDerivAt (fun τ ↦ D * τ) D t).sqrt
      hdt.ne')).congr_deriv (by ring)
  have harg : HasDerivAt (fun τ ↦ x / (2 * Real.sqrt (D * τ)))
      ((x / 2) * (-(D / (2 * Real.sqrt (D * t))) / (D * t))) t :=
    (((hsqrt.inv hsdt.ne').congr_deriv (by rw [Real.sq_sqrt hdt.le])).const_mul
      (x / 2)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun τ ↦ by dsimp; ring)
  have hdt_fn : HasDerivAt (fun τ ↦ currentSheetBy D B0 x τ) (-(B0 * x) /
      (2 * t * Real.sqrt (Real.pi * (D * t))) * Real.exp (-(x ^ 2 / (4 * (D * t))))) t := by
    refine (((TauCeti.Real.hasDerivAt_erf (x / (2 * Real.sqrt (D * t)))).comp t harg).const_mul
      B0).congr_deriv ?_
    rw [show (x / (2 * Real.sqrt (D * t))) ^ 2 = x ^ 2 / (4 * (D * t)) by
      rw [div_pow, mul_pow, Real.sq_sqrt hdt.le]; ring, Real.sqrt_mul Real.pi_pos.le (D * t)]
    field_simp [hD.ne', ht.ne', hsdt.ne', hπ]
  rw [hdt_fn.deriv, hdxx.deriv]; field_simp [hD.ne', ht.ne']; ring
/-- For all `x : ℝ`, `currentSheetInitState x` lies in `admissiblePlasmaConsSet (4/3) (4/3)`. -/
theorem currentSheetInitState_mem_admissiblePlasmaConsSet (x : ℝ) :
    currentSheetInitState x ∈ admissiblePlasmaConsSet (4 / 3) (4 / 3) := by
  have hπ1 : 1 < Real.sqrt Real.pi := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by linarith [Real.two_le_pi])
  have hvz_lt : |currentSheetInitPrim x 3| < 1 / 5 := by
    rw [currentSheetInitPrim_three]
    have hsq : Real.sqrt (Real.pi * 0.01) = Real.sqrt Real.pi / 10 := by
      rw [Real.sqrt_mul Real.pi_pos.le, show (0.01 : ℝ) = (1 / 10) ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]; ring
    rw [abs_of_nonneg (by positivity), hsq,
      show 1 / (1000 * 0.5 * (Real.sqrt Real.pi / 10)) = 1 / (50 * Real.sqrt Real.pi) by ring]
    exact (mul_le_of_le_one_right (by positivity)
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))).trans_lt
      ((div_lt_div_iff₀ (by positivity) (by norm_num)).mpr (by linarith))
  have hvsq : (currentSheetInitPrim x 3) ^ 2 < 1 / 25 := by nlinarith [abs_lt.mp hvz_lt]
  have hi : AdmissibleFluidPrim (currentSheetInitPrim x) := by
    rw [admissibleFluidPrim_iff, fluidVelSq_apply, currentSheetInitPrim_zero,
      currentSheetInitPrim_one, currentSheetInitPrim_two, currentSheetInitPrim_four]
    exact ⟨by norm_num, by linarith, by norm_num⟩
  have he : AdmissibleFluidPrim ![currentSheetInitPrim x 0, 0, 0,
      -currentSheetInitPrim x 3, currentSheetInitPrim x 4] := by
    rw [admissibleFluidPrim_iff, fluidVelSq_apply, currentSheetInitPrim_zero,
      currentSheetInitPrim_four]
    refine ⟨by norm_num, ?_, by norm_num⟩
    change (0 : ℝ) ^ 2 + 0 ^ 2 + (-currentSheetInitPrim x 3) ^ 2 < 1; rw [neg_sq]; linarith
  rw [currentSheetInitState_def]; exact fin18OfBlocks_mem_admissiblePlasmaConsSet hi he

/-! #### 5.1.4 Relativistic Brio–Wu Riemann problem (`test:1d_brio`, lines 1410–1432) -/
/-- Left primitive state `\mathbf{W}_L` for `test:1d_brio`. -/
def brioWuLeftPrim : Fin 5 → ℝ := ![0.5, 0, 0, 0, 0.5]
lemma brioWuLeftPrim_def : brioWuLeftPrim = ![0.5, 0, 0, 0, 0.5] := rfl
@[simp, grind =] lemma brioWuLeftPrim_apply (k : Fin 5) :
    brioWuLeftPrim k = ![0.5, 0, 0, 0, 0.5] k := rfl
/-- Right primitive state `\mathbf{W}_R` for `test:1d_brio`. -/
def brioWuRightPrim : Fin 5 → ℝ := ![0.0625, 0, 0, 0, 0.05]
lemma brioWuRightPrim_def : brioWuRightPrim = ![0.0625, 0, 0, 0, 0.05] := rfl
@[simp, grind =] lemma brioWuRightPrim_apply (k : Fin 5) :
    brioWuRightPrim k = ![0.0625, 0, 0, 0, 0.05] k := rfl
/-- Left 18-component conservative state for `test:1d_brio` (`\gamma = 2`). -/
noncomputable def brioWuLeftState : Fin 18 → ℝ := fin18OfBlocks (fluidConsOfPrim 2 brioWuLeftPrim)
  (fluidConsOfPrim 2 brioWuLeftPrim) ![Real.sqrt Real.pi, Real.sqrt (4 * Real.pi), 0, 0, 0, 0, 0, 0]
lemma brioWuLeftState_def : brioWuLeftState = fin18OfBlocks (fluidConsOfPrim 2 brioWuLeftPrim)
    (fluidConsOfPrim 2 brioWuLeftPrim)
    ![Real.sqrt Real.pi, Real.sqrt (4 * Real.pi), 0, 0, 0, 0, 0, 0] := rfl
@[simp, grind =] lemma fluidIonBlock_brioWuLeftState :
    fluidIonBlock brioWuLeftState = fluidConsOfPrim 2 brioWuLeftPrim := by
  rw [brioWuLeftState_def, fluidIonBlock_fin18OfBlocks]
/-- Right 18-component conservative state for `test:1d_brio` (`\gamma = 2`). -/
noncomputable def brioWuRightState : Fin 18 → ℝ := fin18OfBlocks (fluidConsOfPrim 2 brioWuRightPrim)
  (fluidConsOfPrim 2 brioWuRightPrim)
  ![Real.sqrt Real.pi, -Real.sqrt (4 * Real.pi), 0, 0, 0, 0, 0, 0]
lemma brioWuRightState_def : brioWuRightState = fin18OfBlocks (fluidConsOfPrim 2 brioWuRightPrim)
    (fluidConsOfPrim 2 brioWuRightPrim)
    ![Real.sqrt Real.pi, -Real.sqrt (4 * Real.pi), 0, 0, 0, 0, 0, 0] := rfl
@[simp, grind =] lemma fluidIonBlock_brioWuRightState :
    fluidIonBlock brioWuRightState = fluidConsOfPrim 2 brioWuRightPrim := by
  rw [brioWuRightState_def, fluidIonBlock_fin18OfBlocks]
/-- The Brio–Wu left state lies in `admissiblePlasmaConsSet 2 2`. -/
theorem brioWuLeftState_mem_admissiblePlasmaConsSet :
    brioWuLeftState ∈ admissiblePlasmaConsSet 2 2 := by
  have h : AdmissibleFluidPrim brioWuLeftPrim := by
    rw [admissibleFluidPrim_iff, fluidVelSq_apply]; norm_num [brioWuLeftPrim_def]
  rw [brioWuLeftState_def]; exact fin18OfBlocks_mem_admissiblePlasmaConsSet h h
/-- The Brio–Wu right state lies in `admissiblePlasmaConsSet 2 2`. -/
theorem brioWuRightState_mem_admissiblePlasmaConsSet :
    brioWuRightState ∈ admissiblePlasmaConsSet 2 2 := by
  have h : AdmissibleFluidPrim brioWuRightPrim := by
    rw [admissibleFluidPrim_iff, fluidVelSq_apply]; norm_num [brioWuRightPrim_def]
  rw [brioWuRightState_def]; exact fin18OfBlocks_mem_admissiblePlasmaConsSet h h
/-! #### 5.2.1 Relativistic Orszag–Tang vortex (`test:2d_ot`, lines 1490–1510) -/
/-- Initial primitive fluid profile `W_i = W_e` for `test:2d_ot`. -/
noncomputable def orszagTangInitPrim (x y : ℝ) : Fin 5 → ℝ :=
  ![25 / (72 * Real.pi), -(Real.sin (2 * Real.pi * y) / 2), Real.sin (2 * Real.pi * x) / 2, 0,
    5 / (24 * Real.pi)]
lemma orszagTangInitPrim_def : orszagTangInitPrim = fun x y ↦ ![25 / (72 * Real.pi),
    -(Real.sin (2 * Real.pi * y) / 2), Real.sin (2 * Real.pi * x) / 2, 0, 5 / (24 * Real.pi)] := rfl
@[simp, grind =] lemma orszagTangInitPrim_zero (x y : ℝ) :
    orszagTangInitPrim x y 0 = 25 / (72 * Real.pi) := rfl
@[simp, grind =] lemma orszagTangInitPrim_one (x y : ℝ) :
    orszagTangInitPrim x y 1 = -(Real.sin (2 * Real.pi * y) / 2) := rfl
@[simp, grind =] lemma orszagTangInitPrim_two (x y : ℝ) :
    orszagTangInitPrim x y 2 = Real.sin (2 * Real.pi * x) / 2 := rfl
@[simp, grind =] lemma orszagTangInitPrim_three (x y : ℝ) : orszagTangInitPrim x y 3 = 0 := rfl
@[simp, grind =] lemma orszagTangInitPrim_four (x y : ℝ) :
    orszagTangInitPrim x y 4 = 5 / (24 * Real.pi) := rfl
/-- Initial 18-component conservative state for `test:2d_ot` (`\gamma = 5/3`). -/
noncomputable def orszagTangInitState (x y : ℝ) : Fin 18 → ℝ :=
  let W := orszagTangInitPrim x y; let Bx := -Real.sin (2 * Real.pi * y)
  let By := Real.sin (4 * Real.pi * x)
  fin18OfBlocks (fluidConsOfPrim (5 / 3) W) (fluidConsOfPrim (5 / 3) W)
    ![Bx, By, 0, 0, 0, -(W 1 * By - W 2 * Bx), 0, 0]
lemma orszagTangInitState_def (x y : ℝ) : orszagTangInitState x y =
    let W := orszagTangInitPrim x y; let Bx := -Real.sin (2 * Real.pi * y)
    let By := Real.sin (4 * Real.pi * x)
    fin18OfBlocks (fluidConsOfPrim (5 / 3) W) (fluidConsOfPrim (5 / 3) W)
      ![Bx, By, 0, 0, 0, -(W 1 * By - W 2 * Bx), 0, 0] := rfl
@[simp, grind =] lemma fluidIonBlock_orszagTangInitState (x y : ℝ) :
    fluidIonBlock (orszagTangInitState x y) = fluidConsOfPrim (5 / 3) (orszagTangInitPrim x y) := by
  rw [orszagTangInitState_def, fluidIonBlock_fin18OfBlocks]
/-- For all `x, y : ℝ`, `orszagTangInitState x y` lies in `admissiblePlasmaConsSet (5/3) (5/3)`. -/
theorem orszagTangInitState_mem_admissiblePlasmaConsSet (x y : ℝ) :
    orszagTangInitState x y ∈ admissiblePlasmaConsSet (5 / 3) (5 / 3) := by
  have hW : AdmissibleFluidPrim (orszagTangInitPrim x y) := by
    rw [admissibleFluidPrim_iff, fluidVelSq_apply, orszagTangInitPrim_zero,
      orszagTangInitPrim_one, orszagTangInitPrim_two, orszagTangInitPrim_three,
      orszagTangInitPrim_four]
    refine ⟨div_pos (by norm_num) (mul_pos (by norm_num) Real.pi_pos), ?_,
      div_pos (by norm_num) (mul_pos (by norm_num) Real.pi_pos)⟩
    linarith [Real.sin_sq_le_one (2 * Real.pi * y), Real.sin_sq_le_one (2 * Real.pi * x)]
  rw [orszagTangInitState_def]; exact fin18OfBlocks_mem_admissiblePlasmaConsSet hW hW
/-! #### 5.2.2 Relativistic two-fluid blast problem (`test:2d_blast`, lines 1562–1564) -/
/-- Initial primitive fluid profile `W_i = W_e` for `test:2d_blast` on `0.8 \le r \le 1`. -/
noncomputable def blastInitPrim (x y : ℝ) : Fin 5 → ℝ :=
  let r := Real.sqrt (x ^ 2 + y ^ 2); let t := (r - 0.8) / (1 - 0.8)
  ![if r < 0.8 then 0.5 * 1e-2 else if r ≤ 1 then (1 - t) * (0.5 * 1e-2) + t * (0.5 * 1e-4)
      else 0.5 * 1e-4, 0, 0, 0,
    if r < 0.8 then 1 else if r ≤ 1 then (1 - t) * 1 + t * 5e-4 else 5e-4]
lemma blastInitPrim_def (x y : ℝ) : blastInitPrim x y =
    let r := Real.sqrt (x ^ 2 + y ^ 2); let t := (r - 0.8) / (1 - 0.8)
    ![if r < 0.8 then 0.5 * 1e-2 else if r ≤ 1 then (1 - t) * (0.5 * 1e-2) + t * (0.5 * 1e-4)
        else 0.5 * 1e-4, 0, 0, 0,
      if r < 0.8 then 1 else if r ≤ 1 then (1 - t) * 1 + t * 5e-4 else 5e-4] := rfl
@[simp, grind =] lemma blastInitPrim_one (x y : ℝ) : blastInitPrim x y 1 = 0 := rfl
@[simp, grind =] lemma blastInitPrim_two (x y : ℝ) : blastInitPrim x y 2 = 0 := rfl
@[simp, grind =] lemma blastInitPrim_three (x y : ℝ) : blastInitPrim x y 3 = 0 := rfl
/-- Initial 18-component conservative state for `test:2d_blast` (`\gamma = 4/3`). -/
noncomputable def blastInitState (B0 x y : ℝ) : Fin 18 → ℝ := let W := blastInitPrim x y
  fin18OfBlocks (fluidConsOfPrim (4 / 3) W) (fluidConsOfPrim (4 / 3) W) ![B0, 0, 0, 0, 0, 0, 0, 0]
lemma blastInitState_def (B0 x y : ℝ) : blastInitState B0 x y = let W := blastInitPrim x y
    fin18OfBlocks (fluidConsOfPrim (4 / 3) W) (fluidConsOfPrim (4 / 3) W)
      ![B0, 0, 0, 0, 0, 0, 0, 0] := rfl
@[simp, grind =] lemma fluidIonBlock_blastInitState (B0 x y : ℝ) :
    fluidIonBlock (blastInitState B0 x y) = fluidConsOfPrim (4 / 3) (blastInitPrim x y) := by
  rw [blastInitState_def, fluidIonBlock_fin18OfBlocks]
private lemma blastInit_lin_pos {t a b : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (ha : 0 < a) (hb : 0 < b) :
    0 < (1 - t) * a + t * b := by
  rcases eq_or_lt_of_le ht0 with rfl | hpos
  · simpa using ha
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht1) ha.le) (mul_pos hpos hb)
/-- For all `B0, x, y : ℝ`, `blastInitState B0 x y` lies in
`admissiblePlasmaConsSet (4/3) (4/3)`. -/
theorem blastInitState_mem_admissiblePlasmaConsSet (B0 x y : ℝ) :
    blastInitState B0 x y ∈ admissiblePlasmaConsSet (4 / 3) (4 / 3) := by
  have hW : AdmissibleFluidPrim (blastInitPrim x y) := by
    rw [admissibleFluidPrim_iff, fluidVelSq_apply, blastInitPrim_def]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
    set r := Real.sqrt (x ^ 2 + y ^ 2); set t := (r - 0.8) / (1 - 0.8)
    refine ⟨?_, by norm_num, ?_⟩ <;> split_ifs with h1 h2
    · norm_num
    · exact blastInit_lin_pos (div_nonneg (by linarith [not_lt.mp h1]) (by norm_num))
        ((div_le_one (by norm_num)).mpr (by linarith)) (by norm_num) (by norm_num)
    · norm_num
    · norm_num
    · exact blastInit_lin_pos (div_nonneg (by linarith [not_lt.mp h1]) (by norm_num))
        ((div_le_one (by norm_num)).mpr (by linarith)) (by norm_num) (by norm_num)
    · norm_num
  rw [blastInitState_def]; exact fin18OfBlocks_mem_admissiblePlasmaConsSet hW hW
/-! #### 5.2.3 Relativistic two-fluid GEM challenge (`test:2d_gem`, repaired per Erratum E6) -/
/-- Repaired initial ion primitive profile for `test:2d_gem` (`d = 1`, `B_0 = 1`). -/
noncomputable def gemInitRepairedIonPrim (y : ℝ) : Fin 5 → ℝ :=
  let sechSq := (Real.cosh y)⁻¹ ^ 2; let n := sechSq + 0.2
  ![n, 0, 0, (1 / 2 : ℝ) * (sechSq / n), 0.2 + (sechSq / 4) * (5 / (24 * Real.pi))]
lemma gemInitRepairedIonPrim_def : gemInitRepairedIonPrim = fun y ↦
    let sechSq := (Real.cosh y)⁻¹ ^ 2; let n := sechSq + 0.2
    ![n, 0, 0, (1 / 2 : ℝ) * (sechSq / n), 0.2 + (sechSq / 4) * (5 / (24 * Real.pi))] := rfl
@[simp, grind =] lemma gemInitRepairedIonPrim_zero (y : ℝ) :
    gemInitRepairedIonPrim y 0 = (Real.cosh y)⁻¹ ^ 2 + 0.2 := rfl
@[simp, grind =] lemma gemInitRepairedIonPrim_one (y : ℝ) : gemInitRepairedIonPrim y 1 = 0 := rfl
@[simp, grind =] lemma gemInitRepairedIonPrim_two (y : ℝ) : gemInitRepairedIonPrim y 2 = 0 := rfl
@[simp, grind =] lemma gemInitRepairedIonPrim_three (y : ℝ) : gemInitRepairedIonPrim y 3 =
    (1 / 2 : ℝ) * ((Real.cosh y)⁻¹ ^ 2 / ((Real.cosh y)⁻¹ ^ 2 + 0.2)) := rfl
@[simp, grind =] lemma gemInitRepairedIonPrim_four (y : ℝ) : gemInitRepairedIonPrim y 4 =
    0.2 + ((Real.cosh y)⁻¹ ^ 2 / 4) * (5 / (24 * Real.pi)) := rfl
/-- Repaired initial electron primitive profile for `test:2d_gem` (`m_e / m_i = 1 / 25`). -/
noncomputable def gemInitRepairedElectronPrim (y : ℝ) : Fin 5 → ℝ :=
  let Wi := gemInitRepairedIonPrim y; ![(1 / 25 : ℝ) * Wi 0, 0, 0, -Wi 3, Wi 4]
lemma gemInitRepairedElectronPrim_def : gemInitRepairedElectronPrim = fun y ↦
    let Wi := gemInitRepairedIonPrim y; ![(1 / 25 : ℝ) * Wi 0, 0, 0, -Wi 3, Wi 4] := rfl
@[simp, grind =] lemma gemInitRepairedElectronPrim_zero (y : ℝ) :
    gemInitRepairedElectronPrim y 0 = (1 / 25 : ℝ) * gemInitRepairedIonPrim y 0 := rfl
@[simp, grind =] lemma gemInitRepairedElectronPrim_one (y : ℝ) :
    gemInitRepairedElectronPrim y 1 = 0 := rfl
@[simp, grind =] lemma gemInitRepairedElectronPrim_two (y : ℝ) :
    gemInitRepairedElectronPrim y 2 = 0 := rfl
@[simp, grind =] lemma gemInitRepairedElectronPrim_three (y : ℝ) :
    gemInitRepairedElectronPrim y 3 = -gemInitRepairedIonPrim y 3 := rfl
@[simp, grind =] lemma gemInitRepairedElectronPrim_four (y : ℝ) :
    gemInitRepairedElectronPrim y 4 = gemInitRepairedIonPrim y 4 := rfl
/-- Repaired 18-component conservative initial state for `test:2d_gem` (Erratum E6). -/
noncomputable def gemInitRepairedState (ψ0 x y : ℝ) : Fin 18 → ℝ :=
  let Lx := 8 * Real.pi; let Ly := 4 * Real.pi
  let Bx := Real.tanh y -
    ψ0 * (Real.pi / Ly) * Real.cos (Real.pi * x / Lx) * Real.sin (Real.pi * y / Ly)
  let By := ψ0 * (Real.pi / Lx) * Real.sin (Real.pi * x / Lx) * Real.cos (Real.pi * y / Ly)
  fin18OfBlocks (fluidConsOfPrim (4 / 3) (gemInitRepairedIonPrim y))
    (fluidConsOfPrim (4 / 3) (gemInitRepairedElectronPrim y)) ![Bx, By, 0, 0, 0, 0, 0, 0]
lemma gemInitRepairedState_def (ψ0 x y : ℝ) : gemInitRepairedState ψ0 x y =
    let Lx := 8 * Real.pi; let Ly := 4 * Real.pi
    let Bx := Real.tanh y -
      ψ0 * (Real.pi / Ly) * Real.cos (Real.pi * x / Lx) * Real.sin (Real.pi * y / Ly)
    let By := ψ0 * (Real.pi / Lx) * Real.sin (Real.pi * x / Lx) * Real.cos (Real.pi * y / Ly)
    fin18OfBlocks (fluidConsOfPrim (4 / 3) (gemInitRepairedIonPrim y))
      (fluidConsOfPrim (4 / 3) (gemInitRepairedElectronPrim y)) ![Bx, By, 0, 0, 0, 0, 0, 0] := rfl
@[simp, grind =] lemma fluidIonBlock_gemInitRepairedState (ψ0 x y : ℝ) :
    fluidIonBlock (gemInitRepairedState ψ0 x y) =
      fluidConsOfPrim (4 / 3) (gemInitRepairedIonPrim y) := by
  rw [gemInitRepairedState_def, fluidIonBlock_fin18OfBlocks]
/-- For all `\psi_0, x, y : ℝ`, `gemInitRepairedState \psi_0 x y` lies in
`admissiblePlasmaConsSet (4/3) (4/3)`. -/
theorem gemInitRepairedState_mem_admissiblePlasmaConsSet (ψ0 x y : ℝ) :
    gemInitRepairedState ψ0 x y ∈ admissiblePlasmaConsSet (4 / 3) (4 / 3) := by
  set sechSq : ℝ := (Real.cosh y)⁻¹ ^ 2
  have hsech : 0 < sechSq := sq_pos_of_pos (inv_pos.mpr (Real.cosh_pos y))
  have hn : 0 < sechSq + 0.2 := by linarith
  have hvz : ((1 / 2 : ℝ) * (sechSq / (sechSq + 0.2))) ^ 2 < 1 := by
    have h1 := (div_lt_one hn).mpr (by linarith : sechSq < sechSq + 0.2)
    have h0 := div_pos hsech hn; nlinarith
  have hp : 0 < 0.2 + (sechSq / 4) * (5 / (24 * Real.pi)) := add_pos (by norm_num) (mul_pos
    (div_pos hsech (by norm_num)) (div_pos (by norm_num) (mul_pos (by norm_num) Real.pi_pos)))
  have hi : AdmissibleFluidPrim (gemInitRepairedIonPrim y) := by
    rw [admissibleFluidPrim_iff, fluidVelSq_apply, gemInitRepairedIonPrim_zero,
      gemInitRepairedIonPrim_one, gemInitRepairedIonPrim_two, gemInitRepairedIonPrim_three,
      gemInitRepairedIonPrim_four]
    exact ⟨hn, by simpa only [zero_pow (by norm_num : 2 ≠ 0), zero_add, add_zero] using hvz, hp⟩
  have he : AdmissibleFluidPrim (gemInitRepairedElectronPrim y) := by
    rw [admissibleFluidPrim_iff, fluidVelSq_apply, gemInitRepairedElectronPrim_zero,
      gemInitRepairedElectronPrim_one, gemInitRepairedElectronPrim_two,
      gemInitRepairedElectronPrim_three, gemInitRepairedElectronPrim_four,
      gemInitRepairedIonPrim_zero, gemInitRepairedIonPrim_three, gemInitRepairedIonPrim_four]
    exact ⟨mul_pos (by norm_num) hn,
      by simpa only [zero_pow (by norm_num : 2 ≠ 0), zero_add, add_zero, neg_sq] using hvz, hp⟩
  rw [gemInitRepairedState_def]; exact fin18OfBlocks_mem_admissiblePlasmaConsSet hi he
end BenchmarkTests
end Papers.arxiv_2310_09566
