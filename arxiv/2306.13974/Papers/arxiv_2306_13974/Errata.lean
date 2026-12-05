module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rahul Barthwal, T. Raja Sekhar, "On a
   degenerate boundary value problem to relativistic magnetohydrodynamics with a general
   pressure law", arXiv:2306.13974, https://arxiv.org/abs/2306.13974. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Calculus.PlanarPartial
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Topology.NhdsWithin
public import Papers.arxiv_2306_13974.BernoulliBranch
public import Papers.arxiv_2306_13974.CharacteristicDecomp
public import Papers.arxiv_2306_13974.HodographHomogenization
public import Papers.arxiv_2306_13974.HodographReduction
public import Papers.arxiv_2306_13974.InversionMap
public import Papers.arxiv_2306_13974.RelativisticMHD

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.ContinuousOn
import Papers.arxiv_2306_13974.CornerCompatibility
import Papers.arxiv_2306_13974.HodographRegularity
import Papers.arxiv_2306_13974.PicardIteration

/-!
# Counterexamples and Sharp Obstructions for Source Discrepancies

This module formalizes genuine smooth-carrier counterexamples and sharp analytical obstructions
for three discrepancies identified in `arXiv:2306.13974v1`:

1. **Erratum 1** (`erratum_213_216_kappa_nonzero`): Using a smooth radial relativistic magnetized
   source flow on an open disk around `(1, 0)` for `quadraticEOS_magnetized` (`κ₀ = 1/5 ≠ 0`),
   we verify all three conservation laws and irrotationality while proving that both the paper's
   continuity-enthalpy identity `(2.13)` (using `i + H²/γ²` in place of `i`) and the quasilinear
   velocity equation `(2.16)` with magneto-acoustic speed `w` fail strictly at `(1, 0)`, whereas
   the repaired identities with gas enthalpy `i` and fast magnetosonic speed `c_f` hold.
2. **Erratum 2** (`erratum_412_theorem_41_no_c1_solution`): Under all standing assumptions of
   `(4.12)` and first-order compatibility at `B'` (with `â₀ ≡ -1`, `â₁ ≡ 0`, `b̄₀ ≡ 1`), no
   classical `C¹` solution `(W, Z)` to the hodograph BVP `(4.5)` + `(4.11)` exists on any
   neighborhood `δ ∈ (0, δ₀)` because second-order corner compatibility `2 β₂ = -c₂(0) a₀(0)`
   fails (`0 ≠ -c₂(0) < 0`).
3. **Erratum 3** (`erratum_section3_c2_concave_char_vanishing`,
   `erratum_section3_c2_concave_witness`, `erratum_section3_tricomi_cusp_blowup`): Along any `C²`
   positive characteristic `x = ψ(y)` reaching the sonic curve `ϖ̃(y_B) = 1` under `(3.2)`,
   `ϖ̃'(y) → 0` and `b̃₀(y) → 0` as `y → y_B⁻`, contradicting `b̃₀ ≥ ε₀ > 0` in `(3.6)` (realized
   concretely on `ψ(y) = -y²`); conversely, the positive characteristic recovered by the Section
   5.1 hodograph inversion with `b₀(0) > 0` exhibits a Tricomi cusp whose curvature `|d²x/dy²|`
   blows up at exact rate `t⁻¹` as `t → 0⁺`.

All proofs use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2306_13974

open Set Filter Topology
open scoped ContDiff

/-! ### 1. Erratum 1: Radial Magnetized RMHD Source Flow and Failure of `(2.13)` & `(2.16)` -/

private noncomputable def radialMassFlux (eos : EquationOfState) (C ρ : ℝ) : ℝ :=
  baryonDensity eos ρ * lorentzFactor (bernoulliSpeed eos C ρ) * bernoulliSpeed eos C ρ

private lemma hasDerivAt_radialMassFlux (eos : EquationOfState) {C ρ : ℝ}
    (hρ : ρ ∈ Ioo 0 eos.ρMax) (hC : totalEnthalpy eos ρ < C * baryonDensity eos ρ) :
    HasDerivAt (radialMassFlux eos C)
      (baryonDensity eos ρ * lorentzFactor (bernoulliSpeed eos C ρ) /
        (enthalpy eos ρ * bernoulliSpeed eos C ρ) *
        (bernoulliSpeed eos C ρ ^ 2 - fastMagnetosonicSpeedSq eos ρ)) ρ := by
  set n := baryonDensity eos ρ; set q := bernoulliSpeed eos C ρ
  set γ := lorentzFactor q; set i := enthalpy eos ρ
  set H := totalEnthalpy eos ρ; set w2 := magnetoAcousticSpeedSq eos ρ
  have hq_mem := bernoulliSpeed_mem_Ioo eos hρ hC
  have hq2 : q ^ 2 < 1 := by nlinarith [hq_mem.1, hq_mem.2]
  have hq_d := hasDerivAt_bernoulliSpeed eos hρ hC
  refine (((hasDerivAt_baryonDensity eos hρ).fun_mul
    ((hasDerivAt_lorentzFactor hq2).comp ρ hq_d)).fun_mul hq_d).congr_deriv ?_
  have hi_ne := (enthalpy_pos eos hρ).ne'; have hH_ne := (totalEnthalpy_pos eos hρ).ne'
  have hq_ne := hq_mem.1.ne'; have hγ_ne := (lorentzFactor_pos hq2).ne'
  have hγ_sq : γ ^ 2 * q ^ 2 + 1 = γ ^ 2 := by linarith [lorentzFactor_sq_mul_sub hq2]
  have hw_cf : i * w2 = fastMagnetosonicSpeedSq eos ρ * H := by
    rw [enthalpy_mul_magnetoAcousticSpeedSq eos hρ, fastMagnetosonicSpeedSq_def]
    field_simp [hH_ne]; ring
  rw [← mul_div_cancel_right₀ (fastMagnetosonicSpeedSq eos ρ) hH_ne, ← hw_cf]
  change (n / i * γ + n * (γ ^ 3 * q * -(w2 / (H * γ ^ 2 * q)))) * q +
      n * γ * -(w2 / (H * γ ^ 2 * q)) =
    n * γ / (i * q) * (q ^ 2 - i * w2 / H)
  rw [show (n / i * γ + n * (γ ^ 3 * q * -(w2 / (H * γ ^ 2 * q)))) * q +
      n * γ * -(w2 / (H * γ ^ 2 * q)) =
    n * γ * q / i - n * γ * w2 * (γ ^ 2 * q ^ 2 + 1) / (H * γ ^ 2 * q) by ring, hγ_sq]
  field_simp [show i ≠ 0 from hi_ne, show H ≠ 0 from hH_ne,
    show q ≠ 0 from hq_ne, show γ ≠ 0 from hγ_ne]

private lemma contDiffAt_bernoulliSpeed (eos : EquationOfState) {C ρ : ℝ}
    (hρ : ρ ∈ Ioo 0 eos.ρMax) (hC : totalEnthalpy eos ρ < C * baryonDensity eos ρ) :
    ContDiffAt ℝ 2 (bernoulliSpeed eos C) ρ := by
  have hCpos : 0 < C := (mul_pos_iff_of_pos_right (baryonDensity_pos eos ρ)).mp
    (lt_trans (totalEnthalpy_pos eos hρ) hC)
  have hH_cd : ContDiffAt ℝ 2 (fun s ↦ totalEnthalpy eos s / (C * baryonDensity eos s)) ρ := by
    rw [show (fun s ↦ totalEnthalpy eos s / (C * baryonDensity eos s)) =
      fun s ↦ C⁻¹ * (totalEnthalpy eos s / baryonDensity eos s) by ext s; field_simp [hCpos.ne']]
    exact contDiffAt_const.mul (((contDiffOn_totalEnthalpy_div_baryonDensity eos).of_le
      (by norm_num : (2 : WithTop ℕ∞) ≤ 4)).contDiffAt (isOpen_Ioo.mem_nhds hρ))
  have hsq_cd : ContDiffAt ℝ 2 (bernoulliSpeedSq eos C) ρ := by
    rw [show bernoulliSpeedSq eos C =
        fun s ↦ 1 - (totalEnthalpy eos s / (C * baryonDensity eos s)) ^ 2 by
      ext s; exact bernoulliSpeedSq_def ..]
    exact contDiffAt_const.sub (hH_cd.pow 2)
  rw [show bernoulliSpeed eos C = fun s ↦ Real.sqrt (bernoulliSpeedSq eos C s) by
    ext s; exact bernoulliSpeed_def ..]
  exact hsq_cd.sqrt (bernoulliSpeedSq_mem_Ioo eos hρ hC).1.ne'

private lemma contDiffAt_radialMassFlux (eos : EquationOfState) {C ρ : ℝ}
    (hρ : ρ ∈ Ioo 0 eos.ρMax) (hC : totalEnthalpy eos ρ < C * baryonDensity eos ρ) :
    ContDiffAt ℝ 2 (radialMassFlux eos C) ρ := by
  have hq_cd := contDiffAt_bernoulliSpeed eos hρ hC
  have hq_mem := bernoulliSpeed_mem_Ioo eos hρ hC
  exact ((((contDiffOn_baryonDensity eos).of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 4)).contDiffAt
    (isOpen_Ioo.mem_nhds hρ)).mul
    (((contDiffOn_lorentzFactor.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ ∞)).contDiffAt
      (isOpen_Ioo.mem_nhds ⟨by linarith [hq_mem.1], hq_mem.2⟩)).comp ρ hq_cd)).mul hq_cd

private lemma fastMagnetosonicSpeedSq_lt_magnetoAcousticSpeedSq (eos : EquationOfState)
    (hκ : eos.κ₀ ≠ 0) {ρ : ℝ} (hρ : ρ ∈ Ioo 0 eos.ρMax) :
    fastMagnetosonicSpeedSq eos ρ < magnetoAcousticSpeedSq eos ρ := by
  have hi := enthalpy_pos eos hρ
  have hmag : 0 < eos.κ₀ ^ 2 * baryonDensity eos ρ ^ 2 :=
    mul_pos (sq_pos_of_ne_zero hκ) (sq_pos_of_pos (baryonDensity_pos eos ρ))
  rw [fastMagnetosonicSpeedSq_def, show magnetoAcousticSpeedSq eos ρ =
    (enthalpy eos ρ * deriv eos.p ρ + eos.κ₀ ^ 2 * baryonDensity eos ρ ^ 2) / enthalpy eos ρ by
    rw [magnetoAcousticSpeedSq_def]; field_simp [hi.ne']]
  exact div_lt_div_of_pos_left (add_pos (mul_pos hi (eos.p_deriv_pos ρ hρ)) hmag) hi
    (by rw [totalEnthalpy_def]; linarith)

private lemma supersonic_bernoulliSpeed_gt_fastMagnetosonic (eos : EquationOfState)
    (hκ : eos.κ₀ ≠ 0) {ρ : ℝ} (hρ : ρ ∈ Ioo 0 eos.ρMax) :
    let C := sonicConst eos ρ + 1
    totalEnthalpy eos ρ < C * baryonDensity eos ρ ∧
      fastMagnetosonicSpeedSq eos ρ < bernoulliSpeed eos C ρ ^ 2 := by
  intro C; obtain ⟨hCs, hws, -, -⟩ := sonicConst_spec eos hρ
  have hn := baryonDensity_pos eos ρ
  have hC : totalEnthalpy eos ρ < C * baryonDensity eos ρ := by dsimp only [C]; nlinarith
  refine ⟨hC, lt_trans (fastMagnetosonicSpeedSq_lt_magnetoAcousticSpeedSq eos hκ hρ) ?_⟩
  have hq_mem := bernoulliSpeed_mem_Ioo eos hρ hC
  have hw_lt : magnetoAcousticSpeed eos ρ ^ 2 < 1 := by
    rw [magnetoAcousticSpeed_sq eos hρ]; exact magnetoAcousticSpeedSq_lt_one eos hρ
  have hq2 : bernoulliSpeed eos C ρ ^ 2 < 1 := by nlinarith [hq_mem.1, hq_mem.2]
  have hγq_gt : lorentzFactor (magnetoAcousticSpeed eos ρ) <
      lorentzFactor (bernoulliSpeed eos C ρ) := by
    rw [← hws, lorentzFactor_bernoulliSpeed eos hρ hCs, lorentzFactor_bernoulliSpeed eos hρ hC]
    exact div_lt_div_of_pos_right (by dsimp only [C]; nlinarith) (totalEnthalpy_pos eos hρ)
  have hsq_lt : lorentzFactor (magnetoAcousticSpeed eos ρ) ^ 2 <
      lorentzFactor (bernoulliSpeed eos C ρ) ^ 2 := by nlinarith [lorentzFactor_pos hw_lt]
  rw [lorentzFactor_sq hw_lt, lorentzFactor_sq hq2, inv_lt_inv₀ (by linarith) (by linarith),
    magnetoAcousticSpeed_sq eos hρ] at hsq_lt; linarith

private lemma quasilinear_speed_form_eq (γ u v ux uy vx vy c : ℝ) (hc0 : 0 < c) (hc1 : c < 1) :
    let M₁ := γ * u / (c * lorentzFactor c); let M₂ := γ * v / (c * lorentzFactor c)
    (M₁ ^ 2 - 1) * ux + M₁ * M₂ * (vx + uy) + (M₂ ^ 2 - 1) * vy =
      ((1 - c ^ 2) / c ^ 2) * γ ^ 2 * (u ^ 2 * ux + u * v * (vx + uy) + v ^ 2 * vy) -
        (ux + vy) := by
  intro M₁ M₂
  have hc2 : c ^ 2 < 1 := by nlinarith
  have hc2_ne : c ^ 2 ≠ 0 := (sq_pos_of_pos hc0).ne'; have h1mc_ne : 1 - c ^ 2 ≠ 0 := by linarith
  have hγc_sq : lorentzFactor c ^ 2 = (1 - c ^ 2)⁻¹ := lorentzFactor_sq hc2
  have hM (a b : ℝ) : (γ * a / (c * lorentzFactor c)) * (γ * b / (c * lorentzFactor c)) =
      γ ^ 2 * a * b * (1 - c ^ 2) / c ^ 2 := by
    rw [div_mul_div_comm, show (c * lorentzFactor c) * (c * lorentzFactor c) =
      c ^ 2 * lorentzFactor c ^ 2 by ring, hγc_sq]; field_simp [hc2_ne, h1mc_ne]
  dsimp only [M₁, M₂]; rw [sq, sq, hM u u, hM v v, hM u v]; field_simp [hc2_ne]; ring

private lemma radialFlow_isSteadyIrrotationalRMHD (eos : EquationOfState) {C M₀ ε : ℝ}
    {g : ℝ → ℝ} (hε_le : ε ≤ 1 / 2)
    (hprops : ∀ p ∈ Metric.ball ((1 : ℝ), (0 : ℝ)) ε,
      g (M₀ / Real.sqrt (p.1 ^ 2 + p.2 ^ 2)) ∈ Ioo 0 eos.ρMax ∧
      totalEnthalpy eos (g (M₀ / Real.sqrt (p.1 ^ 2 + p.2 ^ 2))) <
        C * baryonDensity eos (g (M₀ / Real.sqrt (p.1 ^ 2 + p.2 ^ 2))) ∧
      radialMassFlux eos C (g (M₀ / Real.sqrt (p.1 ^ 2 + p.2 ^ 2))) =
        M₀ / Real.sqrt (p.1 ^ 2 + p.2 ^ 2) ∧
      ContDiffAt ℝ 2 g (M₀ / Real.sqrt (p.1 ^ 2 + p.2 ^ 2))) :
    let Ω := Metric.ball ((1 : ℝ), (0 : ℝ)) ε
    let ρ : ℝ × ℝ → ℝ := fun p ↦ g (M₀ / Real.sqrt (p.1 ^ 2 + p.2 ^ 2))
    let u : ℝ × ℝ → ℝ := fun p ↦ bernoulliSpeed eos C (ρ p) * p.1 / Real.sqrt (p.1 ^ 2 + p.2 ^ 2)
    let v : ℝ × ℝ → ℝ := fun p ↦ bernoulliSpeed eos C (ρ p) * p.2 / Real.sqrt (p.1 ^ 2 + p.2 ^ 2)
    ContDiffOn ℝ 2 ρ Ω ∧ ContDiffOn ℝ 2 u Ω ∧ ContDiffOn ℝ 2 v Ω ∧
      IsSteadyIrrotationalRMHD eos Ω ρ u v := by
  intro Ω ρ u v
  set rad : ℝ × ℝ → ℝ := fun p ↦ Real.sqrt (p.1 ^ 2 + p.2 ^ 2)
  set qf : ℝ × ℝ → ℝ := fun p ↦ bernoulliSpeed eos C (ρ p)
  have hΩ_open : IsOpen Ω := Metric.isOpen_ball
  have hsq_pos : ∀ p ∈ Ω, 0 < p.1 ^ 2 + p.2 ^ 2 := fun p hp ↦ by
    have h1 : dist p.1 (1 : ℝ) < 1 / 2 :=
      lt_of_le_of_lt (by rw [Prod.dist_eq]; exact le_max_left _ _)
        (lt_of_lt_of_le (Metric.mem_ball.mp hp) hε_le)
    rw [Real.dist_eq, abs_lt] at h1; nlinarith [sq_nonneg p.2]
  have hrad_pos : ∀ p ∈ Ω, 0 < rad p := fun p hp ↦ Real.sqrt_pos.mpr (hsq_pos p hp)
  have hrad_cd : ContDiffOn ℝ 2 rad Ω := fun p hp ↦
    (((contDiffAt_fst.pow 2).add (contDiffAt_snd.pow 2)).sqrt (hsq_pos p hp).ne').contDiffWithinAt
  have hρ_cd : ContDiffOn ℝ 2 ρ Ω := fun p hp ↦
    ((hprops p hp).2.2.2.comp p ((contDiffOn_const.div hrad_cd fun q hq ↦
      (hrad_pos q hq).ne').contDiffAt (hΩ_open.mem_nhds hp))).contDiffWithinAt
  have hqf_cd : ContDiffOn ℝ 2 qf Ω := fun p hp ↦
    ((contDiffAt_bernoulliSpeed eos (hprops p hp).1 (hprops p hp).2.1).comp p
      (hρ_cd.contDiffAt (hΩ_open.mem_nhds hp))).contDiffWithinAt
  have hu_cd : ContDiffOn ℝ 2 u Ω :=
    (hqf_cd.mul contDiffOn_fst).div hrad_cd fun p hp ↦ (hrad_pos p hp).ne'
  have hv_cd : ContDiffOn ℝ 2 v Ω :=
    (hqf_cd.mul contDiffOn_snd).div hrad_cd fun p hp ↦ (hrad_pos p hp).ne'
  have hsq_eq : ∀ p ∈ Ω, u p ^ 2 + v p ^ 2 = qf p ^ 2 := fun p hp ↦ by
    dsimp only [u, v, qf]
    rw [div_pow, div_pow, ← add_div, Real.sq_sqrt (hsq_pos p hp).le]
    field_simp [(hsq_pos p hp).ne']
  have hsqrt_uv : ∀ p ∈ Ω, Real.sqrt (u p ^ 2 + v p ^ 2) = qf p := fun p hp ↦ by
    rw [hsq_eq p hp,
      Real.sqrt_sq (bernoulliSpeed_mem_Ioo eos (hprops p hp).1 (hprops p hp).2.1).1.le]
  have hrad_fst : ∀ p ∈ Ω, partialFst rad p = p.1 / rad p := fun p hp ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ x ^ 2 + p.2 ^ 2) (2 * p.1) p.1 := by
      simpa using (hasDerivAt_pow 2 p.1).fun_add (hasDerivAt_const p.1 (p.2 ^ 2))
    rw [partialFst_def, (h1.sqrt (hsq_pos p hp).ne').deriv]; dsimp only [rad]
    field_simp [(hrad_pos p hp).ne']
  have hrad_snd : ∀ p ∈ Ω, partialSnd rad p = p.2 / rad p := fun p hp ↦ by
    have h1 : HasDerivAt (fun y : ℝ ↦ p.1 ^ 2 + y ^ 2) (2 * p.2) p.2 := by
      simpa using (hasDerivAt_const p.2 (p.1 ^ 2)).fun_add (hasDerivAt_pow 2 p.2)
    rw [partialSnd_def, (h1.sqrt (hsq_pos p hp).ne').deriv]; dsimp only [rad]
    field_simp [(hrad_pos p hp).ne']
  have hirrot : ∀ p ∈ Ω, partialSnd u p = partialFst v p := fun p hp ↦ by
    set φ : ℝ → ℝ := fun r ↦ bernoulliSpeed eos C (g (M₀ / r)) / r
    have hφ_d : DifferentiableAt ℝ φ (rad p) :=
      (((contDiffAt_bernoulliSpeed eos (hprops p hp).1 (hprops p hp).2.1).comp (rad p)
        ((hprops p hp).2.2.2.comp (rad p)
          (contDiffAt_const.div contDiffAt_id (hrad_pos p hp).ne'))).div
        contDiffAt_id (hrad_pos p hp).ne').differentiableAt (by norm_num)
    have hrf := hrad_cd.differentiableAt_fst hΩ_open (by norm_num) hp
    have hrs := hrad_cd.differentiableAt_snd hΩ_open (by norm_num) hp
    have hφs : DifferentiableAt ℝ (fun y ↦ φ (rad (p.1, y))) p.2 :=
      show DifferentiableAt ℝ (φ ∘ fun y ↦ rad (p.1, y)) p.2 from hφ_d.comp p.2 hrs
    have hφf : DifferentiableAt ℝ (fun x ↦ φ (rad (x, p.2))) p.1 :=
      show DifferentiableAt ℝ (φ ∘ fun x ↦ rad (x, p.2)) p.1 from hφ_d.comp p.1 hrf
    rw [show u = fun q ↦ φ (rad q) * q.1 by ext q; dsimp only [u, φ, qf, ρ, rad]; ring,
      show v = fun q ↦ φ (rad q) * q.2 by ext q; dsimp only [v, φ, qf, ρ, rad]; ring,
      partialSnd_mul hφs (differentiableAt_const p.1),
      partialFst_mul hφf (differentiableAt_const p.2),
      partialSnd_comp_scalar hφ_d hrs, partialFst_comp_scalar hφ_d hrf,
      partialSnd_fst, partialFst_snd, hrad_fst p hp, hrad_snd p hp]; ring
  set Jx : ℝ × ℝ → ℝ := fun x ↦ baryonDensity eos (ρ x) *
    lorentzFactor (Real.sqrt (u x ^ 2 + v x ^ 2)) * u x
  set Jy : ℝ × ℝ → ℝ := fun x ↦ baryonDensity eos (ρ x) *
    lorentzFactor (Real.sqrt (u x ^ 2 + v x ^ 2)) * v x
  have hJ_rat : ∀ (p : ℝ × ℝ), p ∈ Ω → ∀ c : ℝ,
      baryonDensity eos (ρ p) * lorentzFactor (qf p) * (qf p * c / rad p) =
        M₀ * c / (p.1 ^ 2 + p.2 ^ 2) := fun p hp c ↦ by
    have hGeq : baryonDensity eos (ρ p) * lorentzFactor (qf p) * qf p = M₀ / rad p :=
      (hprops p hp).2.2.1
    rw [← Real.sq_sqrt (hsq_pos p hp).le]; change _ = M₀ * c / rad p ^ 2
    rw [show baryonDensity eos (ρ p) * lorentzFactor (qf p) * (qf p * c / rad p) =
      (baryonDensity eos (ρ p) * lorentzFactor (qf p) * qf p) * c / rad p by ring, hGeq]
    field_simp [(hrad_pos p hp).ne']
  have hJx_rat : EqOn Jx (fun p ↦ M₀ * p.1 / (p.1 ^ 2 + p.2 ^ 2)) Ω := fun p hp ↦ by
    dsimp only [Jx]; rw [hsqrt_uv p hp]; exact hJ_rat p hp p.1
  have hJy_rat : EqOn Jy (fun p ↦ M₀ * p.2 / (p.1 ^ 2 + p.2 ^ 2)) Ω := fun p hp ↦ by
    dsimp only [Jy]; rw [hsqrt_uv p hp]; exact hJ_rat p hp p.2
  have hmass : ∀ p ∈ Ω, partialFst Jx p + partialSnd Jy p = 0 := fun p hp ↦ by
    rw [partialFst_congrOn hΩ_open hp hJx_rat, partialSnd_congrOn hΩ_open hp hJy_rat]
    have hne := (hsq_pos p hp).ne'
    have hx_d : HasDerivAt (fun x ↦ M₀ * x / (x ^ 2 + p.2 ^ 2))
        ((M₀ * 1 * (p.1 ^ 2 + p.2 ^ 2) - M₀ * p.1 * (2 * p.1 ^ 1 + 0)) /
          (p.1 ^ 2 + p.2 ^ 2) ^ 2) p.1 := by
      simpa only [id_eq, Nat.cast_ofNat, Nat.reduceSub] using
        ((hasDerivAt_id p.1).const_mul M₀).fun_div
          ((hasDerivAt_pow 2 p.1).fun_add (hasDerivAt_const p.1 (p.2 ^ 2))) hne
    have hy_d : HasDerivAt (fun y ↦ M₀ * y / (p.1 ^ 2 + y ^ 2))
        ((M₀ * 1 * (p.1 ^ 2 + p.2 ^ 2) - M₀ * p.2 * (0 + 2 * p.2 ^ 1)) /
          (p.1 ^ 2 + p.2 ^ 2) ^ 2) p.2 := by
      simpa only [id_eq, Nat.cast_ofNat, Nat.reduceSub] using
        ((hasDerivAt_id p.2).const_mul M₀).fun_div
          ((hasDerivAt_const p.2 (p.1 ^ 2)).fun_add (hasDerivAt_pow 2 p.2)) hne
    rw [partialFst_def, partialSnd_def]; dsimp only; rw [hx_d.deriv, hy_d.deriv]
    field_simp [hne]; ring
  have hJx_cd : ContDiffOn ℝ 1 Jx Ω :=
    ((contDiffOn_const.mul contDiffOn_fst).div ((contDiffOn_fst.pow 2).add (contDiffOn_snd.pow 2))
      fun x hx ↦ (hsq_pos x hx).ne').congr fun _ hx ↦ hJx_rat hx
  have hJy_cd : ContDiffOn ℝ 1 Jy Ω :=
    ((contDiffOn_const.mul contDiffOn_snd).div ((contDiffOn_fst.pow 2).add (contDiffOn_snd.pow 2))
      fun x hx ↦ (hsq_pos x hx).ne').congr fun _ hx ↦ hJy_rat hx
  have hp_cd : ContDiffOn ℝ 1 (fun x ↦ totalPressure eos (ρ x)) Ω :=
    ((contDiffOn_totalPressure eos).of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 4)).comp
      (hρ_cd.of_le (by norm_num)) fun x hx ↦ (hprops x hx).1
  have hHγ : ∀ x ∈ Ω, totalEnthalpy eos (ρ x) * lorentzFactor (qf x) =
      C * baryonDensity eos (ρ x) := fun x hx ↦ by
    dsimp only [qf, ρ]; rw [lorentzFactor_bernoulliSpeed eos (hprops x hx).1 (hprops x hx).2.1]
    exact mul_div_cancel₀ _ (totalEnthalpy_pos eos (hprops x hx).1).ne'
  have hu1 := hu_cd.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
  have hv1 := hv_cd.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
  have hρ1 := hρ_cd.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
  have hq1 := hqf_cd.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
  have hmom_step : ∀ p ∈ Ω,
      (partialFst (fun x ↦ totalEnthalpy eos (ρ x) *
            lorentzFactor (Real.sqrt (u x ^ 2 + v x ^ 2)) ^ 2 * u x ^ 2 +
            totalPressure eos (ρ x)) p +
          partialSnd (fun x ↦ totalEnthalpy eos (ρ x) *
            lorentzFactor (Real.sqrt (u x ^ 2 + v x ^ 2)) ^ 2 * u x * v x) p = 0) ∧
      (partialFst (fun x ↦ totalEnthalpy eos (ρ x) *
            lorentzFactor (Real.sqrt (u x ^ 2 + v x ^ 2)) ^ 2 * u x * v x) p +
          partialSnd (fun x ↦ totalEnthalpy eos (ρ x) *
            lorentzFactor (Real.sqrt (u x ^ 2 + v x ^ 2)) ^ 2 * v x ^ 2 +
            totalPressure eos (ρ x)) p = 0) := fun p hp ↦ by
    have hpt_d := hasDerivAt_totalPressure eos (hprops p hp).1
    have hq_d := hasDerivAt_bernoulliSpeed eos (hprops p hp).1 (hprops p hp).2.1
    have hρf := hρ1.differentiableAt_fst hΩ_open le_rfl hp
    have hρs := hρ1.differentiableAt_snd hΩ_open le_rfl hp
    have huf := hu1.differentiableAt_fst hΩ_open le_rfl hp
    have hvf := hv1.differentiableAt_fst hΩ_open le_rfl hp
    have hus := hu1.differentiableAt_snd hΩ_open le_rfl hp
    have hvs := hv1.differentiableAt_snd hΩ_open le_rfl hp
    have hq2_fst : u p * partialFst u p + v p * partialFst v p = qf p * partialFst qf p := by
      have h := partialFst_congrOn hΩ_open hp hsq_eq
      rw [partialFst_add (huf.pow 2) (hvf.pow 2), partialFst_pow 2 huf, partialFst_pow 2 hvf,
        partialFst_pow 2 (hq1.differentiableAt_fst hΩ_open le_rfl hp)] at h
      simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one] at h; linarith
    have hq2_snd : u p * partialSnd u p + v p * partialSnd v p = qf p * partialSnd qf p := by
      have h := partialSnd_congrOn hΩ_open hp hsq_eq
      rw [partialSnd_add (hus.pow 2) (hvs.pow 2), partialSnd_pow 2 hus, partialSnd_pow 2 hvs,
        partialSnd_pow 2 (hq1.differentiableAt_snd hΩ_open le_rfl hp)] at h
      simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one] at h; linarith
    have hqp_mem := bernoulliSpeed_mem_Ioo eos (hprops p hp).1 (hprops p hp).2.1
    have hH_ne : totalEnthalpy eos (ρ p) ≠ 0 := (totalEnthalpy_pos eos (hprops p hp).1).ne'
    have hγ_ne : lorentzFactor (qf p) ≠ 0 :=
      (lorentzFactor_pos (by nlinarith [hqp_mem.1, hqp_mem.2])).ne'
    have hq_ne : qf p ≠ 0 := hqp_mem.1.ne'
    have hCnp : C * baryonDensity eos (ρ p) * lorentzFactor (qf p) =
        totalEnthalpy eos (ρ p) * lorentzFactor (qf p) ^ 2 := by
      linear_combination -lorentzFactor (qf p) * hHγ p hp
    have hJx_p : Jx p = baryonDensity eos (ρ p) * lorentzFactor (qf p) * u p := by
      dsimp only [Jx]; rw [hsqrt_uv p hp]
    have hJy_p : Jy p = baryonDensity eos (ρ p) * lorentzFactor (qf p) * v p := by
      dsimp only [Jy]; rw [hsqrt_uv p hp]
    have hcanc (x : ℝ) : totalEnthalpy eos (ρ p) * lorentzFactor (qf p) ^ 2 *
        (qf p * (-(magnetoAcousticSpeedSq eos (ρ p) /
          (totalEnthalpy eos (ρ p) * lorentzFactor (qf p) ^ 2 * qf p)) * x)) =
        -(magnetoAcousticSpeedSq eos (ρ p) * x) := by
      field_simp [hH_ne, hγ_ne, hq_ne]
    constructor
    · have h1 : EqOn (fun x ↦ totalEnthalpy eos (ρ x) *
            lorentzFactor (Real.sqrt (u x ^ 2 + v x ^ 2)) ^ 2 * u x ^ 2 +
            totalPressure eos (ρ x)) (fun x ↦ C * (Jx x * u x) + totalPressure eos (ρ x)) Ω :=
        fun x hx ↦ by dsimp only [Jx]; rw [hsqrt_uv x hx]
                      linear_combination lorentzFactor (qf x) * u x ^ 2 * hHγ x hx
      have h2 : EqOn (fun x ↦ totalEnthalpy eos (ρ x) *
            lorentzFactor (Real.sqrt (u x ^ 2 + v x ^ 2)) ^ 2 * u x * v x)
          (fun x ↦ C * (Jy x * u x)) Ω := fun x hx ↦ by
        dsimp only [Jy]; rw [hsqrt_uv x hx]
        linear_combination lorentzFactor (qf x) * u x * v x * hHγ x hx
      rw [partialFst_congrOn hΩ_open hp h1, partialSnd_congrOn hΩ_open hp h2,
        partialFst_add ((contDiffOn_const.mul (hJx_cd.mul hu1)).differentiableAt_fst
          hΩ_open le_rfl hp) (hp_cd.differentiableAt_fst hΩ_open le_rfl hp),
        show (fun x ↦ C * (Jx x * u x)) = fun x ↦ C • (Jx x * u x) by rfl,
        show (fun x ↦ C * (Jy x * u x)) = fun x ↦ C • (Jy x * u x) by rfl,
        partialFst_const_smul, partialSnd_const_smul, smul_eq_mul, smul_eq_mul,
        hJx_cd.partialFst_mul hu1 hΩ_open hp, hJy_cd.partialSnd_mul hu1 hΩ_open hp,
        partialFst_comp_scalar hpt_d.differentiableAt hρf, hpt_d.deriv, hJx_p, hJy_p]
      rw [show C * (partialFst Jx p * u p +
            baryonDensity eos (ρ p) * lorentzFactor (qf p) * u p * partialFst u p) +
          magnetoAcousticSpeedSq eos (ρ p) * partialFst ρ p +
          C * (partialSnd Jy p * u p +
            baryonDensity eos (ρ p) * lorentzFactor (qf p) * v p * partialSnd u p) =
          C * u p * (partialFst Jx p + partialSnd Jy p) +
          (C * baryonDensity eos (ρ p) * lorentzFactor (qf p)) *
            (u p * partialFst u p + v p * partialFst v p) +
          magnetoAcousticSpeedSq eos (ρ p) * partialFst ρ p by rw [hirrot p hp]; ring,
        hmass p hp, mul_zero, zero_add, hCnp, hq2_fst,
        partialFst_comp_scalar hq_d.differentiableAt hρf, hq_d.deriv, hcanc, neg_add_cancel]
    · have h1 : EqOn (fun x ↦ totalEnthalpy eos (ρ x) *
            lorentzFactor (Real.sqrt (u x ^ 2 + v x ^ 2)) ^ 2 * u x * v x)
          (fun x ↦ C * (Jx x * v x)) Ω := fun x hx ↦ by
        dsimp only [Jx]; rw [hsqrt_uv x hx]
        linear_combination lorentzFactor (qf x) * u x * v x * hHγ x hx
      have h2 : EqOn (fun x ↦ totalEnthalpy eos (ρ x) *
            lorentzFactor (Real.sqrt (u x ^ 2 + v x ^ 2)) ^ 2 * v x ^ 2 +
            totalPressure eos (ρ x)) (fun x ↦ C * (Jy x * v x) + totalPressure eos (ρ x)) Ω :=
        fun x hx ↦ by dsimp only [Jy]; rw [hsqrt_uv x hx]
                      linear_combination lorentzFactor (qf x) * v x ^ 2 * hHγ x hx
      rw [partialFst_congrOn hΩ_open hp h1, partialSnd_congrOn hΩ_open hp h2,
        partialSnd_add ((contDiffOn_const.mul (hJy_cd.mul hv1)).differentiableAt_snd
          hΩ_open le_rfl hp) (hp_cd.differentiableAt_snd hΩ_open le_rfl hp),
        show (fun x ↦ C * (Jx x * v x)) = fun x ↦ C • (Jx x * v x) by rfl,
        show (fun x ↦ C * (Jy x * v x)) = fun x ↦ C • (Jy x * v x) by rfl,
        partialFst_const_smul, partialSnd_const_smul, smul_eq_mul, smul_eq_mul,
        hJx_cd.partialFst_mul hv1 hΩ_open hp, hJy_cd.partialSnd_mul hv1 hΩ_open hp,
        partialSnd_comp_scalar hpt_d.differentiableAt hρs, hpt_d.deriv, hJx_p, hJy_p]
      rw [show C * (partialFst Jx p * v p +
            baryonDensity eos (ρ p) * lorentzFactor (qf p) * u p * partialFst v p) +
          (C * (partialSnd Jy p * v p +
            baryonDensity eos (ρ p) * lorentzFactor (qf p) * v p * partialSnd v p) +
          magnetoAcousticSpeedSq eos (ρ p) * partialSnd ρ p) =
          C * v p * (partialFst Jx p + partialSnd Jy p) +
          (C * baryonDensity eos (ρ p) * lorentzFactor (qf p)) *
            (u p * partialSnd u p + v p * partialSnd v p) +
          magnetoAcousticSpeedSq eos (ρ p) * partialSnd ρ p by rw [hirrot p hp]; ring,
        hmass p hp, mul_zero, zero_add, hCnp, hq2_snd,
        partialSnd_comp_scalar hq_d.differentiableAt hρs, hq_d.deriv, hcanc, neg_add_cancel]
  exact ⟨hρ_cd, hu_cd, hv_cd,
    { contDiffOn_ρ := hρ1, contDiffOn_u := hu1, contDiffOn_v := hv1,
      ρ_mem := fun p hp ↦ (hprops p hp).1,
      speed_sq_mem := fun p hp ↦ by
        rw [hsq_eq p hp]; have hm := bernoulliSpeed_mem_Ioo eos (hprops p hp).1 (hprops p hp).2.1
        exact ⟨sq_pos_of_pos hm.1, by nlinarith [hm.1, hm.2]⟩,
      irrotational := hirrot, mass_conservation := hmass,
      momentum_x := fun p hp ↦ (hmom_step p hp).1, momentum_y := fun p hp ↦ (hmom_step p hp).2 }⟩

/-- **Erratum 1 counterexample**: For `quadraticEOS_magnetized` (`κ₀ = 1/5 ≠ 0`), there exists a
genuine `C²` steady irrotational relativistic MHD flow `(ρ, u, v)` on an open disk `Ω` around
`p₀ = (1, 0)` (a radial relativistic source flow) such that at `p₀ = (1, 0)`:
1. `(γ u)_x + (γ v)_y ≠ 0`,
2. the paper's eq. `(2.13)` with total enthalpy `i + κ₀² n²` fails strictly while the exact
   continuity-enthalpy identity with gas enthalpy `i` holds, and
3. the paper's quasilinear eq. `(2.16)` with magneto-acoustic speed `w` fails strictly while the
   repaired quasilinear equation with fast magnetosonic speed `c_f` holds. -/
theorem erratum_213_216_kappa_nonzero :
    let eos := quadraticEOS_magnetized
    ∃ (ε : ℝ) (ρ u v : ℝ × ℝ → ℝ),
      0 < ε ∧
      let Ω := Metric.ball ((1 : ℝ), (0 : ℝ)) ε
      ContDiffOn ℝ 2 ρ Ω ∧ ContDiffOn ℝ 2 u Ω ∧ ContDiffOn ℝ 2 v Ω ∧
      IsSteadyIrrotationalRMHD eos Ω ρ u v ∧
      let p₀ : ℝ × ℝ := (1, 0)
      let γf := fun x ↦ lorentzFactor (Real.sqrt (u x ^ 2 + v x ^ 2))
      let γ₀ := γf p₀
      let w := magnetoAcousticSpeed eos (ρ p₀)
      let cf := fastMagnetosonicSpeed eos (ρ p₀)
      let M₁w := γ₀ * u p₀ / (w * lorentzFactor w)
      let M₂w := γ₀ * v p₀ / (w * lorentzFactor w)
      let M₁f := γ₀ * u p₀ / (cf * lorentzFactor cf)
      let M₂f := γ₀ * v p₀ / (cf * lorentzFactor cf)
      (partialFst (fun x ↦ γf x * u x) p₀ + partialSnd (fun x ↦ γf x * v x) p₀ ≠ 0) ∧
      (totalEnthalpy eos (ρ p₀) *
          (partialFst (fun x ↦ γf x * u x) p₀ + partialSnd (fun x ↦ γf x * v x) p₀) ≠
        -(γ₀ * u p₀ * partialFst ρ p₀ + γ₀ * v p₀ * partialSnd ρ p₀)) ∧
      (enthalpy eos (ρ p₀) *
          (partialFst (fun x ↦ γf x * u x) p₀ + partialSnd (fun x ↦ γf x * v x) p₀) =
        -(γ₀ * u p₀ * partialFst ρ p₀ + γ₀ * v p₀ * partialSnd ρ p₀)) ∧
      ((M₁w ^ 2 - 1) * partialFst u p₀ + M₁w * M₂w * (partialFst v p₀ + partialSnd u p₀) +
          (M₂w ^ 2 - 1) * partialSnd v p₀ ≠ 0) ∧
      ((M₁f ^ 2 - 1) * partialFst u p₀ + M₁f * M₂f * (partialFst v p₀ + partialSnd u p₀) +
          (M₂f ^ 2 - 1) * partialSnd v p₀ = 0) := by
  intro eos
  have hκ : eos.κ₀ ≠ 0 := by
    dsimp only [eos]; rw [quadraticEOS_magnetized_def, quadraticEOS_κ₀]; norm_num
  set ρ₀ : ℝ := 1 / 2
  have hρ₀ : ρ₀ ∈ Ioo 0 eos.ρMax := by
    dsimp only [eos]; rw [quadraticEOS_magnetized_def, quadraticEOS_ρMax]; norm_num [ρ₀]
  set C : ℝ := sonicConst eos ρ₀ + 1
  obtain ⟨hC₀, hcf_lt_q₀⟩ := supersonic_bernoulliSpeed_gt_fastMagnetosonic eos hκ hρ₀
  have hq₀_mem := bernoulliSpeed_mem_Ioo eos hρ₀ hC₀
  have hq₀2 : bernoulliSpeed eos C ρ₀ ^ 2 < 1 := by nlinarith [hq₀_mem.1, hq₀_mem.2]
  set G : ℝ → ℝ := radialMassFlux eos C; set M₀ : ℝ := G ρ₀
  have hM₀_pos : 0 < M₀ :=
    mul_pos (mul_pos (baryonDensity_pos eos ρ₀) (lorentzFactor_pos hq₀2)) hq₀_mem.1
  set G'₀ : ℝ := baryonDensity eos ρ₀ * lorentzFactor (bernoulliSpeed eos C ρ₀) /
    (enthalpy eos ρ₀ * bernoulliSpeed eos C ρ₀) *
    (bernoulliSpeed eos C ρ₀ ^ 2 - fastMagnetosonicSpeedSq eos ρ₀)
  have hG'₀_pos : 0 < G'₀ := mul_pos (div_pos
    (mul_pos (baryonDensity_pos eos ρ₀) (lorentzFactor_pos hq₀2))
    (mul_pos (enthalpy_pos eos hρ₀) hq₀_mem.1)) (sub_pos.mpr hcf_lt_q₀)
  have hG_cd : ContDiffAt ℝ 2 G ρ₀ := contDiffAt_radialMassFlux eos hρ₀ hC₀
  have hG_fd := (hasDerivAt_radialMassFlux eos hρ₀ hC₀).hasFDerivAt_equiv hG'₀_pos.ne'
  have h2ne : (2 : WithTop ℕ∞) ≠ 0 := by norm_num
  set g : ℝ → ℝ := hG_cd.localInverse hG_fd h2ne
  have hg_M₀ : g M₀ = ρ₀ := hG_cd.localInverse_apply_image hG_fd h2ne
  have hg_cd : ContDiffAt ℝ 2 g M₀ := hG_cd.to_localInverse hG_fd h2ne
  have hg_rinv : ∀ᶠ s in 𝓝 M₀, G (g s) = s :=
    (hG_cd.hasStrictFDerivAt hG_fd h2ne).eventually_right_inverse
  have hg_tend : Tendsto g (𝓝 M₀) (𝓝 ρ₀) := hg_M₀ ▸ hg_cd.continuousAt.tendsto
  have hgood_M : ∀ᶠ s in 𝓝 M₀, g s ∈ Ioo 0 eos.ρMax ∧
      totalEnthalpy eos (g s) < C * baryonDensity eos (g s) ∧ G (g s) = s ∧ ContDiffAt ℝ 2 g s :=
    (((hg_tend.eventually (isOpen_Ioo.mem_nhds hρ₀)).and
      (hg_tend.eventually (((contDiffOn_totalEnthalpy eos).continuousOn.continuousAt
        (isOpen_Ioo.mem_nhds hρ₀)).eventually_lt (continuousAt_const.mul
          ((contDiffOn_baryonDensity eos).continuousOn.continuousAt
            (isOpen_Ioo.mem_nhds hρ₀))) hC₀))).and
      (hg_rinv.and (hg_cd.eventually (by norm_num)))).mono
      fun _ ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ ↦ ⟨h1, h2, h3, h4⟩
  set p₀ : ℝ × ℝ := (1, 0)
  have hMrad_cont : ContinuousAt (fun p : ℝ × ℝ ↦ M₀ / Real.sqrt (p.1 ^ 2 + p.2 ^ 2)) p₀ :=
    continuousAt_const.div
      (Real.continuous_sqrt.comp ((continuous_fst.pow 2).add (continuous_snd.pow 2))).continuousAt
      (by simp [p₀])
  have hMrad_p₀ : M₀ / Real.sqrt (p₀.1 ^ 2 + p₀.2 ^ 2) = M₀ := by simp [p₀]
  obtain ⟨ε₀, hε₀_pos, hball₀⟩ := Metric.eventually_nhds_iff.mp
    (hMrad_cont.tendsto.eventually (hMrad_p₀ ▸ hgood_M))
  set ε : ℝ := min ε₀ (1 / 2 : ℝ); set Ω : Set (ℝ × ℝ) := Metric.ball p₀ ε
  have hε_pos : 0 < ε := lt_min hε₀_pos (by norm_num)
  obtain ⟨hρ_cd, hu_cd, hv_cd, hsol⟩ := radialFlow_isSteadyIrrotationalRMHD eos (min_le_right _ _)
    fun p hp ↦ hball₀ (lt_of_lt_of_le (Metric.mem_ball.mp hp) (min_le_left _ _))
  set ρ : ℝ × ℝ → ℝ := fun p ↦ g (M₀ / Real.sqrt (p.1 ^ 2 + p.2 ^ 2))
  set u : ℝ × ℝ → ℝ := fun p ↦ bernoulliSpeed eos C (ρ p) * p.1 / Real.sqrt (p.1 ^ 2 + p.2 ^ 2)
  set v : ℝ × ℝ → ℝ := fun p ↦ bernoulliSpeed eos C (ρ p) * p.2 / Real.sqrt (p.1 ^ 2 + p.2 ^ 2)
  have hΩ_open : IsOpen Ω := Metric.isOpen_ball
  have hp₀_mem : p₀ ∈ Ω := Metric.mem_ball_self hε_pos
  have hρ_p₀ : ρ p₀ = ρ₀ := by dsimp only [ρ]; rw [hMrad_p₀, hg_M₀]
  have hu_p₀ : u p₀ = bernoulliSpeed eos C ρ₀ := by dsimp only [u]; rw [hρ_p₀]; simp [p₀]
  have hv_p₀ : v p₀ = 0 := by dsimp only [v]; simp [p₀]
  have hg_d : HasDerivAt g G'₀⁻¹ M₀ :=
    (by rw [hg_M₀]; exact hasDerivAt_radialMassFlux eos hρ₀ hC₀ :
      HasDerivAt G G'₀ (g M₀)).of_local_left_inverse hg_cd.continuousAt hG'₀_pos.ne' hg_rinv
  have hg_at : HasDerivAt g G'₀⁻¹ (M₀ / Real.sqrt ((1 : ℝ) ^ 2 + (0 : ℝ) ^ 2)) := by
    simpa using hg_d
  have hρ_fst_p₀ : partialFst ρ p₀ = -M₀ * G'₀⁻¹ := by
    have hr : HasDerivAt (fun x : ℝ ↦ Real.sqrt (x ^ 2 + (0 : ℝ) ^ 2)) 1 1 :=
      (((hasDerivAt_pow 2 (1 : ℝ)).fun_add (hasDerivAt_const (1 : ℝ) ((0 : ℝ) ^ 2))).sqrt
        (by norm_num)).congr_deriv (by norm_num)
    have h1 : HasDerivAt (fun x : ℝ ↦ M₀ / Real.sqrt (x ^ 2 + (0 : ℝ) ^ 2)) (-M₀) 1 :=
      ((hasDerivAt_const (1 : ℝ) M₀).fun_div hr (by norm_num)).congr_deriv (by norm_num)
    rw [partialFst_def]; dsimp only [ρ, p₀]
    change deriv (g ∘ fun x : ℝ ↦ M₀ / Real.sqrt (x ^ 2 + (0 : ℝ) ^ 2)) 1 = -M₀ * G'₀⁻¹
    rw [(hg_at.comp 1 h1).deriv]; ring
  have hρ_snd_p₀ : partialSnd ρ p₀ = 0 := by
    have hr : HasDerivAt (fun y : ℝ ↦ Real.sqrt ((1 : ℝ) ^ 2 + y ^ 2)) 0 0 :=
      (((hasDerivAt_const (0 : ℝ) ((1 : ℝ) ^ 2)).fun_add (hasDerivAt_pow 2 (0 : ℝ))).sqrt
        (by norm_num)).congr_deriv (by norm_num)
    have h1 : HasDerivAt (fun y : ℝ ↦ M₀ / Real.sqrt ((1 : ℝ) ^ 2 + y ^ 2)) 0 0 :=
      ((hasDerivAt_const (0 : ℝ) M₀).fun_div hr (by norm_num)).congr_deriv (by norm_num)
    rw [partialSnd_def]; dsimp only [ρ, p₀]
    change deriv (g ∘ fun y : ℝ ↦ M₀ / Real.sqrt ((1 : ℝ) ^ 2 + y ^ 2)) 0 = 0
    rw [(hg_at.comp 0 h1).deriv, mul_zero]
  set γf := fun x ↦ lorentzFactor (Real.sqrt (u x ^ 2 + v x ^ 2))
  have hγ₀_pos : 0 < γf p₀ := by
    dsimp only [γf]; rw [hu_p₀, hv_p₀, zero_pow two_ne_zero, add_zero, Real.sqrt_sq hq₀_mem.1.le]
    exact lorentzFactor_pos hq₀2
  have hexact := exact_continuity_enthalpy_eq hΩ_open hsol hp₀_mem
  have hrhs_pos : 0 < -(γf p₀ * u p₀ * partialFst ρ p₀ + γf p₀ * v p₀ * partialSnd ρ p₀) := by
    rw [hu_p₀, hv_p₀, hρ_fst_p₀, hρ_snd_p₀, show -(γf p₀ * bernoulliSpeed eos C ρ₀ * (-M₀ * G'₀⁻¹) +
      γf p₀ * 0 * 0) = γf p₀ * bernoulliSpeed eos C ρ₀ * M₀ * G'₀⁻¹ by ring]
    exact mul_pos (mul_pos (mul_pos hγ₀_pos hq₀_mem.1) hM₀_pos) (inv_pos.mpr hG'₀_pos)
  have hdiv_pos : 0 < partialFst (fun x ↦ γf x * u x) p₀ + partialSnd (fun x ↦ γf x * v x) p₀ :=
    pos_of_mul_pos_right (hexact.symm ▸ hrhs_pos) (enthalpy_pos eos (hsol.ρ_mem p₀ hp₀_mem)).le
  have h213_fail : totalEnthalpy eos (ρ p₀) *
      (partialFst (fun x ↦ γf x * u x) p₀ + partialSnd (fun x ↦ γf x * v x) p₀) ≠
      -(γf p₀ * u p₀ * partialFst ρ p₀ + γf p₀ * v p₀ * partialSnd ρ p₀) := fun heq ↦ by
    have hmag_pos : 0 < totalEnthalpy eos (ρ p₀) - enthalpy eos (ρ p₀) := by
      rw [totalEnthalpy_def]; ring_nf
      exact mul_pos (sq_pos_of_ne_zero hκ) (sq_pos_of_pos (baryonDensity_pos eos (ρ p₀)))
    exact (mul_pos hmag_pos hdiv_pos).ne' (by linear_combination heq - hexact)
  have h216_cf := quasilinear_fastMagnetosonic_eq hΩ_open hsol hp₀_mem
  have h216_w_fail :
      let γ₀ := γf p₀; let w := magnetoAcousticSpeed eos (ρ p₀)
      let M₁w := γ₀ * u p₀ / (w * lorentzFactor w); let M₂w := γ₀ * v p₀ / (w * lorentzFactor w)
      (M₁w ^ 2 - 1) * partialFst u p₀ + M₁w * M₂w * (partialFst v p₀ + partialSnd u p₀) +
        (M₂w ^ 2 - 1) * partialSnd v p₀ ≠ 0 := by
    intro γ₀ w M₁w M₂w heq
    have hρp := hsol.ρ_mem p₀ hp₀_mem; set cf := fastMagnetosonicSpeed eos (ρ p₀)
    have h1 := quasilinear_speed_form_eq γ₀ (u p₀) (v p₀) (partialFst u p₀) (partialSnd u p₀)
      (partialFst v p₀) (partialSnd v p₀) w (magnetoAcousticSpeed_pos eos hρp)
      (magnetoAcousticSpeed_lt_one eos hρp)
    have h2 := quasilinear_speed_form_eq γ₀ (u p₀) (v p₀) (partialFst u p₀) (partialSnd u p₀)
      (partialFst v p₀) (partialSnd v p₀) cf (fastMagnetosonicSpeed_pos eos hρp)
      (fastMagnetosonicSpeed_lt_one eos hρp)
    set Q : ℝ := u p₀ ^ 2 * partialFst u p₀ +
      u p₀ * v p₀ * (partialFst v p₀ + partialSnd u p₀) + v p₀ ^ 2 * partialSnd v p₀
    have hdiff : ((1 - w ^ 2) / w ^ 2 - (1 - cf ^ 2) / cf ^ 2) * γ₀ ^ 2 * Q = 0 := by
      linear_combination (h1.symm.trans heq) - (h2.symm.trans h216_cf)
    have hQ_pos : 0 < Q := by
      have hvm := velocity_dot_momentum_eq hΩ_open hsol hp₀_mem
      have hQ_eq : totalEnthalpy eos (ρ p₀) * γ₀ ^ 3 * Q = magnetoAcousticSpeedSq eos (ρ p₀) *
          -(γ₀ * u p₀ * partialFst ρ p₀ + γ₀ * v p₀ * partialSnd ρ p₀) := by
        dsimp only [Q, γ₀, γf] at hvm ⊢; linear_combination hvm
      exact pos_of_mul_pos_right
        (hQ_eq.symm ▸ mul_pos (magnetoAcousticSpeedSq_pos eos hρp) hrhs_pos)
        (mul_pos (totalEnthalpy_pos eos hρp) (pow_pos hγ₀_pos 3)).le
    have hlt : cf ^ 2 < w ^ 2 := by
      rw [magnetoAcousticSpeed_sq eos hρp, fastMagnetosonicSpeed_sq eos hρp]
      exact fastMagnetosonicSpeedSq_lt_magnetoAcousticSpeedSq eos hκ hρp
    have hw2_pos := sq_pos_of_pos (magnetoAcousticSpeed_pos eos hρp)
    have hcf2_pos := sq_pos_of_pos (fastMagnetosonicSpeed_pos eos hρp)
    have hcoeff_neg : (1 - w ^ 2) / w ^ 2 - (1 - cf ^ 2) / cf ^ 2 < 0 := by
      rw [show (1 - w ^ 2) / w ^ 2 - (1 - cf ^ 2) / cf ^ 2 = (cf ^ 2 - w ^ 2) / (w ^ 2 * cf ^ 2) by
        rw [div_sub_div _ _ hw2_pos.ne' hcf2_pos.ne']; ring]
      exact div_neg_of_neg_of_pos (sub_neg.mpr hlt) (mul_pos hw2_pos hcf2_pos)
    exact (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hcoeff_neg
      (sq_pos_of_pos hγ₀_pos)) hQ_pos).ne hdiff
  exact ⟨ε, ρ, u, v, hε_pos, hρ_cd, hu_cd, hv_cd, hsol, hdiv_pos.ne', h213_fail, hexact,
    h216_w_fail, h216_cf⟩

/-! ### 2. Erratum 2: Nonexistence Under `(4.12)` Without 2nd-Order Compatibility -/

private lemma IsHodographWZSol.mono {eos : EquationOfState} {ρOfT aHat0 aHat1 bBar0 : ℝ → ℝ}
    {r₂ δ δ' : ℝ} {W Z : ℝ × ℝ → ℝ}
    (hsol : IsHodographWZSol eos ρOfT aHat0 aHat1 bBar0 r₂ δ W Z) (hle : δ' ≤ δ) :
    IsHodographWZSol eos ρOfT aHat0 aHat1 bBar0 r₂ δ' W Z := by
  set barR := hodographBarR eos ρOfT r₂
  have hsubD : hodographDomain barR δ' ⊆ hodographDomain barR δ := fun q hq ↦ by
    rw [mem_hodographDomain] at hq ⊢
    exact ⟨⟨hq.1.1, hq.1.2.trans hle⟩, ⟨by linarith [hq.2.1], hq.2.2⟩⟩
  have hsubO : hodographDomainOpen barR δ' ⊆ hodographDomainOpen barR δ := fun q hq ↦ by
    rw [mem_hodographDomainOpen] at hq ⊢
    exact ⟨⟨hq.1.1, lt_of_lt_of_le hq.1.2 hle⟩, ⟨by linarith [hq.2.1], hq.2.2⟩⟩
  have hsubR : Icc (r₂ - δ') r₂ ⊆ Icc (r₂ - δ) r₂ := fun r hr ↦ ⟨by linarith [hr.1], hr.2⟩
  obtain ⟨Wt, Wr, hWt_c, hWr_c, hW_fd, hWt0⟩ := hsol.deriv_W
  obtain ⟨Zt, Zr, hZt_c, hZr_c, hZ_fd, hZt0⟩ := hsol.deriv_Z
  exact
    { pos_W := fun q hq ↦ hsol.pos_W q (hsubD hq), neg_Z := fun q hq ↦ hsol.neg_Z q (hsubD hq),
      cont_W := hsol.cont_W.mono hsubD, cont_Z := hsol.cont_Z.mono hsubD,
      deriv_W := ⟨Wt, Wr, hWt_c.mono hsubD, hWr_c.mono hsubD,
        fun q hq ↦ (hW_fd q (hsubD hq)).mono hsubD, fun r hr ↦ hWt0 r (hsubR hr)⟩,
      deriv_Z := ⟨Zt, Zr, hZt_c.mono hsubD, hZr_c.mono hsubD,
        fun q hq ↦ (hZ_fd q (hsubD hq)).mono hsubD, fun r hr ↦ hZt0 r (hsubR hr)⟩,
      bc_sonic := fun r hr ↦ hsol.bc_sonic r (hsubR hr),
      bc_char := fun t ht ↦ hsol.bc_char t (Icc_subset_Icc_right hle ht),
      pde_45 := fun q hq ↦ hsol.pde_45 q (hsubO hq) }

/-- **Erratum 2 counterexample**: Under `quadraticEOS_magnetized` with sonic density `ρ_s = 1/2`,
the smooth constant boundary data `â₀ ≡ -1`, `â₁ ≡ 0`, `b̄₀ ≡ 1` at `r₂ = 0` satisfy every
regularity, sign, and first-order compatibility condition of `(4.12)` and Section 4.1, yet for
every `δ ∈ (0, δ₀)` there exists NO classical `C¹` solution `(W, Z)` to the hodograph BVP
`(4.5)` + `(4.11)` on `Ω'_δ`. -/
theorem erratum_412_theorem_41_no_c1_solution :
    let eos := quadraticEOS_magnetized
    let ρs : ℝ := 1 / 2
    ∃ (δ₀ : ℝ) (ρOfT : ℝ → ℝ),
      δ₀ ∈ Ioo (0 : ℝ) 1 ∧
      ContDiffOn ℝ 2 ρOfT (Ioo (-δ₀) δ₀) ∧
      ρOfT 0 = ρs ∧
      (∀ t ∈ Ioo (-δ₀) δ₀, ρOfT t ∈ Ioo 0 eos.ρMax ∧
        bernoulliVarpi eos (sonicConst eos ρs) (ρOfT t) = Real.sqrt (1 - t ^ 2)) ∧
      let r₂ : ℝ := 0
      let aHat0 : ℝ → ℝ := fun _ ↦ -1
      let aHat1 : ℝ → ℝ := fun _ ↦ 0
      let bBar0 : ℝ → ℝ := fun _ ↦ 1
      ContDiff ℝ ∞ aHat0 ∧ ContDiff ℝ ∞ aHat1 ∧ ContDiff ℝ ∞ bBar0 ∧
      (∀ r, aHat0 r ≤ -1) ∧ (∀ t, 1 ≤ bBar0 t) ∧
      bBar0 0 = -aHat0 r₂ ∧ deriv bBar0 0 = aHat1 r₂ ∧
      ∀ δ ∈ Ioo 0 δ₀, ¬ ∃ W Z : ℝ × ℝ → ℝ,
        IsHodographWZSol eos ρOfT aHat0 aHat1 bBar0 r₂ δ W Z := by
  intro eos ρs
  have hρs : ρs ∈ Ioo 0 eos.ρMax := by
    dsimp only [eos]; rw [quadraticEOS_magnetized_def, quadraticEOS_ρMax]; norm_num [ρs]
  obtain ⟨δ₀, hδ₀, ρOfT, hρ_cd, hρ0, -, -, hρ_prop, hB_cd, -, hF_cd, -, -⟩ :=
    exists_sonic_rho_of_t eos hρs
  refine ⟨δ₀, ρOfT, hδ₀, hρ_cd, hρ0, fun t ht ↦ ⟨(hρ_prop t ht).1, (hρ_prop t ht).2.2⟩,
    contDiff_const, contDiff_const, contDiff_const, fun _ ↦ le_rfl, fun _ ↦ le_rfl,
    by norm_num, by simp, ?_⟩
  intro δ hδ ⟨W, Z, hsol⟩
  set r₂ : ℝ := 0; set aHat0 : ℝ → ℝ := fun _ ↦ -1
  set aHat1 : ℝ → ℝ := fun _ ↦ 0; set bBar0 : ℝ → ℝ := fun _ ↦ 1
  set δ₁ : ℝ := min (δ / 2) (1 / 2 : ℝ)
  have hδ₁_pos : 0 < δ₁ := lt_min (half_pos hδ.1) (by norm_num)
  have hδ₁_lt : δ₁ < δ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ.1)
  have hδ₁_half : δ₁ ≤ 1 / 2 := min_le_right _ _
  have hsubI : Icc 0 δ₁ ⊆ Ioo (-δ₀) δ₀ := fun t ht ↦
    ⟨by linarith [ht.1, hδ₀.1], lt_of_le_of_lt ht.2 (lt_trans hδ₁_lt hδ.2)⟩
  have hF_c := hF_cd.continuousOn.mono hsubI; have hB_c := hB_cd.continuousOn.mono hsubI
  have hF_pos : ∀ t ∈ Icc 0 δ₁, 0 < eosHodographF eos (ρOfT t) t := fun t ht ↦
    eosHodographF_pos eos (hρ_prop t (hsubI ht)).1 (by nlinarith [ht.1, ht.2, hδ₁_half])
  have hc₁_c : ContinuousOn (hodographCoeffC1 eos ρOfT) (Icc 0 δ₁) := by
    rw [show hodographCoeffC1 eos ρOfT =
      fun t ↦ (eosCoeffB eos (ρOfT t) + 2 - t ^ 2) / (2 * eosHodographF eos (ρOfT t) t) by
      ext t; exact hodographCoeffC1_def ..]
    exact ((hB_c.add continuousOn_const).sub (continuousOn_id.pow 2)).div
      (continuousOn_const.mul hF_c) fun t ht ↦ (mul_pos two_pos (hF_pos t ht)).ne'
  have hc₂_c : ContinuousOn (hodographCoeffC2 eos ρOfT) (Icc 0 δ₁) := by
    rw [show hodographCoeffC2 eos ρOfT =
      fun t ↦ (eosCoeffB eos (ρOfT t) + 2 * (1 - t ^ 2)) / eosHodographF eos (ρOfT t) t by
      ext t; exact hodographCoeffC2_def ..]
    exact (hB_c.add (continuousOn_const.mul (continuousOn_const.sub (continuousOn_id.pow 2)))).div
      hF_c fun t ht ↦ (hF_pos t ht).ne'
  obtain ⟨B₁, hB₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hc₁_c
  obtain ⟨B₂, hB₂⟩ := isCompact_Icc.exists_bound_of_continuousOn hc₂_c
  obtain ⟨BF, hBF⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hF_c.inv₀ fun t ht ↦ (hF_pos t ht).ne')
  set K : ℝ := max 1 (max (2 * max B₁ 0) (max B₂ BF))
  have hK_pos : 0 < K := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hB₁_K : ∀ t ∈ Icc 0 δ₁, |hodographCoeffC1 eos ρOfT t| ≤ K / 2 := fun t ht ↦ by
    have h1 : |hodographCoeffC1 eos ρOfT t| ≤ B₁ := by simpa using hB₁ t ht
    have h2 : 2 * max B₁ 0 ≤ K := (le_max_left _ _).trans (le_max_right _ _)
    linarith [le_max_left B₁ 0]
  have hB₂_K : ∀ t ∈ Icc 0 δ₁, |hodographCoeffC2 eos ρOfT t| ≤ K := fun t ht ↦
    (by simpa using hB₂ t ht : |hodographCoeffC2 eos ρOfT t| ≤ B₂).trans
      ((le_max_left B₂ BF).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hBF_K : ∀ t ∈ Icc 0 δ₁, (eosHodographF eos (ρOfT t) t)⁻¹ ≤ K := fun t ht ↦ by
    have h1 := hBF t ht
    rw [Real.norm_eq_abs] at h1
    change |(eosHodographF eos (ρOfT t) t)⁻¹| ≤ BF at h1
    rw [abs_of_pos (inv_pos.mpr (hF_pos t ht))] at h1
    exact h1.trans ((le_max_right B₂ BF).trans ((le_max_right _ _).trans (le_max_right _ _)))
  set δ' : ℝ := min δ₁ (1 / (12 * K + 1))
  have hδ'_pos : 0 < δ' := lt_min hδ₁_pos (by positivity)
  have hδ'_le : δ' ≤ δ₁ := min_le_left _ _
  have hsubδ' : Icc 0 δ' ⊆ Icc 0 δ₁ := Icc_subset_Icc_right hδ'_le
  let ker : SingularHyperbolicKernel :=
    { δ := δ', hδ_pos := hδ'_pos, K := K, hK_pos := hK_pos,
      c₁ := hodographCoeffC1 eos ρOfT, c₂ := hodographCoeffC2 eos ρOfT,
      lam := hodographLam eos ρOfT, c₁_cont := hc₁_c.mono hsubδ', c₂_cont := hc₂_c.mono hsubδ',
      lam_cont := by
        rw [show hodographLam eos ρOfT =
          fun t ↦ 2 * t ^ 2 * Real.sqrt (1 - t ^ 2) / eosHodographF eos (ρOfT t) t by
          ext t; exact hodographLam_def ..]
        exact ((continuousOn_const.mul (continuousOn_id.pow 2)).mul
          (Real.continuous_sqrt.comp (continuous_const.sub (continuous_pow 2))).continuousOn).div
          (hF_c.mono hsubδ') fun t ht ↦ (hF_pos t (hsubδ' ht)).ne',
      lam_pos := fun t ht ↦ by
        rw [hodographLam_def]; have htI := hsubδ' (Ioc_subset_Icc_self ht)
        exact div_pos (mul_pos (mul_pos two_pos (sq_pos_of_pos ht.1))
          (Real.sqrt_pos.mpr (by nlinarith [ht.1, htI.2, hδ₁_half]))) (hF_pos t htI),
      lam_zero := by simp [hodographLam_def],
      lam_le := fun t ht ↦ by
        rw [hodographLam_def, div_eq_mul_inv]
        have hsq : Real.sqrt (1 - t ^ 2) ≤ 1 :=
          (Real.sqrt_le_sqrt (by nlinarith : 1 - t ^ 2 ≤ 1)).trans_eq Real.sqrt_one
        calc (2 * t ^ 2 * Real.sqrt (1 - t ^ 2)) * (eosHodographF eos (ρOfT t) t)⁻¹
            ≤ (2 * t ^ 2 * 1) * K := mul_le_mul (mul_le_mul_of_nonneg_left hsq (by positivity))
              (hBF_K t (hsubδ' ht)) (inv_nonneg.mpr (hF_pos t (hsubδ' ht)).le) (by positivity)
          _ = 2 * K * t ^ 2 := by ring,
      c₁_bound := fun t ht ↦ hB₁_K t (hsubδ' ht), c₂_bound := fun t ht ↦ hB₂_K t (hsubδ' ht),
      hδ_small := by
        have h1 : δ' ≤ 1 / (12 * K + 1) := min_le_right _ _
        have h2 : δ' ≤ 1 := h1.trans (div_le_one_of_le₀ (by linarith) (by positivity))
        calc 12 * K * δ' ^ 2 ≤ 12 * K * (1 / (12 * K + 1)) :=
              mul_le_mul_of_nonneg_left (by nlinarith) (by linarith)
          _ ≤ 1 := by rw [mul_one_div, div_le_one (by positivity)]; linarith }
  have ha₀_eq : homogA0 aHat0 r₂ = fun _ ↦ 1 := by ext χ; rw [homogA0_def]; simp [aHat0]
  have ha₁_eq : homogA1 aHat0 aHat1 r₂ = fun _ ↦ 0 := by
    ext χ; rw [homogA1_def]; simp [aHat0, aHat1]
  have hb₁_eq : homogB1 aHat0 aHat1 bBar0 r₂ = fun _ ↦ 0 := by
    ext t; rw [homogB1_def, homogB0_def, ha₀_eq, ha₁_eq]; simp [bBar0]
  let frc : SingularIntegralForcing ker :=
    { b := fun _ ↦ 0,
      E₁ := fun p ↦ -hodographCoeffC2 eos ρOfT p.1, E₂ := fun p ↦ -hodographCoeffC2 eos ρOfT p.1,
      M := K, hM_pos := hK_pos, Cdiff := 0, hCdiff_nonneg := le_rfl, hCdiff_small := by norm_num,
      b_cont := continuousOn_const, b_zero := rfl,
      b_bound := fun _ _ ↦ by rw [abs_zero]; positivity,
      E₁_cont := (hc₂_c.mono hsubδ').neg.comp continuousOn_fst fun _ hp ↦ hp.1,
      E₂_cont := (hc₂_c.mono hsubδ').neg.comp continuousOn_fst fun _ hp ↦ hp.1,
      E₁_bound := fun p hp ↦ by rw [abs_neg]; exact hB₂_K p.1 (hsubδ' hp.1),
      E₂_bound := fun p hp ↦ by rw [abs_neg]; exact hB₂_K p.1 (hsubδ' hp.1),
      E_diff_bound := fun _ _ _ _ _ _ ↦ by simp }
  have hhom := (hsol.mono (hδ'_le.trans hδ₁_lt.le)).toHomogenizedC1Sol (ker := ker) (frc := frc)
    (lt_of_le_of_lt (hδ'_le.trans hδ₁_half) (by norm_num))
    (hρ_cd.continuousOn.mono (hsubδ'.trans hsubI))
    (fun s hs ↦ (hρ_prop s (hsubI (hsubδ' hs))).1) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun t _ ↦ by rw [hb₁_eq]) (fun p _ ↦ by rw [homogForcingE1_def, ha₀_eq, ha₁_eq]; simp [frc])
    (fun p _ ↦ by rw [homogForcingE2_def, ha₀_eq, ha₁_eq]; simp [frc])
    (fun χ _ ↦ by rw [ha₀_eq]; simpa using hasDerivAt_const χ (1 : ℝ))
    (by rw [ha₀_eq]; simp [continuousOn_const])
    (fun χ _ ↦ by rw [ha₁_eq]; simpa using hasDerivAt_const χ (0 : ℝ))
    (by rw [ha₁_eq]; simp [continuousOn_const])
  have hcompat := necessity_corner_compat_order2 (ker := ker) (frc := frc) hhom
    (F := fun t ↦ eosHodographF eos (ρOfT t) t) (a₀ := fun _ ↦ 1) (a₁ := fun _ ↦ 0)
    (by simp [frc, ker, homE₁_def]) (by simp [frc, ker, homE₂_def])
    (β₂ := 0) ⟨0, le_rfl, fun _ _ ↦ by simp [frc]⟩
  have hc₂_pos : 0 < hodographCoeffC2 eos ρOfT 0 := by
    rw [hodographCoeffC2_def, hρ0]
    exact div_pos (by linarith [eosCoeffB_pos eos hρs])
      (eosHodographF_pos eos hρs (by norm_num : (0 : ℝ) ^ 2 < 1))
  dsimp only [ker] at hcompat; linarith

/-! ### 3. Erratum 3: Vanishing Characteristic Trace on `C²` Curves and Tricomi-Cusp Blow-up -/

/-- **Erratum 3 (obstruction along `C²` characteristics)**: Along any `C²` curve `x = ψ(y)` on
`[y_B - r, y_B]` carrying differentiable traces `(θ̃, ϖ̃)` satisfying the positive-characteristic
slope condition `ψ'(y) = cot(θ̃(y) + arcsin ϖ̃(y))`, the Riemann-invariant relation
`θ̃'(y) + charCoeff(ϖ̃(y)) ϖ̃'(y) = 0`, and sonic endpoint `ϖ̃(y_B) = 1`, necessarily
`ϖ̃'(y) → 0` and `b̃₀(y) = charTraceB0(ψ'(y), ϖ̃(y), ϖ̃'(y)) → 0` as `y → y_B⁻`. This directly
contradicts the uniform lower bound `b̃₀(y) ≥ ε₀ > 0` assumed in `(3.6)` and `(4.12)`. -/
theorem erratum_section3_c2_concave_char_vanishing (eos : EquationOfState)
    {η : ℝ} (hη : η ∈ Ioo (0 : ℝ) 1) {ρOfVarpi : ℝ → ℝ}
    (hρ_cont : ContinuousOn ρOfVarpi (Icc (1 - η) 1))
    (hρ_mem : ∀ ϖ ∈ Icc (1 - η) 1, ρOfVarpi ϖ ∈ Ioo 0 eos.ρMax)
    {yB r : ℝ} (hr : 0 < r) {ψ θt ϖt : ℝ → ℝ}
    (hψ_cd : ContDiffOn ℝ 2 ψ (Icc (yB - r) yB))
    (hϖ_cont : ContinuousOn ϖt (Icc (yB - r) yB))
    (hϖ_end : ϖt yB = 1)
    (hϖ_mem : ∀ y ∈ Ico (yB - r) yB, ϖt y ∈ Ioo (1 - η) 1)
    (hθ_diff : ∀ y ∈ Ioo (yB - r) yB, DifferentiableAt ℝ θt y)
    (hϖ_diff : ∀ y ∈ Ioo (yB - r) yB, DifferentiableAt ℝ ϖt y)
    (hsin_ne : ∀ y ∈ Ioo (yB - r) yB, Real.sin (θt y + Real.arcsin (ϖt y)) ≠ 0)
    (hslope : ∀ y ∈ Ioo (yB - r) yB,
      deriv ψ y = Real.cos (θt y + Real.arcsin (ϖt y)) / Real.sin (θt y + Real.arcsin (ϖt y)))
    (hriem : ∀ y ∈ Ioo (yB - r) yB,
      deriv θt y + charCoeff eos ρOfVarpi (ϖt y) * deriv ϖt y = 0) :
    Tendsto (deriv ϖt) (𝓝[<] yB) (𝓝 0) ∧
      Tendsto (fun y ↦ charTraceB0 eos ρOfVarpi (deriv ψ y) (ϖt y) (deriv ϖt y))
        (𝓝[<] yB) (𝓝 0) := by
  set I := Icc (yB - r) yB; set U := Ioo (yB - r) yB
  have hU_mem : U ∈ 𝓝[<] yB := Ioo_mem_nhdsLT (by linarith)
  have hU_sub : U ⊆ I := Ioo_subset_Icc_self
  have hle_I : 𝓝[<] yB ≤ 𝓝[I] yB := nhdsWithin_le_iff.mpr (Filter.mem_of_superset hU_mem hU_sub)
  have huniq : UniqueDiffOn ℝ I := uniqueDiffOn_Icc (by linarith)
  have hψ1_cd : ContDiffOn ℝ 1 (derivWithin ψ I) I := hψ_cd.derivWithin huniq (by norm_num)
  have hψ2_cont : ContinuousOn (derivWithin (derivWithin ψ I) I) I :=
    (hψ1_cd.derivWithin huniq (by norm_num) : ContDiffOn ℝ 0 _ _).continuousOn
  have hψ1_eq : EqOn (deriv ψ) (derivWithin ψ I) U := fun y hy ↦
    (derivWithin_of_mem_nhds (Filter.mem_of_superset (isOpen_Ioo.mem_nhds hy) hU_sub)).symm
  have hψ1_tend : Tendsto (deriv ψ) (𝓝[<] yB) (𝓝 (derivWithin ψ I yB)) :=
    ((hψ1_cd.continuousOn yB ⟨by linarith, le_rfl⟩).mono_left hle_I).congr'
      (Filter.eventually_of_mem hU_mem fun _ hy ↦ (hψ1_eq hy).symm)
  have hψ2_tend : Tendsto (deriv (deriv ψ)) (𝓝[<] yB)
      (𝓝 (derivWithin (derivWithin ψ I) I yB)) :=
    ((hψ2_cont yB ⟨by linarith, le_rfl⟩).mono_left hle_I).congr'
      (Filter.eventually_of_mem hU_mem fun y hy ↦ by
        rw [derivWithin_of_mem_nhds (Filter.mem_of_superset (isOpen_Ioo.mem_nhds hy) hU_sub)]
        exact (Filter.EventuallyEq.deriv_eq (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hy)
          hψ1_eq)).symm)
  have hrel : ∀ y ∈ U,
      deriv ϖt y * (1 - charCoeff eos ρOfVarpi (ϖt y) * Real.sqrt (1 - ϖt y ^ 2)) =
        -deriv (deriv ψ) y * Real.sin (θt y + Real.arcsin (ϖt y)) ^ 2 *
          Real.sqrt (1 - ϖt y ^ 2) := fun y hy ↦ by
    have hϖy := hϖ_mem y ⟨hy.1.le, hy.2⟩; have hϖ_pos : 0 < ϖt y := by linarith [hϖy.1, hη.2]
    have hsq_ne : Real.sqrt (1 - ϖt y ^ 2) ≠ 0 :=
      (Real.sqrt_pos.mpr (by nlinarith [hϖ_pos, hϖy.2])).ne'
    set α : ℝ → ℝ := fun s ↦ θt s + Real.arcsin (ϖt s)
    set α' : ℝ := deriv θt y + deriv ϖt y / Real.sqrt (1 - ϖt y ^ 2)
    have hα_d : HasDerivAt α α' y := (hθ_diff y hy).hasDerivAt.fun_add
      (((Real.hasDerivAt_arcsin (by linarith [hϖ_pos]) hϖy.2.ne).comp y
        (hϖ_diff y hy).hasDerivAt).congr_deriv (by ring))
    have hcot_d : HasDerivAt (fun s ↦ Real.cos (α s) / Real.sin (α s))
        (-α' / Real.sin (α y) ^ 2) y := by
      refine (((Real.hasDerivAt_cos (α y)).comp y hα_d).fun_div
        ((Real.hasDerivAt_sin (α y)).comp y hα_d) (hsin_ne y hy)).congr_deriv ?_
      dsimp only [Function.comp_def]; congr 1; linear_combination -α' * Real.sin_sq_add_cos_sq (α y)
    have hψ''_eq : deriv (deriv ψ) y = -α' / Real.sin (α y) ^ 2 := by
      rw [Filter.EventuallyEq.deriv_eq (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hy) hslope),
        hcot_d.deriv]
    have hα'_eq : α' * Real.sqrt (1 - ϖt y ^ 2) =
        deriv ϖt y * (1 - charCoeff eos ρOfVarpi (ϖt y) * Real.sqrt (1 - ϖt y ^ 2)) := by
      have hθ' : deriv θt y = -charCoeff eos ρOfVarpi (ϖt y) * deriv ϖt y := by
        linarith [hriem y hy]
      dsimp only [α']; rw [hθ']; field_simp [hsq_ne]; ring
    rw [← hα'_eq, hψ''_eq, neg_div, neg_neg, div_mul_cancel₀ _ (pow_ne_zero 2 (hsin_ne y hy))]
  have hϖ_tend : Tendsto ϖt (𝓝[<] yB) (𝓝 1) := by
    simpa [hϖ_end] using (hϖ_cont yB ⟨by linarith, le_rfl⟩).mono_left hle_I
  have hsq_tend : Tendsto (fun y ↦ Real.sqrt (1 - ϖt y ^ 2)) (𝓝[<] yB) (𝓝 0) := by
    have h1 : Tendsto (fun y ↦ 1 - ϖt y ^ 2) (𝓝[<] yB) (𝓝 0) := by
      simpa only [one_pow, sub_self] using (tendsto_const_nhds (x := (1 : ℝ))).sub (hϖ_tend.pow 2)
    simpa only [Function.comp_def, Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp h1
  have hϖ_maps : Tendsto ϖt (𝓝[<] yB) (𝓝[Icc (1 - η) 1] 1) :=
    tendsto_nhdsWithin_iff.mpr ⟨hϖ_tend, Filter.eventually_of_mem hU_mem fun y hy ↦
      ⟨(hϖ_mem y ⟨hy.1.le, hy.2⟩).1.le, (hϖ_mem y ⟨hy.1.le, hy.2⟩).2.le⟩⟩
  have hcc_tend : Tendsto (fun y ↦ charCoeff eos ρOfVarpi (ϖt y)) (𝓝[<] yB) (𝓝 0) := by
    have h1 := ((continuousOn_charCoeff hρ_cont hρ_mem) 1
      ⟨by linarith [hη.1], le_rfl⟩).tendsto.comp hϖ_maps
    have h0 : charCoeff eos ρOfVarpi 1 = 0 := by simp [charCoeff_def]
    simpa only [Function.comp_def, h0] using h1
  have hden_tend : Tendsto
      (fun y ↦ 1 - charCoeff eos ρOfVarpi (ϖt y) * Real.sqrt (1 - ϖt y ^ 2)) (𝓝[<] yB) (𝓝 1) := by
    simpa only [mul_zero, sub_zero] using
      (tendsto_const_nhds (x := (1 : ℝ))).sub (hcc_tend.mul hsq_tend)
  have hnum_tend : Tendsto (fun y ↦ -deriv (deriv ψ) y *
      Real.sin (θt y + Real.arcsin (ϖt y)) ^ 2 * Real.sqrt (1 - ϖt y ^ 2)) (𝓝[<] yB) (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun y ↦ |deriv (deriv ψ) y| * Real.sqrt (1 - ϖt y ^ 2))
      (Filter.Eventually.of_forall fun y ↦ ?_) (by simpa using hψ2_tend.abs.mul hsq_tend)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_neg, abs_pow, abs_of_nonneg (Real.sqrt_nonneg _)]
    have hsin_le : |Real.sin (θt y + Real.arcsin (ϖt y))| ^ 2 ≤ 1 := by
      nlinarith [Real.abs_sin_le_one (θt y + Real.arcsin (ϖt y)),
        abs_nonneg (Real.sin (θt y + Real.arcsin (ϖt y)))]
    simpa using mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hsin_le (abs_nonneg _)) (Real.sqrt_nonneg _)
  have hϖ'_tend : Tendsto (deriv ϖt) (𝓝[<] yB) (𝓝 0) := by
    have hdiv : Tendsto (fun y ↦ (-deriv (deriv ψ) y *
        Real.sin (θt y + Real.arcsin (ϖt y)) ^ 2 * Real.sqrt (1 - ϖt y ^ 2)) /
        (1 - charCoeff eos ρOfVarpi (ϖt y) * Real.sqrt (1 - ϖt y ^ 2))) (𝓝[<] yB) (𝓝 0) := by
      have h := hnum_tend.div hden_tend one_ne_zero; rw [zero_div] at h; exact h
    exact hdiv.congr' ((Filter.eventually_of_mem hU_mem hrel).and
      (hden_tend.eventually_ne one_ne_zero) |>.mono
      fun _ ⟨hry, hny⟩ ↦ by rw [← hry, mul_div_cancel_right₀ _ hny])
  refine ⟨hϖ'_tend, ?_⟩
  have hρ_tend : Tendsto (fun y ↦ ρOfVarpi (ϖt y)) (𝓝[<] yB) (𝓝 (ρOfVarpi 1)) :=
    ((hρ_cont 1 ⟨by linarith [hη.1], le_rfl⟩).tendsto.comp hϖ_maps)
  have hρ1_mem : ρOfVarpi 1 ∈ Ioo 0 eos.ρMax := hρ_mem 1 ⟨by linarith [hη.1], le_rfl⟩
  have hcomp_ρ : ∀ {g : ℝ → ℝ}, ContinuousOn g (Ioo 0 eos.ρMax) →
      Tendsto (fun y ↦ g (ρOfVarpi (ϖt y))) (𝓝[<] yB) (𝓝 (g (ρOfVarpi 1))) := fun hg ↦
    (hg.continuousAt (isOpen_Ioo.mem_nhds hρ1_mem)).tendsto.comp hρ_tend
  have hi_tend := hcomp_ρ (contDiffOn_enthalpy eos).continuousOn
  have hw2_tend := hcomp_ρ (contDiffOn_magnetoAcousticSpeedSq eos).continuousOn
  have hF1_tend : Tendsto (fun y ↦ eosF1 eos (ρOfVarpi (ϖt y)) (ϖt y)) (𝓝[<] yB)
      (𝓝 (eosF1 eos (ρOfVarpi 1) 1)) := by
    rw [show (fun y ↦ eosF1 eos (ρOfVarpi (ϖt y)) (ϖt y)) = fun y ↦
        2 * totalEnthalpy eos (ρOfVarpi (ϖt y)) * eosWeightD eos (ρOfVarpi (ϖt y)) *
          lorentzFactor (magnetoAcousticSpeed eos (ρOfVarpi (ϖt y))) ^ 2 *
          eosFactorF eos (ρOfVarpi (ϖt y)) +
        4 * enthalpy eos (ρOfVarpi (ϖt y)) ^ 2 *
          magnetoAcousticSpeedSq eos (ρOfVarpi (ϖt y)) * ϖt y ^ 2 by ext y; exact eosF1_def ..,
      eosF1_def]
    exact (((((tendsto_const_nhds.mul (hcomp_ρ (contDiffOn_totalEnthalpy eos).continuousOn)).mul
      (hcomp_ρ (contDiffOn_eosWeightD eos).continuousOn)).mul
      ((hcomp_ρ (contDiffOn_lorentzFactor_sound eos).continuousOn).pow 2)).mul
      (hcomp_ρ (contDiffOn_eosFactorF eos).continuousOn)).add
      (((tendsto_const_nhds.mul (hi_tend.pow 2)).mul hw2_tend).mul (hϖ_tend.pow 2)))
  have hsqψ_tend : Tendsto (fun y ↦ Real.sqrt (1 + deriv ψ y ^ 2)) (𝓝[<] yB)
      (𝓝 (Real.sqrt (1 + derivWithin ψ I yB ^ 2))) :=
    (Real.continuous_sqrt.tendsto _).comp (tendsto_const_nhds.add (hψ1_tend.pow 2))
  have hden_b0_ne : 1 * eosF1 eos (ρOfVarpi 1) 1 * Real.sqrt (1 + derivWithin ψ I yB ^ 2) ≠ 0 :=
    mul_ne_zero (mul_ne_zero one_ne_zero (eosF1_pos eos hρ1_mem 1).ne')
      (Real.sqrt_pos.mpr (by positivity)).ne'
  rw [show (fun y ↦ charTraceB0 eos ρOfVarpi (deriv ψ y) (ϖt y) (deriv ϖt y)) = fun y ↦
      (2 * enthalpy eos (ρOfVarpi (ϖt y)) ^ 2 *
        magnetoAcousticSpeedSq eos (ρOfVarpi (ϖt y)) * deriv ϖt y) /
        (ϖt y * eosF1 eos (ρOfVarpi (ϖt y)) (ϖt y) * Real.sqrt (1 + deriv ψ y ^ 2)) by
      ext y; exact charTraceB0_def ..]
  have hnum_b0 : Tendsto (fun y ↦ 2 * enthalpy eos (ρOfVarpi (ϖt y)) ^ 2 *
      magnetoAcousticSpeedSq eos (ρOfVarpi (ϖt y)) * deriv ϖt y) (𝓝[<] yB) (𝓝 0) := by
    simpa only [mul_zero] using
      (((tendsto_const_nhds.mul (hi_tend.pow 2)).mul hw2_tend).mul hϖ'_tend)
  have hres := hnum_b0.div ((hϖ_tend.mul hF1_tend).mul hsqψ_tend) hden_b0_ne
  rw [zero_div] at hres; exact hres

/-- Non-vacuous smooth witness for Erratum 3: on the concrete smooth concave curve
`ψ(y) = -y²` (`ψ''(0) = -2 < 0`) for `quadraticEOS_magnetized` at `ρ_s = 1/2`, there exist
`r > 0` and smooth characteristic traces `(θ̃, ϖ̃)` on `[-r, 0]` satisfying all `(3.2)` hypotheses
of `erratum_section3_c2_concave_char_vanishing`, and hence `b̃₀(y) → 0` as `y → 0⁻`. -/
theorem erratum_section3_c2_concave_witness :
    let eos := quadraticEOS_magnetized
    let ψ : ℝ → ℝ := fun y ↦ -y ^ 2
    ∃ (η : ℝ) (ρOfVarpi : ℝ → ℝ) (r : ℝ) (θt ϖt : ℝ → ℝ),
      η ∈ Ioo (0 : ℝ) 1 ∧ 0 < r ∧
      ContinuousOn ρOfVarpi (Icc (1 - η) 1) ∧
      (∀ ϖ ∈ Icc (1 - η) 1, ρOfVarpi ϖ ∈ Ioo 0 eos.ρMax) ∧
      deriv (deriv ψ) 0 = -2 ∧
      ContDiffOn ℝ 2 ψ (Icc (-r) 0) ∧
      ContinuousOn ϖt (Icc (-r) 0) ∧ ϖt 0 = 1 ∧
      (∀ y ∈ Ico (-r) 0, ϖt y ∈ Ioo (1 - η) 1) ∧
      (∀ y ∈ Ioo (-r) 0, DifferentiableAt ℝ θt y ∧ DifferentiableAt ℝ ϖt y) ∧
      (∀ y ∈ Ioo (-r) 0, Real.sin (θt y + Real.arcsin (ϖt y)) ≠ 0) ∧
      (∀ y ∈ Ioo (-r) 0, deriv ψ y =
        Real.cos (θt y + Real.arcsin (ϖt y)) / Real.sin (θt y + Real.arcsin (ϖt y))) ∧
      (∀ y ∈ Ioo (-r) 0, deriv θt y + charCoeff eos ρOfVarpi (ϖt y) * deriv ϖt y = 0) ∧
      Tendsto (fun y ↦ charTraceB0 eos ρOfVarpi (deriv ψ y) (ϖt y) (deriv ϖt y))
        (𝓝[<] 0) (𝓝 0) := by
  intro eos ψ
  set ρs : ℝ := 1 / 2
  have hρs : ρs ∈ Ioo 0 eos.ρMax := by
    dsimp only [eos]; rw [quadraticEOS_magnetized_def, quadraticEOS_ρMax]; norm_num [ρs]
  obtain ⟨η₀, hη₀, ρOfVarpi, hρ_cd, -, -, hρ_prop⟩ := exists_sonic_rho_of_varpi eos hρs
  set η : ℝ := η₀ / 2
  have hη : η ∈ Ioo (0 : ℝ) 1 := ⟨half_pos hη₀.1, by dsimp only [η]; linarith [hη₀.2]⟩
  have hIcc_sub : Icc (1 - η) 1 ⊆ Ioo (1 - η₀) (1 + η₀) := fun ϖ hϖ ↦
    ⟨by dsimp only [η] at hϖ; linarith [hϖ.1, hη₀.1], by linarith [hϖ.2, hη₀.1]⟩
  have hρ_cont := hρ_cd.continuousOn.mono hIcc_sub
  have hρ_mem : ∀ ϖ ∈ Icc (1 - η) 1, ρOfVarpi ϖ ∈ Ioo 0 eos.ρMax := fun ϖ hϖ ↦
    (hρ_prop ϖ (hIcc_sub hϖ)).1
  set f : ℝ → ℝ := fun u ↦ charCoeff eos ρOfVarpi (Real.cos u) * Real.sin u
  have h1_nhds : Ioo (1 - η) (1 + η) ∈ 𝓝 (1 : ℝ) :=
    isOpen_Ioo.mem_nhds ⟨by linarith [hη.1], by linarith [hη.1]⟩
  obtain ⟨δ₁, hδ₁_pos, hδ₁_ball⟩ := Metric.eventually_nhds_iff.mp
    ((Real.continuous_cos.tendsto 0).eventually (by rwa [Real.cos_zero]))
  set δ : ℝ := min (δ₁ / 2) (Real.pi / 4)
  have hδ_pos : 0 < δ := lt_min (half_pos hδ₁_pos) (by positivity)
  have hcos_η : ∀ u ∈ Ioo (-δ) δ, Real.cos u ∈ Ioo (1 - η) (1 + η) := fun u hu ↦
    hδ₁_ball (by rw [Real.dist_eq, sub_zero, abs_lt]; have : δ ≤ δ₁ / 2 := min_le_left _ _
                 constructor <;> linarith [hu.1, hu.2, hδ₁_pos])
  have hf_cont : ContinuousOn f (Ioo (-δ) δ) :=
    ((continuousOn_charCoeff hρ_cd.continuousOn fun ϖ hϖ ↦ (hρ_prop ϖ hϖ).1).comp
      Real.continuous_cos.continuousOn fun u hu ↦ by
        have h := hcos_η u hu; dsimp only [η] at h
        exact ⟨by linarith [h.1, hη₀.1], by linarith [h.2, hη₀.1]⟩).mul
      Real.continuous_sin.continuousOn
  set Gt : ℝ → ℝ := fun t ↦ t - ∫ u in (0 : ℝ)..t, f u
  have hGt_deriv : ∀ t ∈ Ioo (-δ) δ, HasDerivAt Gt (1 - f t) t := fun t ht ↦
    (hasDerivAt_id t).fun_sub (intervalIntegral.integral_hasDerivAt_right
      (hf_cont.mono ((convex_Ioo (-δ) δ).ordConnected.uIcc_subset
        ⟨neg_lt_zero.mpr hδ_pos, hδ_pos⟩ ht)).intervalIntegrable
      (hf_cont.stronglyMeasurableAtFilter isOpen_Ioo t ht)
      (hf_cont.continuousAt (isOpen_Ioo.mem_nhds ht)))
  have hGt0 : Gt 0 = 0 := by simp [Gt]
  have hGt_cd : ContDiffAt ℝ 1 Gt 0 := by
    have hcdOn : ContDiffOn ℝ 1 Gt (Ioo (-δ) δ) := by
      rw [show (1 : WithTop ℕ∞) = 0 + 1 by norm_num, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
      exact ⟨fun t ht ↦ (hGt_deriv t ht).differentiableAt.differentiableWithinAt,
        fun h ↦ by simp at h,
        contDiffOn_zero.mpr
          ((continuousOn_const.sub hf_cont).congr fun t ht ↦ (hGt_deriv t ht).deriv)⟩
    exact hcdOn.contDiffAt (isOpen_Ioo.mem_nhds ⟨neg_lt_zero.mpr hδ_pos, hδ_pos⟩)
  have hGt_d0 : HasDerivAt Gt 1 0 := by simpa [f] using hGt_deriv 0 ⟨neg_lt_zero.mpr hδ_pos, hδ_pos⟩
  have hGt_fd0 := hGt_d0.hasFDerivAt_equiv one_ne_zero
  have h1ne : (1 : WithTop ℕ∞) ≠ 0 := by norm_num
  set T : ℝ → ℝ := hGt_cd.localInverse hGt_fd0 h1ne
  have hT0 : T 0 = 0 := by have h := hGt_cd.localInverse_apply_image hGt_fd0 h1ne; rwa [hGt0] at h
  have hT_cd : ContDiffAt ℝ 1 T 0 := hGt0 ▸ hGt_cd.to_localInverse hGt_fd0 h1ne
  have hT_rinv : ∀ᶠ s in 𝓝 (0 : ℝ), Gt (T s) = s :=
    hGt0 ▸ (hGt_cd.hasStrictFDerivAt hGt_fd0 h1ne).eventually_right_inverse
  have hT_d0 : HasDerivAt T 1 0 := by
    simpa using (by rw [hT0]; exact hGt_d0 : HasDerivAt Gt 1 (T 0)).of_local_left_inverse
      hT_cd.continuousAt one_ne_zero hT_rinv
  have hT_pos_near : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < T s :=
    ((Filter.eventually_of_mem self_mem_nhdsWithin fun _ hs ↦ hs).and
      (hT_d0.tendsto_slope_zero_right.eventually (Ioi_mem_nhds one_pos))).mono
      fun s ⟨hs, hq⟩ ↦ by
        rw [zero_add, hT0, sub_zero, smul_eq_mul] at hq
        exact pos_of_mul_pos_right hq (inv_pos.mpr hs).le
  obtain ⟨s₁, hs₁_pos, hs₁_ball⟩ := Metric.eventually_nhds_iff.mp
    (((hT0 ▸ hT_cd.continuousAt.tendsto).eventually
      (isOpen_Ioo.mem_nhds ⟨neg_lt_zero.mpr hδ_pos, hδ_pos⟩)).and
      (hT_rinv.and (hT_cd.eventually (by norm_num))))
  obtain ⟨s₂, hs₂_pos, hs₂_sub⟩ := Metric.mem_nhdsWithin_iff.mp hT_pos_near
  set s₀ : ℝ := min (s₁ / 2) (s₂ / 2)
  have hs₀_pos : 0 < s₀ := lt_min (half_pos hs₁_pos) (half_pos hs₂_pos)
  have harg_tend : Tendsto (fun y : ℝ ↦ -Real.arctan (2 * y)) (𝓝 0) (𝓝 0) := by
    have hc : ContinuousAt (fun y : ℝ ↦ -Real.arctan (2 * y)) 0 :=
      (Real.continuous_arctan.comp (continuous_const.mul continuous_id)).neg.continuousAt
    simpa using hc.tendsto
  obtain ⟨r₁, hr₁_pos, hr₁_ball⟩ := Metric.eventually_nhds_iff.mp
    (harg_tend.eventually (Metric.ball_mem_nhds (0 : ℝ) hs₀_pos))
  set r : ℝ := r₁ / 2; have hr_pos : 0 < r := half_pos hr₁_pos
  set tOfY : ℝ → ℝ := fun y ↦ T (-Real.arctan (2 * y))
  set ϖt : ℝ → ℝ := fun y ↦ Real.cos (tOfY y)
  set θt : ℝ → ℝ := fun y ↦ Real.arctan (2 * y) + tOfY y
  have harg_small : ∀ y ∈ Icc (-r) 0, |-Real.arctan (2 * y)| < s₀ := fun y hy ↦ by
    simpa [Metric.mem_ball, Real.dist_eq] using hr₁_ball (y := y) (by
      rw [Real.dist_eq, sub_zero, abs_of_nonpos hy.2]; dsimp only [r] at hy; linarith [hy.1])
  have hT_props : ∀ y ∈ Icc (-r) 0,
      tOfY y ∈ Ioo (-δ) δ ∧ Gt (tOfY y) = -Real.arctan (2 * y) ∧
      ContDiffAt ℝ 1 T (-Real.arctan (2 * y)) := fun y hy ↦
    hs₁_ball (by rw [Real.dist_eq, sub_zero]
                 exact lt_of_lt_of_le (harg_small y hy) ((min_le_left _ _).trans (by linarith)))
  have ht_pos : ∀ y ∈ Ico (-r) 0, 0 < tOfY y := fun y hy ↦
    hs₂_sub ⟨by rw [Metric.mem_ball, Real.dist_eq, sub_zero]
                exact lt_of_lt_of_le (harg_small y ⟨hy.1, hy.2.le⟩)
                  ((min_le_right _ _).trans (by linarith)),
      show (0 : ℝ) < -Real.arctan (2 * y) by
        have h := Real.arctan_strictMono (by linarith [hy.2] : 2 * y < 0)
        rw [Real.arctan_zero] at h; linarith⟩
  have hϖ_mem : ∀ y ∈ Ico (-r) 0, ϖt y ∈ Ioo (1 - η) 1 := fun y hy ↦ by
    have ht1 := ht_pos y hy; have ht2 := (hT_props y ⟨hy.1, hy.2.le⟩).1
    have hδ_pi : δ ≤ Real.pi / 4 := min_le_right _ _
    exact ⟨(hcos_η (tOfY y) ht2).1, by
      simpa [Real.cos_zero] using Real.strictAntiOn_cos
        (⟨le_rfl, by linarith [Real.pi_pos]⟩ : (0 : ℝ) ∈ Icc 0 Real.pi)
        ⟨ht1.le, by linarith [ht2.2, Real.pi_pos]⟩ ht1⟩
  have hψ_deriv : ∀ y, deriv ψ y = -2 * y := fun y ↦
    (by simpa [ψ] using (hasDerivAt_pow 2 y).fun_neg : HasDerivAt ψ (-2 * y) y).deriv
  have hψ_deriv2 : deriv (deriv ψ) 0 = -2 := by
    rw [show deriv ψ = fun y ↦ -2 * y by ext y; exact hψ_deriv y]
    exact (by simpa using (hasDerivAt_id (0 : ℝ)).const_mul (-2 : ℝ) :
      HasDerivAt (fun y : ℝ ↦ -2 * y) (-2) 0).deriv
  have hψ_cd : ContDiffOn ℝ 2 ψ (Icc (-r) 0) := (contDiff_id.pow 2).neg.contDiffOn
  have ht_cd : ContDiffOn ℝ 1 tOfY (Icc (-r) 0) := fun y hy ↦
    ((hT_props y hy).2.2.comp y (((Real.contDiff_arctan.of_le
      (by norm_num : (1 : WithTop ℕ∞) ≤ ∞)).contDiffAt.comp y
        (contDiffAt_const.mul contDiffAt_id)).neg)).contDiffWithinAt
  have hϖ_cont : ContinuousOn ϖt (Icc (-r) 0) :=
    Real.continuous_cos.continuousOn.comp ht_cd.continuousOn (mapsTo_univ _ _)
  have hϖ0 : ϖt 0 = 1 := by dsimp only [ϖt, tOfY]; simp [Real.arctan_zero, hT0, Real.cos_zero]
  have ht_diff : ∀ y ∈ Ioo (-r) 0, DifferentiableAt ℝ tOfY y := fun y hy ↦
    (ht_cd.contDiffAt (Filter.mem_of_superset (isOpen_Ioo.mem_nhds hy)
      Ioo_subset_Icc_self)).differentiableAt one_ne_zero
  have hθ_diff : ∀ y ∈ Ioo (-r) 0, DifferentiableAt ℝ θt y := fun y hy ↦
    ((Real.hasDerivAt_arctan (2 * y)).differentiableAt.comp y
      ((differentiableAt_const (2 : ℝ)).mul differentiableAt_id)).add (ht_diff y hy)
  have hϖ_diff : ∀ y ∈ Ioo (-r) 0, DifferentiableAt ℝ ϖt y := fun y hy ↦
    Real.differentiableAt_cos.comp y (ht_diff y hy)
  have hsum_eq : ∀ y ∈ Ioo (-r) 0,
      θt y + Real.arcsin (ϖt y) = Real.pi / 2 + Real.arctan (2 * y) := fun y hy ↦ by
    have ht1 := ht_pos y ⟨hy.1.le, hy.2⟩
    have ht2 : tOfY y < Real.pi / 2 := lt_of_lt_of_le (hT_props y ⟨hy.1.le, hy.2.le⟩).1.2
      ((min_le_right _ _).trans (by linarith [Real.pi_pos]))
    dsimp only [θt, ϖt]
    rw [← Real.sin_pi_div_two_sub, Real.arcsin_sin (by linarith) (by linarith)]; ring
  have hsin_ne : ∀ y ∈ Ioo (-r) 0, Real.sin (θt y + Real.arcsin (ϖt y)) ≠ 0 := fun y hy ↦ by
    rw [hsum_eq y hy, add_comm (Real.pi / 2), Real.sin_add_pi_div_two]
    exact (Real.cos_pos_of_mem_Ioo ⟨Real.neg_pi_div_two_lt_arctan _,
      Real.arctan_lt_pi_div_two _⟩).ne'
  have hslope : ∀ y ∈ Ioo (-r) 0, deriv ψ y =
      Real.cos (θt y + Real.arcsin (ϖt y)) / Real.sin (θt y + Real.arcsin (ϖt y)) := fun y hy ↦ by
    rw [hsum_eq y hy, add_comm (Real.pi / 2), Real.cos_add_pi_div_two, Real.sin_add_pi_div_two,
      neg_div, ← Real.tan_eq_sin_div_cos, Real.tan_arctan, hψ_deriv y]; ring
  have hriem : ∀ y ∈ Ioo (-r) 0,
      deriv θt y + charCoeff eos ρOfVarpi (ϖt y) * deriv ϖt y = 0 := fun y hy ↦ by
    have ht_d := (ht_diff y hy).hasDerivAt
    have hcomp_d : HasDerivAt (fun s ↦ Gt (tOfY s)) ((1 - f (tOfY y)) * deriv tOfY y) y :=
      (hGt_deriv (tOfY y) (hT_props y ⟨hy.1.le, hy.2.le⟩).1).comp y ht_d
    have harg_d : HasDerivAt (fun s ↦ Real.arctan (2 * s)) (2 / (1 + (2 * y) ^ 2)) y :=
      ((Real.hasDerivAt_arctan (2 * y)).comp y
        (by simpa using (hasDerivAt_id y).const_mul (2 : ℝ))).congr_deriv (by ring)
    have hGt_eq : (1 - f (tOfY y)) * deriv tOfY y = -(2 / (1 + (2 * y) ^ 2)) := by
      rw [← hcomp_d.deriv, Filter.EventuallyEq.deriv_eq (Filter.eventually_of_mem
        (isOpen_Ioo.mem_nhds hy) fun s hs ↦ (hT_props s ⟨hs.1.le, hs.2.le⟩).2.1),
        harg_d.fun_neg.deriv]
    have hϖ'_eq : deriv ϖt y = -Real.sin (tOfY y) * deriv tOfY y :=
      ((Real.hasDerivAt_cos (tOfY y)).comp y ht_d).deriv
    rw [(harg_d.fun_add ht_d).deriv, hϖ'_eq]; dsimp only [f, ϖt] at hGt_eq ⊢; linarith
  have hv := (erratum_section3_c2_concave_char_vanishing eos hη hρ_cont hρ_mem hr_pos
    (by simpa using hψ_cd) (by simpa using hϖ_cont) hϖ0 (by simpa using hϖ_mem)
    (by simpa using hθ_diff) (by simpa using hϖ_diff) (by simpa using hsin_ne)
    (by simpa using hslope) (by simpa using hriem)).2
  exact ⟨η, ρOfVarpi, r, θt, ϖt, hη, hr_pos, hρ_cont, hρ_mem, hψ_deriv2, hψ_cd, hϖ_cont, hϖ0,
    hϖ_mem, fun y hy ↦ ⟨hθ_diff y hy, hϖ_diff y hy⟩, hsin_ne, hslope, hriem, hv⟩

/-- **Erratum 3 (Tricomi-cusp curvature blow-up converse)**: Along the positive characteristic
curve `(x(t), y(t)) = invMap xB yB F barR W Z a₁ (t, 0)` produced by the Section 5.1 hodograph
inversion with `b₀(0) = W(0, 0) > 0`, `F(0) > 0`, `barR'(t) → 0` as `t → 0⁺`, and non-vertical
sonic characteristic angle `cos(barR 0) ≠ 0`, the physical slope `m(t) = x'(t) / y'(t)` satisfies
`m'(t) → 1 / cos(barR 0)² > 0` while `y'(t) / t → -b₀(0) cos(barR 0) / (2 F(0)) ≠ 0`.
Consequently, the physical second derivative `d²x/dy² = m'(t) / y'(t)` satisfies
`t · (d²x/dy²) → -2 F(0) / (b₀(0) cos(barR 0)³) ≠ 0`, and `|d²x/dy²(t)| → +∞` as `t → 0⁺`. -/
theorem erratum_section3_tricomi_cusp_blowup {xB yB δ : ℝ} (hδ_pos : 0 < δ) (hδ_lt : δ < 1)
    {F barR b₀ a₁ : ℝ → ℝ} {W Z : ℝ × ℝ → ℝ}
    (hF_cont : ContinuousOn F (Icc 0 δ)) (hF_pos : ∀ t ∈ Icc 0 δ, 0 < F t)
    (hb_cont : ContinuousOn b₀ (Icc 0 δ)) (hb0_pos : 0 < b₀ 0)
    (hW_bc : ∀ t ∈ Icc 0 δ, W (t, 0) = b₀ t)
    (hbarR_cont : ContinuousOn barR (Icc 0 δ))
    (hbarR_diff : ∀ t ∈ Ioo 0 δ, DifferentiableAt ℝ barR t)
    (hbarR'_tend : Tendsto (deriv barR) (𝓝[>] 0) (𝓝 0))
    (hcos_ne : Real.cos (barR 0) ≠ 0) :
    let xCurve : ℝ → ℝ := fun t ↦ invX xB F barR W Z a₁ (t, 0)
    let yCurve : ℝ → ℝ := fun t ↦ invY yB F barR W Z a₁ (t, 0)
    let slope : ℝ → ℝ := fun t ↦ deriv xCurve t / deriv yCurve t
    Tendsto (deriv slope) (𝓝[>] 0) (𝓝 (1 / Real.cos (barR 0) ^ 2)) ∧
      Tendsto (fun t ↦ deriv yCurve t / t) (𝓝[>] 0)
        (𝓝 (-b₀ 0 * Real.cos (barR 0) / (2 * F 0))) ∧
      Tendsto (fun t ↦ t * (deriv slope t / deriv yCurve t)) (𝓝[>] 0)
        (𝓝 (-2 * F 0 / (b₀ 0 * Real.cos (barR 0) ^ 3))) ∧
      Tendsto (fun t ↦ |deriv slope t / deriv yCurve t|) (𝓝[>] 0) atTop := by
  intro xCurve yCurve slope
  set N : ℝ → ℝ := fun t ↦ t * Real.cos (barR t) - Real.sqrt (1 - t ^ 2) * Real.sin (barR t)
  set D : ℝ → ℝ := fun t ↦ t * Real.sin (barR t) + Real.sqrt (1 - t ^ 2) * Real.cos (barR t)
  have hsq_cont : ContinuousOn (fun t : ℝ ↦ Real.sqrt (1 - t ^ 2)) (Icc 0 δ) :=
    (Real.continuous_sqrt.comp (continuous_const.sub (continuous_pow 2))).continuousOn
  have hN_cont : ContinuousOn N (Icc 0 δ) :=
    (continuousOn_id.mul (Real.continuous_cos.comp_continuousOn hbarR_cont)).sub
      (hsq_cont.mul (Real.continuous_sin.comp_continuousOn hbarR_cont))
  have hD_cont : ContinuousOn D (Icc 0 δ) :=
    (continuousOn_id.mul (Real.continuous_sin.comp_continuousOn hbarR_cont)).add
      (hsq_cont.mul (Real.continuous_cos.comp_continuousOn hbarR_cont))
  have hint_deriv : ∀ (c : ℝ) {g : ℝ → ℝ}, ContinuousOn g (Icc 0 δ) →
      ∀ t ∈ Ioo 0 δ, deriv (fun s ↦ c + ∫ u in (0 : ℝ)..s, g u) t = g t := fun c {_} hg t ht ↦ by
    have hgo := hg.mono Ioo_subset_Icc_self
    have hd := (hasDerivAt_const t c).fun_add (intervalIntegral.integral_hasDerivAt_right
      (hg.mono (by
        rw [Set.uIcc_of_le ht.1.le]; exact Icc_subset_Icc_right ht.2.le)).intervalIntegrable
      (hgo.stronglyMeasurableAtFilter isOpen_Ioo t ht) (hgo.continuousAt (isOpen_Ioo.mem_nhds ht)))
    rw [hd.deriv, zero_add]
  have hPx_eq : ∀ s ∈ Icc 0 δ, invPx F barR W s 0 = s * (-b₀ s * N s / (2 * F s)) := fun s hs ↦ by
    rw [invPx_def, invPxHat_def, hW_bc s hs, sub_zero]
  have hPy_eq : ∀ s ∈ Icc 0 δ, invPy F barR W s 0 = s * (-b₀ s * D s / (2 * F s)) := fun s hs ↦ by
    rw [invPy_def, invPyHat_def, hW_bc s hs, sub_zero]
  have hx_deriv : ∀ t ∈ Ioo 0 δ, deriv xCurve t = t * (-b₀ t * N t / (2 * F t)) := fun t ht ↦ by
    rw [show xCurve = fun s ↦ xB + ∫ u in (0 : ℝ)..s, invPx F barR W u 0 by
      ext s; simp [xCurve, invX_def],
      hint_deriv xB ((continuousOn_id.mul ((hb_cont.neg.mul hN_cont).div
        (continuousOn_const.mul hF_cont) fun s hs ↦ (mul_pos two_pos (hF_pos s hs)).ne')).congr
        hPx_eq) t ht, hPx_eq t (Ioo_subset_Icc_self ht)]
  have hy_deriv : ∀ t ∈ Ioo 0 δ, deriv yCurve t = t * (-b₀ t * D t / (2 * F t)) := fun t ht ↦ by
    rw [show yCurve = fun s ↦ yB + ∫ u in (0 : ℝ)..s, invPy F barR W u 0 by
      ext s; simp [yCurve, invY_def],
      hint_deriv yB ((continuousOn_id.mul ((hb_cont.neg.mul hD_cont).div
        (continuousOn_const.mul hF_cont) fun s hs ↦ (mul_pos two_pos (hF_pos s hs)).ne')).congr
        hPy_eq) t ht, hPy_eq t (Ioo_subset_Icc_self ht)]
  have hU_mem : Ioo 0 δ ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT hδ_pos
  have hle_I : 𝓝[>] (0 : ℝ) ≤ 𝓝[Icc 0 δ] 0 :=
    nhdsWithin_le_iff.mpr (Filter.mem_of_superset hU_mem Ioo_subset_Icc_self)
  have hb_tend := (hb_cont 0 ⟨le_rfl, hδ_pos.le⟩).mono_left hle_I
  have hF_tend := (hF_cont 0 ⟨le_rfl, hδ_pos.le⟩).mono_left hle_I
  have hD_tend : Tendsto D (𝓝[>] 0) (𝓝 (Real.cos (barR 0))) := by
    simpa [D] using (hD_cont 0 ⟨le_rfl, hδ_pos.le⟩).mono_left hle_I
  have hND_deriv : ∀ t ∈ Ioo 0 δ, D t ≠ 0 →
      HasDerivAt (fun s ↦ N s / D s)
        ((1 / Real.sqrt (1 - t ^ 2) - deriv barR t) / D t ^ 2) t := fun t ht hDt ↦ by
    have h1m_pos : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2, hδ_lt]
    have hsq_ne : Real.sqrt (1 - t ^ 2) ≠ 0 := (Real.sqrt_pos.mpr h1m_pos).ne'
    have hsq_d : HasDerivAt (fun s ↦ Real.sqrt (1 - s ^ 2)) (-t / Real.sqrt (1 - t ^ 2)) t :=
      (((hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_pow 2 t)).sqrt h1m_pos.ne').congr_deriv
        (by field_simp [hsq_ne]; ring)
    have hr_d := (hbarR_diff t ht).hasDerivAt
    have hcos_d := (Real.hasDerivAt_cos (barR t)).comp t hr_d
    have hsin_d := (Real.hasDerivAt_sin (barR t)).comp t hr_d
    have hN_d : HasDerivAt N ((1 / Real.sqrt (1 - t ^ 2) - deriv barR t) * D t) t := by
      refine (((hasDerivAt_id t).fun_mul hcos_d).fun_sub (hsq_d.fun_mul hsin_d)).congr_deriv ?_
      dsimp only [D, id_eq, Function.comp_def]; field_simp [hsq_ne]; ring
    have hD_d : HasDerivAt D (-(1 / Real.sqrt (1 - t ^ 2) - deriv barR t) * N t) t := by
      refine (((hasDerivAt_id t).fun_mul hsin_d).fun_add (hsq_d.fun_mul hcos_d)).congr_deriv ?_
      dsimp only [N, id_eq, Function.comp_def]; field_simp [hsq_ne]; ring
    refine (hN_d.fun_div hD_d hDt).congr_deriv ?_
    have hpyth_ND : N t ^ 2 + D t ^ 2 = 1 := by
      dsimp only [N, D]; nlinarith [Real.sq_sqrt h1m_pos.le, Real.sin_sq_add_cos_sq (barR t)]
    field_simp [hDt, hsq_ne]
    linear_combination (1 - Real.sqrt (1 - t ^ 2) * deriv barR t) * hpyth_ND
  have hderiv_slope_ev : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      deriv slope t = (1 / Real.sqrt (1 - t ^ 2) - deriv barR t) / D t ^ 2 := by
    obtain ⟨ε, hε_pos, hε_sub⟩ := Metric.mem_nhdsWithin_iff.mp (Filter.inter_mem hU_mem
      (Filter.inter_mem (hD_tend.eventually_ne hcos_ne)
        (hb_tend.eventually (Ioi_mem_nhds hb0_pos))))
    have hball_sub : Ioo 0 (min ε δ) ⊆ {s | s ∈ Ioo 0 δ ∧ D s ≠ 0 ∧ 0 < b₀ s} := fun s hs ↦
      hε_sub ⟨by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hs.1]
                 exact lt_of_lt_of_le hs.2 (min_le_left _ _), hs.1⟩
    refine Filter.eventually_of_mem (Ioo_mem_nhdsGT (lt_min hε_pos hδ_pos)) fun t ht ↦ ?_
    have heq : slope =ᶠ[𝓝 t] fun s ↦ N s / D s :=
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ht) fun s hs ↦ by
        obtain ⟨hsU, hDs, hbs⟩ := hball_sub hs
        dsimp only [slope]; rw [hx_deriv s hsU, hy_deriv s hsU]
        field_simp [hsU.1.ne', hbs.ne', hDs, (hF_pos s (Ioo_subset_Icc_self hsU)).ne']
    obtain ⟨htU, hDt, -⟩ := hball_sub ht
    rw [heq.deriv_eq, (hND_deriv t htU hDt).deriv]
  have hinvsq_tend : Tendsto (fun t : ℝ ↦ 1 / Real.sqrt (1 - t ^ 2)) (𝓝[>] 0) (𝓝 1) := by
    have h0 : Tendsto (fun t : ℝ ↦ 1 - t ^ 2) (𝓝[>] 0) (𝓝 1) := by
      have hc : Continuous (fun t : ℝ ↦ 1 - t ^ 2) := continuous_const.sub (continuous_pow 2)
      simpa only [zero_pow two_ne_zero, sub_zero] using
        (hc.tendsto (0 : ℝ)).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    have h1 : Tendsto (fun t : ℝ ↦ Real.sqrt (1 - t ^ 2)) (𝓝[>] 0) (𝓝 1) := by
      simpa only [Function.comp_def, Real.sqrt_one] using (Real.continuous_sqrt.tendsto 1).comp h0
    have h2 := (tendsto_const_nhds (x := (1 : ℝ))).div h1 one_ne_zero; rw [div_one] at h2; exact h2
  have hslope'_tend : Tendsto (deriv slope) (𝓝[>] 0) (𝓝 (1 / Real.cos (barR 0) ^ 2)) := by
    have h2 := (hinvsq_tend.sub hbarR'_tend).div (hD_tend.pow 2) (pow_ne_zero 2 hcos_ne)
    rw [sub_zero] at h2; exact h2.congr' (hderiv_slope_ev.mono fun _ h ↦ h.symm)
  have hF0_ne := (hF_pos 0 ⟨le_rfl, hδ_pos.le⟩).ne'
  have hy'_div_tend : Tendsto (fun t ↦ deriv yCurve t / t) (𝓝[>] 0)
      (𝓝 (-b₀ 0 * Real.cos (barR 0) / (2 * F 0))) :=
    ((hb_tend.neg.mul hD_tend).div (tendsto_const_nhds.mul hF_tend)
      (mul_ne_zero two_ne_zero hF0_ne)).congr' (Filter.eventually_of_mem hU_mem fun t ht ↦ by
        dsimp only [Pi.div_apply]; rw [hy_deriv t ht, mul_div_cancel_left₀ _ ht.1.ne'])
  have hcurv_scaled_tend : Tendsto (fun t ↦ t * (deriv slope t / deriv yCurve t)) (𝓝[>] 0)
      (𝓝 (-2 * F 0 / (b₀ 0 * Real.cos (barR 0) ^ 3))) := by
    have hratio : (1 / Real.cos (barR 0) ^ 2) / (-b₀ 0 * Real.cos (barR 0) / (2 * F 0)) =
        -2 * F 0 / (b₀ 0 * Real.cos (barR 0) ^ 3) := by field_simp [hcos_ne, hb0_pos.ne', hF0_ne]
    have h1 := hratio ▸ hslope'_tend.div hy'_div_tend
      (div_ne_zero (mul_ne_zero (neg_ne_zero.mpr hb0_pos.ne') hcos_ne)
        (mul_ne_zero two_ne_zero hF0_ne))
    exact h1.congr' (Filter.eventually_of_mem hU_mem fun _ _ ↦ by
      dsimp only [Pi.div_apply]; rw [div_div_eq_mul_div]; ring)
  have hblowup : Tendsto (fun t ↦ |deriv slope t / deriv yCurve t|) (𝓝[>] 0) atTop := by
    have hL_pos : 0 < |-2 * F 0 / (b₀ 0 * Real.cos (barR 0) ^ 3)| := abs_pos.mpr (div_ne_zero
      (mul_ne_zero (by norm_num) hF0_ne) (mul_ne_zero hb0_pos.ne' (pow_ne_zero 3 hcos_ne)))
    exact (hcurv_scaled_tend.abs.pos_mul_atTop hL_pos tendsto_inv_nhdsGT_zero).congr'
      (Filter.eventually_of_mem self_mem_nhdsWithin fun t ht ↦ by
        rw [abs_mul, abs_of_pos ht, mul_comm t, mul_assoc, mul_inv_cancel₀ ht.ne', mul_one])
  exact ⟨hslope'_tend, hy'_div_tend, hcurv_scaled_tend, hblowup⟩

end Papers.arxiv_2306_13974
