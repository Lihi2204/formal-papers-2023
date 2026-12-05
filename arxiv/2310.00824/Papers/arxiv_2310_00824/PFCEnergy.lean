module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dianming Hou, Lili Ju, Zhonghua Qiao,
   "Energy-Dissipative Spectral Renormalization Exponential Integrator Method for Gradient Flow
   Problems", arXiv:2310.00824, https://arxiv.org/abs/2310.00824, DOI:
   https://doi.org/10.1137/23m158190x. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.PeriodicSobolev.Embeddings
public import Papers.arxiv_2310_00824.PeriodicScheme

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Double-Well Superposition, Coarsening Schemes, and Continuous Phase-Field Crystal Theory

This module formalizes the cubic $L^2$ Nemytskii superposition operator on
$H^1_{\mathrm{per}}([0, L]^d)$ ($d \le 3$), concrete quartic double-well instantiations for both
periodic $L^2$ Allen--Cahn and periodic $H^{-1}$ Cahn--Hilliard coarsening schemes, shifted
Helmholtz $(\Delta + \sigma I)$ and shifted biharmonic $(\Delta + \sigma I)^2$ operators, and the
continuous Phase-Field Crystal (PFC) free energy, Fréchet variational derivative, $H^{-1}$ energy
dissipation, mass conservation, linear stabilization splitting, and callback-free $\theta \ne 0$
continuous TDSR factor conservation from Dianming Hou, Lili Ju, and Zhonghua Qiao
(`arXiv:2310.00824`, `ETD-TDSR.tex`).

## Main declarations

* **Cubic $L^2$ superposition and quartic double-well schemes ($d \le 3$)**: `periodicCubeL2`,
  `integrable_doubleWellPotential`, `ginzburgLandauEnergy_doubleWell_nonneg`, `doubleWellBulkL2`,
  `doubleWellBulkOpL2`, `IsDoubleWellAllenCahnStep`, `isDoubleWellAllenCahnStep_iff_explicit`,
  `doubleWell_modifiedEnergy_le_of_step`, `doubleWell_modifiedEnergy_antitone`,
  `doubleWell_factor_sq_le_of_steps`, `IsDoubleWellPeriodicCHStep`,
  `periodicCHDiscreteChemPot_doubleWell_eq`, `doubleWellPeriodicCH_modifiedEnergy_le_of_step`,
  `doubleWellPeriodicCH_modifiedEnergy_antitone`, `doubleWellPeriodicCH_factor_sq_le_of_steps`,
  `doubleWellPeriodicCH_periodicMean_eq_of_step`, `doubleWellPeriodicCH_integral_eq_of_step`,
  `doubleWellPeriodicCH_integral_eq_initial_of_steps`.
* **Shifted Helmholtz and shifted biharmonic**: `periodicShiftedHelmholtzL`,
  `periodicShiftedHelmholtzL_eq_laplacian_add_smul`, `periodicShiftedHelmholtzL_const`,
  `periodicShiftedBiharmonicL`, `periodicShiftedBiharmonicL_eq_comp_helmholtz`,
  `inner_toL2_periodicShiftedBiharmonicL_self`, `periodicShiftedBiharmonicL_const`.
* **Continuous Swift--Hohenberg / PFC model**: `pfcBulkDensity`, `pfcBulkDensity_lower_bound`,
  `pfcBulkDeriv`, `pfc_hasDerivAt_bulkDensity`, `pfc_integrable_bulkDensity`, `pfcFreeEnergy`,
  `pfcFreeEnergy_eq_biharmonic_inner_add_integral`, `pfcFreeEnergy_lower_bound`,
  `pfcChemicalPotentialL2`, `pfcChemicalPotentialL2_const`, `pfcChemicalPotentialL2_inner_eq`,
  `hasFDerivAt_pfcFreeEnergy`, `continuous_pfcFreeEnergy`, `hasFDerivAt_pfcFreeEnergy_four`,
  `pfcContinuousDissipation`, `pfc_hasDerivAt_freeEnergy_of_flow`,
  `pfcContinuousMass_eq_of_trajectory`, `pfcSymbol`, `pfcLinearOp`, `pfcStabilizedSplitting`,
  `pfc_factor_eq_one_of_tdsr`.

## Source correspondence

* `ETD-TDSR.tex`:
  * Section 2.1, Example 4.1
    (`\label{expl1}`, lines 584--607), and Section 4.2.1 (`\label{adp}`,
    lines 741--755): `periodicCubeL2`, `integrable_doubleWellPotential`,
    `ginzburgLandauEnergy_doubleWell_nonneg`, `doubleWellBulkL2`, `doubleWellBulkOpL2`,
    `IsDoubleWellAllenCahnStep`, `doubleWell_modifiedEnergy_le_of_step`,
    `doubleWell_factor_sq_le_of_steps`, `IsDoubleWellPeriodicCHStep`,
    `doubleWellPeriodicCH_modifiedEnergy_le_of_step`, `doubleWellPeriodicCH_factor_sq_le_of_steps`,
    `doubleWellPeriodicCH_integral_eq_of_step`.
  * Section 3.2 (`\label{PFC}`, lines 517--550), Example 4.3 (`\label{expl3}`, lines 690--706),
    and Section 4.2.3 (lines 820--867):
    `periodicShiftedHelmholtzL`, `periodicShiftedBiharmonicL`, `pfcBulkDensity`, `pfcBulkDeriv`,
    `pfcFreeEnergy`, `pfcFreeEnergy_eq_biharmonic_inner_add_integral`, `pfcFreeEnergy_lower_bound`,
    `pfcChemicalPotentialL2`, `pfcChemicalPotentialL2_inner_eq`, `hasFDerivAt_pfcFreeEnergy`,
    `hasFDerivAt_pfcFreeEnergy_four`, `pfcContinuousDissipation`,
    `pfc_hasDerivAt_freeEnergy_of_flow`, `pfcContinuousMass_eq_of_trajectory`, `pfcSymbol`,
    `pfcLinearOp`, `pfcStabilizedSplitting`, `pfc_factor_eq_one_of_tdsr`.

## Formalization Notes

None.
-/

public section
noncomputable section
open Filter MeasureTheory Metric NumericalAnalysis Set Topology UnitAddTorus
open scoped Asymptotics ENNReal InnerProductSpace NNReal

namespace Papers.arxiv_2310_00824

/-! ### 1. Cubic $L^2$ Superposition and Quartic Double-Well Schemes ($d \le 3$) -/

section CubicSuperpositionAndDoubleWell

private theorem memLp_four_of_periodicSobolev_one {d : ℕ} (hd : d ≤ 3) {L : ℝ} [Fact (0 < L)]
    (u : PeriodicSobolev d L 1) :
    MemLp (u.val : UnitAddTorus (Fin d) → ℝ) 4 (periodicBoxMeasure d L) :=
  ((PaperLib.UnitAddTorus.PeriodicSobolev.exists_eLpNorm_six_le_periodicSobolev_one
    hd L).choose_spec.2 u).1.mono_exponent (by norm_num)

private theorem integrable_pow_four_of_periodicSobolev_one {d : ℕ} (hd : d ≤ 3) {L : ℝ}
    [Fact (0 < L)] (u : PeriodicSobolev d L 1) :
    Integrable (fun x : UnitAddTorus (Fin d) ↦ (u.val x) ^ 4) (periodicBoxMeasure d L) := by
  refine ((memLp_four_of_periodicSobolev_one hd u).integrable_norm_rpow
    (by norm_num) (by simp)).congr (Eventually.of_forall fun x ↦ ?_)
  simp only [ENNReal.toReal_ofNat, Real.norm_eq_abs]; rw [Real.rpow_ofNat, Even.pow_abs (by decide)]

private theorem memLp_cube_two_of_periodicSobolev_one {d : ℕ} (hd : d ≤ 3) {L : ℝ} [Fact (0 < L)]
    (u : PeriodicSobolev d L 1) :
    MemLp (fun x : UnitAddTorus (Fin d) ↦ (u.val x) ^ 3) 2 (periodicBoxMeasure d L) := by
  obtain ⟨_, _, h6⟩ :=
    PaperLib.UnitAddTorus.PeriodicSobolev.exists_eLpNorm_six_le_periodicSobolev_one hd L
  have hu6 := (h6 u).1
  have hmeas := (continuous_pow 3).comp_aestronglyMeasurable hu6.aestronglyMeasurable
  rw [memLp_iff, eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by simp) hmeas]
  have hlt6 := hu6.eLpNorm_lt_top
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by simp)
    hu6.aestronglyMeasurable] at hlt6
  simp only [ENNReal.toReal_ofNat, one_div] at hlt6 ⊢
  have hfin := (ENNReal.rpow_lt_top_iff_of_pos (by norm_num : (0 : ℝ) < 6⁻¹)).1 hlt6
  have heq : (∫⁻ x, ‖(u.val x) ^ 3‖ₑ ^ (2 : ℝ) ∂(periodicBoxMeasure d L)) =
      ∫⁻ x, ‖u.val x‖ₑ ^ (6 : ℝ) ∂(periodicBoxMeasure d L) := lintegral_congr fun x ↦ by
    rw [← ofReal_norm, ← ofReal_norm, Real.norm_eq_abs, Real.norm_eq_abs, abs_pow,
      ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
      ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num),
      Real.rpow_ofNat, Real.rpow_ofNat, ← pow_mul]
  rw [heq]; exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) hfin.ne

/-- Cubic Nemytskii superposition operator $u \mapsto u^3 : H^1_{\mathrm{per}}([0, L]^d) \to
L^2([0, L]^d)$ for $d \le 3$ and $0 < L$. -/
def periodicCubeL2 {d : ℕ} (hd : d ≤ 3) {L : ℝ} [Fact (0 < L)] (u : PeriodicSobolev d L 1) :
    Lp ℝ 2 (periodicBoxMeasure d L) :=
  (memLp_cube_two_of_periodicSobolev_one hd u).toLp (fun x ↦ (u.val x) ^ 3)

/-- Almost-everywhere pointwise evaluation of `periodicCubeL2` as $x \mapsto (u(x))^3$. -/
theorem coeFn_periodicCubeL2 {d : ℕ} (hd : d ≤ 3) {L : ℝ} [Fact (0 < L)]
    (u : PeriodicSobolev d L 1) : (periodicCubeL2 hd u : UnitAddTorus (Fin d) → ℝ) =ᵐ[
      periodicBoxMeasure d L] fun x ↦ (u.val x) ^ 3 :=
  (memLp_cube_two_of_periodicSobolev_one hd u).coeFn_toLp

@[simp, grind =] theorem periodicCubeL2_zero {d : ℕ} (hd : d ≤ 3) {L : ℝ} [Fact (0 < L)] :
    periodicCubeL2 hd (0 : PeriodicSobolev d L 1) = 0 := by
  apply Lp.ext; filter_upwards [coeFn_periodicCubeL2 hd (0 : PeriodicSobolev d L 1),
    Lp.coeFn_zero ℝ 2 (periodicBoxMeasure d L)] with x hx h0
  rw [hx, PeriodicSobolev.val_zero, h0, Pi.zero_apply, zero_pow (by decide)]

@[simp, grind =] theorem periodicCubeL2_const {d : ℕ} (hd : d ≤ 3) {L : ℝ} [Fact (0 < L)] (c : ℝ) :
    periodicCubeL2 hd (periodicConstSobolev d L 1 c) =
      PeriodicSobolev.toL2 (periodicConstSobolev d L 0 (c ^ 3)) := by
  apply Lp.ext; filter_upwards [coeFn_periodicCubeL2 hd (periodicConstSobolev d L 1 c),
    coeFn_val_periodicConstSobolev (d := d) (L := L) (m := 1) c,
    coeFn_val_periodicConstSobolev (d := d) (L := L) (m := 0) (c ^ 3)] with x hx hc1 hc3
  rw [hx, hc1, PeriodicSobolev.toL2_apply, hc3]

/-- For $d \le 3$ and $0 < L$, `doubleWellPotential ∘ φ.val` is integrable on $[0, L]^d$ for every
$\varphi \in H^1_{\mathrm{per}}([0, L]^d)$. -/
theorem integrable_doubleWellPotential {d : ℕ} (hd : d ≤ 3) {L : ℝ} [Fact (0 < L)]
    (φ : PeriodicSobolev d L 1) :
    Integrable (fun x : UnitAddTorus (Fin d) ↦ doubleWellPotential (φ.val x))
      (periodicBoxMeasure d L) := by
  have h4 := integrable_pow_four_of_periodicSobolev_one hd φ
  have h2 : Integrable (fun x : UnitAddTorus (Fin d) ↦ (φ.val x) ^ 2) (periodicBoxMeasure d L) :=
    by simpa [Real.norm_eq_abs, sq_abs] using (Lp.memLp φ.val).integrable_sq
  refine (((h4.sub (h2.const_mul 2)).add (integrable_const 1)).div_const 4).congr
    (Eventually.of_forall fun x ↦ ?_)
  simp only [Pi.add_apply, Pi.sub_apply, doubleWellPotential_def]; ring

/-- Nonnegativity $0 \le E[\varphi]$ of the periodic Ginzburg--Landau free energy instantiated with
`doubleWellPotential`. -/
theorem ginzburgLandauEnergy_doubleWell_nonneg (d : ℕ) (L ε : ℝ) [Fact (0 < L)]
    (φ : PeriodicSobolev d L 1) : 0 ≤ ginzburgLandauEnergy d L ε doubleWellPotential φ := by
  rw [ginzburgLandauEnergy_def]
  exact add_nonneg (mul_nonneg (by positivity) (periodicGradEnergy_nonneg φ))
    (integral_nonneg fun x ↦ doubleWellPotential_nonneg (φ.val x))

/-- Cubic double-well bulk derivative operator $f(\varphi) = \varphi^3 - \varphi \in L^2([0, L]^d)$
on $H^1_{\mathrm{per}}([0, L]^d)$ for $d \le 3$ and $0 < L$. -/
def doubleWellBulkL2 {d : ℕ} (hd : d ≤ 3) {L : ℝ} [Fact (0 < L)] (φ : PeriodicSobolev d L 1) :
    Lp ℝ 2 (periodicBoxMeasure d L) := periodicCubeL2 hd φ - PeriodicSobolev.toL2 φ

/-- Almost-everywhere evaluation of `doubleWellBulkL2` as `doubleWellDeriv ∘ φ.val`. -/
theorem coeFn_doubleWellBulkL2 {d : ℕ} (hd : d ≤ 3) {L : ℝ} [Fact (0 < L)]
    (φ : PeriodicSobolev d L 1) : (doubleWellBulkL2 hd φ : UnitAddTorus (Fin d) → ℝ) =ᵐ[
      periodicBoxMeasure d L] fun x ↦ doubleWellDeriv (φ.val x) := by
  filter_upwards [Lp.coeFn_sub (periodicCubeL2 hd φ) (PeriodicSobolev.toL2 φ),
    coeFn_periodicCubeL2 hd φ] with x hsub hcube
  dsimp only [Pi.sub_apply] at hsub
  rw [doubleWellBulkL2, hsub, hcube, PeriodicSobolev.toL2_apply, doubleWellDeriv_def]; ring

/-- Extension of `doubleWellBulkL2` to an $L^2([0, L]^d) \to L^2([0, L]^d)$ bulk operator for
$d \le 3$, agreeing identically with `doubleWellBulkL2` on $H^1_{\mathrm{per}}([0, L]^d)$. -/
def doubleWellBulkOpL2 {d : ℕ} (hd : d ≤ 3) (L : ℝ) [Fact (0 < L)]
    (v : Lp ℝ 2 (periodicBoxMeasure d L)) : Lp ℝ 2 (periodicBoxMeasure d L) := by
  classical exact if hv : MemPeriodicSobolev L 1 v then doubleWellBulkL2 hd ⟨v, hv⟩ else 0

/-- Characterization of `doubleWellBulkOpL2` on elements satisfying `MemPeriodicSobolev L 1 v`. -/
theorem doubleWellBulkOpL2_of_mem {d : ℕ} (hd : d ≤ 3) {L : ℝ} [Fact (0 < L)]
    {v : Lp ℝ 2 (periodicBoxMeasure d L)} (hv : MemPeriodicSobolev L 1 v) :
    doubleWellBulkOpL2 hd L v = doubleWellBulkL2 hd ⟨v, hv⟩ := by
  classical change (if h : MemPeriodicSobolev L 1 v then doubleWellBulkL2 hd ⟨v, h⟩ else 0) = _
  split_ifs; rfl

/-- Evaluation of `doubleWellBulkOpL2` on `PeriodicSobolev.toL2 φ` for $1 \le m$. -/
theorem doubleWellBulkOpL2_toL2 {d : ℕ} (hd : d ≤ 3) {L : ℝ} [Fact (0 < L)]
    {m : ℕ} (hm : 1 ≤ m) (φ : PeriodicSobolev d L m) :
    doubleWellBulkOpL2 hd L (PeriodicSobolev.toL2 φ) =
      doubleWellBulkL2 hd (PeriodicSobolev.toLower hm φ) := by
  rw [PeriodicSobolev.toL2_apply, doubleWellBulkOpL2_of_mem hd (φ.mem.of_le hm)]
  congr 1; apply PeriodicSobolev.ext; rw [PeriodicSobolev.val_toLower]

/-- Fully discrete $(r + 1)$-th order periodic $L^2$ Allen--Cahn TDSR-ETD step on
$H^2_{\mathrm{per}}([0, L]^d)$ ($d \le 3$) instantiated with `doubleWellPotential`. -/
def IsDoubleWellAllenCahnStep (d : ℕ) (hd : d ≤ 3) (L : ℝ) [Fact (0 < L)] (N : ℕ) {r : ℕ}
    (ε s θ tₙ τ₁ : ℝ) (nodes : Fin (r + 1) → ℝ) (R_prev R_next : ℝ)
    (ψ_prev ψ_next : PeriodicSobolev d L 2) (R_past : Fin r → ℝ)
    (ψ_past : Fin r → PeriodicSobolev d L 2) : Prop :=
  IsAllenCahnTDSRETDStep d L N ε s doubleWellPotential (doubleWellBulkOpL2 hd L)
    θ tₙ τ₁ nodes R_prev R_next ψ_prev ψ_next R_past ψ_past

@[simp, grind =] theorem isDoubleWellAllenCahnStep_iff (d : ℕ) (hd : d ≤ 3) (L : ℝ) [Fact (0 < L)]
    (N : ℕ) {r : ℕ} (ε s θ tₙ τ₁ : ℝ) (nodes : Fin (r + 1) → ℝ) (R_prev R_next : ℝ)
    (ψ_prev ψ_next : PeriodicSobolev d L 2) (R_past : Fin r → ℝ)
    (ψ_past : Fin r → PeriodicSobolev d L 2) :
    IsDoubleWellAllenCahnStep d hd L N ε s θ tₙ τ₁ nodes R_prev R_next ψ_prev ψ_next R_past ψ_past ↔
      IsAllenCahnTDSRETDStep d L N ε s doubleWellPotential (doubleWellBulkOpL2 hd L)
        θ tₙ τ₁ nodes R_prev R_next ψ_prev ψ_next R_past ψ_past := by rfl

/-- Explicit `IsPeriodicTDSRETDStep` characterization of `IsDoubleWellAllenCahnStep` directly in
terms of `doubleWellBulkL2` on $H^2_{\mathrm{per}}([0, L]^d)$. -/
theorem isDoubleWellAllenCahnStep_iff_explicit (d : ℕ) (hd : d ≤ 3) (L : ℝ) [Fact (0 < L)]
    (N : ℕ) {r : ℕ} (ε s θ tₙ τ₁ : ℝ) (nodes : Fin (r + 1) → ℝ) (R_prev R_next : ℝ)
    (ψ_prev ψ_next : PeriodicSobolev d L 2) (R_past : Fin r → ℝ)
    (ψ_past : Fin r → PeriodicSobolev d L 2) :
    IsDoubleWellAllenCahnStep d hd L N ε s θ tₙ τ₁ nodes R_prev R_next ψ_prev ψ_next R_past ψ_past ↔
      IsPeriodicTDSRETDStep d L 2 N (allenCahnSymbol L ε s)
        (fun φ ↦ doubleWellBulkL2 hd (PeriodicSobolev.toLower (by decide : 1 ≤ 2) φ) -
          s • PeriodicSobolev.toL2 φ)
        (fun φ ↦ ginzburgLandauEnergy d L ε doubleWellPotential
          (PeriodicSobolev.toLower (by decide : 1 ≤ 2) φ))
        (fun φ ↦ ‖chemicalPotentialL2 d L ε φ
          (doubleWellBulkL2 hd (PeriodicSobolev.toLower (by decide : 1 ≤ 2) φ))‖ ^ 2)
        θ tₙ τ₁ nodes R_prev R_next ψ_prev ψ_next R_past ψ_past := by
  rw [isDoubleWellAllenCahnStep_iff, isAllenCahnTDSRETDStep_def]
  simp only [doubleWellBulkOpL2_toL2 hd (by decide : 1 ≤ 2)]

section DoubleWellAllenCahnLaws
variable {d : ℕ} {hd : d ≤ 3} {L : ℝ} [Fact (0 < L)] {N : ℕ} {ε s θ : ℝ}

/-- Modified discrete energy dissipation for `IsDoubleWellAllenCahnStep`. -/
theorem doubleWell_modifiedEnergy_le_of_step {r : ℕ} {tₙ τ₁ : ℝ} {nodes : Fin (r + 1) → ℝ}
    {R_prev R_next : ℝ} {ψ_prev ψ_next : PeriodicSobolev d L 2}
    {R_past : Fin r → ℝ} {ψ_past : Fin r → PeriodicSobolev d L 2}
    (hstep : IsDoubleWellAllenCahnStep d hd L N ε s θ tₙ τ₁ nodes R_prev R_next ψ_prev ψ_next
      R_past ψ_past) :
    modifiedTDSREnergy (fun φ : PeriodicSobolev d L 2 ↦ ginzburgLandauEnergy d L ε
        doubleWellPotential (PeriodicSobolev.toLower (by decide : 1 ≤ 2) φ)) θ R_next
        (R_next • ψ_next) ≤
      modifiedTDSREnergy (fun φ : PeriodicSobolev d L 2 ↦ ginzburgLandauEnergy d L ε
        doubleWellPotential (PeriodicSobolev.toLower (by decide : 1 ≤ 2) φ)) θ R_prev
        (R_prev • ψ_prev) := by
  rw [isDoubleWellAllenCahnStep_iff, isAllenCahnTDSRETDStep_def] at hstep
  exact modifiedTDSREnergy_le_of_isPeriodicTDSRETDStep hstep

variable {r : ℕ → ℕ} {t τ : ℕ → ℝ} {nodes : (k : ℕ) → Fin (r k + 1) → ℝ}
  {R : ℕ → ℝ} {ψ : ℕ → PeriodicSobolev d L 2}
  {R_past : (k : ℕ) → Fin (r k) → ℝ} {ψ_past : (k : ℕ) → Fin (r k) → PeriodicSobolev d L 2}

/-- Multi-step monotonicity of the modified energy along `IsDoubleWellAllenCahnStep`. -/
theorem doubleWell_modifiedEnergy_antitone
    (hsteps : ∀ k, IsDoubleWellAllenCahnStep d hd L N ε s θ (t k) (τ k) (nodes k)
      (R k) (R (k + 1)) (ψ k) (ψ (k + 1)) (R_past k) (ψ_past k)) :
    Antitone (fun n ↦ modifiedTDSREnergy (fun φ : PeriodicSobolev d L 2 ↦ ginzburgLandauEnergy d L
      ε doubleWellPotential (PeriodicSobolev.toLower (by decide : 1 ≤ 2) φ)) θ (R n) (R n • ψ n)) :=
  modifiedTDSREnergy_antitone_of_step fun k ↦ doubleWell_modifiedEnergy_le_of_step (hsteps k)

/-- Uniform coercivity bound on $(R^n)^2$ along `IsDoubleWellAllenCahnStep` when $0 < \theta$. -/
theorem doubleWell_factor_sq_le_of_steps (hθ : 0 < θ)
    (hsteps : ∀ k, IsDoubleWellAllenCahnStep d hd L N ε s θ (t k) (τ k) (nodes k)
      (R k) (R (k + 1)) (ψ k) (ψ (k + 1)) (R_past k) (ψ_past k)) (n : ℕ) :
    (R n) ^ 2 ≤ 1 + modifiedTDSREnergy (fun φ : PeriodicSobolev d L 2 ↦ ginzburgLandauEnergy d L ε
      doubleWellPotential (PeriodicSobolev.toLower (by decide : 1 ≤ 2) φ)) θ (R 0) (R 0 • ψ 0) /
      θ := by
  simpa only [sub_zero] using factor_sq_le_of_dissipative (R := R) (φ := fun k ↦ R k • ψ k) hθ
    (fun φ ↦ ginzburgLandauEnergy_doubleWell_nonneg d L ε
      (PeriodicSobolev.toLower (by decide : 1 ≤ 2) φ))
    (fun k ↦ doubleWell_modifiedEnergy_le_of_step (hsteps k)) n
end DoubleWellAllenCahnLaws

/-- Fully discrete $(r + 1)$-th order periodic $H^{-1}$ Cahn--Hilliard coarsening TDSR-ETD step on
$H^3_{\mathrm{per}}([0, L]^d)$ ($d \le 3$), specializing `IsPeriodicCahnHilliardTDSRETDStep`. -/
def IsDoubleWellPeriodicCHStep (d : ℕ) (hd : d ≤ 3) (L : ℝ) [Fact (0 < L)] (N : ℕ) {r : ℕ}
    (ε s θ tₙ τ₁ : ℝ) (nodes : Fin (r + 1) → ℝ) (R_prev R_next : ℝ)
    (ψ_prev ψ_next : PeriodicSobolev d L 3) (R_past : Fin r → ℝ)
    (ψ_past : Fin r → PeriodicSobolev d L 3) : Prop :=
  IsPeriodicCahnHilliardTDSRETDStep d L N ε s doubleWellPotential (doubleWellBulkOpL2 hd L)
    θ tₙ τ₁ nodes R_prev R_next ψ_prev ψ_next R_past ψ_past

@[simp, grind =] theorem isDoubleWellPeriodicCHStep_iff (d : ℕ) (hd : d ≤ 3) (L : ℝ) [Fact (0 < L)]
    (N : ℕ) {r : ℕ} (ε s θ tₙ τ₁ : ℝ) (nodes : Fin (r + 1) → ℝ) (R_prev R_next : ℝ)
    (ψ_prev ψ_next : PeriodicSobolev d L 3) (R_past : Fin r → ℝ)
    (ψ_past : Fin r → PeriodicSobolev d L 3) :
    IsDoubleWellPeriodicCHStep d hd L N ε s θ tₙ τ₁ nodes R_prev R_next ψ_prev ψ_next
        R_past ψ_past ↔
      IsPeriodicCahnHilliardTDSRETDStep d L N ε s doubleWellPotential (doubleWellBulkOpL2 hd L)
        θ tₙ τ₁ nodes R_prev R_next ψ_prev ψ_next R_past ψ_past := by rfl

section DoubleWellPeriodicCHLaws
variable {d : ℕ} {hd : d ≤ 3} {L : ℝ} [Fact (0 < L)] {N : ℕ} {ε s θ : ℝ}

/-- Explicit representation of `periodicCHDiscreteChemPot` for the quartic double-well operator. -/
theorem periodicCHDiscreteChemPot_doubleWell_eq (φ : PeriodicSobolev d L 3) :
    periodicCHDiscreteChemPot d L N ε (doubleWellBulkOpL2 hd L) φ = -(ε ^ 2) •
      periodicLaplacianL d L 1 φ + fourierBoxLift d L 1 N
        (doubleWellBulkL2 hd (PeriodicSobolev.toLower (by decide : 1 ≤ 3) φ)) := by
  rw [periodicCHDiscreteChemPot_def, doubleWellBulkOpL2_toL2 hd (by decide : 1 ≤ 3)]

section SingleStep
variable {r : ℕ} {tₙ τ₁ : ℝ} {nodes : Fin (r + 1) → ℝ} {R_prev R_next : ℝ}
  {ψ_prev ψ_next : PeriodicSobolev d L 3}
  {R_past : Fin r → ℝ} {ψ_past : Fin r → PeriodicSobolev d L 3}

/-- Modified discrete energy dissipation for `IsDoubleWellPeriodicCHStep`. -/
theorem doubleWellPeriodicCH_modifiedEnergy_le_of_step
    (hstep : IsDoubleWellPeriodicCHStep d hd L N ε s θ tₙ τ₁ nodes R_prev R_next ψ_prev ψ_next
      R_past ψ_past) :
    modifiedTDSREnergy (fun φ : PeriodicSobolev d L 3 ↦ ginzburgLandauEnergy d L ε
        doubleWellPotential (PeriodicSobolev.toLower (by decide : 1 ≤ 3) φ)) θ R_next
        (R_next • ψ_next) ≤
      modifiedTDSREnergy (fun φ : PeriodicSobolev d L 3 ↦ ginzburgLandauEnergy d L ε
        doubleWellPotential (PeriodicSobolev.toLower (by decide : 1 ≤ 3) φ)) θ R_prev
        (R_prev • ψ_prev) :=
  periodicCahnHilliard_modifiedEnergy_le_of_step hstep

/-- Exact single-step discrete spatial mean conservation for `IsDoubleWellPeriodicCHStep`. -/
theorem doubleWellPeriodicCH_periodicMean_eq_of_step
    (hstep : IsDoubleWellPeriodicCHStep d hd L N ε s θ tₙ τ₁ nodes R_prev R_next ψ_prev ψ_next
      R_past ψ_past) : periodicMean (R_next • ψ_next).val = periodicMean (R_prev • ψ_prev).val :=
  periodicCahnHilliard_periodicMean_eq_of_step hstep

/-- Exact single-step discrete mass conservation for `IsDoubleWellPeriodicCHStep`. -/
theorem doubleWellPeriodicCH_integral_eq_of_step
    (hstep : IsDoubleWellPeriodicCHStep d hd L N ε s θ tₙ τ₁ nodes R_prev R_next ψ_prev ψ_next
      R_past ψ_past) : ∫ x, (R_next • ψ_next).val x ∂(periodicBoxMeasure d L) =
      ∫ x, (R_prev • ψ_prev).val x ∂(periodicBoxMeasure d L) :=
  periodicCahnHilliard_integral_eq_of_step hstep
end SingleStep

section MultiStep
variable {r : ℕ → ℕ} {t τ : ℕ → ℝ} {nodes : (k : ℕ) → Fin (r k + 1) → ℝ}
  {R : ℕ → ℝ} {ψ : ℕ → PeriodicSobolev d L 3}
  {R_past : (k : ℕ) → Fin (r k) → ℝ} {ψ_past : (k : ℕ) → Fin (r k) → PeriodicSobolev d L 3}

/-- Multi-step monotonicity of the modified energy along `IsDoubleWellPeriodicCHStep`. -/
theorem doubleWellPeriodicCH_modifiedEnergy_antitone
    (hsteps : ∀ k, IsDoubleWellPeriodicCHStep d hd L N ε s θ (t k) (τ k) (nodes k)
      (R k) (R (k + 1)) (ψ k) (ψ (k + 1)) (R_past k) (ψ_past k)) :
    Antitone (fun n ↦ modifiedTDSREnergy (fun φ : PeriodicSobolev d L 3 ↦ ginzburgLandauEnergy d L
      ε doubleWellPotential (PeriodicSobolev.toLower (by decide : 1 ≤ 3) φ)) θ (R n) (R n • ψ n)) :=
  modifiedTDSREnergy_antitone_of_step fun k ↦
    doubleWellPeriodicCH_modifiedEnergy_le_of_step (hsteps k)

/-- Uniform coercivity bound on $(R^n)^2$ along `IsDoubleWellPeriodicCHStep` when $0 < \theta$. -/
theorem doubleWellPeriodicCH_factor_sq_le_of_steps (hθ : 0 < θ)
    (hsteps : ∀ k, IsDoubleWellPeriodicCHStep d hd L N ε s θ (t k) (τ k) (nodes k)
      (R k) (R (k + 1)) (ψ k) (ψ (k + 1)) (R_past k) (ψ_past k)) (n : ℕ) :
    (R n) ^ 2 ≤ 1 + modifiedTDSREnergy (fun φ : PeriodicSobolev d L 3 ↦ ginzburgLandauEnergy d L ε
      doubleWellPotential (PeriodicSobolev.toLower (by decide : 1 ≤ 3) φ)) θ (R 0) (R 0 • ψ 0) /
      θ := by
  simpa only [sub_zero] using factor_sq_le_of_dissipative (R := R) (φ := fun k ↦ R k • ψ k) hθ
    (fun φ ↦ ginzburgLandauEnergy_doubleWell_nonneg d L ε
      (PeriodicSobolev.toLower (by decide : 1 ≤ 3) φ))
    (fun k ↦ doubleWellPeriodicCH_modifiedEnergy_le_of_step (hsteps k)) n

/-- Exact multi-step discrete mass conservation along `IsDoubleWellPeriodicCHStep`. -/
theorem doubleWellPeriodicCH_integral_eq_initial_of_steps
    (hsteps : ∀ k, IsDoubleWellPeriodicCHStep d hd L N ε s θ (t k) (τ k) (nodes k)
      (R k) (R (k + 1)) (ψ k) (ψ (k + 1)) (R_past k) (ψ_past k)) (n : ℕ) :
    ∫ x, (R n • ψ n).val x ∂(periodicBoxMeasure d L) =
      ∫ x, (R 0 • ψ 0).val x ∂(periodicBoxMeasure d L) := by
  induction n with
  | zero => rfl
  | succ k ih => exact (doubleWellPeriodicCH_integral_eq_of_step (hsteps k)).trans ih
end MultiStep

end DoubleWellPeriodicCHLaws

/-- **Spatially non-constant nonlinear witnesses for `IsDoubleWellAllenCahnStep`** on `[0, 2π]²`
with Example 4.1 parameters (`ε = 1 / 10, s = 2, N = 3`) and target mode
`example41AllenCahnInitMode` ($\sin 2x \cos 3y$). -/
theorem exists_isDoubleWellAllenCahnStep_and_not_witness :
    ∃ (θ RPos RNeg : ℝ) (ψPrev ψPos ψNeg : PeriodicSobolev 2 (2 * Real.pi) 2),
      0 < θ ∧ 0 < RPos ∧ 0 < RNeg ∧ ψPos ≠ 0 ∧ ψNeg ≠ 0 ∧
      RPos • ψPos = example41AllenCahnInitMode ∧ periodicMean ψPos.val = 0 ∧
      IsDoubleWellAllenCahnStep 2 (by decide) (2 * Real.pi) 3 (1 / 10) 2 θ 0 (1 / 10)
        (etdAMNodes0 0 (1 / 10)) 1 RPos ψPrev ψPos ![] ![] ∧
      ¬ IsDoubleWellAllenCahnStep 2 (by decide) (2 * Real.pi) 3 (1 / 10) 2 θ 0 (1 / 10)
          (etdAMNodes0 0 (1 / 10)) 1 RNeg ψPrev ψNeg ![] ![] := by
  have hzm : torusCosCoeff example41AllenCahnInitMode.val 0 = 0 := by
    rw [← periodicMean_def, periodicMean_example41AllenCahnInitMode]
  obtain ⟨θ, RPos, RNeg, ψPrev, ψPos, ψNeg, hθ, hR, hRN, hP, hN, hprod, hm, hstep, hnstep⟩ :=
    exists_isPeriodicTDSRETDStep_backward_of_mode (d := 2) (L := 2 * Real.pi) (m := 2) (N := 3)
      (allenCahnSymbol_neg_k (2 * Real.pi) (1 / 10) 2)
      (fun φ ↦ doubleWellBulkOpL2 (by decide : 2 ≤ 3) (2 * Real.pi) (PeriodicSobolev.toL2 φ) -
        (2 : ℝ) • PeriodicSobolev.toL2 φ)
      (fun φ ↦ ginzburgLandauEnergy 2 (2 * Real.pi) (1 / 10) doubleWellPotential
        (PeriodicSobolev.toLower (by omega) φ))
      (fun φ ↦ ‖chemicalPotentialL2 2 (2 * Real.pi) (1 / 10) φ
        (doubleWellBulkOpL2 (by decide : 2 ≤ 3) (2 * Real.pi) (PeriodicSobolev.toL2 φ))‖ ^ 2)
      (fun _ ↦ sq_nonneg _) 0 (by norm_num : (0 : ℝ) < 1 / 10)
      example41AllenCahnInitMode_ne_zero fourierBoxProj_example41AllenCahnInitMode hzm
  refine ⟨θ, RPos, RNeg, ψPrev, ψPos, ψNeg, hθ, hR, hRN, hP, hN, hprod, hm, ?_, ?_⟩
  · rwa [isDoubleWellAllenCahnStep_iff, isAllenCahnTDSRETDStep_def]
  · rwa [isDoubleWellAllenCahnStep_iff, isAllenCahnTDSRETDStep_def]

/-- **Spatially non-constant nonlinear witnesses for `IsDoubleWellPeriodicCHStep`** on `[0, 2π]²`
with `ε = 1 / 20, s = 2, N = 1` and oscillatory zero-mean target mode lifted from
`allenCahnInitMode`. -/
theorem exists_isDoubleWellPeriodicCHStep_and_not_witness :
    ∃ (θ RPos RNeg : ℝ) (ψPrev ψPos ψNeg : PeriodicSobolev 2 (2 * Real.pi) 3),
      0 < θ ∧ 0 < RPos ∧ 0 < RNeg ∧ ψPos ≠ 0 ∧ ψNeg ≠ 0 ∧ periodicMean ψPos.val = 0 ∧
      IsDoubleWellPeriodicCHStep 2 (by decide) (2 * Real.pi) 1 (1 / 20) 2 θ 0 (1 / 10)
        (etdAMNodes0 0 (1 / 10)) 1 RPos ψPrev ψPos ![] ![] ∧
      ¬ IsDoubleWellPeriodicCHStep 2 (by decide) (2 * Real.pi) 1 (1 / 20) 2 θ 0 (1 / 10)
          (etdAMNodes0 0 (1 / 10)) 1 RNeg ψPrev ψNeg ![] ![] := by
  let φ₁ : PeriodicSobolev 2 (2 * Real.pi) 3 :=
    fourierBoxLift 2 (2 * Real.pi) 3 1 (PeriodicSobolev.toL2 allenCahnInitMode)
  have hw_mem : allenCahnWavevec ∈ fourierBoxModes 2 1 := by
    rw [mem_fourierBoxModes]; intro i; fin_cases i <;> simp [allenCahnWavevec_def]
  have hφ₁_ne : φ₁ ≠ 0 := fun h0 ↦ by
    have hc := congrArg
      (fun v : PeriodicSobolev 2 (2 * Real.pi) 3 ↦ torusCosCoeff v.val allenCahnWavevec) h0
    dsimp only [φ₁] at hc
    rw [torusCosCoeff_fourierBoxLift, PeriodicSobolev.toL2_apply, torusCosCoeff_allenCahnInitMode,
      PeriodicSobolev.val_zero, torusCosCoeff_zero_periodic Real.two_pi_pos] at hc
    simp [hw_mem] at hc
  have hφ₁_proj : fourierBoxProj 2 (2 * Real.pi) 3 1 φ₁ = φ₁ := by
    apply PeriodicSobolev.ext
    refine eq_of_torusCoeff_eq_periodic Real.two_pi_pos (fun k ↦ ?_) (fun k ↦ ?_)
    · dsimp only [φ₁]; rw [torusCosCoeff_fourierBoxProj, torusCosCoeff_fourierBoxLift]
      split_ifs <;> rfl
    · dsimp only [φ₁]; rw [torusSinCoeff_fourierBoxProj, torusSinCoeff_fourierBoxLift]
      split_ifs <;> rfl
  have hφ₁_zm : torusCosCoeff φ₁.val 0 = 0 := by
    dsimp only [φ₁]
    rw [torusCosCoeff_fourierBoxLift, PeriodicSobolev.toL2_apply, torusCosCoeff_allenCahnInitMode]
    have h0a : (0 : Fin 2 → ℤ) ≠ allenCahnWavevec := fun h ↦ by
      have := congrFun h 0; simp [allenCahnWavevec_def] at this
    have h0b : (0 : Fin 2 → ℤ) ≠ -allenCahnWavevec := fun h ↦
      h0a (by simpa using congrArg Neg.neg h)
    simp [h0a, h0b]
  obtain ⟨θ, RPos, RNeg, ψPrev, ψPos, ψNeg, hθ, hR, hRN, hP, hN, _, hm, hstep, hnstep⟩ :=
    exists_isPeriodicTDSRETDStep_backward_of_mode (d := 2) (L := 2 * Real.pi) (m := 3) (N := 1)
      (cahnHilliardSymbol_neg_k (2 * Real.pi) (1 / 20) 2)
      (fun φ ↦ -PeriodicSobolev.toL2 (periodicLaplacianL 2 (2 * Real.pi) 0
        (fourierBoxLift 2 (2 * Real.pi) 2 1
          (doubleWellBulkOpL2 (by decide : 2 ≤ 3) (2 * Real.pi) (PeriodicSobolev.toL2 φ) -
            (2 : ℝ) • PeriodicSobolev.toL2 φ))))
      (fun φ ↦ ginzburgLandauEnergy 2 (2 * Real.pi) (1 / 20) doubleWellPotential
        (PeriodicSobolev.toLower (by omega) φ))
      (fun φ ↦ periodicGradEnergy 2 (2 * Real.pi)
        (periodicCHDiscreteChemPot 2 (2 * Real.pi) 1 (1 / 20)
          (doubleWellBulkOpL2 (by decide : 2 ≤ 3) (2 * Real.pi)) φ))
      (fun φ ↦ periodicGradEnergy_nonneg _) 0 (by norm_num : (0 : ℝ) < 1 / 10)
      hφ₁_ne hφ₁_proj hφ₁_zm
  refine ⟨θ, RPos, RNeg, ψPrev, ψPos, ψNeg, hθ, hR, hRN, hP, hN, hm, ?_, ?_⟩
  · rwa [isDoubleWellPeriodicCHStep_iff, isPeriodicCahnHilliardTDSRETDStep_def]
  · rwa [isDoubleWellPeriodicCHStep_iff, isPeriodicCahnHilliardTDSRETDStep_def]

end CubicSuperpositionAndDoubleWell

/-! ### 2. Shifted Periodic Helmholtz and Shifted Biharmonic Operators -/

section ShiftedHelmholtzAndBiharmonic

/-- Shifted periodic Helmholtz operator $\Delta + \sigma I : H^{m+2}_{\mathrm{per}}([0, L]^d) \to
H^m_{\mathrm{per}}([0, L]^d)$ with Fourier symbol $\sigma - |2\pi k / L|^2$. -/
def periodicShiftedHelmholtzL (d : ℕ) (L : ℝ) [Fact (0 < L)] (m : ℕ) (σ : ℝ) :
    PeriodicSobolev d L (m + 2) →L[ℝ] PeriodicSobolev d L m :=
  periodicMultiplierCLM (d := d) (L := L) (m := m) (s := 1)
    (fun k ↦ σ - periodicFreqSq L k) (fun k ↦ by simp) ⟨|σ| + 1, fun k ↦ by
      have hx := periodicFreqSq_nonneg L k; rw [pow_one, sub_eq_add_neg]
      have habs := abs_add_le σ (-periodicFreqSq L k)
      rw [abs_neg, abs_of_nonneg hx] at habs; nlinarith [abs_nonneg σ]⟩

@[simp] theorem torusCosCoeff_periodicShiftedHelmholtzL {d : ℕ} {L : ℝ} [Fact (0 < L)] {m : ℕ}
    (σ : ℝ) (u : PeriodicSobolev d L (m + 2)) (k : Fin d → ℤ) :
    torusCosCoeff (periodicShiftedHelmholtzL d L m σ u).val k =
      (σ - periodicFreqSq L k) * torusCosCoeff u.val k :=
  torusCosCoeff_periodicMultiplierCLM (m := m) (s := 1) _ _ _ u k
@[simp] theorem torusSinCoeff_periodicShiftedHelmholtzL {d : ℕ} {L : ℝ} [Fact (0 < L)] {m : ℕ}
    (σ : ℝ) (u : PeriodicSobolev d L (m + 2)) (k : Fin d → ℤ) :
    torusSinCoeff (periodicShiftedHelmholtzL d L m σ u).val k =
      (σ - periodicFreqSq L k) * torusSinCoeff u.val k :=
  torusSinCoeff_periodicMultiplierCLM (m := m) (s := 1) _ _ _ u k

/-- Operator decomposition $(\Delta + \sigma I) u = \Delta u + \sigma u$ in
$H^m_{\mathrm{per}}([0, L]^d)$. -/
theorem periodicShiftedHelmholtzL_eq_laplacian_add_smul {d : ℕ} {L : ℝ} [hL : Fact (0 < L)]
    {m : ℕ} (σ : ℝ) (u : PeriodicSobolev d L (m + 2)) :
    periodicShiftedHelmholtzL d L m σ u =
      periodicLaplacianL d L m u + σ • PeriodicSobolev.toLower (Nat.le_add_right m 2) u := by
  apply PeriodicSobolev.ext; refine eq_of_torusCoeff_eq_periodic hL.out (fun k ↦ ?_) (fun k ↦ ?_)
  · simp only [torusCosCoeff_periodicShiftedHelmholtzL, PeriodicSobolev.val_add,
      torusCosCoeff_add_periodic hL.out, torusCosCoeff_periodicLaplacianL, PeriodicSobolev.val_smul,
      torusCosCoeff_smul_periodic hL.out, PeriodicSobolev.val_toLower]; ring
  · simp only [torusSinCoeff_periodicShiftedHelmholtzL, PeriodicSobolev.val_add,
      torusSinCoeff_add_periodic hL.out, torusSinCoeff_periodicLaplacianL, PeriodicSobolev.val_smul,
      torusSinCoeff_smul_periodic hL.out, PeriodicSobolev.val_toLower]; ring

@[simp, grind =] theorem periodicShiftedHelmholtzL_const {d : ℕ} {L : ℝ} [hL : Fact (0 < L)]
    {m : ℕ} (σ c : ℝ) : periodicShiftedHelmholtzL d L m σ (periodicConstSobolev d L (m + 2) c) =
      periodicConstSobolev d L m (σ * c) := by
  apply PeriodicSobolev.ext; refine eq_of_torusCoeff_eq_periodic hL.out (fun k ↦ ?_) (fun _ ↦ by
    simp)
  rw [torusCosCoeff_periodicShiftedHelmholtzL, torusCosCoeff_periodicConstSobolev,
    torusCosCoeff_periodicConstSobolev]; by_cases hk : k = 0 <;> simp [hk]

/-- Shifted periodic biharmonic operator $(\Delta + \sigma I)^2 : H^{m+4}_{\mathrm{per}}([0, L]^d)
\to H^m_{\mathrm{per}}([0, L]^d)$ with Fourier symbol $(\sigma - |2\pi k / L|^2)^2$. -/
def periodicShiftedBiharmonicL (d : ℕ) (L : ℝ) [Fact (0 < L)] (m : ℕ) (σ : ℝ) :
    PeriodicSobolev d L (m + 4) →L[ℝ] PeriodicSobolev d L m :=
  periodicMultiplierCLM (d := d) (L := L) (m := m) (s := 2)
    (fun k ↦ (σ - periodicFreqSq L k) ^ 2) (fun k ↦ by simp) ⟨(|σ| + 1) ^ 2, fun k ↦ by
      have hx := periodicFreqSq_nonneg L k
      rw [abs_of_nonneg (sq_nonneg _), ← mul_pow, ← sq_abs (σ - periodicFreqSq L k), sub_eq_add_neg]
      have habs := abs_add_le σ (-periodicFreqSq L k)
      rw [abs_neg, abs_of_nonneg hx] at habs
      exact pow_le_pow_left₀ (abs_nonneg _) (by nlinarith [abs_nonneg σ]) 2⟩

@[simp] theorem torusCosCoeff_periodicShiftedBiharmonicL {d : ℕ} {L : ℝ} [Fact (0 < L)] {m : ℕ}
    (σ : ℝ) (u : PeriodicSobolev d L (m + 4)) (k : Fin d → ℤ) :
    torusCosCoeff (periodicShiftedBiharmonicL d L m σ u).val k =
      (σ - periodicFreqSq L k) ^ 2 * torusCosCoeff u.val k :=
  torusCosCoeff_periodicMultiplierCLM (m := m) (s := 2) _ _ _ u k
@[simp] theorem torusSinCoeff_periodicShiftedBiharmonicL {d : ℕ} {L : ℝ} [Fact (0 < L)] {m : ℕ}
    (σ : ℝ) (u : PeriodicSobolev d L (m + 4)) (k : Fin d → ℤ) :
    torusSinCoeff (periodicShiftedBiharmonicL d L m σ u).val k =
      (σ - periodicFreqSq L k) ^ 2 * torusSinCoeff u.val k :=
  torusSinCoeff_periodicMultiplierCLM (m := m) (s := 2) _ _ _ u k

/-- Operator factorization $(\Delta + \sigma I)^2 u = (\Delta + \sigma I)((\Delta + \sigma I) u)$
in $H^m_{\mathrm{per}}([0, L]^d)$. -/
theorem periodicShiftedBiharmonicL_eq_comp_helmholtz {d : ℕ} {L : ℝ} [hL : Fact (0 < L)]
    {m : ℕ} (σ : ℝ) (u : PeriodicSobolev d L (m + 4)) :
    periodicShiftedBiharmonicL d L m σ u =
      periodicShiftedHelmholtzL d L m σ (periodicShiftedHelmholtzL d L (m + 2) σ u) := by
  apply PeriodicSobolev.ext; refine eq_of_torusCoeff_eq_periodic hL.out (fun k ↦ ?_) (fun k ↦ ?_)
  · simp only [torusCosCoeff_periodicShiftedBiharmonicL,
      torusCosCoeff_periodicShiftedHelmholtzL]; ring
  · simp only [torusSinCoeff_periodicShiftedBiharmonicL,
      torusSinCoeff_periodicShiftedHelmholtzL]; ring

/-- Periodic integration-by-parts identity
$\langle u, (\Delta + \sigma I)^2 u \rangle_{L^2([0, L]^d)} =
\|(\Delta + \sigma I) u\|_{L^2([0, L]^d)}^2$ for $u \in H^4_{\mathrm{per}}([0, L]^d)$. -/
theorem inner_toL2_periodicShiftedBiharmonicL_self {d : ℕ} {L : ℝ} [hL : Fact (0 < L)]
    (σ : ℝ) (u : PeriodicSobolev d L 4) :
    ⟪PeriodicSobolev.toL2 u, PeriodicSobolev.toL2 (periodicShiftedBiharmonicL d L 0 σ u)⟫_ℝ =
      ‖PeriodicSobolev.toL2 (periodicShiftedHelmholtzL d L 0 σ
        (PeriodicSobolev.toLower (by decide : 2 ≤ 4) u))‖ ^ 2 := by
  simp only [PeriodicSobolev.toL2_apply]; refine (hasSum_inner_periodicBoxMeasure hL.out _
    _).unique ((hasSum_norm_sq_periodicBoxMeasure hL.out _).congr_fun fun k ↦ ?_)
  simp only [torusCosCoeff_periodicShiftedBiharmonicL, torusSinCoeff_periodicShiftedBiharmonicL,
    torusCosCoeff_periodicShiftedHelmholtzL, torusSinCoeff_periodicShiftedHelmholtzL,
    PeriodicSobolev.val_toLower]; ring

@[simp, grind =] theorem periodicShiftedBiharmonicL_const {d : ℕ} {L : ℝ} [hL : Fact (0 < L)]
    {m : ℕ} (σ c : ℝ) : periodicShiftedBiharmonicL d L m σ (periodicConstSobolev d L (m + 4) c) =
      periodicConstSobolev d L m (σ ^ 2 * c) := by
  apply PeriodicSobolev.ext; refine eq_of_torusCoeff_eq_periodic hL.out (fun k ↦ ?_) (fun _ ↦ by
    simp)
  rw [torusCosCoeff_periodicShiftedBiharmonicL, torusCosCoeff_periodicConstSobolev,
    torusCosCoeff_periodicConstSobolev]; by_cases hk : k = 0 <;> simp [hk]

end ShiftedHelmholtzAndBiharmonic

/-! ### 3. Continuous Phase-Field Crystal Model: Free Energy, Variational Derivative & TDSR -/

section ContinuousPFCModel

/-- Swift--Hohenberg / Phase-Field Crystal polynomial bulk energy density
$f_{\mathrm{bulk}}(u) = \frac{1}{4} u^4 - \frac{\delta}{2} u^2$. -/
def pfcBulkDensity (δ u : ℝ) : ℝ := u ^ 4 / 4 - (δ / 2) * u ^ 2
theorem pfcBulkDensity_def (δ u : ℝ) : pfcBulkDensity δ u = u ^ 4 / 4 - (δ / 2) * u ^ 2 := by rfl
@[simp, grind =] theorem pfcBulkDensity_zero (δ : ℝ) : pfcBulkDensity δ 0 = 0 := by
  simp [pfcBulkDensity_def]

/-- Sharp global lower bound $-\delta^2 / 4 \le f_{\mathrm{bulk}}(u)$ for all $\delta, u \in
\mathbb{R}$. -/
theorem pfcBulkDensity_lower_bound (δ u : ℝ) : -(δ ^ 2 / 4) ≤ pfcBulkDensity δ u := by
  rw [pfcBulkDensity_def]; linarith [show 0 ≤ (u ^ 2 - δ) ^ 2 / 4 by positivity]

/-- Cubic bulk derivative $f_{\mathrm{bulk}}'(u) = u^3 - \delta u$ of `pfcBulkDensity`. -/
def pfcBulkDeriv (δ u : ℝ) : ℝ := u ^ 3 - δ * u
theorem pfcBulkDeriv_def (δ u : ℝ) : pfcBulkDeriv δ u = u ^ 3 - δ * u := by rfl

/-- Pointwise derivative `HasDerivAt (pfcBulkDensity δ) (pfcBulkDeriv δ u) u`. -/
theorem pfc_hasDerivAt_bulkDensity (δ u : ℝ) :
    HasDerivAt (pfcBulkDensity δ) (pfcBulkDeriv δ u) u := by
  rw [funext (pfcBulkDensity_def δ), pfcBulkDeriv_def]
  have h4 : HasDerivAt (fun x : ℝ ↦ x ^ 4 / 4) ((4 * u ^ 3) / 4) u := by
    simpa using (hasDerivAt_pow 4 u).div_const 4
  have h2 : HasDerivAt (fun x : ℝ ↦ (δ / 2) * x ^ 2) ((δ / 2) * (2 * u)) u := by
    simpa using (hasDerivAt_pow 2 u).const_mul (δ / 2)
  convert h4.sub h2 using 1; ring

/-- For $d \le 3$ and $0 < L$, `pfcBulkDensity δ ∘ φ.val` is integrable on $[0, L]^d$ for every
$\varphi \in H^1_{\mathrm{per}}([0, L]^d)$. -/
theorem pfc_integrable_bulkDensity {d : ℕ} (hd : d ≤ 3) {L : ℝ} [Fact (0 < L)] (δ : ℝ)
    (φ : PeriodicSobolev d L 1) :
    Integrable (fun x : UnitAddTorus (Fin d) ↦ pfcBulkDensity δ (φ.val x))
      (periodicBoxMeasure d L) := by
  have h4 := (integrable_pow_four_of_periodicSobolev_one hd φ).div_const 4
  have h2 : Integrable (fun x : UnitAddTorus (Fin d) ↦ (φ.val x) ^ 2) (periodicBoxMeasure d L) :=
    by simpa [Real.norm_eq_abs, sq_abs] using (Lp.memLp φ.val).integrable_sq
  exact (h4.sub (h2.const_mul (δ / 2))).congr (Eventually.of_forall fun x ↦ by
    simp only [Pi.sub_apply, pfcBulkDensity_def])

/-- **Swift--Hohenberg / Phase-Field Crystal free energy functional**
$E_p[\phi] = \frac{1}{2} \|(\Delta + \sigma I)\phi\|_{L^2([0, L]^d)}^2 +
\int_{[0, L]^d} (\frac{1}{4}\phi^4 - \frac{\delta}{2}\phi^2)\,d\mathbf{x}$ on
$H^2_{\mathrm{per}}([0, L]^d)$. -/
def pfcFreeEnergy (d : ℕ) (L σ δ : ℝ) [Fact (0 < L)] (φ : PeriodicSobolev d L 2) : ℝ :=
  (1 / 2 : ℝ) * ‖PeriodicSobolev.toL2 (periodicShiftedHelmholtzL d L 0 σ φ)‖ ^ 2 +
    ∫ x, pfcBulkDensity δ (φ.val x) ∂(periodicBoxMeasure d L)
theorem pfcFreeEnergy_def (d : ℕ) (L σ δ : ℝ) [Fact (0 < L)] (φ : PeriodicSobolev d L 2) :
    pfcFreeEnergy d L σ δ φ =
      (1 / 2 : ℝ) * ‖PeriodicSobolev.toL2 (periodicShiftedHelmholtzL d L 0 σ φ)‖ ^ 2 +
        ∫ x, pfcBulkDensity δ (φ.val x) ∂(periodicBoxMeasure d L) := by rfl

@[simp, grind =] theorem pfcFreeEnergy_zero (d : ℕ) (L σ δ : ℝ) [Fact (0 < L)] :
    pfcFreeEnergy d L σ δ 0 = 0 := by
  rw [pfcFreeEnergy_def, map_zero, map_zero, norm_zero]
  have hae : (fun x : UnitAddTorus (Fin d) ↦ pfcBulkDensity δ
      ((0 : PeriodicSobolev d L 2).val x)) =ᵐ[periodicBoxMeasure d L] fun _ ↦ 0 := by
    filter_upwards [Lp.coeFn_zero ℝ 2 (periodicBoxMeasure d L)] with x hx
    rw [PeriodicSobolev.val_zero, hx, Pi.zero_apply, pfcBulkDensity_zero]
  rw [integral_congr_ae hae, integral_zero]; ring

/-- Shifted-biharmonic inner-product representation
$E_p[\phi] = \frac{1}{2}\langle \phi, (\Delta + \sigma I)^2\phi\rangle_{L^2([0, L]^d)} +
\int_{[0, L]^d} (\frac{1}{4}\phi^4 - \frac{\delta}{2}\phi^2)\,d\mathbf{x}$ for
$\phi \in H^4_{\mathrm{per}}([0, L]^d)$. -/
theorem pfcFreeEnergy_eq_biharmonic_inner_add_integral {d : ℕ} {L : ℝ} [Fact (0 < L)]
    (σ δ : ℝ) (φ : PeriodicSobolev d L 4) :
    pfcFreeEnergy d L σ δ (PeriodicSobolev.toLower (by decide : 2 ≤ 4) φ) =
      (1 / 2 : ℝ) * ⟪PeriodicSobolev.toL2 φ,
          PeriodicSobolev.toL2 (periodicShiftedBiharmonicL d L 0 σ φ)⟫_ℝ +
        ∫ x, pfcBulkDensity δ (φ.val x) ∂(periodicBoxMeasure d L) := by
  rw [pfcFreeEnergy_def, inner_toL2_periodicShiftedBiharmonicL_self, PeriodicSobolev.val_toLower]

/-- **Global coercivity lower bound for `pfcFreeEnergy` ($d \le 3$)**:
$-(\delta^2 / 4) L^d \le E_p[\phi]$ for every $\phi \in H^2_{\mathrm{per}}([0, L]^d)$. -/
theorem pfcFreeEnergy_lower_bound {d : ℕ} (hd : d ≤ 3) {L : ℝ} [hL : Fact (0 < L)]
    (σ δ : ℝ) (φ : PeriodicSobolev d L 2) : -(δ ^ 2 / 4) * L ^ d ≤ pfcFreeEnergy d L σ δ φ := by
  rw [pfcFreeEnergy_def]
  have hint := pfc_integrable_bulkDensity hd δ (PeriodicSobolev.toLower (by decide : 1 ≤ 2) φ)
  rw [PeriodicSobolev.val_toLower] at hint
  have hc : ∫ _ : UnitAddTorus (Fin d), -(δ ^ 2 / 4) ∂(periodicBoxMeasure d L) =
      -(δ ^ 2 / 4) * L ^ d := by
    rw [integral_const, smul_eq_mul, periodicBoxMeasure_real_univ d hL.out.le, mul_comm]
  have hlow := hc ▸ integral_mono_ae (integrable_const _) hint
    (Eventually.of_forall fun x ↦ pfcBulkDensity_lower_bound δ (φ.val x))
  linarith [show 0 ≤
    (1 / 2 : ℝ) * ‖PeriodicSobolev.toL2 (periodicShiftedHelmholtzL d L 0 σ φ)‖ ^ 2 by positivity]

/-- **Phase-Field Crystal chemical potential**
$\mu_p(\phi) = (\Delta + \sigma I)^2 \phi + \phi^3 - \delta \phi \in L^2([0, L]^d)$ for
$\phi \in H^4_{\mathrm{per}}([0, L]^d)$ and $d \le 3$. -/
def pfcChemicalPotentialL2 (d : ℕ) (hd : d ≤ 3) (L σ δ : ℝ) [Fact (0 < L)]
    (φ : PeriodicSobolev d L 4) : Lp ℝ 2 (periodicBoxMeasure d L) :=
  PeriodicSobolev.toL2 (periodicShiftedBiharmonicL d L 0 σ φ) +
    periodicCubeL2 hd (PeriodicSobolev.toLower (by decide : 1 ≤ 4) φ) - δ • PeriodicSobolev.toL2 φ
theorem pfcChemicalPotentialL2_def (d : ℕ) (hd : d ≤ 3) (L σ δ : ℝ) [Fact (0 < L)]
    (φ : PeriodicSobolev d L 4) : pfcChemicalPotentialL2 d hd L σ δ φ =
      PeriodicSobolev.toL2 (periodicShiftedBiharmonicL d L 0 σ φ) +
        periodicCubeL2 hd (PeriodicSobolev.toLower (by decide : 1 ≤ 4) φ) -
        δ • PeriodicSobolev.toL2 φ := by rfl

/-- Exact evaluation of `pfcChemicalPotentialL2` on spatially constant periodic states
$\phi \equiv c$, yielding the constant $c (\sigma^2 - \delta + c^2)$. -/
theorem pfcChemicalPotentialL2_const (d : ℕ) (hd : d ≤ 3) (L σ δ : ℝ) [hL : Fact (0 < L)] (c : ℝ) :
    pfcChemicalPotentialL2 d hd L σ δ (periodicConstSobolev d L 4 c) =
      PeriodicSobolev.toL2 (periodicConstSobolev d L 0 (c * (σ ^ 2 - δ + c ^ 2))) := by
  rw [pfcChemicalPotentialL2_def, periodicShiftedBiharmonicL_const (m := 0) σ c,
    periodicConstSobolev_toLower, periodicCubeL2_const]
  refine eq_of_torusCoeff_eq_periodic hL.out (fun k ↦ ?_) (fun k ↦ ?_)
  · simp only [torusCosCoeff_sub_periodic hL.out, torusCosCoeff_add_periodic hL.out,
      torusCosCoeff_smul_periodic hL.out, PeriodicSobolev.toL2_apply,
      torusCosCoeff_periodicConstSobolev]
    by_cases hk : k = 0
    · subst hk; simp only [↓reduceIte]; ring
    · simp [hk]
  · simp only [torusSinCoeff_sub_periodic hL.out, torusSinCoeff_add_periodic hL.out,
      torusSinCoeff_smul_periodic hL.out, PeriodicSobolev.toL2_apply,
      torusSinCoeff_periodicConstSobolev, mul_zero, add_zero, sub_self]

/-- Variational $L^2([0, L]^d)$ pairing identity for `pfcChemicalPotentialL2` against any test
function $v \in H^2_{\mathrm{per}}([0, L]^d)$. -/
theorem pfcChemicalPotentialL2_inner_eq {d : ℕ} (hd : d ≤ 3) {L : ℝ} [hL : Fact (0 < L)]
    (σ δ : ℝ) (φ : PeriodicSobolev d L 4) (v : PeriodicSobolev d L 2) :
    ⟪pfcChemicalPotentialL2 d hd L σ δ φ, PeriodicSobolev.toL2 v⟫_ℝ =
      ⟪PeriodicSobolev.toL2
          (periodicShiftedHelmholtzL d L 0 σ (PeriodicSobolev.toLower (by decide : 2 ≤ 4) φ)),
        PeriodicSobolev.toL2 (periodicShiftedHelmholtzL d L 0 σ v)⟫_ℝ +
      ⟪periodicCubeL2 hd (PeriodicSobolev.toLower (by decide : 1 ≤ 4) φ) -
          δ • PeriodicSobolev.toL2 φ, PeriodicSobolev.toL2 v⟫_ℝ := by
  have hbih : ⟪PeriodicSobolev.toL2 (periodicShiftedBiharmonicL d L 0 σ φ),
      PeriodicSobolev.toL2 v⟫_ℝ = ⟪PeriodicSobolev.toL2
        (periodicShiftedHelmholtzL d L 0 σ (PeriodicSobolev.toLower (by decide : 2 ≤ 4) φ)),
      PeriodicSobolev.toL2 (periodicShiftedHelmholtzL d L 0 σ v)⟫_ℝ := by
    simp only [PeriodicSobolev.toL2_apply]; refine (hasSum_inner_periodicBoxMeasure hL.out _
      _).unique ((hasSum_inner_periodicBoxMeasure hL.out _ _).congr_fun fun k ↦ ?_)
    simp only [torusCosCoeff_periodicShiftedBiharmonicL, torusSinCoeff_periodicShiftedBiharmonicL,
      torusCosCoeff_periodicShiftedHelmholtzL, torusSinCoeff_periodicShiftedHelmholtzL,
      PeriodicSobolev.val_toLower]; ring
  rw [pfcChemicalPotentialL2_def, add_sub_assoc, inner_add_left, hbih]

private theorem hasFDerivAt_of_quadratic_remainder {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : E → ℝ} {l : E →L[ℝ] ℝ} {φ : E} {M : ℝ}
    (hrem : ∀ u : E, ‖u - φ‖ ≤ 1 → |f u - f φ - l (u - φ)| ≤ M * ‖u - φ‖ ^ 2) :
    HasFDerivAt f l φ := by
  let r : E → ℝ := fun u ↦ f u - f φ - l (u - φ)
  have hbigO : r =O[𝓝 φ] fun u ↦ ‖u - φ‖ ^ 2 := Asymptotics.IsBigO.of_bound M <| by
    filter_upwards [Metric.closedBall_mem_nhds φ zero_lt_one] with u hu
    rw [mem_closedBall, dist_eq_norm] at hu; rw [Real.norm_eq_abs, norm_pow, norm_norm]
    exact hrem u hu
  have hsum := (hbigO.hasFDerivAt (by decide : 1 < 2)).add
    (by simpa using (l.hasFDerivAt.comp φ ((hasFDerivAt_id φ).sub_const φ)).const_add (f φ) :
      HasFDerivAt (fun u : E ↦ f φ + l (u - φ)) l φ)
  rwa [show (r + fun u : E ↦ f φ + l (u - φ)) = f by ext u; dsimp only [Pi.add_apply, r]; ring,
    zero_add] at hsum

private theorem hasFDerivAt_pfcBulkIntegral {d : ℕ} (hd : d ≤ 3) {L : ℝ} [hL : Fact (0 < L)]
    (δ : ℝ) (φ : PeriodicSobolev d L 2) :
    HasFDerivAt
      (fun u : PeriodicSobolev d L 2 ↦ ∫ x, pfcBulkDensity δ (u.val x) ∂(periodicBoxMeasure d L))
      ((innerSL ℝ (periodicCubeL2 hd (PeriodicSobolev.toLower (by decide : 1 ≤ 2) φ) -
        δ • PeriodicSobolev.toL2 φ)).comp PeriodicSobolev.toL2) φ := by
  let fBulk : Lp ℝ 2 (periodicBoxMeasure d L) :=
    periodicCubeL2 hd (PeriodicSobolev.toLower (by decide : 1 ≤ 2) φ) - δ • PeriodicSobolev.toL2 φ
  obtain ⟨C, hC_pos, hAgmon⟩ :=
    PaperLib.UnitAddTorus.PeriodicSobolev.exists_continuous_rep_and_sup_bound
      (d := d) (m := 2) (by omega) L
  obtain ⟨φCont, hφ_ae, hφ_pt⟩ := hAgmon φ
  let K : ℝ := ((3 * (C * ‖φ‖) ^ 2 + |δ|) / 2 + (C * ‖φ‖) * C + C ^ 2 / 4) * C ^ 2
  refine hasFDerivAt_of_quadratic_remainder (M := K * L ^ d) fun u hu_le ↦ ?_
  let h := u - φ
  obtain ⟨hCont, hh_ae, hh_pt⟩ := hAgmon h
  have hu_ae : (u.val : UnitAddTorus (Fin d) → ℝ) =ᵐ[periodicBoxMeasure d L]
      fun x ↦ φCont x + hCont x := by
    rw [(add_sub_cancel φ u).symm, PeriodicSobolev.val_add]
    filter_upwards [Lp.coeFn_add φ.val h.val, hφ_ae, hh_ae] with x hadd hx1 hx2
    dsimp only [Pi.add_apply] at hadd; rw [hadd, hx1, hx2]
  have hfBulk_ae : (fBulk : UnitAddTorus (Fin d) → ℝ) =ᵐ[periodicBoxMeasure d L]
      fun x ↦ pfcBulkDeriv δ (φCont x) := by
    filter_upwards [Lp.coeFn_sub
        (periodicCubeL2 hd (PeriodicSobolev.toLower (by decide : 1 ≤ 2) φ))
        (δ • PeriodicSobolev.toL2 φ),
      coeFn_periodicCubeL2 hd (PeriodicSobolev.toLower (by decide : 1 ≤ 2) φ),
      Lp.coeFn_smul δ (PeriodicSobolev.toL2 φ), hφ_ae] with x hsub hcube hsm hx
    dsimp only [fBulk]; simp only [PeriodicSobolev.toL2_apply, PeriodicSobolev.val_toLower,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hsub hcube hsm ⊢
    rw [hsub, hcube, hsm, hx, pfcBulkDeriv_def]
  have hInt1 : Integrable (fun x : UnitAddTorus (Fin d) ↦ pfcBulkDensity δ (φCont x + hCont x))
      (periodicBoxMeasure d L) := (by simp only [pfcBulkDensity_def]; fun_prop : Continuous
        _).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hInt2 : Integrable (fun x : UnitAddTorus (Fin d) ↦ pfcBulkDensity δ (φCont x))
      (periodicBoxMeasure d L) := (by simp only [pfcBulkDensity_def]; fun_prop : Continuous
        _).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hInt3 : Integrable (fun x : UnitAddTorus (Fin d) ↦ pfcBulkDeriv δ (φCont x) * hCont x)
      (periodicBoxMeasure d L) := (by simp only [pfcBulkDeriv_def]; fun_prop : Continuous
        _).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hinner_eq : ((innerSL ℝ fBulk).comp PeriodicSobolev.toL2) h =
      ∫ x, pfcBulkDeriv δ (φCont x) * hCont x ∂(periodicBoxMeasure d L) := by
    change ⟪fBulk, PeriodicSobolev.toL2 h⟫_ℝ = _
    rw [L2.inner_def, PeriodicSobolev.toL2_apply]; refine integral_congr_ae ?_
    filter_upwards [hfBulk_ae, hh_ae] with x hfb hhx
    rw [RCLike.inner_apply, conj_trivial, hfb, hhx, mul_comm]
  have hI1 := integral_congr_ae (hu_ae.mono fun _ hx ↦ congrArg (pfcBulkDensity δ) hx)
  have hI2 := integral_congr_ae (hφ_ae.mono fun _ hx ↦ congrArg (pfcBulkDensity δ) hx)
  have hdiff_eq : (∫ x, pfcBulkDensity δ (u.val x) ∂(periodicBoxMeasure d L)) -
      (∫ x, pfcBulkDensity δ (φ.val x) ∂(periodicBoxMeasure d L)) -
      ((innerSL ℝ fBulk).comp PeriodicSobolev.toL2) h =
      ∫ x, (pfcBulkDensity δ (φCont x + hCont x) - pfcBulkDensity δ (φCont x) -
        pfcBulkDeriv δ (φCont x) * hCont x) ∂(periodicBoxMeasure d L) := by
    rw [hI1, hI2, hinner_eq]; symm
    exact (integral_sub (hInt1.sub hInt2) hInt3).trans
      (by dsimp only [Pi.sub_apply]; rw [integral_sub hInt1 hInt2])
  rw [hdiff_eq, ← Real.norm_eq_abs]
  have hpt_bd (x : UnitAddTorus (Fin d)) :
      ‖pfcBulkDensity δ (φCont x + hCont x) - pfcBulkDensity δ (φCont x) -
        pfcBulkDeriv δ (φCont x) * hCont x‖ ≤ K * ‖h‖ ^ 2 := by
    have hid : pfcBulkDensity δ (φCont x + hCont x) - pfcBulkDensity δ (φCont x) -
        pfcBulkDeriv δ (φCont x) * hCont x =
        ((3 * (φCont x) ^ 2 - δ) / 2 + φCont x * hCont x + (hCont x) ^ 2 / 4) * (hCont x) ^ 2 := by
      rw [pfcBulkDensity_def, pfcBulkDensity_def, pfcBulkDeriv_def]; ring
    rw [hid, Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg (hCont x))]
    have ha := hφ_pt x; have hb := hh_pt x
    have hb1 : |hCont x| ≤ C := hb.trans (mul_le_of_le_one_right hC_pos.le hu_le)
    have ha2 : (φCont x) ^ 2 ≤ (C * ‖φ‖) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) ha 2
    have hb2 : (hCont x) ^ 2 ≤ C ^ 2 * ‖h‖ ^ 2 := by
      rw [← sq_abs, ← mul_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hb 2
    have hb2_c : (hCont x) ^ 2 ≤ C ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hb1 2
    have hab : |φCont x * hCont x| ≤ (C * ‖φ‖) * C := by
      rw [abs_mul]; exact mul_le_mul ha hb1 (abs_nonneg _) (by positivity)
    have h1 : |(3 * (φCont x) ^ 2 - δ) / 2| ≤ (3 * (C * ‖φ‖) ^ 2 + |δ|) / 2 := by
      rw [abs_div, show |(2 : ℝ)| = 2 by norm_num, sub_eq_add_neg]
      have hsub := abs_add_le (3 * (φCont x) ^ 2) (-δ)
      rw [abs_of_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) (sq_nonneg (φCont x))),
        abs_neg] at hsub; linarith
    have h2 : |(hCont x) ^ 2 / 4| ≤ C ^ 2 / 4 := by
      rw [abs_of_nonneg (div_nonneg (sq_nonneg _) (by norm_num))]; linarith
    have habs1 := abs_add_le ((3 * (φCont x) ^ 2 - δ) / 2 + φCont x * hCont x) ((hCont x) ^ 2 / 4)
    have habs2 := abs_add_le ((3 * (φCont x) ^ 2 - δ) / 2) (φCont x * hCont x)
    have hmid : |(3 * (φCont x) ^ 2 - δ) / 2 + φCont x * hCont x + (hCont x) ^ 2 / 4| ≤
        (3 * (C * ‖φ‖) ^ 2 + |δ|) / 2 + (C * ‖φ‖) * C + C ^ 2 / 4 := by linarith
    exact (mul_le_mul hmid hb2 (sq_nonneg _) (by positivity)).trans_eq (by dsimp only [K]; ring)
  exact ((by simpa only [mul_comm (K * ‖h‖ ^ 2)] using
      norm_integral_le_of_norm_le_const (Eventually.of_forall hpt_bd) :
    _ ≤ (K * ‖h‖ ^ 2) * (periodicBoxMeasure d L).real Set.univ)).trans_eq
    (by rw [periodicBoxMeasure_real_univ d hL.out.le]; ring)

/-- **Exact Fréchet differentiability of `pfcFreeEnergy` on $H^2_{\mathrm{per}}([0, L]^d)$
($d \le 3$)**: via $H^2_{\mathrm{per}}([0, L]^d) \hookrightarrow C^0(\mathbb{T}^d)$,
`pfcFreeEnergy` is Fréchet differentiable at every $\varphi \in H^2_{\mathrm{per}}([0, L]^d)$. -/
theorem hasFDerivAt_pfcFreeEnergy {d : ℕ} (hd : d ≤ 3) {L : ℝ} [Fact (0 < L)] (σ δ : ℝ)
    (φ : PeriodicSobolev d L 2) :
    HasFDerivAt (pfcFreeEnergy d L σ δ)
      (((innerSL ℝ (PeriodicSobolev.toL2 (periodicShiftedHelmholtzL d L 0 σ φ))).comp
          (PeriodicSobolev.toL2.comp (periodicShiftedHelmholtzL d L 0 σ))) +
        (innerSL ℝ (periodicCubeL2 hd (PeriodicSobolev.toLower (by decide : 1 ≤ 2) φ) -
          δ • PeriodicSobolev.toL2 φ)).comp PeriodicSobolev.toL2) φ := by
  let A : PeriodicSobolev d L 2 →L[ℝ] Lp ℝ 2 (periodicBoxMeasure d L) :=
    PeriodicSobolev.toL2.comp (periodicShiftedHelmholtzL d L 0 σ)
  have hQ : HasFDerivAt (fun u : PeriodicSobolev d L 2 ↦ (1 / 2 : ℝ) * ‖A u‖ ^ 2)
      ((innerSL ℝ (A φ)).comp A) φ := by
    refine hasFDerivAt_of_quadratic_remainder (M := (1 / 2 : ℝ) * ‖A‖ ^ 2) fun u _ ↦ ?_
    have halg : (1 / 2 : ℝ) * ‖A u‖ ^ 2 - (1 / 2 : ℝ) * ‖A φ‖ ^ 2 -
        ((innerSL ℝ (A φ)).comp A) (u - φ) = (1 / 2 : ℝ) * ‖A (u - φ)‖ ^ 2 := by
      have hu : A u = A φ + A (u - φ) := by rw [← map_add, add_sub_cancel]
      have hcomp : ((innerSL ℝ (A φ)).comp A) (u - φ) = ⟪A φ, A (u - φ)⟫_ℝ := rfl
      rw [hu, norm_add_sq_real, hcomp]; ring
    rw [halg, abs_of_nonneg (by positivity)]
    have hle := pow_le_pow_left₀ (norm_nonneg _) (A.le_opNorm (u - φ)) 2
    linarith [show (‖A‖ * ‖u - φ‖) ^ 2 = ‖A‖ ^ 2 * ‖u - φ‖ ^ 2 by ring]
  exact (hQ.add (hasFDerivAt_pfcBulkIntegral hd δ φ)).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ rfl)

/-- Global continuity of `pfcFreeEnergy d L σ δ` on $H^2_{\mathrm{per}}([0, L]^d)$ for $d \le 3$. -/
theorem continuous_pfcFreeEnergy {d : ℕ} (hd : d ≤ 3) {L : ℝ} [Fact (0 < L)] (σ δ : ℝ) :
    Continuous (pfcFreeEnergy d L σ δ) :=
  continuous_iff_continuousAt.2 fun φ ↦
    (hasFDerivAt_pfcFreeEnergy hd σ δ φ).differentiableAt.continuousAt

/-- **Variational Fréchet derivative of `pfcFreeEnergy` on $H^4_{\mathrm{per}}([0, L]^d)$
($d \le 3$)**: represented in $L^2([0, L]^d)$ by `pfcChemicalPotentialL2 d hd L σ δ φ`. -/
theorem hasFDerivAt_pfcFreeEnergy_four {d : ℕ} (hd : d ≤ 3) {L : ℝ} [Fact (0 < L)] (σ δ : ℝ)
    (φ : PeriodicSobolev d L 4) :
    HasFDerivAt (fun u : PeriodicSobolev d L 4 ↦
        pfcFreeEnergy d L σ δ (PeriodicSobolev.toLower (by decide : 2 ≤ 4) u))
      ((innerSL ℝ (pfcChemicalPotentialL2 d hd L σ δ φ)).comp PeriodicSobolev.toL2) φ := by
  let L24 := PeriodicSobolev.toLower (d := d) (L := L) (by decide : 2 ≤ 4)
  have hcomp := (hasFDerivAt_pfcFreeEnergy hd σ δ (L24 φ)).comp φ L24.hasFDerivAt
  have hclm : ((((innerSL ℝ (PeriodicSobolev.toL2 (periodicShiftedHelmholtzL d L 0 σ
          (L24 φ)))).comp (PeriodicSobolev.toL2.comp (periodicShiftedHelmholtzL d L 0 σ))) +
        (innerSL ℝ (periodicCubeL2 hd (PeriodicSobolev.toLower (by decide : 1 ≤ 2) (L24 φ)) -
          δ • PeriodicSobolev.toL2 (L24 φ))).comp PeriodicSobolev.toL2).comp L24) =
      (innerSL ℝ (pfcChemicalPotentialL2 d hd L σ δ φ)).comp PeriodicSobolev.toL2 := by
    ext v
    change ⟪PeriodicSobolev.toL2 (periodicShiftedHelmholtzL d L 0 σ (L24 φ)),
        PeriodicSobolev.toL2 (periodicShiftedHelmholtzL d L 0 σ (L24 v))⟫_ℝ +
      ⟪periodicCubeL2 hd (PeriodicSobolev.toLower (by decide : 1 ≤ 2) (L24 φ)) -
        δ • PeriodicSobolev.toL2 (L24 φ), PeriodicSobolev.toL2 (L24 v)⟫_ℝ =
      ⟪pfcChemicalPotentialL2 d hd L σ δ φ, PeriodicSobolev.toL2 v⟫_ℝ
    rw [PeriodicSobolev.toLower_toLower,
      show PeriodicSobolev.toL2 (L24 φ) = PeriodicSobolev.toL2 φ from
        PeriodicSobolev.toL2_toLower (by decide : 2 ≤ 4) φ,
      show PeriodicSobolev.toL2 v = PeriodicSobolev.toL2 (L24 v) from
        (PeriodicSobolev.toL2_toLower (by decide : 2 ≤ 4) v).symm]
    exact (pfcChemicalPotentialL2_inner_eq hd σ δ φ (L24 v)).symm
  rwa [hclm] at hcomp

/-- Continuous $H^{-1}$ PFC dissipation functional $\|\nabla \mu\|_{L^2([0, L]^d)}^2$ on
$H^1_{\mathrm{per}}([0, L]^d)$. -/
def pfcContinuousDissipation (d : ℕ) (L : ℝ) (μ : PeriodicSobolev d L 1) : ℝ :=
  periodicGradEnergy d L μ
theorem pfcContinuousDissipation_def (d : ℕ) (L : ℝ) (μ : PeriodicSobolev d L 1) :
    pfcContinuousDissipation d L μ = periodicGradEnergy d L μ := by rfl

/-- Nonnegativity $0 \le \|\nabla \mu\|_{L^2([0, L]^d)}^2$ of `pfcContinuousDissipation`. -/
theorem pfcContinuousDissipation_nonneg (d : ℕ) (L : ℝ) [Fact (0 < L)]
    (μ : PeriodicSobolev d L 1) : 0 ≤ pfcContinuousDissipation d L μ := periodicGradEnergy_nonneg μ

@[simp, grind =] theorem pfcContinuousDissipation_const (d : ℕ) (L : ℝ) [Fact (0 < L)] (c : ℝ) :
    pfcContinuousDissipation d L (periodicConstSobolev d L 1 c) = 0 := by
  rw [pfcContinuousDissipation_def]; refine (hasSum_periodicGradEnergy _).unique ?_
  convert hasSum_zero (α := ℝ) (β := Fin d → ℤ) with k; by_cases hk : k = 0 <;> simp [hk]

/-- **Callback-free continuous Phase-Field Crystal energy dissipation law**: along any trajectory
$\phi : \mathbb{R} \to H^4_{\mathrm{per}}([0, L]^d)$ ($d \le 3$) with $H^2_{\mathrm{per}}$
derivative $v = \Delta \mu$ in $L^2([0, L]^d)$ for $\mu$ representing $\mu_p(\phi(t))$,
$\frac{d}{dt} E_p[\phi(t)] = -\|\nabla \mu\|_{L^2([0, L]^d)}^2 \le 0$. -/
theorem pfc_hasDerivAt_freeEnergy_of_flow {d : ℕ} (hd : d ≤ 3) {L σ δ t : ℝ} [Fact (0 < L)]
    {φ : ℝ → PeriodicSobolev d L 4} {v μ : PeriodicSobolev d L 2}
    (hderiv : HasDerivAt (fun s ↦ PeriodicSobolev.toLower (by decide : 2 ≤ 4) (φ s)) v t)
    (hμ : PeriodicSobolev.toL2 μ = pfcChemicalPotentialL2 d hd L σ δ (φ t))
    (hflow : PeriodicSobolev.toL2 v = mobilityAction .hMinusOne d L μ) :
    HasDerivAt (fun s ↦ pfcFreeEnergy d L σ δ (PeriodicSobolev.toLower (by decide : 2 ≤ 4) (φ s)))
      (-pfcContinuousDissipation d L (PeriodicSobolev.toLower (by decide : 1 ≤ 2) μ)) t := by
  have hf := (hasFDerivAt_pfcFreeEnergy hd σ δ
    (PeriodicSobolev.toLower (by decide : 2 ≤ 4) (φ t))).comp_hasDerivAt t hderiv
  change HasDerivAt
    (fun s ↦ pfcFreeEnergy d L σ δ (PeriodicSobolev.toLower (by decide : 2 ≤ 4) (φ s)))
    (⟪PeriodicSobolev.toL2 (periodicShiftedHelmholtzL d L 0 σ
          (PeriodicSobolev.toLower (by decide : 2 ≤ 4) (φ t))),
        PeriodicSobolev.toL2 (periodicShiftedHelmholtzL d L 0 σ v)⟫_ℝ +
      ⟪periodicCubeL2 hd (PeriodicSobolev.toLower (by decide : 1 ≤ 2)
          (PeriodicSobolev.toLower (by decide : 2 ≤ 4) (φ t))) -
        δ • PeriodicSobolev.toL2 (PeriodicSobolev.toLower (by decide : 2 ≤ 4) (φ t)),
        PeriodicSobolev.toL2 v⟫_ℝ) t at hf
  simp only [PeriodicSobolev.toLower_toLower, PeriodicSobolev.toL2_toLower] at hf
  rwa [← pfcChemicalPotentialL2_inner_eq hd σ δ (φ t) v, ← hμ, hflow,
    mobilityAction_hMinusOne_apply, inner_toL2_periodicLaplacianL_eq_neg_periodicGradEnergy,
    ← pfcContinuousDissipation_def] at hf

/-- **Exact continuous mass conservation** along $\partial_t \phi = \Delta \mu(t)$ on $[0, T]$. -/
theorem pfcContinuousMass_eq_of_trajectory {d : ℕ} {L : ℝ} [Fact (0 < L)] {T : ℝ}
    {φ : ℝ → Lp ℝ 2 (periodicBoxMeasure d L)} {μ : ℝ → PeriodicSobolev d L 2}
    (hcont : ContinuousOn φ (Set.Icc 0 T))
    (hode : ∀ t ∈ Set.Ioo 0 T, HasDerivAt φ (mobilityAction .hMinusOne d L (μ t)) t)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    periodicMean (φ t) = periodicMean (φ 0) ∧
      ∫ x, φ t x ∂(periodicBoxMeasure d L) = ∫ x, φ 0 x ∂(periodicBoxMeasure d L) :=
  ⟨periodicMean_eq_of_cahnHilliard_trajectory hcont hode ht,
    integral_eq_of_cahnHilliard_trajectory hcont hode ht⟩

/-- **Stabilized Phase-Field Crystal Fourier symbol**
$(\mathcal{L}_p)_k = -|2\pi k / L|^2 \bigl((-|2\pi k / L|^2 + \sigma)^2 + s\bigr)$. -/
def pfcSymbol {d : ℕ} (L σ s : ℝ) (k : Fin d → ℤ) : ℝ :=
  -periodicFreqSq L k * ((-periodicFreqSq L k + σ) ^ 2 + s)
theorem pfcSymbol_def {d : ℕ} (L σ s : ℝ) (k : Fin d → ℤ) :
    pfcSymbol L σ s k = -periodicFreqSq L k * ((-periodicFreqSq L k + σ) ^ 2 + s) := by rfl
@[simp] theorem pfcSymbol_neg_k {d : ℕ} (L σ s : ℝ) (k : Fin d → ℤ) :
    pfcSymbol L σ s (-k) = pfcSymbol L σ s k := by simp [pfcSymbol_def]
@[simp, grind =] theorem pfcSymbol_zero_mode {d : ℕ} (L σ s : ℝ) : pfcSymbol (d := d) L σ s 0 = 0 :=
  by simp [pfcSymbol_def]

/-- Nonpositivity `pfcSymbol L σ s k ≤ 0` for all $k \in \mathbb{Z}^d$ whenever $0 \le s$. -/
theorem pfcSymbol_nonpos {d : ℕ} (L σ : ℝ) {s : ℝ} (hs : 0 ≤ s) (k : Fin d → ℤ) :
    pfcSymbol L σ s k ≤ 0 := by
  rw [pfcSymbol_def]
  nlinarith [periodicFreqSq_nonneg L k, show 0 ≤ (-periodicFreqSq L k + σ) ^ 2 + s by positivity]

/-- Strict negativity `pfcSymbol L σ s k < 0` on nonzero wavevectors $k \ne 0$ when $L \ne 0$ and
$0 < s$. -/
theorem pfcSymbol_neg_of_ne_zero {d : ℕ} {L : ℝ} (hL : L ≠ 0) (σ : ℝ) {s : ℝ} (hs : 0 < s)
    {k : Fin d → ℤ} (hk : k ≠ 0) : pfcSymbol L σ s k < 0 := by
  rw [pfcSymbol_def]
  nlinarith [periodicFreqSq_pos_of_ne_zero hL hk,
    show 0 < (-periodicFreqSq L k + σ) ^ 2 + s by positivity]

/-- Stabilized sixth-order linear PFC operator
$\mathcal{L}_p = \Delta(\Delta + \sigma I)^2 + s\Delta :
H^6_{\mathrm{per}}([0, L]^d) \to H^0_{\mathrm{per}}([0, L]^d)$. -/
def pfcLinearOp (d : ℕ) (L σ s : ℝ) [Fact (0 < L)] :
    PeriodicSobolev d L 6 →L[ℝ] PeriodicSobolev d L 0 :=
  periodicMultiplierCLM (d := d) (L := L) (m := 0) (s := 3)
    (pfcSymbol L σ s) (pfcSymbol_neg_k L σ s) ⟨(|σ| + 1) ^ 2 + |s|, fun k ↦ by
      have hx := periodicFreqSq_nonneg L k; rw [pfcSymbol_def, abs_mul, abs_neg, abs_of_nonneg hx]
      have hsh : |-periodicFreqSq L k + σ| ≤ (|σ| + 1) * (1 + periodicFreqSq L k) := by
        have := abs_add_le (-periodicFreqSq L k) σ
        rw [abs_neg, abs_of_nonneg hx] at this; nlinarith [abs_nonneg σ]
      have hsq : (-periodicFreqSq L k + σ) ^ 2 ≤ (|σ| + 1) ^ 2 * (1 + periodicFreqSq L k) ^ 2 := by
        rw [← sq_abs (-periodicFreqSq L k + σ), ← mul_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) hsh 2
      have hinner : |(-periodicFreqSq L k + σ) ^ 2 + s| ≤
          ((|σ| + 1) ^ 2 + |s|) * (1 + periodicFreqSq L k) ^ 2 := by
        have h1 := one_le_one_add_periodicFreqSq_pow L 2 k
        have habs := abs_add_le ((-periodicFreqSq L k + σ) ^ 2) s
        rw [abs_of_nonneg (sq_nonneg (-periodicFreqSq L k + σ))] at habs; nlinarith [abs_nonneg s]
      calc periodicFreqSq L k * |(-periodicFreqSq L k + σ) ^ 2 + s|
          ≤ (1 + periodicFreqSq L k) * (((|σ| + 1) ^ 2 + |s|) * (1 + periodicFreqSq L k) ^ 2) :=
            mul_le_mul (by linarith) hinner (abs_nonneg _) (by linarith)
        _ = ((|σ| + 1) ^ 2 + |s|) * (1 + periodicFreqSq L k) ^ 3 := by ring⟩

@[simp] theorem torusCosCoeff_pfcLinearOp {d : ℕ} {L : ℝ} [Fact (0 < L)]
    (σ s : ℝ) (φ : PeriodicSobolev d L 6) (k : Fin d → ℤ) :
    torusCosCoeff (pfcLinearOp d L σ s φ).val k = pfcSymbol L σ s k * torusCosCoeff φ.val k :=
  torusCosCoeff_periodicMultiplierCLM (m := 0) (s := 3) _ _ _ φ k
@[simp] theorem torusSinCoeff_pfcLinearOp {d : ℕ} {L : ℝ} [Fact (0 < L)]
    (σ s : ℝ) (φ : PeriodicSobolev d L 6) (k : Fin d → ℤ) :
    torusSinCoeff (pfcLinearOp d L σ s φ).val k = pfcSymbol L σ s k * torusSinCoeff φ.val k :=
  torusSinCoeff_periodicMultiplierCLM (m := 0) (s := 3) _ _ _ φ k

/-- **Exact stabilized PFC operator splitting identity**: subtracting $\mathcal{N}_p = -\Delta w$
from $\mathcal{L}_p \phi = (\Delta(\Delta + \sigma I)^2 + s\Delta)\phi$ recovers
$\Delta((\Delta + \sigma I)^2\phi + s\phi + w)$ identically in $L^2([0, L]^d)$. -/
theorem pfcStabilizedSplitting {d : ℕ} {L : ℝ} [hL : Fact (0 < L)] (σ s : ℝ)
    (φ : PeriodicSobolev d L 6) (w : PeriodicSobolev d L 2) :
    PeriodicSobolev.toL2 (pfcLinearOp d L σ s φ) -
        (-PeriodicSobolev.toL2 (periodicLaplacianL d L 0 w)) =
      mobilityAction .hMinusOne d L (periodicShiftedBiharmonicL d L 2 σ φ +
        s • PeriodicSobolev.toLower (by decide : 2 ≤ 6) φ + w) := by
  rw [sub_neg_eq_add, mobilityAction_hMinusOne_apply]
  refine eq_of_torusCoeff_eq_periodic hL.out (fun k ↦ ?_) (fun k ↦ ?_)
  · simp only [PeriodicSobolev.toL2_apply, torusCosCoeff_add_periodic hL.out,
      torusCosCoeff_pfcLinearOp, torusCosCoeff_periodicLaplacianL, PeriodicSobolev.val_add,
      torusCosCoeff_periodicShiftedBiharmonicL, PeriodicSobolev.val_smul,
      torusCosCoeff_smul_periodic hL.out, PeriodicSobolev.val_toLower, pfcSymbol_def]; ring
  · simp only [PeriodicSobolev.toL2_apply, torusSinCoeff_add_periodic hL.out,
      torusSinCoeff_pfcLinearOp, torusSinCoeff_periodicLaplacianL, PeriodicSobolev.val_add,
      torusSinCoeff_periodicShiftedBiharmonicL, PeriodicSobolev.val_smul,
      torusSinCoeff_smul_periodic hL.out, PeriodicSobolev.val_toLower, pfcSymbol_def]; ring

private def pfcHMinusOneRieszSym {d : ℕ} (L : ℝ) (k : Fin d → ℤ) : ℝ :=
  if k = 0 then 1 else (Real.sqrt (periodicFreqSq L k))⁻¹
private def pfcHMinusOneRieszMap (d : ℕ) (L : ℝ) [hL : Fact (0 < L)] :
    PeriodicSobolev d L 0 →L[ℝ] PeriodicSobolev d L 0 :=
  periodicMultiplierCLM (d := d) (L := L) (m := 0) (s := 0) (pfcHMinusOneRieszSym L)
    (fun k ↦ by dsimp only [pfcHMinusOneRieszSym]; by_cases hk : k = 0 <;> simp [hk])
    ⟨max 1 (L / (2 * Real.pi)), fun k ↦ by
      rw [pow_zero, mul_one]; dsimp only [pfcHMinusOneRieszSym]; split_ifs with hk
      · rw [abs_one]; exact le_max_left _ _
      · have hpos_c : 0 < 2 * Real.pi / L := div_pos Real.two_pi_pos hL.out
        have hle_rt : 2 * Real.pi / L ≤ Real.sqrt (periodicFreqSq L k) :=
          (Real.sqrt_sq hpos_c.le).symm ▸ Real.sqrt_le_sqrt (two_pi_div_sq_le_periodicFreqSq L hk)
        rw [abs_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _))]
        have hinv : (Real.sqrt (periodicFreqSq L k))⁻¹ ≤ L / (2 * Real.pi) := by
          simpa only [one_div, inv_div] using inv_anti₀ hpos_c hle_rt
        exact hinv.trans (le_max_right _ _)⟩

private theorem pfcHMinusOneRieszMap_injective {d : ℕ} {L : ℝ} [hL : Fact (0 < L)] :
    Function.Injective (pfcHMinusOneRieszMap d L) := by
  intro u v huv
  have hne (k : Fin d → ℤ) : pfcHMinusOneRieszSym L k ≠ 0 := by
    dsimp only [pfcHMinusOneRieszSym]; split_ifs with hk
    · exact one_ne_zero
    · exact inv_ne_zero (Real.sqrt_pos.2 (periodicFreqSq_pos_of_ne_zero hL.out.ne' hk)).ne'
  apply PeriodicSobolev.ext; refine eq_of_torusCoeff_eq_periodic hL.out (fun k ↦ ?_) (fun k ↦ ?_)
  · have hc := congrArg (fun w : PeriodicSobolev d L 0 ↦ torusCosCoeff w.val k) huv
    dsimp only [pfcHMinusOneRieszMap] at hc
    rw [torusCosCoeff_periodicMultiplierCLM, torusCosCoeff_periodicMultiplierCLM] at hc
    exact mul_left_cancel₀ (hne k) hc
  · have hs := congrArg (fun w : PeriodicSobolev d L 0 ↦ torusSinCoeff w.val k) huv
    dsimp only [pfcHMinusOneRieszMap] at hs
    rw [torusSinCoeff_periodicMultiplierCLM, torusSinCoeff_periodicMultiplierCLM] at hs
    exact mul_left_cancel₀ (hne k) hs

private theorem norm_sq_pfcHMinusOneRieszMap_neg_laplacian {d : ℕ} {L : ℝ} [hL : Fact (0 < L)]
    (μ : PeriodicSobolev d L 2) :
    ‖pfcHMinusOneRieszMap d L (-periodicLaplacianL d L 0 μ)‖ ^ 2 =
      pfcContinuousDissipation d L (PeriodicSobolev.toLower (by decide : 1 ≤ 2) μ) := by
  rw [pfcContinuousDissipation_def]; refine (PeriodicSobolev.hasSum_norm_sq _).unique
    ((hasSum_periodicGradEnergy (PeriodicSobolev.toLower (by decide : 1 ≤ 2) μ)).congr_fun fun k ↦
      ?_)
  dsimp only [pfcHMinusOneRieszMap]
  rw [pow_zero, mul_one, torusCosCoeff_periodicMultiplierCLM, torusSinCoeff_periodicMultiplierCLM,
    PeriodicSobolev.val_neg, torusCosCoeff_neg_periodic hL.out, torusSinCoeff_neg_periodic hL.out,
    torusCosCoeff_periodicLaplacianL, torusSinCoeff_periodicLaplacianL, PeriodicSobolev.val_toLower]
  dsimp only [pfcHMinusOneRieszSym]; by_cases hk : k = 0
  · subst hk; simp
  · simp only [hk, ↓reduceIte, neg_neg]
    have hsq_rt : ((Real.sqrt (periodicFreqSq L k))⁻¹) ^ 2 * (periodicFreqSq L k) ^ 2 =
        periodicFreqSq L k := by
      rw [inv_pow, Real.sq_sqrt (periodicFreqSq_nonneg L k), sq, ← mul_assoc,
        inv_mul_cancel₀ (periodicFreqSq_pos_of_ne_zero hL.out.ne' hk).ne', one_mul]
    exact (by ring : _ = L ^ d * (((Real.sqrt (periodicFreqSq L k))⁻¹) ^ 2 *
      (periodicFreqSq L k) ^ 2) * (torusCosCoeff μ.val k ^ 2 + torusSinCoeff μ.val k ^ 2)).trans
      (by rw [hsq_rt])

private def pfcRieszEmbedTwo (d : ℕ) (L : ℝ) [Fact (0 < L)] :
    PeriodicSobolev d L 2 →L[ℝ] PeriodicSobolev d L 0 :=
  (pfcHMinusOneRieszMap d L).comp (PeriodicSobolev.toLower (by decide : 0 ≤ 2))
private theorem pfcRieszEmbedTwo_injective {d : ℕ} {L : ℝ} [Fact (0 < L)] :
    Function.Injective (pfcRieszEmbedTwo d L) :=
  pfcHMinusOneRieszMap_injective.comp (PeriodicSobolev.toLower_injective (by decide : 0 ≤ 2))

private def pfcRieszEnergy (d : ℕ) (L σ δ : ℝ) [Fact (0 < L)] (w : PeriodicSobolev d L 0) : ℝ := by
  classical exact if hw : ∃ u : PeriodicSobolev d L 2, pfcRieszEmbedTwo d L u = w then
    pfcFreeEnergy d L σ δ hw.choose else 0
private theorem pfcRieszEnergy_embed {d : ℕ} {L : ℝ} [Fact (0 < L)] (σ δ : ℝ)
    (u : PeriodicSobolev d L 2) :
    pfcRieszEnergy d L σ δ (pfcRieszEmbedTwo d L u) = pfcFreeEnergy d L σ δ u := by
  classical change (if hw : ∃ u', pfcRieszEmbedTwo d L u' = pfcRieszEmbedTwo d L u then
    pfcFreeEnergy d L σ δ hw.choose else 0) = _
  split_ifs with hw
  · exact congrArg (pfcFreeEnergy d L σ δ) (pfcRieszEmbedTwo_injective hw.choose_spec)
  · exact (hw ⟨u, rfl⟩).elim

private def pfcRieszGrad {d : ℕ} (hd : d ≤ 3) (L σ δ : ℝ) [Fact (0 < L)]
    (w : PeriodicSobolev d L 0) : PeriodicSobolev d L 0 := by
  classical exact if hw : ∃ p : PeriodicSobolev d L 4 × PeriodicSobolev d L 2,
      pfcRieszEmbedTwo d L (PeriodicSobolev.toLower (by decide : 2 ≤ 4) p.1) = w ∧
        PeriodicSobolev.toL2 p.2 = pfcChemicalPotentialL2 d hd L σ δ p.1 then
    pfcHMinusOneRieszMap d L (-periodicLaplacianL d L 0 hw.choose.2) else 0
private theorem pfcRieszGrad_embed {d : ℕ} (hd : d ≤ 3) {L : ℝ} [Fact (0 < L)] (σ δ : ℝ)
    {u : PeriodicSobolev d L 4} {m : PeriodicSobolev d L 2}
    (hm : PeriodicSobolev.toL2 m = pfcChemicalPotentialL2 d hd L σ δ u) :
    pfcRieszGrad hd L σ δ (pfcRieszEmbedTwo d L (PeriodicSobolev.toLower (by decide : 2 ≤ 4) u)) =
      pfcHMinusOneRieszMap d L (-periodicLaplacianL d L 0 m) := by
  classical change (if hw : ∃ p : PeriodicSobolev d L 4 × PeriodicSobolev d L 2,
      pfcRieszEmbedTwo d L (PeriodicSobolev.toLower (by decide : 2 ≤ 4) p.1) =
        pfcRieszEmbedTwo d L (PeriodicSobolev.toLower (by decide : 2 ≤ 4) u) ∧
        PeriodicSobolev.toL2 p.2 = pfcChemicalPotentialL2 d hd L σ δ p.1 then
    pfcHMinusOneRieszMap d L (-periodicLaplacianL d L 0 hw.choose.2) else 0) = _
  split_ifs with hw
  · obtain ⟨hu_eq, hm_eq⟩ := hw.choose_spec
    have hu1 := PeriodicSobolev.toLower_injective (by decide : 2 ≤ 4)
      (pfcRieszEmbedTwo_injective hu_eq)
    rw [hu1] at hm_eq; rw [PeriodicSobolev.toL2_injective (hm_eq.trans hm.symm)]
  · exact (hw ⟨(u, m), rfl, hm⟩).elim

/-- **Callback-free continuous Phase-Field Crystal factor conservation for $\theta \ne 0$**:
for $d \le 3$, $0 < L$, and $\theta \ne 0$, along any solution $(R, \psi)$ on $[0, T]$ with
$R(0) = 1$, $R$ continuous on $[0, T]$, $\partial_t (R\psi) = \Delta \mu_p(R\psi)$, and
$\frac{d}{dt}(E_p[R\psi] + \theta R^2) = -\|\nabla \mu_p(R\psi)\|_{L^2}^2$ on $(0, T)$,
$(R^2)' = 0$ on $(0, T)$ and $R = 1$ on $[0, T]$. Proved via `factor_eq_of_hasVariationalGradOn`. -/
theorem pfc_factor_eq_one_of_tdsr {d : ℕ} (hd : d ≤ 3) {L σ δ θ T : ℝ} [Fact (0 < L)]
    (hθ : θ ≠ 0) {R : ℝ → ℝ} {ψ : ℝ → PeriodicSobolev d L 4} {μ : ℝ → PeriodicSobolev d L 2}
    (hR0 : R 0 = 1) (hR_cont : ContinuousOn R (Set.Icc 0 T))
    (hμ : ∀ t ∈ Set.Ioo 0 T,
      PeriodicSobolev.toL2 (μ t) = pfcChemicalPotentialL2 d hd L σ δ (R t • ψ t))
    (hPDE : ∀ t ∈ Set.Ioo 0 T, ∃ v : PeriodicSobolev d L 2,
      HasDerivAt (fun s ↦ PeriodicSobolev.toLower (by decide : 2 ≤ 4) (R s • ψ s)) v t ∧
      PeriodicSobolev.toL2 v = mobilityAction .hMinusOne d L (μ t))
    (hED : ∀ t ∈ Set.Ioo 0 T, HasDerivAt (fun s ↦ pfcFreeEnergy d L σ δ
        (PeriodicSobolev.toLower (by decide : 2 ≤ 4) (R s • ψ s)) + θ * (R s) ^ 2)
      (-pfcContinuousDissipation d L (PeriodicSobolev.toLower (by decide : 1 ≤ 2) (μ t))) t) :
    (∀ t ∈ Set.Ioo 0 T, HasDerivAt (fun s ↦ (R s) ^ 2) 0 t) ∧ (∀ t ∈ Set.Icc 0 T, R t = 1) := by
  let ψ_H : ℝ → PeriodicSobolev d L 0 :=
    fun s ↦ pfcRieszEmbedTwo d L (PeriodicSobolev.toLower (by decide : 2 ≤ 4) (ψ s))
  have hprod (s : ℝ) : R s • ψ_H s =
      pfcRieszEmbedTwo d L (PeriodicSobolev.toLower (by decide : 2 ≤ 4) (R s • ψ s)) := by
    dsimp only [ψ_H]; rw [← map_smul, ← map_smul]
  have hpde_embed {v m : PeriodicSobolev d L 2}
      (hv_eq : PeriodicSobolev.toL2 v = mobilityAction .hMinusOne d L m) :
      pfcRieszEmbedTwo d L v = pfcHMinusOneRieszMap d L (periodicLaplacianL d L 0 m) :=
    congrArg (pfcHMinusOneRieszMap d L) (PeriodicSobolev.ext
      (by simpa [PeriodicSobolev.toL2_apply, mobilityAction_hMinusOne_apply] using hv_eq))
  have hfun_prod : pfcRieszEmbedTwo d L ∘
      (fun s ↦ PeriodicSobolev.toLower (by decide : 2 ≤ 4) (R s • ψ s)) = fun s ↦ R s • ψ_H s :=
    funext fun s ↦ (hprod s).symm
  have hsol : IsContinuousTDSRSolution (-pfcRieszGrad hd L σ δ) (pfcRieszEnergy d L σ δ)
      (fun u ↦ ‖pfcRieszGrad hd L σ δ u‖ ^ 2) θ (ψ_H 0) 1 T R ψ_H := by
    rw [isContinuousTDSRSolution_iff]; refine ⟨hR0, by simp, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
    · obtain ⟨v, hv_deriv, hv_eq⟩ := hPDE t ht
      have hcomp := (pfcRieszEmbedTwo d L).hasFDerivAt.comp_hasDerivAt t hv_deriv
      have hrhs : pfcRieszEmbedTwo d L v = (-pfcRieszGrad hd L σ δ) (R t • ψ_H t) := by
        rw [Pi.neg_apply, hprod t, pfcRieszGrad_embed hd σ δ (hμ t ht), map_neg, neg_neg]
        exact hpde_embed hv_eq
      rwa [hfun_prod, hrhs] at hcomp
    · have hfun : (fun s ↦ pfcRieszEnergy d L σ δ (R s • ψ_H s) + θ * (R s) ^ 2) = fun s ↦
          pfcFreeEnergy d L σ δ (PeriodicSobolev.toLower (by decide : 2 ≤ 4) (R s • ψ s)) +
            θ * (R s) ^ 2 := funext fun s ↦ by rw [hprod s, pfcRieszEnergy_embed]
      rw [hfun, hprod t, pfcRieszGrad_embed hd σ δ (hμ t ht),
        norm_sq_pfcHMinusOneRieszMap_neg_laplacian]
      exact hED t ht
  have hvar : HasVariationalGradOn (pfcRieszEnergy d L σ δ) (pfcRieszGrad hd L σ δ)
      (fun s ↦ R s • ψ_H s) (Set.Ioo 0 T) := by
    rw [hasVariationalGradOn_iff]; intro t ht v_H hv_H; obtain ⟨v, hv_deriv, hv_eq⟩ := hPDE t ht
    have hed_flow := pfc_hasDerivAt_freeEnergy_of_flow hd hv_deriv (hμ t ht) hv_eq
    have hE_comp : pfcRieszEnergy d L σ δ ∘ (fun s ↦ R s • ψ_H s) = fun s ↦ pfcFreeEnergy d L σ δ
        (PeriodicSobolev.toLower (by decide : 2 ≤ 4) (R s • ψ s)) :=
      funext fun s ↦ by dsimp only [Function.comp_apply]; rw [hprod s, pfcRieszEnergy_embed]
    have hcomp := (pfcRieszEmbedTwo d L).hasFDerivAt.comp_hasDerivAt t hv_deriv
    rw [hfun_prod] at hcomp
    have hv_uniq := (hv_H.unique hcomp).trans (hpde_embed hv_eq)
    have hinner : ⟪pfcRieszGrad hd L σ δ (R t • ψ_H t), v_H⟫_ℝ =
        -pfcContinuousDissipation d L (PeriodicSobolev.toLower (by decide : 1 ≤ 2) (μ t)) := by
      rw [hprod t, pfcRieszGrad_embed hd σ δ (hμ t ht), hv_uniq,
        show pfcHMinusOneRieszMap d L (periodicLaplacianL d L 0 (μ t)) =
          -pfcHMinusOneRieszMap d L (-periodicLaplacianL d L 0 (μ t)) by rw [map_neg, neg_neg],
        inner_neg_right, real_inner_self_eq_norm_sq, norm_sq_pfcHMinusOneRieszMap_neg_laplacian]
    rwa [hE_comp, hinner]
  exact ⟨fun _ ht ↦ hasDerivAt_sq_factor_zero_of_hasVariationalGradOn
      (E := pfcRieszEnergy d L σ δ) (gradE := pfcRieszGrad hd L σ δ) hθ hvar hsol ht,
    fun _ ht ↦ factor_eq_of_hasVariationalGradOn
      (E := pfcRieszEnergy d L σ δ) (gradE := pfcRieszGrad hd L σ δ) hθ hR_cont hvar hsol ht⟩

end ContinuousPFCModel
end Papers.arxiv_2310_00824
