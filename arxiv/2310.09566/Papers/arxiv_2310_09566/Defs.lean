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

public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.Topology.Algebra.Module.FiniteDimension

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Positivity

/-!
# Core Definitions for Two-Fluid Relativistic Plasma Flow (`arXiv:2310.09566`)

Formal definitions and algebraic/admissibility/regularity API for Section 2 (`sec:equations`,
201–435) of Bhoriya, Biswas, Kumar, and Chandrashekhar, *Entropy stable discontinuous
Galerkin schemes for two-fluid relativistic plasma flow equations*
(`main.tex`). `U : Fin 18 → ℝ` splits into ion (`0..4`),
electron (`5..9`), and Maxwell (`10..17`).

## Main declarations
- **Blocks**: `fluidIonBlock`, `fluidElectronBlock`, `maxwellBlock`, `fin18OfBlocks`,
  `fin18OfBlocks_blocks`, `fin18OfBlocks_inj`, `fin18OfBlocks_dotProduct`.
- **Primitive domain & EOS**: `fluidVelSq`, `maxwellMagSq`, `maxwellElecSq`,
  `AdmissibleFluidPrim`, `admissibleFluidPrimSet`, `lorentzFactor`, `fluidAdiabaticRatio`,
  `fluidPolytropicIndex`, `fluidEnthalpy`, `fluidSoundSpeedSq`, `fluidSoundSpeedSq_lt_one`.
- **Conservative map & `\Omega`**: `fluidConsOfPrim`, `admissibleFluidConsSet`,
  `admissiblePlasmaConsSet`, `fluidConsOfPrim_causal`, `fluidConsOfPrim_energy_gt_density`,
  `injOn_fluidConsOfPrim`, `fluidPrimOfCons`, `plasmaPrimOfCons`.
- **Smoothness & Diffeomorphism**: `isOpen_admissibleFluidPrimSet`, `fluidPrimToConsCLM`,
  `hasStrictFDerivAt_lorentzFactor`, `contDiffOn_lorentzFactor`,
  `hasStrictFDerivAt_fluidConsOfPrim`, `contDiffOn_fluidConsOfPrim`,
  `ker_fluidPrimToConsCLM_eq_bot`, `fluidPrimToConsCLE`, `isOpen_admissibleFluidConsSet`,
  `isOpen_admissiblePlasmaConsSet`, `hasStrictFDerivAt_fluidPrimOfCons`,
  `contDiffOn_fluidPrimOfCons`, `contDiffOn_fluidFluxX`, `contDiffOn_fluidFluxY`,
  `contDiff_maxwellFluxX`, `contDiff_maxwellFluxY`, `contDiffOn_plasmaFluxX`,
  `contDiffOn_plasmaFluxY`, `contDiffOn_fluidSource`, `contDiffOn_maxwellSource`,
  `contDiffOn_plasmaSource`.
- **Fluxes & sources**: `fluidFluxPrimX`, `fluidFluxPrimY`, `fluidFluxX`, `fluidFluxY`,
  `maxwellFluxX`, `maxwellFluxY`, `plasmaFluxX`, `plasmaFluxY`, `chargeDensity`, `currentDensity`,
  `fluidSourcePrim`, `maxwellSourcePrim`, `fluidSource`, `maxwellSource`, `plasmaSource`.
- **Non-vacuity**: `sampleFluidPrim`, `admissibleFluidPrim_sampleFluidPrim`,
  `lorentzFactor_sampleFluidPrim`, `fluidEnthalpy_sampleFluidPrim`,
  `fluidSoundSpeedSq_sampleFluidPrim`, `samplePlasmaCons`,
  `samplePlasmaCons_mem_admissiblePlasmaConsSet`.

## Source correspondence & errata
`main.tex` Section 2 (201–435): `\eqref{eq:TFRP_sys}` (207–247),
conservative map & `\Gamma` (277–287), charge/current (292–295), EOS `\eqref{EOS}` & sound speed
(299–309), fluxes & `\sour` (326–375), `\Omega` & `ap:cons2prim` (396–428). Errata: none.
-/

@[expose] public section

namespace Papers.arxiv_2310_09566

/-! ### Block projections and 18-component assembly -/
section BlockStructure

/-- Projection onto the 5-component ion fluid block (indices `0..4`). -/
def fluidIonBlock (U : Fin 18 → ℝ) : Fin 5 → ℝ := fun k ↦ U ⟨k.1, by omega⟩
lemma fluidIonBlock_def : fluidIonBlock = fun U k ↦ U ⟨k.1, by omega⟩ := rfl
@[simp, grind =] lemma fluidIonBlock_apply (U : Fin 18 → ℝ) (k : Fin 5) :
    fluidIonBlock U k = U ⟨k.1, by omega⟩ := rfl
/-- Projection onto the 5-component electron fluid block (indices `5..9`). -/
def fluidElectronBlock (U : Fin 18 → ℝ) : Fin 5 → ℝ := fun k ↦ U ⟨k.1 + 5, by omega⟩
lemma fluidElectronBlock_def : fluidElectronBlock = fun U k ↦ U ⟨k.1 + 5, by omega⟩ := rfl
@[simp, grind =] lemma fluidElectronBlock_apply (U : Fin 18 → ℝ) (k : Fin 5) :
    fluidElectronBlock U k = U ⟨k.1 + 5, by omega⟩ := rfl
/-- Projection onto the 8-component Maxwell block (indices `10..17`). -/
def maxwellBlock (U : Fin 18 → ℝ) : Fin 8 → ℝ := fun k ↦ U ⟨k.1 + 10, by omega⟩
lemma maxwellBlock_def : maxwellBlock = fun U k ↦ U ⟨k.1 + 10, by omega⟩ := rfl
@[simp, grind =] lemma maxwellBlock_apply (U : Fin 18 → ℝ) (k : Fin 8) :
    maxwellBlock U k = U ⟨k.1 + 10, by omega⟩ := rfl

/-- Assembly of an 18-component state from ion (`5`), electron (`5`), and Maxwell (`8`) blocks. -/
def fin18OfBlocks (ui ue : Fin 5 → ℝ) (um : Fin 8 → ℝ) : Fin 18 → ℝ := fun i ↦
  if h1 : i.1 < 5 then ui ⟨i.1, h1⟩
  else if h2 : i.1 < 10 then ue ⟨i.1 - 5, by omega⟩ else um ⟨i.1 - 10, by omega⟩
lemma fin18OfBlocks_def : fin18OfBlocks = fun ui ue um i ↦ if h1 : i.1 < 5 then ui ⟨i.1, h1⟩
    else if h2 : i.1 < 10 then ue ⟨i.1 - 5, by omega⟩ else um ⟨i.1 - 10, by omega⟩ := rfl
@[simp, grind =] lemma fin18OfBlocks_apply (ui ue : Fin 5 → ℝ) (um : Fin 8 → ℝ) (i : Fin 18) :
    fin18OfBlocks ui ue um i = if h1 : i.1 < 5 then ui ⟨i.1, h1⟩
      else if h2 : i.1 < 10 then ue ⟨i.1 - 5, by omega⟩ else um ⟨i.1 - 10, by omega⟩ := rfl
@[simp, grind =] lemma fluidIonBlock_fin18OfBlocks (ui ue : Fin 5 → ℝ) (um : Fin 8 → ℝ) :
    fluidIonBlock (fin18OfBlocks ui ue um) = ui := by
  ext k; simp only [fluidIonBlock_apply, fin18OfBlocks_apply]; split_ifs <;> first | rfl | omega
@[simp, grind =] lemma fluidElectronBlock_fin18OfBlocks (ui ue : Fin 5 → ℝ) (um : Fin 8 → ℝ) :
    fluidElectronBlock (fin18OfBlocks ui ue um) = ue := by
  ext k; simp only [fluidElectronBlock_apply, fin18OfBlocks_apply]
  split_ifs <;> [omega; exact congrArg ue (Fin.ext (by simp)); omega]
@[simp, grind =] lemma maxwellBlock_fin18OfBlocks (ui ue : Fin 5 → ℝ) (um : Fin 8 → ℝ) :
    maxwellBlock (fin18OfBlocks ui ue um) = um := by
  ext k; simp only [maxwellBlock_apply, fin18OfBlocks_apply]
  split_ifs <;> [omega; omega; exact congrArg um (Fin.ext (by simp))]
@[simp] lemma fin18OfBlocks_blocks (U : Fin 18 → ℝ) :
    fin18OfBlocks (fluidIonBlock U) (fluidElectronBlock U) (maxwellBlock U) = U := by
  ext i; simp only [fin18OfBlocks_apply]
  split_ifs <;> first | rfl | exact congrArg U (Fin.ext (by simp; omega))
lemma fin18OfBlocks_inj {ui₁ ue₁ ui₂ ue₂ : Fin 5 → ℝ} {um₁ um₂ : Fin 8 → ℝ} :
    fin18OfBlocks ui₁ ue₁ um₁ = fin18OfBlocks ui₂ ue₂ um₂ ↔ ui₁ = ui₂ ∧ ue₁ = ue₂ ∧ um₁ = um₂ :=
  ⟨fun h ↦ ⟨by simpa using congrArg fluidIonBlock h, by simpa using congrArg fluidElectronBlock h,
    by simpa using congrArg maxwellBlock h⟩, fun ⟨h1, h2, h3⟩ ↦ by subst h1 h2 h3; rfl⟩
lemma fin18OfBlocks_add (u1 v1 u2 v2 : Fin 5 → ℝ) (u3 v3 : Fin 8 → ℝ) : fin18OfBlocks u1 u2 u3 +
    fin18OfBlocks v1 v2 v3 = fin18OfBlocks (u1 + v1) (u2 + v2) (u3 + v3) := by
  ext i; simp only [Pi.add_apply, fin18OfBlocks_apply]; split_ifs <;> rfl
lemma fin18OfBlocks_sub (u1 v1 u2 v2 : Fin 5 → ℝ) (u3 v3 : Fin 8 → ℝ) : fin18OfBlocks u1 u2 u3 -
    fin18OfBlocks v1 v2 v3 = fin18OfBlocks (u1 - v1) (u2 - v2) (u3 - v3) := by
  ext i; simp only [Pi.sub_apply, fin18OfBlocks_apply]; split_ifs <;> rfl
lemma fin18OfBlocks_smul (c : ℝ) (u1 u2 : Fin 5 → ℝ) (u3 : Fin 8 → ℝ) :
    c • fin18OfBlocks u1 u2 u3 = fin18OfBlocks (c • u1) (c • u2) (c • u3) := by
  ext i; simp only [Pi.smul_apply, smul_eq_mul, fin18OfBlocks_apply]; split_ifs <;> rfl

/-- Dot product of 18-component states splits orthogonally across the three blocks. -/
theorem fin18OfBlocks_dotProduct (u1 u2 v1 v2 : Fin 5 → ℝ) (u3 v3 : Fin 8 → ℝ) :
    fin18OfBlocks u1 u2 u3 ⬝ᵥ fin18OfBlocks v1 v2 v3 = u1 ⬝ᵥ v1 + u2 ⬝ᵥ v2 + u3 ⬝ᵥ v3 := by
  have hc (a b : Fin 5 → ℝ) (c : Fin 8 → ℝ) :
      (∀ k, fin18OfBlocks a b c (Fin.castAdd 13 k) = a k) ∧
      (∀ k, fin18OfBlocks a b c (Fin.natAdd 5 (Fin.castAdd 8 k)) = b k) ∧
      (∀ k, fin18OfBlocks a b c (Fin.natAdd 5 (Fin.natAdd 5 k)) = c k) := ⟨
    fun k ↦ by simp only [fin18OfBlocks_apply, Fin.val_castAdd]; split_ifs <;> first | rfl | omega,
    fun k ↦ by simp only [fin18OfBlocks_apply, Fin.val_natAdd, Fin.val_castAdd]
               split_ifs <;> [omega; exact congrArg b (Fin.ext (by simp)); omega],
    fun k ↦ by simp only [fin18OfBlocks_apply, Fin.val_natAdd]
               split_ifs <;> [omega; omega; exact congrArg c (Fin.ext (by simp; omega))]⟩
  obtain ⟨h1, h2, h3⟩ := hc u1 u2 u3; obtain ⟨h1', h2', h3'⟩ := hc v1 v2 v3
  simp only [dotProduct]
  rw [Fin.sum_univ_add (a := 5) (b := 13), Fin.sum_univ_add (a := 5) (b := 8)]
  simp only [h1, h1', h2, h2', h3, h3', add_assoc]

end BlockStructure

/-! ### Primitive admissibility, Lorentz factor, EOS, and sound speed -/
section PrimitiveAndEOS

/-- Squared speed `|\mathbf{v}|^2 = v_x^2 + v_y^2 + v_z^2` for a fluid primitive state. -/
def fluidVelSq (W : Fin 5 → ℝ) : ℝ := W 1 ^ 2 + W 2 ^ 2 + W 3 ^ 2
lemma fluidVelSq_def : fluidVelSq = fun W ↦ W 1 ^ 2 + W 2 ^ 2 + W 3 ^ 2 := rfl
@[simp, grind =] lemma fluidVelSq_apply (W : Fin 5 → ℝ) :
    fluidVelSq W = W 1 ^ 2 + W 2 ^ 2 + W 3 ^ 2 := rfl
lemma fluidVelSq_nonneg (W : Fin 5 → ℝ) : 0 ≤ fluidVelSq W := by rw [fluidVelSq_apply]; positivity
/-- Squared magnetic field `|\mathbf{B}|^2 = B_x^2 + B_y^2 + B_z^2` of a Maxwell state. -/
def maxwellMagSq (U : Fin 8 → ℝ) : ℝ := U 0 ^ 2 + U 1 ^ 2 + U 2 ^ 2
lemma maxwellMagSq_def : maxwellMagSq = fun U ↦ U 0 ^ 2 + U 1 ^ 2 + U 2 ^ 2 := rfl
@[simp, grind =] lemma maxwellMagSq_apply (U : Fin 8 → ℝ) :
    maxwellMagSq U = U 0 ^ 2 + U 1 ^ 2 + U 2 ^ 2 := rfl
lemma maxwellMagSq_nonneg (U : Fin 8 → ℝ) : 0 ≤ maxwellMagSq U := by
  rw [maxwellMagSq_apply]; positivity
/-- Squared electric field `|\mathbf{E}|^2 = E_x^2 + E_y^2 + E_z^2` of a Maxwell state. -/
def maxwellElecSq (U : Fin 8 → ℝ) : ℝ := U 3 ^ 2 + U 4 ^ 2 + U 5 ^ 2
lemma maxwellElecSq_def : maxwellElecSq = fun U ↦ U 3 ^ 2 + U 4 ^ 2 + U 5 ^ 2 := rfl
@[simp, grind =] lemma maxwellElecSq_apply (U : Fin 8 → ℝ) :
    maxwellElecSq U = U 3 ^ 2 + U 4 ^ 2 + U 5 ^ 2 := rfl
lemma maxwellElecSq_nonneg (U : Fin 8 → ℝ) : 0 ≤ maxwellElecSq U := by
  rw [maxwellElecSq_apply]; positivity

/-- Physical admissibility of `W = (\rho, v_x, v_y, v_z, p)`: `\rho > 0`, `|\mathbf{v}|^2 < 1`,
and `p > 0`. -/
def AdmissibleFluidPrim (W : Fin 5 → ℝ) : Prop := 0 < W 0 ∧ fluidVelSq W < 1 ∧ 0 < W 4
lemma admissibleFluidPrim_def :
    AdmissibleFluidPrim = fun W ↦ 0 < W 0 ∧ fluidVelSq W < 1 ∧ 0 < W 4 := rfl
@[simp, grind =] lemma admissibleFluidPrim_iff (W : Fin 5 → ℝ) :
    AdmissibleFluidPrim W ↔ 0 < W 0 ∧ fluidVelSq W < 1 ∧ 0 < W 4 := Iff.rfl
/-- Set of physically admissible 5-component fluid primitive states. -/
def admissibleFluidPrimSet : Set (Fin 5 → ℝ) := {W | AdmissibleFluidPrim W}
lemma admissibleFluidPrimSet_def : admissibleFluidPrimSet = {W | AdmissibleFluidPrim W} := rfl
@[simp, grind =] lemma mem_admissibleFluidPrimSet (W : Fin 5 → ℝ) :
    W ∈ admissibleFluidPrimSet ↔ AdmissibleFluidPrim W := Iff.rfl

namespace AdmissibleFluidPrim
lemma rho_pos {W : Fin 5 → ℝ} (hW : AdmissibleFluidPrim W) : 0 < W 0 := hW.1
lemma velSq_lt_one {W : Fin 5 → ℝ} (hW : AdmissibleFluidPrim W) : fluidVelSq W < 1 := hW.2.1
lemma p_pos {W : Fin 5 → ℝ} (hW : AdmissibleFluidPrim W) : 0 < W 4 := hW.2.2
lemma one_sub_velSq_pos {W : Fin 5 → ℝ} (hW : AdmissibleFluidPrim W) : 0 < 1 - fluidVelSq W :=
  sub_pos.mpr hW.velSq_lt_one
lemma vx_sq_le_velSq (W : Fin 5 → ℝ) : W 1 ^ 2 ≤ fluidVelSq W := by
  rw [fluidVelSq_apply]; linarith [sq_nonneg (W 2), sq_nonneg (W 3)]
lemma vy_sq_le_velSq (W : Fin 5 → ℝ) : W 2 ^ 2 ≤ fluidVelSq W := by
  rw [fluidVelSq_apply]; linarith [sq_nonneg (W 1), sq_nonneg (W 3)]
lemma vz_sq_le_velSq (W : Fin 5 → ℝ) : W 3 ^ 2 ≤ fluidVelSq W := by
  rw [fluidVelSq_apply]; linarith [sq_nonneg (W 1), sq_nonneg (W 2)]
lemma vx_sq_lt_one {W : Fin 5 → ℝ} (hW : AdmissibleFluidPrim W) : W 1 ^ 2 < 1 :=
  (vx_sq_le_velSq W).trans_lt hW.velSq_lt_one
lemma vy_sq_lt_one {W : Fin 5 → ℝ} (hW : AdmissibleFluidPrim W) : W 2 ^ 2 < 1 :=
  (vy_sq_le_velSq W).trans_lt hW.velSq_lt_one
lemma vz_sq_lt_one {W : Fin 5 → ℝ} (hW : AdmissibleFluidPrim W) : W 3 ^ 2 < 1 :=
  (vz_sq_le_velSq W).trans_lt hW.velSq_lt_one
lemma abs_vx_lt_one {W : Fin 5 → ℝ} (hW : AdmissibleFluidPrim W) : |W 1| < 1 :=
  abs_lt.mpr ⟨by nlinarith [hW.vx_sq_lt_one], by nlinarith [hW.vx_sq_lt_one]⟩
lemma abs_vy_lt_one {W : Fin 5 → ℝ} (hW : AdmissibleFluidPrim W) : |W 2| < 1 :=
  abs_lt.mpr ⟨by nlinarith [hW.vy_sq_lt_one], by nlinarith [hW.vy_sq_lt_one]⟩
lemma abs_vz_lt_one {W : Fin 5 → ℝ} (hW : AdmissibleFluidPrim W) : |W 3| < 1 :=
  abs_lt.mpr ⟨by nlinarith [hW.vz_sq_lt_one], by nlinarith [hW.vz_sq_lt_one]⟩
end AdmissibleFluidPrim

/-- Relativistic Lorentz factor `\Gamma = (1 - |\mathbf{v}|^2)^{-1/2}` (`c = 1`). -/
noncomputable def lorentzFactor (W : Fin 5 → ℝ) : ℝ := (Real.sqrt (1 - fluidVelSq W))⁻¹
lemma lorentzFactor_def : lorentzFactor = fun W ↦ (Real.sqrt (1 - fluidVelSq W))⁻¹ := rfl
@[simp, grind =] lemma lorentzFactor_apply (W : Fin 5 → ℝ) :
    lorentzFactor W = (Real.sqrt (1 - fluidVelSq W))⁻¹ := rfl
lemma lorentzFactor_pos {W : Fin 5 → ℝ} (hW : AdmissibleFluidPrim W) : 0 < lorentzFactor W :=
  inv_pos.mpr (Real.sqrt_pos.mpr hW.one_sub_velSq_pos)
lemma one_le_lorentzFactor {W : Fin 5 → ℝ} (hW : AdmissibleFluidPrim W) : 1 ≤ lorentzFactor W :=
  (one_le_inv₀ (Real.sqrt_pos.mpr hW.one_sub_velSq_pos)).mpr
    ((Real.sqrt_le_sqrt (sub_le_self 1 (fluidVelSq_nonneg W))).trans_eq Real.sqrt_one)
lemma lorentzFactor_sq {W : Fin 5 → ℝ} (hW : AdmissibleFluidPrim W) :
    lorentzFactor W ^ 2 = (1 - fluidVelSq W)⁻¹ := by
  rw [lorentzFactor_apply, inv_pow, Real.sq_sqrt hW.one_sub_velSq_pos.le]
lemma one_sub_velSq_mul_lorentzFactor_sq {W : Fin 5 → ℝ} (hW : AdmissibleFluidPrim W) :
    (1 - fluidVelSq W) * lorentzFactor W ^ 2 = 1 :=
  (lorentzFactor_sq hW).symm ▸ mul_inv_cancel₀ hW.one_sub_velSq_pos.ne'
lemma one_add_velSq_mul_lorentzFactor_sq {W : Fin 5 → ℝ} (hW : AdmissibleFluidPrim W) :
    1 + fluidVelSq W * lorentzFactor W ^ 2 = lorentzFactor W ^ 2 := by
  linarith [one_sub_velSq_mul_lorentzFactor_sq hW]
lemma velSq_mul_lorentzFactor_sq_lt {W : Fin 5 → ℝ} (hW : AdmissibleFluidPrim W) :
    fluidVelSq W * lorentzFactor W ^ 2 < lorentzFactor W ^ 2 := by
  linarith [one_add_velSq_mul_lorentzFactor_sq hW]

/-- Ideal-gas ratio `k_\alpha = \gamma_\alpha / (\gamma_\alpha - 1)`. -/
noncomputable def fluidAdiabaticRatio (γ : ℝ) : ℝ := γ / (γ - 1)
lemma fluidAdiabaticRatio_def : fluidAdiabaticRatio = fun γ ↦ γ / (γ - 1) := rfl
@[simp, grind =] lemma fluidAdiabaticRatio_apply (γ : ℝ) :
    fluidAdiabaticRatio γ = γ / (γ - 1) := rfl
lemma one_lt_fluidAdiabaticRatio {γ : ℝ} (hγ : 1 < γ) : 1 < fluidAdiabaticRatio γ := by
  rw [fluidAdiabaticRatio_apply, one_lt_div (sub_pos.mpr hγ)]; linarith
lemma two_le_fluidAdiabaticRatio {γ : ℝ} (hγ : γ ∈ Set.Ioc 1 2) :
    2 ≤ fluidAdiabaticRatio γ := by
  rw [fluidAdiabaticRatio_apply, le_div_iff₀ (sub_pos.mpr hγ.1)]; linarith [hγ.2]

/-- Polytropic index `n_\alpha = k_\alpha - 1`. -/
noncomputable def fluidPolytropicIndex (γ : ℝ) : ℝ := fluidAdiabaticRatio γ - 1
lemma fluidPolytropicIndex_def : fluidPolytropicIndex = fun γ ↦ fluidAdiabaticRatio γ - 1 := rfl
@[simp, grind =] lemma fluidPolytropicIndex_apply (γ : ℝ) :
    fluidPolytropicIndex γ = fluidAdiabaticRatio γ - 1 := rfl
lemma fluidPolytropicIndex_eq {γ : ℝ} (hγ : 1 < γ) : fluidPolytropicIndex γ = (γ - 1)⁻¹ := by
  rw [fluidPolytropicIndex_apply, fluidAdiabaticRatio_apply]
  have hne := (sub_pos.mpr hγ).ne'; field_simp; ring
lemma fluidPolytropicIndex_pos {γ : ℝ} (hγ : 1 < γ) : 0 < fluidPolytropicIndex γ :=
  (fluidPolytropicIndex_eq hγ).symm ▸ inv_pos.mpr (sub_pos.mpr hγ)

/-- Specific enthalpy `h = 1 + \frac{\gamma}{\gamma - 1}\frac{p}{\rho}` under the ideal EOS. -/
noncomputable def fluidEnthalpy (γ : ℝ) (W : Fin 5 → ℝ) : ℝ :=
  1 + fluidAdiabaticRatio γ * (W 4 / W 0)
lemma fluidEnthalpy_def : fluidEnthalpy = fun γ W ↦ 1 + fluidAdiabaticRatio γ * (W 4 / W 0) := rfl
@[simp, grind =] lemma fluidEnthalpy_apply (γ : ℝ) (W : Fin 5 → ℝ) :
    fluidEnthalpy γ W = 1 + fluidAdiabaticRatio γ * (W 4 / W 0) := rfl
lemma one_lt_fluidEnthalpy {γ : ℝ} {W : Fin 5 → ℝ} (hγ : 1 < γ) (hW : AdmissibleFluidPrim W) :
    1 < fluidEnthalpy γ W := by
  rw [fluidEnthalpy_apply]; have hk := zero_lt_one.trans (one_lt_fluidAdiabaticRatio hγ)
  linarith [mul_pos hk (div_pos hW.p_pos hW.rho_pos)]
lemma fluidEnthalpy_pos {γ : ℝ} {W : Fin 5 → ℝ} (hγ : 1 < γ) (hW : AdmissibleFluidPrim W) :
    0 < fluidEnthalpy γ W := zero_lt_one.trans (one_lt_fluidEnthalpy hγ hW)

/-- Squared relativistic sound speed `c^2 = \frac{k p}{n \rho h}`. -/
noncomputable def fluidSoundSpeedSq (γ : ℝ) (W : Fin 5 → ℝ) : ℝ :=
  fluidAdiabaticRatio γ * W 4 / (fluidPolytropicIndex γ * W 0 * fluidEnthalpy γ W)
lemma fluidSoundSpeedSq_def : fluidSoundSpeedSq = fun γ W ↦
    fluidAdiabaticRatio γ * W 4 / (fluidPolytropicIndex γ * W 0 * fluidEnthalpy γ W) := rfl
@[simp, grind =] lemma fluidSoundSpeedSq_apply (γ : ℝ) (W : Fin 5 → ℝ) : fluidSoundSpeedSq γ W =
    fluidAdiabaticRatio γ * W 4 / (fluidPolytropicIndex γ * W 0 * fluidEnthalpy γ W) := rfl
lemma fluidSoundSpeedSq_eq {γ : ℝ} {W : Fin 5 → ℝ} (hγ : 1 < γ) (hW : AdmissibleFluidPrim W) :
    fluidSoundSpeedSq γ W = γ * W 4 / (W 0 * fluidEnthalpy γ W) := by
  rw [fluidSoundSpeedSq_apply, fluidPolytropicIndex_eq hγ, fluidAdiabaticRatio_apply]
  have hγ1 := (sub_pos.mpr hγ).ne'; have hρ := hW.rho_pos.ne'
  have hh := (fluidEnthalpy_pos hγ hW).ne'; field_simp
lemma fluidSoundSpeedSq_pos {γ : ℝ} {W : Fin 5 → ℝ} (hγ : 1 < γ) (hW : AdmissibleFluidPrim W) :
    0 < fluidSoundSpeedSq γ W :=
  (fluidSoundSpeedSq_eq hγ hW).symm ▸ div_pos (mul_pos (zero_lt_one.trans hγ) hW.p_pos)
    (mul_pos hW.rho_pos (fluidEnthalpy_pos hγ hW))

/-- Under ideal EOS with `\gamma \in (1, 2]` and admissible primitive state `W`, the sound speed
is strictly subluminal (`c^2 < 1`). -/
theorem fluidSoundSpeedSq_lt_one {γ : ℝ} {W : Fin 5 → ℝ}
    (hγ : γ ∈ Set.Ioc 1 2) (hW : AdmissibleFluidPrim W) : fluidSoundSpeedSq γ W < 1 := by
  rw [fluidSoundSpeedSq_eq hγ.1 hW, div_lt_one (mul_pos hW.rho_pos (fluidEnthalpy_pos hγ.1 hW))]
  have hρh : W 0 * fluidEnthalpy γ W = W 0 + fluidAdiabaticRatio γ * W 4 := by
    rw [fluidEnthalpy_apply]; have hρ := hW.rho_pos.ne'; field_simp
  have hγ_le_k : γ ≤ fluidAdiabaticRatio γ := by
    rw [fluidAdiabaticRatio_apply, le_div_iff₀ (sub_pos.mpr hγ.1)]; nlinarith [hγ.1, hγ.2]
  linarith [mul_le_mul_of_nonneg_right hγ_le_k hW.p_pos.le, hW.rho_pos, hρh]

end PrimitiveAndEOS

/-! ### Conservative-to-primitive correspondence and physical domain `\Omega` -/
section ConservativeDomain

/-- Conservative 5-vector `(D, M_x, M_y, M_z, \mathcal{E})` associated to primitive state `W`
and adiabatic index `\gamma`. -/
noncomputable def fluidConsOfPrim (γ : ℝ) (W : Fin 5 → ℝ) : Fin 5 → ℝ :=
  ![W 0 * lorentzFactor W, W 0 * fluidEnthalpy γ W * lorentzFactor W ^ 2 * W 1,
    W 0 * fluidEnthalpy γ W * lorentzFactor W ^ 2 * W 2,
    W 0 * fluidEnthalpy γ W * lorentzFactor W ^ 2 * W 3,
    W 0 * fluidEnthalpy γ W * lorentzFactor W ^ 2 - W 4]
lemma fluidConsOfPrim_def : fluidConsOfPrim = fun γ W ↦
    ![W 0 * lorentzFactor W, W 0 * fluidEnthalpy γ W * lorentzFactor W ^ 2 * W 1,
      W 0 * fluidEnthalpy γ W * lorentzFactor W ^ 2 * W 2,
      W 0 * fluidEnthalpy γ W * lorentzFactor W ^ 2 * W 3,
      W 0 * fluidEnthalpy γ W * lorentzFactor W ^ 2 - W 4] := rfl
section
variable (γ : ℝ) (W : Fin 5 → ℝ)
@[simp, grind =] lemma fluidConsOfPrim_zero : fluidConsOfPrim γ W 0 = W 0 * lorentzFactor W := rfl
@[simp, grind =] lemma fluidConsOfPrim_one :
    fluidConsOfPrim γ W 1 = W 0 * fluidEnthalpy γ W * lorentzFactor W ^ 2 * W 1 := rfl
@[simp, grind =] lemma fluidConsOfPrim_two :
    fluidConsOfPrim γ W 2 = W 0 * fluidEnthalpy γ W * lorentzFactor W ^ 2 * W 2 := rfl
@[simp, grind =] lemma fluidConsOfPrim_three :
    fluidConsOfPrim γ W 3 = W 0 * fluidEnthalpy γ W * lorentzFactor W ^ 2 * W 3 := rfl
@[simp, grind =] lemma fluidConsOfPrim_four :
    fluidConsOfPrim γ W 4 = W 0 * fluidEnthalpy γ W * lorentzFactor W ^ 2 - W 4 := rfl
end

/-- Admissible 5-component fluid conservative states (image of `admissibleFluidPrimSet`). -/
noncomputable def admissibleFluidConsSet (γ : ℝ) : Set (Fin 5 → ℝ) :=
  fluidConsOfPrim γ '' admissibleFluidPrimSet
lemma admissibleFluidConsSet_def :
    admissibleFluidConsSet = fun γ ↦ fluidConsOfPrim γ '' admissibleFluidPrimSet := rfl
@[simp, grind =] lemma mem_admissibleFluidConsSet (γ : ℝ) (U : Fin 5 → ℝ) :
    U ∈ admissibleFluidConsSet γ ↔ ∃ W, AdmissibleFluidPrim W ∧ fluidConsOfPrim γ W = U := by
  simp only [admissibleFluidConsSet_def, Set.mem_image, mem_admissibleFluidPrimSet]
/-- Admissible 18-component two-fluid plasma domain `\Omega`. -/
noncomputable def admissiblePlasmaConsSet (γi γe : ℝ) : Set (Fin 18 → ℝ) :=
  {U | fluidIonBlock U ∈ admissibleFluidConsSet γi ∧
    fluidElectronBlock U ∈ admissibleFluidConsSet γe}
lemma admissiblePlasmaConsSet_def : admissiblePlasmaConsSet = fun γi γe ↦
    {U | fluidIonBlock U ∈ admissibleFluidConsSet γi ∧
      fluidElectronBlock U ∈ admissibleFluidConsSet γe} := rfl
@[simp, grind =] lemma mem_admissiblePlasmaConsSet (γi γe : ℝ) (U : Fin 18 → ℝ) :
    U ∈ admissiblePlasmaConsSet γi γe ↔ fluidIonBlock U ∈ admissibleFluidConsSet γi ∧
      fluidElectronBlock U ∈ admissibleFluidConsSet γe := Iff.rfl

private lemma rho_mul_fluidEnthalpy_eq (γ : ℝ) {W : Fin 5 → ℝ} (hW : AdmissibleFluidPrim W) :
    W 0 * fluidEnthalpy γ W = W 0 + fluidAdiabaticRatio γ * W 4 := by
  rw [fluidEnthalpy_apply]; have hρ := hW.rho_pos.ne'; field_simp
lemma fluidConsOfPrim_zero_pos (γ : ℝ) {W : Fin 5 → ℝ} (hW : AdmissibleFluidPrim W) :
    0 < fluidConsOfPrim γ W 0 := mul_pos hW.rho_pos (lorentzFactor_pos hW)

/-- On admissible primitive states with `1 < \gamma`, total energy strictly exceeds
relativistic mass density: `D < \mathcal{E}`. -/
theorem fluidConsOfPrim_energy_gt_density {γ : ℝ} {W : Fin 5 → ℝ}
    (hγ : 1 < γ) (hW : AdmissibleFluidPrim W) :
    fluidConsOfPrim γ W 0 < fluidConsOfPrim γ W 4 := by
  rw [fluidConsOfPrim_zero, fluidConsOfPrim_four, rho_mul_fluidEnthalpy_eq γ hW]
  have hΓ := one_le_lorentzFactor hW; have hk := one_lt_fluidAdiabaticRatio hγ
  have hΓsq : 1 ≤ lorentzFactor W ^ 2 := by nlinarith
  have h1 := mul_nonneg (mul_pos hW.rho_pos (lorentzFactor_pos hW)).le (sub_nonneg.mpr hΓ)
  have h2 := mul_pos (show 0 < fluidAdiabaticRatio γ * lorentzFactor W ^ 2 - 1 by nlinarith)
    hW.p_pos
  linarith
lemma fluidConsOfPrim_four_pos {γ : ℝ} {W : Fin 5 → ℝ}
    (hγ : 1 < γ) (hW : AdmissibleFluidPrim W) : 0 < fluidConsOfPrim γ W 4 :=
  (fluidConsOfPrim_zero_pos γ hW).trans (fluidConsOfPrim_energy_gt_density hγ hW)

/-- On admissible primitive states with `\gamma \in (1, 2]`, the conservative 5-vector
satisfies the timelike causality inequality `D^2 + |\mathbf{M}|^2 < \mathcal{E}^2`. -/
theorem fluidConsOfPrim_causal {γ : ℝ} {W : Fin 5 → ℝ}
    (hγ : γ ∈ Set.Ioc 1 2) (hW : AdmissibleFluidPrim W) :
    fluidConsOfPrim γ W 0 ^ 2 + fluidConsOfPrim γ W 1 ^ 2 +
      fluidConsOfPrim γ W 2 ^ 2 + fluidConsOfPrim γ W 3 ^ 2 < fluidConsOfPrim γ W 4 ^ 2 := by
  rw [fluidConsOfPrim_zero, fluidConsOfPrim_one, fluidConsOfPrim_two,
    fluidConsOfPrim_three, fluidConsOfPrim_four]
  set q : ℝ := W 0 * fluidEnthalpy γ W; set Γ : ℝ := lorentzFactor W
  rw [← sub_pos, show (q * Γ ^ 2 - W 4) ^ 2 - ((W 0 * Γ) ^ 2 + (q * Γ ^ 2 * W 1) ^ 2 +
    (q * Γ ^ 2 * W 2) ^ 2 + (q * Γ ^ 2 * W 3) ^ 2) = Γ ^ 2 * ((1 - fluidVelSq W) * Γ ^ 2 *
    q ^ 2 - W 0 ^ 2 - 2 * q * W 4) + W 4 ^ 2 from by rw [fluidVelSq_apply]; ring,
    one_sub_velSq_mul_lorentzFactor_sq hW, one_mul]
  dsimp only [q]; rw [rho_mul_fluidEnthalpy_eq γ hW, show (W 0 + fluidAdiabaticRatio γ * W 4) ^ 2 -
    W 0 ^ 2 - 2 * (W 0 + fluidAdiabaticRatio γ * W 4) * W 4 = 2 * (fluidAdiabaticRatio γ - 1) *
    W 0 * W 4 + fluidAdiabaticRatio γ * (fluidAdiabaticRatio γ - 2) * W 4 ^ 2 by ring]
  have hΓpos := sq_pos_of_pos (lorentzFactor_pos hW); have hρ := hW.rho_pos; have hp := hW.p_pos
  nlinarith [mul_pos (mul_pos (sub_pos.mpr (one_lt_fluidAdiabaticRatio hγ.1)) hρ) hp,
    mul_nonneg (mul_nonneg (by linarith [two_le_fluidAdiabaticRatio hγ] :
      0 ≤ fluidAdiabaticRatio γ) (sub_nonneg.mpr (two_le_fluidAdiabaticRatio hγ)))
      (sq_nonneg (W 4))]
private lemma fluidConsOfPrim_q_pos {γ : ℝ} {W : Fin 5 → ℝ}
    (hγ : 1 < γ) (hW : AdmissibleFluidPrim W) : 0 < fluidConsOfPrim γ W 4 + W 4 := by
  rw [fluidConsOfPrim_four, sub_add_cancel]
  exact mul_pos (mul_pos hW.rho_pos (fluidEnthalpy_pos hγ hW))
    (sq_pos_of_pos (lorentzFactor_pos hW))
private lemma fluidConsOfPrim_energy_rel {γ : ℝ} {W : Fin 5 → ℝ} (hγ : 1 < γ)
    (hW : AdmissibleFluidPrim W) (Msq : ℝ) (hM : Msq = fluidConsOfPrim γ W 1 ^ 2 +
      fluidConsOfPrim γ W 2 ^ 2 + fluidConsOfPrim γ W 3 ^ 2) :
    Msq = (fluidConsOfPrim γ W 4 + W 4) ^ 2 * fluidVelSq W ∧
      fluidConsOfPrim γ W 0 * Real.sqrt (1 - Msq / (fluidConsOfPrim γ W 4 + W 4) ^ 2) +
        Msq / (fluidConsOfPrim γ W 4 + W 4) + (fluidAdiabaticRatio γ - 1) * W 4 =
          fluidConsOfPrim γ W 4 := by
  set q := fluidConsOfPrim γ W 4 + W 4; have hΓpos := lorentzFactor_pos hW
  have hq_def : q = W 0 * fluidEnthalpy γ W * lorentzFactor W ^ 2 := by simp [q]
  have hq_pos := fluidConsOfPrim_q_pos hγ hW
  have hMsq : Msq = q ^ 2 * fluidVelSq W := by
    rw [hM]; simp only [fluidConsOfPrim_one, fluidConsOfPrim_two, fluidConsOfPrim_three,
      fluidVelSq_apply, hq_def]; ring
  refine ⟨hMsq, ?_⟩
  have hD : fluidConsOfPrim γ W 0 * Real.sqrt (1 - Msq / q ^ 2) = W 0 := by
    rw [hMsq, mul_div_cancel_left₀ _ (pow_ne_zero 2 hq_pos.ne'), show Real.sqrt (1 - fluidVelSq W) =
      (lorentzFactor W)⁻¹ from by rw [lorentzFactor_apply, inv_inv], fluidConsOfPrim_zero,
      mul_assoc, mul_inv_cancel₀ hΓpos.ne', mul_one]
  have hq_sub : q - q * fluidVelSq W = W 0 + fluidAdiabaticRatio γ * W 4 := by
    rw [show q - q * fluidVelSq W = (W 0 * fluidEnthalpy γ W) * ((1 - fluidVelSq W) *
      lorentzFactor W ^ 2) from by rw [hq_def]; ring, one_sub_velSq_mul_lorentzFactor_sq hW,
      mul_one, rho_mul_fluidEnthalpy_eq γ hW]
  rw [hD, show Msq / q = q * fluidVelSq W from by rw [hMsq, sq, mul_assoc,
    mul_div_cancel_left₀ _ hq_pos.ne'], show fluidConsOfPrim γ W 4 = q - W 4 from by simp [q]]
  linarith
private lemma fluidConsOfPrim_p_le {γ : ℝ} {W₁ W₂ : Fin 5 → ℝ} (hγ : γ ∈ Set.Ioc 1 2)
    (h₁ : AdmissibleFluidPrim W₁) (h₂ : AdmissibleFluidPrim W₂)
    (hU : fluidConsOfPrim γ W₁ = fluidConsOfPrim γ W₂) : W₁ 4 ≤ W₂ 4 := by
  by_contra! hlt
  set D := fluidConsOfPrim γ W₁ 0; set E := fluidConsOfPrim γ W₁ 4
  set Msq := fluidConsOfPrim γ W₁ 1 ^ 2 + fluidConsOfPrim γ W₁ 2 ^ 2 +
    fluidConsOfPrim γ W₁ 3 ^ 2; set q₁ := E + W₁ 4; set q₂ := E + W₂ 4
  have hq₁_pos : 0 < q₁ := fluidConsOfPrim_q_pos hγ.1 h₁
  have hq₂_pos : 0 < q₂ := by simpa only [← congrFun hU 4] using fluidConsOfPrim_q_pos hγ.1 h₂
  obtain ⟨_, hrel₁⟩ := fluidConsOfPrim_energy_rel hγ.1 h₁ Msq rfl
  obtain ⟨hMsq_eq₂, hrel₂⟩ := fluidConsOfPrim_energy_rel hγ.1 h₂ Msq
    (by simp only [Msq, congrFun hU 1, congrFun hU 2, congrFun hU 3])
  rw [(congrFun hU 0).symm, (congrFun hU 4).symm] at hrel₂; rw [(congrFun hU 4).symm] at hMsq_eq₂
  have hMsq_lt : Msq < q₂ ^ 2 := by
    have hv := h₂.velSq_lt_one; have hq2sq := sq_pos_of_pos hq₂_pos; nlinarith
  have hD_le : D * Real.sqrt (1 - Msq / q₂ ^ 2) ≤ D * Real.sqrt (1 - Msq / q₁ ^ 2) :=
    mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (sub_le_sub_left (div_le_div_of_nonneg_left
      (by positivity) (sq_pos_of_pos hq₂_pos) (by nlinarith)) 1)) (fluidConsOfPrim_zero_pos γ h₁).le
  have hfrac_lt : Msq / (q₁ * q₂) < 1 :=
    (div_lt_one (mul_pos hq₁_pos hq₂_pos)).mpr (lt_of_lt_of_le hMsq_lt (by nlinarith))
  have hM_diff : Msq / q₁ - Msq / q₂ = -(Msq / (q₁ * q₂)) * (W₁ 4 - W₂ 4) := by
    have h1 := hq₁_pos.ne'; have h2 := hq₂_pos.ne'
    calc Msq / q₁ - Msq / q₂ = -(Msq * (q₁ - q₂)) / (q₁ * q₂) := by field_simp; ring
      _ = -(Msq / (q₁ * q₂)) * (W₁ 4 - W₂ 4) := by rw [show q₁ - q₂ = W₁ 4 - W₂ 4 by ring]; ring
  linarith [mul_pos (show 0 < (fluidAdiabaticRatio γ - 1) - Msq / (q₁ * q₂) by
    linarith [two_le_fluidAdiabaticRatio hγ]) (sub_pos.mpr hlt)]

/-- On admissible primitive states with `\gamma \in (1, 2]`, the primitive-to-conservative map
is injective (`Set.InjOn`). -/
theorem injOn_fluidConsOfPrim {γ : ℝ} (hγ : γ ∈ Set.Ioc 1 2) :
    Set.InjOn (fluidConsOfPrim γ) admissibleFluidPrimSet := by
  intro W₁ hW₁ W₂ hW₂ hU; rw [mem_admissibleFluidPrimSet] at hW₁ hW₂
  have hp_eq : W₁ 4 = W₂ 4 := le_antisymm
    (fluidConsOfPrim_p_le hγ hW₁ hW₂ hU) (fluidConsOfPrim_p_le hγ hW₂ hW₁ hU.symm)
  set q₁ := fluidConsOfPrim γ W₁ 4 + W₁ 4; set q₂ := fluidConsOfPrim γ W₂ 4 + W₂ 4
  have hq_eq : q₁ = q₂ := by simp only [q₁, q₂, congrFun hU 4, hp_eq]
  have hq_pos := fluidConsOfPrim_q_pos hγ.1 hW₁
  have hq1 : q₁ = W₁ 0 * fluidEnthalpy γ W₁ * lorentzFactor W₁ ^ 2 := by simp [q₁]
  have hq2 : q₂ = W₂ 0 * fluidEnthalpy γ W₂ * lorentzFactor W₂ ^ 2 := by simp [q₂]
  have hv (k : Fin 5) (h1 : fluidConsOfPrim γ W₁ k = q₁ * W₁ k)
      (h2 : fluidConsOfPrim γ W₂ k = q₂ * W₂ k) : W₁ k = W₂ k :=
    mul_left_cancel₀ hq_pos.ne' (by simpa only [h1, h2, ← hq_eq] using congrFun hU k)
  have hv1 := hv 1 (by simp [hq1]) (by simp [hq2])
  have hv2 := hv 2 (by simp [hq1]) (by simp [hq2])
  have hv3 := hv 3 (by simp [hq1]) (by simp [hq2])
  have hΓ_eq : lorentzFactor W₁ = lorentzFactor W₂ := by
    simp only [lorentzFactor_apply, fluidVelSq_apply, hv1, hv2, hv3]
  have hρ_eq : W₁ 0 = W₂ 0 := mul_right_cancel₀ (lorentzFactor_pos hW₂).ne'
    (by simpa only [fluidConsOfPrim_zero, hΓ_eq] using congrFun hU 0)
  ext i; fin_cases i <;> assumption

/-- Recovery of fluid primitive variables `W = (\rho, v_x, v_y, v_z, p)` from conservative
variables `U` on `admissibleFluidPrimSet`. -/
noncomputable def fluidPrimOfCons (γ : ℝ) : (Fin 5 → ℝ) → Fin 5 → ℝ :=
  Function.invFunOn (fluidConsOfPrim γ) admissibleFluidPrimSet
lemma fluidPrimOfCons_def : fluidPrimOfCons =
    fun γ ↦ Function.invFunOn (fluidConsOfPrim γ) admissibleFluidPrimSet := rfl
lemma fluidPrimOfCons_apply (γ : ℝ) (U : Fin 5 → ℝ) : fluidPrimOfCons γ U =
    Function.invFunOn (fluidConsOfPrim γ) admissibleFluidPrimSet U := rfl
lemma admissibleFluidPrim_fluidPrimOfCons {γ : ℝ} {U : Fin 5 → ℝ}
    (hU : U ∈ admissibleFluidConsSet γ) : AdmissibleFluidPrim (fluidPrimOfCons γ U) := by
  rw [mem_admissibleFluidConsSet] at hU; rcases hU with ⟨W, hW, rfl⟩
  exact Function.invFunOn_mem ⟨W, (mem_admissibleFluidPrimSet W).mpr hW, rfl⟩
lemma fluidConsOfPrim_fluidPrimOfCons {γ : ℝ} {U : Fin 5 → ℝ}
    (hU : U ∈ admissibleFluidConsSet γ) : fluidConsOfPrim γ (fluidPrimOfCons γ U) = U := by
  rw [mem_admissibleFluidConsSet] at hU; rcases hU with ⟨W, hW, rfl⟩
  exact Function.invFunOn_eq ⟨W, (mem_admissibleFluidPrimSet W).mpr hW, rfl⟩
lemma fluidPrimOfCons_fluidConsOfPrim {γ : ℝ} {W : Fin 5 → ℝ}
    (hγ : γ ∈ Set.Ioc 1 2) (hW : AdmissibleFluidPrim W) :
    fluidPrimOfCons γ (fluidConsOfPrim γ W) = W :=
  (injOn_fluidConsOfPrim hγ).leftInvOn_invFunOn ((mem_admissibleFluidPrimSet W).mpr hW)

/-- Recovery of the 18-component primitive vector `(\mathbf{W}_i, \mathbf{W}_e, \mathbf{U}_m)`
from an 18-component conservative state `U`. -/
noncomputable def plasmaPrimOfCons (γi γe : ℝ) (U : Fin 18 → ℝ) : Fin 18 → ℝ :=
  fin18OfBlocks (fluidPrimOfCons γi (fluidIonBlock U))
    (fluidPrimOfCons γe (fluidElectronBlock U)) (maxwellBlock U)
lemma plasmaPrimOfCons_def : plasmaPrimOfCons = fun γi γe U ↦ fin18OfBlocks
    (fluidPrimOfCons γi (fluidIonBlock U)) (fluidPrimOfCons γe (fluidElectronBlock U))
    (maxwellBlock U) := rfl
section
variable (γi γe : ℝ) (U : Fin 18 → ℝ)
@[simp, grind =] lemma plasmaPrimOfCons_apply (k : Fin 18) :
    plasmaPrimOfCons γi γe U k = fin18OfBlocks (fluidPrimOfCons γi (fluidIonBlock U))
      (fluidPrimOfCons γe (fluidElectronBlock U)) (maxwellBlock U) k := rfl
@[simp, grind =] lemma fluidIonBlock_plasmaPrimOfCons : fluidIonBlock (plasmaPrimOfCons γi γe U) =
    fluidPrimOfCons γi (fluidIonBlock U) := by simp [plasmaPrimOfCons_def]
@[simp, grind =] lemma fluidElectronBlock_plasmaPrimOfCons : fluidElectronBlock
    (plasmaPrimOfCons γi γe U) = fluidPrimOfCons γe (fluidElectronBlock U) := by
  simp [plasmaPrimOfCons_def]
@[simp, grind =] lemma maxwellBlock_plasmaPrimOfCons :
    maxwellBlock (plasmaPrimOfCons γi γe U) = maxwellBlock U := by simp [plasmaPrimOfCons_def]
end

end ConservativeDomain

/-! ### Physical fluxes -/
section PhysicalFluxes

/-- Fluid `x`-directional flux `\mathbf{f}_\alpha^x` in primitive variables `W`. -/
noncomputable def fluidFluxPrimX (γ : ℝ) (W : Fin 5 → ℝ) : Fin 5 → ℝ :=
  let U := fluidConsOfPrim γ W; ![U 0 * W 1, U 1 * W 1 + W 4, U 2 * W 1, U 3 * W 1, U 1]
lemma fluidFluxPrimX_def : fluidFluxPrimX = fun γ W ↦ let U := fluidConsOfPrim γ W
    ![U 0 * W 1, U 1 * W 1 + W 4, U 2 * W 1, U 3 * W 1, U 1] := rfl
/-- Fluid `y`-directional flux `\mathbf{f}_\alpha^y` in primitive variables `W`. -/
noncomputable def fluidFluxPrimY (γ : ℝ) (W : Fin 5 → ℝ) : Fin 5 → ℝ :=
  let U := fluidConsOfPrim γ W; ![U 0 * W 2, U 1 * W 2, U 2 * W 2 + W 4, U 3 * W 2, U 2]
lemma fluidFluxPrimY_def : fluidFluxPrimY = fun γ W ↦ let U := fluidConsOfPrim γ W
    ![U 0 * W 2, U 1 * W 2, U 2 * W 2 + W 4, U 3 * W 2, U 2] := rfl
section
variable (γ : ℝ) (W : Fin 5 → ℝ)
@[simp, grind =] lemma fluidFluxPrimX_zero :
    fluidFluxPrimX γ W 0 = fluidConsOfPrim γ W 0 * W 1 := rfl
@[simp, grind =] lemma fluidFluxPrimX_one :
    fluidFluxPrimX γ W 1 = fluidConsOfPrim γ W 1 * W 1 + W 4 := rfl
@[simp, grind =] lemma fluidFluxPrimX_two :
    fluidFluxPrimX γ W 2 = fluidConsOfPrim γ W 2 * W 1 := rfl
@[simp, grind =] lemma fluidFluxPrimX_three :
    fluidFluxPrimX γ W 3 = fluidConsOfPrim γ W 3 * W 1 := rfl
@[simp, grind =] lemma fluidFluxPrimX_four :
    fluidFluxPrimX γ W 4 = fluidConsOfPrim γ W 1 := rfl
@[simp, grind =] lemma fluidFluxPrimY_zero :
    fluidFluxPrimY γ W 0 = fluidConsOfPrim γ W 0 * W 2 := rfl
@[simp, grind =] lemma fluidFluxPrimY_one :
    fluidFluxPrimY γ W 1 = fluidConsOfPrim γ W 1 * W 2 := rfl
@[simp, grind =] lemma fluidFluxPrimY_two :
    fluidFluxPrimY γ W 2 = fluidConsOfPrim γ W 2 * W 2 + W 4 := rfl
@[simp, grind =] lemma fluidFluxPrimY_three :
    fluidFluxPrimY γ W 3 = fluidConsOfPrim γ W 3 * W 2 := rfl
@[simp, grind =] lemma fluidFluxPrimY_four :
    fluidFluxPrimY γ W 4 = fluidConsOfPrim γ W 2 := rfl
end

/-- Fluid `x`-directional flux `\mathbf{f}_\alpha^x(\mathbf{U}_\alpha)` on conservative
states. -/
noncomputable def fluidFluxX (γ : ℝ) (U : Fin 5 → ℝ) : Fin 5 → ℝ :=
  fluidFluxPrimX γ (fluidPrimOfCons γ U)
lemma fluidFluxX_def : fluidFluxX = fun γ U ↦ fluidFluxPrimX γ (fluidPrimOfCons γ U) := rfl
@[simp, grind =] lemma fluidFluxX_apply (γ : ℝ) (U : Fin 5 → ℝ) (k : Fin 5) :
    fluidFluxX γ U k = fluidFluxPrimX γ (fluidPrimOfCons γ U) k := rfl
lemma fluidFluxX_fluidConsOfPrim {γ : ℝ} {W : Fin 5 → ℝ}
    (hγ : γ ∈ Set.Ioc 1 2) (hW : AdmissibleFluidPrim W) :
    fluidFluxX γ (fluidConsOfPrim γ W) = fluidFluxPrimX γ W := by
  simp only [fluidFluxX_def, fluidPrimOfCons_fluidConsOfPrim hγ hW]
/-- Fluid `y`-directional flux `\mathbf{f}_\alpha^y(\mathbf{U}_\alpha)` on conservative
states. -/
noncomputable def fluidFluxY (γ : ℝ) (U : Fin 5 → ℝ) : Fin 5 → ℝ :=
  fluidFluxPrimY γ (fluidPrimOfCons γ U)
lemma fluidFluxY_def : fluidFluxY = fun γ U ↦ fluidFluxPrimY γ (fluidPrimOfCons γ U) := rfl
@[simp, grind =] lemma fluidFluxY_apply (γ : ℝ) (U : Fin 5 → ℝ) (k : Fin 5) :
    fluidFluxY γ U k = fluidFluxPrimY γ (fluidPrimOfCons γ U) k := rfl
lemma fluidFluxY_fluidConsOfPrim {γ : ℝ} {W : Fin 5 → ℝ}
    (hγ : γ ∈ Set.Ioc 1 2) (hW : AdmissibleFluidPrim W) :
    fluidFluxY γ (fluidConsOfPrim γ W) = fluidFluxPrimY γ W := by
  simp only [fluidFluxY_def, fluidPrimOfCons_fluidConsOfPrim hγ hW]

/-- Perfectly hyperbolic Maxwell `x`-directional flux `\mathbf{f}_m^x`. -/
def maxwellFluxX (χ κ : ℝ) (U : Fin 8 → ℝ) : Fin 8 → ℝ :=
  ![κ * U 7, -U 5, U 4, χ * U 6, U 2, -U 1, χ * U 3, κ * U 0]
lemma maxwellFluxX_def : maxwellFluxX = fun χ κ U ↦
    ![κ * U 7, -U 5, U 4, χ * U 6, U 2, -U 1, χ * U 3, κ * U 0] := rfl
/-- Perfectly hyperbolic Maxwell `y`-directional flux `\mathbf{f}_m^y`. -/
def maxwellFluxY (χ κ : ℝ) (U : Fin 8 → ℝ) : Fin 8 → ℝ :=
  ![U 5, κ * U 7, -U 3, -U 2, χ * U 6, U 0, χ * U 4, κ * U 1]
lemma maxwellFluxY_def : maxwellFluxY = fun χ κ U ↦
    ![U 5, κ * U 7, -U 3, -U 2, χ * U 6, U 0, χ * U 4, κ * U 1] := rfl
section
variable (χ κ : ℝ) (U : Fin 8 → ℝ)
@[simp, grind =] lemma maxwellFluxX_zero : maxwellFluxX χ κ U 0 = κ * U 7 := rfl
@[simp, grind =] lemma maxwellFluxX_one : maxwellFluxX χ κ U 1 = -U 5 := rfl
@[simp, grind =] lemma maxwellFluxX_two : maxwellFluxX χ κ U 2 = U 4 := rfl
@[simp, grind =] lemma maxwellFluxX_three : maxwellFluxX χ κ U 3 = χ * U 6 := rfl
@[simp, grind =] lemma maxwellFluxX_four : maxwellFluxX χ κ U 4 = U 2 := rfl
@[simp, grind =] lemma maxwellFluxX_five : maxwellFluxX χ κ U 5 = -U 1 := rfl
@[simp, grind =] lemma maxwellFluxX_six : maxwellFluxX χ κ U 6 = χ * U 3 := rfl
@[simp, grind =] lemma maxwellFluxX_seven : maxwellFluxX χ κ U 7 = κ * U 0 := rfl
@[simp, grind =] lemma maxwellFluxY_zero : maxwellFluxY χ κ U 0 = U 5 := rfl
@[simp, grind =] lemma maxwellFluxY_one : maxwellFluxY χ κ U 1 = κ * U 7 := rfl
@[simp, grind =] lemma maxwellFluxY_two : maxwellFluxY χ κ U 2 = -U 3 := rfl
@[simp, grind =] lemma maxwellFluxY_three : maxwellFluxY χ κ U 3 = -U 2 := rfl
@[simp, grind =] lemma maxwellFluxY_four : maxwellFluxY χ κ U 4 = χ * U 6 := rfl
@[simp, grind =] lemma maxwellFluxY_five : maxwellFluxY χ κ U 5 = U 0 := rfl
@[simp, grind =] lemma maxwellFluxY_six : maxwellFluxY χ κ U 6 = χ * U 4 := rfl
@[simp, grind =] lemma maxwellFluxY_seven : maxwellFluxY χ κ U 7 = κ * U 1 := rfl
lemma maxwellFluxX_smul (c : ℝ) : maxwellFluxX χ κ (c • U) = c • maxwellFluxX χ κ U := by
  ext k; fin_cases k <;> simp <;> ring
lemma maxwellFluxY_smul (c : ℝ) : maxwellFluxY χ κ (c • U) = c • maxwellFluxY χ κ U := by
  ext k; fin_cases k <;> simp <;> ring
end
lemma maxwellFluxX_add (χ κ : ℝ) (U V : Fin 8 → ℝ) :
    maxwellFluxX χ κ (U + V) = maxwellFluxX χ κ U + maxwellFluxX χ κ V := by
  ext k; fin_cases k <;> simp <;> ring
lemma maxwellFluxY_add (χ κ : ℝ) (U V : Fin 8 → ℝ) :
    maxwellFluxY χ κ (U + V) = maxwellFluxY χ κ U + maxwellFluxY χ κ V := by
  ext k; fin_cases k <;> simp <;> ring

/-- Complete 18-component `x`-directional physical flux `\mathbf{f}^x(\mathbf{U})`. -/
noncomputable def plasmaFluxX (γi γe χ κ : ℝ) (U : Fin 18 → ℝ) : Fin 18 → ℝ :=
  fin18OfBlocks (fluidFluxX γi (fluidIonBlock U))
    (fluidFluxX γe (fluidElectronBlock U)) (maxwellFluxX χ κ (maxwellBlock U))
lemma plasmaFluxX_def : plasmaFluxX = fun γi γe χ κ U ↦ fin18OfBlocks
    (fluidFluxX γi (fluidIonBlock U)) (fluidFluxX γe (fluidElectronBlock U))
    (maxwellFluxX χ κ (maxwellBlock U)) := rfl
/-- Complete 18-component `y`-directional physical flux `\mathbf{f}^y(\mathbf{U})`. -/
noncomputable def plasmaFluxY (γi γe χ κ : ℝ) (U : Fin 18 → ℝ) : Fin 18 → ℝ :=
  fin18OfBlocks (fluidFluxY γi (fluidIonBlock U))
    (fluidFluxY γe (fluidElectronBlock U)) (maxwellFluxY χ κ (maxwellBlock U))
lemma plasmaFluxY_def : plasmaFluxY = fun γi γe χ κ U ↦ fin18OfBlocks
    (fluidFluxY γi (fluidIonBlock U)) (fluidFluxY γe (fluidElectronBlock U))
    (maxwellFluxY χ κ (maxwellBlock U)) := rfl
section
variable (γi γe χ κ : ℝ) (U : Fin 18 → ℝ)
@[simp, grind =] lemma plasmaFluxX_apply (k : Fin 18) :
    plasmaFluxX γi γe χ κ U k = fin18OfBlocks (fluidFluxX γi (fluidIonBlock U))
      (fluidFluxX γe (fluidElectronBlock U)) (maxwellFluxX χ κ (maxwellBlock U)) k := rfl
@[simp, grind =] lemma fluidIonBlock_plasmaFluxX : fluidIonBlock
    (plasmaFluxX γi γe χ κ U) = fluidFluxX γi (fluidIonBlock U) := by simp [plasmaFluxX_def]
@[simp, grind =] lemma fluidElectronBlock_plasmaFluxX : fluidElectronBlock
    (plasmaFluxX γi γe χ κ U) = fluidFluxX γe (fluidElectronBlock U) := by simp [plasmaFluxX_def]
@[simp, grind =] lemma maxwellBlock_plasmaFluxX : maxwellBlock
    (plasmaFluxX γi γe χ κ U) = maxwellFluxX χ κ (maxwellBlock U) := by simp [plasmaFluxX_def]
@[simp, grind =] lemma plasmaFluxY_apply (k : Fin 18) :
    plasmaFluxY γi γe χ κ U k = fin18OfBlocks (fluidFluxY γi (fluidIonBlock U))
      (fluidFluxY γe (fluidElectronBlock U)) (maxwellFluxY χ κ (maxwellBlock U)) k := rfl
@[simp, grind =] lemma fluidIonBlock_plasmaFluxY : fluidIonBlock
    (plasmaFluxY γi γe χ κ U) = fluidFluxY γi (fluidIonBlock U) := by simp [plasmaFluxY_def]
@[simp, grind =] lemma fluidElectronBlock_plasmaFluxY : fluidElectronBlock
    (plasmaFluxY γi γe χ κ U) = fluidFluxY γe (fluidElectronBlock U) := by simp [plasmaFluxY_def]
@[simp, grind =] lemma maxwellBlock_plasmaFluxY : maxwellBlock
    (plasmaFluxY γi γe χ κ U) = maxwellFluxY χ κ (maxwellBlock U) := by simp [plasmaFluxY_def]
end

end PhysicalFluxes

/-! ### Electromagnetic coupling source terms -/
section SourceTerms

/-- Total charge density `\rho_c = r_i \rho_i \Gamma_i + r_e \rho_e \Gamma_e`. -/
noncomputable def chargeDensity (ri re : ℝ) (Wi We : Fin 5 → ℝ) : ℝ :=
  ri * Wi 0 * lorentzFactor Wi + re * We 0 * lorentzFactor We
lemma chargeDensity_def : chargeDensity =
    fun ri re Wi We ↦ ri * Wi 0 * lorentzFactor Wi + re * We 0 * lorentzFactor We := rfl
@[simp, grind =] lemma chargeDensity_apply (ri re : ℝ) (Wi We : Fin 5 → ℝ) : chargeDensity ri re
    Wi We = ri * Wi 0 * lorentzFactor Wi + re * We 0 * lorentzFactor We := rfl
/-- Total electric current density `\mathbf{j} = r_i \rho_i \Gamma_i \mathbf{v}_i +
r_e \rho_e \Gamma_e \mathbf{v}_e`. -/
noncomputable def currentDensity (ri re : ℝ) (Wi We : Fin 5 → ℝ) : Fin 3 → ℝ :=
  ![ri * Wi 0 * lorentzFactor Wi * Wi 1 + re * We 0 * lorentzFactor We * We 1,
    ri * Wi 0 * lorentzFactor Wi * Wi 2 + re * We 0 * lorentzFactor We * We 2,
    ri * Wi 0 * lorentzFactor Wi * Wi 3 + re * We 0 * lorentzFactor We * We 3]
lemma currentDensity_def : currentDensity = fun ri re Wi We ↦
    ![ri * Wi 0 * lorentzFactor Wi * Wi 1 + re * We 0 * lorentzFactor We * We 1,
      ri * Wi 0 * lorentzFactor Wi * Wi 2 + re * We 0 * lorentzFactor We * We 2,
      ri * Wi 0 * lorentzFactor Wi * Wi 3 + re * We 0 * lorentzFactor We * We 3] := rfl
section
variable (ri re : ℝ) (Wi We : Fin 5 → ℝ)
@[simp, grind =] lemma currentDensity_zero : currentDensity ri re Wi We 0 =
    ri * Wi 0 * lorentzFactor Wi * Wi 1 + re * We 0 * lorentzFactor We * We 1 := rfl
@[simp, grind =] lemma currentDensity_one : currentDensity ri re Wi We 1 =
    ri * Wi 0 * lorentzFactor Wi * Wi 2 + re * We 0 * lorentzFactor We * We 2 := rfl
@[simp, grind =] lemma currentDensity_two : currentDensity ri re Wi We 2 =
    ri * Wi 0 * lorentzFactor Wi * Wi 3 + re * We 0 * lorentzFactor We * We 3 := rfl
end
/-- Fluid Lorentz-force source vector `\mathcal{S}_\alpha` in primitive variables `(W, U_m)`. -/
noncomputable def fluidSourcePrim (r : ℝ) (W : Fin 5 → ℝ) (Um : Fin 8 → ℝ) : Fin 5 → ℝ :=
  let D := W 0 * lorentzFactor W
  ![0, r * D * (Um 3 + W 2 * Um 2 - W 3 * Um 1), r * D * (Um 4 + W 3 * Um 0 - W 1 * Um 2),
    r * D * (Um 5 + W 1 * Um 1 - W 2 * Um 0), r * D * (W 1 * Um 3 + W 2 * Um 4 + W 3 * Um 5)]
lemma fluidSourcePrim_def : fluidSourcePrim = fun r W Um ↦ let D := W 0 * lorentzFactor W
    ![0, r * D * (Um 3 + W 2 * Um 2 - W 3 * Um 1), r * D * (Um 4 + W 3 * Um 0 - W 1 * Um 2),
      r * D * (Um 5 + W 1 * Um 1 - W 2 * Um 0),
      r * D * (W 1 * Um 3 + W 2 * Um 4 + W 3 * Um 5)] := rfl
section
variable (r : ℝ) (W : Fin 5 → ℝ) (Um : Fin 8 → ℝ)
@[simp, grind =] lemma fluidSourcePrim_zero : fluidSourcePrim r W Um 0 = 0 := rfl
@[simp, grind =] lemma fluidSourcePrim_one : fluidSourcePrim r W Um 1 =
    r * (W 0 * lorentzFactor W) * (Um 3 + W 2 * Um 2 - W 3 * Um 1) := rfl
@[simp, grind =] lemma fluidSourcePrim_two : fluidSourcePrim r W Um 2 =
    r * (W 0 * lorentzFactor W) * (Um 4 + W 3 * Um 0 - W 1 * Um 2) := rfl
@[simp, grind =] lemma fluidSourcePrim_three : fluidSourcePrim r W Um 3 =
    r * (W 0 * lorentzFactor W) * (Um 5 + W 1 * Um 1 - W 2 * Um 0) := rfl
@[simp, grind =] lemma fluidSourcePrim_four : fluidSourcePrim r W Um 4 =
    r * (W 0 * lorentzFactor W) * (W 1 * Um 3 + W 2 * Um 4 + W 3 * Um 5) := rfl
end
/-- Maxwell source vector `\mathcal{S}_m = (0, 0, 0, -j_x, -j_y, -j_z, \chi\rho_c, 0)`
in primitive fluid variables `(W_i, W_e)`. -/
noncomputable def maxwellSourcePrim (ri re χ : ℝ) (Wi We : Fin 5 → ℝ) : Fin 8 → ℝ :=
  let j := currentDensity ri re Wi We
  ![0, 0, 0, -j 0, -j 1, -j 2, χ * chargeDensity ri re Wi We, 0]
lemma maxwellSourcePrim_def : maxwellSourcePrim = fun ri re χ Wi We ↦
    let j := currentDensity ri re Wi We
    ![0, 0, 0, -j 0, -j 1, -j 2, χ * chargeDensity ri re Wi We, 0] := rfl
section
variable (ri re χ : ℝ) (Wi We : Fin 5 → ℝ)
@[simp, grind =] lemma maxwellSourcePrim_zero : maxwellSourcePrim ri re χ Wi We 0 = 0 := rfl
@[simp, grind =] lemma maxwellSourcePrim_one : maxwellSourcePrim ri re χ Wi We 1 = 0 := rfl
@[simp, grind =] lemma maxwellSourcePrim_two : maxwellSourcePrim ri re χ Wi We 2 = 0 := rfl
@[simp, grind =] lemma maxwellSourcePrim_three :
    maxwellSourcePrim ri re χ Wi We 3 = -currentDensity ri re Wi We 0 := rfl
@[simp, grind =] lemma maxwellSourcePrim_four :
    maxwellSourcePrim ri re χ Wi We 4 = -currentDensity ri re Wi We 1 := rfl
@[simp, grind =] lemma maxwellSourcePrim_five :
    maxwellSourcePrim ri re χ Wi We 5 = -currentDensity ri re Wi We 2 := rfl
@[simp, grind =] lemma maxwellSourcePrim_six :
    maxwellSourcePrim ri re χ Wi We 6 = χ * chargeDensity ri re Wi We := rfl
@[simp, grind =] lemma maxwellSourcePrim_seven : maxwellSourcePrim ri re χ Wi We 7 = 0 := rfl
end
/-- Fluid source vector `\mathcal{S}_\alpha(\mathbf{U}_\alpha, \mathbf{U}_m)` on
conservative states. -/
noncomputable def fluidSource (γ r : ℝ) (U : Fin 5 → ℝ) (Um : Fin 8 → ℝ) : Fin 5 → ℝ :=
  fluidSourcePrim r (fluidPrimOfCons γ U) Um
lemma fluidSource_def :
    fluidSource = fun γ r U Um ↦ fluidSourcePrim r (fluidPrimOfCons γ U) Um := rfl
@[simp, grind =] lemma fluidSource_apply (γ r : ℝ) (U : Fin 5 → ℝ) (Um : Fin 8 → ℝ) (k : Fin 5) :
    fluidSource γ r U Um k = fluidSourcePrim r (fluidPrimOfCons γ U) Um k := rfl
lemma fluidSource_fluidConsOfPrim {γ : ℝ} (r : ℝ) {W : Fin 5 → ℝ} (Um : Fin 8 → ℝ)
    (hγ : γ ∈ Set.Ioc 1 2) (hW : AdmissibleFluidPrim W) :
    fluidSource γ r (fluidConsOfPrim γ W) Um = fluidSourcePrim r W Um := by
  simp only [fluidSource_def, fluidPrimOfCons_fluidConsOfPrim hγ hW]
/-- Maxwell source vector `\mathcal{S}_m(\mathbf{U}_i, \mathbf{U}_e)` on conservative states. -/
noncomputable def maxwellSource (γi γe ri re χ : ℝ) (Ui Ue : Fin 5 → ℝ) : Fin 8 → ℝ :=
  maxwellSourcePrim ri re χ (fluidPrimOfCons γi Ui) (fluidPrimOfCons γe Ue)
lemma maxwellSource_def : maxwellSource = fun γi γe ri re χ Ui Ue ↦
    maxwellSourcePrim ri re χ (fluidPrimOfCons γi Ui) (fluidPrimOfCons γe Ue) := rfl
@[simp, grind =] lemma maxwellSource_apply (γi γe ri re χ : ℝ) (Ui Ue : Fin 5 → ℝ) (k : Fin 8) :
    maxwellSource γi γe ri re χ Ui Ue k =
      maxwellSourcePrim ri re χ (fluidPrimOfCons γi Ui) (fluidPrimOfCons γe Ue) k := rfl
lemma maxwellSource_fluidConsOfPrim {γi γe : ℝ} (ri re χ : ℝ) {Wi We : Fin 5 → ℝ}
    (hγi : γi ∈ Set.Ioc 1 2) (hγe : γe ∈ Set.Ioc 1 2)
    (hWi : AdmissibleFluidPrim Wi) (hWe : AdmissibleFluidPrim We) :
    maxwellSource γi γe ri re χ (fluidConsOfPrim γi Wi) (fluidConsOfPrim γe We) =
      maxwellSourcePrim ri re χ Wi We := by
  simp only [maxwellSource_def, fluidPrimOfCons_fluidConsOfPrim hγi hWi,
    fluidPrimOfCons_fluidConsOfPrim hγe hWe]
/-- Complete 18-component source vector `\mathcal{S}(\mathbf{U})`. -/
noncomputable def plasmaSource (γi γe ri re χ : ℝ) (U : Fin 18 → ℝ) : Fin 18 → ℝ :=
  fin18OfBlocks (fluidSource γi ri (fluidIonBlock U) (maxwellBlock U))
    (fluidSource γe re (fluidElectronBlock U) (maxwellBlock U))
    (maxwellSource γi γe ri re χ (fluidIonBlock U) (fluidElectronBlock U))
lemma plasmaSource_def : plasmaSource = fun γi γe ri re χ U ↦ fin18OfBlocks
    (fluidSource γi ri (fluidIonBlock U) (maxwellBlock U))
    (fluidSource γe re (fluidElectronBlock U) (maxwellBlock U))
    (maxwellSource γi γe ri re χ (fluidIonBlock U) (fluidElectronBlock U)) := rfl
section
variable (γi γe ri re χ : ℝ) (U : Fin 18 → ℝ)
@[simp, grind =] lemma plasmaSource_apply (k : Fin 18) :
    plasmaSource γi γe ri re χ U k = fin18OfBlocks
      (fluidSource γi ri (fluidIonBlock U) (maxwellBlock U))
      (fluidSource γe re (fluidElectronBlock U) (maxwellBlock U))
      (maxwellSource γi γe ri re χ (fluidIonBlock U) (fluidElectronBlock U)) k := rfl
@[simp, grind =] lemma fluidIonBlock_plasmaSource : fluidIonBlock (plasmaSource γi γe ri re χ U) =
    fluidSource γi ri (fluidIonBlock U) (maxwellBlock U) := by simp [plasmaSource_def]
@[simp, grind =] lemma fluidElectronBlock_plasmaSource : fluidElectronBlock
    (plasmaSource γi γe ri re χ U) = fluidSource γe re (fluidElectronBlock U) (maxwellBlock U) := by
  simp [plasmaSource_def]
@[simp, grind =] lemma maxwellBlock_plasmaSource : maxwellBlock (plasmaSource γi γe ri re χ U) =
    maxwellSource γi γe ri re χ (fluidIonBlock U) (fluidElectronBlock U) := by
  simp [plasmaSource_def]
end
end SourceTerms

/-! ### Non-vacuity witnesses -/
section NonVacuity
/-- Concrete non-degenerate relativistic fluid primitive witness `(1, 3/5, 0, 0, 1)`. -/
noncomputable def sampleFluidPrim : Fin 5 → ℝ := ![1, 3 / 5, 0, 0, 1]
lemma sampleFluidPrim_def : sampleFluidPrim = ![1, 3 / 5, 0, 0, 1] := rfl
@[simp, grind =] lemma sampleFluidPrim_zero : sampleFluidPrim 0 = 1 := rfl
@[simp, grind =] lemma sampleFluidPrim_one : sampleFluidPrim 1 = 3 / 5 := rfl
@[simp, grind =] lemma sampleFluidPrim_two : sampleFluidPrim 2 = 0 := rfl
@[simp, grind =] lemma sampleFluidPrim_three : sampleFluidPrim 3 = 0 := rfl
@[simp, grind =] lemma sampleFluidPrim_four : sampleFluidPrim 4 = 1 := rfl
/-- The concrete witness `sampleFluidPrim` satisfies `AdmissibleFluidPrim`. -/
theorem admissibleFluidPrim_sampleFluidPrim : AdmissibleFluidPrim sampleFluidPrim := by
  rw [admissibleFluidPrim_iff, fluidVelSq_apply]; norm_num
/-- Exact Lorentz factor `\Gamma = 5/4` at `sampleFluidPrim`. -/
theorem lorentzFactor_sampleFluidPrim : lorentzFactor sampleFluidPrim = 5 / 4 := by
  rw [lorentzFactor_apply, fluidVelSq_apply, sampleFluidPrim_one, sampleFluidPrim_two,
    sampleFluidPrim_three, show (1 : ℝ) - ((3 / 5 : ℝ) ^ 2 + 0 ^ 2 + 0 ^ 2) = (4 / 5 : ℝ) ^ 2
      from by norm_num, Real.sqrt_sq (by norm_num)]; norm_num
/-- Exact specific enthalpy `h = 5` at `\gamma = 4/3` and `sampleFluidPrim`. -/
theorem fluidEnthalpy_sampleFluidPrim : fluidEnthalpy (4 / 3) sampleFluidPrim = 5 := by
  rw [fluidEnthalpy_apply, fluidAdiabaticRatio_apply]; norm_num
/-- Exact squared sound speed `c^2 = 4/15 < 1` at `\gamma = 4/3` and `sampleFluidPrim`. -/
theorem fluidSoundSpeedSq_sampleFluidPrim : fluidSoundSpeedSq (4 / 3) sampleFluidPrim = 4 / 15 := by
  rw [fluidSoundSpeedSq_apply, fluidPolytropicIndex_apply, fluidAdiabaticRatio_apply,
    fluidEnthalpy_apply, fluidAdiabaticRatio_apply]; norm_num
/-- Concrete non-degenerate 18-component conservative witness in `\Omega` for
`\gamma_i = \gamma_e = 4/3` with nontrivial Maxwell fields. -/
noncomputable def samplePlasmaCons : Fin 18 → ℝ :=
  fin18OfBlocks (fluidConsOfPrim (4 / 3) sampleFluidPrim)
    (fluidConsOfPrim (4 / 3) sampleFluidPrim) ![1, 0, 0, 0, 1 / 2, 0, 0, 0]
lemma samplePlasmaCons_def : samplePlasmaCons = fin18OfBlocks
    (fluidConsOfPrim (4 / 3) sampleFluidPrim)
    (fluidConsOfPrim (4 / 3) sampleFluidPrim) ![1, 0, 0, 0, 1 / 2, 0, 0, 0] := rfl
@[simp, grind =] lemma samplePlasmaCons_apply (k : Fin 18) : samplePlasmaCons k =
    fin18OfBlocks (fluidConsOfPrim (4 / 3) sampleFluidPrim)
      (fluidConsOfPrim (4 / 3) sampleFluidPrim) ![1, 0, 0, 0, 1 / 2, 0, 0, 0] k := rfl
/-- The concrete 18-component witness belongs to the admissible plasma domain `\Omega`. -/
theorem samplePlasmaCons_mem_admissiblePlasmaConsSet :
    samplePlasmaCons ∈ admissiblePlasmaConsSet (4 / 3) (4 / 3) := by
  rw [samplePlasmaCons_def, mem_admissiblePlasmaConsSet, fluidIonBlock_fin18OfBlocks,
    fluidElectronBlock_fin18OfBlocks, mem_admissibleFluidConsSet]
  exact ⟨⟨sampleFluidPrim, admissibleFluidPrim_sampleFluidPrim, rfl⟩,
    ⟨sampleFluidPrim, admissibleFluidPrim_sampleFluidPrim, rfl⟩⟩
end NonVacuity

/-! ### Smoothness, Jacobian, and Inverse Function Theorem -/
section CalculusAndDiffeomorphism

open scoped ContDiff Topology

/-- Identity `W 0 * fluidEnthalpy γ W = W 0 + fluidAdiabaticRatio γ * W 4` for `W 0 ≠ 0`. -/
lemma rho_mul_fluidEnthalpy {γ : ℝ} {W : Fin 5 → ℝ} (hρ : W 0 ≠ 0) :
    W 0 * fluidEnthalpy γ W = W 0 + fluidAdiabaticRatio γ * W 4 := by
  rw [fluidEnthalpy_apply]; field_simp

/-- The primitive fluid domain `admissibleFluidPrimSet` is open in `Fin 5 → ℝ`. -/
theorem isOpen_admissibleFluidPrimSet : IsOpen admissibleFluidPrimSet := by
  have h1 : IsOpen {W : Fin 5 → ℝ | 0 < W 0} :=
    isOpen_lt continuous_const (continuous_apply 0)
  have h2 : IsOpen {W : Fin 5 → ℝ | fluidVelSq W < 1} := by
    simp_rw [fluidVelSq_def]
    exact isOpen_lt (by fun_prop) continuous_const
  have h3 : IsOpen {W : Fin 5 → ℝ | 0 < W 4} :=
    isOpen_lt continuous_const (continuous_apply 4)
  convert (h1.inter h2).inter h3 using 1
  ext W; simp [admissibleFluidPrimSet_def, admissibleFluidPrim_def, and_assoc]

/-- Strict Fréchet derivative of `lorentzFactor` at any admissible primitive state `W`:
`D Γ(W)(dW) = Γ(W)^3 * (v_x dv_x + v_y dv_y + v_z dv_z)`. -/
theorem hasStrictFDerivAt_lorentzFactor {W : Fin 5 → ℝ} (hW : AdmissibleFluidPrim W) :
    HasStrictFDerivAt lorentzFactor (lorentzFactor W ^ 3 •
      (W 1 • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 ↦ ℝ) 1 +
        W 2 • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 ↦ ℝ) 2 +
        W 3 • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 ↦ ℝ) 3)) W := by
  let p : (Fin 5 → ℝ) → ℝ := fun x ↦ 1 - (x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2)
  let pj (i : Fin 5) := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 ↦ ℝ) i
  let Ldot : (Fin 5 → ℝ) →L[ℝ] ℝ := W 1 • pj 1 + W 2 • pj 2 + W 3 • pj 3
  have hp_pos : 0 < p W := by simpa only [p, fluidVelSq_apply] using hW.one_sub_velSq_pos
  have hp_deriv : HasStrictFDerivAt p ((-2 : ℝ) • Ldot) W := by
    have hsq (i : Fin 5) :
        HasStrictFDerivAt (fun x : Fin 5 → ℝ ↦ x i ^ 2) ((2 * W i) • pj i) W := by
      simp_rw [sq]
      refine ((pj i).hasStrictFDerivAt.mul (pj i).hasStrictFDerivAt).congr_fderiv ?_
      ext dW; simp only [add_apply, smul_apply, smul_eq_mul, pj, ContinuousLinearMap.proj_apply]
      ring
    have hsum := (hasStrictFDerivAt_const (1 : ℝ) W).sub (((hsq 1).add (hsq 2)).add (hsq 3))
    convert hsum using 1
    ext dW
    simp only [smul_apply, add_apply, zero_apply, sub_apply, Ldot, pj,
      ContinuousLinearMap.proj_apply, smul_eq_mul]
    ring
  have hsqrt := hp_deriv.sqrt hp_pos.ne'
  have hsq_pos : 0 < Real.sqrt (p W) := Real.sqrt_pos.mpr hp_pos
  have hinv := (hasStrictDerivAt_inv hsq_pos.ne').comp_hasStrictFDerivAt W hsqrt
  have heq : Inv.inv ∘ (fun x ↦ Real.sqrt (p x)) = lorentzFactor := rfl
  rw [heq] at hinv
  convert hinv using 1
  ext dW
  simp only [smul_apply, add_apply, smul_eq_mul, lorentzFactor_apply, p, Ldot, pj,
    ContinuousLinearMap.proj_apply, fluidVelSq_apply]
  have hsq_ne : Real.sqrt (1 - (W 1 ^ 2 + W 2 ^ 2 + W 3 ^ 2)) ≠ 0 := hsq_pos.ne'
  field_simp [hsq_ne]

/-- Smoothness (`ContDiff ℝ ⊤`) of `lorentzFactor` on `admissibleFluidPrimSet`. -/
theorem contDiffOn_lorentzFactor :
    ContDiffOn ℝ ⊤ lorentzFactor admissibleFluidPrimSet := by
  intro W hW
  rw [mem_admissibleFluidPrimSet] at hW
  have hp_ne : 1 - fluidVelSq W ≠ 0 := hW.one_sub_velSq_pos.ne'
  have hsq_ne : Real.sqrt (1 - fluidVelSq W) ≠ 0 := (Real.sqrt_pos.mpr hW.one_sub_velSq_pos).ne'
  have hp_cd : ContDiffAt ℝ ⊤ (fun x : Fin 5 → ℝ ↦ 1 - (x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2)) W := by
    fun_prop
  exact ((Real.contDiffAt_sqrt hp_ne).comp W hp_cd).inv hsq_ne |>.contDiffWithinAt

/-- Continuous linear map `(∂U / ∂W)(W)` linearizing `fluidConsOfPrim γ` at `W`. -/
noncomputable def fluidPrimToConsCLM (γ : ℝ) (W : Fin 5 → ℝ) : (Fin 5 → ℝ) →L[ℝ] (Fin 5 → ℝ) :=
  let Γ := lorentzFactor W
  let q := (W 0 + fluidAdiabaticRatio γ * W 4) * Γ ^ 2
  let k := fluidAdiabaticRatio γ
  LinearMap.toContinuousLinearMap
    { toFun := fun dW ↦
        let vdv := W 1 * dW 1 + W 2 * dW 2 + W 3 * dW 3
        let dq := (dW 0 + k * dW 4) * Γ ^ 2 +
          2 * (W 0 + k * W 4) * Γ ^ 4 * vdv
        ![dW 0 * Γ + W 0 * Γ ^ 3 * vdv, dq * W 1 + q * dW 1,
          dq * W 2 + q * dW 2, dq * W 3 + q * dW 3, dq - dW 4]
      map_add' := fun a b ↦ by
        ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c a ↦ by
        ext i; fin_cases i <;> simp <;> ring }

lemma fluidPrimToConsCLM_def : fluidPrimToConsCLM = fun γ W ↦
    let Γ := lorentzFactor W
    let q := (W 0 + fluidAdiabaticRatio γ * W 4) * Γ ^ 2
    let k := fluidAdiabaticRatio γ
    LinearMap.toContinuousLinearMap
      { toFun := fun dW ↦
          let vdv := W 1 * dW 1 + W 2 * dW 2 + W 3 * dW 3
          let dq := (dW 0 + k * dW 4) * Γ ^ 2 +
            2 * (W 0 + k * W 4) * Γ ^ 4 * vdv
          ![dW 0 * Γ + W 0 * Γ ^ 3 * vdv, dq * W 1 + q * dW 1,
            dq * W 2 + q * dW 2, dq * W 3 + q * dW 3, dq - dW 4]
        map_add' := fun a b ↦ by ext i; fin_cases i <;> simp <;> ring
        map_smul' := fun c a ↦ by ext i; fin_cases i <;> simp <;> ring } := rfl

section
variable (γ : ℝ) (W dW : Fin 5 → ℝ)
@[simp, grind =] lemma fluidPrimToConsCLM_zero : fluidPrimToConsCLM γ W dW 0 =
    dW 0 * lorentzFactor W +
      W 0 * lorentzFactor W ^ 3 * (W 1 * dW 1 + W 2 * dW 2 + W 3 * dW 3) := rfl
@[simp, grind =] lemma fluidPrimToConsCLM_one : fluidPrimToConsCLM γ W dW 1 =
    ((dW 0 + fluidAdiabaticRatio γ * dW 4) * lorentzFactor W ^ 2 +
      2 * (W 0 + fluidAdiabaticRatio γ * W 4) * lorentzFactor W ^ 4 *
        (W 1 * dW 1 + W 2 * dW 2 + W 3 * dW 3)) * W 1 +
      (W 0 + fluidAdiabaticRatio γ * W 4) * lorentzFactor W ^ 2 * dW 1 := rfl
@[simp, grind =] lemma fluidPrimToConsCLM_two : fluidPrimToConsCLM γ W dW 2 =
    ((dW 0 + fluidAdiabaticRatio γ * dW 4) * lorentzFactor W ^ 2 +
      2 * (W 0 + fluidAdiabaticRatio γ * W 4) * lorentzFactor W ^ 4 *
        (W 1 * dW 1 + W 2 * dW 2 + W 3 * dW 3)) * W 2 +
      (W 0 + fluidAdiabaticRatio γ * W 4) * lorentzFactor W ^ 2 * dW 2 := rfl
@[simp, grind =] lemma fluidPrimToConsCLM_three : fluidPrimToConsCLM γ W dW 3 =
    ((dW 0 + fluidAdiabaticRatio γ * dW 4) * lorentzFactor W ^ 2 +
      2 * (W 0 + fluidAdiabaticRatio γ * W 4) * lorentzFactor W ^ 4 *
        (W 1 * dW 1 + W 2 * dW 2 + W 3 * dW 3)) * W 3 +
      (W 0 + fluidAdiabaticRatio γ * W 4) * lorentzFactor W ^ 2 * dW 3 := rfl
@[simp, grind =] lemma fluidPrimToConsCLM_four : fluidPrimToConsCLM γ W dW 4 =
    ((dW 0 + fluidAdiabaticRatio γ * dW 4) * lorentzFactor W ^ 2 +
      2 * (W 0 + fluidAdiabaticRatio γ * W 4) * lorentzFactor W ^ 4 *
        (W 1 * dW 1 + W 2 * dW 2 + W 3 * dW 3)) - dW 4 := rfl
end

private lemma eventuallyEq_fluidConsOfPrim (γ : ℝ) {W : Fin 5 → ℝ} (hW : AdmissibleFluidPrim W) :
    (fun x : Fin 5 → ℝ ↦ ![x 0 * lorentzFactor x,
      (x 0 + fluidAdiabaticRatio γ * x 4) * lorentzFactor x ^ 2 * x 1,
      (x 0 + fluidAdiabaticRatio γ * x 4) * lorentzFactor x ^ 2 * x 2,
      (x 0 + fluidAdiabaticRatio γ * x 4) * lorentzFactor x ^ 2 * x 3,
      (x 0 + fluidAdiabaticRatio γ * x 4) * lorentzFactor x ^ 2 - x 4]) =ᶠ[𝓝 W]
      fluidConsOfPrim γ := by
  filter_upwards [isOpen_admissibleFluidPrimSet.mem_nhds hW] with x hx
  have hρx : x 0 ≠ 0 := (mem_admissibleFluidPrimSet x |>.mp hx).rho_pos.ne'
  ext i
  fin_cases i <;> dsimp [fluidConsOfPrim_def, fluidEnthalpy_def] <;> field_simp

/-- Strict Fréchet derivative of `fluidConsOfPrim γ` at any admissible primitive state `W`. -/
theorem hasStrictFDerivAt_fluidConsOfPrim (γ : ℝ) {W : Fin 5 → ℝ} (hW : AdmissibleFluidPrim W) :
    HasStrictFDerivAt (fluidConsOfPrim γ) (fluidPrimToConsCLM γ W) W := by
  let p (i : Fin 5) := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 ↦ ℝ) i
  have hp (i : Fin 5) : HasStrictFDerivAt (fun x : Fin 5 → ℝ ↦ x i) (p i) W :=
    (p i).hasStrictFDerivAt
  have hΓ := hasStrictFDerivAt_lorentzFactor hW
  have hΓ2 := hΓ.pow 2
  have hρh : HasStrictFDerivAt (fun x : Fin 5 → ℝ ↦ x 0 + fluidAdiabaticRatio γ * x 4)
      (p 0 + fluidAdiabaticRatio γ • p 4) W :=
    (hp 0).add ((hp 4).const_smul (fluidAdiabaticRatio γ))
  have hq := hρh.mul hΓ2
  have h0 := (hp 0).mul hΓ
  have h1 := hq.mul (hp 1)
  have h2 := hq.mul (hp 2)
  have h3 := hq.mul (hp 3)
  have h4 := hq.sub (hp 4)
  have hvec : HasStrictFDerivAt (fun x : Fin 5 → ℝ ↦ ![x 0 * lorentzFactor x,
      (x 0 + fluidAdiabaticRatio γ * x 4) * lorentzFactor x ^ 2 * x 1,
      (x 0 + fluidAdiabaticRatio γ * x 4) * lorentzFactor x ^ 2 * x 2,
      (x 0 + fluidAdiabaticRatio γ * x 4) * lorentzFactor x ^ 2 * x 3,
      (x 0 + fluidAdiabaticRatio γ * x 4) * lorentzFactor x ^ 2 - x 4])
      (fluidPrimToConsCLM γ W) W := by
    refine hasStrictFDerivAt_pi'.mpr fun i ↦ ?_
    fin_cases i
    · refine h0.congr_fderiv (by
        ext dW; dsimp only [p]
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, add_apply,
          smul_apply, smul_eq_mul]
        refine Eq.trans ?_ (fluidPrimToConsCLM_zero γ W dW).symm; ring)
    · refine h1.congr_fderiv (by
        ext dW; dsimp only [p]
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, Pi.mul_apply,
          add_apply, smul_apply, nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul]
        refine Eq.trans ?_ (fluidPrimToConsCLM_one γ W dW).symm; ring)
    · refine h2.congr_fderiv (by
        ext dW; dsimp only [p]
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, Pi.mul_apply,
          add_apply, smul_apply, nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul]
        refine Eq.trans ?_ (fluidPrimToConsCLM_two γ W dW).symm; ring)
    · refine h3.congr_fderiv (by
        ext dW; dsimp only [p]
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, Pi.mul_apply,
          add_apply, smul_apply, nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul]
        refine Eq.trans ?_ (fluidPrimToConsCLM_three γ W dW).symm; ring)
    · refine h4.congr_fderiv (by
        ext dW; dsimp only [p]
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, add_apply,
          sub_apply, smul_apply, nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul]
        refine Eq.trans ?_ (fluidPrimToConsCLM_four γ W dW).symm; ring)
  exact hvec.congr_of_eventuallyEq (eventuallyEq_fluidConsOfPrim γ hW)

/-- Smoothness (`ContDiffOn ℝ ⊤`) of `fluidConsOfPrim γ` on `admissibleFluidPrimSet`. -/
theorem contDiffOn_fluidConsOfPrim (γ : ℝ) :
    ContDiffOn ℝ ⊤ (fluidConsOfPrim γ) admissibleFluidPrimSet := by
  intro W hW
  have hΓ := (contDiffOn_lorentzFactor W hW).contDiffAt
    (isOpen_admissibleFluidPrimSet.mem_nhds hW)
  have hp (i : Fin 5) : ContDiffAt ℝ ⊤ (fun x : Fin 5 → ℝ ↦ x i) W := by fun_prop
  have hρh : ContDiffAt ℝ ⊤ (fun x : Fin 5 → ℝ ↦ x 0 + fluidAdiabaticRatio γ * x 4) W := by
    fun_prop
  have hvec : ContDiffAt ℝ ⊤ (fun x : Fin 5 → ℝ ↦ ![x 0 * lorentzFactor x,
      (x 0 + fluidAdiabaticRatio γ * x 4) * lorentzFactor x ^ 2 * x 1,
      (x 0 + fluidAdiabaticRatio γ * x 4) * lorentzFactor x ^ 2 * x 2,
      (x 0 + fluidAdiabaticRatio γ * x 4) * lorentzFactor x ^ 2 * x 3,
      (x 0 + fluidAdiabaticRatio γ * x 4) * lorentzFactor x ^ 2 - x 4]) W := by
    refine contDiffAt_pi.mpr fun i ↦ ?_
    fin_cases i
    · exact (hp 0).mul hΓ
    · exact (hρh.mul (hΓ.pow 2)).mul (hp 1)
    · exact (hρh.mul (hΓ.pow 2)).mul (hp 2)
    · exact (hρh.mul (hΓ.pow 2)).mul (hp 3)
    · exact (hρh.mul (hΓ.pow 2)).sub (hp 4)
  exact (hvec.congr_of_eventuallyEq
    (eventuallyEq_fluidConsOfPrim γ hW).symm).contDiffWithinAt

/-- Non-singularity of the Jacobian `fluidPrimToConsCLM γ W` for `\gamma \in (1, 2]` and
`W \in \Omega`. -/
theorem ker_fluidPrimToConsCLM_eq_bot {γ : ℝ} (hγ : γ ∈ Set.Ioc 1 2) {W : Fin 5 → ℝ}
    (hW : AdmissibleFluidPrim W) :
    LinearMap.ker (fluidPrimToConsCLM γ W : (Fin 5 → ℝ) →ₗ[ℝ] (Fin 5 → ℝ)) = ⊥ := by
  rw [LinearMap.ker_eq_bot']
  intro dW hdW
  set Γ := lorentzFactor W
  set k := fluidAdiabaticRatio γ
  set q := (W 0 + k * W 4) * Γ ^ 2
  set vdv := W 1 * dW 1 + W 2 * dW 2 + W 3 * dW 3
  set dq := (dW 0 + k * dW 4) * Γ ^ 2 + 2 * (W 0 + k * W 4) * Γ ^ 4 * vdv
  have hΓ_pos := lorentzFactor_pos hW
  have hk_ge : 2 ≤ k := two_le_fluidAdiabaticRatio hγ
  have hρk : 0 < W 0 + k * W 4 := by nlinarith [hW.rho_pos, hW.p_pos]
  have hq_pos : 0 < q := mul_pos hρk (sq_pos_of_pos hΓ_pos)
  have h0 : dW 0 * Γ + W 0 * Γ ^ 3 * vdv = 0 := by
    simpa only [ContinuousLinearMap.coe_coe, Pi.zero_apply, fluidPrimToConsCLM_zero] using
      congrFun hdW 0
  have h1 : dq * W 1 + q * dW 1 = 0 := by
    simpa only [ContinuousLinearMap.coe_coe, Pi.zero_apply, fluidPrimToConsCLM_one] using
      congrFun hdW 1
  have h2 : dq * W 2 + q * dW 2 = 0 := by
    simpa only [ContinuousLinearMap.coe_coe, Pi.zero_apply, fluidPrimToConsCLM_two] using
      congrFun hdW 2
  have h3 : dq * W 3 + q * dW 3 = 0 := by
    simpa only [ContinuousLinearMap.coe_coe, Pi.zero_apply, fluidPrimToConsCLM_three] using
      congrFun hdW 3
  have h4 : dq - dW 4 = 0 := by
    simpa only [ContinuousLinearMap.coe_coe, Pi.zero_apply, fluidPrimToConsCLM_four] using
      congrFun hdW 4
  have hd4 : dW 4 = dq := (sub_eq_zero.mp h4).symm
  have hqvdv : q * vdv = -fluidVelSq W * dq := by
    have hv1 : q * dW 1 = -(dq * W 1) := eq_neg_of_add_eq_zero_right h1
    have hv2 : q * dW 2 = -(dq * W 2) := eq_neg_of_add_eq_zero_right h2
    have hv3 : q * dW 3 = -(dq * W 3) := eq_neg_of_add_eq_zero_right h3
    calc q * vdv = W 1 * (q * dW 1) + W 2 * (q * dW 2) + W 3 * (q * dW 3) := by simp [vdv]; ring
      _ = -(W 1 ^ 2 + W 2 ^ 2 + W 3 ^ 2) * dq := by rw [hv1, hv2, hv3]; ring
      _ = -fluidVelSq W * dq := by rw [fluidVelSq_apply]
  have hvdv_eq : vdv = -(fluidVelSq W / q) * dq := by
    have := congrArg (· * q⁻¹) hqvdv
    field_simp [hq_pos.ne'] at this ⊢; linarith
  have hd0 : dW 0 = (W 0 * Γ ^ 2 * fluidVelSq W / q) * dq := by
    have hmul : Γ * (dW 0 + W 0 * Γ ^ 2 * vdv) = 0 := by linear_combination h0
    have := (mul_eq_zero.mp hmul).resolve_left hΓ_pos.ne'
    rw [hvdv_eq] at this; linear_combination this
  have hcoeff : (W 0 * Γ ^ 4 * fluidVelSq W / q + Γ ^ 2 * (k - 1 - fluidVelSq W)) * dq = 0 := by
    have hΓ2 : (1 - fluidVelSq W) * Γ ^ 2 = 1 := one_sub_velSq_mul_lorentzFactor_sq hW
    have hdq_def : dq = (dW 0 + k * dW 4) * Γ ^ 2 + 2 * (W 0 + k * W 4) * Γ ^ 4 * vdv := rfl
    rw [hd0, hd4, hvdv_eq] at hdq_def
    have hrew : (W 0 * Γ ^ 2 * fluidVelSq W / q * dq + k * dq) * Γ ^ 2 +
        2 * (W 0 + k * W 4) * Γ ^ 4 * (-(fluidVelSq W / q) * dq) - dq =
        (W 0 * Γ ^ 4 * fluidVelSq W / q + k * Γ ^ 2 - 2 * Γ ^ 2 * fluidVelSq W - 1) * dq := by
      have hsub : 2 * (W 0 + k * W 4) * Γ ^ 4 * (-(fluidVelSq W / q) * dq) =
          -2 * Γ ^ 2 * fluidVelSq W * dq := by
        dsimp only [q]; field_simp [hq_pos.ne', hρk.ne']
      rw [hsub]; ring
    have hsub_id : k * Γ ^ 2 - 2 * Γ ^ 2 * fluidVelSq W - 1 =
        Γ ^ 2 * (k - 1 - fluidVelSq W) := by linear_combination hΓ2
    have hcoeff_rew :
        (W 0 * Γ ^ 4 * fluidVelSq W / q + Γ ^ 2 * (k - 1 - fluidVelSq W)) * dq =
        (W 0 * Γ ^ 4 * fluidVelSq W / q + k * Γ ^ 2 - 2 * Γ ^ 2 * fluidVelSq W - 1) * dq := by
      rw [← hsub_id]; ring
    rw [hcoeff_rew, ← hrew, ← hdq_def, sub_self]
  have hpos_coeff :
      0 < W 0 * Γ ^ 4 * fluidVelSq W / q + Γ ^ 2 * (k - 1 - fluidVelSq W) := by
    have h1_pos : 0 ≤ W 0 * Γ ^ 4 * fluidVelSq W / q :=
      div_nonneg (mul_nonneg (mul_nonneg hW.rho_pos.le (by positivity)) (fluidVelSq_nonneg W))
        hq_pos.le
    have h2_pos : 0 < Γ ^ 2 * (k - 1 - fluidVelSq W) :=
      mul_pos (sq_pos_of_pos hΓ_pos) (by linarith [hW.velSq_lt_one])
    linarith
  have hdq0 : dq = 0 := (mul_eq_zero.mp hcoeff).resolve_left hpos_coeff.ne'
  have hdW4 : dW 4 = 0 := by rw [hd4, hdq0]
  have hdW0 : dW 0 = 0 := by rw [hd0, hdq0, mul_zero]
  have hdW1 : dW 1 = 0 := by
    rw [hdq0, zero_mul, zero_add] at h1; exact (mul_eq_zero.mp h1).resolve_left hq_pos.ne'
  have hdW2 : dW 2 = 0 := by
    rw [hdq0, zero_mul, zero_add] at h2; exact (mul_eq_zero.mp h2).resolve_left hq_pos.ne'
  have hdW3 : dW 3 = 0 := by
    rw [hdq0, zero_mul, zero_add] at h3; exact (mul_eq_zero.mp h3).resolve_left hq_pos.ne'
  ext i; fin_cases i <;> assumption

/-- Continuous linear equivalence `(Fin 5 → ℝ) ≃L[ℝ] (Fin 5 → ℝ)` given by the invertible
Jacobian `fluidPrimToConsCLM γ W` for `\gamma \in (1, 2]` and `W \in \Omega`. -/
noncomputable def fluidPrimToConsCLE (γ : ℝ) (hγ : γ ∈ Set.Ioc 1 2) (W : Fin 5 → ℝ)
    (hW : AdmissibleFluidPrim W) : (Fin 5 → ℝ) ≃L[ℝ] (Fin 5 → ℝ) :=
  let f : (Fin 5 → ℝ) →ₗ[ℝ] (Fin 5 → ℝ) := fluidPrimToConsCLM γ W
  have hinj : Function.Injective f := LinearMap.ker_eq_bot.mp (ker_fluidPrimToConsCLM_eq_bot hγ hW)
  (LinearEquiv.ofBijective f
    ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩).toContinuousLinearEquiv

@[simp] lemma fluidPrimToConsCLE_toContinuousLinearMap (γ : ℝ) (hγ : γ ∈ Set.Ioc 1 2)
    (W : Fin 5 → ℝ) (hW : AdmissibleFluidPrim W) :
    ((fluidPrimToConsCLE γ hγ W hW : (Fin 5 → ℝ) ≃L[ℝ] (Fin 5 → ℝ)) :
      (Fin 5 → ℝ) →L[ℝ] (Fin 5 → ℝ)) = fluidPrimToConsCLM γ W := by
  ext dW i; rfl

private lemma hasStrictFDerivAt_fluidConsOfPrim_equiv {γ : ℝ} (hγ : γ ∈ Set.Ioc 1 2)
    {W : Fin 5 → ℝ} (hW : AdmissibleFluidPrim W) :
    HasStrictFDerivAt (fluidConsOfPrim γ)
      ((fluidPrimToConsCLE γ hγ W hW : (Fin 5 → ℝ) ≃L[ℝ] (Fin 5 → ℝ)) :
        (Fin 5 → ℝ) →L[ℝ] (Fin 5 → ℝ)) W := by
  rw [fluidPrimToConsCLE_toContinuousLinearMap]
  exact hasStrictFDerivAt_fluidConsOfPrim γ hW

/-- The admissible fluid conservative domain `admissibleFluidConsSet γ` is open for
`\gamma \in (1, 2]`. -/
theorem isOpen_admissibleFluidConsSet {γ : ℝ} (hγ : γ ∈ Set.Ioc 1 2) :
    IsOpen (admissibleFluidConsSet γ) := by
  rw [isOpen_iff_mem_nhds]
  intro U hU
  rcases (mem_admissibleFluidConsSet γ U).mp hU with ⟨W, hW, rfl⟩
  have hf := hasStrictFDerivAt_fluidConsOfPrim_equiv hγ hW
  rw [← hf.map_nhds_eq_of_equiv, Filter.mem_map]
  refine Filter.mem_of_superset (isOpen_admissibleFluidPrimSet.mem_nhds hW) ?_
  intro x hx; exact ⟨x, hx, rfl⟩

/-- The admissible 18-component plasma conservative domain `admissiblePlasmaConsSet` is open. -/
theorem isOpen_admissiblePlasmaConsSet {γi γe : ℝ} (hγi : γi ∈ Set.Ioc 1 2)
    (hγe : γe ∈ Set.Ioc 1 2) : IsOpen (admissiblePlasmaConsSet γi γe) := by
  have hi : Continuous fluidIonBlock :=
    continuous_pi fun k ↦ continuous_apply (⟨k.1, by omega⟩ : Fin 18)
  have he : Continuous fluidElectronBlock :=
    continuous_pi fun k ↦ continuous_apply (⟨k.1 + 5, by omega⟩ : Fin 18)
  exact ((isOpen_admissibleFluidConsSet hγi).preimage hi).inter
    ((isOpen_admissibleFluidConsSet hγe).preimage he)

/-- Strict Fréchet derivative of `fluidPrimOfCons γ` at `U \in admissibleFluidConsSet γ`. -/
theorem hasStrictFDerivAt_fluidPrimOfCons {γ : ℝ} (hγ : γ ∈ Set.Ioc 1 2) {U : Fin 5 → ℝ}
    (hU : U ∈ admissibleFluidConsSet γ) :
    HasStrictFDerivAt (fluidPrimOfCons γ)
      ((fluidPrimToConsCLE γ hγ (fluidPrimOfCons γ U)
        (admissibleFluidPrim_fluidPrimOfCons hU)).symm : (Fin 5 → ℝ) →L[ℝ] (Fin 5 → ℝ)) U := by
  set W := fluidPrimOfCons γ U
  have hW : AdmissibleFluidPrim W := admissibleFluidPrim_fluidPrimOfCons hU
  have hUW : fluidConsOfPrim γ W = U := fluidConsOfPrim_fluidPrimOfCons hU
  have hf := hasStrictFDerivAt_fluidConsOfPrim_equiv hγ hW
  have hloc := hf.to_localInverse
  rw [hUW] at hloc
  have hev : (hf.localInverse (fluidConsOfPrim γ) (fluidPrimToConsCLE γ hγ W hW) W) =ᶠ[𝓝 U]
      fluidPrimOfCons γ := by
    have htend : Filter.Tendsto
        (hf.localInverse (fluidConsOfPrim γ) (fluidPrimToConsCLE γ hγ W hW) W) (𝓝 U) (𝓝 W) := by
      simpa only [hUW] using hf.localInverse_tendsto
    have hmem : ∀ᶠ y in 𝓝 U,
        hf.localInverse (fluidConsOfPrim γ) (fluidPrimToConsCLE γ hγ W hW) W y ∈
          admissibleFluidPrimSet := htend.eventually (isOpen_admissibleFluidPrimSet.mem_nhds hW)
    have hright : ∀ᶠ y in 𝓝 U, fluidConsOfPrim γ
        (hf.localInverse (fluidConsOfPrim γ) (fluidPrimToConsCLE γ hγ W hW) W y) = y := by
      simpa only [hUW] using hf.eventually_right_inverse
    filter_upwards [hmem, hright] with y hy_adm hy_eq
    calc hf.localInverse (fluidConsOfPrim γ) (fluidPrimToConsCLE γ hγ W hW) W y
        = fluidPrimOfCons γ (fluidConsOfPrim γ
            (hf.localInverse (fluidConsOfPrim γ) (fluidPrimToConsCLE γ hγ W hW) W y)) :=
          (fluidPrimOfCons_fluidConsOfPrim hγ hy_adm).symm
      _ = fluidPrimOfCons γ y := by rw [hy_eq]
  exact hloc.congr_of_eventuallyEq hev

/-- Smoothness (`ContDiffOn ℝ ⊤`) of `fluidPrimOfCons γ` on `admissibleFluidConsSet γ`. -/
theorem contDiffOn_fluidPrimOfCons {γ : ℝ} (hγ : γ ∈ Set.Ioc 1 2) :
    ContDiffOn ℝ ⊤ (fluidPrimOfCons γ) (admissibleFluidConsSet γ) := by
  intro U hU
  set W := fluidPrimOfCons γ U
  have hW : AdmissibleFluidPrim W := admissibleFluidPrim_fluidPrimOfCons hU
  have hUW : fluidConsOfPrim γ W = U := fluidConsOfPrim_fluidPrimOfCons hU
  have hf := hasStrictFDerivAt_fluidConsOfPrim_equiv hγ hW
  have hc : ContDiffAt ℝ ⊤ (fluidConsOfPrim γ) W :=
    (contDiffOn_fluidConsOfPrim γ W hW).contDiffAt (isOpen_admissibleFluidPrimSet.mem_nhds hW)
  let hs := hc.hasStrictFDerivAt hf.hasFDerivAt (by simp)
  set invFn := hs.localInverse (fluidConsOfPrim γ) (fluidPrimToConsCLE γ hγ W hW) W
  have hcinv : ContDiffAt ℝ ⊤ invFn U := hUW ▸ hc.to_localInverse hf.hasFDerivAt (by simp)
  have hev : invFn =ᶠ[𝓝 U] fluidPrimOfCons γ := by
    have htend : Filter.Tendsto invFn (𝓝 U) (𝓝 W) := by
      simpa only [hUW] using hs.localInverse_tendsto
    have hmem : ∀ᶠ y in 𝓝 U, invFn y ∈ admissibleFluidPrimSet :=
      htend.eventually (isOpen_admissibleFluidPrimSet.mem_nhds hW)
    have hright : ∀ᶠ y in 𝓝 U, fluidConsOfPrim γ (invFn y) = y := by
      simpa only [hUW] using hs.eventually_right_inverse
    filter_upwards [hmem, hright] with y hy_adm hy_eq
    calc invFn y = fluidPrimOfCons γ (fluidConsOfPrim γ (invFn y)) :=
          (fluidPrimOfCons_fluidConsOfPrim hγ hy_adm).symm
      _ = fluidPrimOfCons γ y := by rw [hy_eq]
  exact (hcinv.congr_of_eventuallyEq hev.symm).contDiffWithinAt

/-- Smoothness of `fluidFluxX γ` on `admissibleFluidConsSet γ`. -/
theorem contDiffOn_fluidFluxX {γ : ℝ} (hγ : γ ∈ Set.Ioc 1 2) :
    ContDiffOn ℝ ⊤ (fluidFluxX γ) (admissibleFluidConsSet γ) := by
  have hprim : ContDiffOn ℝ ⊤ (fluidFluxPrimX γ) admissibleFluidPrimSet := by
    refine contDiffOn_pi.mpr fun k ↦ ?_
    have hc := contDiffOn_fluidConsOfPrim γ
    have hc_coord (j : Fin 5) :
        ContDiffOn ℝ ⊤ (fun W ↦ fluidConsOfPrim γ W j) admissibleFluidPrimSet :=
      contDiffOn_pi.mp hc j
    have hw (j : Fin 5) : ContDiffOn ℝ ⊤ (fun W : Fin 5 → ℝ ↦ W j) admissibleFluidPrimSet := by
      fun_prop
    fin_cases k
    · exact (hc_coord 0).mul (hw 1)
    · exact ((hc_coord 1).mul (hw 1)).add (hw 4)
    · exact (hc_coord 2).mul (hw 1)
    · exact (hc_coord 3).mul (hw 1)
    · exact hc_coord 1
  exact hprim.comp (contDiffOn_fluidPrimOfCons hγ)
    (fun _ hU ↦ admissibleFluidPrim_fluidPrimOfCons hU)

/-- Smoothness of `fluidFluxY γ` on `admissibleFluidConsSet γ`. -/
theorem contDiffOn_fluidFluxY {γ : ℝ} (hγ : γ ∈ Set.Ioc 1 2) :
    ContDiffOn ℝ ⊤ (fluidFluxY γ) (admissibleFluidConsSet γ) := by
  have hprim : ContDiffOn ℝ ⊤ (fluidFluxPrimY γ) admissibleFluidPrimSet := by
    refine contDiffOn_pi.mpr fun k ↦ ?_
    have hc := contDiffOn_fluidConsOfPrim γ
    have hc_coord (j : Fin 5) :
        ContDiffOn ℝ ⊤ (fun W ↦ fluidConsOfPrim γ W j) admissibleFluidPrimSet :=
      contDiffOn_pi.mp hc j
    have hw (j : Fin 5) : ContDiffOn ℝ ⊤ (fun W : Fin 5 → ℝ ↦ W j) admissibleFluidPrimSet := by
      fun_prop
    fin_cases k
    · exact (hc_coord 0).mul (hw 2)
    · exact (hc_coord 1).mul (hw 2)
    · exact ((hc_coord 2).mul (hw 2)).add (hw 4)
    · exact (hc_coord 3).mul (hw 2)
    · exact hc_coord 2
  exact hprim.comp (contDiffOn_fluidPrimOfCons hγ)
    (fun _ hU ↦ admissibleFluidPrim_fluidPrimOfCons hU)

/-- Global smoothness of the linear Maxwell `x`-flux. -/
theorem contDiff_maxwellFluxX (χ κ : ℝ) : ContDiff ℝ ⊤ (maxwellFluxX χ κ) := by
  refine contDiff_pi.mpr fun k ↦ ?_
  have hu (i : Fin 8) : ContDiff ℝ ⊤ (fun U : Fin 8 → ℝ ↦ U i) := contDiff_apply ℝ _ i
  fin_cases k
  · exact contDiff_const.mul (hu 7)
  · exact (hu 5).neg
  · exact hu 4
  · exact contDiff_const.mul (hu 6)
  · exact hu 2
  · exact (hu 1).neg
  · exact contDiff_const.mul (hu 3)
  · exact contDiff_const.mul (hu 0)

/-- Global smoothness of the linear Maxwell `y`-flux. -/
theorem contDiff_maxwellFluxY (χ κ : ℝ) : ContDiff ℝ ⊤ (maxwellFluxY χ κ) := by
  refine contDiff_pi.mpr fun k ↦ ?_
  have hu (i : Fin 8) : ContDiff ℝ ⊤ (fun U : Fin 8 → ℝ ↦ U i) := contDiff_apply ℝ _ i
  fin_cases k
  · exact hu 5
  · exact contDiff_const.mul (hu 7)
  · exact (hu 3).neg
  · exact (hu 2).neg
  · exact contDiff_const.mul (hu 6)
  · exact hu 0
  · exact contDiff_const.mul (hu 4)
  · exact contDiff_const.mul (hu 1)

private lemma contDiff_fluidIonBlock : ContDiff ℝ ⊤ fluidIonBlock :=
  contDiff_pi.mpr fun k ↦ contDiff_apply ℝ _ (⟨k.1, by omega⟩ : Fin 18)

private lemma contDiff_fluidElectronBlock : ContDiff ℝ ⊤ fluidElectronBlock :=
  contDiff_pi.mpr fun k ↦ contDiff_apply ℝ _ (⟨k.1 + 5, by omega⟩ : Fin 18)

private lemma contDiff_maxwellBlock : ContDiff ℝ ⊤ maxwellBlock :=
  contDiff_pi.mpr fun k ↦ contDiff_apply ℝ _ (⟨k.1 + 10, by omega⟩ : Fin 18)

private lemma contDiffOn_fin18OfBlocks {s : Set (Fin 18 → ℝ)}
    {fi fe : (Fin 18 → ℝ) → Fin 5 → ℝ} {fm : (Fin 18 → ℝ) → Fin 8 → ℝ}
    (hi : ContDiffOn ℝ ⊤ fi s) (he : ContDiffOn ℝ ⊤ fe s) (hm : ContDiffOn ℝ ⊤ fm s) :
    ContDiffOn ℝ ⊤ (fun U ↦ fin18OfBlocks (fi U) (fe U) (fm U)) s := by
  refine contDiffOn_pi.mpr fun k ↦ ?_
  dsimp [fin18OfBlocks]; split_ifs
  · exact contDiffOn_pi.mp hi ⟨k.1, by omega⟩
  · exact contDiffOn_pi.mp he ⟨k.1 - 5, by omega⟩
  · exact contDiffOn_pi.mp hm ⟨k.1 - 10, by omega⟩

/-- Smoothness of the 18-component `x`-flux `plasmaFluxX` on `\Omega`. -/
theorem contDiffOn_plasmaFluxX {γi γe : ℝ} (hγi : γi ∈ Set.Ioc 1 2)
    (hγe : γe ∈ Set.Ioc 1 2) (χ κ : ℝ) :
    ContDiffOn ℝ ⊤ (plasmaFluxX γi γe χ κ) (admissiblePlasmaConsSet γi γe) :=
  contDiffOn_fin18OfBlocks
    ((contDiffOn_fluidFluxX hγi).comp contDiff_fluidIonBlock.contDiffOn fun _ h ↦ h.1)
    ((contDiffOn_fluidFluxX hγe).comp contDiff_fluidElectronBlock.contDiffOn fun _ h ↦ h.2)
    ((contDiff_maxwellFluxX χ κ).contDiffOn.comp contDiff_maxwellBlock.contDiffOn
      (Set.mapsTo_univ _ _))

/-- Smoothness of the 18-component `y`-flux `plasmaFluxY` on `\Omega`. -/
theorem contDiffOn_plasmaFluxY {γi γe : ℝ} (hγi : γi ∈ Set.Ioc 1 2)
    (hγe : γe ∈ Set.Ioc 1 2) (χ κ : ℝ) :
    ContDiffOn ℝ ⊤ (plasmaFluxY γi γe χ κ) (admissiblePlasmaConsSet γi γe) :=
  contDiffOn_fin18OfBlocks
    ((contDiffOn_fluidFluxY hγi).comp contDiff_fluidIonBlock.contDiffOn fun _ h ↦ h.1)
    ((contDiffOn_fluidFluxY hγe).comp contDiff_fluidElectronBlock.contDiffOn fun _ h ↦ h.2)
    ((contDiff_maxwellFluxY χ κ).contDiffOn.comp contDiff_maxwellBlock.contDiffOn
      (Set.mapsTo_univ _ _))

/-- Smoothness of `fluidSource` on `admissibleFluidConsSet γ × univ`. -/
theorem contDiffOn_fluidSource {γ : ℝ} (hγ : γ ∈ Set.Ioc 1 2) (r : ℝ) :
    ContDiffOn ℝ ⊤ (fun p : (Fin 5 → ℝ) × (Fin 8 → ℝ) ↦ fluidSource γ r p.1 p.2)
      (admissibleFluidConsSet γ ×ˢ Set.univ) := by
  have hf : ContDiffOn ℝ ⊤
      (fun p : (Fin 5 → ℝ) × (Fin 8 → ℝ) ↦ fluidPrimOfCons γ p.1)
      (admissibleFluidConsSet γ ×ˢ Set.univ) :=
    (contDiffOn_fluidPrimOfCons hγ).comp contDiff_fst.contDiffOn (fun _ hp ↦ hp.1)
  have hl : ContDiffOn ℝ ⊤
      (fun p : (Fin 5 → ℝ) × (Fin 8 → ℝ) ↦ lorentzFactor (fluidPrimOfCons γ p.1))
      (admissibleFluidConsSet γ ×ˢ Set.univ) :=
    contDiffOn_lorentzFactor.comp hf (fun _ hp ↦ admissibleFluidPrim_fluidPrimOfCons hp.1)
  have hw (j : Fin 5) : ContDiffOn ℝ ⊤
      (fun p : (Fin 5 → ℝ) × (Fin 8 → ℝ) ↦ fluidPrimOfCons γ p.1 j)
      (admissibleFluidConsSet γ ×ˢ Set.univ) := contDiffOn_pi.mp hf j
  have hm (j : Fin 8) : ContDiffOn ℝ ⊤
      (fun p : (Fin 5 → ℝ) × (Fin 8 → ℝ) ↦ p.2 j)
      (admissibleFluidConsSet γ ×ˢ Set.univ) := by fun_prop
  refine contDiffOn_pi.mpr fun k ↦ ?_
  fin_cases k <;> dsimp [fluidSource_def, fluidSourcePrim_def]
  · exact contDiffOn_const
  · exact ((contDiffOn_const.mul ((hw 0).mul hl)).mul
      (((hm 3).add ((hw 2).mul (hm 2))).sub ((hw 3).mul (hm 1))))
  · exact ((contDiffOn_const.mul ((hw 0).mul hl)).mul
      (((hm 4).add ((hw 3).mul (hm 0))).sub ((hw 1).mul (hm 2))))
  · exact ((contDiffOn_const.mul ((hw 0).mul hl)).mul
      (((hm 5).add ((hw 1).mul (hm 1))).sub ((hw 2).mul (hm 0))))
  · exact ((contDiffOn_const.mul ((hw 0).mul hl)).mul
      ((((hw 1).mul (hm 3)).add ((hw 2).mul (hm 4))).add ((hw 3).mul (hm 5))))

/-- Smoothness of `maxwellSource` on `admissibleFluidConsSet γi × admissibleFluidConsSet γe`. -/
theorem contDiffOn_maxwellSource {γi γe : ℝ} (hγi : γi ∈ Set.Ioc 1 2)
    (hγe : γe ∈ Set.Ioc 1 2) (ri re χ : ℝ) :
    ContDiffOn ℝ ⊤ (fun p : (Fin 5 → ℝ) × (Fin 5 → ℝ) ↦ maxwellSource γi γe ri re χ p.1 p.2)
      (admissibleFluidConsSet γi ×ˢ admissibleFluidConsSet γe) := by
  have hwi : ContDiffOn ℝ ⊤ (fun p : (Fin 5 → ℝ) × (Fin 5 → ℝ) ↦ fluidPrimOfCons γi p.1)
      (admissibleFluidConsSet γi ×ˢ admissibleFluidConsSet γe) :=
    (contDiffOn_fluidPrimOfCons hγi).comp contDiff_fst.contDiffOn (fun _ hp ↦ hp.1)
  have hwe : ContDiffOn ℝ ⊤ (fun p : (Fin 5 → ℝ) × (Fin 5 → ℝ) ↦ fluidPrimOfCons γe p.2)
      (admissibleFluidConsSet γi ×ˢ admissibleFluidConsSet γe) :=
    (contDiffOn_fluidPrimOfCons hγe).comp contDiff_snd.contDiffOn (fun _ hp ↦ hp.2)
  have hli : ContDiffOn ℝ ⊤
      (fun p : (Fin 5 → ℝ) × (Fin 5 → ℝ) ↦ lorentzFactor (fluidPrimOfCons γi p.1))
      (admissibleFluidConsSet γi ×ˢ admissibleFluidConsSet γe) :=
    contDiffOn_lorentzFactor.comp hwi (fun _ hp ↦ admissibleFluidPrim_fluidPrimOfCons hp.1)
  have hle : ContDiffOn ℝ ⊤
      (fun p : (Fin 5 → ℝ) × (Fin 5 → ℝ) ↦ lorentzFactor (fluidPrimOfCons γe p.2))
      (admissibleFluidConsSet γi ×ˢ admissibleFluidConsSet γe) :=
    contDiffOn_lorentzFactor.comp hwe (fun _ hp ↦ admissibleFluidPrim_fluidPrimOfCons hp.2)
  have hwic (j : Fin 5) := contDiffOn_pi.mp hwi j
  have hwec (j : Fin 5) := contDiffOn_pi.mp hwe j
  refine contDiffOn_pi.mpr fun k ↦ ?_
  fin_cases k <;> dsimp [maxwellSource_def, maxwellSourcePrim_def, currentDensity_def,
    chargeDensity_def]
  · exact contDiffOn_const
  · exact contDiffOn_const
  · exact contDiffOn_const
  · exact ((((contDiffOn_const.mul (hwic 0)).mul hli).mul (hwic 1)).add
      (((contDiffOn_const.mul (hwec 0)).mul hle).mul (hwec 1))).neg
  · exact ((((contDiffOn_const.mul (hwic 0)).mul hli).mul (hwic 2)).add
      (((contDiffOn_const.mul (hwec 0)).mul hle).mul (hwec 2))).neg
  · exact ((((contDiffOn_const.mul (hwic 0)).mul hli).mul (hwic 3)).add
      (((contDiffOn_const.mul (hwec 0)).mul hle).mul (hwec 3))).neg
  · exact contDiffOn_const.mul
      ((((contDiffOn_const.mul (hwic 0)).mul hli)).add
        (((contDiffOn_const.mul (hwec 0)).mul hle)))
  · exact contDiffOn_const

/-- Smoothness of `plasmaSource` on `\Omega`. -/
theorem contDiffOn_plasmaSource {γi γe : ℝ} (hγi : γi ∈ Set.Ioc 1 2)
    (hγe : γe ∈ Set.Ioc 1 2) (ri re χ : ℝ) :
    ContDiffOn ℝ ⊤ (plasmaSource γi γe ri re χ) (admissiblePlasmaConsSet γi γe) := by
  have hpi : ContDiffOn ℝ ⊤ (fun U ↦ fluidSource γi ri (fluidIonBlock U) (maxwellBlock U))
      (admissiblePlasmaConsSet γi γe) := by
    change ContDiffOn ℝ ⊤
      ((fun p : (Fin 5 → ℝ) × (Fin 8 → ℝ) ↦ fluidSource γi ri p.1 p.2) ∘
        fun U ↦ (fluidIonBlock U, maxwellBlock U)) (admissiblePlasmaConsSet γi γe)
    exact (contDiffOn_fluidSource hγi ri).comp
      (contDiff_fluidIonBlock.prodMk contDiff_maxwellBlock).contDiffOn
      (fun _ hU ↦ ⟨hU.1, Set.mem_univ _⟩)
  have hpe : ContDiffOn ℝ ⊤
      (fun U ↦ fluidSource γe re (fluidElectronBlock U) (maxwellBlock U))
      (admissiblePlasmaConsSet γi γe) := by
    change ContDiffOn ℝ ⊤
      ((fun p : (Fin 5 → ℝ) × (Fin 8 → ℝ) ↦ fluidSource γe re p.1 p.2) ∘
        fun U ↦ (fluidElectronBlock U, maxwellBlock U)) (admissiblePlasmaConsSet γi γe)
    exact (contDiffOn_fluidSource hγe re).comp
      (contDiff_fluidElectronBlock.prodMk contDiff_maxwellBlock).contDiffOn
      (fun _ hU ↦ ⟨hU.2, Set.mem_univ _⟩)
  have hpm : ContDiffOn ℝ ⊤
      (fun U ↦ maxwellSource γi γe ri re χ (fluidIonBlock U) (fluidElectronBlock U))
      (admissiblePlasmaConsSet γi γe) := by
    change ContDiffOn ℝ ⊤
      ((fun p : (Fin 5 → ℝ) × (Fin 5 → ℝ) ↦ maxwellSource γi γe ri re χ p.1 p.2) ∘
        fun U ↦ (fluidIonBlock U, fluidElectronBlock U)) (admissiblePlasmaConsSet γi γe)
    exact (contDiffOn_maxwellSource hγi hγe ri re χ).comp
      (contDiff_fluidIonBlock.prodMk contDiff_fluidElectronBlock).contDiffOn
      (fun _ hU ↦ ⟨hU.1, hU.2⟩)
  exact contDiffOn_fin18OfBlocks hpi hpe hpm

end CalculusAndDiffeomorphism
end Papers.arxiv_2310_09566
