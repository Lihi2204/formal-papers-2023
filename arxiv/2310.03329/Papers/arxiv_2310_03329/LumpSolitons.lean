module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prasanta Chatterjee, Uday Narayan Ghosh,
   Snehalata Nasipuri, M. Ruhul Amin, "Nonextensive Effect on the Lump Soliton Structures in
   Dusty Plasma", arXiv:2310.03329 (v1), https://arxiv.org/abs/2310.03329. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.KadomtsevPetviashvili
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2310_03329.GoverningModel

import all PaperLib.Analysis.PDE.KadomtsevPetviashvili

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Algebra.Order.Field

/-!
# Lump Soliton Solutions of the Dusty-Plasma KP-I Equation

Formalizes Section 5 (Eqs. (5.1)–(5.14)), the "Particular Parameter Value" cases
(Eqs. (5.15)–(5.27)), and the Section 6 physical parameter regime and amplitude
monotonicity analysis of Chatterjee, Ghosh, Nasipuri, and Amin (`arXiv:2310.03329v1`).

## Main declarations

- `Papers.«arxiv-2310.03329».plasmaKpResidual`: unscaled KP operator (Eq. (4.21)).
- `Papers.«arxiv-2310.03329».scaledLumpParams`, `Papers.«arxiv-2310.03329».dustyPlasmaLumpG`,
  `Papers.«arxiv-2310.03329».dustyPlasmaLumpH`, `Papers.«arxiv-2310.03329».dustyPlasmaLumpTau`,
  `Papers.«arxiv-2310.03329».dustyPlasmaLumpSolution`: general KP-I lump ansatz
  (Eqs. (5.11)–(5.14)).
- `Papers.«arxiv-2310.03329».dustyPlasmaLumpSolution_eq_scaled`,
  `Papers.«arxiv-2310.03329».dustyPlasmaLumpTau_pos`,
  `Papers.«arxiv-2310.03329».contDiff_dustyPlasmaLumpSolution`,
  `Papers.«arxiv-2310.03329».dustyPlasmaLumpSolution_solves_kp`,
  `Papers.«arxiv-2310.03329».dustyPlasmaLumpSolution_center`,
  `Papers.«arxiv-2310.03329».tendsto_dustyPlasmaLumpSolution_zero`: scaling bridge and analytical
  properties of the unscaled KP-I lump solution.
- `Papers.«arxiv-2310.03329».set1LumpSolution`,
  `Papers.«arxiv-2310.03329».set1LumpSolutionCentered`,
  `Papers.«arxiv-2310.03329».set2LumpSolution`, `Papers.«arxiv-2310.03329».set3LumpSolution`:
  explicit waveforms and origin peaks for Parameter Sets 1–3 (Eqs. (5.18)–(5.27)).
- `Papers.«arxiv-2310.03329».physicalPlasmaParams`, `Papers.«arxiv-2310.03329».plasmaKpScaleFactor`,
  `Papers.«arxiv-2310.03329».nonvacuity_physical_witness`,
  `Papers.«arxiv-2310.03329».plasmaKpScaleFactor_strictAntiOn_q`: Section 6 physical regime
  (`β = 0.2, δ₁ = 1.005`), joint non-vacuity witness at `q = 1.55`, and `q`-monotonicity.
-/

public section

namespace Papers.arxiv_2310_03329

/-! ### Unscaled KP Differential Operator and Real `rpow` Scaling Helpers -/

/-- Unscaled Kadomtsev–Petviashvili differential residual
`∂_ξ(∂_τ φ + A φ ∂_ξ φ + B ∂_ξ³ φ) - C ∂_χ² φ` (Eq. (4.21)). -/
@[expose] noncomputable def plasmaKpResidual (A B C : ℝ) (φ : ℝ → ℝ → ℝ → ℝ) (ξ χ τ : ℝ) : ℝ :=
  KadomtsevPetviashvili.partialXi (fun s y t ↦
    KadomtsevPetviashvili.partialTau φ s y t +
      A * φ s y t * KadomtsevPetviashvili.partialXi φ s y t +
      B * KadomtsevPetviashvili.partialXi
        (KadomtsevPetviashvili.partialXi (KadomtsevPetviashvili.partialXi φ)) s y t) ξ χ τ -
    C * KadomtsevPetviashvili.partialChi (KadomtsevPetviashvili.partialChi φ) ξ χ τ

/-- Unapplied definitional equation for `plasmaKpResidual`. -/
theorem plasmaKpResidual_def (A B C : ℝ) (φ : ℝ → ℝ → ℝ → ℝ) :
    plasmaKpResidual A B C φ = fun ξ χ τ ↦
      KadomtsevPetviashvili.partialXi (fun s y t ↦
        KadomtsevPetviashvili.partialTau φ s y t +
          A * φ s y t * KadomtsevPetviashvili.partialXi φ s y t +
          B * KadomtsevPetviashvili.partialXi
            (KadomtsevPetviashvili.partialXi (KadomtsevPetviashvili.partialXi φ)) s y t) ξ χ τ -
        C * KadomtsevPetviashvili.partialChi (KadomtsevPetviashvili.partialChi φ) ξ χ τ := rfl

/-- Pointwise evaluation of `plasmaKpResidual`. -/
@[simp] theorem plasmaKpResidual_apply (A B C : ℝ) (φ : ℝ → ℝ → ℝ → ℝ) (ξ χ τ : ℝ) :
    plasmaKpResidual A B C φ ξ χ τ =
      KadomtsevPetviashvili.partialXi (fun s y t ↦
        KadomtsevPetviashvili.partialTau φ s y t +
          A * φ s y t * KadomtsevPetviashvili.partialXi φ s y t +
          B * KadomtsevPetviashvili.partialXi
            (KadomtsevPetviashvili.partialXi (KadomtsevPetviashvili.partialXi φ)) s y t) ξ χ τ -
        C * KadomtsevPetviashvili.partialChi (KadomtsevPetviashvili.partialChi φ) ξ χ τ := rfl

private lemma rpow_one_sixth_sq {B : ℝ} (hB : 0 < B) :
    (B ^ ((1 : ℝ) / 6)) ^ 2 = B ^ ((1 : ℝ) / 3) := by
  rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hB.le]; norm_num

private lemma rpow_one_third_sq {B : ℝ} (hB : 0 < B) :
    (B ^ ((1 : ℝ) / 3)) ^ 2 = B ^ ((2 : ℝ) / 3) := by
  rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hB.le]; norm_num

private lemma rpow_one_third_cube {B : ℝ} (hB : 0 < B) : (B ^ ((1 : ℝ) / 3)) ^ 3 = B := by
  rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul hB.le]; norm_num

private lemma rpow_one_third_mul_one_sixth {B : ℝ} (hB : 0 < B) :
    B ^ ((1 : ℝ) / 3) * B ^ ((1 : ℝ) / 6) = B ^ ((1 : ℝ) / 2) := by
  rw [← Real.rpow_add hB]; norm_num

private lemma rpow_one_half_sq {C : ℝ} (hC : 0 < C) : (C ^ ((1 : ℝ) / 2)) ^ 2 = C := by
  rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hC.le]; norm_num

private lemma scaled_quad_identities {B C : ℝ} (hB : 0 < B) (hC : 0 < C) (ξ χ : ℝ) :
    ξ ^ 2 / B ^ ((2 : ℝ) / 3) = (ξ / B ^ ((1 : ℝ) / 3)) ^ 2 ∧
    χ ^ 2 / (B ^ ((1 : ℝ) / 3) * C) = (χ / (B ^ ((1 : ℝ) / 6) * C ^ ((1 : ℝ) / 2))) ^ 2 ∧
    ξ * χ / (B ^ ((1 : ℝ) / 2) * C ^ ((1 : ℝ) / 2)) =
      (ξ / B ^ ((1 : ℝ) / 3)) * (χ / (B ^ ((1 : ℝ) / 6) * C ^ ((1 : ℝ) / 2))) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [div_pow, rpow_one_third_sq hB]
  · rw [div_pow, mul_pow, rpow_one_sixth_sq hB, rpow_one_half_sq hC]
  · rw [div_mul_div_comm, ← mul_assoc, rpow_one_third_mul_one_sixth hB]

/-! ### Scaled Lump Parameters and General Dusty-Plasma Lump Solution (Eqs. (5.5)–(5.14)) -/

/-- Coordinate-rescaled lump parameter tuple mapping `(d₁, d₂, d₄, d₅, d₆, d₈)` to
`(d₁ / B^(1/3), d₂ / (B^(1/6) C^(1/2)), d₄, d₅ / B^(1/3), d₆ / (B^(1/6) C^(1/2)), d₈)` so that
`dustyPlasmaLumpSolution A B C p` is the amplitude-scaled standard KP-I lump soliton for
`scaledLumpParams hB hC p`. -/
noncomputable def scaledLumpParams {B C : ℝ} (hB : 0 < B) (hC : 0 < C)
    (p : KadomtsevPetviashvili.LumpParams) : KadomtsevPetviashvili.LumpParams where
  d₁ := p.d₁ / B ^ ((1 : ℝ) / 3)
  d₂ := p.d₂ / (B ^ ((1 : ℝ) / 6) * C ^ ((1 : ℝ) / 2))
  d₄ := p.d₄
  d₅ := p.d₅ / B ^ ((1 : ℝ) / 3)
  d₆ := p.d₆ / (B ^ ((1 : ℝ) / 6) * C ^ ((1 : ℝ) / 2))
  d₈ := p.d₈
  detNonzero := by
    have hden : B ^ ((1 : ℝ) / 3) * (B ^ ((1 : ℝ) / 6) * C ^ ((1 : ℝ) / 2)) ≠ 0 :=
      mul_ne_zero (Real.rpow_pos_of_pos hB _).ne'
        (mul_ne_zero (Real.rpow_pos_of_pos hB _).ne' (Real.rpow_pos_of_pos hC _).ne')
    have hfac : p.d₁ / B ^ ((1 : ℝ) / 3) * (p.d₆ / (B ^ ((1 : ℝ) / 6) * C ^ ((1 : ℝ) / 2))) -
        p.d₂ / (B ^ ((1 : ℝ) / 6) * C ^ ((1 : ℝ) / 2)) * (p.d₅ / B ^ ((1 : ℝ) / 3)) =
        (p.d₁ * p.d₆ - p.d₂ * p.d₅) /
          (B ^ ((1 : ℝ) / 3) * (B ^ ((1 : ℝ) / 6) * C ^ ((1 : ℝ) / 2))) := by ring
    rw [hfac]
    exact div_ne_zero p.detNonzero hden

/-- Rescaled first linear phase function `g(ξ, χ, τ)` in Eq. (5.12). -/
noncomputable def dustyPlasmaLumpG (B C : ℝ) (p : KadomtsevPetviashvili.LumpParams)
    (ξ χ τ : ℝ) : ℝ :=
  (1 / (B ^ ((1 : ℝ) / 3) * C ^ ((1 : ℝ) / 2))) *
    (C ^ ((1 : ℝ) / 2) * p.d₁ * ξ + B ^ ((1 : ℝ) / 6) * p.d₂ * χ +
      B ^ ((1 : ℝ) / 3) * C ^ ((1 : ℝ) / 2) * p.d₃ * τ +
      B ^ ((1 : ℝ) / 3) * C ^ ((1 : ℝ) / 2) * p.d₄)

/-- Rescaled second linear phase function `h(ξ, χ, τ)` in Eq. (5.13). -/
noncomputable def dustyPlasmaLumpH (B C : ℝ) (p : KadomtsevPetviashvili.LumpParams)
    (ξ χ τ : ℝ) : ℝ :=
  (1 / (B ^ ((1 : ℝ) / 3) * C ^ ((1 : ℝ) / 2))) *
    (C ^ ((1 : ℝ) / 2) * p.d₅ * ξ + B ^ ((1 : ℝ) / 6) * p.d₆ * χ +
      B ^ ((1 : ℝ) / 3) * C ^ ((1 : ℝ) / 2) * p.d₇ * τ +
      B ^ ((1 : ℝ) / 3) * C ^ ((1 : ℝ) / 2) * p.d₈)

/-- Rescaled Hirota tau-function `f(ξ, χ, τ)` in Eq. (5.14). -/
noncomputable def dustyPlasmaLumpTau (B C : ℝ) (p : KadomtsevPetviashvili.LumpParams)
    (ξ χ τ : ℝ) : ℝ :=
  (1 / (B ^ ((2 : ℝ) / 3) * C)) *
    ((C ^ ((1 : ℝ) / 2) * p.d₁ * ξ + B ^ ((1 : ℝ) / 6) * p.d₂ * χ +
        B ^ ((1 : ℝ) / 3) * C ^ ((1 : ℝ) / 2) * p.d₃ * τ +
        B ^ ((1 : ℝ) / 3) * C ^ ((1 : ℝ) / 2) * p.d₄) ^ 2 +
      (C ^ ((1 : ℝ) / 2) * p.d₅ * ξ + B ^ ((1 : ℝ) / 6) * p.d₆ * χ +
        B ^ ((1 : ℝ) / 3) * C ^ ((1 : ℝ) / 2) * p.d₇ * τ +
        B ^ ((1 : ℝ) / 3) * C ^ ((1 : ℝ) / 2) * p.d₈) ^ 2 +
      B ^ ((2 : ℝ) / 3) * C * p.d₉)

/-- General rational lump soliton solution `φ(ξ, χ, τ)` of the unscaled dusty-plasma KP-I
equation (Eqs. (5.11)–(5.14)). -/
noncomputable def dustyPlasmaLumpSolution (A B C : ℝ) (p : KadomtsevPetviashvili.LumpParams)
    (ξ χ τ : ℝ) : ℝ :=
  4 * (6 * B ^ ((1 : ℝ) / 3) / A) *
    (((p.d₁ ^ 2 + p.d₅ ^ 2) * dustyPlasmaLumpTau B C p ξ χ τ -
      2 * (p.d₁ * dustyPlasmaLumpG B C p ξ χ τ +
        p.d₅ * dustyPlasmaLumpH B C p ξ χ τ) ^ 2) /
      (dustyPlasmaLumpTau B C p ξ χ τ) ^ 2)

private lemma dustyPlasmaLumpG_eq_scaled {B C : ℝ} (hB : 0 < B) (hC : 0 < C)
    (p : KadomtsevPetviashvili.LumpParams) (ξ χ τ : ℝ) :
    dustyPlasmaLumpG B C p ξ χ τ =
      p.d₁ * (ξ / B ^ ((1 : ℝ) / 3)) +
        p.d₂ * (χ / (B ^ ((1 : ℝ) / 6) * C ^ ((1 : ℝ) / 2))) + p.d₃ * τ + p.d₄ := by
  have hB16 : B ^ ((1 : ℝ) / 6) ≠ 0 := (Real.rpow_pos_of_pos hB _).ne'
  have hC12 : C ^ ((1 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hC _).ne'
  unfold dustyPlasmaLumpG; rw [← rpow_one_sixth_sq hB]; field_simp

private lemma dustyPlasmaLumpH_eq_scaled {B C : ℝ} (hB : 0 < B) (hC : 0 < C)
    (p : KadomtsevPetviashvili.LumpParams) (ξ χ τ : ℝ) :
    dustyPlasmaLumpH B C p ξ χ τ =
      p.d₅ * (ξ / B ^ ((1 : ℝ) / 3)) +
        p.d₆ * (χ / (B ^ ((1 : ℝ) / 6) * C ^ ((1 : ℝ) / 2))) + p.d₇ * τ + p.d₈ := by
  have hB16 : B ^ ((1 : ℝ) / 6) ≠ 0 := (Real.rpow_pos_of_pos hB _).ne'
  have hC12 : C ^ ((1 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hC _).ne'
  unfold dustyPlasmaLumpH; rw [← rpow_one_sixth_sq hB]; field_simp

private lemma dustyPlasmaLumpTau_eq_sum_sq {B C : ℝ} (hB : 0 < B) (hC : 0 < C)
    (p : KadomtsevPetviashvili.LumpParams) (ξ χ τ : ℝ) :
    dustyPlasmaLumpTau B C p ξ χ τ =
      (dustyPlasmaLumpG B C p ξ χ τ) ^ 2 + (dustyPlasmaLumpH B C p ξ χ τ) ^ 2 + p.d₉ := by
  have hB13 : B ^ ((1 : ℝ) / 3) ≠ 0 := (Real.rpow_pos_of_pos hB _).ne'
  have hC12 : C ^ ((1 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hC _).ne'
  have hfactor : B ^ ((2 : ℝ) / 3) * C = (B ^ ((1 : ℝ) / 3) * C ^ ((1 : ℝ) / 2)) ^ 2 := by
    rw [mul_pow, rpow_one_third_sq hB, rpow_one_half_sq hC]
  unfold dustyPlasmaLumpTau dustyPlasmaLumpG dustyPlasmaLumpH; rw [hfactor]
  have hden : B ^ ((1 : ℝ) / 3) * C ^ ((1 : ℝ) / 2) ≠ 0 := mul_ne_zero hB13 hC12
  field_simp

/-- The rescaled first phase function `dustyPlasmaLumpG` coincides identically with
`KadomtsevPetviashvili.lumpG p` at `(ξ / B^(1/3), χ / (B^(1/6) C^(1/2)), τ)`. -/
theorem dustyPlasmaLumpG_eq {B C : ℝ} (hB : 0 < B) (hC : 0 < C)
    (p : KadomtsevPetviashvili.LumpParams) (ξ χ τ : ℝ) :
    dustyPlasmaLumpG B C p ξ χ τ =
      KadomtsevPetviashvili.lumpG p
        (ξ / B ^ ((1 : ℝ) / 3)) (χ / (B ^ ((1 : ℝ) / 6) * C ^ ((1 : ℝ) / 2))) τ :=
  dustyPlasmaLumpG_eq_scaled hB hC p ξ χ τ

/-- The rescaled second phase function `dustyPlasmaLumpH` coincides identically with
`KadomtsevPetviashvili.lumpH p` at `(ξ / B^(1/3), χ / (B^(1/6) C^(1/2)), τ)`. -/
theorem dustyPlasmaLumpH_eq {B C : ℝ} (hB : 0 < B) (hC : 0 < C)
    (p : KadomtsevPetviashvili.LumpParams) (ξ χ τ : ℝ) :
    dustyPlasmaLumpH B C p ξ χ τ =
      KadomtsevPetviashvili.lumpH p
        (ξ / B ^ ((1 : ℝ) / 3)) (χ / (B ^ ((1 : ℝ) / 6) * C ^ ((1 : ℝ) / 2))) τ :=
  dustyPlasmaLumpH_eq_scaled hB hC p ξ χ τ

/-- The rescaled Hirota tau-function `dustyPlasmaLumpTau` coincides identically with
`KadomtsevPetviashvili.lumpTau p` at `(ξ / B^(1/3), χ / (B^(1/6) C^(1/2)), τ)`. -/
theorem dustyPlasmaLumpTau_eq {B C : ℝ} (hB : 0 < B) (hC : 0 < C)
    (p : KadomtsevPetviashvili.LumpParams) (ξ χ τ : ℝ) :
    dustyPlasmaLumpTau B C p ξ χ τ =
      KadomtsevPetviashvili.lumpTau p
        (ξ / B ^ ((1 : ℝ) / 3)) (χ / (B ^ ((1 : ℝ) / 6) * C ^ ((1 : ℝ) / 2))) τ := by
  rw [dustyPlasmaLumpTau_eq_sum_sq hB hC, dustyPlasmaLumpG_eq hB hC, dustyPlasmaLumpH_eq hB hC]
  rfl

/-- Exact scaling bridge equating `dustyPlasmaLumpSolution A B C p` (Eqs. (5.11)–(5.14)) with
the amplitude- and coordinate-rescaled standard KP-I lump `KadomtsevPetviashvili.lumpSolution p`
at `(ξ / B^(1/3), χ / (B^(1/6) C^(1/2)), τ)`. -/
theorem dustyPlasmaLumpSolution_eq_scaled (A : ℝ) {B C : ℝ} (hB : 0 < B) (hC : 0 < C)
    (p : KadomtsevPetviashvili.LumpParams) (ξ χ τ : ℝ) :
    dustyPlasmaLumpSolution A B C p ξ χ τ =
      (6 * B ^ ((1 : ℝ) / 3) / A) *
        KadomtsevPetviashvili.lumpSolution p
          (ξ / B ^ ((1 : ℝ) / 3)) (χ / (B ^ ((1 : ℝ) / 6) * C ^ ((1 : ℝ) / 2))) τ := by
  unfold dustyPlasmaLumpSolution
  rw [dustyPlasmaLumpG_eq hB hC, dustyPlasmaLumpH_eq hB hC, dustyPlasmaLumpTau_eq hB hC]
  change 4 * (6 * B ^ ((1 : ℝ) / 3) / A) * (((p.d₁ ^ 2 + p.d₅ ^ 2) * _ - 2 * _ ^ 2) / _ ^ 2) =
    (6 * B ^ ((1 : ℝ) / 3) / A) *
      ((4 * (p.d₁ ^ 2 + p.d₅ ^ 2) * _ - 8 * _ ^ 2) / _ ^ 2)
  ring

/-- Strict positivity `0 < dustyPlasmaLumpTau B C p ξ χ τ` everywhere on `ℝ³` for `B > 0, C > 0`. -/
theorem dustyPlasmaLumpTau_pos {B C : ℝ} (hB : 0 < B) (hC : 0 < C)
    (p : KadomtsevPetviashvili.LumpParams) (ξ χ τ : ℝ) :
    0 < dustyPlasmaLumpTau B C p ξ χ τ := by
  rw [dustyPlasmaLumpTau_eq hB hC]
  exact KadomtsevPetviashvili.lumpTau_pos p _ _ _

/-- Global smoothness (`C^∞`) of `dustyPlasmaLumpSolution A B C p` on `ℝ³` for `B > 0, C > 0`. -/
theorem contDiff_dustyPlasmaLumpSolution (A : ℝ) {B C : ℝ} (hB : 0 < B) (hC : 0 < C)
    (p : KadomtsevPetviashvili.LumpParams) :
    ContDiff ℝ ⊤ (fun q : ℝ × ℝ × ℝ ↦ dustyPlasmaLumpSolution A B C p q.1 q.2.1 q.2.2) := by
  let L : ℝ × ℝ × ℝ → ℝ := fun q ↦
    (6 * B ^ ((1 : ℝ) / 3) / A) * KadomtsevPetviashvili.lumpSolution p q.1 q.2.1 q.2.2
  have hL : ContDiff ℝ ⊤ L :=
    contDiff_const.mul (KadomtsevPetviashvili.contDiff_lumpSolution p)
  let M : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun q ↦
    (q.1 / B ^ ((1 : ℝ) / 3), q.2.1 / (B ^ ((1 : ℝ) / 6) * C ^ ((1 : ℝ) / 2)), q.2.2)
  have hM : ContDiff ℝ ⊤ M :=
    (contDiff_fst.div_const (B ^ ((1 : ℝ) / 3))).prodMk
      (((contDiff_fst.comp contDiff_snd).div_const
        (B ^ ((1 : ℝ) / 6) * C ^ ((1 : ℝ) / 2))).prodMk (contDiff_snd.comp contDiff_snd))
  have heq : (fun q : ℝ × ℝ × ℝ ↦ dustyPlasmaLumpSolution A B C p q.1 q.2.1 q.2.2) = L ∘ M := by
    ext q
    exact dustyPlasmaLumpSolution_eq_scaled A hB hC p q.1 q.2.1 q.2.2
  rw [heq]
  exact hL.comp hM

/-! ### Cole–Hopf / Hirota Verification of the Unscaled KP-I Equation -/

private lemma partialXi_rescale (α lam mu : ℝ) {ψ : ℝ → ℝ → ℝ → ℝ}
    (hψ : ContDiff ℝ ⊤ (fun q : ℝ × ℝ × ℝ ↦ ψ q.1 q.2.1 q.2.2)) (ξ χ τ : ℝ) :
    KadomtsevPetviashvili.partialXi (fun s y t ↦ α * ψ (lam * s) (mu * y) t) ξ χ τ =
      (α * lam) * KadomtsevPetviashvili.partialXi ψ (lam * ξ) (mu * χ) τ := by
  have h1 : DifferentiableAt ℝ (fun u : ℝ ↦ ψ u (mu * χ) τ) (lam * ξ) :=
    ((hψ.comp (contDiff_id.prodMk (contDiff_const.prodMk contDiff_const))).differentiable
      (by decide)) (lam * ξ)
  have hline : HasDerivAt (fun s : ℝ ↦ lam * s) lam ξ := by
    simpa using (hasDerivAt_id ξ).const_mul lam
  have h2 := ((h1.hasDerivAt.comp ξ hline).const_mul α).deriv
  change deriv (fun s ↦ α * ψ (lam * s) (mu * χ) τ) ξ = _
  rw [show (fun s ↦ α * ψ (lam * s) (mu * χ) τ) =
      fun y ↦ α * ((fun u ↦ ψ u (mu * χ) τ) ∘ fun s ↦ lam * s) y from rfl,
    h2, KadomtsevPetviashvili.partialXi_apply]
  ring

private lemma partialChi_rescale (α lam mu : ℝ) {ψ : ℝ → ℝ → ℝ → ℝ}
    (hψ : ContDiff ℝ ⊤ (fun q : ℝ × ℝ × ℝ ↦ ψ q.1 q.2.1 q.2.2)) (ξ χ τ : ℝ) :
    KadomtsevPetviashvili.partialChi (fun s y t ↦ α * ψ (lam * s) (mu * y) t) ξ χ τ =
      (α * mu) * KadomtsevPetviashvili.partialChi ψ (lam * ξ) (mu * χ) τ := by
  have h1 : DifferentiableAt ℝ (fun v : ℝ ↦ ψ (lam * ξ) v τ) (mu * χ) :=
    ((hψ.comp (contDiff_const.prodMk (contDiff_id.prodMk contDiff_const))).differentiable
      (by decide)) (mu * χ)
  have hline : HasDerivAt (fun y : ℝ ↦ mu * y) mu χ := by
    simpa using (hasDerivAt_id χ).const_mul mu
  have h2 := ((h1.hasDerivAt.comp χ hline).const_mul α).deriv
  change deriv (fun y ↦ α * ψ (lam * ξ) (mu * y) τ) χ = _
  rw [show (fun y ↦ α * ψ (lam * ξ) (mu * y) τ) =
      fun z ↦ α * ((fun v ↦ ψ (lam * ξ) v τ) ∘ fun y ↦ mu * y) z from rfl,
    h2, KadomtsevPetviashvili.partialChi_apply]
  ring

private lemma partialTau_rescale (α lam mu : ℝ) {ψ : ℝ → ℝ → ℝ → ℝ}
    (hψ : ContDiff ℝ ⊤ (fun q : ℝ × ℝ × ℝ ↦ ψ q.1 q.2.1 q.2.2)) (ξ χ τ : ℝ) :
    KadomtsevPetviashvili.partialTau (fun s y t ↦ α * ψ (lam * s) (mu * y) t) ξ χ τ =
      α * KadomtsevPetviashvili.partialTau ψ (lam * ξ) (mu * χ) τ := by
  have h1 : DifferentiableAt ℝ (fun w : ℝ ↦ ψ (lam * ξ) (mu * χ) w) τ :=
    ((hψ.comp (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id))).differentiable
      (by decide)) τ
  rw [KadomtsevPetviashvili.partialTau_apply, (h1.hasDerivAt.const_mul α).deriv,
    KadomtsevPetviashvili.partialTau_apply]

private lemma contDiff_fderiv_dir {φ : ℝ → ℝ → ℝ → ℝ}
    (hφ : ContDiff ℝ ⊤ (fun q : ℝ × ℝ × ℝ ↦ φ q.1 q.2.1 q.2.2)) (v : ℝ × ℝ × ℝ) :
    ContDiff ℝ ⊤ (fun q : ℝ × ℝ × ℝ ↦ fderiv ℝ (fun r : ℝ × ℝ × ℝ ↦ φ r.1 r.2.1 r.2.2) q v) :=
  (hφ.fderiv_right le_top).clm_apply contDiff_const

private lemma contDiff_partialXi {φ : ℝ → ℝ → ℝ → ℝ}
    (hφ : ContDiff ℝ ⊤ (fun q : ℝ × ℝ × ℝ ↦ φ q.1 q.2.1 q.2.2)) :
    ContDiff ℝ ⊤ (fun q : ℝ × ℝ × ℝ ↦ KadomtsevPetviashvili.partialXi φ q.1 q.2.1 q.2.2) := by
  convert contDiff_fderiv_dir hφ (1, 0, 0) using 1
  ext ⟨ξ, χ, τ⟩
  have hline : HasDerivAt (fun s : ℝ ↦ (s, (χ, τ))) (1, (0, 0)) ξ :=
    (hasDerivAt_id ξ).prodMk ((hasDerivAt_const ξ χ).prodMk (hasDerivAt_const ξ τ))
  simpa [KadomtsevPetviashvili.partialXi_apply, Function.comp_def] using
    ((hφ.differentiable (by decide) (ξ, χ, τ)).hasFDerivAt.comp_hasDerivAt ξ hline).deriv

private lemma contDiff_partialChi {φ : ℝ → ℝ → ℝ → ℝ}
    (hφ : ContDiff ℝ ⊤ (fun q : ℝ × ℝ × ℝ ↦ φ q.1 q.2.1 q.2.2)) :
    ContDiff ℝ ⊤ (fun q : ℝ × ℝ × ℝ ↦ KadomtsevPetviashvili.partialChi φ q.1 q.2.1 q.2.2) := by
  convert contDiff_fderiv_dir hφ (0, 1, 0) using 1
  ext ⟨ξ, χ, τ⟩
  have hline : HasDerivAt (fun y : ℝ ↦ (ξ, (y, τ))) (0, (1, 0)) χ :=
    (hasDerivAt_const χ ξ).prodMk ((hasDerivAt_id χ).prodMk (hasDerivAt_const χ τ))
  simpa [KadomtsevPetviashvili.partialChi_apply, Function.comp_def] using
    ((hφ.differentiable (by decide) (ξ, χ, τ)).hasFDerivAt.comp_hasDerivAt χ hline).deriv

private lemma contDiff_partialTau {φ : ℝ → ℝ → ℝ → ℝ}
    (hφ : ContDiff ℝ ⊤ (fun q : ℝ × ℝ × ℝ ↦ φ q.1 q.2.1 q.2.2)) :
    ContDiff ℝ ⊤ (fun q : ℝ × ℝ × ℝ ↦ KadomtsevPetviashvili.partialTau φ q.1 q.2.1 q.2.2) := by
  convert contDiff_fderiv_dir hφ (0, 0, 1) using 1
  ext ⟨ξ, χ, τ⟩
  have hline : HasDerivAt (fun t : ℝ ↦ (ξ, (χ, t))) (0, (0, 1)) τ :=
    (hasDerivAt_const τ ξ).prodMk ((hasDerivAt_const τ χ).prodMk (hasDerivAt_id τ))
  simpa [KadomtsevPetviashvili.partialTau_apply, Function.comp_def] using
    ((hφ.differentiable (by decide) (ξ, χ, τ)).hasFDerivAt.comp_hasDerivAt τ hline).deriv

/-- Main unscaled KP-I lump soliton theorem: for `A ≠ 0`, `B > 0`, `C > 0`, and every
`p : KadomtsevPetviashvili.LumpParams`, `dustyPlasmaLumpSolution A B C p` solves the unscaled
dusty-plasma KP equation (Eq. (4.21)) identically on `ℝ³`. -/
theorem dustyPlasmaLumpSolution_solves_kp {A B C : ℝ} (hA : A ≠ 0) (hB : 0 < B) (hC : 0 < C)
    (p : KadomtsevPetviashvili.LumpParams) (ξ χ τ : ℝ) :
    plasmaKpResidual A B C (dustyPlasmaLumpSolution A B C p) ξ χ τ = 0 := by
  let α : ℝ := 6 * B ^ ((1 : ℝ) / 3) / A
  let lam : ℝ := (B ^ ((1 : ℝ) / 3))⁻¹
  let mu : ℝ := (B ^ ((1 : ℝ) / 6) * C ^ ((1 : ℝ) / 2))⁻¹
  let ψ : ℝ → ℝ → ℝ → ℝ := KadomtsevPetviashvili.lumpSolution p
  let Φ : ℝ → ℝ → ℝ → ℝ := fun s y t ↦ α * ψ (lam * s) (mu * y) t
  have hΦeq : dustyPlasmaLumpSolution A B C p = Φ := by
    ext s y t; rw [dustyPlasmaLumpSolution_eq_scaled A hB hC p s y t]
    simp [Φ, α, lam, mu, ψ, div_eq_mul_inv, mul_comm]
  rw [hΦeq]
  have hψ0 : ContDiff ℝ ⊤ (fun q : ℝ × ℝ × ℝ ↦ ψ q.1 q.2.1 q.2.2) :=
    KadomtsevPetviashvili.contDiff_lumpSolution p
  have hψx1 := contDiff_partialXi hψ0
  have hψx2 := contDiff_partialXi hψx1
  have hψx3 := contDiff_partialXi hψx2
  have hψy1 := contDiff_partialChi hψ0
  have hψt1 := contDiff_partialTau hψ0
  have hΦx1 : KadomtsevPetviashvili.partialXi Φ =
      fun s y t ↦ (α * lam) * KadomtsevPetviashvili.partialXi ψ (lam * s) (mu * y) t :=
    funext fun s ↦ funext fun y ↦ funext fun t ↦ partialXi_rescale α lam mu hψ0 s y t
  have hΦx2 : KadomtsevPetviashvili.partialXi (KadomtsevPetviashvili.partialXi Φ) =
      fun s y t ↦ (α * lam ^ 2) * KadomtsevPetviashvili.partialXi
        (KadomtsevPetviashvili.partialXi ψ) (lam * s) (mu * y) t := by
    ext s y t; rw [hΦx1, partialXi_rescale (α * lam) lam mu hψx1 s y t]; ring
  have hΦx3 : KadomtsevPetviashvili.partialXi
      (KadomtsevPetviashvili.partialXi (KadomtsevPetviashvili.partialXi Φ)) =
      fun s y t ↦ (α * lam ^ 3) * KadomtsevPetviashvili.partialXi
        (KadomtsevPetviashvili.partialXi (KadomtsevPetviashvili.partialXi ψ))
          (lam * s) (mu * y) t := by
    ext s y t; rw [hΦx2, partialXi_rescale (α * lam ^ 2) lam mu hψx2 s y t]; ring
  have hΦy1 : KadomtsevPetviashvili.partialChi Φ =
      fun s y t ↦ (α * mu) * KadomtsevPetviashvili.partialChi ψ (lam * s) (mu * y) t :=
    funext fun s ↦ funext fun y ↦ funext fun t ↦ partialChi_rescale α lam mu hψ0 s y t
  have hΦy2 : KadomtsevPetviashvili.partialChi (KadomtsevPetviashvili.partialChi Φ) =
      fun s y t ↦ (α * mu ^ 2) * KadomtsevPetviashvili.partialChi
        (KadomtsevPetviashvili.partialChi ψ) (lam * s) (mu * y) t := by
    ext s y t; rw [hΦy1, partialChi_rescale (α * mu) lam mu hψy1 s y t]; ring
  have hΦt1 : KadomtsevPetviashvili.partialTau Φ =
      fun s y t ↦ α * KadomtsevPetviashvili.partialTau ψ (lam * s) (mu * y) t :=
    funext fun s ↦ funext fun y ↦ funext fun t ↦ partialTau_rescale α lam mu hψ0 s y t
  have hB13 : B ^ ((1 : ℝ) / 3) ≠ 0 := (Real.rpow_pos_of_pos hB _).ne'
  have hB16 : B ^ ((1 : ℝ) / 6) ≠ 0 := (Real.rpow_pos_of_pos hB _).ne'
  have hC12 : C ^ ((1 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hC _).ne'
  have hAnonlin : A * α ^ 2 * lam = α * 6 := by simp only [α, lam]; field_simp
  have hBlam3 : B * (α * lam ^ 3) = α := by
    simp only [lam]; rw [inv_pow, rpow_one_third_cube hB]; field_simp
  have hCmu2 : C * (α * mu ^ 2) = α * lam := by
    simp only [lam, mu]
    rw [inv_pow, mul_pow, rpow_one_sixth_sq hB, rpow_one_half_sq hC]; field_simp
  let G : ℝ → ℝ → ℝ → ℝ := fun u v w ↦
    KadomtsevPetviashvili.partialTau ψ u v w +
      6 * ψ u v w * KadomtsevPetviashvili.partialXi ψ u v w +
      KadomtsevPetviashvili.partialXi
        (KadomtsevPetviashvili.partialXi (KadomtsevPetviashvili.partialXi ψ)) u v w
  have hflux : (fun s y t ↦ KadomtsevPetviashvili.partialTau Φ s y t +
      A * Φ s y t * KadomtsevPetviashvili.partialXi Φ s y t +
      B * KadomtsevPetviashvili.partialXi
        (KadomtsevPetviashvili.partialXi (KadomtsevPetviashvili.partialXi Φ)) s y t) =
      fun s y t ↦ α * G (lam * s) (mu * y) t := by
    ext s y t; rw [hΦt1, hΦx3, hΦx1]; dsimp only [Φ, G]
    calc α * KadomtsevPetviashvili.partialTau ψ (lam * s) (mu * y) t +
          A * (α * ψ (lam * s) (mu * y) t) *
            ((α * lam) * KadomtsevPetviashvili.partialXi ψ (lam * s) (mu * y) t) +
          B * ((α * lam ^ 3) * KadomtsevPetviashvili.partialXi
            (KadomtsevPetviashvili.partialXi (KadomtsevPetviashvili.partialXi ψ))
              (lam * s) (mu * y) t)
        = α * KadomtsevPetviashvili.partialTau ψ (lam * s) (mu * y) t +
            (A * α ^ 2 * lam) * ψ (lam * s) (mu * y) t *
              KadomtsevPetviashvili.partialXi ψ (lam * s) (mu * y) t +
            (B * (α * lam ^ 3)) * KadomtsevPetviashvili.partialXi
              (KadomtsevPetviashvili.partialXi (KadomtsevPetviashvili.partialXi ψ))
                (lam * s) (mu * y) t := by ring
      _ = α * G (lam * s) (mu * y) t := by rw [hAnonlin, hBlam3]; dsimp only [G]; ring
  have hinner : ContDiff ℝ ⊤ (fun q : ℝ × ℝ × ℝ ↦ G q.1 q.2.1 q.2.2) :=
    (hψt1.add ((contDiff_const.mul hψ0).mul hψx1)).add hψx3
  rw [plasmaKpResidual_apply, hflux, partialXi_rescale α lam mu hinner ξ χ τ, hΦy2]
  dsimp only [G]
  calc (α * lam) * KadomtsevPetviashvili.partialXi (fun s y t ↦
          KadomtsevPetviashvili.partialTau ψ s y t +
            6 * ψ s y t * KadomtsevPetviashvili.partialXi ψ s y t +
            KadomtsevPetviashvili.partialXi
              (KadomtsevPetviashvili.partialXi (KadomtsevPetviashvili.partialXi ψ)) s y t)
          (lam * ξ) (mu * χ) τ -
        C * ((α * mu ^ 2) * KadomtsevPetviashvili.partialChi
          (KadomtsevPetviashvili.partialChi ψ) (lam * ξ) (mu * χ) τ)
      = (α * lam) * KadomtsevPetviashvili.kpResidual 1 ψ (lam * ξ) (mu * χ) τ := by
        rw [← mul_assoc C, hCmu2, KadomtsevPetviashvili.kpResidual_apply]
        ring
    _ = 0 := by rw [KadomtsevPetviashvili.kpResidual_lumpSolution p (lam * ξ) (mu * χ) τ, mul_zero]

/-- Exact peak amplitude of `dustyPlasmaLumpSolution A B C p` along its moving center
`g(ξ, χ, τ) = 0, h(ξ, χ, τ) = 0`. -/
theorem dustyPlasmaLumpSolution_center (A : ℝ) {B C : ℝ} (hB : 0 < B) (hC : 0 < C)
    (p : KadomtsevPetviashvili.LumpParams) {ξ χ τ : ℝ}
    (hg : dustyPlasmaLumpG B C p ξ χ τ = 0) (hh : dustyPlasmaLumpH B C p ξ χ τ = 0) :
    dustyPlasmaLumpSolution A B C p ξ χ τ =
      (6 * B ^ ((1 : ℝ) / 3) / A) *
        (4 * (p.d₁ * p.d₆ - p.d₂ * p.d₅) ^ 2 / (3 * (p.d₁ ^ 2 + p.d₅ ^ 2) ^ 2)) := by
  rw [dustyPlasmaLumpG_eq hB hC] at hg
  rw [dustyPlasmaLumpH_eq hB hC] at hh
  rw [dustyPlasmaLumpSolution_eq_scaled A hB hC p ξ χ τ,
    KadomtsevPetviashvili.lumpSolution_center p hg hh]
  rfl

/-- Spatial localization in all planar directions: for every fixed time `τ` and `B > 0, C > 0`,
`dustyPlasmaLumpSolution A B C p ξ χ τ → 0` as `(ξ, χ) → Filter.cocompact (ℝ × ℝ)`. -/
theorem tendsto_dustyPlasmaLumpSolution_zero (A : ℝ) {B C : ℝ} (hB : 0 < B) (hC : 0 < C)
    (p : KadomtsevPetviashvili.LumpParams) (τ : ℝ) :
    Filter.Tendsto (fun q : ℝ × ℝ ↦ dustyPlasmaLumpSolution A B C p q.1 q.2 τ)
      (Filter.cocompact (ℝ × ℝ)) (nhds 0) := by
  have heq : (fun q : ℝ × ℝ ↦ dustyPlasmaLumpSolution A B C p q.1 q.2 τ) =
      fun q : ℝ × ℝ ↦ (6 * B ^ ((1 : ℝ) / 3) / A) *
        KadomtsevPetviashvili.lumpSolution p
          (q.1 / B ^ ((1 : ℝ) / 3)) (q.2 / (B ^ ((1 : ℝ) / 6) * C ^ ((1 : ℝ) / 2))) τ :=
    funext fun q ↦ dustyPlasmaLumpSolution_eq_scaled A hB hC p q.1 q.2 τ
  rw [heq]
  have hB13 : B ^ ((1 : ℝ) / 3) ≠ 0 := (Real.rpow_pos_of_pos hB _).ne'
  have hBC : B ^ ((1 : ℝ) / 6) * C ^ ((1 : ℝ) / 2) ≠ 0 :=
    mul_ne_zero (Real.rpow_pos_of_pos hB _).ne' (Real.rpow_pos_of_pos hC _).ne'
  let he : ℝ × ℝ ≃ₜ ℝ × ℝ :=
    { toFun := fun q ↦ (q.1 / B ^ ((1 : ℝ) / 3), q.2 / (B ^ ((1 : ℝ) / 6) * C ^ ((1 : ℝ) / 2)))
      invFun := fun r ↦ (r.1 * B ^ ((1 : ℝ) / 3), r.2 * (B ^ ((1 : ℝ) / 6) * C ^ ((1 : ℝ) / 2)))
      left_inv := fun ⟨x, y⟩ ↦ Prod.ext (div_mul_cancel₀ x hB13) (div_mul_cancel₀ y hBC)
      right_inv := fun ⟨x, y⟩ ↦
        Prod.ext (mul_div_cancel_right₀ x hB13) (mul_div_cancel_right₀ y hBC)
      continuous_toFun := (continuous_fst.div_const _).prodMk (continuous_snd.div_const _)
      continuous_invFun :=
        (continuous_fst.mul continuous_const).prodMk (continuous_snd.mul continuous_const) }
  have hmap : Filter.Tendsto (⇑he)
      (Filter.cocompact (ℝ × ℝ)) (Filter.cocompact (ℝ × ℝ)) := by
    rw [Filter.Tendsto, he.map_cocompact]
  have hmul : Filter.Tendsto
      (fun x : ℝ × ℝ ↦ (6 * B ^ ((1 : ℝ) / 3) / A) *
        KadomtsevPetviashvili.lumpSolution p (he x).1 (he x).2 τ)
      (Filter.cocompact (ℝ × ℝ)) (nhds 0) := by
    simpa only [Function.comp_def, mul_zero] using
      (tendsto_const_nhds (x := 6 * B ^ ((1 : ℝ) / 3) / A)).mul
        ((KadomtsevPetviashvili.tendsto_lumpSolution_zero p τ).comp hmap)
  exact hmul

/-! ### Particular Parameter Values: Sets 1, 2, and 3 (Eqs. (5.15)–(5.27)) -/

/-- Parameter Set 1: `d₁ = 1, d₂ = a, d₄ = c, d₅ = 0, d₆ = b, d₈ = d` (`b ≠ 0`). -/
def set1LumpParams (a b c d : ℝ) (hb : b ≠ 0) : KadomtsevPetviashvili.LumpParams where
  d₁ := 1; d₂ := a; d₄ := c; d₅ := 0; d₆ := b; d₈ := d
  detNonzero := by simpa using hb

/-- Phase coordinate `g` for Parameter Set 1 (Eq. (5.15)). -/
noncomputable def set1LumpG (B C a b c ξ χ τ : ℝ) : ℝ :=
  ξ / B ^ ((1 : ℝ) / 3) + a * χ / (B ^ ((1 : ℝ) / 6) * C ^ ((1 : ℝ) / 2)) +
    (a ^ 2 - b ^ 2) * τ + c

/-- Phase coordinate `h` for Parameter Set 1 (Eq. (5.16)). -/
noncomputable def set1LumpH (B C a b d χ τ : ℝ) : ℝ :=
  b * χ / (B ^ ((1 : ℝ) / 6) * C ^ ((1 : ℝ) / 2)) + 2 * a * b * τ + d

/-- Hirota tau-function `f` for Parameter Set 1 (Eq. (5.17)). -/
noncomputable def set1LumpTau (B C a b c d ξ χ τ : ℝ) : ℝ :=
  (set1LumpG B C a b c ξ χ τ) ^ 2 + (set1LumpH B C a b d χ τ) ^ 2 + 3 / b ^ 2

/-- Explicit rational lump waveform for Parameter Set 1 (Eq. (5.18)). -/
noncomputable def set1LumpSolution (A B C a b c d ξ χ τ : ℝ) : ℝ :=
  4 * (6 * B ^ ((1 : ℝ) / 3) / A) *
    ((-(set1LumpG B C a b c ξ χ τ) ^ 2 + (set1LumpH B C a b d χ τ) ^ 2 + 3 / b ^ 2) /
      ((set1LumpG B C a b c ξ χ τ) ^ 2 + (set1LumpH B C a b d χ τ) ^ 2 + 3 / b ^ 2) ^ 2)

/-- Centered Parameter Set 1 lump waveform (`c = d = 0`, Eq. (5.19)). -/
noncomputable def set1LumpSolutionCentered (A B C a b ξ χ τ : ℝ) : ℝ :=
  4 * (6 * B ^ ((1 : ℝ) / 3) / A) *
    ((-(ξ / B ^ ((1 : ℝ) / 3) + a * χ / (B ^ ((1 : ℝ) / 6) * C ^ ((1 : ℝ) / 2)) +
        (a ^ 2 - b ^ 2) * τ) ^ 2 +
      b ^ 2 * (χ / (B ^ ((1 : ℝ) / 6) * C ^ ((1 : ℝ) / 2)) + 2 * a * τ) ^ 2 + 3 / b ^ 2) /
      ((ξ / B ^ ((1 : ℝ) / 3) + a * χ / (B ^ ((1 : ℝ) / 6) * C ^ ((1 : ℝ) / 2)) +
          (a ^ 2 - b ^ 2) * τ) ^ 2 +
        b ^ 2 * (χ / (B ^ ((1 : ℝ) / 6) * C ^ ((1 : ℝ) / 2)) + 2 * a * τ) ^ 2 + 3 / b ^ 2) ^ 2)

private lemma lumpParams_d3_eq (p : KadomtsevPetviashvili.LumpParams) :
    p.d₃ = (p.d₁ * p.d₂ ^ 2 - p.d₁ * p.d₆ ^ 2 + 2 * p.d₂ * p.d₅ * p.d₆) / (p.d₁ ^ 2 + p.d₅ ^ 2) :=
  rfl

private lemma lumpParams_d7_eq (p : KadomtsevPetviashvili.LumpParams) :
    p.d₇ = (2 * p.d₁ * p.d₂ * p.d₆ - p.d₂ ^ 2 * p.d₅ + p.d₅ * p.d₆ ^ 2) / (p.d₁ ^ 2 + p.d₅ ^ 2) :=
  rfl

private lemma lumpParams_d9_eq (p : KadomtsevPetviashvili.LumpParams) :
    p.d₉ = 3 * (p.d₁ ^ 2 + p.d₅ ^ 2) ^ 3 / (p.d₁ * p.d₆ - p.d₂ * p.d₅) ^ 2 := rfl

/-- Specialization of `dustyPlasmaLumpSolution` to Parameter Set 1 (Eq. (5.18)). -/
theorem dustyPlasmaLumpSolution_set1 (A : ℝ) {B C : ℝ} (hB : 0 < B) (hC : 0 < C)
    (a b c d : ℝ) (hb : b ≠ 0) (ξ χ τ : ℝ) :
    dustyPlasmaLumpSolution A B C (set1LumpParams a b c d hb) ξ χ τ =
      set1LumpSolution A B C a b c d ξ χ τ := by
  have hg : dustyPlasmaLumpG B C (set1LumpParams a b c d hb) ξ χ τ = set1LumpG B C a b c ξ χ τ := by
    rw [dustyPlasmaLumpG_eq_scaled hB hC, lumpParams_d3_eq]
    dsimp only [set1LumpParams]; unfold set1LumpG; ring
  have hh : dustyPlasmaLumpH B C (set1LumpParams a b c d hb) ξ χ τ = set1LumpH B C a b d χ τ := by
    rw [dustyPlasmaLumpH_eq_scaled hB hC, lumpParams_d7_eq]
    dsimp only [set1LumpParams]; unfold set1LumpH; ring
  have hf : dustyPlasmaLumpTau B C (set1LumpParams a b c d hb) ξ χ τ =
      set1LumpTau B C a b c d ξ χ τ := by
    rw [dustyPlasmaLumpTau_eq_sum_sq hB hC, hg, hh, lumpParams_d9_eq]
    dsimp only [set1LumpParams]; unfold set1LumpTau; ring
  unfold dustyPlasmaLumpSolution set1LumpSolution
  rw [hg, hh, hf]; dsimp only [set1LumpParams]; unfold set1LumpTau; ring

/-- Specialization of `dustyPlasmaLumpSolution` to centered Parameter Set 1 (`c = d = 0`,
Eq. (5.19)). -/
theorem dustyPlasmaLumpSolution_set1_centered (A : ℝ) {B C : ℝ} (hB : 0 < B) (hC : 0 < C)
    (a b : ℝ) (hb : b ≠ 0) (ξ χ τ : ℝ) :
    dustyPlasmaLumpSolution A B C (set1LumpParams a b 0 0 hb) ξ χ τ =
      set1LumpSolutionCentered A B C a b ξ χ τ := by
  rw [dustyPlasmaLumpSolution_set1 A hB hC a b 0 0 hb ξ χ τ]
  unfold set1LumpSolution set1LumpSolutionCentered set1LumpG set1LumpH; ring

/-- Origin value of the centered Parameter Set 1 lump solution at `(ξ, χ, τ) = (0, 0, 0)`. -/
theorem set1LumpSolutionCentered_origin {A B C a b : ℝ} (hb : b ≠ 0) :
    set1LumpSolutionCentered A B C a b 0 0 0 = 8 * B ^ ((1 : ℝ) / 3) * b ^ 2 / A := by
  unfold set1LumpSolutionCentered
  simp only [zero_div, add_zero, zero_add, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, mul_zero, neg_zero]
  field_simp; ring

/-- Parameter Set 2: `d₁ = 1, d₂ = 2, d₄ = 0, d₅ = 1, d₆ = -1, d₈ = 0`. -/
def set2LumpParams : KadomtsevPetviashvili.LumpParams where
  d₁ := 1; d₂ := 2; d₄ := 0; d₅ := 1; d₆ := -1; d₈ := 0
  detNonzero := by norm_num

/-- Phase coordinate `g` for Parameter Set 2 (Eq. (5.20)). -/
noncomputable def set2LumpG (B C ξ χ τ : ℝ) : ℝ :=
  ξ / B ^ ((1 : ℝ) / 3) + 2 * χ / (B ^ ((1 : ℝ) / 6) * C ^ ((1 : ℝ) / 2)) - 1 / 2 * τ

/-- Phase coordinate `h` for Parameter Set 2 (Eq. (5.21)). -/
noncomputable def set2LumpH (B C ξ χ τ : ℝ) : ℝ :=
  ξ / B ^ ((1 : ℝ) / 3) - χ / (B ^ ((1 : ℝ) / 6) * C ^ ((1 : ℝ) / 2)) - 7 / 2 * τ

/-- Expanded Hirota tau-function `f` for Parameter Set 2 (Eq. (5.22)). -/
noncomputable def set2LumpTau (B C ξ χ τ : ℝ) : ℝ :=
  25 / 2 * τ ^ 2 - 8 * (ξ * τ / B ^ ((1 : ℝ) / 3)) +
    5 * (χ * τ / (B ^ ((1 : ℝ) / 6) * C ^ ((1 : ℝ) / 2))) +
    2 * (ξ ^ 2 / B ^ ((2 : ℝ) / 3)) + 5 * (χ ^ 2 / (B ^ ((1 : ℝ) / 3) * C)) +
    2 * (ξ * χ / (B ^ ((1 : ℝ) / 2) * C ^ ((1 : ℝ) / 2))) + 8 / 3

/-- Explicit rational lump waveform for Parameter Set 2 (Eq. (5.23)). -/
noncomputable def set2LumpSolution (A B C ξ χ τ : ℝ) : ℝ :=
  48 * (6 * B ^ ((1 : ℝ) / 3) / A) *
    ((-21 * τ ^ 2 + 48 * (ξ * τ / B ^ ((1 : ℝ) / 3)) +
        78 * (χ * τ / (B ^ ((1 : ℝ) / 6) * C ^ ((1 : ℝ) / 2))) -
        12 * (ξ ^ 2 / B ^ ((2 : ℝ) / 3)) + 24 * (χ ^ 2 / (B ^ ((1 : ℝ) / 3) * C)) -
        12 * (ξ * χ / (B ^ ((1 : ℝ) / 2) * C ^ ((1 : ℝ) / 2))) + 16) /
      (75 * τ ^ 2 - 48 * (ξ * τ / B ^ ((1 : ℝ) / 3)) +
        30 * (χ * τ / (B ^ ((1 : ℝ) / 6) * C ^ ((1 : ℝ) / 2))) +
        12 * (ξ ^ 2 / B ^ ((2 : ℝ) / 3)) + 30 * (χ ^ 2 / (B ^ ((1 : ℝ) / 3) * C)) +
        12 * (ξ * χ / (B ^ ((1 : ℝ) / 2) * C ^ ((1 : ℝ) / 2))) + 16) ^ 2)

private lemma dustyPlasmaLumpG_set2 {B C : ℝ} (hB : 0 < B) (hC : 0 < C) (ξ χ τ : ℝ) :
    dustyPlasmaLumpG B C set2LumpParams ξ χ τ = set2LumpG B C ξ χ τ := by
  rw [dustyPlasmaLumpG_eq_scaled hB hC, lumpParams_d3_eq]
  dsimp only [set2LumpParams]; unfold set2LumpG; ring

private lemma dustyPlasmaLumpH_set2 {B C : ℝ} (hB : 0 < B) (hC : 0 < C) (ξ χ τ : ℝ) :
    dustyPlasmaLumpH B C set2LumpParams ξ χ τ = set2LumpH B C ξ χ τ := by
  rw [dustyPlasmaLumpH_eq_scaled hB hC, lumpParams_d7_eq]
  dsimp only [set2LumpParams]; unfold set2LumpH; ring

private lemma dustyPlasmaLumpTau_set2 {B C : ℝ} (hB : 0 < B) (hC : 0 < C) (ξ χ τ : ℝ) :
    dustyPlasmaLumpTau B C set2LumpParams ξ χ τ = set2LumpTau B C ξ χ τ := by
  obtain ⟨hX2, hY2, hXY⟩ := scaled_quad_identities hB hC ξ χ
  rw [dustyPlasmaLumpTau_eq_sum_sq hB hC, dustyPlasmaLumpG_set2 hB hC, dustyPlasmaLumpH_set2 hB hC,
    lumpParams_d9_eq]
  dsimp only [set2LumpParams]; unfold set2LumpG set2LumpH set2LumpTau
  rw [hX2, hY2, hXY]; ring

/-- Specialization of `dustyPlasmaLumpSolution` to Parameter Set 2 (Eq. (5.23)). -/
theorem dustyPlasmaLumpSolution_set2 (A : ℝ) {B C : ℝ} (hB : 0 < B) (hC : 0 < C) (ξ χ τ : ℝ) :
    dustyPlasmaLumpSolution A B C set2LumpParams ξ χ τ = set2LumpSolution A B C ξ χ τ := by
  obtain ⟨hX2, hY2, hXY⟩ := scaled_quad_identities hB hC ξ χ
  unfold dustyPlasmaLumpSolution
  rw [dustyPlasmaLumpG_set2 hB hC, dustyPlasmaLumpH_set2 hB hC, dustyPlasmaLumpTau_set2 hB hC]
  unfold set2LumpParams set2LumpG set2LumpH set2LumpTau set2LumpSolution
  dsimp only
  rw [show ξ * τ / B ^ ((1 : ℝ) / 3) = (ξ / B ^ ((1 : ℝ) / 3)) * τ by ring,
    show χ * τ / (B ^ ((1 : ℝ) / 6) * C ^ ((1 : ℝ) / 2)) =
      (χ / (B ^ ((1 : ℝ) / 6) * C ^ ((1 : ℝ) / 2))) * τ by ring,
    show 2 * χ / (B ^ ((1 : ℝ) / 6) * C ^ ((1 : ℝ) / 2)) =
      2 * (χ / (B ^ ((1 : ℝ) / 6) * C ^ ((1 : ℝ) / 2))) by ring, hX2, hY2, hXY]
  generalize ξ / B ^ ((1 : ℝ) / 3) = X
  generalize χ / (B ^ ((1 : ℝ) / 6) * C ^ ((1 : ℝ) / 2)) = Y
  let f := 25 / 2 * τ ^ 2 - 8 * (X * τ) + 5 * (Y * τ) + 2 * X ^ 2 + 5 * Y ^ 2 +
    2 * (X * Y) + 8 / 3
  have hf_ne : f ≠ 0 := by
    have hsq : f = (X + 2 * Y - 1 / 2 * τ) ^ 2 + (X - Y - 7 / 2 * τ) ^ 2 + 8 / 3 := by
      dsimp only [f]; ring
    linarith [sq_nonneg (X + 2 * Y - 1 / 2 * τ), sq_nonneg (X - Y - 7 / 2 * τ)]
  have hden : 75 * τ ^ 2 - 48 * (X * τ) + 30 * (Y * τ) + 12 * X ^ 2 + 30 * Y ^ 2 +
      12 * (X * Y) + 16 = 6 * f := by dsimp only [f]; ring
  have hnum : -21 * τ ^ 2 + 48 * (X * τ) + 78 * (Y * τ) - 12 * X ^ 2 + 24 * Y ^ 2 -
      12 * (X * Y) + 16 = 3 * ((1 ^ 2 + 1 ^ 2) * f -
        2 * (1 * (X + 2 * Y - 1 / 2 * τ) + 1 * (X - Y - 7 / 2 * τ)) ^ 2) := by
    dsimp only [f]; ring
  rw [hden, hnum]
  change 4 * (6 * B ^ ((1 : ℝ) / 3) / A) * (_ / f ^ 2) =
    48 * (6 * B ^ ((1 : ℝ) / 3) / A) * ((3 * _) / (6 * f) ^ 2)
  field_simp; ring

/-- Origin value of the Parameter Set 2 lump solution at `(ξ, χ, τ) = (0, 0, 0)`. -/
theorem set2LumpSolution_origin (A B C : ℝ) :
    set2LumpSolution A B C 0 0 0 = 18 * B ^ ((1 : ℝ) / 3) / A := by
  unfold set2LumpSolution; ring

/-- Parameter Set 3: `d₁ = 1, d₂ = -2, d₄ = 0, d₅ = -2, d₆ = 1, d₈ = 0`. -/
def set3LumpParams : KadomtsevPetviashvili.LumpParams where
  d₁ := 1; d₂ := -2; d₄ := 0; d₅ := -2; d₆ := 1; d₈ := 0
  detNonzero := by norm_num

/-- Phase coordinate `g` for Parameter Set 3 (Eq. (5.24)). -/
noncomputable def set3LumpG (B C ξ χ τ : ℝ) : ℝ :=
  ξ / B ^ ((1 : ℝ) / 3) - 2 * χ / (B ^ ((1 : ℝ) / 6) * C ^ ((1 : ℝ) / 2)) + 11 / 5 * τ

/-- Phase coordinate `h` for Parameter Set 3 (Eq. (5.25)). -/
noncomputable def set3LumpH (B C ξ χ τ : ℝ) : ℝ :=
  -2 * ξ / B ^ ((1 : ℝ) / 3) + χ / (B ^ ((1 : ℝ) / 6) * C ^ ((1 : ℝ) / 2)) + 2 / 5 * τ

/-- Expanded Hirota tau-function `f` for Parameter Set 3 (Eq. (5.26)). -/
noncomputable def set3LumpTau (B C ξ χ τ : ℝ) : ℝ :=
  5 * ξ ^ 2 / B ^ ((2 : ℝ) / 3) + 5 * χ ^ 2 / (B ^ ((1 : ℝ) / 3) * C) + 5 * τ ^ 2 -
    8 * ξ * χ / (B ^ ((1 : ℝ) / 2) * C ^ ((1 : ℝ) / 2)) -
    8 * χ * τ / (B ^ ((1 : ℝ) / 6) * C ^ ((1 : ℝ) / 2)) +
    14 / 5 * (ξ * τ / B ^ ((1 : ℝ) / 3)) + 125 / 3

/-- Explicit rational lump waveform for Parameter Set 3 (Eq. (5.27)). -/
noncomputable def set3LumpSolution (A B C ξ χ τ : ℝ) : ℝ :=
  12 * (6 * B ^ ((1 : ℝ) / 3) / A) *
    ((1581 * τ ^ 2 - 1875 * ξ ^ 2 / B ^ ((2 : ℝ) / 3) -
        525 * χ ^ 2 / (B ^ ((1 : ℝ) / 3) * C) +
        3000 * ξ * χ / (B ^ ((1 : ℝ) / 2) * C ^ ((1 : ℝ) / 2)) -
        1320 * χ * τ / (B ^ ((1 : ℝ) / 6) * C ^ ((1 : ℝ) / 2)) -
        1050 * ξ * τ / B ^ ((1 : ℝ) / 3) + 15625) /
      (75 * ξ ^ 2 / B ^ ((2 : ℝ) / 3) + 75 * χ ^ 2 / (B ^ ((1 : ℝ) / 3) * C) + 75 * τ ^ 2 -
        120 * ξ * χ / (B ^ ((1 : ℝ) / 2) * C ^ ((1 : ℝ) / 2)) -
        120 * χ * τ / (B ^ ((1 : ℝ) / 6) * C ^ ((1 : ℝ) / 2)) +
        42 * ξ * τ / B ^ ((1 : ℝ) / 3) + 625) ^ 2)

private lemma dustyPlasmaLumpG_set3 {B C : ℝ} (hB : 0 < B) (hC : 0 < C) (ξ χ τ : ℝ) :
    dustyPlasmaLumpG B C set3LumpParams ξ χ τ = set3LumpG B C ξ χ τ := by
  rw [dustyPlasmaLumpG_eq_scaled hB hC, lumpParams_d3_eq]
  dsimp only [set3LumpParams]; unfold set3LumpG; ring

private lemma dustyPlasmaLumpH_set3 {B C : ℝ} (hB : 0 < B) (hC : 0 < C) (ξ χ τ : ℝ) :
    dustyPlasmaLumpH B C set3LumpParams ξ χ τ = set3LumpH B C ξ χ τ := by
  rw [dustyPlasmaLumpH_eq_scaled hB hC, lumpParams_d7_eq]
  dsimp only [set3LumpParams]; unfold set3LumpH; ring

private lemma dustyPlasmaLumpTau_set3 {B C : ℝ} (hB : 0 < B) (hC : 0 < C) (ξ χ τ : ℝ) :
    dustyPlasmaLumpTau B C set3LumpParams ξ χ τ = set3LumpTau B C ξ χ τ := by
  obtain ⟨hX2, hY2, _⟩ := scaled_quad_identities hB hC ξ χ
  rw [dustyPlasmaLumpTau_eq_sum_sq hB hC, dustyPlasmaLumpG_set3 hB hC, dustyPlasmaLumpH_set3 hB hC,
    lumpParams_d9_eq]
  dsimp only [set3LumpParams]; unfold set3LumpG set3LumpH set3LumpTau
  simp only [mul_div_assoc, hX2, hY2]; rw [← rpow_one_third_mul_one_sixth hB]; ring

/-- Specialization of `dustyPlasmaLumpSolution` to Parameter Set 3 (Eq. (5.27)). -/
theorem dustyPlasmaLumpSolution_set3 (A : ℝ) {B C : ℝ} (hB : 0 < B) (hC : 0 < C) (ξ χ τ : ℝ) :
    dustyPlasmaLumpSolution A B C set3LumpParams ξ χ τ = set3LumpSolution A B C ξ χ τ := by
  obtain ⟨hX2, hY2, hXY⟩ := scaled_quad_identities hB hC ξ χ
  unfold dustyPlasmaLumpSolution
  rw [dustyPlasmaLumpG_set3 hB hC, dustyPlasmaLumpH_set3 hB hC, dustyPlasmaLumpTau_set3 hB hC]
  unfold set3LumpParams set3LumpG set3LumpH set3LumpTau set3LumpSolution
  dsimp only
  let B13 := B ^ ((1 : ℝ) / 3)
  let BC := B ^ ((1 : ℝ) / 6) * C ^ ((1 : ℝ) / 2)
  have hdiv12 : ∀ a : ℝ, a * ξ * χ / (B ^ ((1 : ℝ) / 2) * C ^ ((1 : ℝ) / 2)) =
      a * ((ξ / B13) * (χ / BC)) := fun a ↦ by rw [mul_assoc a, mul_div_assoc, hXY]
  simp only [mul_div_assoc, hX2, hY2, hdiv12]
  have hxt : ∀ a : ℝ, a * ξ * (τ / B ^ ((1 : ℝ) / 3)) = a * ((ξ / B13) * τ) := fun a ↦ by ring
  have hyt : ∀ a : ℝ, a * χ * (τ / (B ^ ((1 : ℝ) / 6) * C ^ ((1 : ℝ) / 2))) =
      a * ((χ / BC) * τ) := fun a ↦ by ring
  rw [hxt 1050, hxt 42, hyt 8, hyt 1320, hyt 120,
    show ξ * (τ / B ^ ((1 : ℝ) / 3)) = (ξ / B13) * τ by ring]
  generalize ξ / B13 = X
  generalize χ / BC = Y
  let f := 5 * X ^ 2 + 5 * Y ^ 2 + 5 * τ ^ 2 - 8 * (X * Y) - 8 * (Y * τ) +
    14 / 5 * (X * τ) + 125 / 3
  have hf_ne : f ≠ 0 := by
    have hsq : f = (X - 2 * Y + 11 / 5 * τ) ^ 2 + (-2 * X + Y + 2 / 5 * τ) ^ 2 + 125 / 3 := by
      dsimp only [f]; ring
    linarith [sq_nonneg (X - 2 * Y + 11 / 5 * τ), sq_nonneg (-2 * X + Y + 2 / 5 * τ)]
  have hden : 75 * X ^ 2 + 75 * Y ^ 2 + 75 * τ ^ 2 - 120 * (X * Y) -
      120 * (Y * τ) + 42 * (X * τ) + 625 = 15 * f := by dsimp only [f]; ring
  have hnum : 1581 * τ ^ 2 - 1875 * X ^ 2 - 525 * Y ^ 2 + 3000 * (X * Y) -
      1320 * (Y * τ) - 1050 * (X * τ) + 15625 = 75 * ((1 ^ 2 + (-2) ^ 2) * f -
        2 * (1 * (X - 2 * Y + 11 / 5 * τ) + -2 * (-2 * X + Y + 2 / 5 * τ)) ^ 2) := by
    dsimp only [f]; ring
  rw [hden, hnum]
  dsimp only [f] at hf_ne ⊢
  field_simp; ring

/-- Origin value of the Parameter Set 3 lump solution at `(ξ, χ, τ) = (0, 0, 0)`. -/
theorem set3LumpSolution_origin (A B C : ℝ) :
    set3LumpSolution A B C 0 0 0 = 72 * B ^ ((1 : ℝ) / 3) / (25 * A) := by
  unfold set3LumpSolution; ring

/-! ### Section 6 Physical Regime (`β = 0.2, δ₁ = 1.005`), Non-Vacuity, and `q`-Monotonicity -/

private noncomputable def plasmaA1 (q : ℝ) : ℝ := (q + 1) / 2

private noncomputable def plasmaB1 (q : ℝ) : ℝ := (q + 1) * (3 - q) / 8

private lemma plasmaA1_pos {q : ℝ} (hq : -1 < q) : 0 < plasmaA1 q := by
  unfold plasmaA1; linarith

/-- Squared ion-acoustic phase velocity `V² = δ₁ / a₁` (Eq. (4.21)). -/
noncomputable def plasmaPhaseVelocitySq (P : NormalizedPlasmaParams) : ℝ :=
  P.δ₁ / plasmaA1 P.q

/-- Positive ion-acoustic phase velocity `V = √(δ₁ / a₁)` (Eq. (4.21)). -/
noncomputable def plasmaPhaseVelocity (P : NormalizedPlasmaParams) : ℝ :=
  Real.sqrt (plasmaPhaseVelocitySq P)

/-- Nonlinearity coefficient `A = (-2 b₁ V² + 3 a₁) / (2 a₁ V)` of the dusty-plasma KP equation
(Eq. (4.21)). -/
noncomputable def plasmaKpCoeffA (P : NormalizedPlasmaParams) : ℝ :=
  (-2 * plasmaB1 P.q * plasmaPhaseVelocitySq P + 3 * plasmaA1 P.q) /
    (2 * plasmaA1 P.q * plasmaPhaseVelocity P)

/-- Longitudinal dispersion coefficient `B = V / (2 a₁ β)` of the dusty-plasma KP equation
(Eq. (4.21)). -/
noncomputable def plasmaKpCoeffB (P : NormalizedPlasmaParams) : ℝ :=
  plasmaPhaseVelocity P / (2 * plasmaA1 P.q * P.β)

/-- Transverse diffraction coefficient `C = V / 2` of the dusty-plasma KP equation (Eq. (4.21)). -/
noncomputable def plasmaKpCoeffC (P : NormalizedPlasmaParams) : ℝ :=
  plasmaPhaseVelocity P / 2

theorem plasmaPhaseVelocitySq_pos (P : NormalizedPlasmaParams) : 0 < plasmaPhaseVelocitySq P :=
  div_pos P.hδ₁ (plasmaA1_pos P.hq)

theorem plasmaPhaseVelocity_pos (P : NormalizedPlasmaParams) : 0 < plasmaPhaseVelocity P :=
  Real.sqrt_pos.mpr (plasmaPhaseVelocitySq_pos P)

theorem plasmaKpCoeffB_pos (P : NormalizedPlasmaParams) : 0 < plasmaKpCoeffB P :=
  div_pos (plasmaPhaseVelocity_pos P) (mul_pos (mul_pos (by norm_num) (plasmaA1_pos P.hq)) P.hβ)

theorem plasmaKpCoeffC_pos (P : NormalizedPlasmaParams) : 0 < plasmaKpCoeffC P :=
  div_pos (plasmaPhaseVelocity_pos P) (by norm_num)

theorem plasmaKpCoeffA_pos (P : NormalizedPlasmaParams)
    (hq : 3 * (P.δ₁ - 1) / (3 + P.δ₁) < P.q) : 0 < plasmaKpCoeffA P := by
  have ha1 : 0 < plasmaA1 P.q := plasmaA1_pos P.hq
  have hV : 0 < plasmaPhaseVelocity P := plasmaPhaseVelocity_pos P
  have h3d : 0 < 3 + P.δ₁ := by linarith [P.hδ₁]
  have hlin : 0 < (3 + P.δ₁) * P.q + 3 * (1 - P.δ₁) := by
    have h1 : 3 * (P.δ₁ - 1) < P.q * (3 + P.δ₁) := (div_lt_iff₀ h3d).mp hq
    linarith
  have hnum : 0 < -2 * plasmaB1 P.q * plasmaPhaseVelocitySq P + 3 * plasmaA1 P.q := by
    unfold plasmaPhaseVelocitySq plasmaA1 plasmaB1 at *
    have hq1 : P.q + 1 ≠ 0 := by linarith [P.hq]
    have hrew : -2 * ((P.q + 1) * (3 - P.q) / 8) * (P.δ₁ / ((P.q + 1) / 2)) +
        3 * ((P.q + 1) / 2) = ((3 + P.δ₁) * P.q + 3 * (1 - P.δ₁)) / 2 := by field_simp; ring
    rw [hrew]; linarith
  exact div_pos hnum (mul_pos (mul_pos (by norm_num) ha1) hV)

/-- Section 6 physical plasma parameter regime (`β = 0.2 = 1/5`, `δ₁ = 1.005 = 201/200`,
`δ₂ = 0.005 = 1/200`) parameterized by the Tsallis nonextensivity index `q > -1`. -/
noncomputable def physicalPlasmaParams (q : ℝ) (hq : -1 < q) : NormalizedPlasmaParams :=
  ⟨q, 1 / 5, 201 / 200, 1 / 200, hq, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- Amplitude prefactor `6 B^(1/3) / A` governing the peak height of dusty-plasma lump solitons
(Eq. (5.11)). -/
noncomputable def plasmaKpScaleFactor (P : NormalizedPlasmaParams) : ℝ :=
  6 * (plasmaKpCoeffB P) ^ ((1 : ℝ) / 3) / plasmaKpCoeffA P

/-- Closed-form expression for `plasmaKpScaleFactor P` in terms of `(q, β, δ₁)` whenever
`q > 3 (δ₁ - 1) / (3 + δ₁)`. -/
theorem plasmaKpScaleFactor_eq (P : NormalizedPlasmaParams)
    (hq : 3 * (P.δ₁ - 1) / (3 + P.δ₁) < P.q) :
    plasmaKpScaleFactor P =
      12 * (2 * P.δ₁) ^ ((2 : ℝ) / 3) /
        (P.β ^ ((1 : ℝ) / 3) * ((3 + P.δ₁) * P.q + 3 * (1 - P.δ₁))) := by
  have ha1 : 0 < plasmaA1 P.q := plasmaA1_pos P.hq
  have hV : 0 < plasmaPhaseVelocity P := plasmaPhaseVelocity_pos P
  have hβ : 0 < P.β := P.hβ
  have hδ₁ : 0 < P.δ₁ := P.hδ₁
  have h3d : 0 < 3 + P.δ₁ := by linarith
  have hlin : 0 < (3 + P.δ₁) * P.q + 3 * (1 - P.δ₁) := by
    have h1 : 3 * (P.δ₁ - 1) < P.q * (3 + P.δ₁) := (div_lt_iff₀ h3d).mp hq
    linarith
  have ha1ne : plasmaA1 P.q ≠ 0 := ha1.ne'
  have hVne : plasmaPhaseVelocity P ≠ 0 := hV.ne'
  have hβne : P.β ≠ 0 := hβ.ne'
  have hVsq : plasmaPhaseVelocity P ^ 2 = plasmaPhaseVelocitySq P :=
    Real.sq_sqrt (plasmaPhaseVelocitySq_pos P).le
  have hA_eq : plasmaKpCoeffA P =
      ((3 + P.δ₁) * P.q + 3 * (1 - P.δ₁)) / (4 * plasmaA1 P.q * plasmaPhaseVelocity P) := by
    unfold plasmaKpCoeffA plasmaPhaseVelocitySq plasmaA1 plasmaB1 at *
    have hq1 : P.q + 1 ≠ 0 := by linarith [P.hq]
    field_simp; ring
  have hB_eq : plasmaKpCoeffB P =
      (2 * P.δ₁) ^ 2 / ((2 * plasmaA1 P.q * plasmaPhaseVelocity P) ^ 3 * P.β) := by
    have h2a1V2 : 2 * plasmaA1 P.q * plasmaPhaseVelocity P ^ 2 = 2 * P.δ₁ := by
      rw [hVsq]; unfold plasmaPhaseVelocitySq; field_simp
    unfold plasmaKpCoeffB
    calc plasmaPhaseVelocity P / (2 * plasmaA1 P.q * P.β)
        = (2 * plasmaA1 P.q * plasmaPhaseVelocity P ^ 2) ^ 2 /
            ((2 * plasmaA1 P.q * plasmaPhaseVelocity P) ^ 3 * P.β) := by field_simp
      _ = (2 * P.δ₁) ^ 2 / ((2 * plasmaA1 P.q * plasmaPhaseVelocity P) ^ 3 * P.β) := by
          rw [h2a1V2]
  have hBrpow : (plasmaKpCoeffB P) ^ ((1 : ℝ) / 3) =
      (2 * P.δ₁) ^ ((2 : ℝ) / 3) /
        (2 * plasmaA1 P.q * plasmaPhaseVelocity P * P.β ^ ((1 : ℝ) / 3)) := by
    rw [hB_eq, Real.div_rpow (sq_nonneg _) (by positivity),
      Real.mul_rpow (by positivity) hβ.le,
      ← Real.rpow_natCast (2 * P.δ₁) 2, ← Real.rpow_mul (by linarith),
      ← Real.rpow_natCast (2 * plasmaA1 P.q * plasmaPhaseVelocity P) 3,
      ← Real.rpow_mul (by positivity)]
    norm_num
  unfold plasmaKpScaleFactor
  rw [hBrpow, hA_eq]
  have hβ13ne : P.β ^ ((1 : ℝ) / 3) ≠ 0 := (Real.rpow_pos_of_pos hβ _).ne'
  have hlinne : (3 + P.δ₁) * P.q + 3 * (1 - P.δ₁) ≠ 0 := hlin.ne'
  field_simp; ring

/-- Joint non-vacuity witness at the Section 6 physical operating point `q = 1.55 = 31/20`,
`β = 0.2 = 1/5`, `δ₁ = 1.005 = 201/200` (Figs. 3, 7, 10) and Set 1 parameters `a = 1, b = 1`:
all KP coefficients `A, B, C` are strictly positive, every `LumpParams` yields a globally smooth
(`C^∞`) spatially localized exact solution of the unscaled KP-I equation, and all three parameter
sets achieve strictly positive peak amplitudes at the origin. -/
theorem nonvacuity_physical_witness :
    let P := physicalPlasmaParams (31 / 20) (by norm_num)
    let A := plasmaKpCoeffA P
    let B := plasmaKpCoeffB P
    let C := plasmaKpCoeffC P
    0 < A ∧ 0 < B ∧ 0 < C ∧
      (∀ p : KadomtsevPetviashvili.LumpParams,
        ContDiff ℝ ⊤ (fun q : ℝ × ℝ × ℝ ↦ dustyPlasmaLumpSolution A B C p q.1 q.2.1 q.2.2) ∧
        (∀ ξ χ τ : ℝ, plasmaKpResidual A B C (dustyPlasmaLumpSolution A B C p) ξ χ τ = 0) ∧
        (∀ τ : ℝ, Filter.Tendsto (fun q : ℝ × ℝ ↦ dustyPlasmaLumpSolution A B C p q.1 q.2 τ)
          (Filter.cocompact (ℝ × ℝ)) (nhds 0))) ∧
      0 < set1LumpSolutionCentered A B C 1 1 0 0 0 ∧
      0 < set2LumpSolution A B C 0 0 0 ∧
      0 < set3LumpSolution A B C 0 0 0 := by
  intro P A B C
  have hA : 0 < A := plasmaKpCoeffA_pos P (by dsimp only [P, physicalPlasmaParams]; norm_num)
  have hB : 0 < B := plasmaKpCoeffB_pos P
  have hC : 0 < C := plasmaKpCoeffC_pos P
  have hB13 : 0 < B ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hB _
  refine ⟨hA, hB, hC, fun p ↦ ⟨contDiff_dustyPlasmaLumpSolution A hB hC p,
      dustyPlasmaLumpSolution_solves_kp hA.ne' hB hC p,
      tendsto_dustyPlasmaLumpSolution_zero A hB hC p⟩, ?_, ?_, ?_⟩
  · rw [set1LumpSolutionCentered_origin (by norm_num : (1 : ℝ) ≠ 0)]; positivity
  · rw [set2LumpSolution_origin]; positivity
  · rw [set3LumpSolution_origin]; positivity

/-- For the Section 6 physical regime (`β = 0.2, δ₁ = 1.005`), the lump soliton amplitude factor
`plasmaKpScaleFactor (physicalPlasmaParams q _)` is strictly positive and strictly decreasing
(`StrictAntiOn`) in the Tsallis nonextensivity parameter `q` across the entire super-critical
range `q > 3 (δ₁ - 1) / (3 + δ₁) = 1/267` (covering `q ∈ [1.05, 1.85]` in Figs. 1–10). -/
theorem plasmaKpScaleFactor_strictAntiOn_q :
    ∀ ⦃q₁ q₂ : ℝ⦄ (hq₁ : -1 < q₁) (hq₂ : -1 < q₂),
      3 * ((201 : ℝ) / 200 - 1) / (3 + 201 / 200) < q₁ →
      q₁ < q₂ →
      0 < plasmaKpScaleFactor (physicalPlasmaParams q₂ hq₂) ∧
        plasmaKpScaleFactor (physicalPlasmaParams q₂ hq₂) <
          plasmaKpScaleFactor (physicalPlasmaParams q₁ hq₁) := by
  intro q₁ q₂ hq₁ hq₂ hthr hlt
  rw [plasmaKpScaleFactor_eq (physicalPlasmaParams q₁ hq₁) hthr,
    plasmaKpScaleFactor_eq (physicalPlasmaParams q₂ hq₂) (hthr.trans hlt)]
  dsimp only [physicalPlasmaParams]
  have hnum : 0 < 12 * (2 * ((201 : ℝ) / 200)) ^ ((2 : ℝ) / 3) :=
    mul_pos (by norm_num) (Real.rpow_pos_of_pos (by norm_num) _)
  have hβ13 : 0 < ((1 : ℝ) / 5) ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos (by norm_num) _
  have hden₁ : 0 < ((1 : ℝ) / 5) ^ ((1 : ℝ) / 3) *
      ((3 + (201 : ℝ) / 200) * q₁ + 3 * (1 - 201 / 200)) := mul_pos hβ13 (by linarith)
  have hden₂ : 0 < ((1 : ℝ) / 5) ^ ((1 : ℝ) / 3) *
      ((3 + (201 : ℝ) / 200) * q₂ + 3 * (1 - 201 / 200)) := mul_pos hβ13 (by linarith)
  exact ⟨div_pos hnum hden₂,
    div_lt_div_of_pos_left hnum hden₁ (mul_lt_mul_of_pos_left (by linarith) hβ13)⟩

end Papers.arxiv_2310_03329
