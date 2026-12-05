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
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2306_13974.BernoulliBranch
public import Papers.arxiv_2306_13974.CharacteristicDecomp
public import Papers.arxiv_2306_13974.CharacteristicFrame
public import Papers.arxiv_2306_13974.CornerCompatibility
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
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.ContinuousOn
import Papers.arxiv_2306_13974.CornerExistence
import Papers.arxiv_2306_13974.HodographRegularity
import Papers.arxiv_2306_13974.HodographSolution
import Papers.arxiv_2306_13974.PhysicalVerification
import Papers.arxiv_2306_13974.PicardIteration

/-!
# Main Theorems: Hodograph Existence, Physical-Plane Solution, and Magnetized Witness

Assembles the main results of Barthwal and Raja Sekhar (`arXiv:2306.13974v1`) under standard Lean
axioms:
- the repaired hodograph existence and uniqueness theorem (`theorem_4_1_rmhd_hodograph`) under
  fourth-order corner compatibility;
- the repaired physical-plane existence and uniqueness theorems (`theorem_5_1_rmhd_physical` and
  `theorem_5_1_rmhd_physical_unique`) for Tricomi-cusp positive characteristics parameterized by
  `t = cos ω`, verifying the characteristic system `(2.27)`, velocity recovery `(5.8)`, supersonic
  subluminal bounds, Bernoulli's law, irrotationality, the quasilinear PDE `(2.16)`, and exact
  boundary traces along the sonic arc `BC` and positive characteristic arc `AB`;
- a concrete magnetized non-vacuity instantiation (`theorem_4_1_5_1_magnetized_witness`) on
  `quadraticEOS_magnetized` (`κ₀ = 1 / 5 ≠ 0`), jointly satisfying every hypothesis of both
  theorems.

## Main declarations

* `sonicRhoOfT`, `sonicC2OfVarpi`, `sonicPhysA0`, `sonicPhysA1`: RMHD sonic-branch and
  physical-plane sonic datum helpers.
* `theorem_4_1_rmhd_hodograph`: classical `C¹` existence, uniqueness, and quadratic remainder
  bound for the semi-linear hodograph boundary value problem `(4.5)` + `(4.11)`.
* `theorem_5_1_rmhd_physical`: classical `C¹` supersonic RMHD physical-plane solution with global
  inverse, PDE verification, and boundary traces.
* `theorem_5_1_rmhd_physical_unique`: uniqueness of the inversion map, physical domain, and
  physical fields `(θ, ϖ)`.
* `theorem_4_1_5_1_magnetized_witness`: concrete magnetized supersonic RMHD witness verifying
  non-vacuity of all hypotheses.

## Source correspondence

* `main.tex` (`arXiv:2306.13974v1`): Section 4 (`\label{t: 4.1}`,
  lines 962–964) and Section 5 (lines 1057–1059).

## Formalization Notes

* Theorem 4.1 requires the fourth-order corner compatibility condition on the homogenized
  characteristic datum `b₁'` at `t = 0` in addition to the first-order condition `(4.12)`.
* Theorem 5.1 is stated for Tricomi-cusp positive characteristics parameterized by `t = cos ω`
  rather than a `C²` graph `x = ψ(y)` with finite `ψ''(y_B) < 0`.
-/

public section

noncomputable section

namespace Papers.arxiv_2306_13974

open Filter MeasureTheory Set Topology

/-! ### 1. RMHD Sonic Branch Helpers and Kernel/Solution Restriction -/

/-- Sonic-branch density parameterization `ρ(t) = ρOfVarpi (√(1 - t²))` in `t = cos ω`. -/
def sonicRhoOfT (ρOfVarpi : ℝ → ℝ) (t : ℝ) : ℝ :=
  ρOfVarpi (Real.sqrt (1 - t ^ 2))

/-- Auxiliary `C²` function `g_{c₂}(ϖ) = (B(ρ(ϖ)) + 2 ϖ²) / (ϖ² (B(ρ(ϖ)) + ϖ²))` whose
composition with `ϖ = √(1 - t²)` equals `hodographCoeffC2`. -/
def sonicC2OfVarpi (eos : EquationOfState) (ρOfVarpi : ℝ → ℝ) (ϖ : ℝ) : ℝ :=
  (eosCoeffB eos (ρOfVarpi ϖ) + 2 * ϖ ^ 2) / (ϖ ^ 2 * (eosCoeffB eos (ρOfVarpi ϖ) + ϖ ^ 2))

/-- Physical-plane zeroth-order linearized sonic datum `a₀_phys(x) = -1 / â₀(x)`. -/
def sonicPhysA0 (φ θHat : ℝ → ℝ) (x : ℝ) : ℝ :=
  -(sonicA0 (deriv φ x) (θHat x) (deriv θHat x))⁻¹

/-- Physical-plane first-order linearized sonic datum `a₁_phys(x) = â₁(x) / â₀(x)²`. -/
def sonicPhysA1 (φ θHat : ℝ → ℝ) (x : ℝ) : ℝ :=
  sonicA1 (deriv φ x) (θHat x) (deriv θHat x) /
    sonicA0 (deriv φ x) (θHat x) (deriv θHat x) ^ 2

/-- Defining formula for `sonicRhoOfT`. -/
theorem sonicRhoOfT_def (ρOfVarpi : ℝ → ℝ) (t : ℝ) :
    sonicRhoOfT ρOfVarpi t = ρOfVarpi (Real.sqrt (1 - t ^ 2)) := by rfl

@[simp]
theorem sonicRhoOfT_zero (ρOfVarpi : ℝ → ℝ) :
    sonicRhoOfT ρOfVarpi 0 = ρOfVarpi 1 := by simp [sonicRhoOfT_def]

/-- Defining formula for `sonicC2OfVarpi`. -/
theorem sonicC2OfVarpi_def (eos : EquationOfState) (ρOfVarpi : ℝ → ℝ) (ϖ : ℝ) :
    sonicC2OfVarpi eos ρOfVarpi ϖ =
      (eosCoeffB eos (ρOfVarpi ϖ) + 2 * ϖ ^ 2) /
        (ϖ ^ 2 * (eosCoeffB eos (ρOfVarpi ϖ) + ϖ ^ 2)) := by rfl

/-- Defining formula for `sonicPhysA0`. -/
theorem sonicPhysA0_def (φ θHat : ℝ → ℝ) (x : ℝ) :
    sonicPhysA0 φ θHat x = -(sonicA0 (deriv φ x) (θHat x) (deriv θHat x))⁻¹ := by rfl

/-- Defining formula for `sonicPhysA1`. -/
theorem sonicPhysA1_def (φ θHat : ℝ → ℝ) (x : ℝ) :
    sonicPhysA1 φ θHat x =
      sonicA1 (deriv φ x) (θHat x) (deriv θHat x) /
        sonicA0 (deriv φ x) (θHat x) (deriv θHat x) ^ 2 := by rfl

/-- `C²` regularity of `sonicC2OfVarpi` on `(1 - η, 1 + η)`. -/
theorem contDiffOn_sonicC2OfVarpi {eos : EquationOfState} {η : ℝ} {ρOfVarpi : ℝ → ℝ}
    (hη : η ∈ Ioo (0 : ℝ) 1) (hρ_cd : ContDiffOn ℝ 2 ρOfVarpi (Ioo (1 - η) (1 + η)))
    (hρ_mem : ∀ ϖ ∈ Ioo (1 - η) (1 + η), ρOfVarpi ϖ ∈ Ioo 0 eos.ρMax) :
    ContDiffOn ℝ 2 (sonicC2OfVarpi eos ρOfVarpi) (Ioo (1 - η) (1 + η)) := by
  have hB : ContDiffOn ℝ 2 (fun ϖ ↦ eosCoeffB eos (ρOfVarpi ϖ)) (Ioo (1 - η) (1 + η)) :=
    (contDiffOn_eosCoeffB eos).comp hρ_cd hρ_mem
  have hsq : ContDiffOn ℝ 2 (fun ϖ : ℝ ↦ ϖ ^ 2) (Ioo (1 - η) (1 + η)) :=
    contDiffOn_id.pow 2
  have hnum : ContDiffOn ℝ 2 (fun ϖ ↦ eosCoeffB eos (ρOfVarpi ϖ) + 2 * ϖ ^ 2)
      (Ioo (1 - η) (1 + η)) := hB.add (contDiffOn_const.mul hsq)
  have hden : ContDiffOn ℝ 2 (fun ϖ ↦ ϖ ^ 2 * (eosCoeffB eos (ρOfVarpi ϖ) + ϖ ^ 2))
      (Ioo (1 - η) (1 + η)) := hsq.mul (hB.add hsq)
  refine (hnum.div hden fun ϖ hϖ ↦ ?_).congr fun _ _ ↦ rfl
  have hϖ_pos : 0 < ϖ := lt_trans (sub_pos.mpr hη.2) hϖ.1
  have hB_pos : 0 < eosCoeffB eos (ρOfVarpi ϖ) := eosCoeffB_pos eos (hρ_mem ϖ hϖ)
  exact (mul_pos (sq_pos_of_pos hϖ_pos) (add_pos hB_pos (sq_pos_of_pos hϖ_pos))).ne'

/-- Exact identification of `hodographCoeffC2` with `sonicC2OfVarpi ∘ √(1 - t²)` for `t² ≤ 1`. -/
theorem hodographCoeffC2_eq_sonicC2OfVarpi (eos : EquationOfState) (ρOfVarpi : ℝ → ℝ)
    {t : ℝ} (ht : t ^ 2 ≤ 1) :
    hodographCoeffC2 eos (sonicRhoOfT ρOfVarpi) t =
      sonicC2OfVarpi eos ρOfVarpi (Real.sqrt (1 - t ^ 2)) := by
  rw [hodographCoeffC2_def, sonicC2OfVarpi_def, eosHodographF_def, sonicRhoOfT_def,
    Real.sq_sqrt (sub_nonneg.mpr ht)]

/-- Restriction of a classical hodograph solution `IsHodographWZSol` to any smaller
`δ' ∈ (0, δ]`. -/
theorem IsHodographWZSol.restrict {eos : EquationOfState} {ρOfT aHat0 aHat1 bBar0 : ℝ → ℝ}
    {r₂ δ δ' : ℝ} {W Z : ℝ × ℝ → ℝ}
    (hsol : IsHodographWZSol eos ρOfT aHat0 aHat1 bBar0 r₂ δ W Z)
    (hδ' : δ' ∈ Ioc 0 δ) :
    IsHodographWZSol eos ρOfT aHat0 aHat1 bBar0 r₂ δ' W Z := by
  set barR := hodographBarR eos ρOfT r₂
  have hD_sub : hodographDomain barR δ' ⊆ hodographDomain barR δ := fun p hp ↦ by
    rw [mem_hodographDomain] at hp ⊢
    exact ⟨⟨hp.1.1, hp.1.2.trans hδ'.2⟩, ⟨by linarith [hp.2.1, hδ'.2], hp.2.2⟩⟩
  have hDo_sub : hodographDomainOpen barR δ' ⊆ hodographDomainOpen barR δ := fun p hp ↦ by
    rw [mem_hodographDomainOpen] at hp ⊢
    exact ⟨⟨hp.1.1, lt_of_lt_of_le hp.1.2 hδ'.2⟩, ⟨by linarith [hp.2.1, hδ'.2], hp.2.2⟩⟩
  have hI_sub : Icc (r₂ - δ') r₂ ⊆ Icc (r₂ - δ) r₂ := fun r hr ↦
    ⟨by linarith [hr.1, hδ'.2], hr.2⟩
  have ht_sub : Icc 0 δ' ⊆ Icc 0 δ := Icc_subset_Icc_right hδ'.2
  obtain ⟨Wt, Wr, hWt_c, hWr_c, hW_fd, hWt0⟩ := hsol.deriv_W
  obtain ⟨Zt, Zr, hZt_c, hZr_c, hZ_fd, hZt0⟩ := hsol.deriv_Z
  exact
    { pos_W := fun q hq ↦ hsol.pos_W q (hD_sub hq)
      neg_Z := fun q hq ↦ hsol.neg_Z q (hD_sub hq)
      cont_W := hsol.cont_W.mono hD_sub
      cont_Z := hsol.cont_Z.mono hD_sub
      deriv_W := ⟨Wt, Wr, hWt_c.mono hD_sub, hWr_c.mono hD_sub,
        fun q hq ↦ (hW_fd q (hD_sub hq)).mono hD_sub, fun r hr ↦ hWt0 r (hI_sub hr)⟩
      deriv_Z := ⟨Zt, Zr, hZt_c.mono hD_sub, hZr_c.mono hD_sub,
        fun q hq ↦ (hZ_fd q (hD_sub hq)).mono hD_sub, fun r hr ↦ hZt0 r (hI_sub hr)⟩
      bc_sonic := fun r hr ↦ hsol.bc_sonic r (hI_sub hr)
      bc_char := fun t ht ↦ hsol.bc_char t (ht_sub ht)
      pde_45 := fun q hq ↦ hsol.pde_45 q (hDo_sub hq) }

/-- Congruence of the inversion map `invMap` when linearized fields agree on `[0, δ] × [0, δ]`. -/
theorem invMap_congr {xB yB δ : ℝ} {F barR a₁ : ℝ → ℝ} {W₁ Z₁ W₂ Z₂ : ℝ × ℝ → ℝ}
    (hW : ∀ p ∈ Icc 0 δ ×ˢ Icc 0 δ, W₁ p = W₂ p)
    (hZ : ∀ p ∈ Icc 0 δ ×ˢ Icc 0 δ, Z₁ p = Z₂ p)
    {p : ℝ × ℝ} (hp : p ∈ Icc 0 δ ×ˢ Icc 0 δ) :
    invMap xB yB F barR W₁ Z₁ a₁ p = invMap xB yB F barR W₂ Z₂ a₁ p := by
  have h0δ : (0 : ℝ) ∈ Icc 0 δ := ⟨le_rfl, hp.1.1.trans hp.1.2⟩
  have hX : invX xB F barR W₁ Z₁ a₁ p = invX xB F barR W₂ Z₂ a₁ p := by
    rw [invX_def, invX_def]; congr 1
    · congr 1
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [Set.uIcc_of_le hp.1.1] at hs
      have hs_mem : (s, (0 : ℝ)) ∈ Icc 0 δ ×ˢ Icc 0 δ := ⟨⟨hs.1, hs.2.trans hp.1.2⟩, h0δ⟩
      simp only [invPx_def, invPxHat_def, hW _ hs_mem]
    · refine intervalIntegral.integral_congr fun η hη ↦ ?_
      rw [Set.uIcc_of_le hp.2.1] at hη
      have hη_mem : (p.1, η) ∈ Icc 0 δ ×ˢ Icc 0 δ := ⟨hp.1, ⟨hη.1, hη.2.trans hp.2.2⟩⟩
      simp only [invQx_def, hW _ hη_mem, hZ _ hη_mem]
  have hY : invY yB F barR W₁ Z₁ a₁ p = invY yB F barR W₂ Z₂ a₁ p := by
    rw [invY_def, invY_def]; congr 1
    · congr 1
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [Set.uIcc_of_le hp.1.1] at hs
      have hs_mem : (s, (0 : ℝ)) ∈ Icc 0 δ ×ˢ Icc 0 δ := ⟨⟨hs.1, hs.2.trans hp.1.2⟩, h0δ⟩
      simp only [invPy_def, invPyHat_def, hW _ hs_mem]
    · refine intervalIntegral.integral_congr fun η hη ↦ ?_
      rw [Set.uIcc_of_le hp.2.1] at hη
      have hη_mem : (p.1, η) ∈ Icc 0 δ ×ˢ Icc 0 δ := ⟨hp.1, ⟨hη.1, hη.2.trans hp.2.2⟩⟩
      simp only [invQy_def, hW _ hη_mem, hZ _ hη_mem]
  rw [invMap_def, invMap_def, hX, hY]

private def restrictKernel (ker : SingularHyperbolicKernel) (δ' : ℝ)
    (hδ' : δ' ∈ Ioc 0 ker.δ) : SingularHyperbolicKernel where
  δ := δ'
  hδ_pos := hδ'.1
  K := ker.K
  hK_pos := ker.hK_pos
  c₁ := ker.c₁
  c₂ := ker.c₂
  lam := ker.lam
  c₁_cont := ker.c₁_cont.mono (Icc_subset_Icc_right hδ'.2)
  c₂_cont := ker.c₂_cont.mono (Icc_subset_Icc_right hδ'.2)
  lam_cont := ker.lam_cont.mono (Icc_subset_Icc_right hδ'.2)
  lam_pos := fun s hs ↦ ker.lam_pos s ⟨hs.1, hs.2.trans hδ'.2⟩
  lam_zero := ker.lam_zero
  lam_le := fun s hs ↦ ker.lam_le s ⟨hs.1, hs.2.trans hδ'.2⟩
  c₁_bound := fun s hs ↦ ker.c₁_bound s ⟨hs.1, hs.2.trans hδ'.2⟩
  c₂_bound := fun s hs ↦ ker.c₂_bound s ⟨hs.1, hs.2.trans hδ'.2⟩
  hδ_small := by
    have hsq : δ' ^ 2 ≤ ker.δ ^ 2 := sq_le_sq' (by linarith [hδ'.1, ker.hδ_pos]) hδ'.2
    have hmul : 12 * ker.K * δ' ^ 2 ≤ 12 * ker.K * ker.δ ^ 2 :=
      mul_le_mul_of_nonneg_left hsq (by linarith [ker.hK_pos])
    exact hmul.trans ker.hδ_small

private lemma restrictKernel_barChi (ker : SingularHyperbolicKernel) {δ' : ℝ}
    (hδ' : δ' ∈ Ioc 0 ker.δ) (t : ℝ) :
    (restrictKernel ker δ' hδ').barChi t = ker.barChi t := rfl

private lemma restrictKernel_charPlus (ker : SingularHyperbolicKernel) {δ' : ℝ}
    (hδ' : δ' ∈ Ioc 0 ker.δ) (s τ ζ : ℝ) :
    (restrictKernel ker δ' hδ').charPlus s τ ζ = ker.charPlus s τ ζ := rfl

private lemma restrictKernel_tauOne (ker : SingularHyperbolicKernel) {δ' : ℝ}
    (hδ' : δ' ∈ Ioc 0 ker.δ) {τ ζ : ℝ} (hτ : τ ∈ Icc 0 δ') (hζ : ζ ∈ Icc 0 δ') :
    (restrictKernel ker δ' hδ').tauOne τ ζ = ker.tauOne τ ζ := by
  set ker' := restrictKernel ker δ' hδ'
  have hτ_k : τ ∈ Icc 0 ker.δ := ⟨hτ.1, hτ.2.trans hδ'.2⟩
  have hζ_k : ζ ∈ Icc 0 ker.δ := ⟨hζ.1, hζ.2.trans hδ'.2⟩
  rcases le_or_gt (ker.barChi τ) ζ with hge | hlt
  · rw [ker'.tauOne_eq_zero_of_ge hge, ker.tauOne_eq_zero_of_ge hge]
  · have ht1_mem : ker'.tauOne τ ζ ∈ Icc 0 ker.δ := by
      have hm := ker'.tauOne_mem hτ hζ
      exact ⟨hm.1, hm.2.trans hδ'.2⟩
    have ht2_mem : ker.tauOne τ ζ ∈ Icc 0 ker.δ := ker.tauOne_mem hτ_k hζ_k
    have h1 := ker'.barChi_sub_barChi_tauOne hτ hζ hlt.le
    have h2 := ker.barChi_sub_barChi_tauOne hτ_k hζ_k hlt.le
    rw [restrictKernel_barChi, restrictKernel_barChi] at h1
    exact ker.strictMonoOn_barChi.injOn ht1_mem ht2_mem (by linarith)

private def restrictForcing (ker : SingularHyperbolicKernel) (frc : SingularIntegralForcing ker)
    (δ' : ℝ) (hδ' : δ' ∈ Ioc 0 ker.δ) :
    SingularIntegralForcing (restrictKernel ker δ' hδ') where
  b := frc.b
  E₁ := frc.E₁
  E₂ := frc.E₂
  M := frc.M
  hM_pos := frc.hM_pos
  Cdiff := frc.Cdiff
  hCdiff_nonneg := frc.hCdiff_nonneg
  hCdiff_small := (mul_le_mul_of_nonneg_left hδ'.2 frc.hCdiff_nonneg).trans frc.hCdiff_small
  b_cont := frc.b_cont.mono (Icc_subset_Icc_right hδ'.2)
  b_zero := frc.b_zero
  b_bound := fun s hs ↦ frc.b_bound s ⟨hs.1, hs.2.trans hδ'.2⟩
  E₁_cont := frc.E₁_cont.mono
    (Set.prod_mono (Icc_subset_Icc_right hδ'.2) (Icc_subset_Icc_right hδ'.2))
  E₂_cont := frc.E₂_cont.mono
    (Set.prod_mono (Icc_subset_Icc_right hδ'.2) (Icc_subset_Icc_right hδ'.2))
  E₁_bound := fun p hp ↦ frc.E₁_bound p ⟨⟨hp.1.1, hp.1.2.trans hδ'.2⟩, ⟨hp.2.1, hp.2.2.trans hδ'.2⟩⟩
  E₂_bound := fun p hp ↦ frc.E₂_bound p ⟨⟨hp.1.1, hp.1.2.trans hδ'.2⟩, ⟨hp.2.1, hp.2.2.trans hδ'.2⟩⟩
  E_diff_bound := fun τ hτ ζ hζ s hs ↦ by
    rw [restrictKernel_tauOne ker hδ' hτ hζ] at hs
    rw [restrictKernel_charPlus]
    exact frc.E_diff_bound τ ⟨hτ.1, hτ.2.trans hδ'.2⟩ ζ ⟨hζ.1, hζ.2.trans hδ'.2⟩ s hs

private lemma isHomogenizedC1Sol_restrict {ker : SingularHyperbolicKernel}
    {frc : SingularIntegralForcing ker} {U V : ℝ × ℝ → ℝ}
    (hsol : IsHomogenizedC1Sol ker frc U V) {δ' : ℝ} (hδ' : δ' ∈ Ioc 0 ker.δ) :
    IsHomogenizedC1Sol (restrictKernel ker δ' hδ') (restrictForcing ker frc δ' hδ') U V := by
  set ker' := restrictKernel ker δ' hδ'
  set frc' := restrictForcing ker frc δ' hδ'
  have hsub : ker'.omegaSq ⊆ ker.omegaSq :=
    Set.prod_mono (Icc_subset_Icc_right hδ'.2) (Icc_subset_Icc_right hδ'.2)
  have hIsub : Icc 0 δ' ⊆ Icc 0 ker.δ := Icc_subset_Icc_right hδ'.2
  have hoSub : Ioo 0 δ' ×ˢ Ioo 0 δ' ⊆ Ioo 0 ker.δ ×ˢ Ioo 0 ker.δ :=
    Set.prod_mono (Ioo_subset_Ioo_right hδ'.2) (Ioo_subset_Ioo_right hδ'.2)
  obtain ⟨Ut, hUt_c, hUt, hUt0⟩ := hsol.deriv_t_U
  obtain ⟨Uχ, hUχ_c, hUχ⟩ := hsol.deriv_χ_U
  obtain ⟨Vt, hVt_c, hVt, hVt0⟩ := hsol.deriv_t_V
  obtain ⟨Vχ, hVχ_c, hVχ⟩ := hsol.deriv_χ_V
  exact
    { cont_U := hsol.cont_U.mono hsub
      cont_V := hsol.cont_V.mono hsub
      deriv_t_U := ⟨Ut, hUt_c.mono hsub, fun p hp ↦ (hUt p (hsub hp)).mono hIsub,
        fun ζ hζ ↦ hUt0 ζ (hIsub hζ)⟩
      deriv_χ_U := ⟨Uχ, hUχ_c.mono hsub, fun p hp ↦ (hUχ p (hsub hp)).mono hIsub⟩
      deriv_t_V := ⟨Vt, hVt_c.mono hsub, fun p hp ↦ (hVt p (hsub hp)).mono hIsub,
        fun ζ hζ ↦ hVt0 ζ (hIsub hζ)⟩
      deriv_χ_V := ⟨Vχ, hVχ_c.mono hsub, fun p hp ↦ (hVχ p (hsub hp)).mono hIsub⟩
      bc_U_zero := fun ζ hζ ↦ hsol.bc_U_zero ζ (hIsub hζ)
      bc_V_zero := fun ζ hζ ↦ hsol.bc_V_zero ζ (hIsub hζ)
      bc_U_char := fun τ hτ ↦ hsol.bc_U_char τ (hIsub hτ)
      pde_U := fun p hp ↦ hsol.pde_U p (hoSub hp)
      pde_V := fun p hp ↦ hsol.pde_V p (hoSub hp) }

private lemma sqrt_one_sub_sq_mem_Ioo {η t : ℝ} (hη : η ∈ Ioo (0 : ℝ) 1) (ht : t ^ 2 < η) :
    Real.sqrt (1 - t ^ 2) ∈ Ioo (1 - η) (1 + η) := by
  have h1mt : 1 - η < 1 - t ^ 2 := by linarith
  have hle : Real.sqrt (1 - t ^ 2) ≤ 1 :=
    (Real.sqrt_le_sqrt (by nlinarith : 1 - t ^ 2 ≤ 1)).trans_eq Real.sqrt_one
  refine ⟨?_, by linarith [hη.1]⟩
  rw [← Real.sqrt_sq (by linarith [hη.2] : 0 ≤ 1 - η)]
  exact Real.sqrt_lt_sqrt (sq_nonneg _) (by nlinarith [hη.1, hη.2, h1mt])

private lemma linearized_of_isHodographWZSol {eos : EquationOfState}
    {ρOfT aHat0 aHat1 bBar0 : ℝ → ℝ} {r₂ δ : ℝ} {W Z : ℝ × ℝ → ℝ}
    (hsol : IsHodographWZSol eos ρOfT aHat0 aHat1 bBar0 r₂ δ W Z)
    (hδ : δ ∈ Ioo (0 : ℝ) 1) (hρ_cont : ContinuousOn ρOfT (Icc 0 δ))
    (hρ_mem : ∀ s ∈ Icc 0 δ, ρOfT s ∈ Ioo 0 eos.ρMax) :
    let barR := hodographBarR eos ρOfT r₂
    let Wt := linearizeW W barR; let Zt := linearizeZ Z barR
    let F := fun t ↦ eosHodographF eos (ρOfT t) t
    let B := fun t ↦ eosCoeffB eos (ρOfT t)
    ContinuousOn Wt (Icc 0 δ ×ˢ Icc 0 δ) ∧
    ContinuousOn Zt (Icc 0 δ ×ˢ Icc 0 δ) ∧
    (∀ p ∈ Icc 0 δ ×ˢ Icc 0 δ, 0 < Wt p ∧ 0 < Zt p) ∧
    (∀ χ ∈ Icc 0 δ, Wt (0, χ) = homogA0 aHat0 r₂ χ ∧ Zt (0, χ) = homogA0 aHat0 r₂ χ) ∧
    (∀ t ∈ Icc 0 δ, Wt (t, 0) = homogB0 bBar0 t) ∧
    ∃ Wχ : ℝ × ℝ → ℝ, ContinuousOn Wχ (Icc 0 δ ×ˢ Icc 0 δ) ∧
      (∀ p ∈ Icc 0 δ ×ˢ Icc 0 δ, HasDerivWithinAt (fun η ↦ Wt (p.1, η)) (Wχ p) (Icc 0 δ) p.2) ∧
      (∀ p ∈ Ioo 0 δ ×ˢ Ioo 0 δ, ∃ dWt dZt,
        HasDerivAt (fun s ↦ Wt (s, p.2)) dWt p.1 ∧ HasDerivAt (fun s ↦ Zt (s, p.2)) dZt p.1 ∧
        dWt + (2 * p.1 ^ 2 * Real.sqrt (1 - p.1 ^ 2) / F p.1) * Wχ p =
          (Wt p - Zt p) / (2 * p.1) + p.1 * ((B p.1 + 2 - p.1 ^ 2) / (2 * F p.1)) * (Wt p - Zt p) -
            p.1 * ((B p.1 + 2 * (1 - p.1 ^ 2)) / F p.1) * Wt p ∧
        dZt = (Zt p - Wt p) / (2 * p.1) +
          p.1 * ((B p.1 + 2 - p.1 ^ 2) / (2 * F p.1)) * (Zt p - Wt p) -
            p.1 * ((B p.1 + 2 * (1 - p.1 ^ 2)) / F p.1) * Zt p) := by
  intro barR Wt Zt F B
  set S := Icc 0 δ ×ˢ Icc 0 δ
  set D := hodographDomain barR δ
  set Ψ : ℝ × ℝ → ℝ × ℝ := fun p ↦ (p.1, barR p.1 - p.2)
  have hbarR_c : ContinuousOn barR (Icc 0 δ) := continuousOn_hodographBarR hδ.2 hρ_cont hρ_mem
  have hbarR_d : ∀ t ∈ Ioo 0 δ, HasDerivAt barR (t ^ 2 * Real.sqrt (1 - t ^ 2) / F t) t :=
    fun t ht ↦ hasDerivAt_hodographBarR hδ.2 hρ_cont hρ_mem ht
  have hΨ_maps : MapsTo Ψ S D := mapsTo_sq_to_hodograph barR δ
  have hΨ_c : ContinuousOn Ψ S :=
    continuousOn_fst.prodMk
      ((hbarR_c.comp continuousOn_fst fun _ (hp : _ ∈ S) ↦ hp.1).sub continuousOn_snd)
  have hW_comp_c : ContinuousOn (W ∘ Ψ) S := hsol.cont_W.comp hΨ_c hΨ_maps
  have hZ_comp_c : ContinuousOn (Z ∘ Ψ) S := hsol.cont_Z.comp hΨ_c hΨ_maps
  have hW_pos : ∀ p ∈ S, 0 < W (Ψ p) := fun p hp ↦ hsol.pos_W (Ψ p) (hΨ_maps hp)
  have hZ_neg : ∀ p ∈ S, Z (Ψ p) < 0 := fun p hp ↦ hsol.neg_Z (Ψ p) (hΨ_maps hp)
  have hWt_c : ContinuousOn Wt S :=
    (hW_comp_c.inv₀ fun p hp ↦ (hW_pos p hp).ne').congr fun _ _ ↦ linearizeW_def _ _ _
  have hZt_c : ContinuousOn Zt S :=
    ((hZ_comp_c.inv₀ fun p hp ↦ (hZ_neg p hp).ne).neg).congr fun _ _ ↦ linearizeZ_def _ _ _
  have hpos : ∀ p ∈ S, 0 < Wt p ∧ 0 < Zt p := fun p hp ↦
    ⟨by dsimp only [Wt]; rw [linearizeW_def]; exact inv_pos.mpr (hW_pos p hp),
     by dsimp only [Zt]; rw [linearizeZ_def]; exact neg_pos.mpr (inv_neg''.mpr (hZ_neg p hp))⟩
  have hsonic : ∀ χ ∈ Icc 0 δ, Wt (0, χ) = homogA0 aHat0 r₂ χ ∧ Zt (0, χ) = homogA0 aHat0 r₂ χ := by
    intro χ hχ
    have hr : r₂ - χ ∈ Icc (r₂ - δ) r₂ := ⟨by linarith [hχ.2], by linarith [hχ.1]⟩
    obtain ⟨hW0, hZ0⟩ := hsol.bc_sonic (r₂ - χ) hr
    dsimp only [Wt, Zt, barR]
    rw [linearizeW_def, linearizeZ_def]
    simp only [hodographBarR_zero, hW0, hZ0, homogA0_def, inv_neg, and_self]
  have hchar : ∀ t ∈ Icc 0 δ, Wt (t, 0) = homogB0 bBar0 t := fun t ht ↦ by
    dsimp only [Wt]; rw [linearizeW_def, sub_zero, hsol.bc_char t ht, homogB0_def]
  obtain ⟨W_t, W_r, hWt_orig_c, hWr_orig_c, hW_fd, -⟩ := hsol.deriv_W
  obtain ⟨Z_t, Z_r, -, -, hZ_fd, -⟩ := hsol.deriv_Z
  set Wχ : ℝ × ℝ → ℝ := fun p ↦ W_r (Ψ p) / W (Ψ p) ^ 2
  have hWχ_c : ContinuousOn Wχ S :=
    (hWr_orig_c.comp hΨ_c hΨ_maps).div (hW_comp_c.pow 2) fun p hp ↦ pow_ne_zero 2 (hW_pos p hp).ne'
  have hWχ_d : ∀ p ∈ S, HasDerivWithinAt (fun η ↦ Wt (p.1, η)) (Wχ p) (Icc 0 δ) p.2 := by
    intro p hp
    have hline : HasDerivWithinAt (fun η ↦ (p.1, barR p.1 - η)) (0, -1) (Icc 0 δ) p.2 := by
      have h2 : HasDerivWithinAt (fun η ↦ barR p.1 - η) (-1) (Icc 0 δ) p.2 := by
        simpa using (hasDerivWithinAt_const p.2 (Icc 0 δ) (barR p.1)).fun_sub
          (hasDerivWithinAt_id p.2 (Icc 0 δ))
      exact (hasDerivWithinAt_const p.2 (Icc 0 δ) p.1).prodMk h2
    have hmaps : MapsTo (fun η ↦ (p.1, barR p.1 - η)) (Icc 0 δ) D := fun η hη ↦
      hΨ_maps (show (p.1, η) ∈ S from ⟨hp.1, hη⟩)
    have hcomp := (hW_fd (Ψ p) (hΨ_maps hp)).comp_hasDerivWithinAt p.2 hline hmaps
    have hsimp : ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (W_t (Ψ p)) +
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (W_r (Ψ p))) (0, -1) = -W_r (Ψ p) := by simp
    rw [hsimp] at hcomp
    have hinv := hcomp.inv (hW_pos p hp).ne'
    exact (hinv.congr (fun η _ ↦ linearizeW_def W barR (p.1, η))
      (linearizeW_def W barR p)).congr_deriv (by dsimp only [Wχ, Ψ, Function.comp_def]; ring)
  have hDo_open : IsOpen (hodographDomainOpen barR δ) :=
    isOpen_hodographDomainOpen (hbarR_c.mono Ioo_subset_Icc_self)
  have hDo_sub : hodographDomainOpen barR δ ⊆ D := hodographDomainOpen_subset_hodographDomain barR δ
  have hPDE : ∀ p ∈ Ioo 0 δ ×ˢ Ioo 0 δ, ∃ dWt dZt,
      HasDerivAt (fun s ↦ Wt (s, p.2)) dWt p.1 ∧ HasDerivAt (fun s ↦ Zt (s, p.2)) dZt p.1 ∧
      dWt + (2 * p.1 ^ 2 * Real.sqrt (1 - p.1 ^ 2) / F p.1) * Wχ p =
        (Wt p - Zt p) / (2 * p.1) + p.1 * ((B p.1 + 2 - p.1 ^ 2) / (2 * F p.1)) * (Wt p - Zt p) -
          p.1 * ((B p.1 + 2 * (1 - p.1 ^ 2)) / F p.1) * Wt p ∧
      dZt = (Zt p - Wt p) / (2 * p.1) +
        p.1 * ((B p.1 + 2 - p.1 ^ 2) / (2 * F p.1)) * (Zt p - Wt p) -
          p.1 * ((B p.1 + 2 * (1 - p.1 ^ 2)) / F p.1) * Zt p := by
    intro p hp
    have hpS : p ∈ S := ⟨Ioo_subset_Icc_self hp.1, Ioo_subset_Icc_self hp.2⟩
    have hq_open : Ψ p ∈ hodographDomainOpen barR δ := mapsTo_sqOpen_to_hodographOpen barR δ hp
    have hq_nhds : D ∈ 𝓝 (Ψ p) := Filter.mem_of_superset (hDo_open.mem_nhds hq_open) hDo_sub
    have hW_fda := (hW_fd (Ψ p) (hDo_sub hq_open)).hasFDerivAt hq_nhds
    have hZ_fda := (hZ_fd (Ψ p) (hDo_sub hq_open)).hasFDerivAt hq_nhds
    have hline : HasDerivAt (fun s ↦ (s, barR s - p.2))
        (1, p.1 ^ 2 * Real.sqrt (1 - p.1 ^ 2) / F p.1) p.1 :=
      (hasDerivAt_id p.1).prodMk ((hbarR_d p.1 hp.1).sub_const p.2)
    have hW_s := hW_fda.comp_hasDerivAt p.1 hline
    have hZ_s := hZ_fda.comp_hasDerivAt p.1 hline
    have hW_val : ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (W_t (Ψ p)) +
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (W_r (Ψ p)))
        (1, p.1 ^ 2 * Real.sqrt (1 - p.1 ^ 2) / F p.1) =
        W_t (Ψ p) + (p.1 ^ 2 * Real.sqrt (1 - p.1 ^ 2) / F p.1) * W_r (Ψ p) := by simp
    have hZ_val : ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (Z_t (Ψ p)) +
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (Z_r (Ψ p)))
        (1, p.1 ^ 2 * Real.sqrt (1 - p.1 ^ 2) / F p.1) =
        Z_t (Ψ p) + (p.1 ^ 2 * Real.sqrt (1 - p.1 ^ 2) / F p.1) * Z_r (Ψ p) := by simp
    rw [hW_val] at hW_s; rw [hZ_val] at hZ_s
    set r' := p.1 ^ 2 * Real.sqrt (1 - p.1 ^ 2) / F p.1
    have hWt_d : HasDerivAt (fun s ↦ Wt (s, p.2))
        (-W_t (Ψ p) / W (Ψ p) ^ 2 + r' * (-W_r (Ψ p) / W (Ψ p) ^ 2)) p.1 :=
      ((hW_s.inv (hW_pos p hpS).ne').congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun s ↦ linearizeW_def W barR (s, p.2))).congr_deriv
        (by dsimp only [Ψ, Function.comp_def]; ring)
    have hZt_d : HasDerivAt (fun s ↦ Zt (s, p.2))
        (Z_t (Ψ p) / Z (Ψ p) ^ 2 + r' * (Z_r (Ψ p) / Z (Ψ p) ^ 2)) p.1 :=
      (((hZ_s.inv (hZ_neg p hpS).ne).neg).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun s ↦ linearizeZ_def Z barR (s, p.2))).congr_deriv
        (by dsimp only [Ψ, Function.comp_def]; ring)
    have hpde := hsol.pde_45 (Ψ p) hq_open
    have hpfW : partialFst W (Ψ p) = W_t (Ψ p) := by
      rw [partialFst_def, (by simpa using hW_fda.hasDerivAt_fst :
        HasDerivAt (fun s ↦ W (s, (Ψ p).2)) (W_t (Ψ p)) (Ψ p).1).deriv]
    have hpsW : partialSnd W (Ψ p) = W_r (Ψ p) := by
      rw [partialSnd_def, (by simpa using hW_fda.hasDerivAt_snd :
        HasDerivAt (fun r ↦ W ((Ψ p).1, r)) (W_r (Ψ p)) (Ψ p).2).deriv]
    have hpfZ : partialFst Z (Ψ p) = Z_t (Ψ p) := by
      rw [partialFst_def, (by simpa using hZ_fda.hasDerivAt_fst :
        HasDerivAt (fun s ↦ Z (s, (Ψ p).2)) (Z_t (Ψ p)) (Ψ p).1).deriv]
    have hpsZ : partialSnd Z (Ψ p) = Z_r (Ψ p) := by
      rw [partialSnd_def, (by simpa using hZ_fda.hasDerivAt_snd :
        HasDerivAt (fun r ↦ Z ((Ψ p).1, r)) (Z_r (Ψ p)) (Ψ p).2).deriv]
    rw [hpfW, hpsW, hpfZ, hpsZ] at hpde
    have hF_pos : 0 < F p.1 := eosHodographF_pos eos (hρ_mem p.1 hpS.1)
      (by nlinarith [hp.1.1, hp.1.2, hδ.2])
    have hlin := (hodograph_45_iff_linear_414 eos ρOfT hp.1.1.ne' hF_pos.ne'
      (hW_pos p hpS).ne' (hZ_neg p hpS).ne).mp hpde
    have hrect := (linear_414_iff_rect_415 eos ρOfT).mp hlin
    refine ⟨_, _, hWt_d, hZt_d, ?_, ?_⟩
    · have h1 := hrect.1
      rw [hodographLam_def, hodographCoeffC1_def, hodographCoeffC2_def] at h1
      have hWχ_eq : Wχ p = -(-W_r (Ψ p) / W (Ψ p) ^ 2) := by dsimp only [Wχ]; ring
      dsimp only [Wt, Zt]; rw [hWχ_eq, linearizeW_def, linearizeZ_def]
      dsimp only [F, B, r', Ψ] at h1 ⊢; linarith
    · have h2 := hrect.2
      rw [hodographCoeffC1_def, hodographCoeffC2_def] at h2
      dsimp only [Wt, Zt]; rw [linearizeW_def, linearizeZ_def]
      dsimp only [F, B, r', Ψ] at h2 ⊢; linarith
  exact ⟨hWt_c, hZt_c, hpos, hsonic, hchar, Wχ, hWχ_c, hWχ_d, hPDE⟩

/-! ### 2. RMHD Theorem 4.1 (Repaired Hodograph Existence and Uniqueness) -/

/-- Classical `C¹` existence, uniqueness, and quadratic remainder bound for the semi-linear
hodograph boundary value problem under the first-order compatibility condition and the
fourth-order corner compatibility condition on the homogenized characteristic boundary trace
`b₁'`. Uniqueness holds on `hodographDomain (hodographBarR eos ρOfT r₂) δ'` for every
`δ' ∈ (0, δ]`. -/
theorem theorem_4_1_rmhd_hodograph (eos : EquationOfState) {ρs η r₂ δ₀ : ℝ}
    {ρOfVarpi aHat0 aHat1 bBar0 bBar0' : ℝ → ℝ} {Ur : Set ℝ}
    (hρs : ρs ∈ Ioo 0 eos.ρMax) (hη : η ∈ Ioo (0 : ℝ) 1)
    (hρ_cd : ContDiffOn ℝ 2 ρOfVarpi (Ioo (1 - η) (1 + η))) (hρ_1 : ρOfVarpi 1 = ρs)
    (hρ_mem : ∀ ϖ ∈ Ioo (1 - η) (1 + η), ρOfVarpi ϖ ∈ Ioo 0 eos.ρMax)
    (hδ₀ : 0 < δ₀) (hUr_open : IsOpen Ur) (hUr_sub : Icc (r₂ - δ₀) r₂ ⊆ Ur)
    (haHat0_cd : ContDiffOn ℝ 2 aHat0 Ur) (haHat1_cd : ContDiffOn ℝ 2 aHat1 Ur)
    (haHat0_neg : ∀ r ∈ Icc (r₂ - δ₀) r₂, aHat0 r < 0)
    (hbBar0'_cont : ContinuousOn bBar0' (Icc 0 δ₀))
    (hbBar0_deriv : ∀ s ∈ Icc 0 δ₀, HasDerivWithinAt bBar0 (bBar0' s) (Icc 0 δ₀) s)
    (hbBar0_pos : ∀ s ∈ Icc 0 δ₀, 0 < bBar0 s)
    (hcompat0 : bBar0 0 = -aHat0 r₂) (hcompat1 : bBar0' 0 = aHat1 r₂)
    (hcompat_high : ∃ C ≥ 0, ∀ s ∈ Icc 0 δ₀,
      |(-bBar0' s / bBar0 s ^ 2 + homogA1 aHat0 aHat1 r₂ 0) -
        (2 * cornerBeta2 (hodographCoeffC2 eos (sonicRhoOfT ρOfVarpi) 0)
            (homogA0 aHat0 r₂ 0) * s +
          3 * cornerBeta3 (eosHodographF eos ρs 0) (deriv (homogA0 aHat0 r₂) 0) * s ^ 2 +
          4 * cornerBeta4 (eosHodographF eos ρs 0)
            (hodographCoeffC2 eos (sonicRhoOfT ρOfVarpi) 0)
            (-deriv (sonicC2OfVarpi eos ρOfVarpi) 1)
            (homogA0 aHat0 r₂ 0) (deriv (homogA1 aHat0 aHat1 r₂) 0) * s ^ 3)| ≤ C * s ^ 4) :
    let ρOfT := sonicRhoOfT ρOfVarpi
    let barR := hodographBarR eos ρOfT r₂
    ∃ δ ∈ Ioc 0 δ₀, δ < 1 ∧ δ ^ 2 < η ∧ ∃ W Z : ℝ × ℝ → ℝ,
      IsHodographWZSol eos ρOfT aHat0 aHat1 bBar0 r₂ δ W Z ∧
      (∀ δ' ∈ Ioc 0 δ, ∀ W' Z' : ℝ × ℝ → ℝ,
        IsHodographWZSol eos ρOfT aHat0 aHat1 bBar0 r₂ δ' W' Z' →
        ∀ q ∈ hodographDomain barR δ', W' q = W q ∧ Z' q = Z q) ∧
      ∃ C ≥ 0, ∀ p ∈ Icc 0 δ ×ˢ Icc 0 δ,
        |linearizeW W barR p - linearizeZ Z barR p +
          2 * homogA1 aHat0 aHat1 r₂ p.2 * p.1| ≤ C * p.1 ^ 2 := by
  intro ρOfT barR
  set δ_open := min (3 / 4 : ℝ) (Real.sqrt η)
  have hδ_open_pos : 0 < δ_open := lt_min (by norm_num) (Real.sqrt_pos.mpr hη.1)
  have hδ_open_le1 : δ_open ≤ 3 / 4 := min_le_left _ _
  have hδ_open_sq : δ_open ^ 2 ≤ η :=
    (sq_le_sq' (by linarith [hδ_open_pos, Real.sqrt_nonneg η]) (min_le_right _ _)).trans_eq
      (Real.sq_sqrt hη.1.le)
  set δ_bvp := min δ₀ (min (1 / 2 : ℝ) (Real.sqrt η / 2))
  have hδ_bvp_pos : 0 < δ_bvp :=
    lt_min hδ₀ (lt_min (by norm_num) (half_pos (Real.sqrt_pos.mpr hη.1)))
  have hδ_bvp_le0 : δ_bvp ≤ δ₀ := min_le_left _ _
  have hδ_bvp_half : δ_bvp ≤ 1 / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hδ_bvp_lt_open : δ_bvp < δ_open := lt_min
    (lt_of_le_of_lt hδ_bvp_half (by norm_num))
    (lt_of_le_of_lt ((min_le_right _ _).trans (min_le_right _ _))
      (half_lt_self (Real.sqrt_pos.mpr hη.1)))
  have hδ_bvp_sq : δ_bvp ^ 2 < η := by
    have hle : δ_bvp ≤ Real.sqrt η / 2 := (min_le_right _ _).trans (min_le_right _ _)
    have hsq : δ_bvp ^ 2 ≤ (Real.sqrt η / 2) ^ 2 :=
      sq_le_sq' (by linarith [hδ_bvp_pos, Real.sqrt_nonneg η]) hle
    have : (Real.sqrt η / 2) ^ 2 = η / 4 := by rw [div_pow, Real.sq_sqrt hη.1.le]; norm_num
    linarith [hη.1]
  have hsqrt_mem : ∀ t ∈ Ioo (-δ_open) δ_open, Real.sqrt (1 - t ^ 2) ∈ Ioo (1 - η) (1 + η) :=
    fun t ht ↦ sqrt_one_sub_sq_mem_Ioo hη (lt_of_lt_of_le (by nlinarith [ht.1, ht.2]) hδ_open_sq)
  have hsqrt_cd : ContDiffOn ℝ 2 (fun t : ℝ ↦ Real.sqrt (1 - t ^ 2)) (Ioo (-δ_open) δ_open) :=
    (contDiffOn_const.sub (contDiffOn_id.pow 2)).sqrt fun t ht ↦
      ne_of_gt (by dsimp; nlinarith [ht.1, ht.2, hδ_open_le1])
  have hρOfT_cd : ContDiffOn ℝ 2 ρOfT (Ioo (-δ_open) δ_open) := hρ_cd.comp hsqrt_cd hsqrt_mem
  have hIcc_sub : Icc 0 δ_bvp ⊆ Ioo (-δ_open) δ_open := fun t ht ↦
    ⟨by linarith [ht.1, hδ_open_pos], lt_of_le_of_lt ht.2 hδ_bvp_lt_open⟩
  have hB_cd : ContDiffOn ℝ 2 (fun t ↦ eosCoeffB eos (ρOfT t)) (Ioo (-δ_open) δ_open) :=
    (contDiffOn_eosCoeffB eos).comp hρOfT_cd fun t ht ↦ hρ_mem _ (hsqrt_mem t ht)
  have hF_cd : ContDiffOn ℝ 2 (fun t ↦ eosHodographF eos (ρOfT t) t) (Ioo (-δ_open) δ_open) :=
    ((contDiffOn_const (c := (1 : ℝ)).sub (contDiffOn_id.pow 2)).mul
      (hB_cd.add (contDiffOn_const (c := (1 : ℝ)).sub (contDiffOn_id.pow 2)))).congr
      fun _ _ ↦ eosHodographF_def _ _ _
  have hF_pos_open : ∀ t ∈ Ioo (-δ_open) δ_open, 0 < eosHodographF eos (ρOfT t) t := fun t ht ↦
    eosHodographF_pos eos (hρ_mem _ (hsqrt_mem t ht)) (by nlinarith [ht.1, ht.2, hδ_open_le1])
  have hinvF_cd : ContDiffOn ℝ 2 (fun t ↦ 1 / eosHodographF eos (ρOfT t) t)
      (Ioo (-δ_open) δ_open) :=
    contDiffOn_const.div hF_cd fun t ht ↦ (hF_pos_open t ht).ne'
  have h1mt_d0 : HasDerivAt (fun t : ℝ ↦ 1 - t ^ 2) 0 0 :=
    ((hasDerivAt_const 0 (1 : ℝ)).fun_sub (hasDerivAt_pow 2 0)).congr_deriv (by norm_num)
  have hsqrt_d0 : HasDerivAt (fun t : ℝ ↦ Real.sqrt (1 - t ^ 2)) 0 0 :=
    (h1mt_d0.sqrt (by norm_num)).congr_deriv (by norm_num)
  have h0_open : (0 : ℝ) ∈ Ioo (-δ_open) δ_open := ⟨neg_lt_zero.mpr hδ_open_pos, hδ_open_pos⟩
  have hρ_d0 : HasDerivAt ρOfT 0 0 := by
    have h1mem : Real.sqrt (1 - (0 : ℝ) ^ 2) ∈ Ioo (1 - η) (1 + η) := by simp [hη.1]
    have hcomp : HasDerivAt (ρOfVarpi ∘ fun t : ℝ ↦ Real.sqrt (1 - t ^ 2)) 0 0 :=
      (((hρ_cd.contDiffAt (isOpen_Ioo.mem_nhds h1mem)).differentiableAt
        (by norm_num)).hasDerivAt.comp (0 : ℝ) hsqrt_d0).congr_deriv (by ring)
    exact hcomp.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t ↦ sonicRhoOfT_def ρOfVarpi t)
  have hB_d0 : HasDerivAt (fun t ↦ eosCoeffB eos (ρOfT t)) 0 0 := by
    have hρ0 : ρOfT 0 ∈ Ioo 0 eos.ρMax := by simpa [ρOfT, hρ_1] using hρs
    simpa [Function.comp_def] using (((contDiffOn_eosCoeffB eos).contDiffAt
      (isOpen_Ioo.mem_nhds hρ0)).differentiableAt (by norm_num)).hasDerivAt.comp 0 hρ_d0
  have hF_d0 : HasDerivAt (fun t ↦ eosHodographF eos (ρOfT t) t) 0 0 := by
    simpa [eosHodographF_def] using h1mt_d0.fun_mul (hB_d0.fun_add h1mt_d0)
  have hinvF_d0 : deriv (fun t ↦ 1 / eosHodographF eos (ρOfT t) t) 0 = 0 := by
    have h := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_div hF_d0 (hF_pos_open 0 h0_open).ne'
    rw [h.deriv]; simp
  have hinvF_taylor := abs_sub_zero_le_sq_of_contDiffOn_two hδ_bvp_pos hδ_bvp_lt_open
    hinvF_cd hinvF_d0
  have hg_cd := contDiffOn_sonicC2OfVarpi hη hρ_cd hρ_mem
  obtain ⟨-, hc2_d2, C_c2, hC_c2, hc2_bd⟩ := abs_comp_sqrt_one_sub_sq_sub_quad_le hη hg_cd
    hδ_bvp_pos hδ_bvp_sq hδ_bvp_half
  have hc2_taylor : ∃ C ≥ 0, ∀ t ∈ Icc 0 δ_bvp,
      |hodographCoeffC2 eos ρOfT t - (hodographCoeffC2 eos ρOfT 0 +
        (-deriv (sonicC2OfVarpi eos ρOfVarpi) 1 / 2) * t ^ 2)| ≤ C * t ^ 4 := by
    refine ⟨C_c2, hC_c2, fun t ht ↦ ?_⟩
    have h := hc2_bd t ht
    rw [hc2_d2] at h
    rw [hodographCoeffC2_eq_sonicC2OfVarpi eos ρOfVarpi (by nlinarith [ht.1, ht.2, hδ_bvp_half]),
      hodographCoeffC2_eq_sonicC2OfVarpi eos ρOfVarpi (by norm_num)]
    exact h
  have hc1_cont : ContinuousOn (hodographCoeffC1 eos ρOfT) (Icc 0 δ_bvp) := by
    have heq : hodographCoeffC1 eos ρOfT =
        fun t ↦ (eosCoeffB eos (ρOfT t) + 2 - t ^ 2) / (2 * eosHodographF eos (ρOfT t) t) :=
      funext fun t ↦ hodographCoeffC1_def eos ρOfT t
    rw [heq]
    exact (((hB_cd.continuousOn.mono hIcc_sub).add continuousOn_const).sub
      (continuous_pow 2).continuousOn).div
      (continuousOn_const.mul (hF_cd.continuousOn.mono hIcc_sub))
      fun t ht ↦ mul_ne_zero two_ne_zero (hF_pos_open t (hIcc_sub ht)).ne'
  have hc2_cont : ContinuousOn (hodographCoeffC2 eos ρOfT) (Icc 0 δ_bvp) := by
    have heq : hodographCoeffC2 eos ρOfT =
        fun t ↦ (eosCoeffB eos (ρOfT t) + 2 * (1 - t ^ 2)) / eosHodographF eos (ρOfT t) t :=
      funext fun t ↦ hodographCoeffC2_def eos ρOfT t
    rw [heq]
    exact ((hB_cd.continuousOn.mono hIcc_sub).add
      (continuousOn_const.mul (continuousOn_const.sub (continuous_pow 2).continuousOn))).div
      (hF_cd.continuousOn.mono hIcc_sub) fun t ht ↦ (hF_pos_open t (hIcc_sub ht)).ne'
  -- Open domain `Uχ` on which `a₀, a₁` are `C²` and `aHat0 (r₂ - χ) ≠ 0`
  set Uχ : Set ℝ := (fun χ ↦ r₂ - χ) ⁻¹' (Ur ∩ {r | aHat0 r < 0})
  have hUχ_open : IsOpen Uχ :=
    (continuous_const.sub continuous_id).isOpen_preimage _
      (haHat0_cd.continuousOn.isOpen_inter_preimage hUr_open isOpen_Iio)
  have hUχ_sub : Icc 0 δ_bvp ⊆ Uχ := fun χ hχ ↦ by
    have hr : r₂ - χ ∈ Icc (r₂ - δ₀) r₂ := ⟨by linarith [hχ.2, hδ_bvp_le0], by linarith [hχ.1]⟩
    exact ⟨hUr_sub hr, haHat0_neg (r₂ - χ) hr⟩
  have ha₀_cd : ContDiffOn ℝ 2 (homogA0 aHat0 r₂) Uχ :=
    contDiffOn_homogA0 (haHat0_cd.mono inter_subset_left) (fun _ hχ ↦ hχ.2.ne)
  have ha₁_cd : ContDiffOn ℝ 2 (homogA1 aHat0 aHat1 r₂) Uχ :=
    contDiffOn_homogA1 (haHat0_cd.mono inter_subset_left) (haHat1_cd.mono inter_subset_left)
      (fun _ hχ ↦ hχ.2.ne)
  -- Homogenized boundary datum `b₁` and derivative `b₁'`
  set b₁ : ℝ → ℝ := homogB1 aHat0 aHat1 bBar0 r₂
  set b₁' : ℝ → ℝ := fun s ↦ -bBar0' s / bBar0 s ^ 2 + homogA1 aHat0 aHat1 r₂ 0
  have hbBar0_c : ContinuousOn bBar0 (Icc 0 δ₀) := fun s hs ↦ (hbBar0_deriv s hs).continuousWithinAt
  have hb₁_zero : b₁ 0 = 0 := homogB1_zero hcompat0
  have hb₁'_zero : b₁' 0 = 0 := by
    dsimp only [b₁']; rw [hcompat0, hcompat1, homogA1_def, sub_zero, neg_sq]
    field_simp [(haHat0_neg r₂ ⟨by linarith, le_rfl⟩).ne]; ring
  have hb₁'_cont : ContinuousOn b₁' (Icc 0 δ_bvp) :=
    (((hbBar0'_cont.neg).div (hbBar0_c.pow 2) fun s hs ↦ pow_ne_zero 2 (hbBar0_pos s hs).ne').add
      continuousOn_const).mono (Icc_subset_Icc_right hδ_bvp_le0)
  have hb₁_deriv : ∀ s ∈ Icc 0 δ_bvp, HasDerivWithinAt b₁ (b₁' s) (Icc 0 δ_bvp) s := fun s hs ↦ by
    have hs0 : s ∈ Icc 0 δ₀ := ⟨hs.1, hs.2.trans hδ_bvp_le0⟩
    have hd1 : HasDerivWithinAt (homogB0 bBar0) (-bBar0' s / bBar0 s ^ 2) (Icc 0 δ_bvp) s :=
      ((hbBar0_deriv s hs0).mono (Icc_subset_Icc_right hδ_bvp_le0)).inv (hbBar0_pos s hs0).ne'
        |>.congr (fun t _ ↦ homogB0_def bBar0 t) (homogB0_def bBar0 s)
    have hd2 : HasDerivWithinAt (fun t ↦ homogA1 aHat0 aHat1 r₂ 0 * t)
        (homogA1 aHat0 aHat1 r₂ 0) (Icc 0 δ_bvp) s := by
      simpa using (hasDerivWithinAt_id s (Icc 0 δ_bvp)).const_mul (homogA1 aHat0 aHat1 r₂ 0)
    exact ((hd1.sub_const _).add hd2).congr (fun t _ ↦ homogB1_def _ _ _ _ t)
      (homogB1_def _ _ _ _ s)
  let d : HomogenizedCornerBVP :=
    { δ₀ := δ_bvp
      hδ₀_pos := hδ_bvp_pos
      hδ₀_half := hδ_bvp_half
      F := fun t ↦ eosHodographF eos (ρOfT t) t
      c₁ := hodographCoeffC1 eos ρOfT
      c₂ := hodographCoeffC2 eos ρOfT
      c₂_d2 := -deriv (sonicC2OfVarpi eos ρOfVarpi) 1
      F_cont := hF_cd.continuousOn.mono hIcc_sub
      F_pos := fun t ht ↦ hF_pos_open t (hIcc_sub ht)
      invF_taylor := hinvF_taylor
      c₁_cont := hc1_cont
      c₂_cont := hc2_cont
      c₂_taylor := hc2_taylor
      Uχ := Uχ
      hUχ_open := hUχ_open
      hUχ_sub := hUχ_sub
      a₀ := homogA0 aHat0 r₂
      a₁ := homogA1 aHat0 aHat1 r₂
      a₀_smooth := ha₀_cd
      a₁_smooth := ha₁_cd
      b₁ := b₁
      b₁' := b₁'
      b₁_zero := hb₁_zero
      b₁'_zero := hb₁'_zero
      b₁'_cont := hb₁'_cont
      b₁_deriv := hb₁_deriv }
  have hd_compat : ∃ C ≥ 0, ∀ s ∈ Icc 0 d.δ₀,
      |d.b₁' s - (2 * cornerBeta2 (d.c₂ 0) (d.a₀ 0) * s +
        3 * cornerBeta3 (d.F 0) (deriv d.a₀ 0) * s ^ 2 +
        4 * cornerBeta4 (d.F 0) (d.c₂ 0) d.c₂_d2 (d.a₀ 0) (deriv d.a₁ 0) * s ^ 3)| ≤ C * s ^ 4 := by
    obtain ⟨C, hC, hbd⟩ := hcompat_high
    refine ⟨C, hC, fun s hs ↦ ?_⟩
    have hF0 : d.F 0 = eosHodographF eos ρs 0 := by simp [d, ρOfT, hρ_1]
    rw [hF0]
    exact hbd s ⟨hs.1, hs.2.trans hδ_bvp_le0⟩
  obtain ⟨δ₁, hδ₁, ker₁, frc₁, hker_δ, hker_c1, hker_c2, hker_lam, hfrc_b, hfrc_E1, hfrc_E2,
    hsol₁, _, hquad₁, _⟩ := exists_unique_homogenizedC1Sol_of_cornerCompat d hd_compat
  have hδ₁_le0 : δ₁ ≤ δ₀ := hδ₁.2.trans hδ_bvp_le0
  obtain ⟨c₀, hc₀, ha₀_lb⟩ := exists_pos_lower_bound_homogA0 hδ₁.1
    (haHat0_cd.continuousOn.mono (fun r hr ↦ hUr_sub ⟨by linarith [hr.1, hδ₁_le0], hr.2⟩))
    (fun r hr ↦ haHat0_neg r ⟨by linarith [hr.1, hδ₁_le0], hr.2⟩)
  have ha₁_c : ContinuousOn (homogA1 aHat0 aHat1 r₂) (Icc 0 δ₁) :=
    ha₁_cd.continuousOn.mono ((Icc_subset_Icc_right hδ₁.2).trans hUχ_sub)
  obtain ⟨δ₂, hδ₂, hpos₂⟩ := exists_delta_pos_linearized hδ₁.1 hc₀ frc₁.hM_pos.le ha₀_lb ha₁_c
    (fun p hp ↦ by
      have hp' : p ∈ ker₁.omegaSq := by rwa [SingularHyperbolicKernel.mem_omegaSq, hker_δ]
      exact ⟨(hquad₁ p hp').1, (hquad₁ p hp').2.1⟩)
  have hδ₂_ker : δ₂ ∈ Ioc 0 ker₁.δ := by rwa [hker_δ]
  set ker₂ := restrictKernel ker₁ δ₂ hδ₂_ker
  set frc₂ := restrictForcing ker₁ frc₁ δ₂ hδ₂_ker
  have hsol₂ : IsHomogenizedC1Sol ker₂ frc₂ (solU ker₁ frc₁) (solV ker₁ frc₁) :=
    isHomogenizedC1Sol_restrict hsol₁ hδ₂_ker
  have hδ₂_le_bvp : δ₂ ≤ δ_bvp := hδ₂.2.trans hδ₁.2
  have hδ₂_le0 : δ₂ ≤ δ₀ := hδ₂_le_bvp.trans hδ_bvp_le0
  have hδ₂_lt1 : δ₂ < 1 := lt_of_le_of_lt (hδ₂_le_bvp.trans hδ_bvp_half) (by norm_num)
  have hδ₂_sq : δ₂ ^ 2 < η := lt_of_le_of_lt
    (sq_le_sq' (by linarith [hδ₂.1, hδ_bvp_pos]) hδ₂_le_bvp) hδ_bvp_sq
  have ha₀_d_all : ∀ χ ∈ Icc 0 δ_bvp,
      HasDerivAt (homogA0 aHat0 r₂) (deriv (homogA0 aHat0 r₂) χ) χ := fun χ hχ ↦
    ((ha₀_cd.contDiffAt (hUχ_open.mem_nhds (hUχ_sub hχ))).differentiableAt
      (by norm_num)).hasDerivAt
  have ha₀'_c_all : ContinuousOn (deriv (homogA0 aHat0 r₂)) (Icc 0 δ_bvp) :=
    (ha₀_cd.deriv_of_isOpen hUχ_open (m := 1) (by norm_num)).continuousOn.mono hUχ_sub
  have ha₁_d_all : ∀ χ ∈ Icc 0 δ_bvp,
      HasDerivAt (homogA1 aHat0 aHat1 r₂) (deriv (homogA1 aHat0 aHat1 r₂) χ) χ := fun χ hχ ↦
    ((ha₁_cd.contDiffAt (hUχ_open.mem_nhds (hUχ_sub hχ))).differentiableAt
      (by norm_num)).hasDerivAt
  have ha₁'_c_all : ContinuousOn (deriv (homogA1 aHat0 aHat1 r₂)) (Icc 0 δ_bvp) :=
    (ha₁_cd.deriv_of_isOpen hUχ_open (m := 1) (by norm_num)).continuousOn.mono hUχ_sub
  set W := unhomogenizeW (solU ker₁ frc₁) barR (homogA0 aHat0 r₂) (homogA1 aHat0 aHat1 r₂)
  set Z := unhomogenizeZ (solV ker₁ frc₁) barR (homogA0 aHat0 r₂) (homogA1 aHat0 aHat1 r₂)
  have hWZ : IsHodographWZSol eos ρOfT aHat0 aHat1 bBar0 r₂ δ₂ W Z :=
    isHodographWZSol_of_isHomogenizedC1Sol hsol₂ hδ₂_lt1
      (hρOfT_cd.continuousOn.mono ((Icc_subset_Icc_right hδ₂_le_bvp).trans hIcc_sub))
      (fun s hs ↦ hρ_mem _ (hsqrt_mem s (hIcc_sub ⟨hs.1, hs.2.trans hδ₂_le_bvp⟩)))
      (fun t _ ↦ by change ker₁.c₁ t = _; rw [hker_c1])
      (fun t _ ↦ by change ker₁.c₂ t = _; rw [hker_c2])
      (fun t _ ↦ by change ker₁.lam t = _; rw [hker_lam, homLam_def, hodographLam_def])
      (fun t _ ↦ by change frc₁.b t = _; rw [hfrc_b])
      (fun p _ ↦ by change frc₁.E₁ p = _; rw [hfrc_E1, homE₁_def, homogForcingE1_def])
      (fun p _ ↦ by change frc₁.E₂ p = _; rw [hfrc_E2, homE₂_def, homogForcingE2_def])
      (fun χ hχ ↦ ha₀_d_all χ ⟨hχ.1, hχ.2.trans hδ₂_le_bvp⟩)
      (ha₀'_c_all.mono (Icc_subset_Icc_right hδ₂_le_bvp))
      (fun χ hχ ↦ ha₁_d_all χ ⟨hχ.1, hχ.2.trans hδ₂_le_bvp⟩)
      (ha₁'_c_all.mono (Icc_subset_Icc_right hδ₂_le_bvp))
      (fun p hp ↦ (hpos₂ p hp).1) (fun p hp ↦ (hpos₂ p hp).2)
  refine ⟨δ₂, ⟨hδ₂.1, hδ₂_le0⟩, hδ₂_lt1, hδ₂_sq, W, Z, hWZ, ?_, ?_⟩
  · intro δ' hδ' W' Z' hsol'
    have hδ'_ker : δ' ∈ Ioc 0 ker₁.δ := ⟨hδ'.1, hδ'.2.trans hδ₂_ker.2⟩
    have hδ'_le_bvp : δ' ≤ δ_bvp := hδ'.2.trans hδ₂_le_bvp
    have hsol_r : IsHodographWZSol eos ρOfT aHat0 aHat1 bBar0 r₂ δ' W Z := hWZ.restrict hδ'
    exact isHodographWZSol_unique (ker := restrictKernel ker₁ δ' hδ'_ker)
      (frc := restrictForcing ker₁ frc₁ δ' hδ'_ker) hsol' hsol_r
      (lt_of_le_of_lt hδ'.2 hδ₂_lt1)
      (hρOfT_cd.continuousOn.mono ((Icc_subset_Icc_right hδ'_le_bvp).trans hIcc_sub))
      (fun s hs ↦ hρ_mem _ (hsqrt_mem s (hIcc_sub ⟨hs.1, hs.2.trans hδ'_le_bvp⟩)))
      (fun t _ ↦ by change ker₁.c₁ t = _; rw [hker_c1])
      (fun t _ ↦ by change ker₁.c₂ t = _; rw [hker_c2])
      (fun t _ ↦ by change ker₁.lam t = _; rw [hker_lam, homLam_def, hodographLam_def])
      (fun t _ ↦ by change frc₁.b t = _; rw [hfrc_b])
      (fun p _ ↦ by change frc₁.E₁ p = _; rw [hfrc_E1, homE₁_def, homogForcingE1_def])
      (fun p _ ↦ by change frc₁.E₂ p = _; rw [hfrc_E2, homE₂_def, homogForcingE2_def])
      (fun χ hχ ↦ ha₀_d_all χ ⟨hχ.1, hχ.2.trans hδ'_le_bvp⟩)
      (ha₀'_c_all.mono (Icc_subset_Icc_right hδ'_le_bvp))
      (fun χ hχ ↦ ha₁_d_all χ ⟨hχ.1, hχ.2.trans hδ'_le_bvp⟩)
      (ha₁'_c_all.mono (Icc_subset_Icc_right hδ'_le_bvp))
  · refine ⟨3 * frc₁.M, by linarith [frc₁.hM_pos], fun p hp ↦ ?_⟩
    have hp1 : p ∈ ker₁.omegaSq := by
      rw [SingularHyperbolicKernel.mem_omegaSq, hker_δ]
      exact ⟨⟨hp.1.1, hp.1.2.trans hδ₂.2⟩, ⟨hp.2.1, hp.2.2.trans hδ₂.2⟩⟩
    have hW_eq : linearizeW W barR p =
        solU ker₁ frc₁ p + homogA0 aHat0 r₂ p.2 - homogA1 aHat0 aHat1 r₂ p.2 * p.1 := by
      rw [linearizeW_def]; dsimp only [W]; rw [unhomogenizeW_def, sub_sub_cancel, inv_inv]
    have hZ_eq : linearizeZ Z barR p =
        solV ker₁ frc₁ p + homogA0 aHat0 r₂ p.2 + homogA1 aHat0 aHat1 r₂ p.2 * p.1 := by
      rw [linearizeZ_def]; dsimp only [Z]
      rw [unhomogenizeZ_def, sub_sub_cancel, inv_neg, neg_neg, inv_inv]
    have hsub : linearizeW W barR p - linearizeZ Z barR p +
        2 * homogA1 aHat0 aHat1 r₂ p.2 * p.1 = solU ker₁ frc₁ p - solV ker₁ frc₁ p := by
      rw [hW_eq, hZ_eq]; ring
    rw [hsub]
    exact (hquad₁ p hp1).2.2

/-! ### 3. RMHD Theorem 5.1 (Physical-Plane Existence and Uniqueness) -/

/-- Classical `C¹` physical-plane existence for the degenerate sonic–characteristic boundary value
problem with Tricomi-cusp positive characteristics parameterized by `t = cos ω`: given a `C³`
sonic curve `y = φ(x)` and sonic flow angle `θ̂(x)` near `xB` with `θ̂'(xB) < 0` and
`(φ' sin θ̂ + cos θ̂)(xB) > 0`, together with a compatible positive-characteristic trace `b̄₀(t)`
satisfying the first-order and fourth-order corner compatibility conditions at `B`, there exist
an open nonempty physical angular domain `Ω_phys = Φ '' ((0, δ₁) × (0, δ₁))`, a global `C¹`
inverse `Ψ` extending continuously to `Ω_closed = Φ '' ([0, δ₁]²)`, and a classical `C¹`
supersonic RMHD solution `(θ, ϖ)` with velocity field `(u, v)` satisfying the characteristic
system, velocity recovery formulas, supersonic subluminal bounds, Bernoulli's law,
irrotationality, the quasilinear velocity PDE, and exact boundary traces along the sonic arc `BC`
and positive characteristic arc `AB`. -/
theorem theorem_5_1_rmhd_physical (eos : EquationOfState) {ρs η xB δ₀ : ℝ}
    {ρOfVarpi φ θHat bBar0 bBar0' : ℝ → ℝ} {Ux : Set ℝ}
    (hρs : ρs ∈ Ioo 0 eos.ρMax) (hη : η ∈ Ioo (0 : ℝ) 1)
    (hρ_cd : ContDiffOn ℝ 2 ρOfVarpi (Ioo (1 - η) (1 + η))) (hρ_1 : ρOfVarpi 1 = ρs)
    (hρ_mem : ∀ ϖ ∈ Ioo (1 - η) (1 + η),
      ρOfVarpi ϖ ∈ Ioo 0 eos.ρMax ∧
      totalEnthalpy eos (ρOfVarpi ϖ) < sonicConst eos ρs * baryonDensity eos (ρOfVarpi ϖ) ∧
      bernoulliVarpi eos (sonicConst eos ρs) (ρOfVarpi ϖ) = ϖ)
    (hUx_open : IsOpen Ux) (hxB : xB ∈ Ux)
    (hφ_cd : ContDiffOn ℝ 3 φ Ux) (hθHat_cd : ContDiffOn ℝ 3 θHat Ux)
    (hθHat'_neg : deriv θHat xB < 0)
    (hden_pos : 0 < deriv φ xB * Real.sin (θHat xB) + Real.cos (θHat xB))
    (hδ₀ : 0 < δ₀) (hbBar0'_cont : ContinuousOn bBar0' (Icc 0 δ₀))
    (hbBar0_deriv : ∀ s ∈ Icc 0 δ₀, HasDerivWithinAt bBar0 (bBar0' s) (Icc 0 δ₀) s)
    (hbBar0_pos : ∀ s ∈ Icc 0 δ₀, 0 < bBar0 s)
    (hcompat0 : bBar0 0 = -sonicA0 (deriv φ xB) (θHat xB) (deriv θHat xB))
    (hcompat1 : bBar0' 0 = sonicA1 (deriv φ xB) (θHat xB) (deriv θHat xB))
    (hcompat_high : ∃ C ≥ 0, ∀ s ∈ Icc 0 δ₀,
      |(-bBar0' s / bBar0 s ^ 2 + sonicPhysA1 φ θHat xB) -
        (2 * cornerBeta2 (hodographCoeffC2 eos (sonicRhoOfT ρOfVarpi) 0)
            (sonicPhysA0 φ θHat xB) * s +
          3 * cornerBeta3 (eosHodographF eos ρs 0)
            (-deriv (sonicPhysA0 φ θHat) xB / deriv θHat xB) * s ^ 2 +
          4 * cornerBeta4 (eosHodographF eos ρs 0)
            (hodographCoeffC2 eos (sonicRhoOfT ρOfVarpi) 0)
            (-deriv (sonicC2OfVarpi eos ρOfVarpi) 1)
            (sonicPhysA0 φ θHat xB)
            (-deriv (sonicPhysA1 φ θHat) xB / deriv θHat xB) * s ^ 3)| ≤ C * s ^ 4) :
    let ρOfT := sonicRhoOfT ρOfVarpi
    let Cs := sonicConst eos ρs
    let r₂ := θHat xB
    let barR := hodographBarR eos ρOfT r₂
    let F := fun t ↦ eosHodographF eos (ρOfT t) t
    ∃ δ₁ ∈ Ioc 0 δ₀, δ₁ < 1 ∧
      ∃ (W Z : ℝ × ℝ → ℝ) (Φ Ψ : ℝ × ℝ → ℝ × ℝ),
        let S_open := Ioo 0 δ₁ ×ˢ Ioo 0 δ₁
        let S_closed := Icc 0 δ₁ ×ˢ Icc 0 δ₁
        let Ω_phys := Φ '' S_open
        let Ω_closed := Φ '' S_closed
        let θ := fun z ↦ barR (Ψ z).1 - (Ψ z).2
        let ϖ := fun z ↦ Real.sqrt (1 - (Ψ z).1 ^ 2)
        let ρ := fun z ↦ ρOfVarpi (ϖ z)
        let w := fun z ↦ magnetoAcousticSpeed eos (ρ z)
        let qSpeed := fun z ↦ bernoulliSpeed eos Cs (ρ z)
        let u := fun z ↦ qSpeed z * Real.cos (θ z)
        let v := fun z ↦ qSpeed z * Real.sin (θ z)
        IsOpen Ω_phys ∧ Ω_phys.Nonempty ∧
        ContDiffOn ℝ 1 Ψ Ω_phys ∧ ContinuousOn Ψ Ω_closed ∧
        ContinuousOn θ Ω_closed ∧ ContinuousOn ϖ Ω_closed ∧
        (∀ p ∈ S_closed, Ψ (Φ p) = p) ∧
        (∀ q ∈ Ω_closed, Φ (Ψ q) = q ∧ Ψ q ∈ S_closed) ∧
        IsCharSystemSol eos ρOfVarpi Ω_phys θ ϖ ∧
        (∀ q ∈ Ω_phys,
          charVarW eos ρOfVarpi 1 θ ϖ q = W ((Ψ q).1, θ q) ∧
          charVarZ eos ρOfVarpi 1 θ ϖ q = Z ((Ψ q).1, θ q)) ∧
        (∀ p ∈ Ω_phys,
          (u p = w p * lorentzFactor (w p) * Real.cos (θ p) / (lorentzFactor (qSpeed p) * ϖ p) ∧
            v p = w p * lorentzFactor (w p) * Real.sin (θ p) / (lorentzFactor (qSpeed p) * ϖ p)) ∧
          (0 < qSpeed p ∧ qSpeed p < 1 ∧ 1 < properMach (qSpeed p) (w p) ∧
            properMach (qSpeed p) (w p) = (ϖ p)⁻¹) ∧
          bernoulliQuantity eos (ρ p) (qSpeed p) = Cs ∧ partialSnd u p = partialFst v p ∧
          (let M₁ := machComp (qSpeed p) (w p) (u p)
           let M₂ := machComp (qSpeed p) (w p) (v p)
           (M₁ ^ 2 - 1) * partialFst u p + M₁ * M₂ * (partialFst v p + partialSnd u p) +
             (M₂ ^ 2 - 1) * partialSnd v p = 0)) ∧
        Φ (0, 0) = (xB, φ xB) ∧
        (∀ χ ∈ Icc 0 δ₁,
          let x := (Φ (0, χ)).1
          x ∈ Ux ∧ Φ (0, χ) = (x, φ x) ∧ θ (Φ (0, χ)) = θHat x ∧ ϖ (Φ (0, χ)) = 1 ∧
            θHat x = r₂ - χ) ∧
        (∀ t ∈ Icc 0 δ₁,
          Φ (t, 0) =
            (xB - ∫ s in (0 : ℝ)..t,
                s * (bBar0 s)⁻¹ * Real.cos (barR s + Real.arccos s) / (2 * F s),
              φ xB - ∫ s in (0 : ℝ)..t,
                s * (bBar0 s)⁻¹ * Real.sin (barR s + Real.arccos s) / (2 * F s)) ∧
          θ (Φ (t, 0)) = barR t ∧ ϖ (Φ (t, 0)) = Real.sqrt (1 - t ^ 2) ∧
          W (t, barR t) = bBar0 t) := by
  intro ρOfT Cs r₂ barR F
  -- Step 0: Local `C³` inverse `xOfR` of `θHat` near `xB`
  have hθ_at : ContDiffAt ℝ 3 θHat xB := hθHat_cd.contDiffAt (hUx_open.mem_nhds hxB)
  have hθ_hd : HasDerivAt θHat (deriv θHat xB) xB :=
    (hθ_at.differentiableAt (by norm_num)).hasDerivAt
  have hθ_fd := hθ_hd.hasFDerivAt_equiv hθHat'_neg.ne
  have h3ne : (3 : WithTop ℕ∞) ≠ 0 := by norm_num
  set xOfR := hθ_at.localInverse hθ_fd h3ne
  have hxOfR_r2 : xOfR r₂ = xB := hθ_at.localInverse_apply_image hθ_fd h3ne
  have hxOfR_cd_at : ContDiffAt ℝ 3 xOfR r₂ := hθ_at.to_localInverse hθ_fd h3ne
  have hxOfR_rinv : ∀ᶠ r in 𝓝 r₂, θHat (xOfR r) = r :=
    (hθ_at.hasStrictFDerivAt hθ_fd h3ne).eventually_right_inverse
  have hxOfR_tend : Tendsto xOfR (𝓝 r₂) (𝓝 xB) := hxOfR_r2 ▸ hxOfR_cd_at.continuousAt.tendsto
  have hφ'_cd : ContDiffOn ℝ 2 (deriv φ) Ux :=
    hφ_cd.deriv_of_isOpen hUx_open (m := 2) (by norm_num)
  have hθ'_cd : ContDiffOn ℝ 2 (deriv θHat) Ux :=
    hθHat_cd.deriv_of_isOpen hUx_open (m := 2) (by norm_num)
  have hev_Ux : ∀ᶠ r in 𝓝 r₂, xOfR r ∈ Ux := hxOfR_tend.eventually (hUx_open.mem_nhds hxB)
  have hev_θ' : ∀ᶠ r in 𝓝 r₂, deriv θHat (xOfR r) < 0 :=
    hxOfR_tend.eventually
      ((hθ'_cd.continuousOn.continuousAt (hUx_open.mem_nhds hxB)).eventually_lt
        continuousAt_const hθHat'_neg)
  have hev_den : ∀ᶠ r in 𝓝 r₂, 0 < deriv φ (xOfR r) * Real.sin r + Real.cos r := by
    have hφ'_at : ContinuousAt (fun r ↦ deriv φ (xOfR r)) r₂ :=
      (hxOfR_r2.symm ▸ (hφ'_cd.continuousOn.continuousAt (hUx_open.mem_nhds hxB))).comp
        hxOfR_cd_at.continuousAt
    have hcont : ContinuousAt (fun r ↦ deriv φ (xOfR r) * Real.sin r + Real.cos r) r₂ :=
      (hφ'_at.mul Real.continuous_sin.continuousAt).add Real.continuous_cos.continuousAt
    exact continuousAt_const.eventually_lt hcont (by simpa [hxOfR_r2, r₂] using hden_pos)
  obtain ⟨ε, hε_pos, hball⟩ := Metric.eventually_nhds_iff.mp
    (((hev_Ux.and hev_θ').and (hev_den.and hxOfR_rinv)).and (hxOfR_cd_at.eventually (by norm_num)))
  set Ur := Ioo (r₂ - ε) (r₂ + ε)
  have hUr_props : ∀ r ∈ Ur, xOfR r ∈ Ux ∧ deriv θHat (xOfR r) < 0 ∧
      0 < deriv φ (xOfR r) * Real.sin r + Real.cos r ∧ θHat (xOfR r) = r ∧
      ContDiffAt ℝ 3 xOfR r := fun r hr ↦ by
    obtain ⟨⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, h5⟩ := hball (y := r) (by
      rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hr.1, hr.2])
    exact ⟨h1, h2, h3, h4, h5⟩
  have hxOfR_cd2 : ContDiffOn ℝ 2 xOfR Ur := fun r hr ↦
    ((hUr_props r hr).2.2.2.2.of_le (by norm_num)).contDiffWithinAt
  have hxOfR_d : ∀ r ∈ Ur, HasDerivAt xOfR (deriv θHat (xOfR r))⁻¹ r := fun r hr ↦ by
    obtain ⟨hUx, hθ'n, -, -, hx_cd⟩ := hUr_props r hr
    have hθ_d := ((hθHat_cd.contDiffAt (hUx_open.mem_nhds hUx)).differentiableAt
      (by norm_num)).hasDerivAt
    have hev : ∀ᶠ y in 𝓝 r, θHat (xOfR y) = y :=
      Filter.Eventually.mono (isOpen_Ioo.mem_nhds hr) fun y hy ↦ (hUr_props y hy).2.2.2.1
    exact hθ_d.of_local_left_inverse hx_cd.continuousAt hθ'n.ne hev
  -- Define induced sonic traces `aHat0, aHat1`
  set aHat0 : ℝ → ℝ := fun r ↦ sonicA0 (deriv φ (xOfR r)) r (deriv θHat (xOfR r))
  set aHat1 : ℝ → ℝ := fun r ↦ sonicA1 (deriv φ (xOfR r)) r (deriv θHat (xOfR r))
  have hφ'_comp : ContDiffOn ℝ 2 (fun r ↦ deriv φ (xOfR r)) Ur :=
    hφ'_cd.comp hxOfR_cd2 fun r hr ↦ (hUr_props r hr).1
  have hθ'_comp : ContDiffOn ℝ 2 (fun r ↦ deriv θHat (xOfR r)) Ur :=
    hθ'_cd.comp hxOfR_cd2 fun r hr ↦ (hUr_props r hr).1
  have hden_cd : ContDiffOn ℝ 2 (fun r ↦ deriv φ (xOfR r) * Real.sin r + Real.cos r) Ur :=
    (hφ'_comp.mul Real.contDiff_sin.contDiffOn).add Real.contDiff_cos.contDiffOn
  have haHat0_cd : ContDiffOn ℝ 2 aHat0 Ur :=
    (hθ'_comp.div (contDiffOn_const.mul hden_cd) fun r hr ↦
      mul_ne_zero two_ne_zero (hUr_props r hr).2.2.1.ne').congr fun _ _ ↦ sonicA0_def _ _ _
  have haHat1_cd : ContDiffOn ℝ 2 aHat1 Ur := by
    have hnum : ContDiffOn ℝ 2
        (fun r ↦ aHat0 r * (deriv φ (xOfR r) * Real.cos r - Real.sin r)) Ur :=
      haHat0_cd.mul ((hφ'_comp.mul Real.contDiff_cos.contDiffOn).sub Real.contDiff_sin.contDiffOn)
    have hden2 : ContDiffOn ℝ 2 (fun r ↦ Real.cos r + deriv φ (xOfR r) * Real.sin r) Ur :=
      Real.contDiff_cos.contDiffOn.add (hφ'_comp.mul Real.contDiff_sin.contDiffOn)
    exact (hnum.div hden2 fun r hr ↦ by linarith [(hUr_props r hr).2.2.1]).congr
      fun _ _ ↦ sonicA1_def _ _ _
  set δ_r := min δ₀ (ε / 2)
  have hδ_r_pos : 0 < δ_r := lt_min hδ₀ (half_pos hε_pos)
  have hδ_r_le0 : δ_r ≤ δ₀ := min_le_left _ _
  have hUr_sub : Icc (r₂ - δ_r) r₂ ⊆ Ur := fun r hr ↦
    ⟨by linarith [hr.1, min_le_right δ₀ (ε / 2)], by linarith [hr.2, hε_pos]⟩
  have haHat0_neg : ∀ r ∈ Icc (r₂ - δ_r) r₂, aHat0 r < 0 := fun r hr ↦ by
    dsimp only [aHat0]; rw [sonicA0_def]
    exact div_neg_of_neg_of_pos (hUr_props r (hUr_sub hr)).2.1
      (mul_pos two_pos (hUr_props r (hUr_sub hr)).2.2.1)
  -- Identify `homogA0`, `homogA1` and their derivatives at `0` with `sonicPhysA0`, `sonicPhysA1`
  have hr2_mem : r₂ ∈ Ur := ⟨by linarith, by linarith⟩
  have hphys_a0_eq : ∀ᶠ χ in 𝓝 (0 : ℝ),
      homogA0 aHat0 r₂ χ = sonicPhysA0 φ θHat (xOfR (r₂ - χ)) := by
    filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr hε_pos) hε_pos] with χ hχ
    have hr : r₂ - χ ∈ Ur := ⟨by linarith [hχ.2], by linarith [hχ.1]⟩
    rw [homogA0_def, sonicPhysA0_def]; dsimp only [aHat0]; rw [(hUr_props _ hr).2.2.2.1]
  have hphys_a1_eq : ∀ᶠ χ in 𝓝 (0 : ℝ),
      homogA1 aHat0 aHat1 r₂ χ = sonicPhysA1 φ θHat (xOfR (r₂ - χ)) := by
    filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr hε_pos) hε_pos] with χ hχ
    have hr : r₂ - χ ∈ Ur := ⟨by linarith [hχ.2], by linarith [hχ.1]⟩
    rw [homogA1_def, sonicPhysA1_def]; dsimp only [aHat0, aHat1]; rw [(hUr_props _ hr).2.2.2.1]
  have ha0_0 : homogA0 aHat0 r₂ 0 = sonicPhysA0 φ θHat xB := by
    rw [hphys_a0_eq.self_of_nhds, sub_zero, hxOfR_r2]
  have ha1_0 : homogA1 aHat0 aHat1 r₂ 0 = sonicPhysA1 φ θHat xB := by
    rw [hphys_a1_eq.self_of_nhds, sub_zero, hxOfR_r2]
  -- Smoothness of `sonicPhysA0, sonicPhysA1` at `xB` for chain rule
  have hphys_a0_diff : DifferentiableAt ℝ (sonicPhysA0 φ θHat) xB := by
    have hθ_c := (hθHat_cd.contDiffAt (hUx_open.mem_nhds hxB)).differentiableAt (by norm_num)
    have hφ'_c := (hφ'_cd.contDiffAt (hUx_open.mem_nhds hxB)).differentiableAt (by norm_num)
    have hθ'_c := (hθ'_cd.contDiffAt (hUx_open.mem_nhds hxB)).differentiableAt (by norm_num)
    have hden_d : DifferentiableAt ℝ
        (fun x ↦ deriv φ x * Real.sin (θHat x) + Real.cos (θHat x)) xB :=
      (hφ'_c.fun_mul (Real.differentiable_sin.differentiableAt.comp xB hθ_c)).fun_add
        (Real.differentiable_cos.differentiableAt.comp xB hθ_c)
    have ha0_d : DifferentiableAt ℝ (fun x ↦ sonicA0 (deriv φ x) (θHat x) (deriv θHat x)) xB :=
      (hθ'_c.fun_div (hden_d.const_mul 2)
        (mul_ne_zero two_ne_zero hden_pos.ne')).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun x ↦ sonicA0_def _ _ _)
    have ha0_ne : sonicA0 (deriv φ xB) (θHat xB) (deriv θHat xB) ≠ 0 := by
      rw [sonicA0_def]; exact div_ne_zero hθHat'_neg.ne (mul_ne_zero two_ne_zero hden_pos.ne')
    exact (ha0_d.inv ha0_ne).neg.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun x ↦ sonicPhysA0_def _ _ _)
  have hphys_a1_diff : DifferentiableAt ℝ (sonicPhysA1 φ θHat) xB := by
    have hθ_c := (hθHat_cd.contDiffAt (hUx_open.mem_nhds hxB)).differentiableAt (by norm_num)
    have hφ'_c := (hφ'_cd.contDiffAt (hUx_open.mem_nhds hxB)).differentiableAt (by norm_num)
    have hθ'_c := (hθ'_cd.contDiffAt (hUx_open.mem_nhds hxB)).differentiableAt (by norm_num)
    have hden_d : DifferentiableAt ℝ
        (fun x ↦ deriv φ x * Real.sin (θHat x) + Real.cos (θHat x)) xB :=
      (hφ'_c.fun_mul (Real.differentiable_sin.differentiableAt.comp xB hθ_c)).fun_add
        (Real.differentiable_cos.differentiableAt.comp xB hθ_c)
    have ha0_d : DifferentiableAt ℝ (fun x ↦ sonicA0 (deriv φ x) (θHat x) (deriv θHat x)) xB :=
      (hθ'_c.fun_div (hden_d.const_mul 2)
        (mul_ne_zero two_ne_zero hden_pos.ne')).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun x ↦ sonicA0_def _ _ _)
    have hden2_d : DifferentiableAt ℝ
        (fun x ↦ Real.cos (θHat x) + deriv φ x * Real.sin (θHat x)) xB :=
      (Real.differentiable_cos.differentiableAt.comp xB hθ_c).fun_add
        (hφ'_c.fun_mul (Real.differentiable_sin.differentiableAt.comp xB hθ_c))
    have ha1_d : DifferentiableAt ℝ (fun x ↦ sonicA1 (deriv φ x) (θHat x) (deriv θHat x)) xB :=
      ((ha0_d.fun_mul
        ((hφ'_c.fun_mul (Real.differentiable_cos.differentiableAt.comp xB hθ_c)).fun_sub
          (Real.differentiable_sin.differentiableAt.comp xB hθ_c))).fun_div hden2_d
        (by linarith)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun x ↦ sonicA1_def _ _ _)
    have ha0_ne : sonicA0 (deriv φ xB) (θHat xB) (deriv θHat xB) ≠ 0 := by
      rw [sonicA0_def]; exact div_ne_zero hθHat'_neg.ne (mul_ne_zero two_ne_zero hden_pos.ne')
    exact (ha1_d.fun_div (ha0_d.pow 2) (pow_ne_zero 2 ha0_ne)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun x ↦ sonicPhysA1_def _ _ _)
  have hx_sub_d0 : HasDerivAt (fun χ ↦ xOfR (r₂ - χ)) (-(deriv θHat xB)⁻¹) 0 := by
    have hsub : HasDerivAt (fun χ : ℝ ↦ r₂ - χ) (-1) 0 := by
      simpa using (hasDerivAt_const (0 : ℝ) r₂).fun_sub (hasDerivAt_id (0 : ℝ))
    have h1 := (show HasDerivAt xOfR (deriv θHat (xOfR (r₂ - 0)))⁻¹ (r₂ - 0) by
      simpa using hxOfR_d r₂ hr2_mem).comp (0 : ℝ) hsub
    simpa [Function.comp_def, hxOfR_r2] using h1
  have hda0_0 : deriv (homogA0 aHat0 r₂) 0 = -deriv (sonicPhysA0 φ θHat) xB / deriv θHat xB := by
    have hcomp : HasDerivAt (sonicPhysA0 φ θHat ∘ fun χ ↦ xOfR (r₂ - χ))
        (deriv (sonicPhysA0 φ θHat) xB * -(deriv θHat xB)⁻¹) 0 :=
      (show HasDerivAt (sonicPhysA0 φ θHat) (deriv (sonicPhysA0 φ θHat) xB)
        (xOfR (r₂ - 0)) by simpa [hxOfR_r2] using hphys_a0_diff.hasDerivAt).comp (0 : ℝ) hx_sub_d0
    rw [(hcomp.congr_of_eventuallyEq (hphys_a0_eq.mono fun _ h ↦ h)).deriv]; ring
  have hda1_0 :
      deriv (homogA1 aHat0 aHat1 r₂) 0 = -deriv (sonicPhysA1 φ θHat) xB / deriv θHat xB := by
    have hcomp : HasDerivAt (sonicPhysA1 φ θHat ∘ fun χ ↦ xOfR (r₂ - χ))
        (deriv (sonicPhysA1 φ θHat) xB * -(deriv θHat xB)⁻¹) 0 :=
      (show HasDerivAt (sonicPhysA1 φ θHat) (deriv (sonicPhysA1 φ θHat) xB)
        (xOfR (r₂ - 0)) by simpa [hxOfR_r2] using hphys_a1_diff.hasDerivAt).comp (0 : ℝ) hx_sub_d0
    rw [(hcomp.congr_of_eventuallyEq (hphys_a1_eq.mono fun _ h ↦ h)).deriv]; ring
  -- Step 1: Apply RMHD Theorem 4.1
  obtain ⟨δ, hδ_Ioc, hδ_lt1, hδ_sq, W, Z, hWZ, _, hquad⟩ :=
    theorem_4_1_rmhd_hodograph eos hρs hη hρ_cd hρ_1 (fun ϖ hϖ ↦ (hρ_mem ϖ hϖ).1)
      hδ_r_pos isOpen_Ioo hUr_sub haHat0_cd haHat1_cd haHat0_neg
      (hbBar0'_cont.mono (Icc_subset_Icc_right hδ_r_le0))
      (fun s hs ↦ (hbBar0_deriv s ⟨hs.1, hs.2.trans hδ_r_le0⟩).mono (Icc_subset_Icc_right hδ_r_le0))
      (fun s hs ↦ hbBar0_pos s ⟨hs.1, hs.2.trans hδ_r_le0⟩)
      (by simpa [aHat0, hxOfR_r2, r₂] using hcompat0)
      (by simpa [aHat1, hxOfR_r2, r₂] using hcompat1)
      (by
        obtain ⟨C, hC, hbd⟩ := hcompat_high
        refine ⟨C, hC, fun s hs ↦ ?_⟩
        rw [ha0_0, ha1_0, hda0_0, hda1_0]
        exact hbd s ⟨hs.1, hs.2.trans hδ_r_le0⟩)
  -- Step 2: Path-independence and global injectivity of the inversion map `Φ`
  have hδ_Ioo : δ ∈ Ioo (0 : ℝ) 1 := ⟨hδ_Ioc.1, hδ_lt1⟩
  have hsqrt_Icc : ∀ t ∈ Icc 0 δ, Real.sqrt (1 - t ^ 2) ∈ Ioo (1 - η) (1 + η) := fun t ht ↦
    sqrt_one_sub_sq_mem_Ioo hη (lt_of_le_of_lt
      (sq_le_sq' (by linarith [ht.1, hδ_Ioc.1]) ht.2) hδ_sq)
  have hρOfT_c : ContinuousOn ρOfT (Icc 0 δ) :=
    hρ_cd.continuousOn.comp
      ((continuous_const.sub (continuous_pow 2)).sqrt.continuousOn) hsqrt_Icc
  have hρOfT_mem : ∀ t ∈ Icc 0 δ, ρOfT t ∈ Ioo 0 eos.ρMax := fun t ht ↦
    (hρ_mem _ (hsqrt_Icc t ht)).1
  have hF_c : ContinuousOn F (Icc 0 δ) := by
    have hB_c : ContinuousOn (fun t ↦ eosCoeffB eos (ρOfT t)) (Icc 0 δ) :=
      (contDiffOn_eosCoeffB eos).continuousOn.comp hρOfT_c hρOfT_mem
    exact ((continuousOn_const (c := (1 : ℝ)).sub (continuous_pow 2).continuousOn).mul
      (hB_c.add (continuousOn_const (c := (1 : ℝ)).sub (continuous_pow 2).continuousOn))).congr
      fun _ _ ↦ eosHodographF_def _ _ _
  have hF_pos : ∀ t ∈ Icc 0 δ, 0 < F t := fun t ht ↦
    eosHodographF_pos eos (hρOfT_mem t ht) (by nlinarith [ht.1, ht.2, hδ_lt1])
  have hbarR_c : ContinuousOn barR (Icc 0 δ) := continuousOn_hodographBarR hδ_lt1 hρOfT_c hρOfT_mem
  have hbarR_d : ∀ t ∈ Ioo 0 δ, HasDerivAt barR (t ^ 2 * Real.sqrt (1 - t ^ 2) / F t) t :=
    fun t ht ↦ hasDerivAt_hodographBarR hδ_lt1 hρOfT_c hρOfT_mem ht
  set a₀ := homogA0 aHat0 r₂
  set a₁ := homogA1 aHat0 aHat1 r₂
  have ha₀_c : ContinuousOn a₀ (Icc 0 δ) := by
    have hsub : ContinuousOn (fun χ ↦ r₂ - χ) (Icc 0 δ) := continuousOn_const.sub continuousOn_id
    have hmaps : MapsTo (fun χ ↦ r₂ - χ) (Icc 0 δ) (Icc (r₂ - δ_r) r₂) := fun χ hχ ↦
      ⟨by linarith [hχ.2, hδ_Ioc.2], by linarith [hχ.1]⟩
    exact (((haHat0_cd.continuousOn.mono hUr_sub).comp hsub hmaps).inv₀
      fun χ hχ ↦ (haHat0_neg _ (hmaps hχ)).ne).neg.congr fun _ _ ↦ homogA0_def _ _ _
  have ha₁_c : ContinuousOn a₁ (Icc 0 δ) := by
    have hsub : ContinuousOn (fun χ ↦ r₂ - χ) (Icc 0 δ) := continuousOn_const.sub continuousOn_id
    have hmaps : MapsTo (fun χ ↦ r₂ - χ) (Icc 0 δ) (Icc (r₂ - δ_r) r₂) := fun χ hχ ↦
      ⟨by linarith [hχ.2, hδ_Ioc.2], by linarith [hχ.1]⟩
    exact (((haHat1_cd.continuousOn.mono hUr_sub).comp hsub hmaps).div
      (((haHat0_cd.continuousOn.mono hUr_sub).comp hsub hmaps).pow 2)
      fun χ hχ ↦ pow_ne_zero 2 (haHat0_neg _ (hmaps hχ)).ne).congr
      fun _ _ ↦ homogA1_def _ _ _ _
  set Wt := linearizeW W barR
  set Zt := linearizeZ Z barR
  obtain ⟨hWt_c, hZt_c, hWZ_pos, hWZ_sonic, hWt_char, Wχ, hWχ_c, hWχ_d, hPDE⟩ :=
    linearized_of_isHodographWZSol hWZ hδ_Ioo hρOfT_c hρOfT_mem
  have hpathX : ∀ p ∈ Icc 0 δ ×ˢ Icc 0 δ, invX xB F barR Wt Zt a₁ p =
      invX xB F barR Wt Zt a₁ (0, p.2) + ∫ s in (0 : ℝ)..p.1, invPx F barR Wt s p.2 :=
    fun _ hp ↦ invX_eq_add_integral_fst hδ_Ioo hF_c hF_pos hbarR_c ha₁_c hWt_c hZt_c hquad
      (fun t _ ↦ eosHodographF_def eos (ρOfT t) t) hbarR_d hWχ_c hWχ_d hPDE hp
  have hpathY : ∀ p ∈ Icc 0 δ ×ˢ Icc 0 δ, invY (φ xB) F barR Wt Zt a₁ p =
      invY (φ xB) F barR Wt Zt a₁ (0, p.2) + ∫ s in (0 : ℝ)..p.1, invPy F barR Wt s p.2 :=
    fun _ hp ↦ invY_eq_add_integral_fst hδ_Ioo hF_c hF_pos hbarR_c ha₁_c hWt_c hZt_c hquad
      (fun t _ ↦ eosHodographF_def eos (ρOfT t) t) hbarR_d hWχ_c hWχ_d hPDE hp
  have ha0_0_ne : a₀ 0 ≠ 0 := by
    dsimp only [a₀]; rw [homogA0_def, sub_zero]
    exact neg_ne_zero.mpr (inv_ne_zero (haHat0_neg r₂ ⟨by linarith [hδ_r_pos], le_rfl⟩).ne)
  obtain ⟨δ₁, hδ₁, -, -, -, hinj⟩ := exists_delta_invMap_biLipschitz_inj (xB := xB) (yB := φ xB)
    hδ_Ioo hF_c hF_pos hbarR_c ha₁_c hWt_c hZt_c hquad hpathX hpathY
    (hWZ_sonic 0 ⟨le_rfl, hδ_Ioc.1.le⟩).1 (hWZ_sonic 0 ⟨le_rfl, hδ_Ioc.1.le⟩).2 ha0_0_ne
  -- Step 3: Global `C¹` inverse `Ψ` on `Ω_phys`
  set Φ := invMap xB (φ xB) F barR Wt Zt a₁
  have hSo_sub : Ioo 0 δ₁ ×ˢ Ioo 0 δ₁ ⊆ Icc 0 δ ×ˢ Icc 0 δ :=
    Set.prod_mono ((Ioo_subset_Icc_self).trans (Icc_subset_Icc_right hδ₁.2))
      ((Ioo_subset_Icc_self).trans (Icc_subset_Icc_right hδ₁.2))
  obtain ⟨hΩ_open, Ψ, hΨ_cd, hΨ_cont, hΨ_left, hΨ_right, hΨ_open, h52⟩ :=
    exists_c1_inverse_on_physDomain hδ_Ioo hF_c hF_pos hbarR_c ha₁_c hWt_c hZt_c hquad
      hbarR_d hpathX hpathY hδ₁ hinj (fun p hp ↦ (hWZ_pos p (hSo_sub hp)).1)
      (fun p hp ↦ (hWZ_pos p (hSo_sub hp)).2)
  -- Step 4 & 5: Verify characteristic system `(2.27)` and `(W, Z)` recovery
  set S_open := Ioo 0 δ₁ ×ˢ Ioo 0 δ₁
  set S_closed := Icc 0 δ₁ ×ˢ Icc 0 δ₁
  set Ω_phys := Φ '' S_open
  set Ω_closed := Φ '' S_closed
  set θ : ℝ × ℝ → ℝ := fun z ↦ barR (Ψ z).1 - (Ψ z).2
  set ϖ : ℝ × ℝ → ℝ := fun z ↦ Real.sqrt (1 - (Ψ z).1 ^ 2)
  have hδ₁_lt1 : δ₁ < 1 := lt_of_le_of_lt hδ₁.2 hδ_lt1
  have hbarR_cd1 : ContDiffOn ℝ 1 barR (Ioo 0 δ₁) :=
    contDiffOn_hodographBarR hδ₁_lt1 (hρOfT_c.mono (Icc_subset_Icc_right hδ₁.2))
      (fun s hs ↦ hρOfT_mem s ⟨hs.1, hs.2.trans hδ₁.2⟩)
  have hΨ_mem : ∀ q ∈ Ω_phys, (Ψ q).1 ∈ Ioo 0 δ₁ ∧
      Real.sqrt (1 - (Ψ q).1 ^ 2) ∈ Ioo (1 - η) (1 + η) ∧
      ρOfT (Ψ q).1 = ρOfVarpi (Real.sqrt (1 - (Ψ q).1 ^ 2)) := fun q hq ↦ by
    have hp := hΨ_open q hq
    exact ⟨hp.1, hsqrt_Icc _ ⟨hp.1.1.le, hp.1.2.le.trans hδ₁.2⟩, rfl⟩
  obtain ⟨hcharSol, hcharW, hcharZ⟩ := physSol_satisfies_charSystem hΩ_open isOpen_Ioo
    (convex_Ioo _ _) (fun s hs ↦ lt_trans (sub_pos.mpr hη.2) hs.1)
    (show (1 : ℝ) ∈ Ioo (1 - η) (1 + η) from ⟨by linarith [hη.1], by linarith [hη.1]⟩)
    hρ_cd.continuousOn (fun s hs ↦ (hρ_mem s hs).1) hδ₁_lt1.le hΨ_cd hbarR_cd1 hΨ_mem h52
  -- Step 6: Verify velocity `(5.8)` and quasilinear PDE `(2.16)`
  have hϖ_cd : ContDiffOn ℝ 1 ϖ Ω_phys :=
    (contDiffOn_const.sub ((contDiffOn_fst.comp hΨ_cd (mapsTo_univ _ _)).pow 2)).sqrt fun q hq ↦ by
      have ht := (hΨ_open q hq).1; dsimp; nlinarith [ht.1, ht.2, hδ₁_lt1]
  have hρ_phys_cd : ContDiffOn ℝ 1 (fun q ↦ ρOfVarpi (ϖ q)) Ω_phys :=
    (hρ_cd.of_le (by norm_num)).comp hϖ_cd fun q hq ↦ (hΨ_mem q hq).2.1
  have hvel216 := physSol_velocity_satisfies_216 hΩ_open hcharSol hρ_phys_cd
    (fun q hq ↦ (hρ_mem _ (hΨ_mem q hq).2.1).2.1)
    (fun q hq ↦ (hρ_mem _ (hΨ_mem q hq).2.1).2.2)
  -- Step 7: Boundary traces and continuity on `Ω_closed`
  have hθ_cont : ContinuousOn θ Ω_closed :=
    (hbarR_c.comp (continuous_fst.comp_continuousOn hΨ_cont)
      fun q hq ↦ ⟨(hΨ_right q hq).2.1.1, (hΨ_right q hq).2.1.2.trans hδ₁.2⟩).sub
      (continuous_snd.comp_continuousOn hΨ_cont)
  have hϖ_cont : ContinuousOn ϖ Ω_closed :=
    (continuousOn_const.sub ((continuous_fst.comp_continuousOn hΨ_cont).pow 2)).sqrt
  have hΩ_ne : Ω_phys.Nonempty :=
    ⟨Φ (δ₁ / 2, δ₁ / 2), ⟨(δ₁ / 2, δ₁ / 2),
      ⟨⟨half_pos hδ₁.1, half_lt_self hδ₁.1⟩, ⟨half_pos hδ₁.1, half_lt_self hδ₁.1⟩⟩, rfl⟩⟩
  have hsonic_trace : ∀ χ ∈ Icc 0 δ₁,
      invX xB F barR Wt Zt a₁ (0, χ) = xOfR (r₂ - χ) ∧
      invY (φ xB) F barR Wt Zt a₁ (0, χ) = φ (xOfR (r₂ - χ)) := fun χ hχ ↦ by
    have hr_mem : ∀ u ∈ Icc 0 δ₁, r₂ - u ∈ Ur := fun u hu ↦
      hUr_sub ⟨by linarith [hu.2, hδ₁.2, hδ_Ioc.2], by linarith [hu.1]⟩
    refine invMap_along_sonicCurve hδ₁.1 (hodographBarR_zero _ _ _) hxOfR_r2 rfl
      (ha₀_c.mono (Icc_subset_Icc_right hδ₁.2)) (ha₁_c.mono (Icc_subset_Icc_right hδ₁.2))
      (fun u hu ↦ (hWZ_sonic u ⟨hu.1, hu.2.trans hδ₁.2⟩).1)
      (fun u hu ↦ (hWZ_sonic u ⟨hu.1, hu.2.trans hδ₁.2⟩).2)
      (fun u hu ↦ by
        have hsub : HasDerivAt (fun v : ℝ ↦ r₂ - v) (-1) u := by
          simpa using (hasDerivAt_const u r₂).fun_sub (hasDerivAt_id u)
        have hd := (hxOfR_d (r₂ - u) (hr_mem u hu)).comp u hsub
        exact (hd.congr_deriv (by ring)).hasDerivWithinAt)
      (fun u hu ↦ by
        have hsub : HasDerivAt (fun v : ℝ ↦ r₂ - v) (-1) u := by
          simpa using (hasDerivAt_const u r₂).fun_sub (hasDerivAt_id u)
        have hx_d : HasDerivAt (fun v ↦ xOfR (r₂ - v)) (-(deriv θHat (xOfR (r₂ - u)))⁻¹) u :=
          ((hxOfR_d (r₂ - u) (hr_mem u hu)).comp u hsub).congr_deriv (by ring)
        have hφ_d := ((hφ_cd.contDiffAt
          (hUx_open.mem_nhds (hUr_props _ (hr_mem u hu)).1)).differentiableAt
          (by norm_num)).hasDerivAt
        exact ((hφ_d.comp u hx_d).congr_deriv (by ring)).hasDerivWithinAt)
      (fun u hu ↦ (hUr_props _ (hr_mem u hu)).2.1.ne)
      (fun u hu ↦ by linarith [(hUr_props _ (hr_mem u hu)).2.2.1])
      (fun u _ ↦ by dsimp only [a₀, aHat0]; rw [homogA0_def, sonicA0_def])
      (fun u _ ↦ by dsimp only [a₁, aHat0, aHat1]; rw [homogA1_def, sonicA1_def, sonicA0_def])
      hχ
  refine ⟨δ₁, ⟨hδ₁.1, hδ₁.2.trans (hδ_Ioc.2.trans hδ_r_le0)⟩, hδ₁_lt1, W, Z, Φ, Ψ,
    hΩ_open, hΩ_ne, hΨ_cd, hΨ_cont, hθ_cont, hϖ_cont, hΨ_left, hΨ_right, hcharSol, ?_, hvel216,
    by simp [Φ, invMap_def, invX_def, invY_def], ?_, ?_⟩
  · intro q hq
    refine ⟨?_, ?_⟩
    · rw [hcharW q hq]; dsimp only [Wt]; rw [linearizeW_def, inv_inv]
    · rw [hcharZ q hq]; dsimp only [Zt]; rw [linearizeZ_def, inv_neg, neg_neg, inv_inv]
  · intro χ hχ
    have hp_mem : (0, χ) ∈ S_closed := ⟨⟨le_rfl, hδ₁.1.le⟩, hχ⟩
    have hr_mem : r₂ - χ ∈ Ur := hUr_sub ⟨by linarith [hχ.2, hδ₁.2, hδ_Ioc.2], by linarith [hχ.1]⟩
    obtain ⟨hX, hY⟩ := hsonic_trace χ hχ
    have hΦ_eq : Φ (0, χ) = (xOfR (r₂ - χ), φ (xOfR (r₂ - χ))) := by
      dsimp only [Φ]; rw [invMap_def, hX, hY]
    have hx_eq : (Φ (0, χ)).1 = xOfR (r₂ - χ) := congrArg Prod.fst hΦ_eq
    have hΨ_eq : Ψ (Φ (0, χ)) = (0, χ) := hΨ_left (0, χ) hp_mem
    refine ⟨hx_eq.symm ▸ (hUr_props _ hr_mem).1, by rw [hΦ_eq], ?_, ?_, ?_⟩
    · dsimp only [θ, barR]; rw [hΨ_eq, hodographBarR_zero, hx_eq, (hUr_props _ hr_mem).2.2.2.1]
    · dsimp only [ϖ]; rw [hΨ_eq]; simp
    · rw [hx_eq, (hUr_props _ hr_mem).2.2.2.1]
  · intro t ht
    have hp_mem : (t, 0) ∈ S_closed := ⟨ht, ⟨le_rfl, hδ₁.1.le⟩⟩
    have hΨ_eq : Ψ (Φ (t, 0)) = (t, 0) := hΨ_left (t, 0) hp_mem
    obtain ⟨hX, hY⟩ := invMap_along_posChar (b₀ := homogB0 bBar0) hδ₁_lt1.le
      (fun s hs ↦ hWt_char s ⟨hs.1, hs.2.trans hδ₁.2⟩) ht
    refine ⟨?_, ?_, ?_, hWZ.bc_char t ⟨ht.1, ht.2.trans hδ₁.2⟩⟩
    · dsimp only [Φ]; rw [invMap_def, hX, hY]
      simp only [homogB0_def]
    · dsimp only [θ]; rw [hΨ_eq]; simp
    · dsimp only [ϖ]; rw [hΨ_eq]

/-- Uniqueness of the physical-plane construction: any two classical hodograph solutions
`(W₁, Z₁)` and `(W₂, Z₂)` with the same corner-compatible boundary data coincide on a
neighborhood `hodographDomain barR δ_u`, and therefore generate identical inversion maps
`Φ₁ = Φ₂`, identical open/closed physical domains `Ω_phys`/`Ω_closed`, and identical
physical-plane fields `(θ₁, ϖ₁) = (θ₂, ϖ₂)` for any inverses `Ψ₁, Ψ₂` on `[0, δ₁]²`
(`δ₁ ∈ (0, δ_u]`). -/
theorem theorem_5_1_rmhd_physical_unique (eos : EquationOfState) {ρs η r₂ δ₀ δ xB yB : ℝ}
    {ρOfVarpi aHat0 aHat1 bBar0 bBar0' : ℝ → ℝ} {Ur : Set ℝ} {W₁ Z₁ W₂ Z₂ : ℝ × ℝ → ℝ}
    (hρs : ρs ∈ Ioo 0 eos.ρMax) (hη : η ∈ Ioo (0 : ℝ) 1)
    (hρ_cd : ContDiffOn ℝ 2 ρOfVarpi (Ioo (1 - η) (1 + η))) (hρ_1 : ρOfVarpi 1 = ρs)
    (hρ_mem : ∀ ϖ ∈ Ioo (1 - η) (1 + η), ρOfVarpi ϖ ∈ Ioo 0 eos.ρMax)
    (hδ₀ : 0 < δ₀) (hδ : δ ∈ Ioc 0 δ₀) (hUr_open : IsOpen Ur) (hUr_sub : Icc (r₂ - δ₀) r₂ ⊆ Ur)
    (haHat0_cd : ContDiffOn ℝ 2 aHat0 Ur) (haHat1_cd : ContDiffOn ℝ 2 aHat1 Ur)
    (haHat0_neg : ∀ r ∈ Icc (r₂ - δ₀) r₂, aHat0 r < 0)
    (hbBar0'_cont : ContinuousOn bBar0' (Icc 0 δ₀))
    (hbBar0_deriv : ∀ s ∈ Icc 0 δ₀, HasDerivWithinAt bBar0 (bBar0' s) (Icc 0 δ₀) s)
    (hbBar0_pos : ∀ s ∈ Icc 0 δ₀, 0 < bBar0 s)
    (hcompat0 : bBar0 0 = -aHat0 r₂) (hcompat1 : bBar0' 0 = aHat1 r₂)
    (hcompat_high : ∃ C ≥ 0, ∀ s ∈ Icc 0 δ₀,
      |(-bBar0' s / bBar0 s ^ 2 + homogA1 aHat0 aHat1 r₂ 0) -
        (2 * cornerBeta2 (hodographCoeffC2 eos (sonicRhoOfT ρOfVarpi) 0)
            (homogA0 aHat0 r₂ 0) * s +
          3 * cornerBeta3 (eosHodographF eos ρs 0) (deriv (homogA0 aHat0 r₂) 0) * s ^ 2 +
          4 * cornerBeta4 (eosHodographF eos ρs 0)
            (hodographCoeffC2 eos (sonicRhoOfT ρOfVarpi) 0)
            (-deriv (sonicC2OfVarpi eos ρOfVarpi) 1)
            (homogA0 aHat0 r₂ 0) (deriv (homogA1 aHat0 aHat1 r₂) 0) * s ^ 3)| ≤ C * s ^ 4)
    (hsol₁ : IsHodographWZSol eos (sonicRhoOfT ρOfVarpi) aHat0 aHat1 bBar0 r₂ δ W₁ Z₁)
    (hsol₂ : IsHodographWZSol eos (sonicRhoOfT ρOfVarpi) aHat0 aHat1 bBar0 r₂ δ W₂ Z₂) :
    let ρOfT := sonicRhoOfT ρOfVarpi
    let barR := hodographBarR eos ρOfT r₂
    let F := fun t ↦ eosHodographF eos (ρOfT t) t
    let a₁ := homogA1 aHat0 aHat1 r₂
    let Φ₁ := invMap xB yB F barR (linearizeW W₁ barR) (linearizeZ Z₁ barR) a₁
    let Φ₂ := invMap xB yB F barR (linearizeW W₂ barR) (linearizeZ Z₂ barR) a₁
    ∃ δ_u ∈ Ioc 0 δ, ∀ δ₁ ∈ Ioc 0 δ_u,
      (∀ q ∈ hodographDomain barR δ₁, W₁ q = W₂ q ∧ Z₁ q = Z₂ q) ∧
      (∀ p ∈ Icc 0 δ₁ ×ˢ Icc 0 δ₁, Φ₁ p = Φ₂ p) ∧
      Φ₁ '' (Ioo 0 δ₁ ×ˢ Ioo 0 δ₁) = Φ₂ '' (Ioo 0 δ₁ ×ˢ Ioo 0 δ₁) ∧
      Φ₁ '' (Icc 0 δ₁ ×ˢ Icc 0 δ₁) = Φ₂ '' (Icc 0 δ₁ ×ˢ Icc 0 δ₁) ∧
      ∀ Ψ₁ Ψ₂ : ℝ × ℝ → ℝ × ℝ,
        (∀ p ∈ Icc 0 δ₁ ×ˢ Icc 0 δ₁, Ψ₁ (Φ₁ p) = p) →
        (∀ p ∈ Icc 0 δ₁ ×ˢ Icc 0 δ₁, Ψ₂ (Φ₂ p) = p) →
        ∀ q ∈ Φ₁ '' (Icc 0 δ₁ ×ˢ Icc 0 δ₁),
          Ψ₁ q = Ψ₂ q ∧
          barR (Ψ₁ q).1 - (Ψ₁ q).2 = barR (Ψ₂ q).1 - (Ψ₂ q).2 ∧
          Real.sqrt (1 - (Ψ₁ q).1 ^ 2) = Real.sqrt (1 - (Ψ₂ q).1 ^ 2) := by
  intro ρOfT barR F a₁ Φ₁ Φ₂
  obtain ⟨δ_t, hδ_t, -, -, W, Z, -, huniq, -⟩ :=
    theorem_4_1_rmhd_hodograph eos hρs hη hρ_cd hρ_1 hρ_mem hδ₀ hUr_open hUr_sub
      haHat0_cd haHat1_cd haHat0_neg hbBar0'_cont hbBar0_deriv hbBar0_pos
      hcompat0 hcompat1 hcompat_high
  set δ_u := min δ δ_t
  have hδ_u : δ_u ∈ Ioc 0 δ := ⟨lt_min hδ.1 hδ_t.1, min_le_left _ _⟩
  refine ⟨δ_u, hδ_u, fun δ₁ hδ₁ ↦ ?_⟩
  have hδ₁_δ : δ₁ ∈ Ioc 0 δ := ⟨hδ₁.1, hδ₁.2.trans hδ_u.2⟩
  have hδ₁_t : δ₁ ∈ Ioc 0 δ_t := ⟨hδ₁.1, hδ₁.2.trans (min_le_right _ _)⟩
  have h1 := huniq δ₁ hδ₁_t W₁ Z₁ (hsol₁.restrict hδ₁_δ)
  have h2 := huniq δ₁ hδ₁_t W₂ Z₂ (hsol₂.restrict hδ₁_δ)
  have heq_WZ : ∀ q ∈ hodographDomain barR δ₁, W₁ q = W₂ q ∧ Z₁ q = Z₂ q := fun q hq ↦
    ⟨(h1 q hq).1.trans (h2 q hq).1.symm, (h1 q hq).2.trans (h2 q hq).2.symm⟩
  have heq_linW : ∀ p ∈ Icc 0 δ₁ ×ˢ Icc 0 δ₁, linearizeW W₁ barR p = linearizeW W₂ barR p :=
    fun p hp ↦ by
      rw [linearizeW_def, linearizeW_def, (heq_WZ _ (mapsTo_sq_to_hodograph barR δ₁ hp)).1]
  have heq_linZ : ∀ p ∈ Icc 0 δ₁ ×ˢ Icc 0 δ₁, linearizeZ Z₁ barR p = linearizeZ Z₂ barR p :=
    fun p hp ↦ by
      rw [linearizeZ_def, linearizeZ_def, (heq_WZ _ (mapsTo_sq_to_hodograph barR δ₁ hp)).2]
  have heq_Φ : ∀ p ∈ Icc 0 δ₁ ×ˢ Icc 0 δ₁, Φ₁ p = Φ₂ p := fun _ hp ↦
    invMap_congr heq_linW heq_linZ hp
  have himg_open : Φ₁ '' (Ioo 0 δ₁ ×ˢ Ioo 0 δ₁) = Φ₂ '' (Ioo 0 δ₁ ×ˢ Ioo 0 δ₁) :=
    Set.image_congr fun p hp ↦ heq_Φ p ⟨Ioo_subset_Icc_self hp.1, Ioo_subset_Icc_self hp.2⟩
  have himg_closed : Φ₁ '' (Icc 0 δ₁ ×ˢ Icc 0 δ₁) = Φ₂ '' (Icc 0 δ₁ ×ˢ Icc 0 δ₁) :=
    Set.image_congr heq_Φ
  refine ⟨heq_WZ, heq_Φ, himg_open, himg_closed, fun Ψ₁ Ψ₂ hΨ₁ hΨ₂ q hq ↦ ?_⟩
  rcases hq with ⟨p, hp, rfl⟩
  have hΨ_eq : Ψ₁ (Φ₁ p) = Ψ₂ (Φ₁ p) := by rw [hΨ₁ p hp, heq_Φ p hp, hΨ₂ p hp]
  exact ⟨hΨ_eq, by rw [hΨ_eq], by rw [hΨ_eq]⟩

/-! ### 4. Concrete Magnetized Non-Vacuity Instantiation -/

/-- **Magnetized Non-Vacuity Witness**: on the concrete magnetized equation of state
`quadraticEOS_magnetized` (`κ₀ = 1 / 5 ≠ 0`) with sonic density `ρs = 1 / 2`, flat sonic curve
`φ(x) = 0`, linear sonic angle `θ̂(x) = -x`, and quartic corner-compatible positive-characteristic
datum `b̄₀(t) = (2 + β₂ t² + β₄ t⁴)⁻¹`, every hypothesis of `theorem_4_1_rmhd_hodograph` and
`theorem_5_1_rmhd_physical` holds jointly, yielding a classical supersonic magnetized RMHD
solution `(θ, ϖ, u, v)` on a nonempty open physical domain `Ω_phys`. -/
theorem theorem_4_1_5_1_magnetized_witness :
    let eos := quadraticEOS_magnetized
    let ρs : ℝ := 1 / 2
    let Cs := sonicConst eos ρs
    eos.κ₀ ≠ 0 ∧
    ∃ η ∈ Ioo (0 : ℝ) 1, ∃ ρOfVarpi : ℝ → ℝ,
      ∃ (Ω_phys : Set (ℝ × ℝ)) (θ ϖ : ℝ × ℝ → ℝ),
        IsOpen Ω_phys ∧ Ω_phys.Nonempty ∧
        IsCharSystemSol eos ρOfVarpi Ω_phys θ ϖ ∧
        let ρ := fun z ↦ ρOfVarpi (ϖ z)
        let w := fun z ↦ magnetoAcousticSpeed eos (ρ z)
        let qSpeed := fun z ↦ bernoulliSpeed eos Cs (ρ z)
        let u := fun z ↦ qSpeed z * Real.cos (θ z)
        let v := fun z ↦ qSpeed z * Real.sin (θ z)
        ∀ p ∈ Ω_phys,
          (0 < qSpeed p ∧ qSpeed p < 1 ∧ 1 < properMach (qSpeed p) (w p) ∧
            properMach (qSpeed p) (w p) = (ϖ p)⁻¹) ∧
          bernoulliQuantity eos (ρ p) (qSpeed p) = Cs ∧
          partialSnd u p = partialFst v p ∧
          (let M₁ := machComp (qSpeed p) (w p) (u p)
           let M₂ := machComp (qSpeed p) (w p) (v p)
           (M₁ ^ 2 - 1) * partialFst u p + M₁ * M₂ * (partialFst v p + partialSnd u p) +
             (M₂ ^ 2 - 1) * partialSnd v p = 0) := by
  intro eos ρs Cs
  have hκ : eos.κ₀ ≠ 0 := by
    dsimp only [eos]; rw [quadraticEOS_magnetized_def, quadraticEOS_κ₀]; norm_num
  have hρs : ρs ∈ Ioo 0 eos.ρMax := by
    dsimp only [eos, ρs]; rw [quadraticEOS_magnetized_def]
    exact (sonicConst_quadraticEOS (1 / 5) (by norm_num)).1
  obtain ⟨η, hη, ρOfVarpi, hρ_cd, -, hρ_1, hρ_props⟩ := exists_sonic_rho_of_varpi eos hρs
  set φ : ℝ → ℝ := fun _ ↦ 0
  set θHat : ℝ → ℝ := fun x ↦ -x
  have hφ_cd : ContDiffOn ℝ 3 φ univ := contDiffOn_const
  have hθHat_cd : ContDiffOn ℝ 3 θHat univ := contDiffOn_id.neg
  have hdφ : ∀ x : ℝ, deriv φ x = 0 := fun x ↦ by simp [φ]
  have hdθ : ∀ x : ℝ, deriv θHat x = -1 := fun x ↦ by simp [θHat]
  have hpa0_eq : sonicPhysA0 φ θHat = fun x ↦ 2 * Real.cos x := by
    ext x
    rw [sonicPhysA0_def, sonicA0_def, hdφ x, hdθ x]
    simp only [θHat, zero_mul, zero_add, Real.cos_neg]
    rw [neg_div, inv_neg, neg_neg, one_div, inv_inv]
  have hpa1_ev : sonicPhysA1 φ θHat =ᶠ[𝓝 (0 : ℝ)] fun x ↦ -2 * Real.sin x := by
    filter_upwards [Ioo_mem_nhds (by linarith [Real.pi_pos] : -(Real.pi / 4) < 0)
      (by linarith [Real.pi_pos] : (0 : ℝ) < Real.pi / 4)] with x hx
    have hcos_pos : 0 < Real.cos x := Real.cos_pos_of_mem_Ioo
      ⟨by linarith [hx.1, Real.pi_pos], by linarith [hx.2, Real.pi_pos]⟩
    rw [sonicPhysA1_def, sonicA1_def, sonicA0_def, hdφ x, hdθ x]
    simp only [θHat, zero_mul, zero_add, zero_sub, add_zero, Real.sin_neg, Real.cos_neg, neg_neg]
    field_simp [hcos_pos.ne']
  have hpa0_0 : sonicPhysA0 φ θHat 0 = 2 := by rw [hpa0_eq]; simp
  have hpa1_0 : sonicPhysA1 φ θHat 0 = 0 := by rw [hpa1_ev.self_of_nhds]; simp
  have hdpa0_0 : deriv (sonicPhysA0 φ θHat) 0 = 0 := by
    rw [hpa0_eq]
    have h : HasDerivAt (fun x ↦ 2 * Real.cos x) (2 * -Real.sin 0) 0 :=
      (Real.hasDerivAt_cos 0).const_mul 2
    rw [h.deriv]; simp
  have hdpa1_0 : deriv (sonicPhysA1 φ θHat) 0 = -2 := by
    have h : HasDerivAt (fun x ↦ -2 * Real.sin x) (-2 * Real.cos 0) 0 :=
      (Real.hasDerivAt_sin 0).const_mul (-2)
    rw [(h.congr_of_eventuallyEq hpa1_ev).deriv]; simp
  set ρOfT := sonicRhoOfT ρOfVarpi
  set β₂ := cornerBeta2 (hodographCoeffC2 eos ρOfT 0) 2
  set β₄ := cornerBeta4 (eosHodographF eos ρs 0) (hodographCoeffC2 eos ρOfT 0)
    (-deriv (sonicC2OfVarpi eos ρOfVarpi) 1) 2 (-2)
  set P : ℝ → ℝ := fun t ↦ 2 + β₂ * t ^ 2 + β₄ * t ^ 4
  set P' : ℝ → ℝ := fun t ↦ 2 * β₂ * t + 4 * β₄ * t ^ 3
  set δ₀ := min (1 / 2 : ℝ) (1 / (|β₂| + |β₄| + 1))
  have hδ₀ : 0 < δ₀ := lt_min (by norm_num) (div_pos one_pos (by positivity))
  have hP_gt1 : ∀ s ∈ Icc 0 δ₀, 1 < P s := fun s hs ↦ by
    have hs1 : s ≤ 1 / 2 := hs.2.trans (min_le_left _ _)
    have hs_den : s ≤ 1 / (|β₂| + |β₄| + 1) := hs.2.trans (min_le_right _ _)
    have hpow2 : s ^ 2 ≤ s := by nlinarith [hs.1, hs1]
    have hpow4 : s ^ 4 ≤ s := by nlinarith [hs.1, hs1, hpow2]
    have habs : |β₂ * s ^ 2 + β₄ * s ^ 4| ≤ (|β₂| + |β₄|) * s := by
      have htri := abs_add_le (β₂ * s ^ 2) (β₄ * s ^ 4)
      rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg s),
        abs_of_nonneg (by positivity : 0 ≤ s ^ 4)] at htri
      nlinarith [abs_nonneg β₂, abs_nonneg β₄]
    have hlt1 : (|β₂| + |β₄|) * s < 1 := by
      have hden_pos : 0 < |β₂| + |β₄| + 1 := by positivity
      calc (|β₂| + |β₄|) * s ≤ (|β₂| + |β₄|) * (1 / (|β₂| + |β₄| + 1)) :=
            mul_le_mul_of_nonneg_left hs_den (by positivity)
        _ < (|β₂| + |β₄| + 1) * (1 / (|β₂| + |β₄| + 1)) := by nlinarith [div_pos one_pos hden_pos]
        _ = 1 := by field_simp [hden_pos.ne']
    have hge := (abs_le.mp habs).1
    dsimp only [P]; linarith
  set bBar0 : ℝ → ℝ := fun t ↦ (P t)⁻¹
  set bBar0' : ℝ → ℝ := fun t ↦ -P' t / P t ^ 2
  have hP_d : ∀ s : ℝ, HasDerivAt P (P' s) s := fun s ↦ by
    have h1 := ((hasDerivAt_const s (2 : ℝ)).fun_add
      ((hasDerivAt_pow 2 s).const_mul β₂)).fun_add ((hasDerivAt_pow 4 s).const_mul β₄)
    exact h1.congr_deriv (by dsimp only [P']; ring)
  have hP_c : Continuous P := continuous_const.add
    (continuous_const.mul (continuous_pow 2)) |>.add (continuous_const.mul (continuous_pow 4))
  have hP'_c : Continuous P' :=
    (continuous_const.mul continuous_id).add (continuous_const.mul (continuous_pow 3))
  have hbBar0_pos : ∀ s ∈ Icc 0 δ₀, 0 < bBar0 s := fun s hs ↦
    inv_pos.mpr (by linarith [hP_gt1 s hs])
  have hbBar0_deriv : ∀ s ∈ Icc 0 δ₀, HasDerivWithinAt bBar0 (bBar0' s) (Icc 0 δ₀) s :=
    fun s hs ↦ ((hP_d s).inv (by linarith [hP_gt1 s hs])).hasDerivWithinAt
  have hbBar0'_cont : ContinuousOn bBar0' (Icc 0 δ₀) :=
    (hP'_c.neg.continuousOn).div (hP_c.continuousOn.pow 2) fun s hs ↦
      pow_ne_zero 2 (by linarith [hP_gt1 s hs])
  have hcompat0 : bBar0 0 = -sonicA0 (deriv φ 0) (θHat 0) (deriv θHat 0) := by
    rw [sonicA0_def, hdφ 0, hdθ 0]; dsimp only [bBar0, P, θHat]; norm_num
  have hcompat1 : bBar0' 0 = sonicA1 (deriv φ 0) (θHat 0) (deriv θHat 0) := by
    rw [sonicA1_def, sonicA0_def, hdφ 0, hdθ 0]; dsimp only [bBar0', P', P, θHat]; norm_num
  have hcompat_high : ∃ C ≥ 0, ∀ s ∈ Icc 0 δ₀,
      |(-bBar0' s / bBar0 s ^ 2 + sonicPhysA1 φ θHat 0) -
        (2 * cornerBeta2 (hodographCoeffC2 eos ρOfT 0) (sonicPhysA0 φ θHat 0) * s +
          3 * cornerBeta3 (eosHodographF eos ρs 0)
            (-deriv (sonicPhysA0 φ θHat) 0 / deriv θHat 0) * s ^ 2 +
          4 * cornerBeta4 (eosHodographF eos ρs 0) (hodographCoeffC2 eos ρOfT 0)
            (-deriv (sonicC2OfVarpi eos ρOfVarpi) 1) (sonicPhysA0 φ θHat 0)
            (-deriv (sonicPhysA1 φ θHat) 0 / deriv θHat 0) * s ^ 3)| ≤ C * s ^ 4 := by
    refine ⟨0, le_rfl, fun s hs ↦ ?_⟩
    have hPne : P s ≠ 0 := by linarith [hP_gt1 s hs]
    rw [hpa0_0, hpa1_0, hdpa0_0, hdpa1_0, hdθ 0]
    have h1 : -bBar0' s / bBar0 s ^ 2 = P' s := by
      dsimp only [bBar0', bBar0]; field_simp [hPne]
    rw [h1, show (-0 / -1 : ℝ) = 0 by norm_num, show (- -2 / -1 : ℝ) = -2 by norm_num,
      cornerBeta3_def]
    simp only [mul_zero, neg_zero, zero_div, zero_mul, add_zero]
    dsimp only [P', β₂, β₄]
    have hzero : (2 * cornerBeta2 (hodographCoeffC2 eos ρOfT 0) 2 * s +
        4 * cornerBeta4 (eosHodographF eos ρs 0) (hodographCoeffC2 eos ρOfT 0)
          (-deriv (sonicC2OfVarpi eos ρOfVarpi) 1) 2 (-2) * s ^ 3) -
      (2 * cornerBeta2 (hodographCoeffC2 eos ρOfT 0) 2 * s +
        4 * cornerBeta4 (eosHodographF eos ρs 0) (hodographCoeffC2 eos ρOfT 0)
          (-deriv (sonicC2OfVarpi eos ρOfVarpi) 1) 2 (-2) * s ^ 3) = 0 := sub_self _
    rw [hzero, abs_zero]
  obtain ⟨δ₁, -, -, W, Z, Φ, Ψ, hΩ_open, hΩ_ne, -, -, -, -, -, -, hcharSol, -, hvel216, -⟩ :=
    theorem_5_1_rmhd_physical eos hρs hη hρ_cd hρ_1
      (fun ϖ hϖ ↦ let hp := hρ_props ϖ hϖ; ⟨hp.1, hp.2.1, hp.2.2.1⟩)
      isOpen_univ (mem_univ 0) hφ_cd hθHat_cd
      (by rw [hdθ 0]; norm_num) (by rw [hdφ 0]; dsimp only [θHat]; norm_num)
      hδ₀ hbBar0'_cont hbBar0_deriv hbBar0_pos hcompat0 hcompat1 hcompat_high
  exact ⟨hκ, η, hη, ρOfVarpi, Φ '' (Ioo 0 δ₁ ×ˢ Ioo 0 δ₁),
    fun z ↦ hodographBarR eos ρOfT (θHat 0) (Ψ z).1 - (Ψ z).2,
    fun z ↦ Real.sqrt (1 - (Ψ z).1 ^ 2),
    hΩ_open, hΩ_ne, hcharSol, fun p hp ↦ (hvel216 p hp).2⟩

end Papers.arxiv_2306_13974
