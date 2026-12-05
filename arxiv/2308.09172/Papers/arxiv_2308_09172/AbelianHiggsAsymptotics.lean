module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lukasz Stepien, Krzysztof Pomorski,
   "Bogomolny approach in description of superconducting structures", arXiv:2308.09172 (v1),
   https://arxiv.org/abs/2308.09172v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.SecondKind
public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2308_09172.AbelianHiggs2D

import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Bounds
import PaperLib.Analysis.SpecialFunctions.ModifiedBesselHolographic
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Function.L1Space.HasFiniteIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Integral.PolarCoord

/-!
# 2+1D Abelian Higgs Reduction, Static EL Equations, Flux Quantization, and Asymptotics

Extends `Papers.arxiv_2308_09172.AbelianHiggs2D` with Section 3 of Stępień–Pomorski:
2+1D Abelian Higgs Lagrangian and static reduction, 2D static Euler–Lagrange equations and
Bogomolny implication, quantized annular flux and smooth `n = 1` finite-energy vortex witness,
large-$r$ Bessel asymptotics and small-$r$ core identities, and Section 3 errata. Standard axioms.
-/

public section

namespace Papers.arxiv_2308_09172

open MeasureTheory Filter
open scoped Topology

/-! ### 1. 2+1D Abelian Higgs Lagrangian and Static Reduction -/

/-- Minkowski metric diagonal signature `(-1, 1, 1)` in 2+1 dimensions. -/
noncomputable def minkowskiSign2Plus1 : Fin 3 → ℝ | 0 => -1 | 1 => 1 | 2 => 1

/-- Unapplied definitional unfolding for `minkowskiSign2Plus1`. -/
theorem minkowskiSign2Plus1_def : minkowskiSign2Plus1 =
    fun μ : Fin 3 ↦ match μ with | 0 => -1 | 1 => 1 | 2 => 1 := by ext μ; fin_cases μ <;> rfl

/-- Evaluation formula for `minkowskiSign2Plus1`. -/
@[simp] theorem minkowskiSign2Plus1_apply (μ : Fin 3) : minkowskiSign2Plus1 μ =
    match μ with | 0 => -1 | 1 => 1 | 2 => 1 := by fin_cases μ <;> rfl

/-- Minkowski contraction $F_{\mu\nu} F^{\mu\nu}$ of a 2+1D tensor in `(-, +, +)` signature. -/
noncomputable def maxwellContraction2Plus1 (F : Fin 3 → Fin 3 → ℝ) : ℝ :=
  ∑ μ : Fin 3, ∑ ν : Fin 3, minkowskiSign2Plus1 μ * minkowskiSign2Plus1 ν * F μ ν * F μ ν

/-- Unapplied definitional unfolding for `maxwellContraction2Plus1`. -/
theorem maxwellContraction2Plus1_def : maxwellContraction2Plus1 = fun F : Fin 3 → Fin 3 → ℝ ↦
    ∑ μ : Fin 3, ∑ ν : Fin 3, minkowskiSign2Plus1 μ * minkowskiSign2Plus1 ν * F μ ν * F μ ν := by
  unfold maxwellContraction2Plus1; rfl

/-- Evaluation formula for `maxwellContraction2Plus1`. -/
@[simp] theorem maxwellContraction2Plus1_apply (F : Fin 3 → Fin 3 → ℝ) :
    maxwellContraction2Plus1 F = ∑ μ : Fin 3, ∑ ν : Fin 3,
      minkowskiSign2Plus1 μ * minkowskiSign2Plus1 ν * F μ ν * F μ ν := by
  unfold maxwellContraction2Plus1; rfl

/-- For an antisymmetric 2+1D tensor `F`, $F_{\mu\nu} F^{\mu\nu} = 2(B_z^2 - E_x^2 - E_y^2)$. -/
theorem maxwellContraction2Plus1_eq_of_skew (F : Fin 3 → Fin 3 → ℝ)
    (hF : ∀ μ ν, F μ ν = -F ν μ) :
    maxwellContraction2Plus1 F = 2 * (F 1 2 ^ 2 - (F 0 1 ^ 2 + F 0 2 ^ 2)) := by
  have h00 : F 0 0 = 0 := by linarith [hF 0 0]
  have h11 : F 1 1 = 0 := by linarith [hF 1 1]
  have h22 : F 2 2 = 0 := by linarith [hF 2 2]
  rw [maxwellContraction2Plus1_apply, Fin.sum_univ_three]
  simp only [Fin.sum_univ_three, minkowskiSign2Plus1_apply]
  rw [h00, h11, h22, hF 1 0, hF 2 0, hF 2 1]; ring

/-- Maxwell term `-(1 / 4) * F_{μν} F^{μν} = (1 / 2) * (Ex^2 + Ey^2 - Bz^2)` for skew `F`. -/
theorem neg_one_fourth_maxwellContraction2Plus1 (F : Fin 3 → Fin 3 → ℝ)
    (hF : ∀ μ ν, F μ ν = -F ν μ) :
    -(1 / 4 : ℝ) * maxwellContraction2Plus1 F =
      (1 / 2 : ℝ) * (F 0 1 ^ 2 + F 0 2 ^ 2 - F 1 2 ^ 2) := by
  rw [maxwellContraction2Plus1_eq_of_skew F hF]; ring

/-- Charge-$2e$ 2+1D Abelian Higgs Lagrangian density in `(-, +, +)` signature. -/
noncomputable def abelianHiggsLagrangian2Plus1 (e beta eta : ℝ)
    (A0 Ax Ay : ℝ × ℝ × ℝ → ℝ) (psi : ℝ × ℝ × ℝ → ℂ) (q : ℝ × ℝ × ℝ) : ℝ :=
  (1 / 2 : ℝ) * ((deriv (fun s ↦ Ax (s, q.2.1, q.2.2)) q.1 -
      deriv (fun s ↦ A0 (q.1, s, q.2.2)) q.2.1) ^ 2 + (deriv (fun s ↦ Ay (s, q.2.1, q.2.2)) q.1 -
      deriv (fun s ↦ A0 (q.1, q.2.1, s)) q.2.2) ^ 2 - (deriv (fun s ↦ Ay (q.1, s, q.2.2)) q.2.1 -
      deriv (fun s ↦ Ax (q.1, q.2.1, s)) q.2.2) ^ 2) +
    ‖deriv (fun s ↦ psi (s, q.2.1, q.2.2)) q.1 - 2 * Complex.I * (e : ℂ) * (A0 q : ℂ) *
      psi q‖ ^ 2 - ‖deriv (fun s ↦ psi (q.1, s, q.2.2)) q.2.1 -
      2 * Complex.I * (e : ℂ) * (Ax q : ℂ) * psi q‖ ^ 2 - ‖deriv (fun s ↦ psi (q.1, q.2.1, s))
      q.2.2 - 2 * Complex.I * (e : ℂ) * (Ay q : ℂ) * psi q‖ ^ 2 -
    (beta / 4 : ℝ) * (‖psi q‖ ^ 2 - eta ^ 2) ^ 2

/-- Unapplied definitional unfolding for `abelianHiggsLagrangian2Plus1`. -/
theorem abelianHiggsLagrangian2Plus1_def : abelianHiggsLagrangian2Plus1 =
    fun (e beta eta : ℝ) (A0 Ax Ay : ℝ × ℝ × ℝ → ℝ) (psi : ℝ × ℝ × ℝ → ℂ) (q : ℝ × ℝ × ℝ) ↦
      (1 / 2 : ℝ) * ((deriv (fun s ↦ Ax (s, q.2.1, q.2.2)) q.1 -
          deriv (fun s ↦ A0 (q.1, s, q.2.2)) q.2.1) ^ 2 + (deriv (fun s ↦ Ay (s, q.2.1, q.2.2))
          q.1 - deriv (fun s ↦ A0 (q.1, q.2.1, s)) q.2.2) ^ 2 - (deriv (fun s ↦ Ay (q.1, s,
          q.2.2)) q.2.1 - deriv (fun s ↦ Ax (q.1, q.2.1, s)) q.2.2) ^ 2) +
        ‖deriv (fun s ↦ psi (s, q.2.1, q.2.2)) q.1 - 2 * Complex.I * (e : ℂ) * (A0 q : ℂ) *
          psi q‖ ^ 2 - ‖deriv (fun s ↦ psi (q.1, s, q.2.2)) q.2.1 - 2 * Complex.I * (e : ℂ) *
          (Ax q : ℂ) * psi q‖ ^ 2 - ‖deriv (fun s ↦ psi (q.1, q.2.1, s)) q.2.2 - 2 * Complex.I *
          (e : ℂ) * (Ay q : ℂ) * psi q‖ ^ 2 - (beta / 4 : ℝ) * (‖psi q‖ ^ 2 - eta ^ 2) ^ 2 := by
  unfold abelianHiggsLagrangian2Plus1; rfl

/-- Evaluation formula for `abelianHiggsLagrangian2Plus1`. -/
@[simp] theorem abelianHiggsLagrangian2Plus1_apply (e beta eta : ℝ)
    (A0 Ax Ay : ℝ × ℝ × ℝ → ℝ) (psi : ℝ × ℝ × ℝ → ℂ) (q : ℝ × ℝ × ℝ) :
    abelianHiggsLagrangian2Plus1 e beta eta A0 Ax Ay psi q =
      (1 / 2 : ℝ) * ((deriv (fun s ↦ Ax (s, q.2.1, q.2.2)) q.1 -
          deriv (fun s ↦ A0 (q.1, s, q.2.2)) q.2.1) ^ 2 + (deriv (fun s ↦ Ay (s, q.2.1, q.2.2))
          q.1 - deriv (fun s ↦ A0 (q.1, q.2.1, s)) q.2.2) ^ 2 - (deriv (fun s ↦ Ay (q.1, s,
          q.2.2)) q.2.1 - deriv (fun s ↦ Ax (q.1, q.2.1, s)) q.2.2) ^ 2) +
        ‖deriv (fun s ↦ psi (s, q.2.1, q.2.2)) q.1 - 2 * Complex.I * (e : ℂ) * (A0 q : ℂ) *
          psi q‖ ^ 2 - ‖deriv (fun s ↦ psi (q.1, s, q.2.2)) q.2.1 - 2 * Complex.I * (e : ℂ) *
          (Ax q : ℂ) * psi q‖ ^ 2 - ‖deriv (fun s ↦ psi (q.1, q.2.1, s)) q.2.2 - 2 * Complex.I *
          (e : ℂ) * (Ay q : ℂ) * psi q‖ ^ 2 - (beta / 4 : ℝ) * (‖psi q‖ ^ 2 - eta ^ 2) ^ 2 := by
  unfold abelianHiggsLagrangian2Plus1; rfl

/-- Static temporal-gauge reduction: `-abelianHiggsLagrangian2Plus1` equals `glHamiltonian2D`. -/
theorem abelianHiggsLagrangian2Plus1_static (e beta eta : ℝ)
    (Ax Ay : ℝ × ℝ → ℝ) (psi : ℝ × ℝ → ℂ) (t : ℝ) (p : ℝ × ℝ) :
    -abelianHiggsLagrangian2Plus1 e beta eta (fun _ ↦ 0) (fun q ↦ Ax q.2)
        (fun q ↦ Ay q.2) (fun q ↦ psi q.2) (t, p) = glHamiltonian2D e beta eta Ax Ay psi p := by
  simp only [abelianHiggsLagrangian2Plus1_apply, glHamiltonian2D_apply, covDerivX_apply,
    covDerivY_apply, magFieldZ_apply, partialX_apply, partialY_apply, partialRealX_apply,
    partialRealY_apply, deriv_const', Complex.ofReal_zero, mul_zero, sub_zero, zero_sub]
  norm_num; ring

/-! ### 2. Static 2D Euler–Lagrange Equations and Bogomolny Implication -/

/-- Function-valued `x`-covariant derivative map `q ↦ covDerivX e Ax psi q`. -/
noncomputable def covDerivXFn (e : ℝ) (Ax : ℝ × ℝ → ℝ) (psi : ℝ × ℝ → ℂ) : ℝ × ℝ → ℂ :=
  fun q ↦ covDerivX e Ax psi q

/-- Unapplied definitional unfolding for `covDerivXFn`. -/
theorem covDerivXFn_def :
    covDerivXFn = fun e Ax psi q ↦ covDerivX e Ax psi q := by unfold covDerivXFn; rfl

/-- Evaluation formula for `covDerivXFn`. -/
@[simp] theorem covDerivXFn_apply (e : ℝ) (Ax : ℝ × ℝ → ℝ) (psi : ℝ × ℝ → ℂ) (q : ℝ × ℝ) :
    covDerivXFn e Ax psi q = covDerivX e Ax psi q := by unfold covDerivXFn; rfl

/-- Function-valued `y`-covariant derivative map `q ↦ covDerivY e Ay psi q`. -/
noncomputable def covDerivYFn (e : ℝ) (Ay : ℝ × ℝ → ℝ) (psi : ℝ × ℝ → ℂ) : ℝ × ℝ → ℂ :=
  fun q ↦ covDerivY e Ay psi q

/-- Unapplied definitional unfolding for `covDerivYFn`. -/
theorem covDerivYFn_def :
    covDerivYFn = fun e Ay psi q ↦ covDerivY e Ay psi q := by unfold covDerivYFn; rfl

/-- Evaluation formula for `covDerivYFn`. -/
@[simp] theorem covDerivYFn_apply (e : ℝ) (Ay : ℝ × ℝ → ℝ) (psi : ℝ × ℝ → ℂ) (q : ℝ × ℝ) :
    covDerivYFn e Ay psi q = covDerivY e Ay psi q := by unfold covDerivYFn; rfl

/-- Static 2D gauged Ginzburg–Landau Euler–Lagrange equations at `p : ℝ × ℝ`. -/
def IsAbelianHiggsStaticEL (e beta eta : ℝ) (Ax Ay : ℝ × ℝ → ℝ)
    (psi : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : Prop :=
  covDerivX e Ax (covDerivX e Ax psi) p + covDerivY e Ay (covDerivY e Ay psi) p =
      ((beta / 2 * (‖psi p‖ ^ 2 - eta ^ 2) : ℝ) : ℂ) * psi p ∧
    partialRealY (magFieldZ Ax Ay) p - 4 * e * (star (psi p) * covDerivX e Ax psi p).im = 0 ∧
    -partialRealX (magFieldZ Ax Ay) p - 4 * e * (star (psi p) * covDerivY e Ay psi p).im = 0

/-- Unapplied definitional unfolding for `IsAbelianHiggsStaticEL`. -/
theorem isAbelianHiggsStaticEL_def : IsAbelianHiggsStaticEL = fun e beta eta Ax Ay psi p ↦
    covDerivX e Ax (covDerivX e Ax psi) p + covDerivY e Ay (covDerivY e Ay psi) p =
        ((beta / 2 * (‖psi p‖ ^ 2 - eta ^ 2) : ℝ) : ℂ) * psi p ∧
      partialRealY (magFieldZ Ax Ay) p - 4 * e * (star (psi p) * covDerivX e Ax psi p).im = 0 ∧
      -partialRealX (magFieldZ Ax Ay) p -
        4 * e * (star (psi p) * covDerivY e Ay psi p).im = 0 := by
  unfold IsAbelianHiggsStaticEL; rfl

/-- Characterization lemma for `IsAbelianHiggsStaticEL`. -/
@[simp] theorem isAbelianHiggsStaticEL_iff (e beta eta : ℝ) (Ax Ay : ℝ × ℝ → ℝ)
    (psi : ℝ × ℝ → ℂ) (p : ℝ × ℝ) :
    IsAbelianHiggsStaticEL e beta eta Ax Ay psi p ↔
      covDerivX e Ax (covDerivX e Ax psi) p + covDerivY e Ay (covDerivY e Ay psi) p =
          ((beta / 2 * (‖psi p‖ ^ 2 - eta ^ 2) : ℝ) : ℂ) * psi p ∧
        partialRealY (magFieldZ Ax Ay) p - 4 * e * (star (psi p) * covDerivX e Ax psi p).im = 0 ∧
        -partialRealX (magFieldZ Ax Ay) p -
          4 * e * (star (psi p) * covDerivY e Ay psi p).im = 0 := by
  unfold IsAbelianHiggsStaticEL; rfl

section SecondOrderHelpers

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma hasDerivAt_sliceX' {g : ℝ × ℝ → E} {f' : ℝ × ℝ →L[ℝ] E} {p : ℝ × ℝ}
    (hg : HasFDerivAt g f' p) : HasDerivAt (fun t ↦ g (t, p.2)) (f' (1, 0)) p.1 := by
  simpa [Function.comp_def] using (hg.comp p.1 ((hasFDerivAt_id (𝕜 := ℝ) p.1).prodMk
    (hasFDerivAt_const p.2 p.1))).hasDerivAt

private lemma hasDerivAt_sliceY' {g : ℝ × ℝ → E} {f' : ℝ × ℝ →L[ℝ] E} {p : ℝ × ℝ}
    (hg : HasFDerivAt g f' p) : HasDerivAt (fun t ↦ g (p.1, t)) (f' (0, 1)) p.2 := by
  simpa [Function.comp_def] using (hg.comp p.2 ((hasFDerivAt_const p.1 p.2).prodMk
    (hasFDerivAt_id (𝕜 := ℝ) p.2))).hasDerivAt

private lemma partial_second_info' {g : ℝ × ℝ → E} {p : ℝ × ℝ} (hg : ContDiffAt ℝ 2 g p) :
    DifferentiableAt ℝ (fun q ↦ deriv (fun t ↦ g (t, q.2)) q.1) p ∧
      DifferentiableAt ℝ (fun q ↦ deriv (fun t ↦ g (q.1, t)) q.2) p ∧
      deriv (fun t ↦ deriv (fun s ↦ g (s, t)) p.1) p.2 =
        deriv (fun t ↦ deriv (fun s ↦ g (t, s)) p.2) p.1 := by
  rcases (contDiffAt_succ_iff_hasFDerivAt.mp (hg : ContDiffAt ℝ ((1 : ℕ) + 1) g p)) with
    ⟨f', ⟨u, hu, hfu⟩, hf'1⟩
  have hf' : ∀ᶠ q in 𝓝 p, HasFDerivAt g (f' q) q := Filter.eventually_of_mem hu hfu
  have hf'd : DifferentiableAt ℝ f' p := hf'1.differentiableAt (by norm_num)
  have heqX : (fun q ↦ deriv (fun t ↦ g (t, q.2)) q.1) =ᶠ[𝓝 p] fun q ↦ f' q (1, 0) :=
    hf'.mono fun _ hq ↦ (hasDerivAt_sliceX' hq).deriv
  have heqY : (fun q ↦ deriv (fun t ↦ g (q.1, t)) q.2) =ᶠ[𝓝 p] fun q ↦ f' q (0, 1) :=
    hf'.mono fun _ hq ↦ (hasDerivAt_sliceY' hq).deriv
  have happX := hf'd.clm_apply (differentiableAt_const (1, 0))
  have happY := hf'd.clm_apply (differentiableAt_const (0, 1))
  have h1X : (fun t ↦ deriv (fun s ↦ g (s, t)) p.1) =ᶠ[𝓝 p.2] fun t ↦ f' (p.1, t) (1, 0) :=
    heqX.comp_tendsto (continuous_const.prodMk continuous_id).continuousAt
  have h1Y : (fun t ↦ deriv (fun s ↦ g (t, s)) p.2) =ᶠ[𝓝 p.1] fun t ↦ f' (t, p.2) (0, 1) :=
    heqY.comp_tendsto (continuous_id.prodMk continuous_const).continuousAt
  have hYX : deriv (fun t ↦ deriv (fun s ↦ g (s, t)) p.1) p.2 = fderiv ℝ f' p (0, 1) (1, 0) := by
    rw [h1X.deriv_eq, (hasDerivAt_sliceY' happX.hasFDerivAt).deriv]
    simpa [Function.comp_def] using congrArg (fun L : ℝ × ℝ →L[ℝ] E ↦ L (0, 1))
      ((ContinuousLinearMap.apply ℝ E (1, 0)).hasFDerivAt.comp p hf'd.hasFDerivAt).fderiv
  have hXY : deriv (fun t ↦ deriv (fun s ↦ g (t, s)) p.2) p.1 = fderiv ℝ f' p (1, 0) (0, 1) := by
    rw [h1Y.deriv_eq, (hasDerivAt_sliceX' happY.hasFDerivAt).deriv]
    simpa [Function.comp_def] using congrArg (fun L : ℝ × ℝ →L[ℝ] E ↦ L (1, 0))
      ((ContinuousLinearMap.apply ℝ E (0, 1)).hasFDerivAt.comp p hf'd.hasFDerivAt).fderiv
  have hfeq : fderiv ℝ g =ᶠ[𝓝 p] f' := hf'.mono fun _ hq ↦ hq.fderiv
  refine ⟨happX.congr_of_eventuallyEq heqX, happY.congr_of_eventuallyEq heqY, ?_⟩
  rw [hYX, hXY, ← hfeq.fderiv_eq, (hg.isSymmSndFDerivAt (by norm_num)).eq]

end SecondOrderHelpers

private lemma hasDerivAt_ofReal' {g : ℝ → ℝ} {g' x : ℝ} (hg : HasDerivAt g g' x) :
    HasDerivAt (fun t ↦ (g t : ℂ)) (g' : ℂ) x :=
  Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x hg

private lemma hasDerivAt_partialX' {psi : ℝ × ℝ → ℂ} {p : ℝ × ℝ} (h : DifferentiableAt ℝ psi p) :
    HasDerivAt (fun t ↦ psi (t, p.2)) (partialX psi p) p.1 := by
  have hd := hasDerivAt_sliceX' h.hasFDerivAt; rwa [partialX_apply, hd.deriv]

private lemma hasDerivAt_partialY' {psi : ℝ × ℝ → ℂ} {p : ℝ × ℝ} (h : DifferentiableAt ℝ psi p) :
    HasDerivAt (fun t ↦ psi (p.1, t)) (partialY psi p) p.2 := by
  have hd := hasDerivAt_sliceY' h.hasFDerivAt; rwa [partialY_apply, hd.deriv]

/-- Gauge-covariant derivative commutator identity on $C^2$ order parameter and $C^1$ gauge
fields: $[D_x, D_y]\psi = -2 i e B_z \psi$. -/
theorem covDeriv_commutator_eq {e : ℝ} {Ax Ay : ℝ × ℝ → ℝ} {psi : ℝ × ℝ → ℂ} {p : ℝ × ℝ}
    (hpsi : ContDiffAt ℝ 2 psi p) (hAx : ContDiffAt ℝ 1 Ax p) (hAy : ContDiffAt ℝ 1 Ay p) :
    covDerivX e Ax (covDerivYFn e Ay psi) p - covDerivY e Ay (covDerivXFn e Ax psi) p =
      -2 * Complex.I * (e : ℂ) * (magFieldZ Ax Ay p : ℂ) * psi p := by
  have hpsi1 := hpsi.differentiableAt (by norm_num)
  have hpx_Ay := hasDerivAt_ofReal' (by
    have hd := hasDerivAt_sliceX' (hAy.differentiableAt one_ne_zero).hasFDerivAt
    rwa [partialRealX_apply, hd.deriv] : HasDerivAt (fun t ↦ Ay (t, p.2)) (partialRealX Ay p) p.1)
  have hpy_Ax := hasDerivAt_ofReal' (by
    have hd := hasDerivAt_sliceY' (hAx.differentiableAt one_ne_zero).hasFDerivAt
    rwa [partialRealY_apply, hd.deriv] : HasDerivAt (fun t ↦ Ax (p.1, t)) (partialRealY Ax p) p.2)
  have hpX : DifferentiableAt ℝ (partialX psi) p := by
    rw [partialX_def]; exact (partial_second_info' hpsi).1
  have hpY : DifferentiableAt ℝ (partialY psi) p := by
    rw [partialY_def]; exact (partial_second_info' hpsi).2.1
  have hdXY : partialX (covDerivYFn e Ay psi) p = partialX (partialY psi) p - 2 * Complex.I *
      (e : ℂ) * ((partialRealX Ay p : ℂ) * psi p + (Ay p : ℂ) * partialX psi p) := by
    rw [partialX_apply, show (fun t ↦ covDerivYFn e Ay psi (t, p.2)) = fun t ↦
        partialY psi (t, p.2) - 2 * Complex.I * (e : ℂ) * ((Ay (t, p.2) : ℂ) * psi (t, p.2)) by
      ext t; simp only [covDerivYFn_apply, covDerivY_apply]; ring]
    exact ((hasDerivAt_partialX' hpY).fun_sub
      ((hpx_Ay.fun_mul (hasDerivAt_partialX' hpsi1)).const_mul (2 * Complex.I * (e : ℂ)))).deriv
  have hdYX : partialY (covDerivXFn e Ax psi) p = partialY (partialX psi) p - 2 * Complex.I *
      (e : ℂ) * ((partialRealY Ax p : ℂ) * psi p + (Ax p : ℂ) * partialY psi p) := by
    rw [partialY_apply, show (fun t ↦ covDerivXFn e Ax psi (p.1, t)) = fun t ↦
        partialX psi (p.1, t) - 2 * Complex.I * (e : ℂ) * ((Ax (p.1, t) : ℂ) * psi (p.1, t)) by
      ext t; simp only [covDerivXFn_apply, covDerivX_apply]; ring]
    exact ((hasDerivAt_partialY' hpX).fun_sub
      ((hpy_Ax.fun_mul (hasDerivAt_partialY' hpsi1)).const_mul (2 * Complex.I * (e : ℂ)))).deriv
  have hmix : partialX (partialY psi) p = partialY (partialX psi) p := by
    simpa only [partialX_apply, partialY_apply] using (partial_second_info' hpsi).2.2.symm
  simp only [covDerivX_apply, covDerivY_apply, covDerivXFn_apply, covDerivYFn_apply,
    hdXY, hdYX, magFieldZ_apply, hmix, Complex.ofReal_sub]
  ring

private lemma hasDerivAt_norm_sq_sub {γ : ℝ → ℂ} {γ' : ℂ} {t eta : ℝ} (hγ : HasDerivAt γ γ' t) :
    HasDerivAt (fun s ↦ ‖γ s‖ ^ 2 - eta ^ 2) (2 * (star (γ t) * γ').re) t := by
  rw [show (fun s ↦ ‖γ s‖ ^ 2 - eta ^ 2) = fun s ↦ (γ s).re ^ 2 + (γ s).im ^ 2 - eta ^ 2 by
    ext s; rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring]
  refine ((((Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hγ).fun_pow 2).fun_add
    ((Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hγ).fun_pow 2)).sub_const
    (eta ^ 2)).congr_deriv ?_
  simp only [Function.comp_def, Complex.reCLM_apply, Complex.imCLM_apply, Complex.star_def,
    Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring

private lemma isAbelianHiggsStaticEL_of_bogomolny_sign {e eta s : ℝ} (hs : s ^ 2 = 1)
    {Ax Ay : ℝ × ℝ → ℝ} {psi : ℝ × ℝ → ℂ} {p : ℝ × ℝ} {U : Set (ℝ × ℝ)}
    (hU : IsOpen U) (hp : p ∈ U) (hpsi : ContDiffAt ℝ 2 psi p)
    (hAx : ContDiffAt ℝ 2 Ax p) (hAy : ContDiffAt ℝ 2 Ay p)
    (hbog : ∀ q ∈ U, covDerivX e Ax psi q + (s : ℂ) * Complex.I * covDerivY e Ay psi q = 0 ∧
      magFieldZ Ax Ay q = -s * 2 * e * (‖psi q‖ ^ 2 - eta ^ 2)) :
    IsAbelianHiggsStaticEL e (8 * e ^ 2) eta Ax Ay psi p := by
  have hpsi1 := hpsi.differentiableAt (by norm_num)
  have hdx : DifferentiableAt ℝ (covDerivX e Ax psi) p := by
    rw [show covDerivX e Ax psi = _ from funext (covDerivX_apply e Ax psi), partialX_def]
    exact (partial_second_info' hpsi).1.sub (((Complex.ofRealCLM.differentiableAt.comp p
      ((hAx.of_le one_le_two).differentiableAt one_ne_zero)).const_mul _).mul hpsi1)
  have hdy : DifferentiableAt ℝ (covDerivY e Ay psi) p := by
    rw [show covDerivY e Ay psi = _ from funext (covDerivY_apply e Ay psi), partialY_def]
    exact (partial_second_info' hpsi).2.1.sub (((Complex.ofRealCLM.differentiableAt.comp p
      ((hAy.of_le one_le_two).differentiableAt one_ne_zero)).const_mul _).mul hpsi1)
  let W : ℝ × ℝ → ℂ := fun q ↦ covDerivX e Ax psi q + (s : ℂ) * Complex.I * covDerivY e Ay psi q
  have hW : W =ᶠ[𝓝 p] 0 := Filter.eventually_of_mem (hU.mem_nhds hp) fun q hq ↦ (hbog q hq).1
  have hDxW0 : covDerivX e Ax W p = 0 := by
    have hWx : (fun t ↦ W (t, p.2)) =ᶠ[𝓝 p.1] fun _ ↦ (0 : ℂ) :=
      (continuous_id.prodMk continuous_const).continuousAt.eventually hW
    rw [covDerivX_apply, partialX_apply, hWx.deriv_eq, hW.self_of_nhds]; simp
  have hDyW0 : covDerivY e Ay W p = 0 := by
    have hWy : (fun t ↦ W (p.1, t)) =ᶠ[𝓝 p.2] fun _ ↦ (0 : ℂ) :=
      (continuous_const.prodMk continuous_id).continuousAt.eventually hW
    rw [covDerivY_apply, partialY_apply, hWy.deriv_eq, hW.self_of_nhds]; simp
  have hDxW : covDerivX e Ax W p = covDerivX e Ax (covDerivX e Ax psi) p +
      (s : ℂ) * Complex.I * covDerivX e Ax (covDerivY e Ay psi) p := by
    rw [covDerivX_apply, show partialX W p = partialX (covDerivX e Ax psi) p +
        (s : ℂ) * Complex.I * partialX (covDerivY e Ay psi) p by
      simpa only [partialX_apply] using ((hasDerivAt_partialX' hdx).fun_add
        ((hasDerivAt_partialX' hdy).const_mul ((s : ℂ) * Complex.I))).deriv]
    dsimp only [W]; simp only [covDerivX_apply]; ring
  have hDyW : covDerivY e Ay W p = covDerivY e Ay (covDerivX e Ax psi) p +
      (s : ℂ) * Complex.I * covDerivY e Ay (covDerivY e Ay psi) p := by
    rw [covDerivY_apply, show partialY W p = partialY (covDerivX e Ax psi) p +
        (s : ℂ) * Complex.I * partialY (covDerivY e Ay psi) p by
      simpa only [partialY_apply] using ((hasDerivAt_partialY' hdx).fun_add
        ((hasDerivAt_partialY' hdy).const_mul ((s : ℂ) * Complex.I))).deriv]
    dsimp only [W]; simp only [covDerivY_apply]; ring
  have hsc : (s : ℂ) ^ 2 = 1 := by exact_mod_cast hs
  have hcomm := covDeriv_commutator_eq (e := e) hpsi (hAx.of_le one_le_two) (hAy.of_le one_le_two)
  have hEL1 : covDerivX e Ax (covDerivX e Ax psi) p + covDerivY e Ay (covDerivY e Ay psi) p =
      ((8 * e ^ 2 / 2 * (‖psi p‖ ^ 2 - eta ^ 2) : ℝ) : ℂ) * psi p := by
    have hc : covDerivX e Ax (covDerivX e Ax psi) p + covDerivY e Ay (covDerivY e Ay psi) p =
        (covDerivX e Ax W p - (s : ℂ) * Complex.I * covDerivY e Ay W p) - (s : ℂ) * Complex.I *
          (covDerivX e Ax (covDerivYFn e Ay psi) p -
            covDerivY e Ay (covDerivXFn e Ax psi) p) := by
      rw [hDxW, hDyW, covDerivXFn_def, covDerivYFn_def]; ring_nf; rw [Complex.I_sq, hsc]; ring
    rw [hc, hDxW0, hDyW0, mul_zero, sub_zero, zero_sub, hcomm, (hbog p hp).2]
    push_cast; ring_nf; rw [Complex.I_sq, hsc]; ring
  have hB : magFieldZ Ax Ay =ᶠ[𝓝 p] fun q ↦ -s * 2 * e * (‖psi q‖ ^ 2 - eta ^ 2) :=
    Filter.eventually_of_mem (hU.mem_nhds hp) fun q hq ↦ (hbog q hq).2
  have hre : (star (psi p) * partialX psi p).re = (star (psi p) * covDerivX e Ax psi p).re ∧
      (star (psi p) * partialY psi p).re = (star (psi p) * covDerivY e Ay psi p).re := by
    simp only [covDerivX_apply, covDerivY_apply, Complex.star_def, Complex.mul_re, Complex.mul_im,
      Complex.sub_re, Complex.sub_im, Complex.conj_re, Complex.conj_im, Complex.I_re,
      Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat]
    constructor <;> ring
  have hBx : partialRealX (magFieldZ Ax Ay) p =
      -s * 4 * e * (star (psi p) * covDerivX e Ax psi p).re := by
    have hBx_ev : (fun t ↦ magFieldZ Ax Ay (t, p.2)) =ᶠ[𝓝 p.1]
        fun t ↦ -s * 2 * e * (‖psi (t, p.2)‖ ^ 2 - eta ^ 2) :=
      (continuous_id.prodMk continuous_const).continuousAt.eventually hB
    rw [partialRealX_apply, hBx_ev.deriv_eq,
      ((hasDerivAt_norm_sq_sub (hasDerivAt_partialX' hpsi1)).const_mul (-s * 2 * e)).deriv, hre.1]
    ring
  have hBy : partialRealY (magFieldZ Ax Ay) p =
      -s * 4 * e * (star (psi p) * covDerivY e Ay psi p).re := by
    have hBy_ev : (fun t ↦ magFieldZ Ax Ay (p.1, t)) =ᶠ[𝓝 p.2]
        fun t ↦ -s * 2 * e * (‖psi (p.1, t)‖ ^ 2 - eta ^ 2) :=
      (continuous_const.prodMk continuous_id).continuousAt.eventually hB
    rw [partialRealY_apply, hBy_ev.deriv_eq,
      ((hasDerivAt_norm_sq_sub (hasDerivAt_partialY' hpsi1)).const_mul (-s * 2 * e)).deriv, hre.2]
    ring
  have hdx_eq : covDerivX e Ax psi p = -(s : ℂ) * Complex.I * covDerivY e Ay psi p := by
    linear_combination (hbog p hp).1
  have hdy_eq : covDerivY e Ay psi p = (s : ℂ) * Complex.I * covDerivX e Ax psi p := by
    rw [hdx_eq]; ring_nf; rw [Complex.I_sq, hsc]; ring
  refine (isAbelianHiggsStaticEL_iff ..).mpr ⟨hEL1, ?_, ?_⟩
  · set z := star (psi p) * covDerivX e Ax psi p
    have him : (((s : ℂ) * Complex.I) * z).re = -s * z.im := by simp [Complex.mul_re]
    rw [hBy, show star (psi p) * covDerivY e Ay psi p = ((s : ℂ) * Complex.I) * z by
      rw [hdy_eq]; ring, him]; linear_combination 4 * e * z.im * hs
  · set z := star (psi p) * covDerivY e Ay psi p
    have him : (-((s : ℂ) * Complex.I) * z).re = s * z.im := by simp [Complex.mul_re]
    rw [hBx, show star (psi p) * covDerivX e Ax psi p = -((s : ℂ) * Complex.I) * z by
      rw [hdx_eq]; ring, him]; linear_combination 4 * e * z.im * hs

/-- First-order `+`-branch Bogomolny solutions satisfy the static EL system at `beta = 8*e^2`. -/
theorem isAbelianHiggsStaticEL_of_isBogomolny2DPos {e eta : ℝ} {Ax Ay : ℝ × ℝ → ℝ}
    {psi : ℝ × ℝ → ℂ} {p : ℝ × ℝ} {U : Set (ℝ × ℝ)} (hU : IsOpen U) (hp : p ∈ U)
    (hpsi : ContDiffAt ℝ 2 psi p) (hAx : ContDiffAt ℝ 2 Ax p) (hAy : ContDiffAt ℝ 2 Ay p)
    (hbog : ∀ q ∈ U, IsBogomolny2DPos e eta Ax Ay psi q) :
    IsAbelianHiggsStaticEL e (8 * e ^ 2) eta Ax Ay psi p :=
  isAbelianHiggsStaticEL_of_bogomolny_sign (s := 1) (by norm_num) hU hp hpsi hAx hAy
    fun q hq ↦ by simpa using (isBogomolny2DPos_iff ..).mp (hbog q hq)

/-- First-order `-`-branch Bogomolny solutions satisfy the static EL system at `beta = 8*e^2`. -/
theorem isAbelianHiggsStaticEL_of_isBogomolny2DNeg {e eta : ℝ} {Ax Ay : ℝ × ℝ → ℝ}
    {psi : ℝ × ℝ → ℂ} {p : ℝ × ℝ} {U : Set (ℝ × ℝ)} (hU : IsOpen U) (hp : p ∈ U)
    (hpsi : ContDiffAt ℝ 2 psi p) (hAx : ContDiffAt ℝ 2 Ax p) (hAy : ContDiffAt ℝ 2 Ay p)
    (hbog : ∀ q ∈ U, IsBogomolny2DNeg e eta Ax Ay psi q) :
    IsAbelianHiggsStaticEL e (8 * e ^ 2) eta Ax Ay psi p :=
  isAbelianHiggsStaticEL_of_bogomolny_sign (s := -1) (by norm_num) hU hp hpsi hAx hAy
    fun q hq ↦ by
      have h := (isBogomolny2DNeg_iff ..).mp (hbog q hq)
      exact ⟨by rw [Complex.ofReal_neg, Complex.ofReal_one]; linear_combination h.1,
        by linear_combination h.2⟩

/-- Converse non-equivalence: the trivial normal state solves static EL but not Bogomolny. -/
theorem exists_abelianHiggsStaticEL_not_bogomolny :
    ∃ (e beta eta : ℝ) (Ax Ay : ℝ × ℝ → ℝ) (psi : ℝ × ℝ → ℂ),
      e = 1 ∧ eta = 1 ∧ beta = 8 ∧
      ContDiff ℝ ⊤ psi ∧ ContDiff ℝ ⊤ Ax ∧ ContDiff ℝ ⊤ Ay ∧
      (∀ p : ℝ × ℝ, IsAbelianHiggsStaticEL e beta eta Ax Ay psi p) ∧
      (∀ p : ℝ × ℝ, ¬ IsBogomolny2DPos e eta Ax Ay psi p) ∧
      (∀ p : ℝ × ℝ, ¬ IsBogomolny2DNeg e eta Ax Ay psi p) := by
  refine ⟨1, 8, 1, (fun _ ↦ 0), (fun _ ↦ 0), (fun _ ↦ 0), rfl, rfl, rfl,
    contDiff_const, contDiff_const, contDiff_const, ?_, ?_, ?_⟩
  · intro p; simp [isAbelianHiggsStaticEL_iff, covDerivX_apply, covDerivY_apply, magFieldZ_apply]
  · intro p h; have h2 := ((isBogomolny2DPos_iff ..).mp h).2; simp [magFieldZ_apply] at h2
  · intro p h; have h2 := ((isBogomolny2DNeg_iff ..).mp h).2; simp [magFieldZ_apply] at h2

/-! ### 3. Polar-Coordinate Quantized Flux and Smooth Finite-Energy `n = 1` Witness -/

private lemma rad2D_re_im (z : ℂ) : rad2D (z.re, z.im) = ‖z‖ := by
  rw [rad2D_apply, Complex.norm_def, Complex.normSq_apply]; congr 1; ring

private lemma rad2D_pos' {p : ℝ × ℝ} (hp : p ≠ (0, 0)) : 0 < rad2D p := by
  rw [rad2D_apply]; refine Real.sqrt_pos.mpr ?_; by_contra! h
  exact hp (Prod.ext (by nlinarith [sq_nonneg p.1, sq_nonneg p.2])
    (by nlinarith [sq_nonneg p.1, sq_nonneg p.2]))

private lemma re_im_ne_zero_iff (z : ℂ) : (z.re, z.im) ≠ (0, 0) ↔ z ≠ 0 :=
  ⟨fun h hz ↦ h (by subst hz; rfl),
   fun hz h ↦ hz (Complex.ext (congrArg Prod.fst h) (congrArg Prod.snd h))⟩

/-- Annular magnetic flux of the radially symmetric Abrikosov vortex ansatz on `ε ≤ ‖z‖ ≤ R`. -/
theorem abrikosov_annular_flux {e ε R : ℝ} {n : ℕ} {alpha : ℝ → ℝ}
    (hε : 0 < ε) (hεR : ε ≤ R) (he : e ≠ 0)
    (hdiff : ∀ r ∈ Set.Icc ε R, DifferentiableAt ℝ alpha r)
    (hcont : ContinuousOn (deriv alpha) (Set.Icc ε R)) :
    (∫ z in {z : ℂ | ε ≤ ‖z‖ ∧ ‖z‖ ≤ R},
        magFieldZ (abrikosovAx e n alpha) (abrikosovAy e n alpha) (z.re, z.im)) =
      ((n : ℝ) * Real.pi / e) * (alpha R - alpha ε) := by
  let S : Set ℂ := {z : ℂ | ε ≤ ‖z‖ ∧ ‖z‖ ≤ R}
  let f : ℂ → ℝ := fun z ↦
    magFieldZ (abrikosovAx e n alpha) (abrikosovAy e n alpha) (z.re, z.im)
  let g : ℂ → ℝ := fun z ↦ ((n : ℝ) * deriv alpha ‖z‖) / (2 * e * ‖z‖)
  have heq : Set.EqOn f g S := fun z hz ↦ by
    have hp := (re_im_ne_zero_iff z).mpr (norm_pos_iff.mp (hε.trans_le hz.1))
    simpa only [f, g, rad2D_re_im] using abrikosovMagFieldZ (e := e) (n := n) (alpha := alpha)
      hp he (hdiff _ (by rw [rad2D_re_im]; exact hz))
  have hg_cont : ContinuousOn g S :=
    (continuousOn_const.mul (hcont.comp continuous_norm.continuousOn fun _ hz ↦ hz)).div
      (continuousOn_const.mul continuous_norm.continuousOn) fun z hz ↦
      mul_ne_zero (mul_ne_zero two_ne_zero he) (hε.trans_le hz.1).ne'
  rw [show {z : ℂ | ε ≤ ‖z‖ ∧ ‖z‖ ≤ R} = {z : ℂ | ε ≤ ‖z - 0‖ ∧ ‖z - 0‖ ≤ R} by simp,
    TauCeti.integral_annulus_eq_integral_circleMap hε.le hεR
      ((by simp [S] : {z : ℂ | ε ≤ ‖z - 0‖ ∧ ‖z - 0‖ ≤ R} = S) ▸ hg_cont.congr heq)]
  have hcongr : ∫ r in ε..R, r • ∫ θ in -Real.pi..Real.pi, f (circleMap 0 r θ) =
      ∫ r in ε..R, ((n : ℝ) * Real.pi / e) * deriv alpha r := by
    refine intervalIntegral.integral_congr fun r hr ↦ ?_
    rw [Set.uIcc_of_le hεR] at hr; have hr_pos : 0 < r := hε.trans_le hr.1
    have hcirc : ∀ θ : ℝ, f (circleMap 0 r θ) = ((n : ℝ) * deriv alpha r) / (2 * e * r) :=
      fun θ ↦ by
        rw [heq ⟨by simpa [abs_of_pos hr_pos] using hr.1,
          by simpa [abs_of_pos hr_pos] using hr.2⟩]
        simp only [g, norm_circleMap_zero, abs_of_pos hr_pos]
    simp_rw [hcirc, intervalIntegral.integral_const, sub_neg_eq_add, two_mul, smul_eq_mul]
    field_simp [hr_pos.ne', he]
  rw [hcongr, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_deriv_eq_sub' alpha rfl (fun r hr ↦ by
      rw [Set.uIcc_of_le hεR] at hr; exact hdiff r hr) (by rw [Set.uIcc_of_le hεR]; exact hcont)]

/-- Annular magnetic flux evaluation on `[ε, R]` for `C^1` radial profiles on `(0, ∞)`. -/
theorem abrikosov_annular_flux_of_contDiffOn {e ε R : ℝ} {n : ℕ} {alpha : ℝ → ℝ}
    (hε : 0 < ε) (hεR : ε ≤ R) (he : e ≠ 0) (halpha : ContDiffOn ℝ 1 alpha (Set.Ioi 0)) :
    (∫ z in {z : ℂ | ε ≤ ‖z‖ ∧ ‖z‖ ≤ R},
        magFieldZ (abrikosovAx e n alpha) (abrikosovAy e n alpha) (z.re, z.im)) =
      ((n : ℝ) * Real.pi / e) * (alpha R - alpha ε) :=
  abrikosov_annular_flux hε hεR he
    (fun _ hr ↦ (halpha.contDiffAt (isOpen_Ioi.mem_nhds (hε.trans_le hr.1))).differentiableAt
      one_ne_zero)
    ((halpha.continuousOn_deriv_of_isOpen isOpen_Ioi le_rfl).mono fun _ hr ↦ hε.trans_le hr.1)

/-- Convergence of the annular magnetic flux to $n\pi / e$ as `(ε, R) → (0⁺, +∞)`. -/
theorem abrikosov_flux_tendsto {e : ℝ} {n : ℕ} {alpha : ℝ → ℝ}
    (he : e ≠ 0) (halpha : ContDiffOn ℝ 1 alpha (Set.Ioi 0))
    (h0 : Tendsto alpha (𝓝[>] 0) (𝓝 (-1))) (hinf : Tendsto alpha atTop (𝓝 0)) :
    Tendsto (fun q : ℝ × ℝ ↦
        ∫ z in {z : ℂ | q.1 ≤ ‖z‖ ∧ ‖z‖ ≤ q.2},
          magFieldZ (abrikosovAx e n alpha) (abrikosovAy e n alpha) (z.re, z.im))
      (𝓝[>] (0 : ℝ) ×ˢ atTop) (𝓝 ((n : ℝ) * Real.pi / e)) := by
  have hev : ∀ᶠ q : ℝ × ℝ in 𝓝[>] (0 : ℝ) ×ˢ atTop,
      (∫ z in {z : ℂ | q.1 ≤ ‖z‖ ∧ ‖z‖ ≤ q.2},
          magFieldZ (abrikosovAx e n alpha) (abrikosovAy e n alpha) (z.re, z.im)) =
        ((n : ℝ) * Real.pi / e) * (alpha q.2 - alpha q.1) := by
    filter_upwards [Filter.prod_mem_prod (Ioo_mem_nhdsGT zero_lt_one) (eventually_ge_atTop 1)]
      with q hq
    exact abrikosov_annular_flux_of_contDiffOn hq.1.1 (hq.1.2.le.trans hq.2) he halpha
  exact (by simpa [sub_neg_eq_add] using
    ((hinf.comp tendsto_snd).sub (h0.comp tendsto_fst)).const_mul ((n : ℝ) * Real.pi / e) :
    Tendsto (fun q : ℝ × ℝ ↦ ((n : ℝ) * Real.pi / e) * (alpha q.2 - alpha q.1))
      (𝓝[>] (0 : ℝ) ×ˢ atTop) (𝓝 ((n : ℝ) * Real.pi / e))).congr' (hev.mono fun _ h ↦ h.symm)

/-- Smooth `n = 1` vortex order-parameter witness on `ℝ × ℝ`. -/
noncomputable def vortexWitnessPsi (p : ℝ × ℝ) : ℂ :=
  ((p.1 : ℂ) + Complex.I * (p.2 : ℂ)) / (Real.sqrt (1 + p.1 ^ 2 + p.2 ^ 2) : ℂ)

/-- Unapplied definitional unfolding for `vortexWitnessPsi`. -/
theorem vortexWitnessPsi_def : vortexWitnessPsi = fun p : ℝ × ℝ ↦
    ((p.1 : ℂ) + Complex.I * (p.2 : ℂ)) / (Real.sqrt (1 + p.1 ^ 2 + p.2 ^ 2) : ℂ) := by
  unfold vortexWitnessPsi; rfl

/-- Evaluation formula for `vortexWitnessPsi`. -/
@[simp] theorem vortexWitnessPsi_apply (p : ℝ × ℝ) : vortexWitnessPsi p =
    ((p.1 : ℂ) + Complex.I * (p.2 : ℂ)) / (Real.sqrt (1 + p.1 ^ 2 + p.2 ^ 2) : ℂ) := by
  unfold vortexWitnessPsi; rfl

/-- Smooth `n = 1` vortex vector-potential `x`-component witness on `ℝ × ℝ`. -/
noncomputable def vortexWitnessAx (p : ℝ × ℝ) : ℝ := -(1 / 2 : ℝ) * p.2 / (1 + p.1 ^ 2 + p.2 ^ 2)

/-- Unapplied definitional unfolding for `vortexWitnessAx`. -/
theorem vortexWitnessAx_def : vortexWitnessAx =
    fun p : ℝ × ℝ ↦ -(1 / 2 : ℝ) * p.2 / (1 + p.1 ^ 2 + p.2 ^ 2) := by unfold vortexWitnessAx; rfl

/-- Evaluation formula for `vortexWitnessAx`. -/
@[simp] theorem vortexWitnessAx_apply (p : ℝ × ℝ) :
    vortexWitnessAx p = -(1 / 2 : ℝ) * p.2 / (1 + p.1 ^ 2 + p.2 ^ 2) := by
  unfold vortexWitnessAx; rfl

/-- Smooth `n = 1` vortex vector-potential `y`-component witness on `ℝ × ℝ`. -/
noncomputable def vortexWitnessAy (p : ℝ × ℝ) : ℝ := (1 / 2 : ℝ) * p.1 / (1 + p.1 ^ 2 + p.2 ^ 2)

/-- Unapplied definitional unfolding for `vortexWitnessAy`. -/
theorem vortexWitnessAy_def : vortexWitnessAy =
    fun p : ℝ × ℝ ↦ (1 / 2 : ℝ) * p.1 / (1 + p.1 ^ 2 + p.2 ^ 2) := by unfold vortexWitnessAy; rfl

/-- Evaluation formula for `vortexWitnessAy`. -/
@[simp] theorem vortexWitnessAy_apply (p : ℝ × ℝ) :
    vortexWitnessAy p = (1 / 2 : ℝ) * p.1 / (1 + p.1 ^ 2 + p.2 ^ 2) := by
  unfold vortexWitnessAy; rfl

private lemma one_add_sq_pos (p : ℝ × ℝ) : 0 < 1 + p.1 ^ 2 + p.2 ^ 2 := by positivity

/-- Smoothness (`C^∞`) of `vortexWitnessPsi`. -/
theorem contDiff_vortexWitnessPsi : ContDiff ℝ ⊤ vortexWitnessPsi := by
  have hsq : ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦ Real.sqrt (1 + p.1 ^ 2 + p.2 ^ 2)) :=
    (by fun_prop : ContDiff ℝ ⊤ fun p : ℝ × ℝ ↦ 1 + p.1 ^ 2 + p.2 ^ 2).sqrt
      fun p ↦ (one_add_sq_pos p).ne'
  have hnum : ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦ (p.1 : ℂ) + Complex.I * (p.2 : ℂ)) :=
    (Complex.ofRealCLM.contDiff.comp contDiff_fst).add
      (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp contDiff_snd))
  rw [show vortexWitnessPsi = fun p : ℝ × ℝ ↦ ((p.1 : ℂ) + Complex.I * (p.2 : ℂ)) *
      (Real.sqrt (1 + p.1 ^ 2 + p.2 ^ 2) : ℂ)⁻¹ by
    ext p; rw [vortexWitnessPsi_apply, div_eq_mul_inv]]
  exact hnum.mul ((Complex.ofRealCLM.contDiff.comp hsq).inv fun p ↦
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (one_add_sq_pos p)).ne')

/-- Smoothness (`C^∞`) of `vortexWitnessAx`. -/
theorem contDiff_vortexWitnessAx : ContDiff ℝ ⊤ vortexWitnessAx := by
  rw [vortexWitnessAx_def]
  exact (by fun_prop : ContDiff ℝ ⊤ fun p : ℝ × ℝ ↦ -(1 / 2 : ℝ) * p.2).div
    (by fun_prop) fun p ↦ (one_add_sq_pos p).ne'

/-- Smoothness (`C^∞`) of `vortexWitnessAy`. -/
theorem contDiff_vortexWitnessAy : ContDiff ℝ ⊤ vortexWitnessAy := by
  rw [vortexWitnessAy_def]
  exact (by fun_prop : ContDiff ℝ ⊤ fun p : ℝ × ℝ ↦ (1 / 2 : ℝ) * p.1).div
    (by fun_prop) fun p ↦ (one_add_sq_pos p).ne'

private lemma hasDerivAt_quad_x (p : ℝ × ℝ) :
    HasDerivAt (fun t : ℝ ↦ 1 + t ^ 2 + p.2 ^ 2) (2 * p.1) p.1 := by
  simpa using ((hasDerivAt_pow 2 p.1).const_add (1 : ℝ)).add_const (p.2 ^ 2)

private lemma hasDerivAt_quad_y (p : ℝ × ℝ) :
    HasDerivAt (fun t : ℝ ↦ 1 + p.1 ^ 2 + t ^ 2) (2 * p.2) p.2 := by
  simpa using (hasDerivAt_pow 2 p.2).const_add (1 + p.1 ^ 2)

private lemma one_add_sq_eq_sqrt_sq (p : ℝ × ℝ) :
    (1 + (p.1 : ℂ) ^ 2 + (p.2 : ℂ) ^ 2) = (Real.sqrt (1 + p.1 ^ 2 + p.2 ^ 2) : ℂ) ^ 2 := by
  have h : ((1 + p.1 ^ 2 + p.2 ^ 2 : ℝ) : ℂ) = (Real.sqrt (1 + p.1 ^ 2 + p.2 ^ 2) : ℂ) ^ 2 := by
    exact_mod_cast (Real.sq_sqrt (one_add_sq_pos p).le).symm
  push_cast at h; exact h

/-- Magnetic field $B_z = (1 + x^2 + y^2)^{-2}$ of the smooth `n = 1` vortex witness. -/
theorem magFieldZ_vortexWitness (p : ℝ × ℝ) :
    magFieldZ vortexWitnessAx vortexWitnessAy p = 1 / (1 + p.1 ^ 2 + p.2 ^ 2) ^ 2 := by
  have hS : 1 + p.1 ^ 2 + p.2 ^ 2 ≠ 0 := (one_add_sq_pos p).ne'
  have hdAy := (show HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * t) (1 / 2 : ℝ) p.1 by
    simpa using (hasDerivAt_id p.1).const_mul (1 / 2 : ℝ)).fun_div (hasDerivAt_quad_x p) hS
  have hdAx := (show HasDerivAt (fun t : ℝ ↦ -(1 / 2 : ℝ) * t) (-(1 / 2 : ℝ)) p.2 by
    simpa using (hasDerivAt_id p.2).const_mul (-(1 / 2 : ℝ))).fun_div (hasDerivAt_quad_y p) hS
  rw [magFieldZ_apply, partialRealX_apply, partialRealY_apply]
  simp only [vortexWitnessAy_apply, vortexWitnessAx_apply, hdAy.deriv, hdAx.deriv]
  field_simp; ring

private lemma sqrt_cube_eq_rpow_three_halves {s : ℝ} (hs : 0 ≤ s) :
    (Real.sqrt s) ^ 3 = s ^ ((3 : ℝ) / 2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (s ^ (1 / 2 : ℝ)) 3, ← Real.rpow_mul hs]; norm_num

/-- `x`-covariant derivative $D_x \psi = (1 + x^2 + y^2)^{-3/2}$ of the `n = 1` witness. -/
theorem covDerivX_vortexWitness (p : ℝ × ℝ) :
    covDerivX 1 vortexWitnessAx vortexWitnessPsi p =
      ((1 / (1 + p.1 ^ 2 + p.2 ^ 2) ^ ((3 : ℝ) / 2) : ℝ) : ℂ) := by
  have hS_pos := one_add_sq_pos p
  have hrc : (Real.sqrt (1 + p.1 ^ 2 + p.2 ^ 2) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hS_pos).ne'
  have hnum : HasDerivAt (fun t : ℝ ↦ (t : ℂ) + Complex.I * (p.2 : ℂ)) 1 p.1 := by
    simpa using (hasDerivAt_ofReal' (hasDerivAt_id p.1)).add_const (Complex.I * (p.2 : ℂ))
  have hpx := (hnum.fun_div (hasDerivAt_ofReal' ((hasDerivAt_quad_x p).sqrt hS_pos.ne')) hrc).deriv
  rw [covDerivX_apply, partialX_apply, show (fun t : ℝ ↦ vortexWitnessPsi (t, p.2)) = _ from
      funext fun t ↦ vortexWitnessPsi_apply (t, p.2), hpx, vortexWitnessAx_apply,
    vortexWitnessPsi_apply, ← sqrt_cube_eq_rpow_three_halves hS_pos.le]
  push_cast; rw [one_add_sq_eq_sqrt_sq p]; field_simp; ring_nf
  rw [Complex.I_sq, ← one_add_sq_eq_sqrt_sq p]; ring

/-- `y`-covariant derivative $D_y \psi = i (1 + x^2 + y^2)^{-3/2}$ of the `n = 1` witness. -/
theorem covDerivY_vortexWitness (p : ℝ × ℝ) :
    covDerivY 1 vortexWitnessAy vortexWitnessPsi p =
      Complex.I * ((1 / (1 + p.1 ^ 2 + p.2 ^ 2) ^ ((3 : ℝ) / 2) : ℝ) : ℂ) := by
  have hS_pos := one_add_sq_pos p
  have hrc : (Real.sqrt (1 + p.1 ^ 2 + p.2 ^ 2) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hS_pos).ne'
  have hnum : HasDerivAt (fun t : ℝ ↦ (p.1 : ℂ) + Complex.I * (t : ℂ)) Complex.I p.2 := by
    simpa using ((hasDerivAt_ofReal' (hasDerivAt_id p.2)).const_mul Complex.I).const_add (p.1 : ℂ)
  have hpy := (hnum.fun_div (hasDerivAt_ofReal' ((hasDerivAt_quad_y p).sqrt hS_pos.ne')) hrc).deriv
  rw [covDerivY_apply, partialY_apply, show (fun t : ℝ ↦ vortexWitnessPsi (p.1, t)) = _ from
      funext fun t ↦ vortexWitnessPsi_apply (p.1, t), hpy, vortexWitnessAy_apply,
    vortexWitnessPsi_apply, ← sqrt_cube_eq_rpow_three_halves hS_pos.le]
  push_cast; rw [one_add_sq_eq_sqrt_sq p]; field_simp; ring_nf
  rw [Complex.I_sq, ← one_add_sq_eq_sqrt_sq p]; ring

/-- Supercurrent curl density of the smooth `n = 1` vortex witness. -/
theorem supercurrentCurl2D_vortexWitness (p : ℝ × ℝ) :
    supercurrentCurl2D 1 vortexWitnessAx vortexWitnessAy vortexWitnessPsi p =
      2 * (1 - p.1 ^ 2 - p.2 ^ 2) / (1 + p.1 ^ 2 + p.2 ^ 2) ^ 3 := by
  have hcx : (fun q : ℝ × ℝ ↦ star (vortexWitnessPsi q) *
      covDerivX 1 vortexWitnessAx vortexWitnessPsi q) = fun q : ℝ × ℝ ↦
      ((q.1 : ℂ) - Complex.I * (q.2 : ℂ)) / ((1 + q.1 ^ 2 + q.2 ^ 2 : ℝ) : ℂ) ^ 2 := by
    ext q; have hS := one_add_sq_pos q
    have hr : (Real.sqrt (1 + q.1 ^ 2 + q.2 ^ 2) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hS).ne'
    rw [covDerivX_vortexWitness, vortexWitnessPsi_apply, ← sqrt_cube_eq_rpow_three_halves hS.le]
    simp only [star_div₀, Complex.star_def, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I,
      neg_mul, ← sub_eq_add_neg]
    push_cast; rw [one_add_sq_eq_sqrt_sq q]; field_simp
  have hcy : (fun q : ℝ × ℝ ↦ star (vortexWitnessPsi q) *
      covDerivY 1 vortexWitnessAy vortexWitnessPsi q) = fun q : ℝ × ℝ ↦
      (Complex.I * (q.1 : ℂ) + (q.2 : ℂ)) / ((1 + q.1 ^ 2 + q.2 ^ 2 : ℝ) : ℂ) ^ 2 := by
    ext q; have h1 := congrFun hcx q
    rw [covDerivY_vortexWitness, ← mul_left_comm, ← covDerivX_vortexWitness, h1]
    have hS : ((1 + q.1 ^ 2 + q.2 ^ 2 : ℝ) : ℂ) ^ 2 ≠ 0 :=
      pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr (one_add_sq_pos q).ne')
    field_simp; ring_nf; rw [Complex.I_sq]; ring
  have hS_ne : ((1 + p.1 ^ 2 + p.2 ^ 2 : ℝ) : ℂ) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr (one_add_sq_pos p).ne')
  have hny : HasDerivAt (fun t : ℝ ↦ (p.1 : ℂ) - Complex.I * (t : ℂ)) (-Complex.I) p.2 := by
    simpa using ((hasDerivAt_ofReal' (hasDerivAt_id p.2)).const_mul Complex.I).const_sub (p.1 : ℂ)
  have hnx : HasDerivAt (fun t : ℝ ↦ Complex.I * (t : ℂ) + (p.2 : ℂ)) Complex.I p.1 := by
    simpa using ((hasDerivAt_ofReal' (hasDerivAt_id p.1)).const_mul Complex.I).add_const (p.2 : ℂ)
  have hdy := (hny.fun_div ((hasDerivAt_ofReal' (hasDerivAt_quad_y p)).fun_pow 2) hS_ne).deriv
  have hdx := (hnx.fun_div ((hasDerivAt_ofReal' (hasDerivAt_quad_x p)).fun_pow 2) hS_ne).deriv
  have hS : 1 + p.1 ^ 2 + p.2 ^ 2 ≠ 0 := (one_add_sq_pos p).ne'
  have hc : Complex.I * (partialY (fun q ↦ star (vortexWitnessPsi q) *
        covDerivX 1 vortexWitnessAx vortexWitnessPsi q) p -
      partialX (fun q ↦ star (vortexWitnessPsi q) *
        covDerivY 1 vortexWitnessAy vortexWitnessPsi q) p) =
      ((2 * (1 - p.1 ^ 2 - p.2 ^ 2) / (1 + p.1 ^ 2 + p.2 ^ 2) ^ 3 : ℝ) : ℂ) := by
    rw [hcx, hcy, partialY_apply, partialX_apply, hdy, hdx]
    simp only [Nat.cast_ofNat]; push_cast; field_simp; ring_nf; rw [Complex.I_sq]; ring
  rw [supercurrentCurl2D_apply, hc, Complex.ofReal_re]

private lemma integrableOn_r_div_one_add_sq_sq :
    IntegrableOn (fun r : ℝ ↦ r / (1 + r ^ 2) ^ 2) (Set.Ioi 0) ∧
      ∫ r in Set.Ioi (0 : ℝ), r / (1 + r ^ 2) ^ 2 = 1 / 2 := by
  have hd : ∀ r ∈ Set.Ici (0 : ℝ),
      HasDerivAt (fun t : ℝ ↦ -(1 : ℝ) / (2 * (1 + t ^ 2))) (r / (1 + r ^ 2) ^ 2) r := by
    intro r _; have h1 : HasDerivAt (fun t : ℝ ↦ 1 + t ^ 2) (2 * r) r := by
      simpa using (hasDerivAt_pow 2 r).const_add (1 : ℝ)
    refine ((hasDerivAt_const r (-1 : ℝ)).fun_div (h1.const_mul 2) (by positivity)).congr_deriv ?_
    field_simp; ring
  have hnn : ∀ r ∈ Set.Ioi (0 : ℝ), 0 ≤ r / (1 + r ^ 2) ^ 2 := fun _ hr ↦ by
    have := hr.le; positivity
  have htop : Tendsto (fun t : ℝ ↦ -(1 : ℝ) / (2 * (1 + t ^ 2))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      ((tendsto_const_nhds.add_atTop (tendsto_pow_atTop two_ne_zero)).const_mul_atTop two_pos)
  exact ⟨integrableOn_Ioi_deriv_of_nonneg' hd hnn htop,
    by rw [integral_Ioi_of_hasDerivAt_of_nonneg' hd hnn htop]; norm_num⟩

private lemma polar_sq_sum (r θ : ℝ) :
    (polarCoord.symm (r, θ)).1 ^ 2 + (polarCoord.symm (r, θ)).2 ^ 2 = r ^ 2 := by
  simp only [polarCoord_symm_apply, mul_pow]; rw [← mul_add, Real.cos_sq_add_sin_sq, mul_one]

private lemma integrable_inv_one_add_sq_sq_prod :
    Integrable (fun p : ℝ × ℝ ↦ 1 / (1 + p.1 ^ 2 + p.2 ^ 2) ^ 2) := by
  refine ⟨(continuous_const.div (by fun_prop) fun p ↦ pow_ne_zero 2
    (one_add_sq_pos p).ne').aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal
    (Filter.Eventually.of_forall fun _ ↦ by positivity)).mpr ?_⟩
  rw [← lintegral_comp_polarCoord_symm, show ∫⁻ p in polarCoord.target, ENNReal.ofReal p.1 •
      ENNReal.ofReal (1 / (1 + (polarCoord.symm p).1 ^ 2 + (polarCoord.symm p).2 ^ 2) ^ 2) =
    ∫⁻ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi,
      ENNReal.ofReal (p.1 / (1 + p.1 ^ 2) ^ 2) by
    rw [polarCoord_target]
    exact setLIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) fun p hp ↦ by
      rw [smul_eq_mul, ← ENNReal.ofReal_mul hp.1.le, add_assoc, polar_sq_sum, mul_one_div],
    Measure.volume_eq_prod, setLIntegral_prod _ (by fun_prop)]
  simp_rw [fun r : ℝ ↦ show ∫⁻ _ in Set.Ioo (-Real.pi) Real.pi,
      ENNReal.ofReal (r / (1 + r ^ 2) ^ 2) =
        ENNReal.ofReal (2 * Real.pi) * ENNReal.ofReal (r / (1 + r ^ 2) ^ 2) by
    rw [setLIntegral_const, Real.volume_Ioo, sub_neg_eq_add, two_mul, mul_comm]]
  rw [lintegral_const_mul _ (by fun_prop),
    ← ofReal_integral_eq_lintegral_ofReal integrableOn_r_div_one_add_sq_sq.1
      (ae_restrict_of_forall_mem measurableSet_Ioi fun _ (hr : 0 < _) ↦ by positivity)]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

private lemma integrable_inv_one_add_sq_pow {k : ℕ} (hk : 2 ≤ k) :
    Integrable (fun p : ℝ × ℝ ↦ 1 / (1 + p.1 ^ 2 + p.2 ^ 2) ^ k) :=
  integrable_inv_one_add_sq_sq_prod.mono'
    (continuous_const.div (by fun_prop) fun p ↦ pow_ne_zero k
      (one_add_sq_pos p).ne').aestronglyMeasurable
    (Filter.Eventually.of_forall fun p ↦ by
      have hS : 1 ≤ 1 + p.1 ^ 2 + p.2 ^ 2 := by nlinarith [sq_nonneg p.1, sq_nonneg p.2]
      rw [Real.norm_of_nonneg (by positivity)]
      exact div_le_div_of_nonneg_left zero_le_one (by positivity) (pow_le_pow_right₀ hS hk))

private lemma integral_polar_radial {g : ℝ × ℝ → ℝ} {fr : ℝ → ℝ}
    (hfr : ∀ p : ℝ × ℝ, p.1 * g (polarCoord.symm p) = fr p.1) :
    ∫ p : ℝ × ℝ, g p = 2 * Real.pi * ∫ r in Set.Ioi (0 : ℝ), fr r := by
  rw [← integral_comp_polarCoord_symm, show ∫ p in polarCoord.target,
      p.1 • g (polarCoord.symm p) =
    ∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi, fr p.1 * (fun _ : ℝ ↦ (1 : ℝ)) p.2 by
    rw [polarCoord_target]
    exact setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) fun p _ ↦ by
      rw [smul_eq_mul, hfr p, mul_one],
    Measure.volume_eq_prod, setIntegral_prod_mul fr (fun _ : ℝ ↦ (1 : ℝ)), setIntegral_const,
    Real.volume_real_Ioo_of_le (by linarith [Real.pi_pos]), sub_neg_eq_add, smul_eq_mul, mul_one]
  ring

/-- Integrability of `magFieldZ` for the smooth `n = 1` vortex witness. -/
theorem integrable_magFieldZ_vortexWitness :
    Integrable (magFieldZ vortexWitnessAx vortexWitnessAy) := by
  rw [show magFieldZ vortexWitnessAx vortexWitnessAy =
    fun p : ℝ × ℝ ↦ 1 / (1 + p.1 ^ 2 + p.2 ^ 2) ^ 2 from funext magFieldZ_vortexWitness]
  exact integrable_inv_one_add_sq_sq_prod

/-- Total magnetic flux $\int_{\mathbb{R}^2} B_z\,d^2x = \pi$ for the smooth `n = 1` witness. -/
theorem integral_magFieldZ_vortexWitness :
    ∫ p : ℝ × ℝ, magFieldZ vortexWitnessAx vortexWitnessAy p = Real.pi := by
  rw [show magFieldZ vortexWitnessAx vortexWitnessAy =
      fun p : ℝ × ℝ ↦ 1 / (1 + p.1 ^ 2 + p.2 ^ 2) ^ 2 from funext magFieldZ_vortexWitness,
    integral_polar_radial (fr := fun r ↦ r / (1 + r ^ 2) ^ 2) fun p ↦ by
      rw [add_assoc, polar_sq_sum, mul_one_div], integrableOn_r_div_one_add_sq_sq.2]; ring

/-- Integrability of `supercurrentCurl2D` for the smooth `n = 1` vortex witness. -/
theorem integrable_supercurrentCurl2D_vortexWitness :
    Integrable (supercurrentCurl2D 1 vortexWitnessAx vortexWitnessAy vortexWitnessPsi) := by
  rw [show supercurrentCurl2D 1 vortexWitnessAx vortexWitnessAy vortexWitnessPsi =
      fun p : ℝ × ℝ ↦ 2 * (1 - p.1 ^ 2 - p.2 ^ 2) / (1 + p.1 ^ 2 + p.2 ^ 2) ^ 3 from
    funext supercurrentCurl2D_vortexWitness]
  refine (integrable_inv_one_add_sq_sq_prod.const_mul 2).mono'
    (Continuous.div (by fun_prop) (by fun_prop) fun p ↦ pow_ne_zero 3
      (one_add_sq_pos p).ne').aestronglyMeasurable (Filter.Eventually.of_forall fun p ↦ ?_)
  have hS := one_add_sq_pos p
  have habs : |1 - p.1 ^ 2 - p.2 ^ 2| ≤ 1 + p.1 ^ 2 + p.2 ^ 2 :=
    abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  rw [Real.norm_eq_abs, abs_div, abs_mul, abs_two, abs_of_pos (pow_pos hS 3),
    show 2 * (1 / (1 + p.1 ^ 2 + p.2 ^ 2) ^ 2) =
      2 * (1 + p.1 ^ 2 + p.2 ^ 2) / (1 + p.1 ^ 2 + p.2 ^ 2) ^ 3 by field_simp [hS.ne']]
  gcongr

/-- Vanishing boundary integral $\int_{\mathbb{R}^2} J_{\mathrm{curl}}\,d^2x = 0$ for the
smooth `n = 1` vortex witness. -/
theorem integral_supercurrentCurl2D_vortexWitness :
    ∫ p : ℝ × ℝ, supercurrentCurl2D 1 vortexWitnessAx vortexWitnessAy vortexWitnessPsi p = 0 := by
  rw [show supercurrentCurl2D 1 vortexWitnessAx vortexWitnessAy vortexWitnessPsi =
      fun p : ℝ × ℝ ↦ 2 * (1 - p.1 ^ 2 - p.2 ^ 2) / (1 + p.1 ^ 2 + p.2 ^ 2) ^ 3 from
    funext supercurrentCurl2D_vortexWitness,
    integral_polar_radial (fr := fun r ↦ 2 * r * (1 - r ^ 2) / (1 + r ^ 2) ^ 3) fun p ↦ by
      rw [add_assoc, polar_sq_sum, show 1 - (polarCoord.symm p).1 ^ 2 -
        (polarCoord.symm p).2 ^ 2 = 1 - ((polarCoord.symm p).1 ^ 2 + (polarCoord.symm p).2 ^ 2)
        by ring, polar_sq_sum]; ring]
  have hrad_int : IntegrableOn (fun r : ℝ ↦ 2 * r * (1 - r ^ 2) / (1 + r ^ 2) ^ 3)
      (Set.Ioi 0) := by
    refine (integrableOn_r_div_one_add_sq_sq.1.const_mul 2).mono'
      (Continuous.div (by fun_prop) (by fun_prop) fun r ↦ by positivity).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r (hr : 0 < r)
    have hS : 0 < 1 + r ^ 2 := by positivity
    have habs : |1 - r ^ 2| ≤ 1 + r ^ 2 := abs_le.mpr ⟨by nlinarith, by nlinarith⟩
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_mul, abs_two, abs_of_pos hr,
      abs_of_pos (pow_pos hS 3), show 2 * (r / (1 + r ^ 2) ^ 2) =
        2 * r * (1 + r ^ 2) / (1 + r ^ 2) ^ 3 by field_simp [hS.ne']]
    gcongr
  have hderiv : ∀ r ∈ Set.Ici (0 : ℝ), HasDerivAt (fun t : ℝ ↦ t ^ 2 / (1 + t ^ 2) ^ 2)
      (2 * r * (1 - r ^ 2) / (1 + r ^ 2) ^ 3) r := fun r _ ↦ by
    have hnum : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * r) r := by simpa using hasDerivAt_pow 2 r
    have hden1 : HasDerivAt (fun t : ℝ ↦ 1 + t ^ 2) (2 * r) r := by
      simpa using (hasDerivAt_pow 2 r).const_add (1 : ℝ)
    refine (hnum.fun_div (by simpa using hden1.fun_pow 2) (by positivity)).congr_deriv ?_
    field_simp; ring
  have htop : Tendsto (fun t : ℝ ↦ t ^ 2 / (1 + t ^ 2) ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ by positivity) (fun t ↦ ?_)
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
        ((tendsto_const_nhds (x := (1 : ℝ))).add_atTop (tendsto_pow_atTop two_ne_zero)))
    have hS : 0 < 1 + t ^ 2 := by positivity
    rw [div_le_div_iff₀ (pow_pos hS 2) hS]; nlinarith [sq_nonneg t]
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hrad_int htop]; norm_num

/-- Integrability of `glHamiltonian2D` at critical coupling `beta = 8` for the `n = 1` witness. -/
theorem integrable_glHamiltonian2D_vortexWitness :
    Integrable (glHamiltonian2D 1 (8 * 1 ^ 2) 1 vortexWitnessAx vortexWitnessAy
      vortexWitnessPsi) := by
  have heq : glHamiltonian2D 1 (8 * 1 ^ 2) 1 vortexWitnessAx vortexWitnessAy vortexWitnessPsi =
      fun p : ℝ × ℝ ↦ 2 * (1 / (1 + p.1 ^ 2 + p.2 ^ 2) ^ 3) +
        (1 / 2 : ℝ) * (1 / (1 + p.1 ^ 2 + p.2 ^ 2) ^ 4) +
        2 * (1 / (1 + p.1 ^ 2 + p.2 ^ 2) ^ 2) := by
    ext p; have hS_pos := one_add_sq_pos p
    have hn_r : ‖((1 / (1 + p.1 ^ 2 + p.2 ^ 2) ^ ((3 : ℝ) / 2) : ℝ) : ℂ)‖ ^ 2 =
        1 / (1 + p.1 ^ 2 + p.2 ^ 2) ^ 3 := by
      rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, ← sqrt_cube_eq_rpow_three_halves hS_pos.le,
        div_pow, one_pow, ← pow_mul, mul_comm 3 2, pow_mul, Real.sq_sqrt hS_pos.le]
    have hn_psi : ‖vortexWitnessPsi p‖ ^ 2 - 1 ^ 2 = -(1 / (1 + p.1 ^ 2 + p.2 ^ 2)) := by
      rw [vortexWitnessPsi_apply, norm_div, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), div_pow,
        show ‖(p.1 : ℂ) + Complex.I * (p.2 : ℂ)‖ ^ 2 = p.1 ^ 2 + p.2 ^ 2 by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [sq],
        Real.sq_sqrt hS_pos.le]
      field_simp [hS_pos.ne']; ring
    rw [glHamiltonian2D_apply, covDerivX_vortexWitness, covDerivY_vortexWitness, norm_mul,
      Complex.norm_I, one_mul, hn_r, magFieldZ_vortexWitness, hn_psi]
    field_simp [hS_pos.ne']; ring
  rw [heq]
  exact (((integrable_inv_one_add_sq_pow (by norm_num : 2 ≤ 3)).const_mul 2).add
    ((integrable_inv_one_add_sq_pow (by norm_num : 2 ≤ 4)).const_mul (1 / 2))).add
    ((integrable_inv_one_add_sq_pow le_rfl).const_mul 2)

/-- Non-vacuous finite-energy `n = 1` vortex witness instantiating
`bogomolnyQuantizedEnergyBound2D` at `e = 1, eta = 1, n = 1`. -/
theorem bogomolnyQuantizedEnergyBound2D_vortexWitness :
    2 * Real.pi ≤ ∫ p : ℝ × ℝ,
      glHamiltonian2D 1 (8 * 1 ^ 2) 1 vortexWitnessAx vortexWitnessAy vortexWitnessPsi p := by
  simpa using bogomolnyQuantizedEnergyBound2D (e := 1) (eta := 1) (n := (1 : ℤ))
    zero_lt_one (contDiff_vortexWitnessPsi.of_le (by exact_mod_cast le_top))
    (contDiff_vortexWitnessAx.of_le (by exact_mod_cast le_top))
    (contDiff_vortexWitnessAy.of_le (by exact_mod_cast le_top))
    integrable_glHamiltonian2D_vortexWitness integrable_magFieldZ_vortexWitness
    integrable_supercurrentCurl2D_vortexWitness integral_supercurrentCurl2D_vortexWitness
    (by rw [integral_magFieldZ_vortexWitness]; norm_num)

/-! ### 4. Large-$r$ Bessel Asymptotics and Small-$r$ Core Profile -/

/-- Large-$r$ asymptotic profile $f_{\mathrm{asymp}}(r) = -n K_0(r / \lambda)$. -/
noncomputable def fAsymp (n : ℕ) (lam r : ℝ) : ℝ := -(n : ℝ) * Real.besselK 0 (r / lam)

/-- Unapplied definitional unfolding for `fAsymp`. -/
theorem fAsymp_def : fAsymp = fun (n : ℕ) (lam r : ℝ) ↦
    -(n : ℝ) * Real.besselK 0 (r / lam) := by unfold fAsymp; rfl

/-- Evaluation formula for `fAsymp`. -/
@[simp] theorem fAsymp_apply (n : ℕ) (lam r : ℝ) :
    fAsymp n lam r = -(n : ℝ) * Real.besselK 0 (r / lam) := by unfold fAsymp; rfl

/-- Large-$r$ asymptotic gauge profile
$\alpha_{\mathrm{asymp}}(r) = -(r / \lambda) K_1(r / \lambda)$. -/
noncomputable def alphaAsymp (lam r : ℝ) : ℝ := -(r / lam) * Real.besselK 1 (r / lam)

/-- Unapplied definitional unfolding for `alphaAsymp`. -/
theorem alphaAsymp_def : alphaAsymp = fun (lam r : ℝ) ↦
    -(r / lam) * Real.besselK 1 (r / lam) := by unfold alphaAsymp; rfl

/-- Evaluation formula for `alphaAsymp`. -/
@[simp] theorem alphaAsymp_apply (lam r : ℝ) :
    alphaAsymp lam r = -(r / lam) * Real.besselK 1 (r / lam) := by unfold alphaAsymp; rfl

private lemma hasDerivAt_fAsymp (n : ℕ) {lam r : ℝ} (hlam : 0 < lam) (hr : 0 < r) :
    HasDerivAt (fAsymp n lam) (-(n : ℝ) * alphaAsymp lam r / r) r := by
  have h1 := ((Real.hasDerivAt_besselK_zero (div_pos hr hlam)).comp r
    ((hasDerivAt_id r).div_const lam)).const_mul (-(n : ℝ))
  rw [show fAsymp n lam = fun t : ℝ ↦ -(n : ℝ) * Real.besselK 0 (t / lam) from
    funext (fAsymp_apply n lam)]
  refine h1.congr_deriv ?_; rw [alphaAsymp_apply]; field_simp [hr.ne', hlam.ne']

private lemma hasDerivAt_alphaAsymp {lam r : ℝ} (hlam : 0 < lam) (hr : 0 < r) :
    HasDerivAt (alphaAsymp lam) ((r / lam ^ 2) * Real.besselK 0 (r / lam)) r := by
  have h1 := ((Real.hasDerivAt_mul_besselK_one (div_pos hr hlam)).comp r
    ((hasDerivAt_id r).div_const lam)).neg
  rw [show alphaAsymp lam = fun t : ℝ ↦ -((t / lam) * Real.besselK 1 (t / lam)) by
    ext t; rw [alphaAsymp_apply]; ring]
  refine h1.congr_deriv ?_; field_simp [hlam.ne']

/-- Exact linearized first radial Bogomolny ODE identity for `fAsymp` and `alphaAsymp`. -/
theorem deriv_fAsymp_eq (n : ℕ) {lam r : ℝ} (hlam : 0 < lam) (hr : 0 < r) :
    deriv (fAsymp n lam) r = -(n : ℝ) * alphaAsymp lam r / r :=
  (hasDerivAt_fAsymp n hlam hr).deriv

/-- Exact linearized second radial Bogomolny ODE identity for `fAsymp` and `alphaAsymp`. -/
theorem deriv_alphaAsymp_eq {n : ℕ} (hn : n ≠ 0) {lam r : ℝ} (hlam : 0 < lam) (hr : 0 < r) :
    deriv (alphaAsymp lam) r = -(r / (2 * (n : ℝ) * lam ^ 2)) * (2 * fAsymp n lam r) := by
  rw [(hasDerivAt_alphaAsymp hlam hr).deriv, fAsymp_apply]
  field_simp [Nat.cast_ne_zero.mpr hn, hlam.ne']

/-- Vanishing at infinity: `fAsymp n lam r → 0` as `r → +∞`. -/
theorem tendsto_fAsymp_atTop (n : ℕ) {lam : ℝ} (hlam : 0 < lam) :
    Tendsto (fAsymp n lam) atTop (𝓝 0) := by
  refine squeeze_zero_norm' ?_ (by
    simpa only [Function.comp_def, id_eq, mul_zero] using
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_id.atTop_div_const hlam)).const_mul ((n : ℝ) * Real.sqrt (Real.pi / 2)))
  filter_upwards [eventually_ge_atTop lam] with r hr
  have hx1 : 1 ≤ r / lam := (one_le_div hlam).mpr hr
  have hx0 : 0 < r / lam := zero_lt_one.trans_le hx1
  rw [Real.norm_eq_abs, fAsymp_apply, abs_mul, abs_neg,
    abs_of_nonneg (Nat.cast_nonneg n), abs_of_pos (Real.besselK_pos 0 hx0)]
  have hpi : Real.pi / (2 * (r / lam)) ≤ Real.pi / 2 :=
    div_le_div_of_nonneg_left Real.pi_pos.le two_pos (by nlinarith)
  exact (mul_le_mul_of_nonneg_left (Real.besselK_zero_le_sqrt_pi_div_two_mul_exp_neg hx0)
    (Nat.cast_nonneg n)).trans (by rw [← mul_assoc]; gcongr)

/-- Vanishing at infinity: `alphaAsymp lam r → 0` as `r → +∞`. -/
theorem tendsto_alphaAsymp_atTop {lam : ℝ} (hlam : 0 < lam) :
    Tendsto (alphaAsymp lam) atTop (𝓝 0) := by
  refine squeeze_zero_norm' ?_ (by
    have h1 : Tendsto (fun x : ℝ ↦ x * Real.exp (-x)) atTop (𝓝 0) := by
      simpa only [pow_one] using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
    simpa only [Function.comp_def, id_eq, mul_zero] using
      (h1.comp (tendsto_id.atTop_div_const hlam)).const_mul
        (Real.sqrt (2 * Real.pi) * Real.exp (1 / 2)))
  filter_upwards [eventually_ge_atTop lam] with r hr
  have hx1 : 1 ≤ r / lam := (one_le_div hlam).mpr hr
  have hx0 : 0 < r / lam := zero_lt_one.trans_le hx1
  rw [Real.norm_eq_abs, alphaAsymp_apply, abs_mul, abs_neg, abs_of_pos hx0,
    abs_of_pos (Real.besselK_pos 1 hx0)]
  have hpi : 2 * Real.pi / (r / lam) ≤ 2 * Real.pi := div_le_self (by positivity) hx1
  have hexp : Real.exp (-(r / lam) + 1 ^ 2 / (2 * (r / lam))) ≤
      Real.exp (1 / 2) * Real.exp (-(r / lam)) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith [one_div_le_one_div_of_le two_pos (by linarith :
      2 ≤ 2 * (r / lam))])
  refine (mul_le_mul_of_nonneg_left (Real.besselK_le_sqrt_two_mul_pi_div_mul_exp 1 hx0)
    hx0.le).trans ?_
  calc (r / lam) * (Real.sqrt (2 * Real.pi / (r / lam)) *
        Real.exp (-(r / lam) + 1 ^ 2 / (2 * (r / lam))))
      ≤ (r / lam) * (Real.sqrt (2 * Real.pi) * (Real.exp (1 / 2) * Real.exp (-(r / lam)))) := by
        gcongr
    _ = Real.sqrt (2 * Real.pi) * Real.exp (1 / 2) *
          ((r / lam) * Real.exp (-(r / lam))) := by ring

/-- Explicit exponential $O(e^{-2r/\lambda})$ bound for the first nonlinear radial Bogomolny
ODE residual of `(fAsymp, alphaAsymp)`. -/
theorem exists_abs_fAsymp_ode_residual_le (n : ℕ) {lam : ℝ} (hlam : 0 < lam) :
    ∃ C > 0, ∀ r : ℝ, lam ≤ r →
      |deriv (fAsymp n lam) r + (n : ℝ) * alphaAsymp lam r * (1 + fAsymp n lam r) / r| ≤
        C * Real.exp (-2 * r / lam) := by
  let C : ℝ := ((n : ℝ) ^ 2 * Real.pi * Real.exp (1 / 2) + 1) / lam
  refine ⟨C, by positivity, fun r hr ↦ ?_⟩
  have hr_pos : 0 < r := hlam.trans_le hr
  have hx1 : 1 ≤ r / lam := (one_le_div hlam).mpr hr
  have hx0 : 0 < r / lam := zero_lt_one.trans_le hx1
  rw [deriv_fAsymp_eq n hlam hr_pos, show -(n : ℝ) * alphaAsymp lam r / r +
      (n : ℝ) * alphaAsymp lam r * (1 + fAsymp n lam r) / r =
    ((n : ℝ) ^ 2 / lam) * (Real.besselK 0 (r / lam) * Real.besselK 1 (r / lam)) by
    rw [fAsymp_apply, alphaAsymp_apply]; field_simp [hr_pos.ne', hlam.ne']; ring,
    abs_of_nonneg (mul_nonneg (by positivity)
      (mul_pos (Real.besselK_pos 0 hx0) (Real.besselK_pos 1 hx0)).le)]
  have hsqrt : Real.sqrt (Real.pi / (2 * (r / lam))) * Real.sqrt (2 * Real.pi / (r / lam)) =
      Real.pi / (r / lam) := by
    rw [← Real.sqrt_mul (by positivity),
      show Real.pi / (2 * (r / lam)) * (2 * Real.pi / (r / lam)) = (Real.pi / (r / lam)) ^ 2 by
        field_simp [hx0.ne'], Real.sqrt_sq (by positivity)]
  have h1 : Real.exp (-(r / lam)) * Real.exp (-(r / lam) + 1 ^ 2 / (2 * (r / lam))) ≤
      Real.exp (1 / 2) * Real.exp (-2 * r / lam) := by
    rw [← Real.exp_add, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith [one_div_le_one_div_of_le two_pos (by linarith :
      2 ≤ 2 * (r / lam)), show -2 * r / lam = -(2 * (r / lam)) by ring])
  have hprod : Real.besselK 0 (r / lam) * Real.besselK 1 (r / lam) ≤
      Real.pi * Real.exp (1 / 2) * Real.exp (-2 * r / lam) :=
    (mul_le_mul (Real.besselK_zero_le_sqrt_pi_div_two_mul_exp_neg hx0)
      (Real.besselK_le_sqrt_two_mul_pi_div_mul_exp 1 hx0)
      (Real.besselK_pos 1 hx0).le (by positivity)).trans (by
      rw [mul_mul_mul_comm, hsqrt, mul_assoc]
      exact mul_le_mul (div_le_self Real.pi_pos.le hx1) h1 (by positivity) Real.pi_pos.le)
  have hcle : (n : ℝ) ^ 2 / lam * (Real.pi * Real.exp (1 / 2)) ≤ C := by
    dsimp [C]; rw [show (n : ℝ) ^ 2 / lam * (Real.pi * Real.exp (1 / 2)) =
      ((n : ℝ) ^ 2 * Real.pi * Real.exp (1 / 2)) / lam by ring]
    exact div_le_div_of_nonneg_right (by linarith) hlam.le
  exact (mul_le_mul_of_nonneg_left hprod (by positivity)).trans (by
    nlinarith [(Real.exp_pos (-2 * r / lam)).le])

/-- Big-$O$ exponential bound $O(e^{-2r/\lambda})$ for the first nonlinear radial Bogomolny
ODE residual of `(fAsymp, alphaAsymp)`. -/
theorem fAsymp_ode_residual_isBigO (n : ℕ) {lam : ℝ} (hlam : 0 < lam) :
    (fun r : ℝ ↦ deriv (fAsymp n lam) r +
        (n : ℝ) * alphaAsymp lam r * (1 + fAsymp n lam r) / r)
      =O[atTop] (fun r : ℝ ↦ Real.exp (-2 * r / lam)) := by
  obtain ⟨C, _, hbd⟩ := exists_abs_fAsymp_ode_residual_le n hlam
  refine Asymptotics.IsBigO.of_bound C ?_
  filter_upwards [eventually_ge_atTop lam] with r hr
  simpa only [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] using hbd r hr

/-- Explicit exponential $O(e^{-2r/\lambda})$ bound for the second nonlinear radial Bogomolny
ODE residual of `(fAsymp, alphaAsymp)`. -/
theorem exists_abs_alphaAsymp_ode_residual_le {n : ℕ} (hn : n ≠ 0) {lam : ℝ} (hlam : 0 < lam) :
    ∃ C > 0, ∀ r : ℝ, lam ≤ r →
      |deriv (alphaAsymp lam) r +
          (r / (2 * (n : ℝ) * lam ^ 2)) * (2 * fAsymp n lam r + (fAsymp n lam r) ^ 2)| ≤
        C * Real.exp (-2 * r / lam) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  let C : ℝ := (n : ℝ) * Real.pi / (4 * lam)
  refine ⟨C, by positivity, fun r hr ↦ ?_⟩
  have hr_pos : 0 < r := hlam.trans_le hr; have hx0 : 0 < r / lam := div_pos hr_pos hlam
  rw [deriv_alphaAsymp_eq hn hlam hr_pos, show -(r / (2 * (n : ℝ) * lam ^ 2)) *
      (2 * fAsymp n lam r) + (r / (2 * (n : ℝ) * lam ^ 2)) *
      (2 * fAsymp n lam r + (fAsymp n lam r) ^ 2) =
    ((n : ℝ) / (2 * lam)) * ((r / lam) * (Real.besselK 0 (r / lam)) ^ 2) by
    rw [fAsymp_apply]; field_simp [hn_pos.ne', hlam.ne']; ring, abs_of_nonneg (by positivity)]
  have hsq : (Real.besselK 0 (r / lam)) ^ 2 ≤
      (Real.pi / (2 * (r / lam))) * Real.exp (-2 * r / lam) := by
    refine (pow_le_pow_left₀ (Real.besselK_pos 0 hx0).le
      (Real.besselK_zero_le_sqrt_pi_div_two_mul_exp_neg hx0) 2).trans_eq ?_
    rw [mul_pow, Real.sq_sqrt (by positivity), ← Real.exp_nat_mul,
      show ((2 : ℕ) : ℝ) * -(r / lam) = -2 * r / lam by push_cast; ring]
  have hxsq : (r / lam) * (Real.besselK 0 (r / lam)) ^ 2 ≤
      (Real.pi / 2) * Real.exp (-2 * r / lam) :=
    (mul_le_mul_of_nonneg_left hsq hx0.le).trans_eq (by field_simp [hx0.ne'])
  exact (mul_le_mul_of_nonneg_left hxsq (by positivity)).trans_eq (by dsimp [C]; ring)

/-- Big-$O$ exponential bound $O(e^{-2r/\lambda})$ for the second nonlinear radial Bogomolny
ODE residual of `(fAsymp, alphaAsymp)`. -/
theorem alphaAsymp_ode_residual_isBigO {n : ℕ} (hn : n ≠ 0) {lam : ℝ} (hlam : 0 < lam) :
    (fun r : ℝ ↦ deriv (alphaAsymp lam) r +
        (r / (2 * (n : ℝ) * lam ^ 2)) * (2 * fAsymp n lam r + (fAsymp n lam r) ^ 2))
      =O[atTop] (fun r : ℝ ↦ Real.exp (-2 * r / lam)) := by
  obtain ⟨C, _, hbd⟩ := exists_abs_alphaAsymp_ode_residual_le hn hlam
  refine Asymptotics.IsBigO.of_bound C ?_
  filter_upwards [eventually_ge_atTop lam] with r hr
  simpa only [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] using hbd r hr

/-- Large-$r$ magnetic field identity with the corrected `+` sign:
$2 e \lambda^2 B_z(\alpha_{\mathrm{asymp}})(p) = +n K_0(r / \lambda)$. -/
theorem abrikosovMagFieldZ_alphaAsymp {e lam : ℝ} {n : ℕ} {p : ℝ × ℝ}
    (hp : p ≠ (0, 0)) (he : e ≠ 0) (hlam : 0 < lam) :
    2 * e * lam ^ 2 *
        magFieldZ (abrikosovAx e n (alphaAsymp lam)) (abrikosovAy e n (alphaAsymp lam)) p =
      (n : ℝ) * Real.besselK 0 (rad2D p / lam) := by
  have hr0 : rad2D p ≠ 0 := (rad2D_pos' hp).ne'
  have hd := hasDerivAt_alphaAsymp hlam (rad2D_pos' hp)
  rw [abrikosovMagFieldZ hp he hd.differentiableAt, hd.deriv]; field_simp [he, hlam.ne', hr0]

/-- Small-$r$ leading order-parameter core profile $f_{\mathrm{lead}}(r) = -1 + C r^n$. -/
noncomputable def fLead (C : ℝ) (n : ℕ) (r : ℝ) : ℝ := -1 + C * r ^ n

/-- Unapplied definitional unfolding for `fLead`. -/
theorem fLead_def : fLead = fun (C : ℝ) (n : ℕ) (r : ℝ) ↦ -1 + C * r ^ n := by unfold fLead; rfl

/-- Evaluation formula for `fLead`. -/
@[simp] theorem fLead_apply (C : ℝ) (n : ℕ) (r : ℝ) : fLead C n r = -1 + C * r ^ n := by
  unfold fLead; rfl

/-- Exact radial derivative identity for `fLead` on `r ≠ 0`:
$f_{\mathrm{lead}}'(r) = n (1 + f_{\mathrm{lead}}(r)) / r$. -/
theorem deriv_fLead_eq (C : ℝ) (n : ℕ) {r : ℝ} (hr : r ≠ 0) :
    deriv (fLead C n) r = (n : ℝ) * (1 + fLead C n r) / r := by
  have hd : HasDerivAt (fLead C n) (C * ((n : ℝ) * r ^ (n - 1))) r := by
    rw [show fLead C n = fun t : ℝ ↦ -1 + C * t ^ n from funext (fLead_apply C n)]
    simpa using ((hasDerivAt_pow n r).const_mul C).const_add (-1 : ℝ)
  rw [hd.deriv, fLead_apply]
  cases n with
  | zero => simp
  | succ k => simp only [Nat.add_sub_cancel, pow_succ]; field_simp [hr]; ring

/-- On $\mathbb{R}^2 \setminus \{0\}$, `abrikosovPsi eta n (fLead C n)` simplifies to the complex
monomial $\eta C (x + i y)^n$. -/
theorem abrikosovPsi_fLead_eq {eta C : ℝ} {n : ℕ} {p : ℝ × ℝ} (hp : p ≠ (0, 0)) :
    abrikosovPsi eta n (fLead C n) p =
      (eta : ℂ) * (C : ℂ) * ((p.1 : ℂ) + Complex.I * (p.2 : ℂ)) ^ n := by
  have hrc : (rad2D p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (rad2D_pos' hp).ne'
  rw [abrikosovPsi_apply, unitPhase2D_apply, fLead_apply]; push_cast; rw [div_pow]
  field_simp [hrc]; ring

/-- Complex monomial extension of `abrikosovPsi eta n (fLead C n)` is $C^\infty$ on `ℝ × ℝ`. -/
theorem contDiff_abrikosovPsi_fLead_ext (eta C : ℝ) (n : ℕ) :
    ContDiff ℝ ⊤
      (fun p : ℝ × ℝ ↦ (eta : ℂ) * (C : ℂ) * ((p.1 : ℂ) + Complex.I * (p.2 : ℂ)) ^ n) :=
  contDiff_const.mul (((Complex.ofRealCLM.contDiff.comp contDiff_fst).add
    (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp contDiff_snd))).pow n)

/-- Small-$r$ first radial Bogomolny ODE residual for `(fLead, alphaLead)`. -/
theorem fLead_alphaLead_ode_residual (C : ℝ) {n : ℕ} (hn : n ≠ 0) {lam r : ℝ}
    (hlam : lam ≠ 0) (hr : r ≠ 0) :
    deriv (fLead C n) r + (n : ℝ) * alphaLead n lam r * (1 + fLead C n r) / r =
      (C / (4 * lam ^ 2)) * r ^ (n + 1) := by
  rw [deriv_fLead_eq C n hr, alphaLead_apply, fLead_apply, pow_succ]
  field_simp [Nat.cast_ne_zero.mpr hn, hlam, hr]; ring

/-- Small-$r$ second radial Bogomolny ODE residual for `(fLead, alphaLead)`. -/
theorem alphaLead_fLead_ode_residual (C : ℝ) {n : ℕ} (hn : n ≠ 0) {lam r : ℝ} (hlam : lam ≠ 0) :
    deriv (alphaLead n lam) r +
        (r / (2 * (n : ℝ) * lam ^ 2)) * (2 * fLead C n r + (fLead C n r) ^ 2) =
      (C ^ 2 / (2 * (n : ℝ) * lam ^ 2)) * r ^ (2 * n + 1) := by
  rw [deriv_alphaLead, fLead_apply,
    show r ^ (2 * n + 1) = (r ^ n) ^ 2 * r by rw [pow_succ, mul_comm 2 n, pow_mul]]
  field_simp [Nat.cast_ne_zero.mpr hn, hlam]; ring

/-! ### 5. Section 3 Errata Counterexamples -/

/-- Erratum 1 (L136–137, L145, L158, L175): omitting `e` in `∂ - 2 i A` while keeping
`2 e (|ψ|^2 - η^2)` and `β - 8 e^2` breaks both `+` and `-` Bogomolny identities at `e = 2`. -/
theorem covDeriv_omitted_e_counterexample :
    let e : ℝ := 2; let beta : ℝ := 8 * e ^ 2; let eta : ℝ := 1
    let Ax : ℝ × ℝ → ℝ := fun _ ↦ 0; let Ay : ℝ × ℝ → ℝ := fun p ↦ p.1
    let psi : ℝ × ℝ → ℂ := fun _ ↦ 1; let p : ℝ × ℝ := (1, 0)
    ContDiff ℝ ⊤ psi ∧ ContDiff ℝ ⊤ Ax ∧ ContDiff ℝ ⊤ Ay ∧
      glHamiltonian2D 1 beta eta Ax Ay psi p ≠
        ‖covDerivX 1 Ax psi p + Complex.I * covDerivY 1 Ay psi p‖ ^ 2 +
          (1 / 2 : ℝ) * (magFieldZ Ax Ay p + 2 * e * (‖psi p‖ ^ 2 - eta ^ 2)) ^ 2 +
          2 * e * eta ^ 2 * magFieldZ Ax Ay p +
          ((beta - 8 * e ^ 2) / 4) * (‖psi p‖ ^ 2 - eta ^ 2) ^ 2 +
          supercurrentCurl2D 1 Ax Ay psi p ∧
      glHamiltonian2D 1 beta eta Ax Ay psi p ≠
        ‖covDerivX 1 Ax psi p - Complex.I * covDerivY 1 Ay psi p‖ ^ 2 +
          (1 / 2 : ℝ) * (magFieldZ Ax Ay p - 2 * e * (‖psi p‖ ^ 2 - eta ^ 2)) ^ 2 -
          2 * e * eta ^ 2 * magFieldZ Ax Ay p +
          ((beta - 8 * e ^ 2) / 4) * (‖psi p‖ ^ 2 - eta ^ 2) ^ 2 -
          supercurrentCurl2D 1 Ax Ay psi p := by
  dsimp only; refine ⟨contDiff_const, contDiff_const, contDiff_fst, ?_, ?_⟩
  all_goals
    simp only [glHamiltonian2D_apply, covDerivX_apply, covDerivY_apply, magFieldZ_apply,
      supercurrentCurl2D_apply, partialX_apply, partialY_apply, partialRealX_apply,
      partialRealY_apply, deriv_const', deriv_id'', Complex.ofReal_zero, Complex.ofReal_one,
      mul_zero, mul_one, sub_zero, zero_sub, one_mul, star_one, norm_one, one_pow, sub_self,
      ne_eq]
    rw [show deriv (fun t : ℝ ↦ -(2 * Complex.I * (t : ℂ))) 1 = -2 * Complex.I by
      simpa using ((hasDerivAt_ofReal' (hasDerivAt_id (1 : ℝ))).const_mul
        (2 * Complex.I)).neg.deriv]
    norm_num [Complex.norm_mul, Complex.norm_I]

/-- Erratum 2 (L141 vs L147): using `F_{μν} F^{μν} = (1 / 2) * B_z^2` in `-(1 / 4) * F^2` yields
`-(1 / 8) * B_z^2 ≠ -(1 / 2) * B_z^2` whenever `B_z ≠ 0`. -/
theorem maxwellContraction_paper_counterexample :
    (∀ Bz : ℝ, Bz ≠ 0 → -(1 / 4 : ℝ) * ((1 / 2 : ℝ) * Bz ^ 2) ≠ -(1 / 2 : ℝ) * Bz ^ 2) ∧
      ∃ F : Fin 3 → Fin 3 → ℝ, (∀ μ ν, F μ ν = -F ν μ) ∧
        F 0 1 = 0 ∧ F 0 2 = 0 ∧ F 1 2 = 1 ∧
        -(1 / 4 : ℝ) * maxwellContraction2Plus1 F = -(1 / 2 : ℝ) ∧
        -(1 / 4 : ℝ) * maxwellContraction2Plus1 F ≠ -(1 / 4 : ℝ) * ((1 / 2 : ℝ) * F 1 2 ^ 2) := by
  refine ⟨fun Bz hBz h ↦ hBz (by nlinarith [sq_nonneg Bz, show Bz ^ 2 = 0 by linarith]), ?_⟩
  let F : Fin 3 → Fin 3 → ℝ := ![![0, 0, 0], ![0, 0, 1], ![0, -1, 0]]
  have hskew : ∀ μ ν, F μ ν = -F ν μ := fun μ ν ↦ by fin_cases μ <;> fin_cases ν <;> simp [F]
  refine ⟨F, hskew, rfl, rfl, rfl, ?_, ?_⟩ <;>
    (rw [neg_one_fourth_maxwellContraction2Plus1 F hskew]; norm_num [F])

/-- Erratum 3 (L211–212 vs L195, L217): using `n / e` instead of `n / (2 * e)` in `Ax, Ay`
doubles `B_z` to `n α'(r) / (e r)` and doubles the annular magnetic flux to `2 n π / e`. -/
theorem abrikosovAnsatz_missing_two_counterexample {e ε R : ℝ} {n : ℕ} {alpha : ℝ → ℝ}
    (hn : n ≠ 0) (he : e ≠ 0) (hε : 0 < ε) (hεR : ε ≤ R)
    (hdiff : ∀ r ∈ Set.Icc ε R, DifferentiableAt ℝ alpha r)
    (hcont : ContinuousOn (deriv alpha) (Set.Icc ε R)) :
    let AxPaper : ℝ × ℝ → ℝ :=
      fun p ↦ -((n : ℝ) / e) * (p.2 / (rad2D p) ^ 2) * (1 + alpha (rad2D p))
    let AyPaper : ℝ × ℝ → ℝ :=
      fun p ↦ ((n : ℝ) / e) * (p.1 / (rad2D p) ^ 2) * (1 + alpha (rad2D p))
    (∀ p ∈ {p : ℝ × ℝ | ε ≤ rad2D p ∧ rad2D p ≤ R},
        magFieldZ AxPaper AyPaper p = ((n : ℝ) * deriv alpha (rad2D p)) / (e * rad2D p)) ∧
      (∀ p ∈ {p : ℝ × ℝ | ε ≤ rad2D p ∧ rad2D p ≤ R}, deriv alpha (rad2D p) ≠ 0 →
        magFieldZ AxPaper AyPaper p ≠ ((n : ℝ) * deriv alpha (rad2D p)) / (2 * e * rad2D p)) ∧
      (∫ z in {z : ℂ | ε ≤ ‖z‖ ∧ ‖z‖ ≤ R}, magFieldZ AxPaper AyPaper (z.re, z.im)) =
        2 * (((n : ℝ) * Real.pi / e) * (alpha R - alpha ε)) ∧
      (alpha R - alpha ε = 1 →
        (∫ z in {z : ℂ | ε ≤ ‖z‖ ∧ ‖z‖ ≤ R}, magFieldZ AxPaper AyPaper (z.re, z.im)) ≠
          (n : ℝ) * Real.pi / e) := by
  dsimp only; have he2 : e / 2 ≠ 0 := div_ne_zero he two_ne_zero
  have hn_real : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  rw [show (fun p : ℝ × ℝ ↦ -((n : ℝ) / e) * (p.2 / (rad2D p) ^ 2) * (1 + alpha (rad2D p))) =
      abrikosovAx (e / 2) n alpha by ext p; rw [abrikosovAx_apply]; ring,
    show (fun p : ℝ × ℝ ↦ ((n : ℝ) / e) * (p.1 / (rad2D p) ^ 2) * (1 + alpha (rad2D p))) =
      abrikosovAy (e / 2) n alpha by ext p; rw [abrikosovAy_apply]; ring]
  have hp0_of : ∀ p : ℝ × ℝ, ε ≤ rad2D p → p ≠ (0, 0) := fun p hp hz ↦ by
    subst hz; rw [rad2D_apply] at hp; norm_num at hp; linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p hp; rw [abrikosovMagFieldZ (hp0_of p hp.1) he2 (hdiff _ hp)]
    field_simp [he, (hε.trans_le hp.1).ne']
  · intro p hp hda hbad; have hr0 : rad2D p ≠ 0 := (hε.trans_le hp.1).ne'
    rw [abrikosovMagFieldZ (hp0_of p hp.1) he2 (hdiff _ hp)] at hbad
    have hzero : ((n : ℝ) * deriv alpha (rad2D p)) / (2 * e * rad2D p) = 0 := by
      rw [← sub_eq_zero.mpr hbad]; field_simp [he, hr0]; ring
    rcases div_eq_zero_iff.mp hzero with hnum | hden
    · exact (mul_eq_zero.mp hnum).elim hn_real hda
    · exact mul_ne_zero (mul_ne_zero two_ne_zero he) hr0 hden
  · rw [abrikosov_annular_flux hε hεR he2 hdiff hcont]; field_simp [he]
  · intro hdiff_val hbad
    rw [abrikosov_annular_flux hε hεR he2 hdiff hcont, hdiff_val,
      show (n : ℝ) * Real.pi / (e / 2) = 2 * ((n : ℝ) * Real.pi / e) by field_simp [he]] at hbad
    have hzero : (n : ℝ) * Real.pi / e = 0 := by linarith
    simp [div_eq_zero_iff, hn_real, Real.pi_ne_zero, he] at hzero

/-- Erratum 4 (L242): for `n ≥ 1, e > 0, lam > 0, p ≠ (0, 0)`, `2 e λ^2 B_z(α_asymp)(p)` is
strictly positive (`+n K_0(r / λ) > 0 > -n K_0(r / λ)`), refuting the printed minus sign. -/
theorem abrikosovAsymp_magField_sign_counterexample {n : ℕ} (hn : 1 ≤ n) {e lam : ℝ}
    (he : 0 < e) (hlam : 0 < lam) {p : ℝ × ℝ} (hp : p ≠ (0, 0)) :
    0 < 2 * e * lam ^ 2 *
        magFieldZ (abrikosovAx e n (alphaAsymp lam)) (abrikosovAy e n (alphaAsymp lam)) p ∧
      -(n : ℝ) * Real.besselK 0 (rad2D p / lam) < 0 ∧
      2 * e * lam ^ 2 *
          magFieldZ (abrikosovAx e n (alphaAsymp lam)) (abrikosovAy e n (alphaAsymp lam)) p ≠
        -(n : ℝ) * Real.besselK 0 (rad2D p / lam) := by
  have hpos : 0 < (n : ℝ) * Real.besselK 0 (rad2D p / lam) :=
    mul_pos (by exact_mod_cast hn) (Real.besselK_pos 0 (div_pos (rad2D_pos' hp) hlam))
  rw [abrikosovMagFieldZ_alphaAsymp hp he.ne' hlam]
  exact ⟨hpos, by linarith, by linarith⟩

end Papers.arxiv_2308_09172

end
