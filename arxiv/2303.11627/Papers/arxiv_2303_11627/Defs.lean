module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maksim V. Kukushkin, "Schatten-von Neumann
   classes with more subtle asymptotics than one of the power type", arXiv:2303.11627v1,
   https://arxiv.org/abs/2303.11627. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.InnerProductSpace.CartesianNumerical.Basic
public import PaperLib.Analysis.InnerProductSpace.NumericalRange
public import PaperLib.Analysis.InnerProductSpace.NumericalRangeCompression
public import PaperLib.Analysis.OperatorIdeal.QuasiSchatten
public import PaperLib.Analysis.OperatorIdeal.WeakTraceClass
public import PaperLib.Analysis.SectorialCalculus.Sector
public import PaperLib.Analysis.Spectral.RieszProjection.SimplePole
public import Mathlib.Algebra.GroupWithZero.Units.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.LinearAlgebra.Complex.Module
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Adjoint
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Compact

/-!
# Shared Definitions for Schatten–von Neumann Classes with Subtle Asymptotics

This module establishes the shared mathematical definitions and basic API used throughout the
formalization of M. V. Kukushkin, *Schatten-von Neumann classes with more subtle asymptotics than
one of the power type* (`arXiv:2303.11627v1`), stated on canonical `Mathlib`, `TauCeti`, and
`PaperLib` carriers.

## Main declarations

- `mem_closedSector_iff_tan`, `IsSectorialCLM`: tangent characterization of `Complex.closedSector`
  on $[0, \pi/2)$ and sectorial bounded operators ($\Theta(B) \subseteq \overline{\Sigma}_\theta$).
- `realPart_sub_I_smul_imaginaryPart`, `isPositive_realPart_of_isSectorialCLM`,
  `isCompactOperator_realPart`, `isCompactOperator_imagPart`: Hilbert-space helpers for the
  canonical Hermitian components `ℜ B` and `ℑ B`.
- `MemSchattenStar`: convergence-exponent Schatten–von Neumann class $\mathfrak{S}^\star_\rho$.
- `countingFun`: singular-value counting function $n_B(r)$ associated with $\{s_i(B)^{-1}\}$.
- `logPowDeriv`, `hasDerivAt_log_rpow_one_add`: the derivative $(\ln^{1+\kappa} x)'$ used in the
  refined asymptotic conditions.
- `IsCompactEmbedding`, `SatisfiesH2`: hypotheses `(H1)` and `(H2)` for a densely defined operator
  acting from a compactly embedded Hilbert space $\mathfrak{H}_+ \subset\subset \mathfrak{H}$.
- `resolventKernel`, `hankelRayIntegral`, `hankelArcIntegral`, `lidskiiContourIntegral`,
  `lidskiiPolyH`, `eigenvalueResidueTerm`, `abelLidskiiBlock`, `IsEigenvalueEnum`, `SatisfiesS1`:
  the Hankel-type contour integral, Lidskii polynomials, root-subspace residue blocks, and
  Abel–Lidskii expansion statement `(S1)`.

## Source correspondence

`main.tex` (`arXiv:2303.11627v1`, compiled lines 1–1487):
- Section 2 (Preliminaries, lines 84–245): `Complex.closedSector`, `IsSectorialCLM`, `ℜ`, `ℑ`,
  `MemSchattenStar`, `countingFun`, `IsCompactEmbedding`, `SatisfiesH2`, `lidskiiPolyH`,
  `eigenvalueResidueTerm`, `abelLidskiiBlock`.
- Section 3.2 (line 458): `logPowDeriv`.
- Section 3.5 (lines 786–795, statement `(S1)`): `resolventKernel`, `lidskiiContourIntegral`,
  `SatisfiesS1`.

## Formalization Notes

None.
-/

open scoped InnerProductSpace NNReal ENNReal ComplexStarModule
open Filter MeasureTheory Set Topology

namespace Papers.arxiv_2303_11627

public section

/-! ### 1. Complex sectors and sectorial operators -/

/-- Tangent characterization of `Complex.closedSector θ` on $\theta \in [0, \pi/2)$:
$z \in \overline{\Sigma}_\theta \iff$
$\mathrm{Re}\,z \ge 0 \land |\mathrm{Im}\,z| \le \tan\theta \cdot \mathrm{Re}\,z$. -/
theorem mem_closedSector_iff_tan {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ : θ < Real.pi / 2) {z : ℂ} :
    z ∈ Complex.closedSector θ ↔ 0 ≤ z.re ∧ |z.im| ≤ Real.tan θ * z.re := by
  rw [Complex.mem_closedSector_iff]
  by_cases hz : z = 0
  · subst hz; simp
  have hnorm_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hcos : Real.cos z.arg = z.re / ‖z‖ := Complex.cos_arg hz
  have htan : Real.tan z.arg = z.im / z.re := Complex.tan_arg z
  constructor
  · rintro (rfl | harg)
    · exact absurd rfl hz
    · have harg_lt : |z.arg| < Real.pi / 2 := harg.trans_lt hθ
      have hcos_pos : 0 < Real.cos z.arg :=
        Real.cos_pos_of_mem_Ioo ⟨(abs_lt.mp harg_lt).1, (abs_lt.mp harg_lt).2⟩
      have hre_pos : 0 < z.re := by
        have := mul_pos hcos_pos hnorm_pos
        rwa [hcos, div_mul_cancel₀ _ hnorm_pos.ne'] at this
      refine ⟨hre_pos.le, ?_⟩
      have htan_le : Real.tan |z.arg| ≤ Real.tan θ :=
        Real.strictMonoOn_tan.monotoneOn
          ⟨by linarith [Real.pi_pos, abs_nonneg z.arg], harg_lt⟩
          ⟨by linarith [Real.pi_pos], hθ⟩ harg
      have htan_abs : Real.tan |z.arg| = |z.im| / z.re := by
        rcases le_total 0 z.arg with harg0 | harg0
        · rw [abs_of_nonneg harg0, htan]
          have htan_nn : 0 ≤ Real.tan z.arg :=
            Real.tan_nonneg_of_nonneg_of_le_pi_div_two harg0 (abs_lt.mp harg_lt).2.le
          have him_nn : 0 ≤ z.im := by
            rw [htan, div_nonneg_iff] at htan_nn
            rcases htan_nn with ⟨h, _⟩ | ⟨_, h⟩
            · exact h
            · linarith
          rw [abs_of_nonneg him_nn]
        · rw [abs_of_nonpos harg0, Real.tan_neg, htan]
          have htan_nn : 0 ≤ Real.tan (-z.arg) :=
            Real.tan_nonneg_of_nonneg_of_le_pi_div_two (neg_nonneg.mpr harg0)
              (by linarith [(abs_lt.mp harg_lt).1])
          rw [Real.tan_neg, htan] at htan_nn
          have him_np : z.im ≤ 0 := by
            have hdiv : z.im / z.re ≤ 0 := by linarith
            rw [div_nonpos_iff] at hdiv
            rcases hdiv with ⟨_, h⟩ | ⟨h, _⟩
            · linarith
            · exact h
          rw [abs_of_nonpos him_np, neg_div]
      rw [htan_abs, div_le_iff₀ hre_pos] at htan_le
      exact htan_le
  · rintro ⟨hre, him⟩
    right
    rcases eq_or_lt_of_le hre with hre0 | hre_pos
    · have him0 : z.im = 0 := abs_nonpos_iff.mp (by simpa [← hre0] using him)
      exact absurd (Complex.ext hre0.symm him0) hz
    · have hcos_pos : 0 < Real.cos z.arg := by rw [hcos]; positivity
      have harg_lt : |z.arg| < Real.pi / 2 := by
        rw [abs_lt]
        have hpi := Complex.abs_arg_le_pi z
        have h1 : -(Real.pi / 2) < z.arg := by
          by_contra hle; push Not at hle
          have : Real.cos z.arg ≤ 0 := by
            have := Real.cos_nonpos_of_pi_div_two_le_of_le (x := -z.arg) (by linarith)
              (by linarith [(abs_le.mp hpi).1])
            rwa [Real.cos_neg] at this
          linarith
        have h2 : z.arg < Real.pi / 2 := by
          by_contra hle; push Not at hle
          have := Real.cos_nonpos_of_pi_div_two_le_of_le hle
            (by linarith [(abs_le.mp hpi).2, Real.pi_pos])
          linarith
        exact ⟨h1, h2⟩
      have htan_abs : Real.tan |z.arg| = |z.im| / z.re := by
        rcases le_total 0 z.arg with harg0 | harg0
        · rw [abs_of_nonneg harg0, htan]
          have htan_nn : 0 ≤ Real.tan z.arg :=
            Real.tan_nonneg_of_nonneg_of_le_pi_div_two harg0 (abs_lt.mp harg_lt).2.le
          have him_nn : 0 ≤ z.im := by
            rw [htan, div_nonneg_iff] at htan_nn
            rcases htan_nn with ⟨h, _⟩ | ⟨_, h⟩
            · exact h
            · linarith
          rw [abs_of_nonneg him_nn]
        · rw [abs_of_nonpos harg0, Real.tan_neg, htan]
          have htan_nn : 0 ≤ Real.tan (-z.arg) :=
            Real.tan_nonneg_of_nonneg_of_le_pi_div_two (neg_nonneg.mpr harg0)
              (by linarith [(abs_lt.mp harg_lt).1])
          rw [Real.tan_neg, htan] at htan_nn
          have him_np : z.im ≤ 0 := by
            have hdiv : z.im / z.re ≤ 0 := by linarith
            rw [div_nonpos_iff] at hdiv
            rcases hdiv with ⟨_, h⟩ | ⟨h, _⟩
            · linarith
            · exact h
          rw [abs_of_nonpos him_np, neg_div]
      have htan_le : Real.tan |z.arg| ≤ Real.tan θ := by
        rw [htan_abs, div_le_iff₀ hre_pos]; exact him
      by_contra hlt; push Not at hlt
      have hstrict : Real.tan θ < Real.tan |z.arg| :=
        Real.strictMonoOn_tan
          ⟨by linarith [Real.pi_pos], hθ⟩
          ⟨by linarith [Real.pi_pos, abs_nonneg z.arg], harg_lt⟩ hlt
      linarith

/-- A bounded operator $B \in \mathcal{B}(\mathfrak{H})$ is *sectorial* with semi-angle
$\theta \in [0, \pi/2)$ if its numerical range $\Theta(B)$ is contained in
`Complex.closedSector θ`. -/
def IsSectorialCLM {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (B : H →L[ℂ] H) (θ : ℝ) : Prop :=
  0 ≤ θ ∧ θ < Real.pi / 2 ∧ B.numericalRange ⊆ Complex.closedSector θ

theorem isSectorialCLM_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (B : H →L[ℂ] H) (θ : ℝ) :
    IsSectorialCLM B θ ↔ 0 ≤ θ ∧ θ < Real.pi / 2 ∧ B.numericalRange ⊆ Complex.closedSector θ := by
  rfl

@[simp]
theorem isSectorialCLM_iff {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {B : H →L[ℂ] H} {θ : ℝ} :
    IsSectorialCLM B θ ↔ 0 ≤ θ ∧ θ < Real.pi / 2 ∧ B.numericalRange ⊆ Complex.closedSector θ := by
  rfl

private theorem inner_unit_scale {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (B : H →L[ℂ] H) {x : H} (hx : x ≠ 0) :
    ∃ u : H, ‖u‖ = 1 ∧ ⟪u, B u⟫_ℂ = ((‖x‖⁻¹ ^ 2 : ℝ) : ℂ) * ⟪x, B x⟫_ℂ := by
  have hnorm : 0 < ‖x‖ := norm_pos_iff.mpr hx
  refine ⟨((‖x‖⁻¹ : ℝ) : ℂ) • x, ?_, ?_⟩
  · rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnorm),
      inv_mul_cancel₀ hnorm.ne']
  · rw [map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
      ← mul_assoc, ← Complex.ofReal_mul, sq]

theorem IsSectorialCLM.re_inner_nonneg {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {B : H →L[ℂ] H} {θ : ℝ} (hB : IsSectorialCLM B θ) (x : H) :
    0 ≤ (⟪x, B x⟫_ℂ).re := by
  by_cases hx : x = 0
  · simp [hx]
  · obtain ⟨u, hu, hscale⟩ := inner_unit_scale B hx
    have hmem : ⟪u, B u⟫_ℂ ∈ Complex.closedSector θ :=
      hB.2.2 (ContinuousLinearMap.inner_apply_self_mem_numericalRange B hu)
    have htan := (mem_closedSector_iff_tan hB.1 hB.2.1).mp hmem
    have hre : 0 ≤ (‖x‖⁻¹ ^ 2) * (⟪x, B x⟫_ℂ).re := by
      have h1 := htan.1
      rw [hscale, Complex.re_ofReal_mul] at h1
      exact h1
    exact nonneg_of_mul_nonneg_right hre (by positivity)

theorem IsSectorialCLM.abs_im_inner_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {B : H →L[ℂ] H} {θ : ℝ} (hB : IsSectorialCLM B θ) (x : H) :
    |(⟪x, B x⟫_ℂ).im| ≤ Real.tan θ * (⟪x, B x⟫_ℂ).re := by
  by_cases hx : x = 0
  · simp [hx]
  · obtain ⟨u, hu, hscale⟩ := inner_unit_scale B hx
    have hmem : ⟪u, B u⟫_ℂ ∈ Complex.closedSector θ :=
      hB.2.2 (ContinuousLinearMap.inner_apply_self_mem_numericalRange B hu)
    have htan := (mem_closedSector_iff_tan hB.1 hB.2.1).mp hmem
    have hpos : 0 < ‖x‖⁻¹ ^ 2 := by positivity
    have hle : (‖x‖⁻¹ ^ 2) * |(⟪x, B x⟫_ℂ).im| ≤
        (‖x‖⁻¹ ^ 2) * (Real.tan θ * (⟪x, B x⟫_ℂ).re) := by
      have h2 := htan.2
      rw [hscale, Complex.im_ofReal_mul, Complex.re_ofReal_mul, abs_mul, abs_of_pos hpos] at h2
      linarith
    exact le_of_mul_le_mul_left hle hpos

theorem IsSectorialCLM.spectrum_subset {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {B : H →L[ℂ] H} {θ : ℝ} (hB : IsSectorialCLM B θ) :
    spectrum ℂ B ⊆ Complex.closedSector θ :=
  (ContinuousLinearMap.spectrum_subset_closure_numericalRange B).trans
    (closure_minimal hB.2.2 (Complex.isClosed_closedSector θ))

/-! ### 2. Hermitian real and imaginary components (`ℜ` and `ℑ`) -/

section HermitianParts

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

@[simp]
theorem realPart_sub_I_smul_imaginaryPart (B : H →L[ℂ] H) :
    (ℜ B : H →L[ℂ] H) - Complex.I • (ℑ B : H →L[ℂ] H) = B.adjoint := by
  have h1 : B = (ℜ B : H →L[ℂ] H) + Complex.I • (ℑ B : H →L[ℂ] H) :=
    (realPart_add_I_smul_imaginaryPart B).symm
  have h2 : star B = star ((ℜ B : H →L[ℂ] H) + Complex.I • (ℑ B : H →L[ℂ] H)) :=
    congrArg star h1
  simpa [ContinuousLinearMap.star_eq_adjoint, (ℜ B).2.star_eq, (ℑ B).2.star_eq,
    star_smul, Complex.star_def, sub_eq_add_neg] using h2.symm

theorem isPositive_realPart_of_isSectorialCLM {B : H →L[ℂ] H} {θ : ℝ}
    (hB : IsSectorialCLM B θ) : (ℜ B : H →L[ℂ] H).IsPositive := by
  rw [ContinuousLinearMap.isPositive_iff_numericalRange]
  intro z hz
  obtain ⟨x, _, rfl⟩ := ContinuousLinearMap.mem_numericalRange_iff.mp hz
  rw [ContinuousLinearMap.inner_realPart_apply_self]
  exact ⟨Complex.ofReal_im _, by simpa using hB.re_inner_nonneg x⟩

theorem isCompactOperator_realPart {B : H →L[ℂ] H} (hB : IsCompactOperator B) :
    IsCompactOperator (ℜ B : H →L[ℂ] H) := by
  have hadj : IsCompactOperator (star B : H →L[ℂ] H) := by
    rw [ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.isCompactOperator_iff_tendsto_singularValue]
    rw [ContinuousLinearMap.isCompactOperator_iff_tendsto_singularValue] at hB
    have heq : (ContinuousLinearMap.adjoint B).singularValue = B.singularValue := by
      ext n
      exact congrArg NNReal.toReal (ContinuousLinearMap.singularValue_adjoint B n)
    rwa [heq]
  rw [realPart_apply_coe]
  exact (hB.add hadj).smul _

theorem isCompactOperator_imagPart {B : H →L[ℂ] H} (hB : IsCompactOperator B) :
    IsCompactOperator (ℑ B : H →L[ℂ] H) := by
  have hadj : IsCompactOperator (star B : H →L[ℂ] H) := by
    rw [ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.isCompactOperator_iff_tendsto_singularValue]
    rw [ContinuousLinearMap.isCompactOperator_iff_tendsto_singularValue] at hB
    have heq : (ContinuousLinearMap.adjoint B).singularValue = B.singularValue := by
      ext n
      exact congrArg NNReal.toReal (ContinuousLinearMap.singularValue_adjoint B n)
    rwa [heq]
  rw [imaginaryPart_apply_coe]
  exact ((hB.sub hadj).smul _).smul _

end HermitianParts

/-! ### 3. Convergence-exponent Schatten–von Neumann class and counting function -/

/-- The Schatten–von Neumann class of convergence exponent $\rho$,
$\mathfrak{S}^\star_\rho(\mathfrak{H}) = \{ T \mid (\forall \varepsilon > 0,\;
T \in \mathfrak{S}_{\rho+\varepsilon}) \land T \notin \mathfrak{S}_\rho \}$ for $\rho > 0$. -/
def MemSchattenStar {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (ρ : ℝ) (T : H →L[ℂ] H) : Prop :=
  0 < ρ ∧ (∀ ε : ℝ, 0 < ε → T.MemSchatten (ρ + ε)) ∧ ¬ T.MemSchatten ρ

theorem memSchattenStar_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (ρ : ℝ) (T : H →L[ℂ] H) :
    MemSchattenStar ρ T ↔
      0 < ρ ∧ (∀ ε : ℝ, 0 < ε → T.MemSchatten (ρ + ε)) ∧ ¬ T.MemSchatten ρ := by rfl

@[simp]
theorem memSchattenStar_iff {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {ρ : ℝ} {T : H →L[ℂ] H} :
    MemSchattenStar ρ T ↔
      0 < ρ ∧ (∀ ε : ℝ, 0 < ε → T.MemSchatten (ρ + ε)) ∧ ¬ T.MemSchatten ρ := by rfl

theorem MemSchattenStar.pos {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {ρ : ℝ} {T : H →L[ℂ] H} (h : MemSchattenStar ρ T) : 0 < ρ := h.1

theorem MemSchattenStar.memSchatten_add {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {ρ : ℝ} {T : H →L[ℂ] H} (h : MemSchattenStar ρ T) {ε : ℝ} (hε : 0 < ε) :
    T.MemSchatten (ρ + ε) := h.2.1 ε hε

theorem MemSchattenStar.not_memSchatten {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {ρ : ℝ} {T : H →L[ℂ] H} (h : MemSchattenStar ρ T) : ¬ T.MemSchatten ρ := h.2.2

theorem MemSchattenStar.isCompactOperator {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {ρ : ℝ} {T : H →L[ℂ] H}
    (h : MemSchattenStar ρ T) : IsCompactOperator T :=
  (h.memSchatten_add zero_lt_one).isCompactOperator

theorem MemSchattenStar.ne_zero {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {ρ : ℝ} {T : H →L[ℂ] H} (h : MemSchattenStar ρ T) : T ≠ 0 := by
  rintro rfl
  exact h.not_memSchatten (ContinuousLinearMap.memSchatten_zero h.pos)

/-- Real-valued singular-value counting function $n_B(r) = \#\{ i : s_i(B)^{-1} < r \}$ for
$r > 0$ (and $0$ for $r \le 0$). -/
noncomputable def countingFun {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (B : H →L[ℂ] H) (r : ℝ) : ℝ :=
  if 0 < r then ((B.singularValueCount r⁻¹).toNat : ℝ) else 0

theorem countingFun_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (B : H →L[ℂ] H) (r : ℝ) :
    countingFun B r = if 0 < r then ((B.singularValueCount r⁻¹).toNat : ℝ) else 0 := by rfl

@[simp]
theorem countingFun_of_pos {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (B : H →L[ℂ] H) {r : ℝ} (hr : 0 < r) :
    countingFun B r = ((B.singularValueCount r⁻¹).toNat : ℝ) := by
  simp [countingFun, hr]

@[simp]
theorem countingFun_of_nonpos {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (B : H →L[ℂ] H) {r : ℝ} (hr : r ≤ 0) :
    countingFun B r = 0 := by
  simp [countingFun, not_lt.mpr hr]

theorem countingFun_nonneg {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (B : H →L[ℂ] H) (r : ℝ) : 0 ≤ countingFun B r := by
  by_cases hr : 0 < r
  · simp [hr]
  · simp [not_lt.mp hr]

theorem singularValueCount_ne_top_of_isCompact {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {B : H →L[ℂ] H} (hB : IsCompactOperator B) {t : ℝ} (ht : 0 < t) :
    B.singularValueCount t ≠ ⊤ := by
  have htend : Tendsto (fun n ↦ (B.singularValue n : ℝ)) atTop (𝓝 0) :=
    (NNReal.continuous_coe.tendsto 0).comp hB.tendsto_singularValue
  obtain ⟨N, hN⟩ := (tendsto_order.mp htend).2 t ht |>.exists_forall_of_atTop
  have hle : B.singularValueCount t ≤ N :=
    ContinuousLinearMap.singularValueCount_le_iff.mpr (hN N le_rfl).le
  exact ne_top_of_le_ne_top (ENat.natCast_ne_top N) hle

theorem countingFun_mono {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {B : H →L[ℂ] H} (hB : IsCompactOperator B) : Monotone (countingFun B) := by
  intro r₁ r₂ hr
  by_cases h1 : 0 < r₁
  · have h2 : 0 < r₂ := h1.trans_le hr
    rw [countingFun_of_pos B h1, countingFun_of_pos B h2]
    have hinv : r₂⁻¹ ≤ r₁⁻¹ := inv_anti₀ h1 hr
    have hcount : B.singularValueCount r₁⁻¹ ≤ B.singularValueCount r₂⁻¹ :=
      B.singularValueCount_antitone hinv
    exact Nat.cast_le.mpr
      (ENat.toNat_le_toNat hcount (singularValueCount_ne_top_of_isCompact hB (inv_pos.mpr h2)))
  · rw [countingFun_of_nonpos B (not_lt.mp h1)]
    exact countingFun_nonneg B r₂

theorem countingFun_eq_zero_of_mul_norm_le_one {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (B : H →L[ℂ] H) {r : ℝ} (hr : r * ‖B‖ ≤ 1) :
    countingFun B r = 0 := by
  by_cases hr0 : 0 < r
  · rw [countingFun_of_pos B hr0]
    have hle : ‖B‖ ≤ r⁻¹ := by
      rw [← one_div, le_div_iff₀ hr0]
      linarith
    rw [ContinuousLinearMap.singularValueCount_eq_zero_of_norm_le hle]
    simp
  · exact countingFun_of_nonpos B (not_lt.mp hr0)

/-! ### 4. Logarithmic-power derivative condition -/

/-- The logarithmic-power derivative $(\ln^{1+\kappa} x)' = (1+\kappa) (\ln x)^\kappa / x$. -/
noncomputable def logPowDeriv (κ x : ℝ) : ℝ :=
  (1 + κ) * (Real.log x) ^ κ / x

theorem logPowDeriv_def (κ x : ℝ) :
    logPowDeriv κ x = (1 + κ) * (Real.log x) ^ κ / x := by rfl

theorem hasDerivAt_log_rpow_one_add {κ x : ℝ} (hx : 1 < x) :
    HasDerivAt (fun t : ℝ ↦ (Real.log t) ^ (1 + κ)) (logPowDeriv κ x) x := by
  have hx0 : 0 < x := zero_lt_one.trans hx
  have hlog : 0 < Real.log x := Real.log_pos hx
  have h1 : HasDerivAt Real.log x⁻¹ x := Real.hasDerivAt_log hx0.ne'
  have h2 : HasDerivAt (fun y : ℝ ↦ y ^ (1 + κ)) ((1 + κ) * (Real.log x) ^ ((1 + κ) - 1))
      (Real.log x) := Real.hasDerivAt_rpow_const (Or.inl hlog.ne')
  have hcomp := h2.comp x h1
  have heq : (1 + κ) * (Real.log x) ^ ((1 + κ) - 1) * x⁻¹ = logPowDeriv κ x := by
    rw [logPowDeriv, add_sub_cancel_left]
    ring
  rw [← heq]
  exact hcomp

/-! ### 5. Hypotheses (H1) and (H2) for compactly embedded Hilbert spaces -/

/-- Compact dense embedding $\mathfrak{H}_+ \subset\subset \mathfrak{H}$: an injective, compact,
dense-range continuous linear operator $\iota : \mathfrak{H}_+ \to \mathfrak{H}$. -/
def IsCompactEmbedding {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] (ι : V →L[ℂ] H) : Prop :=
  Function.Injective ι ∧ DenseRange ι ∧ IsCompactOperator ι

theorem isCompactEmbedding_def {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] (ι : V →L[ℂ] H) :
    IsCompactEmbedding ι ↔ Function.Injective ι ∧ DenseRange ι ∧ IsCompactOperator ι := by rfl

@[simp]
theorem isCompactEmbedding_iff {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] {ι : V →L[ℂ] H} :
    IsCompactEmbedding ι ↔ Function.Injective ι ∧ DenseRange ι ∧ IsCompactOperator ι := by rfl

/-- Hypothesis `(H2)` for a linear operator $L : \mathfrak{M} \to \mathfrak{H}$ defined on a linear
manifold $\mathfrak{M} \subseteq \mathfrak{H}_+$:
$|\langle g, L f \rangle_{\mathfrak{H}}| \le C_1 \|f\|_{\mathfrak{H}_+} \|g\|_{\mathfrak{H}_+}$ and
$\mathrm{Re}\,\langle f, L f \rangle_{\mathfrak{H}} \ge C_2 \|f\|_{\mathfrak{H}_+}^2$ for all
$f, g \in \mathfrak{M}$ with $C_1, C_2 > 0$. -/
def SatisfiesH2 {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (ι : V →L[ℂ] H) {M : Submodule ℂ V} (L : M →ₗ[ℂ] H) (C₁ C₂ : ℝ) : Prop :=
  0 < C₁ ∧ 0 < C₂ ∧
    (∀ f g : M, ‖⟪ι g.1, L f⟫_ℂ‖ ≤ C₁ * ‖f.1‖ * ‖g.1‖) ∧
    (∀ f : M, C₂ * ‖f.1‖ ^ 2 ≤ (⟪ι f.1, L f⟫_ℂ).re)

theorem satisfiesH2_def {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (ι : V →L[ℂ] H) {M : Submodule ℂ V} (L : M →ₗ[ℂ] H) (C₁ C₂ : ℝ) :
    SatisfiesH2 ι L C₁ C₂ ↔
      0 < C₁ ∧ 0 < C₂ ∧
      (∀ f g : M, ‖⟪ι g.1, L f⟫_ℂ‖ ≤ C₁ * ‖f.1‖ * ‖g.1‖) ∧
      (∀ f : M, C₂ * ‖f.1‖ ^ 2 ≤ (⟪ι f.1, L f⟫_ℂ).re) := by rfl

@[simp]
theorem satisfiesH2_iff {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {ι : V →L[ℂ] H} {M : Submodule ℂ V} {L : M →ₗ[ℂ] H} {C₁ C₂ : ℝ} :
    SatisfiesH2 ι L C₁ C₂ ↔
      0 < C₁ ∧ 0 < C₂ ∧
      (∀ f g : M, ‖⟪ι g.1, L f⟫_ℂ‖ ≤ C₁ * ‖f.1‖ * ‖g.1‖) ∧
      (∀ f : M, C₂ * ‖f.1‖ ^ 2 ≤ (⟪ι f.1, L f⟫_ℂ).re) := by rfl

/-! ### 6. Abel–Lidskii contour integrals, Lidskii polynomials, and statement `(S1)` -/

section AbelLidskiiDefs

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Integrand $e^{-\lambda^\alpha t} B (I - \lambda B)^{-1} f$ of the Abel–Lidskii contour
integral. -/
noncomputable def resolventKernel (B : H →L[ℂ] H) (α t : ℝ) (f : H) (z : ℂ) : H :=
  Complex.exp (-(z ^ (α : ℂ)) * (t : ℂ)) • B (Ring.inverse (1 - z • B) f)

theorem resolventKernel_def (B : H →L[ℂ] H) (α t : ℝ) (f : H) (z : ℂ) :
    resolventKernel B α t f z =
      Complex.exp (-(z ^ (α : ℂ)) * (t : ℂ)) • B (Ring.inverse (1 - z • B) f) := by rfl

/-- Outward ray integral $\int_{r_0}^{\infty} e^{i\phi} g(s e^{i\phi})\,ds$. -/
noncomputable def hankelRayIntegral (g : ℂ → H) (r₀ φ : ℝ) : H :=
  ∫ s in Set.Ioi r₀,
    Complex.exp (Complex.I * (φ : ℂ)) • g ((s : ℂ) * Complex.exp (Complex.I * (φ : ℂ)))

theorem hankelRayIntegral_def (g : ℂ → H) (r₀ φ : ℝ) :
    hankelRayIntegral g r₀ φ =
      ∫ s in Set.Ioi r₀,
        Complex.exp (Complex.I * (φ : ℂ)) • g ((s : ℂ) * Complex.exp (Complex.I * (φ : ℂ))) := by
  rfl

/-- Counterclockwise circular arc integral
$\int_{-\phi}^{\phi} i r_0 e^{i\psi} g(r_0 e^{i\psi})\,d\psi$. -/
noncomputable def hankelArcIntegral (g : ℂ → H) (r₀ φ : ℝ) : H :=
  ∫ ψ in (-φ)..φ,
    (Complex.I * (r₀ : ℂ) * Complex.exp (Complex.I * (ψ : ℂ))) •
      g ((r₀ : ℂ) * Complex.exp (Complex.I * (ψ : ℂ)))

theorem hankelArcIntegral_def (g : ℂ → H) (r₀ φ : ℝ) :
    hankelArcIntegral g r₀ φ =
      ∫ ψ in (-φ)..φ,
        (Complex.I * (r₀ : ℂ) * Complex.exp (Complex.I * (ψ : ℂ))) •
          g ((r₀ : ℂ) * Complex.exp (Complex.I * (ψ : ℂ))) := by rfl

/-- The Abel–Lidskii contour integral
$\frac{1}{2\pi i}\int_{\vartheta(B)} e^{-\lambda^\alpha t} B (I - \lambda B)^{-1} f\,d\lambda$
along the Hankel-type contour $\vartheta(B)$ of inner radius $r_0 > 0$ and ray half-angle $\phi$,
oriented inward along $\arg\lambda = -\phi$, counterclockwise along $|\lambda| = r_0$, and outward
along $\arg\lambda = +\phi$ (enclosing the sector clockwise). -/
noncomputable def lidskiiContourIntegral (B : H →L[ℂ] H) (α t r₀ φ : ℝ) (f : H) : H :=
  (2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
    (-hankelRayIntegral (resolventKernel B α t f) r₀ (-φ) +
      hankelArcIntegral (resolventKernel B α t f) r₀ φ +
      hankelRayIntegral (resolventKernel B α t f) r₀ φ)

theorem lidskiiContourIntegral_def (B : H →L[ℂ] H) (α t r₀ φ : ℝ) (f : H) :
    lidskiiContourIntegral B α t r₀ φ f =
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
        (-hankelRayIntegral (resolventKernel B α t f) r₀ (-φ) +
          hankelArcIntegral (resolventKernel B α t f) r₀ φ +
          hankelRayIntegral (resolventKernel B α t f) r₀ φ) := by rfl

/-- Lidskii polynomial factor
$H_m(\varphi, z, t) = \frac{e^{\varphi(z) t}}{m!}
\left.\frac{d^m}{d\zeta^m}\bigl(e^{-\varphi(\zeta^{-1}) t}\bigr)\right|_{\zeta = z^{-1}}$. -/
noncomputable def lidskiiPolyH (φ : ℂ → ℂ) (z : ℂ) (t : ℝ) (m : ℕ) : ℂ :=
  (Complex.exp (φ z * (t : ℂ)) / (m.factorial : ℂ)) *
    iteratedDeriv m (fun ζ : ℂ ↦ Complex.exp (-φ ζ⁻¹ * (t : ℂ))) z⁻¹

theorem lidskiiPolyH_def (φ : ℂ → ℂ) (z : ℂ) (t : ℝ) (m : ℕ) :
    lidskiiPolyH φ z t m =
      (Complex.exp (φ z * (t : ℂ)) / (m.factorial : ℂ)) *
        iteratedDeriv m (fun ζ : ℂ ↦ Complex.exp (-φ ζ⁻¹ * (t : ℂ))) z⁻¹ := by rfl

/-- Root-subspace residue contribution of an isolated nonzero eigenvalue $\mu$ of $B$ for the
Abel–Lidskii series with symbol $\varphi$ at parameter $t$. -/
noncomputable def eigenvalueResidueTerm (B : H →L[ℂ] H) (φ : ℂ → ℂ) (t : ℝ) (μ : ℂ) (f : H) : H :=
  let P := (B.toLinearMap.toPMap ⊤).pointRieszProjection μ
  ∑ m ∈ Finset.range (Module.finrank ℂ (LinearMap.range P.toLinearMap)),
    (Complex.exp (-φ μ⁻¹ * (t : ℂ)) * lidskiiPolyH φ μ⁻¹ t m) •
      (((B - μ • (1 : H →L[ℂ] H)) ^ m) (P f))

theorem eigenvalueResidueTerm_def (B : H →L[ℂ] H) (φ : ℂ → ℂ) (t : ℝ) (μ : ℂ) (f : H) :
    eigenvalueResidueTerm B φ t μ f =
      ∑ m ∈ Finset.range
          (Module.finrank ℂ
            (LinearMap.range ((B.toLinearMap.toPMap ⊤).pointRieszProjection μ).toLinearMap)),
        (Complex.exp (-φ μ⁻¹ * (t : ℂ)) * lidskiiPolyH φ μ⁻¹ t m) •
          (((B - μ • (1 : H →L[ℂ] H)) ^ m)
            ((B.toLinearMap.toPMap ⊤).pointRieszProjection μ f)) := by rfl

/-- The $\nu$-th bracketed Abel–Lidskii partial sum
$\mathcal{A}_\nu(\varphi, t) f = \sum_{q = N_\nu}^{N_{\nu+1} - 1} \mathrm{Res}_{\mu_q}$
corresponding to the eigenvalue enumeration `ev` and bracket sequence `N`. -/
noncomputable def abelLidskiiBlock (B : H →L[ℂ] H) (ev : ℕ → ℂ) (N : ℕ → ℕ)
    (φ : ℂ → ℂ) (t : ℝ) (ν : ℕ) (f : H) : H :=
  ∑ q ∈ Finset.Ico (N ν) (N (ν + 1)), eigenvalueResidueTerm B φ t (ev q) f

theorem abelLidskiiBlock_def (B : H →L[ℂ] H) (ev : ℕ → ℂ) (N : ℕ → ℕ)
    (φ : ℂ → ℂ) (t : ℝ) (ν : ℕ) (f : H) :
    abelLidskiiBlock B ev N φ t ν f =
      ∑ q ∈ Finset.Ico (N ν) (N (ν + 1)), eigenvalueResidueTerm B φ t (ev q) f := by rfl

/-- Ordering of all distinct nonzero eigenvalues of $B$ in non-increasing order of modulus. -/
def IsEigenvalueEnum (B : H →L[ℂ] H) (ev : ℕ → ℂ) : Prop :=
  Function.Injective ev ∧
    Set.range ev = spectrum ℂ B \ {0} ∧
    Antitone (fun q ↦ ‖ev q‖)

theorem isEigenvalueEnum_def (B : H →L[ℂ] H) (ev : ℕ → ℂ) :
    IsEigenvalueEnum B ev ↔
      Function.Injective ev ∧ Set.range ev = spectrum ℂ B \ {0} ∧
      Antitone (fun q ↦ ‖ev q‖) := by rfl

@[simp]
theorem isEigenvalueEnum_iff {B : H →L[ℂ] H} {ev : ℕ → ℂ} :
    IsEigenvalueEnum B ev ↔
      Function.Injective ev ∧ Set.range ev = spectrum ℂ B \ {0} ∧
      Antitone (fun q ↦ ‖ev q‖) := by rfl

/-- Statement `(S1)` for a compact sectorial operator $B$ with semi-angle $\theta$, exponent
$\alpha > 0$, eigenvalue enumeration `ev`, and bracket sequence `N`: for every inner radius
$0 < r_0 < \|B\|^{-1}$, every angular margin $\varepsilon > 0$ with
$\theta + \varepsilon < \min(\pi/2, \pi/(2\alpha))$, every $t > 0$, and every $f \in \mathfrak{H}$,
the bracketed Abel–Lidskii series $\sum_{\nu=0}^\infty \mathcal{A}_\nu(\lambda^\alpha, t) f$
converges absolutely to the contour integral
$\frac{1}{2\pi i}\int_{\vartheta(B)} e^{-\lambda^\alpha t} B (I - \lambda B)^{-1} f\,d\lambda$. -/
def SatisfiesS1 (B : H →L[ℂ] H) (θ α : ℝ) (ev : ℕ → ℂ) (N : ℕ → ℕ) : Prop :=
  N 0 = 0 ∧ StrictMono N ∧
    ∀ (r₀ ε t : ℝ), 0 < r₀ → r₀ * ‖B‖ < 1 → 0 < ε →
      θ + ε < Real.pi / 2 → θ + ε < Real.pi / (2 * α) → 0 < t →
      ∀ f : H,
        HasSum (fun ν ↦ abelLidskiiBlock B ev N (fun z : ℂ ↦ z ^ (α : ℂ)) t ν f)
          (lidskiiContourIntegral B α t r₀ (θ + ε) f) ∧
        Summable (fun ν ↦ ‖abelLidskiiBlock B ev N (fun z : ℂ ↦ z ^ (α : ℂ)) t ν f‖)

theorem satisfiesS1_def (B : H →L[ℂ] H) (θ α : ℝ) (ev : ℕ → ℂ) (N : ℕ → ℕ) :
    SatisfiesS1 B θ α ev N ↔
      N 0 = 0 ∧ StrictMono N ∧
      ∀ (r₀ ε t : ℝ), 0 < r₀ → r₀ * ‖B‖ < 1 → 0 < ε →
        θ + ε < Real.pi / 2 → θ + ε < Real.pi / (2 * α) → 0 < t →
        ∀ f : H,
          HasSum (fun ν ↦ abelLidskiiBlock B ev N (fun z : ℂ ↦ z ^ (α : ℂ)) t ν f)
            (lidskiiContourIntegral B α t r₀ (θ + ε) f) ∧
          Summable (fun ν ↦ ‖abelLidskiiBlock B ev N (fun z : ℂ ↦ z ^ (α : ℂ)) t ν f‖) := by
  rfl

@[simp]
theorem satisfiesS1_iff {B : H →L[ℂ] H} {θ α : ℝ} {ev : ℕ → ℂ} {N : ℕ → ℕ} :
    SatisfiesS1 B θ α ev N ↔
      N 0 = 0 ∧ StrictMono N ∧
      ∀ (r₀ ε t : ℝ), 0 < r₀ → r₀ * ‖B‖ < 1 → 0 < ε →
        θ + ε < Real.pi / 2 → θ + ε < Real.pi / (2 * α) → 0 < t →
        ∀ f : H,
          HasSum (fun ν ↦ abelLidskiiBlock B ev N (fun z : ℂ ↦ z ^ (α : ℂ)) t ν f)
            (lidskiiContourIntegral B α t r₀ (θ + ε) f) ∧
          Summable (fun ν ↦ ‖abelLidskiiBlock B ev N (fun z : ℂ ↦ z ^ (α : ℂ)) t ν f‖) := by
  rfl

end AbelLidskiiDefs

end

end Papers.arxiv_2303_11627
