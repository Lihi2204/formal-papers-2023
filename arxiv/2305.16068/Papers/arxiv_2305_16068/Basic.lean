/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raymond Centner, Raymond Cheng, Christopher
   Felder, "Optimal Polynomial Approximants in $H^p$", arXiv:2305.16068,
   https://arxiv.org/abs/2305.16068. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.DiskSpace.RadialDensity
public import PaperLib.Analysis.NormedSpace.LpOrthogonality
public import PaperLib.Analysis.NormedSpace.LpQuadraticPythagorean
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Analysis.Calculus.Deriv.Polynomial

import PaperLib.Analysis.Normed.BestApproximation
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Convex.LinearIsometry
import Mathlib.RingTheory.Polynomial.Basic
import TauCeti.MeasureTheory.Function.Lp.StrictConvex
import TauCeti.MeasureTheory.Function.Lp.UniformConvex

/-!
# Foundations for Optimal Polynomial Approximants in $H^p(\mathbb{D})$

This module formalizes the foundational definitions and structural properties from Section 2
(`OPAs_ACT_I_FINAL.tex`, `\label{prelim}`) of Raymond Centner, Raymond Cheng, and Christopher
Felder, *Optimal Polynomial Approximants in $H^p$* (`arXiv:2305.16068`):

1. **Generalized conjugation power $\alpha^{\langle s \rangle}$**: `signedRpow`, together with its
   multiplicativity, modulus, pairing, integer-power, and Hölder-conjugate involution identities.
2. **Birkhoff--James orthogonality and Pythagorean parameters on `Complex.DiskHardySpace p`**:
   transfer of `NormedSpace.IsBirkhoffOrthogonal`, James's boundary integral criterion, right
   $\mathbb{C}$-linearity, and the unified lower and upper Pythagorean inequalities via the
   isometric boundary embedding `Complex.DiskHardySpace.boundaryLp p`.
3. **Polynomial multiplication and optimal polynomial approximants $q_{n,p}[f]$**:
   `polyToHardy`, `polyMulHardy`, existence and uniqueness (`exists_unique_opa`) of the $n$-th
   optimal polynomial approximant `opa p n f` in uniformly convex `Complex.DiskHardySpace p`
   ($1 < p < \infty$), Birkhoff--James optimality, and rescaling invariance.

## Main declarations

- `Papers.«arxiv-2305.16068».signedRpow`: generalized conjugation power
  $\alpha^{\langle s \rangle}$.
- `Papers.«arxiv-2305.16068».lowerPythagExp`, `Papers.«arxiv-2305.16068».lowerPythagConst`,
  `Papers.«arxiv-2305.16068».upperPythagExp`, `Papers.«arxiv-2305.16068».upperPythagConst`:
  unified lower and upper Pythagorean exponents and constants.
- `Papers.«arxiv-2305.16068».norm_add_rpow_ge_lowerPythag`,
  `Papers.«arxiv-2305.16068».norm_add_rpow_le_upperPythag`: unified lower and upper Pythagorean
  inequalities on `Complex.DiskHardySpace p`.
- `Papers.«arxiv-2305.16068».polyToHardy`, `Papers.«arxiv-2305.16068».polyMulHardy`,
  `Papers.«arxiv-2305.16068».exists_unique_opa`, `Papers.«arxiv-2305.16068».opa`:
  the $n$-th optimal polynomial approximant $q_{n,p}[f]$ in $H^p(\mathbb{D})$.

## Source correspondence

In `OPAs_ACT_I_FINAL.tex`:
- Section 2 (`\label{prelim}`):
  - `\label{praccritperp}`, `\label{BJp}`: `isBirkhoffOrthogonal_iff_integral_boundaryLp`,
    `signedRpow` and its five algebraic identities (`signedRpow_mul`, `norm_signedRpow`,
    `signedRpow_mul_self`, `signedRpow_pow`, `signedRpow_signedRpow_conj`).
  - `\label{pythagthm}`, `\label{upper1}`, `\label{lower1}`, `\label{lower2}`, `\label{upper2}`:
    `lowerPythagExp`, `lowerPythagConst`, `upperPythagExp`, `upperPythagConst`,
    `norm_add_rpow_ge_lowerPythag`, `norm_add_rpow_le_upperPythag`.
  - Definition `OPA` (`q_{n,p}[f]`): `polyToHardy`, `polyMulHardy`, `exists_unique_opa`, `opa`,
    `opa_isBirkhoffOrthogonal`.

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

open Complex Complex.DiskHardySpace Filter MeasureTheory Metric NormedSpace PolydiscHardyCore
  Polynomial Set Submodule Topology
open scoped BigOperators ComplexConjugate ENNReal NNReal Real

namespace Papers.arxiv_2305_16068

/-! ### Section 1: Generalized Conjugation Power $\alpha^{\langle s \rangle}$ -/

section SignedRpow

/-- Generalized conjugation power $\alpha^{\langle s \rangle} = |\alpha|^{s-1}\overline{\alpha}$
for $\alpha \in \mathbb{C}$ and $s > 0$ (evaluating to `0` at $\alpha = 0$). -/
def signedRpow (α : ℂ) (s : ℝ) : ℂ :=
  ((‖α‖ ^ (s - 1) : ℝ) : ℂ) * star α

/-- Definitional formula for `signedRpow`. -/
theorem signedRpow_def (α : ℂ) (s : ℝ) :
    signedRpow α s = ((‖α‖ ^ (s - 1) : ℝ) : ℂ) * star α := rfl

@[simp] theorem signedRpow_zero (s : ℝ) : signedRpow 0 s = 0 := by
  simp [signedRpow_def]

/-- Multiplicativity
$(\alpha\beta)^{\langle s \rangle} = \alpha^{\langle s \rangle}\beta^{\langle s \rangle}$. -/
theorem signedRpow_mul (α β : ℂ) (s : ℝ) :
    signedRpow (α * β) s = signedRpow α s * signedRpow β s := by
  rcases eq_or_ne α 0 with rfl | hα
  · simp
  · rcases eq_or_ne β 0 with rfl | hβ
    · simp
    · rw [signedRpow_def, signedRpow_def, signedRpow_def, norm_mul,
        Real.mul_rpow (norm_nonneg α) (norm_nonneg β), star_mul, mul_comm (star β),
        Complex.ofReal_mul]
      ring

/-- Modulus identity $|\alpha^{\langle s \rangle}| = |\alpha|^s$ for $s > 0$. -/
theorem norm_signedRpow (α : ℂ) {s : ℝ} (hs : 0 < s) :
    ‖signedRpow α s‖ = ‖α‖ ^ s := by
  rcases eq_or_ne α 0 with rfl | hα
  · simp [Real.zero_rpow hs.ne']
  · have hα_pos : 0 < ‖α‖ := norm_pos_iff.mpr hα
    rw [signedRpow_def, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg hα_pos.le _),
      norm_star, ← Real.rpow_add_one hα_pos.ne', sub_add_cancel]

/-- Pairing identity $\alpha^{\langle s \rangle}\alpha = |\alpha|^{s+1}$ for $s > 0$. -/
theorem signedRpow_mul_self (α : ℂ) {s : ℝ} (hs : 0 < s) :
    signedRpow α s * α = ((‖α‖ ^ (s + 1) : ℝ) : ℂ) := by
  rcases eq_or_ne α 0 with rfl | hα
  · simp [Real.zero_rpow (by linarith : s + 1 ≠ 0)]
  · have hα_pos : 0 < ‖α‖ := norm_pos_iff.mpr hα
    rw [signedRpow_def, mul_assoc, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow,
      ← Complex.ofReal_mul, ← Real.rpow_natCast ‖α‖ 2, ← Real.rpow_add hα_pos]
    congr 2; ring

/-- Natural-power compatibility
$(\alpha^{\langle s \rangle})^n = (\alpha^n)^{\langle s \rangle}$. -/
theorem signedRpow_pow (α : ℂ) (s : ℝ) (n : ℕ) :
    (signedRpow α s) ^ n = signedRpow (α ^ n) s := by
  induction n with
  | zero => simp [signedRpow_def]
  | succ n ih =>
    rw [pow_succ, pow_succ, ih, signedRpow_mul]

/-- Hölder-conjugate involution $(\alpha^{\langle p - 1 \rangle})^{\langle p' - 1 \rangle} = \alpha$
when $p$ and $p'$ are Hölder conjugates ($1 < p < \infty$). -/
theorem signedRpow_signedRpow_conj (α : ℂ) {p p' : ℝ} (hp : p.HolderConjugate p') :
    signedRpow (signedRpow α (p - 1)) (p' - 1) = α := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp.lt
  have hp'1 : 0 < p' - 1 := sub_pos.mpr hp.symm.lt
  rcases eq_or_ne α 0 with rfl | hα
  · simp
  · have hα_pos : 0 < ‖α‖ := norm_pos_iff.mpr hα
    rw [signedRpow_def, signedRpow_def, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg hα_pos.le _),
      norm_star, ← Real.rpow_add_one hα_pos.ne', sub_add_cancel,
      ← Real.rpow_mul hα_pos.le, star_mul, star_star, Complex.star_def, Complex.conj_ofReal,
      mul_left_comm _ α _, ← Complex.ofReal_mul, ← Real.rpow_add hα_pos]
    have hexp : (p - 1) * (p' - 1 - 1) + (p - 1 - 1) = 0 := by
      have hinv := hp.inv_add_inv_eq_one
      field_simp [hp.pos.ne', hp.symm.pos.ne'] at hinv
      linarith
    rw [hexp, Real.rpow_zero, Complex.ofReal_one, mul_one]

end SignedRpow

/-! ### Section 2: Unified Pythagorean Parameters and $H^p(\mathbb{D})$ Orthogonality -/

section PythagoreanParameters

/-- Lower Pythagorean exponent $r$: `2` when $1 < p \le 2$ and `p` when $2 \le p < \infty$. -/
def lowerPythagExp (p : ℝ) : ℝ :=
  if p ≤ 2 then 2 else p

/-- Lower Pythagorean constant $K_1$: $p - 1$ when $1 < p \le 2$ and $(2^{p-1} - 1)^{-1}$
when $2 \le p < \infty$. -/
def lowerPythagConst (p : ℝ) : ℝ :=
  if p ≤ 2 then p - 1 else ((2 : ℝ) ^ (p - 1) - 1)⁻¹

/-- Upper Pythagorean exponent $s$: `p` when $1 < p \le 2$ and `2` when $2 \le p < \infty$. -/
def upperPythagExp (p : ℝ) : ℝ :=
  if p ≤ 2 then p else 2

/-- Upper Pythagorean constant $K_2$: $(2^{p-1} - 1)^{-1}$ when $1 < p \le 2$ and $p - 1$
when $2 \le p < \infty$. -/
def upperPythagConst (p : ℝ) : ℝ :=
  if p ≤ 2 then ((2 : ℝ) ^ (p - 1) - 1)⁻¹ else p - 1

theorem lowerPythagExp_of_le_two {p : ℝ} (hp : p ≤ 2) : lowerPythagExp p = 2 := by
  simp [lowerPythagExp, hp]
theorem lowerPythagExp_of_gt_two {p : ℝ} (hp : 2 < p) : lowerPythagExp p = p := by
  simp [lowerPythagExp, not_le.mpr hp]

theorem lowerPythagConst_of_le_two {p : ℝ} (hp : p ≤ 2) : lowerPythagConst p = p - 1 := by
  simp [lowerPythagConst, hp]
theorem lowerPythagConst_of_gt_two {p : ℝ} (hp : 2 < p) :
    lowerPythagConst p = ((2 : ℝ) ^ (p - 1) - 1)⁻¹ := by
  simp [lowerPythagConst, not_le.mpr hp]

theorem upperPythagExp_of_le_two {p : ℝ} (hp : p ≤ 2) : upperPythagExp p = p := by
  simp [upperPythagExp, hp]
theorem upperPythagExp_of_gt_two {p : ℝ} (hp : 2 < p) : upperPythagExp p = 2 := by
  simp [upperPythagExp, not_le.mpr hp]

theorem upperPythagConst_of_le_two {p : ℝ} (hp : p ≤ 2) :
    upperPythagConst p = ((2 : ℝ) ^ (p - 1) - 1)⁻¹ := by
  simp [upperPythagConst, hp]
theorem upperPythagConst_of_gt_two {p : ℝ} (hp : 2 < p) : upperPythagConst p = p - 1 := by
  simp [upperPythagConst, not_le.mpr hp]

theorem lowerPythagExp_gt_one (p : ℝ) : 1 < lowerPythagExp p := by
  dsimp [lowerPythagExp]; split_ifs <;> linarith

theorem lowerPythagExp_pos (p : ℝ) : 0 < lowerPythagExp p :=
  zero_lt_one.trans (lowerPythagExp_gt_one p)

theorem upperPythagExp_gt_one {p : ℝ} (hp : 1 < p) : 1 < upperPythagExp p := by
  dsimp [upperPythagExp]; split_ifs <;> linarith

theorem upperPythagExp_pos {p : ℝ} (hp : 1 < p) : 0 < upperPythagExp p :=
  zero_lt_one.trans (upperPythagExp_gt_one hp)

private lemma two_rpow_sub_one_pos {p : ℝ} (hp : 1 < p) : 0 < (2 : ℝ) ^ (p - 1) - 1 := by
  have h1 : (1 : ℝ) < (2 : ℝ) ^ (p - 1) := by
    simpa using Real.rpow_lt_rpow_of_exponent_lt one_lt_two (sub_pos.mpr hp)
  linarith

theorem lowerPythagConst_pos {p : ℝ} (hp : 1 < p) : 0 < lowerPythagConst p := by
  dsimp [lowerPythagConst]
  split_ifs
  · exact sub_pos.mpr hp
  · exact inv_pos.mpr (two_rpow_sub_one_pos hp)

theorem upperPythagConst_pos {p : ℝ} (hp : 1 < p) : 0 < upperPythagConst p := by
  dsimp [upperPythagConst]
  split_ifs
  · exact inv_pos.mpr (two_rpow_sub_one_pos hp)
  · exact sub_pos.mpr hp

end PythagoreanParameters

section HardyOrthogonality

variable {p : ℝ} [Fact (1 ≤ p)]

/-- Birkhoff--James orthogonality in `DiskHardySpace p` is equivalent to Birkhoff--James
orthogonality of boundary values in `Lp ℂ (ENNReal.ofReal p) unitCircleMeasure`. -/
theorem isBirkhoffOrthogonal_boundaryLp_iff (f g : DiskHardySpace p) :
    IsBirkhoffOrthogonal ℂ f g ↔
      IsBirkhoffOrthogonal ℂ (boundaryLp p f) (boundaryLp p g) := by
  rw [isBirkhoffOrthogonal_def, isBirkhoffOrthogonal_def]
  constructor
  · intro h c
    have hc := h c
    rwa [← (boundaryLp p).norm_map f, ← (boundaryLp p).norm_map (f + c • g),
      map_add, map_smul] at hc
  · intro h c
    have hc := h c
    rwa [← (boundaryLp p).norm_map f, ← (boundaryLp p).norm_map (f + c • g),
      map_add, map_smul]

/-- **James's criterion on $H^p(\mathbb{D})$ (`1 < p < ∞`)**: `f` is Birkhoff--James orthogonal
to `g` in `DiskHardySpace p` if and only if the boundary integral of
`signedRpow (boundaryLp p f θ) (p - 1) * boundaryLp p g θ` vanishes. -/
theorem isBirkhoffOrthogonal_iff_integral_boundaryLp (hp : 1 < p) (f g : DiskHardySpace p) :
    IsBirkhoffOrthogonal ℂ f g ↔
      ∫ θ, signedRpow ((boundaryLp p f : AddCircle (1 : ℝ) → ℂ) θ) (p - 1) *
        (boundaryLp p g : AddCircle (1 : ℝ) → ℂ) θ ∂unitCircleMeasure = 0 := by
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hp1 : (1 : ℝ≥0∞) < ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg zero_le_one).mpr hp
  rw [isBirkhoffOrthogonal_boundaryLp_iff,
    MeasureTheory.Lp.isBirkhoffOrthogonal_iff_integral_eq_zero hp1 ENNReal.ofReal_ne_top]
  simp only [ENNReal.toReal_ofReal hp_pos.le, signedRpow, sub_sub]
  norm_num

/-- Right-additivity of Birkhoff--James orthogonality in `DiskHardySpace p` (`1 < p`). -/
theorem isBirkhoffOrthogonal_add_right (hp : 1 < p) {f g₁ g₂ : DiskHardySpace p}
    (h₁ : IsBirkhoffOrthogonal ℂ f g₁) (h₂ : IsBirkhoffOrthogonal ℂ f g₂) :
    IsBirkhoffOrthogonal ℂ f (g₁ + g₂) := by
  have hp1 : (1 : ℝ≥0∞) < ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg zero_le_one).mpr hp
  rw [isBirkhoffOrthogonal_boundaryLp_iff, map_add]
  exact MeasureTheory.Lp.isBirkhoffOrthogonal_add_right hp1 ENNReal.ofReal_ne_top
    ((isBirkhoffOrthogonal_boundaryLp_iff f g₁).mp h₁)
    ((isBirkhoffOrthogonal_boundaryLp_iff f g₂).mp h₂)

/-- Right scalar homogeneity of Birkhoff--James orthogonality in `DiskHardySpace p`. -/
theorem isBirkhoffOrthogonal_smul_right {f g : DiskHardySpace p} (c : ℂ)
    (h : IsBirkhoffOrthogonal ℂ f g) : IsBirkhoffOrthogonal ℂ f (c • g) :=
  h.smul_right c

/-- **Unified lower Pythagorean inequality on $H^p(\mathbb{D})$**: for $1 < p < \infty$ and
`IsBirkhoffOrthogonal ℂ f g`, $\|f + g\|_p^r \ge \|f\|_p^r + K_1 \|g\|_p^r$. -/
theorem norm_add_rpow_ge_lowerPythag (hp : 1 < p) {f g : DiskHardySpace p}
    (h : IsBirkhoffOrthogonal ℂ f g) :
    ‖f‖ ^ lowerPythagExp p + lowerPythagConst p * ‖g‖ ^ lowerPythagExp p ≤
      ‖f + g‖ ^ lowerPythagExp p := by
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hp1 : (1 : ℝ≥0∞) < ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg zero_le_one).mpr hp
  have hb := (isBirkhoffOrthogonal_boundaryLp_iff f g).mp h
  rw [← (boundaryLp p).norm_map f, ← (boundaryLp p).norm_map g,
    ← (boundaryLp p).norm_map (f + g), map_add]
  rcases le_or_gt p 2 with hle | hgt
  · rw [lowerPythagExp_of_le_two hle, lowerPythagConst_of_le_two hle]
    have hp2 : ENNReal.ofReal p ≤ 2 := by
      rw [← ENNReal.ofReal_ofNat]
      exact ENNReal.ofReal_le_ofReal hle
    simpa [ENNReal.toReal_ofReal hp_pos.le] using
      MeasureTheory.Lp.norm_add_sq_ge_of_isBirkhoffOrthogonal hp1 hp2 hb
  · rw [lowerPythagExp_of_gt_two hgt, lowerPythagConst_of_gt_two hgt]
    have hp2 : (2 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
      rw [← ENNReal.ofReal_ofNat]
      exact ENNReal.ofReal_le_ofReal hgt.le
    simpa [ENNReal.toReal_ofReal hp_pos.le] using
      MeasureTheory.Lp.norm_add_rpow_ge_of_isBirkhoffOrthogonal hp2 ENNReal.ofReal_ne_top hb

/-- **Unified upper Pythagorean inequality on $H^p(\mathbb{D})$**: for $1 < p < \infty$ and
`IsBirkhoffOrthogonal ℂ f g`, $\|f + g\|_p^s \le \|f\|_p^s + K_2 \|g\|_p^s$. -/
theorem norm_add_rpow_le_upperPythag (hp : 1 < p) {f g : DiskHardySpace p}
    (h : IsBirkhoffOrthogonal ℂ f g) :
    ‖f + g‖ ^ upperPythagExp p ≤
      ‖f‖ ^ upperPythagExp p + upperPythagConst p * ‖g‖ ^ upperPythagExp p := by
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hp1 : (1 : ℝ≥0∞) < ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg zero_le_one).mpr hp
  have hb := (isBirkhoffOrthogonal_boundaryLp_iff f g).mp h
  rw [← (boundaryLp p).norm_map f, ← (boundaryLp p).norm_map g,
    ← (boundaryLp p).norm_map (f + g), map_add]
  rcases le_or_gt p 2 with hle | hgt
  · rw [upperPythagExp_of_le_two hle, upperPythagConst_of_le_two hle]
    have hp2 : ENNReal.ofReal p ≤ 2 := by
      rw [← ENNReal.ofReal_ofNat]
      exact ENNReal.ofReal_le_ofReal hle
    simpa [ENNReal.toReal_ofReal hp_pos.le] using
      MeasureTheory.Lp.norm_add_rpow_le_of_isBirkhoffOrthogonal hp1 hp2 hb
  · rw [upperPythagExp_of_gt_two hgt, upperPythagConst_of_gt_two hgt]
    have hp2 : (2 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
      rw [← ENNReal.ofReal_ofNat]
      exact ENNReal.ofReal_le_ofReal hgt.le
    simpa [ENNReal.toReal_ofReal hp_pos.le] using
      MeasureTheory.Lp.norm_add_sq_le_of_isBirkhoffOrthogonal hp2 ENNReal.ofReal_ne_top hb

end HardyOrthogonality

/-! ### Section 3: Polynomials and Optimal Polynomial Approximants -/

section PolynomialAndOPA

/-- Embed a complex polynomial `P : ℂ[X]` into `DiskHardySpace p`. -/
noncomputable def polyToHardy (p : ℝ) [Fact (1 ≤ p)] (P : ℂ[X]) : DiskHardySpace p :=
  P.sum fun n c ↦ c • monomial p n

section PolyToHardyLemmas

variable {p : ℝ} [Fact (1 ≤ p)]

/-- Definitional characterization of `polyToHardy`. -/
theorem polyToHardy_def (P : ℂ[X]) :
    polyToHardy p P = P.sum fun n c ↦ c • monomial p n := rfl

@[simp]
theorem polyToHardy_apply_of_mem (P : ℂ[X]) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    polyToHardy p P z = P.eval z := by
  have hmap : evalCLM p z hz (polyToHardy p P) =
      ∑ n ∈ P.support, evalCLM p z hz (P.coeff n • monomial p n) := by
    rw [polyToHardy_def, Polynomial.sum_def]
    exact map_sum (evalCLM p z hz) _ P.support
  rw [evalCLM_apply] at hmap
  rw [hmap, Polynomial.eval_eq_sum, Polynomial.sum_def]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [map_smul, evalCLM_apply, monomial_apply_of_mem n hz, smul_eq_mul]

@[simp]
theorem taylorCoeffCLM_polyToHardy (n : ℕ) (P : ℂ[X]) :
    taylorCoeffCLM p n (polyToHardy p P) = P.coeff n := by
  rw [polyToHardy_def, Polynomial.sum_def, map_sum]
  simp only [map_smul, taylorCoeffCLM_monomial, smul_eq_mul, mul_ite, mul_one, mul_zero]
  simp_rw [eq_comm (a := n), Finset.sum_ite_eq', Polynomial.mem_support_iff, ne_eq, ite_not]
  split_ifs with h0
  · exact h0.symm
  · rfl

@[simp]
theorem polyToHardy_zero : polyToHardy p 0 = 0 := by
  ext z hz; simp [hz]

@[simp]
theorem polyToHardy_one : polyToHardy p 1 = monomial p 0 := by
  ext z hz; simp [hz]

@[simp]
theorem polyToHardy_C (c : ℂ) : polyToHardy p (C c) = c • monomial p 0 := by
  ext z hz; simp [hz]

@[simp]
theorem polyToHardy_X : polyToHardy p X = monomial p 1 := by
  ext z hz; simp [hz]

theorem polyToHardy_add (P Q : ℂ[X]) :
    polyToHardy p (P + Q) = polyToHardy p P + polyToHardy p Q := by
  ext z hz; simp [hz]

theorem polyToHardy_smul (c : ℂ) (P : ℂ[X]) :
    polyToHardy p (c • P) = c • polyToHardy p P := by
  ext z hz; simp [hz, smul_eq_mul]

end PolyToHardyLemmas

private lemma mul_circleChar_mem_ball {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (θ : AddCircle (1 : ℝ)) : (r : ℂ) * circleChar θ ∈ Metric.ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0,
    norm_circleChar, mul_one]
  exact hr1

/-- Multiply `f : DiskHardySpace p` by a polynomial `P : ℂ[X]` inside `DiskHardySpace p`. -/
noncomputable def polyMulHardy (p : ℝ) [Fact (1 ≤ p)] (f : DiskHardySpace p) (P : ℂ[X]) :
    DiskHardySpace p :=
  let hP_cont : ContinuousOn (fun z : ℂ ↦ P.eval z) (Metric.closedBall (0 : ℂ) 1) :=
    P.continuous.continuousOn
  have hbd : SatisfiesHardyBound p (fun z ↦ P.eval z * f z) := by
    obtain ⟨MP, hMP⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hP_cont
    have hMP_nn : 0 ≤ MP := (norm_nonneg _).trans (hMP 0 (mem_closedBall_self zero_le_one))
    refine ⟨MP ^ p * ‖f‖ ^ p, fun r hr ↦ ?_⟩
    have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one Fact.out
    have hcont : Continuous (fun θ : AddCircle (1 : ℝ) ↦
        ‖P.eval ((r : ℂ) * circleChar θ) * f ((r : ℂ) * circleChar θ)‖ ^ p) := by
      have hsub : Continuous (fun θ : AddCircle (1 : ℝ) ↦ (r : ℂ) * circleChar θ) :=
        continuous_const.mul continuous_circleChar
      have hP_c : Continuous (fun θ : AddCircle (1 : ℝ) ↦ P.eval ((r : ℂ) * circleChar θ)) :=
        P.continuous.comp hsub
      have hf_c : Continuous (fun θ : AddCircle (1 : ℝ) ↦ f ((r : ℂ) * circleChar θ)) :=
        f.continuousOn.comp_continuous hsub (mul_circleChar_mem_ball hr.1 hr.2)
      exact (hP_c.mul hf_c).norm.rpow_const fun _ ↦ Or.inr hp0.le
    have hf_c : Continuous (fun θ : AddCircle (1 : ℝ) ↦ ‖f ((r : ℂ) * circleChar θ)‖ ^ p) :=
      ((f.continuousOn.comp_continuous (continuous_const.mul continuous_circleChar)
        (mul_circleChar_mem_ball hr.1 hr.2)).norm).rpow_const fun _ ↦ Or.inr hp0.le
    calc radialMean p (fun z ↦ P.eval z * f z) r
        ≤ ∫ θ, MP ^ p * ‖f ((r : ℂ) * circleChar θ)‖ ^ p ∂unitCircleMeasure := by
          refine integral_mono
            (hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
            ((hf_c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).const_mul
              _)
            fun θ ↦ ?_
          rw [norm_mul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
          refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (norm_nonneg _) _)
          exact Real.rpow_le_rpow (norm_nonneg _)
            (hMP _ (ball_subset_closedBall (mul_circleChar_mem_ball hr.1 hr.2 θ))) hp0.le
      _ = MP ^ p * radialMean p f r := by rw [integral_const_mul, radialMean_def]
      _ ≤ MP ^ p * ‖f‖ ^ p :=
          mul_le_mul_of_nonneg_left (radialMean_le_norm_rpow f hr) (Real.rpow_nonneg hMP_nn _)
  mkOfDifferentiableOn (fun z ↦ P.eval z * f z)
    (P.differentiable.differentiableOn.mul f.differentiableOn) hbd

section PolyMulHardyLemmas

variable {p : ℝ} [Fact (1 ≤ p)]

@[simp]
theorem polyMulHardy_apply_of_mem (f : DiskHardySpace p) (P : ℂ[X]) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    polyMulHardy p f P z = P.eval z * f z :=
  mkOfDifferentiableOn_apply_of_mem _ _ hz

@[simp]
theorem polyMulHardy_zero_right (f : DiskHardySpace p) : polyMulHardy p f 0 = 0 := by
  ext z hz; simp [hz]

@[simp]
theorem polyMulHardy_one_right (f : DiskHardySpace p) : polyMulHardy p f 1 = f := by
  ext z hz; simp [hz]

@[simp]
theorem polyMulHardy_zero_left (P : ℂ[X]) : polyMulHardy p (0 : DiskHardySpace p) P = 0 := by
  ext z hz; simp [hz]

@[simp]
theorem polyMulHardy_one_left (P : ℂ[X]) : polyMulHardy p (monomial p 0) P = polyToHardy p P := by
  ext z hz; simp [hz]

theorem polyMulHardy_add_right (f : DiskHardySpace p) (P Q : ℂ[X]) :
    polyMulHardy p f (P + Q) = polyMulHardy p f P + polyMulHardy p f Q := by
  ext z hz; simp [hz, add_mul]

theorem polyMulHardy_sub_right (f : DiskHardySpace p) (P Q : ℂ[X]) :
    polyMulHardy p f (P - Q) = polyMulHardy p f P - polyMulHardy p f Q := by
  ext z hz; simp [hz, sub_mul]

theorem polyMulHardy_smul_right (f : DiskHardySpace p) (c : ℂ) (P : ℂ[X]) :
    polyMulHardy p f (c • P) = c • polyMulHardy p f P := by
  ext z hz; simp [hz, smul_eq_mul, mul_assoc]

theorem polyMulHardy_mul_right (f : DiskHardySpace p) (P Q : ℂ[X]) :
    polyMulHardy p f (P * Q) = polyMulHardy p (polyMulHardy p f Q) P := by
  ext z hz; simp [hz, mul_assoc]

theorem polyMulHardy_add_left (f g : DiskHardySpace p) (P : ℂ[X]) :
    polyMulHardy p (f + g) P = polyMulHardy p f P + polyMulHardy p g P := by
  ext z hz; simp [hz, mul_add]

theorem polyMulHardy_smul_left (c : ℂ) (f : DiskHardySpace p) (P : ℂ[X]) :
    polyMulHardy p (c • f) P = c • polyMulHardy p f P := by
  ext z hz; simp [hz]; ring

theorem polyMulHardy_eq_zero_iff {f : DiskHardySpace p} {P : ℂ[X]} :
    polyMulHardy p f P = 0 ↔ P = 0 ∨ f = 0 := by
  constructor
  · intro h
    by_contra hne
    rw [not_or] at hne
    rcases hne with ⟨hP, hf⟩
    obtain ⟨z₀, hz₀, hfz₀⟩ : ∃ z₀ ∈ Metric.ball (0 : ℂ) 1, f z₀ ≠ 0 := by
      by_contra! hall
      exact hf (ext fun z hz ↦ by rw [hall z hz, DiskHardySpace.zero_apply])
    have hloc : ∀ᶠ z in 𝓝 z₀, z ∈ Metric.ball (0 : ℂ) 1 ∧ f z ≠ 0 :=
      Filter.Eventually.and (isOpen_ball.mem_nhds hz₀)
        ((f.analyticAt hz₀).continuousAt.eventually_ne hfz₀)
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hloc
    let seq : ℕ → ℂ := fun n ↦ z₀ + ((δ / (2 * ((n : ℝ) + 1)) : ℝ) : ℂ)
    have hseq_inj : Function.Injective seq := fun m n hmn ↦ by
      have h1 : ((δ / (2 * ((m : ℝ) + 1)) : ℝ) : ℂ) = ((δ / (2 * ((n : ℝ) + 1)) : ℝ) : ℂ) :=
        add_left_cancel hmn
      have h2 : δ / (2 * ((m : ℝ) + 1)) = δ / (2 * ((n : ℝ) + 1)) := Complex.ofReal_injective h1
      have hne1 : 2 * ((m : ℝ) + 1) ≠ 0 := by positivity
      have hne2 : 2 * ((n : ℝ) + 1) ≠ 0 := by positivity
      field_simp [hne1, hne2] at h2
      exact Nat.cast_injective (add_right_cancel h2.symm)
    have hseq_root : ∀ n : ℕ, seq n ∈ P.roots.toFinset := fun n ↦ by
      have hdist : dist (seq n) z₀ < δ := by
        rw [dist_eq_norm, add_sub_cancel_left, Complex.norm_real,
          Real.norm_of_nonneg (by positivity)]
        exact div_lt_self hδ (by linarith [Nat.cast_nonneg (α := ℝ) n])
      obtain ⟨hz_ball, hfz_ne⟩ := hball hdist
      have h0 : polyMulHardy p f P (seq n) = 0 := by rw [h, DiskHardySpace.zero_apply]
      rw [polyMulHardy_apply_of_mem f P hz_ball] at h0
      exact Multiset.mem_toFinset.mpr
        ((Polynomial.mem_roots hP).mpr (mul_eq_zero.mp h0 |>.resolve_right hfz_ne))
    exact (Set.infinite_range_of_injective hseq_inj).not_finite
      (P.roots.toFinset.finite_toSet.subset fun z ⟨n, hn⟩ ↦ hn ▸ hseq_root n)
  · rintro (rfl | rfl) <;> simp

end PolyMulHardyLemmas

/-- `polyMulHardy p f` as a `ℂ`-linear map `ℂ[X] →ₗ[ℂ] DiskHardySpace p`. -/
noncomputable def polyMulHardyLM (p : ℝ) [Fact (1 ≤ p)] (f : DiskHardySpace p) :
    ℂ[X] →ₗ[ℂ] DiskHardySpace p where
  toFun := polyMulHardy p f
  map_add' := polyMulHardy_add_right f
  map_smul' := polyMulHardy_smul_right f

@[simp]
theorem polyMulHardyLM_apply {p : ℝ} [Fact (1 ≤ p)] (f : DiskHardySpace p) (P : ℂ[X]) :
    polyMulHardyLM p f P = polyMulHardy p f P := rfl

/-- The subspace `{P * f | deg P ≤ n}` of `DiskHardySpace p`. -/
noncomputable def polyMulSubmodule (p : ℝ) [Fact (1 ≤ p)] (n : ℕ) (f : DiskHardySpace p) :
    Submodule ℂ (DiskHardySpace p) :=
  (Polynomial.degreeLT ℂ (n + 1)).map (polyMulHardyLM p f)

section OPALemmas

variable {p : ℝ} [Fact (1 ≤ p)]

theorem mem_polyMulSubmodule_iff {n : ℕ} {f g : DiskHardySpace p} :
    g ∈ polyMulSubmodule p n f ↔ ∃ P : ℂ[X], P.natDegree ≤ n ∧ polyMulHardy p f P = g := by
  simp only [polyMulSubmodule, Submodule.mem_map, Polynomial.mem_degreeLT, polyMulHardyLM_apply]
  constructor
  · rintro ⟨P, hP, rfl⟩
    refine ⟨P, ?_, rfl⟩
    by_cases hP0 : P = 0
    · simp [hP0]
    · exact Nat.le_of_lt_succ ((Polynomial.natDegree_lt_iff_degree_lt hP0).mpr hP)
  · rintro ⟨P, hP, rfl⟩
    refine ⟨P, ?_, rfl⟩
    by_cases hP0 : P = 0
    · simp [hP0]
    · exact (Polynomial.natDegree_lt_iff_degree_lt hP0).mp (Nat.lt_succ_of_le hP)

instance instFiniteDimensionalPolyMulSubmodule (n : ℕ) (f : DiskHardySpace p) :
    FiniteDimensional ℂ (polyMulSubmodule p n f) := by
  have : FiniteDimensional ℂ (Polynomial.degreeLT ℂ (n + 1)) :=
    (Polynomial.degreeLTEquiv ℂ (n + 1)).symm.finiteDimensional
  exact Module.Finite.map _ (polyMulHardyLM p f)

private lemma strictConvexSpace_diskHardySpace (hp : 1 < p) :
    StrictConvexSpace ℝ (DiskHardySpace p) := by
  have hp1 : (1 : ℝ≥0∞) < ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg zero_le_one).mpr hp
  have instLp : StrictConvexSpace ℝ (Lp ℂ (ENNReal.ofReal p) unitCircleMeasure) :=
    MeasureTheory.Lp.strictConvexSpace hp1 ENNReal.ofReal_ne_top
  let fℝ : DiskHardySpace p →ₗᵢ[ℝ] Lp ℂ (ENNReal.ofReal p) unitCircleMeasure :=
    { toLinearMap := (boundaryLp p).toLinearMap.restrictScalars ℝ
      norm_map' := (boundaryLp p).norm_map }
  exact fℝ.strictConvexSpace

/-- Existence and uniqueness of the $n$-th optimal polynomial approximant $q_{n,p}[f]$
for `f ≠ 0`. -/
theorem exists_unique_opa (hp : 1 < p) (n : ℕ) {f : DiskHardySpace p} (hf : f ≠ 0) :
    ∃! Q : ℂ[X], Q.natDegree ≤ n ∧
      ∀ R : ℂ[X], R.natDegree ≤ n →
        ‖monomial p 0 - polyMulHardy p f Q‖ ≤ ‖monomial p 0 - polyMulHardy p f R‖ := by
  have instSC : StrictConvexSpace ℝ (DiskHardySpace p) := strictConvexSpace_diskHardySpace hp
  let M : Submodule ℂ (DiskHardySpace p) := polyMulSubmodule p n f
  have hprox : IsProximinal (M : Set (DiskHardySpace p)) := M.isProximinal_of_finiteDimensional
  have hcheb : IsChebyshev (M : Set (DiskHardySpace p)) :=
    (M.isChebyshev_iff_isProximinal).mpr hprox
  let g := chebyshevProj hcheb (monomial p 0)
  have hg_mem : g ∈ M := chebyshevProj_mem hcheb (monomial p 0)
  obtain ⟨Q, hQdeg, hQg⟩ := mem_polyMulSubmodule_iff.mp hg_mem
  refine ⟨Q, ⟨hQdeg, fun R hR ↦ ?_⟩, fun R ⟨hRdeg, hRmin⟩ ↦ ?_⟩
  · rw [hQg]
    exact norm_sub_chebyshevProj_le hcheb (monomial p 0)
      (mem_polyMulSubmodule_iff.mpr ⟨R, hR, rfl⟩)
  · have hR_eq : polyMulHardy p f R = g :=
      (eq_chebyshevProj_iff_forall_norm_sub_le hcheb).mpr
        ⟨mem_polyMulSubmodule_iff.mpr ⟨R, hRdeg, rfl⟩, fun z hz ↦ by
          obtain ⟨S, hS, rfl⟩ := mem_polyMulSubmodule_iff.mp hz
          exact hRmin S hS⟩
    have hsub : polyMulHardy p f (R - Q) = 0 := by
      rw [polyMulHardy_sub_right, hR_eq, hQg, sub_self]
    rcases polyMulHardy_eq_zero_iff.mp hsub with hRQ | hf0
    · exact sub_eq_zero.mp hRQ
    · exact absurd hf0 hf

end OPALemmas

/-- The $n$-th optimal polynomial approximant $q_{n,p}[f]$ to `1/f` in `DiskHardySpace p`
(normalized to `0` when `f = 0`). -/
noncomputable def opa (p : ℝ) [Fact (1 ≤ p)] (n : ℕ) (f : DiskHardySpace p) : ℂ[X] :=
  @dite _ (1 < p ∧ f ≠ 0) (Classical.propDecidable _)
    (fun h ↦ (exists_unique_opa h.1 n h.2).choose) (fun _ ↦ 0)

section OPAThmLemmas

variable {p : ℝ} [Fact (1 ≤ p)]

@[simp]
theorem opa_zero (n : ℕ) : opa p n 0 = 0 := by
  simp [opa]

theorem opa_natDegree_le (hp : 1 < p) (n : ℕ) (f : DiskHardySpace p) :
    (opa p n f).natDegree ≤ n := by
  by_cases hf : f = 0
  · subst hf; simp
  · unfold opa
    rw [dite_eq_left (And.intro hp hf)]
    exact (exists_unique_opa hp n hf).choose_spec.1.1

theorem norm_one_sub_opa_le (hp : 1 < p) (n : ℕ) (f : DiskHardySpace p)
    {R : ℂ[X]} (hR : R.natDegree ≤ n) :
    ‖monomial p 0 - polyMulHardy p f (opa p n f)‖ ≤ ‖monomial p 0 - polyMulHardy p f R‖ := by
  by_cases hf : f = 0
  · subst hf; simp
  · unfold opa
    rw [dite_eq_left (And.intro hp hf)]
    exact (exists_unique_opa hp n hf).choose_spec.1.2 R hR

theorem eq_opa_iff (hp : 1 < p) (n : ℕ) {f : DiskHardySpace p} (hf : f ≠ 0) {Q : ℂ[X]} :
    Q = opa p n f ↔ Q.natDegree ≤ n ∧
      ∀ R : ℂ[X], R.natDegree ≤ n →
        ‖monomial p 0 - polyMulHardy p f Q‖ ≤ ‖monomial p 0 - polyMulHardy p f R‖ := by
  unfold opa
  rw [dite_eq_left (And.intro hp hf)]
  constructor
  · rintro rfl; exact (exists_unique_opa hp n hf).choose_spec.1
  · intro hQ; exact (exists_unique_opa hp n hf).choose_spec.2 Q hQ

/-- Birkhoff--James optimality of $q_{n,p}[f]$: `(Q * f - 1) ⊥_p (R * f)` for `deg R ≤ n`. -/
theorem opa_sub_one_isBirkhoffOrthogonal (hp : 1 < p) (n : ℕ) (f : DiskHardySpace p)
    {R : ℂ[X]} (hR : R.natDegree ≤ n) :
    IsBirkhoffOrthogonal ℂ (polyMulHardy p f (opa p n f) - monomial p 0)
      (polyMulHardy p f R) := by
  rw [isBirkhoffOrthogonal_def]
  intro c
  have hsum_deg : (opa p n f + c • R).natDegree ≤ n :=
    (natDegree_add_le (opa p n f) (c • R)).trans
      (max_le (opa_natDegree_le hp n f) ((natDegree_smul_le c R).trans hR))
  have hmin := norm_one_sub_opa_le hp n f hsum_deg
  rw [polyMulHardy_add_right, polyMulHardy_smul_right] at hmin
  calc ‖polyMulHardy p f (opa p n f) - monomial p 0‖
      = ‖monomial p 0 - polyMulHardy p f (opa p n f)‖ := norm_sub_rev _ _
    _ ≤ ‖monomial p 0 - (polyMulHardy p f (opa p n f) + c • polyMulHardy p f R)‖ := hmin
    _ = ‖polyMulHardy p f (opa p n f) - monomial p 0 + c • polyMulHardy p f R‖ := by
        rw [norm_sub_rev]; congr 1; abel

/-- Equivalent Birkhoff--James optimality of $q_{n,p}[f]$: `(1 - Q * f) ⊥_p (R * f)`. -/
theorem one_sub_opa_isBirkhoffOrthogonal (hp : 1 < p) (n : ℕ) (f : DiskHardySpace p)
    {R : ℂ[X]} (hR : R.natDegree ≤ n) :
    IsBirkhoffOrthogonal ℂ (monomial p 0 - polyMulHardy p f (opa p n f))
      (polyMulHardy p f R) := by
  rw [isBirkhoffOrthogonal_def]
  intro c
  have h := (isBirkhoffOrthogonal_def (𝕜 := ℂ) (x := _) (y := _)).mp
    (opa_sub_one_isBirkhoffOrthogonal hp n f hR) (-c)
  calc ‖monomial p 0 - polyMulHardy p f (opa p n f)‖
      = ‖polyMulHardy p f (opa p n f) - monomial p 0‖ := norm_sub_rev _ _
    _ ≤ ‖polyMulHardy p f (opa p n f) - monomial p 0 + (-c) • polyMulHardy p f R‖ := h
    _ = ‖monomial p 0 - polyMulHardy p f (opa p n f) + c • polyMulHardy p f R‖ := by
        rw [← norm_neg
          (polyMulHardy p f (opa p n f) - monomial p 0 + (-c) • polyMulHardy p f R)]
        congr 1; simp only [neg_smul]; abel_nf

/-- Rescaling invariance: $q_{n,p}[c f] = c^{-1} q_{n,p}[f]$ for `c ≠ 0`. -/
theorem opa_smul (hp : 1 < p) (n : ℕ) {c : ℂ} (hc : c ≠ 0) (f : DiskHardySpace p) :
    opa p n (c • f) = c⁻¹ • opa p n f := by
  by_cases hf : f = 0
  · subst hf; simp [opa]
  · have hcf : c • f ≠ 0 := smul_ne_zero hc hf
    symm
    rw [eq_opa_iff hp n hcf]
    refine ⟨(natDegree_smul_le c⁻¹ _).trans (opa_natDegree_le hp n f), fun R hR ↦ ?_⟩
    rw [polyMulHardy_smul_right, polyMulHardy_smul_left, smul_smul, inv_mul_cancel₀ hc, one_smul]
    have hmin := norm_one_sub_opa_le hp n f (R := c • R)
      ((natDegree_smul_le c R).trans hR)
    rwa [polyMulHardy_smul_right, ← polyMulHardy_smul_left] at hmin

end OPAThmLemmas

end PolynomialAndOPA

end Papers.arxiv_2305_16068
