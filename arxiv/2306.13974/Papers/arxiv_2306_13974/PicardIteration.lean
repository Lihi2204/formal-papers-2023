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

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.UniformSpace.UniformConvergence
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Order.ConditionallyCompletePartialOrder.Basic
import Mathlib.Topology.ContinuousOn
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Topology.UniformSpace.UniformApproximation

/-!
# Singular Characteristic Integral System and Picard Iteration

This module develops the Picard iteration and fixed-point theory for the degenerate linear
characteristic integral system on `[0, δ] × [0, δ]`. The kernel and forcing structures are
abstracted so the same fixed-point theory applies both to `(U, V)` and to its spatial
derivatives `(U_ζ, V_ζ)`.

## Main declarations

- `SingularHyperbolicKernel`: characteristic speed and coefficient bounds on `[0, δ]`.
- `SingularHyperbolicKernel.barChi`, `SingularHyperbolicKernel.invBarChi`,
  `SingularHyperbolicKernel.tauOne`, `SingularHyperbolicKernel.charPlus`: characteristic
  geometry on `[0, δ] × [0, δ]`.
- `SingularIntegralForcing`: boundary trace and inhomogeneous forcing bounds.
- `opU`, `opV`, `picardIter`, `picardU`, `picardV`: singular integral operator and Picard
  iterates.
- `op_sub_bound`, `picardIter_one_bound`, `picardIter_bound`, `picardIter_diff_bound`:
  contraction and geometric iteration bounds.
- `solU`, `solV`, `tendstoUniformlyOn_picardU`, `tendstoUniformlyOn_picardV`, `sol_bound`,
  `solU_eq_opU`, `solV_eq_opV`, `singularIntegral_unique_of_quad_bound`,
  `exists_unique_singularIntegral_solution`: uniform convergence, continuous fixed point, and
  uniqueness under quadratic vanishing.

## Source correspondence

Formalizes Section 4.2 and the beginning of Section 4.3 of Barthwal and Raja Sekhar
(`arXiv:2306.13974`, `main.tex`, equations `eq: 4.22`–`eq: 4.40`
and lemmas `l-4.2` and `l-4.3`).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2306_13974

open Filter MeasureTheory Set Topology

/-! ### 1. Singular Hyperbolic Kernel and Characteristic Geometry -/

/-- Coefficient and positive-characteristic speed structure on `[0, δ]` for the degenerate linear
hyperbolic integral system. -/
structure SingularHyperbolicKernel where
  /-- Side length `δ > 0` of the square domain `[0, δ] × [0, δ]`. -/
  δ : ℝ
  /-- Positivity of `δ`. -/
  hδ_pos : 0 < δ
  /-- Uniform bound `K > 0` controlling the characteristic speed and coefficients. -/
  K : ℝ
  /-- Positivity of `K`. -/
  hK_pos : 0 < K
  /-- Coefficient `c₁` of `(U - V) s` in the integral system. -/
  c₁ : ℝ → ℝ
  /-- Coefficient `c₂` of `-U s` and `-V s` in the integral system. -/
  c₂ : ℝ → ℝ
  /-- Positive characteristic speed `λ` along the `C₊` family. -/
  lam : ℝ → ℝ
  /-- Continuity of `c₁` on `[0, δ]`. -/
  c₁_cont : ContinuousOn c₁ (Icc 0 δ)
  /-- Continuity of `c₂` on `[0, δ]`. -/
  c₂_cont : ContinuousOn c₂ (Icc 0 δ)
  /-- Continuity of `lam` on `[0, δ]`. -/
  lam_cont : ContinuousOn lam (Icc 0 δ)
  /-- Strict positivity of `lam` on `(0, δ]`. -/
  lam_pos : ∀ s ∈ Ioc 0 δ, 0 < lam s
  /-- Vanishing of the characteristic speed at `s = 0`. -/
  lam_zero : lam 0 = 0
  /-- Quadratic upper bound `lam s ≤ 2 K s²` on `[0, δ]`. -/
  lam_le : ∀ s ∈ Icc 0 δ, lam s ≤ 2 * K * s ^ 2
  /-- Uniform bound `|c₁ s| ≤ K / 2` on `[0, δ]`. -/
  c₁_bound : ∀ s ∈ Icc 0 δ, |c₁ s| ≤ K / 2
  /-- Uniform bound `|c₂ s| ≤ K` on `[0, δ]`. -/
  c₂_bound : ∀ s ∈ Icc 0 δ, |c₂ s| ≤ K
  /-- Smallness condition `12 K δ² ≤ 1` ensuring strict Picard contraction. -/
  hδ_small : 12 * K * δ ^ 2 ≤ 1

namespace SingularHyperbolicKernel

variable (ker : SingularHyperbolicKernel)

/-- The compact square domain `Ω = [0, δ] × [0, δ]`. -/
def omegaSq : Set (ℝ × ℝ) := Icc 0 ker.δ ×ˢ Icc 0 ker.δ

@[simp]
theorem mem_omegaSq {p : ℝ × ℝ} :
    p ∈ ker.omegaSq ↔ p.1 ∈ Icc 0 ker.δ ∧ p.2 ∈ Icc 0 ker.δ := Iff.rfl

/-- Compactness of `ker.omegaSq`. -/
theorem isCompact_omegaSq : IsCompact ker.omegaSq :=
  isCompact_Icc.prod isCompact_Icc

/-- Nonnegativity of `ker.lam` on `[0, δ]`. -/
theorem lam_nonneg {s : ℝ} (hs : s ∈ Icc 0 ker.δ) : 0 ≤ ker.lam s := by
  rcases eq_or_lt_of_le hs.1 with rfl | hpos
  · simp [ker.lam_zero]
  · exact (ker.lam_pos s ⟨hpos, hs.2⟩).le

/-- The `C₊` characteristic through the origin, `barChi t = ∫ s in 0..t, lam s`. -/
def barChi (t : ℝ) : ℝ := ∫ s in (0 : ℝ)..t, ker.lam s

/-- Definitional unfolding of `barChi`. -/
theorem barChi_def (t : ℝ) : ker.barChi t = ∫ s in (0 : ℝ)..t, ker.lam s := rfl

@[simp]
theorem barChi_zero : ker.barChi 0 = 0 := intervalIntegral.integral_same

private theorem intervalIntegrable_lam {a b : ℝ} (ha : a ∈ Icc 0 ker.δ) (hb : b ∈ Icc 0 ker.δ) :
    IntervalIntegrable ker.lam volume a b :=
  (ker.lam_cont.mono ((convex_Icc 0 ker.δ).ordConnected.uIcc_subset ha hb)).intervalIntegrable

/-- One-sided and interior differentiability of `barChi` on `[0, δ]`. -/
theorem hasDerivWithinAt_barChi {t : ℝ} (ht : t ∈ Icc 0 ker.δ) :
    HasDerivWithinAt ker.barChi (ker.lam t) (Icc 0 ker.δ) t := by
  have : Fact (t ∈ Icc 0 ker.δ) := ⟨ht⟩
  exact intervalIntegral.integral_hasDerivWithinAt_right
    (ker.intervalIntegrable_lam ⟨le_rfl, ker.hδ_pos.le⟩ ht)
    (ker.lam_cont.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t)
    (ker.lam_cont t ht)

/-- Differentiability of `barChi` on the open interval `(0, δ)`. -/
theorem hasDerivAt_barChi {t : ℝ} (ht : t ∈ Ioo 0 ker.δ) :
    HasDerivAt ker.barChi (ker.lam t) t :=
  (ker.hasDerivWithinAt_barChi ⟨ht.1.le, ht.2.le⟩).hasDerivAt (Icc_mem_nhds ht.1 ht.2)

/-- Continuity of `barChi` on `[0, δ]`. -/
theorem continuousOn_barChi : ContinuousOn ker.barChi (Icc 0 ker.δ) :=
  fun _ ht ↦ (ker.hasDerivWithinAt_barChi ht).continuousWithinAt

/-- Strict monotonicity of `barChi` on `[0, δ]`. -/
theorem strictMonoOn_barChi : StrictMonoOn ker.barChi (Icc 0 ker.δ) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 ker.δ) ker.continuousOn_barChi fun x hx ↦ ?_
  rw [interior_Icc] at hx
  rw [(ker.hasDerivAt_barChi hx).deriv]
  exact ker.lam_pos x ⟨hx.1, hx.2.le⟩

/-- Nonnegativity of `barChi` on `[0, δ]`. -/
theorem barChi_nonneg {t : ℝ} (ht : t ∈ Icc 0 ker.δ) : 0 ≤ ker.barChi t := by
  simpa [ker.barChi_zero] using ker.strictMonoOn_barChi.monotoneOn ⟨le_rfl, ker.hδ_pos.le⟩ ht ht.1

/-- Strict positivity of `barChi` on `(0, δ]`. -/
theorem barChi_pos {t : ℝ} (ht : t ∈ Ioc 0 ker.δ) : 0 < ker.barChi t := by
  simpa [ker.barChi_zero] using ker.strictMonoOn_barChi ⟨le_rfl, ker.hδ_pos.le⟩ ⟨ht.1.le, ht.2⟩ ht.1

/-- Cubic upper bound `barChi t ≤ 2 K t³ / 3` on `[0, δ]`. -/
theorem barChi_le {t : ℝ} (ht : t ∈ Icc 0 ker.δ) :
    ker.barChi t ≤ 2 * ker.K * t ^ 3 / 3 := by
  have h1 : ker.barChi t ≤ ∫ s in (0 : ℝ)..t, 2 * ker.K * s ^ 2 :=
    intervalIntegral.integral_mono_on ht.1
      (ker.intervalIntegrable_lam ⟨le_rfl, ker.hδ_pos.le⟩ ht)
      ((continuous_const.mul (continuous_pow 2)).intervalIntegrable 0 t)
      fun s hs ↦ ker.lam_le s ⟨hs.1, hs.2.trans ht.2⟩
  have h2 : (∫ s in (0 : ℝ)..t, 2 * ker.K * s ^ 2) = 2 * ker.K * t ^ 3 / 3 := by
    rw [intervalIntegral.integral_const_mul, integral_pow]; ring
  linarith

/-- Inverse of `barChi` on `[0, barChi δ]`, defined via supremum on `[0, δ]`. -/
def invBarChi (y : ℝ) : ℝ := sSup {t ∈ Icc 0 ker.δ | ker.barChi t ≤ y}

/-- Left inverse identity `invBarChi (barChi t) = t` on `[0, δ]`. -/
theorem invBarChi_barChi {t : ℝ} (ht : t ∈ Icc 0 ker.δ) : ker.invBarChi (ker.barChi t) = t :=
  IsGreatest.csSup_eq ⟨⟨ht, le_rfl⟩, fun _ hu ↦ (ker.strictMonoOn_barChi.le_iff_le hu.1 ht).mp hu.2⟩

/-- Range membership of `invBarChi y` for `y ∈ [0, barChi δ]`. -/
theorem invBarChi_mem {y : ℝ} (hy : y ∈ Icc 0 (ker.barChi ker.δ)) :
    ker.invBarChi y ∈ Icc 0 ker.δ := by
  have hy' : y ∈ Icc (ker.barChi 0) (ker.barChi ker.δ) := by simpa [ker.barChi_zero] using hy
  obtain ⟨t, ht, rfl⟩ := intermediate_value_Icc ker.hδ_pos.le ker.continuousOn_barChi hy'
  rwa [ker.invBarChi_barChi ht]

/-- Right inverse identity `barChi (invBarChi y) = y` on `[0, barChi δ]`. -/
theorem barChi_invBarChi {y : ℝ} (hy : y ∈ Icc 0 (ker.barChi ker.δ)) :
    ker.barChi (ker.invBarChi y) = y := by
  have hy' : y ∈ Icc (ker.barChi 0) (ker.barChi ker.δ) := by simpa [ker.barChi_zero] using hy
  obtain ⟨t, ht, rfl⟩ := intermediate_value_Icc ker.hδ_pos.le ker.continuousOn_barChi hy'
  rw [ker.invBarChi_barChi ht]

@[simp]
theorem invBarChi_zero : ker.invBarChi 0 = 0 := by
  simpa [ker.barChi_zero] using ker.invBarChi_barChi ⟨le_rfl, ker.hδ_pos.le⟩

/-- Strict monotonicity of `invBarChi` on `[0, barChi δ]`. -/
theorem strictMonoOn_invBarChi : StrictMonoOn ker.invBarChi (Icc 0 (ker.barChi ker.δ)) := by
  intro y₁ hy₁ y₂ hy₂ hlt
  by_contra hge
  have h1 := ker.strictMonoOn_barChi.monotoneOn (ker.invBarChi_mem hy₂) (ker.invBarChi_mem hy₁)
    (not_lt.mp hge)
  rw [ker.barChi_invBarChi hy₂, ker.barChi_invBarChi hy₁] at h1
  exact hlt.not_ge h1

/-- Continuity of `invBarChi` on `[0, barChi δ]`. -/
theorem continuousOn_invBarChi : ContinuousOn ker.invBarChi (Icc 0 (ker.barChi ker.δ)) := by
  let e : Icc 0 ker.δ ≃ Icc 0 (ker.barChi ker.δ) :=
    { toFun := fun t ↦ ⟨ker.barChi t.1, ker.barChi_nonneg t.2,
        ker.strictMonoOn_barChi.monotoneOn t.2 ⟨ker.hδ_pos.le, le_rfl⟩ t.2.2⟩
      invFun := fun y ↦ ⟨ker.invBarChi y.1, ker.invBarChi_mem y.2⟩
      left_inv := fun t ↦ Subtype.ext (ker.invBarChi_barChi t.2)
      right_inv := fun y ↦ Subtype.ext (ker.barChi_invBarChi y.2) }
  have he_cont : Continuous e :=
    (continuousOn_iff_continuous_domRestrict.mp ker.continuousOn_barChi).subtype_mk _
  have : CompactSpace (Icc 0 ker.δ) := isCompact_iff_compactSpace.mp isCompact_Icc
  exact continuousOn_iff_continuous_domRestrict.mpr
    (continuous_subtype_val.comp (he_cont.homeoOfEquivCompactToT2 (f := e)).continuous_symm)

/-- Differentiability of `invBarChi` on `(0, barChi δ)`. -/
theorem hasDerivAt_invBarChi {y : ℝ} (hy : y ∈ Ioo 0 (ker.barChi ker.δ)) :
    HasDerivAt ker.invBarChi (ker.lam (ker.invBarChi y))⁻¹ y := by
  have hyIcc : y ∈ Icc 0 (ker.barChi ker.δ) := ⟨hy.1.le, hy.2.le⟩
  have hmem : Icc 0 (ker.barChi ker.δ) ∈ 𝓝 y := Icc_mem_nhds hy.1 hy.2
  have hinv_pos : 0 < ker.invBarChi y := by
    have h0 := ker.strictMonoOn_invBarChi
      ⟨le_rfl, ker.barChi_nonneg ⟨ker.hδ_pos.le, le_rfl⟩⟩ hyIcc hy.1
    simpa [ker.invBarChi_zero] using h0
  have hinv_lt : ker.invBarChi y < ker.δ := by
    have hδ := ker.strictMonoOn_invBarChi hyIcc
      ⟨ker.barChi_nonneg ⟨ker.hδ_pos.le, le_rfl⟩, le_rfl⟩ hy.2
    rwa [ker.invBarChi_barChi ⟨ker.hδ_pos.le, le_rfl⟩] at hδ
  exact (ker.hasDerivAt_barChi ⟨hinv_pos, hinv_lt⟩).of_local_left_inverse
    (ker.continuousOn_invBarChi.continuousAt hmem)
    (ker.lam_pos _ ⟨hinv_pos, hinv_lt.le⟩).ne'
    (Filter.mem_of_superset hmem fun _ hz ↦ ker.barChi_invBarChi hz)

/-- Lower characteristic endpoint `τ₁(τ, ζ)`, continuously clamped to `0` when `ζ ≥ barChi τ`. -/
def tauOne (τ ζ : ℝ) : ℝ := ker.invBarChi (max 0 (ker.barChi τ - ζ))

/-- Definitional unfolding of `tauOne`. -/
theorem tauOne_def (τ ζ : ℝ) : ker.tauOne τ ζ = ker.invBarChi (max 0 (ker.barChi τ - ζ)) := rfl

/-- Above or on `ζ = barChi τ`, the lower endpoint `tauOne τ ζ` vanishes. -/
theorem tauOne_eq_zero_of_ge {τ ζ : ℝ} (h : ker.barChi τ ≤ ζ) : ker.tauOne τ ζ = 0 := by
  simp [tauOne, max_eq_left (sub_nonpos.mpr h)]

/-- Below `ζ = barChi τ`, `tauOne τ ζ` equals `invBarChi (barChi τ - ζ)`. -/
theorem tauOne_of_lt_barChi {τ ζ : ℝ} (h : ζ < ker.barChi τ) :
    ker.tauOne τ ζ = ker.invBarChi (ker.barChi τ - ζ) := by
  simp [tauOne, max_eq_right (sub_nonneg.mpr h.le)]

private theorem max_sub_mem {τ ζ : ℝ} (hτ : τ ∈ Icc 0 ker.δ) (hζ : ζ ∈ Icc 0 ker.δ) :
    max 0 (ker.barChi τ - ζ) ∈ Icc 0 (ker.barChi ker.δ) := by
  refine ⟨le_max_left _ _, max_le (ker.barChi_nonneg ⟨ker.hδ_pos.le, le_rfl⟩) ?_⟩
  have hle := ker.strictMonoOn_barChi.monotoneOn hτ ⟨ker.hδ_pos.le, le_rfl⟩ hτ.2
  linarith [hζ.1]

/-- Range membership `tauOne τ ζ ∈ [0, δ]` on `ker.omegaSq`. -/
theorem tauOne_mem {τ ζ : ℝ} (hτ : τ ∈ Icc 0 ker.δ) (hζ : ζ ∈ Icc 0 ker.δ) :
    ker.tauOne τ ζ ∈ Icc 0 ker.δ :=
  ker.invBarChi_mem (ker.max_sub_mem hτ hζ)

/-- Nonnegativity `0 ≤ tauOne τ ζ` on `ker.omegaSq`. -/
theorem tauOne_nonneg {τ ζ : ℝ} (hτ : τ ∈ Icc 0 ker.δ) (hζ : ζ ∈ Icc 0 ker.δ) :
    0 ≤ ker.tauOne τ ζ :=
  (ker.tauOne_mem hτ hζ).1

/-- Upper bound `tauOne τ ζ ≤ τ` on `ker.omegaSq`. -/
theorem tauOne_le {τ ζ : ℝ} (hτ : τ ∈ Icc 0 ker.δ) (hζ : ζ ∈ Icc 0 ker.δ) :
    ker.tauOne τ ζ ≤ τ := by
  have hle : ker.barChi (ker.tauOne τ ζ) ≤ ker.barChi τ := by
    rw [tauOne, ker.barChi_invBarChi (ker.max_sub_mem hτ hζ)]
    exact max_le (ker.barChi_nonneg hτ) (by linarith [hζ.1])
  exact (ker.strictMonoOn_barChi.le_iff_le (ker.tauOne_mem hτ hζ) hτ).mp hle

/-- At `ζ = 0`, `tauOne τ 0 = τ` for all `τ ∈ [0, δ]`. -/
theorem tauOne_zero_right {τ : ℝ} (hτ : τ ∈ Icc 0 ker.δ) : ker.tauOne τ 0 = τ := by
  rw [tauOne, sub_zero, max_eq_right (ker.barChi_nonneg hτ), ker.invBarChi_barChi hτ]

/-- At `τ = 0`, `tauOne 0 ζ = 0` for all `ζ ≥ 0`. -/
theorem tauOne_zero_left {ζ : ℝ} (hζ : 0 ≤ ζ) : ker.tauOne 0 ζ = 0 :=
  ker.tauOne_eq_zero_of_ge (by simpa [ker.barChi_zero] using hζ)

/-- On `(0, δ] × [0, δ]`, `tauOne τ ζ = τ` holds if and only if `ζ = 0`. -/
theorem tauOne_eq_self_iff {τ ζ : ℝ} (hτ : τ ∈ Ioc 0 ker.δ) (hζ : ζ ∈ Icc 0 ker.δ) :
    ker.tauOne τ ζ = τ ↔ ζ = 0 := by
  constructor
  · intro heq
    have hbar := congrArg ker.barChi heq
    rw [tauOne, ker.barChi_invBarChi (ker.max_sub_mem ⟨hτ.1.le, hτ.2⟩ hζ)] at hbar
    have hpos := ker.barChi_pos hτ
    rcases le_or_gt (ker.barChi τ - ζ) 0 with hle | hgt
    · rw [max_eq_left hle] at hbar; linarith
    · rw [max_eq_right hgt.le] at hbar; linarith
  · rintro rfl; exact ker.tauOne_zero_right ⟨hτ.1.le, hτ.2⟩

/-- Characteristic equation `barChi τ - barChi (tauOne τ ζ) = ζ` whenever `0 ≤ ζ ≤ barChi τ`. -/
theorem barChi_sub_barChi_tauOne {τ ζ : ℝ} (hτ : τ ∈ Icc 0 ker.δ) (hζ : ζ ∈ Icc 0 ker.δ)
    (h : ζ ≤ ker.barChi τ) : ker.barChi τ - ker.barChi (ker.tauOne τ ζ) = ζ := by
  rw [tauOne, ker.barChi_invBarChi (ker.max_sub_mem hτ hζ), max_eq_right (sub_nonneg.mpr h)]
  ring

/-- Integral form of the characteristic boundary relation `∫ s in tauOne τ ζ..τ, lam s = ζ`. -/
theorem integral_lam_tauOne {τ ζ : ℝ} (hτ : τ ∈ Icc 0 ker.δ) (hζ : ζ ∈ Icc 0 ker.δ)
    (h : ζ ≤ ker.barChi τ) : ∫ s in ker.tauOne τ ζ..τ, ker.lam s = ζ := by
  have hadd := intervalIntegral.integral_add_adjacent_intervals
    (ker.intervalIntegrable_lam ⟨le_rfl, ker.hδ_pos.le⟩ (ker.tauOne_mem hτ hζ))
    (ker.intervalIntegrable_lam (ker.tauOne_mem hτ hζ) hτ)
  have hsub := ker.barChi_sub_barChi_tauOne hτ hζ h
  unfold barChi at hsub
  linarith

/-- Joint continuity of `(τ, ζ) ↦ tauOne τ ζ` on `ker.omegaSq`. -/
theorem continuousOn_tauOne : ContinuousOn (fun p : ℝ × ℝ ↦ ker.tauOne p.1 p.2) ker.omegaSq := by
  have h1 : ContinuousOn (fun p : ℝ × ℝ ↦ ker.barChi p.1 - p.2) ker.omegaSq :=
    (ker.continuousOn_barChi.comp continuous_fst.continuousOn
      (fun _ (hp : _ ∈ ker.omegaSq) ↦ hp.1)).sub continuous_snd.continuousOn
  have h2 : ContinuousOn (fun p : ℝ × ℝ ↦ max 0 (ker.barChi p.1 - p.2)) ker.omegaSq :=
    continuous_max.comp_continuousOn (continuousOn_const.prodMk h1)
  exact ker.continuousOn_invBarChi.comp h2 (fun _ hp ↦ ker.max_sub_mem hp.1 hp.2)

/-- The `C₊` characteristic curve `χ₊(s; τ, ζ) = ζ - (barChi τ - barChi s)`. -/
def charPlus (s τ ζ : ℝ) : ℝ := ζ - (ker.barChi τ - ker.barChi s)

/-- Definitional unfolding of `charPlus`. -/
theorem charPlus_def (s τ ζ : ℝ) : ker.charPlus s τ ζ = ζ - (ker.barChi τ - ker.barChi s) := rfl

@[simp]
theorem charPlus_self (τ ζ : ℝ) : ker.charPlus τ τ ζ = ζ := by simp [charPlus]

/-- Integral representation of `charPlus s τ ζ` on `[0, δ]`. -/
theorem charPlus_eq_sub_integral {s τ ζ : ℝ} (hs : s ∈ Icc 0 ker.δ) (hτ : τ ∈ Icc 0 ker.δ) :
    ker.charPlus s τ ζ = ζ - ∫ u in s..τ, ker.lam u := by
  have hadd := intervalIntegral.integral_add_adjacent_intervals
    (ker.intervalIntegrable_lam ⟨le_rfl, ker.hδ_pos.le⟩ hs) (ker.intervalIntegrable_lam hs hτ)
  unfold charPlus barChi; linarith

/-- On `s ∈ [tauOne τ ζ, τ]`, the characteristic `charPlus s τ ζ` lies in `[0, ζ]`. -/
theorem charPlus_mem {τ ζ s : ℝ} (hτ : τ ∈ Icc 0 ker.δ) (hζ : ζ ∈ Icc 0 ker.δ)
    (hs : s ∈ Icc (ker.tauOne τ ζ) τ) : ker.charPlus s τ ζ ∈ Icc 0 ζ := by
  have htau := ker.tauOne_mem hτ hζ
  have hs_mem : s ∈ Icc 0 ker.δ := ⟨htau.1.trans hs.1, hs.2.trans hτ.2⟩
  have hle_top := ker.strictMonoOn_barChi.monotoneOn hs_mem hτ hs.2
  have hle_bot := ker.strictMonoOn_barChi.monotoneOn htau hs_mem hs.1
  have hbot_eq : ker.barChi (ker.tauOne τ ζ) = max 0 (ker.barChi τ - ζ) := by
    rw [tauOne, ker.barChi_invBarChi (ker.max_sub_mem hτ hζ)]
  have hmax_ge : ker.barChi τ - ζ ≤ ker.barChi s :=
    (le_max_right 0 _).trans (hbot_eq ▸ hle_bot)
  unfold charPlus; constructor <;> linarith

/-- On `s ∈ [tauOne τ ζ, τ]`, the characteristic `charPlus s τ ζ` remains in `[0, δ]`. -/
theorem charPlus_mem_Icc {τ ζ s : ℝ} (hτ : τ ∈ Icc 0 ker.δ) (hζ : ζ ∈ Icc 0 ker.δ)
    (hs : s ∈ Icc (ker.tauOne τ ζ) τ) : ker.charPlus s τ ζ ∈ Icc 0 ker.δ :=
  have h := ker.charPlus_mem hτ hζ hs
  ⟨h.1, h.2.trans hζ.2⟩

/-- Below `ζ = barChi τ`, `charPlus` meets `χ = 0` at `s = tauOne τ ζ`. -/
theorem charPlus_tauOne_of_le {τ ζ : ℝ} (hτ : τ ∈ Icc 0 ker.δ) (hζ : ζ ∈ Icc 0 ker.δ)
    (h : ζ ≤ ker.barChi τ) : ker.charPlus (ker.tauOne τ ζ) τ ζ = 0 := by
  rw [charPlus, ker.barChi_sub_barChi_tauOne hτ hζ h, sub_self]

/-- Characteristic separation bound `|charPlus s τ ζ - ζ| ≤ 2 K τ³ / 3`. -/
theorem abs_charPlus_sub_le {τ ζ s : ℝ} (hτ : τ ∈ Icc 0 ker.δ) (hζ : ζ ∈ Icc 0 ker.δ)
    (hs : s ∈ Icc (ker.tauOne τ ζ) τ) :
    |ker.charPlus s τ ζ - ζ| ≤ 2 * ker.K * τ ^ 3 / 3 := by
  have hs_mem : s ∈ Icc 0 ker.δ := ⟨(ker.tauOne_nonneg hτ hζ).trans hs.1, hs.2.trans hτ.2⟩
  have hle := ker.strictMonoOn_barChi.monotoneOn hs_mem hτ hs.2
  have h0 := ker.barChi_nonneg hs_mem
  have heq : ker.charPlus s τ ζ - ζ = -(ker.barChi τ - ker.barChi s) := by unfold charPlus; ring
  rw [heq, abs_neg, abs_of_nonneg (sub_nonneg.mpr hle)]
  linarith [ker.barChi_le hτ]

/-- Joint continuity of `((τ, ζ), s) ↦ charPlus s τ ζ` on `ker.omegaSq × [0, δ]`. -/
theorem continuousOn_charPlus :
    ContinuousOn (fun q : (ℝ × ℝ) × ℝ ↦ ker.charPlus q.2 q.1.1 q.1.2)
      (ker.omegaSq ×ˢ Icc 0 ker.δ) := by
  unfold charPlus
  have hτ : ContinuousOn (fun q : (ℝ × ℝ) × ℝ ↦ ker.barChi q.1.1)
      (ker.omegaSq ×ˢ Icc 0 ker.δ) :=
    ker.continuousOn_barChi.comp (continuous_fst.comp continuous_fst).continuousOn
      fun _ (hq : _ ∈ ker.omegaSq ×ˢ Icc 0 ker.δ) ↦ hq.1.1
  have hs : ContinuousOn (fun q : (ℝ × ℝ) × ℝ ↦ ker.barChi q.2)
      (ker.omegaSq ×ˢ Icc 0 ker.δ) :=
    ker.continuousOn_barChi.comp continuous_snd.continuousOn
      fun _ (hq : _ ∈ ker.omegaSq ×ˢ Icc 0 ker.δ) ↦ hq.2
  exact (continuous_snd.comp continuous_fst).continuousOn.sub (hτ.sub hs)

/-- Derivative of `s ↦ charPlus s τ ζ` on `(0, δ)`. -/
theorem hasDerivAt_charPlus {s : ℝ} (hs : s ∈ Ioo 0 ker.δ) (τ ζ : ℝ) :
    HasDerivAt (fun u ↦ ker.charPlus u τ ζ) (ker.lam s) s := by
  have heq : (fun u ↦ ker.charPlus u τ ζ) = fun u ↦ (ζ - ker.barChi τ) + ker.barChi u := by
    ext u; unfold charPlus; ring
  rw [heq]
  exact (ker.hasDerivAt_barChi hs).const_add (ζ - ker.barChi τ)

end SingularHyperbolicKernel

/-! ### 2. Forcing, Singular Integral Operator, and Picard Iterates -/

/-- Boundary trace and inhomogeneous forcing terms for the singular characteristic integral
system associated with a `SingularHyperbolicKernel`. -/
structure SingularIntegralForcing (ker : SingularHyperbolicKernel) where
  /-- Boundary trace `b` prescribed along `χ = 0`. -/
  b : ℝ → ℝ
  /-- Inhomogeneous forcing `E₁` in the `U`-equation. -/
  E₁ : ℝ × ℝ → ℝ
  /-- Inhomogeneous forcing `E₂` in the `V`-equation. -/
  E₂ : ℝ × ℝ → ℝ
  /-- Uniform forcing scale `M > 0`. -/
  M : ℝ
  /-- Positivity of `M`. -/
  hM_pos : 0 < M
  /-- Relative constant in the characteristic forcing difference bound. -/
  Cdiff : ℝ
  /-- Nonnegativity of `Cdiff`. -/
  hCdiff_nonneg : 0 ≤ Cdiff
  /-- Smallness condition `Cdiff * δ ≤ 1 / 6`. -/
  hCdiff_small : Cdiff * ker.δ ≤ 1 / 6
  /-- Continuity of `b` on `[0, δ]`. -/
  b_cont : ContinuousOn b (Icc 0 ker.δ)
  /-- Vanishing of the boundary trace at the origin. -/
  b_zero : b 0 = 0
  /-- Quadratic bound `|b s| ≤ M s² / 2` on `[0, δ]`. -/
  b_bound : ∀ s ∈ Icc 0 ker.δ, |b s| ≤ M * s ^ 2 / 2
  /-- Continuity of `E₁` on `ker.omegaSq`. -/
  E₁_cont : ContinuousOn E₁ ker.omegaSq
  /-- Continuity of `E₂` on `ker.omegaSq`. -/
  E₂_cont : ContinuousOn E₂ ker.omegaSq
  /-- Uniform bound `|E₁ p| ≤ M` on `ker.omegaSq`. -/
  E₁_bound : ∀ p ∈ ker.omegaSq, |E₁ p| ≤ M
  /-- Uniform bound `|E₂ p| ≤ M` on `ker.omegaSq`. -/
  E₂_bound : ∀ p ∈ ker.omegaSq, |E₂ p| ≤ M
  /-- Characteristic difference bound `|E₁(s, χ₊) - E₂(s, ζ)| ≤ Cdiff * M * τ`. -/
  E_diff_bound : ∀ τ ∈ Icc 0 ker.δ, ∀ ζ ∈ Icc 0 ker.δ,
    ∀ s ∈ Icc (ker.tauOne τ ζ) τ,
      |E₁ (s, ker.charPlus s τ ζ) - E₂ (s, ζ)| ≤ Cdiff * M * τ

section KernelHelpers

variable (ker : SingularHyperbolicKernel)

private lemma continuousOn_div_two_mul_fst {W : ℝ × ℝ → ℝ}
    (hW : ContinuousOn W ker.omegaSq)
    (hquad : ∃ C ≥ 0, ∀ p ∈ ker.omegaSq, |W p| ≤ C * p.1 ^ 2) :
    ContinuousOn (fun p : ℝ × ℝ ↦ W p / (2 * p.1)) ker.omegaSq := by
  obtain ⟨C, hC, hW_le⟩ := hquad
  intro p hp
  rcases eq_or_lt_of_le hp.1.1 with hp0 | hppos
  · rw [Metric.continuousWithinAt_iff]
    intro ε hε
    refine ⟨ε / (C + 1), div_pos hε (by linarith), fun q hq hdist ↦ ?_⟩
    rw [Real.dist_eq, show W p / (2 * p.1) = 0 by rw [← hp0]; simp, sub_zero]
    rcases eq_or_lt_of_le hq.1.1 with hq0 | hqpos
    · simpa [← hq0] using hε
    · have hq1_lt : q.1 < ε / (C + 1) := by
        have hd : |q.1 - p.1| ≤ dist q p := by
          rw [Prod.dist_eq, ← Real.dist_eq]; exact le_max_left _ _
        have : q.1 = |q.1 - p.1| := by rw [← hp0, sub_zero, abs_of_pos hqpos]
        linarith
      have hdiv : |W q / (2 * q.1)| ≤ C * q.1 / 2 := by
        rw [abs_div, abs_of_pos (by positivity : 0 < 2 * q.1)]
        calc |W q| / (2 * q.1) ≤ (C * q.1 ^ 2) / (2 * q.1) :=
              div_le_div_of_nonneg_right (hW_le q hq) (by positivity)
          _ = C * q.1 / 2 := by field_simp [hqpos.ne']
      calc |W q / (2 * q.1)| ≤ (C + 1) * q.1 := by nlinarith
        _ < (C + 1) * (ε / (C + 1)) := mul_lt_mul_of_pos_left hq1_lt (by linarith)
        _ = ε := by field_simp [show C + 1 ≠ 0 by linarith]
  · exact (hW p hp).div (continuous_const.mul continuous_fst).continuousWithinAt (by positivity)

private lemma continuousOn_moving_intervalIntegral
    {G : (ℝ × ℝ) × ℝ → ℝ} (hG : ContinuousOn G (ker.omegaSq ×ˢ Icc 0 ker.δ))
    {a b : ℝ × ℝ → ℝ} (ha : ContinuousOn a ker.omegaSq) (hb : ContinuousOn b ker.omegaSq)
    (ha_mem : ∀ p ∈ ker.omegaSq, a p ∈ Icc 0 ker.δ)
    (hb_mem : ∀ p ∈ ker.omegaSq, b p ∈ Icc 0 ker.δ) :
    ContinuousOn (fun p : ℝ × ℝ ↦ ∫ s in a p..b p, G (p, s)) ker.omegaSq := by
  have hcomp : IsCompact (ker.omegaSq ×ˢ Icc 0 ker.δ) := ker.isCompact_omegaSq.prod isCompact_Icc
  obtain ⟨B, hB⟩ := hcomp.exists_bound_of_continuousOn hG
  have hB' : ∀ q ∈ ker.omegaSq ×ˢ Icc 0 ker.δ, |G q| ≤ max B 0 := fun q hq ↦
    ((by simpa [Real.norm_eq_abs] using hB q hq) : |G q| ≤ B).trans (le_max_left _ _)
  have huc := Metric.uniformContinuousOn_iff.mp (hcomp.uniformContinuousOn_of_continuous hG)
  have hInt : ∀ p ∈ ker.omegaSq, ∀ x ∈ Icc 0 ker.δ, ∀ y ∈ Icc 0 ker.δ,
      IntervalIntegrable (fun s ↦ G (p, s)) volume x y := fun p hp x hx y hy ↦
    (hG.comp (continuous_const.prodMk continuous_id).continuousOn fun _ hs ↦
      ⟨hp, (convex_Icc 0 ker.δ).ordConnected.uIcc_subset hx hy hs⟩).intervalIntegrable
  intro p hp
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  let M₀ : ℝ := max B 0 + 1
  have hM₀ : 0 < M₀ := by dsimp [M₀]; linarith [le_max_right B 0]
  have hL : 0 < ker.δ + 1 := by linarith [ker.hδ_pos]
  obtain ⟨η₁, hη₁, hG_uc⟩ := huc (ε / (3 * (ker.δ + 1))) (by positivity)
  obtain ⟨η₂, hη₂, ha_c⟩ :=
    Metric.continuousWithinAt_iff.mp (ha p hp) (ε / (3 * M₀)) (by positivity)
  obtain ⟨η₃, hη₃, hb_c⟩ :=
    Metric.continuousWithinAt_iff.mp (hb p hp) (ε / (3 * M₀)) (by positivity)
  refine ⟨min η₁ (min η₂ η₃), lt_min hη₁ (lt_min hη₂ hη₃), fun q hq hdist ↦ ?_⟩
  have hsplit : (∫ s in a q..b q, G (q, s)) - (∫ s in a p..b p, G (p, s)) =
      (∫ s in a q..a p, G (q, s)) + (∫ s in a p..b p, (G (q, s) - G (p, s))) +
        (∫ s in b p..b q, G (q, s)) := by
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (hInt q hq (a q) (ha_mem q hq) (a p) (ha_mem p hp))
      (hInt q hq (a p) (ha_mem p hp) (b p) (hb_mem p hp))
    have h2 := intervalIntegral.integral_add_adjacent_intervals
      (hInt q hq (a q) (ha_mem q hq) (b p) (hb_mem p hp))
      (hInt q hq (b p) (hb_mem p hp) (b q) (hb_mem q hq))
    have h3 := intervalIntegral.integral_sub
      (hInt q hq (a p) (ha_mem p hp) (b p) (hb_mem p hp))
      (hInt p hp (a p) (ha_mem p hp) (b p) (hb_mem p hp))
    linarith
  have hbound_seg : ∀ x ∈ Icc 0 ker.δ, ∀ y ∈ Icc 0 ker.δ, |y - x| < ε / (3 * M₀) →
      |∫ s in x..y, G (q, s)| < ε / 3 := by
    intro x hx y hy hxy
    have hle : |∫ s in x..y, G (q, s)| ≤ max B 0 * |y - x| := by
      simpa [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_of_norm_le_const
        (f := fun s ↦ G (q, s)) (a := x) (b := y) (C := max B 0) fun s hs ↦ by
          simpa [Real.norm_eq_abs] using hB' (q, s)
            ⟨hq, (convex_Icc 0 ker.δ).ordConnected.uIcc_subset hx hy (Set.uIoc_subset_uIcc hs)⟩
    calc |∫ s in x..y, G (q, s)| ≤ M₀ * |y - x| := by
          have : max B 0 ≤ M₀ := by dsimp [M₀]; linarith
          nlinarith [abs_nonneg (y - x)]
      _ < M₀ * (ε / (3 * M₀)) := mul_lt_mul_of_pos_left hxy hM₀
      _ = ε / 3 := by field_simp [hM₀.ne']
  have ht1 : |∫ s in a q..a p, G (q, s)| < ε / 3 := hbound_seg (a q) (ha_mem q hq)
    (a p) (ha_mem p hp) <| by
      have := ha_c hq (hdist.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
      rwa [Real.dist_eq, abs_sub_comm] at this
  have ht3 : |∫ s in b p..b q, G (q, s)| < ε / 3 := hbound_seg (b p) (hb_mem p hp)
    (b q) (hb_mem q hq) <| by
      have := hb_c hq (hdist.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
      rwa [Real.dist_eq] at this
  have ht2 : |∫ s in a p..b p, (G (q, s) - G (p, s))| < ε / 3 := by
    have hle :
        |∫ s in a p..b p, (G (q, s) - G (p, s))| ≤ (ε / (3 * (ker.δ + 1))) * |b p - a p| := by
      simpa [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_of_norm_le_const
        (f := fun s ↦ G (q, s) - G (p, s)) (a := a p) (b := b p) (C := ε / (3 * (ker.δ + 1)))
        fun s hs ↦ by
          have hsI := (convex_Icc 0 ker.δ).ordConnected.uIcc_subset
            (ha_mem p hp) (hb_mem p hp) (Set.uIoc_subset_uIcc hs)
          have hd : dist (q, s) (p, s) < η₁ := by
            rw [Prod.dist_eq]
            exact max_lt (hdist.trans_le (min_le_left _ _)) (by simpa using hη₁)
          have hlt := hG_uc (q, s) ⟨hq, hsI⟩ (p, s) ⟨hp, hsI⟩ hd
          simpa [Real.dist_eq, Real.norm_eq_abs] using hlt.le
    have hlen : |b p - a p| ≤ ker.δ := by
      rw [abs_le]
      constructor <;> linarith [(ha_mem p hp).1, (ha_mem p hp).2, (hb_mem p hp).1, (hb_mem p hp).2]
    calc |∫ s in a p..b p, (G (q, s) - G (p, s))|
        ≤ (ε / (3 * (ker.δ + 1))) * ker.δ :=
          hle.trans (mul_le_mul_of_nonneg_left hlen (by positivity))
      _ < (ε / (3 * (ker.δ + 1))) * (ker.δ + 1) :=
          mul_lt_mul_of_pos_left (by linarith) (by positivity)
      _ = ε / 3 := by field_simp [hL.ne']
  rw [Real.dist_eq, hsplit]
  have h1 := abs_add_le
    ((∫ s in a q..a p, G (q, s)) + ∫ s in a p..b p, (G (q, s) - G (p, s)))
    (∫ s in b p..b q, G (q, s))
  have h2 := abs_add_le (∫ s in a q..a p, G (q, s)) (∫ s in a p..b p, (G (q, s) - G (p, s)))
  linarith

private lemma intervalIntegrable_charPlus_comp {F : ℝ × ℝ → ℝ}
    (hF : ContinuousOn F ker.omegaSq) {p : ℝ × ℝ} (hp : p ∈ ker.omegaSq) :
    IntervalIntegrable (fun s ↦ F (s, ker.charPlus s p.1 p.2)) volume
      (ker.tauOne p.1 p.2) p.1 := by
  have hτ₁_0 := ker.tauOne_nonneg hp.1 hp.2
  have hchar : ContinuousOn (fun s ↦ ker.charPlus s p.1 p.2) (Icc (ker.tauOne p.1 p.2) p.1) :=
    ker.continuousOn_charPlus.comp (continuous_const.prodMk continuous_id).continuousOn
      fun _ (hs : _ ∈ Icc (ker.tauOne p.1 p.2) p.1) ↦ ⟨hp, hτ₁_0.trans hs.1, hs.2.trans hp.1.2⟩
  have hcomp : ContinuousOn (fun s ↦ F (s, ker.charPlus s p.1 p.2))
      (Icc (ker.tauOne p.1 p.2) p.1) :=
    hF.comp (continuousOn_id.prodMk hchar) fun _ (hs : _ ∈ Icc (ker.tauOne p.1 p.2) p.1) ↦
      ⟨⟨hτ₁_0.trans hs.1, hs.2.trans hp.1.2⟩, ker.charPlus_mem_Icc hp.1 hp.2 hs⟩
  exact hcomp.intervalIntegrable_of_Icc (ker.tauOne_le hp.1 hp.2)

private lemma integral_linear_cubic_bound {a b L : ℝ} :
    (∫ s in a..b, ((L / 2) * s + (3 / 2) * ker.K * L * s ^ 3)) =
      (L / 4) * (b ^ 2 - a ^ 2) + (3 / 8) * ker.K * L * (b ^ 4 - a ^ 4) := by
  have h1 : IntervalIntegrable (fun s : ℝ ↦ (L / 2) * s) volume a b :=
    (continuous_const.mul continuous_id).intervalIntegrable a b
  have h2 : IntervalIntegrable (fun s : ℝ ↦ (3 / 2) * ker.K * L * s ^ 3) volume a b :=
    (continuous_const.mul (continuous_pow 3)).intervalIntegrable a b
  rw [intervalIntegral.integral_add h1 h2, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_id, integral_pow]
  ring

private lemma abs_linear_diff_bound {s c₁ c₂ d w L : ℝ}
    (hs : 0 ≤ s) (hc₁ : |c₁| ≤ ker.K / 2) (hc₂ : |c₂| ≤ ker.K)
    (hd : |d| ≤ L * s ^ 2) (hw : |w| ≤ L * s ^ 2) :
    |d / (2 * s) + c₁ * d * s - c₂ * w * s| ≤ (L / 2) * s + (3 / 2) * ker.K * L * s ^ 3 := by
  have hK := ker.hK_pos.le
  have ht1 : |d / (2 * s)| ≤ (L / 2) * s := by
    rcases eq_or_lt_of_le hs with rfl | hspos
    · simp
    · rw [abs_div, abs_of_pos (by positivity : 0 < 2 * s)]
      calc |d| / (2 * s) ≤ (L * s ^ 2) / (2 * s) :=
            div_le_div_of_nonneg_right hd (by positivity)
        _ = (L / 2) * s := by field_simp [hspos.ne']
  have ht2 : |c₁ * d * s| ≤ (ker.K / 2) * L * s ^ 3 := by
    rw [abs_mul, abs_mul, abs_of_nonneg hs]
    have hmul : |c₁| * |d| ≤ (ker.K / 2) * (L * s ^ 2) :=
      mul_le_mul hc₁ hd (abs_nonneg _) (by linarith)
    nlinarith [mul_le_mul_of_nonneg_right hmul hs]
  have ht3 : |c₂ * w * s| ≤ ker.K * L * s ^ 3 := by
    rw [abs_mul, abs_mul, abs_of_nonneg hs]
    have hmul : |c₂| * |w| ≤ ker.K * (L * s ^ 2) := mul_le_mul hc₂ hw (abs_nonneg _) hK
    nlinarith [mul_le_mul_of_nonneg_right hmul hs]
  have h1 := abs_sub (d / (2 * s) + c₁ * d * s) (c₂ * w * s)
  have h2 := abs_add_le (d / (2 * s)) (c₁ * d * s)
  linarith

end KernelHelpers

section PicardSystem

variable (ker : SingularHyperbolicKernel) (frc : SingularIntegralForcing ker)

/-- Integrand of the `U`-component in the singular characteristic integral system. -/
def integrandU (U V : ℝ × ℝ → ℝ) (s χ : ℝ) : ℝ :=
  (U (s, χ) - V (s, χ)) / (2 * s) + ker.c₁ s * (U (s, χ) - V (s, χ)) * s -
    ker.c₂ s * U (s, χ) * s + frc.E₁ (s, χ) * s

/-- Integrand of the `V`-component in the singular characteristic integral system. -/
def integrandV (U V : ℝ × ℝ → ℝ) (s χ : ℝ) : ℝ :=
  (V (s, χ) - U (s, χ)) / (2 * s) + ker.c₁ s * (V (s, χ) - U (s, χ)) * s -
    ker.c₂ s * V (s, χ) * s + frc.E₂ (s, χ) * s

/-- Integral operator for the `V`-component along the horizontal characteristic `C₋`. -/
def opV (U V : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..p.1, integrandV ker frc U V s p.2

/-- Integral operator for the `U`-component along the positive characteristic `C₊`. -/
def opU (U V : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  frc.b (ker.tauOne p.1 p.2) +
    ∫ s in ker.tauOne p.1 p.2..p.1, integrandU ker frc U V s (ker.charPlus s p.1 p.2)

theorem integrandU_def (U V : ℝ × ℝ → ℝ) (s χ : ℝ) : integrandU ker frc U V s χ =
    (U (s, χ) - V (s, χ)) / (2 * s) + ker.c₁ s * (U (s, χ) - V (s, χ)) * s -
      ker.c₂ s * U (s, χ) * s + frc.E₁ (s, χ) * s := rfl
theorem integrandV_def (U V : ℝ × ℝ → ℝ) (s χ : ℝ) : integrandV ker frc U V s χ =
    (V (s, χ) - U (s, χ)) / (2 * s) + ker.c₁ s * (V (s, χ) - U (s, χ)) * s -
      ker.c₂ s * V (s, χ) * s + frc.E₂ (s, χ) * s := rfl
theorem opV_def (U V : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    opV ker frc U V p = ∫ s in (0 : ℝ)..p.1, integrandV ker frc U V s p.2 := rfl
theorem opU_def (U V : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : opU ker frc U V p =
    frc.b (ker.tauOne p.1 p.2) +
      ∫ s in ker.tauOne p.1 p.2..p.1, integrandU ker frc U V s (ker.charPlus s p.1 p.2) := rfl

/-- Branch identity for `opU` when `ζ ≥ barChi τ`. -/
theorem opU_of_ge_barChi (U V : ℝ × ℝ → ℝ) {p : ℝ × ℝ} (h : ker.barChi p.1 ≤ p.2) :
    opU ker frc U V p =
      ∫ s in (0 : ℝ)..p.1, integrandU ker frc U V s (ker.charPlus s p.1 p.2) := by
  simp only [opU, ker.tauOne_eq_zero_of_ge h, frc.b_zero, zero_add]

/-- Branch identity for `opU` when `ζ < barChi τ`. -/
theorem opU_of_lt_barChi (U V : ℝ × ℝ → ℝ) {p : ℝ × ℝ} (h : p.2 < ker.barChi p.1) :
    opU ker frc U V p =
      frc.b (ker.invBarChi (ker.barChi p.1 - p.2)) +
        ∫ s in ker.invBarChi (ker.barChi p.1 - p.2)..p.1,
          integrandU ker frc U V s (ker.charPlus s p.1 p.2) := by
  simp only [opU, ker.tauOne_of_lt_barChi h]

/-- Vanishing of `opV` on the sonic line `τ = 0`. -/
theorem opV_zero_fst (U V : ℝ × ℝ → ℝ) (ζ : ℝ) : opV ker frc U V (0, ζ) = 0 :=
  intervalIntegral.integral_same

/-- Vanishing of `opU` on the sonic line `τ = 0` for `ζ ≥ 0`. -/
theorem opU_zero_fst (U V : ℝ × ℝ → ℝ) {ζ : ℝ} (hζ : 0 ≤ ζ) : opU ker frc U V (0, ζ) = 0 := by
  rw [opU_of_ge_barChi ker frc U V (by simpa [ker.barChi_zero] using hζ),
    intervalIntegral.integral_same]

/-- Boundary trace `opU U V (τ, 0) = b τ` along `ζ = 0`. -/
theorem opU_zero_snd (U V : ℝ × ℝ → ℝ) {τ : ℝ} (hτ : τ ∈ Icc 0 ker.δ) :
    opU ker frc U V (τ, 0) = frc.b τ := by
  simp only [opU, ker.tauOne_zero_right hτ, intervalIntegral.integral_same, add_zero]

/-- Picard iterate pair `(U^{(k)}, V^{(k)})` starting from `(0, 0)`. -/
def picardIter : ℕ → (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ)
  | 0 => (0, 0)
  | k + 1 =>
    (opU ker frc (picardIter k).1 (picardIter k).2,
      opV ker frc (picardIter k).1 (picardIter k).2)

/-- First component `U^{(k)}` of the `k`-th Picard iterate. -/
def picardU (k : ℕ) : ℝ × ℝ → ℝ := (picardIter ker frc k).1

/-- Second component `V^{(k)}` of the `k`-th Picard iterate. -/
def picardV (k : ℕ) : ℝ × ℝ → ℝ := (picardIter ker frc k).2

@[simp]
theorem picardU_zero (p : ℝ × ℝ) : picardU ker frc 0 p = 0 := rfl

@[simp]
theorem picardV_zero (p : ℝ × ℝ) : picardV ker frc 0 p = 0 := rfl

/-- Recurrence identity for `picardU`. -/
theorem picardU_succ (k : ℕ) (p : ℝ × ℝ) :
    picardU ker frc (k + 1) p = opU ker frc (picardU ker frc k) (picardV ker frc k) p := rfl

/-- Recurrence identity for `picardV`. -/
theorem picardV_succ (k : ℕ) (p : ℝ × ℝ) :
    picardV ker frc (k + 1) p = opV ker frc (picardU ker frc k) (picardV ker frc k) p := rfl

/-- Explicit formula for `picardV 1`. -/
theorem picardV_one (p : ℝ × ℝ) :
    picardV ker frc 1 p = ∫ s in (0 : ℝ)..p.1, frc.E₂ (s, p.2) * s := by
  simp [picardV_succ, opV, integrandV]

/-- Explicit formula for `picardU 1`. -/
theorem picardU_one (p : ℝ × ℝ) :
    picardU ker frc 1 p =
      frc.b (ker.tauOne p.1 p.2) +
        ∫ s in ker.tauOne p.1 p.2..p.1, frc.E₁ (s, ker.charPlus s p.1 p.2) * s := by
  simp [picardU_succ, opU, integrandU]

/-! ### 3. Continuity Preservation of the Singular Integral Operator -/

private lemma continuousOn_integrand_aux {W Z E : ℝ × ℝ → ℝ}
    (hW : ContinuousOn W ker.omegaSq) (hZ : ContinuousOn Z ker.omegaSq)
    (hE : ContinuousOn E ker.omegaSq)
    (hD : ∃ C ≥ 0, ∀ p ∈ ker.omegaSq, |W p| ≤ C * p.1 ^ 2) :
    ContinuousOn (fun p : ℝ × ℝ ↦
      W p / (2 * p.1) + ker.c₁ p.1 * W p * p.1 - ker.c₂ p.1 * Z p * p.1 + E p * p.1)
      ker.omegaSq := by
  have hc₁ := ker.c₁_cont.comp continuous_fst.continuousOn (fun _ (hp : _ ∈ ker.omegaSq) ↦ hp.1)
  have hc₂ := ker.c₂_cont.comp continuous_fst.continuousOn (fun _ (hp : _ ∈ ker.omegaSq) ↦ hp.1)
  exact (((continuousOn_div_two_mul_fst ker hW hD).add
    ((hc₁.mul hW).mul continuous_fst.continuousOn)).sub
    ((hc₂.mul hZ).mul continuous_fst.continuousOn)).add (hE.mul continuous_fst.continuousOn)

/-- Joint continuity of `integrandU` on `ker.omegaSq` for quadratically matched inputs. -/
theorem continuousOn_integrandU {U V : ℝ × ℝ → ℝ}
    (hU : ContinuousOn U ker.omegaSq) (hV : ContinuousOn V ker.omegaSq)
    (hD : ∃ C ≥ 0, ∀ p ∈ ker.omegaSq, |U p - V p| ≤ C * p.1 ^ 2) :
    ContinuousOn (fun p : ℝ × ℝ ↦ integrandU ker frc U V p.1 p.2) ker.omegaSq :=
  continuousOn_integrand_aux ker (hU.sub hV) hU frc.E₁_cont hD

/-- Joint continuity of `integrandV` on `ker.omegaSq` for quadratically matched inputs. -/
theorem continuousOn_integrandV {U V : ℝ × ℝ → ℝ}
    (hU : ContinuousOn U ker.omegaSq) (hV : ContinuousOn V ker.omegaSq)
    (hD : ∃ C ≥ 0, ∀ p ∈ ker.omegaSq, |U p - V p| ≤ C * p.1 ^ 2) :
    ContinuousOn (fun p : ℝ × ℝ ↦ integrandV ker frc U V p.1 p.2) ker.omegaSq := by
  obtain ⟨C, hC, h⟩ := hD
  exact continuousOn_integrand_aux ker (hV.sub hU) hV frc.E₂_cont
    ⟨C, hC, fun p hp ↦ by rw [abs_sub_comm]; exact h p hp⟩

/-- Continuity preservation of `opV` on `ker.omegaSq`. -/
theorem continuousOn_opV {U V : ℝ × ℝ → ℝ}
    (hU : ContinuousOn U ker.omegaSq) (hV : ContinuousOn V ker.omegaSq)
    (hD : ∃ C ≥ 0, ∀ p ∈ ker.omegaSq, |U p - V p| ≤ C * p.1 ^ 2) :
    ContinuousOn (opV ker frc U V) ker.omegaSq := by
  have hG : ContinuousOn (fun q : (ℝ × ℝ) × ℝ ↦ integrandV ker frc U V q.2 q.1.2)
      (ker.omegaSq ×ˢ Icc 0 ker.δ) :=
    (continuousOn_integrandV ker frc hU hV hD).comp
      (continuous_snd.prodMk (continuous_snd.comp continuous_fst)).continuousOn
      fun _ hq ↦ ⟨hq.2, hq.1.2⟩
  exact continuousOn_moving_intervalIntegral ker hG continuousOn_const continuous_fst.continuousOn
    (fun _ _ ↦ ⟨le_rfl, ker.hδ_pos.le⟩) (fun _ hp ↦ hp.1)

/-- Continuity preservation of `opU` on `ker.omegaSq`. -/
theorem continuousOn_opU {U V : ℝ × ℝ → ℝ}
    (hU : ContinuousOn U ker.omegaSq) (hV : ContinuousOn V ker.omegaSq)
    (hD : ∃ C ≥ 0, ∀ p ∈ ker.omegaSq, |U p - V p| ≤ C * p.1 ^ 2) :
    ContinuousOn (opU ker frc U V) ker.omegaSq := by
  let clamp : ℝ → ℝ := fun χ ↦ max 0 (min ker.δ χ)
  have hclamp_cont : Continuous clamp := continuous_const.max (continuous_const.min continuous_id)
  have hclamp_mem : ∀ χ, clamp χ ∈ Icc 0 ker.δ := fun _ ↦
    ⟨le_max_left _ _, max_le ker.hδ_pos.le (min_le_left _ _)⟩
  have hG : ContinuousOn
      (fun q : (ℝ × ℝ) × ℝ ↦ integrandU ker frc U V q.2 (clamp (ker.charPlus q.2 q.1.1 q.1.2)))
      (ker.omegaSq ×ˢ Icc 0 ker.δ) :=
    (continuousOn_integrandU ker frc hU hV hD).comp
      (continuous_snd.continuousOn.prodMk (hclamp_cont.comp_continuousOn ker.continuousOn_charPlus))
      fun _ hq ↦ ⟨hq.2, hclamp_mem _⟩
  have hint := continuousOn_moving_intervalIntegral ker hG ker.continuousOn_tauOne
    continuous_fst.continuousOn (fun p hp ↦ ker.tauOne_mem hp.1 hp.2) (fun _ hp ↦ hp.1)
  have hb := frc.b_cont.comp ker.continuousOn_tauOne (fun p hp ↦ ker.tauOne_mem hp.1 hp.2)
  refine (hb.add hint).congr fun p hp ↦ ?_
  unfold opU; congr 1
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [Set.uIcc_of_le (ker.tauOne_le hp.1 hp.2)] at hs
  have hχ := ker.charPlus_mem_Icc hp.1 hp.2 hs
  dsimp [clamp]; rw [min_eq_right hχ.2, max_eq_right hχ.1]

/-! ### 4. Contraction Estimates and Geometric Iteration Bounds -/

private lemma op_sub_bound_sharp {U₁ V₁ U₂ V₂ : ℝ × ℝ → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hU₁ : ContinuousOn U₁ ker.omegaSq) (hV₁ : ContinuousOn V₁ ker.omegaSq)
    (hD₁ : ∃ C ≥ 0, ∀ p ∈ ker.omegaSq, |U₁ p - V₁ p| ≤ C * p.1 ^ 2)
    (hU₂ : ContinuousOn U₂ ker.omegaSq) (hV₂ : ContinuousOn V₂ ker.omegaSq)
    (hD₂ : ∃ C ≥ 0, ∀ p ∈ ker.omegaSq, |U₂ p - V₂ p| ≤ C * p.1 ^ 2)
    (hbound : ∀ p ∈ ker.omegaSq,
      |U₁ p - U₂ p| ≤ L * p.1 ^ 2 ∧
      |V₁ p - V₂ p| ≤ L * p.1 ^ 2 ∧
      |(U₁ p - V₁ p) - (U₂ p - V₂ p)| ≤ L * p.1 ^ 2)
    {p : ℝ × ℝ} (hp : p ∈ ker.omegaSq) :
    |opV ker frc U₁ V₁ p - opV ker frc U₂ V₂ p| ≤ (9 / 32 : ℝ) * L * p.1 ^ 2 ∧
    |opU ker frc U₁ V₁ p - opU ker frc U₂ V₂ p| ≤ (9 / 32 : ℝ) * L * p.1 ^ 2 ∧
    |(opU ker frc U₁ V₁ p - opV ker frc U₁ V₁ p) -
      (opU ker frc U₂ V₂ p - opV ker frc U₂ V₂ p)| ≤ (9 / 16 : ℝ) * L * p.1 ^ 2 := by
  let τ := p.1; let ζ := p.2; let τ₁ := ker.tauOne τ ζ
  have hτ : τ ∈ Icc 0 ker.δ := hp.1
  have hζ : ζ ∈ Icc 0 ker.δ := hp.2
  have hτ₁_0 : 0 ≤ τ₁ := ker.tauOne_nonneg hτ hζ
  have hτ₁_le : τ₁ ≤ τ := ker.tauOne_le hτ hζ
  have hKτ : ker.K * τ ^ 4 ≤ (1 / 12) * τ ^ 2 := by
    have hKδ : ker.K * ker.δ ^ 2 ≤ 1 / 12 := by linarith [ker.hδ_small]
    have hτ_sq : τ ^ 2 ≤ ker.δ ^ 2 := sq_le_sq' (by linarith [hτ.1, ker.hδ_pos]) hτ.2
    calc ker.K * τ ^ 4 = (ker.K * τ ^ 2) * τ ^ 2 := by ring
      _ ≤ (ker.K * ker.δ ^ 2) * τ ^ 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hτ_sq ker.hK_pos.le) (sq_nonneg _)
      _ ≤ (1 / 12) * τ ^ 2 := mul_le_mul_of_nonneg_right hKδ (sq_nonneg _)
  have hIV₁ := continuousOn_integrandV ker frc hU₁ hV₁ hD₁
  have hIV₂ := continuousOn_integrandV ker frc hU₂ hV₂ hD₂
  have hIntV : ∀ a b, a ∈ Icc 0 ker.δ → b ∈ Icc 0 ker.δ →
      IntervalIntegrable (fun s ↦ integrandV ker frc U₁ V₁ s ζ) volume a b ∧
      IntervalIntegrable (fun s ↦ integrandV ker frc U₂ V₂ s ζ) volume a b := fun a b ha hb ↦
    ⟨(hIV₁.comp (continuous_id.prodMk continuous_const).continuousOn fun _ hs ↦
        ⟨(convex_Icc 0 ker.δ).ordConnected.uIcc_subset ha hb hs, hζ⟩).intervalIntegrable,
      (hIV₂.comp (continuous_id.prodMk continuous_const).continuousOn fun _ hs ↦
        ⟨(convex_Icc 0 ker.δ).ordConnected.uIcc_subset ha hb hs, hζ⟩).intervalIntegrable⟩
  have hIntU₁ :=
    intervalIntegrable_charPlus_comp ker (continuousOn_integrandU ker frc hU₁ hV₁ hD₁) hp
  have hIntU₂ :=
    intervalIntegrable_charPlus_comp ker (continuousOn_integrandU ker frc hU₂ hV₂ hD₂) hp
  have hIntMaj : ∀ a b, IntervalIntegrable
      (fun s : ℝ ↦ (L / 2) * s + (3 / 2) * ker.K * L * s ^ 3) volume a b := fun a b ↦
    ((continuous_const.mul continuous_id).add
      (continuous_const.mul (continuous_pow 3))).intervalIntegrable a b
  have hV_seg : ∀ a b, 0 ≤ a → a ≤ b → b ≤ ker.δ →
      |∫ s in a..b, (integrandV ker frc U₁ V₁ s ζ - integrandV ker frc U₂ V₂ s ζ)| ≤
        (L / 4) * (b ^ 2 - a ^ 2) + (3 / 8) * ker.K * L * (b ^ 4 - a ^ 4) := by
    intro a b ha hab hb
    have hI := hIntV a b ⟨ha, hab.trans hb⟩ ⟨ha.trans hab, hb⟩
    calc |∫ s in a..b, (integrandV ker frc U₁ V₁ s ζ - integrandV ker frc U₂ V₂ s ζ)|
        ≤ ∫ s in a..b, |integrandV ker frc U₁ V₁ s ζ - integrandV ker frc U₂ V₂ s ζ| :=
          intervalIntegral.abs_integral_le_integral_abs hab
      _ ≤ ∫ s in a..b, ((L / 2) * s + (3 / 2) * ker.K * L * s ^ 3) := by
          refine intervalIntegral.integral_mono_on hab (hI.1.sub hI.2).abs (hIntMaj a b)
            fun s hs ↦ ?_
          have hsI : s ∈ Icc 0 ker.δ := ⟨ha.trans hs.1, hs.2.trans hb⟩
          have hb' := hbound (s, ζ) ⟨hsI, hζ⟩
          have heq : integrandV ker frc U₁ V₁ s ζ - integrandV ker frc U₂ V₂ s ζ =
              (-((U₁ (s, ζ) - V₁ (s, ζ)) - (U₂ (s, ζ) - V₂ (s, ζ)))) / (2 * s) +
              ker.c₁ s * (-((U₁ (s, ζ) - V₁ (s, ζ)) - (U₂ (s, ζ) - V₂ (s, ζ)))) * s -
              ker.c₂ s * (V₁ (s, ζ) - V₂ (s, ζ)) * s := by unfold integrandV; ring
          rw [heq]
          exact abs_linear_diff_bound ker hsI.1 (ker.c₁_bound s hsI) (ker.c₂_bound s hsI)
            (by rw [abs_neg]; exact hb'.2.2) hb'.2.1
      _ = (L / 4) * (b ^ 2 - a ^ 2) + (3 / 8) * ker.K * L * (b ^ 4 - a ^ 4) :=
          integral_linear_cubic_bound ker
  have hU_seg :
      |∫ s in τ₁..τ, (integrandU ker frc U₁ V₁ s (ker.charPlus s τ ζ) -
          integrandU ker frc U₂ V₂ s (ker.charPlus s τ ζ))| ≤
        (L / 4) * (τ ^ 2 - τ₁ ^ 2) + (3 / 8) * ker.K * L * (τ ^ 4 - τ₁ ^ 4) := by
    calc |∫ s in τ₁..τ, (integrandU ker frc U₁ V₁ s (ker.charPlus s τ ζ) -
            integrandU ker frc U₂ V₂ s (ker.charPlus s τ ζ))|
        ≤ ∫ s in τ₁..τ, |integrandU ker frc U₁ V₁ s (ker.charPlus s τ ζ) -
            integrandU ker frc U₂ V₂ s (ker.charPlus s τ ζ)| :=
          intervalIntegral.abs_integral_le_integral_abs hτ₁_le
      _ ≤ ∫ s in τ₁..τ, ((L / 2) * s + (3 / 2) * ker.K * L * s ^ 3) := by
          refine intervalIntegral.integral_mono_on hτ₁_le (hIntU₁.sub hIntU₂).abs (hIntMaj τ₁ τ)
            fun s hs ↦ ?_
          have hsI : s ∈ Icc 0 ker.δ := ⟨hτ₁_0.trans hs.1, hs.2.trans hτ.2⟩
          have hb' := hbound (s, ker.charPlus s τ ζ) ⟨hsI, ker.charPlus_mem_Icc hτ hζ hs⟩
          have heq : integrandU ker frc U₁ V₁ s (ker.charPlus s τ ζ) -
              integrandU ker frc U₂ V₂ s (ker.charPlus s τ ζ) =
              ((U₁ (s, ker.charPlus s τ ζ) - V₁ (s, ker.charPlus s τ ζ)) -
                (U₂ (s, ker.charPlus s τ ζ) - V₂ (s, ker.charPlus s τ ζ))) / (2 * s) +
              ker.c₁ s * ((U₁ (s, ker.charPlus s τ ζ) - V₁ (s, ker.charPlus s τ ζ)) -
                (U₂ (s, ker.charPlus s τ ζ) - V₂ (s, ker.charPlus s τ ζ))) * s -
              ker.c₂ s * (U₁ (s, ker.charPlus s τ ζ) - U₂ (s, ker.charPlus s τ ζ)) * s := by
            unfold integrandU; ring
          rw [heq]
          exact abs_linear_diff_bound ker hsI.1 (ker.c₁_bound s hsI) (ker.c₂_bound s hsI)
            hb'.2.2 hb'.1
      _ = (L / 4) * (τ ^ 2 - τ₁ ^ 2) + (3 / 8) * ker.K * L * (τ ^ 4 - τ₁ ^ 4) :=
          integral_linear_cubic_bound ker
  have hI0 := hIntV 0 τ ⟨le_rfl, ker.hδ_pos.le⟩ hτ
  have hV_eq : opV ker frc U₁ V₁ p - opV ker frc U₂ V₂ p =
      ∫ s in (0 : ℝ)..τ, (integrandV ker frc U₁ V₁ s ζ - integrandV ker frc U₂ V₂ s ζ) := by
    unfold opV; rw [← intervalIntegral.integral_sub hI0.1 hI0.2]
  have hU_eq : opU ker frc U₁ V₁ p - opU ker frc U₂ V₂ p =
      ∫ s in τ₁..τ, (integrandU ker frc U₁ V₁ s (ker.charPlus s τ ζ) -
        integrandU ker frc U₂ V₂ s (ker.charPlus s τ ζ)) := by
    unfold opU; rw [add_sub_add_left_eq_sub, ← intervalIntegral.integral_sub hIntU₁ hIntU₂]
  have hKLτ := mul_le_mul_of_nonneg_left hKτ hL
  have hKL : 0 ≤ ker.K * L := mul_nonneg ker.hK_pos.le hL
  have hτ₁_sq : 0 ≤ τ₁ ^ 2 := sq_nonneg τ₁
  have hτ₁_q4 : 0 ≤ τ₁ ^ 4 := by positivity
  refine ⟨?_, ?_, ?_⟩
  · rw [hV_eq]
    have h1 := hV_seg 0 τ le_rfl hτ.1 hτ.2
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero] at h1
    nlinarith
  · rw [hU_eq]; nlinarith
  · have hrearr : (opU ker frc U₁ V₁ p - opV ker frc U₁ V₁ p) -
        (opU ker frc U₂ V₂ p - opV ker frc U₂ V₂ p) =
        (opU ker frc U₁ V₁ p - opU ker frc U₂ V₂ p) -
        (opV ker frc U₁ V₁ p - opV ker frc U₂ V₂ p) := by ring
    rw [hrearr, hU_eq, hV_eq]
    have hI1 := hIntV 0 τ₁ ⟨le_rfl, ker.hδ_pos.le⟩ (ker.tauOne_mem hτ hζ)
    have hI2 := hIntV τ₁ τ (ker.tauOne_mem hτ hζ) hτ
    rw [← intervalIntegral.integral_add_adjacent_intervals (hI1.1.sub hI1.2) (hI2.1.sub hI2.2)]
    have hV1 := hV_seg 0 τ₁ le_rfl hτ₁_0 (ker.tauOne_mem hτ hζ).2
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero] at hV1
    have hV2 := hV_seg τ₁ τ hτ₁_0 hτ₁_le hτ.2
    have htri1 := abs_sub
      (∫ s in τ₁..τ, (integrandU ker frc U₁ V₁ s (ker.charPlus s τ ζ) -
        integrandU ker frc U₂ V₂ s (ker.charPlus s τ ζ)))
      ((∫ s in (0 : ℝ)..τ₁, (integrandV ker frc U₁ V₁ s ζ - integrandV ker frc U₂ V₂ s ζ)) +
        (∫ s in τ₁..τ, (integrandV ker frc U₁ V₁ s ζ - integrandV ker frc U₂ V₂ s ζ)))
    have htri2 := abs_add_le
      (∫ s in (0 : ℝ)..τ₁, (integrandV ker frc U₁ V₁ s ζ - integrandV ker frc U₂ V₂ s ζ))
      (∫ s in τ₁..τ, (integrandV ker frc U₁ V₁ s ζ - integrandV ker frc U₂ V₂ s ζ))
    nlinarith

/-- One-step homogeneous contraction bound with factor `2 / 3` for the integral operator. -/
theorem op_sub_bound {U₁ V₁ U₂ V₂ : ℝ × ℝ → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hU₁ : ContinuousOn U₁ ker.omegaSq) (hV₁ : ContinuousOn V₁ ker.omegaSq)
    (hD₁ : ∃ C ≥ 0, ∀ p ∈ ker.omegaSq, |U₁ p - V₁ p| ≤ C * p.1 ^ 2)
    (hU₂ : ContinuousOn U₂ ker.omegaSq) (hV₂ : ContinuousOn V₂ ker.omegaSq)
    (hD₂ : ∃ C ≥ 0, ∀ p ∈ ker.omegaSq, |U₂ p - V₂ p| ≤ C * p.1 ^ 2)
    (hbound : ∀ p ∈ ker.omegaSq,
      |U₁ p - U₂ p| ≤ L * p.1 ^ 2 ∧
      |V₁ p - V₂ p| ≤ L * p.1 ^ 2 ∧
      |(U₁ p - V₁ p) - (U₂ p - V₂ p)| ≤ L * p.1 ^ 2)
    {p : ℝ × ℝ} (hp : p ∈ ker.omegaSq) :
    |opV ker frc U₁ V₁ p - opV ker frc U₂ V₂ p| ≤ (2 / 3 : ℝ) * L * p.1 ^ 2 ∧
    |opU ker frc U₁ V₁ p - opU ker frc U₂ V₂ p| ≤ (2 / 3 : ℝ) * L * p.1 ^ 2 ∧
    |(opU ker frc U₁ V₁ p - opV ker frc U₁ V₁ p) -
      (opU ker frc U₂ V₂ p - opV ker frc U₂ V₂ p)| ≤ (2 / 3 : ℝ) * L * p.1 ^ 2 := by
  obtain ⟨hV, hU, hD⟩ := op_sub_bound_sharp ker frc hL hU₁ hV₁ hD₁ hU₂ hV₂ hD₂ hbound hp
  have hnn : 0 ≤ L * p.1 ^ 2 := mul_nonneg hL (sq_nonneg _)
  exact ⟨by linarith, by linarith, by linarith⟩

/-- Sharp `k = 1` base-case bounds for `(picardU 1, picardV 1)` on `ker.omegaSq`. -/
theorem picardIter_one_bound {p : ℝ × ℝ} (hp : p ∈ ker.omegaSq) :
    |picardV ker frc 1 p| ≤ frc.M * p.1 ^ 2 / 2 ∧
    |picardU ker frc 1 p| ≤ frc.M * p.1 ^ 2 ∧
    |picardU ker frc 1 p - picardV ker frc 1 p| ≤
      (1 + frc.Cdiff * ker.δ / 2) * frc.M * p.1 ^ 2 := by
  let τ := p.1; let ζ := p.2; let τ₁ := ker.tauOne τ ζ
  have hτ : τ ∈ Icc 0 ker.δ := hp.1
  have hζ : ζ ∈ Icc 0 ker.δ := hp.2
  have hτ₁_0 : 0 ≤ τ₁ := ker.tauOne_nonneg hτ hζ
  have hτ₁_le : τ₁ ≤ τ := ker.tauOne_le hτ hζ
  have hτ₁_mem : τ₁ ∈ Icc 0 ker.δ := ker.tauOne_mem hτ hζ
  have hIntE₂ : ∀ a b, a ∈ Icc 0 ker.δ → b ∈ Icc 0 ker.δ →
      IntervalIntegrable (fun s ↦ frc.E₂ (s, ζ) * s) volume a b := fun a b ha hb ↦
    ((frc.E₂_cont.comp (continuous_id.prodMk continuous_const).continuousOn fun _ hs ↦
      ⟨(convex_Icc 0 ker.δ).ordConnected.uIcc_subset ha hb hs, hζ⟩).mul
        continuousOn_id).intervalIntegrable
  have hIntE₁ : IntervalIntegrable (fun s ↦ frc.E₁ (s, ker.charPlus s τ ζ) * s) volume τ₁ τ :=
    intervalIntegrable_charPlus_comp ker (frc.E₁_cont.mul continuous_fst.continuousOn) hp
  have hIntMs : ∀ a b : ℝ, IntervalIntegrable (fun s : ℝ ↦ frc.M * s) volume a b := fun a b ↦
    (continuous_const.mul continuous_id).intervalIntegrable a b
  have hE₂_seg : ∀ b, b ∈ Icc 0 ker.δ →
      |∫ s in (0 : ℝ)..b, frc.E₂ (s, ζ) * s| ≤ frc.M * b ^ 2 / 2 := fun b hb ↦ by
    calc |∫ s in (0 : ℝ)..b, frc.E₂ (s, ζ) * s|
        ≤ ∫ s in (0 : ℝ)..b, |frc.E₂ (s, ζ) * s| :=
          intervalIntegral.abs_integral_le_integral_abs hb.1
      _ ≤ ∫ s in (0 : ℝ)..b, frc.M * s :=
          intervalIntegral.integral_mono_on hb.1
            (hIntE₂ 0 b ⟨le_rfl, ker.hδ_pos.le⟩ hb).abs (hIntMs 0 b) fun s hs ↦ by
              rw [abs_mul, abs_of_nonneg hs.1]
              exact mul_le_mul_of_nonneg_right
                (frc.E₂_bound (s, ζ) ⟨⟨hs.1, hs.2.trans hb.2⟩, hζ⟩) hs.1
      _ = frc.M * b ^ 2 / 2 := by rw [intervalIntegral.integral_const_mul, integral_id]; ring
  refine ⟨by rw [picardV_one]; exact hE₂_seg τ hτ, ?_, ?_⟩
  · rw [picardU_one]
    have hI : |∫ s in τ₁..τ, frc.E₁ (s, ker.charPlus s τ ζ) * s| ≤ frc.M * (τ ^ 2 - τ₁ ^ 2) / 2 :=
      calc |∫ s in τ₁..τ, frc.E₁ (s, ker.charPlus s τ ζ) * s|
          ≤ ∫ s in τ₁..τ, |frc.E₁ (s, ker.charPlus s τ ζ) * s| :=
            intervalIntegral.abs_integral_le_integral_abs hτ₁_le
        _ ≤ ∫ s in τ₁..τ, frc.M * s :=
            intervalIntegral.integral_mono_on hτ₁_le hIntE₁.abs (hIntMs τ₁ τ) fun s hs ↦ by
              have hs0 := hτ₁_0.trans hs.1
              rw [abs_mul, abs_of_nonneg hs0]
              exact mul_le_mul_of_nonneg_right
                (frc.E₁_bound _ ⟨⟨hs0, hs.2.trans hτ.2⟩, ker.charPlus_mem_Icc hτ hζ hs⟩) hs0
        _ = frc.M * (τ ^ 2 - τ₁ ^ 2) / 2 := by
            rw [intervalIntegral.integral_const_mul, integral_id]; ring
    have hb := frc.b_bound τ₁ hτ₁_mem
    have htri := abs_add_le (frc.b τ₁) (∫ s in τ₁..τ, frc.E₁ (s, ker.charPlus s τ ζ) * s)
    nlinarith [frc.hM_pos, sq_nonneg τ]
  · rw [picardU_one, picardV_one]
    have hsplit := (intervalIntegral.integral_add_adjacent_intervals
      (hIntE₂ 0 τ₁ ⟨le_rfl, ker.hδ_pos.le⟩ hτ₁_mem) (hIntE₂ τ₁ τ hτ₁_mem hτ)).symm
    have hsub := intervalIntegral.integral_sub hIntE₁ (hIntE₂ τ₁ τ hτ₁_mem hτ)
    have hsub' : (∫ s in τ₁..τ, (frc.E₁ (s, ker.charPlus s τ ζ) * s - frc.E₂ (s, ζ) * s)) =
        ∫ s in τ₁..τ, (frc.E₁ (s, ker.charPlus s τ ζ) - frc.E₂ (s, ζ)) * s := by
      congr 1; ext s; ring
    have heq :
        frc.b τ₁ + (∫ s in τ₁..τ, frc.E₁ (s, ker.charPlus s τ ζ) * s) -
          (∫ s in (0 : ℝ)..τ, frc.E₂ (s, ζ) * s) =
        frc.b τ₁ + (∫ s in τ₁..τ, (frc.E₁ (s, ker.charPlus s τ ζ) - frc.E₂ (s, ζ)) * s) -
          (∫ s in (0 : ℝ)..τ₁, frc.E₂ (s, ζ) * s) := by rw [hsplit]; linarith
    rw [heq]
    have hIntDiff : IntervalIntegrable
        (fun s ↦ (frc.E₁ (s, ker.charPlus s τ ζ) - frc.E₂ (s, ζ)) * s) volume τ₁ τ := by
      convert hIntE₁.sub (hIntE₂ τ₁ τ hτ₁_mem hτ) using 1; ext s; ring
    have hI1 : |∫ s in τ₁..τ, (frc.E₁ (s, ker.charPlus s τ ζ) - frc.E₂ (s, ζ)) * s| ≤
        (frc.Cdiff * frc.M * τ) * (τ ^ 2 - τ₁ ^ 2) / 2 :=
      calc |∫ s in τ₁..τ, (frc.E₁ (s, ker.charPlus s τ ζ) - frc.E₂ (s, ζ)) * s|
          ≤ ∫ s in τ₁..τ, |(frc.E₁ (s, ker.charPlus s τ ζ) - frc.E₂ (s, ζ)) * s| :=
            intervalIntegral.abs_integral_le_integral_abs hτ₁_le
        _ ≤ ∫ s in τ₁..τ, (frc.Cdiff * frc.M * τ) * s :=
            intervalIntegral.integral_mono_on hτ₁_le hIntDiff.abs
              ((continuous_const.mul continuous_id).intervalIntegrable τ₁ τ) fun s hs ↦ by
                have hs0 := hτ₁_0.trans hs.1
                rw [abs_mul, abs_of_nonneg hs0]
                exact mul_le_mul_of_nonneg_right (frc.E_diff_bound τ hτ ζ hζ s hs) hs0
        _ = (frc.Cdiff * frc.M * τ) * (τ ^ 2 - τ₁ ^ 2) / 2 := by
            rw [intervalIntegral.integral_const_mul, integral_id]; ring
    have hI2 := hE₂_seg τ₁ hτ₁_mem
    have hb := frc.b_bound τ₁ hτ₁_mem
    have hτ₁_sq : τ₁ ^ 2 ≤ τ ^ 2 := sq_le_sq' (by linarith) hτ₁_le
    have hCM : 0 ≤ frc.Cdiff * frc.M := mul_nonneg frc.hCdiff_nonneg frc.hM_pos.le
    have hI1' : (frc.Cdiff * frc.M * τ) * (τ ^ 2 - τ₁ ^ 2) / 2 ≤
        (frc.Cdiff * ker.δ / 2) * frc.M * τ ^ 2 := by
      have : τ * (τ ^ 2 - τ₁ ^ 2) ≤ ker.δ * τ ^ 2 := by nlinarith [hτ.1, hτ.2, sq_nonneg τ₁]
      nlinarith
    have htri := abs_sub
      (frc.b τ₁ + ∫ s in τ₁..τ, (frc.E₁ (s, ker.charPlus s τ ζ) - frc.E₂ (s, ζ)) * s)
      (∫ s in (0 : ℝ)..τ₁, frc.E₂ (s, ζ) * s)
    have htri2 := abs_add_le (frc.b τ₁)
      (∫ s in τ₁..τ, (frc.E₁ (s, ker.charPlus s τ ζ) - frc.E₂ (s, ζ)) * s)
    nlinarith [frc.hM_pos]

private lemma geom_partial_sum_succ (k : ℕ) :
    ∑ j ∈ Finset.range (k + 2), (2 / 3 : ℝ) ^ j =
      1 + (2 / 3 : ℝ) * ∑ j ∈ Finset.range (k + 1), (2 / 3 : ℝ) ^ j := by
  rw [Finset.sum_range_succ', Finset.mul_sum]
  simp only [pow_zero, add_comm (∑ _ ∈ _, _), pow_succ']

private lemma one_le_geom_partial_sum (k : ℕ) :
    (1 : ℝ) ≤ ∑ j ∈ Finset.range (k + 1), (2 / 3 : ℝ) ^ j := by
  rw [Finset.sum_range_succ']
  have hnn : 0 ≤ ∑ j ∈ Finset.range k, (2 / 3 : ℝ) ^ (j + 1) :=
    Finset.sum_nonneg fun _ _ ↦ by positivity
  simp only [pow_zero]; linarith

private lemma geom_partial_sum_le_three (k : ℕ) :
    ∑ j ∈ Finset.range (k + 1), (2 / 3 : ℝ) ^ j ≤ 3 := by
  induction k with
  | zero => norm_num
  | succ k ih => rw [geom_partial_sum_succ]; linarith

private lemma picardIter_cont_and_bound (k : ℕ) :
    ContinuousOn (picardU ker frc k) ker.omegaSq ∧
    ContinuousOn (picardV ker frc k) ker.omegaSq ∧
    (1 ≤ k → ∀ p ∈ ker.omegaSq,
      |picardU ker frc k p| ≤ frc.M * p.1 ^ 2 * ∑ j ∈ Finset.range (k + 1), (2 / 3 : ℝ) ^ j ∧
      |picardV ker frc k p| ≤ frc.M * p.1 ^ 2 * ∑ j ∈ Finset.range (k + 1), (2 / 3 : ℝ) ^ j ∧
      |picardU ker frc k p - picardV ker frc k p| ≤
        frc.M * p.1 ^ 2 * ∑ j ∈ Finset.range (k + 1), (2 / 3 : ℝ) ^ j) := by
  induction k with
  | zero => exact ⟨continuousOn_const, continuousOn_const, fun hk ↦ by omega⟩
  | succ k ih =>
    obtain ⟨hUc, hVc, hbk⟩ := ih
    rcases k with _ | k
    · have hD0 : ∃ C ≥ 0, ∀ p ∈ ker.omegaSq,
          |picardU ker frc 0 p - picardV ker frc 0 p| ≤ C * p.1 ^ 2 :=
        ⟨0, le_rfl, fun _ _ ↦ by simp⟩
      refine ⟨continuousOn_opU ker frc hUc hVc hD0, continuousOn_opV ker frc hUc hVc hD0,
        fun _ p hp ↦ ?_⟩
      obtain ⟨hV1, hU1, hD1⟩ := picardIter_one_bound ker frc hp
      have hsum : ∑ j ∈ Finset.range 2, (2 / 3 : ℝ) ^ j = 5 / 3 := by
        simp [Finset.sum_range_succ]; norm_num
      rw [hsum]
      have hMτ : 0 ≤ frc.M * p.1 ^ 2 := mul_nonneg frc.hM_pos.le (sq_nonneg _)
      have hCsmall : 1 + frc.Cdiff * ker.δ / 2 ≤ 13 / 12 := by linarith [frc.hCdiff_small]
      exact ⟨by nlinarith, by nlinarith, by nlinarith⟩
    · have hk1 : 1 ≤ k + 1 := Nat.succ_le_succ (Nat.zero_le k)
      let S : ℝ := ∑ j ∈ Finset.range (k + 2), (2 / 3 : ℝ) ^ j
      have hS1 : 1 ≤ S := one_le_geom_partial_sum (k + 1)
      have hMS : 0 ≤ frc.M * S := mul_nonneg frc.hM_pos.le (by linarith)
      have hDk : ∃ C ≥ 0, ∀ p ∈ ker.omegaSq,
          |picardU ker frc (k + 1) p - picardV ker frc (k + 1) p| ≤ C * p.1 ^ 2 :=
        ⟨frc.M * S, hMS, fun p hp ↦ by
          have := (hbk hk1 p hp).2.2
          linarith [show frc.M * p.1 ^ 2 * S = frc.M * S * p.1 ^ 2 by ring]⟩
      refine ⟨continuousOn_opU ker frc hUc hVc hDk, continuousOn_opV ker frc hUc hVc hDk,
        fun _ p hp ↦ ?_⟩
      have hD0 : ∃ C ≥ 0, ∀ q ∈ ker.omegaSq,
          |picardU ker frc 0 q - picardV ker frc 0 q| ≤ C * q.1 ^ 2 :=
        ⟨0, le_rfl, fun _ _ ↦ by simp⟩
      have hU0c : ContinuousOn (picardU ker frc 0) ker.omegaSq := continuousOn_const
      have hV0c : ContinuousOn (picardV ker frc 0) ker.omegaSq := continuousOn_const
      have hsub := op_sub_bound_sharp ker frc (U₂ := picardU ker frc 0) (V₂ := picardV ker frc 0)
        hMS hUc hVc hDk hU0c hV0c hD0
        (fun q hq ↦ by
          have hb := hbk hk1 q hq
          have heq : frc.M * q.1 ^ 2 * S = frc.M * S * q.1 ^ 2 := by ring
          simp only [picardU_zero, picardV_zero, sub_zero]
          exact ⟨by linarith [hb.1], by linarith [hb.2.1], by linarith [hb.2.2]⟩) hp
      obtain ⟨hV1, hU1, hD1⟩ := picardIter_one_bound ker frc hp
      rw [geom_partial_sum_succ (k + 1)]
      have hMτ : 0 ≤ frc.M * p.1 ^ 2 := mul_nonneg frc.hM_pos.le (sq_nonneg _)
      have hCsmall : 1 + frc.Cdiff * ker.δ / 2 ≤ 13 / 12 := by linarith [frc.hCdiff_small]
      have hD1' :
          |picardU ker frc 1 p - picardV ker frc 1 p| ≤ (13 / 12 : ℝ) * frc.M * p.1 ^ 2 := by
        nlinarith
      simp only [← picardU_succ, ← picardV_succ] at hsub
      have htU := abs_add_le (picardU ker frc (k + 2) p - picardU ker frc 1 p) (picardU ker frc 1 p)
      have htV := abs_add_le (picardV ker frc (k + 2) p - picardV ker frc 1 p) (picardV ker frc 1 p)
      have htD := abs_add_le
        ((picardU ker frc (k + 2) p - picardV ker frc (k + 2) p) -
          (picardU ker frc 1 p - picardV ker frc 1 p))
        (picardU ker frc 1 p - picardV ker frc 1 p)
      rw [sub_add_cancel] at htU htV htD
      exact ⟨by nlinarith [hsub.2.1], by nlinarith [hsub.1], by nlinarith [hsub.2.2]⟩

/-- Continuity of the `k`-th Picard iterate `picardU k` on `ker.omegaSq`. -/
theorem continuousOn_picardU (k : ℕ) : ContinuousOn (picardU ker frc k) ker.omegaSq :=
  (picardIter_cont_and_bound ker frc k).1

/-- Continuity of the `k`-th Picard iterate `picardV k` on `ker.omegaSq`. -/
theorem continuousOn_picardV (k : ℕ) : ContinuousOn (picardV ker frc k) ker.omegaSq :=
  (picardIter_cont_and_bound ker frc k).2.1

/-- Geometric partial-sum bounds on `(picardU k, picardV k)` and their difference for `k ≥ 1`. -/
theorem picardIter_bound {k : ℕ} (hk : 1 ≤ k) {p : ℝ × ℝ} (hp : p ∈ ker.omegaSq) :
    |picardU ker frc k p| ≤ frc.M * p.1 ^ 2 * ∑ j ∈ Finset.range (k + 1), (2 / 3 : ℝ) ^ j ∧
    |picardV ker frc k p| ≤ frc.M * p.1 ^ 2 * ∑ j ∈ Finset.range (k + 1), (2 / 3 : ℝ) ^ j ∧
    |picardU ker frc k p - picardV ker frc k p| ≤
      frc.M * p.1 ^ 2 * ∑ j ∈ Finset.range (k + 1), (2 / 3 : ℝ) ^ j :=
  (picardIter_cont_and_bound ker frc k).2.2 hk p hp

private lemma picardIter_quad_diff (k : ℕ) :
    ∃ C ≥ 0, ∀ p ∈ ker.omegaSq, |picardU ker frc k p - picardV ker frc k p| ≤ C * p.1 ^ 2 := by
  have hM := frc.hM_pos
  rcases k with _ | k
  · exact ⟨0, le_rfl, fun _ _ ↦ by simp⟩
  · refine ⟨3 * frc.M, by positivity, fun p hp ↦ ?_⟩
    have h1 := (picardIter_bound ker frc (Nat.succ_le_succ (Nat.zero_le k)) hp).2.2
    have h2 := geom_partial_sum_le_three (k + 1)
    nlinarith [mul_nonneg hM.le (sq_nonneg p.1)]

/-- Geometric contraction bounds on consecutive Picard iterates and their difference for `k ≥ 1`. -/
theorem picardIter_diff_bound {k : ℕ} (hk : 1 ≤ k) {p : ℝ × ℝ} (hp : p ∈ ker.omegaSq) :
    |picardU ker frc (k + 1) p - picardU ker frc k p| ≤ frc.M * p.1 ^ 2 * (2 / 3 : ℝ) ^ k ∧
    |picardV ker frc (k + 1) p - picardV ker frc k p| ≤ frc.M * p.1 ^ 2 * (2 / 3 : ℝ) ^ k ∧
    |(picardU ker frc (k + 1) p - picardV ker frc (k + 1) p) -
      (picardU ker frc k p - picardV ker frc k p)| ≤ frc.M * p.1 ^ 2 * (2 / 3 : ℝ) ^ k := by
  have hM := frc.hM_pos
  induction k generalizing p with
  | zero => omega
  | succ k ih =>
    rcases k with _ | k
    · have hsub := op_sub_bound_sharp ker frc (by positivity : 0 ≤ (13 / 12 : ℝ) * frc.M)
        (continuousOn_picardU ker frc 1) (continuousOn_picardV ker frc 1)
        (picardIter_quad_diff ker frc 1)
        (continuousOn_picardU ker frc 0) (continuousOn_picardV ker frc 0)
        (picardIter_quad_diff ker frc 0)
        (fun q hq ↦ by
          obtain ⟨hV1, hU1, hD1⟩ := picardIter_one_bound ker frc hq
          have hMτ : 0 ≤ frc.M * q.1 ^ 2 := mul_nonneg hM.le (sq_nonneg _)
          have hCsmall : 1 + frc.Cdiff * ker.δ / 2 ≤ 13 / 12 := by linarith [frc.hCdiff_small]
          simp only [picardU_zero, picardV_zero, sub_zero]
          exact ⟨by nlinarith, by nlinarith, by nlinarith⟩) hp
      have hMτ : 0 ≤ frc.M * p.1 ^ 2 := mul_nonneg hM.le (sq_nonneg _)
      simp only [← picardU_succ, ← picardV_succ] at hsub
      rw [pow_one]
      exact ⟨by nlinarith [hsub.2.1], by nlinarith [hsub.1], by nlinarith [hsub.2.2]⟩
    · have hk1 : 1 ≤ k + 1 := Nat.succ_le_succ (Nat.zero_le k)
      have hsub := op_sub_bound ker frc (by positivity : 0 ≤ frc.M * (2 / 3 : ℝ) ^ (k + 1))
        (continuousOn_picardU ker frc (k + 2)) (continuousOn_picardV ker frc (k + 2))
        (picardIter_quad_diff ker frc (k + 2))
        (continuousOn_picardU ker frc (k + 1)) (continuousOn_picardV ker frc (k + 1))
        (picardIter_quad_diff ker frc (k + 1))
        (fun q hq ↦ by
          have hb := ih hk1 hq
          have heq : frc.M * q.1 ^ 2 * (2 / 3 : ℝ) ^ (k + 1) =
              frc.M * (2 / 3 : ℝ) ^ (k + 1) * q.1 ^ 2 := by ring
          exact ⟨by linarith [hb.1], by linarith [hb.2.1], by linarith [hb.2.2]⟩) hp
      have heq : (2 / 3 : ℝ) * (frc.M * (2 / 3 : ℝ) ^ (k + 1)) * p.1 ^ 2 =
          frc.M * p.1 ^ 2 * (2 / 3 : ℝ) ^ (k + 2) := by rw [pow_succ']; ring
      simp only [← picardU_succ, ← picardV_succ] at hsub
      exact ⟨by linarith [hsub.2.1], by linarith [hsub.1], by linarith [hsub.2.2]⟩

private lemma picardU_step_dist {p : ℝ × ℝ} (hp : p ∈ ker.omegaSq) (k : ℕ) :
    dist (picardU ker frc k p) (picardU ker frc (k + 1) p) ≤
      (frc.M * p.1 ^ 2) * (2 / 3 : ℝ) ^ k := by
  rw [Real.dist_eq, abs_sub_comm]
  rcases k with _ | k
  · simpa using (picardIter_one_bound ker frc hp).2.1
  · exact (picardIter_diff_bound ker frc (Nat.succ_le_succ (Nat.zero_le k)) hp).1

private lemma picardV_step_dist {p : ℝ × ℝ} (hp : p ∈ ker.omegaSq) (k : ℕ) :
    dist (picardV ker frc k p) (picardV ker frc (k + 1) p) ≤
      (frc.M * p.1 ^ 2) * (2 / 3 : ℝ) ^ k := by
  rw [Real.dist_eq, abs_sub_comm]
  rcases k with _ | k
  · have h := (picardIter_one_bound ker frc hp).1
    have hMτ : 0 ≤ frc.M * p.1 ^ 2 := mul_nonneg frc.hM_pos.le (sq_nonneg _)
    simp only [picardV_zero, sub_zero, pow_zero, mul_one]; linarith
  · exact (picardIter_diff_bound ker frc (Nat.succ_le_succ (Nat.zero_le k)) hp).2.1

/-! ### 5. Uniform Convergence, Continuous Fixed Point, and Uniqueness -/

/-- Limit function `U` obtained from the Picard iterates `picardU`. -/
def solU (p : ℝ × ℝ) : ℝ := limUnder atTop (fun k ↦ picardU ker frc k p)

/-- Limit function `V` obtained from the Picard iterates `picardV`. -/
def solV (p : ℝ × ℝ) : ℝ := limUnder atTop (fun k ↦ picardV ker frc k p)

/-- Pointwise convergence of `picardU k p` to `solU p` on `ker.omegaSq`. -/
theorem tendsto_picardU {p : ℝ × ℝ} (hp : p ∈ ker.omegaSq) :
    Tendsto (fun k ↦ picardU ker frc k p) atTop (𝓝 (solU ker frc p)) :=
  tendsto_nhds_limUnder <| cauchySeq_tendsto_of_complete <|
    cauchySeq_of_le_geometric (2 / 3) (frc.M * p.1 ^ 2) (by norm_num) (picardU_step_dist ker frc hp)

/-- Pointwise convergence of `picardV k p` to `solV p` on `ker.omegaSq`. -/
theorem tendsto_picardV {p : ℝ × ℝ} (hp : p ∈ ker.omegaSq) :
    Tendsto (fun k ↦ picardV ker frc k p) atTop (𝓝 (solV ker frc p)) :=
  tendsto_nhds_limUnder <| cauchySeq_tendsto_of_complete <|
    cauchySeq_of_le_geometric (2 / 3) (frc.M * p.1 ^ 2) (by norm_num) (picardV_step_dist ker frc hp)

/-- Weighted geometric convergence rate `|picardU k p - solU p| ≤ 3 M τ² (2/3)^k`. -/
theorem abs_picardU_sub_solU_le {p : ℝ × ℝ} (hp : p ∈ ker.omegaSq) (k : ℕ) :
    |picardU ker frc k p - solU ker frc p| ≤ 3 * frc.M * p.1 ^ 2 * (2 / 3 : ℝ) ^ k := by
  have h := dist_le_of_le_geometric_of_tendsto (2 / 3) (frc.M * p.1 ^ 2) (by norm_num)
    (picardU_step_dist ker frc hp) (tendsto_picardU ker frc hp) k
  rw [Real.dist_eq] at h
  exact h.trans_eq (by ring)

/-- Weighted geometric convergence rate `|picardV k p - solV p| ≤ 3 M τ² (2/3)^k`. -/
theorem abs_picardV_sub_solV_le {p : ℝ × ℝ} (hp : p ∈ ker.omegaSq) (k : ℕ) :
    |picardV ker frc k p - solV ker frc p| ≤ 3 * frc.M * p.1 ^ 2 * (2 / 3 : ℝ) ^ k := by
  have h := dist_le_of_le_geometric_of_tendsto (2 / 3) (frc.M * p.1 ^ 2) (by norm_num)
    (picardV_step_dist ker frc hp) (tendsto_picardV ker frc hp) k
  rw [Real.dist_eq] at h
  exact h.trans_eq (by ring)

private lemma tendstoUniformlyOn_of_quad_geom {F : ℕ → ℝ × ℝ → ℝ} {f : ℝ × ℝ → ℝ}
    (hrate : ∀ p ∈ ker.omegaSq, ∀ k : ℕ, |F k p - f p| ≤ 3 * frc.M * p.1 ^ 2 * (2 / 3 : ℝ) ^ k) :
    TendstoUniformlyOn F f atTop ker.omegaSq := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have ht : Tendsto (fun k : ℕ ↦ 3 * frc.M * ker.δ ^ 2 * (2 / 3 : ℝ) ^ k) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (2 / 3 : ℝ) < 1)
      |>.const_mul (3 * frc.M * ker.δ ^ 2))
  filter_upwards [(tendsto_order.mp ht).2 ε hε] with k hk p hp
  rw [Real.dist_eq, abs_sub_comm]
  have hsq : p.1 ^ 2 ≤ ker.δ ^ 2 := sq_le_sq' (by linarith [hp.1.1, ker.hδ_pos]) hp.1.2
  have h3M : 0 ≤ 3 * frc.M := by linarith [frc.hM_pos]
  have h2 : 3 * frc.M * p.1 ^ 2 * (2 / 3 : ℝ) ^ k ≤ 3 * frc.M * ker.δ ^ 2 * (2 / 3 : ℝ) ^ k :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq h3M) (by positivity)
  linarith [hrate p hp k]

/-- Uniform convergence of `picardU` to `solU` on `ker.omegaSq`. -/
theorem tendstoUniformlyOn_picardU :
    TendstoUniformlyOn (picardU ker frc) (solU ker frc) atTop ker.omegaSq :=
  tendstoUniformlyOn_of_quad_geom ker frc (fun _ hp k ↦ abs_picardU_sub_solU_le ker frc hp k)

/-- Uniform convergence of `picardV` to `solV` on `ker.omegaSq`. -/
theorem tendstoUniformlyOn_picardV :
    TendstoUniformlyOn (picardV ker frc) (solV ker frc) atTop ker.omegaSq :=
  tendstoUniformlyOn_of_quad_geom ker frc (fun _ hp k ↦ abs_picardV_sub_solV_le ker frc hp k)

/-- Continuity of the limit solution `solU` on `ker.omegaSq`. -/
theorem continuousOn_solU : ContinuousOn (solU ker frc) ker.omegaSq :=
  (tendstoUniformlyOn_picardU ker frc).continuousOn
    (Eventually.frequently (Eventually.of_forall (continuousOn_picardU ker frc)))

/-- Continuity of the limit solution `solV` on `ker.omegaSq`. -/
theorem continuousOn_solV : ContinuousOn (solV ker frc) ker.omegaSq :=
  (tendstoUniformlyOn_picardV ker frc).continuousOn
    (Eventually.frequently (Eventually.of_forall (continuousOn_picardV ker frc)))

/-- Quadratic upper bounds on `(solU, solV)` and `solU - solV` on `ker.omegaSq`. -/
theorem sol_bound {p : ℝ × ℝ} (hp : p ∈ ker.omegaSq) :
    |solU ker frc p| ≤ 3 * frc.M * p.1 ^ 2 ∧
    |solV ker frc p| ≤ 3 * frc.M * p.1 ^ 2 ∧
    |solU ker frc p - solV ker frc p| ≤ 3 * frc.M * p.1 ^ 2 := by
  have hMτ : 0 ≤ frc.M * p.1 ^ 2 := mul_nonneg frc.hM_pos.le (sq_nonneg _)
  refine ⟨le_of_tendsto (tendsto_picardU ker frc hp).abs ?_,
    le_of_tendsto (tendsto_picardV ker frc hp).abs ?_,
    le_of_tendsto ((tendsto_picardU ker frc hp).sub (tendsto_picardV ker frc hp)).abs ?_⟩
  · filter_upwards [eventually_ge_atTop 1] with k hk
    nlinarith [(picardIter_bound ker frc hk hp).1, geom_partial_sum_le_three k]
  · filter_upwards [eventually_ge_atTop 1] with k hk
    nlinarith [(picardIter_bound ker frc hk hp).2.1, geom_partial_sum_le_three k]
  · filter_upwards [eventually_ge_atTop 1] with k hk
    nlinarith [(picardIter_bound ker frc hk hp).2.2, geom_partial_sum_le_three k]

/-- Continuity of `integrandU` evaluated at `(solU, solV)` on `ker.omegaSq`. -/
theorem continuousOn_integrandU_sol :
    ContinuousOn (fun p : ℝ × ℝ ↦ integrandU ker frc (solU ker frc) (solV ker frc) p.1 p.2)
      ker.omegaSq :=
  continuousOn_integrandU ker frc (continuousOn_solU ker frc) (continuousOn_solV ker frc)
    ⟨3 * frc.M, by linarith [frc.hM_pos], fun _ hp ↦ (sol_bound ker frc hp).2.2⟩

/-- Continuity of `integrandV` evaluated at `(solU, solV)` on `ker.omegaSq`. -/
theorem continuousOn_integrandV_sol :
    ContinuousOn (fun p : ℝ × ℝ ↦ integrandV ker frc (solU ker frc) (solV ker frc) p.1 p.2)
      ker.omegaSq :=
  continuousOn_integrandV ker frc (continuousOn_solU ker frc) (continuousOn_solV ker frc)
    ⟨3 * frc.M, by linarith [frc.hM_pos], fun _ hp ↦ (sol_bound ker frc hp).2.2⟩

private lemma tendsto_op_picard_to_sol {p : ℝ × ℝ} (hp : p ∈ ker.omegaSq) :
    Tendsto (fun k ↦ picardU ker frc (k + 1) p) atTop
      (𝓝 (opU ker frc (solU ker frc) (solV ker frc) p)) ∧
    Tendsto (fun k ↦ picardV ker frc (k + 1) p) atTop
      (𝓝 (opV ker frc (solU ker frc) (solV ker frc) p)) := by
  have hM := frc.hM_pos
  have hDsol : ∃ C ≥ 0, ∀ q ∈ ker.omegaSq, |solU ker frc q - solV ker frc q| ≤ C * q.1 ^ 2 :=
    ⟨3 * frc.M, by positivity, fun _ hq ↦ (sol_bound ker frc hq).2.2⟩
  have hstep : ∀ k : ℕ,
      |picardU ker frc (k + 1) p - opU ker frc (solU ker frc) (solV ker frc) p| ≤
        4 * frc.M * p.1 ^ 2 * (2 / 3 : ℝ) ^ k ∧
      |picardV ker frc (k + 1) p - opV ker frc (solU ker frc) (solV ker frc) p| ≤
        4 * frc.M * p.1 ^ 2 * (2 / 3 : ℝ) ^ k := fun k ↦ by
    have hsub := op_sub_bound ker frc (by positivity : 0 ≤ 6 * frc.M * (2 / 3 : ℝ) ^ k)
      (continuousOn_picardU ker frc k) (continuousOn_picardV ker frc k)
      (picardIter_quad_diff ker frc k)
      (continuousOn_solU ker frc) (continuousOn_solV ker frc) hDsol
      (fun q hq ↦ by
        have hU := abs_picardU_sub_solU_le ker frc hq k
        have hV := abs_picardV_sub_solV_le ker frc hq k
        have htri : |(picardU ker frc k q - picardV ker frc k q) -
            (solU ker frc q - solV ker frc q)| ≤
            |picardU ker frc k q - solU ker frc q| + |picardV ker frc k q - solV ker frc q| := by
          rw [show (picardU ker frc k q - picardV ker frc k q) - (solU ker frc q - solV ker frc q) =
            (picardU ker frc k q - solU ker frc q) - (picardV ker frc k q - solV ker frc q) by ring]
          exact abs_sub _ _
        have hnn : 0 ≤ 3 * frc.M * q.1 ^ 2 * (2 / 3 : ℝ) ^ k := by positivity
        exact ⟨by linarith, by linarith, by linarith⟩) hp
    simp only [← picardU_succ, ← picardV_succ] at hsub
    exact ⟨by linarith [hsub.2.1], by linarith [hsub.1]⟩
  have ht0 : Tendsto (fun k : ℕ ↦ 4 * frc.M * p.1 ^ 2 * (2 / 3 : ℝ) ^ k) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (2 / 3 : ℝ) < 1)
      |>.const_mul (4 * frc.M * p.1 ^ 2))
  exact ⟨tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun k ↦ by simpa [Real.norm_eq_abs] using (hstep k).1) ht0),
    tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun k ↦ by simpa [Real.norm_eq_abs] using (hstep k).2) ht0)⟩

/-- Fixed-point equation for `solU` on `ker.omegaSq`. -/
theorem solU_eq_opU {p : ℝ × ℝ} (hp : p ∈ ker.omegaSq) :
    solU ker frc p = opU ker frc (solU ker frc) (solV ker frc) p :=
  tendsto_nhds_unique ((tendsto_picardU ker frc hp).comp (tendsto_add_atTop_nat 1))
    (tendsto_op_picard_to_sol ker frc hp).1

/-- Fixed-point equation for `solV` on `ker.omegaSq`. -/
theorem solV_eq_opV {p : ℝ × ℝ} (hp : p ∈ ker.omegaSq) :
    solV ker frc p = opV ker frc (solU ker frc) (solV ker frc) p :=
  tendsto_nhds_unique ((tendsto_picardV ker frc hp).comp (tendsto_add_atTop_nat 1))
    (tendsto_op_picard_to_sol ker frc hp).2

/-- Boundary value `solU (0, ζ) = 0` on `ζ ∈ [0, δ]`. -/
theorem solU_zero_fst {ζ : ℝ} (hζ : ζ ∈ Icc 0 ker.δ) : solU ker frc (0, ζ) = 0 := by
  rw [solU_eq_opU ker frc ⟨⟨le_rfl, ker.hδ_pos.le⟩, hζ⟩, opU_zero_fst ker frc _ _ hζ.1]

/-- Boundary value `solV (0, ζ) = 0` on `ζ ∈ [0, δ]`. -/
theorem solV_zero_fst {ζ : ℝ} (hζ : ζ ∈ Icc 0 ker.δ) : solV ker frc (0, ζ) = 0 := by
  rw [solV_eq_opV ker frc ⟨⟨le_rfl, ker.hδ_pos.le⟩, hζ⟩, opV_zero_fst]

/-- Boundary trace `solU (τ, 0) = b τ` on `τ ∈ [0, δ]`. -/
theorem solU_zero_snd {τ : ℝ} (hτ : τ ∈ Icc 0 ker.δ) : solU ker frc (τ, 0) = frc.b τ := by
  rw [solU_eq_opU ker frc ⟨hτ, ⟨le_rfl, ker.hδ_pos.le⟩⟩, opU_zero_snd ker frc _ _ hτ]

/-- Uniqueness of continuous fixed points of `(opU, opV)` under quadratic difference bounds. -/
theorem singularIntegral_unique_of_quad_bound {U₁ V₁ U₂ V₂ : ℝ × ℝ → ℝ}
    (hU₁ : ContinuousOn U₁ ker.omegaSq) (hV₁ : ContinuousOn V₁ ker.omegaSq)
    (hU₂ : ContinuousOn U₂ ker.omegaSq) (hV₂ : ContinuousOn V₂ ker.omegaSq)
    (hD₁ : ∃ C₁ ≥ 0, ∀ p ∈ ker.omegaSq, |U₁ p - V₁ p| ≤ C₁ * p.1 ^ 2)
    (hfp₁ : ∀ p ∈ ker.omegaSq, U₁ p = opU ker frc U₁ V₁ p ∧ V₁ p = opV ker frc U₁ V₁ p)
    (hfp₂ : ∀ p ∈ ker.omegaSq, U₂ p = opU ker frc U₂ V₂ p ∧ V₂ p = opV ker frc U₂ V₂ p)
    (hquad : ∃ C ≥ 0, ∀ p ∈ ker.omegaSq,
      |U₁ p - U₂ p| ≤ C * p.1 ^ 2 ∧ |V₁ p - V₂ p| ≤ C * p.1 ^ 2) :
    ∀ p ∈ ker.omegaSq, U₁ p = U₂ p ∧ V₁ p = V₂ p := by
  obtain ⟨C₁, hC₁, hD₁'⟩ := hD₁
  obtain ⟨C, hC, hq'⟩ := hquad
  have hD₂ : ∃ C₂ ≥ 0, ∀ p ∈ ker.omegaSq, |U₂ p - V₂ p| ≤ C₂ * p.1 ^ 2 := by
    refine ⟨C₁ + 2 * C, by linarith, fun p hp ↦ ?_⟩
    rw [show U₂ p - V₂ p = (U₁ p - V₁ p) - (U₁ p - U₂ p) + (V₁ p - V₂ p) by ring]
    have ht1 := abs_add_le ((U₁ p - V₁ p) - (U₁ p - U₂ p)) (V₁ p - V₂ p)
    have ht2 := abs_sub (U₁ p - V₁ p) (U₁ p - U₂ p)
    nlinarith [hD₁' p hp, (hq' p hp).1, (hq' p hp).2]
  have hiter : ∀ n : ℕ, ∀ p ∈ ker.omegaSq,
      |U₁ p - U₂ p| ≤ (2 * C) * (2 / 3 : ℝ) ^ n * p.1 ^ 2 ∧
      |V₁ p - V₂ p| ≤ (2 * C) * (2 / 3 : ℝ) ^ n * p.1 ^ 2 ∧
      |(U₁ p - V₁ p) - (U₂ p - V₂ p)| ≤ (2 * C) * (2 / 3 : ℝ) ^ n * p.1 ^ 2 := by
    intro n
    induction n with
    | zero =>
      intro p hp
      have hb := hq' p hp
      have htri : |(U₁ p - V₁ p) - (U₂ p - V₂ p)| ≤ |U₁ p - U₂ p| + |V₁ p - V₂ p| := by
        rw [show (U₁ p - V₁ p) - (U₂ p - V₂ p) = (U₁ p - U₂ p) - (V₁ p - V₂ p) by ring]
        exact abs_sub _ _
      simp only [pow_zero, mul_one]
      exact ⟨by nlinarith [sq_nonneg p.1], by nlinarith [sq_nonneg p.1], by linarith⟩
    | succ n ih =>
      intro p hp
      have hsub := op_sub_bound ker frc (by positivity : 0 ≤ (2 * C) * (2 / 3 : ℝ) ^ n)
        hU₁ hV₁ ⟨C₁, hC₁, hD₁'⟩ hU₂ hV₂ hD₂ ih hp
      rw [(hfp₁ p hp).1, (hfp₁ p hp).2, (hfp₂ p hp).1, (hfp₂ p hp).2]
      have heq : (2 / 3 : ℝ) * ((2 * C) * (2 / 3 : ℝ) ^ n) * p.1 ^ 2 =
          (2 * C) * (2 / 3 : ℝ) ^ (n + 1) * p.1 ^ 2 := by rw [pow_succ']; ring
      exact ⟨by linarith [hsub.2.1], by linarith [hsub.1], by linarith [hsub.2.2]⟩
  intro p hp
  have ht0 : Tendsto (fun n : ℕ ↦ (2 * C * p.1 ^ 2) * (2 / 3 : ℝ) ^ n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (2 / 3 : ℝ) < 1)
      |>.const_mul (2 * C * p.1 ^ 2))
  have hU0 : |U₁ p - U₂ p| ≤ 0 := le_of_tendsto_of_tendsto' tendsto_const_nhds ht0 fun n ↦
    (hiter n p hp).1.trans_eq (by ring)
  have hV0 : |V₁ p - V₂ p| ≤ 0 := le_of_tendsto_of_tendsto' tendsto_const_nhds ht0 fun n ↦
    (hiter n p hp).2.1.trans_eq (by ring)
  exact ⟨sub_eq_zero.mp (abs_nonpos_iff.mp hU0), sub_eq_zero.mp (abs_nonpos_iff.mp hV0)⟩

/-- Any continuous fixed point differing quadratically from `(solU, solV)` coincides with it on
`ker.omegaSq`. -/
theorem eq_sol_of_fixedPoint_of_quad_bound {U V : ℝ × ℝ → ℝ}
    (hU : ContinuousOn U ker.omegaSq) (hV : ContinuousOn V ker.omegaSq)
    (hfp : ∀ p ∈ ker.omegaSq, U p = opU ker frc U V p ∧ V p = opV ker frc U V p)
    (hquad : ∃ C ≥ 0, ∀ p ∈ ker.omegaSq,
      |U p - solU ker frc p| ≤ C * p.1 ^ 2 ∧ |V p - solV ker frc p| ≤ C * p.1 ^ 2) :
    ∀ p ∈ ker.omegaSq, U p = solU ker frc p ∧ V p = solV ker frc p := by
  have hsym := singularIntegral_unique_of_quad_bound ker frc
    (continuousOn_solU ker frc) (continuousOn_solV ker frc) hU hV
    ⟨3 * frc.M, by linarith [frc.hM_pos], fun _ hp ↦ (sol_bound ker frc hp).2.2⟩
    (fun _ hp ↦ ⟨solU_eq_opU ker frc hp, solV_eq_opV ker frc hp⟩) hfp
    (by
      obtain ⟨C, hC, h⟩ := hquad
      exact ⟨C, hC, fun p hp ↦ by rw [abs_sub_comm, abs_sub_comm (solV ker frc p)]; exact h p hp⟩)
  exact fun p hp ↦ ⟨(hsym p hp).1.symm, (hsym p hp).2.symm⟩

/-- Existence and uniqueness of a continuous solution `(U, V)` to the singular characteristic
integral system on `ker.omegaSq` satisfying quadratic bounds and boundary conditions. -/
theorem exists_unique_singularIntegral_solution :
    ∃ U V : ℝ × ℝ → ℝ,
      ContinuousOn U ker.omegaSq ∧
      ContinuousOn V ker.omegaSq ∧
      (∀ p ∈ ker.omegaSq,
        |U p| ≤ 3 * frc.M * p.1 ^ 2 ∧
        |V p| ≤ 3 * frc.M * p.1 ^ 2 ∧
        |U p - V p| ≤ 3 * frc.M * p.1 ^ 2) ∧
      (∀ p ∈ ker.omegaSq, U p = opU ker frc U V p ∧ V p = opV ker frc U V p) ∧
      (∀ ζ ∈ Icc 0 ker.δ, U (0, ζ) = 0 ∧ V (0, ζ) = 0) ∧
      (∀ τ ∈ Icc 0 ker.δ, U (τ, 0) = frc.b τ) ∧
      (∀ U' V' : ℝ × ℝ → ℝ,
        ContinuousOn U' ker.omegaSq →
        ContinuousOn V' ker.omegaSq →
        (∀ p ∈ ker.omegaSq, U' p = opU ker frc U' V' p ∧ V' p = opV ker frc U' V' p) →
        (∃ C ≥ 0, ∀ p ∈ ker.omegaSq, |U' p| ≤ C * p.1 ^ 2 ∧ |V' p| ≤ C * p.1 ^ 2) →
        ∀ p ∈ ker.omegaSq, U' p = U p ∧ V' p = V p) := by
  refine ⟨solU ker frc, solV ker frc, continuousOn_solU ker frc, continuousOn_solV ker frc,
    fun _ hp ↦ sol_bound ker frc hp,
    fun _ hp ↦ ⟨solU_eq_opU ker frc hp, solV_eq_opV ker frc hp⟩,
    fun _ hζ ↦ ⟨solU_zero_fst ker frc hζ, solV_zero_fst ker frc hζ⟩,
    fun _ hτ ↦ solU_zero_snd ker frc hτ, ?_⟩
  intro U' V' hU' hV' hfp' ⟨C, hC, hbound'⟩
  refine eq_sol_of_fixedPoint_of_quad_bound ker frc hU' hV' hfp'
    ⟨C + 3 * frc.M, by linarith [frc.hM_pos], fun p hp ↦ ?_⟩
  have hb := hbound' p hp
  have hs := sol_bound ker frc hp
  exact ⟨(abs_sub _ _).trans (by linarith [hb.1, hs.1]),
    (abs_sub _ _).trans (by linarith [hb.2, hs.2.1])⟩

end PicardSystem

end Papers.arxiv_2306_13974
