/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryo Ikehata, Xiaoyan Li, "Energy decay for
   wave equations with a potential and a localized damping", arXiv:2302.08114,
   https://arxiv.org/abs/2302.08114, DOI: https://doi.org/10.1007/s00030-023-00906-3. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Sobolev.RealLineH2
public import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz

/-!
# Whole-Line Poincaré, Agmon, and Gagliardo–Nirenberg Inequalities on `ℝ`

One-dimensional whole-line Sobolev embeddings and inequalities on
`H¹(ℝ) = TauCeti.W1p volume ⊤ 2`: continuous representative `h1ToBCF`, FTC, 1D Agmon and
Gagliardo–Nirenberg inequalities, power-difference Lipschitz bound, and the modified whole-line
Poincaré inequality.

## Main declarations

* `h1ToBCF`, `coeFn_h1ToBCF_ae`, `h1ToBCF_sub_eq_intervalIntegral`,
  `absolutelyContinuousOnInterval_h1ToBCF`, `ae_hasDerivAt_h1ToBCF`,
  `h1ToBCF_sq_sub_eq_intervalIntegral`, `integrable_sq_h1ToBCF`, `exists_abs_h1ToBCF_lt`.
* `h1ToBCF_sq_le_agmon`, `norm_h1ToBCF_sq_le`, `norm_h1ToLInftyL_sq_le`,
  `integral_rpow_h1ValueL_le_gagliardoNirenberg`, `integral_rpow_two_mul_h1ValueL_le`,
  `memLp_abs_rpow_h1ValueL`, `memLp_two_mul_h1ValueL`, `lp_two_mul_norm_rpow_le`,
  `norm_toLp_abs_rpow_le`, `abs_rpow_sub_abs_rpow_le`.
* `integrable_sq_h1ValueL_on`, `setIntegral_le_poincare_wholeLine`,
  `exists_poincare_wholeLine_const`.

## Source correspondence

From `main.tex` (`arXiv:2302.08114`, compiled lines 230–234,
612–629):

* Section 2: `exists_poincare_wholeLine_const`.
* Section 3 (1D Gagliardo–Nirenberg inequalities): `integral_rpow_two_mul_h1ValueL_le`,
  `lp_two_mul_norm_rpow_le`, `norm_toLp_abs_rpow_le`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2302_08114

open ContinuousLinearMap Filter MeasureTheory Set TopologicalSpace intervalIntegral
open scoped BoundedContinuousFunction ENNReal NNReal Topology

/-! ### 1. Continuous representative and FTC on `ℝ` for `H¹(ℝ)` -/

/-- Canonical bounded continuous representative map `H¹(ℝ) →L[ℝ] (ℝ →ᵇ ℝ)` via Morrey's
embedding on `ℝ`. -/
def h1ToBCF : TauCeti.W1p (volume : Measure ℝ) ⊤ 2 →L[ℝ] (ℝ →ᵇ ℝ) :=
  let _ : Fact (1 ≤ ((2 : ℝ≥0) : ℝ≥0∞)) := ⟨by norm_num⟩
  TauCeti.HolderSpace.toBoundedContinuousFunctionCLM.comp
    (TauCeti.W1p.morreyEmbedding (mu := (volume : Measure ℝ)) (p := (2 : ℝ≥0))
      (by simp : (Module.finrank ℝ ℝ : ℝ≥0) < (2 : ℝ≥0)))

theorem h1ToBCF_def :
    h1ToBCF = (let _ : Fact (1 ≤ ((2 : ℝ≥0) : ℝ≥0∞)) := ⟨by norm_num⟩
      TauCeti.HolderSpace.toBoundedContinuousFunctionCLM.comp
        (TauCeti.W1p.morreyEmbedding (mu := (volume : Measure ℝ)) (p := (2 : ℝ≥0))
          (by simp : (Module.finrank ℝ ℝ : ℝ≥0) < (2 : ℝ≥0)))) := (rfl)

/-- Composing `h1ToBCF` with `BoundedContinuousFunction.toLpTop` recovers `TauCeti.h1ToLInftyL`. -/
@[grind =]
theorem toLpTop_h1ToBCF (u : TauCeti.W1p (volume : Measure ℝ) ⊤ 2) :
    BoundedContinuousFunction.toLpTop (volume : Measure ℝ) ℝ (h1ToBCF u) =
      TauCeti.h1ToLInftyL u := by
  rw [h1ToBCF_def, TauCeti.h1ToLInftyL_def]; rfl

/-- The supremum norm of `h1ToBCF u` equals the `L^∞(ℝ)` norm of `TauCeti.h1ToLInftyL u`. -/
@[grind =]
theorem norm_h1ToBCF_eq_norm_h1ToLInftyL (u : TauCeti.W1p (volume : Measure ℝ) ⊤ 2) :
    ‖h1ToBCF u‖ = ‖TauCeti.h1ToLInftyL u‖ := by
  rw [← toLpTop_h1ToBCF u, BoundedContinuousFunction.norm_toLpTop]

/-- The bounded continuous representative `h1ToBCF u` agrees almost everywhere with
`TauCeti.h1ValueL u`. -/
theorem coeFn_h1ToBCF_ae (u : TauCeti.W1p (volume : Measure ℝ) ⊤ 2) :
    (h1ToBCF u : ℝ → ℝ) =ᵐ[volume] TauCeti.h1ValueL u := by
  have h1 := BoundedContinuousFunction.coeFn_toLpTop (volume : Measure ℝ) (𝕜 := ℝ) (h1ToBCF u)
  rw [toLpTop_h1ToBCF] at h1
  exact h1.symm.trans (TauCeti.h1ToLInftyL_ae_eq u)

private lemma hasWeakLineDerivOn_h1ValueL_Ioo (u : TauCeti.W1p (volume : Measure ℝ) ⊤ 2)
    (α β : ℝ) :
    TauCeti.HasWeakLineDerivOn volume ⟨Ioo α β, isOpen_Ioo⟩
      (TauCeti.h1ValueL u) (TauCeti.h1DerivL u) 1 :=
  (TauCeti.hasWeakLineDerivOn_h1ValueL u).mono le_top

private lemma integrableOn_h1DerivL_Ioo (u : TauCeti.W1p (volume : Measure ℝ) ⊤ 2)
    (α β : ℝ) : IntegrableOn (TauCeti.h1DerivL u : ℝ → ℝ) (Ioo α β) volume := by
  let _ : IsFiniteMeasure (volume.restrict (Ioo α β)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioo_lt_top⟩
  exact ((Lp.memLp (TauCeti.h1DerivL u)).restrict (Ioo α β)).integrable one_le_two

/-- **Fundamental theorem of calculus on `ℝ` for `H¹(ℝ)`**: for every `u ∈ H¹(ℝ)` and all
`a, b ∈ ℝ`, `h1ToBCF u b - h1ToBCF u a = ∫ x in a..b, TauCeti.h1DerivL u x`. -/
theorem h1ToBCF_sub_eq_intervalIntegral (u : TauCeti.W1p (volume : Measure ℝ) ⊤ 2) (a b : ℝ) :
    h1ToBCF u b - h1ToBCF u a = ∫ x in a..b, TauCeti.h1DerivL u x := by
  let α := min a b - 1; let β := max a b + 1
  have ha : a ∈ Icc α β := ⟨by linarith [min_le_left a b], by linarith [le_max_left a b]⟩
  have hb : b ∈ Icc α β := ⟨by linarith [min_le_right a b], by linarith [le_max_right a b]⟩
  have hae : (TauCeti.h1ValueL u : ℝ → ℝ) =ᵐ[volume.restrict (Ioo α β)] (h1ToBCF u : ℝ → ℝ) :=
    (coeFn_h1ToBCF_ae u).symm.filter_mono ae_restrict_le
  exact (TauCeti.HasWeakLineDerivOn.integral_eq_sub (hasWeakLineDerivOn_h1ValueL_Ioo u α β)
    (integrableOn_h1DerivL_Ioo u α β) (h1ToBCF u).continuous.continuousOn hae ha hb).symm

/-- For every `u ∈ H¹(ℝ)` and all `a, b ∈ ℝ`, `h1ToBCF u` is absolutely continuous on `[a, b]`. -/
theorem absolutelyContinuousOnInterval_h1ToBCF (u : TauCeti.W1p (volume : Measure ℝ) ⊤ 2)
    (a b : ℝ) : AbsolutelyContinuousOnInterval (h1ToBCF u) a b := by
  let α := min a b - 1; let β := max a b + 1
  have hαβ : α ≤ β := by dsimp [α, β]; linarith [min_le_max (a := a) (b := b)]
  have hae : (TauCeti.h1ValueL u : ℝ → ℝ) =ᵐ[volume.restrict (Ioo α β)] (h1ToBCF u : ℝ → ℝ) :=
    (coeFn_h1ToBCF_ae u).symm.filter_mono ae_restrict_le
  have hAC : AbsolutelyContinuousOnInterval (h1ToBCF u) α β :=
    TauCeti.HasWeakLineDerivOn.absolutelyContinuousOnInterval
      (hasWeakLineDerivOn_h1ValueL_Ioo u α β) (integrableOn_h1DerivL_Ioo u α β)
      (h1ToBCF u).continuous.continuousOn hae hαβ
  exact hAC.mono (by
    rw [uIcc_of_le hαβ]; intro x hx; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩)

/-- Almost everywhere on `ℝ`, the continuous representative `h1ToBCF u` is classically
differentiable with derivative `TauCeti.h1DerivL u x`. -/
theorem ae_hasDerivAt_h1ToBCF (u : TauCeti.W1p (volume : Measure ℝ) ⊤ 2) :
    ∀ᵐ x, HasDerivAt (h1ToBCF u) (TauCeti.h1DerivL u x) x := by
  have hn (n : ℕ) : ∀ᵐ x, x ∈ uIoc (-(n + 1 : ℝ)) (n + 1 : ℝ) →
      HasDerivAt (h1ToBCF u) (TauCeti.h1DerivL u x) x := by
    have hle : (-(n + 1 : ℝ)) ≤ (n + 1 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hae : (TauCeti.h1ValueL u : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (-(n + 1 : ℝ)) (n + 1 : ℝ))]
        (h1ToBCF u : ℝ → ℝ) :=
      (coeFn_h1ToBCF_ae u).symm.filter_mono ae_restrict_le
    exact (hasWeakLineDerivOn_h1ValueL_Ioo u (-(n + 1 : ℝ)) (n + 1 : ℝ)).ae_hasDerivAt
      (h1ToBCF u).continuous.continuousOn hae hle
  filter_upwards [ae_all_iff.2 hn] with x hx
  obtain ⟨n, hn_gt⟩ := exists_nat_gt |x|
  have hmem : x ∈ uIoc (-(n + 1 : ℝ)) (n + 1 : ℝ) := by
    rw [uIoc_of_le (by linarith [Nat.cast_nonneg (α := ℝ) n])]
    have hlt := (abs_lt.mp (hn_gt.trans (lt_add_one _)))
    exact ⟨hlt.1, hlt.2.le⟩
  exact hx n hmem

/-- **Quadratic FTC for `H¹(ℝ)`**: for every `u ∈ H¹(ℝ)` and all `a, b ∈ ℝ`,
`(h1ToBCF u b) ^ 2 - (h1ToBCF u a) ^ 2 = 2 * ∫ x in a..b, h1ToBCF u x * TauCeti.h1DerivL u x`. -/
theorem h1ToBCF_sq_sub_eq_intervalIntegral (u : TauCeti.W1p (volume : Measure ℝ) ⊤ 2) (a b : ℝ) :
    (h1ToBCF u b) ^ 2 - (h1ToBCF u a) ^ 2 =
      2 * ∫ x in a..b, h1ToBCF u x * TauCeti.h1DerivL u x := by
  have hAC := absolutelyContinuousOnInterval_h1ToBCF u a b
  have hderiv : ∀ᵐ t, t ∈ uIoc a b → HasDerivAt (h1ToBCF u) (TauCeti.h1DerivL u t) t :=
    (ae_hasDerivAt_h1ToBCF u).mono fun _ h _ ↦ h
  have hibp := hAC.integral_mul_deriv_eq_deriv_mul_of_ae_hasDerivAt hAC hderiv hderiv
  have hswap : ∫ t in a..b, TauCeti.h1DerivL u t * h1ToBCF u t =
      ∫ t in a..b, h1ToBCF u t * TauCeti.h1DerivL u t :=
    intervalIntegral.integral_congr fun t _ ↦ mul_comm _ _
  rw [hswap] at hibp
  linarith [sq (h1ToBCF u b), sq (h1ToBCF u a)]

/-- Square integrability of the continuous `H¹(ℝ)` representative `h1ToBCF u`. -/
theorem integrable_sq_h1ToBCF (u : TauCeti.W1p (volume : Measure ℝ) ⊤ 2) :
    Integrable (fun x : ℝ ↦ (h1ToBCF u x) ^ 2) volume := by
  simpa [Real.norm_eq_abs, sq_abs] using
    ((Lp.memLp (TauCeti.h1ValueL u)).ae_eq (coeFn_h1ToBCF_ae u).symm).integrable_sq

/-- Far-field smallness of `(h1ToBCF u) ^ 2`: for every `u ∈ H¹(ℝ)`, `ε > 0`, and `M : ℝ`,
there exist `y ≥ M` and `z ≤ -M` with `(h1ToBCF u y) ^ 2 ≤ ε` and `(h1ToBCF u z) ^ 2 ≤ ε`. -/
theorem exists_abs_h1ToBCF_lt (u : TauCeti.W1p (volume : Measure ℝ) ⊤ 2) (ε M : ℝ) (hε : 0 < ε) :
    (∃ y ≥ M, (h1ToBCF u y) ^ 2 ≤ ε) ∧ (∃ z ≤ -M, (h1ToBCF u z) ^ 2 ≤ ε) := by
  have hint := integrable_sq_h1ToBCF u
  set L : ℝ := (∫ x : ℝ, (h1ToBCF u x) ^ 2) / ε + 1
  have hL : 0 < L := by
    have hnn : 0 ≤ ∫ x : ℝ, (h1ToBCF u x) ^ 2 := integral_nonneg fun _ ↦ sq_nonneg _
    positivity
  have hεL : ε * L = (∫ x : ℝ, (h1ToBCF u x) ^ 2) + ε := by dsimp [L]; field_simp [hε.ne']
  have hbox : ∀ a : ℝ, ¬(∀ x ∈ Icc a (a + L), ε < (h1ToBCF u x) ^ 2) := fun a hgt ↦ by
    have hle : ε * L ≤ ∫ x in Icc a (a + L), (h1ToBCF u x) ^ 2 :=
      calc ε * L = ∫ _ in Icc a (a + L), ε := by
              rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (by linarith)]; ring
        _ ≤ ∫ x in Icc a (a + L), (h1ToBCF u x) ^ 2 :=
              setIntegral_mono_on continuous_const.integrableOn_Icc hint.integrableOn
                measurableSet_Icc fun x hx ↦ (hgt x hx).le
    have hsub : (∫ x in Icc a (a + L), (h1ToBCF u x) ^ 2) ≤ ∫ x : ℝ, (h1ToBCF u x) ^ 2 :=
      setIntegral_le_integral hint (Eventually.of_forall fun _ ↦ sq_nonneg _)
    linarith only [hεL, hε, hle, hsub]
  refine ⟨?_, ?_⟩
  · by_contra hno; push Not at hno; exact hbox M fun x hx ↦ hno x hx.1
  · by_contra hno; push Not at hno; exact hbox (-M - L) fun x hx ↦ hno x (by linarith [hx.2])

/-! ### 2. One-dimensional Agmon and Gagliardo–Nirenberg inequalities -/

private lemma integral_abs_h1ToBCF_mul_h1DerivL_le (u : TauCeti.W1p (volume : Measure ℝ) ⊤ 2) :
    ∫ x : ℝ, |h1ToBCF u x * TauCeti.h1DerivL u x| ≤
      ‖TauCeti.h1ValueL u‖ * ‖TauCeti.h1DerivL u‖ := by
  have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq
    (Lp.memLp (TauCeti.h1ValueL u)).norm (Lp.memLp (TauCeti.h1DerivL u)).norm
  have hsq1 : (∫ x : ℝ, |TauCeti.h1ValueL u x| ^ 2) = ‖TauCeti.h1ValueL u‖ ^ 2 := by
    simpa [Real.norm_eq_abs] using Lp.integral_norm_sq_eq_norm_sq (TauCeti.h1ValueL u)
  have hsq2 : (∫ x : ℝ, |TauCeti.h1DerivL u x| ^ 2) = ‖TauCeti.h1DerivL u‖ ^ 2 := by
    simpa [Real.norm_eq_abs] using Lp.integral_norm_sq_eq_norm_sq (TauCeti.h1DerivL u)
  have heq : (∫ x : ℝ, |h1ToBCF u x * TauCeti.h1DerivL u x|) =
      ∫ x : ℝ, |TauCeti.h1ValueL u x| * |TauCeti.h1DerivL u x| :=
    integral_congr_ae ((coeFn_h1ToBCF_ae u).mono fun _ hx ↦ by dsimp only; rw [hx, abs_mul])
  simp only [Real.norm_eq_abs] at hcs
  rw [heq]; rw [hsq1, hsq2, ← mul_pow] at hcs
  have hnn : 0 ≤ ∫ x : ℝ, |TauCeti.h1ValueL u x| * |TauCeti.h1DerivL u x| :=
    integral_nonneg fun _ ↦ mul_nonneg (abs_nonneg _) (abs_nonneg _)
  exact (sq_le_sq₀ hnn (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp hcs

/-- **1D Agmon inequality**: for every `u ∈ H¹(ℝ)` and `x ∈ ℝ`,
`(h1ToBCF u x) ^ 2 ≤ ‖TauCeti.h1ValueL u‖ * ‖TauCeti.h1DerivL u‖`. -/
theorem h1ToBCF_sq_le_agmon (u : TauCeti.W1p (volume : Measure ℝ) ⊤ 2) (x : ℝ) :
    (h1ToBCF u x) ^ 2 ≤ ‖TauCeti.h1ValueL u‖ * ‖TauCeti.h1DerivL u‖ := by
  have hprod_int : Integrable (fun t : ℝ ↦ |h1ToBCF u t * TauCeti.h1DerivL u t|) volume := by
    have hmem : MemLp (h1ToBCF u : ℝ → ℝ) 2 volume :=
      (Lp.memLp (TauCeti.h1ValueL u)).ae_eq (coeFn_h1ToBCF_ae u).symm
    exact (hmem.integrable_mul (Lp.memLp (TauCeti.h1DerivL u))).abs
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨y, hy, hfy⟩ := (exists_abs_h1ToBCF_lt u ε x hε).1
  obtain ⟨z, hz, hfz⟩ := (exists_abs_h1ToBCF_lt u ε (-x) hε).2
  have hzx : z ≤ x := by linarith
  have h1 := h1ToBCF_sq_sub_eq_intervalIntegral u z x
  have h2 := h1ToBCF_sq_sub_eq_intervalIntegral u x y
  have hI1 : (h1ToBCF u x) ^ 2 ≤
      (h1ToBCF u z) ^ 2 + 2 * ∫ t in Ioc z x, |h1ToBCF u t * TauCeti.h1DerivL u t| := by
    have habs : ∫ t in z..x, h1ToBCF u t * TauCeti.h1DerivL u t ≤
        ∫ t in Ioc z x, |h1ToBCF u t * TauCeti.h1DerivL u t| := by
      rw [intervalIntegral.integral_of_le hzx]
      exact (le_abs_self _).trans abs_integral_le_integral_abs
    linarith
  have hI2 : (h1ToBCF u x) ^ 2 ≤
      (h1ToBCF u y) ^ 2 + 2 * ∫ t in Ioc x y, |h1ToBCF u t * TauCeti.h1DerivL u t| := by
    have habs : -(∫ t in x..y, h1ToBCF u t * TauCeti.h1DerivL u t) ≤
        ∫ t in Ioc x y, |h1ToBCF u t * TauCeti.h1DerivL u t| := by
      rw [intervalIntegral.integral_of_le hy]
      exact (neg_le_abs _).trans abs_integral_le_integral_abs
    linarith
  have hsplit : (∫ t in Ioc z x, |h1ToBCF u t * TauCeti.h1DerivL u t|) +
      (∫ t in Ioc x y, |h1ToBCF u t * TauCeti.h1DerivL u t|) =
      ∫ t in Ioc z y, |h1ToBCF u t * TauCeti.h1DerivL u t| := by
    rw [← setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
      hprod_int.integrableOn hprod_int.integrableOn, Ioc_union_Ioc_eq_Ioc hzx hy]
  have htot : (∫ t in Ioc z y, |h1ToBCF u t * TauCeti.h1DerivL u t|) ≤
      ∫ t : ℝ, |h1ToBCF u t * TauCeti.h1DerivL u t| :=
    setIntegral_le_integral hprod_int (Eventually.of_forall fun _ ↦ abs_nonneg _)
  have hcs := integral_abs_h1ToBCF_mul_h1DerivL_le u
  linarith

/-- **Agmon `L^∞` norm bound on `h1ToBCF`**:
`‖h1ToBCF u‖ ^ 2 ≤ ‖TauCeti.h1ValueL u‖ * ‖TauCeti.h1DerivL u‖`. -/
theorem norm_h1ToBCF_sq_le (u : TauCeti.W1p (volume : Measure ℝ) ⊤ 2) :
    ‖h1ToBCF u‖ ^ 2 ≤ ‖TauCeti.h1ValueL u‖ * ‖TauCeti.h1DerivL u‖ := by
  have hle : ‖h1ToBCF u‖ ≤ Real.sqrt (‖TauCeti.h1ValueL u‖ * ‖TauCeti.h1DerivL u‖) := by
    refine (BoundedContinuousFunction.norm_le (Real.sqrt_nonneg _)).mpr fun x ↦ ?_
    rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (h1ToBCF_sq_le_agmon u x)
  calc ‖h1ToBCF u‖ ^ 2
      ≤ (Real.sqrt (‖TauCeti.h1ValueL u‖ * ‖TauCeti.h1DerivL u‖)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hle 2
    _ = ‖TauCeti.h1ValueL u‖ * ‖TauCeti.h1DerivL u‖ :=
        Real.sq_sqrt (mul_nonneg (norm_nonneg _) (norm_nonneg _))

/-- **Agmon `L^∞(ℝ)` norm bound on `TauCeti.h1ToLInftyL`**:
`‖TauCeti.h1ToLInftyL u‖ ^ 2 ≤ ‖TauCeti.h1ValueL u‖ * ‖TauCeti.h1DerivL u‖`. -/
theorem norm_h1ToLInftyL_sq_le (u : TauCeti.W1p (volume : Measure ℝ) ⊤ 2) :
    ‖TauCeti.h1ToLInftyL u‖ ^ 2 ≤ ‖TauCeti.h1ValueL u‖ * ‖TauCeti.h1DerivL u‖ := by
  rw [← norm_h1ToBCF_eq_norm_h1ToLInftyL u]
  exact norm_h1ToBCF_sq_le u

/-- **1D whole-line Gagliardo–Nirenberg inequality**: for `2 ≤ q` and `u ∈ H¹(ℝ)`,
`|u| ^ q` is integrable on `ℝ` and
`∫ x, |u x| ^ q ≤ ‖u‖_{L²} ^ ((q + 2) / 2) * ‖u'‖_{L²} ^ ((q - 2) / 2)`. -/
theorem integral_rpow_h1ValueL_le_gagliardoNirenberg {q : ℝ} (hq : 2 ≤ q)
    (u : TauCeti.W1p (volume : Measure ℝ) ⊤ 2) :
    Integrable (fun x : ℝ ↦ |TauCeti.h1ValueL u x| ^ q) volume ∧
      ∫ x : ℝ, |TauCeti.h1ValueL u x| ^ q ≤
        ‖TauCeti.h1ValueL u‖ ^ ((q + 2) / 2) * ‖TauCeti.h1DerivL u‖ ^ ((q - 2) / 2) := by
  have hq0 : (0 : ℝ) < q := by linarith
  have hq2 : 0 ≤ (q - 2) / 2 := by linarith
  set B : ℝ := (‖TauCeti.h1ValueL u‖ * ‖TauCeti.h1DerivL u‖) ^ ((q - 2) / 2)
  have hpt : ∀ x : ℝ, |h1ToBCF u x| ^ q ≤ B * (h1ToBCF u x) ^ 2 := fun x ↦ by
    by_cases hx : h1ToBCF u x = 0
    · rw [hx, abs_zero, Real.zero_rpow hq0.ne', zero_pow two_ne_zero, mul_zero]
    · have hxpos : 0 < |h1ToBCF u x| := abs_pos.mpr hx
      have hsq_rpow : |h1ToBCF u x| ^ (2 : ℝ) = (h1ToBCF u x) ^ 2 := by
        norm_cast; exact sq_abs (h1ToBCF u x)
      have hsub : |h1ToBCF u x| ^ q = |h1ToBCF u x| ^ (q - 2) * (h1ToBCF u x) ^ 2 := by
        rw [← hsq_rpow, ← Real.rpow_add hxpos]; congr 1; ring
      have hpow : |h1ToBCF u x| ^ (q - 2) ≤ B := by
        rw [show |h1ToBCF u x| ^ (q - 2) = ((h1ToBCF u x) ^ 2) ^ ((q - 2) / 2) by
          rw [← hsq_rpow, ← Real.rpow_mul (abs_nonneg _)]; congr 1; ring]
        exact Real.rpow_le_rpow (sq_nonneg _) (h1ToBCF_sq_le_agmon u x) hq2
      rw [hsub]; exact mul_le_mul_of_nonneg_right hpow (sq_nonneg _)
  have hint_bcf : Integrable (fun x : ℝ ↦ |h1ToBCF u x| ^ q) volume := by
    have hmeas : AEStronglyMeasurable (fun x : ℝ ↦ |h1ToBCF u x| ^ q) volume :=
      ((h1ToBCF u).continuous.abs.rpow_const fun _ ↦ Or.inr hq0.le).aestronglyMeasurable
    refine ((integrable_sq_h1ToBCF u).const_mul B).mono' hmeas (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]; exact hpt x
  have hint : Integrable (fun x : ℝ ↦ |TauCeti.h1ValueL u x| ^ q) volume :=
    hint_bcf.congr ((coeFn_h1ToBCF_ae u).mono fun _ hx ↦ by dsimp only; rw [hx])
  refine ⟨hint, ?_⟩
  have heq : ∫ x : ℝ, |TauCeti.h1ValueL u x| ^ q = ∫ x : ℝ, |h1ToBCF u x| ^ q :=
    integral_congr_ae ((coeFn_h1ToBCF_ae u).mono fun _ hx ↦ by dsimp only; rw [hx])
  have hsq_int : ∫ x : ℝ, (h1ToBCF u x) ^ 2 = ‖TauCeti.h1ValueL u‖ ^ 2 := by
    have h1 : ∫ x : ℝ, (h1ToBCF u x) ^ 2 = ∫ x : ℝ, ‖TauCeti.h1ValueL u x‖ ^ 2 :=
      integral_congr_ae ((coeFn_h1ToBCF_ae u).mono fun _ hx ↦ by
        dsimp only; rw [hx, Real.norm_eq_abs, sq_abs])
    rw [h1, Lp.integral_norm_sq_eq_norm_sq]
  have hle : ∫ x : ℝ, |h1ToBCF u x| ^ q ≤ B * ‖TauCeti.h1ValueL u‖ ^ 2 := by
    rw [← hsq_int, ← MeasureTheory.integral_const_mul]
    exact integral_mono hint_bcf ((integrable_sq_h1ToBCF u).const_mul B) hpt
  rw [heq]; refine hle.trans ?_
  by_cases h0 : ‖TauCeti.h1ValueL u‖ = 0
  · simp [B, h0, Real.zero_rpow (by linarith : (q + 2) / 2 ≠ 0)]
  · have hpos : 0 < ‖TauCeti.h1ValueL u‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    refine le_of_eq ?_
    dsimp [B]
    rw [Real.mul_rpow (norm_nonneg _) (norm_nonneg _), ← Real.rpow_natCast ‖TauCeti.h1ValueL u‖ 2]
    calc ‖TauCeti.h1ValueL u‖ ^ ((q - 2) / 2) * ‖TauCeti.h1DerivL u‖ ^ ((q - 2) / 2) *
          ‖TauCeti.h1ValueL u‖ ^ (2 : ℝ)
        = (‖TauCeti.h1ValueL u‖ ^ ((q - 2) / 2) * ‖TauCeti.h1ValueL u‖ ^ (2 : ℝ)) *
            ‖TauCeti.h1DerivL u‖ ^ ((q - 2) / 2) := by ring
      _ = ‖TauCeti.h1ValueL u‖ ^ ((q + 2) / 2) * ‖TauCeti.h1DerivL u‖ ^ ((q - 2) / 2) := by
          rw [← Real.rpow_add hpos]; congr 2; ring

/-- **1D Gagliardo–Nirenberg inequality at exponent `2 * p`** (`1 < p`):
`|u| ^ (2 * p)` is integrable on `ℝ` and
`∫ x, |TauCeti.h1ValueL u x| ^ (2 * p) ≤ ‖u‖_{L²} ^ (p + 1) * ‖u'‖_{L²} ^ (p - 1)`. -/
theorem integral_rpow_two_mul_h1ValueL_le {p : ℝ} (hp : 1 < p)
    (u : TauCeti.W1p (volume : Measure ℝ) ⊤ 2) :
    Integrable (fun x : ℝ ↦ |TauCeti.h1ValueL u x| ^ (2 * p)) volume ∧
      ∫ x : ℝ, |TauCeti.h1ValueL u x| ^ (2 * p) ≤
        ‖TauCeti.h1ValueL u‖ ^ (p + 1) * ‖TauCeti.h1DerivL u‖ ^ (p - 1) := by
  have h := integral_rpow_h1ValueL_le_gagliardoNirenberg (q := 2 * p) (by linarith) u
  rwa [show (2 * p + 2) / 2 = p + 1 by ring, show (2 * p - 2) / 2 = p - 1 by ring] at h

private lemma abs_rpow_sq_eq (u : TauCeti.W1p (volume : Measure ℝ) ⊤ 2) (p x : ℝ) :
    (|TauCeti.h1ValueL u x| ^ p) ^ 2 = |TauCeti.h1ValueL u x| ^ (2 * p) := by
  rw [← Real.rpow_natCast (|TauCeti.h1ValueL u x| ^ p) 2, ← Real.rpow_mul (abs_nonneg _),
    Nat.cast_ofNat, mul_comm p 2]

/-- For `1 < p` and `u ∈ H¹(ℝ)`, `x ↦ |TauCeti.h1ValueL u x| ^ p` lies in `L²(ℝ)`. -/
theorem memLp_abs_rpow_h1ValueL {p : ℝ} (hp : 1 < p)
    (u : TauCeti.W1p (volume : Measure ℝ) ⊤ 2) :
    MemLp (fun x : ℝ ↦ |TauCeti.h1ValueL u x| ^ p) 2 volume := by
  have hmeas : AEStronglyMeasurable (fun x : ℝ ↦ |TauCeti.h1ValueL u x| ^ p) volume :=
    ((Lp.aestronglyMeasurable (TauCeti.h1ValueL u)).norm.aemeasurable.pow_const p)
      |>.aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq hmeas]
  exact (integral_rpow_two_mul_h1ValueL_le hp u).1.congr
    (Eventually.of_forall fun x ↦ (abs_rpow_sq_eq u p x).symm)

/-- For `1 < p` and `u ∈ H¹(ℝ)`, `TauCeti.h1ValueL u` lies in `L^{2p}(ℝ)`. -/
theorem memLp_two_mul_h1ValueL {p : ℝ} (hp : 1 < p)
    (u : TauCeti.W1p (volume : Measure ℝ) ⊤ 2) :
    MemLp (TauCeti.h1ValueL u) (ENNReal.ofReal (2 * p)) volume := by
  refine (integrable_norm_rpow_iff (Lp.aestronglyMeasurable _)
    (ENNReal.ofReal_ne_zero_iff.mpr (by linarith)) ENNReal.ofReal_ne_top).mp ?_
  rw [ENNReal.toReal_ofReal (by linarith)]
  simpa [Real.norm_eq_abs] using (integral_rpow_two_mul_h1ValueL_le hp u).1

private lemma norm_sq_toLp_abs_rpow_eq {p : ℝ} (hp : 1 < p)
    (u : TauCeti.W1p (volume : Measure ℝ) ⊤ 2) :
    ‖(memLp_abs_rpow_h1ValueL hp u).toLp (fun x : ℝ ↦ |TauCeti.h1ValueL u x| ^ p)‖ ^ 2 =
      ∫ x : ℝ, |TauCeti.h1ValueL u x| ^ (2 * p) := by
  refine (memLp_abs_rpow_h1ValueL hp u).norm_toLp_sq.trans (integral_congr_ae
    (Eventually.of_forall fun x ↦ ?_))
  dsimp only
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _), abs_rpow_sq_eq]

/-- The `L²(ℝ)` norm of `|u| ^ p` agrees with the `p`-th power of the `L^{2p}(ℝ)` norm of `u`. -/
theorem norm_toLp_two_mul_eq_norm_abs_rpow {p : ℝ} (hp : 1 < p)
    (u : TauCeti.W1p (volume : Measure ℝ) ⊤ 2) :
    ‖(memLp_two_mul_h1ValueL hp u).toLp (TauCeti.h1ValueL u)‖ ^ p =
      ‖(memLp_abs_rpow_h1ValueL hp u).toLp (fun x : ℝ ↦ |TauCeti.h1ValueL u x| ^ p)‖ := by
  have h2p_pos : (0 : ℝ) < 2 * p := by linarith
  have hL2p : ‖(memLp_two_mul_h1ValueL hp u).toLp (TauCeti.h1ValueL u)‖ =
      (∫ x : ℝ, |TauCeti.h1ValueL u x| ^ (2 * p)) ^ (1 / (2 * p)) := by
    rw [Lp.norm_toLp, toReal_eLpNorm,
      lpNorm_eq_integral_norm_rpow_toReal (ENNReal.ofReal_ne_zero_iff.mpr h2p_pos)
        ENNReal.ofReal_ne_top (Lp.aestronglyMeasurable _), ENNReal.toReal_ofReal h2p_pos.le]
    simp only [Real.norm_eq_abs, one_div]
  have hL2 : ‖(memLp_abs_rpow_h1ValueL hp u).toLp (fun x : ℝ ↦ |TauCeti.h1ValueL u x| ^ p)‖ =
      Real.sqrt (∫ x : ℝ, |TauCeti.h1ValueL u x| ^ (2 * p)) := by
    rw [← norm_sq_toLp_abs_rpow_eq hp u, Real.sqrt_sq (norm_nonneg _)]
  rw [hL2p, hL2, Real.sqrt_eq_rpow, ← Real.rpow_mul (integral_nonneg fun _ ↦
    Real.rpow_nonneg (abs_nonneg _) _)]
  congr 1; field_simp [h2p_pos.ne']

/-- **Gagliardo–Nirenberg `L^{2p}` norm bound**: for `1 < p` and `u ∈ H¹(ℝ)`,
`‖u‖_{L^{2p}}^p ≤ ‖u‖_{L²}^((p + 1) / 2) * ‖u'‖_{L²}^((p - 1) / 2)`. -/
theorem lp_two_mul_norm_rpow_le {p : ℝ} (hp : 1 < p)
    (u : TauCeti.W1p (volume : Measure ℝ) ⊤ 2) :
    ‖(memLp_two_mul_h1ValueL hp u).toLp (TauCeti.h1ValueL u)‖ ^ p ≤
      ‖TauCeti.h1ValueL u‖ ^ ((p + 1) / 2) * ‖TauCeti.h1DerivL u‖ ^ ((p - 1) / 2) := by
  rw [norm_toLp_two_mul_eq_norm_abs_rpow hp u]
  have hsq :
      ‖(memLp_abs_rpow_h1ValueL hp u).toLp (fun x : ℝ ↦ |TauCeti.h1ValueL u x| ^ p)‖ ^ 2 ≤
        ‖TauCeti.h1ValueL u‖ ^ (p + 1) * ‖TauCeti.h1DerivL u‖ ^ (p - 1) := by
    rw [norm_sq_toLp_abs_rpow_eq hp u]
    exact (integral_rpow_two_mul_h1ValueL_le hp u).2
  have hsqrt := Real.sqrt_le_sqrt hsq
  rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (Real.rpow_nonneg (norm_nonneg _) _),
    Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
    ← Real.rpow_mul (norm_nonneg _), ← Real.rpow_mul (norm_nonneg _)] at hsqrt
  simpa [div_eq_mul_inv] using hsqrt

/-- **`L²` norm bound for `|u| ^ p`**: for `1 < p` and `u ∈ H¹(ℝ)`,
`‖|u| ^ p‖_{L²} ≤ ‖u‖_{L²}^((p + 1) / 2) * ‖u'‖_{L²}^((p - 1) / 2)`. -/
theorem norm_toLp_abs_rpow_le {p : ℝ} (hp : 1 < p)
    (u : TauCeti.W1p (volume : Measure ℝ) ⊤ 2) :
    ‖(memLp_abs_rpow_h1ValueL hp u).toLp (fun x : ℝ ↦ |TauCeti.h1ValueL u x| ^ p)‖ ≤
      ‖TauCeti.h1ValueL u‖ ^ ((p + 1) / 2) * ‖TauCeti.h1DerivL u‖ ^ ((p - 1) / 2) := by
  rw [← norm_toLp_two_mul_eq_norm_abs_rpow hp u]
  exact lp_two_mul_norm_rpow_le hp u

/-- Pointwise power-difference bound: for `1 ≤ p` and `a, b ∈ ℝ`,
`|(|a| ^ p - |b| ^ p)| ≤ p * (max |a| |b|) ^ (p - 1) * |a - b|`. -/
theorem abs_rpow_sub_abs_rpow_le {p : ℝ} (hp : 1 ≤ p) (a b : ℝ) :
    |(|a| ^ p - |b| ^ p)| ≤ p * (max |a| |b|) ^ (p - 1) * |a - b| := by
  have hp0 : 0 ≤ p := by linarith
  have hp1 : 0 ≤ p - 1 := sub_nonneg.mpr hp
  have hcore : ∀ x y : ℝ, 0 ≤ x → x ≤ y → y ^ p - x ^ p ≤ p * y ^ (p - 1) * (y - x) := by
    intro x y hx hxy
    rcases hxy.eq_or_lt with rfl | hlt
    · simp
    · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ t ^ p)
        (fun t ↦ p * t ^ (p - 1)) hlt (Real.continuous_rpow_const hp0).continuousOn
        fun t ht ↦ Real.hasDerivAt_rpow_const (Or.inl (hx.trans_lt ht.1).ne')
      have hdiff : y ^ p - x ^ p = p * c ^ (p - 1) * (y - x) := by
        have hne : y - x ≠ 0 := sub_ne_zero.mpr hlt.ne'
        field_simp [hne] at hslope; linarith
      rw [hdiff]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (hx.trans hc.1.le) hc.2.le hp1) hp0)
        (sub_nonneg.mpr hlt.le)
  rcases le_total |a| |b| with hab | hba
  · have h1 := hcore |a| |b| (abs_nonneg a) hab
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow (abs_nonneg a) hab hp0)),
      max_eq_right hab]
    exact h1.trans (mul_le_mul_of_nonneg_left
      ((le_abs_self _).trans (by rw [abs_sub_comm a b]; exact abs_abs_sub_abs_le_abs_sub b a))
      (by positivity))
  · have h1 := hcore |b| |a| (abs_nonneg b) hba
    rw [abs_of_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow (abs_nonneg b) hba hp0)),
      max_eq_left hba]
    exact h1.trans (mul_le_mul_of_nonneg_left
      ((le_abs_self _).trans (abs_abs_sub_abs_le_abs_sub a b)) (by positivity))

/-! ### 3. Whole-line modified Poincaré inequality -/

/-- For every `w ∈ H¹(ℝ)` and any set `s : Set ℝ`, `(TauCeti.h1ValueL w) ^ 2` is integrable
on `s`. -/
theorem integrable_sq_h1ValueL_on (w : TauCeti.W1p (volume : Measure ℝ) ⊤ 2) (s : Set ℝ) :
    IntegrableOn (fun x : ℝ ↦ (TauCeti.h1ValueL w x) ^ 2) s volume := by
  have hint : Integrable (fun x : ℝ ↦ (TauCeti.h1ValueL w x) ^ 2) volume := by
    simpa [Real.norm_eq_abs, sq_abs] using (Lp.memLp (TauCeti.h1ValueL w)).integrable_sq
  exact hint.integrableOn

/-- **Explicit whole-line modified Poincaré inequality**: for `L > 0` and `w ∈ H¹(ℝ)`,
`∫ x in {|x| ≤ L}, w(x)^2 ≤ max 4 (12 * L^2) * (‖w'‖_{L²}^2 + ∫ x in {L ≤ |x|}, w(x)^2)`. -/
theorem setIntegral_le_poincare_wholeLine {L : ℝ} (hL : 0 < L)
    (w : TauCeti.W1p (volume : Measure ℝ) ⊤ 2) :
    ∫ x in {x : ℝ | |x| ≤ L}, (TauCeti.h1ValueL w x) ^ 2 ≤
      max 4 (12 * L ^ 2) *
        (‖TauCeti.h1DerivL w‖ ^ 2 + ∫ x in {x : ℝ | L ≤ |x|}, (TauCeti.h1ValueL w x) ^ 2) := by
  let u := h1ToBCF w
  have hu_int : Integrable (fun x : ℝ ↦ (u x) ^ 2) volume := integrable_sq_h1ToBCF w
  have hd_int : Integrable (fun x : ℝ ↦ (TauCeti.h1DerivL w x) ^ 2) volume := by
    simpa [Real.norm_eq_abs, sq_abs] using (Lp.memLp (TauCeti.h1DerivL w)).integrable_sq
  have hL2 : (∫ x : ℝ, (TauCeti.h1DerivL w x) ^ 2) = ‖TauCeti.h1DerivL w‖ ^ 2 := by
    simpa [Real.norm_eq_abs, sq_abs] using Lp.integral_norm_sq_eq_norm_sq (TauCeti.h1DerivL w)
  have hsub_ext : Icc L (2 * L) ⊆ {y : ℝ | L ≤ |y|} := fun y hy ↦ by
    change L ≤ |y|
    rw [abs_of_nonneg (hL.le.trans hy.1)]
    exact hy.1
  have h_ext_mono :
      (∫ y in Icc L (2 * L), (u y) ^ 2) ≤ ∫ y in {y : ℝ | L ≤ |y|}, (u y) ^ 2 :=
    setIntegral_mono_set hu_int.integrableOn (Eventually.of_forall fun _ ↦ sq_nonneg _)
      (Eventually.of_forall fun _ hy ↦ hsub_ext hy)
  have hpt : ∀ x ∈ Icc (-L) L, ∀ y ∈ Icc L (2 * L),
      (u x) ^ 2 ≤ 2 * (u y) ^ 2 + 6 * L * ‖TauCeti.h1DerivL w‖ ^ 2 := by
    intro x hx y hy
    have hxy : x ≤ y := hx.2.trans hy.1
    have hlen : y - x ≤ 3 * L := by linarith only [hx.1, hy.2]
    have hftc : u x = u y - ∫ t in x..y, TauCeti.h1DerivL w t := by
      linarith only [h1ToBCF_sub_eq_intervalIntegral w x y]
    have hcs : (∫ t in x..y, TauCeti.h1DerivL w t) ^ 2 ≤ (3 * L) * ‖TauCeti.h1DerivL w‖ ^ 2 := by
      rw [intervalIntegral.integral_of_le hxy]
      have hsq := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq
        (memLp_const (1 : ℝ)) ((Lp.memLp (TauCeti.h1DerivL w)).restrict (Ioc x y))
      have h1_int : ∫ _ in Ioc x y, (1 : ℝ) ^ 2 = y - x := by
        simp [Real.volume_real_Ioc_of_le hxy]
      have hd_le : ∫ t in Ioc x y, (TauCeti.h1DerivL w t) ^ 2 ≤ ‖TauCeti.h1DerivL w‖ ^ 2 := by
        rw [← hL2]
        exact setIntegral_le_integral hd_int (Eventually.of_forall fun _ ↦ sq_nonneg _)
      simp only [one_mul] at hsq
      rw [h1_int] at hsq
      exact hsq.trans (mul_le_mul hlen hd_le (integral_nonneg fun _ ↦ sq_nonneg _) (by positivity))
    have h2ab : (u y - ∫ t in x..y, TauCeti.h1DerivL w t) ^ 2 ≤
        2 * (u y) ^ 2 + 2 * (∫ t in x..y, TauCeti.h1DerivL w t) ^ 2 :=
      calc (u y - ∫ t in x..y, TauCeti.h1DerivL w t) ^ 2
          ≤ (u y - ∫ t in x..y, TauCeti.h1DerivL w t) ^ 2 +
              (u y + ∫ t in x..y, TauCeti.h1DerivL w t) ^ 2 :=
            le_add_of_nonneg_right (sq_nonneg _)
        _ = 2 * (u y) ^ 2 + 2 * (∫ t in x..y, TauCeti.h1DerivL w t) ^ 2 := by ring
    rw [hftc]; linarith only [hcs, h2ab]
  have havg : ∀ x ∈ Icc (-L) L,
      (u x) ^ 2 ≤ (2 / L) * (∫ y in {y : ℝ | L ≤ |y|}, (u y) ^ 2) +
        6 * L * ‖TauCeti.h1DerivL w‖ ^ 2 := fun x hx ↦ by
    have hvol : volume.real (Icc L (2 * L)) = L := by
      rw [Real.volume_real_Icc_of_le (by linarith)]; ring
    have hI : L * (u x) ^ 2 ≤
        2 * (∫ y in Icc L (2 * L), (u y) ^ 2) + L * (6 * L * ‖TauCeti.h1DerivL w‖ ^ 2) :=
      calc L * (u x) ^ 2
          = ∫ _ in Icc L (2 * L), (u x) ^ 2 := by rw [setIntegral_const, smul_eq_mul, hvol]
        _ ≤ ∫ y in Icc L (2 * L), (2 * (u y) ^ 2 + 6 * L * ‖TauCeti.h1DerivL w‖ ^ 2) :=
              setIntegral_mono_on continuous_const.integrableOn_Icc
                (((h1ToBCF w).continuous.pow 2 |>.const_mul 2 |>.add continuous_const)
                  |>.integrableOn_Icc)
                measurableSet_Icc (fun y hy ↦ hpt x hx y hy)
        _ = 2 * (∫ y in Icc L (2 * L), (u y) ^ 2) + L * (6 * L * ‖TauCeti.h1DerivL w‖ ^ 2) := by
              rw [integral_add (hu_int.integrableOn.const_mul 2) continuous_const.integrableOn_Icc,
                MeasureTheory.integral_const_mul, setIntegral_const, smul_eq_mul, hvol]
    have hdiv : (u x) ^ 2 ≤
        (2 / L) * (∫ y in Icc L (2 * L), (u y) ^ 2) + 6 * L * ‖TauCeti.h1DerivL w‖ ^ 2 := by
      refine (mul_le_mul_iff_right₀ hL).mp ?_
      calc L * (u x) ^ 2
          ≤ 2 * (∫ y in Icc L (2 * L), (u y) ^ 2) + L * (6 * L * ‖TauCeti.h1DerivL w‖ ^ 2) := hI
        _ = L * ((2 / L) * (∫ y in Icc L (2 * L), (u y) ^ 2) +
              6 * L * ‖TauCeti.h1DerivL w‖ ^ 2) := by field_simp [hL.ne']
    exact hdiv.trans (by gcongr)
  have hset_eq : {x : ℝ | |x| ≤ L} = Icc (-L) L := by ext x; simp [abs_le]
  have hI_u : ∫ x in {x : ℝ | |x| ≤ L}, (u x) ^ 2 ≤
      4 * (∫ y in {y : ℝ | L ≤ |y|}, (u y) ^ 2) + 12 * L ^ 2 * ‖TauCeti.h1DerivL w‖ ^ 2 := by
    rw [hset_eq]
    have hvol : volume.real (Icc (-L) L) = 2 * L := by
      rw [Real.volume_real_Icc_of_le (by linarith)]; ring
    calc ∫ x in Icc (-L) L, (u x) ^ 2
        ≤ ∫ _ in Icc (-L) L,
            ((2 / L) * (∫ y in {y : ℝ | L ≤ |y|}, (u y) ^ 2) +
              6 * L * ‖TauCeti.h1DerivL w‖ ^ 2) :=
            setIntegral_mono_on hu_int.integrableOn continuous_const.integrableOn_Icc
              measurableSet_Icc havg
      _ = (2 * L) * ((2 / L) * (∫ y in {y : ℝ | L ≤ |y|}, (u y) ^ 2) +
            6 * L * ‖TauCeti.h1DerivL w‖ ^ 2) := by rw [setIntegral_const, smul_eq_mul, hvol]
      _ = 4 * (∫ y in {y : ℝ | L ≤ |y|}, (u y) ^ 2) + 12 * L ^ 2 * ‖TauCeti.h1DerivL w‖ ^ 2 := by
            field_simp [hL.ne']; ring
  have hcongr1 : ∫ x in {x : ℝ | |x| ≤ L}, (TauCeti.h1ValueL w x) ^ 2 =
      ∫ x in {x : ℝ | |x| ≤ L}, (u x) ^ 2 :=
    setIntegral_congr_ae (measurableSet_le continuous_abs.measurable measurable_const)
      ((coeFn_h1ToBCF_ae w).mono fun _ hx _ ↦ by rw [hx])
  have hcongr2 : ∫ y in {y : ℝ | L ≤ |y|}, (u y) ^ 2 =
      ∫ y in {y : ℝ | L ≤ |y|}, (TauCeti.h1ValueL w y) ^ 2 :=
    setIntegral_congr_ae (measurableSet_le measurable_const continuous_abs.measurable)
      ((coeFn_h1ToBCF_ae w).mono fun _ hy _ ↦ by rw [hy])
  rw [hcongr1]
  refine hI_u.trans ?_
  rw [hcongr2]
  have hIext_nn : 0 ≤ ∫ y in {y : ℝ | L ≤ |y|}, (TauCeti.h1ValueL w y) ^ 2 :=
    integral_nonneg fun _ ↦ sq_nonneg _
  have hD_nn : 0 ≤ ‖TauCeti.h1DerivL w‖ ^ 2 := sq_nonneg _
  calc 4 * (∫ y in {y : ℝ | L ≤ |y|}, (TauCeti.h1ValueL w y) ^ 2) +
        12 * L ^ 2 * ‖TauCeti.h1DerivL w‖ ^ 2
      ≤ max 4 (12 * L ^ 2) * (∫ y in {y : ℝ | L ≤ |y|}, (TauCeti.h1ValueL w y) ^ 2) +
          max 4 (12 * L ^ 2) * ‖TauCeti.h1DerivL w‖ ^ 2 :=
        by gcongr; exacts [le_max_left _ _, le_max_right _ _]
    _ = max 4 (12 * L ^ 2) *
          (‖TauCeti.h1DerivL w‖ ^ 2 + ∫ y in {y : ℝ | L ≤ |y|}, (TauCeti.h1ValueL w y) ^ 2) := by
        ring

/-- **Whole-line modified Poincaré inequality**: for every `L > 0`, there exists `Cstar > 0`
such that for all `w ∈ H¹(ℝ)`,
`∫ x in {|x| ≤ L}, w(x)^2 ≤ Cstar * (‖w'‖_{L²}^2 + ∫ x in {L ≤ |x|}, w(x)^2)`. -/
theorem exists_poincare_wholeLine_const {L : ℝ} (hL : 0 < L) :
    ∃ Cstar : ℝ, 0 < Cstar ∧ ∀ w : TauCeti.W1p (volume : Measure ℝ) ⊤ 2,
      ∫ x in {x : ℝ | |x| ≤ L}, (TauCeti.h1ValueL w x) ^ 2 ≤
        Cstar * (‖TauCeti.h1DerivL w‖ ^ 2 + ∫ x in {x : ℝ | L ≤ |x|}, (TauCeti.h1ValueL w x) ^ 2) :=
  ⟨max 4 (12 * L ^ 2), lt_of_lt_of_le (by norm_num) (le_max_left _ _),
    setIntegral_le_poincare_wholeLine hL⟩


end Papers.arxiv_2302_08114
