module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olga S. Rozanova, Maria I. Delova, "On
   Multidimensional Axisymmetric Oscillations of a Collisional Cold Plasma", arXiv:2301.00782,
   https://arxiv.org/abs/2301.00782. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_00782.Characteristics
public import Papers.arxiv_2301_00782.Defs

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.ODE.GlobalSolution
import TauCeti.Analysis.ODE.Gronwall

/-!
# Overdamped Characteristic ODEs and Exponential Decay in the Large-Friction Regime

Overdamped eigenvalue decomposition, global existence, and sharp `O(exp(-(ν - √(ν^2 - 4))/2 t))`
decay of characteristic solutions `(F, G)` (`\eqref{GFexp2}`, Section 5,
  `lines 715–719`) for Olga S.
Rozanova and Maria I. Delova, *On Radially Symmetric Oscillations of a Collisional Cold Plasma*
(`arXiv:2301.00782`).

## Main declarations

* `overdampedDisc`, `overdampedLambda1`, `overdampedLambda2`
* `hasDerivWithinAt_eigComb1`, `hasDerivWithinAt_eigComb2`
* `exists_global_characteristicFG_overdamped`, `overdamped_characteristicFG_decay`

## Source correspondence

- `Radial_EP_friction_corr3.tex`, Section 5 (`\eqref{GFexp2}`,
  `lines 715–719`).

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set MeasureTheory
open scoped Matrix Topology InnerProductSpace

namespace Papers.arxiv_2301_00782

/-! ### Private Calculus, ODE, and Gronwall Helpers -/

section PrivateHelpers

private lemma exp_one_le_four : Real.exp 1 ≤ 4 := by
  have hh : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    rw [← inv_inv (Real.exp (1 / 2 : ℝ)), ← Real.exp_neg]
    exact (inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2)
      (by linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))])).trans_eq (by norm_num)
  calc Real.exp 1 = Real.exp (1 / 2) * Real.exp (1 / 2) := by rw [← Real.exp_add]; norm_num
    _ ≤ 2 * 2 := mul_self_le_mul_self (Real.exp_pos _).le hh
    _ = 4 := by norm_num

private lemma abs_sub3 (a b c : ℝ) : |a - b - c| ≤ |a| + |b| + |c| := by
  linarith [abs_sub (a - b) c, abs_sub a b]

private lemma abs_mul_sub_le {a₁ a₂ b₁ b₂ R₁ R₂ : ℝ} (ha₂ : |a₂| ≤ R₁) (hb₁ : |b₁| ≤ R₂) :
    |a₁ * b₁ - a₂ * b₂| ≤ R₂ * |a₁ - a₂| + R₁ * |b₁ - b₂| := by
  rw [show a₁ * b₁ - a₂ * b₂ = (a₁ - a₂) * b₁ + a₂ * (b₁ - b₂) by ring]
  have ha := abs_add_le ((a₁ - a₂) * b₁) (a₂ * (b₁ - b₂)); rw [abs_mul, abs_mul] at ha
  nlinarith [ha, ha₂, hb₁, abs_nonneg (a₁ - a₂), abs_nonneg (b₁ - b₂)]

private lemma abs_sub_mul_le_add {x y l : ℝ} (hl : 0 < l) : |x| ≤ |x + l * y| + l * |y| := by
  have h1 := abs_sub (x + l * y) (l * y)
  rwa [add_sub_cancel_right, abs_mul, abs_of_pos hl] at h1

private lemma am_gm_eps {ε : ℝ} (hε : 0 < ε) (a b : ℝ) :
    2 * a * b ≤ ε * a ^ 2 + b ^ 2 / ε := by
  have h1 : (ε * a - b) ^ 2 = (ε * a ^ 2 + b ^ 2 / ε - 2 * a * b) * ε := by
    field_simp [hε.ne']; ring
  nlinarith only [sq_nonneg (ε * a - b), hε, h1]

private lemma abs_le_of_sq_le_sq {x y : ℝ} (hy : 0 ≤ y) (h : x ^ 2 ≤ y ^ 2) : |x| ≤ y := by
  nlinarith only [h, abs_nonneg x, sq_abs x, hy]

private lemma sum_abs_le_of_sum_sq_le {x y R : ℝ} (hR : 0 ≤ R) (h : x ^ 2 + y ^ 2 ≤ R ^ 2) :
    |x| + |y| ≤ 2 * R := by
  have h1 : (|x| + |y|) ^ 2 ≤ (2 * R) ^ 2 := by
    nlinarith only [h, sq_nonneg (|x| - |y|), sq_abs x, sq_abs y]
  nlinarith only [h1, abs_nonneg x, abs_nonneg y, hR]

private theorem antitoneOn_of_hasDerivWithinAt_nonpos' {J : Set ℝ} (hJ : J.OrdConnected)
    {f f' : ℝ → ℝ} (hf : ∀ t ∈ J, HasDerivWithinAt f (f' t) J t)
    (hnonpos : ∀ t ∈ J, f' t ≤ 0) : AntitoneOn f J :=
  antitoneOn_of_deriv_nonpos hJ.convex (fun t ht ↦ (hf t ht).continuousWithinAt)
    (fun t ht ↦ ((hf t (interior_subset ht)).hasDerivAt (mem_nhds_iff.mpr
      ⟨interior J, interior_subset, isOpen_interior, ht⟩)).differentiableAt.differentiableWithinAt)
    (fun t ht ↦ by
      rw [((hf t (interior_subset ht)).hasDerivAt
        (mem_nhds_iff.mpr ⟨interior J, interior_subset, isOpen_interior, ht⟩)).deriv]
      exact hnonpos t (interior_subset ht))

private theorem integral_eq_sub_of_hasDerivWithinAt_on {J : Set ℝ} (hJ : J.OrdConnected)
    {a b : ℝ} (ha : a ∈ J) (hb : b ∈ J) (hab : a ≤ b) {f f' : ℝ → ℝ}
    (hf : ∀ t ∈ J, HasDerivWithinAt f (f' t) J t) (hf' : ContinuousOn f' J) :
    ∫ τ in a..b, f' τ = f b - f a := by
  have hsub : Icc a b ⊆ J := hJ.out ha hb
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
    (fun s hs ↦ ((hf s (hsub hs)).mono hsub).continuousWithinAt)
    (fun s hs ↦ (hf s (hsub (Ioo_subset_Icc_self hs))).hasDerivAt
      (mem_nhds_iff.mpr ⟨Ioo a b, Ioo_subset_Icc_self.trans hsub, isOpen_Ioo, hs⟩))
    ((hf'.mono hsub).intervalIntegrable_of_Icc hab)

private lemma intervalIntegrable_of_continuousOn_Ici {f : ℝ → ℝ}
    (hf : ContinuousOn f (Ici 0)) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable f volume a b :=
  (hf.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr ha))).intervalIntegrable_of_Icc hab

private lemma integral_mono_Ici {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Ici 0)) (hg : ContinuousOn g (Ici 0))
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hle : ∀ τ ∈ Icc a b, f τ ≤ g τ) :
    ∫ τ in a..b, f τ ≤ ∫ τ in a..b, g τ :=
  intervalIntegral.integral_mono_on hab (intervalIntegrable_of_continuousOn_Ici hf ha hab)
    (intervalIntegrable_of_continuousOn_Ici hg ha hab) hle

private theorem antitoneOn_exp_shift {J : Set ℝ} (hJ : J.OrdConnected) (a α : ℝ)
    {E E' I g : ℝ → ℝ} (hE : ∀ s ∈ J, HasDerivWithinAt E (E' s) J s)
    (hI : ∀ s ∈ J, HasDerivWithinAt I (g s) J s) (hle : ∀ s ∈ J, E' s ≤ (-α + g s) * E s) :
    AntitoneOn (fun s ↦ E s * Real.exp (α * (s - a) - I s)) J :=
  antitoneOn_of_hasDerivWithinAt_nonpos' hJ
    (fun s hs ↦ (hE s hs).mul (((((hasDerivWithinAt_id s J).sub_const a).const_mul α).sub
      (hI s hs)).exp.congr_deriv (by dsimp only [Pi.sub_apply, id_eq])))
    (fun s hs ↦ by
      have hfac := mul_nonpos_of_nonpos_of_nonneg (by linarith only [hle s hs] :
        E' s + (α - g s) * E s ≤ 0) (Real.exp_pos (α * (s - a) - I s)).le
      linarith only [hfac, show E' s * Real.exp (α * (s - a) - I s) +
        E s * (Real.exp (α * (s - a) - I s) * (α * 1 - g s)) =
        (E' s + (α - g s) * E s) * Real.exp (α * (s - a) - I s) by ring])

private theorem exp_integral_decay {a α : ℝ} {E E' I g : ℝ → ℝ}
    (hE : ∀ s ∈ Ici a, HasDerivWithinAt E (E' s) (Ici a) s)
    (hI : ∀ s ∈ Ici a, HasDerivWithinAt I (g s) (Ici a) s) (hIa : I a = 0)
    (hle : ∀ s ∈ Ici a, E' s ≤ (-α + g s) * E s) {t : ℝ} (ht : a ≤ t) :
    E t ≤ E a * Real.exp (-α * (t - a) + I t) := by
  have h0 := antitoneOn_exp_shift ordConnected_Ici a α hE hI hle (le_rfl : a ≤ a) ht ht
  simp only [sub_self, mul_zero, hIa, Real.exp_zero, mul_one] at h0
  have hmul := mul_le_mul_of_nonneg_right h0 (Real.exp_pos (-α * (t - a) + I t)).le
  rwa [mul_assoc, ← Real.exp_add,
    show (α * (t - a) - I t) + (-α * (t - a) + I t) = 0 by ring, Real.exp_zero, mul_one] at hmul

private theorem exp_decay_of_deriv_le_on {J : Set ℝ} (hJ : J.OrdConnected) {a α β : ℝ}
    (hα : 0 < α) (hβ : 0 ≤ β) (ha : a ∈ J) {f f' : ℝ → ℝ}
    (hf : ∀ t ∈ J, HasDerivWithinAt f (f' t) J t)
    (hle : ∀ t ∈ J, f' t ≤ -α * f t + β) {t : ℝ} (ht : t ∈ J) (hat : a ≤ t) :
    f t ≤ f a * Real.exp (-α * (t - a)) + β / α := by
  have h0 := antitoneOn_exp_shift hJ a α (fun s hs ↦ (hf s hs).sub_const (β / α))
    (fun s _ ↦ hasDerivWithinAt_const s J 0)
    (fun s hs ↦ by have := mul_div_cancel₀ β hα.ne'; linarith only [hle s hs, this]) ha ht hat
  simp only [sub_self, mul_zero, sub_zero, Real.exp_zero, mul_one] at h0
  have hmul := mul_le_mul_of_nonneg_right h0 (Real.exp_pos (-α * (t - a))).le
  rw [mul_assoc, ← Real.exp_add, show α * (t - a) + -α * (t - a) = 0 by ring,
    Real.exp_zero, mul_one, sub_mul] at hmul
  linarith only [hmul, show 0 ≤ (β / α) * Real.exp (-α * (t - a)) by positivity]

private theorem hasDerivWithinAt_integral_Ici {g : ℝ → ℝ} (hg : ContinuousOn g (Ici 0))
    {s : ℝ} (hs : s ∈ Ici (0 : ℝ)) :
    HasDerivWithinAt (fun x ↦ ∫ τ in (0 : ℝ)..x, g τ) (g s) (Ici 0) s := by
  have hs0 : (0 : ℝ) ≤ s := hs; have hs1 : (0 : ℝ) ≤ s + 1 := by linarith
  let gext : ℝ → ℝ := fun τ ↦ g (Set.projIcc 0 (s + 1) hs1 τ)
  have hgext : Continuous gext :=
    (hg.mono Icc_subset_Ici_self).comp_continuous (continuous_subtype_val.comp continuous_projIcc)
      fun _ ↦ Subtype.coe_prop _
  have hd : HasDerivWithinAt (fun x ↦ ∫ τ in (0 : ℝ)..x, gext τ) (gext s) (Icc 0 (s + 1)) s :=
    (intervalIntegral.integral_hasDerivAt_right (hgext.intervalIntegrable _ _)
      hgext.measurable.stronglyMeasurable.stronglyMeasurableAtFilter
      hgext.continuousAt).hasDerivWithinAt
  have heq : EqOn (fun x ↦ ∫ τ in (0 : ℝ)..x, g τ) (fun x ↦ ∫ τ in (0 : ℝ)..x, gext τ)
      (Icc 0 (s + 1)) := fun x hx ↦ intervalIntegral.integral_congr fun τ hτ ↦ by
    have hτ' : τ ∈ Icc (0 : ℝ) (s + 1) := by
      simpa only [min_self, max_self] using
        Icc_subset_Icc (min_le_min le_rfl hx.1) (max_le_max hs1 hx.2) hτ
    simp [gext, Set.projIcc_of_mem hs1 hτ']
  have hgs : gext s = g s := by
    simp [gext, Set.projIcc_of_mem hs1 (⟨hs0, by linarith⟩ : s ∈ Icc 0 (s + 1))]
  rw [← hgs]; exact (hd.congr heq (heq ⟨hs0, by linarith⟩)).mono_of_mem_nhdsWithin
    (mem_nhdsWithin.mpr ⟨Iio (s + 1), isOpen_Iio, lt_add_one s, fun z hz ↦ ⟨hz.2, le_of_lt hz.1⟩⟩)

private theorem continuousOn_exp_conv {α : ℝ} {g : ℝ → ℝ} (hg : ContinuousOn g (Ici 0)) :
    ContinuousOn (fun r ↦ ∫ τ in (0 : ℝ)..r, Real.exp (-α * (r - τ)) * g τ) (Ici 0) := by
  have heq : (fun r ↦ ∫ τ in (0 : ℝ)..r, Real.exp (-α * (r - τ)) * g τ) =
      fun r ↦ Real.exp (-α * r) * ∫ τ in (0 : ℝ)..r, Real.exp (α * τ) * g τ := by
    ext r; rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun τ _ ↦ by
      rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
  rw [heq]; exact (by fun_prop : Continuous fun r ↦ Real.exp (-α * r)).continuousOn.mul
    (fun r hr ↦ (hasDerivWithinAt_integral_Ici
      ((by fun_prop : Continuous fun τ ↦ Real.exp (α * τ)).continuousOn.mul hg)
      hr).continuousWithinAt)

private theorem linear_damped_abs_bound {α : ℝ} (_hα : 0 < α) {w w' a b : ℝ → ℝ}
    (hw : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt w (w' t) (Ici 0) t)
    (ha_c : ContinuousOn a (Ici 0)) (ha_ge : ∀ t ∈ Ici (0 : ℝ), α ≤ a t)
    (hb_c : ContinuousOn b (Ici 0)) (heq : ∀ t ∈ Ici (0 : ℝ), w' t = -a t * w t + b t)
    {t : ℝ} (ht : 0 ≤ t) :
    |w t| ≤ |w 0| * Real.exp (-α * t) + ∫ τ in (0 : ℝ)..t, Real.exp (-α * (t - τ)) * |b τ| := by
  let A : ℝ → ℝ := fun s ↦ ∫ τ in (0 : ℝ)..s, a τ
  have hA_d : ∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt A (a s) (Ici 0) s :=
    fun s hs ↦ hasDerivWithinAt_integral_Ici ha_c hs
  have hA_c : ContinuousOn A (Ici 0) := fun s hs ↦ (hA_d s hs).continuousWithinAt
  have hA_anti := antitoneOn_of_hasDerivWithinAt_nonpos' ordConnected_Ici (f' := fun s ↦ α - a s)
    (fun s hs ↦ (((hasDerivWithinAt_id s (Ici 0)).const_mul α).sub (hA_d s hs)).congr_deriv
      (by ring)) (fun s hs ↦ by linarith only [ha_ge s hs])
  have hA_diff : ∀ {τ s : ℝ}, 0 ≤ τ → τ ≤ s → α * (s - τ) ≤ A s - A τ := fun hτ hτs ↦ by
    have := hA_anti hτ (hτ.trans hτs) hτs; simp only [Pi.sub_apply, id_eq] at this
    linarith only [this]
  have hftc := integral_eq_sub_of_hasDerivWithinAt_on ordConnected_Ici (le_rfl : (0 : ℝ) ∈ Ici 0)
    ht ht (f := fun s ↦ w s * Real.exp (A s)) (f' := fun s ↦ b s * Real.exp (A s))
    (fun s hs ↦ ((hw s hs).mul (hA_d s hs).exp).congr_deriv (by rw [heq s hs]; ring))
    (hb_c.mul (Real.continuous_exp.comp_continuousOn hA_c))
  dsimp only [A] at hftc; simp only [intervalIntegral.integral_same, Real.exp_zero, mul_one] at hftc
  have hmul := congrArg (fun x ↦ x * Real.exp (-A t)) hftc
  rw [← intervalIntegral.integral_mul_const, sub_mul, mul_assoc, ← Real.exp_add, add_neg_cancel,
    Real.exp_zero, mul_one,
    intervalIntegral.integral_congr (g := fun τ ↦ b τ * Real.exp (A τ - A t)) fun τ _ ↦ by
      rw [mul_assoc, ← Real.exp_add]; dsimp only [A]; rw [← sub_eq_add_neg]] at hmul
  have htri := (congrArg abs (show w t = w 0 * Real.exp (-A t) +
      ∫ τ in (0 : ℝ)..t, b τ * Real.exp (A τ - A t) by linarith only [hmul])).trans_le
    (abs_add_le (w 0 * Real.exp (-A t)) _)
  rw [abs_mul, Real.abs_exp] at htri
  have hA0 : α * t ≤ A t := by
    have := hA_diff le_rfl ht; dsimp only [A] at this
    simpa [intervalIntegral.integral_same] using this
  have hterm1 := mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (by linarith only [hA0] : -A t ≤ -α * t)) (abs_nonneg (w 0))
  have hterm2 := (intervalIntegral.abs_integral_le_integral_abs ht).trans
    (integral_mono_Ici
      ((hb_c.mul (Real.continuous_exp.comp_continuousOn (hA_c.sub continuousOn_const))).abs)
      ((by fun_prop : Continuous fun τ ↦ Real.exp (-α * (t - τ))).continuousOn.mul hb_c.abs)
      le_rfl ht fun τ hτ ↦ by
        dsimp only [Pi.mul_apply, Function.comp_apply, Pi.sub_apply]
        rw [abs_mul, Real.abs_exp, mul_comm]
        exact mul_le_mul_of_nonneg_right
          (Real.exp_le_exp.mpr (by linarith only [hA_diff hτ.1 hτ.2] : A τ - A t ≤ -α * (t - τ)))
          (abs_nonneg _))
  simp only [Pi.mul_apply, Function.comp_apply, Pi.sub_apply] at hterm2
  linarith only [htri, hterm1, hterm2]

private theorem int_exp_conv_le {α : ℝ} (hα : 0 < α) {g : ℝ → ℝ}
    (hg_nn : ∀ τ ∈ Ici (0 : ℝ), 0 ≤ g τ) (hg_c : ContinuousOn g (Ici 0)) {t : ℝ} (ht : 0 ≤ t) :
    (∫ r in (0 : ℝ)..t, ∫ τ in (0 : ℝ)..r, Real.exp (-α * (r - τ)) * g τ) ≤
      (1 / α) * ∫ τ in (0 : ℝ)..t, g τ := by
  let Fc : ℝ → ℝ := fun r ↦ ∫ τ in (0 : ℝ)..r, Real.exp (-α * (r - τ)) * g τ
  have heq : Fc = fun r ↦ Real.exp (-α * r) * ∫ τ in (0 : ℝ)..r, Real.exp (α * τ) * g τ := by
    ext r; dsimp only [Fc]; rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun τ _ ↦ by
      rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
  have hF_d : ∀ r ∈ Ici (0 : ℝ), HasDerivWithinAt Fc (g r - α * Fc r) (Ici 0) r := fun r hr ↦ by
    rw [heq]
    have hd1 := (((hasDerivWithinAt_id r (Ici 0)).const_mul (-α)).exp.congr_deriv
      (by simp; ring) :
      HasDerivWithinAt (fun x ↦ Real.exp (-α * x)) (-α * Real.exp (-α * r)) (Ici 0) r)
    have hd2 := hasDerivWithinAt_integral_Ici
      ((by fun_prop : Continuous fun τ ↦ Real.exp (α * τ)).continuousOn.mul hg_c) hr
    refine (hd1.mul hd2).congr_deriv ?_; dsimp only [Pi.mul_apply]
    have hexp : Real.exp (-α * r) * Real.exp (α * r) = 1 := by
      rw [← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero]
    calc (-α * Real.exp (-α * r)) * (∫ τ in (0 : ℝ)..r, Real.exp (α * τ) * g τ) +
          Real.exp (-α * r) * (Real.exp (α * r) * g r)
        = (Real.exp (-α * r) * Real.exp (α * r)) * g r -
            α * (Real.exp (-α * r) * ∫ τ in (0 : ℝ)..r, Real.exp (α * τ) * g τ) := by ring
      _ = g r - α * (Real.exp (-α * r) * ∫ τ in (0 : ℝ)..r, Real.exp (α * τ) * g τ) := by
            rw [hexp, one_mul]
  have hftc := integral_eq_sub_of_hasDerivWithinAt_on ordConnected_Ici (le_rfl : (0 : ℝ) ∈ Ici 0)
    ht ht hF_d (hg_c.sub (continuousOn_const.mul (continuousOn_exp_conv hg_c)))
  have hsub := intervalIntegral.integral_sub (f := g) (g := fun r ↦ α * Fc r) (μ := volume)
    (intervalIntegrable_of_continuousOn_Ici hg_c le_rfl ht)
    (intervalIntegrable_of_continuousOn_Ici
      (continuousOn_const.mul (continuousOn_exp_conv (α := α) hg_c)) le_rfl ht)
  rw [hsub, intervalIntegral.integral_const_mul] at hftc
  have hFc_t : 0 ≤ Fc t := intervalIntegral.integral_nonneg ht fun τ hτ ↦
    mul_nonneg (Real.exp_pos _).le (hg_nn τ hτ.1)
  have hFc_0 : Fc 0 = 0 := intervalIntegral.integral_same
  rw [one_div_mul_eq_div, le_div_iff₀ hα]; linarith only [hftc, hFc_t, hFc_0]

private lemma continuousOn_lt_zero_of_first_exit {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b)) (hfa : f a < 0)
    (hstep : ∀ t ∈ Icc a b, a < t → (∀ s ∈ Icc a t, f s ≤ 0) → f t < 0) :
    ∀ t ∈ Icc a b, f t < 0 := by
  have _ := hab
  by_contra hnot; push Not at hnot; obtain ⟨t₀, ht₀, hft₀⟩ := hnot
  set t_star := sInf {t ∈ Icc a b | 0 ≤ f t}
  have hb : BddBelow {t ∈ Icc a b | 0 ≤ f t} := ⟨a, fun _ hz ↦ hz.1.1⟩
  have ht_star : t_star ∈ {t ∈ Icc a b | 0 ≤ f t} :=
    (hf.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici).csInf_mem ⟨t₀, ht₀, hft₀⟩ hb
  have ha_lt : a < t_star := lt_of_le_of_ne ht_star.1.1 fun h ↦ by
    rw [← h] at ht_star; linarith [ht_star.2]
  have h_le : ∀ s ∈ Icc a t_star, f s ≤ 0 := fun s hs ↦ by
    rcases eq_or_lt_of_le hs.2 with rfl | hlt
    · have hsub_ab : Ico a t_star ⊆ Icc a b :=
        Ico_subset_Icc_self.trans (Icc_subset_Icc_right ht_star.1.2)
      have hne : NeBot (𝓝[Ico a t_star] t_star) := mem_closure_iff_nhdsWithin_neBot.mp
        (by rw [closure_Ico ha_lt.ne]; exact right_mem_Icc.mpr ha_lt.le)
      refine le_of_tendsto ((hf t_star ht_star.1).mono_left (nhdsWithin_mono t_star hsub_ab))
        (eventually_nhdsWithin_of_forall fun x hx ↦ ?_)
      by_contra hgt; push Not at hgt
      exact absurd (csInf_le hb ⟨hsub_ab hx, hgt.le⟩) (not_le_of_gt hx.2)
    · by_contra hgt; push Not at hgt
      exact absurd (csInf_le hb ⟨⟨hs.1, hlt.le.trans ht_star.1.2⟩, hgt.le⟩) (not_le_of_gt hlt)
  exact not_lt_of_ge ht_star.2 (hstep t_star ht_star.1 ha_lt h_le)

private lemma not_hasDerivWithinAt_Icc_pos_of_min {a t_star f' : ℝ} {f : ℝ → ℝ}
    (ha : a < t_star) (hf : HasDerivWithinAt f f' (Icc a t_star) t_star)
    (hf' : 0 < f') (hmin : ∀ s ∈ Icc a t_star, f t_star ≤ f s) : False := by
  obtain ⟨δ, hδ, h⟩ := Metric.tendsto_nhdsWithin_nhds.mp
    (hasDerivWithinAt_iff_tendsto_slope.mp hf) (f' / 2) (half_pos hf')
  set s := max a (t_star - δ / 2); have hs_lt : s < t_star := max_lt ha (by linarith only [hδ])
  have hs_ge : t_star - δ / 2 ≤ s := le_max_right _ _
  have hslope := (abs_lt.mp (h ⟨⟨le_max_left _ _, hs_lt.le⟩, hs_lt.ne⟩ (by
    rw [Real.dist_eq, abs_of_neg (by linarith only [hs_lt])]
    linarith only [hs_ge, hδ]))).1
  rw [slope_def_field] at hslope
  have hnonpos : (f s - f t_star) / (s - t_star) ≤ 0 := div_nonpos_of_nonneg_of_nonpos
    (sub_nonneg.mpr (hmin s ⟨le_max_left _ _, hs_lt.le⟩)) (sub_nonpos.mpr hs_lt.le)
  dsimp only [s] at hnonpos; linarith [hslope, hf', hnonpos]

private def clamp2R (R x : ℝ) : ℝ := max (-R) (min R x)

private lemma abs_clamp2R_le {R : ℝ} (hR : 0 ≤ R) (x : ℝ) : |clamp2R R x| ≤ R := by
  unfold clamp2R; rw [abs_le]; exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

private lemma clamp2R_eq_self {R x : ℝ} (hx : |x| ≤ R) : clamp2R R x = x := by
  rw [abs_le] at hx; unfold clamp2R; rw [min_eq_right hx.2, max_eq_right hx.1]

private lemma abs_clamp2R_sub_le (R x y : ℝ) : |clamp2R R x - clamp2R R y| ≤ |x - y| := by
  have h1 := abs_max_sub_max_le_max (-R) (min R x) (-R) (min R y)
  have h2 := abs_min_sub_min_le_max R x R y; simp only [sub_self, abs_zero] at h1 h2
  exact h1.trans (max_le (abs_nonneg _) (h2.trans (max_le (abs_nonneg _) le_rfl)))

private noncomputable def truncFGField (d : ℕ) (ν R : ℝ) (z : Fin 2 → ℝ) : Fin 2 → ℝ
  | 0 => -(clamp2R R (z 0)) ^ 2 - clamp2R R (z 1) - ν * clamp2R R (z 0)
  | 1 => clamp2R R (z 0) - (d : ℝ) * clamp2R R (z 0) * clamp2R R (z 1)

private lemma lipschitzWith_truncFGField (d : ℕ) (ν : ℝ) {R : ℝ} (hR : 0 ≤ R) :
    LipschitzWith (Real.toNNReal (2 + |ν| + (2 + 2 * (d : ℝ)) * R)) (truncFGField d ν R) := by
  set L : ℝ := 2 + |ν| + (2 + 2 * (d : ℝ)) * R; have hd_nn : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
  refine LipschitzWith.of_dist_le_mul fun z w ↦ ?_
  rw [Real.coe_toNNReal L (by positivity), dist_pi_le_iff (mul_nonneg (by positivity) dist_nonneg)]
  have hd : ∀ i : Fin 2, |clamp2R R (z i) - clamp2R R (w i)| ≤ dist z w := fun i ↦
    (abs_clamp2R_sub_le R (z i) (w i)).trans
      ((Real.dist_eq _ _).symm.trans_le (dist_le_pi_dist z w i))
  have hm : ∀ i j : Fin 2,
      |clamp2R R (z i) * clamp2R R (z j) - clamp2R R (w i) * clamp2R R (w j)| ≤
        2 * R * dist z w := fun i j ↦
    (abs_mul_sub_le (abs_clamp2R_le hR (w i)) (abs_clamp2R_le hR (z j))).trans
      (by nlinarith [hd i, hd j, hR])
  intro i; rw [Real.dist_eq]; fin_cases i
  · dsimp [truncFGField]
    rw [show (-clamp2R R (z 0) ^ 2 - clamp2R R (z 1) - ν * clamp2R R (z 0)) -
        (-clamp2R R (w 0) ^ 2 - clamp2R R (w 1) - ν * clamp2R R (w 0)) =
        -(clamp2R R (z 0) * clamp2R R (z 0) - clamp2R R (w 0) * clamp2R R (w 0)) -
        (clamp2R R (z 1) - clamp2R R (w 1)) - ν * (clamp2R R (z 0) - clamp2R R (w 0)) by ring]
    refine (abs_sub3 _ _ _).trans ?_; rw [abs_neg, abs_mul]
    have hν0 := mul_le_mul_of_nonneg_left (hd 0) (abs_nonneg ν)
    have h1 := hd 1; have hsq0 := hm 0 0; have hdist : 0 ≤ dist z w := dist_nonneg
    have h_extra : 0 ≤ (1 + 2 * (d : ℝ) * R) * dist z w := by positivity
    dsimp only [L]
    linarith only [h1, hsq0, hν0, h_extra, show (2 + |ν| + (2 + 2 * (d : ℝ)) * R) * dist z w =
      2 * R * dist z w + dist z w + |ν| * dist z w + (1 + 2 * (d : ℝ) * R) * dist z w by ring]
  · dsimp [truncFGField]
    rw [show (clamp2R R (z 0) - (d : ℝ) * clamp2R R (z 0) * clamp2R R (z 1)) -
        (clamp2R R (w 0) - (d : ℝ) * clamp2R R (w 0) * clamp2R R (w 1)) =
        (clamp2R R (z 0) - clamp2R R (w 0)) -
          (d : ℝ) * (clamp2R R (z 0) * clamp2R R (z 1) - clamp2R R (w 0) * clamp2R R (w 1))
        by ring]
    refine (abs_sub _ _).trans ?_; rw [abs_mul, abs_of_nonneg hd_nn]
    have hd01 := mul_le_mul_of_nonneg_left (hm 0 1) hd_nn
    dsimp only [L]; nlinarith [hd 0, hd01, hd_nn, hR, abs_nonneg ν, dist_nonneg (x := z) (y := w)]

private lemma integral_exp_neg0_le {A α t : ℝ} (hA : 0 ≤ A) (hα : 0 < α) (ht : 0 ≤ t) :
    ∫ τ in (0 : ℝ)..t, A * Real.exp (-α * τ) ≤ A / α := by
  have _ := ht
  have hd : ∀ x : ℝ, HasDerivAt (fun z ↦ -(A / α) * Real.exp (-α * z)) (A * Real.exp (-α * x)) x :=
    fun x ↦ (((hasDerivAt_id x).const_mul (-α)).exp.const_mul (-(A / α))).congr_deriv
      (by simp only [id_eq]; field_simp [hα.ne'])
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hd x)
    ((by fun_prop : Continuous fun z ↦ A * Real.exp (-α * z)).intervalIntegrable _ _)]
  simp only [mul_zero, Real.exp_zero]
  nlinarith only [Real.exp_pos (-α * t), show 0 ≤ A / α by positivity]

private theorem integral_damped_abs_le {α : ℝ} (hα : 0 < α) {w w' a b B_b : ℝ → ℝ}
    (hw : ∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt w (w' s) (Ici 0) s)
    (ha_c : ContinuousOn a (Ici 0)) (ha_ge : ∀ s ∈ Ici (0 : ℝ), α ≤ a s)
    (hb_c : ContinuousOn b (Ici 0)) (hB_c : ContinuousOn B_b (Ici 0))
    (hB_nn : ∀ s ∈ Ici (0 : ℝ), 0 ≤ B_b s)
    (heq : ∀ s ∈ Ici (0 : ℝ), w' s = -a s * w s + b s)
    {t : ℝ} (ht : 0 ≤ t) (hb_le : ∀ s ∈ Icc (0 : ℝ) t, |b s| ≤ B_b s) :
    (∫ s in (0 : ℝ)..t, |w s|) ≤ (|w 0| + ∫ s in (0 : ℝ)..t, B_b s) / α := by
  have hw_c : ContinuousOn w (Ici 0) := fun s hs ↦ (hw s hs).continuousWithinAt
  have hexp_r : ∀ s : ℝ, ContinuousOn (fun τ ↦ Real.exp (-α * (s - τ))) (Ici 0) := fun s ↦
    Real.continuous_exp.comp_continuousOn
      (continuousOn_const.mul (continuousOn_const.sub continuousOn_id))
  have h1 : ∀ s ∈ Icc (0 : ℝ) t,
      |w s| ≤ |w 0| * Real.exp (-α * s) + ∫ τ in (0 : ℝ)..s, Real.exp (-α * (s - τ)) * B_b τ :=
    fun s hs ↦ (linear_damped_abs_bound hα hw ha_c ha_ge hb_c heq hs.1).trans
      (add_le_add_right (integral_mono_Ici ((hexp_r s).mul hb_c.abs) ((hexp_r s).mul hB_c)
        le_rfl hs.1 fun τ hτ ↦
          mul_le_mul_of_nonneg_left (hb_le τ ⟨hτ.1, hτ.2.trans hs.2⟩) (Real.exp_pos _).le) _)
  have hconv_c := continuousOn_exp_conv (α := α) hB_c
  have hexp_c : ContinuousOn (fun s ↦ |w 0| * Real.exp (-α * s)) (Ici 0) :=
    continuousOn_const.mul
      (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul continuousOn_id))
  have hm := (integral_mono_Ici hw_c.abs (hexp_c.add hconv_c) le_rfl ht
    fun s hs ↦ h1 s hs).trans_eq
    (intervalIntegral.integral_add (intervalIntegrable_of_continuousOn_Ici hexp_c le_rfl ht)
      (intervalIntegrable_of_continuousOn_Ici hconv_c le_rfl ht))
  have hi1 := integral_exp_neg0_le (abs_nonneg (w 0)) hα ht
  have hi2 := int_exp_conv_le hα hB_nn hB_c ht
  rw [one_div_mul_eq_div] at hi2
  linarith only [hm, hi1, hi2,
    show |w 0| / α + (∫ τ in (0 : ℝ)..t, B_b τ) / α = (|w 0| + ∫ s in (0 : ℝ)..t, B_b s) / α by
      ring]

private lemma exp_neg_le_inv_one_add {x : ℝ} (hx : 0 ≤ x) : Real.exp (-x) ≤ (1 + x)⁻¹ := by
  rw [Real.exp_neg]; exact inv_anti₀ (by linarith) (by linarith [Real.add_one_le_exp x])

private lemma exp_neg_two_mul_eq_sq (x : ℝ) : Real.exp (-2 * x) = Real.exp (-x) ^ 2 := by
  rw [← Real.exp_nat_mul]; congr 1; ring

end PrivateHelpers

/-! ### 1. Overdamped Eigenvalues and `(F, G)` Exponential Decay (`\eqref{GFexp2}`) -/

section OverdampedFG

/-- Overdamped discriminant `h₂ = √(ν^2 - 4)` for `ν > 2` (`line 717`). -/
noncomputable def overdampedDisc (ν : ℝ) : ℝ := Real.sqrt (ν ^ 2 - 4)

/-- Slow overdamped decay rate `λ₁ = (ν - h₂) / 2` (`line 716`). -/
noncomputable def overdampedLambda1 (ν : ℝ) : ℝ := (ν - overdampedDisc ν) / 2

/-- Fast overdamped decay rate `λ₂ = (ν + h₂) / 2` (`line 716`). -/
noncomputable def overdampedLambda2 (ν : ℝ) : ℝ := (ν + overdampedDisc ν) / 2

theorem overdampedLambda2_def (ν : ℝ) : overdampedLambda2 ν = (ν + overdampedDisc ν) / 2 := rfl

theorem overdampedDisc_pos {ν : ℝ} (hν : 2 < ν) : 0 < overdampedDisc ν :=
  Real.sqrt_pos.mpr (by nlinarith)

theorem overdampedDisc_sq {ν : ℝ} (hν : 2 < ν) : overdampedDisc ν ^ 2 = ν ^ 2 - 4 :=
  Real.sq_sqrt (by nlinarith)

theorem overdampedDisc_lt {ν : ℝ} (hν : 2 < ν) : overdampedDisc ν < ν := by
  have := overdampedDisc_sq hν; nlinarith [overdampedDisc_pos hν]

/-- Ratio bound `ν / √(ν^2 - 4) ≤ 2` for `ν ≥ 4`. -/
theorem nu_div_overdampedDisc_le_two {ν : ℝ} (hν : 4 ≤ ν) : ν / overdampedDisc ν ≤ 2 := by
  have hν2 : 2 < ν := by linarith only [hν]
  have hh₂ := overdampedDisc_pos hν2; rw [div_le_iff₀ hh₂]
  have h1 : ν ^ 2 ≤ (2 * overdampedDisc ν) ^ 2 := by
    rw [mul_pow, overdampedDisc_sq hν2]; nlinarith only [hν]
  nlinarith only [h1, hh₂, hν]

theorem overdampedLambda1_pos {ν : ℝ} (hν : 2 < ν) : 0 < overdampedLambda1 ν := by
  unfold overdampedLambda1; linarith [overdampedDisc_lt hν]

theorem overdampedLambda2_pos {ν : ℝ} (hν : 2 < ν) : 0 < overdampedLambda2 ν := by
  unfold overdampedLambda2; linarith [overdampedDisc_pos hν]

theorem overdampedLambda1_add_lambda2 (ν : ℝ) : overdampedLambda1 ν + overdampedLambda2 ν = ν := by
  unfold overdampedLambda1 overdampedLambda2; ring

theorem overdampedLambda2_sub_lambda1 (ν : ℝ) :
    overdampedLambda2 ν - overdampedLambda1 ν = overdampedDisc ν := by
  unfold overdampedLambda1 overdampedLambda2; ring

theorem overdampedLambda1_mul_lambda2 {ν : ℝ} (hν : 2 < ν) :
    overdampedLambda1 ν * overdampedLambda2 ν = 1 := by
  unfold overdampedLambda1 overdampedLambda2
  rw [show (ν - overdampedDisc ν) / 2 * ((ν + overdampedDisc ν) / 2) =
    (ν ^ 2 - overdampedDisc ν ^ 2) / 4 by ring, overdampedDisc_sq hν]; ring

theorem overdampedLambda1_lt_lambda2 {ν : ℝ} (hν : 2 < ν) :
    overdampedLambda1 ν < overdampedLambda2 ν := by
  unfold overdampedLambda1 overdampedLambda2; linarith [overdampedDisc_pos hν]

theorem overdampedLambda1_lt_one {ν : ℝ} (hν : 2 < ν) : overdampedLambda1 ν < 1 := by
  have := overdampedLambda1_mul_lambda2 hν; have := overdampedLambda1_lt_lambda2 hν
  nlinarith [overdampedLambda1_pos hν]

theorem one_lt_overdampedLambda2 {ν : ℝ} (hν : 2 < ν) : 1 < overdampedLambda2 ν := by
  have := overdampedLambda1_mul_lambda2 hν; have := overdampedLambda1_lt_lambda2 hν
  nlinarith [overdampedLambda1_pos hν]

theorem one_div_lt_overdampedLambda1 {ν : ℝ} (hν : 2 < ν) : 1 / ν < overdampedLambda1 ν := by
  rw [div_lt_iff₀ (by linarith)]
  have := overdampedLambda1_mul_lambda2 hν; have := overdampedLambda1_add_lambda2 ν
  have := overdampedLambda1_lt_lambda2 hν; nlinarith [overdampedLambda1_pos hν]

theorem overdampedLambda1_lt_two_div {ν : ℝ} (hν : 2 < ν) : overdampedLambda1 ν < 2 / ν := by
  rw [lt_div_iff₀ (by linarith)]
  have := overdampedLambda1_mul_lambda2 hν; have := overdampedLambda1_add_lambda2 ν
  have := overdampedDisc_pos hν; unfold overdampedLambda1 at *; nlinarith

theorem one_sub_nu_div_overdampedDisc {ν : ℝ} (hν : 2 < ν) :
    1 - ν / overdampedDisc ν = -4 / (overdampedDisc ν * (ν + overdampedDisc ν)) := by
  have hh := overdampedDisc_pos hν; have := overdampedDisc_sq hν
  have hsum : ν + overdampedDisc ν ≠ 0 := by linarith
  field_simp [hh.ne', hsum]; linarith

/-- Derivative of the slow-mode eigenvector combination `Z₁ = F + λ₁ G` along `\eqref{FG4}`. -/
theorem hasDerivWithinAt_eigComb1 {d : ℕ} {ν : ℝ} (hν : 2 < ν) {J : Set ℝ} {F G : ℝ → ℝ}
    (hFG : IsCharacteristicFG d ν F G J) {t : ℝ} (ht : t ∈ J) :
    HasDerivWithinAt (fun s ↦ F s + overdampedLambda1 ν * G s)
      (-overdampedLambda2 ν * (F t + overdampedLambda1 ν * G t) -
        F t ^ 2 - (d : ℝ) * overdampedLambda1 ν * F t * G t) J t :=
  ((hFG t ht).1.add ((hFG t ht).2.const_mul (overdampedLambda1 ν))).congr_deriv (by
    linear_combination
      F t * overdampedLambda1_add_lambda2 ν + G t * overdampedLambda1_mul_lambda2 hν)

/-- Derivative of the fast-mode eigenvector combination `Z₂ = F + λ₂ G` along `\eqref{FG4}`. -/
theorem hasDerivWithinAt_eigComb2 {d : ℕ} {ν : ℝ} (hν : 2 < ν) {J : Set ℝ} {F G : ℝ → ℝ}
    (hFG : IsCharacteristicFG d ν F G J) {t : ℝ} (ht : t ∈ J) :
    HasDerivWithinAt (fun s ↦ F s + overdampedLambda2 ν * G s)
      (-overdampedLambda1 ν * (F t + overdampedLambda2 ν * G t) -
        F t ^ 2 - (d : ℝ) * overdampedLambda2 ν * F t * G t) J t :=
  ((hFG t ht).1.add ((hFG t ht).2.const_mul (overdampedLambda2 ν))).congr_deriv (by
    linear_combination
      F t * overdampedLambda1_add_lambda2 ν + G t * overdampedLambda1_mul_lambda2 hν)

/-- Coordinate recovery `|X|, |Y| ≤ 2 (|X + λ₁ Y| + |X + λ₂ Y|)` from overdamped eigenvector
combinations for `ν ≥ 3`. -/
theorem abs_le_of_eigComb {ν X Y : ℝ} (hν : 3 ≤ ν) :
    let l₁ := overdampedLambda1 ν; let l₂ := overdampedLambda2 ν
    |X| ≤ 2 * (|X + l₁ * Y| + |X + l₂ * Y|) ∧ |Y| ≤ 2 * (|X + l₁ * Y| + |X + l₂ * Y|) := by
  dsimp only; set l₁ := overdampedLambda1 ν; set l₂ := overdampedLambda2 ν
  have hν2 : 2 < ν := by linarith only [hν]
  set h₂ := overdampedDisc ν
  have hl₁_pos := overdampedLambda1_pos hν2; have hl₁_lt1 := overdampedLambda1_lt_one hν2
  have hl₂_pos := overdampedLambda2_pos hν2; have hh₂_pos := overdampedDisc_pos hν2
  have hh₂_gt2 : 2 < h₂ := by
    have h1 : 2 ^ 2 < h₂ ^ 2 := by dsimp only [h₂]; rw [overdampedDisc_sq hν2]; nlinarith only [hν]
    nlinarith only [h1, hh₂_pos]
  have h1h2 : 1 / h₂ ≤ 2 := by rw [div_le_iff₀ hh₂_pos]; linarith only [hh₂_gt2]
  have hl₁_div : l₁ / h₂ ≤ 2 := by rw [div_le_iff₀ hh₂_pos]; nlinarith only [hl₁_lt1, hh₂_gt2]
  have hl₂_div : l₂ / h₂ ≤ 2 := by
    rw [div_le_iff₀ hh₂_pos]
    have h1 : l₂ < ν := by unfold l₂ overdampedLambda2; linarith only [overdampedDisc_lt hν2]
    have h2 : ν ^ 2 ≤ (2 * h₂) ^ 2 := by
      dsimp only [h₂]; rw [mul_pow, overdampedDisc_sq hν2]; nlinarith only [hν]
    nlinarith only [h1, h2, hh₂_pos, hν]
  have hX_eq : X = (l₂ / h₂) * (X + l₁ * Y) - (l₁ / h₂) * (X + l₂ * Y) := by
    have h' : l₂ * (X + l₁ * Y) - l₁ * (X + l₂ * Y) = h₂ * X := by
      dsimp only [l₁, l₂, h₂]; rw [← overdampedLambda2_sub_lambda1 ν]; ring
    field_simp [hh₂_pos.ne'] at h' ⊢; linarith only [h']
  have hY_eq : Y = (1 / h₂) * (X + l₂ * Y) - (1 / h₂) * (X + l₁ * Y) := by
    have h' : (X + l₂ * Y) - (X + l₁ * Y) = h₂ * Y := by
      dsimp only [l₁, l₂, h₂]; rw [← overdampedLambda2_sub_lambda1 ν]; ring
    field_simp [hh₂_pos.ne'] at h' ⊢; linarith only [h']
  have haX : |X| ≤ (l₂ / h₂) * |X + l₁ * Y| + (l₁ / h₂) * |X + l₂ * Y| :=
    (congrArg abs hX_eq).trans_le ((abs_sub _ _).trans_eq (by
      rw [abs_mul, abs_mul, abs_of_pos (div_pos hl₂_pos hh₂_pos),
        abs_of_pos (div_pos hl₁_pos hh₂_pos)]))
  have haY : |Y| ≤ (1 / h₂) * |X + l₂ * Y| + (1 / h₂) * |X + l₁ * Y| :=
    (congrArg abs hY_eq).trans_le ((abs_sub _ _).trans_eq (by
      rw [abs_mul, abs_mul, abs_of_pos (one_div_pos.mpr hh₂_pos)]))
  exact ⟨by nlinarith only [haX, hl₂_div, hl₁_div, abs_nonneg (X + l₁ * Y), abs_nonneg (X +
    l₂ * Y)],
    by nlinarith only [haY, h1h2, abs_nonneg (X + l₁ * Y), abs_nonneg (X + l₂ * Y)]⟩

/-- Sharp `O(exp(-λ₁ t))` decay for a coupled overdamped pair `(X, Y)` whose eigenvector
combinations decay at rates `λ₂ > λ₁` up to an `L^1`-integrable perturbation `g`. -/
theorem eigComb_pair_decay {ν B K_g I_max : ℝ} (hν : 3 ≤ ν) (hB : 0 ≤ B)
    (hKg : 0 ≤ K_g) (hI : 0 ≤ I_max) {X Y R₁ R₂ g : ℝ → ℝ} (hX0 : |X 0| ≤ B) (hY0 : |Y 0| ≤ B)
    (hE₁ : ∀ s ∈ Ici (0 : ℝ),
      HasDerivWithinAt (fun r ↦ X r + overdampedLambda1 ν * Y r)
        (-overdampedLambda2 ν * (X s + overdampedLambda1 ν * Y s) + R₁ s) (Ici 0) s)
    (hE₂ : ∀ s ∈ Ici (0 : ℝ),
      HasDerivWithinAt (fun r ↦ X r + overdampedLambda2 ν * Y r)
        (-overdampedLambda1 ν * (X s + overdampedLambda2 ν * Y s) + R₂ s) (Ici 0) s)
    (hg_c : ContinuousOn g (Ici 0)) (hg_nn : ∀ s ∈ Ici (0 : ℝ), 0 ≤ g s)
    (hg_int : ∀ r ∈ Ici (0 : ℝ), ∫ τ in (0 : ℝ)..r, g τ ≤ I_max)
    (hR_bnd : ∀ s ∈ Ici (0 : ℝ),
      |R₁ s| ≤ K_g * g s * (|X s + overdampedLambda1 ν * Y s| +
        |X s + overdampedLambda2 ν * Y s|) ∧
      |R₂ s| ≤ K_g * g s * (|X s + overdampedLambda1 ν * Y s| +
        |X s + overdampedLambda2 ν * Y s|))
    {t : ℝ} (ht : 0 ≤ t) :
    |X t| + |Y t| ≤ 8 * (2 * ((2 + overdampedLambda2 ν) * B + 1)) *
      Real.exp (8 * K_g * I_max + 1) * Real.exp (-overdampedLambda1 ν * t) := by
  have hν2 : 2 < ν := by linarith only [hν]
  set l₁ := overdampedLambda1 ν; set l₂ := overdampedLambda2 ν
  have hl₁_pos := overdampedLambda1_pos hν2; have hl₁_lt1 := overdampedLambda1_lt_one hν2
  have hl₂_pos := overdampedLambda2_pos hν2
  let E₁ : ℝ → ℝ := fun s ↦ X s + l₁ * Y s; let E₂ : ℝ → ℝ := fun s ↦ X s + l₂ * Y s
  let V : ℝ → ℝ := fun s ↦ E₁ s ^ 2 + E₂ s ^ 2
  let C₀ : ℝ := 2 * ((2 + l₂) * B + 1); let K : ℝ := 8 * K_g * I_max
  have hV0 : V 0 ≤ C₀ ^ 2 := by
    have h1 : |E₁ 0| ≤ (2 + l₂) * B := by
      dsimp [E₁]; have ha := abs_add_le (X 0) (l₁ * Y 0); rw [abs_mul, abs_of_pos hl₁_pos] at ha
      nlinarith only [ha, hX0, hY0, hl₁_pos, hl₁_lt1, hl₂_pos, hB]
    have h2 : |E₂ 0| ≤ (2 + l₂) * B := by
      dsimp [E₂]; have ha := abs_add_le (X 0) (l₂ * Y 0); rw [abs_mul, abs_of_pos hl₂_pos] at ha
      nlinarith only [ha, hX0, hY0, hl₂_pos, hB]
    have h1sq : E₁ 0 ^ 2 ≤ ((2 + l₂) * B) ^ 2 := by
      nlinarith only [h1, abs_nonneg (E₁ 0), sq_abs (E₁ 0)]
    have h2sq : E₂ 0 ^ 2 ≤ ((2 + l₂) * B) ^ 2 := by
      nlinarith only [h2, abs_nonneg (E₂ 0), sq_abs (E₂ 0)]
    dsimp only [V, C₀]; nlinarith only [h1sq, h2sq, hB, hl₂_pos]
  have hV_deriv : ∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt V
      (2 * E₁ s * (-l₂ * E₁ s + R₁ s) + 2 * E₂ s * (-l₁ * E₂ s + R₂ s)) (Ici 0) s :=
    fun s hs ↦ (((hE₁ s hs).pow 2).add ((hE₂ s hs).pow 2)).congr_deriv (by ring)
  have hV_le : ∀ s ∈ Ici (0 : ℝ),
      2 * E₁ s * (-l₂ * E₁ s + R₁ s) + 2 * E₂ s * (-l₁ * E₂ s + R₂ s) ≤
        (-(2 * l₁) + 8 * K_g * g s) * V s := fun s hs ↦ by
    have hsum_sq : (|E₁ s| + |E₂ s|) ^ 2 ≤ 2 * V s := by
      dsimp only [V]; nlinarith only [sq_nonneg (|E₁ s| - |E₂ s|), sq_abs (E₁ s), sq_abs (E₂ s)]
    obtain ⟨hR1, hR2⟩ := hR_bnd s hs
    have hcross : ∀ {E_a R_a : ℝ}, |E_a| ≤ |E₁ s| + |E₂ s| →
        |R_a| ≤ K_g * g s * (|E₁ s| + |E₂ s|) → 2 * E_a * R_a ≤ 4 * (K_g * g s) * V s :=
      fun {E_a R_a} hEa hRa ↦ by
        have ha1 : 2 * E_a * R_a ≤ 2 * (|E_a| * |R_a|) :=
          (le_abs_self _).trans_eq (by rw [abs_mul, abs_mul, abs_of_pos two_pos]; ring)
        have ha2 : |E_a| * |R_a| ≤ K_g * g s * (|E₁ s| + |E₂ s|) ^ 2 := by
          rw [sq]; exact (mul_le_mul_of_nonneg_left hRa (abs_nonneg _)).trans
            ((mul_le_mul_of_nonneg_right hEa (mul_nonneg (mul_nonneg hKg (hg_nn s hs))
              (by positivity))).trans_eq (by ring))
        nlinarith only [ha1, ha2, hsum_sq, mul_nonneg hKg (hg_nn s hs)]
    have hc1 := hcross (le_add_of_nonneg_right (abs_nonneg _)) hR1
    have hc2 := hcross (le_add_of_nonneg_left (abs_nonneg _)) hR2
    have hlin : -2 * l₂ * E₁ s ^ 2 - 2 * l₁ * E₂ s ^ 2 ≤ -(2 * l₁) * V s := by
      dsimp only [V]; nlinarith only [overdampedLambda1_lt_lambda2 hν2, sq_nonneg (E₁ s)]
    dsimp only [V] at hlin hc1 hc2 ⊢; nlinarith only [hlin, hc1, hc2]
  have hdec := exp_integral_decay (a := 0) (α := 2 * l₁) hV_deriv
    (fun s hs ↦ hasDerivWithinAt_integral_Ici ((continuousOn_const (c := 8 * K_g)).mul hg_c) hs)
    (by simp) (fun s hs ↦ (hV_le s hs).trans_eq (by dsimp only [Pi.mul_apply])) ht
  have hint_g : (∫ τ in (0 : ℝ)..t, (8 * K_g) * g τ) ≤ K := by
    rw [intervalIntegral.integral_const_mul]
    exact (mul_le_mul_of_nonneg_left (hg_int t ht) (by positivity)).trans_eq (by dsimp [K])
  have hexp : Real.exp (-(2 * l₁) * (t - 0) + ∫ τ in (0 : ℝ)..t, (8 * K_g) * g τ) ≤
      Real.exp (K + 1) ^ 2 * Real.exp (-2 * (l₁ * t)) := by
    have hsq1 : Real.exp (K + 1) ≤ Real.exp (K + 1) ^ 2 := by
      nlinarith only [Real.one_le_exp (by dsimp [K]; positivity : 0 ≤ K + 1)]
    have he := (Real.exp_le_exp.mpr (by linarith only [hint_g] :
      -(2 * l₁) * (t - 0) + ∫ τ in (0 : ℝ)..t, (8 * K_g) * g τ ≤ (K + 1) + -2 * (l₁ * t))).trans_eq
      (Real.exp_add _ _)
    nlinarith only [he, hsq1, Real.exp_pos (-2 * (l₁ * t))]
  have hVt : V t ≤ (C₀ * Real.exp (K + 1) * Real.exp (-l₁ * t)) ^ 2 := by
    rw [mul_pow, mul_pow, show -l₁ * t = -(l₁ * t) by ring, ← exp_neg_two_mul_eq_sq]
    exact hdec.trans ((mul_le_mul hV0 hexp (Real.exp_pos _).le (by dsimp [C₀]; positivity)).trans_eq
      (by ring))
  have hsum := sum_abs_le_of_sum_sq_le (by dsimp [C₀, K]; positivity) hVt
  obtain ⟨hXt, hYt⟩ := abs_le_of_eigComb (X := X t) (Y := Y t) hν
  calc |X t| + |Y t| ≤ 4 * (|E₁ t| + |E₂ t|) := by linarith only [hXt, hYt]
    _ ≤ 4 * (2 * (C₀ * Real.exp (K + 1) * Real.exp (-l₁ * t))) :=
        mul_le_mul_of_nonneg_left hsum (by norm_num)
    _ = 8 * (2 * ((2 + l₂) * B + 1)) * Real.exp (8 * K_g * I_max + 1) * Real.exp (-l₁ * t) := by
        dsimp only [C₀, K]; ring

private lemma eigComb1_sq_drift {d : ℕ} {ν K₁ : ℝ} (hν : 2 < ν)
    (h2K : 2 * K₁ ≤ overdampedLambda2 ν) {F G : ℝ}
    (hfac : |-F - (d : ℝ) * overdampedLambda1 ν * G| ≤ K₁) :
    let l₁ := overdampedLambda1 ν; let l₂ := overdampedLambda2 ν; let W₁ := F + l₁ * G
    2 * W₁ * (-l₂ * W₁ - F ^ 2 - (d : ℝ) * l₁ * F * G) ≤
      -(l₂ / 2) * W₁ ^ 2 + (2 * K₁ ^ 2 * l₁ ^ 2 / l₂) * G ^ 2 := by
  intro l₁ l₂ W₁
  have hl₁_pos := overdampedLambda1_pos hν; have hl₂_pos := overdampedLambda2_pos hν
  have hrem : |-F ^ 2 - (d : ℝ) * l₁ * F * G| ≤ (|W₁| + l₁ * |G|) * K₁ := by
    rw [show -F ^ 2 - (d : ℝ) * l₁ * F * G = F * (-F - (d : ℝ) * l₁ * G) by ring, abs_mul]
    exact mul_le_mul (abs_sub_mul_le_add hl₁_pos) hfac (abs_nonneg _) (by positivity)
  have h1 : W₁ * (-F ^ 2 - (d : ℝ) * l₁ * F * G) ≤ K₁ * W₁ ^ 2 + K₁ * l₁ * (|G| * |W₁|) :=
    (le_abs_self _).trans (by
      rw [abs_mul]; exact (mul_le_mul_of_nonneg_left hrem (abs_nonneg _)).trans_eq
        (by rw [← sq_abs]; ring))
  have ham : 2 * K₁ * l₁ * (|G| * |W₁|) ≤
      (l₂ / 2) * W₁ ^ 2 + (2 * K₁ ^ 2 * l₁ ^ 2 / l₂) * G ^ 2 := by
    have h0 := am_gm_eps (half_pos hl₂_pos) |W₁| (K₁ * l₁ * |G|)
    rw [sq_abs, mul_pow, mul_pow, sq_abs] at h0
    have heq : K₁ ^ 2 * l₁ ^ 2 * G ^ 2 / (l₂ / 2) =
        (2 * K₁ ^ 2 * l₁ ^ 2 / l₂) * G ^ 2 := by field_simp [hl₂_pos.ne']
    dsimp only [l₁, l₂] at h0 heq ⊢
    linarith only [h0, heq,
      show 2 * |W₁| * (K₁ * overdampedLambda1 ν * |G|) =
        2 * K₁ * overdampedLambda1 ν * (|G| * |W₁|) by ring]
  nlinarith only [h1, ham, h2K, sq_nonneg W₁,
    show 2 * W₁ * (-l₂ * W₁ - F ^ 2 - (d : ℝ) * l₁ * F * G) =
      -2 * l₂ * W₁ ^ 2 + 2 * (W₁ * (-F ^ 2 - (d : ℝ) * l₁ * F * G)) by ring]

private lemma eigComb1_sq_decay_on_Icc {d : ℕ} {ν M_W M_G : ℝ} (hν : 2 < ν) (hMG : 0 < M_G)
    (h2K : 2 * ((M_W + M_G + 2) + (d : ℝ) * (M_G + 1)) ≤ overdampedLambda2 ν)
    {F G : ℝ → ℝ} {J : Set ℝ} (hFG : IsCharacteristicFG d ν F G J)
    {a b : ℝ} (hab : a ≤ b) (hsub : Icc a b ⊆ J)
    (hW_box : ∀ t ∈ Icc a b, |F t + overdampedLambda1 ν * G t| ≤ M_W + 1)
    (hG_box : ∀ t ∈ Icc a b, |G t| ≤ M_G + 1) :
    let K₁ := (M_W + M_G + 2) + (d : ℝ) * (M_G + 1); let C_W := 4 * K₁ * (M_G + 1)
    ∀ t ∈ Icc a b, |F t + overdampedLambda1 ν * G t| ≤
      |F a + overdampedLambda1 ν * G a| * Real.exp (-(overdampedLambda2 ν / 4) * (t - a)) +
        C_W * overdampedLambda1 ν / overdampedLambda2 ν := by
  intro K₁ C_W t ht; set l₁ := overdampedLambda1 ν; set l₂ := overdampedLambda2 ν
  have hl₁_pos := overdampedLambda1_pos hν; have hl₁_lt1 := overdampedLambda1_lt_one hν
  have hl₂_pos := overdampedLambda2_pos hν; have hd_nn : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
  let W₁ : ℝ → ℝ := fun s ↦ F s + l₁ * G s
  have hdec := exp_decay_of_deriv_le_on ordConnected_Icc (by positivity : 0 < l₂ / 2)
    (by positivity : 0 ≤ (C_W * l₁) ^ 2 / (2 * l₂)) ⟨le_rfl, hab⟩
    (fun s hs ↦ (((hasDerivWithinAt_eigComb1 hν hFG (hsub hs)).mono hsub).pow 2).congr_deriv
      (by norm_num; dsimp only [l₁]))
    (fun s hs ↦ by
      have hFs : |F s| ≤ M_W + M_G + 2 := by
        nlinarith only [abs_sub_mul_le_add (x := F s) (y := G s) hl₁_pos,
          hW_box s hs, hG_box s hs, hl₁_pos, hl₁_lt1, abs_nonneg (G s)]
      have hfac : |-F s - (d : ℝ) * l₁ * G s| ≤ K₁ := by
        have h1 := abs_sub (-F s) ((d : ℝ) * l₁ * G s)
        rw [abs_neg, abs_mul, abs_mul, abs_of_nonneg hd_nn, abs_of_pos hl₁_pos] at h1
        have h2 : (d : ℝ) * l₁ * |G s| ≤ (d : ℝ) * (M_G + 1) := by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_left
            (by nlinarith only [hG_box s hs, hl₁_pos, hl₁_lt1, abs_nonneg (G s)]) hd_nn
        dsimp only [K₁]; linarith only [h1, hFs, h2]
      have hG2 : (2 * K₁ ^ 2 * l₁ ^ 2 / l₂) * G s ^ 2 ≤ (C_W * l₁) ^ 2 / (2 * l₂) := by
        have hGs2 : G s ^ 2 ≤ (M_G + 1) ^ 2 := by
          nlinarith only [hG_box s hs, abs_nonneg (G s), sq_abs (G s), hMG]
        rw [div_mul_eq_mul_div, div_le_div_iff₀ hl₂_pos (by positivity)]
        have hm := mul_le_mul_of_nonneg_left hGs2 (by positivity : 0 ≤ 4 * K₁ ^ 2 * l₁ ^ 2 * l₂)
        dsimp only [C_W]; nlinarith only [hm, show 0 ≤ K₁ ^ 2 * l₁ ^ 2 * (M_G + 1) ^ 2 * l₂ by
          positivity]
      have hdr := eigComb1_sq_drift hν h2K hfac
      simp only [Pi.pow_apply] at hdr ⊢; linarith only [hdr, hG2]) ht ht.1
  simp only [Pi.pow_apply] at hdec
  rw [show ((C_W * l₁) ^ 2 / (2 * l₂)) / (l₂ / 2) = (C_W * l₁ / l₂) ^ 2 by
    field_simp [hl₂_pos.ne']] at hdec
  have hexp_sq : Real.exp (-(l₂ / 4) * (t - a)) ^ 2 = Real.exp (-(l₂ / 2) * (t - a)) := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  have hW0_nn : 0 ≤ M_W + 1 := (abs_nonneg _).trans (hW_box a ⟨le_rfl, hab⟩)
  have hCW_nn : 0 ≤ C_W := by
    dsimp [C_W, K₁]
    exact mul_nonneg (mul_nonneg (by norm_num) (by nlinarith only [hW0_nn, hMG, hd_nn]))
      (by linarith only [hMG])
  refine abs_le_of_sq_le_sq (add_nonneg (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le)
    (div_nonneg (mul_nonneg hCW_nn hl₁_pos.le) hl₂_pos.le)) ?_
  have hdec' : (F t + l₁ * G t) ^ 2 ≤
      (|F a + l₁ * G a| * Real.exp (-(l₂ / 4) * (t - a))) ^ 2 + (C_W * l₁ / l₂) ^ 2 := by
    dsimp only [l₁] at hdec ⊢; rw [mul_pow, sq_abs, hexp_sq]; exact hdec
  rw [add_pow_two]
  linarith only [hdec', show 0 ≤ 2 * (|F a + l₁ * G a| * Real.exp (-(l₂ / 4) * (t - a))) *
    (C_W * l₁ / l₂) by
      exact mul_nonneg (mul_nonneg two_pos.le (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le))
        (div_nonneg (mul_nonneg hCW_nn hl₁_pos.le) hl₂_pos.le)]

private lemma overdamped_trapping_after_one {d : ℕ} (hd : 1 ≤ d) {ν T GBarPlus M_W M_G : ℝ}
    (hν3 : 3 ≤ ν) (hGBarPlus_pos : 0 < GBarPlus) (hGBarPlus_lt : GBarPlus < 1 / (d : ℝ))
    (hMW_ge : 1 ≤ M_W) (hMG : 0 < M_G) (hGBP_le_MG : GBarPlus ≤ M_G)
    {F G : ℝ → ℝ} (hFG : IsCharacteristicFG d ν F G (Icc 0 T)) (hT1 : 1 < T)
    (hW₁_one : |F 1 + overdampedLambda1 ν * G 1| ≤ overdampedLambda1 ν * min GBarPlus M_G / 2)
    (hG_1_lo : -M_G ≤ G 1) (hG_1_hi : G 1 ≤ GBarPlus)
    (h2K : 2 * ((M_W + M_G + 2) + (d : ℝ) * (M_G + 1)) ≤ overdampedLambda2 ν)
    (hCW_ratio : 4 * ((M_W + M_G + 2) + (d : ℝ) * (M_G + 1)) * (M_G + 1) * overdampedLambda1 ν /
      overdampedLambda2 ν ≤ overdampedLambda1 ν * min GBarPlus M_G / 4)
    (hl₁c₀_le_half : overdampedLambda1 ν * min GBarPlus M_G / 2 ≤ 1 / 2)
    {t : ℝ} (ht : t ∈ Icc (1 : ℝ) T) :
    |F t + overdampedLambda1 ν * G t| ≤ M_W ∧ -M_G ≤ G t ∧ G t ≤ GBarPlus ∧ G t < 1 / (d : ℝ) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd; have hν2 : 2 < ν := by linarith only [hν3]
  set l₁ := overdampedLambda1 ν; set l₂ := overdampedLambda2 ν; set c₀ := min GBarPlus M_G
  set K₁ := (M_W + M_G + 2) + (d : ℝ) * (M_G + 1); set C_W := 4 * K₁ * (M_G + 1)
  have hl₁_pos := overdampedLambda1_pos hν2
  have hl₂_gt : ν / 2 < l₂ := by unfold l₂ overdampedLambda2; linarith only [overdampedDisc_pos hν2]
  have hc₀_pos : 0 < c₀ := lt_min hGBarPlus_pos hMG
  let W₁ : ℝ → ℝ := fun s ↦ F s + l₁ * G s
  let ε_cap : ℝ := min (l₁ * c₀ / 4) (min ((1 / (d : ℝ) - GBarPlus) / 2) (1 / 2 : ℝ))
  have hε_cap :
    0 < ε_cap := lt_min (by positivity) (lt_min (by linarith only [hGBarPlus_lt]) (by norm_num))
  have hF_c1 : ContinuousOn F (Icc 1 T) := fun s hs ↦
    ((hFG s (Icc_subset_Icc_left zero_le_one hs)).1.continuousWithinAt).mono
      (Icc_subset_Icc_left zero_le_one)
  have hG_c1 : ContinuousOn G (Icc 1 T) := fun s hs ↦
    ((hFG s (Icc_subset_Icc_left zero_le_one hs)).2.continuousWithinAt).mono
      (Icc_subset_Icc_left zero_le_one)
  have htrap1_eps : ∀ ε₁ : ℝ, 0 < ε₁ → ε₁ ≤ ε_cap → ∀ s ∈ Icc (1 : ℝ) T,
      |W₁ s| ≤ 3 * (l₁ * c₀) / 4 + ε₁ ∧ -M_G - ε₁ ≤ G s ∧ G s ≤ GBarPlus + ε₁ := by
    intro ε₁ hε₁ hε₁_le
    have hcont : ContinuousOn (fun s ↦ max (|W₁ s| - (3 * (l₁ * c₀) / 4 + ε₁))
        (max (-M_G - ε₁ - G s) (G s - (GBarPlus + ε₁)))) (Icc 1 T) :=
      ((continuous_abs.comp_continuousOn
        (hF_c1.add (continuousOn_const.mul hG_c1))).sub continuousOn_const).sup
        ((continuousOn_const.sub hG_c1).sup (hG_c1.sub continuousOn_const))
    have hlt := continuousOn_lt_zero_of_first_exit hT1.le hcont
      (max_lt (by linarith only [hW₁_one, hε₁, show 0 ≤ l₁ * c₀ by positivity])
        (max_lt (by linarith only [hG_1_lo, hε₁]) (by linarith only [hG_1_hi, hε₁])))
      fun t_star ht_star ht_gt1 h_in ↦ by
        have hsub_T : Icc 1 t_star ⊆ Icc 0 T :=
          (Icc_subset_Icc_left zero_le_one).trans (Icc_subset_Icc_right ht_star.2)
        have hε₁_W := hε₁_le.trans (min_le_left _ _)
        have hε₁_G := hε₁_le.trans ((min_le_right _ _).trans (min_le_left _ _))
        have hε₁_h := hε₁_le.trans ((min_le_right _ _).trans (min_le_right _ _))
        have hdec1 := eigComb1_sq_decay_on_Icc hν2 hMG h2K hFG ht_star.1 hsub_T
          (fun s hs ↦ by linarith only [sub_nonpos.mp ((le_max_left _ _).trans (h_in s hs)),
            hε₁_W, hl₁c₀_le_half, hMW_ge])
          (fun s hs ↦ abs_le.mpr ⟨by linarith only [sub_nonpos.mp ((le_max_left _ _).trans
              ((le_max_right _ _).trans (h_in s hs))), hε₁_h],
            by linarith only [sub_nonpos.mp ((le_max_right _ _).trans
              ((le_max_right _ _).trans (h_in s hs))), hε₁_h, hGBP_le_MG]⟩)
        have hW_star : |W₁ t_star| ≤ 3 * (l₁ * c₀) / 4 := by
          have hexp1 : Real.exp (-(l₂ / 4) * (t_star - 1)) ≤ 1 :=
            Real.exp_le_one_iff.mpr (by nlinarith only [ht_star.1, hl₂_gt, hν3])
          nlinarith only [hdec1 t_star ⟨ht_star.1, le_rfl⟩, hexp1, hW₁_one, hCW_ratio,
            abs_nonneg (W₁ 1)]
        have hu_pos : 0 < 1 - (d : ℝ) * G t_star := sub_pos.mpr ((lt_div_iff₀' hd_pos).mp (by
          linarith only [sub_nonpos.mp ((le_max_right _ _).trans ((le_max_right _ _).trans
            (h_in t_star ⟨ht_star.1, le_rfl⟩))), hε₁_G, hGBarPlus_lt]))
        have hG_d := (hFG t_star (hsub_T ⟨ht_star.1, le_rfl⟩)).2.mono hsub_T
        have hG_lo : -M_G - ε₁ < G t_star := by
          by_contra hle; push Not at hle
          have hF_pos : 0 < F t_star := by
            have h2 := mul_le_mul_of_nonneg_left hle hl₁_pos.le
            have h3 := mul_le_mul_of_nonneg_left (min_le_right GBarPlus M_G : c₀ ≤ M_G) hl₁_pos.le
            have h4 : 0 < l₁ * ε₁ := mul_pos hl₁_pos hε₁
            dsimp only [W₁] at hW_star
            linarith only [h2, h3, h4, (abs_le.mp hW_star).1, show 0 ≤ l₁ * c₀ by positivity]
          exact not_hasDerivWithinAt_Icc_pos_of_min ht_gt1 hG_d
            (by rw [show F t_star - (d : ℝ) * F t_star * G t_star =
                F t_star * (1 - (d : ℝ) * G t_star) by ring]; exact mul_pos hF_pos hu_pos)
            fun s hs ↦ by linarith only [hle, sub_nonpos.mp ((le_max_left _ _).trans
              ((le_max_right _ _).trans (h_in s hs)))]
        have hG_hi : G t_star < GBarPlus + ε₁ := by
          by_contra hge; push Not at hge
          have hF_neg : F t_star < 0 := by
            have h2 := mul_le_mul_of_nonneg_left hge hl₁_pos.le
            have h3 := mul_le_mul_of_nonneg_left (min_le_left GBarPlus M_G :
              c₀ ≤ GBarPlus) hl₁_pos.le
            have h4 : 0 < l₁ * ε₁ := mul_pos hl₁_pos hε₁
            dsimp only [W₁] at hW_star
            linarith only [h2, h3, h4, (abs_le.mp hW_star).2, show 0 ≤ l₁ * c₀ by positivity]
          exact not_hasDerivWithinAt_Icc_pos_of_min ht_gt1 hG_d.neg
            (by rw [show -(F t_star - (d : ℝ) * F t_star * G t_star) =
                  (-F t_star) * (1 - (d : ℝ) * G t_star) by ring]
                exact mul_pos (neg_pos.mpr hF_neg) hu_pos)
            fun s hs ↦ by
              simp only [Pi.neg_apply]
              linarith only [hge, sub_nonpos.mp ((le_max_right _ _).trans
                ((le_max_right _ _).trans (h_in s hs)))]
        exact max_lt (by linarith only [hW_star, hε₁])
          (max_lt (by linarith only [hG_lo]) (by linarith only [hG_hi]))
    intro s hs; obtain ⟨h1, h2⟩ := max_lt_iff.mp (hlt s hs); obtain ⟨h2, h3⟩ := max_lt_iff.mp h2
    exact ⟨by linarith only [h1], by linarith only [h2], by linarith only [h3]⟩
  have hW_t : |W₁ t| ≤ M_W := by
    linarith only [(htrap1_eps ε_cap hε_cap le_rfl t ht).1, min_le_left (l₁ * c₀ / 4)
      (min ((1 / (d : ℝ) - GBarPlus) / 2) (1 / 2 : ℝ)), hl₁c₀_le_half, hMW_ge]
  have hG_lo_t : -M_G ≤ G t := le_of_forall_pos_le_add fun ε hε ↦ by
    linarith only [(htrap1_eps (min ε ε_cap) (lt_min hε hε_cap) (min_le_right _ _) t ht).2.1,
      min_le_left ε ε_cap]
  have hG_hi_t : G t ≤ GBarPlus := le_of_forall_pos_le_add fun ε hε ↦ by
    linarith only [(htrap1_eps (min ε ε_cap) (lt_min hε hε_cap) (min_le_right _ _) t ht).2.2,
      min_le_left ε ε_cap]
  exact ⟨hW_t, hG_lo_t, hG_hi_t, hG_hi_t.trans_lt hGBarPlus_lt⟩

private lemma overdamped_trapping_on_Icc {d : ℕ} (hd : 1 ≤ d) {B GBar : ℝ}
    (hB : 0 ≤ B) (hGBar : GBar < 1 / (d : ℝ)) :
    ∃ ν₁ : ℝ, 3 ≤ ν₁ ∧ ∃ GBarPlus M_W M_G : ℝ,
      GBar < GBarPlus ∧ GBarPlus < 1 / (d : ℝ) ∧ 0 < M_W ∧ 0 < M_G ∧ B ≤ M_G ∧ GBarPlus ≤ M_G ∧
      ∀ {ν : ℝ}, ν₁ ≤ ν → ∀ {T : ℝ}, 0 ≤ T → ∀ {F G : ℝ → ℝ},
        IsCharacteristicFG d ν F G (Icc 0 T) →
        |F 0| ≤ B → |G 0| ≤ B → G 0 ≤ GBar →
        ∀ t ∈ Icc (0 : ℝ) T, |F t + overdampedLambda1 ν * G t| ≤ M_W ∧
          -M_G ≤ G t ∧ G t ≤ GBarPlus ∧ G t < 1 / (d : ℝ) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd;
    have hd_nn : (0 : ℝ) ≤ (d : ℝ) := hd_pos.le
  let GBar' : ℝ := max GBar 0; let GBarPlus : ℝ := (GBar' + 1 / (d : ℝ)) / 2
  have hGBar'_lt : GBar' < 1 / (d : ℝ) := max_lt hGBar (by positivity)
  have hGBar_lt : GBar < GBarPlus := by
    have := le_max_left GBar 0; dsimp [GBarPlus]; linarith only [this, hGBar'_lt]
  have hGBarPlus_lt : GBarPlus < 1 / (d : ℝ) := by dsimp [GBarPlus]; linarith only [hGBar'_lt]
  have hGBarPlus_pos : 0 < GBarPlus := by
    have := le_max_right GBar 0; dsimp [GBarPlus]
    linarith only [this, show (0 : ℝ) < 1 / (d : ℝ) by positivity]
  let M_G : ℝ := B + 1; let M_W : ℝ := 2 * B + 1; let c₀ : ℝ := min GBarPlus M_G
  have hMG : 0 < M_G := by dsimp [M_G]; positivity
  have hMW : 0 < M_W := by dsimp [M_W]; positivity
  have hc₀_pos : 0 < c₀ := lt_min hGBarPlus_pos hMG
  have hGBP_le_MG : GBarPlus ≤ M_G := by
    have h1 : (1 : ℝ) / (d : ℝ) ≤ 1 := div_le_one_of_le₀ (Nat.one_le_cast.mpr hd) hd_pos.le
    dsimp [M_G]; linarith only [hGBarPlus_lt, h1, hB]
  let K₁ : ℝ := (M_W + M_G + 2) + (d : ℝ) * (M_G + 1)
  let U_G : ℝ := 1 + (d : ℝ) * (M_G + 1); let C_W : ℝ := 4 * K₁ * (M_G + 1)
  let η_G : ℝ := min ((GBarPlus - GBar') / 2) (1 / 2 : ℝ)
  have hUG : 0 < U_G := by dsimp [U_G]; positivity
  have hCW : 0 < C_W := by dsimp [C_W, K₁]; positivity
  have hη_G : 0 < η_G := lt_min (by dsimp [GBarPlus]; linarith only [hGBar'_lt]) (by norm_num)
  let ν₁ : ℝ := max 3 (max (4 * K₁) (max (8 * C_W / c₀) (max (2 * (B + 1))
    (max (1024 * B / c₀ + 1) (U_G * (16 * B + 2 * C_W + 2 * (M_G + 1)) / η_G + 1)))))
  refine ⟨ν₁, le_max_left _ _, GBarPlus, M_W, M_G, hGBar_lt, hGBarPlus_lt, hMW, hMG,
    by dsimp [M_G]; linarith, hGBP_le_MG, fun {ν} hν {T} hT {F G} hFG hF0 hG0 hG0_bar ↦ ?_⟩
  have hν' : 3 ≤ ν ∧ 4 * K₁ ≤ ν ∧ 8 * C_W / c₀ ≤ ν ∧ 2 * (B + 1) ≤ ν ∧
      1024 * B / c₀ + 1 ≤ ν ∧ U_G * (16 * B + 2 * C_W + 2 * (M_G + 1)) / η_G + 1 ≤ ν := by
    dsimp only [ν₁] at hν
    rcases max_le_iff.mp hν with ⟨a, b⟩; rcases max_le_iff.mp b with ⟨c, d'⟩
    rcases max_le_iff.mp d' with ⟨e, f⟩; rcases max_le_iff.mp f with ⟨g, h⟩
    rcases max_le_iff.mp h with ⟨i, j⟩; exact ⟨a, c, e, g, i, j⟩
  obtain ⟨hν3, hν_K, hν_CW, hν_B, hν_exp, hν_η⟩ := hν'; have hν2 : 2 < ν := by linarith only [hν3]
  set l₁ := overdampedLambda1 ν; set l₂ := overdampedLambda2 ν
  have hl₁_pos := overdampedLambda1_pos hν2; have hl₁_lt1 := overdampedLambda1_lt_one hν2
  have hl₂_gt : ν / 2 < l₂ := by unfold l₂ overdampedLambda2; linarith only [overdampedDisc_pos hν2]
  have hl₂_pos' : 0 < l₂ := by linarith only [hl₂_gt, hν3]
  have h2K : 2 * K₁ ≤ l₂ := by linarith only [hν_K, hl₂_gt]
  have hG_all_lt : ∀ t ∈ Icc (0 : ℝ) T, G t < 1 / (d : ℝ) := fun t ht ↦
    (G_lt_inv_d_iff hd ordConnected_Icc ⟨le_rfl, hT⟩ hFG ht).mpr
      (lt_of_le_of_lt hG0_bar (hGBar_lt.trans hGBarPlus_lt))
  let W₁ : ℝ → ℝ := fun t ↦ F t + l₁ * G t
  have hW₁0 : |W₁ 0| ≤ 2 * B := by
    have h1 := abs_add_le (F 0) (l₁ * G 0); rw [abs_mul, abs_of_pos hl₁_pos] at h1
    nlinarith only [h1, hF0, hG0, hl₁_pos, hl₁_lt1, abs_nonneg (G 0)]
  have hCW_ratio : C_W * l₁ / l₂ ≤ l₁ * c₀ / 4 := by
    have h2 : 8 * C_W ≤ 2 * l₂ * c₀ := by
      nlinarith only [(div_le_iff₀ hc₀_pos).mp hν_CW, hl₂_gt, hc₀_pos]
    rw [div_le_div_iff₀ hl₂_pos' (by norm_num)]; nlinarith only [h2, hl₁_pos]
  have hW₁_at_one : 2 * B * Real.exp (-(l₂ / 4)) ≤ l₁ * c₀ / 4 := by
    have h1024B : 1024 * B ≤ ν * c₀ := (div_le_iff₀ hc₀_pos).mp (by linarith only [hν_exp])
    have hexp_sq : Real.exp (-(l₂ / 4)) ≤ (8 / l₂) ^ 2 := by
      have hhalf : Real.exp (-(l₂ / 8)) ≤ 8 / l₂ :=
        (exp_neg_le_inv_one_add (by positivity)).trans (by
          rw [inv_le_comm₀ (by positivity) (by positivity), inv_div]; linarith only [hl₂_pos'])
      rw [show -(l₂ / 4) = ((2 : ℕ) : ℝ) * -(l₂ / 8) by norm_num; ring, Real.exp_nat_mul]
      exact pow_le_pow_left₀ (Real.exp_pos _).le hhalf 2
    have hmul2 : 2 * B * (8 / l₂) ^ 2 ≤ l₁ * c₀ / 4 := by
      have hl12 : l₁ * l₂ = 1 := overdampedLambda1_mul_lambda2 hν2
      rw [div_pow, mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
      have hkey : 2 * B * 8 ^ 2 * 4 ≤ l₂ * c₀ := by nlinarith only [h1024B, hl₂_gt, hc₀_pos]
      calc 2 * B * 8 ^ 2 * 4 ≤ l₂ * c₀ := hkey
        _ = (l₁ * l₂) * l₂ * c₀ := by rw [hl12, one_mul]
        _ = l₁ * c₀ * l₂ ^ 2 := by ring
    exact (mul_le_mul_of_nonneg_left hexp_sq (by positivity)).trans hmul2
  have hl₁c₀_le_half : l₁ * c₀ / 2 ≤ 1 / 2 := by
    have hl1_lt :
      l₁ * ν < 2 := (lt_div_iff₀ (by linarith only [hν3])).mp (overdampedLambda1_lt_two_div hν2)
    have h2 := mul_le_mul_of_nonneg_left (min_le_right GBarPlus M_G : c₀ ≤ B + 1) hl₁_pos.le
    nlinarith only [h2, hν_B, hl1_lt, hl₁_pos]
  set T₁ := min T 1; have hT₁_nn : 0 ≤ T₁ := le_min hT zero_le_one
  have hT₁_le_T : T₁ ≤ T := min_le_left _ _; have hT₁_le_1 : T₁ ≤ 1 := min_le_right _ _
  have hF_c : ContinuousOn F (Icc 0 T) := fun t ht ↦ (hFG t ht).1.continuousWithinAt
  have hG_c : ContinuousOn G (Icc 0 T) := fun t ht ↦ (hFG t ht).2.continuousWithinAt
  have hW₁_c : ContinuousOn W₁ (Icc 0 T) := hF_c.add (continuousOn_const.mul hG_c)
  have hηG_half : η_G ≤ 1 / 2 := min_le_right _ _
  have hcont01 : ContinuousOn (fun s ↦ max (|W₁ s| - (M_W + 1)) (|G s - G 0| - η_G)) (Icc 0 T₁) :=
    ((continuous_abs.comp_continuousOn (hW₁_c.mono (Icc_subset_Icc_right hT₁_le_T))).sub
      continuousOn_const).sup ((continuous_abs.comp_continuousOn
      ((hG_c.mono (Icc_subset_Icc_right hT₁_le_T)).sub continuousOn_const)).sub continuousOn_const)
  have hbox01_lt : ∀ t ∈ Icc (0 : ℝ) T₁, max (|W₁ t| - (M_W + 1)) (|G t - G 0| - η_G) < 0 :=
    continuousOn_lt_zero_of_first_exit hT₁_nn hcont01
      (max_lt (by dsimp [M_W]; linarith only [hW₁0]) (by simp [hη_G]))
      fun t_star ht_star _ h_in ↦ by
        have hG_box : ∀ s ∈ Icc (0 : ℝ) t_star, |G s| ≤ M_G + 1 := fun s hs ↦ by
          have htri : |G s| ≤ |G s - G 0| + |G 0| := by simpa using abs_add_le (G s - G 0) (G 0)
          dsimp [M_G]; linarith only [htri, sub_nonpos.mp ((le_max_right _ _).trans (h_in s hs)),
            hG0, hηG_half]
        have hsub_T : Icc 0 t_star ⊆ Icc 0 T := Icc_subset_Icc_right (ht_star.2.trans hT₁_le_T)
        have hdec := eigComb1_sq_decay_on_Icc hν2 hMG h2K hFG ht_star.1 hsub_T
          (fun s hs ↦ sub_nonpos.mp ((le_max_left _ _).trans (h_in s hs))) hG_box
        have hW_star : |W₁ t_star| < M_W + 1 := by
          have hexp1 : Real.exp (-(l₂ / 4) * (t_star - 0)) ≤ 1 :=
            Real.exp_le_one_iff.mpr (by nlinarith only [ht_star.1, hl₂_gt, hν3])
          dsimp [M_W]; nlinarith only [hdec t_star ⟨ht_star.1, le_rfl⟩, hexp1, hCW_ratio,
            hl₁c₀_le_half, hW₁0, abs_nonneg (W₁ 0)]
        have hG'_c : ContinuousOn (fun τ ↦ F τ - (d : ℝ) * F τ * G τ) (Icc 0 t_star) :=
          (hF_c.mono hsub_T).sub ((continuousOn_const.mul (hF_c.mono hsub_T)).mul
            (hG_c.mono hsub_T))
        have hftc := integral_eq_sub_of_hasDerivWithinAt_on ordConnected_Icc ⟨le_rfl, ht_star.1⟩
          ⟨ht_star.1, le_rfl⟩ ht_star.1 (fun τ hτ ↦ (hFG τ (hsub_T hτ)).2.mono hsub_T) hG'_c
        have habs_int : |G t_star - G 0| ≤ U_G * (16 * B + 2 * C_W + 2 * (M_G + 1)) / ν := by
          let c0 : ℝ := C_W * l₁ / l₂ + l₁ * (M_G + 1)
          let bnd : ℝ → ℝ := fun τ ↦ U_G * (2 * B * Real.exp (-(l₂ / 4) * τ) + c0)
          have hbnd_c : Continuous bnd := by dsimp [bnd]; fun_prop
          have hmono : |G t_star - G 0| ≤ ∫ τ in (0 : ℝ)..t_star, bnd τ := by
            rw [← hftc]; refine (intervalIntegral.abs_integral_le_integral_abs ht_star.1).trans
              (intervalIntegral.integral_mono_on ht_star.1
                (hG'_c.norm.intervalIntegrable_of_Icc ht_star.1) (hbnd_c.intervalIntegrable _ _)
                fun τ hτ ↦ ?_)
            have hu_pos := sub_pos.mpr ((lt_div_iff₀' hd_pos).mp (hG_all_lt τ (hsub_T hτ)))
            have hu_le : |1 - (d : ℝ) * G τ| ≤ U_G := by
              rw [abs_of_pos hu_pos]; dsimp [U_G];
                nlinarith only [(abs_le.mp (hG_box τ hτ)).1, hd_nn]
            have hFτ : |F τ| ≤ 2 * B * Real.exp (-(l₂ / 4) * τ) + c0 := by
              have hd := hdec τ hτ; simp only [sub_zero] at hd
              nlinarith only [abs_sub_mul_le_add (x := F τ) (y := G τ) hl₁_pos, hd, hW₁0,
                hG_box τ hτ, hl₁_pos, Real.exp_pos (-(l₂ / 4) * τ)]
            rw [show F τ - (d : ℝ) * F τ * G τ = F τ * (1 - (d : ℝ) * G τ) by ring, abs_mul]
            exact (mul_le_mul hFτ hu_le (abs_nonneg _) (by positivity)).trans_eq (mul_comm _ _)
          have hsplit : (∫ τ in (0 : ℝ)..t_star, bnd τ) =
              U_G * ((∫ τ in (0 : ℝ)..t_star, 2 * B * Real.exp (-(l₂ / 4) * τ)) + c0 * t_star) := by
            dsimp only [bnd]
            rw [intervalIntegral.integral_const_mul,
              intervalIntegral.integral_add ((by fun_prop : Continuous fun τ ↦
                2 * B * Real.exp (-(l₂ / 4) * τ)).intervalIntegrable _ _) intervalIntegrable_const,
              intervalIntegral.integral_const, smul_eq_mul, sub_zero]; ring
          have hi1 : (∫ τ in (0 : ℝ)..t_star, 2 * B * Real.exp (-(l₂ / 4) * τ)) ≤ 16 * B / ν := by
            refine (integral_exp_neg0_le (by positivity) (by positivity) ht_star.1).trans ?_
            rw [div_div_eq_mul_div, div_le_div_iff₀ hl₂_pos' (by linarith only [hν3])]
            nlinarith only [hB, hl₂_gt, hν3]
          have hc0_nu : c0 ≤ (2 * C_W + 2 * (M_G + 1)) / ν := by
            have hCW_nu : C_W * l₁ / l₂ ≤ 2 * C_W / ν := by
              have h1 : C_W * l₁ ≤ C_W := mul_le_of_le_one_right hCW.le hl₁_lt1.le
              rw [div_le_div_iff₀ hl₂_pos' (by linarith only [hν3])];
                nlinarith only [h1, hCW, hl₂_gt, hν3]
            have hl₁_nu : l₁ * (M_G + 1) ≤ 2 * (M_G + 1) / ν := by
              have h1 := (lt_div_iff₀
                (by linarith only [hν3])).mp (overdampedLambda1_lt_two_div hν2)
              rw [le_div_iff₀ (by linarith only [hν3])]; nlinarith only [h1, hMG]
            dsimp only [c0]; linarith only [hCW_nu, hl₁_nu,
              show 2 * C_W / ν + 2 * (M_G + 1) / ν = (2 * C_W + 2 * (M_G + 1)) / ν by ring]
          have hc0_t : c0 * t_star ≤ (2 * C_W + 2 * (M_G + 1)) / ν :=
            (mul_le_of_le_one_right (by dsimp [c0]; positivity)
              (ht_star.2.trans hT₁_le_1)).trans hc0_nu
          have hsum_le : (∫ τ in (0 : ℝ)..t_star, 2 * B * Real.exp (-(l₂ / 4) * τ)) + c0 * t_star ≤
              (16 * B + 2 * C_W + 2 * (M_G + 1)) / ν := by
            exact (add_le_add hi1 hc0_t).trans_eq (by ring)
          calc |G t_star - G 0| ≤ ∫ τ in (0 : ℝ)..t_star, bnd τ := hmono
            _ = U_G * ((∫ τ in (0 : ℝ)..t_star, 2 * B * Real.exp (-(l₂ / 4) * τ)) +
                  c0 * t_star) := hsplit
            _ ≤ U_G * ((16 * B + 2 * C_W + 2 * (M_G + 1)) / ν) :=
                mul_le_mul_of_nonneg_left hsum_le hUG.le
            _ = U_G * (16 * B + 2 * C_W + 2 * (M_G + 1)) / ν := mul_div_assoc' _ _ _
        have hUG_lt : U_G * (16 * B + 2 * C_W + 2 * (M_G + 1)) / ν < η_G :=
          (div_lt_iff₀ (by linarith only [hν3])).mpr
            (by linarith only [(div_lt_iff₀ hη_G).mp (by linarith only [hν_η] :
              U_G * (16 * B + 2 * C_W + 2 * (M_G + 1)) / η_G < ν)])
        exact max_lt (by linarith only [hW_star]) (by linarith only [habs_int, hUG_lt])
  have hbox01 : ∀ t ∈ Icc (0 : ℝ) T₁, |W₁ t| ≤ M_W + 1 ∧ |G t - G 0| ≤ η_G := fun t ht ↦
    ⟨by linarith only [(max_lt_iff.mp (hbox01_lt t ht)).1],
     by linarith only [(max_lt_iff.mp (hbox01_lt t ht)).2]⟩
  have hdec01 := eigComb1_sq_decay_on_Icc hν2 hMG h2K hFG hT₁_nn
    (Icc_subset_Icc_right hT₁_le_T) (fun s hs ↦ (hbox01 s hs).1)
    (fun s hs ↦ by
      have htri : |G s| ≤ |G s - G 0| + |G 0| := by simpa using abs_add_le (G s - G 0) (G 0)
      dsimp [M_G]; linarith only [htri, (hbox01 s hs).2, hG0, hηG_half])
  have htrap01 : ∀ t ∈ Icc (0 : ℝ) T₁, |W₁ t| ≤ M_W ∧ -M_G ≤ G t ∧ G t ≤ GBarPlus := fun t ht ↦ by
    have hd := hdec01 t ht; simp only [sub_zero] at hd
    have hexp1 : Real.exp (-(l₂ / 4) * t) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith only [ht.1, hl₂_gt, hν3])
    refine ⟨by
        dsimp [M_W]
        nlinarith only [hd, hexp1, hCW_ratio, hl₁c₀_le_half, hW₁0, abs_nonneg (W₁ 0)],
      by dsimp [M_G]; linarith only [(abs_le.mp (hbox01 t ht).2).1, (abs_le.mp hG0).1, hηG_half],
      by have hη1 : η_G ≤ ((GBar' + 1 / (d : ℝ)) / 2 - GBar') / 2 := min_le_left _ _
         have hG0' : G 0 ≤ GBar' := hG0_bar.trans (le_max_left GBar 0); dsimp only [GBarPlus]
         linarith only [(abs_le.mp (hbox01 t ht).2).2, hG0', hη1, hGBar'_lt]⟩
  intro t ht
  by_cases ht1 : t ≤ 1
  · obtain ⟨h1, h2, h3⟩ := htrap01 t ⟨ht.1, le_min ht.2 ht1⟩
    exact ⟨h1, h2, h3, h3.trans_lt hGBarPlus_lt⟩
  · push Not at ht1; have hT1 : 1 < T := lt_of_lt_of_le ht1 ht.2
    have h1_mem : (1 : ℝ) ∈ Icc 0 T₁ := ⟨zero_le_one, (min_eq_right hT1.le : T₁ = 1) ▸ le_rfl⟩
    have hW₁_one : |W₁ 1| ≤ l₁ * c₀ / 2 := by
      have hd := hdec01 1 h1_mem; simp only [sub_zero, mul_one] at hd
      nlinarith only [hd, hW₁0, hW₁_at_one, hCW_ratio, Real.exp_pos (-(l₂ / 4))]
    exact overdamped_trapping_after_one hd hν3 hGBarPlus_pos hGBarPlus_lt
      (by dsimp [M_W]; linarith only [hB]) hMG hGBP_le_MG hFG hT1 hW₁_one
      (htrap01 1 h1_mem).2.1 (htrap01 1 h1_mem).2.2 h2K hCW_ratio hl₁c₀_le_half ⟨ht1.le, ht.2⟩

/-- Global existence of overdamped solutions `(F, G)` of `\eqref{FG4}` on `Ici 0` for `1 ≤ d`,
uniformly across all initial data `|F₀| ≤ B`, `|G₀| ≤ B`, `G₀ ≤ GBar < 1 / d`. -/
theorem exists_global_characteristicFG_overdamped {d : ℕ} (hd : 1 ≤ d) {B GBar : ℝ}
    (hB : 0 ≤ B) (hGBar : GBar < 1 / (d : ℝ)) :
    ∃ ν₁ : ℝ, 3 ≤ ν₁ ∧ ∀ {ν : ℝ}, ν₁ ≤ ν → ∀ {f₀ g₀ : ℝ},
      |f₀| ≤ B → |g₀| ≤ B → g₀ ≤ GBar →
      ∃ F G : ℝ → ℝ, F 0 = f₀ ∧ G 0 = g₀ ∧ Continuous F ∧ Continuous G ∧
        IsCharacteristicFG d ν F G (Ici 0) := by
  obtain ⟨ν₁, hν₁, _, M_W, M_G, _, _, hMW, _, hB_le_MG, hGBP_le_MG, htrap⟩ :=
    overdamped_trapping_on_Icc hd hB hGBar
  refine ⟨ν₁, hν₁, fun {ν} hν {f₀ g₀} hf₀ hg₀ hg₀_bar ↦ ?_⟩
  have hν2 : 2 < ν := by linarith only [hν₁, hν]
  let R : ℝ := M_W + M_G + 2; have hR : 0 < R := by dsimp [R]; positivity
  let γ : ℝ → (Fin 2 → ℝ) :=
    ODE.globalSolution (truncFGField d ν R) (lipschitzWith_truncFGField d ν hR.le) ![f₀, g₀]
  let F : ℝ → ℝ := fun t ↦ γ t 0; let G : ℝ → ℝ := fun t ↦ γ t 1
  have hF0_eq : F 0 = f₀ := by simp [F, γ, ODE.globalSolution_zero]
  have hG0_eq : G 0 = g₀ := by simp [G, γ, ODE.globalSolution_zero]
  have hγ_comp : ∀ (i : Fin 2) (t : ℝ), HasDerivAt (fun s ↦ γ s i) (truncFGField d ν R (γ t) i) t :=
    fun i t ↦ (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ :
      Fin 2 ↦ ℝ) i).hasFDerivAt.comp_hasDerivAt
      t (ODE.hasDerivAt_globalSolution _ _ ![f₀, g₀] t)
  have hF_c : Continuous F := continuous_iff_continuousAt.mpr fun x ↦ (hγ_comp 0 x).continuousAt
  have hG_c : Continuous G := continuous_iff_continuousAt.mpr fun x ↦ (hγ_comp 1 x).continuousAt
  have hderiv_of_box : ∀ {s : ℝ}, |F s| ≤ R → |G s| ≤ R →
      HasDerivWithinAt F (-F s ^ 2 - G s - ν * F s) (Ici 0) s ∧
      HasDerivWithinAt G (F s - (d : ℝ) * F s * G s) (Ici 0) s := fun hc0 hc1 ↦
    ⟨(hγ_comp 0 _).hasDerivWithinAt.congr_deriv
      (by simp [truncFGField, F, G, clamp2R_eq_self hc0, clamp2R_eq_self hc1]),
     (hγ_comp 1 _).hasDerivWithinAt.congr_deriv
      (by simp [truncFGField, F, G, clamp2R_eq_self hc0, clamp2R_eq_self hc1])⟩
  have hstay : ∀ t ∈ Ici (0 : ℝ), |F t| ≤ R ∧ |G t| ≤ R := fun T hT0 ↦ by
    have hlt := continuousOn_lt_zero_of_first_exit hT0
      (((continuous_abs.comp hF_c).sub continuous_const).max
        ((continuous_abs.comp hG_c).sub continuous_const)).continuousOn
      (by change max (|F 0| - R) (|G 0| - R) < 0
          exact max_lt (by rw [hF0_eq]; dsimp [R]; linarith only [hf₀, hMW, hB_le_MG])
            (by rw [hG0_eq]; dsimp [R]; linarith only [hg₀, hMW, hB_le_MG]))
      fun t_star ht_star _ hbox ↦ by
      have hb_star := htrap hν ht_star.1
        (fun s hs ↦ by
          have hb := hbox s hs; dsimp only [Pi.sub_apply, Function.comp_apply] at hb
          have hd := hderiv_of_box (sub_nonpos.mp ((le_max_left _ _).trans hb))
            (sub_nonpos.mp ((le_max_right _ _).trans hb))
          exact ⟨hd.1.mono Icc_subset_Ici_self, hd.2.mono Icc_subset_Ici_self⟩)
        (hF0_eq ▸ hf₀) (hG0_eq ▸ hg₀) (hG0_eq ▸ hg₀_bar) t_star ⟨ht_star.1, le_rfl⟩
      have hG_star : |G t_star| ≤ M_G := abs_le.mpr ⟨hb_star.2.1, hb_star.2.2.1.trans hGBP_le_MG⟩
      have hF_star : |F t_star| ≤ M_W + M_G := by
        nlinarith only [abs_sub_mul_le_add (x := F t_star) (y := G t_star)
          (overdampedLambda1_pos hν2),
          overdampedLambda1_lt_one hν2, hb_star.1, hG_star, abs_nonneg (G t_star)]
      change max (|F t_star| - R) (|G t_star| - R) < 0
      exact max_lt (by dsimp only [R]; linarith only [hF_star])
        (by dsimp only [R]; linarith only [hG_star, hMW])
    have hT := max_lt_iff.mp (hlt T ⟨hT0, le_rfl⟩)
    simp only [Pi.sub_apply, Function.comp_apply] at hT
    exact ⟨by dsimp only [R]; linarith only [hT.1], by dsimp only [R]; linarith only [hT.2]⟩
  exact ⟨F, G, hF0_eq, hG0_eq, hF_c, hG_c, fun t ht ↦ hderiv_of_box (hstay t ht).1 (hstay t ht).2⟩

/-- **Overdamped `(F, G)` exponential decay and $L^1$ integrability (`\eqref{GFexp2}`, `line
718`)**: for `1 ≤ d` and uniform initial bounds `|F 0| ≤ B`, `|G 0| ≤ B`, `G 0 ≤ GBar < 1 / d`,
there exist `ν₁ > 2` and uniform `L^∞` / `L^1` bounds `M_F, M_G, M_G_exp, C_int > 0` (independent of
`ν` and `r₀`), and for each `ν ≥ ν₁` a constant `C₁ > 0` (uniform across `r₀ ≥ 0`), such that `G t <
1 / d`, `∫₀ᵗ |F τ| dτ ≤ C_int`, and `|F t| + |G t| ≤ C₁ * exp(-λ₁ * t)` for all `t ∈ Ici 0`. -/
theorem overdamped_characteristicFG_decay {d : ℕ} (hd : 1 ≤ d) {B GBar : ℝ}
    (hB : 0 ≤ B) (hGBar : GBar < 1 / (d : ℝ)) :
    ∃ ν₁ : ℝ, 3 ≤ ν₁ ∧ ∃ GBarPlus M_F M_G M_G_exp C_int : ℝ,
      GBar < GBarPlus ∧ GBarPlus < 1 / (d : ℝ) ∧ 0 < M_F ∧ 0 < M_G ∧ 0 < M_G_exp ∧ 0 < C_int ∧
      ∀ {ν : ℝ}, ν₁ ≤ ν → ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ {F G : ℝ → ℝ},
        IsCharacteristicFG d ν F G (Ici 0) → |F 0| ≤ B → |G 0| ≤ B → G 0 ≤ GBar →
        ∀ t ∈ Ici (0 : ℝ), G t ≤ GBarPlus ∧ G t < 1 / (d : ℝ) ∧ |F t| ≤ M_F ∧ |G t| ≤ M_G ∧
          |G t| ≤ M_G_exp * Real.exp (-(overdampedLambda1 ν * (1 - (d : ℝ) * GBarPlus) / 2) * t) ∧
          ∫ τ in (0 : ℝ)..t, |F τ| ≤ C_int ∧ |F t| +
            |G t| ≤ C₁ * Real.exp (-overdampedLambda1 ν * t) := by
  obtain ⟨ν₁₀, hν₁₀, GBarPlus, M_W, M_G, hGBar_lt, hGBarPlus_lt, hMW, hMG, _, hGBP_le_MG, htrap⟩ :=
    overdamped_trapping_on_Icc hd hB hGBar
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd;
    have hd_nn : (0 : ℝ) ≤ (d : ℝ) := hd_pos.le
  let M_F : ℝ := M_W + M_G; let δp : ℝ := 1 - (d : ℝ) * GBarPlus; let U_G : ℝ := 1 + (d : ℝ) * M_G
  let c_W : ℝ := 8 * U_G ^ 2 / δp; let K₁ : ℝ := (M_W + M_G + 2) + (d : ℝ) * (M_G + 1)
  let C_L1 : ℝ := M_G ^ 2 + c_W * M_W ^ 2
  let M_G_exp : ℝ := 4 * (M_G + 2 * Real.sqrt C_L1 + Real.sqrt (C_L1 / c_W) + M_F)
  let C_int : ℝ := 4 * B + 4 * M_G_exp / δp + 1
  have hMF : 0 < M_F := by dsimp [M_F]; positivity
  have hδp : 0 < δp := sub_pos.mpr ((lt_div_iff₀' hd_pos).mp hGBarPlus_lt)
  have hUG : 0 < U_G := by dsimp [U_G]; positivity
  have hc_W : 0 < c_W := by dsimp [c_W]; positivity
  have hK₁ : 0 < K₁ := by dsimp [K₁]; positivity
  have hCL1 : 0 < C_L1 := by dsimp [C_L1]; positivity
  have hMGexp : 0 < M_G_exp := by dsimp [M_G_exp]; positivity
  let ν₁ : ℝ := max ν₁₀ (max (4 * K₁) (max (16 * c_W * K₁ ^ 2 / δp + 4) (c_W * δp ^ 2 / U_G ^ 2 +
    4)))
  refine ⟨ν₁, hν₁₀.trans (le_max_left _ _), GBarPlus, M_F, M_G, M_G_exp, C_int,
    hGBar_lt, hGBarPlus_lt, hMF, hMG, hMGexp, by dsimp [C_int]; positivity, fun {ν} hν ↦ ?_⟩
  have hν' : ν₁₀ ≤ ν ∧ 4 * K₁ ≤ ν ∧ 16 * c_W * K₁ ^ 2 / δp + 4 ≤ ν ∧
      c_W * δp ^ 2 / U_G ^ 2 + 4 ≤ ν := by
    dsimp only [ν₁] at hν
    rcases max_le_iff.mp hν with ⟨a, b⟩; rcases max_le_iff.mp b with ⟨c, d'⟩
    rcases max_le_iff.mp d' with ⟨e, f⟩; exact ⟨a, c, e, f⟩
  obtain ⟨hν_base, hν_K, hν_K2, hν_W2⟩ := hν'
  have hν3 : 3 ≤ ν := hν₁₀.trans hν_base; have hν2 : 2 < ν := by linarith only [hν3]
  set l₁ := overdampedLambda1 ν; set l₂ := overdampedLambda2 ν
  have hl₁_pos := overdampedLambda1_pos hν2; have hl₁_lt1 := overdampedLambda1_lt_one hν2
  have hl₁_lt2 := overdampedLambda1_lt_two_div hν2
  have hl₂_pos := overdampedLambda2_pos hν2; have hl₁₂ := overdampedLambda1_mul_lambda2 hν2
  have hl₂_gt : ν / 2 < l₂ := by unfold l₂ overdampedLambda2; linarith only [overdampedDisc_pos hν2]
  set μ := l₁ * δp / 2; have hμ_pos : 0 < μ := by positivity
  let K_g : ℝ := 4 * (1 + (d : ℝ) * l₂)
  let C₁ : ℝ := 8 * (2 * ((2 + l₂) * B + 1)) * Real.exp (8 * K_g * (M_G_exp / μ) + 1)
  refine ⟨C₁, by dsimp [C₁, K_g]; positivity, fun {F G} hFG hF0 hG0 hG0_bar t ht ↦ ?_⟩
  let W₁ : ℝ → ℝ := fun s ↦ F s + l₁ * G s
  have htrap_all : ∀ s ∈ Ici (0 : ℝ),
      |W₁ s| ≤ M_W ∧ -M_G ≤ G s ∧ G s ≤ GBarPlus ∧ G s < 1 / (d : ℝ) := fun s hs ↦
    htrap hν_base hs (fun u hu ↦ ⟨(hFG u hu.1).1.mono Icc_subset_Ici_self,
      (hFG u hu.1).2.mono Icc_subset_Ici_self⟩) hF0 hG0 hG0_bar s ⟨hs, le_rfl⟩
  have hFG_bnd : ∀ s ∈ Ici (0 : ℝ), |F s| ≤ M_F ∧ |G s| ≤ M_G ∧ 1 - (d : ℝ) * G s ≤ U_G := by
    intro s hs; obtain ⟨hW, hGlo, hGhi, _⟩ := htrap_all s hs
    have hGs : |G s| ≤ M_G := abs_le.mpr ⟨hGlo, hGhi.trans hGBP_le_MG⟩
    refine ⟨?_, hGs, by dsimp [U_G]; nlinarith only [hGlo, hd_nn]⟩
    dsimp [M_F]; nlinarith only [abs_sub_mul_le_add (x := F s) (y := G s) hl₁_pos,
      hW, hGs, hl₁_pos, hl₁_lt1, abs_nonneg (G s)]
  have h2K : 2 * K₁ ≤ l₂ := by linarith only [hν_K, hl₂_gt]
  have hfac_bnd : ∀ u ∈ Ici (0 : ℝ), |-F u - (d : ℝ) * l₁ * G u| ≤ K₁ := fun u hu ↦ by
    obtain ⟨hFu, hGu, _⟩ := hFG_bnd u hu; have h1 := abs_sub (-F u) ((d : ℝ) * l₁ * G u)
    rw [abs_neg, abs_mul, abs_mul, abs_of_nonneg hd_nn, abs_of_pos hl₁_pos] at h1
    have h2 : (d : ℝ) * l₁ * |G u| ≤ (d : ℝ) * (M_G + 1) := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left
        (by nlinarith only [hGu, hl₁_pos, hl₁_lt1, abs_nonneg (G u)]) hd_nn
    dsimp only [K₁, M_F] at hFu ⊢; linarith only [h1, hFu, h2]
  have hl₁_sq : l₁ ^ 2 ≤ l₁ := by nlinarith only [hl₁_pos, hl₁_lt1]
  have hl₁_nu : l₁ * ν ≤ 2 := (lt_div_iff₀ (by linarith only [hν3])).mp hl₁_lt2 |>.le
  let L₁ : ℝ → ℝ := fun s ↦ G s ^ 2 + c_W * W₁ s ^ 2
  have hL₁_decay : ∀ s ∈ Ici (1 : ℝ), L₁ s ≤ C_L1 * Real.exp (-(l₁ * δp) * (s - 1)) := fun s hs ↦ by
    have hdec := exp_decay_of_deriv_le_on ordConnected_Ici (a := 1) (α := l₁ * δp) (β := 0)
      (by positivity) le_rfl (le_rfl : (1 : ℝ) ∈ Ici 1)
      (f := L₁) (f' := fun u ↦ 2 * G u * (F u - (d : ℝ) * F u * G u) +
        2 * c_W * W₁ u * (-l₂ * W₁ u - F u ^ 2 - (d : ℝ) * l₁ * F u * G u))
      (fun u hu ↦ ((((hFG u (zero_le_one.trans hu)).2.pow 2).add
        (((hasDerivWithinAt_eigComb1 hν2 hFG (zero_le_one.trans hu)).pow 2).const_mul
          c_W)).congr_deriv
          (by dsimp only [W₁, l₁, l₂]; norm_num; ring)).mono (Ici_subset_Ici.mpr zero_le_one))
      (fun u hu ↦ by
        obtain ⟨_, _, hGhi, _⟩ := htrap_all u (zero_le_one.trans hu)
        obtain ⟨_, _, hUGu⟩ := hFG_bnd u (zero_le_one.trans hu)
        have hu_lo : δp ≤ 1 - (d : ℝ) * G u := by dsimp [δp]; nlinarith only [hGhi, hd_nn]
        have ham := am_gm_eps (by positivity : 0 < l₁ * δp / 2) |G u| (U_G * |W₁ u|)
        rw [sq_abs, mul_pow, sq_abs] at ham
        have hG_term : 2 * G u * (F u - (d : ℝ) * F u * G u) ≤
            -(3 / 2) * (l₁ * δp) * G u ^ 2 + (2 * U_G ^ 2 / (l₁ * δp)) * W₁ u ^ 2 := by
          have heq : 2 * G u * (F u - (d : ℝ) * F u * G u) =
              -2 * l₁ * (1 - (d : ℝ) * G u) * G u ^ 2 + 2 * (1 - (d : ℝ) * G u) * (G u * W₁ u) := by
            dsimp [W₁]; ring
          have hs1 : -2 * l₁ * (1 - (d : ℝ) * G u) * G u ^ 2 ≤ -2 * (l₁ * δp) * G u ^ 2 := by
            have := mul_le_mul_of_nonneg_left hu_lo hl₁_pos.le;
              nlinarith only [this, sq_nonneg (G u)]
          have hs2 : 2 * (1 - (d : ℝ) * G u) * (G u * W₁ u) ≤ 2 * |G u| * (U_G * |W₁ u|) := by
            have h1 : 2 * (1 - (d : ℝ) * G u) * (G u * W₁ u) ≤ 2 * U_G * (|G u| * |W₁ u|) :=
              (mul_le_mul_of_nonneg_left ((le_abs_self _).trans_eq (abs_mul _ _))
                (by linarith only [hu_lo, hδp])).trans
                (mul_le_mul_of_nonneg_right (by linarith only [hUGu]) (by positivity))
            linarith only [h1]
          have hdiv_eq :
            U_G ^ 2 * W₁ u ^ 2 / (l₁ * δp / 2) = (2 * U_G ^ 2 / (l₁ * δp)) * W₁ u ^ 2 := by
            field_simp [hl₁_pos.ne', hδp.ne']
          linarith only [heq, hs1, hs2, ham, hdiv_eq]
        have hK_rate : c_W * (2 * K₁ ^ 2 * l₁ ^ 2 / l₂) ≤ (1 / 2) * (l₁ * δp) := by
          have h2 : 16 * c_W * K₁ ^ 2 ≤ ν * δp := (div_le_iff₀ hδp).mp (by linarith only [hν_K2])
          rw [mul_div_assoc', div_le_iff₀ hl₂_pos]
          calc c_W * (2 * K₁ ^ 2 * l₁ ^ 2) ≤ c_W * (2 * K₁ ^ 2 * l₁) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hl₁_sq (by positivity)) hc_W.le
            _ = (16 * c_W * K₁ ^ 2) * (l₁ / 8) := by ring
            _ ≤ (ν * δp) * (l₁ / 8) := mul_le_mul_of_nonneg_right h2 (by positivity)
            _ = (1 / 8) * (l₁ * ν) * δp := by ring
            _ ≤ (1 / 8) * 2 * δp :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hl₁_nu (by norm_num)) hδp.le
            _ ≤ (1 / 2) * δp * (l₁ * l₂) := by rw [hl₁₂]; linarith only [hδp]
            _ = (1 / 2) * (l₁ * δp) * l₂ := by ring
        have hW_rate : 2 * U_G ^ 2 / (l₁ * δp) + c_W * (l₁ * δp) ≤ c_W * (l₂ / 2) := by
          have h2 : c_W * δp ^ 2 ≤ U_G ^ 2 * ν :=
            ((div_le_iff₀ (by positivity : 0 < U_G ^ 2)).mp (by linarith only [hν_W2])).trans_eq
              (mul_comm _ _)
          have h4 : c_W * (l₁ * δp) ^ 2 ≤ 2 * U_G ^ 2 := by
            calc c_W * (l₁ * δp) ^ 2 = c_W * δp ^ 2 * l₁ ^ 2 := by ring
              _ ≤ c_W * δp ^ 2 * l₁ := mul_le_mul_of_nonneg_left hl₁_sq (by positivity)
              _ ≤ U_G ^ 2 * ν * l₁ := mul_le_mul_of_nonneg_right h2 hl₁_pos.le
              _ = U_G ^ 2 * (l₁ * ν) := by ring
              _ ≤ 2 * U_G ^ 2 := by nlinarith only [hl₁_nu, sq_nonneg U_G]
          have hcW_l₂ : c_W * l₂ = 8 * U_G ^ 2 / (l₁ * δp) := by
            dsimp [c_W];
              rw [div_mul_eq_mul_div, div_eq_div_iff hδp.ne' (mul_ne_zero hl₁_pos.ne' hδp.ne')]
            calc 8 * U_G ^ 2 * l₂ * (l₁ * δp) = 8 * U_G ^ 2 * δp * (l₁ * l₂) := by ring
              _ = 8 * U_G ^ 2 * δp := by rw [hl₁₂, mul_one]
          have h4' : c_W * (l₁ * δp) ≤ 2 * U_G ^ 2 / (l₁ * δp) :=
            (le_div_iff₀ (by positivity : 0 < l₁ * δp)).mpr
              (by
                have hsq_eq : c_W * (l₁ * δp) * (l₁ * δp) = c_W * (l₁ * δp) ^ 2 := by ring
                linarith only [h4, hsq_eq])
          have h4'' : 2 * (2 * U_G ^ 2 / (l₁ * δp)) = (8 * U_G ^ 2 / (l₁ * δp)) / 2 := by ring
          linarith only [h4', hcW_l₂, h4'']
        dsimp only [L₁]; nlinarith only [hG_term,
          mul_le_mul_of_nonneg_left (eigComb1_sq_drift hν2 h2K (hfac_bnd u (zero_le_one.trans hu)))
            hc_W.le, hK_rate, hW_rate, sq_nonneg (G u), sq_nonneg (W₁ u)]) hs hs
    have hL₁_1 : L₁ 1 ≤ C_L1 := by
      dsimp [L₁, C_L1]
      exact add_le_add (sq_le_sq.mpr (by rw [abs_of_pos hMG]; exact (hFG_bnd 1 zero_le_one).2.1))
        (mul_le_mul_of_nonneg_left (sq_le_sq.mpr (by
            rw [abs_of_pos hMW]
            exact (htrap_all 1 zero_le_one).1))
          hc_W.le)
    simp only [zero_div, add_zero] at hdec
    exact hdec.trans (mul_le_mul_of_nonneg_right hL₁_1 (Real.exp_pos _).le)
  have hμ_le_one : μ ≤ 1 := by
    have hδ_le_UG : δp ≤ U_G := by
      dsimp [δp, U_G]; nlinarith only [(htrap_all 0 le_rfl).2.1, (htrap_all 0 le_rfl).2.2.1, hd_nn]
    have hU_lt : U_G ≤ ν := by dsimp [K₁, U_G] at hν_K ⊢; nlinarith only [hν_K, hMW, hMG, hd_nn]
    dsimp only [μ]; nlinarith only [hl₁_nu, hδ_le_UG, hU_lt, hl₁_pos, hδp]
  have hFG_mu : ∀ s ∈ Ici (0 : ℝ), |F s| + |G s| ≤ M_G_exp * Real.exp (-μ * s) := fun s hs ↦ by
    by_cases hs1 : s ≤ 1
    · have hexp_ge : 1 ≤ 4 * Real.exp (-μ * s) := by
        have h1 : Real.exp (-1) ≤ Real.exp (-μ * s) :=
          Real.exp_le_exp.mpr (by nlinarith only [show (0 : ℝ) ≤ s from hs, hs1, hμ_le_one, hμ_pos])
        have h2 := mul_le_mul_of_nonneg_right exp_one_le_four (Real.exp_pos (-1)).le
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h2; linarith only [h1, h2]
      calc |F s| + |G s| ≤ M_F + M_G := by linarith only [(hFG_bnd s hs).1, (hFG_bnd s hs).2.1]
        _ ≤ (4 * (M_F + M_G)) * Real.exp (-μ * s) := by
          nlinarith only [hexp_ge, hMF, hMG, Real.exp_pos (-μ * s)]
        _ ≤ M_G_exp * Real.exp (-μ * s) := mul_le_mul_of_nonneg_right
            (by
              dsimp [M_G_exp]
              nlinarith only [Real.sqrt_nonneg C_L1, Real.sqrt_nonneg (C_L1 / c_W),
                hMG, hMF]) (Real.exp_pos _).le
    · push Not at hs1
      have hG_s1 : |G s| ≤ Real.sqrt C_L1 * Real.exp (-μ * (s - 1)) :=
        abs_le_of_sq_le_sq (by positivity) (by
          rw [mul_pow, Real.sq_sqrt hCL1.le, neg_mul, ← exp_neg_two_mul_eq_sq]
          convert (le_add_of_nonneg_right (by positivity : 0 ≤ c_W * W₁ s ^ 2)).trans
            (hL₁_decay s hs1.le) using 2; congr 1; dsimp [μ]; ring)
      have hW_s1 : |W₁ s| ≤ Real.sqrt (C_L1 / c_W) * Real.exp (-μ * (s - 1)) :=
        abs_le_of_sq_le_sq (by positivity) (by
          rw [mul_pow, Real.sq_sqrt (by positivity), neg_mul, ← exp_neg_two_mul_eq_sq,
            div_mul_eq_mul_div, le_div_iff₀ hc_W]
          have h1 := (le_add_of_nonneg_left (sq_nonneg (G s))).trans (hL₁_decay s hs1.le)
          have hexp_eq : Real.exp (-(l₁ * δp) * (s - 1)) = Real.exp (-2 * (μ * (s - 1))) :=
            congrArg Real.exp (by dsimp only [μ]; ring)
          rw [← hexp_eq]; linarith only [h1, show W₁ s ^ 2 * c_W = c_W * W₁ s ^ 2 by ring])
      have hF_s1 : |F s| ≤ (Real.sqrt (C_L1 / c_W) + Real.sqrt C_L1) * Real.exp (-μ * (s - 1)) := by
        nlinarith only [abs_sub_mul_le_add (x := F s) (y := G s) hl₁_pos, hG_s1, hW_s1,
          hl₁_pos, hl₁_lt1, abs_nonneg (G s), Real.exp_pos (-μ * (s - 1))]
      have hexp4 : Real.exp (-μ * (s - 1)) ≤ 4 * Real.exp (-μ * s) := by
        rw [show Real.exp (-μ * (s - 1)) = Real.exp μ * Real.exp (-μ * s) by
          rw [← Real.exp_add]; congr 1; ring]
        exact mul_le_mul_of_nonneg_right ((Real.exp_le_exp.mpr hμ_le_one).trans exp_one_le_four)
          (Real.exp_pos _).le
      calc |F s| + |G s| ≤ (4 * (Real.sqrt (C_L1 / c_W) +
        2 * Real.sqrt C_L1)) * Real.exp (-μ * s) := by
            nlinarith only [hF_s1, hG_s1, hexp4, Real.sqrt_nonneg C_L1,
              Real.sqrt_nonneg (C_L1 / c_W),
              Real.exp_pos (-μ * s)]
        _ ≤ M_G_exp * Real.exp (-μ * s) := mul_le_mul_of_nonneg_right
            (by dsimp only [M_G_exp]; nlinarith only [hMG, hMF]) (Real.exp_pos _).le
  have hF_c : ContinuousOn F (Ici 0) := fun s hs ↦ (hFG s hs).1.continuousWithinAt
  have hG_c : ContinuousOn G (Ici 0) := fun s hs ↦ (hFG s hs).2.continuousWithinAt
  have hint_FG : ∀ r ∈ Ici (0 : ℝ), ∫ τ in (0 : ℝ)..r, (|F τ| + |G τ|) ≤ M_G_exp / μ := fun r hr ↦
    (integral_mono_Ici (hF_c.norm.add hG_c.norm) (by fun_prop) le_rfl hr
      fun s hs ↦ hFG_mu s hs.1).trans
      (integral_exp_neg0_le hMGexp.le hμ_pos hr)
  have hint_F_le : ∫ τ in (0 : ℝ)..t, |F τ| ≤ C_int := by
    have hW0 : |W₁ 0| ≤ 2 * B := by
      have ha := abs_add_le (F 0) (l₁ * G 0); rw [abs_mul, abs_of_pos hl₁_pos] at ha
      nlinarith only [ha, hF0, hG0, hl₁_pos, hl₁_lt1, abs_nonneg (G 0)]
    have hW₁_c : ContinuousOn W₁ (Ici 0) := hF_c.add (continuousOn_const.mul hG_c)
    have hint_W₁_raw := integral_damped_abs_le hl₂_pos
      (fun r hr ↦ (hasDerivWithinAt_eigComb1 hν2 hFG hr).congr_deriv
        (by dsimp only [Pi.sub_apply, Pi.neg_apply, Pi.pow_apply, Pi.mul_apply, l₁]))
      continuousOn_const (fun _ _ ↦ le_rfl)
      (((hF_c.pow 2).neg).sub (((continuousOn_const (c := (d : ℝ) * l₁)).mul hF_c).mul hG_c))
      ((continuousOn_const (c := K₁)).mul hF_c.abs)
      (fun _ _ ↦ mul_nonneg hK₁.le (abs_nonneg _))
      (fun _ _ ↦ by dsimp only [Pi.sub_apply, Pi.neg_apply, Pi.pow_apply, Pi.mul_apply, l₁]; ring)
      ht (fun τ hτ ↦ by
        dsimp only [Pi.sub_apply, Pi.neg_apply, Pi.pow_apply, Pi.mul_apply]
        rw [show -F τ ^ 2 - (d : ℝ) * l₁ * F τ * G τ = F τ * (-F τ - (d : ℝ) * l₁ * G τ) by ring,
          abs_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right (hfac_bnd τ hτ.1) (abs_nonneg _))
    dsimp only [Pi.mul_apply] at hint_W₁_raw
    rw [intervalIntegral.integral_const_mul] at hint_W₁_raw
    have hint_W₁ : ∫ τ in (0 : ℝ)..t, |W₁ τ| ≤ 2 * B + (1 / 2) * ∫ τ in (0 : ℝ)..t, |F τ| := by
      have hK_half : K₁ / l₂ ≤ 1 / 2 := by rw [div_le_div_iff₀ hl₂_pos two_pos]; linarith only [h2K]
      have h2B_l₂ :
        2 * B / l₂ ≤ 2 * B := div_le_self (by positivity) (one_lt_overdampedLambda2 hν2).le
      have hF_nn : 0 ≤ ∫ τ in (0 :
        ℝ)..t, |F τ| := intervalIntegral.integral_nonneg ht fun _ _ ↦ abs_nonneg _
      have hw1 : (|W₁ 0| + K₁ * ∫ τ in (0 : ℝ)..t, |F τ|) / l₂ ≤
          2 * B / l₂ + (K₁ / l₂) * ∫ τ in (0 : ℝ)..t, |F τ| := by
        rw [add_div, mul_div_right_comm]
        exact add_le_add_left (div_le_div_of_nonneg_right hW0 hl₂_pos.le) _
      nlinarith only [hint_W₁_raw, hw1, hK_half, h2B_l₂, hF_nn]
    have hint_G := (integral_mono_Ici hG_c.abs (by fun_prop) le_rfl ht fun s hs ↦ by
      linarith only [hFG_mu s hs.1,
        abs_nonneg (F s)]).trans (integral_exp_neg0_le hMGexp.le hμ_pos ht)
    have hint_lG : l₁ * ∫ τ in (0 : ℝ)..t, |G τ| ≤ 2 * M_G_exp / δp :=
      (mul_le_mul_of_nonneg_left hint_G hl₁_pos.le).trans_eq (by
        dsimp only [μ, l₁]; field_simp [hl₁_pos.ne', hδp.ne'])
    have hF_split : ∫ s in (0 : ℝ)..t, |F s| ≤
        (∫ s in (0 : ℝ)..t, |W₁ s|) + l₁ * ∫ s in (0 : ℝ)..t, |G s| := by
      have hG_abs_c : ContinuousOn (fun x ↦ l₁ * |G x|) (Ici 0) := continuousOn_const.mul hG_c.abs
      rw [← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_add (intervalIntegrable_of_continuousOn_Ici hW₁_c.abs le_rfl ht)
          (intervalIntegrable_of_continuousOn_Ici hG_abs_c le_rfl ht)]
      exact integral_mono_Ici hF_c.abs (hW₁_c.abs.add hG_abs_c) le_rfl ht
        fun s _ ↦ abs_sub_mul_le_add hl₁_pos
    change (∫ τ in (0 : ℝ)..t, |F τ|) ≤ (∫ τ in (0 : ℝ)..t, |W₁ τ|) + l₁ * ∫ τ in (0 :
      ℝ)..t, |G τ| at hF_split
    dsimp [C_int]; linarith only [hF_split, hint_W₁, hint_lG,
      show 4 * M_G_exp / δp = 2 * (2 * M_G_exp / δp) by ring, hB, hMGexp, hδp]
  refine ⟨(htrap_all t ht).2.2.1, (htrap_all t ht).2.2.2, (hFG_bnd t ht).1, (hFG_bnd t ht).2.1,
    by linarith only [hFG_mu t ht, abs_nonneg (F t)], hint_F_le, ?_⟩
  refine eigComb_pair_decay hν3 hB (by dsimp [K_g]; have := hl₂_pos; positivity)
    (div_pos hMGexp hμ_pos).le hF0 hG0
    (R₁ := fun s ↦ -F s ^ 2 - (d : ℝ) * l₁ * F s * G s)
    (R₂ := fun s ↦ -F s ^ 2 - (d : ℝ) * l₂ * F s * G s)
    (fun s hs ↦ (hasDerivWithinAt_eigComb1 hν2 hFG hs).congr_deriv (by dsimp only [l₁, l₂]; ring))
    (fun s hs ↦ (hasDerivWithinAt_eigComb2 hν2 hFG hs).congr_deriv (by dsimp only [l₁, l₂]; ring))
    (hF_c.abs.add hG_c.abs) (fun s _ ↦ add_nonneg (abs_nonneg _) (abs_nonneg _)) hint_FG
    (fun s _ ↦ ?_) ht
  obtain ⟨hFs, hGs⟩ := abs_le_of_eigComb (X := F s) (Y := G s) hν3
  have hbnd : ∀ l : ℝ, 0 < l → l ≤ l₂ → |-F s ^ 2 - (d : ℝ) * l * F s * G s| ≤
      K_g * (|F s| + |G s|) * (|F s + l₁ * G s| + |F s + l₂ * G s|) := fun l hl hl_le ↦ by
    have htri := abs_sub (-F s ^ 2) ((d : ℝ) * l * F s * G s)
    rw [abs_neg, abs_pow, abs_mul, abs_mul, abs_mul, abs_of_nonneg hd_nn, abs_of_pos hl] at htri
    have h1 := mul_le_mul (le_add_of_nonneg_right (abs_nonneg (G s)) : |F s| ≤ |F s| + |G s|)
      hFs (abs_nonneg _) (by positivity)
    have h2 := mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hl_le hd_nn)
      (le_add_of_nonneg_right (abs_nonneg (G s)) : |F s| ≤ |F s| + |G s|)
      (abs_nonneg _) (by positivity)) hGs (abs_nonneg _) (by positivity)
    rw [sq] at htri; dsimp only [K_g, l₁, l₂] at h1 h2 ⊢
    set E := |F s + overdampedLambda1 ν * G s| + |F s + overdampedLambda2 ν * G s|
    have hE : 0 ≤ E := by positivity
    have h2' : (d : ℝ) * l * |F s| * |G s| ≤ (d :
      ℝ) * overdampedLambda2 ν * (|F s| + |G s|) * (2 * E) := h2
    have h0 : 0 ≤ (1 + (d : ℝ) * overdampedLambda2 ν) * (|F s| + |G s|) * E := by positivity
    have htri' : |-F s ^ 2 - (d : ℝ) * l * F s * G s| ≤ |F s| * |F s| + (d :
      ℝ) * l * |F s| * |G s| := by
      simpa only [sq] using htri
    linarith only [htri', h1, h2', h0, show 4 * (1 + (d :
      ℝ) * overdampedLambda2 ν) * (|F s| + |G s|) * E =
      (|F s| + |G s|) * (2 * E) + (d : ℝ) * overdampedLambda2 ν * (|F s| + |G s|) * (2 * E) +
      2 * ((1 + (d : ℝ) * overdampedLambda2 ν) * (|F s| + |G s|) * E) by ring]
  exact ⟨hbnd l₁ hl₁_pos (overdampedLambda1_lt_lambda2 hν2).le, hbnd l₂ hl₂_pos le_rfl⟩

end OverdampedFG


end Papers.arxiv_2301_00782

end
