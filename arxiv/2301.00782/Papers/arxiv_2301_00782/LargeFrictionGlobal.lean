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
public import Papers.arxiv_2301_00782.EulerianPDE
public import Papers.arxiv_2301_00782.LargeFrictionODE
public import Papers.arxiv_2301_00782.SmallDataGlobal

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_2301_00782.CharacteristicFlow

/-!
# Large-Friction Global Smoothness and Exponential Decay (Theorem 3)

Formalization of Section 5 (`lines 710–815`), Theorem 3 (`\label{T22}`, `lines 258–265`), and its
Euler–Poisson reformulation (`\eqref{EP}`, `lines 269–273`) of Olga S. Rozanova and Maria I.
Delova, *On Radially Symmetric Oscillations of a Collisional Cold Plasma* (`arXiv:2301.00782`).

## Main declarations

* **Hill twice-integrated-by-parts identity & variation of constants (`\eqref{Psi}`, `\eqref{Hbar}`,
  `\eqref{w}`, `lines 743–787`)**: `hillResidualR`, `hillFreeSol`, `hillFreeDeriv`,
  `integral_hill_exp_eq_ibp`, `hill_variation_of_constants`, `overdamped_hill_growth_bound`.
* **Radon block bounds & Theorem 3 (`\label{T22}`, `\eqref{T2ass}`, `\eqref{EP}`)**:
  `blockLinear_upper_exact_formula`, `overdamped_blockLinear_bounds`,
  `theorem3_largeFriction_global`, `theorem3_largeFriction_eulerPoisson`.

## Source correspondence

- `Radial_EP_friction_corr3.tex`, Section 1 (`\label{T22}`,
  `\eqref{T2ass}`, `line 174`) and Section 5 (`\eqref{GFexp2}`, `\eqref{T2cond}`, `\eqref{Psi}`,
  `\eqref{Hbar}`, `\eqref{w}`, `\eqref{RH}`).

## Formalization Notes

- In Section 5 (`line 751`), `R(t)` is written with `+(d - 2) ν F` whereas `\eqref{J}` (`line 524`)
  has `+(d - 2) ν F` inside `J`, so `1 - ν^2 / 4 - J = R_tilde(t)` has `-(d - 2) ν F`;
  `hillResidualR` records `1 - ν^2 / 4 - hillPotentialJ d ν F G t`. Furthermore, `\eqref{T2cond}`
  (`lines 739, 771`) takes `ν → ∞` at fixed `t > 0`, where
  `1 - exp(-λ₁ t) = t / ν + O(1 / ν^2) → 0`; as `t → ∞`, `1 - exp(-λ₁ t) → 1`, so
  `∫₀ᵗ H(τ) exp(-(ν/2) τ) S(τ) dτ → -v₀ / (1 - d G₀)` rather than `0` when `v₀ ≠ 0`. Under the
  standing physical initial-density condition `n|_{t=0} = 1 - div E₀ > 0` (`line 174`),
  `Q(t) = (1 - λ₀) / (1 - d G₀) + p₂(t) / (1 - d G(t))` remains uniformly strictly positive for
  all `t ≥ 0` and large `ν`, so Theorem 3 holds in full.
-/

@[expose] public section

open Filter Set MeasureTheory
open scoped Matrix Topology InnerProductSpace

namespace Papers.arxiv_2301_00782

/-! ### Private Calculus, ODE, and Gronwall Helpers -/

section PrivateHelpers

private lemma h0Val_eq (u₀ : ℝ) : h0Val u₀ = u₀ := rfl
private lemma h1Val_eq (d : ℕ) (ν F₀ u₀ v₀ : ℝ) :
    h1Val d ν F₀ u₀ v₀ = (((d : ℝ) - 2) / 2 * F₀ - ν / 2) * u₀ - v₀ := rfl
private lemma abs_sub3 (a b c : ℝ) : |a - b - c| ≤ |a| + |b| + |c| := by
  linarith [abs_sub (a - b) c, abs_sub a b]
private lemma abs_sub_nat_le (d : ℕ) (c : ℝ) : |(d : ℝ) - c| ≤ (d : ℝ) + |c| := by
  simpa [abs_of_nonneg (Nat.cast_nonneg d : (0 : ℝ) ≤ (d : ℝ))] using abs_sub (d : ℝ) c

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
    ∫ τ in a..b, f' τ = f b - f a :=
  have hsub : Icc a b ⊆ J := hJ.out ha hb
  intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
    (fun s hs ↦ ((hf s (hsub hs)).mono hsub).continuousWithinAt)
    (fun s hs ↦ (hf s (hsub (Ioo_subset_Icc_self hs))).hasDerivAt
      (mem_nhds_iff.mpr ⟨Ioo a b, Ioo_subset_Icc_self.trans hsub, isOpen_Ioo, hs⟩))
    ((hf'.mono hsub).intervalIntegrable_of_Icc hab)

private lemma intervalIntegrable_of_continuousOn_Ici {f : ℝ → ℝ} (hf : ContinuousOn f (Ici 0))
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : IntervalIntegrable f volume a b :=
  (hf.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr ha))).intervalIntegrable_of_Icc hab

private lemma integral_mono_Ici {f g : ℝ → ℝ} (hf : ContinuousOn f (Ici 0))
    (hg : ContinuousOn g (Ici 0)) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hle : ∀ τ ∈ Icc a b, f τ ≤ g τ) : ∫ τ in a..b, f τ ≤ ∫ τ in a..b, g τ :=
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
  rw [← show gext s = g s by
    simp [gext, Set.projIcc_of_mem hs1 (⟨hs0, by linarith⟩ : s ∈ Icc 0 (s + 1))]]
  exact (hd.congr heq (heq ⟨hs0, by linarith⟩)).mono_of_mem_nhdsWithin
    (mem_nhdsWithin.mpr ⟨Iio (s + 1), isOpen_Iio, lt_add_one s, fun z hz ↦ ⟨hz.2, le_of_lt hz.1⟩⟩)

private theorem continuousOn_exp_conv {α : ℝ} {g : ℝ → ℝ} (hg : ContinuousOn g (Ici 0)) :
    ContinuousOn (fun r ↦ ∫ τ in (0 : ℝ)..r, Real.exp (-α * (r - τ)) * g τ) (Ici 0) := by
  rw [show (fun r ↦ ∫ τ in (0 : ℝ)..r, Real.exp (-α * (r - τ)) * g τ) =
      fun r ↦ Real.exp (-α * r) * ∫ τ in (0 : ℝ)..r, Real.exp (α * τ) * g τ by
    ext r; rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun τ _ ↦ by
      rw [← mul_assoc, ← Real.exp_add]; congr 2; ring]
  exact (by fun_prop : Continuous fun r ↦ Real.exp (-α * r)).continuousOn.mul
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
    have := hA_anti hτ (hτ.trans hτs) hτs; simp only [Pi.sub_apply,
      id_eq] at this; linarith only [this]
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
    have h := hA_diff le_rfl ht; dsimp only [A] at h; simpa [intervalIntegral.integral_same] using h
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
    have hd1 := (((hasDerivWithinAt_id r (Ici 0)).const_mul (-α)).exp.congr_deriv (by simp; ring) :
      HasDerivWithinAt (fun x ↦ Real.exp (-α * x)) (-α * Real.exp (-α * r)) (Ici 0) r)
    have hd2 := hasDerivWithinAt_integral_Ici
      ((by fun_prop : Continuous fun τ ↦ Real.exp (α * τ)).continuousOn.mul hg_c) hr
    refine (hd1.mul hd2).congr_deriv ?_; dsimp only [Pi.mul_apply, id_eq]
    have hexp : Real.exp (-α * r) * Real.exp (α * r) = 1 := by
      rw [← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero]
    linear_combination g r * hexp
  have hftc := integral_eq_sub_of_hasDerivWithinAt_on ordConnected_Ici (le_rfl : (0 : ℝ) ∈ Ici 0)
    ht ht hF_d (hg_c.sub (continuousOn_const.mul (continuousOn_exp_conv hg_c)))
  rw [intervalIntegral.integral_sub (f := g) (g := fun r ↦ α * Fc r) (μ := volume)
      (intervalIntegrable_of_continuousOn_Ici hg_c le_rfl ht)
      (intervalIntegrable_of_continuousOn_Ici
        (continuousOn_const.mul (continuousOn_exp_conv (α := α) hg_c)) le_rfl ht),
    intervalIntegral.integral_const_mul] at hftc
  have hFc_t : 0 ≤ Fc t := intervalIntegral.integral_nonneg ht fun τ hτ ↦
    mul_nonneg (Real.exp_pos _).le (hg_nn τ hτ.1)
  have hFc_0 : Fc 0 = 0 := intervalIntegral.integral_same
  rw [one_div_mul_eq_div, le_div_iff₀ hα]; linarith only [hftc, hFc_t, hFc_0]

private lemma continuousOn_lt_zero_of_first_exit {a b : ℝ} {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b)) (hfa : f a < 0)
    (hstep : ∀ t ∈ Icc a b, a < t → (∀ s ∈ Icc a t, f s ≤ 0) → f t < 0) :
    ∀ t ∈ Icc a b, f t < 0 := by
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

private theorem integral_exp_int_sub_le {δ t : ℝ} {I g : ℝ → ℝ} (hδ : 0 < δ) (ht : 0 ≤ t)
    (hI : ∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt I (g s) (Ici 0) s)
    (hg_c : ContinuousOn g (Ici 0)) (hg_ge : ∀ s ∈ Ici (0 : ℝ), δ ≤ g s) (hI0 : I 0 = 0) :
    ∫ r in (0 : ℝ)..t, Real.exp (I r - I t) ≤ 1 / δ := by
  have hI_c : ContinuousOn I (Ici 0) := fun s hs ↦ (hI s hs).continuousWithinAt
  have hftc := integral_eq_sub_of_hasDerivWithinAt_on ordConnected_Ici (le_rfl : (0 : ℝ) ∈ Ici 0)
    ht ht (f := fun s ↦ (1 / δ) * Real.exp (I s - I t))
    (f' := fun s ↦ (1 / δ) * (Real.exp (I s - I t) * g s))
    (fun s hs ↦ (((hI s hs).sub_const (I t)).exp.const_mul (1 / δ)).congr_deriv (by dsimp only))
    (continuousOn_const.mul
      ((Real.continuous_exp.comp_continuousOn (hI_c.sub continuousOn_const)).mul hg_c))
  have hmono := integral_mono_Ici
    (Real.continuous_exp.comp_continuousOn (hI_c.sub continuousOn_const))
    (continuousOn_const.mul
      ((Real.continuous_exp.comp_continuousOn (hI_c.sub continuousOn_const)).mul hg_c))
    le_rfl ht fun r hr ↦ by
      dsimp only [Function.comp_apply, Pi.mul_apply, Pi.sub_apply]
      have h1 : 1 ≤ (1 / δ) * g r := by
        rw [one_div, inv_mul_eq_div, one_le_div hδ]; exact hg_ge r hr.1
      linarith only [mul_le_mul_of_nonneg_left h1 (Real.exp_pos (I r - I t)).le,
        show (1 / δ) * g r * Real.exp (I r - I t) = (1 / δ) * (Real.exp (I r - I t) * g r) by ring]
  dsimp only [Function.comp_apply, Pi.mul_apply, Pi.sub_apply] at hmono
  rw [hftc, hI0, sub_self, Real.exp_zero, mul_one] at hmono
  linarith [hmono, show 0 ≤ (1 / δ) * Real.exp (0 - I t) by positivity]

private lemma integral_exp_neg0_le {A α t : ℝ} (hA : 0 ≤ A) (hα : 0 < α) :
    ∫ τ in (0 : ℝ)..t, A * Real.exp (-α * τ) ≤ A / α := by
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
    (hB_nn : ∀ s ∈ Ici (0 : ℝ), 0 ≤ B_b s) (heq : ∀ s ∈ Ici (0 : ℝ), w' s = -a s * w s + b s)
    {t : ℝ} (ht : 0 ≤ t) (hb_le : ∀ s ∈ Icc (0 : ℝ) t, |b s| ≤ B_b s) :
    (∫ s in (0 : ℝ)..t, |w s|) ≤ (|w 0| + ∫ s in (0 : ℝ)..t, B_b s) / α := by
  have hw_c : ContinuousOn w (Ici 0) := fun s hs ↦ (hw s hs).continuousWithinAt
  have hexp_r : ∀ s : ℝ, ContinuousOn (fun τ ↦ Real.exp (-α * (s - τ))) (Ici 0) := fun s ↦
    Real.continuous_exp.comp_continuousOn
      (continuousOn_const.mul (continuousOn_const.sub continuousOn_id))
  have hconv_c := continuousOn_exp_conv (α := α) hB_c
  have hexp_c : ContinuousOn (fun s ↦ |w 0| * Real.exp (-α * s)) (Ici 0) :=
    continuousOn_const.mul
      (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul continuousOn_id))
  have hm := (integral_mono_Ici hw_c.abs (hexp_c.add hconv_c) le_rfl ht fun s hs ↦
      (linear_damped_abs_bound hα hw ha_c ha_ge hb_c heq hs.1).trans
        (add_le_add_right (integral_mono_Ici ((hexp_r s).mul hb_c.abs) ((hexp_r s).mul hB_c)
          le_rfl hs.1 fun τ hτ ↦
            mul_le_mul_of_nonneg_left (hb_le τ ⟨hτ.1,
              hτ.2.trans hs.2⟩) (Real.exp_pos _).le) _)).trans_eq
    (intervalIntegral.integral_add (intervalIntegrable_of_continuousOn_Ici hexp_c le_rfl ht)
      (intervalIntegrable_of_continuousOn_Ici hconv_c le_rfl ht))
  have hi1 := integral_exp_neg0_le (abs_nonneg (w 0)) hα (t := t)
  have hi2 := int_exp_conv_le hα hB_nn hB_c ht; rw [one_div_mul_eq_div] at hi2
  linarith only [hm, hi1, hi2,
    show |w 0| / α + (∫ τ in (0 : ℝ)..t, B_b τ) / α = (|w 0| + ∫ s in (0 : ℝ)..t, B_b s) / α by
      ring]

end PrivateHelpers

/-! ### 2. Hill Twice-Integrated-by-Parts Identity & Variation of Constants (`\eqref{Psi}`,
`\eqref{Hbar}`, `\eqref{w}`, `lines 743–787`) -/

section HillAsymptotics

/-- Residual Hill potential `\tilde{R}(t) = 1 - \nu^2 / 4 - J(t)` (`\eqref{R}`, `line 751`, with
signs matching `\eqref{J}` at `line 524`). -/
noncomputable def hillResidualR (d : ℕ) (ν : ℝ) (F G : ℝ → ℝ) (t : ℝ) : ℝ :=
  1 - ν ^ 2 / 4 - hillPotentialJ d ν F G t

theorem hillResidualR_def (d : ℕ) (ν : ℝ) (F G : ℝ → ℝ) (t : ℝ) :
    hillResidualR d ν F G t = 1 - ν ^ 2 / 4 - hillPotentialJ d ν F G t := rfl

theorem hillResidualR_eq (d : ℕ) (ν : ℝ) (F G : ℝ → ℝ) (t : ℝ) :
    hillResidualR d ν F G t =
      (((d : ℝ) - 2) * ((d : ℝ) - 4) / 4) * F t ^ 2 -
        ((d : ℝ) - 2) * ν * F t + (((d : ℝ) + 2) / 2) * G t := by
  simp only [hillResidualR_def, hillPotentialJ_def]; ring

private lemma continuousOn_hillResidualR {d : ℕ} {ν : ℝ} {F G : ℝ → ℝ}
    (hFG : IsCharacteristicFG d ν F G (Ici 0)) : ContinuousOn (hillResidualR d ν F G) (Ici 0) := by
  have hF_c : ContinuousOn F (Ici 0) := fun τ hτ ↦ (hFG τ hτ).1.continuousWithinAt
  have hG_c : ContinuousOn G (Ici 0) := fun τ hτ ↦ (hFG τ hτ).2.continuousWithinAt
  rw [show hillResidualR d ν F G = fun τ ↦ (((d : ℝ) - 2) * ((d : ℝ) - 4) / 4) * F τ ^ 2 -
    ((d : ℝ) - 2) * ν * F τ + (((d : ℝ) + 2) / 2) * G τ from funext (hillResidualR_eq d ν F G)]
  fun_prop

private lemma hillSol_eq_of_eq_zero {d : ℕ} {ν : ℝ} {F G H₁ Z₁ H₂ Z₂ : ℝ → ℝ}
    (hFG : IsCharacteristicFG d ν F G (Ici 0))
    (hHZ₁ : IsHillSol d ν F G H₁ Z₁ (Ici 0)) (hHZ₂ : IsHillSol d ν F G H₂ Z₂ (Ici 0))
    (hH0 : H₁ 0 = H₂ 0) (hZ0 : Z₁ 0 = Z₂ 0) {t : ℝ} (ht : 0 ≤ t) : H₁ t = H₂ t := by
  have hF_c : ContinuousOn F (Ici 0) := fun s hs ↦ (hFG s hs).1.continuousWithinAt
  have hG_c : ContinuousOn G (Ici 0) := fun s hs ↦ (hFG s hs).2.continuousWithinAt
  have hJ_c : ContinuousOn (fun s ↦ 1 - hillPotentialJ d ν F G s) (Ici 0) := by
    rw [show (fun s ↦ 1 - hillPotentialJ d ν F G s) = fun s ↦ 1 - (1 - ν ^ 2 / 4 -
      (((d : ℝ) - 2) * ((d : ℝ) - 4) / 4) * F s ^ 2 + ((d : ℝ) - 2) * ν * F s -
      (((d : ℝ) + 2) / 2) * G s) from funext fun s ↦ by simp only [hillPotentialJ_def]]
    fun_prop
  obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image
    (hJ_c.norm.mono (Icc_subset_Ici_self : Icc 0 t ⊆ Ici 0))
  set M' := max M 0; let E : ℝ → ℝ := fun s ↦ (H₁ s - H₂ s) ^ 2 + (Z₁ s - Z₂ s) ^ 2
  have hanti := antitoneOn_exp_shift ordConnected_Icc 0 0 (E := E)
    (E' := fun s ↦ 2 * (H₁ s - H₂ s) * (Z₁ s - Z₂ s) +
      2 * (Z₁ s - Z₂ s) * (-hillPotentialJ d ν F G s * H₁ s - -hillPotentialJ d ν F G s * H₂ s))
    (I := fun s ↦ M' * s) (g := fun _ ↦ M')
    (fun s hs ↦ ((((((hHZ₁ s (Icc_subset_Ici_self hs)).1.sub
      (hHZ₂ s (Icc_subset_Ici_self hs)).1).pow 2).add
      (((hHZ₁ s (Icc_subset_Ici_self hs)).2.sub
        (hHZ₂ s (Icc_subset_Ici_self hs)).2).pow 2)).mono Icc_subset_Ici_self).congr_deriv
      (by dsimp only [Pi.sub_apply]; simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one])))
    (fun s _ ↦ ((hasDerivWithinAt_id s (Icc 0 t)).const_mul M').congr_deriv (by ring))
    (fun s hs ↦ by
      have hJs : |1 - hillPotentialJ d ν F G s| ≤ M' := (hM ⟨s, hs, rfl⟩).trans (le_max_left _ _)
      have h2 : 2 * |H₁ s - H₂ s| * |Z₁ s - Z₂ s| ≤ E s := by
        dsimp [E]; nlinarith only [sq_nonneg (|H₁ s - H₂ s| - |Z₁ s - Z₂ s|),
          sq_abs (H₁ s - H₂ s), sq_abs (Z₁ s - Z₂ s)]
      have hprod_abs : |2 * (1 - hillPotentialJ d ν F G s) *
          ((H₁ s - H₂ s) * (Z₁ s - Z₂ s))| ≤ M' * E s := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos two_pos, mul_assoc (2 : ℝ),
          mul_left_comm (2 : ℝ), ← mul_assoc (2 : ℝ)]
        exact mul_le_mul hJs h2 (by positivity) (by positivity)
      rw [neg_zero, zero_add]; dsimp [E]; linarith only [(le_abs_self _).trans hprod_abs,
        show 2 * (H₁ s - H₂ s) * (Z₁ s - Z₂ s) +
          2 * (Z₁ s - Z₂ s) * (-hillPotentialJ d ν F G s * H₁ s - -hillPotentialJ d ν F G s
            * H₂ s) =
          2 * (1 - hillPotentialJ d ν F G s) * ((H₁ s - H₂ s) * (Z₁ s - Z₂ s)) by ring])
  have h0 := hanti ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
  simp only [E, hH0, hZ0, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    add_zero, zero_mul] at h0
  have hE0 : E t ≤ 0 := nonpos_of_mul_nonpos_left h0 (Real.exp_pos _); dsimp only [E] at hE0
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp
    (by nlinarith only [hE0, sq_nonneg (H₁ t - H₂ t), sq_nonneg (Z₁ t - Z₂ t)]))

/-- Unperturbed Hill solution `\bar{H}(t) = H_0 \cosh(h_2 t / 2) + (2 Z_0 / h_2) \sinh(h_2 t / 2)`
for `R = 0` (`\eqref{Hbar}`, `line 762`). -/
noncomputable def hillFreeSol (ν H₀ Z₀ t : ℝ) : ℝ :=
  H₀ * Real.cosh (overdampedDisc ν / 2 * t) +
    (2 * Z₀ / overdampedDisc ν) * Real.sinh (overdampedDisc ν / 2 * t)

/-- Derivative `\dot{\bar{H}}(t)` of the unperturbed Hill solution (`line 808`). -/
noncomputable def hillFreeDeriv (ν H₀ Z₀ t : ℝ) : ℝ :=
  H₀ * (overdampedDisc ν / 2) * Real.sinh (overdampedDisc ν / 2 * t) +
    Z₀ * Real.cosh (overdampedDisc ν / 2 * t)

theorem hasDerivAt_hillFreeSol {ν : ℝ} (hν : 2 < ν) (H₀ Z₀ t : ℝ) :
    HasDerivAt (hillFreeSol ν H₀ Z₀) (hillFreeDeriv ν H₀ Z₀ t) t := by
  set ω := overdampedDisc ν / 2
  refine (((Real.hasDerivAt_cosh (ω * t)).comp t ((hasDerivAt_id t).const_mul ω)).const_mul H₀
    |>.add (((Real.hasDerivAt_sinh (ω * t)).comp t ((hasDerivAt_id t).const_mul ω)).const_mul
      (2 * Z₀ / overdampedDisc ν))).congr_deriv ?_
  dsimp only [hillFreeDeriv, ω, id_eq]; field_simp [(overdampedDisc_pos hν).ne']

/-- **Twice-integrated-by-parts Hill identity (`line 743`, `\eqref{Psi}`)**: along any solution `(H,
Z)` of `IsHillSol d ν F G H Z (Ici 0)`, integrating by parts twice against `exp(-(ν/2) τ)` gives
`∫₀ᵗ H(τ) exp(-(ν/2) τ) dτ = Ψ(H(t), ν) + ∫₀ᵗ H(τ) exp(-(ν/2) τ) R_tilde(τ) dτ`. -/
theorem integral_hill_exp_eq_ibp {d : ℕ} {ν : ℝ} {F G H Z : ℝ → ℝ}
    (hFG : IsCharacteristicFG d ν F G (Ici 0)) (hHZ : IsHillSol d ν F G H Z (Ici 0))
    {t : ℝ} (ht : 0 ≤ t) :
    ∫ τ in (0 : ℝ)..t, H τ * Real.exp (-(ν / 2) * τ) =
      ((ν / 2) * (H 0 - H t * Real.exp (-(ν / 2) * t)) +
        (Z 0 - Z t * Real.exp (-(ν / 2) * t))) +
      ∫ τ in (0 : ℝ)..t, H τ * Real.exp (-(ν / 2) * τ) * hillResidualR d ν F G τ := by
  have hH_c : ContinuousOn H (Ici 0) := fun τ hτ ↦ (hHZ τ hτ).1.continuousWithinAt
  have hR_c := continuousOn_hillResidualR hFG
  have hHexp_c : ContinuousOn (fun τ ↦ H τ * Real.exp (-(ν / 2) * τ)) (Ici 0) :=
    hH_c.mul (by fun_prop)
  have hftc := integral_eq_sub_of_hasDerivWithinAt_on ordConnected_Ici (le_rfl : (0 : ℝ) ∈ Ici 0)
    ht ht (f := fun τ ↦ -((ν / 2) * H τ + Z τ) * Real.exp (-(ν / 2) * τ))
    (f' := fun τ ↦
      H τ * Real.exp (-(ν / 2) * τ) - H τ * Real.exp (-(ν / 2) * τ) * hillResidualR d ν F G τ)
    (fun τ hτ ↦ (((((hHZ τ hτ).1.const_mul (ν / 2)).add (hHZ τ hτ).2).neg).mul
      (((hasDerivWithinAt_id τ (Ici 0)).const_mul (-(ν / 2))).exp)).congr_deriv
      (by simp only [Pi.neg_apply, Pi.add_apply, id_eq, hillResidualR, hillPotentialJ_def]; ring))
    (hHexp_c.sub (hHexp_c.mul hR_c))
  have hsub
    := intervalIntegral.integral_sub (intervalIntegrable_of_continuousOn_Ici hHexp_c le_rfl ht)
    (intervalIntegrable_of_continuousOn_Ici (hHexp_c.mul hR_c) le_rfl ht)
  dsimp only [Pi.sub_apply, Pi.mul_apply] at hsub; rw [hsub] at hftc
  simp only [mul_zero, Real.exp_zero, mul_one] at hftc
  linarith only [hftc, show -((ν / 2) * H t + Z t) * Real.exp (-(ν / 2) * t) - -((ν / 2) * H 0 +
    Z 0) =
    (ν / 2) * (H 0 - H t * Real.exp (-(ν / 2) * t)) + (Z 0 - Z t * Real.exp (-(ν / 2) * t)) by ring]

/-- **Hill variation-of-constants formula (`\eqref{w}`, `lines 780–787`)**: for `2 < ν` and any
solution `(H, Z)` of `IsHillSol d ν F G H Z (Ici 0)`, `H(t) = \bar{H}(t) + (2 / h_2) ∫₀ᵗ \sinh((h_2
/ 2)(t - τ)) \tilde{R}(τ) H(τ) dτ`. -/
theorem hill_variation_of_constants {d : ℕ} {ν : ℝ} (hν : 2 < ν) {F G H Z : ℝ → ℝ}
    (hFG : IsCharacteristicFG d ν F G (Ici 0)) (hHZ : IsHillSol d ν F G H Z (Ici 0))
    {t : ℝ} (ht : 0 ≤ t) :
    H t = hillFreeSol ν (H 0) (Z 0) t +
      (2 / overdampedDisc ν) * ∫ τ in (0 : ℝ)..t,
        Real.sinh (overdampedDisc ν / 2 * (t - τ)) * hillResidualR d ν F G τ * H τ := by
  set ω := overdampedDisc ν / 2
  have hω_sq : ω ^ 2 = ν ^ 2 / 4 - 1 := by dsimp [ω]; rw [div_pow, overdampedDisc_sq hν]; ring
  have hH_c : ContinuousOn H (Ici 0) := fun τ hτ ↦ (hHZ τ hτ).1.continuousWithinAt
  have hftc := integral_eq_sub_of_hasDerivWithinAt_on ordConnected_Ici (le_rfl : (0 : ℝ) ∈ Ici 0)
    ht ht (f := fun τ ↦ H τ * ω * Real.cosh (ω * (t - τ)) + Z τ * Real.sinh (ω * (t - τ)))
    (f' := fun τ ↦ Real.sinh (ω * (t - τ)) * hillResidualR d ν F G τ * H τ)
    (fun τ hτ ↦ by
      have harg : HasDerivWithinAt (fun x ↦ ω * (t - x)) (-ω) (Ici 0) τ :=
        (((hasDerivWithinAt_const τ (Ici 0) t).sub
          (hasDerivWithinAt_id τ (Ici 0))).const_mul ω).congr_deriv (by ring)
      refine ((((hHZ τ hτ).1.mul_const ω).mul
        ((Real.hasDerivAt_cosh _).comp_hasDerivWithinAt τ harg)).add
        ((hHZ τ hτ).2.mul
          ((Real.hasDerivAt_sinh _).comp_hasDerivWithinAt τ harg))).congr_deriv ?_
      dsimp only [Function.comp_apply, ω]; rw [hillResidualR_def]
      linear_combination -H τ * Real.sinh (overdampedDisc ν / 2 * (t - τ)) *
        ((1 / 4 : ℝ) * overdampedDisc_sq hν))
    (((by fun_prop : Continuous fun τ ↦ Real.sinh (ω * (t - τ))).continuousOn.mul
      (continuousOn_hillResidualR hFG)).mul hH_c)
  simp only [sub_self, sub_zero, mul_zero, Real.cosh_zero, Real.sinh_zero, mul_one,
    add_zero] at hftc
  have hmul := congrArg (fun x ↦ (2 / overdampedDisc ν) * x) hftc; dsimp only [ω] at hmul
  have hmul_id : (2 / overdampedDisc ν) * (H t * (overdampedDisc ν / 2) -
      (H 0 * (overdampedDisc ν / 2) * Real.cosh (overdampedDisc ν / 2 * t) +
        Z 0 * Real.sinh (overdampedDisc ν / 2 * t))) =
      H t - hillFreeSol ν (H 0) (Z 0) t := by
    dsimp only [hillFreeSol]; field_simp [(overdampedDisc_pos hν).ne']
  linarith only [hmul, hmul_id]

/-- Uniform exponential envelope `|H(t)| ≤ C_H exp((h_2 / 2) t)` for Hill solutions along overdamped
`(F, G)` trajectories (`\eqref{w}`, `lines 733, 787`). -/
theorem overdamped_hill_growth_bound {d : ℕ} (hd : 1 ≤ d) {B GBar : ℝ}
    (hB : 0 ≤ B) (hGBar : GBar < 1 / (d : ℝ)) :
    ∃ ν₂ C_H : ℝ, 3 ≤ ν₂ ∧ 0 < C_H ∧
      ∀ {ν : ℝ}, ν₂ ≤ ν → ∀ {F G H Z : ℝ → ℝ} {u₀ v₀ : ℝ},
        IsCharacteristicFG d ν F G (Ici 0) → IsHillSol d ν F G H Z (Ici 0) →
        |F 0| ≤ B → |G 0| ≤ B → G 0 ≤ GBar → |u₀| ≤ B → |v₀| ≤ B →
        H 0 = h0Val u₀ → Z 0 = h1Val d ν (F 0) u₀ v₀ →
        ∀ t ∈ Ici (0 : ℝ), |H t| ≤ C_H * Real.exp ((overdampedDisc ν / 2) * t) := by
  obtain ⟨ν₁, hν₁, GBarPlus, M_F, _, C_G, w_F, _, hGBarPlus_lt, hMF, _, hCG, hwF, hunif⟩ :=
    overdamped_characteristicFG_decay hd hB hGBar
  have hd_nn : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  let δ_G : ℝ := 1 - (d : ℝ) * GBarPlus
  have hδG : 0 < δ_G := sub_pos.mpr ((lt_div_iff₀' hd_pos).mp hGBarPlus_lt)
  let A_F : ℝ := ((d : ℝ) + 2) * ((d : ℝ) + 4) * M_F + 4 * ((d : ℝ) + 2)
  let K_R : ℝ := A_F * w_F + 4 * ((d : ℝ) + 2) * C_G / δ_G
  let C_0 : ℝ := ((d : ℝ) + 7) * (B ^ 2 + B) + 1
  let C_H : ℝ := C_0 * Real.exp K_R; let ν₂ : ℝ := max ν₁ 4
  refine ⟨ν₂, C_H, hν₁.trans (le_max_left _ _), by dsimp [C_H, C_0]; positivity,
    fun {ν} hν {F G H Z u₀ v₀} hFG hHZ hF0 hG0 hG0_bar hu₀ hv₀ hH0 hZ0 t ht ↦ ?_⟩
  obtain ⟨_, _, hFG_dec⟩ := hunif ((le_max_left _ _).trans hν)
  have hν4 : 4 ≤ ν := (le_max_right _ _).trans hν; have hν2 : 2 < ν := by linarith only [hν4]
  set h₂ := overdampedDisc ν; set ω := h₂ / 2
  have hh₂_pos : 0 < h₂ := overdampedDisc_pos hν2; have hω_pos : 0 < ω := half_pos hh₂_pos
  have hh₂_gt2 : 2 < h₂ := by
    have h1 : 2 ^ 2 < h₂ ^ 2 := by rw [overdampedDisc_sq hν2]; nlinarith only [hν4]
    nlinarith only [h1, hh₂_pos]
  have hν_div_h₂ : ν / h₂ ≤ 2 := nu_div_overdampedDisc_le_two hν4
  have hsinh_le : ∀ x : ℝ, 0 ≤ x → |Real.sinh x| ≤ Real.exp x := fun x hx ↦ by
    rw [abs_of_nonneg (Real.sinh_nonneg_iff.mpr hx), Real.sinh_eq]
    linarith only [Real.exp_pos (-x), Real.exp_pos x]
  have hd2 : |(d : ℝ) - 2| ≤ (d : ℝ) + 2 := (abs_sub_nat_le d 2).trans_eq (by norm_num)
  have hfree_bnd : ∀ s ∈ Ici (0 : ℝ), |hillFreeSol ν (H 0) (Z 0) s| * Real.exp (-ω * s) ≤ C_0 := by
    intro s hs; have hωs : 0 ≤ ω * s := mul_nonneg hω_pos.le hs
    have hcosh : |Real.cosh (ω * s)| ≤ Real.exp (ω * s) := by
      rw [abs_of_pos (Real.cosh_pos _), Real.cosh_eq]
      linarith only [Real.exp_le_exp.mpr (by linarith only [hωs] : -(ω * s) ≤ ω * s)]
    have hZ0_div : |2 * Z 0 / h₂| ≤ ((d : ℝ) + 6) * (B ^ 2 + B) := by
      rw [hZ0, h1Val_eq, abs_div, abs_of_pos hh₂_pos, div_le_iff₀ hh₂_pos]
      have htri := abs_sub ((((d : ℝ) - 2) / 2 * F 0 - ν / 2) * u₀) v₀
      have htri2 := abs_sub (((d : ℝ) - 2) / 2 * F 0) (ν / 2)
      rw [abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2), abs_mul,
        abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2),
        abs_of_pos (by linarith only [hν4] : 0 < ν)] at htri2
      have h22 : (|(d : ℝ) - 2| / 2 * |F 0| + ν / 2) * |u₀| ≤
          (((d : ℝ) + 2) * B / 2 + ν / 2) * B :=
        mul_le_mul (by linarith only [mul_le_mul hd2 hF0 (abs_nonneg _) (by positivity)])
          hu₀ (abs_nonneg _) (by positivity)
      have hνB : ν * B ≤ 2 * h₂ * B := by
        have := (div_le_iff₀ hh₂_pos).mp hν_div_h₂; nlinarith only [this, hB]
      have htri_u : |(((d : ℝ) - 2) / 2 * F 0 - ν / 2) * u₀| ≤
          (|(d : ℝ) - 2| / 2 * |F 0| + ν / 2) * |u₀| := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_right htri2 (abs_nonneg u₀)
      rw [abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2)]
      have hB2 : ((d : ℝ) + 2) * B ^ 2 ≤ ((d : ℝ) + 2) * (B ^ 2 + B) * h₂ := by
        have h1 : B ^ 2 ≤ (B ^ 2 + B) * h₂ := by nlinarith only [hh₂_gt2, hB, sq_nonneg B]
        exact (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq (by ring)
      nlinarith only [htri, htri_u, h22, hv₀, hνB, hB2, hh₂_gt2, hh₂_pos, sq_nonneg B, hB]
    have h1 : |hillFreeSol ν (H 0) (Z 0) s| ≤ (|H 0| + |2 * Z 0 / h₂|) * Real.exp (ω * s) := by
      dsimp only [hillFreeSol]
      have htri := abs_add_le (H 0 * Real.cosh (ω * s)) ((2 * Z 0 / h₂) * Real.sinh (ω * s))
      rw [abs_mul, abs_mul] at htri
      nlinarith only [htri, hcosh, hsinh_le _ hωs, abs_nonneg (H 0), abs_nonneg (2 * Z 0 / h₂),
        Real.exp_pos (ω * s)]
    have hH0_b : |H 0| ≤ B := by rwa [hH0, h0Val_eq]
    have hmul := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-ω * s)).le
    rw [mul_assoc, ← Real.exp_add, show ω * s + -ω * s = 0 by ring, Real.exp_zero, mul_one] at hmul
    dsimp [C_0]; nlinarith only [hmul, hH0_b, hZ0_div, sq_nonneg B, hB]
  let u : ℝ → ℝ := fun s ↦ |H s| * Real.exp (-ω * s)
  let k : ℝ → ℝ := fun τ ↦ (2 / h₂) * |hillResidualR d ν F G τ|
  have hF_c : ContinuousOn F (Ici 0) := fun s hs ↦ (hFG s hs).1.continuousWithinAt
  have hH_c : ContinuousOn H (Ici 0) := fun s hs ↦ (hHZ s hs).1.continuousWithinAt
  have hR_c := continuousOn_hillResidualR hFG
  have hk_c : ContinuousOn k (Ici 0) := continuousOn_const.mul hR_c.abs
  have hexp_s_c : ContinuousOn (fun x ↦ Real.exp (-ω * x)) (Ici 0) :=
    Real.continuous_exp.comp_continuousOn (continuousOn_const.mul continuousOn_id)
  have hu_bound : ∀ s ∈ Ici (0 : ℝ), u s ≤ C_0 + ∫ τ in (0 : ℝ)..s, k τ * u τ := fun s hs ↦ by
    have hvoc := congrArg abs (hill_variation_of_constants hν2 hFG hHZ hs)
    have htri := abs_add_le (hillFreeSol ν (H 0) (Z 0) s)
      ((2 / h₂) * ∫ τ in (0 : ℝ)..s, Real.sinh (ω * (s - τ)) * hillResidualR d ν F G τ * H τ)
    rw [abs_mul, abs_of_pos (div_pos two_pos hh₂_pos)] at htri
    have hvoc' : |H s| ≤ |hillFreeSol ν (H 0) (Z 0) s| + (2 / h₂) *
        |∫ τ in (0 : ℝ)..s, Real.sinh (ω * (s - τ)) * hillResidualR d ν F G τ * H τ| := by
      dsimp only [h₂, ω] at htri; exact hvoc.trans_le htri
    have hint_bnd : (2 / h₂) *
        |∫ τ in (0 : ℝ)..s, Real.sinh (ω * (s - τ)) * hillResidualR d ν F G τ * H τ| *
        Real.exp (-ω * s) ≤ ∫ τ in (0 : ℝ)..s, k τ * u τ := by
      have h_abs := intervalIntegral.abs_integral_le_integral_abs
        (f := fun τ ↦ Real.sinh (ω * (s - τ)) * hillResidualR d ν F G τ * H τ)
        (a := 0) (b := s) (μ := volume) hs
      have hmul := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left h_abs (by positivity : 0 ≤ 2 / h₂))
        (Real.exp_pos (-ω * s)).le
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_mul_const] at hmul
      have hsh_c : ContinuousOn (fun τ ↦ Real.sinh (ω * (s - τ))) (Ici 0) :=
        Real.continuous_sinh.comp_continuousOn
          (continuousOn_const.mul (continuousOn_const.sub continuousOn_id))
      refine hmul.trans (integral_mono_Ici
        ((((hsh_c.mul hR_c).mul hH_c).norm.const_mul (2 / h₂)).mul_const _)
        (hk_c.mul (hH_c.norm.mul hexp_s_c)) le_rfl hs fun τ hτ ↦ ?_)
      have hsh := hsinh_le (ω * (s - τ)) (mul_nonneg hω_pos.le (sub_nonneg.mpr hτ.2))
      have hexp_comb : Real.exp (ω * (s - τ)) * Real.exp (-ω * s) = Real.exp (-ω * τ) := by
        rw [← Real.exp_add]; congr 1; ring
      dsimp only [Pi.mul_apply, Real.norm_eq_abs, k, u]; rw [abs_mul, abs_mul]
      calc (2 / h₂) * (|Real.sinh (ω * (s - τ))| * |hillResidualR d ν F G τ| * |H τ|) *
              Real.exp (-ω * s)
          = ((2 / h₂) * |hillResidualR d ν F G τ|) *
              (|Real.sinh (ω * (s - τ))| * Real.exp (-ω * s)) * |H τ| := by ring
        _ ≤ ((2 / h₂) * |hillResidualR d ν F G τ|) *
              (Real.exp (ω * (s - τ)) * Real.exp (-ω * s)) * |H τ| :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hsh (by positivity)) (by positivity)) (abs_nonneg _)
        _ = ((2 / h₂) * |hillResidualR d ν F G τ|) * (|H τ| * Real.exp (-ω * τ)) := by
            rw [hexp_comb]; ring
    dsimp only [u]; nlinarith only [mul_le_mul_of_nonneg_right hvoc' (Real.exp_pos (-ω * s)).le,
      hfree_bnd s hs, hint_bnd]
  have hu_gron := (hu_bound t ht).trans (by
    have hdec := exp_integral_decay (a := 0) (α := 0)
      (E := fun x ↦ C_0 + ∫ τ in (0 : ℝ)..x, k τ * u τ) (E' := fun x ↦ k x * u x) (g := k)
      (fun s hs ↦ ((hasDerivWithinAt_const s (Ici 0) C_0).add
        (hasDerivWithinAt_integral_Ici (hk_c.mul (hH_c.abs.mul hexp_s_c)) hs)).congr_deriv
          (by dsimp only [Pi.mul_apply, u]; ring))
      (fun s hs ↦ hasDerivWithinAt_integral_Ici hk_c hs) (by simp)
      (fun s hs ↦ by
        have := hu_bound s hs; have hk_nn : 0 ≤ k s := by dsimp [k]; positivity
        nlinarith only [this, hk_nn]) ht
    simpa only [intervalIntegral.integral_same, add_zero, neg_zero, zero_mul, zero_add] using hdec)
  let α_G : ℝ := overdampedLambda1 ν * δ_G / 2
  have hl₁_pos := overdampedLambda1_pos hν2; have hαG_pos : 0 < α_G := by dsimp [α_G]; positivity
  have hk_pw : ∀ τ ∈ Ici (0 : ℝ),
      k τ ≤ A_F * |F τ| + (((d : ℝ) + 2) / h₂ * C_G) * Real.exp (-α_G * τ) := fun τ hτ ↦ by
    obtain ⟨_, _, hFτ, _, hGτ_exp, _, _⟩ := hFG_dec hFG hF0 hG0 hG0_bar τ hτ
    dsimp only [k]; rw [hillResidualR_eq]
    have htri :=
      (abs_add_le (((d : ℝ) - 2) * ((d : ℝ) - 4) / 4 * F τ ^ 2 - ((d : ℝ) - 2) * ν * F τ)
        (((d : ℝ) + 2) / 2 * G τ)).trans
      (add_le_add
        (abs_sub (((d : ℝ) - 2) * ((d : ℝ) - 4) / 4 * F τ ^ 2) (((d : ℝ) - 2) * ν * F τ)) le_rfl)
    have hq1 : |((d : ℝ) - 2) * ((d : ℝ) - 4) / 4 * F τ ^ 2| ≤
        ((d : ℝ) + 2) * ((d : ℝ) + 4) * M_F * |F τ| := by
      rw [abs_mul, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_pow]
      have hm1 := (div_le_self (by positivity) (by norm_num : (1 : ℝ) ≤ 4)).trans
        (mul_le_mul hd2 ((abs_sub_nat_le d 4).trans_eq (by norm_num : (d : ℝ) + |(4 : ℝ)| = (d :
          ℝ) + 4))
          (abs_nonneg _) (by positivity))
      have hm2 : |F τ| ^ 2 ≤ M_F * |F τ| := by
        rw [sq]
        exact mul_le_mul_of_nonneg_right hFτ (abs_nonneg _)
      exact (mul_le_mul hm1 hm2 (sq_nonneg _) (by positivity)).trans_eq (by ring)
    have hν2' : (2 / h₂) * ν ≤ 4 := by
      have := (div_le_iff₀ hh₂_pos).mp hν_div_h₂
      rw [div_mul_eq_mul_div, div_le_iff₀ hh₂_pos]; linarith only [this]
    have hq2 : (2 / h₂) * |((d : ℝ) - 2) * ν * F τ| ≤ 4 * ((d : ℝ) + 2) * |F τ| := by
      rw [abs_mul, abs_mul, abs_of_pos (by linarith only [hν4] : 0 < ν)]
      exact (by ring : (2 / h₂) * (|(d : ℝ) - 2| * ν * |F τ|) = ((2 / h₂) * ν) * |(d :
        ℝ) - 2| * |F τ|).symm
        ▸ mul_le_mul_of_nonneg_right (mul_le_mul hν2' hd2 (abs_nonneg _)
          (by norm_num)) (abs_nonneg _)
    have hq1_le : (2 / h₂) * |((d : ℝ) - 2) * ((d : ℝ) - 4) / 4 * F τ ^ 2| ≤
        ((d : ℝ) + 2) * ((d : ℝ) + 4) * M_F * |F τ| :=
      (mul_le_mul_of_nonneg_left hq1 (by positivity)).trans
        ((mul_le_mul_of_nonneg_right (by rw [div_le_one hh₂_pos]; linarith only [hh₂_gt2] :
          2 / h₂ ≤ 1) (by positivity)).trans_eq (one_mul _))
    have hq3_le : (2 / h₂) * |((d : ℝ) + 2) / 2 * G τ| ≤
        (((d : ℝ) + 2) / h₂ * C_G) * Real.exp (-α_G * τ) := by
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < ((d : ℝ) + 2) / 2),
        show (2 / h₂) * (((d : ℝ) + 2) / 2 * |G τ|) = ((d : ℝ) + 2) / h₂ * |G τ| by ring, mul_assoc]
      exact mul_le_mul_of_nonneg_left hGτ_exp (by positivity)
    have htri' := mul_le_mul_of_nonneg_left htri (by positivity : 0 ≤ 2 / h₂)
    rw [mul_add, mul_add] at htri'
    dsimp only [A_F]; linarith only [htri', hq1_le, hq2, hq3_le]
  have hk_int : (∫ τ in (0 : ℝ)..t, k τ) ≤ K_R := by
    have hF_abs_c : ContinuousOn (fun τ ↦ A_F * |F τ|) (Ici 0) := continuousOn_const.mul hF_c.abs
    have hG_exp_c : ContinuousOn (fun τ ↦ (((d : ℝ) + 2) / h₂ * C_G) * Real.exp (-α_G * τ))
        (Ici 0) := continuousOn_const.mul
      (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul continuousOn_id))
    have hmono := integral_mono_Ici hk_c (hF_abs_c.add hG_exp_c) le_rfl ht fun τ hτ ↦ hk_pw τ hτ.1
    simp only [Pi.add_apply] at hmono
    rw [intervalIntegral.integral_add (intervalIntegrable_of_continuousOn_Ici hF_abs_c le_rfl ht)
      (intervalIntegrable_of_continuousOn_Ici hG_exp_c le_rfl ht)] at hmono
    have ht1 : (∫ τ in (0 : ℝ)..t, A_F * |F τ|) ≤ A_F * w_F := by
      rw [intervalIntegral.integral_const_mul]
      exact mul_le_mul_of_nonneg_left (hFG_dec hFG hF0 hG0 hG0_bar t ht).2.2.2.2.2.1
        (by dsimp [A_F]; positivity)
    have ht2 : (∫ τ in (0 : ℝ)..t, (((d : ℝ) + 2) / h₂ * C_G) * Real.exp (-α_G * τ)) ≤
        4 * ((d : ℝ) + 2) * C_G / δ_G := by
      refine (integral_exp_neg0_le (by positivity) hαG_pos).trans ?_
      have hl₁_inv : 1 / overdampedLambda1 ν = overdampedLambda2 ν :=
        (div_eq_iff hl₁_pos.ne').mpr ((overdampedLambda1_mul_lambda2 hν2).symm.trans (mul_comm _ _))
      have hl₂_le : overdampedLambda2 ν ≤ ν := by
        have := overdampedDisc_lt hν2; rw [overdampedLambda2_def]; linarith only [this]
      rw [show (((d : ℝ) + 2) / h₂ * C_G) / α_G =
        (2 * ((d : ℝ) + 2) * C_G / δ_G) * (1 / overdampedLambda1 ν) / h₂ by
        dsimp only [α_G]; field_simp [hl₁_pos.ne', hδG.ne', hh₂_pos.ne'], hl₁_inv, mul_div_assoc]
      have hbound := mul_le_mul_of_nonneg_left
        ((div_le_div_of_nonneg_right hl₂_le hh₂_pos.le).trans hν_div_h₂)
        (by positivity : 0 ≤ 2 * ((d : ℝ) + 2) * C_G / δ_G)
      linarith only [hbound,
        show 2 * ((d : ℝ) + 2) * C_G / δ_G * 2 = 4 * ((d : ℝ) + 2) * C_G / δ_G by ring]
    dsimp only [K_R]; linarith only [hmono, ht1, ht2]
  have hmul := mul_le_mul_of_nonneg_right
    (hu_gron.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hk_int)
      (by dsimp [C_0]; positivity))) (Real.exp_pos (ω * t)).le
  dsimp only [u] at hmul
  rwa [mul_assoc, ← Real.exp_add, show -ω * t + ω * t = 0 by ring, Real.exp_zero, mul_one] at hmul

end HillAsymptotics

/-! ### 3. Radon Block Bounds & Theorem 3 (`\label{T22}`, `\eqref{T2ass}`, `lines 258–265`) -/

section Theorem3

private lemma hasDerivWithinAt_blockLinear_entries {d : ℕ} {ν : ℝ} {F G : ℝ → ℝ}
    {Q : ℝ → Matrix (Fin 1) (Fin 1) ℝ} {P : ℝ → Matrix (Fin 2) (Fin 1) ℝ}
    (hQP : Matrix.IsBlockLinearSolOn (fun _ ↦ 0) (fun _ ↦ Matrix.radonCouplingRow)
      (fun _ ↦ 0) (plasmaRiccatiM22 d ν F G) Q P (Ici 0)) {s : ℝ} (hs : s ∈ Ici (0 : ℝ)) :
    HasDerivWithinAt (fun r ↦ Q r 0 0) (P s 0 0) (Ici 0) s ∧
    HasDerivWithinAt (fun r ↦ P r 0 0) (-(2 * F s + ν) * P s 0 0 - P s 1 0) (Ici 0) s ∧
    HasDerivWithinAt (fun r ↦ P r 1 0)
      ((1 - (d : ℝ) * G s) * P s 0 0 - (d : ℝ) * F s * P s 1 0) (Ici 0) s :=
  have he := Matrix.isBlockLinearSolOn_iff.mp hQP s hs
  ⟨((Matrix.hasDerivWithinAt_iff_entry.mp he.1) 0 0).congr_deriv (by simp [Matrix.mul_apply]),
   ((Matrix.hasDerivWithinAt_iff_entry.mp he.2) 0 0).congr_deriv
     (by simp [Matrix.mul_apply, Fin.sum_univ_two]; ring),
   ((Matrix.hasDerivWithinAt_iff_entry.mp he.2) 1 0).congr_deriv
     (by simp [Matrix.mul_apply, Fin.sum_univ_two]; ring)⟩

/-- Exact algebraic identity relating the upper scalar block `Q(t)_{0,0}` to the second Radon
component `P(t)_{1,0}` along `\eqref{LinQ4}`: `Q(t)_{0,0} = (1 - d G(0) - v₀) / (1 - d G(0)) +
P(t)_{1,0} / (1 - d G(t))`. -/
theorem blockLinear_upper_exact_formula {d : ℕ} (hd : 1 ≤ d) {ν : ℝ}
    {F G : ℝ → ℝ} (hFG : IsCharacteristicFG d ν F G (Ici 0)) (hG0 : G 0 < 1 / (d : ℝ))
    {Q : ℝ → Matrix (Fin 1) (Fin 1) ℝ} {P : ℝ → Matrix (Fin 2) (Fin 1) ℝ} {u₀ v₀ : ℝ}
    (hQP : Matrix.IsBlockLinearSolOn (fun _ ↦ 0) (fun _ ↦ Matrix.radonCouplingRow)
      (fun _ ↦ 0) (plasmaRiccatiM22 d ν F G) Q P (Ici 0))
    (hQ0 : Q 0 = 1) (hP0 : P 0 = uvMatrix (fun _ ↦ u₀) (fun _ ↦ v₀) 0)
    {t : ℝ} (ht : t ∈ Ici (0 : ℝ)) :
    Q t 0 0 = (1 - (d : ℝ) * G 0 - v₀) / (1 - (d : ℝ) * G 0) + P t 1 0 / (1 - (d : ℝ) * G t) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hu_ne : ∀ s ∈ Ici (0 : ℝ), 1 - (d : ℝ) * G s ≠ 0 := fun s hs ↦ (sub_pos.mpr
    ((lt_div_iff₀' hd_pos).mp ((G_lt_inv_d_iff hd ordConnected_Ici le_rfl hFG hs).mpr hG0))).ne'
  let Φ : ℝ → ℝ := fun r ↦ Q r 0 0 - P r 1 0 / (1 - (d : ℝ) * G r)
  have hΦd : ∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt Φ 0 (Ici 0) s := fun s hs ↦ by
    obtain ⟨hQd, _, hPd⟩ := hasDerivWithinAt_blockLinear_entries hQP hs
    have hud := (hasDerivWithinAt_const s (Ici 0) (1 : ℝ)).sub ((hFG s hs).2.const_mul (d : ℝ))
    refine (hQd.sub (hPd.div hud (hu_ne s hs))).congr_deriv ?_
    dsimp only [Pi.sub_apply]; field_simp [hu_ne s hs]; ring
  have hconst : Φ t = Φ 0 := le_antisymm
    (antitoneOn_of_hasDerivWithinAt_nonpos' ordConnected_Ici hΦd (fun _ _ ↦ le_rfl) le_rfl ht ht)
    (neg_le_neg_iff.mp (antitoneOn_of_hasDerivWithinAt_nonpos' ordConnected_Ici
      (fun s hs ↦ (hΦd s hs).neg.congr_deriv neg_zero) (fun _ _ ↦ le_rfl) le_rfl ht ht))
  have hQ0_00 : Q 0 0 0 = 1 := by have := congrFun (congrFun hQ0 0) 0; simpa using this
  have hP0_10 : P 0 1 0 = v₀ := by have := congrFun (congrFun hP0 1) 0; simpa using this
  dsimp only [Φ] at hconst; rw [hQ0_00, hP0_10] at hconst
  have h0_eq : 1 - v₀ / (1 - (d : ℝ) * G 0) = (1 - (d : ℝ) * G 0 - v₀) / (1 - (d : ℝ) * G 0) := by
    field_simp [hu_ne 0 le_rfl]
  linarith only [hconst, h0_eq]

private lemma overdamped_R2_approx {d : ℕ} {B M_F δp U_G R₀_max C_int C_W ν : ℝ}
    (hB : 0 ≤ B) (hδp : 0 < δp) (hUG : 0 < U_G) (hUG1 : 1 ≤ U_G) (hR0 : 0 < R₀_max)
    (hCW : 0 < C_W) (hR0_eq : R₀_max = B / δp + 1)
    (hCW_eq : C_W = 4 * (2 * B) + 8 * U_G * ((2 + (d : ℝ)) * C_int + 4 * U_G ^ 2 / δp) *
      (R₀_max + 1))
    (hν3 : 3 ≤ ν) (hν_F : 4 * M_F + 4 * U_G + 4 ≤ ν) (hν_W : 4 * C_W + 4 ≤ ν)
    {F G : ℝ → ℝ} {Q : ℝ → Matrix (Fin 1) (Fin 1) ℝ} {P : ℝ → Matrix (Fin 2) (Fin 1) ℝ} {u₀ v₀ : ℝ}
    (hFG : IsCharacteristicFG d ν F G (Ici 0))
    (hQP : Matrix.IsBlockLinearSolOn (fun _ ↦ 0) (fun _ ↦ Matrix.radonCouplingRow)
      (fun _ ↦ 0) (plasmaRiccatiM22 d ν F G) Q P (Ici 0))
    (hP0 : P 0 = uvMatrix (fun _ ↦ u₀) (fun _ ↦ v₀) 0) (hu₀ : |u₀| ≤ B) (hv₀ : |v₀| ≤ B)
    (hFG_u : ∀ s ∈ Ici (0 : ℝ), |F s| ≤ M_F ∧ δp ≤ 1 - (d : ℝ) * G s ∧ 1 - (d : ℝ) * G s ≤ U_G)
    (hF_int : ∀ s ∈ Ici (0 : ℝ), ∫ τ in (0 : ℝ)..s, |F τ| ≤ C_int) {t : ℝ} (ht : t ∈ Ici (0 : ℝ)) :
    |P t 1 0 / (1 - (d : ℝ) * G t) -
      (P 0 1 0 / (1 - (d : ℝ) * G 0)) *
        Real.exp (-overdampedLambda1 ν * ∫ τ in (0 : ℝ)..t, (1 - (d : ℝ) * G τ))| ≤ C_W / ν := by
  have hd_nn : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d; have hν2 : 2 < ν := by linarith only [hν3]
  have hν_pos : 0 < ν := by linarith only [hν3]
  set l₁ := overdampedLambda1 ν; have hl₁_pos := overdampedLambda1_pos hν2
  have hl₁_lt1 := overdampedLambda1_lt_one hν2
  have hu_ne : ∀ s ∈ Ici (0 : ℝ), 1 - (d : ℝ) * G s ≠ 0 :=
    fun s hs ↦ (lt_of_lt_of_le hδp (hFG_u s hs).2.1).ne'
  let R₂ : ℝ → ℝ := fun s ↦ P s 1 0 / (1 - (d : ℝ) * G s)
  let Wp : ℝ → ℝ := fun s ↦ P s 0 0 + l₁ * P s 1 0
  have hR₂_d : ∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt R₂ (P s 0 0) (Ici 0) s := fun s hs ↦ by
    have hud := (hasDerivWithinAt_const s (Ici 0) (1 : ℝ)).sub ((hFG s hs).2.const_mul (d : ℝ))
    refine ((hasDerivWithinAt_blockLinear_entries hQP hs).2.2.div hud (hu_ne s hs)).congr_deriv ?_
    dsimp only [Pi.sub_apply]; field_simp [hu_ne s hs]; ring
  have hR₂_c : ContinuousOn R₂ (Ici 0) := fun r hr ↦ (hR₂_d r hr).continuousWithinAt
  have hWp_d : ∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt Wp
      (-(ν + 2 * F s - l₁ * (1 - (d : ℝ) * G s)) * Wp s +
        l₁ * (1 - (d : ℝ) * G s) * ((2 - (d : ℝ)) * F s + l₁ * (d : ℝ) * G s) * R₂ s)
      (Ici 0) s := fun s hs ↦ by
    obtain ⟨_, hp₁, hp₂⟩ := hasDerivWithinAt_blockLinear_entries hQP hs
    refine (hp₁.add (hp₂.const_mul l₁)).congr_deriv ?_; dsimp only [Wp, R₂]; field_simp [hu_ne s hs]
    have hl₁_quad : l₁ * (l₁ - ν) = -1 := by
      linear_combination l₁ * overdampedLambda1_add_lambda2 ν - overdampedLambda1_mul_lambda2 hν2
    linear_combination -P s 1 0 * hl₁_quad
  have hP0_00 : P 0 0 0 = u₀ := by have := congrFun (congrFun hP0 0) 0; simpa using this
  have hP0_10 : P 0 1 0 = v₀ := by have := congrFun (congrFun hP0 1) 0; simpa using this
  have hR₂0_le : |R₂ 0| ≤ R₀_max := by
    dsimp only [R₂]; rw [hP0_10, abs_div, abs_of_pos (lt_of_lt_of_le hδp (hFG_u 0 le_rfl).2.1),
      div_le_iff₀ (lt_of_lt_of_le hδp (hFG_u 0 le_rfl).2.1)]
    have h2 : B ≤ R₀_max * δp := (div_le_iff₀ hδp).mp (by rw [hR0_eq]; linarith only)
    nlinarith only [hv₀, h2, (hFG_u 0 le_rfl).2.1, hR0]
  let I_G : ℝ → ℝ := fun s ↦ l₁ * ∫ τ in (0 : ℝ)..s, (1 - (d : ℝ) * G τ)
  have hF_c : ContinuousOn F (Ici 0) := fun s hs ↦ (hFG s hs).1.continuousWithinAt
  have hG_c : ContinuousOn G (Ici 0) := fun s hs ↦ (hFG s hs).2.continuousWithinAt
  have hIG_d : ∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt I_G (l₁ * (1 - (d : ℝ) * G s)) (Ici 0) s :=
    fun s hs ↦ (hasDerivWithinAt_integral_Ici
      (continuousOn_const.sub (continuousOn_const.mul hG_c)) hs).const_mul l₁
  have hIG_c : ContinuousOn I_G (Ici 0) := fun r hr ↦ (hIG_d r hr).continuousWithinAt
  have hIG_mono : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → I_G a ≤ I_G b := fun ha hab ↦
    neg_le_neg_iff.mp (antitoneOn_of_hasDerivWithinAt_nonpos' ordConnected_Ici
      (fun s hs ↦ (hIG_d s hs).neg)
      (fun s hs ↦ neg_nonpos.mpr (mul_nonneg hl₁_pos.le (hδp.le.trans (hFG_u s hs).2.1)))
      ha (ha.trans hab) hab)
  have hWp_c : ContinuousOn Wp (Ici 0) :=
    ContinuousOn.add (fun r hr ↦
      (hasDerivWithinAt_blockLinear_entries hQP hr).2.1.continuousWithinAt)
      (continuousOn_const.mul fun r hr ↦
        (hasDerivWithinAt_blockLinear_entries hQP hr).2.2.continuousWithinAt)
  have hR₂_rep : ∀ s ∈ Ici (0 : ℝ),
      R₂ s - R₂ 0 * Real.exp (-I_G s) = ∫ τ in (0 : ℝ)..s, Real.exp (I_G τ - I_G s) * Wp τ := by
    intro s hs
    have hftc := integral_eq_sub_of_hasDerivWithinAt_on ordConnected_Ici (le_rfl : (0 : ℝ) ∈ Ici 0)
      hs hs (fun τ hτ ↦ ((hR₂_d τ hτ).mul (hIG_d τ hτ).exp).congr_deriv
        (by dsimp [Wp, R₂]; field_simp [hu_ne τ hτ]))
      (hWp_c.mul (Real.continuous_exp.comp_continuousOn hIG_c))
    dsimp only [I_G] at hftc; have h1 := congrArg (fun x ↦ x * Real.exp (-I_G s)) hftc
    rw [← intervalIntegral.integral_mul_const, sub_mul, Pi.mul_apply, mul_assoc, ← Real.exp_add,
      add_neg_cancel, Real.exp_zero, mul_one,
      intervalIntegral.integral_congr (g := fun τ ↦ Real.exp (I_G τ - I_G s) * Wp τ) fun τ _ ↦ by
        change Wp τ * Real.exp (I_G τ) * Real.exp (-I_G s) = Real.exp (I_G τ - I_G s) * Wp τ
        rw [mul_assoc, ← Real.exp_add, mul_comm (Wp τ), sub_eq_add_neg]] at h1
    simp only [Pi.mul_apply, intervalIntegral.integral_same, mul_zero, Real.exp_zero, mul_one] at h1
    exact h1.symm
  have hWp0 : |Wp 0| ≤ 2 * B := by
    dsimp only [Wp]; rw [hP0_00, hP0_10]
    have htri := abs_add_le u₀ (l₁ * v₀); rw [abs_mul, abs_of_pos hl₁_pos] at htri
    nlinarith only [htri, hu₀, hv₀, hl₁_pos, hl₁_lt1, abs_nonneg v₀]
  have hCW_ν : C_W / ν < 1 := by rw [div_lt_iff₀ hν_pos]; linarith only [hν_W, hCW]
  have hbox_err : ∀ {t_s : ℝ}, 0 ≤ t_s → (∀ r ∈ Icc (0 : ℝ) t_s, |R₂ r| ≤ R₀_max + 1) →
      |R₂ t_s - R₂ 0 * Real.exp (-I_G t_s)| ≤ C_W / ν := by
    intro t_s ht_s hR₂_box
    let g₁ : ℝ → ℝ := fun τ ↦ U_G * (2 + (d : ℝ)) * (R₀_max + 1) * l₁ * |F τ|
    let c₂ : ℝ := U_G ^ 2 * (R₀_max + 1) * l₁ ^ 2
    let force : ℝ → ℝ := fun τ ↦
      l₁ * (1 - (d : ℝ) * G τ) * ((2 - (d : ℝ)) * F τ + l₁ * (d : ℝ) * G τ) * R₂ τ
    have hforce_c : ContinuousOn force (Ici 0) :=
      ((continuousOn_const.mul (continuousOn_const.sub (continuousOn_const.mul hG_c))).mul
        ((continuousOn_const.mul hF_c).add (continuousOn_const.mul hG_c))).mul hR₂_c
    have hB_c : ContinuousOn (fun τ ↦ g₁ τ + c₂) (Ici 0) :=
      (continuousOn_const.mul hF_c.abs).add continuousOn_const
    have hbw_bnd : ∀ τ ∈ Icc (0 : ℝ) t_s, |force τ| ≤ g₁ τ + c₂ := fun τ hτ ↦ by
      dsimp only [force, g₁, c₂]; rw [abs_mul, abs_mul, abs_mul, abs_of_pos hl₁_pos,
        abs_of_pos (lt_of_lt_of_le hδp (hFG_u τ hτ.1).2.1)]
      have htri := abs_add_le ((2 - (d : ℝ)) * F τ) (l₁ * (d : ℝ) * G τ)
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos hl₁_pos, abs_of_nonneg hd_nn] at htri
      have hdG : (d : ℝ) * |G τ| ≤ U_G := by
        have habs : |(d : ℝ) * G τ| ≤ U_G := abs_le.mpr ⟨by
          linarith only [(hFG_u τ hτ.1).2.1, (hFG_u τ hτ.1).2.2, hδp, hUG1],
          by linarith only [(hFG_u τ hτ.1).2.1, (hFG_u τ hτ.1).2.2, hδp, hUG1]⟩
        rwa [abs_mul, abs_of_nonneg hd_nn] at habs
      have hd2' : |2 - (d : ℝ)| ≤ 2 + (d : ℝ) := by
        rw [abs_sub_comm]; exact (abs_sub_nat_le d 2).trans_eq (by norm_num; ring)
      have htri_ub : |2 - (d : ℝ)| * |F τ| + l₁ * (d : ℝ) * |G τ| ≤
          (2 + (d : ℝ)) * |F τ| + l₁ * U_G := by
        linarith only [mul_le_mul_of_nonneg_right hd2' (abs_nonneg (F τ)),
          mul_le_mul_of_nonneg_left hdG hl₁_pos.le, mul_assoc l₁ (d : ℝ) |G τ|]
      have h1 := mul_le_mul (mul_le_mul (hFG_u τ hτ.1).2.2 (htri.trans htri_ub) (abs_nonneg _)
        hUG.le) (hR₂_box τ hτ) (abs_nonneg _) (by positivity)
      nlinarith only [h1, hl₁_pos]
    let q : ℝ → ℝ := fun r ↦ Real.exp (I_G r - I_G t_s) * Wp r
    have hq_d : ∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt q
        (-(ν + 2 * F s - l₁ * (1 - (d : ℝ) * G s) - l₁ * (1 - (d : ℝ) * G s)) * q s +
          Real.exp (I_G s - I_G t_s) * force s) (Ici 0) s := fun s hs ↦ by
      have hqd := ((hIG_d s hs).sub_const (I_G t_s)).exp.mul (hWp_d s hs)
      refine hqd.congr_deriv ?_; dsimp only [q, force]; ring
    have ha_c : ContinuousOn (fun s ↦ ν + 2 * F s - 2 * (l₁ * (1 - (d : ℝ) * G s))) (Ici 0) :=
      (continuousOn_const.add (continuousOn_const.mul hF_c)).sub
        (continuousOn_const.mul (continuousOn_const.mul
          (continuousOn_const.sub (continuousOn_const.mul hG_c))))
    have hq_int := integral_damped_abs_le (by positivity : 0 < ν / 2) hq_d ha_c
      (fun s hs ↦ by
        have hu_nn : 0 ≤ 1 - (d : ℝ) * G s := hδp.le.trans (hFG_u s hs).2.1
        have hl1_u : l₁ * (1 - (d : ℝ) * G s) ≤ U_G := by
          simpa using mul_le_mul hl₁_lt1.le (hFG_u s hs).2.2 hu_nn zero_le_one
        linarith only [hν_F, (abs_le.mp (hFG_u s hs).1).1, hl1_u, hν3])
      ((Real.continuous_exp.comp_continuousOn (hIG_c.sub continuousOn_const)).mul hforce_c)
      (B_b := fun τ ↦ g₁ τ + Real.exp (I_G τ - I_G t_s) * c₂)
      ((continuousOn_const.mul hF_c.abs).add
        ((Real.continuous_exp.comp_continuousOn (hIG_c.sub continuousOn_const)).mul
          continuousOn_const))
      (fun _ _ ↦ add_nonneg (by dsimp [g₁]; positivity)
        (mul_nonneg (Real.exp_pos _).le (by dsimp [c₂]; positivity)))
      (fun s _ ↦ by dsimp only [q, Pi.mul_apply, Function.comp_apply, Pi.sub_apply]; ring)
      ht_s fun τ hτ ↦ by
        dsimp only [Pi.mul_apply, Pi.add_apply, Function.comp_apply, Pi.sub_apply]
        rw [abs_mul, Real.abs_exp]
        have he_le1 : Real.exp (I_G τ - I_G t_s) ≤ 1 :=
          Real.exp_le_one_iff.mpr (sub_nonpos.mpr (hIG_mono hτ.1 hτ.2))
        have hg1_nn : 0 ≤ g₁ τ := by dsimp [g₁]; positivity
        have h1 := mul_le_mul_of_nonneg_left (hbw_bnd τ hτ) (Real.exp_pos (I_G τ - I_G t_s)).le
        have h2 := mul_le_of_le_one_left hg1_nn he_le1
        linarith only [h1, h2]
    have hrep_le : |R₂ t_s - R₂ 0 * Real.exp (-I_G t_s)| ≤ ∫ r in (0 : ℝ)..t_s, |q r| := by
      rw [hR₂_rep t_s ht_s]; exact intervalIntegral.abs_integral_le_integral_abs ht_s
    have hq0 : |q 0| ≤ 2 * B := by
      dsimp only [q]; rw [abs_mul, Real.abs_exp]
      have h0 : I_G 0 - I_G t_s ≤ 0 := sub_nonpos.mpr (hIG_mono le_rfl ht_s)
      exact (mul_le_of_le_one_left (abs_nonneg _) (Real.exp_le_one_iff.mpr h0)).trans hWp0
    have hint_IG : (∫ s in (0 : ℝ)..t_s, Real.exp (I_G s - I_G t_s) * c₂) ≤
        2 * U_G ^ 2 * (R₀_max + 1) / δp := by
      rw [intervalIntegral.integral_mul_const]
      have hIG1 := integral_exp_int_sub_le (by positivity : 0 < l₁ * δp) ht_s hIG_d
        (continuousOn_const.mul (continuousOn_const.sub (continuousOn_const.mul hG_c)))
        (fun r hr ↦ mul_le_mul_of_nonneg_left (hFG_u r hr).2.1 hl₁_pos.le) (by simp [I_G])
      refine (mul_le_mul_of_nonneg_right hIG1 (by dsimp [c₂]; positivity)).trans ?_
      rw [show (1 / (l₁ * δp)) * c₂ = U_G ^ 2 * (R₀_max + 1) * l₁ / δp by
        dsimp only [c₂]; field_simp [hl₁_pos.ne', hδp.ne'], div_le_div_iff₀ hδp hδp]
      nlinarith only [hl₁_lt1, show 0 ≤ U_G ^ 2 * (R₀_max + 1) * δp by positivity]
    have hg1_int : (∫ s in (0 : ℝ)..t_s, g₁ s) ≤
        U_G * (2 + (d : ℝ)) * C_int * (R₀_max + 1) := by
      dsimp only [g₁]; rw [intervalIntegral.integral_const_mul]
      have hCint_nn : 0 ≤ C_int :=
        (intervalIntegral.integral_nonneg ht_s fun _ _ ↦ abs_nonneg _).trans (hF_int t_s ht_s)
      have h1 := mul_le_mul_of_nonneg_left (hF_int t_s ht_s)
        (by positivity : 0 ≤ U_G * (2 + (d : ℝ)) * (R₀_max + 1) * l₁)
      have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hl₁_lt1.le
        (by positivity : 0 ≤ U_G * (2 + (d : ℝ)) * (R₀_max + 1))) hCint_nn
      linarith only [h1, h2]
    have hB_add := intervalIntegral.integral_add
      (f := g₁) (g := fun τ ↦ Real.exp (I_G τ - I_G t_s) * c₂)
      (intervalIntegrable_of_continuousOn_Ici (continuousOn_const.mul hF_c.abs) le_rfl ht_s)
      (intervalIntegrable_of_continuousOn_Ici
        ((Real.continuous_exp.comp_continuousOn (hIG_c.sub continuousOn_const)).mul
          continuousOn_const) le_rfl ht_s)
    have hnum_le : |q 0| + ∫ s in (0 : ℝ)..t_s, (g₁ s + Real.exp (I_G s - I_G t_s) * c₂) ≤
        C_W / 2 := by
      rw [hB_add]; rw [hCW_eq]
      have hUG3 : U_G ^ 2 / δp ≤ U_G ^ 3 / δp :=
        div_le_div_of_nonneg_right (by nlinarith only [hUG1]) hδp.le
      have hCint_nn : 0 ≤ C_int :=
        (intervalIntegral.integral_nonneg ht_s fun _ _ ↦ abs_nonneg _).trans (hF_int t_s ht_s)
      have h_extra : 0 ≤ U_G * (2 + (d : ℝ)) * C_int * (R₀_max + 1) := by positivity
      have h_u3 : 2 * U_G ^ 2 * (R₀_max + 1) / δp ≤ 16 * (U_G ^ 3 / δp) * (R₀_max + 1) := by
        rw [show 2 * U_G ^ 2 * (R₀_max + 1) / δp = 2 * (U_G ^ 2 / δp) * (R₀_max + 1) by ring]
        nlinarith only [hUG3, hR0, show 0 ≤ U_G ^ 2 / δp by positivity]
      linarith only [hq0, hg1_int, hint_IG, hB, h_extra, h_u3,
        show (4 * (2 * B) + 8 * U_G * ((2 + (d :
          ℝ)) * C_int + 4 * U_G ^ 2 / δp) * (R₀_max + 1)) / 2 =
          2 * B + 2 * B + 4 * (U_G * (2 + (d : ℝ)) * C_int * (R₀_max + 1)) +
          16 * (U_G ^ 3 / δp) * (R₀_max + 1) by ring]
    exact hrep_le.trans (hq_int.trans ((div_le_div_of_nonneg_right hnum_le
      (by positivity : (0 : ℝ) ≤ ν / 2)).trans_eq (by field_simp [hν_pos.ne'])))
  have hlt : ∀ s ∈ Icc (0 : ℝ) t, |R₂ s| - (|R₂ 0| + 1) < 0 :=
    continuousOn_lt_zero_of_first_exit
      ((continuous_abs.comp_continuousOn (hR₂_c.mono Icc_subset_Ici_self)).sub continuousOn_const)
      (by linarith only [abs_nonneg (R₂ 0)]) fun t_star ht_star _ hbox ↦ by
        have herr := hbox_err ht_star.1 fun r hr ↦ by linarith only [sub_nonpos.mp (hbox r hr),
          hR₂0_le]
        have he_le : Real.exp (-I_G t_star) ≤ 1 := by
          have h0 : I_G 0 ≤ I_G t_star := hIG_mono le_rfl ht_star.1
          dsimp only [I_G] at h0; simp only [intervalIntegral.integral_same, mul_zero] at h0
          exact Real.exp_le_one_iff.mpr (by linarith only [h0])
        have htri : |R₂ t_star| ≤
            |R₂ t_star - R₂ 0 * Real.exp (-I_G t_star)| + |R₂ 0 * Real.exp (-I_G t_star)| := by
          simpa using abs_add_le
            (R₂ t_star - R₂ 0 * Real.exp (-I_G t_star)) (R₂ 0 * Real.exp (-I_G t_star))
        rw [abs_mul, Real.abs_exp] at htri
        nlinarith only [htri, herr, hCW_ν, he_le, abs_nonneg (R₂ 0)]
  have hres := hbox_err ht fun r hr ↦ by linarith only [hlt r hr, hR₂0_le]
  dsimp only [R₂, I_G, l₁] at hres; simpa only [neg_mul] using hres

/-- Uniform overdamped Radon-block control (`\eqref{T2cond}`, `\eqref{intH0}`, `lines 737–813`):
along overdamped `(F, G)` trajectories, `R₂(t) = P(t)_{1,0} / (1 - d G(t))` satisfies `|R₂(t) -
R₂(0) exp(-λ₁ ∫₀ᵗ (1 - d G(s)) ds)| ≤ C_R2 / ν`, yielding both `|∫₀ᵗ H exp(-ντ/2) S dτ| ≤ 1/2` for
small `|v₀|` and uniform strict positivity `Q(t)_{0,0} ≥ c_Q > 0` for arbitrary `|v₀| ≤ B`
satisfying the physical initial-density condition `0 < nMin ≤ 1 - d G(0) - v₀`, together with
exponential decay `|P(t)_{0,0}| + |P(t)_{1,0}| ≤ C_P exp(-λ₁ t)`. -/
theorem overdamped_blockLinear_bounds {d : ℕ} (hd : 1 ≤ d) {B GBar nMin : ℝ}
    (hB : 0 ≤ B) (hGBar : GBar < 1 / (d : ℝ)) (hnMin : 0 < nMin) :
    ∃ ν₃ c_v c_Q : ℝ, 3 ≤ ν₃ ∧ 0 < c_v ∧ 0 < c_Q ∧
      ∀ {ν : ℝ}, ν₃ ≤ ν → ∃ C_P : ℝ, 0 < C_P ∧
        ∀ {F G intF H Z : ℝ → ℝ}
          {Q : ℝ → Matrix (Fin 1) (Fin 1) ℝ} {P : ℝ → Matrix (Fin 2) (Fin 1) ℝ} {u₀ v₀ : ℝ},
          IsCharacteristicFG d ν F G (Ici 0) →
          (∀ t ∈ Ici 0, HasDerivWithinAt intF (F t) (Ici 0) t) → intF 0 = 0 →
          IsHillSol d ν F G H Z (Ici 0) →
          Matrix.IsBlockLinearSolOn (fun _ ↦ 0) (fun _ ↦ Matrix.radonCouplingRow)
            (fun _ ↦ 0) (plasmaRiccatiM22 d ν F G) Q P (Ici 0) →
          Q 0 = 1 → P 0 = uvMatrix (fun _ ↦ u₀) (fun _ ↦ v₀) 0 →
          |F 0| ≤ B → |G 0| ≤ B → G 0 ≤ GBar → |u₀| ≤ B → |v₀| ≤ B →
          H 0 = h0Val u₀ → Z 0 = h1Val d ν (F 0) u₀ v₀ →
          ∀ t ∈ Ici (0 : ℝ),
            (|v₀| ≤ c_v →
              |∫ τ in (0 : ℝ)..t, H τ * Real.exp (-(ν / 2) * τ) * radonWeightS d intF τ| ≤ 1 / 2) ∧
            (nMin ≤ 1 - (d : ℝ) * G 0 - v₀ → c_Q ≤ Q t 0 0) ∧
            |P t 0 0| + |P t 1 0| ≤ C_P * Real.exp (-overdampedLambda1 ν * t) := by
  obtain ⟨ν₁, hν₁, GBarPlus, M_F, M_G, _, C_int, hGBar_lt, hGBarPlus_lt, hMF, hMG, _, _, hunif⟩ :=
    overdamped_characteristicFG_decay hd hB hGBar
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd;
    have hd_nn : (0 : ℝ) ≤ (d : ℝ) := hd_pos.le
  let δp : ℝ := 1 - (d : ℝ) * GBarPlus; let U_G : ℝ := 1 + (d : ℝ) * M_G;
    let R₀_max : ℝ := B / δp + 1
  let C_W : ℝ := 4 * (2 * B) + 8 * U_G * ((2 + (d : ℝ)) * C_int + 4 * U_G ^ 2 / δp) * (R₀_max + 1)
  let c_v : ℝ := δp / 8; let c_Q : ℝ := min (nMin / (2 * U_G)) (1 / 2)
  have hδp : 0 < δp := sub_pos.mpr ((lt_div_iff₀' hd_pos).mp hGBarPlus_lt)
  have hUG : 0 < U_G := by dsimp [U_G]; positivity
  have hR0 : 0 < R₀_max := by dsimp [R₀_max]; positivity
  have hCW : 0 < C_W := by dsimp [C_W]; positivity
  let ν₃ : ℝ := max ν₁ (max (4 * M_F + 4 * U_G + 4) (max (4 * C_W + 4) (2 * U_G * C_W / nMin + 4)))
  refine ⟨ν₃, c_v, c_Q, hν₁.trans (le_max_left _ _), by dsimp [c_v]; positivity,
    by dsimp [c_Q]; exact lt_min (by positivity) (by norm_num), fun {ν} hν ↦ ?_⟩
  have hν' : ν₁ ≤ ν ∧ 4 * M_F + 4 * U_G + 4 ≤ ν ∧ 4 * C_W + 4 ≤ ν ∧
      2 * U_G * C_W / nMin + 4 ≤ ν := by
    dsimp only [ν₃] at hν
    rcases max_le_iff.mp hν with ⟨a, b⟩; rcases max_le_iff.mp b with ⟨c, d'⟩
    rcases max_le_iff.mp d' with ⟨e, f⟩; exact ⟨a, c, e, f⟩
  obtain ⟨hν_base, hν_F, hν_W, hν_n⟩ := hν'
  have hν3 : 3 ≤ ν := hν₁.trans hν_base; have hν2 : 2 < ν := by linarith only [hν3]
  set l₁ := overdampedLambda1 ν; set l₂ := overdampedLambda2 ν
  have hl₁_pos := overdampedLambda1_pos hν2; have hl₁_lt1 := overdampedLambda1_lt_one hν2
  have hl₂_pos := overdampedLambda2_pos hν2; obtain ⟨C₁, hC₁, hFG_dec⟩ := hunif hν_base
  let K_P : ℝ := 4 * (2 + (d : ℝ) * (1 + l₂))
  let C_P : ℝ := 8 * (2 * ((2 + l₂) * B + 1)) * Real.exp (8 * K_P * (C₁ / l₁) + 1)
  refine ⟨C_P, by dsimp [C_P, K_P]; positivity,
    fun {F G intF H Z Q P u₀ v₀} hFG hintF hintF0 hHZ hQP hQ0 hP0
      hF0 hG0 hG0_bar hu₀ hv₀ hH0 hZ0 t ht ↦ ?_⟩
  have hu_bnds : ∀ s ∈ Ici (0 : ℝ), δp ≤ 1 - (d : ℝ) * G s ∧ 1 - (d :
    ℝ) * G s ≤ U_G := fun s hs ↦ by
    obtain ⟨hGhi, _, _, hGlo, _, _, _⟩ := hFG_dec hFG hF0 hG0 hG0_bar s hs
    exact ⟨by dsimp [δp]; nlinarith only [hGhi, hd_nn],
      by dsimp [U_G]; nlinarith only [(abs_le.mp hGlo).1, hd_nn]⟩
  have hu_ne : ∀ s ∈ Ici (0 : ℝ), 1 - (d : ℝ) * G s ≠ 0 :=
    fun s hs ↦ (lt_of_lt_of_le hδp (hu_bnds s hs).1).ne'
  have hP0_00 : P 0 0 0 = u₀ := by have := congrFun (congrFun hP0 0) 0; simpa using this
  have hP0_10 : P 0 1 0 = v₀ := by have := congrFun (congrFun hP0 1) 0; simpa using this
  let R₂ : ℝ → ℝ := fun s ↦ P s 1 0 / (1 - (d : ℝ) * G s)
  let I_G : ℝ → ℝ := fun s ↦ l₁ * ∫ τ in (0 : ℝ)..s, (1 - (d : ℝ) * G τ)
  have hR₂_err : |R₂ t - R₂ 0 * Real.exp (-I_G t)| ≤ C_W / ν := by
    have h0 := overdamped_R2_approx hB hδp hUG (by dsimp [U_G]; nlinarith only [hMG, hd_nn])
      hR0 hCW rfl rfl hν3 hν_F hν_W hFG hQP hP0 hu₀ hv₀
      (fun s hs ↦ ⟨(hFG_dec hFG hF0 hG0 hG0_bar s hs).2.2.1, (hu_bnds s hs).1, (hu_bnds s hs).2⟩)
      (fun s hs ↦ (hFG_dec hFG hF0 hG0 hG0_bar s hs).2.2.2.2.2.1) ht
    dsimp only [R₂, I_G, l₁]; rwa [← neg_mul]
  obtain ⟨H', Z', hHZ', hH'0, hZ'0, _, hQ'_eq⟩ :=
    blockLinear_to_isHillSol ordConnected_Ici (le_rfl : (0 : ℝ) ≤ 0) hFG hintF hintF0 hQP hQ0 hP0
  have hQ_eq : Q t 0 0 =
      1 + ∫ τ in (0 : ℝ)..t, H τ * Real.exp (-(ν / 2) * τ) * radonWeightS d intF τ :=
    (hQ'_eq t ht).trans (by
      congr 1; exact intervalIntegral.integral_congr fun τ hτ ↦ by
        rw [hillSol_eq_of_eq_zero hFG hHZ' hHZ (hH'0.trans hH0.symm) (hZ'0.trans hZ0.symm)
          ((Set.uIcc_of_le ht ▸ hτ : τ ∈ Icc 0 t).1)])
  have hQ_exact := blockLinear_upper_exact_formula hd hFG
    (hFG_dec hFG hF0 hG0 hG0_bar 0 le_rfl).2.1 hQP hQ0 hP0 ht
  have hCW_le_quarter : C_W / ν ≤ 1 / 4 := by
    rw [div_le_iff₀ (by linarith only [hν3])]; linarith only [hν_W, hCW]
  have hIG_nn : 0 ≤ I_G t := mul_nonneg hl₁_pos.le
    (intervalIntegral.integral_nonneg ht fun τ hτ ↦ hδp.le.trans (hu_bnds τ hτ.1).1)
  have heIG_le1 : Real.exp (-I_G t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith only [hIG_nn])
  have heIG_pos : 0 < Real.exp (-I_G t) := Real.exp_pos _
  have h1_sub : 1 - R₂ 0 = (1 - (d : ℝ) * G 0 - v₀) / (1 - (d : ℝ) * G 0) := by
    dsimp only [R₂]; rw [hP0_10]; field_simp [hu_ne 0 le_rfl]
  refine ⟨fun hv_small ↦ ?_, fun hn_pos ↦ ?_, ?_⟩
  · have hR₂0_sm : |R₂ 0| ≤ 1 / 8 := by
      dsimp only [R₂]; rw [hP0_10, abs_div, abs_of_pos (lt_of_lt_of_le hδp (hu_bnds 0 le_rfl).1),
        div_le_iff₀ (lt_of_lt_of_le hδp (hu_bnds 0 le_rfl).1)]
      dsimp [c_v] at hv_small; nlinarith only [hv_small, (hu_bnds 0 le_rfl).1]
    have hint_eq : (∫ τ in (0 : ℝ)..t, H τ * Real.exp (-(ν / 2) * τ) * radonWeightS d intF τ) =
        (R₂ t - R₂ 0 * Real.exp (-I_G t)) + R₂ 0 * (Real.exp (-I_G t) - 1) := by
      dsimp only [R₂] at hQ_exact ⊢; linarith only [hQ_eq, hQ_exact, h1_sub]
    rw [hint_eq]
    have htri := abs_add_le (R₂ t - R₂ 0 * Real.exp (-I_G t)) (R₂ 0 * (Real.exp (-I_G t) - 1))
    rw [abs_mul, abs_of_nonpos (by linarith only [heIG_le1] : Real.exp (-I_G t) - 1 ≤ 0)] at htri
    have h1 : |R₂ 0| * -(Real.exp (-I_G t) - 1) ≤ (1 / 8) * 1 :=
      mul_le_mul hR₂0_sm (by linarith only [heIG_pos]) (by linarith only [heIG_le1]) (by norm_num)
    linarith only [htri, hR₂_err, hCW_le_quarter, h1]
  · have hCW_n : C_W / ν ≤ nMin / (2 * U_G) := by
      rw [div_le_div_iff₀ (by linarith only [hν3]) (by positivity)]
      have h1 := (div_le_iff₀ hnMin).mp (by linarith only [hν_n] : 2 * U_G * C_W / nMin ≤ ν)
      nlinarith only [h1, hnMin]
    have hQ_split : Q t 0 0 =
        (1 - R₂ 0) + R₂ 0 * Real.exp (-I_G t) + (R₂ t - R₂ 0 * Real.exp (-I_G t)) := by
      dsimp only [R₂] at hQ_exact ⊢; linarith only [hQ_exact, h1_sub]
    have herr_lo : -(C_W / ν) ≤ R₂ t - R₂ 0 * Real.exp (-I_G t) := (abs_le.mp hR₂_err).1
    by_cases hv0 : 0 ≤ v₀
    · have hR₂0_nn : 0 ≤ R₂ 0 := by
        dsimp only [R₂]; rw [hP0_10];
          exact div_nonneg hv0 (lt_of_lt_of_le hδp (hu_bnds 0 le_rfl).1).le
      have h1_lo : nMin / U_G ≤ 1 - R₂ 0 := by
        rw [h1_sub, div_le_div_iff₀ hUG (lt_of_lt_of_le hδp (hu_bnds 0 le_rfl).1)]
        exact mul_le_mul hn_pos (hu_bnds 0 le_rfl).2
          (lt_of_lt_of_le hδp (hu_bnds 0 le_rfl).1).le (hnMin.le.trans hn_pos)
      have hhalf : nMin / U_G = 2 * (nMin / (2 * U_G)) := by field_simp [hUG.ne']
      linarith only [hQ_split, herr_lo, hCW_n, mul_nonneg hR₂0_nn heIG_pos.le, h1_lo, hhalf,
        (min_le_left _ _ : c_Q ≤ nMin / (2 * U_G))]
    · have hR₂0_neg : R₂ 0 < 0 := by
        dsimp only [R₂]; rw [hP0_10]
        exact div_neg_of_neg_of_pos (lt_of_not_ge hv0) (lt_of_lt_of_le hδp (hu_bnds 0 le_rfl).1)
      nlinarith only [hQ_split, herr_lo, hCW_le_quarter, hR₂0_neg, heIG_pos, heIG_le1,
        (min_le_right _ _ : c_Q ≤ 1 / 2)]
  · have hE_d : ∀ (l l' : ℝ), l + l' = ν → l * (l - ν) = -1 → ∀ s ∈ Ici (0 : ℝ),
        HasDerivWithinAt (fun r ↦ P r 0 0 + l * P r 1 0)
          (-l' * (P s 0 0 + l * P s 1 0) +
            (-2 * F s * P s 0 0 - (d : ℝ) * l * F s * P s 1 0 - (d : ℝ) * l * G s * P s 0 0))
          (Ici 0) s := fun l l' hsum hquad s hs ↦
      ((hasDerivWithinAt_blockLinear_entries hQP hs).2.1.add
        ((hasDerivWithinAt_blockLinear_entries hQP hs).2.2.const_mul l)).congr_deriv
        (by linear_combination P s 0 0 * hsum - P s 1 0 * (hquad - l * hsum))
    have hl₁_q : l₁ * (l₁ - ν) = -1 := by
      linear_combination l₁ * overdampedLambda1_add_lambda2 ν - overdampedLambda1_mul_lambda2 hν2
    have hl₂_q : l₂ * (l₂ - ν) = -1 := by
      linear_combination l₂ * overdampedLambda1_add_lambda2 ν - overdampedLambda1_mul_lambda2 hν2
    have hF_c : ContinuousOn F (Ici 0) := fun s hs ↦ (hFG s hs).1.continuousWithinAt
    have hG_c : ContinuousOn G (Ici 0) := fun s hs ↦ (hFG s hs).2.continuousWithinAt
    refine eigComb_pair_decay hν3 hB (by dsimp [K_P]; have := hl₂_pos; positivity)
      (div_nonneg hC₁.le (overdampedLambda1_pos hν2).le) (by rwa [hP0_00]) (by rwa [hP0_10])
      (hE_d l₁ l₂ (overdampedLambda1_add_lambda2 ν) hl₁_q)
      (hE_d l₂ l₁ (by rw [add_comm]; exact overdampedLambda1_add_lambda2 ν) hl₂_q)
      (hF_c.abs.add hG_c.abs) (fun _ _ ↦ add_nonneg (abs_nonneg _) (abs_nonneg _))
      (fun r hr ↦ (integral_mono_Ici (hF_c.abs.add hG_c.abs) (by fun_prop) le_rfl hr
        fun τ hτ ↦ (hFG_dec hFG hF0 hG0 hG0_bar τ hτ.1).2.2.2.2.2.2).trans
        (integral_exp_neg0_le hC₁.le hl₁_pos)) (fun s _ ↦ ?_) ht
    obtain ⟨hP0s, hP1s⟩ := abs_le_of_eigComb (X := P s 0 0) (Y := P s 1 0) hν3
    have hbnd : ∀ l : ℝ, 0 < l → l ≤ 1 + l₂ →
        |-2 * F s * P s 0 0 - (d : ℝ) * l * F s * P s 1 0 - (d : ℝ) * l * G s * P s 0 0| ≤
        K_P * (|F s| + |G s|) * (|P s 0 0 + l₁ * P s 1 0| + |P s 0 0 + l₂ * P s 1 0|) :=
      fun l hl hl_le ↦ by
        have htri := abs_sub3
          (-2 * F s * P s 0 0) ((d : ℝ) * l * F s * P s 1 0) ((d : ℝ) * l * G s * P s 0 0)
        rw [show |-2 * F s * P s 0 0| = 2 * |F s| * |P s 0 0| by
            rw [abs_mul, abs_mul, abs_neg, abs_of_pos two_pos],
          abs_mul, abs_mul, abs_mul, abs_of_nonneg hd_nn, abs_of_pos hl,
          abs_mul, abs_mul, abs_mul, abs_of_nonneg hd_nn, abs_of_pos hl] at htri
        set E := |P s 0 0 + l₁ * P s 1 0| + |P s 0 0 + l₂ * P s 1 0|
        have hE : 0 ≤ E := by positivity
        have h1 : 2 * |F s| * |P s 0 0| ≤ 2 * (|F s| + |G s|) * (2 * E) :=
          mul_le_mul (by linarith only [abs_nonneg (G s)]) hP0s (abs_nonneg _) (by positivity)
        have h2 : (d : ℝ) * l * |F s| * |P s 1 0| ≤ (d : ℝ) * (1 + l₂) * |F s| * (2 * E) :=
          mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hl_le hd_nn)
            (abs_nonneg _)) hP1s (abs_nonneg _) (by positivity)
        have h3 : (d : ℝ) * l * |G s| * |P s 0 0| ≤ (d : ℝ) * (1 + l₂) * |G s| * (2 * E) :=
          mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hl_le hd_nn)
            (abs_nonneg _)) hP0s (abs_nonneg _) (by positivity)
        dsimp only [K_P, l₁, l₂] at h1 h2 h3 E ⊢
        linarith only [htri, h1, h2, h3, show 4 * (2 + (d : ℝ) * (1 + overdampedLambda2 ν)) *
          (|F s| + |G s|) * E = 2 * (|F s| + |G s|) * (2 * E) +
          (d : ℝ) * (1 + overdampedLambda2 ν) * |F s| * (2 * E) +
          (d : ℝ) * (1 + overdampedLambda2 ν) * |G s| * (2 * E) +
          2 * (2 + (d : ℝ) * (1 + overdampedLambda2 ν)) * (|F s| + |G s|) * E by ring,
          show 0 ≤ 2 * (2 + (d : ℝ) * (1 + overdampedLambda2 ν)) * (|F s| +
            |G s|) * E by positivity]
    exact ⟨hbnd l₁ hl₁_pos (by linarith only [hl₁_lt1, hl₂_pos]), hbnd l₂ hl₂_pos (by linarith)⟩

private lemma radialField_Ici_bounds {d : ℕ} {H H' : ℝ → ℝ}
    (hH : ∀ r ∈ Ici (0 : ℝ), HasDerivWithinAt H (H' r) (Ici 0) r) (x : EuclideanSpace ℝ (Fin d)) :
    euclidDiv (radialField H) x - (d : ℝ) * H ‖x‖ = ‖x‖ * H' ‖x‖ ∧
    ‖fderiv ℝ (radialField H) x‖ ≤ |H ‖x‖| + |‖x‖ * H' ‖x‖| := by
  have hrf : radialField (d := d) H = radialField (d := d) (fun r ↦ H (max r 0)) := by
    ext y; simp [radialField_apply]
  have hmap : Tendsto (fun r : ℝ ↦ max r 0) (𝓝 0) (𝓝[Ici 0] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by simpa using (by fun_prop : Continuous fun r : ℝ ↦ max r 0).continuousAt (x :=
        0) |>.tendsto)
      (Eventually.of_forall fun r ↦ le_max_right r 0)
  have hc0 : ContinuousAt (fun r : ℝ ↦ H (max r 0)) 0 := by
    rw [ContinuousAt, max_self]; exact (hH 0 le_rfl).continuousWithinAt.tendsto.comp hmap
  have hmax : ∀ r ∈ Ici (0 : ℝ), HasDerivWithinAt (fun s ↦ H (max s 0)) (H' r) (Ici 0) r :=
    fun r hr ↦ (hH r hr).congr (fun s hs ↦ by simp [max_eq_left hs]) (by simp [max_eq_left hr])
  have h1 := euclidDiv_radialField_sub_eq hc0 hmax (x := x)
  have h2 := norm_fderiv_radialField_le hc0 hmax x
  rw [← hrf, max_eq_left (norm_nonneg x)] at h1 h2; exact ⟨h1, h2⟩

private lemma overdamped_weighted_FG_decay {d : ℕ} {ν B C₁ r₀ : ℝ}
    (hν3 : 3 ≤ ν) (hB : 0 ≤ B) (hC₁ : 0 < C₁) {F G : ℝ → ℝ}
    (hFG : IsCharacteristicFG d ν F G (Ici 0)) (hrF0 : |r₀ * F 0| ≤ B) (hrG0 : |r₀ * G 0| ≤ B)
    (hFG_exp : ∀ s ∈ Ici (0 : ℝ), |F s| + |G s| ≤ C₁ * Real.exp (-overdampedLambda1 ν * s))
    {t : ℝ} (ht : 0 ≤ t) :
    |r₀ * F t| + |r₀ * G t| ≤ 8 * (2 * ((2 + overdampedLambda2 ν) * B + 1)) *
      Real.exp (8 * (4 * (1 + (d : ℝ) * overdampedLambda2 ν)) *
        (C₁ / overdampedLambda1 ν) + 1) * Real.exp (-overdampedLambda1 ν * t) := by
  have hd_nn : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d; have hν2 : 2 < ν := by linarith only [hν3]
  set l₁ := overdampedLambda1 ν; set l₂ := overdampedLambda2 ν
  have hl₁_pos := overdampedLambda1_pos hν2; have hl₂_pos := overdampedLambda2_pos hν2
  set K_r : ℝ := 4 * (1 + (d : ℝ) * l₂)
  have hF_c : ContinuousOn F (Ici 0) := fun s hs ↦ (hFG s hs).1.continuousWithinAt
  have hG_c : ContinuousOn G (Ici 0) := fun s hs ↦ (hFG s hs).2.continuousWithinAt
  refine eigComb_pair_decay (K_g := K_r) (X := fun s ↦ r₀ * F s) (Y := fun s ↦ r₀ * G s)
    hν3 hB (by dsimp only [K_r]; positivity) (div_nonneg hC₁.le hl₁_pos.le) hrF0 hrG0
    (R₁ := fun s ↦ r₀ * (-F s ^ 2 - (d : ℝ) * l₁ * F s * G s))
    (R₂ := fun s ↦ r₀ * (-F s ^ 2 - (d : ℝ) * l₂ * F s * G s))
    (fun s hs ↦ ((hasDerivWithinAt_eigComb1 hν2 hFG hs).const_mul r₀).congr_deriv
      (by dsimp only [l₁, l₂]; ring) |>.congr (fun r _ ↦ by ring) (by ring))
    (fun s hs ↦ ((hasDerivWithinAt_eigComb2 hν2 hFG hs).const_mul r₀).congr_deriv
      (by dsimp only [l₁, l₂]; ring) |>.congr (fun r _ ↦ by ring) (by ring))
    (hF_c.abs.add hG_c.abs) (fun _ _ ↦ add_nonneg (abs_nonneg _) (abs_nonneg _))
    (fun r hr ↦ (integral_mono_Ici (hF_c.abs.add hG_c.abs) (by fun_prop) le_rfl hr
      fun τ hτ ↦ hFG_exp τ hτ.1).trans (integral_exp_neg0_le hC₁.le hl₁_pos)) (fun s _ ↦ ?_) ht
  obtain ⟨hXs, hYs⟩ := abs_le_of_eigComb (X := r₀ * F s) (Y := r₀ * G s) hν3
  have hbnd : ∀ l : ℝ, 0 < l → l ≤ l₂ → |r₀ * (-F s ^ 2 - (d : ℝ) * l * F s * G s)| ≤
      K_r * (|F s| + |G s|) * (|r₀ * F s + l₁ * (r₀ * G s)| + |r₀ * F s + l₂ * (r₀ * G s)|) :=
    fun l hl hl_le ↦ by
      rw [show r₀ * (-F s ^ 2 - (d : ℝ) * l * F s * G s) =
        -F s * (r₀ * F s) - (d : ℝ) * l * F s * (r₀ * G s) by ring]
      have htri := abs_sub (-F s * (r₀ * F s)) ((d : ℝ) * l * F s * (r₀ * G s))
      rw [show |-F s * (r₀ * F s)| = |F s| * |r₀ * F s| by rw [abs_mul, abs_neg],
        show |(d : ℝ) * l * F s * (r₀ * G s)| = (d : ℝ) * l * |F s| * |r₀ * G s| by
          rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hd_nn, abs_of_pos hl]] at htri
      set E := |r₀ * F s + l₁ * (r₀ * G s)| + |r₀ * F s + l₂ * (r₀ * G s)|
      have hE : 0 ≤ E := by positivity
      have hFG_le : |F s| ≤ |F s| + |G s| := le_add_of_nonneg_right (abs_nonneg _)
      have h1 := mul_le_mul hFG_le hXs (abs_nonneg _) (by positivity)
      have h2 := mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hl_le hd_nn) hFG_le
        (abs_nonneg _) (by positivity)) hYs (abs_nonneg _) (by positivity)
      dsimp only [K_r, l₁, l₂] at h1 h2 E ⊢
      linarith only [htri, h1, h2,
        show 0 ≤ 2 * (1 + (d : ℝ) * overdampedLambda2 ν) * (|F s| + |G s|) * E by positivity,
        show 4 * (1 + (d : ℝ) * overdampedLambda2 ν) * (|F s| + |G s|) * E =
          (|F s| + |G s|) * (2 * E) + (d : ℝ) * overdampedLambda2 ν * (|F s| + |G s|) * (2 * E) +
          2 * (1 + (d : ℝ) * overdampedLambda2 ν) * (|F s| + |G s|) * E by ring]
  exact ⟨hbnd l₁ hl₁_pos (overdampedLambda1_lt_lambda2 hν2).le, hbnd l₂ hl₂_pos le_rfl⟩

private lemma overdamped_flow_setup {d : ℕ} (hd : 1 ≤ d) {B GBar nMin : ℝ}
    (hB : 0 ≤ B) (hGBar : GBar < 1 / (d : ℝ)) (hnMin : 0 < nMin) {F₀ G₀ F₀' G₀' : ℝ → ℝ}
    (hG₀_deriv : ∀ r ∈ Ici (0 : ℝ), HasDerivWithinAt G₀ (G₀' r) (Ici 0) r)
    (hbnd : ∀ r ∈ Ici (0 : ℝ), |r * F₀ r| ≤ B ∧ |r * G₀ r| ≤ B ∧ |F₀ r| ≤ B ∧ |G₀ r| ≤ B ∧
      G₀ r ≤ GBar ∧ |r * F₀' r| ≤ B ∧ |r * G₀' r| ≤ B)
    (hdens : ∀ x : EuclideanSpace ℝ (Fin d), nMin ≤ 1 - euclidDiv (radialField G₀) x) :
    ∃ ν₀ : ℝ, 2 < ν₀ ∧ ∀ {ν : ℝ}, ν₀ ≤ ν → ∃ (R : ℝ) (hR : 0 < R) (δ C : ℝ), 0 < δ ∧ 0 < C ∧
      (∀ r₀ ∈ Ici (0 : ℝ), ∀ t ∈ Ioi (-δ),
        (charState d ν R hR F₀ G₀ t r₀).1 ^ 2 + (charState d ν R hR F₀ G₀ t r₀).2.1 ^ 2 < R ^ 2 ∧
        0 < radonQ d ν R hR F₀ G₀ F₀' G₀' t r₀) ∧
      (∀ {F G F_r G_r r₀Inv : ℝ → ℝ → ℝ},
        (∀ t ∈ Ici (0 : ℝ), ∀ r ∈ Ici (0 : ℝ),
          HasDerivWithinAt (F t) (F_r t r) (Ici 0) r ∧
          HasDerivWithinAt (G t) (G_r t r) (Ici 0) r) →
        (∀ t ∈ Ici (0 : ℝ), ∀ r ∈ Ici (0 : ℝ), let r₀ := r₀Inv t r
          0 ≤ r₀ ∧ charRadius d ν R hR F₀ G₀ t r₀ = r ∧
          F t r = (charState d ν R hR F₀ G₀ t r₀).1 ∧ G t r = (charState d ν R hR F₀ G₀ t r₀).2.1 ∧
          r * F_r t r =
            radonP1 d ν R hR F₀ G₀ F₀' G₀' t r₀ / radonQ d ν R hR F₀ G₀ F₀' G₀' t r₀ ∧
          r * G_r t r =
            radonP2 d ν R hR F₀ G₀ F₀' G₀' t r₀ / radonQ d ν R hR F₀ G₀ F₀' G₀' t r₀) →
        ∀ t ∈ Ici (0 : ℝ), ∀ x : EuclideanSpace ℝ (Fin d), G t ‖x‖ < 1 / (d : ℝ) ∧
          0 < 1 - euclidDiv (radialField (d := d) (G t)) x ∧
          c1RadialDensity d (F t) (G t) x ≤
            C * Real.exp (-((ν - Real.sqrt (ν ^ 2 - 4)) / 2) * t)) := by
  obtain ⟨ν₁, _, hex_FG⟩ := exists_global_characteristicFG_overdamped hd hB hGBar
  obtain ⟨ν₂, _, _, M_F, M_G, _, C_int, _, _, hMF, hMG, _, _, hdec_FG⟩ :=
    overdamped_characteristicFG_decay hd hB hGBar
  obtain ⟨ν₃, _, c_Q, hν₃, _, hcQ, hQP_bnd⟩ := overdamped_blockLinear_bounds hd hB hGBar hnMin
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  refine ⟨max ν₁ (max ν₂ ν₃),
    by linarith only [hν₃, le_max_right ν₂ ν₃, le_max_right ν₁ (max ν₂ ν₃)], fun {ν} hν ↦ ?_⟩
  have hν₁_le : ν₁ ≤ ν := (le_max_left _ _).trans hν
  have hν₂_le : ν₂ ≤ ν := (le_max_left _ _).trans ((le_max_right _ _).trans hν)
  have hν₃_le : ν₃ ≤ ν := (le_max_right _ _).trans ((le_max_right _ _).trans hν)
  have hν3 : 3 ≤ ν := hν₃.trans hν₃_le; have hν2 : 2 < ν := by linarith only [hν3]
  obtain ⟨C₁, hC₁, hFG_d⟩ := hdec_FG hν₂_le; obtain ⟨C_P, hCP, hQP_d⟩ := hQP_bnd hν₃_le
  let R₀ : ℝ := Real.sqrt (M_F ^ 2 + M_G ^ 2) + 1; let R : ℝ := R₀ + 1
  have hR₀ : 0 ≤ R₀ := by dsimp [R₀]; positivity
  have hR₀R : R₀ < R := by dsimp [R]; linarith
  have hR : 0 < R := by linarith
  have hR₀_sq_lt : R₀ ^ 2 < R ^ 2 := by nlinarith
  have hsq_le_R₀ : ∀ a b : ℝ, |a| ≤ M_F → |b| ≤ M_G → a ^ 2 + b ^ 2 ≤ R₀ ^ 2 := fun a b ha hb ↦ by
    have ha2 : a ^ 2 ≤ M_F ^ 2 := by nlinarith only [ha, abs_nonneg a, sq_abs a, hMF]
    have hb2 : b ^ 2 ≤ M_G ^ 2 := by nlinarith only [hb, abs_nonneg b, sq_abs b, hMG]
    dsimp only [R₀]; nlinarith [Real.sq_sqrt (by positivity : 0 ≤ M_F ^ 2 + M_G ^ 2),
      Real.sqrt_nonneg (M_F ^ 2 + M_G ^ 2)]
  let C_r : ℝ := 8 * (2 * ((2 + overdampedLambda2 ν) * B + 1)) *
    Real.exp (8 * (4 * (1 + (d : ℝ) * overdampedLambda2 ν)) * (C₁ / overdampedLambda1 ν) + 1)
  have hCr_pos : 0 < C_r := by have := overdampedLambda2_pos hν2; dsimp [C_r]; positivity
  have hchar : ∀ r₀ ∈ Ici (0 : ℝ), ∀ t ∈ Ici (0 : ℝ),
      let cs := charState d ν R hR F₀ G₀ t r₀; let q := radonQ d ν R hR F₀ G₀ F₀' G₀' t r₀
      let p₁ := radonP1 d ν R hR F₀ G₀ F₀' G₀' t r₀; let p₂ := radonP2 d ν R hR F₀ G₀ F₀' G₀' t r₀
      cs.1 ^ 2 + cs.2.1 ^ 2 ≤ R₀ ^ 2 ∧ cs.2.1 < 1 / (d : ℝ) ∧ cs.2.2 ≤ C_int ∧
      |cs.1| + |cs.2.1| ≤ C₁ * Real.exp (-overdampedLambda1 ν * t) ∧
      |r₀ * cs.1| + |r₀ * cs.2.1| ≤ C_r * Real.exp (-overdampedLambda1 ν * t) ∧
      c_Q ≤ q ∧ |p₁| + |p₂| ≤ C_P * Real.exp (-overdampedLambda1 ν * t) ∧
      0 < 1 - (d : ℝ) * cs.2.1 - p₂ / q := by
    intro r₀ hr₀; obtain ⟨hrF₀, hrG₀, hF₀_b, hG₀_b, hG₀_bar, hF'₀_b, hG'₀_b⟩ := hbnd r₀ hr₀
    obtain ⟨Fc, Gc, hFc0, hGc0, _, _, hFGc⟩ := hex_FG hν₁_le hF₀_b hG₀_b hG₀_bar
    have hsqc : ∀ s ∈ Ici (0 : ℝ), Fc s ^ 2 + Gc s ^ 2 ≤ R₀ ^ 2 := fun s hs ↦
      hsq_le_R₀ _ _ (hFG_d hFGc (by rwa [hFc0]) (by rwa [hGc0]) (by rwa [hGc0]) s hs).2.2.1
        (hFG_d hFGc (by rwa [hFc0]) (by rwa [hGc0]) (by rwa [hGc0]) s hs).2.2.2.1
    let Ft : ℝ → ℝ := fun s ↦ (charState d ν R hR F₀ G₀ s r₀).1
    let Gt : ℝ → ℝ := fun s ↦ (charState d ν R hR F₀ G₀ s r₀).2.1
    let intFt : ℝ → ℝ := fun s ↦ (charState d ν R hR F₀ G₀ s r₀).2.2
    let Qr : ℝ → ℝ := fun s ↦ radonQ d ν R hR F₀ G₀ F₀' G₀' s r₀
    let P₂r : ℝ → ℝ := fun s ↦ radonP2 d ν R hR F₀ G₀ F₀' G₀' s r₀
    have hFt_eq : Ft = fun s ↦ (smoothPlasmaFlow d ν R hR (F₀ r₀, G₀ r₀, 0) s).1 :=
      funext fun s ↦ congrArg Prod.fst (charState_apply ..)
    have hGt_eq : Gt = fun s ↦ (smoothPlasmaFlow d ν R hR (F₀ r₀, G₀ r₀, 0) s).2.1 :=
      funext fun s ↦ congrArg (fun p ↦ p.2.1) (charState_apply ..)
    have hintFt_eq : intFt = fun s ↦ (smoothPlasmaFlow d ν R hR (F₀ r₀, G₀ r₀, 0) s).2.2 :=
      funext fun s ↦ congrArg (fun p ↦ p.2.2) (charState_apply ..)
    have hball_r₀ : ∀ s ∈ Ici (0 : ℝ), Ft s ^ 2 + Gt s ^ 2 ≤ R₀ ^ 2 := fun s hs ↦ by
      have h := isCharacteristicFG_eq_smoothPlasmaFlow hR ordConnected_Ici
        (le_rfl : (0 : ℝ) ∈ Ici 0) hFGc (fun τ hτ ↦ (hsqc τ hτ).trans hR₀_sq_lt.le) s hs
      simp only [hFc0, hGc0] at h
      rw [hFt_eq, hGt_eq]; dsimp only; rw [← h.1, ← h.2]; exact hsqc s hs
    have hflow_fg := smoothPlasmaFlow_isCharacteristicFG hR
      (z₀ := (F₀ r₀, G₀ r₀, 0)) (J := Ici 0) fun s hs ↦ by
        have hb := (hball_r₀ s hs).trans hR₀_sq_lt.le; rwa [hFt_eq, hGt_eq] at hb
    have hFGt : IsCharacteristicFG d ν Ft Gt (Ici 0) := by rw [hFt_eq, hGt_eq]; exact hflow_fg.1
    have hintFt : ∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt intFt (Ft s) (Ici 0) s := by
      rw [hintFt_eq, hFt_eq]; exact hflow_fg.2
    have h0_val : intFt 0 = 0 ∧ Ft 0 = F₀ r₀ ∧ Gt 0 = G₀ r₀ := by
      simp [intFt, Ft, Gt, charState_apply, smoothPlasmaFlow_zero]
    obtain ⟨hintFt0, hFt0, hGt0⟩ := h0_val
    obtain ⟨hQP, hQ0, hP0⟩ := variational_isBlockLinearSolOn hR (F₀ := F₀) (G₀ := G₀)
      (F₀' := F₀') (G₀' := G₀') (J := Ici 0) (r₀ := r₀)
      fun s hs ↦ (hball_r₀ s hs).trans_lt hR₀_sq_lt
    obtain ⟨H, Z, hHZ, hH0, hZ0, _, _⟩ := blockLinear_to_isHillSol ordConnected_Ici
      (le_rfl : (0 : ℝ) ∈ Ici 0) hFGt hintFt hintFt0 hQP hQ0 hP0
    have hn₀ : nMin ≤ 1 - (d : ℝ) * Gt 0 - r₀ * G₀' r₀ := by
      let x₀ : EuclideanSpace ℝ (Fin d) := r₀ • EuclideanSpace.single ⟨0, hd⟩ 1
      have hdiv := (radialField_Ici_bounds hG₀_deriv x₀).1
      rw [show ‖x₀‖ = r₀ by simp [x₀, norm_smul, Real.norm_of_nonneg (hr₀ : 0 ≤ r₀)]] at hdiv
      rw [hGt0]; linarith only [hdens x₀, hdiv]
    have hQP_est := hQP_d hFGt hintFt hintFt0 hHZ hQP hQ0 hP0
      (by rwa [hFt0]) (by rwa [hGt0]) (by rwa [hGt0]) hF'₀_b hG'₀_b hH0 hZ0
    intro t ht
    have hFG_t := hFG_d hFGt (by rwa [hFt0]) (by rwa [hGt0]) (by rwa [hGt0]) t ht
    have hintFt_le : intFt t ≤ C_int := by
      have hFt_c : ContinuousOn Ft (Ici 0) := fun s hs ↦ (hFGt s hs).1.continuousWithinAt
      have hftc := integral_eq_sub_of_hasDerivWithinAt_on ordConnected_Ici
        (le_rfl : (0 : ℝ) ∈ Ici 0) ht ht hintFt hFt_c
      rw [hintFt0, sub_zero] at hftc
      have hle := integral_mono_Ici hFt_c hFt_c.abs le_rfl ht fun τ _ ↦ le_abs_self _
      linarith only [hftc, hle, hFG_t.2.2.2.2.2.1]
    have hrFG_dec : |r₀ * Ft t| + |r₀ * Gt t| ≤ C_r * Real.exp (-overdampedLambda1 ν * t) :=
      overdamped_weighted_FG_decay hν3 hB hC₁ hFGt (by rwa [hFt0]) (by rwa [hGt0])
        (fun s hs ↦
          (hFG_d hFGt (by rwa [hFt0]) (by rwa [hGt0]) (by rwa [hGt0]) s hs).2.2.2.2.2.2) ht
    have hQt_lo : c_Q ≤ Qr t := (hQP_est t ht).2.1 hn₀
    have hQt_pos : 0 < Qr t := lt_of_lt_of_le hcQ hQt_lo
    have hdens_pos : 0 < 1 - (d : ℝ) * Gt t - P₂r t / Qr t := by
      have hex := blockLinear_upper_exact_formula hd hFGt
        (by rw [hGt0]; exact hG₀_bar.trans_lt hGBar) hQP hQ0 hP0 ht
      have hA : 0 < 1 - (d : ℝ) * Gt 0 := sub_pos.mpr
        ((lt_div_iff₀' hd_pos).mp (by rw [hGt0]; exact hG₀_bar.trans_lt hGBar))
      have hBt : 0 < 1 - (d : ℝ) * Gt t := sub_pos.mpr ((lt_div_iff₀' hd_pos).mp hFG_t.2.1)
      have hQ_sub : Qr t - P₂r t / (1 - (d : ℝ) * Gt t) =
          (1 - (d : ℝ) * Gt 0 - r₀ * G₀' r₀) / (1 - (d : ℝ) * Gt 0) := by
        simpa [Qr, P₂r, uvMatrix_apply] using sub_eq_iff_eq_add.mpr hex
      rw [show 1 - (d : ℝ) * Gt t - P₂r t / Qr t =
          (Qr t - P₂r t / (1 - (d : ℝ) * Gt t)) * ((1 - (d : ℝ) * Gt t) / Qr t) by
            field_simp [hBt.ne', hQt_pos.ne'], hQ_sub]
      exact mul_pos (div_pos (lt_of_lt_of_le hnMin hn₀) hA) (div_pos hBt hQt_pos)
    exact ⟨hball_r₀ t ht, hFG_t.2.1, hintFt_le, hFG_t.2.2.2.2.2.2, hrFG_dec, hQt_lo,
      (hQP_est t ht).2.2, hdens_pos⟩
  obtain ⟨δ, hδ, hleft⟩ := extend_ball_and_radonQ_left (d := d) (ν := ν) hR hR₀ hR₀R hB
    (fun r₀ hr₀ ↦ by
      simpa [charState_apply, smoothPlasmaFlow_zero] using (hchar r₀ hr₀ 0 le_rfl).1)
    (fun r₀ hr₀ ↦ ⟨(hbnd r₀ hr₀).2.2.2.2.2.1, (hbnd r₀ hr₀).2.2.2.2.2.2⟩)
  let C : ℝ := Real.exp C_int * C_r + C₁ + C_P / c_Q
  refine ⟨R, hR, δ, C, hδ, by dsimp [C]; positivity, fun r₀ hr₀ t ht ↦ ?_,
    fun {F G F_r G_r r₀Inv} hderiv hcorr t ht x ↦ ?_⟩
  · rcases le_or_gt 0 t with ht0 | ht0
    · exact ⟨(hchar r₀ hr₀ t ht0).1.trans_lt hR₀_sq_lt,
        lt_of_lt_of_le hcQ (hchar r₀ hr₀ t ht0).2.2.2.2.2.1⟩
    · exact hleft r₀ hr₀ t ⟨le_of_lt ht, ht0.le⟩
  · set r : ℝ := ‖x‖; set r₀ : ℝ := r₀Inv t r
    obtain ⟨hr₀, hrad, hF_eq, hG_eq, hFr_eq, hGr_eq⟩ := hcorr t ht r (norm_nonneg x)
    obtain ⟨_, hGt, hintF_le, hFG_exp, hrFG_exp, hQt_lo, hPt_exp, hdens_pos⟩ := hchar r₀ hr₀ t ht
    have hQt_pos : 0 < radonQ d ν R hR F₀ G₀ F₀' G₀' t r₀ := lt_of_lt_of_le hcQ hQt_lo
    obtain ⟨hdivG, hDG⟩ := radialField_Ici_bounds (fun s hs ↦ (hderiv t ht s hs).2) x
    have hDF := (radialField_Ici_bounds (fun s hs ↦ (hderiv t ht s hs).1) x).2
    refine ⟨hG_eq.symm ▸ hGt, by
      dsimp only [r₀, r] at hdens_pos hG_eq hGr_eq; rw [hG_eq, hGr_eq] at hdivG
      linarith only [hdens_pos, hdivG], ?_⟩
    have hVE_le : ‖radialField (d := d) (F t) x‖ + ‖radialField (d := d) (G t) x‖ ≤
        Real.exp C_int * C_r * Real.exp (-overdampedLambda1 ν * t) := by
      have hn : ∀ H : ℝ → ℝ, ∀ v : ℝ, H r = v → ‖radialField (d := d) H x‖ =
          Real.exp (charState d ν R hR F₀ G₀ t r₀).2.2 * |r₀ * v| := fun H v hv ↦ by
        rw [radialField_apply, norm_smul, Real.norm_eq_abs]; change |H r| * r = _
        rw [hv, ← hrad, charRadius_apply, abs_mul, abs_of_nonneg hr₀]; ring
      rw [hn (F t) _ hF_eq, hn (G t) _ hG_eq, ← mul_add, mul_assoc]
      exact mul_le_mul (Real.exp_le_exp.mpr hintF_le) hrFG_exp (by positivity) (Real.exp_pos _).le
    have hP_div : |r * F_r t r| + |r * G_r t r| ≤
        (C_P / c_Q) * Real.exp (-overdampedLambda1 ν * t) := by
      rw [hFr_eq, hGr_eq, abs_div, abs_div, abs_of_pos hQt_pos, ← add_div]
      exact (div_le_div₀ (by positivity) hPt_exp hcQ hQt_lo).trans_eq (by ring)
    rw [c1RadialDensity_def]; change _ ≤ C * Real.exp (-overdampedLambda1 ν * t)
    dsimp only [r₀, r] at hF_eq hG_eq hFG_exp hP_div; rw [hF_eq] at hDF; rw [hG_eq] at hDG
    dsimp only [C]
    linarith only [hVE_le, hDF, hDG, hFG_exp, hP_div,
      show (Real.exp C_int * C_r + C₁ + C_P / c_Q) * Real.exp (-overdampedLambda1 ν * t) =
        Real.exp C_int * C_r * Real.exp (-overdampedLambda1 ν * t) +
        C₁ * Real.exp (-overdampedLambda1 ν * t) +
        (C_P / c_Q) * Real.exp (-overdampedLambda1 ν * t) by ring]

/-- **Theorem 3 (large-friction global `C¹` smoothness and exponential decay)**: for any spatial
dimension `1 ≤ d` and radial `C¹` initial profiles `(F₀, G₀)` on `[0, ∞)` with uniformly bounded
`C¹` radial fields `(V₀, E₀)`, subcritical initial electric profile `G₀ r ≤ GBar < 1 / d`, and
uniformly positive initial density `1 - div E₀ ≥ nMin > 0`, there exists `ν₀ > 2` such that for
every `ν ≥ ν₀` there is a global full-space `C¹` radial solution `(V, E)` of the reduced
cold-plasma PDE system on `[0, ∞) × ℝ^d` preserving `G(t, ‖x‖) < 1 / d`, positive density
`1 - div E(t, x) > 0`, and full `C¹` exponential decay at rate `(ν - √(ν^2 - 4)) / 2`. -/
theorem theorem3_largeFriction_global {d : ℕ} (hd : 1 ≤ d) {B GBar nMin : ℝ}
    (hB : 0 ≤ B) (hGBar : GBar < 1 / (d : ℝ)) (hnMin : 0 < nMin) {F₀ G₀ F₀' G₀' : ℝ → ℝ}
    (hF₀_deriv : ∀ r ∈ Ici (0 : ℝ), HasDerivWithinAt F₀ (F₀' r) (Ici 0) r)
    (hG₀_deriv : ∀ r ∈ Ici (0 : ℝ), HasDerivWithinAt G₀ (G₀' r) (Ici 0) r)
    (hF₀'_cont : ContinuousOn F₀' (Ici 0)) (hG₀'_cont : ContinuousOn G₀' (Ici 0))
    (hbnd : ∀ r ∈ Ici (0 : ℝ), |r * F₀ r| ≤ B ∧ |r * G₀ r| ≤ B ∧ |F₀ r| ≤ B ∧ |G₀ r| ≤ B ∧
      G₀ r ≤ GBar ∧ |r * F₀' r| ≤ B ∧ |r * G₀' r| ≤ B)
    (hdens : ∀ x : EuclideanSpace ℝ (Fin d), nMin ≤ 1 - euclidDiv (radialField G₀) x) :
    ∃ ν₀ : ℝ, 2 < ν₀ ∧ ∀ {ν : ℝ}, ν₀ ≤ ν → ∃ C > 0, ∃ F G F_r G_r : ℝ → ℝ → ℝ,
      let V := fun t ↦ radialField (d := d) (F t); let E := fun t ↦ radialField (d := d) (G t)
      ((∀ r ∈ Ici (0 : ℝ), F 0 r = F₀ r ∧ G 0 r = G₀ r) ∧
        V 0 = radialField (d := d) F₀ ∧ E 0 = radialField (d := d) G₀) ∧
      IsRadialColdPlasmaSol d ν F G F_r G_r (Ici 0) (Ioi 0) ∧
      IsColdPlasmaSol ν V E (Ici 0) Set.univ ∧
      (∀ t ∈ Ici (0 : ℝ), ContDiff ℝ 1 (V t) ∧ ContDiff ℝ 1 (E t)) ∧
      ∀ t ∈ Ici (0 : ℝ), ∀ x : EuclideanSpace ℝ (Fin d), G t ‖x‖ < 1 / (d : ℝ) ∧
        0 < 1 - euclidDiv (E t) x ∧
        c1RadialDensity d (F t) (G t) x ≤
          C * Real.exp (-((ν - Real.sqrt (ν ^ 2 - 4)) / 2) * t) := by
  obtain ⟨ν₀, hν₀, hsetup⟩ := overdamped_flow_setup hd hB hGBar hnMin hG₀_deriv hbnd hdens
  refine ⟨ν₀, hν₀, fun {ν} hν ↦ ?_⟩
  obtain ⟨R, hR, δ, C, hδ, hC, hflow, hest⟩ := hsetup hν
  obtain ⟨F, G, F_r, G_r, _, h0, hradSol, hcpSol, hcd, hderiv, hcorr⟩ :=
    exists_radialColdPlasmaSol_of_flow (d := d) (ν := ν) (I := Ici 0) hR isOpen_Ioi
      ordConnected_Ioi (by simp [hδ]) (fun t (ht : (0 : ℝ) ≤ t) ↦ show -δ < t by linarith)
      hF₀_deriv hF₀'_cont hG₀_deriv hG₀'_cont
      (fun r₀ hr₀ t ht ↦ (hflow r₀ hr₀ t ht).1) (fun r₀ hr₀ t ht ↦ (hflow r₀ hr₀ t ht).2)
  exact ⟨C, hC, F, G, F_r, G_r, h0, hradSol, hcpSol, hcd, hest hderiv hcorr⟩

/-- **Euler–Poisson reformulation of Theorem 3**: under `C²` radial initial profiles `(F₀, G₀)` on
`[0, ∞)` satisfying the same uniform `C¹` field bounds, subcriticality `G₀ r ≤ GBar < 1 / d`, and
positive initial density `1 - div E₀ ≥ nMin > 0`, for every sufficiently large friction `ν ≥ ν₀`
there exists a global classical full-space solution `(n, V, ∇Φ) = (1 - div E, V, -E)` of the
repulsive Euler–Poisson system on `[0, ∞) × ℝ^d` with strictly positive density and full `C¹`
exponential decay at rate `(ν - √(ν^2 - 4)) / 2`. -/
theorem theorem3_largeFriction_eulerPoisson {d : ℕ} (hd : 1 ≤ d) {B GBar nMin : ℝ}
    (hB : 0 ≤ B) (hGBar : GBar < 1 / (d : ℝ)) (hnMin : 0 < nMin)
    {F₀ G₀ F₀' G₀' F₀'' G₀'' : ℝ → ℝ}
    (hF₀_deriv : ∀ r ∈ Ici (0 : ℝ), HasDerivWithinAt F₀ (F₀' r) (Ici 0) r)
    (hF₀'_deriv : ∀ r ∈ Ici (0 : ℝ), HasDerivWithinAt F₀' (F₀'' r) (Ici 0) r)
    (hF₀''_cont : ContinuousOn F₀'' (Ici 0))
    (hG₀_deriv : ∀ r ∈ Ici (0 : ℝ), HasDerivWithinAt G₀ (G₀' r) (Ici 0) r)
    (hG₀'_deriv : ∀ r ∈ Ici (0 : ℝ), HasDerivWithinAt G₀' (G₀'' r) (Ici 0) r)
    (hG₀''_cont : ContinuousOn G₀'' (Ici 0))
    (hbnd : ∀ r ∈ Ici (0 : ℝ), |r * F₀ r| ≤ B ∧ |r * G₀ r| ≤ B ∧ |F₀ r| ≤ B ∧ |G₀ r| ≤ B ∧
      G₀ r ≤ GBar ∧ |r * F₀' r| ≤ B ∧ |r * G₀' r| ≤ B)
    (hdens : ∀ x : EuclideanSpace ℝ (Fin d), nMin ≤ 1 - euclidDiv (radialField G₀) x) :
    ∃ ν₀ : ℝ, 2 < ν₀ ∧ ∀ {ν : ℝ}, ν₀ ≤ ν → ∃ C > 0, ∃ F G F_r G_r : ℝ → ℝ → ℝ,
      let V := fun t ↦ radialField (d := d) (F t); let E := fun t ↦ radialField (d := d) (G t)
      ((∀ r ∈ Ici (0 : ℝ), F 0 r = F₀ r ∧ G 0 r = G₀ r) ∧
        V 0 = radialField (d := d) F₀ ∧ E 0 = radialField (d := d) G₀) ∧
      IsRadialColdPlasmaSol d ν F G F_r G_r (Ici 0) (Ioi 0) ∧
      IsColdPlasmaSol ν V E (Ici 0) Set.univ ∧
      IsEulerPoissonSol ν (fun t x ↦ 1 - euclidDiv (E t) x) V
        (fun t ↦ radialPotential (d := d) (G t)) (fun t x ↦ -E t x) (Ici 0) Set.univ ∧
      (∀ t ∈ Ici (0 : ℝ), ContDiff ℝ 1 (V t) ∧ ContDiff ℝ 1 (E t)) ∧
      ∀ t ∈ Ici (0 : ℝ), ∀ x : EuclideanSpace ℝ (Fin d), G t ‖x‖ < 1 / (d : ℝ) ∧
        0 < 1 - euclidDiv (E t) x ∧
        c1RadialDensity d (F t) (G t) x ≤
          C * Real.exp (-((ν - Real.sqrt (ν ^ 2 - 4)) / 2) * t) := by
  obtain ⟨ν₀, hν₀, hsetup⟩ := overdamped_flow_setup hd hB hGBar hnMin hG₀_deriv hbnd hdens
  refine ⟨ν₀, hν₀, fun {ν} hν ↦ ?_⟩
  obtain ⟨R, hR, δ, C, hδ, hC, hflow, hest⟩ := hsetup hν
  obtain ⟨F, G, F_r, G_r, _, h0, hradSol, hcpSol, hEP, _, _, hcd, hderiv, hcorr⟩ :=
    exists_eulerPoissonSol_of_flow (d := d) (ν := ν) (I := Ici 0) hR isOpen_Ioi
      ordConnected_Ioi (by simp [hδ]) (fun t (ht : (0 : ℝ) ≤ t) ↦ show -δ < t by linarith)
      hF₀_deriv hF₀'_deriv hF₀''_cont hG₀_deriv hG₀'_deriv hG₀''_cont
      (fun r₀ hr₀ t ht ↦ (hflow r₀ hr₀ t ht).1) (fun r₀ hr₀ t ht ↦ (hflow r₀ hr₀ t ht).2)
  exact ⟨C, hC, F, G, F_r, G_r, h0, hradSol, hcpSol, hEP, hcd, hest hderiv hcorr⟩

end Theorem3

end Papers.arxiv_2301_00782

end
