module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hector Carmenate, Paul Bosch, Juan E.
   Nápoles, José M. Sigarreta, "Generalized Bernoulli Differential Equation", arXiv:2307.15755
   (v1), https://arxiv.org/abs/2307.15755. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.IntegralEquation.Compact
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2307_15755.GenLocalCalculus

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Generalized Local Fractional Integral Operator, Adjoint, Compactness, and Linear ODE

Formalizes the generalized local fractional integral operator $J_{T, a}^\alpha$ with positive
continuous kernel $T(t, \alpha)$, its interval-integrability and continuity properties, the two
fundamental theorems of calculus linking $G_T^\alpha$ and $J_{T, a}^\alpha$ (together with the
Khalil conformable specialization), algebraic/order properties on intervals, the $L^2[a, b]$
adjoint operator $A_{T, a, b}^\alpha$, Hilbert–Schmidt norm estimates and compactness on
$L^2[a, b]$, and the explicit integrating-factor solution of the first-order linear fractional
differential equation for `arXiv:2307.15755v1`.

## Main declarations

* `genLocalIntegral`, `genLocalIntegral_def`, `genLocalIntegral_apply`, `genLocalIntegral_self`,
  `intervalIntegrable_div_kernel_of_locallyIntegrableOn`, `continuousOn_genLocalIntegral`:
  the generalized fractional integral $J_{T, a}^\alpha f(t) = \int_a^t (f(\omega) / T(\omega,
  \alpha))\,d\omega$, interval integrability, and continuity on intervals.
* `genLocalIntegral_of_hasGenLocalDerivWithinAt`, `genLocalIntegral_genLocalDerivWithin`,
  `hasGenLocalDerivWithinAt_genLocalIntegral`, `genLocalDerivWithin_genLocalIntegral`,
  `hasConformableDerivAt_genLocalIntegral_khalilKernel`:
  both directions of the generalized fundamental theorem of calculus for $0 < \alpha \le 1$ and
  specialization to `khalilKernel`.
* `genLocalIntegral_linear_comb`, `genLocalIntegral_mono`, `abs_genLocalIntegral_le`,
  `integral_div_kernel_eq_sub`, `genLocalIntegral_sub_genLocalIntegral`:
  linearity, monotonicity, triangle inequality, and interval additivity.
* `iccMeasure`, `L2Icc`, `genLocalKernel`, `genLocalAdjointKernel`, `genLocalIntegralL2`,
  `genLocalAdjointL2`, `coeFn_genLocalIntegralL2`, `coeFn_genLocalAdjointL2`,
  `adjoint_genLocalIntegralL2`, `inner_genLocalIntegralL2_eq`,
  `inner_genLocalIntegralL2_integral_eq`, `isCompactOperator_genLocalIntegralL2`,
  `double_integral_sq_genLocalKernel_le`, `hilbertSchmidtNorm_genLocalIntegralL2_le`,
  `norm_genLocalIntegralL2_le`:
  realization of $J_{T, a}^\alpha$ and $A_{T, a, b}^\alpha$ as Hilbert–Schmidt integral
  operators on $L^2([a, b])$, their exact adjoint relation, Hilbert–Schmidt norm bound, and
  compactness.
* `linearGenSol`, `linearGenSol_self`, `hasGenLocalDerivWithinAt_linearGenSol`,
  `genLocalDerivWithin_linearGenSol`, `eqOn_linearGenSol_of_hasGenLocalDerivWithinAt`,
  `linearGenSol_eq_iff`, `eqOn_linearGenSol_of_genLocalDerivWithin`:
  closed-form general solution and uniqueness for $G_T^\alpha y + p(t) y = q(t)$ on an interval.

## Source correspondence

* `main.tex` (`arXiv:2307.15755v1`, Section 2, lines 237–387):
  * Lines 239–243: `genLocalIntegral`, `intervalIntegrable_div_kernel_of_locallyIntegrableOn`,
    `continuousOn_genLocalIntegral`.
  * `\label{p:fundamental}` (lines 248–255): `genLocalIntegral_of_hasGenLocalDerivWithinAt`,
    `genLocalIntegral_genLocalDerivWithin`.
  * `\label{p:inverse}` (lines 258–278): `hasGenLocalDerivWithinAt_genLocalIntegral`,
    `genLocalDerivWithin_genLocalIntegral`, `hasConformableDerivAt_genLocalIntegral_khalilKernel`,
    `conformableDeriv_genLocalIntegral_khalilKernel`.
  * `\label{t:pos}` (lines 284–298): `genLocalIntegral_linear_comb`, `genLocalIntegral_mono`,
    `abs_genLocalIntegral_le`, `integral_div_kernel_eq_sub`,
    `genLocalIntegral_sub_genLocalIntegral`.
  * `\label{p:adjoint}` (lines 307–339): `genLocalAdjointKernel`, `genLocalAdjointL2`,
    `coeFn_genLocalIntegralL2`, `coeFn_genLocalAdjointL2`, `adjoint_genLocalIntegralL2`,
    `inner_genLocalIntegralL2_eq`, `inner_genLocalIntegralL2_integral_eq`.
  * `\label{p:HS}` (lines 343–373): `genLocalKernel`, `genLocalIntegralL2`,
    `double_integral_sq_genLocalKernel_le`, `hilbertSchmidtNorm_genLocalIntegralL2_le`,
    `norm_genLocalIntegralL2_le`, `isCompactOperator_genLocalIntegralL2`.
  * `\label{eq:lineargen}`–`\label{eq:solgen}` (lines 376–386): `linearGenSol`,
    `hasGenLocalDerivWithinAt_linearGenSol`, `genLocalDerivWithin_linearGenSol`,
    `eqOn_linearGenSol_of_hasGenLocalDerivWithinAt`, `linearGenSol_eq_iff`,
    `eqOn_linearGenSol_of_genLocalDerivWithin`.

## Notes

* In `main.tex` (`arXiv:2307.15755v1`, `\label{t:pos}` part (4),
  line 297), the final expression is printed as `= J_{T,a}^\alpha f(t)(b)` with a duplicated
  `(t)` before `(b)`. The intended mathematical expression is `J_{T,a}^\alpha f(b)`, formalized
  in `integral_div_kernel_eq_sub` and `genLocalIntegral_sub_genLocalIntegral`.
-/

@[expose] public section

namespace Papers.arxiv_2307_15755

open Filter MeasureTheory Set
open scoped InnerProductSpace Interval Topology

/-! ### 1. Generalized Fractional Integral Operator -/

section Defs

/-- Generalized fractional integral operator `J_{T, a}^α f t = ∫ ω in a..t, f ω / T ω α`. -/
noncomputable def genLocalIntegral (T : ℝ → ℝ → ℝ) (α a : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ ω in a..t, f ω / T ω α

/-- Definitional unfolding formula for `genLocalIntegral`. -/
theorem genLocalIntegral_def (T : ℝ → ℝ → ℝ) (α a : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    genLocalIntegral T α a f t = ∫ ω in a..t, f ω / T ω α := rfl

/-- Pointwise evaluation formula for `genLocalIntegral`. -/
@[simp, grind =]
theorem genLocalIntegral_apply (T : ℝ → ℝ → ℝ) (α a : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    genLocalIntegral T α a f t = ∫ ω in a..t, f ω / T ω α := rfl

/-- Evaluating `genLocalIntegral T α a f` at the basepoint `a` yields `0`. -/
theorem genLocalIntegral_self (T : ℝ → ℝ → ℝ) (α a : ℝ) (f : ℝ → ℝ) :
    genLocalIntegral T α a f a = 0 := by
  simp [genLocalIntegral_apply]

/-- A locally integrable function `f` divided by a continuous nonvanishing kernel `T · α` on an
interval `I` is interval integrable between any two points `a, t ∈ I`. -/
theorem intervalIntegrable_div_kernel_of_locallyIntegrableOn {T : ℝ → ℝ → ℝ} {α a t : ℝ}
    {f : ℝ → ℝ} {I : Set ℝ} (hI : I.OrdConnected) (ha : a ∈ I) (ht : t ∈ I)
    (hf : LocallyIntegrableOn f I volume) (hTcont : ContinuousOn (fun ω ↦ T ω α) I)
    (hTne : ∀ ω ∈ I, T ω α ≠ 0) :
    IntervalIntegrable (fun ω ↦ f ω / T ω α) volume a t := by
  have hsub : [[a, t]] ⊆ I := hI.uIcc_subset ha ht
  have hf_int : IntervalIntegrable f volume a t :=
    ((hf.mono_set hsub).integrableOn_isCompact isCompact_uIcc).intervalIntegrable
  have hTinv : ContinuousOn (fun ω ↦ (T ω α)⁻¹) [[a, t]] :=
    (hTcont.inv₀ hTne).mono hsub
  simpa only [div_eq_mul_inv] using hf_int.mul_continuousOn hTinv

/-- A continuous function `f` divided by a continuous nonvanishing kernel `T · α` on an interval
`I` is interval integrable between any two points `a, t ∈ I`. -/
theorem intervalIntegrable_div_kernel_of_continuousOn {T : ℝ → ℝ → ℝ} {α a t : ℝ}
    {f : ℝ → ℝ} {I : Set ℝ} (hI : I.OrdConnected) (ha : a ∈ I) (ht : t ∈ I)
    (hf : ContinuousOn f I) (hTcont : ContinuousOn (fun ω ↦ T ω α) I)
    (hTne : ∀ ω ∈ I, T ω α ≠ 0) :
    IntervalIntegrable (fun ω ↦ f ω / T ω α) volume a t :=
  intervalIntegrable_div_kernel_of_locallyIntegrableOn hI ha ht
    (hf.locallyIntegrableOn hI.measurableSet) hTcont hTne

private lemma ordConnected_nontrivial_dichotomy {I : Set ℝ} {t : ℝ} (hIn : I.Nontrivial) :
    (∃ r ∈ I, ∃ s ∈ I, r < t ∧ t < s) ∨
      ((∃ s ∈ I, t < s) ∧ I ⊆ Set.Ici t) ∨
      ((∃ r ∈ I, r < t) ∧ I ⊆ Set.Iic t) := by
  by_cases hlt : ∃ r ∈ I, r < t
  · by_cases hgt : ∃ s ∈ I, t < s
    · obtain ⟨r, hr, hrt⟩ := hlt
      obtain ⟨s, hs, hts⟩ := hgt
      exact Or.inl ⟨r, hr, s, hs, hrt, hts⟩
    · refine Or.inr (Or.inr ⟨hlt, fun y hy ↦ le_of_not_gt fun hty ↦ hgt ⟨y, hy, hty⟩⟩)
  · obtain ⟨u, hu, hut⟩ := hIn.exists_ne t
    have htu : t < u := lt_of_le_of_ne (le_of_not_gt fun hut' ↦ hlt ⟨u, hu, hut'⟩) hut.symm
    exact Or.inr (Or.inl ⟨⟨u, hu, htu⟩, fun y hy ↦ le_of_not_gt fun hyt ↦ hlt ⟨y, hy, hyt⟩⟩)

/-- If `f` is locally integrable on an interval `I` and `T · α` is continuous and nonvanishing on
`I`, then `genLocalIntegral T α a f` is continuous on `I`. -/
theorem continuousOn_genLocalIntegral {T : ℝ → ℝ → ℝ} {α a : ℝ} {f : ℝ → ℝ} {I : Set ℝ}
    (hI : I.OrdConnected) (ha : a ∈ I) (hf : LocallyIntegrableOn f I volume)
    (hTcont : ContinuousOn (fun ω ↦ T ω α) I) (hTne : ∀ ω ∈ I, T ω α ≠ 0) :
    ContinuousOn (genLocalIntegral T α a f) I := by
  intro x hx
  by_cases hIn : I.Nontrivial
  · rcases ordConnected_nontrivial_dichotomy hIn (t := x) with
        ⟨r, hr, s, hs, hrx, hxs⟩ | ⟨⟨s, hs, hxs⟩, hsub_ici⟩ | ⟨⟨r, hr, hrx⟩, hsub_iic⟩
    · have hint : IntervalIntegrable (fun ω ↦ f ω / T ω α) volume (min a r) (max a s) :=
        intervalIntegrable_div_kernel_of_locallyIntegrableOn hI
          (min_rec' (· ∈ I) ha hr) (max_rec' (· ∈ I) ha hs) hf hTcont hTne
      have hprim := intervalIntegral.continuousWithinAt_primitive (measure_singleton x) hint
      exact (hprim.continuousAt (Icc_mem_nhds hrx hxs)).continuousWithinAt
    · have hint : IntervalIntegrable (fun ω ↦ f ω / T ω α) volume (min a x) (max a s) :=
        intervalIntegrable_div_kernel_of_locallyIntegrableOn hI
          (min_rec' (· ∈ I) ha hx) (max_rec' (· ∈ I) ha hs) hf hTcont hTne
      have hprim := intervalIntegral.continuousWithinAt_primitive (measure_singleton x) hint
      have hnhds : 𝓝[I] x ≤ 𝓝[Set.Icc x s] x :=
        (nhdsWithin_mono x hsub_ici).trans (nhdsWithin_le_iff.mpr (Icc_mem_nhdsGE hxs))
      exact hprim.mono_left hnhds
    · have hint : IntervalIntegrable (fun ω ↦ f ω / T ω α) volume (min a r) (max a x) :=
        intervalIntegrable_div_kernel_of_locallyIntegrableOn hI
          (min_rec' (· ∈ I) ha hr) (max_rec' (· ∈ I) ha hx) hf hTcont hTne
      have hprim := intervalIntegral.continuousWithinAt_primitive (measure_singleton x) hint
      have hnhds : 𝓝[I] x ≤ 𝓝[Set.Icc r x] x :=
        (nhdsWithin_mono x hsub_iic).trans (nhdsWithin_le_iff.mpr (Icc_mem_nhdsLE hrx))
      exact hprim.mono_left hnhds
  · rw [Set.not_nontrivial_iff] at hIn
    exact continuousWithinAt_singleton.mono (fun y hy ↦ Set.mem_singleton_iff.mpr (hIn hy hx))

end Defs

/-! ### 2. Generalized Fundamental Theorems of Calculus -/

section FundamentalTheorems

/-- Generalized fundamental theorem of calculus (evaluation from `HasGenLocalDerivWithinAt`):
if `0 < α ≤ 1`, `T · α` is positive and continuous on `I`, `f` has generalized local derivative
`g ω` within `I` at every `ω ∈ I`, and `g` is locally integrable on `I`, then
`genLocalIntegral T α a g t = f t - f a`. -/
theorem genLocalIntegral_of_hasGenLocalDerivWithinAt {T : ℝ → ℝ → ℝ} {α a t : ℝ}
    {f g : ℝ → ℝ} {I : Set ℝ} (hI : I.OrdConnected) (ha : a ∈ I) (ht : t ∈ I)
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hTcont : ContinuousOn (fun ω ↦ T ω α) I)
    (hTpos : ∀ ω ∈ I, 0 < T ω α)
    (hf : ∀ ω ∈ I, HasGenLocalDerivWithinAt T α f I (g ω) ω)
    (hg : LocallyIntegrableOn g I volume) :
    genLocalIntegral T α a g t = f t - f a := by
  have hTne : ∀ ω ∈ I, T ω α ≠ 0 := fun ω hω ↦ (hTpos ω hω).ne'
  have hint := intervalIntegrable_div_kernel_of_locallyIntegrableOn hI ha ht hg hTcont hTne
  have hderiv : ∀ ω ∈ I, HasDerivWithinAt f (g ω / T ω α) I ω := fun ω hω ↦
    (hasGenLocalDerivWithinAt_iff_hasDerivWithinAt_real hω hα0 hα1 (hTpos ω hω)).mp (hf ω hω)
  have hfcont_I : ContinuousOn f I := fun ω hω ↦ (hderiv ω hω).continuousWithinAt
  have hfcont : ContinuousOn f [[a, t]] := hfcont_I.mono (hI.uIcc_subset ha ht)
  have hder_open : ∀ ω ∈ Set.Ioo (min a t) (max a t), HasDerivAt f (g ω / T ω α) ω := by
    intro ω hω
    have hsub : Set.Ioo (min a t) (max a t) ⊆ I :=
      Ioo_subset_Icc_self.trans (hI.uIcc_subset ha ht)
    exact (hderiv ω (hsub hω)).hasDerivAt (mem_nhds_iff.mpr ⟨_, hsub, isOpen_Ioo, hω⟩)
  rw [genLocalIntegral_apply]
  rcases le_total a t with hat | hta
  · have hfcont' : ContinuousOn f (Set.Icc a t) := by simpa [Set.uIcc_of_le hat] using hfcont
    have hder' : ∀ ω ∈ Set.Ioo a t, HasDerivAt f (g ω / T ω α) ω := by
      simpa [min_eq_left hat, max_eq_right hat] using hder_open
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hat hfcont' hder' hint
  · have hfcont' : ContinuousOn f (Set.Icc t a) := by simpa [Set.uIcc_of_ge hta] using hfcont
    have hder' : ∀ ω ∈ Set.Ioo t a, HasDerivAt f (g ω / T ω α) ω := by
      simpa [min_eq_right hta, max_eq_left hta] using hder_open
    rw [intervalIntegral.integral_symm,
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hta hfcont' hder' hint.symm, neg_sub]

/-- Generalized fundamental theorem of calculus for `genLocalDerivWithin`: for `0 < α ≤ 1` on a
nontrivial interval `I` with positive kernel `T · α`, if `f` is differentiable on `I` with locally
integrable derivative `derivWithin f I`, then `genLocalIntegral T α a (genLocalDerivWithin T α f I)
t = f t - f a`. -/
theorem genLocalIntegral_genLocalDerivWithin {T : ℝ → ℝ → ℝ} {α a t : ℝ} {f : ℝ → ℝ}
    {I : Set ℝ} (hI : I.OrdConnected) (hIn : I.Nontrivial) (ha : a ∈ I) (ht : t ∈ I)
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hTpos : ∀ ω ∈ I, 0 < T ω α)
    (hf : DifferentiableOn ℝ f I) (hf' : LocallyIntegrableOn (derivWithin f I) I volume) :
    genLocalIntegral T α a (genLocalDerivWithin T α f I) t = f t - f a := by
  have hsub : [[a, t]] ⊆ I := hI.uIcc_subset ha ht
  have hint_df : IntervalIntegrable (derivWithin f I) volume a t :=
    ((hf'.mono_set hsub).integrableOn_isCompact isCompact_uIcc).intervalIntegrable
  have heq : Set.EqOn (fun ω ↦ genLocalDerivWithin T α f I ω / T ω α) (derivWithin f I) [[a, t]] :=
    fun ω hω ↦ by
      have hωI := hsub hω
      dsimp only
      rw [genLocalDerivWithin_eq_mul_derivWithin T α f I hI hIn hωI hα0 hα1 (hTpos ω hωI),
        mul_div_cancel_left₀ _ (hTpos ω hωI).ne']
  have hcongr : genLocalIntegral T α a (genLocalDerivWithin T α f I) t =
      ∫ ω in a..t, derivWithin f I ω := by
    rw [genLocalIntegral_apply]
    exact intervalIntegral.integral_congr heq
  have hfcont : ContinuousOn f [[a, t]] := hf.continuousOn.mono hsub
  have hder_open : ∀ ω ∈ Set.Ioo (min a t) (max a t), HasDerivAt f (derivWithin f I ω) ω := by
    intro ω hω
    have hIoo : Set.Ioo (min a t) (max a t) ⊆ I := Ioo_subset_Icc_self.trans hsub
    exact (hf ω (hIoo hω)).hasDerivWithinAt.hasDerivAt
      (mem_nhds_iff.mpr ⟨_, hIoo, isOpen_Ioo, hω⟩)
  rw [hcongr]
  rcases le_total a t with hat | hta
  · have hfcont' : ContinuousOn f (Set.Icc a t) := by simpa [Set.uIcc_of_le hat] using hfcont
    have hder' : ∀ ω ∈ Set.Ioo a t, HasDerivAt f (derivWithin f I ω) ω := by
      simpa [min_eq_left hat, max_eq_right hat] using hder_open
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hat hfcont' hder' hint_df
  · have hfcont' : ContinuousOn f (Set.Icc t a) := by simpa [Set.uIcc_of_ge hta] using hfcont
    have hder' : ∀ ω ∈ Set.Ioo t a, HasDerivAt f (derivWithin f I ω) ω := by
      simpa [min_eq_right hta, max_eq_left hta] using hder_open
    rw [intervalIntegral.integral_symm,
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hta hfcont' hder' hint_df.symm, neg_sub]

/-- Differentiation of the generalized fractional integral (`0 < α ≤ 1`): for continuous `f` and
positive continuous kernel `T · α` on an interval `I`, `genLocalIntegral T α a f` has generalized
local derivative `f t` within `I` at every `t ∈ I`. -/
theorem hasGenLocalDerivWithinAt_genLocalIntegral {T : ℝ → ℝ → ℝ} {α a t : ℝ} {f : ℝ → ℝ}
    {I : Set ℝ} (hI : I.OrdConnected) (ha : a ∈ I) (ht : t ∈ I) (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hTcont : ContinuousOn (fun ω ↦ T ω α) I) (hTpos : ∀ ω ∈ I, 0 < T ω α)
    (hf : ContinuousOn f I) :
    HasGenLocalDerivWithinAt T α (genLocalIntegral T α a f) I (f t) t := by
  have hTne : ∀ ω ∈ I, T ω α ≠ 0 := fun ω hω ↦ (hTpos ω hω).ne'
  let g : ℝ → ℝ := fun ω ↦ f ω / T ω α
  have hg_cont : ContinuousOn g I := hf.div hTcont hTne
  have hg_int : IntervalIntegrable g volume a t :=
    intervalIntegrable_div_kernel_of_continuousOn hI ha ht hf hTcont hTne
  refine (hasGenLocalDerivWithinAt_iff_hasDerivWithinAt_real ht hα0 hα1 (hTpos t ht)).mpr ?_
  change HasDerivWithinAt (fun x ↦ ∫ ω in a..x, g ω) (g t) I t
  by_cases hIn : I.Nontrivial
  · rcases ordConnected_nontrivial_dichotomy hIn (t := t) with
        ⟨r, hr, s, hs, hrt, hts⟩ | ⟨⟨s, hs, hts⟩, hsub_ici⟩ | ⟨⟨r, hr, hrt⟩, hsub_iic⟩
    · have hIoo : Set.Ioo r s ⊆ I := Ioo_subset_Icc_self.trans (hI.out hr hs)
      have hnhds : Set.Ioo r s ∈ 𝓝 t := Ioo_mem_nhds hrt hts
      have hmeas : StronglyMeasurableAtFilter g (𝓝 t) volume :=
        ⟨Set.Ioo r s, hnhds, (hg_cont.mono hIoo).aestronglyMeasurable measurableSet_Ioo⟩
      have hcat : ContinuousAt g t :=
        (hg_cont t ht).continuousAt (mem_nhds_iff.mpr ⟨_, hIoo, isOpen_Ioo, hrt, hts⟩)
      exact (intervalIntegral.integral_hasDerivAt_right hg_int hmeas hcat).hasDerivWithinAt
    · have hIoo : Set.Ioo t s ⊆ I := Ioo_subset_Icc_self.trans (hI.out ht hs)
      have hnhds : Set.Ioo t s ∈ 𝓝[>] t := Ioo_mem_nhdsGT hts
      have hmeas : StronglyMeasurableAtFilter g (𝓝[>] t) volume :=
        ⟨Set.Ioo t s, hnhds, (hg_cont.mono hIoo).aestronglyMeasurable measurableSet_Ioo⟩
      have hle : 𝓝[>] t ≤ 𝓝[I] t := nhdsWithin_le_iff.mpr (mem_of_superset hnhds hIoo)
      have hc : ContinuousWithinAt g (Set.Ioi t) t := (hg_cont t ht).mono_left hle
      exact (intervalIntegral.integral_hasDerivWithinAt_right hg_int hmeas hc).mono hsub_ici
    · have hIoc : Set.Ioc r t ⊆ I := Ioc_subset_Icc_self.trans (hI.out hr ht)
      have hnhds : Set.Ioc r t ∈ 𝓝[≤] t := Ioc_mem_nhdsLE hrt
      have hmeas : StronglyMeasurableAtFilter g (𝓝[≤] t) volume :=
        ⟨Set.Ioc r t, hnhds, (hg_cont.mono hIoc).aestronglyMeasurable measurableSet_Ioc⟩
      have hle : 𝓝[≤] t ≤ 𝓝[I] t :=
        nhdsWithin_le_iff.mpr (mem_of_superset (Icc_mem_nhdsLE hrt) (hI.out hr ht))
      have hc : ContinuousWithinAt g (Set.Iic t) t := (hg_cont t ht).mono_left hle
      exact (intervalIntegral.integral_hasDerivWithinAt_right hg_int hmeas hc).mono hsub_iic
  · rw [Set.not_nontrivial_iff] at hIn
    rw [hasDerivWithinAt_iff_tendsto_slope]
    have hdiff : I \ {t} = ∅ :=
      Set.sdiff_eq_empty.mpr fun y hy ↦ Set.mem_singleton_iff.mpr (hIn hy ht)
    rw [hdiff, nhdsWithin_empty]
    exact tendsto_bot

/-- Totalized generalized derivative formula `genLocalDerivWithin T α (genLocalIntegral T α a f) I
t = f t` for continuous `f` on a nontrivial interval `I`. -/
theorem genLocalDerivWithin_genLocalIntegral {T : ℝ → ℝ → ℝ} {α a t : ℝ} {f : ℝ → ℝ}
    {I : Set ℝ} (hI : I.OrdConnected) (hIn : I.Nontrivial) (ha : a ∈ I) (ht : t ∈ I)
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hTcont : ContinuousOn (fun ω ↦ T ω α) I)
    (hTpos : ∀ ω ∈ I, 0 < T ω α) (hf : ContinuousOn f I) :
    genLocalDerivWithin T α (genLocalIntegral T α a f) I t = f t :=
  (hasGenLocalDerivWithinAt_genLocalIntegral hI ha ht hα0 hα1 hTcont hTpos hf).genLocalDerivWithin
    hI hIn ht (hTpos t ht)

/-- Specialization to the Khalil conformable kernel `khalilKernel`: on an interval `I ⊆ (0, ∞)`
with `a ∈ I`, `t ∈ interior I`, `0 < α ≤ 1`, and continuous `f` on `I`,
`genLocalIntegral khalilKernel α a f` has conformable derivative `f t` at `t`. -/
theorem hasConformableDerivAt_genLocalIntegral_khalilKernel {α a t : ℝ} {f : ℝ → ℝ}
    {I : Set ℝ} (hI : I.OrdConnected) (hIpos : I ⊆ Set.Ioi 0) (ha : a ∈ I)
    (ht : t ∈ interior I) (hα0 : 0 < α) (hα1 : α ≤ 1) (hf : ContinuousOn f I) :
    HasConformableDerivAt α (genLocalIntegral khalilKernel α a f) (f t) t := by
  have htI : t ∈ I := interior_subset ht
  have ht_pos : 0 < t := hIpos htI
  have hTcont : ContinuousOn (fun ω ↦ khalilKernel ω α) I := by
    refine ContinuousOn.congr (f := fun ω : ℝ ↦ ω ^ (1 - α)) ?_ fun ω _ ↦
      (khalilKernel_def ω α).symm
    exact continuousOn_id.rpow_const fun ω hω ↦ Or.inl (Set.mem_Ioi.mp (hIpos hω)).ne'
  have hTpos : ∀ ω ∈ I, 0 < khalilKernel ω α := fun ω hω ↦
    khalilKernel_pos (Set.mem_Ioi.mp (hIpos hω)) α
  have hgen := hasGenLocalDerivWithinAt_genLocalIntegral hI ha htI hα0 hα1 hTcont hTpos hf
  have hderiv : HasDerivWithinAt (genLocalIntegral khalilKernel α a f)
      (f t / conformableKernel t α) I t := by
    rw [conformableKernel_eq_khalilKernel hα0 hα1]
    exact (hasGenLocalDerivWithinAt_iff_hasDerivWithinAt_real htI hα0 hα1
      (khalilKernel_pos ht_pos α)).mp hgen
  have hconf : HasGenLocalDerivWithinAt conformableKernel α
      (genLocalIntegral khalilKernel α a f) I (f t) t :=
    (hasGenLocalDerivWithinAt_iff_hasDerivWithinAt_real htI hα0 hα1
      (conformableKernel_pos ht_pos α)).mpr hderiv
  exact (hasGenLocalDerivWithinAt_conformableKernel_iff_hasConformableDerivAt
    hα0 hα1 hIpos ht).mp hconf

/-- Evaluated conformable derivative of `genLocalIntegral khalilKernel α a f` at `t ∈ interior I`.
-/
theorem conformableDeriv_genLocalIntegral_khalilKernel {α a t : ℝ} {f : ℝ → ℝ}
    {I : Set ℝ} (hI : I.OrdConnected) (hIpos : I ⊆ Set.Ioi 0) (ha : a ∈ I)
    (ht : t ∈ interior I) (hα0 : 0 < α) (hα1 : α ≤ 1) (hf : ContinuousOn f I) :
    conformableDeriv α (genLocalIntegral khalilKernel α a f) t = f t :=
  (hasConformableDerivAt_genLocalIntegral_khalilKernel hI hIpos ha ht hα0 hα1 hf).conformableDeriv

end FundamentalTheorems

/-! ### 3. Linearity, Monotonicity, Triangle Bound, and Interval Additivity -/

section Properties

/-- Linearity of `genLocalIntegral` on locally integrable functions on an interval `I`. -/
theorem genLocalIntegral_linear_comb {T : ℝ → ℝ → ℝ} {α a t : ℝ} {f g : ℝ → ℝ} {I : Set ℝ}
    (hI : I.OrdConnected) (ha : a ∈ I) (ht : t ∈ I)
    (hf : LocallyIntegrableOn f I volume) (hg : LocallyIntegrableOn g I volume)
    (hTcont : ContinuousOn (fun ω ↦ T ω α) I) (hTne : ∀ ω ∈ I, T ω α ≠ 0) (k₁ k₂ : ℝ) :
    genLocalIntegral T α a (fun ω ↦ k₁ * f ω + k₂ * g ω) t =
      k₁ * genLocalIntegral T α a f t + k₂ * genLocalIntegral T α a g t := by
  have hfi := intervalIntegrable_div_kernel_of_locallyIntegrableOn hI ha ht hf hTcont hTne
  have hgi := intervalIntegrable_div_kernel_of_locallyIntegrableOn hI ha ht hg hTcont hTne
  simp only [genLocalIntegral_apply]
  have hsplit : (fun ω ↦ (k₁ * f ω + k₂ * g ω) / T ω α) =
      fun ω ↦ k₁ * (f ω / T ω α) + k₂ * (g ω / T ω α) := by
    ext ω
    ring
  rw [hsplit, intervalIntegral.integral_add (hfi.const_mul k₁) (hgi.const_mul k₂),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]

/-- Monotonicity of `genLocalIntegral` for `a ≤ t` and positive kernel `T · α` on `I`. -/
theorem genLocalIntegral_mono {T : ℝ → ℝ → ℝ} {α a t : ℝ} {f g : ℝ → ℝ} {I : Set ℝ}
    (hI : I.OrdConnected) (ha : a ∈ I) (ht : t ∈ I) (hat : a ≤ t)
    (hf : LocallyIntegrableOn f I volume) (hg : LocallyIntegrableOn g I volume)
    (hTcont : ContinuousOn (fun ω ↦ T ω α) I) (hTpos : ∀ ω ∈ I, 0 < T ω α)
    (hle : ∀ ω ∈ I, g ω ≤ f ω) :
    genLocalIntegral T α a g t ≤ genLocalIntegral T α a f t := by
  have hTne : ∀ ω ∈ I, T ω α ≠ 0 := fun ω hω ↦ (hTpos ω hω).ne'
  have hgi := intervalIntegrable_div_kernel_of_locallyIntegrableOn hI ha ht hg hTcont hTne
  have hfi := intervalIntegrable_div_kernel_of_locallyIntegrableOn hI ha ht hf hTcont hTne
  have hsub : Set.Icc a t ⊆ I := by simpa [Set.uIcc_of_le hat] using hI.uIcc_subset ha ht
  simp only [genLocalIntegral_apply]
  refine intervalIntegral.integral_mono_on hat hgi hfi fun ω hω ↦ ?_
  have hωI := hsub hω
  exact div_le_div_of_nonneg_right (hle ω hωI) (hTpos ω hωI).le

/-- Integral triangle inequality `|J_{T, a}^α f t| ≤ J_{T, a}^α |f| t` for `a ≤ t` and positive
kernel `T · α`. -/
theorem abs_genLocalIntegral_le {T : ℝ → ℝ → ℝ} {α a t : ℝ} {f : ℝ → ℝ} {I : Set ℝ}
    (hI : I.OrdConnected) (ha : a ∈ I) (ht : t ∈ I) (hat : a ≤ t)
    (hTpos : ∀ ω ∈ I, 0 < T ω α) :
    |genLocalIntegral T α a f t| ≤ genLocalIntegral T α a (fun ω ↦ |f ω|) t := by
  have hsub : Set.Icc a t ⊆ I := by simpa [Set.uIcc_of_le hat] using hI.uIcc_subset ha ht
  simp only [genLocalIntegral_apply]
  refine (intervalIntegral.abs_integral_le_integral_abs hat).trans_eq ?_
  refine intervalIntegral.integral_congr fun ω hω ↦ ?_
  have hωI : ω ∈ I := hsub (Set.uIcc_of_le hat ▸ hω)
  rw [abs_div, abs_of_pos (hTpos ω hωI)]

/-- Interval additivity of `J_{T, ·}^α`: for every `a, b, t ∈ I`,
`∫ ω in a..b, f ω / T ω α = genLocalIntegral T α a f t - genLocalIntegral T α b f t`. -/
theorem integral_div_kernel_eq_sub {T : ℝ → ℝ → ℝ} {α a b t : ℝ} {f : ℝ → ℝ} {I : Set ℝ}
    (hI : I.OrdConnected) (ha : a ∈ I) (hb : b ∈ I) (ht : t ∈ I)
    (hf : LocallyIntegrableOn f I volume) (hTcont : ContinuousOn (fun ω ↦ T ω α) I)
    (hTne : ∀ ω ∈ I, T ω α ≠ 0) :
    ∫ ω in a..b, f ω / T ω α = genLocalIntegral T α a f t - genLocalIntegral T α b f t := by
  have hat := intervalIntegrable_div_kernel_of_locallyIntegrableOn hI ha ht hf hTcont hTne
  have htb := intervalIntegrable_div_kernel_of_locallyIntegrableOn hI ht hb hf hTcont hTne
  have hsum := intervalIntegral.integral_add_adjacent_intervals hat htb
  rw [← hsum, intervalIntegral.integral_symm b t]
  simp only [genLocalIntegral_apply]
  ring

/-- Basepoint-change identity `genLocalIntegral T α a f t - genLocalIntegral T α b f t =
genLocalIntegral T α a f b` for all `a, b, t ∈ I`. -/
theorem genLocalIntegral_sub_genLocalIntegral {T : ℝ → ℝ → ℝ} {α a b t : ℝ} {f : ℝ → ℝ}
    {I : Set ℝ} (hI : I.OrdConnected) (ha : a ∈ I) (hb : b ∈ I) (ht : t ∈ I)
    (hf : LocallyIntegrableOn f I volume) (hTcont : ContinuousOn (fun ω ↦ T ω α) I)
    (hTne : ∀ ω ∈ I, T ω α ≠ 0) :
    genLocalIntegral T α a f t - genLocalIntegral T α b f t = genLocalIntegral T α a f b :=
  (integral_div_kernel_eq_sub hI ha hb ht hf hTcont hTne).symm

end Properties

/-! ### 4. Adjoint, Hilbert–Schmidt Norm, and Compactness on `L²[a, b]` -/

section HilbertSchmidtAndAdjoint

/-- Lebesgue measure restricted to the closed interval `[a, b]`. -/
noncomputable abbrev iccMeasure (a b : ℝ) : Measure ℝ := volume.restrict (Set.Icc a b)

/-- Definitional unfolding formula for `iccMeasure`. -/
theorem iccMeasure_def (a b : ℝ) : iccMeasure a b = volume.restrict (Set.Icc a b) := rfl

/-- Real Hilbert space `L²([a, b], dω)` with respect to Lebesgue measure restricted to `[a, b]`. -/
abbrev L2Icc (a b : ℝ) : Type := MeasureTheory.Lp ℝ 2 (iccMeasure a b)

private lemma isFiniteMeasure_iccMeasure (a b : ℝ) : IsFiniteMeasure (iccMeasure a b) :=
  ⟨by simp [iccMeasure, Real.volume_Icc]⟩

private lemma iccMeasure_real_univ {a b : ℝ} (hab : a ≤ b) :
    (iccMeasure a b).real Set.univ = b - a := by
  simp [Measure.real, iccMeasure, Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]

/-- Integral kernel `genLocalKernel T α t ω = if ω ≤ t then (T ω α)⁻¹ else 0` representing
`J_{T, a}^α` on `[a, b]`. -/
noncomputable def genLocalKernel (T : ℝ → ℝ → ℝ) (α : ℝ) (t ω : ℝ) : ℝ :=
  if ω ≤ t then (T ω α)⁻¹ else 0

/-- Definitional unfolding formula for `genLocalKernel`. -/
theorem genLocalKernel_def (T : ℝ → ℝ → ℝ) (α t ω : ℝ) :
    genLocalKernel T α t ω = if ω ≤ t then (T ω α)⁻¹ else 0 := rfl

/-- Pointwise evaluation formula for `genLocalKernel`. -/
@[simp, grind =]
theorem genLocalKernel_apply (T : ℝ → ℝ → ℝ) (α t ω : ℝ) :
    genLocalKernel T α t ω = if ω ≤ t then (T ω α)⁻¹ else 0 := rfl

/-- Adjoint integral kernel `genLocalAdjointKernel T α t s = if t ≤ s then (T t α)⁻¹ else 0`
representing `A_{T, a, b}^α` on `[a, b]`. -/
noncomputable def genLocalAdjointKernel (T : ℝ → ℝ → ℝ) (α : ℝ) (t s : ℝ) : ℝ :=
  if t ≤ s then (T t α)⁻¹ else 0

/-- Definitional unfolding formula for `genLocalAdjointKernel`. -/
theorem genLocalAdjointKernel_def (T : ℝ → ℝ → ℝ) (α t s : ℝ) :
    genLocalAdjointKernel T α t s = if t ≤ s then (T t α)⁻¹ else 0 := rfl

/-- Pointwise evaluation formula for `genLocalAdjointKernel`. -/
@[simp, grind =]
theorem genLocalAdjointKernel_apply (T : ℝ → ℝ → ℝ) (α t s : ℝ) :
    genLocalAdjointKernel T α t s = if t ≤ s then (T t α)⁻¹ else 0 := rfl

/-- The kernel `genLocalKernel T α` belongs to `L²([a, b] × [a, b])` whenever `T · α` is
continuous and positive on `[a, b]`. -/
theorem memLp_genLocalKernel {T : ℝ → ℝ → ℝ} {α a b : ℝ}
    (hTcont : ContinuousOn (fun ω ↦ T ω α) (Set.Icc a b))
    (hTpos : ∀ ω ∈ Set.Icc a b, 0 < T ω α) :
    MeasureTheory.MemLp (Function.uncurry (genLocalKernel T α)) 2
      ((iccMeasure a b).prod (iccMeasure a b)) := by
  have : IsFiniteMeasure (iccMeasure a b) := isFiniteMeasure_iccMeasure a b
  have hTinv : ContinuousOn (fun ω ↦ (T ω α)⁻¹) (Set.Icc a b) :=
    hTcont.inv₀ fun ω hω ↦ (hTpos ω hω).ne'
  have hsnd : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ (T p.2 α)⁻¹)
      ((iccMeasure a b).prod (iccMeasure a b)) :=
    (hTinv.aestronglyMeasurable measurableSet_Icc).comp_snd
  have hmeas_set : MeasurableSet {p : ℝ × ℝ | p.2 ≤ p.1} :=
    measurableSet_le measurable_snd measurable_fst
  have hmeas : AEStronglyMeasurable (Function.uncurry (genLocalKernel T α))
      ((iccMeasure a b).prod (iccMeasure a b)) := by
    have hfun : Function.uncurry (genLocalKernel T α) =
        {p : ℝ × ℝ | p.2 ≤ p.1}.indicator (fun p ↦ (T p.2 α)⁻¹) := by
      ext ⟨t, ω⟩
      by_cases h : ω ≤ t <;> simp [Set.indicator, genLocalKernel_apply, h]
    rw [hfun]
    exact hsnd.indicator hmeas_set
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hTinv
  refine MemLp.of_bound hmeas (max C 0) ?_
  filter_upwards [(Measure.quasiMeasurePreserving_snd (μ := iccMeasure a b)
    (ν := iccMeasure a b)).tendsto_ae.eventually (ae_restrict_mem measurableSet_Icc)] with p hp
  dsimp only [Function.uncurry_def]
  rw [genLocalKernel_apply]
  split_ifs
  · exact (hC p.2 hp).trans (le_max_left C 0)
  · simp [le_max_right C 0]

/-- The adjoint kernel `genLocalAdjointKernel T α` belongs to `L²([a, b] × [a, b])` whenever
`T · α` is continuous and positive on `[a, b]`. -/
theorem memLp_genLocalAdjointKernel {T : ℝ → ℝ → ℝ} {α a b : ℝ}
    (hTcont : ContinuousOn (fun ω ↦ T ω α) (Set.Icc a b))
    (hTpos : ∀ ω ∈ Set.Icc a b, 0 < T ω α) :
    MeasureTheory.MemLp (Function.uncurry (genLocalAdjointKernel T α)) 2
      ((iccMeasure a b).prod (iccMeasure a b)) := by
  have : IsFiniteMeasure (iccMeasure a b) := isFiniteMeasure_iccMeasure a b
  have hTinv : ContinuousOn (fun t ↦ (T t α)⁻¹) (Set.Icc a b) :=
    hTcont.inv₀ fun t ht ↦ (hTpos t ht).ne'
  have hfst : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ (T p.1 α)⁻¹)
      ((iccMeasure a b).prod (iccMeasure a b)) :=
    (hTinv.aestronglyMeasurable measurableSet_Icc).comp_fst
  have hmeas_set : MeasurableSet {p : ℝ × ℝ | p.1 ≤ p.2} :=
    measurableSet_le measurable_fst measurable_snd
  have hmeas : AEStronglyMeasurable (Function.uncurry (genLocalAdjointKernel T α))
      ((iccMeasure a b).prod (iccMeasure a b)) := by
    have hfun : Function.uncurry (genLocalAdjointKernel T α) =
        {p : ℝ × ℝ | p.1 ≤ p.2}.indicator (fun p ↦ (T p.1 α)⁻¹) := by
      ext ⟨t, s⟩
      by_cases h : t ≤ s <;> simp [Set.indicator, genLocalAdjointKernel_apply, h]
    rw [hfun]
    exact hfst.indicator hmeas_set
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hTinv
  refine MemLp.of_bound hmeas (max C 0) ?_
  filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := iccMeasure a b)
    (ν := iccMeasure a b)).tendsto_ae.eventually (ae_restrict_mem measurableSet_Icc)] with p hp
  dsimp only [Function.uncurry_def]
  rw [genLocalAdjointKernel_apply]
  split_ifs
  · exact (hC p.1 hp).trans (le_max_left C 0)
  · simp [le_max_right C 0]

/-- The $L^2([a, b]^2)$ element associated with `genLocalKernel T α`. -/
noncomputable def genLocalKernelL2 {T : ℝ → ℝ → ℝ} {α a b : ℝ}
    (hTcont : ContinuousOn (fun ω ↦ T ω α) (Set.Icc a b))
    (hTpos : ∀ ω ∈ Set.Icc a b, 0 < T ω α) :
    MeasureTheory.Lp ℝ 2 ((iccMeasure a b).prod (iccMeasure a b)) :=
  (memLp_genLocalKernel hTcont hTpos).toLp (Function.uncurry (genLocalKernel T α))

/-- Definitional unfolding formula for `genLocalKernelL2`. -/
theorem genLocalKernelL2_def {T : ℝ → ℝ → ℝ} {α a b : ℝ}
    (hTcont : ContinuousOn (fun ω ↦ T ω α) (Set.Icc a b))
    (hTpos : ∀ ω ∈ Set.Icc a b, 0 < T ω α) :
    genLocalKernelL2 hTcont hTpos =
      (memLp_genLocalKernel hTcont hTpos).toLp (Function.uncurry (genLocalKernel T α)) := rfl

/-- Almost-everywhere pointwise formula for `genLocalKernelL2`. -/
theorem coeFn_genLocalKernelL2 {T : ℝ → ℝ → ℝ} {α a b : ℝ}
    (hTcont : ContinuousOn (fun ω ↦ T ω α) (Set.Icc a b))
    (hTpos : ∀ ω ∈ Set.Icc a b, 0 < T ω α) :
    genLocalKernelL2 hTcont hTpos =ᵐ[(iccMeasure a b).prod (iccMeasure a b)]
      Function.uncurry (genLocalKernel T α) := by
  rw [genLocalKernelL2_def]
  exact MemLp.coeFn_toLp (memLp_genLocalKernel hTcont hTpos)

/-- The $L^2([a, b]^2)$ element associated with `genLocalAdjointKernel T α`. -/
noncomputable def genLocalAdjointKernelL2 {T : ℝ → ℝ → ℝ} {α a b : ℝ}
    (hTcont : ContinuousOn (fun ω ↦ T ω α) (Set.Icc a b))
    (hTpos : ∀ ω ∈ Set.Icc a b, 0 < T ω α) :
    MeasureTheory.Lp ℝ 2 ((iccMeasure a b).prod (iccMeasure a b)) :=
  (memLp_genLocalAdjointKernel hTcont hTpos).toLp (Function.uncurry (genLocalAdjointKernel T α))

/-- Definitional unfolding formula for `genLocalAdjointKernelL2`. -/
theorem genLocalAdjointKernelL2_def {T : ℝ → ℝ → ℝ} {α a b : ℝ}
    (hTcont : ContinuousOn (fun ω ↦ T ω α) (Set.Icc a b))
    (hTpos : ∀ ω ∈ Set.Icc a b, 0 < T ω α) :
    genLocalAdjointKernelL2 hTcont hTpos =
      (memLp_genLocalAdjointKernel hTcont hTpos).toLp
        (Function.uncurry (genLocalAdjointKernel T α)) := rfl

/-- Almost-everywhere pointwise formula for `genLocalAdjointKernelL2`. -/
theorem coeFn_genLocalAdjointKernelL2 {T : ℝ → ℝ → ℝ} {α a b : ℝ}
    (hTcont : ContinuousOn (fun ω ↦ T ω α) (Set.Icc a b))
    (hTpos : ∀ ω ∈ Set.Icc a b, 0 < T ω α) :
    genLocalAdjointKernelL2 hTcont hTpos =ᵐ[(iccMeasure a b).prod (iccMeasure a b)]
      Function.uncurry (genLocalAdjointKernel T α) := by
  rw [genLocalAdjointKernelL2_def]
  exact MemLp.coeFn_toLp (memLp_genLocalAdjointKernel hTcont hTpos)

/-- Generalized fractional integral operator `J_{T, a}^α` acting as a bounded linear operator on
`L²([a, b], dω)`. -/
noncomputable def genLocalIntegralL2 {T : ℝ → ℝ → ℝ} {α a b : ℝ}
    (hTcont : ContinuousOn (fun ω ↦ T ω α) (Set.Icc a b))
    (hTpos : ∀ ω ∈ Set.Icc a b, 0 < T ω α) :
    L2Icc a b →L[ℝ] L2Icc a b :=
  MeasureTheory.hilbertSchmidtIntegralCLM (genLocalKernelL2 hTcont hTpos)

/-- Definitional unfolding formula for `genLocalIntegralL2`. -/
theorem genLocalIntegralL2_def {T : ℝ → ℝ → ℝ} {α a b : ℝ}
    (hTcont : ContinuousOn (fun ω ↦ T ω α) (Set.Icc a b))
    (hTpos : ∀ ω ∈ Set.Icc a b, 0 < T ω α) :
    genLocalIntegralL2 hTcont hTpos =
      MeasureTheory.hilbertSchmidtIntegralCLM (genLocalKernelL2 hTcont hTpos) := rfl

/-- Adjoint integral operator `A_{T, a, b}^α` acting as a bounded linear operator on
`L²([a, b], dω)`. -/
noncomputable def genLocalAdjointL2 {T : ℝ → ℝ → ℝ} {α a b : ℝ}
    (hTcont : ContinuousOn (fun ω ↦ T ω α) (Set.Icc a b))
    (hTpos : ∀ ω ∈ Set.Icc a b, 0 < T ω α) :
    L2Icc a b →L[ℝ] L2Icc a b :=
  MeasureTheory.hilbertSchmidtIntegralCLM (genLocalAdjointKernelL2 hTcont hTpos)

/-- Definitional unfolding formula for `genLocalAdjointL2`. -/
theorem genLocalAdjointL2_def {T : ℝ → ℝ → ℝ} {α a b : ℝ}
    (hTcont : ContinuousOn (fun ω ↦ T ω α) (Set.Icc a b))
    (hTpos : ∀ ω ∈ Set.Icc a b, 0 < T ω α) :
    genLocalAdjointL2 hTcont hTpos =
      MeasureTheory.hilbertSchmidtIntegralCLM (genLocalAdjointKernelL2 hTcont hTpos) := rfl

/-- Almost-everywhere action of `genLocalIntegralL2` on `L²[a, b]`: for a.e. `t ∈ [a, b]`,
`(genLocalIntegralL2 ... u) t = genLocalIntegral T α a u t`. -/
theorem coeFn_genLocalIntegralL2 {T : ℝ → ℝ → ℝ} {α a b : ℝ}
    (hTcont : ContinuousOn (fun ω ↦ T ω α) (Set.Icc a b))
    (hTpos : ∀ ω ∈ Set.Icc a b, 0 < T ω α) (u : L2Icc a b) :
    genLocalIntegralL2 hTcont hTpos u =ᵐ[iccMeasure a b] fun t ↦ genLocalIntegral T α a u t := by
  rw [genLocalIntegralL2_def]
  filter_upwards [MeasureTheory.coeFn_hilbertSchmidtIntegralCLM (genLocalKernelL2 hTcont hTpos) u,
    Measure.ae_ae_of_ae_prod (coeFn_genLocalKernelL2 hTcont hTpos),
    ae_restrict_mem measurableSet_Icc] with t hclm hker ht
  rw [hclm]
  have hint_eq : ∫ ω, genLocalKernelL2 hTcont hTpos (t, ω) * u ω ∂iccMeasure a b =
      ∫ ω, genLocalKernel T α t ω * u ω ∂iccMeasure a b :=
    integral_congr_ae (hker.mono fun ω hω ↦ by
      dsimp only
      rw [hω, Function.uncurry_apply_pair])
  rw [hint_eq]
  have hfun : (fun ω ↦ genLocalKernel T α t ω * u ω) =
      (Set.Iic t).indicator (fun ω ↦ u ω / T ω α) := by
    ext ω
    simp [Set.indicator, genLocalKernel_apply, div_eq_mul_inv, mul_comm]
  have hinter : Set.Icc a b ∩ Set.Iic t = Set.Icc a t := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_Iic]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1.1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨h1, h2.trans ht.2⟩, h2⟩⟩
  have hset : ∫ ω, (Set.Iic t).indicator (fun ω ↦ u ω / T ω α) ω ∂iccMeasure a b =
      ∫ ω in Set.Icc a b, (Set.Iic t).indicator (fun ω ↦ u ω / T ω α) ω := rfl
  rw [hfun, hset, MeasureTheory.setIntegral_indicator measurableSet_Iic, hinter,
    MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ht.1,
    genLocalIntegral_apply]

/-- Almost-everywhere action of `genLocalAdjointL2` on `L²[a, b]`: for a.e. `t ∈ [a, b]`,
`(genLocalAdjointL2 ... v) t = (T t α)⁻¹ * ∫ s in t..b, v s`. -/
theorem coeFn_genLocalAdjointL2 {T : ℝ → ℝ → ℝ} {α a b : ℝ}
    (hTcont : ContinuousOn (fun ω ↦ T ω α) (Set.Icc a b))
    (hTpos : ∀ ω ∈ Set.Icc a b, 0 < T ω α) (v : L2Icc a b) :
    genLocalAdjointL2 hTcont hTpos v =ᵐ[iccMeasure a b]
      fun t ↦ (T t α)⁻¹ * ∫ s in t..b, v s := by
  rw [genLocalAdjointL2_def]
  filter_upwards [MeasureTheory.coeFn_hilbertSchmidtIntegralCLM
      (genLocalAdjointKernelL2 hTcont hTpos) v,
    Measure.ae_ae_of_ae_prod (coeFn_genLocalAdjointKernelL2 hTcont hTpos),
    ae_restrict_mem measurableSet_Icc] with t hclm hker ht
  rw [hclm]
  have hint_eq : ∫ s, genLocalAdjointKernelL2 hTcont hTpos (t, s) * v s ∂iccMeasure a b =
      ∫ s, genLocalAdjointKernel T α t s * v s ∂iccMeasure a b :=
    integral_congr_ae (hker.mono fun s hs ↦ by
      dsimp only
      rw [hs, Function.uncurry_apply_pair])
  rw [hint_eq]
  have hfun : (fun s ↦ genLocalAdjointKernel T α t s * v s) =
      (Set.Ici t).indicator (fun s ↦ (T t α)⁻¹ * v s) := by
    ext s
    simp [Set.indicator, genLocalAdjointKernel_apply]
  have hinter : Set.Icc a b ∩ Set.Ici t = Set.Icc t b := by
    ext s
    simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_Ici]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h2, h1.2⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨ht.1.trans h1, h2⟩, h1⟩⟩
  have hset : ∫ s, (Set.Ici t).indicator (fun s ↦ (T t α)⁻¹ * v s) s ∂iccMeasure a b =
      ∫ s in Set.Icc a b, (Set.Ici t).indicator (fun s ↦ (T t α)⁻¹ * v s) s := rfl
  rw [hfun, hset, MeasureTheory.setIntegral_indicator measurableSet_Ici, hinter,
    MeasureTheory.integral_const_mul, MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le ht.2]

/-- The Hilbert-space adjoint of `genLocalIntegralL2` on `L²([a, b])` is `genLocalAdjointL2`. -/
theorem adjoint_genLocalIntegralL2 {T : ℝ → ℝ → ℝ} {α a b : ℝ}
    (hTcont : ContinuousOn (fun ω ↦ T ω α) (Set.Icc a b))
    (hTpos : ∀ ω ∈ Set.Icc a b, 0 < T ω α) :
    ContinuousLinearMap.adjoint (genLocalIntegralL2 hTcont hTpos) =
      genLocalAdjointL2 hTcont hTpos := by
  rw [genLocalIntegralL2_def, genLocalAdjointL2_def,
    MeasureTheory.adjoint_hilbertSchmidtIntegralCLM]
  congr 1
  refine (MeasureTheory.adjointKernelL2_eq_iff).2 ?_
  have hswap := (Measure.measurePreserving_swap (μ := iccMeasure a b)
    (ν := iccMeasure a b)).quasiMeasurePreserving.ae_eq_comp
    (coeFn_genLocalKernelL2 hTcont hTpos)
  filter_upwards [hswap, coeFn_genLocalAdjointKernelL2 hTcont hTpos] with q hq1 hq2
  have hq1' : genLocalKernelL2 hTcont hTpos q.swap = genLocalKernel T α q.2 q.1 := hq1
  have hq2' : genLocalAdjointKernelL2 hTcont hTpos q = genLocalAdjointKernel T α q.1 q.2 := hq2
  simp only [starRingEnd_apply, star_trivial, hq1', hq2']
  rfl

/-- Inner-product adjoint identity on `L²([a, b])`:
`⟪genLocalIntegralL2 ... u, v⟫_ℝ = ⟪u, genLocalAdjointL2 ... v⟫_ℝ`. -/
theorem inner_genLocalIntegralL2_eq {T : ℝ → ℝ → ℝ} {α a b : ℝ}
    (hTcont : ContinuousOn (fun ω ↦ T ω α) (Set.Icc a b))
    (hTpos : ∀ ω ∈ Set.Icc a b, 0 < T ω α) (u v : L2Icc a b) :
    ⟪genLocalIntegralL2 hTcont hTpos u, v⟫_ℝ = ⟪u, genLocalAdjointL2 hTcont hTpos v⟫_ℝ := by
  rw [← ContinuousLinearMap.adjoint_inner_right, adjoint_genLocalIntegralL2]

/-- Explicit interval-integral form of the adjoint pairing on `L²([a, b])` for `a ≤ b`:
`∫ t in a..b, genLocalIntegral T α a u t * v t =
  ∫ t in a..b, u t * ((T t α)⁻¹ * ∫ s in t..b, v s)`. -/
theorem inner_genLocalIntegralL2_integral_eq {T : ℝ → ℝ → ℝ} {α a b : ℝ} (hab : a ≤ b)
    (hTcont : ContinuousOn (fun ω ↦ T ω α) (Set.Icc a b))
    (hTpos : ∀ ω ∈ Set.Icc a b, 0 < T ω α) (u v : L2Icc a b) :
    ∫ t in a..b, genLocalIntegral T α a u t * v t =
      ∫ t in a..b, u t * ((T t α)⁻¹ * ∫ s in t..b, v s) := by
  have hL : ⟪genLocalIntegralL2 hTcont hTpos u, v⟫_ℝ =
      ∫ t in a..b, genLocalIntegral T α a u t * v t := by
    rw [MeasureTheory.L2.inner_def]
    have h1 : (fun t ↦ inner ℝ ((genLocalIntegralL2 hTcont hTpos u) t) (v t)) =ᵐ[iccMeasure a b]
        fun t ↦ genLocalIntegral T α a u t * v t := by
      filter_upwards [coeFn_genLocalIntegralL2 hTcont hTpos u] with t ht
      rw [Real.inner_apply, ht]
    have hset : ∫ t, genLocalIntegral T α a u t * v t ∂iccMeasure a b =
        ∫ t in Set.Icc a b, genLocalIntegral T α a u t * v t := rfl
    rw [integral_congr_ae h1, hset, MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hab]
  have hR : ⟪u, genLocalAdjointL2 hTcont hTpos v⟫_ℝ =
      ∫ t in a..b, u t * ((T t α)⁻¹ * ∫ s in t..b, v s) := by
    rw [MeasureTheory.L2.inner_def]
    have h2 : (fun t ↦ inner ℝ (u t) ((genLocalAdjointL2 hTcont hTpos v) t)) =ᵐ[iccMeasure a b]
        fun t ↦ u t * ((T t α)⁻¹ * ∫ s in t..b, v s) := by
      filter_upwards [coeFn_genLocalAdjointL2 hTcont hTpos v] with t ht
      rw [Real.inner_apply, ht]
    have hset : ∫ t, u t * ((T t α)⁻¹ * ∫ s in t..b, v s) ∂iccMeasure a b =
        ∫ t in Set.Icc a b, u t * ((T t α)⁻¹ * ∫ s in t..b, v s) := rfl
    rw [integral_congr_ae h2, hset, MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hab]
  rw [← hL, ← hR, inner_genLocalIntegralL2_eq]

private lemma integrable_inv_sq_prod {T : ℝ → ℝ → ℝ} {α a b : ℝ}
    (hTcont : ContinuousOn (fun ω ↦ T ω α) (Set.Icc a b))
    (hTpos : ∀ ω ∈ Set.Icc a b, 0 < T ω α) :
    Integrable (fun p : ℝ × ℝ ↦ (T p.2 α ^ 2)⁻¹) ((iccMeasure a b).prod (iccMeasure a b)) := by
  have : IsFiniteMeasure (iccMeasure a b) := isFiniteMeasure_iccMeasure a b
  have hTsq : ContinuousOn (fun ω ↦ (T ω α ^ 2)⁻¹) (Set.Icc a b) :=
    (hTcont.pow 2).inv₀ fun ω hω ↦ pow_ne_zero 2 (hTpos ω hω).ne'
  have hmeas : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ (T p.2 α ^ 2)⁻¹)
      ((iccMeasure a b).prod (iccMeasure a b)) :=
    (hTsq.aestronglyMeasurable measurableSet_Icc).comp_snd
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hTsq
  refine (MemLp.of_bound hmeas (max C 0) ?_).integrable le_rfl
  filter_upwards [(Measure.quasiMeasurePreserving_snd (μ := iccMeasure a b)
    (ν := iccMeasure a b)).tendsto_ae.eventually (ae_restrict_mem measurableSet_Icc)] with p hp
  exact (hC p.2 hp).trans (le_max_left C 0)

private lemma integral_sq_genLocalKernel_le {T : ℝ → ℝ → ℝ} {α a b : ℝ} (hab : a ≤ b)
    (hTcont : ContinuousOn (fun ω ↦ T ω α) (Set.Icc a b))
    (hTpos : ∀ ω ∈ Set.Icc a b, 0 < T ω α) :
    ∫ p, (Function.uncurry (genLocalKernel T α) p) ^ 2
        ∂((iccMeasure a b).prod (iccMeasure a b)) ≤
      (b - a) * ∫ ω in a..b, (T ω α ^ 2)⁻¹ := by
  have hint_K2 : Integrable (fun p : ℝ × ℝ ↦ (Function.uncurry (genLocalKernel T α) p) ^ 2)
      ((iccMeasure a b).prod (iccMeasure a b)) :=
    (memLp_genLocalKernel hTcont hTpos).integrable_sq
  have hint_T2 : Integrable (fun p : ℝ × ℝ ↦ (T p.2 α ^ 2)⁻¹)
      ((iccMeasure a b).prod (iccMeasure a b)) :=
    integrable_inv_sq_prod hTcont hTpos
  have hle : ∫ p, (Function.uncurry (genLocalKernel T α) p) ^ 2
        ∂((iccMeasure a b).prod (iccMeasure a b)) ≤
      ∫ p, (T p.2 α ^ 2)⁻¹ ∂((iccMeasure a b).prod (iccMeasure a b)) := by
    refine integral_mono hint_K2 hint_T2 fun p ↦ ?_
    dsimp only [Function.uncurry_def]
    rw [genLocalKernel_apply]
    split_ifs
    · rw [inv_pow]
    · simp [sq_nonneg]
  have hprod : ∫ p, (T p.2 α ^ 2)⁻¹ ∂((iccMeasure a b).prod (iccMeasure a b)) =
      (b - a) * ∫ ω in a..b, (T ω α ^ 2)⁻¹ := by
    rw [integral_prod _ hint_T2]
    dsimp only
    rw [integral_const, smul_eq_mul, iccMeasure_real_univ hab, iccMeasure_def,
      MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]
  exact hle.trans_eq hprod

private lemma norm_genLocalKernelL2_sq_le {T : ℝ → ℝ → ℝ} {α a b : ℝ} (hab : a ≤ b)
    (hTcont : ContinuousOn (fun ω ↦ T ω α) (Set.Icc a b))
    (hTpos : ∀ ω ∈ Set.Icc a b, 0 < T ω α) :
    ‖genLocalKernelL2 hTcont hTpos‖ ^ 2 ≤ (b - a) * ∫ ω in a..b, (T ω α ^ 2)⁻¹ := by
  let K := genLocalKernelL2 hTcont hTpos
  have hnorm_sq : ‖K‖ ^ 2 = ∫ p, (Function.uncurry (genLocalKernel T α) p) ^ 2
      ∂((iccMeasure a b).prod (iccMeasure a b)) := by
    rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_genLocalKernelL2 hTcont hTpos] with p hp
    rw [Real.inner_apply, hp, sq]
  exact hnorm_sq ▸ integral_sq_genLocalKernel_le hab hTcont hTpos

/-- Double-integral $L^2$ kernel bound:
`∫ t in a..b, ∫ ω in a..b, (genLocalKernel T α t ω) ^ 2 ≤ (b - a) * ∫ ω in a..b, (T ω α ^ 2)⁻¹`.
-/
theorem double_integral_sq_genLocalKernel_le {T : ℝ → ℝ → ℝ} {α a b : ℝ} (hab : a ≤ b)
    (hTcont : ContinuousOn (fun ω ↦ T ω α) (Set.Icc a b))
    (hTpos : ∀ ω ∈ Set.Icc a b, 0 < T ω α) :
    ∫ t in a..b, ∫ ω in a..b, (genLocalKernel T α t ω) ^ 2 ≤
      (b - a) * ∫ ω in a..b, (T ω α ^ 2)⁻¹ := by
  have hint_K2 : Integrable (fun p : ℝ × ℝ ↦ (Function.uncurry (genLocalKernel T α) p) ^ 2)
      ((iccMeasure a b).prod (iccMeasure a b)) :=
    (memLp_genLocalKernel hTcont hTpos).integrable_sq
  have hlhs : ∫ t in a..b, ∫ ω in a..b, (genLocalKernel T α t ω) ^ 2 =
      ∫ p, (Function.uncurry (genLocalKernel T α) p) ^ 2
        ∂((iccMeasure a b).prod (iccMeasure a b)) := by
    rw [integral_prod _ hint_K2]
    have hinner : ∀ t : ℝ, ∫ ω in a..b, (genLocalKernel T α t ω) ^ 2 =
        ∫ ω, (genLocalKernel T α t ω) ^ 2 ∂iccMeasure a b := fun t ↦ by
      rw [intervalIntegral.integral_of_le hab, ← MeasureTheory.integral_Icc_eq_integral_Ioc,
        iccMeasure_def]
    simp_rw [hinner, Function.uncurry_apply_pair]
    rw [intervalIntegral.integral_of_le hab, ← MeasureTheory.integral_Icc_eq_integral_Ioc,
      iccMeasure_def]
  exact hlhs.trans_le (integral_sq_genLocalKernel_le hab hTcont hTpos)

/-- Explicit Hilbert–Schmidt norm bound for `genLocalIntegralL2` on `L²([a, b])` (`a ≤ b`). -/
theorem hilbertSchmidtNorm_genLocalIntegralL2_le {T : ℝ → ℝ → ℝ} {α a b : ℝ} (hab : a ≤ b)
    (hTcont : ContinuousOn (fun ω ↦ T ω α) (Set.Icc a b))
    (hTpos : ∀ ω ∈ Set.Icc a b, 0 < T ω α) :
    (genLocalIntegralL2 hTcont hTpos).hilbertSchmidtNorm ≤
      Real.sqrt ((b - a) * ∫ ω in a..b, (T ω α ^ 2)⁻¹) := by
  rw [genLocalIntegralL2_def]
  refine (MeasureTheory.hilbertSchmidtNorm_hilbertSchmidtIntegralCLM_le
    (genLocalKernelL2 hTcont hTpos)).trans ?_
  rw [← Real.sqrt_sq (norm_nonneg (genLocalKernelL2 hTcont hTpos))]
  exact Real.sqrt_le_sqrt (norm_genLocalKernelL2_sq_le hab hTcont hTpos)

/-- Operator-norm bound for `genLocalIntegralL2` on `L²([a, b])` (`a ≤ b`). -/
theorem norm_genLocalIntegralL2_le {T : ℝ → ℝ → ℝ} {α a b : ℝ} (hab : a ≤ b)
    (hTcont : ContinuousOn (fun ω ↦ T ω α) (Set.Icc a b))
    (hTpos : ∀ ω ∈ Set.Icc a b, 0 < T ω α) :
    ‖genLocalIntegralL2 hTcont hTpos‖ ≤
      Real.sqrt ((b - a) * ∫ ω in a..b, (T ω α ^ 2)⁻¹) := by
  rw [genLocalIntegralL2_def]
  refine (MeasureTheory.norm_hilbertSchmidtIntegralCLM_apply_le
    (genLocalKernelL2 hTcont hTpos)).trans ?_
  rw [← Real.sqrt_sq (norm_nonneg (genLocalKernelL2 hTcont hTpos))]
  exact Real.sqrt_le_sqrt (norm_genLocalKernelL2_sq_le hab hTcont hTpos)

/-- Compactness of the generalized fractional integral operator `genLocalIntegralL2` on
`L²([a, b])`. -/
theorem isCompactOperator_genLocalIntegralL2 {T : ℝ → ℝ → ℝ} {α a b : ℝ}
    (hTcont : ContinuousOn (fun ω ↦ T ω α) (Set.Icc a b))
    (hTpos : ∀ ω ∈ Set.Icc a b, 0 < T ω α) :
    IsCompactOperator (genLocalIntegralL2 hTcont hTpos) := by
  rw [genLocalIntegralL2_def]
  exact MeasureTheory.isCompactOperator_hilbertSchmidtIntegralCLM _

end HilbertSchmidtAndAdjoint

/-! ### 5. Linear Generalized Fractional Differential Equation -/

section LinearODE

/-- Closed-form solution family `linearGenSol T α a p q C t` for the linear generalized
fractional differential equation `G_T^α y + p(t) y = q(t)` with initial value `y a = C`. -/
noncomputable def linearGenSol (T : ℝ → ℝ → ℝ) (α a : ℝ) (p q : ℝ → ℝ) (C t : ℝ) : ℝ :=
  Real.exp (-genLocalIntegral T α a p t) *
    (genLocalIntegral T α a (fun ω ↦ q ω * Real.exp (genLocalIntegral T α a p ω)) t + C)

/-- Definitional unfolding formula for `linearGenSol`. -/
theorem linearGenSol_def (T : ℝ → ℝ → ℝ) (α a : ℝ) (p q : ℝ → ℝ) (C t : ℝ) :
    linearGenSol T α a p q C t = Real.exp (-genLocalIntegral T α a p t) *
      (genLocalIntegral T α a (fun ω ↦ q ω * Real.exp (genLocalIntegral T α a p ω)) t + C) :=
  rfl

/-- Pointwise evaluation formula for `linearGenSol`. -/
@[simp, grind =]
theorem linearGenSol_apply (T : ℝ → ℝ → ℝ) (α a : ℝ) (p q : ℝ → ℝ) (C t : ℝ) :
    linearGenSol T α a p q C t = Real.exp (-genLocalIntegral T α a p t) *
      (genLocalIntegral T α a (fun ω ↦ q ω * Real.exp (genLocalIntegral T α a p ω)) t + C) :=
  rfl

/-- Initial value at `t = a`: `linearGenSol T α a p q C a = C`. -/
theorem linearGenSol_self (T : ℝ → ℝ → ℝ) (α a : ℝ) (p q : ℝ → ℝ) (C : ℝ) :
    linearGenSol T α a p q C a = C := by
  simp [linearGenSol_apply]

/-- Verification of the linear equation `G_T^α y + p(t) y = q(t)` for `linearGenSol`: for
continuous `p`, `q`, positive continuous `T · α` on `I`, `a, t ∈ I`, and `0 < α ≤ 1`,
`linearGenSol T α a p q C` has generalized local derivative `q t - p t * linearGenSol ... t`. -/
theorem hasGenLocalDerivWithinAt_linearGenSol {T : ℝ → ℝ → ℝ} {α a t : ℝ} {p q : ℝ → ℝ}
    {I : Set ℝ} (hI : I.OrdConnected) (ha : a ∈ I) (ht : t ∈ I) (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hTcont : ContinuousOn (fun ω ↦ T ω α) I) (hTpos : ∀ ω ∈ I, 0 < T ω α)
    (hp : ContinuousOn p I) (hq : ContinuousOn q I) (C : ℝ) :
    HasGenLocalDerivWithinAt T α (linearGenSol T α a p q C) I
      (q t - p t * linearGenSol T α a p q C t) t := by
  have hTne : ∀ ω ∈ I, T ω α ≠ 0 := fun ω hω ↦ (hTpos ω hω).ne'
  let P : ℝ → ℝ := genLocalIntegral T α a p
  have hP_cont : ContinuousOn P I :=
    continuousOn_genLocalIntegral hI ha (hp.locallyIntegrableOn hI.measurableSet) hTcont hTne
  have hP_deriv : HasGenLocalDerivWithinAt T α P I (p t) t :=
    hasGenLocalDerivWithinAt_genLocalIntegral hI ha ht hα0 hα1 hTcont hTpos hp
  have hE_deriv : HasGenLocalDerivWithinAt T α (fun s ↦ Real.exp (-P s)) I
      ((-Real.exp (-P t)) * p t) t := by
    have hcomp : HasDerivAt (fun u : ℝ ↦ Real.exp (-u)) (Real.exp (-P t) * -1) (P t) :=
      HasDerivAt.comp (P t) (Real.hasDerivAt_exp (-P t)) (hasDerivAt_neg (P t))
    have hd := HasDerivAt.comp_hasGenLocalDerivWithinAt_real hα0 hα1 ht (hTpos t ht) hP_deriv hcomp
    rw [show Real.exp (-P t) * -1 * p t = (-Real.exp (-P t)) * p t by ring] at hd
    exact hd
  let Q : ℝ → ℝ := genLocalIntegral T α a (fun ω ↦ q ω * Real.exp (P ω))
  have hqE_cont : ContinuousOn (fun ω ↦ q ω * Real.exp (P ω)) I :=
    hq.mul (Real.continuous_exp.comp_continuousOn hP_cont)
  have hQ_deriv : HasGenLocalDerivWithinAt T α Q I (q t * Real.exp (P t)) t :=
    hasGenLocalDerivWithinAt_genLocalIntegral hI ha ht hα0 hα1 hTcont hTpos hqE_cont
  have hQC_deriv : HasGenLocalDerivWithinAt T α (fun s ↦ Q s + C) I (q t * Real.exp (P t)) t := by
    have hconst := hasGenLocalDerivWithinAt_const (T := T) hα0 C I t
    simpa using hQ_deriv.linear_comb 1 1 hconst
  have hmul := hE_deriv.mul ht hα0 hα1 (hTpos t ht) hQC_deriv
  have heq : (fun s ↦ Real.exp (-P s) * (Q s + C)) =ᶠ[𝓝[I] t] linearGenSol T α a p q C :=
    Eventually.of_forall fun s ↦ rfl
  have hexp : Real.exp (-P t) * Real.exp (P t) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hderiv_val :
      Real.exp (-P t) * (q t * Real.exp (P t)) + (Q t + C) * (-Real.exp (-P t) * p t) =
      q t - p t * linearGenSol T α a p q C t := by
    simp only [linearGenSol_apply]
    calc
      Real.exp (-P t) * (q t * Real.exp (P t)) + (Q t + C) * (-Real.exp (-P t) * p t)
        = q t * (Real.exp (-P t) * Real.exp (P t)) -
            p t * (Real.exp (-P t) * (Q t + C)) := by ring
      _ = q t - p t * (Real.exp (-P t) * (Q t + C)) := by rw [hexp, mul_one]
  rw [hderiv_val] at hmul
  exact hmul.congr_of_eventuallyEq heq

/-- Totalized generalized derivative form of `hasGenLocalDerivWithinAt_linearGenSol` on a
nontrivial interval `I`. -/
theorem genLocalDerivWithin_linearGenSol {T : ℝ → ℝ → ℝ} {α a t : ℝ} {p q : ℝ → ℝ}
    {I : Set ℝ} (hI : I.OrdConnected) (hIn : I.Nontrivial) (ha : a ∈ I) (ht : t ∈ I)
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hTcont : ContinuousOn (fun ω ↦ T ω α) I)
    (hTpos : ∀ ω ∈ I, 0 < T ω α) (hp : ContinuousOn p I) (hq : ContinuousOn q I) (C : ℝ) :
    genLocalDerivWithin T α (linearGenSol T α a p q C) I t +
        p t * linearGenSol T α a p q C t = q t := by
  have hd := (hasGenLocalDerivWithinAt_linearGenSol hI ha ht hα0 hα1 hTcont hTpos hp hq
    C).genLocalDerivWithin hI hIn ht (hTpos t ht)
  rw [hd]
  ring

/-- Uniqueness for the linear generalized fractional ODE `G_T^α y + p(t) y = q(t)`: any function `y`
satisfying `HasGenLocalDerivWithinAt T α y I (q t - p t * y t) t` for all `t ∈ I` agrees on `I`
with `linearGenSol T α a p q (y a)`. -/
theorem eqOn_linearGenSol_of_hasGenLocalDerivWithinAt {T : ℝ → ℝ → ℝ} {α a : ℝ}
    {p q y : ℝ → ℝ} {I : Set ℝ} (hI : I.OrdConnected) (ha : a ∈ I) (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hTcont : ContinuousOn (fun ω ↦ T ω α) I) (hTpos : ∀ ω ∈ I, 0 < T ω α)
    (hp : ContinuousOn p I) (hq : ContinuousOn q I)
    (hy : ∀ t ∈ I, HasGenLocalDerivWithinAt T α y I (q t - p t * y t) t) :
    Set.EqOn y (linearGenSol T α a p q (y a)) I := by
  have hTne : ∀ ω ∈ I, T ω α ≠ 0 := fun ω hω ↦ (hTpos ω hω).ne'
  let P : ℝ → ℝ := genLocalIntegral T α a p
  have hP_cont : ContinuousOn P I :=
    continuousOn_genLocalIntegral hI ha (hp.locallyIntegrableOn hI.measurableSet) hTcont hTne
  let μ : ℝ → ℝ := fun t ↦ Real.exp (P t)
  have hμ_deriv : ∀ t ∈ I, HasGenLocalDerivWithinAt T α μ I (p t * μ t) t := fun t ht ↦ by
    have hP_d := hasGenLocalDerivWithinAt_genLocalIntegral hI ha ht hα0 hα1 hTcont hTpos hp
    have hd := HasDerivAt.comp_hasGenLocalDerivWithinAt_real hα0 hα1 ht (hTpos t ht) hP_d
      (Real.hasDerivAt_exp (P t))
    rw [show Real.exp (P t) * p t = p t * μ t by simp only [μ]; ring] at hd
    exact hd
  let z : ℝ → ℝ := fun t ↦ y t * μ t
  have hz_deriv : ∀ t ∈ I, HasGenLocalDerivWithinAt T α z I (q t * μ t) t := fun t ht ↦ by
    have hmul := (hy t ht).mul ht hα0 hα1 (hTpos t ht) (hμ_deriv t ht)
    rw [show y t * (p t * μ t) + μ t * (q t - p t * y t) = q t * μ t by ring] at hmul
    exact hmul
  have hqμ_loc : LocallyIntegrableOn (fun ω ↦ q ω * μ ω) I volume :=
    (hq.mul (Real.continuous_exp.comp_continuousOn hP_cont)).locallyIntegrableOn hI.measurableSet
  intro t ht
  have hint := genLocalIntegral_of_hasGenLocalDerivWithinAt hI ha ht hα0 hα1 hTcont hTpos
    hz_deriv hqμ_loc
  have hPa : P a = 0 := genLocalIntegral_self T α a p
  have hμa : μ a = 1 := by simp [μ, hPa]
  have hyμ : y t * μ t =
      genLocalIntegral T α a (fun ω ↦ q ω * Real.exp (P ω)) t + y a := by
    dsimp only [z] at hint
    rw [hμa, mul_one] at hint
    linarith [hint]
  have hexp : Real.exp (-P t) * μ t = 1 := by
    simp only [μ, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
  calc
    y t = (Real.exp (-P t) * μ t) * y t := by rw [hexp, one_mul]
    _ = Real.exp (-P t) * (y t * μ t) := by ring
    _ = Real.exp (-P t) * (genLocalIntegral T α a (fun ω ↦ q ω * Real.exp (P ω)) t + y a) := by
        rw [hyμ]
    _ = linearGenSol T α a p q (y a) t := rfl

/-- Complete characterization of initial-value solutions to `G_T^α y + p(t) y = q(t)` on `I`. -/
theorem linearGenSol_eq_iff {T : ℝ → ℝ → ℝ} {α a C : ℝ} {p q y : ℝ → ℝ} {I : Set ℝ}
    (hI : I.OrdConnected) (ha : a ∈ I) (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hTcont : ContinuousOn (fun ω ↦ T ω α) I) (hTpos : ∀ ω ∈ I, 0 < T ω α)
    (hp : ContinuousOn p I) (hq : ContinuousOn q I) :
    ((∀ t ∈ I, HasGenLocalDerivWithinAt T α y I (q t - p t * y t) t) ∧ y a = C) ↔
      Set.EqOn y (linearGenSol T α a p q C) I := by
  constructor
  · rintro ⟨hy, hya⟩
    simpa only [hya] using eqOn_linearGenSol_of_hasGenLocalDerivWithinAt hI ha hα0 hα1 hTcont
      hTpos hp hq hy
  · intro heq
    refine ⟨fun t ht ↦ ?_, (heq ha).trans (linearGenSol_self T α a p q C)⟩
    have hsol := hasGenLocalDerivWithinAt_linearGenSol hI ha ht hα0 hα1 hTcont hTpos hp hq C
    have hev : linearGenSol T α a p q C =ᶠ[𝓝[I] t] y :=
      eventually_nhdsWithin_of_forall fun s hs ↦ (heq hs).symm
    rw [← heq ht] at hsol
    exact hsol.congr_of_eventuallyEq hev

/-- Uniqueness in terms of `GenLocalDifferentiableWithinAt` and `genLocalDerivWithin`: any
`G_T^α`-differentiable solution `y` of `genLocalDerivWithin T α y I t + p t * y t = q t` on `I`
agrees on `I` with `linearGenSol T α a p q (y a)`. -/
theorem eqOn_linearGenSol_of_genLocalDerivWithin {T : ℝ → ℝ → ℝ} {α a : ℝ} {p q y : ℝ → ℝ}
    {I : Set ℝ} (hI : I.OrdConnected) (ha : a ∈ I) (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hTcont : ContinuousOn (fun ω ↦ T ω α) I) (hTpos : ∀ ω ∈ I, 0 < T ω α)
    (hp : ContinuousOn p I) (hq : ContinuousOn q I)
    (hydiff : ∀ t ∈ I, GenLocalDifferentiableWithinAt T α y I t)
    (hyeq : ∀ t ∈ I, genLocalDerivWithin T α y I t + p t * y t = q t) :
    Set.EqOn y (linearGenSol T α a p q (y a)) I := by
  refine eqOn_linearGenSol_of_hasGenLocalDerivWithinAt hI ha hα0 hα1 hTcont hTpos hp hq
    fun t ht ↦ ?_
  have hd := (hydiff t ht).hasGenLocalDerivWithinAt
  have heq : genLocalDerivWithin T α y I t = q t - p t * y t := by linarith [hyeq t ht]
  rwa [heq] at hd

end LinearODE

end Papers.arxiv_2307_15755
