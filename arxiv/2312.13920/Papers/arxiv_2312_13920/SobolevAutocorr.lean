module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Sophie Grivaux, Étienne Matheron, Quentin Menet,
"Orthogonality of invariant measures for weighted shifts", arXiv:2312.13920 (v1),
https://arxiv.org/abs/2312.13920. Original paper copyright (c) 2023 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import TauCeti.Analysis.Sobolev.W1p.Basic
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Sobolev.DifferenceQuotient
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval
import TauCeti.Analysis.Sobolev.WeakDeriv.Removable
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.Lp.Translation

/-!
# Autocorrelation Regularity and First-Order Sobolev Characterization on the Real Line

Formalizes the autocorrelation operator
$\mathcal{P}h(\alpha) = \int_{\mathbb{R}} h(x) h(x + \alpha)\,dx$ for $h \in L^2(\mathbb{R})$, its
regularity and small-shift asymptotics in terms of $W^{1,2}(\mathbb{R})$, its frequency-side
cosine-integral counterpart, and its one-sided jump-derivative formula for piecewise-$C^1$
functions.

## Main declarations

- `MemW12Real`: membership predicate for $W^{1,2}(\mathbb{R})$, proved equivalent to representation
  in `TauCeti.W1p volume ⊤ 2` (`memW12Real_iff_exists_w1p`).
- `autocorr`: autocorrelation $\mathcal{P}h(\alpha)$, continuity, evenness, Cauchy--Schwarz bound,
  and $L^2$-difference identity.
- `contDiff_two_autocorr`, `deriv_autocorr_zero`, `deriv_deriv_autocorr_zero_lt_zero`,
  `exists_pos_isEquivalent_sq_norm_sub_autocorr`: $C^2$ regularity and quadratic asymptotics near
  $0$ for non-zero $h \in W^{1,2}(\mathbb{R})$.
- `tendsto_sq_norm_sub_autocorr_div_sq_atTop`,
  `exists_pos_eventually_mul_sq_le_sq_norm_sub_autocorr`,
  `exists_pos_eventually_mul_sq_le_integral_norm_sq_mul_one_sub_cos`: divergence outside
  $W^{1,2}(\mathbb{R})$ and universal local quadratic lower bounds near $0$.
- `exists_tendsto_nhdsLT_and_nhdsGT_of_contDiffOn_compl_finset`,
  `hasDerivWithinAt_autocorr_Ici_zero`, `hasDerivWithinAt_autocorr_Iic_zero`,
  `memW12Real_iff_forall_eq_of_contDiffOn_compl_finset`,
  `derivWithin_autocorr_zero_of_not_exists_continuous_ae_eq`: one-sided jump derivative formula
  $-\frac{1}{2}\sum_{u \in S} (r(u) - l(u))^2$ and strict signs at $0$.

## Source correspondence

Corresponds to Section 5.4 (Lemma `\label{bizarre}`, its Corollary, and the Plancherel remark at
line 926) of `Orthogonal-Shifts-Grivaux-Matheron-Menet.tex`
(`arXiv:2312.13920v1`).

## Formalization notes

None.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter TopologicalSpace
open scoped Topology ENNReal InnerProductSpace ContDiff Interval

namespace Papers.arxiv_2312_13920

/-! ### Real `W^{1,2}(ℝ)` predicate and equivalence with `TauCeti.W1p` -/

/-- A function `h : ℝ → ℝ` belongs to the Sobolev space `W^{1,2}(ℝ)` if both `h` and a weak
derivative `g` of `h` on `ℝ` belong to `L²(ℝ)`. -/
def MemW12Real (h : ℝ → ℝ) : Prop :=
  MemLp h 2 volume ∧ ∃ g : ℝ → ℝ, MemLp g 2 volume ∧ TauCeti.HasWeakLineDerivOn volume ⊤ h g 1

/-- Unfolding characterization of `MemW12Real`. -/
theorem memW12Real_def (h : ℝ → ℝ) :
    MemW12Real h ↔
      MemLp h 2 volume ∧
        ∃ g : ℝ → ℝ, MemLp g 2 volume ∧ TauCeti.HasWeakLineDerivOn volume ⊤ h g 1 := by
  rfl

/-- Every function in `W^{1,2}(ℝ)` belongs to `L²(ℝ)`. -/
theorem MemW12Real.memLp {h : ℝ → ℝ} (hh : MemW12Real h) : MemLp h 2 volume :=
  hh.1

/-- Membership in `W^{1,2}(ℝ)` is invariant under almost-everywhere equality. -/
theorem MemW12Real.congr_ae {h₁ h₂ : ℝ → ℝ} (h : h₁ =ᵐ[volume] h₂) :
    MemW12Real h₁ ↔ MemW12Real h₂ := by
  have htop : volume.restrict ((⊤ : Opens ℝ) : Set ℝ) = volume := by
    rw [Opens.coe_top, Measure.restrict_univ]
  refine ⟨fun ⟨hm, g, hg, hgw⟩ ↦ ⟨hm.ae_eq h, g, hg, hgw.congr_ae (by rwa [htop])⟩,
    fun ⟨hm, g, hg, hgw⟩ ↦ ⟨hm.ae_eq h.symm, g, hg, hgw.congr_ae (by rw [htop]; exact h.symm)⟩⟩

@[simp]
theorem memW12Real_zero : MemW12Real 0 :=
  ⟨MemLp.zero, 0, MemLp.zero, TauCeti.hasWeakLineDerivOn_zero⟩

/-- Sum of two functions in `W^{1,2}(ℝ)` lies in `W^{1,2}(ℝ)`. -/
theorem MemW12Real.add {h₁ h₂ : ℝ → ℝ} (hh₁ : MemW12Real h₁) (hh₂ : MemW12Real h₂) :
    MemW12Real (h₁ + h₂) := by
  rcases hh₁ with ⟨hm₁, g₁, hg₁, hgw₁⟩
  rcases hh₂ with ⟨hm₂, g₂, hg₂, hgw₂⟩
  exact ⟨hm₁.add hm₂, g₁ + g₂, hg₁.add hg₂, hgw₁.add hgw₂⟩

/-- Negation of a function in `W^{1,2}(ℝ)` lies in `W^{1,2}(ℝ)`. -/
theorem MemW12Real.neg {h : ℝ → ℝ} (hh : MemW12Real h) : MemW12Real (-h) := by
  rcases hh with ⟨hm, g, hg, hgw⟩
  exact ⟨hm.neg, -g, hg.neg, hgw.neg⟩

/-- Difference of two functions in `W^{1,2}(ℝ)` lies in `W^{1,2}(ℝ)`. -/
theorem MemW12Real.sub {h₁ h₂ : ℝ → ℝ} (hh₁ : MemW12Real h₁) (hh₂ : MemW12Real h₂) :
    MemW12Real (h₁ - h₂) := by
  simpa only [sub_eq_add_neg] using hh₁.add hh₂.neg

/-- `MemW12Real h` is equivalent to `h` being represented almost everywhere by the value component
of an element of `TauCeti.W1p volume ⊤ 2`. -/
theorem memW12Real_iff_exists_w1p {h : ℝ → ℝ} :
    MemW12Real h ↔
      ∃ u : TauCeti.W1p volume (⊤ : Opens ℝ) 2,
        (TauCeti.W1p.value u : ℝ → ℝ) =ᵐ[volume] h := by
  have htop : volume.restrict ((⊤ : Opens ℝ) : Set ℝ) = volume := by
    rw [Opens.coe_top, Measure.restrict_univ]
  constructor
  · rintro ⟨hh, g, hg, hgw⟩
    have hh' : MemLp h 2 (volume.restrict (⊤ : Opens ℝ)) := by rwa [htop]
    have hg' : MemLp g 2 (volume.restrict (⊤ : Opens ℝ)) := by rwa [htop]
    have hfderiv : TauCeti.HasWeakFDerivOn volume (⊤ : Opens ℝ) h (fun x ↦ innerSL ℝ (g x)) := by
      rw [TauCeti.hasWeakFDerivOn_iff]
      intro v
      have hv : TauCeti.HasWeakLineDerivOn volume (⊤ : Opens ℝ) h
          (fun x ↦ innerSL ℝ (g x) v) (v • (1 : ℝ)) :=
        (hgw.smul_direction v).congr_ae_deriv
          (Eventually.of_forall fun x ↦ by simp [innerSL_apply_apply])
      simpa only [smul_eq_mul, mul_one] using hv
    have hmk : TauCeti.HasWeakFDerivOn volume (⊤ : Opens ℝ) (hh'.toLp h)
        (fun x ↦ innerSL ℝ (hg'.toLp g x)) :=
      (hfderiv.congr_ae hh'.coeFn_toLp.symm).congr_ae_deriv
        (hg'.coeFn_toLp.mono fun x hx ↦ by dsimp only; rw [hx])
    refine ⟨TauCeti.W1p.mk (hh'.toLp h) (hg'.toLp g) hmk, ?_⟩
    rw [TauCeti.W1p.value_mk]
    exact hh'.coeFn_toLp.filter_mono (ae_mono htop.ge)
  · rintro ⟨u, hu⟩
    have hmem : MemLp h 2 volume := (TauCeti.W1p.memLp_value u).ae_eq hu
    have hgmem : MemLp (TauCeti.W1p.gradient u : ℝ → ℝ) 2 volume := by
      simpa only [htop] using Lp.memLp (TauCeti.W1p.gradient u)
    have hgw1 : TauCeti.HasWeakLineDerivOn volume (⊤ : Opens ℝ)
        (TauCeti.W1p.value u) (TauCeti.W1p.gradient u) 1 :=
      ((TauCeti.W1p.hasWeakFDerivOn u).hasWeakLineDerivOn (1 : ℝ)).congr_ae_deriv
        (Eventually.of_forall fun x ↦ by simp [innerSL_apply_apply])
    exact ⟨hmem, TauCeti.W1p.gradient u, hgmem,
      hgw1.congr_ae (hu.filter_mono (ae_mono htop.le))⟩

private theorem intervalIntegrable_of_locallyIntegrable {g : ℝ → ℝ}
    (hg : LocallyIntegrable g volume) (a b : ℝ) : IntervalIntegrable g volume a b :=
  ⟨(hg.integrableOn_isCompact isCompact_Icc).mono_set Ioc_subset_Icc_self,
    (hg.integrableOn_isCompact isCompact_Icc).mono_set Ioc_subset_Icc_self⟩

/-- Every function in `W^{1,2}(ℝ)` admits a globally continuous representative on `ℝ`. -/
theorem MemW12Real.exists_continuous_ae_eq {h : ℝ → ℝ} (hh : MemW12Real h) :
    ∃ w : ℝ → ℝ, Continuous w ∧ h =ᵐ[volume] w := by
  rcases hh with ⟨_, g, hg, hgw⟩
  obtain ⟨c, hc⟩ := hgw.exists_ae_eq_add_intervalIntegral_top 0
  exact ⟨fun t ↦ c + ∫ s in (0 : ℝ)..t, g s,
    continuous_const.add (intervalIntegral.continuous_primitive
      (intervalIntegrable_of_locallyIntegrable (hg.locallyIntegrable one_le_two)) 0), hc⟩

/-- If `h ∈ L²(ℝ)` has an almost-everywhere vanishing weak derivative on `ℝ`, then `h = 0` almost
everywhere. -/
theorem ae_eq_zero_of_memLp_of_hasWeakLineDerivOn_ae_eq_zero {h g : ℝ → ℝ}
    (hh : MemLp h 2 volume) (hg : TauCeti.HasWeakLineDerivOn volume ⊤ h g 1)
    (hg0 : g =ᵐ[volume] 0) : h =ᵐ[volume] 0 := by
  have htop : volume.restrict ((⊤ : Opens ℝ) : Set ℝ) = volume := by
    rw [Opens.coe_top, Measure.restrict_univ]
  have hg_zero := hg.congr_ae_deriv (w := 0) (by rw [htop]; exact hg0)
  obtain ⟨c, hc⟩ := hg_zero.exists_ae_eq_add_intervalIntegral_top 0
  have hconst : h =ᵐ[volume] fun _ : ℝ ↦ c := hc.mono fun _ ht ↦ by simpa using ht
  have hmem_c : MemLp (fun _ : ℝ ↦ c) 2 volume := hh.ae_eq hconst
  rcases eq_or_ne c 0 with rfl | hc0
  · exact hconst
  · rw [memLp_const_iff (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by simp : (2 : ℝ≥0∞) ≠ ⊤)] at hmem_c
    exact hmem_c.elim (fun h ↦ (hc0 h).elim) (by simp)

/-! ### Autocorrelation operator and basic properties -/

/-- The autocorrelation function `𝒫h(α) = ∫ x, h x * h (x + α)` on `ℝ`. -/
def autocorr (h : ℝ → ℝ) (α : ℝ) : ℝ :=
  ∫ x, h x * h (x + α)

/-- Unfolding formula for `autocorr`. -/
theorem autocorr_def (h : ℝ → ℝ) (α : ℝ) :
    autocorr h α = ∫ x, h x * h (x + α) := by
  rfl

/-- Autocorrelation depends only on the almost-everywhere equivalence class of `h`. -/
theorem autocorr_congr_ae {h₁ h₂ : ℝ → ℝ} (h : h₁ =ᵐ[volume] h₂) :
    autocorr h₁ = autocorr h₂ := by
  ext α
  refine integral_congr_ae ?_
  filter_upwards [h,
    (measurePreserving_add_right volume α).quasiMeasurePreserving.ae_eq_comp h] with x hx₁ hx₂
  simp only [Function.comp_apply] at hx₂
  rw [hx₁, hx₂]

@[simp]
theorem autocorr_zero (h : ℝ → ℝ) : autocorr h 0 = ∫ x, h x ^ 2 := by
  simp [autocorr, sq]

@[simp]
theorem autocorr_neg (h : ℝ → ℝ) (α : ℝ) : autocorr h (-α) = autocorr h α := by
  simp only [autocorr]
  rw [← integral_add_right_eq_self (fun x ↦ h x * h (x + -α)) α]
  congr 1 with x
  rw [add_neg_cancel_right, mul_comm]

/-- For every `h : ℝ → ℝ`, `autocorr h` is an even function. -/
theorem autocorr_even (h : ℝ → ℝ) : Function.Even (autocorr h) :=
  fun α ↦ autocorr_neg h α

private theorem crossCorr_eq_inner {u v : ℝ → ℝ} (hu : MemLp u 2 volume) (hv : MemLp v 2 volume)
    (α : ℝ) : ∫ x, u x * v (x + α) = ⟪hu.toLp u, volume.translateLp 2 α (hv.toLp v)⟫_ℝ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hu.coeFn_toLp, hv.coeFn_translateLp_toLp α] with x hux hvx
  rw [hux, hvx, RCLike.inner_apply, conj_trivial, mul_comm]

private theorem continuous_crossCorr {u v : ℝ → ℝ} (hu : MemLp u 2 volume)
    (hv : MemLp v 2 volume) : Continuous (fun α ↦ ∫ x, u x * v (x + α)) := by
  simp_rw [crossCorr_eq_inner hu hv]
  exact continuous_const.inner (Measure.continuous_translateLp (by simp) (hv.toLp v))

private theorem norm_toLp_sq {h : ℝ → ℝ} (hh : MemLp h 2 volume) :
    ‖hh.toLp h‖ ^ 2 = ∫ x, h x ^ 2 := by
  rw [← Lp.integral_norm_sq_eq_norm_sq (hh.toLp h)]
  refine integral_congr_ae (hh.coeFn_toLp.mono fun x hx ↦ ?_)
  dsimp only
  rw [hx, Real.norm_eq_abs, sq_abs]

/-- For `h ∈ L²(ℝ)`, the autocorrelation `autocorr h` is continuous on `ℝ`. -/
theorem continuous_autocorr {h : ℝ → ℝ} (hh : MemLp h 2 volume) :
    Continuous (autocorr h) :=
  continuous_crossCorr hh hh

/-- Cauchy--Schwarz upper bound: `autocorr h α ≤ ∫ x, h x ^ 2` for `h ∈ L²(ℝ)`. -/
theorem autocorr_le_sq_norm {h : ℝ → ℝ} (hh : MemLp h 2 volume) (α : ℝ) :
    autocorr h α ≤ ∫ x, h x ^ 2 := by
  rw [autocorr_def, crossCorr_eq_inner hh hh, ← norm_toLp_sq hh, sq]
  exact (real_inner_le_norm _ _).trans_eq (by rw [LinearIsometryEquiv.norm_map])

/-- Polarization identity for autocorrelation:
`(∫ x, h x ^ 2) - autocorr h α = (1 / 2) * ∫ x, (h x - h (x + α)) ^ 2` for `h ∈ L²(ℝ)`. -/
theorem sq_norm_sub_autocorr_eq_half_integral_sub_sq {h : ℝ → ℝ} (hh : MemLp h 2 volume)
    (α : ℝ) : (∫ x, h x ^ 2) - autocorr h α = (1 / 2) * ∫ x, (h x - h (x + α)) ^ 2 := by
  set U := hh.toLp h
  set V := volume.translateLp 2 α U
  have hsub_sq : ‖U - V‖ ^ 2 = ∫ x, (h x - h (x + α)) ^ 2 := by
    rw [← Lp.integral_norm_sq_eq_norm_sq (U - V)]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub U V, hh.coeFn_toLp, hh.coeFn_translateLp_toLp α]
      with x hsub hx htx
    rw [hsub, Pi.sub_apply, hx, htx, Real.norm_eq_abs, sq_abs]
  have hpol : ‖U - V‖ ^ 2 = 2 * ((∫ x, h x ^ 2) - autocorr h α) := by
    rw [norm_sub_sq_real, LinearIsometryEquiv.norm_map, norm_toLp_sq hh, autocorr_def,
      crossCorr_eq_inner hh hh]
    ring
  linarith

/-! ### `C²` regularity and small-shift asymptotics -/

private theorem hasDerivAt_zero_of_even {f : ℝ → ℝ} (heven : ∀ x, f (-x) = f x)
    (hd : DifferentiableAt ℝ f 0) : HasDerivAt f 0 0 := by
  have hd0 := hd.hasDerivAt
  have hd0' : HasDerivAt f (deriv f 0) (-(0 : ℝ)) := by simpa only [neg_zero] using hd0
  have hd_neg : HasDerivAt (f ∘ Neg.neg) (deriv f 0 * (-1)) 0 :=
    HasDerivAt.comp (0 : ℝ) hd0' (hasDerivAt_neg (0 : ℝ))
  rw [show f ∘ Neg.neg = f from funext heven] at hd_neg
  have hz : deriv f 0 = 0 := by linarith [hd0.unique hd_neg]
  rwa [hz] at hd0

/-- Fubini-FTC differentiation formula for `α ↦ ∫ x, u x * v (x + α)` when `v ∈ W^{1,2}(ℝ)`. -/
private theorem hasStrictDerivAt_crossCorr {u v g : ℝ → ℝ} (hu : MemLp u 2 volume)
    (hv : MemLp v 2 volume) (hg : MemLp g 2 volume)
    (hgw : TauCeti.HasWeakLineDerivOn volume ⊤ v g 1) (α₀ : ℝ) :
    HasStrictDerivAt (fun α ↦ ∫ x, u x * v (x + α)) (∫ x, u x * g (x + α₀)) α₀ := by
  set u₀ := hu.aestronglyMeasurable.mk u
  set g₀ := hg.aestronglyMeasurable.mk g
  have hu₀_ae : u =ᵐ[volume] u₀ := hu.aestronglyMeasurable.ae_eq_mk
  have hg₀_ae : g =ᵐ[volume] g₀ := hg.aestronglyMeasurable.ae_eq_mk
  have hu₀ : MemLp u₀ 2 volume := hu.ae_eq hu₀_ae
  have hg₀ : MemLp g₀ 2 volume := hg.ae_eq hg₀_ae
  have htop : volume.restrict ((⊤ : Opens ℝ) : Set ℝ) = volume := by
    rw [Opens.coe_top, Measure.restrict_univ]
  have hgw₀ := hgw.congr_ae_deriv (w := g₀) (by rw [htop]; exact hg₀_ae)
  obtain ⟨c, hc⟩ := hgw₀.exists_ae_eq_add_intervalIntegral_top 0
  set v₀ : ℝ → ℝ := fun y ↦ c + ∫ s in (0 : ℝ)..y, g₀ s
  have hgi := intervalIntegrable_of_locallyIntegrable (hg₀.locallyIntegrable one_le_two)
  have hv_eq : ∀ α, (∫ x, u x * v (x + α)) = ∫ x, u₀ x * v₀ (x + α) := fun α ↦ by
    refine integral_congr_ae ?_
    filter_upwards [hu₀_ae,
      (measurePreserving_add_right volume α).quasiMeasurePreserving.ae_eq_comp hc] with x hux hvx
    simp only [Function.comp_apply] at hvx
    rw [hux, hvx]
  have hg_eq : ∀ α, (∫ x, u₀ x * g₀ (x + α)) = ∫ x, u x * g (x + α) := fun α ↦ by
    refine integral_congr_ae ?_
    filter_upwards [hu₀_ae,
      (measurePreserving_add_right volume α).quasiMeasurePreserving.ae_eq_comp hg₀_ae]
      with x hux hgx
    simp only [Function.comp_apply] at hgx
    rw [hux, hgx]
  have hprod_int : ∀ s : Set ℝ, volume s ≠ ⊤ →
      Integrable (Function.uncurry fun x r ↦ u₀ x * g₀ (x + r))
        (volume.prod (volume.restrict s)) := by
    intro s hfin
    have hsm : StronglyMeasurable (Function.uncurry fun x r ↦ u₀ x * g₀ (x + r)) :=
      (hu.aestronglyMeasurable.stronglyMeasurable_mk.comp_measurable measurable_fst).mul
        (hg.aestronglyMeasurable.stronglyMeasurable_mk.comp_measurable
          (measurable_fst.add measurable_snd))
    refine ⟨hsm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm, lintegral_prod_symm _ hsm.eNorm.aemeasurable]
    have hslice : ∀ r : ℝ,
        (∫⁻ x, ‖u₀ x * g₀ (x + r)‖ₑ) ≤ ENNReal.ofReal (‖hu₀.toLp u₀‖ * ‖hg₀.toLp g₀‖) := by
      intro r
      have hgt := hg₀.comp_measurePreserving (measurePreserving_add_right volume r)
      have hint_mul : Integrable (fun x ↦ ‖u₀ x‖ * ‖g₀ (x + r)‖) volume :=
        hu₀.norm.integrable_mul hgt.norm
      have hcs : ∫ x, ‖u₀ x‖ * ‖g₀ (x + r)‖ ≤ ‖hu₀.toLp u₀‖ * ‖hg₀.toLp g₀‖ := by
        rw [crossCorr_eq_inner hu₀.norm hg₀.norm r]
        refine (real_inner_le_norm _ _).trans_eq ?_
        simp only [LinearIsometryEquiv.norm_map, Lp.norm_toLp]
        rw [eLpNorm_norm u₀ hu₀.aestronglyMeasurable, eLpNorm_norm g₀ hg₀.aestronglyMeasurable]
      calc ∫⁻ x, ‖u₀ x * g₀ (x + r)‖ₑ
          = ∫⁻ x, ENNReal.ofReal (‖u₀ x‖ * ‖g₀ (x + r)‖) :=
            lintegral_congr fun x ↦ by rw [← ofReal_norm, norm_mul]
        _ = ENNReal.ofReal (∫ x, ‖u₀ x‖ * ‖g₀ (x + r)‖) :=
            (ofReal_integral_eq_lintegral_ofReal hint_mul
              (Eventually.of_forall fun _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _))).symm
        _ ≤ ENNReal.ofReal (‖hu₀.toLp u₀‖ * ‖hg₀.toLp g₀‖) := ENNReal.ofReal_mono hcs
    exact (lintegral_mono hslice).trans_lt <| by
      rw [setLIntegral_const]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin.lt_top
  have hformula : ∀ α, (∫ x, u x * v (x + α)) =
      (∫ x, u x * v x) + ∫ r in (0 : ℝ)..α, (∫ x, u x * g (x + r)) := by
    intro α
    have hv_diff : ∀ x, v₀ (x + α) - v₀ x = ∫ r in (0 : ℝ)..α, g₀ (x + r) := fun x ↦ by
      simp only [v₀, add_sub_add_left_eq_sub]
      rw [intervalIntegral.integral_interval_sub_left (hgi 0 (x + α)) (hgi 0 x),
        intervalIntegral.integral_comp_add_left (fun r ↦ g₀ r) x, add_zero]
    have hv_mem : MemLp v₀ 2 volume := hv.ae_eq hc
    have hvα := hv_mem.comp_measurePreserving (measurePreserving_add_right volume α)
    have hdiff : (∫ x, u x * v (x + α)) - (∫ x, u x * v x) =
        ∫ x, u₀ x * (∫ r in (0 : ℝ)..α, g₀ (x + r)) := by
      rw [show (∫ x, u x * v x) = ∫ x, u x * v (x + 0) by simp, hv_eq α, hv_eq 0]
      simp only [add_zero]
      have hiα : Integrable (fun x ↦ u₀ x * v₀ (x + α)) volume := hu₀.integrable_mul hvα
      have hi0 : Integrable (fun x ↦ u₀ x * v₀ x) volume := hu₀.integrable_mul hv_mem
      rw [← integral_sub hiα hi0]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      dsimp only
      rw [← mul_sub, hv_diff x]
    have hswap : (∫ x, u₀ x * (∫ r in (0 : ℝ)..α, g₀ (x + r))) =
        ∫ r in (0 : ℝ)..α, (∫ x, u₀ x * g₀ (x + r)) := by
      rcases le_total 0 α with hα | hα
      · simp_rw [intervalIntegral.integral_of_le hα, ← MeasureTheory.integral_const_mul]
        exact MeasureTheory.integral_integral_swap (hprod_int (Ioc 0 α) measure_Ioc_lt_top.ne)
      · simp_rw [intervalIntegral.integral_of_ge hα, mul_neg, MeasureTheory.integral_neg,
          ← MeasureTheory.integral_const_mul]
        exact congrArg Neg.neg
          (MeasureTheory.integral_integral_swap (hprod_int (Ioc α 0) measure_Ioc_lt_top.ne))
    simp_rw [hg_eq] at hswap
    linarith [hdiff, hswap]
  exact (((continuous_crossCorr hu hg).integral_hasStrictDerivAt 0 α₀).const_add
    (∫ x, u x * v x)).congr_of_eventuallyEq (Eventually.of_forall fun α ↦ (hformula α).symm)

/-- Derivative formula for `autocorr h` when `h ∈ W^{1,2}(ℝ)` has weak derivative `g ∈ L²(ℝ)`. -/
theorem deriv_autocorr_eq_integral {h g : ℝ → ℝ} (hh : MemLp h 2 volume)
    (hg : MemLp g 2 volume) (hgw : TauCeti.HasWeakLineDerivOn volume ⊤ h g 1) (α : ℝ) :
    deriv (autocorr h) α = ∫ x, h x * g (x + α) :=
  (hasStrictDerivAt_crossCorr hh hh hg hgw α).hasDerivAt.deriv

/-- Second derivative formula for `autocorr h` when `h ∈ W^{1,2}(ℝ)` has weak derivative
`g ∈ L²(ℝ)`. -/
theorem deriv_deriv_autocorr_eq_neg_autocorr {h g : ℝ → ℝ} (hh : MemLp h 2 volume)
    (hg : MemLp g 2 volume) (hgw : TauCeti.HasWeakLineDerivOn volume ⊤ h g 1) (α : ℝ) :
    deriv (deriv (autocorr h)) α = -autocorr g α := by
  have hd1 : deriv (autocorr h) = fun β ↦ ∫ y, g y * h (y + -β) := by
    ext β
    rw [deriv_autocorr_eq_integral hh hg hgw β,
      ← integral_add_right_eq_self (fun y ↦ g y * h (y + -β)) β]
    congr 1 with y
    rw [add_neg_cancel_right, mul_comm]
  rw [hd1]
  have hchain : HasDerivAt (fun β ↦ ∫ y, g y * h (y + -β))
      ((∫ y, g y * g (y + -α)) * (-1)) α :=
    ((hasStrictDerivAt_crossCorr hg hh hg hgw (-α)).hasDerivAt).comp α (hasDerivAt_neg α)
  rw [hchain.deriv, mul_neg_one, ← autocorr_def, autocorr_neg]

/-- If `h ∈ W^{1,2}(ℝ)`, then `autocorr h` is `C²`-smooth on `ℝ`. -/
theorem contDiff_two_autocorr {h : ℝ → ℝ} (hh : MemW12Real h) :
    ContDiff ℝ 2 (autocorr h) := by
  rcases hh with ⟨hm, g, hg, hgw⟩
  have hd_diff : Differentiable ℝ (autocorr h) := fun α ↦
    (hasStrictDerivAt_crossCorr hm hm hg hgw α).hasDerivAt.differentiableAt
  have hd1 : deriv (autocorr h) = fun β ↦ ∫ y, g y * h (y + -β) := by
    ext β
    rw [deriv_autocorr_eq_integral hm hg hgw β,
      ← integral_add_right_eq_self (fun y ↦ g y * h (y + -β)) β]
    congr 1 with y
    rw [add_neg_cancel_right, mul_comm]
  have hd2_diff : Differentiable ℝ (deriv (autocorr h)) := by
    rw [hd1]
    exact fun α ↦ (((hasStrictDerivAt_crossCorr hg hm hg hgw (-α)).hasDerivAt).comp α
      (hasDerivAt_neg α)).differentiableAt
  have hd2_cont : Continuous (deriv (deriv (autocorr h))) := by
    rw [show deriv (deriv (autocorr h)) = fun α ↦ -autocorr g α from
      funext (deriv_deriv_autocorr_eq_neg_autocorr hm hg hgw)]
    exact (continuous_autocorr hg).neg
  exact contDiff_succ_iff_deriv.mpr
    ⟨hd_diff, by simp, contDiff_one_iff_deriv.mpr ⟨hd2_diff, hd2_cont⟩⟩

/-- For `h ∈ W^{1,2}(ℝ)`, `(autocorr h)'(0) = 0`. -/
theorem deriv_autocorr_zero {h : ℝ → ℝ} (hh : MemW12Real h) :
    deriv (autocorr h) 0 = 0 :=
  (hasDerivAt_zero_of_even (autocorr_neg h)
    ((contDiff_two_autocorr hh).differentiable (by decide) 0)).deriv

/-- For `h ∈ W^{1,2}(ℝ)` with weak derivative `g ∈ L²(ℝ)`, `(autocorr h)''(0) = -∫ x, g x ^ 2`. -/
theorem deriv_deriv_autocorr_zero_eq {h g : ℝ → ℝ} (hh : MemLp h 2 volume)
    (hg : MemLp g 2 volume) (hgw : TauCeti.HasWeakLineDerivOn volume ⊤ h g 1) :
    deriv (deriv (autocorr h)) 0 = -∫ x, g x ^ 2 := by
  rw [deriv_deriv_autocorr_eq_neg_autocorr hh hg hgw 0, autocorr_zero]

/-- If `h ∈ W^{1,2}(ℝ)` is not almost everywhere zero, then `(autocorr h)''(0) < 0`. -/
theorem deriv_deriv_autocorr_zero_lt_zero {h : ℝ → ℝ} (hh : MemW12Real h)
    (hne : ¬ h =ᵐ[volume] 0) : deriv (deriv (autocorr h)) 0 < 0 := by
  rcases hh with ⟨hm, g, hg, hgw⟩
  rw [deriv_deriv_autocorr_zero_eq hm hg hgw, neg_lt_zero]
  refine lt_of_le_of_ne (integral_nonneg fun _ ↦ sq_nonneg _) fun hzero ↦ hne ?_
  have hsq_ae := (integral_eq_zero_iff_of_nonneg_ae
    (Eventually.of_forall fun _ ↦ sq_nonneg _) hg.integrable_sq).mp hzero.symm
  exact ae_eq_zero_of_memLp_of_hasWeakLineDerivOn_ae_eq_zero hm hgw
    (hsq_ae.mono fun _ hx ↦ sq_eq_zero_iff.mp hx)

/-- If `h ∈ W^{1,2}(ℝ)` is not almost everywhere zero, there exists `c > 0` such that
`(∫ x, h x ^ 2) - autocorr h α ~ c * α ^ 2` as `α → 0`. -/
theorem exists_pos_isEquivalent_sq_norm_sub_autocorr {h : ℝ → ℝ} (hh : MemW12Real h)
    (hne : ¬ h =ᵐ[volume] 0) :
    ∃ c > 0, Asymptotics.IsEquivalent (𝓝 0)
      (fun α ↦ (∫ x, h x ^ 2) - autocorr h α) (fun α ↦ c * α ^ 2) := by
  set φ : ℝ → ℝ := fun α ↦ (∫ x, h x ^ 2) - autocorr h α
  set c : ℝ := -(1 / 2) * deriv (deriv (autocorr h)) 0
  have hdd_lt : deriv (deriv (autocorr h)) 0 < 0 := deriv_deriv_autocorr_zero_lt_zero hh hne
  have hc_pos : 0 < c := by dsimp [c]; linarith
  refine ⟨c, hc_pos, ?_⟩
  rw [Asymptotics.IsEquivalent, Asymptotics.isLittleO_iff]
  have hac_c2 : ContDiff ℝ 2 (autocorr h) := contDiff_two_autocorr hh
  have hac_c1 : ContDiff ℝ 1 (deriv (autocorr h)) := (contDiff_succ_iff_deriv.mp hac_c2).2.2
  have hdφ : deriv φ = fun α ↦ -deriv (autocorr h) α := funext fun _ ↦ deriv_const_sub _
  have hdφ0 : deriv φ 0 = 0 := by rw [congrFun hdφ 0, deriv_autocorr_zero hh, neg_zero]
  have hddφ : deriv (deriv φ) = fun α ↦ -deriv (deriv (autocorr h)) α := by
    rw [hdφ]; exact funext fun _ ↦ deriv.neg
  have hddφ0 : deriv (deriv φ) 0 = 2 * c := by rw [congrFun hddφ 0]; dsimp [c]; ring
  have hφ_diff : Differentiable ℝ φ := (contDiff_const.sub hac_c2).differentiable (by decide)
  have hdφ_diff : Differentiable ℝ (deriv φ) := by
    rw [hdφ]; exact (contDiff_one_iff_deriv.mp hac_c1).1.neg
  have hddφ_cont : Continuous (deriv (deriv φ)) := by
    rw [hddφ]; exact (contDiff_one_iff_deriv.mp hac_c1).2.neg
  intro ε hε
  obtain ⟨δ, hδ, hball⟩ :=
    Metric.continuousAt_iff.mp (hddφ_cont.continuousAt (x := 0)) (ε * c) (mul_pos hε hc_pos)
  filter_upwards [Metric.ball_mem_nhds 0 hδ] with α hα
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hα
  simp only [Pi.sub_apply]
  have hd1 : ∀ t ∈ Ι (0 : ℝ) α, ‖deriv φ t - 2 * c * t‖ ≤ ε * c * |α| := by
    intro t ht
    have ht_le : |t| ≤ |α| := by
      rcases le_total 0 α with h0 | h0
      · rw [uIoc_of_le h0] at ht
        rw [abs_of_nonneg ht.1.le, abs_of_nonneg h0]; exact ht.2
      · rw [uIoc_of_ge h0] at ht
        rw [abs_of_nonpos ht.2, abs_of_nonpos h0]; linarith [ht.1]
    have hftc1 : ∫ s in (0 : ℝ)..t, (deriv (deriv φ) s - 2 * c) = deriv φ t - 2 * c * t := by
      have hd_lin : ∀ s ∈ uIcc (0 : ℝ) t,
          HasDerivAt (fun r ↦ deriv φ r - 2 * c * r) (deriv (deriv φ) s - 2 * c) s :=
        fun s _ ↦ (hdφ_diff s).hasDerivAt.sub (((hasDerivAt_id s).const_mul (2 * c)).congr_deriv
          (by simp))
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd_lin
        ((hddφ_cont.sub continuous_const).intervalIntegrable 0 t), hdφ0]
      ring
    rw [← hftc1]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := ε * c) fun s hs ↦ ?_).trans ?_
    · have hs_le : |s| ≤ |t| := by
        rcases le_total 0 t with h0 | h0
        · rw [uIoc_of_le h0] at hs; rw [abs_of_nonneg hs.1.le, abs_of_nonneg h0]; exact hs.2
        · rw [uIoc_of_ge h0] at hs; rw [abs_of_nonpos hs.2, abs_of_nonpos h0]; linarith [hs.1]
      have hb := hball (by rw [Real.dist_eq, sub_zero]; exact (hs_le.trans ht_le).trans_lt hα)
      rw [Real.dist_eq, hddφ0, ← Real.norm_eq_abs] at hb
      exact hb.le
    · rw [sub_zero]; gcongr
  have hftc2 : ∫ t in (0 : ℝ)..α, (deriv φ t - 2 * c * t) = φ α - c * α ^ 2 := by
    have hd_q : ∀ t ∈ uIcc (0 : ℝ) α,
        HasDerivAt (fun r ↦ φ r - c * r ^ 2) (deriv φ t - 2 * c * t) t := fun t _ ↦ by
      have hsq : HasDerivAt (fun r : ℝ ↦ r ^ 2) (2 * t) t :=
        (hasDerivAt_pow 2 t).congr_deriv (by ring)
      exact (hφ_diff t).hasDerivAt.sub ((hsq.const_mul c).congr_deriv (by ring))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd_q
      ((hdφ_diff.continuous.sub (continuous_const.mul continuous_id)).intervalIntegrable 0 α)]
    simp [φ]
  rw [← hftc2]
  calc ‖∫ t in (0 : ℝ)..α, (deriv φ t - 2 * c * t)‖
      ≤ (ε * c * |α|) * |α - 0| := intervalIntegral.norm_integral_le_of_norm_le_const hd1
    _ = ε * ‖c * α ^ 2‖ := by
        rw [sub_zero, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hc_pos.le (sq_nonneg α)),
          ← sq_abs α]
        ring

/-- If `h ∈ L²(ℝ) \ W^{1,2}(ℝ)`, then `((∫ x, h x ^ 2) - autocorr h α) / α ^ 2 → +∞` as `α → 0`
(`α ≠ 0`). -/
theorem tendsto_sq_norm_sub_autocorr_div_sq_atTop {h : ℝ → ℝ} (hh : MemLp h 2 volume)
    (hnot : ¬ MemW12Real h) :
    Tendsto (fun α ↦ ((∫ x, h x ^ 2) - autocorr h α) / α ^ 2) (𝓝[≠] 0) atTop := by
  by_contra hnt
  rw [Filter.tendsto_atTop] at hnt
  push Not at hnt
  obtain ⟨B, hfreq⟩ := hnt
  set M : ℝ := max B 0
  set C : ℝ := √(2 * M)
  have hloc : LocallyIntegrableOn h (⊤ : Opens ℝ) volume := by
    rw [Opens.coe_top, locallyIntegrableOn_univ]
    exact hh.locallyIntegrable one_le_two
  have hbound : ∀ K ⊆ ((⊤ : Opens ℝ) : Set ℝ), IsCompact K →
      ∃ᶠ t in 𝓝[≠] (0 : ℝ),
        eLpNorm (fun x ↦ t⁻¹ * (h (x + t • (1 : ℝ)) - h x)) 2 (volume.restrict K) ≤
          ENNReal.ofReal C := by
    intro K _ _
    refine (hfreq.and_eventually self_mem_nhdsWithin).mono fun t ⟨htB, _⟩ ↦ ?_
    have htM : ((∫ x, h x ^ 2) - autocorr h t) / t ^ 2 ≤ M := htB.le.trans (le_max_left B 0)
    have hht := hh.comp_measurePreserving (measurePreserving_add_right volume t)
    have hdiff_lp : MemLp (fun x ↦ t⁻¹ * (h (x + t • (1 : ℝ)) - h x)) 2 volume :=
      ((hht.sub hh).const_mul t⁻¹).ae_eq (Eventually.of_forall fun _ ↦ by simp)
    have hint_le : ∫ x, (t⁻¹ * (h (x + t • (1 : ℝ)) - h x)) ^ 2 ≤ 2 * M := by
      have hsq : ∫ x, (t⁻¹ * (h (x + t • (1 : ℝ)) - h x)) ^ 2 =
          2 * (((∫ x, h x ^ 2) - autocorr h t) / t ^ 2) := by
        rw [sq_norm_sub_autocorr_eq_half_integral_sub_sq hh t,
          show (fun x ↦ (t⁻¹ * (h (x + t • (1 : ℝ)) - h x)) ^ 2) =
            fun x ↦ (t ^ 2)⁻¹ * (h x - h (x + t)) ^ 2 by
            ext x; simp only [smul_eq_mul, mul_one]; ring,
          MeasureTheory.integral_const_mul]
        ring
      linarith
    have hnorm_le : eLpNorm (fun x ↦ t⁻¹ * (h (x + t • (1 : ℝ)) - h x)) 2 volume ≤
        ENNReal.ofReal C := by
      have hnorm_sq := Lp.integral_norm_sq_eq_norm_sq (hdiff_lp.toLp _)
      have hnorm_int : ∫ x, ‖(hdiff_lp.toLp _) x‖ ^ 2 =
          ∫ x, (t⁻¹ * (h (x + t • (1 : ℝ)) - h x)) ^ 2 :=
        integral_congr_ae (hdiff_lp.coeFn_toLp.mono fun x hx ↦ by
          dsimp only; rw [hx, Real.norm_eq_abs, sq_abs])
      rw [hnorm_int] at hnorm_sq
      have hnorm_le_C : ‖hdiff_lp.toLp _‖ ≤ C := by
        rw [← Real.sqrt_sq (norm_nonneg _), ← hnorm_sq]
        exact Real.sqrt_le_sqrt hint_le
      rw [← Lp.eNorm_toLp hdiff_lp, ← ofReal_norm]
      exact ENNReal.ofReal_mono hnorm_le_C
    exact (eLpNorm_restrict_le _ _ _ K).trans hnorm_le
  obtain ⟨g, _, hgw⟩ :=
    TauCeti.exists_norm_le_hasWeakLineDerivOn_of_frequently_eLpNorm_inv_mul_sub_le
      hloc (1 : ℝ) (Real.sqrt_nonneg _) hbound
  have htop : volume.restrict ((⊤ : Opens ℝ) : Set ℝ) = volume := by
    rw [Opens.coe_top, Measure.restrict_univ]
  exact hnot ⟨hh, g, by simpa only [htop] using Lp.memLp g, hgw⟩

/-- Universal local quadratic lower bound: for any `h ∈ L²(ℝ)` that is not almost everywhere zero,
there exists `c > 0` such that `c * α ^ 2 ≤ (∫ x, h x ^ 2) - autocorr h α` for all `α` in a
neighborhood of `0`. -/
theorem exists_pos_eventually_mul_sq_le_sq_norm_sub_autocorr {h : ℝ → ℝ}
    (hh : MemLp h 2 volume) (hne : ¬ h =ᵐ[volume] 0) :
    ∃ c > 0, ∀ᶠ α in 𝓝 0, c * α ^ 2 ≤ (∫ x, h x ^ 2) - autocorr h α := by
  by_cases hw : MemW12Real h
  · obtain ⟨c₀, hc₀, heq⟩ := exists_pos_isEquivalent_sq_norm_sub_autocorr hw hne
    rw [Asymptotics.IsEquivalent, Asymptotics.isLittleO_iff] at heq
    refine ⟨c₀ / 2, half_pos hc₀, ?_⟩
    filter_upwards [heq (show (0 : ℝ) < 1 / 2 by norm_num)] with α hα
    simp only [Pi.sub_apply] at hα
    rw [Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg hc₀.le (sq_nonneg α)), abs_le] at hα
    linarith [hα.1]
  · have hev := (tendsto_sq_norm_sub_autocorr_div_sq_atTop hh hw).eventually (eventually_ge_atTop 1)
    rw [eventually_nhdsWithin_iff] at hev
    refine ⟨1, zero_lt_one, ?_⟩
    filter_upwards [hev] with α hα
    rcases eq_or_ne α 0 with rfl | hne0
    · simp
    · exact (le_div_iff₀ (sq_pos_of_ne_zero hne0)).mp (hα hne0)

/-- Frequency-side quadratic lower bound near `0` (Plancherel counterpart of the Corollary to
Lemma `bizarre`, line 926): for any normed group `E` and any `g ∈ L²(ℝ, E)` that is not almost
everywhere zero, there exists `c > 0` such that
`c * α ^ 2 ≤ ∫ t, ‖g t‖ ^ 2 * (1 - Real.cos (α * t))` for all `α` sufficiently close to `0`. -/
theorem exists_pos_eventually_mul_sq_le_integral_norm_sq_mul_one_sub_cos {E : Type*}
    [NormedAddCommGroup E] {g : ℝ → E} (hg : MemLp g 2 volume) (hne : ¬ g =ᵐ[volume] 0) :
    ∃ c > 0, ∀ᶠ α in 𝓝 0, c * α ^ 2 ≤ ∫ t, ‖g t‖ ^ 2 * (1 - Real.cos (α * t)) := by
  have hsq_int : Integrable (fun t ↦ ‖g t‖ ^ 2) volume := hg.norm.integrable_sq
  have htot_pos : 0 < ∫ t, ‖g t‖ ^ 2 := by
    refine lt_of_le_of_ne (integral_nonneg fun _ ↦ sq_nonneg _) fun hz ↦ hne ?_
    have hae := (integral_eq_zero_iff_of_nonneg_ae
      (Eventually.of_forall fun _ ↦ sq_nonneg _) hsq_int).mp hz.symm
    exact hae.mono fun t ht ↦ norm_eq_zero.mp (sq_eq_zero_iff.mp ht)
  let A : ℕ → Set ℝ := fun k ↦ {t : ℝ | ((k : ℝ) + 1)⁻¹ ≤ |t| ∧ |t| ≤ (k : ℝ) + 1}
  have hA_meas : ∀ k, MeasurableSet (A k) := fun k ↦
    (isClosed_le continuous_const continuous_abs).measurableSet.inter
      (isClosed_le continuous_abs continuous_const).measurableSet
  have htend : Tendsto (fun k : ℕ ↦ ∫ t, (A k).indicator (fun s ↦ ‖g s‖ ^ 2) t)
      atTop (𝓝 (∫ t, ‖g t‖ ^ 2)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun t ↦ ‖g t‖ ^ 2)
      (Eventually.of_forall fun k ↦ hsq_int.aestronglyMeasurable.indicator (hA_meas k))
      (Eventually.of_forall fun k ↦ Eventually.of_forall fun t ↦ ?_) hsq_int ?_
    · rw [Real.norm_eq_abs, abs_of_nonneg (indicator_nonneg (fun _ _ ↦ sq_nonneg _) t)]
      exact indicator_le_self' (fun _ _ ↦ sq_nonneg _) t
    · filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with t ht0
      rw [mem_compl_singleton_iff] at ht0
      obtain ⟨N, hN⟩ := exists_nat_ge (max |t| |t|⁻¹)
      refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N, fun k hk ↦ ?_⟩)
      dsimp only
      have hk1 : max |t| |t|⁻¹ ≤ (k : ℝ) + 1 := by
        calc max |t| |t|⁻¹ ≤ N := hN
          _ ≤ k := Nat.cast_le.mpr hk
          _ ≤ (k : ℝ) + 1 := le_add_of_nonneg_right zero_le_one
      have htA : t ∈ A k := by
        refine ⟨?_, (le_max_left _ _).trans hk1⟩
        rw [inv_le_comm₀ (by positivity : (0 : ℝ) < (k : ℝ) + 1) (abs_pos.mpr ht0)]
        exact (le_max_right _ _).trans hk1
      exact (indicator_of_mem htA (fun s ↦ ‖g s‖ ^ 2)).symm
  obtain ⟨k, hk⟩ := ((tendsto_order.mp htend).1 (0 : ℝ) htot_pos).exists
  set R : ℝ := (k : ℝ) + 1
  have hR_pos : 0 < R := by positivity
  set M : ℝ := ∫ t, (A k).indicator (fun s ↦ ‖g s‖ ^ 2) t
  have hM_pos : 0 < M := hk
  refine ⟨(2 / Real.pi ^ 2) * R⁻¹ ^ 2 * M, by positivity, ?_⟩
  filter_upwards [Metric.ball_mem_nhds 0 (div_pos Real.pi_pos hR_pos)] with α hα
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hα
  have hint_cos : Integrable (fun t ↦ ‖g t‖ ^ 2 * (1 - Real.cos (α * t))) volume := by
    have hbdd : Integrable (fun t ↦ (1 - Real.cos (α * t)) * ‖g t‖ ^ 2) volume := by
      refine hsq_int.bdd_mul (c := 2) ?_ (Eventually.of_forall fun t ↦ ?_)
      · exact (continuous_const.sub (Real.continuous_cos.comp
          (continuous_const.mul continuous_id))).aestronglyMeasurable
      · rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (Real.cos_le_one (α * t)))]
        linarith [Real.neg_one_le_cos (α * t)]
    exact hbdd.congr (Eventually.of_forall fun _ ↦ mul_comm _ _)
  have hpt : ∀ t, (2 / Real.pi ^ 2) * R⁻¹ ^ 2 * α ^ 2 *
      (A k).indicator (fun s ↦ ‖g s‖ ^ 2) t ≤ ‖g t‖ ^ 2 * (1 - Real.cos (α * t)) := by
    intro t
    by_cases ht : t ∈ A k
    · rw [indicator_of_mem ht]
      have hαt_le : |α * t| ≤ Real.pi := by
        rw [abs_mul]
        calc |α| * |t| ≤ (Real.pi / R) * R :=
              mul_le_mul hα.le ht.2 (abs_nonneg t) (div_pos Real.pi_pos hR_pos).le
          _ = Real.pi := div_mul_cancel₀ Real.pi hR_pos.ne'
      have hcos : 2 / Real.pi ^ 2 * (α * t) ^ 2 ≤ 1 - Real.cos (α * t) := by
        linarith [Real.cos_le_one_sub_mul_cos_sq hαt_le]
      have ht_sq : R⁻¹ ^ 2 ≤ t ^ 2 := by
        rw [← sq_abs t]
        exact sq_le_sq' (by linarith [inv_pos.mpr hR_pos, ht.1]) ht.1
      calc (2 / Real.pi ^ 2) * R⁻¹ ^ 2 * α ^ 2 * ‖g t‖ ^ 2
          = ‖g t‖ ^ 2 * ((2 / Real.pi ^ 2) * α ^ 2 * R⁻¹ ^ 2) := by ring
        _ ≤ ‖g t‖ ^ 2 * ((2 / Real.pi ^ 2) * α ^ 2 * t ^ 2) := by gcongr
        _ = ‖g t‖ ^ 2 * (2 / Real.pi ^ 2 * (α * t) ^ 2) := by ring
        _ ≤ ‖g t‖ ^ 2 * (1 - Real.cos (α * t)) :=
            mul_le_mul_of_nonneg_left hcos (sq_nonneg _)
    · rw [indicator_of_notMem ht, mul_zero]
      exact mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (Real.cos_le_one (α * t)))
  have hint_lhs : Integrable (fun t ↦ (2 / Real.pi ^ 2) * R⁻¹ ^ 2 * α ^ 2 *
      (A k).indicator (fun s ↦ ‖g s‖ ^ 2) t) volume :=
    (hsq_int.indicator (hA_meas k)).const_mul _
  calc (2 / Real.pi ^ 2) * R⁻¹ ^ 2 * M * α ^ 2
      = ((2 / Real.pi ^ 2) * R⁻¹ ^ 2 * α ^ 2) * M := by ring
    _ = ∫ t, (2 / Real.pi ^ 2) * R⁻¹ ^ 2 * α ^ 2 *
          (A k).indicator (fun s ↦ ‖g s‖ ^ 2) t :=
        (MeasureTheory.integral_const_mul _ _).symm
    _ ≤ ∫ t, ‖g t‖ ^ 2 * (1 - Real.cos (α * t)) :=
        integral_mono hint_lhs hint_cos hpt

/-! ### Piecewise-`C¹` jump formula and one-sided derivatives at `0` -/

/-- If `h` is `C¹` outside a finite set `S`, then `h` has derivative `deriv h x` at every
`x ∉ S`. -/
theorem hasDerivAt_of_contDiffOn_compl_finset {h : ℝ → ℝ} {S : Finset ℝ}
    (hC1 : ContDiffOn ℝ 1 h (S : Set ℝ)ᶜ) {x : ℝ} (hx : x ∉ S) :
    HasDerivAt h (deriv h x) x :=
  ((hC1.differentiableOn one_ne_zero x hx).differentiableAt
    (S.finite_toSet.isClosed.isOpen_compl.mem_nhds hx)).hasDerivAt

private theorem exists_left_right_limit_at {h : ℝ → ℝ} {S : Finset ℝ}
    (hC1 : ContDiffOn ℝ 1 h (S : Set ℝ)ᶜ) (hd : LocallyIntegrable (deriv h) volume) (u : ℝ) :
    (∃ L : ℝ, Tendsto h (𝓝[<] u) (𝓝 L)) ∧ (∃ R : ℝ, Tendsto h (𝓝[>] u) (𝓝 R)) := by
  classical
  have hclosed : IsClosed ((S.erase u : Finset ℝ) : Set ℝ) := (S.erase u).finite_toSet.isClosed
  have hu_mem : u ∈ ((S.erase u : Finset ℝ) : Set ℝ)ᶜ := by simp
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (hclosed.isOpen_compl.mem_nhds hu_mem)
  set δ := ε / 2 with hδ_def
  have hδ : 0 < δ := half_pos hε
  have hdi := intervalIntegrable_of_locallyIntegrable hd
  constructor
  · refine ⟨h (u - δ) + ∫ t in (u - δ)..u, deriv h t, ?_⟩
    refine (((continuous_const.add (intervalIntegral.continuous_primitive hdi (u - δ))).tendsto u
      ).mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [Ioo_mem_nhdsLT (by linarith : u - δ < u)] with x hx
    have hftc : ∫ t in (u - δ)..x, deriv h t = h x - h (u - δ) := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht ↦ ?_) (hdi (u - δ) x)
      rw [uIcc_of_le hx.1.le] at ht
      refine hasDerivAt_of_contDiffOn_compl_finset hC1 fun htS ↦ ?_
      have ht_ball : t ∈ Metric.ball u ε := by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        constructor <;> linarith [ht.1, ht.2, hx.2, hδ, hδ_def]
      exact hball ht_ball (Finset.mem_erase.mpr ⟨(ht.2.trans_lt hx.2).ne, htS⟩)
    simp only [Pi.add_apply]
    linarith
  · refine ⟨h (u + δ) + ∫ t in (u + δ)..u, deriv h t, ?_⟩
    refine (((continuous_const.add (intervalIntegral.continuous_primitive hdi (u + δ))).tendsto u
      ).mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (by linarith : u < u + δ)] with x hx
    have hftc : ∫ t in x..(u + δ), deriv h t = h (u + δ) - h x := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht ↦ ?_) (hdi x (u + δ))
      rw [uIcc_of_le hx.2.le] at ht
      refine hasDerivAt_of_contDiffOn_compl_finset hC1 fun htS ↦ ?_
      have ht_ball : t ∈ Metric.ball u ε := by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        constructor <;> linarith [ht.1, ht.2, hx.1, hδ, hδ_def]
      exact hball ht_ball (Finset.mem_erase.mpr ⟨(hx.1.trans_le ht.1).ne', htS⟩)
    simp only [Pi.add_apply]
    have hsymm : ∫ t in (u + δ)..x, deriv h t = -∫ t in x..(u + δ), deriv h t :=
      intervalIntegral.integral_symm x (u + δ)
    linarith

/-- If `h` is `C¹` outside a finite set `S` and `deriv h ∈ L²(ℝ)`, then at every `u ∈ S`, `h` has
a finite left limit `l u` and a finite right limit `r u` by the fundamental theorem of calculus on
adjacent open intervals. -/
theorem exists_tendsto_nhdsLT_and_nhdsGT_of_contDiffOn_compl_finset {h : ℝ → ℝ} {S : Finset ℝ}
    (hC1 : ContDiffOn ℝ 1 h (S : Set ℝ)ᶜ) (hd : MemLp (deriv h) 2 volume) :
    ∃ l r : ℝ → ℝ,
      (∀ u ∈ S, Tendsto h (𝓝[<] u) (𝓝 (l u))) ∧
        (∀ u ∈ S, Tendsto h (𝓝[>] u) (𝓝 (r u))) := by
  have hall := fun u ↦ exists_left_right_limit_at hC1 (hd.locallyIntegrable one_le_two) u
  exact ⟨fun u ↦ (hall u).1.choose, fun u ↦ (hall u).2.choose,
    fun u _ ↦ (hall u).1.choose_spec, fun u _ ↦ (hall u).2.choose_spec⟩

private theorem compl_finset_mem_nhdsNE (S : Finset ℝ) (u : ℝ) : (S : Set ℝ)ᶜ ∈ 𝓝[≠] u := by
  classical
  have hnhds : ((S.erase u : Finset ℝ) : Set ℝ)ᶜ ∈ 𝓝 u :=
    (S.erase u).finite_toSet.isClosed.isOpen_compl.mem_nhds (by simp)
  filter_upwards [nhdsWithin_le_nhds hnhds, self_mem_nhdsWithin] with x hx hne hxS
  exact hx (Finset.mem_erase.mpr ⟨hne, hxS⟩)

private theorem left_eq_right_of_continuous_ae_eq {h w : ℝ → ℝ} {S : Finset ℝ} {l r : ℝ → ℝ}
    (hC1 : ContDiffOn ℝ 1 h (S : Set ℝ)ᶜ) (hwc : Continuous w) (hwae : w =ᵐ[volume] h)
    (hl : ∀ u ∈ S, Tendsto h (𝓝[<] u) (𝓝 (l u)))
    (hr : ∀ u ∈ S, Tendsto h (𝓝[>] u) (𝓝 (r u))) : ∀ u ∈ S, l u = r u := by
  have heqOn : EqOn w h (S : Set ℝ)ᶜ :=
    Measure.eqOn_open_of_ae_eq (ae_restrict_of_ae hwae)
      S.finite_toSet.isClosed.isOpen_compl hwc.continuousOn hC1.continuousOn
  intro u huS
  have hne := compl_finset_mem_nhdsNE S u
  have hl_w : Tendsto h (𝓝[<] u) (𝓝 (w u)) :=
    ((hwc.tendsto u).mono_left nhdsWithin_le_nhds).congr'
      (Eventually.mono (nhdsLT_le_nhdsNE u hne) fun x hx ↦ heqOn hx)
  have hr_w : Tendsto h (𝓝[>] u) (𝓝 (w u)) :=
    ((hwc.tendsto u).mono_left nhdsWithin_le_nhds).congr'
      (Eventually.mono (nhdsGT_le_nhdsNE u hne) fun x hx ↦ heqOn hx)
  exact (tendsto_nhds_unique (hl u huS) hl_w).trans (tendsto_nhds_unique hr_w (hr u huS))

/-- For `h ∈ L²(ℝ)` that is `C¹` outside a finite set `S` with `deriv h ∈ L²(ℝ)` and one-sided
limits `l u`, `r u` at `u ∈ S`, `h` belongs to `W^{1,2}(ℝ)` if and only if `l u = r u` for all
`u ∈ S`. -/
theorem memW12Real_iff_forall_eq_of_contDiffOn_compl_finset {h : ℝ → ℝ} {S : Finset ℝ}
    {l r : ℝ → ℝ} (hh : MemLp h 2 volume) (hC1 : ContDiffOn ℝ 1 h (S : Set ℝ)ᶜ)
    (hd : MemLp (deriv h) 2 volume)
    (hl : ∀ u ∈ S, Tendsto h (𝓝[<] u) (𝓝 (l u)))
    (hr : ∀ u ∈ S, Tendsto h (𝓝[>] u) (𝓝 (r u))) :
    MemW12Real h ↔ ∀ u ∈ S, l u = r u := by
  have hopen : IsOpen (S : Set ℝ)ᶜ := S.finite_toSet.isClosed.isOpen_compl
  constructor
  · intro hw
    obtain ⟨w, hwc, hwae⟩ := hw.exists_continuous_ae_eq
    exact left_eq_right_of_continuous_ae_eq hC1 hwc hwae.symm hl hr
  · intro heq
    classical
    set w : ℝ → ℝ := fun x ↦ if x ∈ S then l x else h x
    have hwae : w =ᵐ[volume] h := by
      filter_upwards [compl_mem_ae_iff.mpr (S.finite_toSet.measure_zero volume)] with x hx
      simp [w, Finset.mem_coe.not.mp hx]
    have hwc : Continuous w := by
      rw [continuous_iff_continuousAt]
      intro x
      by_cases hxS : x ∈ S
      · have hwx : w x = l x := by simp [w, hxS]
        have hne_mem := compl_finset_mem_nhdsNE S x
        have hlt : ContinuousWithinAt w (Iio x) x := by
          rw [ContinuousWithinAt, hwx]
          exact (hl x hxS).congr' (Eventually.mono (nhdsLT_le_nhdsNE x hne_mem) fun y hy ↦ by
            simp [w, Finset.mem_coe.not.mp hy])
        have hgt : ContinuousWithinAt w (Ioi x) x := by
          rw [ContinuousWithinAt, hwx, heq x hxS]
          exact (hr x hxS).congr' (Eventually.mono (nhdsGT_le_nhdsNE x hne_mem) fun y hy ↦ by
            simp [w, Finset.mem_coe.not.mp hy])
        exact continuousAt_iff_continuous_left'_right'.mpr ⟨hlt, hgt⟩
      · rw [ContinuousAt, (show w x = h x by simp [w, hxS])]
        exact (hC1.continuousOn.continuousAt (hopen.mem_nhds hxS)).congr'
          (Eventually.mono (hopen.mem_nhds hxS) fun y hy ↦ by simp [w, Finset.mem_coe.not.mp hy])
    let U : ℝ → ℝ →L[ℝ] ℝ := fun x ↦ (1 : ℝ →L[ℝ] ℝ).smulRight (deriv h x)
    have hUloc : LocallyIntegrableOn U (⊤ : Opens ℝ) volume := by
      rw [Opens.coe_top]
      exact (ContinuousLinearMap.smulRightL ℝ ℝ ℝ (1 : ℝ →L[ℝ] ℝ)).locallyIntegrableOn_comp
        ((hd.locallyIntegrable one_le_two).locallyIntegrableOn univ)
    have hwfderiv : ∀ x ∈ ((⊤ : Opens ℝ) : Set ℝ) \ (S : Set ℝ), HasFDerivAt w (U x) x := by
      rintro x ⟨_, hxS⟩
      exact ((hasDerivAt_of_contDiffOn_compl_finset hC1 hxS).congr_of_eventuallyEq
        (Eventually.mono (hopen.mem_nhds hxS) fun y hy ↦ by
          simp [w, Finset.mem_coe.not.mp hy])).hasFDerivAt
    have hweak_w : TauCeti.HasWeakLineDerivOn volume ⊤ w (deriv h) 1 :=
      ((TauCeti.hasWeakFDerivOn_of_hasFDerivAt_off_countable S.countable_toSet
        hwc.continuousOn hUloc hwfderiv).hasWeakLineDerivOn 1).congr_ae_deriv
        (Eventually.of_forall fun _ ↦ by simp [U])
    exact (MemW12Real.congr_ae hwae).mp ⟨hh.ae_eq hwae.symm, deriv h, hd, hweak_w⟩

/-- Under the piecewise-`C¹` hypotheses on `h`, membership in `W^{1,2}(ℝ)` is equivalent to the
existence of a globally continuous representative equal to `h` almost everywhere. -/
theorem memW12Real_iff_exists_continuous_ae_eq_of_contDiffOn_compl_finset {h : ℝ → ℝ}
    {S : Finset ℝ} (hh : MemLp h 2 volume) (hC1 : ContDiffOn ℝ 1 h (S : Set ℝ)ᶜ)
    (hd : MemLp (deriv h) 2 volume) :
    MemW12Real h ↔ ∃ w : ℝ → ℝ, Continuous w ∧ w =ᵐ[volume] h := by
  obtain ⟨l, r, hl, hr⟩ := exists_tendsto_nhdsLT_and_nhdsGT_of_contDiffOn_compl_finset hC1 hd
  refine ⟨fun hw ↦ hw.exists_continuous_ae_eq.imp fun _ ⟨hc, hae⟩ ↦ ⟨hc, hae.symm⟩, ?_⟩
  rintro ⟨w, hwc, hwae⟩
  exact (memW12Real_iff_forall_eq_of_contDiffOn_compl_finset hh hC1 hd hl hr).mpr
    (left_eq_right_of_continuous_ae_eq hC1 hwc hwae hl hr)

private theorem memLp_finset_sum_fun {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ s, MemLp (f i) 2 volume) : MemLp (fun x ↦ ∑ i ∈ s, f i x) 2 volume := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hsum := (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    exact hsum.ae_eq (Eventually.of_forall fun x ↦ (Finset.sum_insert ha).symm)

/-- Model `L²` function with unit jump at `0` and smooth decay on `(0, ∞)`. -/
private def unitJump (x : ℝ) : ℝ :=
  if 0 < x then Real.exp (-(x / 2)) else 0

private theorem memLp_unitJump : MemLp unitJump 2 volume := by
  have hm : Measurable unitJump :=
    Measurable.ite measurableSet_Ioi (by fun_prop) measurable_const
  refine (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr ?_
  have heq : (fun x ↦ unitJump x ^ 2) = (Ioi (0 : ℝ)).indicator (fun x ↦ Real.exp (-x)) := by
    ext x
    by_cases hx : 0 < x
    · simp only [unitJump, hx, ↓reduceIte, mem_Ioi.mpr hx, indicator_of_mem, sq, ← Real.exp_add]
      ring_nf
    · simp [unitJump, hx]
  rw [heq, integrable_indicator_iff measurableSet_Ioi]
  exact integrableOn_exp_neg_Ioi 0

private theorem contDiffOn_unitJump_sub (u : ℝ) :
    ContDiffOn ℝ 1 (fun x ↦ unitJump (x - u)) ({u} : Set ℝ)ᶜ := by
  intro x hx
  rcases (mem_compl_singleton_iff.mp hx).lt_or_gt with hlt | hgt
  · have hev : (fun _ : ℝ ↦ (0 : ℝ)) =ᶠ[𝓝 x] fun y ↦ unitJump (y - u) :=
      Eventually.mono (Iio_mem_nhds hlt) fun y hy ↦ by
        simp [unitJump, not_lt.mpr (sub_nonpos.mpr hy.le)]
    exact (contDiffAt_const (c := (0 : ℝ)).congr_of_eventuallyEq hev.symm).contDiffWithinAt
  · have hev : (fun y : ℝ ↦ Real.exp (-((y - u) / 2))) =ᶠ[𝓝 x] fun y ↦ unitJump (y - u) :=
      Eventually.mono (Ioi_mem_nhds hgt) fun y hy ↦ by
        simp [unitJump, sub_pos.mpr hy]
    have hcd : ContDiffAt ℝ 1 (fun y : ℝ ↦ Real.exp (-((y - u) / 2))) x := by fun_prop
    exact (hcd.congr_of_eventuallyEq hev.symm).contDiffWithinAt

private theorem memLp_deriv_unitJump_sub (u : ℝ) :
    MemLp (deriv fun x ↦ unitJump (x - u)) 2 volume := by
  have hae : (deriv fun x ↦ unitJump (x - u)) =ᵐ[volume]
      fun x ↦ -(1 / 2) * unitJump (x - u) := by
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton u)] with x hx
    rcases (mem_compl_singleton_iff.mp hx).lt_or_gt with hlt | hgt
    · have hev : (fun y ↦ unitJump (y - u)) =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) :=
        Eventually.mono (Iio_mem_nhds hlt) fun y hy ↦ by
          simp [unitJump, not_lt.mpr (sub_nonpos.mpr hy.le)]
      rw [hev.deriv_eq, deriv_const]
      simp [unitJump, not_lt.mpr (sub_nonpos.mpr hlt.le)]
    · have hev : (fun y ↦ unitJump (y - u)) =ᶠ[𝓝 x] fun y ↦ Real.exp (-((y - u) / 2)) :=
        Eventually.mono (Ioi_mem_nhds hgt) fun y hy ↦ by
          simp [unitJump, sub_pos.mpr hy]
      have hd_in : HasDerivAt (fun y : ℝ ↦ -((y - u) / 2)) (-(1 / 2)) x :=
        ((((hasDerivAt_id x).sub_const u).div_const (2 : ℝ)).neg).congr_deriv (by ring)
      have hd : HasDerivAt (fun y : ℝ ↦ Real.exp (-((y - u) / 2)))
          (-(1 / 2) * Real.exp (-((x - u) / 2))) x :=
        hd_in.exp.congr_deriv (by ring)
      rw [hev.deriv_eq, hd.deriv]
      simp [unitJump, sub_pos.mpr hgt]
  exact ((memLp_unitJump.comp_measurePreserving
    (measurePreserving_sub_right volume u)).const_mul (-(1 / 2))).ae_eq hae.symm

private theorem tendsto_unitJump_sub_nhdsLT (u v : ℝ) :
    Tendsto (fun x ↦ unitJump (x - u)) (𝓝[<] v)
      (𝓝 (if v = u then 0 else unitJump (v - u))) := by
  split_ifs with hvu
  · subst hvu
    refine tendsto_const_nhds.congr' (Eventually.mono self_mem_nhdsWithin fun x hx ↦ ?_)
    simp [unitJump, not_lt.mpr (sub_nonpos.mpr hx.le)]
  · exact ((contDiffOn_unitJump_sub u).continuousOn.continuousAt
      (isOpen_compl_singleton.mem_nhds hvu)).tendsto.mono_left nhdsWithin_le_nhds

private theorem tendsto_unitJump_sub_nhdsGT (u v : ℝ) :
    Tendsto (fun x ↦ unitJump (x - u)) (𝓝[>] v)
      (𝓝 (if v = u then 1 else unitJump (v - u))) := by
  split_ifs with hvu
  · subst hvu
    have hcont : Continuous (fun x : ℝ ↦ Real.exp (-((x - v) / 2))) := by fun_prop
    have htend : Tendsto (fun x : ℝ ↦ Real.exp (-((x - v) / 2))) (𝓝[>] v) (𝓝 1) := by
      simpa using (hcont.tendsto v).mono_left nhdsWithin_le_nhds
    refine htend.congr' (Eventually.mono self_mem_nhdsWithin fun x hx ↦ ?_)
    simp [unitJump, sub_pos.mpr hx]
  · exact ((contDiffOn_unitJump_sub u).continuousOn.continuousAt
      (isOpen_compl_singleton.mem_nhds hvu)).tendsto.mono_left nhdsWithin_le_nhds

private theorem crossCorr_unitJump (u v α : ℝ) :
    ∫ x, unitJump (x - u) * unitJump (x + α - v) = Real.exp (-|v - u - α| / 2) := by
  have heq : (fun x ↦ unitJump (x - u) * unitJump (x + α - v)) =
      (Ioi (max u (v - α))).indicator
        (fun x ↦ Real.exp ((u + v - α) / 2) * Real.exp (-x)) := by
    ext x
    by_cases h1 : u < x
    · by_cases h2 : v - α < x
      · have hpos2 : 0 < x + α - v := by linarith
        rw [indicator_of_mem (mem_Ioi.mpr (max_lt h1 h2))]
        simp only [unitJump, sub_pos.mpr h1, hpos2, ↓reduceIte, ← Real.exp_add]
        congr 1; ring
      · have hnp2 : ¬ 0 < x + α - v := by linarith
        rw [indicator_of_notMem (fun h ↦ h2 ((le_max_right _ _).trans_lt h))]
        simp [unitJump, hnp2]
    · rw [indicator_of_notMem (fun h ↦ h1 ((le_max_left _ _).trans_lt h))]
      simp [unitJump, not_lt.mpr (sub_nonpos.mpr (not_lt.mp h1))]
  rw [heq, integral_indicator measurableSet_Ioi, MeasureTheory.integral_const_mul,
    integral_exp_neg_Ioi, ← Real.exp_add]
  congr 1
  rcases le_total u (v - α) with huv | huv
  · rw [max_eq_right huv, abs_of_nonneg (by linarith : 0 ≤ v - u - α)]; ring
  · rw [max_eq_left huv, abs_of_nonpos (by linarith : v - u - α ≤ 0)]; ring

private theorem hasDerivWithinAt_autocorr_jumpSum (S : Finset ℝ) (j : ℝ → ℝ) :
    HasDerivWithinAt (autocorr fun x ↦ ∑ u ∈ S, j u * unitJump (x - u))
      (-(1 / 2) * ∑ u ∈ S, j u ^ 2) (Ici 0) 0 := by
  classical
  set J : ℝ → ℝ := fun x ↦ ∑ u ∈ S, j u * unitJump (x - u)
  set R : ℝ → ℝ := fun α ↦
    ∑ u ∈ S, ∑ v ∈ S, if v = u then 0 else j u * j v * Real.exp (-|v - u - α| / 2)
  have hJ_formula : ∀ α, autocorr J α = (∑ u ∈ S, j u ^ 2) * Real.exp (-|α| / 2) + R α := by
    intro α
    have hpt : (fun x ↦ J x * J (x + α)) = fun x ↦
        ∑ u ∈ S, ∑ v ∈ S, (j u * j v) * (unitJump (x - u) * unitJump (x + α - v)) := by
      ext x
      dsimp only [J]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun v _ ↦ by ring
    have hint_uv : ∀ u v,
        Integrable (fun x ↦ (j u * j v) * (unitJump (x - u) * unitJump (x + α - v))) volume := by
      intro u v
      have h1 := memLp_unitJump.comp_measurePreserving (measurePreserving_sub_right volume u)
      have h2 : MemLp (fun x ↦ unitJump (x + α - v)) 2 volume := by
        have hsub := memLp_unitJump.comp_measurePreserving
          (measurePreserving_sub_right volume (v - α))
        exact hsub.ae_eq (Eventually.of_forall fun x ↦ congrArg unitJump (by ring))
      exact (h1.integrable_mul h2).const_mul (j u * j v)
    rw [autocorr_def, hpt, integral_finsetSum S fun u _ ↦
      integrable_finsetSum S fun v _ ↦ hint_uv u v]
    have hsum2 : (∑ u ∈ S, ∫ x, ∑ v ∈ S,
        (j u * j v) * (unitJump (x - u) * unitJump (x + α - v))) =
        ∑ u ∈ S, ∑ v ∈ S, j u * j v * Real.exp (-|v - u - α| / 2) := by
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [integral_finsetSum S fun v _ ↦ hint_uv u v]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [MeasureTheory.integral_const_mul, crossCorr_unitJump]
    rw [hsum2, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u huS ↦ ?_
    rw [← Finset.add_sum_erase S _ huS, ← Finset.add_sum_erase S _ huS]
    simp only [↓reduceIte, zero_add]
    congr 1
    · rw [sub_self, zero_sub, abs_neg, sq]
    · refine Finset.sum_congr rfl fun v hv ↦ ?_
      simp [Finset.ne_of_mem_erase hv]
  have hR_even : ∀ α, R (-α) = R α := fun α ↦ by
    dsimp only [R]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
    by_cases hvu : v = u
    · simp [hvu]
    · simp only [hvu, Ne.symm hvu, ↓reduceIte]
      have habs : |u - v - -α| = |v - u - α| := by
        rw [← abs_neg]; congr 1; ring
      rw [mul_comm (j v) (j u), habs]
  have hR_diff : DifferentiableAt ℝ R 0 := by
    have hd_uv : ∀ u v : ℝ, ∃ d : ℝ, HasDerivAt
        (fun α ↦ if v = u then (0 : ℝ) else j u * j v * Real.exp (-|v - u - α| / 2)) d 0 := by
      intro u v
      by_cases hvu : v = u
      · simp only [hvu, ↓reduceIte]
        exact ⟨0, hasDerivAt_const 0 0⟩
      · simp only [hvu, ↓reduceIte]
        rcases lt_or_gt_of_ne hvu with hlt | hgt
        · have hev : (fun α ↦ Real.exp (-|v - u - α| / 2)) =ᶠ[𝓝 0]
              fun α ↦ Real.exp ((v - u - α) / 2) :=
            Eventually.mono (Ioi_mem_nhds (sub_neg.mpr hlt)) fun α hα ↦ by
              dsimp only
              rw [abs_of_neg (by linarith : v - u - α < 0), neg_neg]
          have hd0 : DifferentiableAt ℝ (fun α : ℝ ↦ Real.exp ((v - u - α) / 2)) 0 := by fun_prop
          exact ⟨_, ((hd0.congr_of_eventuallyEq hev).const_mul (j u * j v)).hasDerivAt⟩
        · have hev : (fun α ↦ Real.exp (-|v - u - α| / 2)) =ᶠ[𝓝 0]
              fun α ↦ Real.exp (-(v - u - α) / 2) :=
            Eventually.mono (Iio_mem_nhds (sub_pos.mpr hgt)) fun α hα ↦ by
              dsimp only
              rw [abs_of_pos (by linarith : 0 < v - u - α)]
          have hd0 : DifferentiableAt ℝ (fun α : ℝ ↦ Real.exp (-(v - u - α) / 2)) 0 := by fun_prop
          exact ⟨_, ((hd0.congr_of_eventuallyEq hev).const_mul (j u * j v)).hasDerivAt⟩
    choose d hd using hd_uv
    exact (HasDerivAt.fun_sum fun u _ ↦
      HasDerivAt.fun_sum fun v _ ↦ hd u v).differentiableAt
  have hdR : HasDerivAt R 0 0 := hasDerivAt_zero_of_even hR_even hR_diff
  have hdiag : HasDerivWithinAt (fun α ↦ (∑ u ∈ S, j u ^ 2) * Real.exp (-|α| / 2))
      (-(1 / 2) * ∑ u ∈ S, j u ^ 2) (Ici 0) 0 := by
    have hd_smooth : HasDerivAt (fun α : ℝ ↦ (∑ u ∈ S, j u ^ 2) * Real.exp (-α / 2))
        (-(1 / 2) * ∑ u ∈ S, j u ^ 2) 0 := by
      convert (((hasDerivAt_neg (0 : ℝ)).div_const (2 : ℝ)).exp).const_mul
        (∑ u ∈ S, j u ^ 2) using 1
      simp only [neg_zero, zero_div, Real.exp_zero]
      ring
    exact hd_smooth.hasDerivWithinAt.congr
      (fun α hα ↦ by rw [abs_of_nonneg (mem_Ici.mp hα)]) (by rw [abs_zero])
  have hsum := hdiag.add hdR.hasDerivWithinAt
  rw [add_zero] at hsum
  exact hsum.congr (fun α _ ↦ hJ_formula α) (hJ_formula 0)

/-- Right-derivative jump formula for `autocorr h` at `0`: if `h ∈ L²(ℝ)` is `C¹` outside a finite
set `S` with `deriv h ∈ L²(ℝ)` and one-sided limits `l u`, `r u` at `u ∈ S`, then `autocorr h` is
right-differentiable at `0` with derivative `-(1 / 2) * ∑ u ∈ S, (r u - l u) ^ 2`. -/
theorem hasDerivWithinAt_autocorr_Ici_zero {h : ℝ → ℝ} {S : Finset ℝ} {l r : ℝ → ℝ}
    (hh : MemLp h 2 volume) (hC1 : ContDiffOn ℝ 1 h (S : Set ℝ)ᶜ)
    (hd : MemLp (deriv h) 2 volume)
    (hl : ∀ u ∈ S, Tendsto h (𝓝[<] u) (𝓝 (l u)))
    (hr : ∀ u ∈ S, Tendsto h (𝓝[>] u) (𝓝 (r u))) :
    HasDerivWithinAt (autocorr h) (-(1 / 2) * ∑ u ∈ S, (r u - l u) ^ 2) (Ici 0) 0 := by
  classical
  set j : ℝ → ℝ := fun u ↦ r u - l u
  set J : ℝ → ℝ := fun x ↦ ∑ u ∈ S, j u * unitJump (x - u)
  set w : ℝ → ℝ := fun x ↦ h x - J x
  have hJ_lp : MemLp J 2 volume := memLp_finset_sum_fun S fun u _ ↦
    (memLp_unitJump.comp_measurePreserving (measurePreserving_sub_right volume u)).const_mul (j u)
  have hw_lp : MemLp w 2 volume := hh.sub hJ_lp
  have hJ_C1 : ContDiffOn ℝ 1 J (S : Set ℝ)ᶜ :=
    ContDiffOn.sum fun u huS ↦ contDiffOn_const.mul <|
      (contDiffOn_unitJump_sub u).mono fun x hx hx_eq ↦
        hx (by rw [mem_singleton_iff.mp hx_eq]; exact huS)
  have hw_deriv_lp : MemLp (deriv w) 2 volume := by
    refine (hd.sub (memLp_finset_sum_fun S fun u _ ↦
      (memLp_deriv_unitJump_sub u).const_mul (j u))).ae_eq ?_
    filter_upwards [compl_mem_ae_iff.mpr (S.finite_toSet.measure_zero volume)] with x hxS
    have hdh := hasDerivAt_of_contDiffOn_compl_finset hC1 hxS
    have hdJ : HasDerivAt J (∑ u ∈ S, j u * deriv (fun y ↦ unitJump (y - u)) x) x :=
      HasDerivAt.fun_sum fun u huS ↦ by
        have hxne : x ∉ ({u} : Finset ℝ) := fun hxu ↦ hxS (Finset.mem_singleton.mp hxu ▸ huS)
        exact (hasDerivAt_of_contDiffOn_compl_finset (S := {u})
          (by simpa using contDiffOn_unitJump_sub u) hxne).const_mul (j u)
    exact (hdh.sub hdJ).deriv.symm
  have hw_w12 : MemW12Real w := by
    set lw : ℝ → ℝ := fun v ↦ l v - ∑ u ∈ S.erase v, j u * unitJump (v - u)
    have hlw : ∀ v ∈ S, Tendsto w (𝓝[<] v) (𝓝 (lw v)) := by
      intro v hvS
      have htJ : Tendsto J (𝓝[<] v)
          (𝓝 (∑ u ∈ S, j u * if v = u then 0 else unitJump (v - u))) :=
        tendsto_finsetSum S fun u _ ↦ (tendsto_unitJump_sub_nhdsLT u v).const_mul (j u)
      have hsum_eq : (∑ u ∈ S, j u * if v = u then (0 : ℝ) else unitJump (v - u)) =
          ∑ u ∈ S.erase v, j u * unitJump (v - u) := by
        rw [← Finset.add_sum_erase S _ hvS]
        simp only [↓reduceIte, mul_zero, zero_add]
        exact Finset.sum_congr rfl fun u hu ↦ by simp [(Finset.ne_of_mem_erase hu).symm]
      rw [hsum_eq] at htJ
      exact (hl v hvS).sub htJ
    have hrw : ∀ v ∈ S, Tendsto w (𝓝[>] v) (𝓝 (lw v)) := by
      intro v hvS
      have htJ : Tendsto J (𝓝[>] v)
          (𝓝 (∑ u ∈ S, j u * if v = u then 1 else unitJump (v - u))) :=
        tendsto_finsetSum S fun u _ ↦ (tendsto_unitJump_sub_nhdsGT u v).const_mul (j u)
      have hsum_eq : (∑ u ∈ S, j u * if v = u then (1 : ℝ) else unitJump (v - u)) =
          j v + ∑ u ∈ S.erase v, j u * unitJump (v - u) := by
        rw [← Finset.add_sum_erase S _ hvS]
        simp only [↓reduceIte, mul_one]
        exact congrArg (j v + ·) (Finset.sum_congr rfl fun u hu ↦ by
          simp [(Finset.ne_of_mem_erase hu).symm])
      rw [hsum_eq] at htJ
      have hsub_eq : r v - (j v + ∑ u ∈ S.erase v, j u * unitJump (v - u)) = lw v := by
        dsimp [lw, j]; ring
      rw [← hsub_eq]
      exact (hr v hvS).sub htJ
    exact (memW12Real_iff_forall_eq_of_contDiffOn_compl_finset
      hw_lp (hC1.sub hJ_C1) hw_deriv_lp hlw hrw).mpr fun _ _ ↦ rfl
  have hexpand : ∀ α, autocorr h α = autocorr w α +
      ((∫ x, J x * w (x + -α)) + ∫ x, J x * w (x + α)) + autocorr J α := by
    intro α
    have hwα := hw_lp.comp_measurePreserving (measurePreserving_add_right volume α)
    have hJα := hJ_lp.comp_measurePreserving (measurePreserving_add_right volume α)
    have hi1 : Integrable (fun x ↦ w x * w (x + α)) volume := hw_lp.integrable_mul hwα
    have hi2 : Integrable (fun x ↦ w x * J (x + α)) volume := hw_lp.integrable_mul hJα
    have hi3 : Integrable (fun x ↦ J x * w (x + α)) volume := hJ_lp.integrable_mul hwα
    have hi4 : Integrable (fun x ↦ J x * J (x + α)) volume := hJ_lp.integrable_mul hJα
    have hi23 : Integrable (fun x ↦ w x * J (x + α) + J x * w (x + α)) volume := hi2.add hi3
    have hi123 :
        Integrable (fun x ↦ w x * w (x + α) + (w x * J (x + α) + J x * w (x + α))) volume :=
      hi1.add hi23
    have hshift : (∫ x, w x * J (x + α)) = ∫ x, J x * w (x + -α) := by
      rw [← integral_add_right_eq_self (fun y ↦ J y * w (y + -α)) α]
      congr 1 with x; rw [add_neg_cancel_right, mul_comm]
    calc autocorr h α
        = ∫ x, ((w x * w (x + α) + (w x * J (x + α) + J x * w (x + α))) + J x * J (x + α)) := by
          rw [autocorr_def]; congr 1 with x
          have hx1 : h x = w x + J x := by dsimp [w]; ring
          have hx2 : h (x + α) = w (x + α) + J (x + α) := by dsimp [w]; ring
          rw [hx1, hx2]; ring
      _ = (∫ x, (w x * w (x + α) + (w x * J (x + α) + J x * w (x + α)))) + autocorr J α :=
          integral_add hi123 hi4
      _ = autocorr w α + ((∫ x, J x * w (x + -α)) + ∫ x, J x * w (x + α)) + autocorr J α := by
          rw [integral_add hi1 hi23, integral_add hi2 hi3, hshift, ← autocorr_def w α]
  have hdw : HasDerivAt (autocorr w) 0 0 :=
    hasDerivAt_zero_of_even (autocorr_neg w)
      ((contDiff_two_autocorr hw_w12).differentiable (by decide) 0)
  have hdmix : HasDerivAt (fun α ↦ (∫ x, J x * w (x + -α)) + ∫ x, J x * w (x + α)) 0 0 := by
    obtain ⟨_, gw, hgw_lp, hgw_weak⟩ := hw_w12
    have hd_pos := (hasStrictDerivAt_crossCorr hJ_lp hw_lp hgw_lp hgw_weak 0).hasDerivAt
    have hd_pos' : HasDerivAt (fun α ↦ ∫ x, J x * w (x + α))
        (∫ x, J x * gw (x + 0)) (-(0 : ℝ)) := by simpa only [neg_zero] using hd_pos
    have hd_neg : HasDerivAt (fun α ↦ ∫ x, J x * w (x + -α))
        ((∫ x, J x * gw (x + 0)) * (-1)) 0 :=
      HasDerivAt.comp (0 : ℝ) hd_pos' (hasDerivAt_neg (0 : ℝ))
    exact (hd_neg.add hd_pos).congr_deriv (by ring)
  have htot := (hdw.hasDerivWithinAt.add hdmix.hasDerivWithinAt).add
    (hasDerivWithinAt_autocorr_jumpSum S j)
  rw [zero_add, zero_add] at htot
  exact htot.congr (fun α _ ↦ hexpand α) (hexpand 0)

/-- Left-derivative jump formula for `autocorr h` at `0`: under the piecewise-`C¹` hypotheses on
`h`, `autocorr h` is left-differentiable at `0` with derivative
`(1 / 2) * ∑ u ∈ S, (r u - l u) ^ 2`. -/
theorem hasDerivWithinAt_autocorr_Iic_zero {h : ℝ → ℝ} {S : Finset ℝ} {l r : ℝ → ℝ}
    (hh : MemLp h 2 volume) (hC1 : ContDiffOn ℝ 1 h (S : Set ℝ)ᶜ)
    (hd : MemLp (deriv h) 2 volume)
    (hl : ∀ u ∈ S, Tendsto h (𝓝[<] u) (𝓝 (l u)))
    (hr : ∀ u ∈ S, Tendsto h (𝓝[>] u) (𝓝 (r u))) :
    HasDerivWithinAt (autocorr h) ((1 / 2) * ∑ u ∈ S, (r u - l u) ^ 2) (Iic 0) 0 := by
  have hIci : HasDerivWithinAt (autocorr h)
      (-(1 / 2) * ∑ u ∈ S, (r u - l u) ^ 2) (Ici 0) (-(0 : ℝ)) := by
    simpa only [neg_zero] using hasDerivWithinAt_autocorr_Ici_zero hh hC1 hd hl hr
  have hcomp := HasDerivWithinAt.comp (0 : ℝ) hIci (hasDerivAt_neg (0 : ℝ)).hasDerivWithinAt
    (fun α hα ↦ neg_nonneg.mpr (mem_Iic.mp hα) : MapsTo Neg.neg (Iic (0 : ℝ)) (Ici (0 : ℝ)))
  rw [show (autocorr h) ∘ Neg.neg = autocorr h from funext (autocorr_neg h)] at hcomp
  convert hcomp using 1
  ring

/-- If a piecewise-`C¹` function `h ∈ L²(ℝ)` with `deriv h ∈ L²(ℝ)` has a jump `l u₀ ≠ r u₀` at
some `u₀ ∈ S`, then `autocorr h` is left- and right-differentiable at `0` with
`derivWithin (autocorr h) (Ici 0) 0 < 0` and `0 < derivWithin (autocorr h) (Iic 0) 0`. -/
theorem derivWithin_autocorr_zero_of_exists_ne {h : ℝ → ℝ} {S : Finset ℝ} {l r : ℝ → ℝ}
    (hh : MemLp h 2 volume) (hC1 : ContDiffOn ℝ 1 h (S : Set ℝ)ᶜ)
    (hd : MemLp (deriv h) 2 volume)
    (hl : ∀ u ∈ S, Tendsto h (𝓝[<] u) (𝓝 (l u)))
    (hr : ∀ u ∈ S, Tendsto h (𝓝[>] u) (𝓝 (r u)))
    (hjump : ∃ u ∈ S, l u ≠ r u) :
    DifferentiableWithinAt ℝ (autocorr h) (Ici 0) 0 ∧
      DifferentiableWithinAt ℝ (autocorr h) (Iic 0) 0 ∧
      derivWithin (autocorr h) (Ici 0) 0 < 0 ∧
      0 < derivWithin (autocorr h) (Iic 0) 0 := by
  have hright := hasDerivWithinAt_autocorr_Ici_zero hh hC1 hd hl hr
  have hleft := hasDerivWithinAt_autocorr_Iic_zero hh hC1 hd hl hr
  obtain ⟨u₀, hu₀S, hne⟩ := hjump
  have hsum_pos : 0 < ∑ u ∈ S, (r u - l u) ^ 2 :=
    Finset.sum_pos' (fun u _ ↦ sq_nonneg _)
      ⟨u₀, hu₀S, sq_pos_of_ne_zero (sub_ne_zero.mpr hne.symm)⟩
  refine ⟨hright.differentiableWithinAt, hleft.differentiableWithinAt, ?_, ?_⟩
  · rw [hright.derivWithin (uniqueDiffWithinAt_Ici 0)]; linarith
  · rw [hleft.derivWithin (uniqueDiffWithinAt_Iic 0)]; linarith

/-- If a piecewise-`C¹` function `h ∈ L²(ℝ)` with `deriv h ∈ L²(ℝ)` has a non-removable
discontinuity (no globally continuous representative agrees with `h` almost everywhere), then
`autocorr h` is left- and right-differentiable at `0` with
`derivWithin (autocorr h) (Ici 0) 0 < 0` and `0 < derivWithin (autocorr h) (Iic 0) 0`. -/
theorem derivWithin_autocorr_zero_of_not_exists_continuous_ae_eq {h : ℝ → ℝ} {S : Finset ℝ}
    (hh : MemLp h 2 volume) (hC1 : ContDiffOn ℝ 1 h (S : Set ℝ)ᶜ)
    (hd : MemLp (deriv h) 2 volume)
    (hdisc : ¬ ∃ w : ℝ → ℝ, Continuous w ∧ w =ᵐ[volume] h) :
    DifferentiableWithinAt ℝ (autocorr h) (Ici 0) 0 ∧
      DifferentiableWithinAt ℝ (autocorr h) (Iic 0) 0 ∧
      derivWithin (autocorr h) (Ici 0) 0 < 0 ∧
      0 < derivWithin (autocorr h) (Iic 0) 0 := by
  obtain ⟨l, r, hl, hr⟩ := exists_tendsto_nhdsLT_and_nhdsGT_of_contDiffOn_compl_finset hC1 hd
  have hnot_w12 : ¬ MemW12Real h :=
    mt (memW12Real_iff_exists_continuous_ae_eq_of_contDiffOn_compl_finset hh hC1 hd).mp hdisc
  have hjump : ∃ u ∈ S, l u ≠ r u := by
    by_contra hall
    push Not at hall
    exact hnot_w12 ((memW12Real_iff_forall_eq_of_contDiffOn_compl_finset hh hC1 hd hl hr).mpr hall)
  exact derivWithin_autocorr_zero_of_exists_ne hh hC1 hd hl hr hjump

end Papers.arxiv_2312_13920
