module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexei Rybkin, Efim Pelinovsky, Oleksandr
   Bobrovnikov, Noah Palmer, Ekaterina Pniushkova, Daniel Abramowicz, "Inverse non-linear
   problem of the long wave run-up on coast", arXiv:2309.14553 (v1),
   https://arxiv.org/abs/2309.14553. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Convolution.Titchmarsh.InitialZero
public import PaperLib.Analysis.Convolution.Titchmarsh.Uniqueness
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2309_14553.IntegralOperators
public import Papers.arxiv_2309_14553.ShallowWater

import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Support Recovery of the Initial Wave Displacement from Shoreline Data

Formalization of Section 5 ("Estimate of the shape of the incoming wave", `final.tex` lines
379–415) of Rybkin, Pelinovsky, Bobrovnikov, Palmer, Pniushkova, and Abramowicz
(`arXiv:2309.14553v1`), proving exact recovery of the infimum of the positive-half-line support
`inf supp η₀` of the initial free-surface displacement from shoreline elevation records:

1. **Positive-half-line support & infimum**: `posSupport` and `posSupportInf`, together with the
   bridge `posSupportInf_eq_initialZeroLen` to `MeasureTheory.initialZeroLen`.
2. **Parabolic bay (`m = 2`)**: `posSupportInf_eq_of_m_eq_two` deduces
   `posSupportInf ψ₀ = posSupportInf (fun r ↦ ψ_shoreline (√6 * r))` directly from the primitive
   integral relation `ψ₀(s) = s⁻¹ ∫_0^s ψ_shoreline(√6 r) dr`.
3. **Abel-to-half-line-convolution bridge & kernel non-vanishing**:
   `abelOperator_eq_half_posConvolution` expresses `[𝒜_α f](r)` as `(1 / 2)` times the positive
   half-line convolution of `v ↦ f(√v) / √v` with the power kernel `w ↦ w^(-α)` evaluated at `r²`,
   and `initialZeroLen_rpow_neg_eq_zero` shows that `w ↦ w^(-α)` has initial zero length `0`.
4. **General power-shaped bay (`m > 2`) via Titchmarsh's convolution theorem**:
   `eqOn_zero_Ioo_of_abelOperator_eqOn_zero`, `posSupportInf_le_of_two_lt`,
   `le_posSupportInf_of_two_lt`, and `posSupportInf_eq_of_two_lt` establish
   `posSupportInf ψ₀ = posSupportInf (fun r ↦ ψ_shoreline (q r / π))` via
   `MeasureTheory.posConvolution_ae_eq_zero_Ioo_iff`.
5. **Physical initial displacement support recovery**: `posSupportInf_eta0_eq_posSupportInf_psi0`
   proves `posSupportInf η₀ = posSupportInf ψ₀` under the non-breaking monotonicity condition
   `StrictMonoOn (fun x ↦ x + η₀ x) (Set.Ici 0)` and `ψ₀(x + η₀(x)) = η₀(x)`.

All results in this module are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

open MeasureTheory Set Filter
open scoped Topology

public section

namespace Papers.arxiv_2309_14553

/-! ### 1. Positive-Half-Line Support and Infimum -/

/-- The positive-half-line support `{x : ℝ | 0 < x ∧ f x ≠ 0}` of a function `f : ℝ → ℝ`. -/
@[expose] def posSupport (f : ℝ → ℝ) : Set ℝ :=
  {x : ℝ | 0 < x ∧ f x ≠ 0}

/-- Set-builder unfolding of `posSupport`. -/
theorem posSupport_def (f : ℝ → ℝ) :
    posSupport f = {x : ℝ | 0 < x ∧ f x ≠ 0} :=
  rfl

/-- Membership characterization for `posSupport`. -/
@[simp] theorem mem_posSupport_iff {f : ℝ → ℝ} {x : ℝ} :
    x ∈ posSupport f ↔ 0 < x ∧ f x ≠ 0 :=
  Iff.rfl

/-- The infimum `sInf (posSupport f)` of the positive-half-line support of `f : ℝ → ℝ`. -/
@[expose] noncomputable def posSupportInf (f : ℝ → ℝ) : ℝ :=
  sInf (posSupport f)

/-- Unfolding of `posSupportInf`. -/
theorem posSupportInf_def (f : ℝ → ℝ) :
    posSupportInf f = sInf (posSupport f) :=
  rfl

/-- `posSupport f` is bounded below by `0`. -/
theorem posSupport_bddBelow (f : ℝ → ℝ) : BddBelow (posSupport f) :=
  ⟨0, fun _ hx ↦ hx.1.le⟩

/-- `posSupportInf f` is always nonnegative. -/
theorem posSupportInf_nonneg (f : ℝ → ℝ) : 0 ≤ posSupportInf f :=
  Real.sInf_nonneg fun _ hx ↦ hx.1.le

/-- Any point in `posSupport f` bounds `posSupportInf f` from above. -/
theorem posSupportInf_le {f : ℝ → ℝ} {x : ℝ} (hx : x ∈ posSupport f) :
    posSupportInf f ≤ x :=
  csInf_le (posSupport_bddBelow f) hx

/-- Any lower bound on `posSupport f` bounds `posSupportInf f` from below when `posSupport f` is
nonempty. -/
theorem le_posSupportInf {f : ℝ → ℝ} (hne : (posSupport f).Nonempty) {a : ℝ}
    (ha : ∀ x ∈ posSupport f, a ≤ x) :
    a ≤ posSupportInf f :=
  le_csInf hne ha

/-- If `a ≤ posSupportInf f`, then `f` vanishes identically on `(0, a)`. -/
theorem eqOn_zero_Ioo_of_le_posSupportInf {f : ℝ → ℝ} {a : ℝ}
    (hle : a ≤ posSupportInf f) :
    ∀ x ∈ Set.Ioo 0 a, f x = 0 := by
  intro x hx
  by_contra hfx
  have hx_supp : x ∈ posSupport f := ⟨hx.1, hfx⟩
  linarith [posSupportInf_le hx_supp, hx.2]

/-- On any interval `(0, T)` intersecting `posSupport f`, `posSupportInf f` agrees with
`MeasureTheory.initialZeroLen T f` whenever `f` is continuous on `(0, T)`. -/
theorem posSupportInf_eq_initialZeroLen_of_continuousOn {f : ℝ → ℝ} {T : ℝ}
    (hf : ContinuousOn f (Set.Ioo 0 T)) (hT : 0 < T)
    (hne : (posSupport f ∩ Set.Ioo 0 T).Nonempty) :
    posSupportInf f = MeasureTheory.initialZeroLen T f := by
  have _ := hT
  obtain ⟨x₀, hx₀_supp, hx₀_Ioo⟩ := hne
  have hne_supp : (posSupport f).Nonempty := ⟨x₀, hx₀_supp⟩
  have hinf_le_T : posSupportInf f ≤ T := (posSupportInf_le hx₀_supp).trans hx₀_Ioo.2.le
  have hle₁ : posSupportInf f ≤ MeasureTheory.initialZeroLen T f := by
    rw [MeasureTheory.le_initialZeroLen_iff hinf_le_T]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    exact eqOn_zero_Ioo_of_le_posSupportInf le_rfl x hx
  have hle₂ : MeasureTheory.initialZeroLen T f ≤ posSupportInf f := by
    set L := MeasureTheory.initialZeroLen T f
    have hL_le_T : L ≤ T := MeasureTheory.initialZeroLen_le hT.le f
    have hae : f =ᵐ[volume.restrict (Set.Ioo 0 L)] 0 :=
      MeasureTheory.ae_eq_zero_on_initialZeroLen T f
    have hzero_Ioo : ∀ x ∈ Set.Ioo 0 L, f x = 0 := by
      have hopen : IsOpen {x ∈ Set.Ioo 0 L | f x ≠ 0} := by
        have hcont : ContinuousOn f (Set.Ioo 0 L) :=
          hf.mono (Set.Ioo_subset_Ioo le_rfl hL_le_T)
        exact hcont.isOpen_inter_preimage isOpen_Ioo isOpen_ne
      have hmeas_zero : volume {x ∈ Set.Ioo 0 L | f x ≠ 0} = 0 := by
        rw [EventuallyEq, ae_iff, Measure.restrict_apply' measurableSet_Ioo] at hae
        exact measure_mono_null (fun x hx ↦ Set.mem_inter hx.2 hx.1) hae
      have hempty : {x ∈ Set.Ioo 0 L | f x ≠ 0} = ∅ :=
        (hopen.measure_eq_zero_iff (μ := volume)).mp hmeas_zero
      intro x hx
      by_contra hfx
      have : x ∈ ({y ∈ Set.Ioo 0 L | f y ≠ 0} : Set ℝ) := ⟨hx, hfx⟩
      rw [hempty] at this
      exact this
    refine le_posSupportInf hne_supp fun x hx ↦ ?_
    by_contra hlt
    push Not at hlt
    exact hx.2 (hzero_Ioo x ⟨hx.1, hlt⟩)
  exact le_antisymm hle₁ hle₂

/-- For a continuous function `f : ℝ → ℝ` whose positive support meets `(0, T)`,
`posSupportInf f = MeasureTheory.initialZeroLen T f`. -/
theorem posSupportInf_eq_initialZeroLen {f : ℝ → ℝ} {T : ℝ}
    (hf : Continuous f) (hT : 0 < T)
    (hne : (posSupport f ∩ Set.Ioo 0 T).Nonempty) :
    posSupportInf f = MeasureTheory.initialZeroLen T f :=
  posSupportInf_eq_initialZeroLen_of_continuousOn hf.continuousOn hT hne

/-! ### 2. Parabolic Bay (`m = 2`) Support Recovery -/

/-- Support recovery in the parabolic bay case `m = 2` (`final.tex` lines 384–391): if
`ψ₀(s) = s⁻¹ ∫_0^s ψ_shoreline(√6 r) dr` for `s > 0`, then
`posSupportInf ψ₀ = posSupportInf (fun r ↦ ψ_shoreline (√6 * r))`. -/
theorem posSupportInf_eq_of_m_eq_two {ψ₀ ψ_shoreline : ℝ → ℝ}
    (hψ₀ : ContinuousOn ψ₀ (Set.Ici 0))
    (hψs : ContinuousOn ψ_shoreline (Set.Ici 0))
    (heq : ∀ s > 0, ψ₀ s = s⁻¹ * ∫ r in (0 : ℝ)..s, ψ_shoreline (Real.sqrt 6 * r))
    (hne : (posSupport (fun r ↦ ψ_shoreline (Real.sqrt 6 * r))).Nonempty) :
    posSupportInf ψ₀ = posSupportInf (fun r ↦ ψ_shoreline (Real.sqrt 6 * r)) := by
  have _ := hψ₀
  let g : ℝ → ℝ := fun r ↦ ψ_shoreline (Real.sqrt 6 * r)
  let F : ℝ → ℝ := fun s ↦ ∫ r in (0 : ℝ)..s, g r
  have hg_cont : ContinuousOn g (Set.Ici 0) := by
    refine hψs.comp (continuous_const.mul continuous_id).continuousOn ?_
    intro r hr
    exact mul_nonneg (Real.sqrt_nonneg 6) hr
  have hF_deriv : ∀ r > 0, HasDerivAt F (g r) r := by
    intro r hr
    have hIcc : Set.Icc (0 : ℝ) r ⊆ Set.Ici 0 := fun _ hx ↦ hx.1
    have hint : IntervalIntegrable g volume 0 r :=
      (hg_cont.mono hIcc).intervalIntegrable_of_Icc hr.le
    have hcont_at : ContinuousAt g r := hg_cont.continuousAt (Ici_mem_nhds hr)
    have hstr : StronglyMeasurableAtFilter g (𝓝 r) volume :=
      ⟨Set.Ioi 0, Ioi_mem_nhds hr,
        (hg_cont.mono Set.Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi⟩
    exact intervalIntegral.integral_hasDerivAt_right hint hstr hcont_at
  have hne_ψ₀ : (posSupport ψ₀).Nonempty := by
    obtain ⟨r₁, hr₁_pos, hr₁_ne⟩ := hne
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hF_zero : ∀ s > 0, F s = 0 := by
      intro s hs
      have hs_not : s ∉ posSupport ψ₀ := by rw [hemp]; exact Set.notMem_empty s
      have hψ₀s : ψ₀ s = 0 := by
        by_contra hne_s
        exact hs_not ⟨hs, hne_s⟩
      rw [heq s hs, mul_eq_zero] at hψ₀s
      rcases hψ₀s with hinv | hFs
      · exact False.elim (inv_ne_zero hs.ne' hinv)
      · exact hFs
    have hev : F =ᶠ[𝓝 r₁] 0 := by
      filter_upwards [Ioi_mem_nhds hr₁_pos] with s hs
      exact hF_zero s hs
    have hder0 : deriv F r₁ = 0 := by
      rw [hev.deriv_eq]
      simp
    exact hr₁_ne ((hF_deriv r₁ hr₁_pos).deriv.symm.trans hder0)
  have hle₁ : posSupportInf g ≤ posSupportInf ψ₀ := by
    refine le_posSupportInf hne_ψ₀ fun s hs ↦ ?_
    by_contra hlt
    push Not at hlt
    have hzero : EqOn g 0 (Set.Ioc 0 s) := by
      intro r hr
      exact eqOn_zero_Ioo_of_le_posSupportInf le_rfl r ⟨hr.1, hr.2.trans_lt hlt⟩
    have hFs : F s = 0 := by
      dsimp [F]
      rw [intervalIntegral.integral_of_le hs.1.le]
      exact setIntegral_eq_zero_of_forall_eq_zero fun r hr ↦ hzero hr
    have hψ₀s : ψ₀ s = 0 := by
      rw [heq s hs.1]
      change s⁻¹ * F s = 0
      rw [hFs, mul_zero]
    exact hs.2 hψ₀s
  have hle₂ : posSupportInf ψ₀ ≤ posSupportInf g := by
    refine le_posSupportInf hne fun r₁ hr₁ ↦ ?_
    by_contra hlt
    push Not at hlt
    have hF_zero_Ioo : ∀ s ∈ Set.Ioo 0 (posSupportInf ψ₀), F s = 0 := by
      intro s hs
      have hψ₀s : ψ₀ s = 0 := eqOn_zero_Ioo_of_le_posSupportInf le_rfl s hs
      rw [heq s hs.1, mul_eq_zero] at hψ₀s
      rcases hψ₀s with hinv | hFs
      · exact False.elim (inv_ne_zero hs.1.ne' hinv)
      · exact hFs
    have hev : F =ᶠ[𝓝 r₁] 0 := by
      filter_upwards [Ioo_mem_nhds hr₁.1 hlt] with s hs
      exact hF_zero_Ioo s hs
    have hder0 : deriv F r₁ = 0 := by
      rw [hev.deriv_eq]
      simp
    exact hr₁.2 ((hF_deriv r₁ hr₁.1).deriv.symm.trans hder0)
  exact le_antisymm hle₂ hle₁

/-! ### 3. Abel Operator as Positive Half-Line Convolution & Kernel Non-Vanishing -/

/-- Expression of the singular Abel-type operator `[𝒜_α f](r)` for `0 ≤ r` as `(1 / 2)` times
the positive half-line convolution of `v ↦ f(√v) / √v` with `w ↦ w^(-α)` evaluated at `r²`. -/
theorem abelOperator_eq_half_posConvolution (α : ℝ) (f : ℝ → ℝ) {r : ℝ} (hr : 0 ≤ r) :
    abelOperator α f r =
      (1 / 2) * MeasureTheory.posConvolution
        (fun v ↦ if 0 < v then f (Real.sqrt v) / Real.sqrt v else 0)
        (fun w ↦ if 0 < w then w ^ (-α) else 0)
        (ContinuousLinearMap.mul ℝ ℝ) MeasureTheory.volume (r ^ 2) := by
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · simp [abelOperator_apply, MeasureTheory.posConvolution_zero]
  · have hr2_pos : 0 < r ^ 2 := sq_pos_of_pos hr_pos
    let F : ℝ → ℝ := fun v ↦ if 0 < v then f (Real.sqrt v) / Real.sqrt v else 0
    let G : ℝ → ℝ := fun w ↦ if 0 < w then w ^ (-α) else 0
    let φ : ℝ → ℝ := fun v ↦ Real.sqrt v
    let φ' : ℝ → ℝ := fun v ↦ 1 / (2 * Real.sqrt v)
    let g : ℝ → ℝ := fun x ↦ f x / (r ^ 2 - x ^ 2) ^ α
    have hφ_img : φ '' Set.Ioo (0 : ℝ) (r ^ 2) = Set.Ioo 0 r := by
      ext x
      simp only [mem_image, mem_Ioo, φ]
      constructor
      · rintro ⟨v, ⟨hv0, hvr⟩, rfl⟩
        refine ⟨Real.sqrt_pos.mpr hv0, ?_⟩
        calc Real.sqrt v < Real.sqrt (r ^ 2) := Real.sqrt_lt_sqrt hv0.le hvr
          _ = r := Real.sqrt_sq hr
      · rintro ⟨hx0, hxr⟩
        refine ⟨x ^ 2, ⟨sq_pos_of_pos hx0, sq_lt_sq.mpr ?_⟩, Real.sqrt_sq hx0.le⟩
        rw [abs_of_pos hx0, abs_of_pos hr_pos]
        exact hxr
    have hφ_inj : Set.InjOn φ (Set.Ioo (0 : ℝ) (r ^ 2)) := by
      intro v₁ hv₁ v₂ hv₂ heq
      exact (Real.sqrt_inj hv₁.1.le hv₂.1.le).mp heq
    have hφ_deriv : ∀ v ∈ Set.Ioo (0 : ℝ) (r ^ 2),
        HasDerivWithinAt φ (φ' v) (Set.Ioo (0 : ℝ) (r ^ 2)) v := by
      intro v hv
      exact (HasDerivAt.sqrt (hasDerivAt_id v) hv.1.ne').hasDerivWithinAt
    have hcongr : EqOn (fun v ↦ |φ' v| • g (φ v))
        (fun v ↦ (1 / 2) * (F v * G (r ^ 2 - v))) (Set.Ioo (0 : ℝ) (r ^ 2)) := by
      intro v hv
      have hv0 : 0 < v := hv.1
      have hrv : 0 < r ^ 2 - v := sub_pos.mpr hv.2
      have hsqrt_pos : 0 < Real.sqrt v := Real.sqrt_pos.mpr hv0
      have hφ'_pos : 0 < φ' v := div_pos one_pos (mul_pos two_pos hsqrt_pos)
      dsimp [φ', g, φ, F, G]
      rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hv0),
        ite_eq_left_iff.mpr fun h ↦ False.elim (h hrv),
        abs_of_pos hφ'_pos, Real.sq_sqrt hv0.le, Real.rpow_neg hrv.le, div_eq_mul_inv]
      ring
    rw [abelOperator_apply, intervalIntegral.integral_of_le hr, integral_Ioc_eq_integral_Ioo,
      MeasureTheory.posConvolution_mul_apply_of_pos F G hr2_pos,
      intervalIntegral.integral_of_le hr2_pos.le, integral_Ioc_eq_integral_Ioo,
      ← hφ_img, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hφ_deriv hφ_inj g,
      setIntegral_congr_fun measurableSet_Ioo hcongr, integral_const_mul]

/-- The singular power kernel `w ↦ if 0 < w then w ^ (-α) else 0` has initial zero length `0` on
every positive interval `(0, T)`. -/
theorem initialZeroLen_rpow_neg_eq_zero (α : ℝ) {T : ℝ} (hT : 0 < T) :
    MeasureTheory.initialZeroLen T (fun w ↦ if 0 < w then w ^ (-α) else 0) = 0 := by
  have _ := hT
  rw [MeasureTheory.initialZeroLen_eq_zero_iff]
  intro ℓ hℓ hzero
  have hae : ∀ᵐ w ∂volume.restrict (Set.Ioo 0 ℓ), False := by
    filter_upwards [hzero, ae_restrict_mem measurableSet_Ioo] with w hw0 hw
    have hw_pos : 0 < w := hw.1
    rw [Pi.zero_apply, ite_eq_left_iff.mpr fun h ↦ False.elim (h hw_pos)] at hw0
    exact (Real.rpow_pos_of_pos hw_pos (-α)).ne' hw0
  rw [ae_iff, Measure.restrict_apply' measurableSet_Ioo] at hae
  have hvol : volume (Set.Ioo (0 : ℝ) ℓ) = 0 :=
    measure_mono_null (fun _ hw ↦ Set.mem_inter (fun h ↦ h) hw) hae
  rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero, sub_zero] at hvol
  linarith [hℓ.1]

/-! ### 4. General Power-Shaped Bay (`m > 2`) Support Recovery -/

private lemma integrableOn_rpow_Ioo {p T : ℝ} (hp : -1 < p) (hT : 0 < T) :
    IntegrableOn (fun x : ℝ ↦ x ^ p) (Set.Ioo 0 T) :=
  (intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le).mp
    (intervalIntegral.intervalIntegrable_rpow' hp)

private lemma integrableOn_halfConv_source {g : ℝ → ℝ} {T : ℝ}
    (hg : ContinuousOn g (Set.Ici 0)) (hT : 0 < T) :
    IntegrableOn (fun v ↦ if 0 < v then g (Real.sqrt v) / Real.sqrt v else 0)
      (Set.Ioo 0 T) := by
  have hcomp_cont : ContinuousOn (fun v ↦ g (Real.sqrt v)) (Set.Icc 0 T) :=
    hg.comp Real.continuous_sqrt.continuousOn fun v _ ↦ Real.sqrt_nonneg v
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcomp_cont
  have hrpow : IntegrableOn (fun v : ℝ ↦ v ^ (-(1 / 2 : ℝ))) (Set.Ioo 0 T) :=
    integrableOn_rpow_Ioo (by norm_num) hT
  have haestr : AEStronglyMeasurable (fun v ↦ g (Real.sqrt v)) (volume.restrict (Set.Ioo 0 T)) :=
    (hcomp_cont.aestronglyMeasurable measurableSet_Icc).mono_measure
      (Measure.restrict_mono Ioo_subset_Icc_self le_rfl)
  have hmul : IntegrableOn (fun v ↦ g (Real.sqrt v) * v ^ (-(1 / 2 : ℝ))) (Set.Ioo 0 T) := by
    refine hrpow.bdd_mul (c := max M 0) haestr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
    exact (hM v (Ioo_subset_Icc_self hv)).trans (le_max_left M 0)
  refine hmul.congr_fun (fun v hv ↦ ?_) measurableSet_Ioo
  have hv0 : 0 < v := hv.1
  dsimp only
  rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hv0),
    Real.sqrt_eq_rpow, Real.rpow_neg hv0.le, ← div_eq_mul_inv]

/-- Titchmarsh vanishing lemma for the singular Abel-type operator: for `α < 1` and
`ContinuousOn g (Set.Ici 0)`, if `[𝒜_α g](s) = 0` for all `s ∈ (0, b)`, then `g r = 0` for all
`r ∈ (0, b)`. -/
theorem eqOn_zero_Ioo_of_abelOperator_eqOn_zero {α b : ℝ} (hα : α < 1)
    {g : ℝ → ℝ} (hg : ContinuousOn g (Set.Ici 0))
    (habel : ∀ s ∈ Set.Ioo 0 b, abelOperator α g s = 0) :
    ∀ r ∈ Set.Ioo 0 b, g r = 0 := by
  intro r hr
  have hb_pos : 0 < b := hr.1.trans hr.2
  have hb2_pos : 0 < b ^ 2 := sq_pos_of_pos hb_pos
  let G : ℝ → ℝ := fun v ↦ if 0 < v then g (Real.sqrt v) / Real.sqrt v else 0
  let K : ℝ → ℝ := fun w ↦ if 0 < w then w ^ (-α) else 0
  have hconv_ae : MeasureTheory.posConvolution G K (ContinuousLinearMap.mul ℝ ℝ) volume =ᵐ[
      volume.restrict (Set.Ioo 0 (b ^ 2))] 0 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    set s := Real.sqrt t
    have hs_pos : 0 < s := Real.sqrt_pos.mpr ht.1
    have hs_lt : s < b := by
      calc Real.sqrt t < Real.sqrt (b ^ 2) := Real.sqrt_lt_sqrt ht.1.le ht.2
        _ = b := Real.sqrt_sq hb_pos.le
    have h0 := habel s ⟨hs_pos, hs_lt⟩
    rw [abelOperator_eq_half_posConvolution α g hs_pos.le, Real.sq_sqrt ht.1.le, mul_eq_zero] at h0
    rcases h0 with hhalf | hconv
    · norm_num at hhalf
    · exact hconv
  have hG_int : IntegrableOn G (Set.Ioo 0 (b ^ 2)) :=
    integrableOn_halfConv_source hg hb2_pos
  have hK_int : IntegrableOn K (Set.Ioo 0 (b ^ 2)) := by
    refine (integrableOn_rpow_Ioo (by linarith : -1 < -α) hb2_pos).congr_fun
      (fun w hw ↦ ?_) measurableSet_Ioo
    dsimp [K]
    exact (ite_eq_left_iff.mpr fun h ↦ False.elim (h hw.1)).symm
  have htitch := (MeasureTheory.posConvolution_ae_eq_zero_Ioo_iff hb2_pos hG_int hK_int).mp
    hconv_ae
  rw [initialZeroLen_rpow_neg_eq_zero α hb2_pos, add_zero] at htitch
  have hG_ae : G =ᵐ[volume.restrict (Set.Ioo 0 (b ^ 2))] 0 := by
    have hsub : Set.Ioo (0 : ℝ) (b ^ 2) ⊆
        Set.Ioo 0 (MeasureTheory.initialZeroLen (b ^ 2) G) :=
      Set.Ioo_subset_Ioo le_rfl htitch
    exact ae_restrict_of_ae_restrict_of_subset hsub
      (MeasureTheory.ae_eq_zero_on_initialZeroLen (b ^ 2) G)
  have hG_cont : ContinuousOn G (Set.Ioo 0 (b ^ 2)) := by
    have hnum : ContinuousOn (fun v ↦ g (Real.sqrt v)) (Set.Ioo 0 (b ^ 2)) :=
      hg.comp Real.continuous_sqrt.continuousOn fun v _ ↦ Real.sqrt_nonneg v
    have hdiv : ContinuousOn (fun v ↦ g (Real.sqrt v) / Real.sqrt v) (Set.Ioo 0 (b ^ 2)) :=
      hnum.div Real.continuous_sqrt.continuousOn fun v hv ↦ (Real.sqrt_pos.mpr hv.1).ne'
    refine hdiv.congr fun v hv ↦ ?_
    dsimp [G]
    exact ite_eq_left_iff.mpr fun h ↦ False.elim (h hv.1)
  have hG_zero_Ioo : ∀ v ∈ Set.Ioo 0 (b ^ 2), G v = 0 := by
    have hopen : IsOpen {v ∈ Set.Ioo 0 (b ^ 2) | G v ≠ 0} :=
      hG_cont.isOpen_inter_preimage isOpen_Ioo isOpen_ne
    have hmeas_zero : volume {v ∈ Set.Ioo 0 (b ^ 2) | G v ≠ 0} = 0 := by
      rw [EventuallyEq, ae_iff, Measure.restrict_apply' measurableSet_Ioo] at hG_ae
      exact measure_mono_null (fun x hx ↦ Set.mem_inter hx.2 hx.1) hG_ae
    have hempty : {v ∈ Set.Ioo 0 (b ^ 2) | G v ≠ 0} = ∅ :=
      (hopen.measure_eq_zero_iff (μ := volume)).mp hmeas_zero
    intro v hv
    by_contra hGv
    have : v ∈ ({w ∈ Set.Ioo 0 (b ^ 2) | G w ≠ 0} : Set ℝ) := ⟨hv, hGv⟩
    rw [hempty] at this
    exact this
  have hr2 : r ^ 2 ∈ Set.Ioo 0 (b ^ 2) :=
    ⟨sq_pos_of_pos hr.1, sq_lt_sq.mpr (by rw [abs_of_pos hr.1, abs_of_pos hb_pos]; exact hr.2)⟩
  have hGr2 := hG_zero_Ioo (r ^ 2) hr2
  dsimp [G] at hGr2
  rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hr2.1),
    Real.sqrt_sq hr.1.le, div_eq_zero_iff] at hGr2
  exact hGr2.resolve_right hr.1.ne'

/-- Lower-bound inequality (`posSupportInf ψ₀ ≤ posSupportInf (fun r ↦ ψ_shoreline (q * r / π))`)
for a power-shaped bay with `m > 2` from the differentiated Abel representation
`ψ_shoreline(q r / π) = C d/dr [𝒜_{(m+2)/(2m)} (s · s^{2/m} ψ₀(s))](r)`. -/
theorem posSupportInf_le_of_two_lt {m q C : ℝ} (hm : 2 < m) (hq : 0 < q) (hC : C ≠ 0)
    {ψ₀ ψ_shoreline : ℝ → ℝ}
    (hψ₀ : ContinuousOn ψ₀ (Set.Ici 0))
    (hψs : ContinuousOn ψ_shoreline (Set.Ici 0))
    (hne : (posSupport (fun r ↦ ψ_shoreline (q * r / Real.pi))).Nonempty)
    (heq : ∀ r > 0, ψ_shoreline (q * r / Real.pi) =
      C * deriv (abelOperator ((m + 2) / (2 * m)) (fun s ↦ s * s ^ (2 / m) * ψ₀ s)) r) :
    posSupportInf ψ₀ ≤ posSupportInf (fun r ↦ ψ_shoreline (q * r / Real.pi)) := by
  have _ := hm
  have _ := hq
  have _ := hC
  have _ := hψ₀
  have _ := hψs
  let g : ℝ → ℝ := fun r ↦ ψ_shoreline (q * r / Real.pi)
  let A : ℝ → ℝ := abelOperator ((m + 2) / (2 * m)) (fun s ↦ s * s ^ (2 / m) * ψ₀ s)
  by_contra hlt
  push Not at hlt
  have hb_pos : 0 < posSupportInf ψ₀ := (posSupportInf_nonneg g).trans_lt hlt
  have hA_zero : ∀ r ∈ Set.Ioo 0 (posSupportInf ψ₀), A r = 0 := by
    intro r hr
    dsimp [A]
    rw [intervalIntegral.integral_of_le hr.1.le]
    refine setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ ?_
    have hψ₀s : ψ₀ s = 0 :=
      eqOn_zero_Ioo_of_le_posSupportInf le_rfl s ⟨hs.1, hs.2.trans_lt hr.2⟩
    simp [hψ₀s]
  have hg_zero : ∀ r ∈ Set.Ioo 0 (posSupportInf ψ₀), g r = 0 := by
    intro r hr
    have hev : A =ᶠ[𝓝 r] 0 := by
      filter_upwards [Ioo_mem_nhds hr.1 hr.2] with y hy
      exact hA_zero y hy
    have hder0 : deriv A r = 0 := by
      rw [hev.deriv_eq]
      simp
    dsimp [g]
    rw [heq r hr.1]
    change C * deriv A r = 0
    rw [hder0, mul_zero]
  have hb_le : posSupportInf ψ₀ ≤ posSupportInf g := by
    refine le_posSupportInf hne fun r hr ↦ ?_
    by_contra hr_lt
    push Not at hr_lt
    exact hr.2 (hg_zero r ⟨hr.1, hr_lt⟩)
  exact not_lt_of_ge hb_le hlt

/-- Upper-bound inequality (`posSupportInf (fun r ↦ ψ_shoreline (q * r / π)) ≤ posSupportInf ψ₀`)
for a power-shaped bay with `m > 2` from the shoreline Abel equation
`ψ₀(s) = C' s^{-2/m} [𝒜_{1/2 - 1/m} ψ_shoreline(q · / π)](s)`. -/
theorem le_posSupportInf_of_two_lt {m q C' : ℝ} (hm : 2 < m) (hq : 0 < q) (hC' : C' ≠ 0)
    {ψ₀ ψ_shoreline : ℝ → ℝ}
    (hψ₀ : ContinuousOn ψ₀ (Set.Ici 0))
    (hψs : ContinuousOn ψ_shoreline (Set.Ici 0))
    (hne : (posSupport ψ₀).Nonempty)
    (heq : ∀ s > 0, ψ₀ s = C' * s ^ (-(2 / m)) *
      abelOperator (1 / 2 - 1 / m) (fun r ↦ ψ_shoreline (q * r / Real.pi)) s) :
    posSupportInf (fun r ↦ ψ_shoreline (q * r / Real.pi)) ≤ posSupportInf ψ₀ := by
  have _ := hm
  have _ := hq
  have _ := hC'
  have _ := hψ₀
  have _ := hψs
  let g : ℝ → ℝ := fun r ↦ ψ_shoreline (q * r / Real.pi)
  let α : ℝ := 1 / 2 - 1 / m
  have hne_g : (posSupport g).Nonempty := by
    obtain ⟨s₁, hs₁_pos, hs₁_ne⟩ := hne
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hg_all : ∀ r ∈ Set.Ioc 0 s₁, g r = 0 := by
      intro r hr
      by_contra hgr
      have : r ∈ posSupport g := ⟨hr.1, hgr⟩
      rw [hemp] at this
      exact this
    have habel0 : abelOperator α g s₁ = 0 := by
      rw [abelOperator_apply, intervalIntegral.integral_of_le hs₁_pos.le]
      refine setIntegral_eq_zero_of_forall_eq_zero fun r hr ↦ ?_
      rw [hg_all r hr, zero_div]
    have hψ₀s₁ : ψ₀ s₁ = 0 := by
      rw [heq s₁ hs₁_pos]
      change C' * s₁ ^ (-(2 / m)) * abelOperator α g s₁ = 0
      rw [habel0, mul_zero]
    exact hs₁_ne hψ₀s₁
  refine le_posSupportInf hne fun s hs ↦ ?_
  by_contra hs_lt
  push Not at hs_lt
  have habel_zero : abelOperator α g s = 0 := by
    rw [abelOperator_apply, intervalIntegral.integral_of_le hs.1.le]
    refine setIntegral_eq_zero_of_forall_eq_zero fun r hr ↦ ?_
    have hgr : g r = 0 :=
      eqOn_zero_Ioo_of_le_posSupportInf le_rfl r ⟨hr.1, hr.2.trans_lt hs_lt⟩
    rw [hgr, zero_div]
  have hψ₀s : ψ₀ s = 0 := by
    rw [heq s hs.1]
    change C' * s ^ (-(2 / m)) * abelOperator α g s = 0
    rw [habel_zero, mul_zero]
  exact hs.2 hψ₀s

/-- Exact support infimum recovery
`posSupportInf ψ₀ = posSupportInf (fun r ↦ ψ_shoreline (q * r / π))`
for a general power-shaped bay `m > 2` (`final.tex` lines 393–411). -/
theorem posSupportInf_eq_of_two_lt {m q C C' : ℝ} (hm : 2 < m) (hq : 0 < q) (hC : C ≠ 0)
    (hC' : C' ≠ 0) {ψ₀ ψ_shoreline : ℝ → ℝ}
    (hψ₀ : ContinuousOn ψ₀ (Set.Ici 0))
    (hψs : ContinuousOn ψ_shoreline (Set.Ici 0))
    (hne : (posSupport (fun r ↦ ψ_shoreline (q * r / Real.pi))).Nonempty)
    (heq_dir : ∀ r > 0, ψ_shoreline (q * r / Real.pi) =
      C * deriv (abelOperator ((m + 2) / (2 * m)) (fun s ↦ s * s ^ (2 / m) * ψ₀ s)) r)
    (heq_inv : ∀ s > 0, ψ₀ s = C' * s ^ (-(2 / m)) *
      abelOperator (1 / 2 - 1 / m) (fun r ↦ ψ_shoreline (q * r / Real.pi)) s) :
    posSupportInf ψ₀ = posSupportInf (fun r ↦ ψ_shoreline (q * r / Real.pi)) := by
  have hle₁ := posSupportInf_le_of_two_lt hm hq hC hψ₀ hψs hne heq_dir
  have hne_ψ₀ : (posSupport ψ₀).Nonempty := by
    obtain ⟨r₁, hr₁_pos, hr₁_ne⟩ := hne
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hA_zero : ∀ r > 0,
        abelOperator ((m + 2) / (2 * m)) (fun s ↦ s * s ^ (2 / m) * ψ₀ s) r = 0 := by
      intro r hr
      rw [abelOperator_apply, intervalIntegral.integral_of_le hr.le]
      refine setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ ?_
      have hψ₀s : ψ₀ s = 0 := by
        by_contra hne_s
        have : s ∈ posSupport ψ₀ := ⟨hs.1, hne_s⟩
        rw [hemp] at this
        exact this
      simp [hψ₀s]
    have hev : abelOperator ((m + 2) / (2 * m)) (fun s ↦ s * s ^ (2 / m) * ψ₀ s) =ᶠ[𝓝 r₁] 0 := by
      filter_upwards [Ioi_mem_nhds hr₁_pos] with r hr
      exact hA_zero r hr
    have hder0 :
        deriv (abelOperator ((m + 2) / (2 * m)) (fun s ↦ s * s ^ (2 / m) * ψ₀ s)) r₁ = 0 := by
      rw [hev.deriv_eq]
      simp
    have hgr₁ : ψ_shoreline (q * r₁ / Real.pi) = 0 := by
      rw [heq_dir r₁ hr₁_pos, hder0, mul_zero]
    exact hr₁_ne hgr₁
  have hle₂ := le_posSupportInf_of_two_lt hm hq hC' hψ₀ hψs hne_ψ₀ heq_inv
  exact le_antisymm hle₁ hle₂

/-! ### 5. Physical Initial Displacement Support Recovery -/

/-- Exact recovery of the physical initial displacement support infimum
`posSupportInf η₀ = posSupportInf ψ₀` (`final.tex` line 414) from the Carrier–Greenspan
initial relation `ψ₀(x + η₀(x)) = η₀(x)` under the non-breaking monotonicity condition
`StrictMonoOn (fun x ↦ x + η₀ x) (Set.Ici 0)`. -/
theorem posSupportInf_eta0_eq_posSupportInf_psi0 {η₀ ψ₀ : ℝ → ℝ}
    (hη₀ : ContinuousOn η₀ (Set.Ici 0))
    (hη₀0 : η₀ 0 = 0)
    (hmono : StrictMonoOn (fun x ↦ x + η₀ x) (Set.Ici 0))
    (hne : (posSupport η₀).Nonempty)
    (hrel : ∀ x ≥ 0, ψ₀ (x + η₀ x) = η₀ x) :
    posSupportInf η₀ = posSupportInf ψ₀ := by
  let Φ : ℝ → ℝ := fun x ↦ x + η₀ x
  set a := posSupportInf η₀
  have ha_nonneg : 0 ≤ a := posSupportInf_nonneg η₀
  have hΦ0 : Φ 0 = 0 := by simp [Φ, hη₀0]
  have hΦ_pos : ∀ {x : ℝ}, 0 < x → 0 < Φ x := by
    intro x hx
    rw [← hΦ0]
    exact hmono (Set.mem_Ici.mpr le_rfl) hx.le hx
  have hη₀_a : η₀ a = 0 := by
    rcases eq_or_lt_of_le ha_nonneg with ha0 | ha_pos
    · rw [← ha0]
      exact hη₀0
    · have hcont_a : ContinuousWithinAt η₀ (Set.Ici 0) a := hη₀ a ha_nonneg
      have hclo : a ∈ closure (Set.Ioo (0 : ℝ) a) := by
        rw [closure_Ioo ha_pos.ne]
        exact ⟨ha_pos.le, le_rfl⟩
      have hmaps : ∀ x ∈ Set.Ioo (0 : ℝ) a, η₀ x ∈ ({0} : Set ℝ) := by
        intro x hx
        exact Set.mem_singleton_iff.mpr (eqOn_zero_Ioo_of_le_posSupportInf le_rfl x hx)
      have hwithin : ContinuousWithinAt η₀ (Set.Ioo (0 : ℝ) a) a :=
        hcont_a.mono fun _ hx ↦ hx.1.le
      have hnebot : (𝓝[Set.Ioo (0 : ℝ) a] a).NeBot :=
        mem_closure_iff_nhdsWithin_neBot.mp hclo
      exact Set.mem_singleton_iff.mp
        (isClosed_singleton.mem_of_tendsto hwithin
          (eventually_nhdsWithin_of_forall hmaps))
  have hΦ_a : Φ a = a := by
    dsimp [Φ]
    rw [hη₀_a, add_zero]
  have hne_ψ₀ : (posSupport ψ₀).Nonempty := by
    obtain ⟨x₁, hx₁_pos, hx₁_ne⟩ := hne
    refine ⟨Φ x₁, hΦ_pos hx₁_pos, ?_⟩
    dsimp [Φ]
    rw [hrel x₁ hx₁_pos.le]
    exact hx₁_ne
  have hle₁ : a ≤ posSupportInf ψ₀ := by
    refine le_posSupportInf hne_ψ₀ fun σ hσ ↦ ?_
    by_contra hσ_lt
    push Not at hσ_lt
    have hη₀σ : η₀ σ = 0 := eqOn_zero_Ioo_of_le_posSupportInf le_rfl σ ⟨hσ.1, hσ_lt⟩
    have hΦσ : Φ σ = σ := by simp [Φ, hη₀σ]
    have hψ₀σ : ψ₀ σ = 0 := by
      rw [← hΦσ]
      dsimp [Φ]
      rw [hrel σ hσ.1.le, hη₀σ]
    exact hσ.2 hψ₀σ
  have hle₂ : posSupportInf ψ₀ ≤ a := by
    by_contra hlt
    push Not at hlt
    have hΦ_cont : ContinuousOn Φ (Set.Ici 0) :=
      continuousOn_id.add hη₀
    obtain ⟨δ, hδ_pos, hδ_ball⟩ :=
      Metric.tendsto_nhdsWithin_nhds.mp (hΦ_cont a ha_nonneg) (posSupportInf ψ₀ - a)
        (sub_pos.mpr hlt)
    obtain ⟨x, hx_supp, hx_lt⟩ := exists_lt_of_csInf_lt hne (lt_add_of_pos_right a hδ_pos)
    have ha_le_x : a ≤ x := posSupportInf_le hx_supp
    have hdist : dist x a < δ := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ha_le_x)]
      linarith
    have hΦx_dist : dist (Φ x) (Φ a) < posSupportInf ψ₀ - a :=
      hδ_ball hx_supp.1.le hdist
    rw [hΦ_a, Real.dist_eq, abs_lt] at hΦx_dist
    have hΦx_lt : Φ x < posSupportInf ψ₀ := by linarith [hΦx_dist.2]
    have hΦx_supp : Φ x ∈ posSupport ψ₀ := by
      refine ⟨hΦ_pos hx_supp.1, ?_⟩
      dsimp [Φ]
      rw [hrel x hx_supp.1.le]
      exact hx_supp.2
    exact not_lt_of_ge (posSupportInf_le hΦx_supp) hΦx_lt
  exact le_antisymm hle₁ hle₂

end Papers.arxiv_2309_14553
