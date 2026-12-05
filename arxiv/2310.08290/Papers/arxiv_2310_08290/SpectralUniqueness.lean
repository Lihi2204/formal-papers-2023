module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wafa Ahmedi, Akram Ben Aissa,
   "Stabilization of a locally transmission problems of two strongly-weakly coupled wave
   systems", arXiv:2310.08290, https://arxiv.org/abs/2310.08290. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/
public import Papers.arxiv_2310_08290.WellPosedness
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Imaginary-Axis Spectral Uniqueness for the Coupled Wave Transmission Operator

Section 3 core spectral uniqueness (`\mathcal{A} U = i μ U ⟹ U = 0` for all `μ ∈ ℝ`) for the
locally damped strongly-weakly coupled wave transmission system in `arXiv:2310.08290v1` under
standard Lean axioms:

1. **1D Linear ODE & Holmgren Cauchy Uniqueness**: Banach-space Grönwall Cauchy uniqueness on
   `[c, d]` from either endpoint, `C¹` upgrade for `H²(a, b; ℂ)` functions satisfying weak
   second-order ODEs on subintervals, and coupled/scalar `H²` Cauchy uniqueness.
2. **Kernel & Purely Imaginary Eigenvalue Triviality**: `\ker(\mathcal{A}) = {0}` (`μ = 0`),
   dissipativity localization of `η` on `(β₂, β₄)` ((3.2)--(3.3)), velocity/second-order
   eigenvalue equations ((3.4)--(3.5)), Step 1 (`φ = ψ = 0` on `(L₀, L)`, (3.6)--(3.14)), Step 2
   (`u = y = 0` on `(0, L₀)` across `x = L₀`, (3.15)--(3.22)), and
   `eq_zero_of_systemOperator_eq_imag_smul`.
-/

public section
noncomputable section
namespace Papers.arxiv_2310_08290

open Complex Filter MeasureTheory Set TopologicalSpace intervalIntegral
open scoped ENNReal InnerProductSpace Interval NNReal Real Topology

/-! ### Section 1: 1D Linear ODE and Weak-to-Classical `H²` Cauchy Uniqueness -/

/-- Banach-space linear ODE uniqueness from a vanishing left endpoint on `[c, d]` via Grönwall's
inequality (`norm_le_gronwallBound_of_norm_deriv_right_le`). -/
theorem eq_zero_on_Icc_of_hasDerivAt_linear_left {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {c d : ℝ} (B : E →L[ℝ] E) {V : ℝ → E}
    (hcont : ContinuousOn V (Icc c d))
    (hder : ∀ x ∈ Ioo c d, HasDerivAt V (B (V x)) x) (hc : V c = 0) :
    ∀ x ∈ Icc c d, V x = 0 := fun x hx ↦ by
  rcases eq_or_lt_of_le hx.1 with rfl | hcx
  · exact hc
  · apply norm_le_zero_iff.mp
    have : (𝓝[Ioo c x] c).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioo hcx.ne]; exact ⟨le_rfl, hcx.le⟩)
    have hlim : Tendsto (fun r ↦ ‖V r‖ * Real.exp (‖B‖ * (x - c))) (𝓝[Ioo c x] c) (𝓝 0) := by
      have hc_mem : c ∈ Icc c d := ⟨le_rfl, hcx.le.trans hx.2⟩
      have hv_lim : Tendsto V (𝓝[Ioo c x] c) (𝓝 0) :=
        hc ▸ (hcont c hc_mem).mono (fun _ hr ↦ ⟨hr.1.le, hr.2.le.trans hx.2⟩)
      simpa using (hv_lim.norm.mul_const (Real.exp (‖B‖ * (x - c))))
    refine ge_of_tendsto hlim (eventually_mem_nhdsWithin.mono fun r hr ↦ ?_)
    have hgron := norm_le_gronwallBound_of_norm_deriv_right_le
      (hcont.mono (Icc_subset_Icc hr.1.le hx.2))
      (fun t ht ↦ (hder t ⟨lt_of_lt_of_le hr.1 ht.1, lt_of_lt_of_le ht.2 hx.2⟩).hasDerivWithinAt)
      le_rfl
      (fun t _ ↦ (B.le_opNorm (V t)).trans_eq (add_zero _).symm)
      x ⟨hr.2.le, le_rfl⟩
    rw [gronwallBound_ε0] at hgron
    exact hgron.trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith [hr.1]) (norm_nonneg B)))
      (norm_nonneg (V r)))

/-- Banach-space linear ODE uniqueness from a vanishing right endpoint on `[c, d]`, deduced from
`eq_zero_on_Icc_of_hasDerivAt_linear_left` by spatial reflection `t ↦ c + d - t`. -/
theorem eq_zero_on_Icc_of_hasDerivAt_linear_right {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {c d : ℝ} (B : E →L[ℝ] E) {V : ℝ → E}
    (hcont : ContinuousOn V (Icc c d))
    (hder : ∀ x ∈ Ioo c d, HasDerivAt V (B (V x)) x) (hd : V d = 0) :
    ∀ x ∈ Icc c d, V x = 0 := fun x hx ↦ by
  let g : ℝ → ℝ := fun t ↦ c + d - t
  have hg_maps : MapsTo g (Icc c d) (Icc c d) :=
    fun t ht ↦ ⟨by dsimp [g]; linarith [ht.2], by dsimp [g]; linarith [ht.1]⟩
  have hW_zero := eq_zero_on_Icc_of_hasDerivAt_linear_left (-B)
    (hcont.comp (by fun_prop) hg_maps)
    (fun t ht ↦ by
      have hgt : g t ∈ Ioo c d := ⟨by dsimp [g]; linarith [ht.2], by dsimp [g]; linarith [ht.1]⟩
      have hg_der : HasDerivAt g (-1) t := (hasDerivAt_id' t).const_sub (c + d)
      exact ((hder (g t) hgt).scomp t hg_der).congr_deriv (by simp))
    (by dsimp [g]; rw [add_sub_cancel_left]; exact hd)
    (g x) (hg_maps hx)
  simpa [g, sub_sub_cancel] using hW_zero

/-- Every `u ∈ H²(a, b; ℂ)` is classically differentiable on `(a, b)` with derivative
`repFun hab (deriv1H2 hu)`. -/
theorem hasDerivAt_repFun_of_isInH2 {a b : ℝ} (hab : a < b) {u : H1Interval a b}
    (hu : IsInH2 a b u) {x : ℝ} (hx : x ∈ Ioo a b) :
    HasDerivAt (repFun hab u) (repFun hab (deriv1H2 hu) x) x := by
  have hint_eq : ∀ t ∈ Icc a b,
      repFun hab u t = repFun hab u a + ∫ s in a..t, repFun hab (deriv1H2 hu) s := fun t ht ↦ by
    have hftc := integral_derivIntervalL_eq_sub hab u (left_mem_Icc.2 hab.le) ht
    have hae : ∀ᵐ s ∂volume.restrict (Ioo a b),
        derivIntervalL a b u s = repFun hab (deriv1H2 hu) s := by
      rw [← valueIntervalL_deriv1H2 hu]; exact value_ae_eq_repFun hab (deriv1H2 hu)
    have hcongr : ∫ s in a..t, derivIntervalL a b u s =
        ∫ s in a..t, repFun hab (deriv1H2 hu) s := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp hae, volume.ae_ne t]
        with s hs hnet hsI
      rw [uIoc_of_le ht.1] at hsI
      exact hs ⟨hsI.1, (lt_of_le_of_ne hsI.2 hnet).trans_le ht.2⟩
    rw [hcongr] at hftc; linear_combination hftc.symm
  have hcont := continuous_repFun hab (deriv1H2 hu)
  have hder_rhs : HasDerivAt (fun t ↦ repFun hab u a + ∫ s in a..t, repFun hab (deriv1H2 hu) s)
      (repFun hab (deriv1H2 hu) x) x :=
    (intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable a x)
      (hcont.stronglyMeasurableAtFilter volume (𝓝 x)) hcont.continuousAt).const_add
      (repFun hab u a)
  exact hder_rhs.congr_of_eventuallyEq
    (Filter.eventually_of_mem (Icc_mem_nhds hx.1 hx.2) hint_eq)

/-- If `u ∈ H²(a, b; ℂ)` vanishes a.e. on `(c, d) ⊆ (a, b)` (`c < d`), then both `repFun hab u`
and `repFun hab (deriv1H2 hu)` vanish everywhere on `[c, d]`. -/
theorem repFun_and_deriv1H2_eq_zero_on_Icc {a b c d : ℝ} (hab : a < b) (hcd : c < d)
    (hac : a ≤ c) (hdb : d ≤ b) {u : H1Interval a b} (hu : IsInH2 a b u)
    (hzero : ∀ᵐ x ∂volume.restrict (Ioo c d), valueIntervalL a b u x = 0) :
    ∀ x ∈ Icc c d, repFun hab u x = 0 ∧ repFun hab (deriv1H2 hu) x = 0 := by
  have hu_rep : ∀ x ∈ Icc c d, repFun hab u x = 0 :=
    Measure.eqOn_Icc_of_ae_eq volume hcd.ne
      (by
        rw [← restrict_Ioo_eq_restrict_Icc]
        filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo hac hdb)
          (value_ae_eq_repFun hab u), hzero] with x h1 h2
        exact h1.symm.trans h2)
      (continuousOn_repFun hab u (Icc c d)) continuousOn_const
  have hdu_oo : ∀ x ∈ Ioo c d, repFun hab (deriv1H2 hu) x = 0 := fun x hx ↦ by
    have h1 := hasDerivAt_repFun_of_isInH2 hab hu ⟨lt_of_le_of_lt hac hx.1, lt_of_lt_of_le hx.2 hdb⟩
    have h2 : HasDerivAt (repFun hab u) 0 x :=
      (hasDerivAt_const x (0 : ℂ)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (Icc_mem_nhds hx.1 hx.2) hu_rep)
    exact h1.unique h2
  have hdu_rep : ∀ x ∈ Icc c d, repFun hab (deriv1H2 hu) x = 0 :=
    Measure.eqOn_Icc_of_ae_eq volume hcd.ne
      (by
        rw [← restrict_Ioo_eq_restrict_Icc]
        exact (ae_restrict_mem measurableSet_Ioo).mono hdu_oo)
      (continuousOn_repFun hab (deriv1H2 hu) (Icc c d)) continuousOn_const
  exact fun x hx ↦ ⟨hu_rep x hx, hdu_rep x hx⟩

/-- If `repFun hab w = 0` on `[c, d] ⊆ [a, b]`, then `derivIntervalL a b w = 0` a.e. on `(c, d)`. -/
theorem derivIntervalL_ae_zero_of_repFun_eq_zero {a b c d : ℝ} (hab : a < b)
    (hac : a ≤ c) (hdb : d ≤ b) (w : H1Interval a b)
    (hw : ∀ x ∈ Icc c d, repFun hab w x = 0) :
    ∀ᵐ x ∂volume.restrict (Ioo c d), derivIntervalL a b w x = 0 := by
  filter_upwards [ae_mono Measure.restrict_le_self (ae_hasDerivAt_repFun hab w),
    ae_restrict_mem measurableSet_Ioo] with x hder hx
  have hx_oc : x ∈ uIoc a b := by
    rw [uIoc_of_le hab.le]; exact ⟨lt_of_le_of_lt hac hx.1, hx.2.le.trans hdb⟩
  have h0 : HasDerivAt (repFun hab w) 0 x :=
    (hasDerivAt_const x (0 : ℂ)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (Icc_mem_nhds hx.1 hx.2) hw)
  exact (hder hx_oc).unique h0

/-- Weak-to-classical `C¹` upgrade on `(c, d) ⊆ (a, b)`: if `u ∈ H²(a, b; ℂ)` satisfies
`deriv2H2 hu = g` a.e. on `(c, d)` with `g` continuous on `[c, d]`, then `repFun hab (deriv1H2 hu)`
has classical derivative `g x` at every point `x ∈ (c, d)`. -/
theorem hasDerivAt_repFun_deriv1H2_of_deriv2H2_ae {a b c d : ℝ} (hab : a < b)
    (hac : a ≤ c) (hdb : d ≤ b) {u : H1Interval a b} (hu : IsInH2 a b u) {g : ℝ → ℂ}
    (hg : ContinuousOn g (Icc c d))
    (hae : ∀ᵐ x ∂volume.restrict (Ioo c d), deriv2H2 hu x = g x)
    {x : ℝ} (hx : x ∈ Ioo c d) :
    HasDerivAt (repFun hab (deriv1H2 hu)) (g x) x := by
  rw [deriv2H2_def] at hae
  have hcd : c < d := hx.1.trans hx.2
  have hc_ab : c ∈ Icc a b := ⟨hac, hcd.le.trans hdb⟩
  have hint_eq : ∀ t ∈ Icc c d,
      repFun hab (deriv1H2 hu) t = repFun hab (deriv1H2 hu) c + ∫ s in c..t, g s := fun t ht ↦ by
    have hftc := integral_derivIntervalL_eq_sub hab (deriv1H2 hu) hc_ab
      ⟨hac.trans ht.1, ht.2.trans hdb⟩
    have hcongr : ∫ s in c..t, derivIntervalL a b (deriv1H2 hu) s = ∫ s in c..t, g s := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp hae, volume.ae_ne t]
        with s hs hnet hsI
      rw [uIoc_of_le ht.1] at hsI
      exact hs ⟨hsI.1, (lt_of_le_of_ne hsI.2 hnet).trans_le ht.2⟩
    rw [hcongr] at hftc; linear_combination hftc.symm
  have hg_meas : StronglyMeasurableAtFilter g (𝓝 x) volume :=
    ⟨Ioo c d, isOpen_Ioo.mem_nhds hx,
      (hg.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo⟩
  have hg_contAt : ContinuousAt g x :=
    (hg x (Ioo_subset_Icc_self hx)).continuousAt (Icc_mem_nhds hx.1 hx.2)
  have hg_int : IntervalIntegrable g volume c x :=
    (hg.mono (Icc_subset_Icc le_rfl hx.2.le)).intervalIntegrable_of_Icc hx.1.le
  have hder_rhs : HasDerivAt (fun t ↦ repFun hab (deriv1H2 hu) c + ∫ s in c..t, g s) (g x) x :=
    (intervalIntegral.integral_hasDerivAt_right hg_int hg_meas hg_contAt).const_add
      (repFun hab (deriv1H2 hu) c)
  exact hder_rhs.congr_of_eventuallyEq
    (Filter.eventually_of_mem (Icc_mem_nhds hx.1 hx.2) hint_eq)

private def coupledOdeMatrixCLM (p₁ q₁ p₂ q₂ : ℂ) :
    ((ℂ × ℂ) × (ℂ × ℂ)) →L[ℝ] ((ℂ × ℂ) × (ℂ × ℂ)) :=
  let π₁ := ContinuousLinearMap.fst ℂ (ℂ × ℂ) (ℂ × ℂ)
  let π₂ := ContinuousLinearMap.snd ℂ (ℂ × ℂ) (ℂ × ℂ)
  let e₁ := (ContinuousLinearMap.fst ℂ ℂ ℂ).comp π₁
  let e₂ := (ContinuousLinearMap.snd ℂ ℂ ℂ).comp π₁
  let e₃ := (ContinuousLinearMap.fst ℂ ℂ ℂ).comp π₂
  let e₄ := (ContinuousLinearMap.snd ℂ ℂ ℂ).comp π₂
  ((e₂.prod (p₁ • e₁ + q₁ • e₃)).prod (e₄.prod (p₂ • e₁ + q₂ • e₃))).restrictScalars ℝ

private lemma coupledOdeMatrixCLM_apply (p₁ q₁ p₂ q₂ : ℂ) (w₁ w₂ w₃ w₄ : ℂ) :
    coupledOdeMatrixCLM p₁ q₁ p₂ q₂ ((w₁, w₂), (w₃, w₄)) =
      ((w₂, p₁ * w₁ + q₁ * w₃), (w₄, p₂ * w₁ + q₂ * w₃)) := by
  simp [coupledOdeMatrixCLM]

private def coupledH2State {a b : ℝ} (hab : a < b) {u y : H1Interval a b}
    (hu : IsInH2 a b u) (hy : IsInH2 a b y) (x : ℝ) : (ℂ × ℂ) × (ℂ × ℂ) :=
  ((repFun hab u x, repFun hab (deriv1H2 hu) x), (repFun hab y x, repFun hab (deriv1H2 hy) x))

private lemma coupledH2State_cont_and_deriv {a b c d : ℝ} (hab : a < b)
    (hac : a ≤ c) (hdb : d ≤ b) {u y : H1Interval a b} (hu : IsInH2 a b u) (hy : IsInH2 a b y)
    {p₁ q₁ p₂ q₂ : ℂ}
    (hu_ode : ∀ᵐ x ∂volume.restrict (Ioo c d),
      deriv2H2 hu x = p₁ * valueIntervalL a b u x + q₁ * valueIntervalL a b y x)
    (hy_ode : ∀ᵐ x ∂volume.restrict (Ioo c d),
      deriv2H2 hy x = p₂ * valueIntervalL a b u x + q₂ * valueIntervalL a b y x) :
    ContinuousOn (coupledH2State hab hu hy) (Icc c d) ∧
      ∀ x ∈ Ioo c d, HasDerivAt (coupledH2State hab hu hy)
        (coupledOdeMatrixCLM p₁ q₁ p₂ q₂ (coupledH2State hab hu hy x)) x := by
  have hsub : Ioo c d ⊆ Ioo a b := Ioo_subset_Ioo hac hdb
  have hu_val := ae_restrict_of_ae_restrict_of_subset hsub (value_ae_eq_repFun hab u)
  have hy_val := ae_restrict_of_ae_restrict_of_subset hsub (value_ae_eq_repFun hab y)
  have hu_ae : ∀ᵐ x ∂volume.restrict (Ioo c d),
      deriv2H2 hu x = p₁ * repFun hab u x + q₁ * repFun hab y x := by
    filter_upwards [hu_ode, hu_val, hy_val] with x h1 h2 h3; rw [h1, h2, h3]
  have hy_ae : ∀ᵐ x ∂volume.restrict (Ioo c d),
      deriv2H2 hy x = p₂ * repFun hab u x + q₂ * repFun hab y x := by
    filter_upwards [hy_ode, hu_val, hy_val] with x h1 h2 h3; rw [h1, h2, h3]
  have hlin_cont (p q : ℂ) :
      ContinuousOn (fun x ↦ p * repFun hab u x + q * repFun hab y x) (Icc c d) :=
    ((continuous_const.mul (continuous_repFun hab u)).add
      (continuous_const.mul (continuous_repFun hab y))).continuousOn
  refine ⟨(((continuous_repFun hab u).prodMk (continuous_repFun hab (deriv1H2 hu))).prodMk
      ((continuous_repFun hab y).prodMk (continuous_repFun hab (deriv1H2 hy)))).continuousOn,
    fun x hx ↦ ?_⟩
  rw [coupledH2State, coupledOdeMatrixCLM_apply]
  exact ((hasDerivAt_repFun_of_isInH2 hab hu (hsub hx)).prodMk
    (hasDerivAt_repFun_deriv1H2_of_deriv2H2_ae hab hac hdb hu (hlin_cont p₁ q₁) hu_ae hx)).prodMk
    ((hasDerivAt_repFun_of_isInH2 hab hy (hsub hx)).prodMk
      (hasDerivAt_repFun_deriv1H2_of_deriv2H2_ae hab hac hdb hy (hlin_cont p₂ q₂) hy_ae hx))

/-- Coupled second-order constant-coefficient `H²` Cauchy uniqueness on `[c, d] ⊆ [a, b]` from
zero Cauchy data `(u, u_x, y, y_x) = 0` at `c`. -/
theorem coupled_h2_ode_eq_zero_on_Icc_left {a b c d : ℝ} (hab : a < b)
    (hac : a ≤ c) (hdb : d ≤ b) {u y : H1Interval a b} (hu : IsInH2 a b u) (hy : IsInH2 a b y)
    {p₁ q₁ p₂ q₂ : ℂ}
    (hu_ode : ∀ᵐ x ∂volume.restrict (Ioo c d),
      deriv2H2 hu x = p₁ * valueIntervalL a b u x + q₁ * valueIntervalL a b y x)
    (hy_ode : ∀ᵐ x ∂volume.restrict (Ioo c d),
      deriv2H2 hy x = p₂ * valueIntervalL a b u x + q₂ * valueIntervalL a b y x)
    (huc : repFun hab u c = 0) (hduc : repFun hab (deriv1H2 hu) c = 0)
    (hyc : repFun hab y c = 0) (hdyc : repFun hab (deriv1H2 hy) c = 0) :
    ∀ x ∈ Icc c d, repFun hab u x = 0 ∧ repFun hab (deriv1H2 hu) x = 0 ∧
      repFun hab y x = 0 ∧ repFun hab (deriv1H2 hy) x = 0 := fun x hx ↦ by
  obtain ⟨hcont, hder⟩ := coupledH2State_cont_and_deriv hab hac hdb hu hy hu_ode hy_ode
  have hx0 := eq_zero_on_Icc_of_hasDerivAt_linear_left (coupledOdeMatrixCLM p₁ q₁ p₂ q₂)
    hcont hder (by simp [coupledH2State, huc, hduc, hyc, hdyc]) x hx
  simp only [coupledH2State, Prod.mk.injEq, Prod.zero_eq_mk] at hx0
  exact ⟨hx0.1.1, hx0.1.2, hx0.2.1, hx0.2.2⟩

/-- Coupled second-order constant-coefficient `H²` Cauchy uniqueness on `[c, d] ⊆ [a, b]` from
zero Cauchy data `(u, u_x, y, y_x) = 0` at `d`. -/
theorem coupled_h2_ode_eq_zero_on_Icc_right {a b c d : ℝ} (hab : a < b)
    (hac : a ≤ c) (hdb : d ≤ b) {u y : H1Interval a b} (hu : IsInH2 a b u) (hy : IsInH2 a b y)
    {p₁ q₁ p₂ q₂ : ℂ}
    (hu_ode : ∀ᵐ x ∂volume.restrict (Ioo c d),
      deriv2H2 hu x = p₁ * valueIntervalL a b u x + q₁ * valueIntervalL a b y x)
    (hy_ode : ∀ᵐ x ∂volume.restrict (Ioo c d),
      deriv2H2 hy x = p₂ * valueIntervalL a b u x + q₂ * valueIntervalL a b y x)
    (hud : repFun hab u d = 0) (hdud : repFun hab (deriv1H2 hu) d = 0)
    (hyd : repFun hab y d = 0) (hdyd : repFun hab (deriv1H2 hy) d = 0) :
    ∀ x ∈ Icc c d, repFun hab u x = 0 ∧ repFun hab (deriv1H2 hu) x = 0 ∧
      repFun hab y x = 0 ∧ repFun hab (deriv1H2 hy) x = 0 := fun x hx ↦ by
  obtain ⟨hcont, hder⟩ := coupledH2State_cont_and_deriv hab hac hdb hu hy hu_ode hy_ode
  have hx0 := eq_zero_on_Icc_of_hasDerivAt_linear_right (coupledOdeMatrixCLM p₁ q₁ p₂ q₂)
    hcont hder (by simp [coupledH2State, hud, hdud, hyd, hdyd]) x hx
  simp only [coupledH2State, Prod.mk.injEq, Prod.zero_eq_mk] at hx0
  exact ⟨hx0.1.1, hx0.1.2, hx0.2.1, hx0.2.2⟩

private lemma zero_h2_ode_ae {a b c d : ℝ} (hac : a ≤ c) (hdb : d ≤ b) (u : H1Interval a b) :
    ∀ᵐ x ∂volume.restrict (Ioo c d),
      deriv2H2 (IsInH2.zero a b) x =
        (0 : ℂ) * valueIntervalL a b u x + (0 : ℂ) * valueIntervalL a b (0 : H1Interval a b) x := by
  rw [deriv2H2_zero]
  filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo hac hdb)
    (Lp.coeFn_zero ℂ 2 (volume.restrict (Ioo a b)))] with x hx0
  simp only [zero_mul, add_zero]; exact hx0

/-- Scalar second-order constant-coefficient `H²` Cauchy uniqueness on `[c, d] ⊆ [a, b]` from
zero Cauchy data `(u(c), u_x(c)) = (0, 0)`. -/
theorem scalar_h2_ode_eq_zero_on_Icc_left {a b c d : ℝ} (hab : a < b)
    (hac : a ≤ c) (hdb : d ≤ b) {u : H1Interval a b} (hu : IsInH2 a b u) {p : ℂ}
    (hu_ode : ∀ᵐ x ∂volume.restrict (Ioo c d), deriv2H2 hu x = p * valueIntervalL a b u x)
    (huc : repFun hab u c = 0) (hduc : repFun hab (deriv1H2 hu) c = 0) :
    ∀ x ∈ Icc c d, repFun hab u x = 0 ∧ repFun hab (deriv1H2 hu) x = 0 := fun x hx ↦ by
  have h := coupled_h2_ode_eq_zero_on_Icc_left hab hac hdb hu (IsInH2.zero a b)
    (p₁ := p) (q₁ := 0) (p₂ := 0) (q₂ := 0)
    (by filter_upwards [hu_ode] with t ht; simp [ht])
    (zero_h2_ode_ae hac hdb u) huc hduc (by simp) (by simp) x hx
  exact ⟨h.1, h.2.1⟩

/-- Scalar second-order constant-coefficient `H²` Cauchy uniqueness on `[c, d] ⊆ [a, b]` from
zero Cauchy data `(u(d), u_x(d)) = (0, 0)`. -/
theorem scalar_h2_ode_eq_zero_on_Icc_right {a b c d : ℝ} (hab : a < b)
    (hac : a ≤ c) (hdb : d ≤ b) {u : H1Interval a b} (hu : IsInH2 a b u) {p : ℂ}
    (hu_ode : ∀ᵐ x ∂volume.restrict (Ioo c d), deriv2H2 hu x = p * valueIntervalL a b u x)
    (hud : repFun hab u d = 0) (hdud : repFun hab (deriv1H2 hu) d = 0) :
    ∀ x ∈ Icc c d, repFun hab u x = 0 ∧ repFun hab (deriv1H2 hu) x = 0 := fun x hx ↦ by
  have h := coupled_h2_ode_eq_zero_on_Icc_right hab hac hdb hu (IsInH2.zero a b)
    (p₁ := p) (q₁ := 0) (p₂ := 0) (q₂ := 0)
    (by filter_upwards [hu_ode] with t ht; simp [ht])
    (zero_h2_ode_ae hac hdb u) hud hdud (by simp) (by simp) x hx
  exact ⟨h.1, h.2.1⟩

private lemma h1_eq_zero_of_repFun_eq_zero {a b : ℝ} (hab : a < b) (w : H1Interval a b)
    (hw : ∀ x ∈ Icc a b, repFun hab w x = 0) : w = 0 :=
  valueIntervalL_injective a b <| by
    rw [map_zero]
    exact Lp.ext <| by
      filter_upwards [value_ae_eq_repFun hab w, ae_restrict_mem measurableSet_Ioo,
        Lp.coeFn_zero ℂ 2 (volume.restrict (Ioo a b))] with x h1 hxI h0
      rw [h1, hw x (Ioo_subset_Icc_self hxI), h0]; rfl

/-! ### Section 2: Imaginary-Axis Eigenvalue Equations -/

/-- Equations (3.2)--(3.3): if `\mathcal{A} U = i μ U`, then `η = 0` a.e. on the damping interval
`(β₂, β₄)` and `d₂MulL P U.1.η = 0` in `L²(L₀, L)`. -/
theorem eta_ae_zero_on_damping_of_imag_eig (P : TransmissionCoefficients) (μ : ℝ)
    (U : (systemOperator P).domain)
    (h : systemOperator P U = ((μ : ℂ) * I) • (U : EnergySpace P)) :
    (∀ᵐ x ∂volume.restrict (Ioo P.β₂ P.β₄), U.1.η x = 0) ∧ d₂MulL P U.1.η = 0 := by
  have hre : (⟪systemOperator P U, (U : EnergySpace P)⟫_ℂ).re = 0 := by
    rw [h, inner_smul_left, inner_self_eq_norm_sq_to_K (𝕜 := ℂ), RCLike.ofReal_eq_complex_ofReal]
    simp [Complex.mul_re, ← Complex.ofReal_pow]
  have hint0 : ∫ x in Ioo P.β₂ P.β₄, ‖U.1.η x‖ ^ 2 = 0 := by
    have hdiss := re_inner_systemOperator_self_eq_subinterval P U
    rw [hre] at hdiss
    exact (mul_eq_zero.mp hdiss.symm).resolve_left (neg_ne_zero.mpr P.d₂_pos.ne')
  have hsub : Ioo P.β₂ P.β₄ ⊆ Ioo P.L₀ P.L :=
    Ioo_subset_Ioo (P.L₀_lt_β₁.trans P.β₁_lt_β₂).le P.β₄_lt_L.le
  have hint_on : IntegrableOn (fun x ↦ ‖U.1.η x‖ ^ 2) (Ioo P.β₂ P.β₄) volume :=
    ((Lp.memLp U.1.η).norm.integrable_sq).mono_measure (Measure.restrict_mono hsub le_rfl)
  have hae_sq : ∀ᵐ x ∂volume.restrict (Ioo P.β₂ P.β₄), ‖U.1.η x‖ ^ 2 = 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _ ↦ sq_nonneg _)
      hint_on).mp hint0
  have hae_η : ∀ᵐ x ∂volume.restrict (Ioo P.β₂ P.β₄), U.1.η x = 0 :=
    hae_sq.mono fun _ hx ↦ norm_eq_zero.mp (sq_eq_zero_iff.mp hx)
  refine ⟨hae_η, Lp.ext ?_⟩
  filter_upwards [d₂MulL_ae P U.1.η, Lp.coeFn_zero ℂ 2 (volume.restrict (Ioo P.L₀ P.L)),
    ae_mono Measure.restrict_le_self ((ae_restrict_iff' measurableSet_Ioo).mp hae_η)]
    with x hd h0 hx_β
  rw [hd, h0, Pi.zero_apply]
  by_cases hx : x ∈ Ioo P.β₂ P.β₄
  · simp [hx_β hx]
  · simp [hx]

/-- Equation (3.4): velocity components `v = i μ u`, `z = i μ y`, `η = i μ φ`, `ξ = i μ ψ` for an
imaginary-axis eigenvector `\mathcal{A} U = i μ U`. -/
theorem imag_eig_velocities (P : TransmissionCoefficients) (μ : ℝ)
    (U : (systemOperator P).domain)
    (h : systemOperator P U = ((μ : ℂ) * I) • (U : EnergySpace P)) :
    U.1.v = ((μ : ℂ) * I) • valueIntervalL 0 P.L₀ U.1.u.1 ∧
    U.1.z = ((μ : ℂ) * I) • valueIntervalL 0 P.L₀ U.1.y.1 ∧
    U.1.η = ((μ : ℂ) * I) • valueIntervalL P.L₀ P.L U.1.φ.1 ∧
    U.1.ξ = ((μ : ℂ) * I) • valueIntervalL P.L₀ P.L U.1.ψ.1 := by
  have hu := congrArg EnergySpace.u h
  have hy := congrArg EnergySpace.y h
  have hφ := congrArg EnergySpace.φ h
  have hψ := congrArg EnergySpace.ψ h
  simp only [systemOperator_u, systemOperator_y, systemOperator_φ, systemOperator_ψ,
    EnergySpace.smul_u, EnergySpace.smul_y, EnergySpace.smul_φ, EnergySpace.smul_ψ] at hu hy hφ hψ
  exact ⟨by rw [← value_domVH1 U, hu, Submodule.coe_smul, map_smul],
    by rw [← value_domZH1 U, hy, Submodule.coe_smul, map_smul],
    by rw [← value_domEtaH1 U, hφ, Submodule.coe_smul, map_smul],
    by rw [← value_domXiH1 U, hψ, Submodule.coe_smul, map_smul]⟩

/-- Equation (3.5): reduced second-order spatial differential system for `(u, y, φ, ψ)` when
`\mathcal{A} U = i μ U`. -/
theorem imag_eig_second_order (P : TransmissionCoefficients) (μ : ℝ)
    (U : (systemOperator P).domain)
    (h : systemOperator P U = ((μ : ℂ) * I) • (U : EnergySpace P)) :
    ((μ : ℂ) ^ 2) • valueIntervalL 0 P.L₀ U.1.u.1 + (P.a₁ : ℂ) • deriv2H2 (domUH2 U) -
        c₁MulL P (valueIntervalL 0 P.L₀ U.1.y.1) = 0 ∧
      ((μ : ℂ) ^ 2) • valueIntervalL 0 P.L₀ U.1.y.1 + deriv2H2 (domYH2 U) -
        c₁MulL P (valueIntervalL 0 P.L₀ U.1.u.1) = 0 ∧
      ((μ : ℂ) ^ 2) • valueIntervalL P.L₀ P.L U.1.φ.1 + (P.a₂ : ℂ) • deriv2H2 (domPhiH2 U) -
        ((μ : ℂ) * I) • c₂MulL P (valueIntervalL P.L₀ P.L U.1.ψ.1) = 0 ∧
      ((μ : ℂ) ^ 2) • valueIntervalL P.L₀ P.L U.1.ψ.1 + deriv2H2 (domPsiH2 U) +
        ((μ : ℂ) * I) • c₂MulL P (valueIntervalL P.L₀ P.L U.1.φ.1) = 0 := by
  obtain ⟨hv_vel, hz_vel, hη_vel, hξ_vel⟩ := imag_eig_velocities P μ U h
  have hd2 := (eta_ae_zero_on_damping_of_imag_eig P μ U h).2
  have hv := congrArg EnergySpace.v h
  have hz := congrArg EnergySpace.z h
  have hη := congrArg EnergySpace.η h
  have hξ := congrArg EnergySpace.ξ h
  simp only [systemOperator_v, systemOperator_z, systemOperator_η, systemOperator_ξ,
    EnergySpace.smul_v, EnergySpace.smul_z, EnergySpace.smul_η, EnergySpace.smul_ξ] at hv hz hη hξ
  have hsq : ((μ : ℂ) * I) * ((μ : ℂ) * I) = -((μ : ℂ) ^ 2) := by
    rw [mul_mul_mul_comm, I_mul_I]; ring
  rw [hv_vel, smul_smul, hsq, neg_smul] at hv
  rw [hz_vel, smul_smul, hsq, neg_smul] at hz
  rw [hd2, sub_zero, hξ_vel, map_smul, hη_vel, smul_smul, hsq, neg_smul] at hη
  rw [hη_vel, map_smul, hξ_vel, smul_smul, hsq, neg_smul] at hξ
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [sub_eq_iff_eq_add.mp hv]; abel
  · rw [sub_eq_iff_eq_add.mp hz]; abel
  · rw [sub_eq_iff_eq_add.mp hη]; abel
  · rw [← eq_neg_iff_add_eq_zero.mp hξ]; abel

/-! ### Section 3: Step 1 (`φ = ψ = 0`), Step 2 (`u = y = 0`), and Main Eigenvalue Theorem -/

/-- **Section 3, Step 1** (equations (3.6)--(3.14)): for `μ ≠ 0`, any eigenvector satisfying
`\mathcal{A} U = i μ U` has `φ = 0` and `ψ = 0` on `(L₀, L)`. -/
theorem phi_psi_eq_zero_of_imag_eig (P : TransmissionCoefficients) {μ : ℝ} (hμ : μ ≠ 0)
    (U : (systemOperator P).domain)
    (h : systemOperator P U = ((μ : ℂ) * I) • (U : EnergySpace P)) :
    U.1.φ = 0 ∧ U.1.ψ = 0 := by
  have hL0L := P.L₀_lt_L
  have hL0_β1 := P.L₀_lt_β₁; have hβ1_β2 := P.β₁_lt_β₂
  have hβ2_β3 := P.β₂_lt_β₃; have hβ3_β4 := P.β₃_lt_β₄; have hβ4_L := P.β₄_lt_L
  have hL0_β2 := hL0_β1.trans hβ1_β2; have hβ2_β4 := hβ2_β3.trans hβ3_β4
  have hβ3_L := hβ3_β4.trans hβ4_L
  have ha2_ne : (P.a₂ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr P.a₂_pos.ne'
  have hiμ_ne : (μ : ℂ) * I ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hμ) I_ne_zero
  obtain ⟨hη_zero, -⟩ := eta_ae_zero_on_damping_of_imag_eig P μ U h
  obtain ⟨-, -, hη_vel, -⟩ := imag_eig_velocities P μ U h
  obtain ⟨-, -, hφ_eq, hψ_eq⟩ := imag_eig_second_order P μ U h
  -- (3.6): `φ = 0` and `φ_x = 0` on `[β₂, β₄]`
  have hφ_ae_β24 : ∀ᵐ x ∂volume.restrict (Ioo P.β₂ P.β₄),
      valueIntervalL P.L₀ P.L U.1.φ.1 x = 0 := by
    filter_upwards [hη_zero, ae_restrict_of_ae_restrict_of_subset
      (Ioo_subset_Ioo hL0_β2.le hβ4_L.le)
      (Lp.coeFn_smul ((μ : ℂ) * I) (valueIntervalL P.L₀ P.L U.1.φ.1))] with x hx0 hxs
    rw [hη_vel, hxs, Pi.smul_apply, smul_eq_mul] at hx0
    exact (mul_eq_zero.mp hx0).resolve_left hiμ_ne
  have hφ_β24 := repFun_and_deriv1H2_eq_zero_on_Icc hL0L hβ2_β4 hL0_β2.le hβ4_L.le
    (domPhiH2 U) hφ_ae_β24
  -- Pointwise a.e. equations for `φ_{xx}` and `ψ_{xx}` on `(L₀, L)`
  have hφ_ode_all : ∀ᵐ x ∂volume.restrict (Ioo P.L₀ P.L),
      deriv2H2 (domPhiH2 U) x =
        (-((μ : ℂ) ^ 2) / (P.a₂ : ℂ)) * valueIntervalL P.L₀ P.L U.1.φ.1 x +
          (((μ : ℂ) * I * (P.c₂Fun x : ℂ)) / (P.a₂ : ℂ)) * valueIntervalL P.L₀ P.L U.1.ψ.1 x := by
    filter_upwards [Lp.ext_iff.mp hφ_eq,
      Lp.coeFn_sub (((μ : ℂ) ^ 2) • valueIntervalL P.L₀ P.L U.1.φ.1 +
        (P.a₂ : ℂ) • deriv2H2 (domPhiH2 U))
        (((μ : ℂ) * I) • c₂MulL P (valueIntervalL P.L₀ P.L U.1.ψ.1)),
      Lp.coeFn_add (((μ : ℂ) ^ 2) • valueIntervalL P.L₀ P.L U.1.φ.1)
        ((P.a₂ : ℂ) • deriv2H2 (domPhiH2 U)),
      Lp.coeFn_smul ((μ : ℂ) ^ 2) (valueIntervalL P.L₀ P.L U.1.φ.1),
      Lp.coeFn_smul (P.a₂ : ℂ) (deriv2H2 (domPhiH2 U)),
      Lp.coeFn_smul ((μ : ℂ) * I) (c₂MulL P (valueIntervalL P.L₀ P.L U.1.ψ.1)),
      c₂MulL_ae P (valueIntervalL P.L₀ P.L U.1.ψ.1),
      Lp.coeFn_zero ℂ 2 (volume.restrict (Ioo P.L₀ P.L))]
      with x h0 hsub hadd hs1 hs2 hs3 hc2 hz0
    rw [hsub, Pi.sub_apply, hadd, Pi.add_apply, hs1, hs2, hs3, hz0] at h0
    simp only [Pi.smul_apply, Pi.zero_apply, smul_eq_mul, hc2] at h0
    field_simp [ha2_ne]; linear_combination h0
  have hψ_ode_all : ∀ᵐ x ∂volume.restrict (Ioo P.L₀ P.L),
      deriv2H2 (domPsiH2 U) x =
        (-((μ : ℂ) * I * (P.c₂Fun x : ℂ))) * valueIntervalL P.L₀ P.L U.1.φ.1 x +
          (-((μ : ℂ) ^ 2)) * valueIntervalL P.L₀ P.L U.1.ψ.1 x := by
    filter_upwards [Lp.ext_iff.mp hψ_eq,
      Lp.coeFn_add (((μ : ℂ) ^ 2) • valueIntervalL P.L₀ P.L U.1.ψ.1 + deriv2H2 (domPsiH2 U))
        (((μ : ℂ) * I) • c₂MulL P (valueIntervalL P.L₀ P.L U.1.φ.1)),
      Lp.coeFn_add (((μ : ℂ) ^ 2) • valueIntervalL P.L₀ P.L U.1.ψ.1) (deriv2H2 (domPsiH2 U)),
      Lp.coeFn_smul ((μ : ℂ) ^ 2) (valueIntervalL P.L₀ P.L U.1.ψ.1),
      Lp.coeFn_smul ((μ : ℂ) * I) (c₂MulL P (valueIntervalL P.L₀ P.L U.1.φ.1)),
      c₂MulL_ae P (valueIntervalL P.L₀ P.L U.1.φ.1),
      Lp.coeFn_zero ℂ 2 (volume.restrict (Ioo P.L₀ P.L))]
      with x h0 hadd1 hadd2 hs1 hs2 hc2 hz0
    rw [hadd1, Pi.add_apply, hadd2, Pi.add_apply, hs1, hs2, hz0] at h0
    simp only [Pi.smul_apply, Pi.zero_apply, smul_eq_mul, hc2] at h0
    linear_combination h0
  -- (3.7)--(3.8): `ψ = 0` and `ψ_x = 0` on `[β₂, β₃]`
  have hψ_ae_β23 : ∀ᵐ x ∂volume.restrict (Ioo P.β₂ P.β₃),
      valueIntervalL P.L₀ P.L U.1.ψ.1 x = 0 := by
    have hφ2_zero := ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo le_rfl hβ3_β4.le)
      (derivIntervalL_ae_zero_of_repFun_eq_zero hL0L hL0_β2.le hβ4_L.le
        (deriv1H2 (domPhiH2 U)) (fun x hx ↦ (hφ_β24 x hx).2))
    filter_upwards [ae_restrict_of_ae_restrict_of_subset
        (Ioo_subset_Ioo hL0_β2.le hβ3_L.le) hφ_ode_all,
      ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo le_rfl hβ3_β4.le) hφ_ae_β24,
      hφ2_zero, ae_restrict_mem measurableSet_Ioo] with x hode hφ0 hφ2 hxI
    rw [deriv2H2_def, hφ2, hφ0, P.c₂Fun_of_mem ⟨hβ1_β2.trans hxI.1, hxI.2⟩,
      mul_zero, zero_add] at hode
    have hcoef_ne : ((μ : ℂ) * I * (P.c₂ : ℂ)) / (P.a₂ : ℂ) ≠ 0 :=
      div_ne_zero (mul_ne_zero hiμ_ne (Complex.ofReal_ne_zero.mpr P.c₂_ne_zero)) ha2_ne
    exact (mul_eq_zero.mp hode.symm).resolve_left hcoef_ne
  have hψ_β23 := repFun_and_deriv1H2_eq_zero_on_Icc hL0L hβ2_β3 hL0_β2.le hβ3_L.le
    (domPsiH2 U) hψ_ae_β23
  -- (3.9)--(3.12): coupled ODE on `[β₁, β₂]`, then `[L₀, β₁]`, giving `φ = ψ = 0` on `[L₀, β₂]`
  have hβ2_L : P.β₂ ≤ P.L := (hβ2_β4.trans hβ4_L).le
  have hβ1_L : P.β₁ ≤ P.L := hβ1_β2.le.trans hβ2_L
  have h_β12 := coupled_h2_ode_eq_zero_on_Icc_right hL0L hL0_β1.le hβ2_L
    (domPhiH2 U) (domPsiH2 U)
    (p₁ := -((μ : ℂ) ^ 2) / (P.a₂ : ℂ)) (q₁ := ((μ : ℂ) * I * (P.c₂ : ℂ)) / (P.a₂ : ℂ))
    (p₂ := -((μ : ℂ) * I * (P.c₂ : ℂ))) (q₂ := -((μ : ℂ) ^ 2))
    (by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset
        (Ioo_subset_Ioo hL0_β1.le hβ2_L) hφ_ode_all,
        ae_restrict_mem measurableSet_Ioo] with x hode hxI
      rwa [P.c₂Fun_of_mem ⟨hxI.1, hxI.2.trans hβ2_β3⟩] at hode)
    (by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset
        (Ioo_subset_Ioo hL0_β1.le hβ2_L) hψ_ode_all,
        ae_restrict_mem measurableSet_Ioo] with x hode hxI
      rwa [P.c₂Fun_of_mem ⟨hxI.1, hxI.2.trans hβ2_β3⟩] at hode)
    (hφ_β24 P.β₂ ⟨le_rfl, hβ2_β4.le⟩).1 (hφ_β24 P.β₂ ⟨le_rfl, hβ2_β4.le⟩).2
    (hψ_β23 P.β₂ ⟨le_rfl, hβ2_β3.le⟩).1 (hψ_β23 P.β₂ ⟨le_rfl, hβ2_β3.le⟩).2
  have hβ1_zero := h_β12 P.β₁ ⟨le_rfl, hβ1_β2.le⟩
  have h_L0_β1 := coupled_h2_ode_eq_zero_on_Icc_right hL0L le_rfl hβ1_L
    (domPhiH2 U) (domPsiH2 U)
    (p₁ := -((μ : ℂ) ^ 2) / (P.a₂ : ℂ)) (q₁ := 0) (p₂ := 0) (q₂ := -((μ : ℂ) ^ 2))
    (by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset
        (Ioo_subset_Ioo le_rfl hβ1_L) hφ_ode_all,
        ae_restrict_mem measurableSet_Ioo] with x hode hxI
      rw [P.c₂Fun_of_notMem (fun h ↦ lt_irrefl x (hxI.2.trans h.1))] at hode; simpa using hode)
    (by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset
        (Ioo_subset_Ioo le_rfl hβ1_L) hψ_ode_all,
        ae_restrict_mem measurableSet_Ioo] with x hode hxI
      rw [P.c₂Fun_of_notMem (fun h ↦ lt_irrefl x (hxI.2.trans h.1))] at hode; simpa using hode)
    hβ1_zero.1 hβ1_zero.2.1 hβ1_zero.2.2.1 hβ1_zero.2.2.2
  -- (3.13): `φ = 0` on `[β₄, L]` and (3.14): `ψ = 0` on `[β₃, L]`
  have hφ_β4L := scalar_h2_ode_eq_zero_on_Icc_left hL0L (hL0_β2.trans hβ2_β4).le le_rfl
    (domPhiH2 U) (p := -((μ : ℂ) ^ 2) / (P.a₂ : ℂ))
    (by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset
        (Ioo_subset_Ioo (hL0_β2.trans hβ2_β4).le le_rfl) hφ_ode_all,
        ae_restrict_mem measurableSet_Ioo] with x hode hxI
      rw [P.c₂Fun_of_notMem (fun h ↦ lt_irrefl _ ((h.2.trans hβ3_β4).trans hxI.1))] at hode
      simpa using hode)
    (hφ_β24 P.β₄ ⟨hβ2_β4.le, le_rfl⟩).1 (hφ_β24 P.β₄ ⟨hβ2_β4.le, le_rfl⟩).2
  have hψ_β3L := scalar_h2_ode_eq_zero_on_Icc_left hL0L (hL0_β2.trans hβ2_β3).le le_rfl
    (domPsiH2 U) (p := -((μ : ℂ) ^ 2))
    (by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset
        (Ioo_subset_Ioo (hL0_β2.trans hβ2_β3).le le_rfl) hψ_ode_all,
        ae_restrict_mem measurableSet_Ioo] with x hode hxI
      rw [P.c₂Fun_of_notMem (fun h ↦ lt_irrefl x (h.2.trans hxI.1))] at hode; simpa using hode)
    (hψ_β23 P.β₃ ⟨hβ2_β3.le, le_rfl⟩).1 (hψ_β23 P.β₃ ⟨hβ2_β3.le, le_rfl⟩).2
  -- (3.15): conclude `φ = 0` and `ψ = 0` across all of `[L₀, L]`
  refine ⟨Subtype.ext (h1_eq_zero_of_repFun_eq_zero hL0L U.1.φ.1 fun x hx ↦ ?_),
    Subtype.ext (h1_eq_zero_of_repFun_eq_zero hL0L U.1.ψ.1 fun x hx ↦ ?_)⟩
  · by_cases hx1 : x ≤ P.β₁
    · exact (h_L0_β1 x ⟨hx.1, hx1⟩).1
    · by_cases hx2 : x ≤ P.β₂
      · exact (h_β12 x ⟨le_of_not_ge hx1, hx2⟩).1
      · by_cases hx4 : x ≤ P.β₄
        · exact (hφ_β24 x ⟨le_of_not_ge hx2, hx4⟩).1
        · exact (hφ_β4L x ⟨le_of_not_ge hx4, hx.2⟩).1
  · by_cases hx1 : x ≤ P.β₁
    · exact (h_L0_β1 x ⟨hx.1, hx1⟩).2.2.1
    · by_cases hx2 : x ≤ P.β₂
      · exact (h_β12 x ⟨le_of_not_ge hx1, hx2⟩).2.2.1
      · by_cases hx3 : x ≤ P.β₃
        · exact (hψ_β23 x ⟨le_of_not_ge hx2, hx3⟩).1
        · exact (hψ_β3L x ⟨le_of_not_ge hx3, hx.2⟩).1

/-- **Section 3, Step 2** (equations (3.15)--(3.22)): for `μ ≠ 0`, any eigenvector satisfying
`\mathcal{A} U = i μ U` has `u = 0` and `y = 0` on `(0, L₀)`. -/
theorem u_y_eq_zero_of_imag_eig (P : TransmissionCoefficients) {μ : ℝ} (hμ : μ ≠ 0)
    (U : (systemOperator P).domain)
    (h : systemOperator P U = ((μ : ℂ) * I) • (U : EnergySpace P)) :
    U.1.u = 0 ∧ U.1.y = 0 := by
  have hL0 := P.L₀_pos; have hα1 := P.α₁_pos
  have hα1_α3 := P.α₁_lt_α₂.trans P.α₂_lt_α₃
  have hα3_L0 := P.α₃_lt_α₄.trans P.α₄_lt_L₀
  have ha1_ne : (P.a₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr P.a₁_pos.ne'
  obtain ⟨hφ0, hψ0⟩ := phi_psi_eq_zero_of_imag_eig P hμ U h
  obtain ⟨hu_eq, hy_eq, -, -⟩ := imag_eig_second_order P μ U h
  -- Transmission of zero Cauchy data across `x = L₀` ((3.15b))
  have hu_L0 : repFun hL0 U.1.u.1 P.L₀ = 0 := by
    rw [← evalRightL_apply, U.1.u_trans, hφ0, Submodule.coe_zero, map_zero]
  have hy_L0 : repFun hL0 U.1.y.1 P.L₀ = 0 := by
    rw [← evalRightL_apply, U.1.y_trans, hψ0, Submodule.coe_zero, map_zero]
  have hdφ0 : deriv1H2 (domPhiH2 U) = 0 :=
    deriv1H2_eq_of_valueIntervalL_eq (domPhiH2 U)
      (by rw [hφ0, Submodule.coe_zero, map_zero, map_zero])
  have hdψ0 : deriv1H2 (domPsiH2 U) = 0 :=
    deriv1H2_eq_of_valueIntervalL_eq (domPsiH2 U)
      (by rw [hψ0, Submodule.coe_zero, map_zero, map_zero])
  have hdu_L0 : repFun hL0 (deriv1H2 (domUH2 U)) P.L₀ = 0 := by
    rw [← evalRightL_apply]
    have hf := dom_u_flux U; rw [hdφ0, map_zero, mul_zero] at hf
    exact (mul_eq_zero.mp hf).resolve_left ha1_ne
  have hdy_L0 : repFun hL0 (deriv1H2 (domYH2 U)) P.L₀ = 0 := by
    rw [← evalRightL_apply]; have hf := dom_y_flux U; rwa [hdψ0, map_zero] at hf
  -- Pointwise a.e. equations for `u_{xx}` and `y_{xx}` on `(0, L₀)`
  have hu_ode_all : ∀ᵐ x ∂volume.restrict (Ioo 0 P.L₀),
      deriv2H2 (domUH2 U) x =
        (-((μ : ℂ) ^ 2) / (P.a₁ : ℂ)) * valueIntervalL 0 P.L₀ U.1.u.1 x +
          ((P.c₁Fun x : ℂ) / (P.a₁ : ℂ)) * valueIntervalL 0 P.L₀ U.1.y.1 x := by
    filter_upwards [Lp.ext_iff.mp hu_eq,
      Lp.coeFn_sub (((μ : ℂ) ^ 2) • valueIntervalL 0 P.L₀ U.1.u.1 +
        (P.a₁ : ℂ) • deriv2H2 (domUH2 U)) (c₁MulL P (valueIntervalL 0 P.L₀ U.1.y.1)),
      Lp.coeFn_add (((μ : ℂ) ^ 2) • valueIntervalL 0 P.L₀ U.1.u.1)
        ((P.a₁ : ℂ) • deriv2H2 (domUH2 U)),
      Lp.coeFn_smul ((μ : ℂ) ^ 2) (valueIntervalL 0 P.L₀ U.1.u.1),
      Lp.coeFn_smul (P.a₁ : ℂ) (deriv2H2 (domUH2 U)),
      c₁MulL_ae P (valueIntervalL 0 P.L₀ U.1.y.1),
      Lp.coeFn_zero ℂ 2 (volume.restrict (Ioo 0 P.L₀))]
      with x h0 hsub hadd hs1 hs2 hc1 hz0
    rw [hsub, Pi.sub_apply, hadd, Pi.add_apply, hs1, hs2, hz0] at h0
    simp only [Pi.smul_apply, Pi.zero_apply, smul_eq_mul, hc1] at h0
    field_simp [ha1_ne]; linear_combination h0
  have hy_ode_all : ∀ᵐ x ∂volume.restrict (Ioo 0 P.L₀),
      deriv2H2 (domYH2 U) x =
        (P.c₁Fun x : ℂ) * valueIntervalL 0 P.L₀ U.1.u.1 x +
          (-((μ : ℂ) ^ 2)) * valueIntervalL 0 P.L₀ U.1.y.1 x := by
    filter_upwards [Lp.ext_iff.mp hy_eq,
      Lp.coeFn_sub (((μ : ℂ) ^ 2) • valueIntervalL 0 P.L₀ U.1.y.1 + deriv2H2 (domYH2 U))
        (c₁MulL P (valueIntervalL 0 P.L₀ U.1.u.1)),
      Lp.coeFn_add (((μ : ℂ) ^ 2) • valueIntervalL 0 P.L₀ U.1.y.1) (deriv2H2 (domYH2 U)),
      Lp.coeFn_smul ((μ : ℂ) ^ 2) (valueIntervalL 0 P.L₀ U.1.y.1),
      c₁MulL_ae P (valueIntervalL 0 P.L₀ U.1.u.1),
      Lp.coeFn_zero ℂ 2 (volume.restrict (Ioo 0 P.L₀))]
      with x h0 hsub hadd hs1 hc1 hz0
    rw [hsub, Pi.sub_apply, hadd, Pi.add_apply, hs1, hz0] at h0
    simp only [Pi.smul_apply, Pi.zero_apply, smul_eq_mul, hc1] at h0
    linear_combination h0
  -- (3.16)--(3.22): propagate `u = y = 0` across `[α₃, L₀]`, `[α₁, α₃]`, and `[0, α₁]`
  have h0_α3 : 0 ≤ P.α₃ := (hα1.trans hα1_α3).le
  have hα1_L0 : P.α₁ ≤ P.L₀ := (hα1_α3.trans hα3_L0).le
  have h_α3_L0 := coupled_h2_ode_eq_zero_on_Icc_right hL0 h0_α3 le_rfl (domUH2 U) (domYH2 U)
    (p₁ := -((μ : ℂ) ^ 2) / (P.a₁ : ℂ)) (q₁ := 0) (p₂ := 0) (q₂ := -((μ : ℂ) ^ 2))
    (by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset
        (Ioo_subset_Ioo h0_α3 le_rfl) hu_ode_all,
        ae_restrict_mem measurableSet_Ioo] with x hode hxI
      rw [P.c₁Fun_of_notMem (fun h ↦ lt_irrefl x (h.2.trans hxI.1))] at hode; simpa using hode)
    (by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset
        (Ioo_subset_Ioo h0_α3 le_rfl) hy_ode_all,
        ae_restrict_mem measurableSet_Ioo] with x hode hxI
      rw [P.c₁Fun_of_notMem (fun h ↦ lt_irrefl x (h.2.trans hxI.1))] at hode; simpa using hode)
    hu_L0 hdu_L0 hy_L0 hdy_L0
  have hα3_zero := h_α3_L0 P.α₃ ⟨le_rfl, hα3_L0.le⟩
  have h_α1_α3 := coupled_h2_ode_eq_zero_on_Icc_right hL0 hα1.le hα3_L0.le (domUH2 U) (domYH2 U)
    (p₁ := -((μ : ℂ) ^ 2) / (P.a₁ : ℂ)) (q₁ := (P.c₁ : ℂ) / (P.a₁ : ℂ))
    (p₂ := (P.c₁ : ℂ)) (q₂ := -((μ : ℂ) ^ 2))
    (by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset
        (Ioo_subset_Ioo hα1.le hα3_L0.le) hu_ode_all,
        ae_restrict_mem measurableSet_Ioo] with x hode hxI
      rwa [P.c₁Fun_of_mem hxI] at hode)
    (by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset
        (Ioo_subset_Ioo hα1.le hα3_L0.le) hy_ode_all,
        ae_restrict_mem measurableSet_Ioo] with x hode hxI
      rwa [P.c₁Fun_of_mem hxI] at hode)
    hα3_zero.1 hα3_zero.2.1 hα3_zero.2.2.1 hα3_zero.2.2.2
  have hα1_zero := h_α1_α3 P.α₁ ⟨le_rfl, hα1_α3.le⟩
  have h_0_α1 := coupled_h2_ode_eq_zero_on_Icc_right hL0 le_rfl hα1_L0 (domUH2 U) (domYH2 U)
    (p₁ := -((μ : ℂ) ^ 2) / (P.a₁ : ℂ)) (q₁ := 0) (p₂ := 0) (q₂ := -((μ : ℂ) ^ 2))
    (by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset
        (Ioo_subset_Ioo le_rfl hα1_L0) hu_ode_all,
        ae_restrict_mem measurableSet_Ioo] with x hode hxI
      rw [P.c₁Fun_of_notMem (fun h ↦ lt_irrefl x (hxI.2.trans h.1))] at hode; simpa using hode)
    (by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset
        (Ioo_subset_Ioo le_rfl hα1_L0) hy_ode_all,
        ae_restrict_mem measurableSet_Ioo] with x hode hxI
      rw [P.c₁Fun_of_notMem (fun h ↦ lt_irrefl x (hxI.2.trans h.1))] at hode; simpa using hode)
    hα1_zero.1 hα1_zero.2.1 hα1_zero.2.2.1 hα1_zero.2.2.2
  refine ⟨Subtype.ext (h1_eq_zero_of_repFun_eq_zero hL0 U.1.u.1 fun x hx ↦ ?_),
    Subtype.ext (h1_eq_zero_of_repFun_eq_zero hL0 U.1.y.1 fun x hx ↦ ?_)⟩
  · by_cases hx1 : x ≤ P.α₁
    · exact (h_0_α1 x ⟨hx.1, hx1⟩).1
    · by_cases hx3 : x ≤ P.α₃
      · exact (h_α1_α3 x ⟨le_of_not_ge hx1, hx3⟩).1
      · exact (h_α3_L0 x ⟨le_of_not_ge hx3, hx.2⟩).1
  · by_cases hx1 : x ≤ P.α₁
    · exact (h_0_α1 x ⟨hx.1, hx1⟩).2.2.1
    · by_cases hx3 : x ≤ P.α₃
      · exact (h_α1_α3 x ⟨le_of_not_ge hx1, hx3⟩).2.2.1
      · exact (h_α3_L0 x ⟨le_of_not_ge hx3, hx.2⟩).2.2.1

/-- **Section 3 Imaginary-Axis Eigenvalue Triviality**: `\mathcal{A}` has no nonzero eigenvectors
on the imaginary axis `i ℝ` (`\mathcal{A} U = i μ U ⟹ U = 0` for every `μ ∈ ℝ`, covering both
`μ = 0` and `μ ≠ 0`). -/
theorem eq_zero_of_systemOperator_eq_imag_smul (P : TransmissionCoefficients) (μ : ℝ)
    (U : (systemOperator P).domain)
    (h : systemOperator P U = ((μ : ℂ) * I) • (U : EnergySpace P)) :
    (U : EnergySpace P) = 0 := by
  rcases eq_or_ne μ 0 with rfl | hμ
  · exact congrArg Subtype.val (eq_zero_of_systemOperator_eq_zero P U (by simpa using h))
  · obtain ⟨hφ0, hψ0⟩ := phi_psi_eq_zero_of_imag_eig P hμ U h
    obtain ⟨hu0, hy0⟩ := u_y_eq_zero_of_imag_eig P hμ U h
    obtain ⟨hv_vel, hz_vel, hη_vel, hξ_vel⟩ := imag_eig_velocities P μ U h
    rw [hu0, Submodule.coe_zero, map_zero, smul_zero] at hv_vel
    rw [hy0, Submodule.coe_zero, map_zero, smul_zero] at hz_vel
    rw [hφ0, Submodule.coe_zero, map_zero, smul_zero] at hη_vel
    rw [hψ0, Submodule.coe_zero, map_zero, smul_zero] at hξ_vel
    exact EnergySpace.ext hu0 hv_vel hy0 hz_vel hφ0 hη_vel hψ0 hξ_vel

end Papers.arxiv_2310_08290
end
