module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kamila Dębowska, Irina L. Nizhnik,
   "Spectral analysis of self-adjoint first order differential operators with nonlocal
   potentials", arXiv:2312.15775, https://arxiv.org/abs/2312.15775, DOI:
   https://doi.org/10.1007/s11253-025-02542-9. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_15775.IntervalAlphaKernel

/-!
# Self-Adjointness, Resolvent, and Discrete Spectrum of $A_\alpha$ on $(0, 1)$

Formalization of Theorem `2th1` (`paper_DN_en_05.tex` lines 961–993) for the unperturbed
quasi-periodic momentum operator $A_\alpha = A(0, 0, \alpha)$ on $L^2((0, 1); \mathbb{C})$:
two-sided resolvent identities for `unitAlphaResolventCLM`, self-adjointness, exact spectrum
$\sigma(A_\alpha) = \sigma_p(A_\alpha) = \{-\alpha + 2\pi n \mid n \in \mathbb{Z}\}$, empty
non-discrete (essential) spectrum, and compactness of $(A_\alpha - zI)^{-1}$.

## Main declarations

* `Papers.«arxiv-2312.15775».unitAlphaResolvent_trace_deriv`: $H^1(0, 1)$ representative,
  endpoint traces, and weak derivative of `unitAlphaResolventCLM z α h`.
* `Papers.«arxiv-2312.15775».unitAlphaResolventCLM_mem_domain`,
  `Papers.«arxiv-2312.15775».unitAlphaOp_sub_smul_unitAlphaResolventCLM`,
  `Papers.«arxiv-2312.15775».unitAlphaResolventCLM_unitAlphaOp_sub_smul`,
  `Papers.«arxiv-2312.15775».isResolventAt_neg_unitAlphaResolventCLM`.
* `Papers.«arxiv-2312.15775».isSelfAdjoint_unitAlphaOp`,
  `Papers.«arxiv-2312.15775».mem_resolventSet_unitAlphaOp_iff`,
  `Papers.«arxiv-2312.15775».subInv_unitAlphaOp_eq`,
  `Papers.«arxiv-2312.15775».spectrum_unitAlphaOp_eq`,
  `Papers.«arxiv-2312.15775».pointSpectrum_unitAlphaOp_eq`,
  `Papers.«arxiv-2312.15775».nonDiscreteSpectrum_unitAlphaOp_eq_empty`,
  `Papers.«arxiv-2312.15775».isCompactOperator_subInv_unitAlphaOp`.

## Source correspondence

* Formalizes `paper_DN_en_05.tex` (`arXiv:2312.15775v1`, Section 5,
  Theorem `2th1`, equations `(21.4)`–`(21.10)`).
-/

public section

namespace Papers.arxiv_2312_15775

noncomputable section

open Complex Filter MeasureTheory Set intervalIntegral
open scoped ENNReal InnerProductSpace Interval Topology LinearPMap

private lemma hasDerivAt_cexp_const_mul (c : ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Complex.exp (c * s)) (c * Complex.exp (c * t)) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ c * (s : ℂ)) c t := by
    simpa only [Complex.ofReal_one, mul_one] using (hasDerivAt_id' t).ofReal_comp.const_mul c
  simpa only [mul_comm _ c] using hlin.cexp

/-! ### Resolvent identities, self-adjointness, and discrete spectrum of `unitAlphaOp` -/

section AlphaSpectral

private lemma integrable_unitInd (h : L2Unit) :
    Integrable ((Ioo (0 : ℝ) 1).indicator (⇑h : ℝ → ℂ)) volume := by
  have hfin : IsFiniteMeasure unitMeasure := ⟨by simp⟩
  exact (integrable_indicator_iff measurableSet_Ioo).2 ((Lp.memLp h).integrable one_le_two)

private lemma integrable_exp_mul_unitInd (z : ℂ) (h : L2Unit) :
    Integrable (fun y : ℝ ↦ Complex.exp (I * z * y) *
      (Ioo (0 : ℝ) 1).indicator (⇑h : ℝ → ℂ) y) volume := by
  have hu_int := integrable_unitInd h
  have hm : AEStronglyMeasurable
      (fun y : ℝ ↦ Complex.exp (I * z * y) * (Ioo (0 : ℝ) 1).indicator (⇑h : ℝ → ℂ) y)
      volume :=
    (by fun_prop : Continuous fun y : ℝ ↦ Complex.exp (I * z * y)).aestronglyMeasurable.mul
      hu_int.aestronglyMeasurable
  refine (hu_int.norm.const_mul (Real.exp |z.im|)).mono' hm (Eventually.of_forall fun y ↦ ?_)
  by_cases hy : y ∈ Ioo (0 : ℝ) 1
  · have hre : (I * z * (y : ℂ)).re = -z.im * y := by simp [Complex.mul_re]
    rw [indicator_of_mem hy, norm_mul, Complex.norm_exp, hre]
    have hle : -z.im * y ≤ |z.im| := (le_abs_self _).trans <| by
      rw [abs_mul, abs_neg]
      exact mul_le_of_le_one_right (abs_nonneg _)
        (abs_le.2 ⟨by linarith [hy.1], by linarith [hy.2]⟩)
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 hle) (norm_nonneg _)
  · rw [indicator_of_notMem hy, mul_zero, norm_zero]
    positivity

private lemma fubini_exp_primitive_eq (z : ℂ) (h : L2Unit) {t : ℝ} (ht0 : 0 ≤ t) :
    ∫ s in (0 : ℝ)..t,
        z * Complex.exp (-I * z * s) *
          ∫ y in (0 : ℝ)..s, Complex.exp (I * z * y) *
            (Ioo (0 : ℝ) 1).indicator (⇑h : ℝ → ℂ) y =
      I * Complex.exp (-I * z * t) *
          (∫ y in (0 : ℝ)..t, Complex.exp (I * z * y) *
            (Ioo (0 : ℝ) 1).indicator (⇑h : ℝ → ℂ) y) -
        I * ∫ y in (0 : ℝ)..t, (Ioo (0 : ℝ) 1).indicator (⇑h : ℝ → ℂ) y := by
  let u : ℝ → ℂ := (Ioo (0 : ℝ) 1).indicator (⇑h : ℝ → ℂ)
  let g : ℝ → ℂ := fun y ↦ Complex.exp (I * z * y) * u y
  let B : ℝ → ℂ := fun s ↦ z * Complex.exp (-I * z * s)
  let K : ℝ × ℝ → ℂ := fun p ↦ if p.2 ≤ p.1 then B p.1 * g p.2 else 0
  let μt : Measure ℝ := volume.restrict (Ioc 0 t)
  have hfin_t : IsFiniteMeasure μt := ⟨by simp⟩
  have hg_int : Integrable g volume := integrable_exp_mul_unitInd z h
  have hB_int : Integrable B μt :=
    ((by fun_prop : Continuous B).continuousOn.integrableOn_compact isCompact_Icc).mono_set
      Ioc_subset_Icc_self
  have hK_int : Integrable K (μt.prod μt) :=
    ((hB_int.mul_prod hg_int.integrableOn).indicator
      (isClosed_le continuous_snd continuous_fst).measurableSet).congr
      (Eventually.of_forall fun p ↦ by by_cases hp : p.2 ≤ p.1 <;> simp [K, hp])
  have hLHS : (∫ s, ∫ y, K (s, y) ∂μt ∂μt) =
      ∫ s in (0 : ℝ)..t, z * Complex.exp (-I * z * s) * ∫ y in (0 : ℝ)..s, g y := by
    rw [intervalIntegral.integral_of_le ht0]
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
    rw [show (fun y ↦ K (s, y)) = (Iic s).indicator (fun y ↦ B s * g y) from
        funext fun y ↦ by by_cases hy : y ≤ s <;> simp [K, hy],
      setIntegral_indicator measurableSet_Iic, Ioc_inter_Iic, min_eq_right hs.2,
      ← intervalIntegral.integral_of_le hs.1.le, intervalIntegral.integral_const_mul]
  have hRHS : (∫ y, ∫ s, K (s, y) ∂μt ∂μt) =
      I * Complex.exp (-I * z * t) * (∫ y in (0 : ℝ)..t, g y) -
        I * ∫ y in (0 : ℝ)..t, u y := by
    have h_inner : ∀ y ∈ Ioc 0 t,
        (∫ s, K (s, y) ∂μt) = I * Complex.exp (-I * z * t) * g y - I * u y := fun y hy ↦ by
      have hftc : ∫ s in y..t, B s =
          I * Complex.exp (-I * z * t) - I * Complex.exp (-I * z * y) :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦
          ((hasDerivAt_cexp_const_mul (-I * z) s).const_mul I).congr_deriv (by
            linear_combination -z * Complex.exp (-I * z * s) * Complex.I_mul_I))
          ((by fun_prop : Continuous B).intervalIntegrable y t)
      have heq_set : Ioc 0 t ∩ Ici y = Icc y t := by
        ext s; simp only [mem_inter_iff, mem_Ioc, mem_Ici]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h2, h1.2⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨hy.1.trans_le h1, h2⟩, h1⟩⟩
      rw [show (fun s ↦ K (s, y)) = (Ici y).indicator (fun s ↦ B s * g y) from
          funext fun s ↦ by by_cases hs : y ≤ s <;> simp [K, hs],
        setIntegral_indicator measurableSet_Ici, heq_set, integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le hy.2, intervalIntegral.integral_mul_const, hftc]
      dsimp only [g]
      have hexp1 : Complex.exp (-I * z * y) * Complex.exp (I * z * y) = 1 := by
        rw [← Complex.exp_add]; ring_nf; simp
      rw [show (I * Complex.exp (-I * z * t) - I * Complex.exp (-I * z * y)) *
            (Complex.exp (I * z * y) * u y) =
          I * Complex.exp (-I * z * t) * g y -
            I * (Complex.exp (-I * z * y) * Complex.exp (I * z * y)) * u y by dsimp [g]; ring,
        hexp1, mul_one]
    rw [setIntegral_congr_fun measurableSet_Ioc h_inner,
      integral_sub (hg_int.integrableOn.const_mul _)
        ((integrable_unitInd h).integrableOn.const_mul _),
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
      ← intervalIntegral.integral_of_le ht0, ← intervalIntegral.integral_of_le ht0]
  exact hLHS.symm.trans ((MeasureTheory.integral_integral_swap hK_int).trans hRHS)

/-- `H¹(0, 1)` membership, endpoint traces, and weak derivative of `unitAlphaResolventCLM z α h`. -/
theorem unitAlphaResolvent_trace_deriv (z : ℂ) (α : ℝ) (h : L2Unit) :
    ∃ ψ : h1UnitSubmodule,
      (ψ : L2Unit) = unitAlphaResolventCLM z α h ∧
      unitTrace0 ψ = unitAlphaBeta z α *
        (∫ y in (0 : ℝ)..1, Complex.exp (I * z * y) * (h : ℝ → ℂ) y) ∧
      unitTrace1 ψ = Complex.exp (-I * z) *
        (unitAlphaBeta z α * (∫ y in (0 : ℝ)..1, Complex.exp (I * z * y) * (h : ℝ → ℂ) y) -
          I * (∫ y in (0 : ℝ)..1, Complex.exp (I * z * y) * (h : ℝ → ℂ) y)) ∧
      unitWeakDeriv ψ = -I • (z • (ψ : L2Unit) + h) := by
  let u : ℝ → ℂ := (Ioo (0 : ℝ) 1).indicator (⇑h : ℝ → ℂ)
  let g : ℝ → ℂ := fun y ↦ Complex.exp (I * z * y) * u y
  have hg_int : Integrable g volume := integrable_exp_mul_unitInd z h
  have hu_ae : u =ᵐ[unitMeasure] (⇑h : ℝ → ℂ) := by
    rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
    exact Eventually.of_forall fun y hy ↦ indicator_of_mem hy _
  have hg_Ioc : (∫ y in (0 : ℝ)..1, g y) =
      ∫ y in (0 : ℝ)..1, Complex.exp (I * z * y) * (h : ℝ → ℂ) y := by
    dsimp only [g]
    rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    exact MeasureTheory.integral_congr_ae (hu_ae.mono fun y hy ↦ by dsimp only; rw [hy])
  let C : ℂ := unitAlphaBeta z α * ∫ y in (0 : ℝ)..1, g y
  let F : ℝ → ℂ := fun x ↦ ∫ y in (0 : ℝ)..x, g y
  let ψFun : ℝ → ℂ := fun x ↦ Complex.exp (-I * z * x) * (C - I * F x)
  let ψFun' : ℝ → ℂ := fun x ↦ -I * (z * ψFun x + u x)
  have hF_cont : Continuous F :=
    intervalIntegral.continuous_primitive (fun _ _ ↦ hg_int.intervalIntegrable) 0
  have hψ_cont : Continuous ψFun :=
    (by fun_prop : Continuous fun x : ℝ ↦ Complex.exp (-I * z * x)).mul
      (continuous_const.sub (continuous_const.mul hF_cont))
  have hψ'_mem : MemLp ψFun' 2 unitMeasure :=
    (((unitMemLp_of_continuousOn hψ_cont.continuousOn).const_mul z).add
      ((Lp.memLp h).ae_eq hu_ae.symm)).const_mul (-I)
  have hftc : ∀ t ∈ Ioo (0 : ℝ) 1, ∫ s in (0 : ℝ)..t, ψFun' s = ψFun t - ψFun 0 := by
    intro t ht
    have hint1 : IntervalIntegrable (fun s : ℝ ↦ -I * z * C * Complex.exp (-I * z * s))
        volume 0 t := (by fun_prop : Continuous _).intervalIntegrable 0 t
    have h1 : ∫ s in (0 : ℝ)..t, (-I * z * C * Complex.exp (-I * z * s)) =
        C * Complex.exp (-I * z * t) - C := by
      simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦
        ((hasDerivAt_cexp_const_mul (-I * z) s).const_mul C).congr_deriv (by ring)) hint1
    have hintA : IntervalIntegrable
        (fun s : ℝ ↦ -(z * Complex.exp (-I * z * s) * F s)) volume 0 t :=
      (by fun_prop : Continuous _).intervalIntegrable 0 t
    have hintB : IntervalIntegrable (fun s : ℝ ↦ I * u s) volume 0 t :=
      ((integrable_unitInd h).const_mul I).intervalIntegrable
    have h2 : ∫ s in (0 : ℝ)..t, (-z * Complex.exp (-I * z * s) * F s - I * u s) =
        -I * Complex.exp (-I * z * t) * F t := by
      rw [show (fun s : ℝ ↦ -z * Complex.exp (-I * z * s) * F s - I * u s) =
          fun s : ℝ ↦ -(z * Complex.exp (-I * z * s) * F s) - I * u s from funext fun _ ↦ by ring,
        intervalIntegral.integral_sub hintA hintB, intervalIntegral.integral_neg,
        intervalIntegral.integral_const_mul, fubini_exp_primitive_eq z h ht.1.le]
      ring
    have hsplit : ∀ s : ℝ, ψFun' s = (-I * z * C * Complex.exp (-I * z * s)) +
        (-(z * Complex.exp (-I * z * s) * F s) - I * u s) := fun s ↦ by
      dsimp only [ψFun', ψFun]
      ring_nf; rw [Complex.I_sq]; ring
    rw [intervalIntegral.integral_congr (fun s _ ↦ hsplit s),
      intervalIntegral.integral_add hint1 (hintA.sub hintB), h1,
      show (fun s : ℝ ↦ -(z * Complex.exp (-I * z * s) * F s) - I * u s) =
        fun s : ℝ ↦ -z * Complex.exp (-I * z * s) * F s - I * u s from
        funext fun _ ↦ by ring, h2]
    dsimp only [ψFun, F]
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul,
      intervalIntegral.integral_same, sub_zero]
    ring
  have hh1_int : TauCeti.IsInH1Interval 0 1 ψFun :=
    TauCeti.isInH1Interval_of_integral_eq_sub hψ_cont.continuousOn hψ'_mem hftc
  have hψ_eq_res : (TauCeti.isInL2Interval_iff.1 hh1_int.isInL2Interval).toLp ψFun =
      unitAlphaResolventCLM z α h := by
    refine Lp.ext ((TauCeti.isInL2Interval_iff.1 hh1_int.isInL2Interval).coeFn_toLp.trans
      (EventuallyEq.trans ?_ (coeFn_unitAlphaResolventCLM z α h).symm))
    rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
    refine Eventually.of_forall fun x hx ↦ ?_
    have h_split : (fun y : ℝ ↦ unitAlphaGreen z α x y * u y) =
        fun y : ℝ ↦ (-I * Complex.exp (-I * z * x)) * (if y < x then g y else 0) +
          (unitAlphaBeta z α * Complex.exp (-I * z * x)) * g y := by
      ext y
      have hexp : Complex.exp (-I * z * ((x : ℂ) - (y : ℂ))) =
          Complex.exp (-I * z * x) * Complex.exp (I * z * y) := by
        rw [← Complex.exp_add]; congr 1; ring
      rw [unitAlphaGreen_def, hexp]
      by_cases hy : y < x <;> simp [hy, g] <;> ring
    have hae_x : (fun y ↦ unitAlphaGreen z α x y * (h : ℝ → ℂ) y) =ᵐ[volume.restrict (Ioc 0 1)]
        fun y ↦ unitAlphaGreen z α x y * u y := by
      rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
      exact hu_ae.mono fun y hy ↦ by dsimp only; rw [hy]
    have hae_ite : (fun y ↦ if y < x then g y else 0) =ᵐ[volume.restrict (Ioc 0 1)]
        (Ioc 0 x).indicator g := by
      rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioc]
      filter_upwards [volume.ae_ne x] with y hyx hyIoc
      by_cases hlt : y < x
      · simp [hlt, hyIoc.1, hlt.le]
      · simp [hlt, not_le.2 (lt_of_le_of_ne (not_lt.1 hlt) hyx.symm)]
    have hint_ite : IntegrableOn (fun y ↦ if y < x then g y else 0) (Ioc 0 1) volume :=
      (hg_int.integrableOn.indicator (measurableSet_Iio (a := x))).congr_fun
        (fun y _ ↦ by by_cases hy : y < x <;> simp [hy]) measurableSet_Ioc
    rw [intervalIntegral.integral_of_le zero_le_one, MeasureTheory.integral_congr_ae hae_x,
      h_split, integral_add (hint_ite.const_mul _) (hg_int.integrableOn.const_mul _),
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
      MeasureTheory.integral_congr_ae hae_ite, setIntegral_indicator measurableSet_Ioc,
      inter_eq_right.2 (Ioc_subset_Ioc_right hx.2.le), ← intervalIntegral.integral_of_le hx.1.le,
      ← intervalIntegral.integral_of_le zero_le_one]
    dsimp only [ψFun, C, F]; ring
  have h_deriv : unitWeakDeriv ⟨_, isInH1Unit_of_isInH1Interval hh1_int⟩ =
      -I • (z • unitAlphaResolventCLM z α h + h) := by
    rw [unitWeakDeriv_of_isInH1Interval hh1_int]
    refine Lp.ext ?_
    have hw2 : TauCeti.HasWeakLineDerivOn volume unitOpens ψFun ψFun' 1 := by
      have hweak := (TauCeti.hasWeakLineDerivOn_const (μ := volume) (Ω := unitOpens) (v := 1)
        (ψFun 0)).add (TauCeti.hasWeakLineDerivOn_intervalIntegral_left
          (TauCeti.isInL2Interval_iff.2 hψ'_mem).integrableOn)
      refine (hweak.congr_ae ?_).congr_ae_deriv (EventuallyEq.of_eq (zero_add ψFun'))
      rw [EventuallyEq, coe_unitOpens, ae_restrict_iff' measurableSet_Ioo]
      exact Eventually.of_forall fun t ht ↦ by simp only [Pi.add_apply, hftc t ht, add_sub_cancel]
    filter_upwards [hh1_int.memLp_deriv.coeFn_toLp, (hh1_int.ae_eq_deriv hw2).symm,
      Lp.coeFn_smul (-I) (z • unitAlphaResolventCLM z α h + h),
      Lp.coeFn_add (z • unitAlphaResolventCLM z α h) h,
      Lp.coeFn_smul z (unitAlphaResolventCLM z α h),
      (TauCeti.isInL2Interval_iff.1 hh1_int.isInL2Interval).coeFn_toLp, hu_ae]
      with t ht1 ht2 ht3 ht4 ht5 ht6 htu
    have hres_t : (unitAlphaResolventCLM z α h : ℝ → ℂ) t = ψFun t := by rw [← hψ_eq_res]; exact ht6
    rw [ht1, ht2, ht3, Pi.smul_apply, smul_eq_mul, ht4, Pi.add_apply, ht5,
      Pi.smul_apply, smul_eq_mul, hres_t]
    dsimp only [ψFun']; rw [htu]
  refine ⟨⟨_, isInH1Unit_of_isInH1Interval hh1_int⟩, hψ_eq_res, ?_, ?_, ?_⟩
  · rw [unitTrace0_of_isInH1Interval hh1_int]
    simp only [ψFun, C, F, hg_Ioc, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul,
      intervalIntegral.integral_same, sub_zero]
  · rw [unitTrace1_of_isInH1Interval hh1_int]
    simp only [ψFun, C, F, hg_Ioc, Complex.ofReal_one, mul_one]
  · rw [show (⟨(TauCeti.isInL2Interval_iff.1 hh1_int.isInL2Interval).toLp ψFun,
        isInH1Unit_of_isInH1Interval hh1_int⟩ : h1UnitSubmodule) =
      ⟨_, isInH1Unit_of_isInH1Interval hh1_int⟩ from rfl]
    simpa only [hψ_eq_res] using h_deriv

/-- `unitAlphaResolventCLM z α h` belongs to `(unitAlphaOp α).domain` whenever `z ≠ λ_n`. -/
theorem unitAlphaResolventCLM_mem_domain {z : ℂ} {α : ℝ}
    (hz : ∀ n : ℤ, z ≠ (unitAlphaEigval α n : ℂ)) (h : L2Unit) :
    unitAlphaResolventCLM z α h ∈ (unitAlphaOp α).domain := by
  obtain ⟨ψ, hψ_eq, ht0, ht1, _⟩ := unitAlphaResolvent_trace_deriv z α h
  rw [mem_unitAlphaOp_domain_iff]
  refine ⟨hψ_eq ▸ ψ.2, ?_⟩
  rw [show (⟨unitAlphaResolventCLM z α h, hψ_eq ▸ ψ.2⟩ : h1UnitSubmodule) = ψ from
    Subtype.ext hψ_eq.symm, ht0, ht1]
  have hmul : unitAlphaBeta z α * (Complex.exp (-I * z) - Complex.exp (I * α)) =
      I * Complex.exp (-I * z) := by
    rw [unitAlphaBeta_def, div_mul_cancel₀ _ (exp_sub_exp_ne_zero_of_forall_ne hz)]
  linear_combination (∫ y in (0 : ℝ)..1, Complex.exp (I * z * y) * (h : ℝ → ℂ) y) * hmul

/-- Right-inverse identity `(A_α - z I) (unitAlphaResolventCLM z α h) = h` whenever `z ≠ λ_n`. -/
theorem unitAlphaOp_sub_smul_unitAlphaResolventCLM {z : ℂ} {α : ℝ}
    (hz : ∀ n : ℤ, z ≠ (unitAlphaEigval α n : ℂ)) (h : L2Unit) :
    unitAlphaOp α ⟨unitAlphaResolventCLM z α h, unitAlphaResolventCLM_mem_domain hz h⟩ -
      z • unitAlphaResolventCLM z α h = h := by
  obtain ⟨ψ, hψ_eq, _, _, hwd⟩ := unitAlphaResolvent_trace_deriv z α h
  have hmem : unitAlphaResolventCLM z α h ∈ h1UnitSubmodule := hψ_eq ▸ ψ.2
  rw [unitAlphaOp_apply _ hmem,
    show (⟨unitAlphaResolventCLM z α h, hmem⟩ : h1UnitSubmodule) = ψ from
      Subtype.ext hψ_eq.symm, hwd, smul_smul, ← hψ_eq]
  have hII : I * (-I) = 1 := by simp
  rw [hII, one_smul, add_sub_cancel_left]

private lemma isInH1Interval_unitRep_sub (w : h1UnitSubmodule) {t : ℝ} (ht1 : t ≤ 1) :
    TauCeti.IsInH1Interval 0 t (unitRep w) :=
  TauCeti.isInH1Interval_of_integral_eq_sub (continuous_unitRep w).continuousOn
    ((isInH1Interval_unitRep w).memLp_deriv.mono_measure
      (Measure.restrict_mono (Ioo_subset_Ioo_right ht1) le_rfl)) fun _ hs ↦
    (isInH1Interval_unitRep w).integral_deriv_eq_sub ⟨le_rfl, zero_le_one⟩
      ⟨hs.1.le, hs.2.le.trans ht1⟩

/-- Solution of the homogeneous ODE `i w' = z w` in `H¹(0, 1)`: `w(t) = w(0) e^{-izt}`. -/
theorem unitRep_eq_mul_exp_of_weakDeriv_eq {w : h1UnitSubmodule} {z : ℂ}
    (hw : I • unitWeakDeriv w = z • (w : L2Unit)) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    unitRep w t = unitTrace0 w * Complex.exp (-I * z * t) := by
  have hw' : unitWeakDeriv w = (-I * z) • (w : L2Unit) := by
    rw [← one_smul ℂ (unitWeakDeriv w), show (1 : ℂ) = -I * I by simp, ← smul_smul, hw, smul_smul]
  have hw_ae : deriv (unitRep w) =ᵐ[unitMeasure] fun s ↦ (-I * z) * unitRep w s := by
    filter_upwards [deriv_unitRep_ae_eq w, unitRep_ae_eq w,
      Lp.coeFn_smul (-I * z) (w : L2Unit)] with s h1 h2 h3
    rw [h1, hw', h3, Pi.smul_apply, smul_eq_mul, h2]
  let e : ℝ → ℂ := fun s ↦ Complex.exp (I * z * s)
  let es : ℝ → ℂ := fun s ↦ star (e s)
  have he_cont : ContDiff ℝ 1 es :=
    Complex.conjCLE.contDiff.comp (Complex.ofRealCLM.contDiff.const_smul (I * z)).cexp
  have hibp := TauCeti.integral_deriv_mul_star_add_mul_deriv_star ht0
    (isInH1Interval_unitRep_sub w ht1) (TauCeti.isInH1Interval_of_contDiff he_cont)
  have h1_int : ∫ s in (0 : ℝ)..t, deriv (unitRep w) s * star (es s) =
      ∫ s in (0 : ℝ)..t, (-I * z) * unitRep w s * e s := by
    rw [intervalIntegral.integral_of_le ht0, intervalIntegral.integral_of_le ht0]
    refine integral_congr_ae ?_
    have hae_t : deriv (unitRep w) =ᵐ[volume.restrict (Ioc 0 t)]
        fun s ↦ (-I * z) * unitRep w s := by
      rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
      exact ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right ht1) hw_ae
    filter_upwards [hae_t] with s hs; simp only [es, star_star, hs]
  have h2_int : ∫ s in (0 : ℝ)..t, unitRep w s * star (deriv es s) =
      ∫ s in (0 : ℝ)..t, unitRep w s * (I * z * e s) := by
    congr 1; ext s
    rw [← TauCeti.deriv_star_complex,
      show (fun y ↦ star (es y)) = e from funext fun _ ↦ star_star _,
      (hasDerivAt_cexp_const_mul (I * z) s).deriv]
  have hsum_int := intervalIntegral.integral_add
    (f := fun s ↦ (-I * z) * unitRep w s * e s)
    (g := fun s ↦ unitRep w s * (I * z * e s))
    (((continuous_const.mul (continuous_unitRep w)).mul
      (by fun_prop : Continuous e)).intervalIntegrable (μ := volume) 0 t)
    (((continuous_unitRep w).mul
      (continuous_const.mul (by fun_prop : Continuous e))).intervalIntegrable (μ := volume) 0 t)
  have h_sum0 : (∫ s in (0 : ℝ)..t, deriv (unitRep w) s * star (es s)) +
      (∫ s in (0 : ℝ)..t, unitRep w s * star (deriv es s)) = 0 := by
    rw [h1_int, h2_int, ← hsum_int]
    simp only [show ∀ s, (-I * z) * unitRep w s * e s + unitRep w s * (I * z * e s) = 0 from
      fun _ ↦ by ring, intervalIntegral.integral_zero]
  rw [h_sum0, show star (es 0) = 1 by simp [es, e],
    show star (es t) = Complex.exp (I * z * t) by simp [es, e], mul_one, ← unitTrace0_def] at hibp
  have hexp : Complex.exp (I * z * t) * Complex.exp (-I * z * t) = 1 := by
    rw [← Complex.exp_add]; ring_nf; simp
  calc unitRep w t = unitRep w t * (Complex.exp (I * z * t) * Complex.exp (-I * z * t)) := by
        rw [hexp, mul_one]
    _ = (unitRep w t * Complex.exp (I * z * t)) * Complex.exp (-I * z * t) := by ring
    _ = unitTrace0 w * Complex.exp (-I * z * t) := by rw [eq_of_sub_eq_zero hibp.symm]

private lemma eq_zero_of_unitAlphaOp_apply_eq_smul {z : ℂ} {α : ℝ}
    (hz : ∀ n : ℤ, z ≠ (unitAlphaEigval α n : ℂ)) {w : (unitAlphaOp α).domain}
    (hw : unitAlphaOp α w = z • (w : L2Unit)) : w = 0 := by
  obtain ⟨hw1, hbc⟩ := (mem_unitAlphaOp_domain_iff).1 w.2
  let wH : h1UnitSubmodule := ⟨(w : L2Unit), hw1⟩
  have hwd : I • unitWeakDeriv wH = z • (wH : L2Unit) := by
    rw [← unitAlphaOp_apply w hw1]; exact hw
  have hrep1 := unitRep_eq_mul_exp_of_weakDeriv_eq hwd zero_le_one le_rfl
  rw [← unitTrace1_def, Complex.ofReal_one, mul_one] at hrep1
  have h0 : unitTrace0 wH * (Complex.exp (-I * z) - Complex.exp (I * α)) = 0 := by
    linear_combination hbc - hrep1
  have ht0 : unitTrace0 wH = 0 :=
    (mul_eq_zero.1 h0).resolve_right (exp_sub_exp_ne_zero_of_forall_ne hz)
  refine Subtype.ext (Lp.ext ?_)
  filter_upwards [unitRep_ae_eq wH, Lp.coeFn_zero ℂ 2 unitMeasure,
    ae_restrict_mem measurableSet_Ioo] with t ht hz0 hIoo
  rw [← ht, unitRep_eq_mul_exp_of_weakDeriv_eq hwd hIoo.1.le hIoo.2.le, ht0, zero_mul]
  exact hz0.symm

/-- Left-inverse identity `unitAlphaResolventCLM z α ((A_α - z I) ψ) = ψ` whenever `z ≠ λ_n`. -/
theorem unitAlphaResolventCLM_unitAlphaOp_sub_smul {z : ℂ} {α : ℝ}
    (hz : ∀ n : ℤ, z ≠ (unitAlphaEigval α n : ℂ)) (ψ : (unitAlphaOp α).domain) :
    unitAlphaResolventCLM z α (unitAlphaOp α ψ - z • (ψ : L2Unit)) = (ψ : L2Unit) := by
  let φ : (unitAlphaOp α).domain :=
    ⟨unitAlphaResolventCLM z α (unitAlphaOp α ψ - z • (ψ : L2Unit)),
      unitAlphaResolventCLM_mem_domain hz _⟩
  have hφ : unitAlphaOp α φ =
      (unitAlphaOp α ψ - z • (ψ : L2Unit)) + z • (φ : L2Unit) :=
    eq_add_of_sub_eq (unitAlphaOp_sub_smul_unitAlphaResolventCLM hz
      (unitAlphaOp α ψ - z • (ψ : L2Unit)))
  have hdiff : unitAlphaOp α (φ - ψ) = z • ((φ - ψ : (unitAlphaOp α).domain) : L2Unit) := by
    rw [LinearPMap.map_sub, hφ, Submodule.coe_sub, smul_sub]
    abel
  exact sub_eq_zero.1 (congrArg Subtype.val (eq_zero_of_unitAlphaOp_apply_eq_smul hz hdiff))

/-- `-unitAlphaResolventCLM z α` is a two-sided continuous inverse of `z I - A_α` whenever
`z ≠ λ_n`. -/
theorem isResolventAt_neg_unitAlphaResolventCLM {z : ℂ} {α : ℝ}
    (hz : ∀ n : ℤ, z ≠ (unitAlphaEigval α n : ℂ)) :
    LinearPMap.IsResolventAt (unitAlphaOp α) z (-unitAlphaResolventCLM z α) where
  mem_domain y := (unitAlphaOp α).domain.neg_mem (unitAlphaResolventCLM_mem_domain hz y)
  smul_sub_apply y := by
    rw [show (⟨(-unitAlphaResolventCLM z α) y, _⟩ : (unitAlphaOp α).domain) =
        -⟨unitAlphaResolventCLM z α y, unitAlphaResolventCLM_mem_domain hz y⟩ from rfl,
      LinearPMap.map_neg, neg_apply, smul_neg, sub_neg_eq_add, neg_add_eq_sub]
    exact unitAlphaOp_sub_smul_unitAlphaResolventCLM hz y
  apply_smul_sub x := by
    rw [neg_apply, ← neg_sub (unitAlphaOp α x) (z • (x : L2Unit)), map_neg, neg_neg]
    exact unitAlphaResolventCLM_unitAlphaOp_sub_smul hz x

/-- `unitAlphaOp α` (`A_α`) is self-adjoint on `L²((0, 1); ℂ)`. -/
theorem isSelfAdjoint_unitAlphaOp (α : ℝ) : IsSelfAdjoint (unitAlphaOp α) := by
  have hI : ∀ n : ℤ, I ≠ (unitAlphaEigval α n : ℂ) := fun n h ↦ by
    have him := congrArg Complex.im h; simp at him
  have hsI : ∀ n : ℤ, star I ≠ (unitAlphaEigval α n : ℂ) := fun n h ↦ by
    have him := congrArg Complex.im h; simp at him
  have hsymm : (unitAlphaOp α).IsFormalAdjoint (unitAlphaOp α) := by
    rw [unitAlphaOp_def]; exact isFormalAdjoint_unitNonlocalOp 0 0 α
  exact isSelfAdjoint_of_surjective_sub_smul (unitAlphaOp α) hsymm (by simp)
    (fun φ ↦ ⟨⟨unitAlphaResolventCLM I α φ, unitAlphaResolventCLM_mem_domain hI φ⟩,
      unitAlphaOp_sub_smul_unitAlphaResolventCLM hI φ⟩)
    (fun φ ↦ ⟨⟨unitAlphaResolventCLM (star I) α φ, unitAlphaResolventCLM_mem_domain hsI φ⟩,
      unitAlphaOp_sub_smul_unitAlphaResolventCLM hsI φ⟩)

/-- Resolvent-set characterization for `unitAlphaOp α`: `z ∈ ρ(A_α) ↔ ∀ n : ℤ, z ≠ λ_n`. -/
theorem mem_resolventSet_unitAlphaOp_iff (α : ℝ) (z : ℂ) :
    z ∈ (unitAlphaOp α).resolventSet ↔ ∀ n : ℤ, z ≠ (unitAlphaEigval α n : ℂ) :=
  ⟨fun hz n heq ↦ (LinearPMap.mem_spectrum_iff (unitAlphaOp α) z).1
      (LinearPMap.pointSpectrum_subset_spectrum (unitAlphaOp α)
        (heq ▸ unitAlphaEigval_mem_pointSpectrum α n)) hz,
    fun hz ↦ (isResolventAt_neg_unitAlphaResolventCLM hz).mem_resolventSet⟩

/-- Explicit formula `(A_α - z I)⁻¹ = unitAlphaResolventCLM z α` whenever `z ≠ λ_n`. -/
theorem subInv_unitAlphaOp_eq {α : ℝ} {z : ℂ}
    (hz : ∀ n : ℤ, z ≠ (unitAlphaEigval α n : ℂ)) :
    (unitAlphaOp α).subInv z = unitAlphaResolventCLM z α := by
  have hz_res : z ∈ (unitAlphaOp α).resolventSet := (mem_resolventSet_unitAlphaOp_iff α z).2 hz
  rw [LinearPMap.subInv_eq_neg_resolvent hz_res,
    LinearPMap.resolvent_eq_of_isResolventAt (isResolventAt_neg_unitAlphaResolventCLM hz), neg_neg]

/-- The spectrum of `unitAlphaOp α` equals `{λ_n | n : ℤ}` with `λ_n = -α + 2π n`. -/
theorem spectrum_unitAlphaOp_eq (α : ℝ) :
    (unitAlphaOp α).spectrum = Set.range fun n : ℤ ↦ (unitAlphaEigval α n : ℂ) := by
  ext z; rw [LinearPMap.mem_spectrum_iff, mem_resolventSet_unitAlphaOp_iff]
  push Not; simp [eq_comm]

/-- Every spectral value of `unitAlphaOp α` is an eigenvalue: `σ_p(A_α) = σ(A_α)`. -/
theorem pointSpectrum_unitAlphaOp_eq (α : ℝ) :
    (unitAlphaOp α).pointSpectrum = (unitAlphaOp α).spectrum := by
  refine Subset.antisymm (LinearPMap.pointSpectrum_subset_spectrum _) ?_
  rw [spectrum_unitAlphaOp_eq]; rintro z ⟨n, rfl⟩; exact unitAlphaEigval_mem_pointSpectrum α n

/-- The non-discrete (essential) spectrum of `unitAlphaOp α` is empty. -/
theorem nonDiscreteSpectrum_unitAlphaOp_eq_empty (α : ℝ) :
    (unitAlphaOp α).nonDiscreteSpectrum = ∅ := by
  rw [LinearPMap.nonDiscreteSpectrum_def, Set.sdiff_eq_empty]
  intro z hz
  have hz_range : z ∈ Set.range fun n : ℤ ↦ (unitAlphaEigval α n : ℂ) := by
    rwa [← spectrum_unitAlphaOp_eq]
  obtain ⟨n, rfl⟩ := hz_range
  refine ⟨hz, ⟨1, zero_lt_one, Set.eq_singleton_iff_unique_mem.2
    ⟨⟨Metric.mem_ball_self zero_lt_one, hz⟩, ?_⟩⟩,
    (pointSpectrum_unitAlphaOp_eq α).symm ▸ hz, ?_⟩
  · rintro w ⟨hw_ball, hw_spec⟩
    rw [spectrum_unitAlphaOp_eq] at hw_spec
    obtain ⟨m, rfl⟩ := hw_spec
    by_cases hmn : m = n
    · rw [hmn]
    · have hdist : ‖(unitAlphaEigval α m : ℂ) - (unitAlphaEigval α n : ℂ)‖ < 1 := by
        simpa [Metric.mem_ball, dist_eq_norm] using hw_ball
      have hge1 : (1 : ℤ) ≤ |m - n| := Int.one_le_abs (sub_ne_zero.2 hmn)
      have hge2pi : 2 * Real.pi ≤ ‖(unitAlphaEigval α m : ℂ) - (unitAlphaEigval α n : ℂ)‖ := by
        rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
          unitAlphaEigval_def, unitAlphaEigval_def]
        have hdiff : (-α + 2 * Real.pi * m) - (-α + 2 * Real.pi * n) =
            2 * Real.pi * ((m - n : ℤ) : ℝ) := by push_cast; ring
        rw [hdiff, abs_mul, abs_of_pos (mul_pos two_pos Real.pi_pos)]
        have hcast : (1 : ℝ) ≤ |(m - n : ℤ)| := by exact_mod_cast hge1
        simpa [Int.cast_abs] using mul_le_mul_of_nonneg_left hcast (mul_pos two_pos Real.pi_pos).le
      linarith [Real.two_le_pi]
  · have hmem (ψ : (unitAlphaOp α).domain) : (ψ : L2Unit) ∈ h1UnitSubmodule :=
      (mem_unitAlphaOp_domain_iff.1 ψ.2).1
    let T : LinearMap.ker ((unitAlphaOp α).smulSub (unitAlphaEigval α n : ℂ)) →ₗ[ℂ] ℂ :=
      { toFun := fun ψ ↦ unitTrace0 ⟨(ψ.1 : L2Unit), hmem ψ.1⟩
        map_add' := fun ψ₁ ψ₂ ↦ by
          have h : (⟨((ψ₁ + ψ₂ : LinearMap.ker _) : L2Unit), hmem (ψ₁ + ψ₂).1⟩ :
              h1UnitSubmodule) =
              ⟨(ψ₁.1 : L2Unit), hmem ψ₁.1⟩ + ⟨(ψ₂.1 : L2Unit), hmem ψ₂.1⟩ := Subtype.ext rfl
          exact (congrArg unitTrace0 h).trans (unitTrace0.map_add _ _)
        map_smul' := fun c ψ ↦ by
          have h : (⟨((c • ψ : LinearMap.ker _) : L2Unit), hmem (c • ψ).1⟩ : h1UnitSubmodule) =
              c • ⟨(ψ.1 : L2Unit), hmem ψ.1⟩ := Subtype.ext rfl
          simp only [RingHom.id_apply]
          exact (congrArg unitTrace0 h).trans (unitTrace0.map_smul c _) }
    refine Module.Finite.of_injective T ((injective_iff_map_eq_zero T).2 fun ψ hT0 ↦ ?_)
    have hker := LinearMap.mem_ker.1 ψ.2
    rw [LinearPMap.smulSub_apply, sub_eq_zero] at hker
    have hwd : I • unitWeakDeriv ⟨(ψ.1 : L2Unit), hmem ψ.1⟩ =
        (unitAlphaEigval α n : ℂ) • (ψ.1 : L2Unit) := by
      rw [← unitAlphaOp_apply ψ.1 (hmem ψ.1)]; exact hker.symm
    refine Subtype.ext (Subtype.ext (Lp.ext ?_))
    let wH : h1UnitSubmodule := ⟨(ψ.1 : L2Unit), hmem ψ.1⟩
    filter_upwards [unitRep_ae_eq wH, Lp.coeFn_zero ℂ 2 unitMeasure,
      ae_restrict_mem measurableSet_Ioo] with t ht hz0 hIoo
    rw [← ht, unitRep_eq_mul_exp_of_weakDeriv_eq hwd hIoo.1.le hIoo.2.le,
      show unitTrace0 wH = 0 from hT0, zero_mul]
    exact hz0.symm

/-- Every shifted inverse `(A_α - z I)⁻¹` (and `0` on the spectrum) is a compact operator on
`L²((0, 1); ℂ)`. -/
theorem isCompactOperator_subInv_unitAlphaOp (α : ℝ) (z : ℂ) :
    IsCompactOperator ((unitAlphaOp α).subInv z) := by
  by_cases hz : z ∈ (unitAlphaOp α).resolventSet
  · rw [subInv_unitAlphaOp_eq ((mem_resolventSet_unitAlphaOp_iff α z).1 hz)]
    exact isCompactOperator_unitAlphaResolventCLM z α
  · rw [LinearPMap.subInv_eq_zero_of_notMem_resolventSet hz]
    exact isCompactOperator_zero

end AlphaSpectral

end

end Papers.arxiv_2312_15775
