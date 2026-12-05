module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Piotr Michał Bies, Tomasz Cieślak,
   "Global-in-time regular unique solutions with positive temperature to the 1d
   thermoelasticity", arXiv:2303.12522, https://arxiv.org/abs/2303.12522. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_12522.ApproxEnergy
public import Papers.arxiv_2303_12522.ApproxFisherEvolution

import PaperLib.Analysis.PDE.NeumannEvolution.Compactness
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Heat Reformulation and Uniform Lower Positivity for Approximations (`arXiv:2303.12522`)

This module reformulates the thermal PDE of `IsApproxSolution1D` as a linear homogeneous Neumann
heat solution `IsIntervalNeumannHeatSol` with continuous-in-time `L²(a, b)` forcing and derives
the uniform `n`-dependent strict lower temperature bound `θ_n(t, x) ≥ θ_hat > 0` on
`[0, T] × [a, b]`.

## Main declarations

* `Papers.«arxiv-2303.12522».isIntervalNeumannHeatSol_of_isApproxSolution1D`: heat reformulation.
* `Papers.«arxiv-2303.12522».approx_positivity_of_isApproxSolution1D`: uniform `θ_hat > 0`.

## Source correspondence

* `main.tex`:
  * Section 4.1–4.2, Proposition `\label{aproxex}` and proof of Theorem 4.3 (`\label{twosz}`):
    positivity of half-Galerkin temperatures.

-/

public section

noncomputable section

namespace Papers.arxiv_2303_12522

open Filter MeasureTheory Set TopologicalSpace intervalIntegral TauCeti TauCeti.PDE
open scoped ContDiff ENNReal InnerProductSpace Interval Real Topology

private lemma isFiniteMeasure_Ioo_ap (a b : ℝ) :
    IsFiniteMeasure (volume.restrict (Ioo a b)) :=
  isFiniteMeasure_restrict.2 (by simp)

private lemma memLp_two_Ioo_of_continuousOn_ap {a b : ℝ} {E : Type*} [NormedAddCommGroup E]
    {f : ℝ → E} (hf : ContinuousOn f (Icc a b)) :
    MemLp f 2 (volume.restrict (Ioo a b)) := by
  have := isFiniteMeasure_Ioo_ap a b
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  refine MemLp.of_bound ((hf.aestronglyMeasurable measurableSet_Icc).mono_set
    Ioo_subset_Icc_self) M ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  exact hM x (Ioo_subset_Icc_self hx)

private lemma intervalIntegral_eq_setIntegral_Ioo_ap {a b : ℝ} (hab : a ≤ b) (f : ℝ → ℝ) :
    ∫ x in a..b, f x = ∫ x in Ioo a b, f x := by
  rw [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo]

private lemma inner_lp_eq_intervalIntegral_ap {a b : ℝ} (hab : a ≤ b)
    (f g : Lp ℝ 2 (volume.restrict (Ioo a b))) :
    ⟪f, g⟫_ℝ = ∫ x in a..b, (f : ℝ → ℝ) x * (g : ℝ → ℝ) x := by
  rw [L2.inner_def, intervalIntegral_eq_setIntegral_Ioo_ap hab]
  exact integral_congr_ae (.of_forall fun x ↦ by
    dsimp only; rw [RCLike.inner_apply, conj_trivial, mul_comm])

private lemma w1p_value_smul_ap {a b : ℝ} (r : ℝ) (u : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2) :
    W1p.value (r • u) = r • W1p.value u := by
  rw [← W1p.valueL_apply, map_smul, W1p.valueL_apply]

private lemma w1p_gradient_smul_ap {a b : ℝ} (r : ℝ) (u : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2) :
    W1p.gradient (r • u) = r • W1p.gradient u := by
  rw [← W1p.gradientL_apply, map_smul, W1p.gradientL_apply]

private lemma continuous_deriv_intervalSineMode_ap (a b : ℝ) (k : ℕ) :
    Continuous (deriv (intervalSineMode a b k)) :=
  (((contDiff_intervalSineMode a b k).of_le le_top :
    ContDiff ℝ ((1 : ℕ∞ω) + 1) _).deriv').continuous

private def modeDerivBoundAp (a b : ℝ) (n : ℕ) : ℝ :=
  Real.sqrt (2 / (b - a)) * ((n : ℝ) * π / (b - a))

private lemma abs_deriv_intervalSineMode_le_ap {a b : ℝ} (hab : a < b) {n : ℕ}
    (k : Fin n) (x : ℝ) :
    |deriv (intervalSineMode a b k.1) x| ≤ modeDerivBoundAp a b n := by
  have hba : 0 < b - a := sub_pos.2 hab
  rw [deriv_intervalSineMode, abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _),
    abs_of_nonneg (by positivity : 0 ≤ ((k.1 + 1 : ℕ) : ℝ) * π / (b - a))]
  have hk_le : ((k.1 + 1 : ℕ) : ℝ) * π / (b - a) ≤ (n : ℝ) * π / (b - a) := by
    gcongr; exact Nat.cast_le.2 k.2
  refine (mul_le_mul (mul_le_mul_of_nonneg_left hk_le (Real.sqrt_nonneg _))
    (Real.abs_cos_le_one _) (abs_nonneg _) (by positivity)).trans_eq ?_
  dsimp only [modeDerivBoundAp]; ring

private lemma memLp_mul_deriv_mode_ap {a b μ : ℝ} (hab : a < b) {n : ℕ} (k : Fin n)
    (φ : Lp ℝ 2 (volume.restrict (Ioo a b))) :
    MemLp (fun x ↦ μ * deriv (intervalSineMode a b k.1) x * (φ : ℝ → ℝ) x) 2
      (volume.restrict (Ioo a b)) := by
  have hc_am : AEStronglyMeasurable
      (fun x ↦ μ * deriv (intervalSineMode a b k.1) x) (volume.restrict (Ioo a b)) :=
    (continuous_const.mul (continuous_deriv_intervalSineMode_ap a b k.1)).aestronglyMeasurable
  refine ((Lp.memLp φ).norm.const_mul (|μ| * modeDerivBoundAp a b n)).mono'
    (hc_am.mul (Lp.aestronglyMeasurable φ)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x _
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (abs_deriv_intervalSineMode_le_ap hab k x) (abs_nonneg _))
    (abs_nonneg _)

private def mulModeCLMAp (a b μ : ℝ) (hab : a < b) {n : ℕ} (k : Fin n) :
    Lp ℝ 2 (volume.restrict (Ioo a b)) →L[ℝ] Lp ℝ 2 (volume.restrict (Ioo a b)) :=
  LinearMap.mkContinuous
    { toFun := fun φ ↦ (memLp_mul_deriv_mode_ap (μ := μ) hab k φ).toLp _
      map_add' := fun φ₁ φ₂ ↦ by
        apply Lp.ext
        filter_upwards [(memLp_mul_deriv_mode_ap (μ := μ) hab k (φ₁ + φ₂)).coeFn_toLp,
          Lp.coeFn_add ((memLp_mul_deriv_mode_ap (μ := μ) hab k φ₁).toLp _)
            ((memLp_mul_deriv_mode_ap (μ := μ) hab k φ₂).toLp _),
          (memLp_mul_deriv_mode_ap (μ := μ) hab k φ₁).coeFn_toLp,
          (memLp_mul_deriv_mode_ap (μ := μ) hab k φ₂).coeFn_toLp,
          Lp.coeFn_add φ₁ φ₂] with x h1 h2 h3 h4 h5
        rw [h1, h2, Pi.add_apply, h3, h4, h5, Pi.add_apply]; ring
      map_smul' := fun r φ ↦ by
        apply Lp.ext
        filter_upwards [(memLp_mul_deriv_mode_ap (μ := μ) hab k (r • φ)).coeFn_toLp,
          Lp.coeFn_smul r ((memLp_mul_deriv_mode_ap (μ := μ) hab k φ).toLp _),
          (memLp_mul_deriv_mode_ap (μ := μ) hab k φ).coeFn_toLp, Lp.coeFn_smul r φ] with
          x h1 h2 h3 h4
        rw [h1, RingHom.id_apply, h2, Pi.smul_apply, h3, h4, Pi.smul_apply, smul_eq_mul,
          smul_eq_mul]; ring }
    (|μ| * modeDerivBoundAp a b n)
    (fun φ ↦ by
      have hM_nn : 0 ≤ |μ| * modeDerivBoundAp a b n := by
        have : 0 < b - a := sub_pos.2 hab
        unfold modeDerivBoundAp; positivity
      have h1 : ‖(memLp_mul_deriv_mode_ap (μ := μ) hab k φ).toLp _‖ ≤
          ‖(|μ| * modeDerivBoundAp a b n) • φ‖ := by
        refine Lp.norm_le_norm_of_ae_le ?_
        filter_upwards [(memLp_mul_deriv_mode_ap (μ := μ) hab k φ).coeFn_toLp,
          Lp.coeFn_smul (|μ| * modeDerivBoundAp a b n) φ] with x hx1 hx2
        rw [hx1, hx2, Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_mul, abs_mul, abs_mul, abs_of_nonneg hM_nn, mul_assoc, mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (abs_deriv_intervalSineMode_le_ap hab k x) (abs_nonneg _))
          (abs_nonneg _)
      rwa [norm_smul, Real.norm_eq_abs, abs_of_nonneg hM_nn] at h1)

/-- Reformulate the thermal equation of any `IsApproxSolution1D` as a linear homogeneous Neumann
heat solution `IsIntervalNeumannHeatSol a b T 1 θ₀ f θ_n θ_nt` with continuous-in-time
`L²(a, b)` forcing `f(t) = μ u_{n,tx}(t) θ_n(t)`. -/
theorem isIntervalNeumannHeatSol_of_isApproxSolution1D {a b T μ : ℝ} (hab : a < b)
    {n : ℕ} {u₀ : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2}
    {v₀ : W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2}
    {θ₀ : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2}
    {c : ℝ → Fin n → ℝ}
    {θ_n : ℝ → W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2}
    {θ_nt : ℝ → Lp ℝ 2 (volume.restrict (Ioo a b))}
    (happrox : IsApproxSolution1D a b T μ hab n u₀ v₀ θ₀ c θ_n θ_nt) :
    ∃ f : ℝ → Lp ℝ 2 (volume.restrict (Ioo a b)),
      ContinuousOn f (Icc 0 T) ∧
      MemLp f 2 (volume.restrict (Ioo 0 T)) ∧
      IsIntervalNeumannHeatSol a b T 1 θ₀ f θ_n θ_nt ∧
      (∀ t, (f t : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)] fun x ↦
        μ * deriv (intervalSineGalerkinFun a b (fun k ↦ deriv (fun s ↦ c s k) t)) x *
          (W1p.value (θ_n t) : ℝ → ℝ) x) := by
  have := isFiniteMeasure_Ioo_ap a b
  have := isFiniteMeasure_Ioo_ap 0 T
  rcases happrox with ⟨hc, _, _, hθ_cont, hθ0, hθnt_mem, hθ_ftc, hθ_weak⟩
  let f : ℝ → Lp ℝ 2 (volume.restrict (Ioo a b)) := fun t ↦
    ∑ k : Fin n, deriv (fun s ↦ c s k) t • mulModeCLMAp a b μ hab k (W1p.value (θ_n t))
  have hval_cont : ContinuousOn (fun t ↦ W1p.value (θ_n t)) (Icc 0 T) :=
    ((W1p.valueL (mu := volume) (Omega := ⟨Ioo a b, isOpen_Ioo⟩)
      (p := 2)).continuous.comp_continuousOn hθ_cont).congr fun _ _ ↦ (W1p.valueL_apply _).symm
  have hf_cont : ContinuousOn f (Icc 0 T) :=
    continuousOn_finsetSum Finset.univ fun k _ ↦
      (coeff_contDiff_deriv hc k).continuous.continuousOn.smul
        ((mulModeCLMAp a b μ hab k).continuous.comp_continuousOn hval_cont)
  have hf_mem : MemLp f 2 (volume.restrict (Ioo 0 T)) :=
    memLp_two_Ioo_of_continuousOn_ap hf_cont
  have hf_ae : ∀ t, (f t : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)] fun x ↦
      μ * deriv (intervalSineGalerkinFun a b (fun k ↦ deriv (fun s ↦ c s k) t)) x *
        (W1p.value (θ_n t) : ℝ → ℝ) x := fun t ↦ by
    filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ
        (fun k : Fin n ↦
          deriv (fun s ↦ c s k) t • mulModeCLMAp a b μ hab k (W1p.value (θ_n t))),
      (Filter.eventually_all_finset (Finset.univ : Finset (Fin n))).2 fun k _ ↦
        (Lp.coeFn_smul (deriv (fun s ↦ c s k) t)
          (mulModeCLMAp a b μ hab k (W1p.value (θ_n t)))).trans
          ((memLp_mul_deriv_mode_ap (μ := μ) hab k (W1p.value (θ_n t))).coeFn_toLp.const_smul
            _)] with x hsum hk
    rw [hsum, deriv_intervalSineGalerkinFun, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hk k (Finset.mem_univ k), Pi.smul_apply, smul_eq_mul]; ring
  refine ⟨f, hf_cont, hf_mem, ⟨hθ_cont, hθ0, hθnt_mem, hθ_ftc, ?_⟩, hf_ae⟩
  filter_upwards [hθ_weak] with t ht v
  have htv := ht v
  rw [one_mul, inner_lp_eq_intervalIntegral_ap hab.le, inner_lp_eq_intervalIntegral_ap hab.le,
    inner_lp_eq_intervalIntegral_ap hab.le, htv, intervalIntegral.integral_of_le hab.le,
    integral_Ioc_eq_integral_Ioo, intervalIntegral.integral_of_le hab.le,
    integral_Ioc_eq_integral_Ioo, ← MeasureTheory.integral_const_mul]
  refine integral_congr_ae ((hf_ae t).mono fun x hx ↦ ?_)
  dsimp only at hx ⊢; rw [hx]; ring

private lemma isIntervalNeumannHeatSol_exp_mul_ap {a b T : ℝ} (hab : a < b) (hT : 0 < T) (α : ℝ)
    {θ₀ : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2}
    {f : ℝ → Lp ℝ 2 (volume.restrict (Ioo a b))}
    {θ_n : ℝ → W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2}
    {θ_nt : ℝ → Lp ℝ 2 (volume.restrict (Ioo a b))}
    (hsol : IsIntervalNeumannHeatSol a b T 1 θ₀ f θ_n θ_nt) :
    IsIntervalNeumannHeatSol a b T 1 θ₀
      (fun t ↦ Real.exp (α * t) • (f t + α • W1p.value (θ_n t)))
      (fun t ↦ Real.exp (α * t) • θ_n t)
      (fun t ↦ Real.exp (α * t) • (θ_nt t + α • W1p.value (θ_n t))) := by
  have := isFiniteMeasure_Ioo_ap a b
  have := isFiniteMeasure_Ioo_ap 0 T
  have hexp_cont : Continuous (fun t : ℝ ↦ Real.exp (α * t)) := by fun_prop
  have hval_cont : ContinuousOn (fun t ↦ W1p.value (θ_n t)) (Icc 0 T) :=
    ((W1p.valueL (mu := volume) (Omega := ⟨Ioo a b, isOpen_Ioo⟩)
      (p := 2)).continuous.comp_continuousOn hsol.1).congr fun _ _ ↦ (W1p.valueL_apply _).symm
  have hval_mem : MemLp (fun t ↦ W1p.value (θ_n t)) 2 (volume.restrict (Ioo 0 T)) :=
    memLp_two_Ioo_of_continuousOn_ap hval_cont
  have hsum_mem : MemLp (fun t ↦ θ_nt t + α • W1p.value (θ_n t)) 2
      (volume.restrict (Ioo 0 T)) := hsol.2.2.1.add (hval_mem.const_smul α)
  obtain ⟨M_e, hM_e⟩ := isCompact_Icc.exists_bound_of_continuousOn hexp_cont.continuousOn
  have hder_mem : MemLp (fun t ↦ Real.exp (α * t) • (θ_nt t + α • W1p.value (θ_n t))) 2
      (volume.restrict (Ioo 0 T)) := by
    refine (hsum_mem.norm.const_mul M_e).mono'
      (hexp_cont.aestronglyMeasurable.smul hsum_mem.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have hexp_le : |Real.exp (α * t)| ≤ M_e :=
      (Real.norm_eq_abs (Real.exp (α * t))).symm.trans_le (hM_e t (Ioo_subset_Icc_self ht))
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right hexp_le (norm_nonneg (θ_nt t + α • W1p.value (θ_n t)))
  refine ⟨hexp_cont.continuousOn.smul hsol.1, by simp [hsol.2.1], hder_mem, fun t ht ↦ ?_, ?_⟩
  · let B := intervalCosineHilbertBasis hab
    apply B.repr.injective; refine lp.ext (funext fun k ↦ ?_)
    have hint_k : IntervalIntegrable (fun r ↦ ⟪θ_nt r, B k⟫_ℝ) volume 0 T :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le).mpr
        (((innerSL ℝ (B k)).comp_memLp' hsol.2.2.1).integrable one_le_two |>.congr
          (.of_forall fun r ↦ real_inner_comm (θ_nt r) (B k)))
    let q : ℝ → ℝ := fun s ↦ ⟪W1p.value θ₀, B k⟫_ℝ + ∫ r in (0 : ℝ)..s, ⟪θ_nt r, B k⟫_ℝ
    have hq_eq : ∀ s ∈ Icc 0 T, q s = ⟪W1p.value (θ_n s), B k⟫_ℝ := fun s hs ↦ by
      have hi_s : IntervalIntegrable θ_nt volume 0 s :=
        (intervalIntegrable_iff_integrableOn_Ioo_of_le hs.1).mpr
          ((hsol.2.2.1.integrable one_le_two).mono_measure
            (Measure.restrict_mono (Ioo_subset_Ioo_right hs.2) le_rfl))
      have hcomm := (innerSL ℝ (B k)).intervalIntegral_comp_comm hi_s
      simp_rw [innerSL_apply_apply] at hcomm
      have h1 : ⟪B k, W1p.value θ₀⟫_ℝ + ⟪B k, ∫ r in (0 : ℝ)..s, θ_nt r⟫_ℝ =
          ⟪B k, W1p.value (θ_n s)⟫_ℝ := by rw [← inner_add_right, ← hsol.2.2.2.1 s hs]
      rw [← hcomm] at h1
      simpa only [q, real_inner_comm (B k)] using h1
    have hac_T : AbsolutelyContinuousOnInterval (fun s ↦ Real.exp (α * s) * q s) 0 T :=
      ((by fun_prop : ContDiff ℝ 1 fun s ↦ Real.exp (α * s)).contDiffOn
        |>.absolutelyContinuousOnInterval).fun_mul
        ((contDiff_const (c := ⟪W1p.value θ₀, B k⟫_ℝ)).contDiffOn
          |>.absolutelyContinuousOnInterval.add
          (hint_k.absolutelyContinuousOnInterval_intervalIntegral (c := 0) left_mem_uIcc))
    have hsub_t : uIcc 0 t ⊆ uIcc 0 T := by
      rw [uIcc_of_le ht.1, uIcc_of_le hT.le]; exact Icc_subset_Icc_right ht.2
    have hftc := (hac_T.mono hsub_t).integral_deriv_eq_sub
    have hd_eq : ∫ s in (0 : ℝ)..t, deriv (fun r ↦ Real.exp (α * r) * q r) s =
        ∫ s in (0 : ℝ)..t, ⟪Real.exp (α * s) • (θ_nt s + α • W1p.value (θ_n s)), B k⟫_ℝ := by
      refine intervalIntegral.integral_congr_ae ?_
      rw [uIoc_of_le ht.1]
      filter_upwards [IntervalIntegrable.ae_hasDerivAt_integral hint_k] with s hs_int hs_mem
      have hsT : s ∈ Icc 0 T := ⟨hs_mem.1.le, hs_mem.2.trans ht.2⟩
      have hs_der := hs_int (uIcc_of_le hT.le ▸ hsT) 0 left_mem_uIcc
      have hd_e : HasDerivAt (fun r : ℝ ↦ Real.exp (α * r)) (Real.exp (α * s) * α) s :=
        (((hasDerivAt_id' s).const_mul α).congr_deriv (mul_one α)).exp
      have hd_q : HasDerivAt q ⟪θ_nt s, B k⟫_ℝ s :=
        ((hasDerivAt_const s _).add hs_der).congr_deriv (zero_add _)
      have hprod : ((fun r ↦ Real.exp (α * r)) * q) = fun r ↦ Real.exp (α * r) * q r := rfl
      rw [← hprod, (hd_e.mul hd_q).deriv, hq_eq s hsT, real_inner_smul_left, inner_add_left,
        real_inner_smul_left]; ring
    have hi_der : IntervalIntegrable
        (fun s ↦ Real.exp (α * s) • (θ_nt s + α • W1p.value (θ_n s))) volume 0 t :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le ht.1).mpr
        ((hder_mem.integrable one_le_two).mono_measure
          (Measure.restrict_mono (Ioo_subset_Ioo_right ht.2) le_rfl))
    have hcomm2 := (innerSL ℝ (B k)).intervalIntegral_comp_comm hi_der
    simp_rw [innerSL_apply_apply] at hcomm2
    rw [map_add, lp.coeFn_add, Pi.add_apply, B.repr_apply_apply, B.repr_apply_apply,
      B.repr_apply_apply, real_inner_comm (W1p.value (Real.exp (α * t) • θ_n t)) (B k),
      w1p_value_smul_ap, real_inner_smul_left, real_inner_comm (W1p.value θ₀) (B k), ← hcomm2]
    have hsymm : ∫ s in (0 : ℝ)..t,
        ⟪Real.exp (α * s) • (θ_nt s + α • W1p.value (θ_n s)), B k⟫_ℝ =
        ∫ s in (0 : ℝ)..t,
          ⟪B k, Real.exp (α * s) • (θ_nt s + α • W1p.value (θ_n s))⟫_ℝ :=
      intervalIntegral.integral_congr fun s _ ↦
        (real_inner_comm (Real.exp (α * s) • (θ_nt s + α • W1p.value (θ_n s))) (B k)).symm
    rw [← hq_eq t ht, ← hsymm, ← hd_eq, hftc, show q 0 = ⟪W1p.value θ₀, B k⟫_ℝ by simp [q],
      mul_zero, Real.exp_zero]; ring
  · filter_upwards [hsol.2.2.2.2] with t ht v
    have htv := ht v
    rw [one_mul, real_inner_smul_left, inner_add_left, real_inner_smul_left,
      w1p_gradient_smul_ap, real_inner_smul_left, real_inner_smul_left, inner_add_left,
      real_inner_smul_left]
    linear_combination Real.exp (α * t) * htv

/-- **Uniform strict lower positivity of `θ_n` on `[0, T] × [a, b]`:**
Any half-Galerkin approximate solution starting from regular positive data `θ₀ ≥ θ_tilde > 0`
admits `θ_hat > 0` such that `θ_hat ≤ W1p.intervalRepresentativeL hab (θ_n t) x` everywhere
on `[0, T] × [a, b]`. -/
theorem approx_positivity_of_isApproxSolution1D {a b T μ : ℝ} (hab : a < b) (hT : 0 < T)
    {n : ℕ} {u₀ : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2}
    {v₀ : W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2}
    {θ₀ : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2}
    (hdata : IsInitialDataRegular1D a b hab u₀ θ₀)
    {c : ℝ → Fin n → ℝ}
    {θ_n : ℝ → W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2}
    {θ_nt : ℝ → Lp ℝ 2 (volume.restrict (Ioo a b))}
    (happrox : IsApproxSolution1D a b T μ hab n u₀ v₀ θ₀ c θ_n θ_nt) :
    ∃ θ_hat > 0, ∀ t ∈ Icc 0 T, ∀ x : Icc a b,
      θ_hat ≤ W1p.intervalRepresentativeL hab (θ_n t) x := by
  have := isFiniteMeasure_Ioo_ap a b
  rcases hdata with ⟨_, θ_tilde, hθ_tilde_pos, hθ_tilde_le⟩
  obtain ⟨f, _, _, hsol, hf_ae⟩ := isIntervalNeumannHeatSol_of_isApproxSolution1D hab happrox
  have hθ₀_pos : (fun _ ↦ θ_tilde) ≤ᵐ[volume.restrict (Ioo a b)] (W1p.value θ₀ : ℝ → ℝ) := by
    filter_upwards [W1p.value_ae_eq_intervalRepresentativeL hab θ₀,
      ae_restrict_mem measurableSet_Ioo] with x hx _
    rw [hx]; exact hθ_tilde_le (projIcc a b hab.le x)
  have hck_cont :
      ContinuousOn (fun t ↦ ∑ k : Fin n, |deriv (fun s ↦ c s k) t|) (Icc 0 T) :=
    continuousOn_finsetSum Finset.univ fun k _ ↦
      (coeff_contDiff_deriv happrox.1 k).continuous.abs.continuousOn
  obtain ⟨M_c, hM_c⟩ := isCompact_Icc.exists_bound_of_continuousOn hck_cont
  let M_u : ℝ := |μ| * modeDerivBoundAp a b n * max M_c 0
  have hu_bd : ∀ t ∈ Icc 0 T, ∀ x : ℝ,
      |μ * deriv (intervalSineGalerkinFun a b (fun k ↦ deriv (fun s ↦ c s k) t)) x| ≤ M_u := by
    intro t ht x
    rw [abs_mul, deriv_intervalSineGalerkinFun]
    have hsum_le : ∑ k : Fin n, |deriv (fun s ↦ c s k) t| ≤ max M_c 0 :=
      (le_abs_self _).trans ((hM_c t ht).trans (le_max_left _ _))
    calc |μ| * |∑ k : Fin n, deriv (fun s ↦ c s k) t * deriv (intervalSineMode a b k.1) x|
        ≤ |μ| * ∑ k : Fin n, |deriv (fun s ↦ c s k) t * deriv (intervalSineMode a b k.1) x| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (abs_nonneg _)
      _ ≤ |μ| * ∑ k : Fin n, |deriv (fun s ↦ c s k) t| * modeDerivBoundAp a b n :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ by
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_left (abs_deriv_intervalSineMode_le_ap hab k x)
              (abs_nonneg _)) (abs_nonneg _)
      _ = |μ| * ((∑ k : Fin n, |deriv (fun s ↦ c s k) t|) * modeDerivBoundAp a b n) := by
          rw [← Finset.sum_mul]
      _ ≤ |μ| * (max M_c 0 * modeDerivBoundAp a b n) := by
          have : 0 ≤ modeDerivBoundAp a b n := by
            have : 0 < b - a := sub_pos.2 hab; unfold modeDerivBoundAp; positivity
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsum_le this) (abs_nonneg _)
      _ = M_u := by dsimp only [M_u]; ring
  let α₁ : ℝ := -(M_u + 1)
  have hpar₁ := isIntervalNeumannHeatSol_iff_isLinearNeumannParabolicSolution.mp
    (isIntervalNeumannHeatSol_exp_mul_ap hab hT α₁ hsol)
  have hh₁ : ∀ᵐ s ∂volume.restrict (Ioo 0 T), ∀ᵐ x ∂volume.restrict (Ioo a b),
      (W1p.value (Real.exp (α₁ * s) • θ_n s) : ℝ → ℝ) x < 0 →
      0 ≤ ((Real.exp (α₁ * s) • (f s + α₁ • W1p.value (θ_n s)) :
        Lp ℝ 2 (volume.restrict (Ioo a b))) : ℝ → ℝ) x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have hsT : s ∈ Icc 0 T := Ioo_subset_Icc_self hs
    filter_upwards [hf_ae s,
      Lp.coeFn_smul (Real.exp (α₁ * s)) (f s + α₁ • W1p.value (θ_n s)),
      Lp.coeFn_add (f s) (α₁ • W1p.value (θ_n s)),
      Lp.coeFn_smul α₁ (W1p.value (θ_n s)),
      Lp.coeFn_smul (Real.exp (α₁ * s)) (W1p.value (θ_n s))] with x hfx h1 h2 h3 h4 hneg
    rw [w1p_value_smul_ap, h4, Pi.smul_apply, smul_eq_mul] at hneg
    have hθx_neg : (W1p.value (θ_n s) : ℝ → ℝ) x < 0 :=
      (mul_neg_iff.mp hneg).resolve_right (fun h ↦ not_lt.mpr (Real.exp_pos _).le h.1) |>.2
    rw [h1, Pi.smul_apply, smul_eq_mul, h2, Pi.add_apply, hfx, h3, Pi.smul_apply, smul_eq_mul]
    have hcoeff : μ * deriv (intervalSineGalerkinFun a b (fun k ↦ deriv (fun r ↦ c r k) s)) x +
        α₁ ≤ 0 := by
      dsimp only [α₁]; linarith [(abs_le.mp (hu_bd s hsT x)).2]
    have hmul_eq : μ * deriv (intervalSineGalerkinFun a b (fun k ↦ deriv (fun r ↦ c r k) s)) x *
        (W1p.value (θ_n s) : ℝ → ℝ) x + α₁ * (W1p.value (θ_n s) : ℝ → ℝ) x =
        (μ * deriv (intervalSineGalerkinFun a b (fun k ↦ deriv (fun r ↦ c r k) s)) x + α₁) *
          (W1p.value (θ_n s) : ℝ → ℝ) x := by ring
    rw [hmul_eq]
    exact mul_nonneg (Real.exp_pos _).le (mul_nonneg_of_nonpos_of_nonpos hcoeff hθx_neg.le)
  have hnonneg : ∀ t ∈ Icc 0 T, (fun _ ↦ (0 : ℝ)) ≤ᵐ[volume.restrict (Ioo a b)]
      (W1p.value (θ_n t) : ℝ → ℝ) := fun t ht ↦ by
    have hge := (ae_ge_const_of_isLinearNeumannParabolicSolution (Ω := ⟨Ioo a b, isOpen_Ioo⟩)
      hT.le one_pos 0 hpar₁ (hθ₀_pos.mono fun _ hx ↦ hθ_tilde_pos.le.trans hx) hh₁ ht).2
    filter_upwards [hge, Lp.coeFn_smul (Real.exp (α₁ * t)) (W1p.value (θ_n t))] with x hgx hx
    rw [w1p_value_smul_ap, hx, Pi.smul_apply, smul_eq_mul] at hgx
    exact nonneg_of_mul_nonneg_right hgx (Real.exp_pos _)
  let α₂ : ℝ := M_u + 1
  have hpar₂ := isIntervalNeumannHeatSol_iff_isLinearNeumannParabolicSolution.mp
    (isIntervalNeumannHeatSol_exp_mul_ap hab hT α₂ hsol)
  have hh₂ : ∀ᵐ s ∂volume.restrict (Ioo 0 T), ∀ᵐ x ∂volume.restrict (Ioo a b),
      (W1p.value (Real.exp (α₂ * s) • θ_n s) : ℝ → ℝ) x < θ_tilde →
      0 ≤ ((Real.exp (α₂ * s) • (f s + α₂ • W1p.value (θ_n s)) :
        Lp ℝ 2 (volume.restrict (Ioo a b))) : ℝ → ℝ) x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have hsT : s ∈ Icc 0 T := Ioo_subset_Icc_self hs
    filter_upwards [hf_ae s, hnonneg s hsT,
      Lp.coeFn_smul (Real.exp (α₂ * s)) (f s + α₂ • W1p.value (θ_n s)),
      Lp.coeFn_add (f s) (α₂ • W1p.value (θ_n s)),
      Lp.coeFn_smul α₂ (W1p.value (θ_n s))] with x hfx hθ_nn h1 h2 h3 _
    rw [h1, Pi.smul_apply, smul_eq_mul, h2, Pi.add_apply, hfx, h3, Pi.smul_apply, smul_eq_mul]
    have hcoeff : 0 ≤ μ * deriv (intervalSineGalerkinFun a b
        (fun k ↦ deriv (fun r ↦ c r k) s)) x + α₂ := by
      dsimp only [α₂]; linarith [(abs_le.mp (hu_bd s hsT x)).1]
    have hmul_eq : μ * deriv (intervalSineGalerkinFun a b (fun k ↦ deriv (fun r ↦ c r k) s)) x *
        (W1p.value (θ_n s) : ℝ → ℝ) x + α₂ * (W1p.value (θ_n s) : ℝ → ℝ) x =
        (μ * deriv (intervalSineGalerkinFun a b (fun k ↦ deriv (fun r ↦ c r k) s)) x + α₂) *
          (W1p.value (θ_n s) : ℝ → ℝ) x := by ring
    rw [hmul_eq]
    exact mul_nonneg (Real.exp_pos _).le (mul_nonneg hcoeff hθ_nn)
  refine ⟨θ_tilde * Real.exp (-(M_u + 1) * T), mul_pos hθ_tilde_pos (Real.exp_pos _), fun t ht ↦ ?_⟩
  have hge := (ae_ge_const_of_isLinearNeumannParabolicSolution (Ω := ⟨Ioo a b, isOpen_Ioo⟩)
    hT.le one_pos θ_tilde hpar₂ hθ₀_pos hh₂ ht).2
  have hae_t : (fun _ ↦ θ_tilde * Real.exp (-(M_u + 1) * T)) ≤ᵐ[volume.restrict (Ioo a b)]
      (W1p.value (θ_n t) : ℝ → ℝ) := by
    filter_upwards [hge, hnonneg t ht,
      Lp.coeFn_smul (Real.exp (α₂ * t)) (W1p.value (θ_n t))] with x hgx hθ_nn hx
    rw [w1p_value_smul_ap, hx, Pi.smul_apply, smul_eq_mul] at hgx
    have hMu_nn : 0 ≤ M_u := by
      have : 0 < b - a := sub_pos.2 hab
      dsimp only [M_u]; unfold modeDerivBoundAp; positivity
    have hexp_le : Real.exp (α₂ * t) ≤ Real.exp ((M_u + 1) * T) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 (by positivity))
    have h1 : θ_tilde ≤ Real.exp ((M_u + 1) * T) * (W1p.value (θ_n t) : ℝ → ℝ) x :=
      hgx.trans (mul_le_mul_of_nonneg_right hexp_le hθ_nn)
    rw [show θ_tilde * Real.exp (-(M_u + 1) * T) =
        Real.exp (-((M_u + 1) * T)) * θ_tilde by ring_nf, Real.exp_neg]
    exact (inv_mul_le_iff₀ (Real.exp_pos _)).mpr h1
  exact rep_ge_of_value_ae_ge hab (θ_n t) _ hae_t

end Papers.arxiv_2303_12522
