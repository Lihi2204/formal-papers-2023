module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yan V. Fyodorov, "On the density of complex
   eigenvalues of Wigner reaction matrix in a disordered or chaotic system with absorption",
   arXiv:2308.05682 (v1), https://arxiv.org/abs/2308.05682. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2308_05682.ConnectedSlit
import Papers.arxiv_2308_05682.ConnectedSlitJumpLimit
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Fourier Inversion of the Connected Slit Jump (`slitphiB` to Cartan Slice)

Inversion of the $k$-Fourier transform of the distributional slit jump of `phiKernel` at fixed
$\lambda_1 > 1$ against compactly supported test functions in Section 2.2 of Yan V. Fyodorov
(`arXiv:2308.05682v1`, Eqs. `\ref{slitphiB}` and `\ref{denKcontA}`).

## Main declarations

- `fourier_inversion_phiKernel_slit_jump`: combines `tendsto_integral_phiKernel_slit_jump` with
  Fourier inversion in $k$ against $\psi \in C_c^4(\mathbb{R})$ and $\chi \in C_c^2((0, \infty))$,
  yielding the Cartan slice integral over $v \in (v_-, v_+)$ with exact prefactor $\frac{1}{4\pi}$.

## Source correspondence

- `K-eigenvalues.tex` (`arXiv:2308.05682v1`):
  Section 2.2 (lines 283–293, Eq. `\ref{slitphiB}`).

## Formalization notes

- Carries Eq. `\ref{slitdiagB}`'s $(2 i \pi^2)^{-1}$ factor and the $(2\pi)^{-1}$ Fourier
  normalization from line 177 together with the $-i$-corrected `phiKernel` jump, recovering the
  exact $(4\pi)^{-1}$ prefactor of Eqs. `\ref{denKcontA}` and `\ref{denKcontFINA}`.
-/

namespace Papers.arxiv_2308_05682

public section

open scoped FourierTransform Pointwise

private lemma intervalIntegrable_abs_sub_rpow_inv {r : ℝ} (hr : -1 < r) (c a b : ℝ) :
    IntervalIntegrable (fun v : ℝ ↦ |v - c| ^ r) MeasureTheory.volume a b := by
  have hpos : ∀ u v : ℝ, 0 ≤ u → u ≤ v →
      IntervalIntegrable (fun t : ℝ ↦ |t| ^ r) MeasureTheory.volume u v := by
    intro u v hu huv
    refine (intervalIntegral.intervalIntegrable_rpow' hr).congr_ae ?_
    change (fun x : ℝ ↦ x ^ r) =ᵐ[MeasureTheory.volume.restrict (Set.uIoc u v)]
      fun t : ℝ ↦ |t| ^ r
    rw [Filter.EventuallyEq, MeasureTheory.ae_restrict_iff' measurableSet_uIoc]
    refine .of_forall fun t ht ↦ ?_
    rw [Set.uIoc_of_le huv] at ht
    rw [abs_of_nonneg (hu.trans ht.1.le)]
  have hneg : ∀ u v : ℝ, u ≤ v → v ≤ 0 →
      IntervalIntegrable (fun t : ℝ ↦ |t| ^ r) MeasureTheory.volume u v := by
    intro u v huv hv
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le huv]
    have h1 : MeasureTheory.IntegrableOn (fun t : ℝ ↦ t ^ r) (Set.Ioc (-v) (-u)) :=
      (intervalIntegral.intervalIntegrable_rpow' (a := -v) (b := -u) hr).1
    have h2 : MeasureTheory.IntegrableOn (fun t : ℝ ↦ (-t) ^ r) (Set.Ico u v) := by
      have hset : -(Set.Ioc (-v) (-u)) = Set.Ico u v := by
        ext x
        simp only [Set.mem_neg, Set.mem_Ioc, Set.mem_Ico]
        constructor <;> intro ⟨h1', h2'⟩ <;> exact ⟨by linarith, by linarith⟩
      simpa [hset] using h1.comp_neg
    refine (h2.congr_set_ae MeasureTheory.Ico_ae_eq_Ioc.symm).congr_fun ?_ measurableSet_Ioc
    intro t ht
    dsimp only
    rw [abs_of_nonpos (ht.2.trans hv)]
  have hmono : ∀ u v : ℝ, u ≤ v →
      IntervalIntegrable (fun t : ℝ ↦ |t| ^ r) MeasureTheory.volume u v := by
    intro u v huv
    by_cases hu : 0 ≤ u
    · exact hpos u v hu huv
    · by_cases hv : v ≤ 0
      · exact hneg u v huv hv
      · have hu0 : u ≤ 0 := (not_le.mp hu).le
        have hv0 : 0 ≤ v := (not_le.mp hv).le
        exact (hneg u 0 hu0 le_rfl).trans (hpos 0 v le_rfl hv0)
  have habs_rpow :
      IntervalIntegrable (fun t : ℝ ↦ |t| ^ r) MeasureTheory.volume (a - c) (b - c) := by
    rcases le_total (a - c) (b - c) with h | h
    · exact hmono _ _ h
    · exact (hmono _ _ h).symm
  simpa [sub_eq_add_neg] using habs_rpow.comp_sub_right c

private lemma slitCut_quad_pos_iff_mem_Ioo {γ lam1 v : ℝ} (hγ : 0 < γ) (hlam1 : 1 ≤ lam1) :
    0 < 2 * γ * lam1 * v - v ^ 2 - γ ^ 2 ↔
      v ∈ Set.Ioo (-slitRootPlus γ lam1) (-slitRootMinus γ lam1) := by
  have hfac : 2 * γ * lam1 * v - v ^ 2 - γ ^ 2 =
      -((v - (-slitRootPlus γ lam1)) * (v - (-slitRootMinus γ lam1))) := by
    have h := slitRoot_factorization_real γ lam1 hlam1 (-v)
    nlinarith
  rw [hfac, Set.mem_Ioo]
  constructor
  · intro hv
    have hneg : (v - -slitRootPlus γ lam1) * (v - -slitRootMinus γ lam1) < 0 := by linarith
    rcases mul_neg_iff.mp hneg with ⟨hp, hn⟩ | ⟨hn, hp⟩
    · exact ⟨by linarith, by linarith⟩
    · exfalso
      linarith [(slitRootMinus_le_slitRootPlus hγ hlam1).1]
  · rintro ⟨h1, h2⟩
    have : (v - -slitRootPlus γ lam1) * (v - -slitRootMinus γ lam1) < 0 :=
      mul_neg_of_pos_of_neg (by linarith) (by linarith)
    linarith

private lemma fourier_exp_second_deriv_eq {f : ℝ → ℂ} (hf_cont : ContDiff ℝ 2 f)
    (hf_supp : HasCompactSupport f) (k : ℝ) :
    (∫ r : ℝ, Complex.exp (-((k * r : ℝ) : ℂ) * Complex.I) * deriv (deriv f) r) =
      -((k ^ 2 : ℝ) : ℂ) * ∫ r : ℝ, Complex.exp (-((k * r : ℝ) : ℂ) * Complex.I) * f r := by
  obtain ⟨R, hR⟩ := hf_supp.isCompact.isBounded.subset_closedBall 0
  let B : ℝ := max R 0 + 1
  have hB_pos : 0 < B := by positivity
  have hR_lt_B : R < B := lt_of_le_of_lt (le_max_left R 0) (lt_add_one _)
  have hf'_cont : ContDiff ℝ 1 (deriv f) :=
    ((contDiff_succ_iff_deriv (n := (1 : ℕ))).mp hf_cont).2.2
  have hf''_cont : Continuous (deriv (deriv f)) := hf'_cont.continuous_deriv (by norm_num)
  have hf_ev0 : ∀ x ∉ Set.Ioo (-B) B, f =ᶠ[nhds x] 0 := fun x hx ↦ by
    have hx_not : x ∉ tsupport f := by
      intro hmem
      have hdist := Metric.mem_closedBall.mp (hR hmem)
      rw [Real.dist_eq, sub_zero, abs_le] at hdist
      exact hx ⟨by linarith [hdist.1, hR_lt_B], by linarith [hdist.2, hR_lt_B]⟩
    exact Filter.eventually_of_mem
      ((isClosed_closure : IsClosed (tsupport f)).isOpen_compl.mem_nhds hx_not)
      fun y hy ↦ image_eq_zero_of_notMem_tsupport hy
  have hf_mB : f (-B) = 0 := (hf_ev0 (-B) (by simp)).eq_of_nhds
  have hf_B : f B = 0 := (hf_ev0 B (by simp)).eq_of_nhds
  have hdf_mB : deriv f (-B) = 0 := by rw [(hf_ev0 (-B) (by simp)).deriv_eq]; simp
  have hdf_B : deriv f B = 0 := by rw [(hf_ev0 B (by simp)).deriv_eq]; simp
  have hexp_d : ∀ r : ℝ, HasDerivAt (fun t : ℝ ↦ Complex.exp (-((k * t : ℝ) : ℂ) * Complex.I))
      ((-(k : ℂ) * Complex.I) * Complex.exp (-((k * r : ℝ) : ℂ) * Complex.I)) r := by
    intro r
    have hlin : HasDerivAt (fun t : ℝ ↦ -((k * t : ℝ) : ℂ) * Complex.I)
        (-(k : ℂ) * Complex.I) r := by
      have h1 : HasDerivAt (fun t : ℝ ↦ (t : ℂ) * (-(k : ℂ) * Complex.I))
          (1 * (-(k : ℂ) * Complex.I)) r :=
        Complex.ofRealCLM.hasDerivAt.mul_const (-(k : ℂ) * Complex.I)
      convert h1 using 1
      · ext t; push_cast; ring
      · ring
    simpa [mul_comm] using hlin.cexp
  have h1 : (∫ r : ℝ, Complex.exp (-((k * r : ℝ) : ℂ) * Complex.I) * deriv (deriv f) r) =
      ∫ r in (-B)..B, Complex.exp (-((k * r : ℝ) : ℂ) * Complex.I) * deriv (deriv f) r := by
    rw [intervalIntegral.integral_of_le (by linarith)]
    refine (MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero fun r hr ↦ ?_).symm
    have hr0 : r ∉ Set.Ioo (-B) B := fun h ↦ hr ⟨h.1, h.2.le⟩
    have hev : deriv f =ᶠ[nhds r] 0 := by
      filter_upwards [(hf_ev0 r hr0).eventually_nhds] with y hy
      have hy' : f =ᶠ[nhds y] 0 := hy
      rw [hy'.deriv_eq]; simp
    simp [hev.deriv_eq]
  have h2 : (∫ r : ℝ, Complex.exp (-((k * r : ℝ) : ℂ) * Complex.I) * f r) =
      ∫ r in (-B)..B, Complex.exp (-((k * r : ℝ) : ℂ) * Complex.I) * f r := by
    rw [intervalIntegral.integral_of_le (by linarith)]
    refine (MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero fun r hr ↦ ?_).symm
    have hr0 : r ∉ Set.Ioo (-B) B := fun h ↦ hr ⟨h.1, h.2.le⟩
    simp [(hf_ev0 r hr0).eq_of_nhds]
  have hibp1 : (∫ r in (-B)..B,
      Complex.exp (-((k * r : ℝ) : ℂ) * Complex.I) * deriv (deriv f) r) =
      -(-(k : ℂ) * Complex.I) *
        ∫ r in (-B)..B, Complex.exp (-((k * r : ℝ) : ℂ) * Complex.I) * deriv f r := by
    have hd2 := hf'_cont.differentiable one_ne_zero
    have hpart := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (fun r _ ↦ hexp_d r) (fun r _ ↦ (hd2 r).hasDerivAt)
      ((by fun_prop : Continuous _).intervalIntegrable (-B) B)
      (hf''_cont.intervalIntegrable (-B) B)
    rw [hpart, hdf_B, hdf_mB, mul_zero, mul_zero, sub_self, zero_sub,
      ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun r _ ↦ by ring
  have hibp2 : (∫ r in (-B)..B,
      Complex.exp (-((k * r : ℝ) : ℂ) * Complex.I) * deriv f r) =
      -(-(k : ℂ) * Complex.I) *
        ∫ r in (-B)..B, Complex.exp (-((k * r : ℝ) : ℂ) * Complex.I) * f r := by
    have hpart := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (fun r _ ↦ hexp_d r)
      (fun r _ ↦ (hf_cont.differentiable (by norm_num) r).hasDerivAt)
      ((by fun_prop : Continuous _).intervalIntegrable (-B) B)
      (hf'_cont.continuous.intervalIntegrable (-B) B)
    rw [hpart, hf_B, hf_mB, mul_zero, mul_zero, sub_self, zero_sub,
      ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun r _ ↦ by ring
  rw [h1, hibp1, hibp2, ← h2]
  push_cast
  ring_nf
  rw [Complex.I_sq]
  ring

private lemma integrable_fourier_exp_of_contDiff_two {f : ℝ → ℂ} (hf_cont : ContDiff ℝ 2 f)
    (hf_supp : HasCompactSupport f) :
    MeasureTheory.Integrable
      (fun k : ℝ ↦ ∫ r : ℝ, Complex.exp (-((k * r : ℝ) : ℂ) * Complex.I) * f r) ∧
      MeasureTheory.Integrable (𝓕 f) := by
  let g : ℝ → ℂ := fun k ↦ ∫ r : ℝ, Complex.exp (-((k * r : ℝ) : ℂ) * Complex.I) * f r
  have hg_fourier : g = fun k : ℝ ↦ 𝓕 f (k / (2 * Real.pi)) := by
    ext k; dsimp [g]
    rw [Real.fourier_real_eq_integral_exp_smul]
    refine MeasureTheory.integral_congr_ae (.of_forall fun r ↦ ?_)
    dsimp only
    rw [smul_eq_mul]
    have harg : -((k * r : ℝ) : ℂ) * Complex.I =
        ((-2 * Real.pi * r * (k / (2 * Real.pi)) : ℝ) : ℂ) * Complex.I := by
      push_cast; field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]
    rw [harg]
  have hf_int : MeasureTheory.Integrable f :=
    hf_cont.continuous.integrable_of_hasCompactSupport hf_supp
  have hd2_supp : HasCompactSupport (deriv (deriv f)) := hf_supp.deriv.deriv
  have hf'_cont : ContDiff ℝ 1 (deriv f) :=
    ((contDiff_succ_iff_deriv (n := (1 : ℕ))).mp hf_cont).2.2
  have hd2_int : MeasureTheory.Integrable (deriv (deriv f)) :=
    (hf'_cont.continuous_deriv (by norm_num)).integrable_of_hasCompactSupport hd2_supp
  have hg_cont : Continuous g := by
    rw [hg_fourier]
    have hcf : Continuous (𝓕 f) :=
      VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (by fun_prop) hf_int
    exact hcf.comp (continuous_id.div_const (2 * Real.pi))
  set C0 : ℝ := ∫ r : ℝ, ‖f r‖
  set C2 : ℝ := ∫ r : ℝ, ‖deriv (deriv f) r‖
  have hC0 : 0 ≤ C0 := MeasureTheory.integral_nonneg fun _ ↦ norm_nonneg _
  have hC2 : 0 ≤ C2 := MeasureTheory.integral_nonneg fun _ ↦ norm_nonneg _
  have hg_bd : ∀ k : ℝ, ‖g k‖ ≤ (C0 + C2) * (1 + k ^ 2)⁻¹ := by
    intro k
    have h0 : ‖g k‖ ≤ C0 := by
      refine (MeasureTheory.norm_integral_le_integral_norm _).trans_eq ?_
      refine MeasureTheory.integral_congr_ae (.of_forall fun r ↦ ?_)
      dsimp only
      rw [norm_mul, ← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I, one_mul]
    have h2 : k ^ 2 * ‖g k‖ ≤ C2 := by
      have hid := fourier_exp_second_deriv_eq hf_cont hf_supp k
      have hk2 : k ^ 2 * ‖g k‖ =
          ‖∫ r : ℝ, Complex.exp (-((k * r : ℝ) : ℂ) * Complex.I) * deriv (deriv f) r‖ := by
        rw [hid, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (sq_nonneg k)]
      rw [hk2]
      refine (MeasureTheory.norm_integral_le_integral_norm _).trans_eq ?_
      refine MeasureTheory.integral_congr_ae (.of_forall fun r ↦ ?_)
      dsimp only
      rw [norm_mul, ← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I, one_mul]
    rw [le_mul_inv_iff₀ (by positivity : 0 < 1 + k ^ 2)]
    linarith
  have hg_int : MeasureTheory.Integrable g :=
    (integrable_inv_one_add_sq.const_mul (C0 + C2)).mono' hg_cont.aestronglyMeasurable
      (.of_forall hg_bd)
  refine ⟨hg_int, ?_⟩
  have hrew : 𝓕 f = fun ξ : ℝ ↦ g (2 * Real.pi * ξ) := by
    ext ξ; rw [hg_fourier]; field_simp [Real.pi_ne_zero]
  rw [hrew]
  exact hg_int.comp_mul_left' (mul_ne_zero two_ne_zero Real.pi_ne_zero)

private lemma fourier_inversion_cos_real {ψ : ℝ → ℝ} (hψ_cont : ContDiff ℝ 2 ψ)
    (hψ_supp : HasCompactSupport ψ) (u : ℝ) :
    ((1 / (2 * Real.pi) : ℝ) : ℂ) *
        ∫ k : ℝ, (Real.cos (k * u) : ℂ) *
          (∫ r : ℝ, Complex.exp (-((k * r : ℝ) : ℂ) * Complex.I) * (ψ r : ℂ)) =
      (1 / 2 : ℂ) * (((ψ u : ℂ) + (ψ (-u) : ℂ))) := by
  let ψC : ℝ → ℂ := fun r ↦ (ψ r : ℂ)
  have hψC_cont : ContDiff ℝ 2 ψC := Complex.ofRealCLM.contDiff.comp hψ_cont
  have hψC_supp : HasCompactSupport ψC :=
    HasCompactSupport.comp_left hψ_supp Complex.ofReal_zero
  obtain ⟨hf_int, h𝓕_int⟩ := integrable_fourier_exp_of_contDiff_two hψC_cont hψC_supp
  let fψ : ℝ → ℂ := fun k ↦ ∫ r : ℝ, Complex.exp (-((k * r : ℝ) : ℂ) * Complex.I) * ψC r
  have hfourier_scaled : fψ = fun k : ℝ ↦ 𝓕 ψC (k / (2 * Real.pi)) := by
    ext k; dsimp only [fψ]
    rw [Real.fourier_real_eq_integral_exp_smul]
    refine MeasureTheory.integral_congr_ae (.of_forall fun r ↦ ?_)
    dsimp only
    rw [smul_eq_mul]
    have harg : -((k * r : ℝ) : ℂ) * Complex.I =
        ((-2 * Real.pi * r * (k / (2 * Real.pi)) : ℝ) : ℂ) * Complex.I := by
      push_cast; field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]
    rw [harg]
  have hpt : ∀ x : ℝ, ((1 / (2 * Real.pi) : ℝ) : ℂ) *
      ∫ k : ℝ, Complex.exp (((k * x : ℝ) : ℂ) * Complex.I) * fψ k = ψC x := by
    intro x
    have hpoint := congrFun (hψC_cont.continuous.fourierInv_fourier_eq
      (hψC_cont.continuous.integrable_of_hasCompactSupport hψC_supp) h𝓕_int) x
    rw [Real.fourierInv_eq'] at hpoint
    have hcomp := MeasureTheory.Measure.integral_comp_mul_left
      (fun ξ : ℝ ↦ Complex.exp (((2 * Real.pi * ξ * x : ℝ) : ℂ) * Complex.I) * 𝓕 ψC ξ)
      (1 / (2 * Real.pi))
    have hrew : (∫ k : ℝ, Complex.exp (((k * x : ℝ) : ℂ) * Complex.I) * fψ k) =
        ∫ k : ℝ, Complex.exp (((2 * Real.pi * ((1 / (2 * Real.pi)) * k) * x : ℝ) : ℂ) *
          Complex.I) * 𝓕 ψC ((1 / (2 * Real.pi)) * k) := by
      refine MeasureTheory.integral_congr_ae (.of_forall fun k ↦ ?_)
      dsimp only
      have harg_k : ((k * x : ℝ) : ℂ) * Complex.I =
          ((2 * Real.pi * ((1 / (2 * Real.pi)) * k) * x : ℝ) : ℂ) * Complex.I := by
        push_cast; field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]
      have harg_f : fψ k = 𝓕 ψC ((1 / (2 * Real.pi)) * k) := by
        rw [congrFun hfourier_scaled k, show k / (2 * Real.pi) = (1 / (2 * Real.pi)) * k by ring]
      rw [harg_k, harg_f]
    rw [hrew, hcomp]
    have habs : |(1 / (2 * Real.pi))⁻¹| = 2 * Real.pi := by
      rw [one_div, inv_inv, abs_of_pos (by positivity)]
    rw [habs, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul]
    have hone : (1 / (2 * Real.pi)) * (2 * Real.pi) = 1 := by field_simp [Real.pi_ne_zero]
    rw [hone, Complex.ofReal_one, one_mul]
    have hinner : ∀ ξ : ℝ, inner ℝ ξ x = ξ * x := fun ξ ↦ mul_comm _ _
    simpa only [smul_eq_mul, hinner, mul_assoc] using hpoint
  have hcos_id : (fun k : ℝ ↦ (Real.cos (k * u) : ℂ) * fψ k) =
      fun k : ℝ ↦ (1 / 2 : ℂ) *
        (Complex.exp (((k * u : ℝ) : ℂ) * Complex.I) * fψ k +
          Complex.exp (((k * (-u) : ℝ) : ℂ) * Complex.I) * fψ k) := by
    ext k
    have hexp_p : Complex.exp (((k * u : ℝ) : ℂ) * Complex.I) =
        (Real.cos (k * u) : ℂ) + (Real.sin (k * u) : ℂ) * Complex.I := by
      rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    have hexp_m : Complex.exp (((k * (-u) : ℝ) : ℂ) * Complex.I) =
        (Real.cos (k * u) : ℂ) - (Real.sin (k * u) : ℂ) * Complex.I := by
      rw [show k * (-u) = -(k * u) by ring, Complex.exp_mul_I, ← Complex.ofReal_cos,
        ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
      push_cast; ring
    rw [hexp_p, hexp_m]; ring
  have hfψ_cont : Continuous fψ := by
    rw [hfourier_scaled]
    have hcf : Continuous (𝓕 ψC) :=
      VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (by fun_prop)
        (hψC_cont.continuous.integrable_of_hasCompactSupport hψC_supp)
    exact hcf.comp (continuous_id.div_const (2 * Real.pi))
  have hint_pos : MeasureTheory.Integrable
      (fun k : ℝ ↦ Complex.exp (((k * u : ℝ) : ℂ) * Complex.I) * fψ k) :=
    hf_int.mono ((by fun_prop : Continuous fun k : ℝ ↦
      Complex.exp (((k * u : ℝ) : ℂ) * Complex.I)).mul hfψ_cont).aestronglyMeasurable
      (.of_forall fun k ↦ by rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul])
  have hint_neg : MeasureTheory.Integrable
      (fun k : ℝ ↦ Complex.exp (((k * (-u) : ℝ) : ℂ) * Complex.I) * fψ k) :=
    hf_int.mono ((by fun_prop : Continuous fun k : ℝ ↦
      Complex.exp (((k * (-u) : ℝ) : ℂ) * Complex.I)).mul hfψ_cont).aestronglyMeasurable
      (.of_forall fun k ↦ by rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul])
  rw [hcos_id, MeasureTheory.integral_const_mul, MeasureTheory.integral_add hint_pos hint_neg,
    mul_left_comm, mul_add, hpt u, hpt (-u)]

/-- Inverse Fourier transform in $k$ of the distributional slit jump of `phiKernel` at fixed
$\lambda_1 > 1$ against test functions $\psi \in C_c^4(\mathbb{R})$ and
$\chi \in C_c^2((0, \infty))$ (`Section 2.2`, lines 283–293, Eq. `\ref{slitphiB}`):
pairing Eq. `\ref{slitdiagB}`'s prefactor $(2 i \pi^2)^{-1}$ and the $(2\pi)^{-1}$-normalized
Fourier transform yields $\frac{1}{4\pi}$ times the Cartan slice integral over $v \in (v_-, v_+)$.
-/
theorem fourier_inversion_phiKernel_slit_jump (γ lam1 : ℝ) (hγ : 0 < γ) (hlam1 : 1 < lam1)
    {ψ χ : ℝ → ℝ} (hψ_cont : ContDiff ℝ 4 ψ) (hψ_supp : HasCompactSupport ψ)
    (hχ_cont : ContDiff ℝ 2 χ) (hχ_supp : HasCompactSupport χ)
    (hχ_pos : tsupport χ ⊆ Set.Ioi 0) :
    ((1 / (2 * Real.pi ^ 2 * Complex.I) : ℂ) * ((1 / (2 * Real.pi) : ℝ) : ℂ)) *
      ∫ k : ℝ, (-(Filter.limUnder (nhdsWithin (0 : ℝ) (Set.Ioi 0)) fun ε : ℝ ↦
        ∫ v in Set.Ioi (0 : ℝ),
          (phiKernel γ lam1 k ((-v : ℂ) - (ε : ℂ) * Complex.I) -
            phiKernel γ lam1 k ((-v : ℂ) + (ε : ℂ) * Complex.I)) * (χ v : ℂ))) *
        ∫ r : ℝ, Complex.exp (-((k * r : ℝ) : ℂ) * Complex.I) * (ψ r : ℂ) =
      ((1 / (4 * Real.pi) : ℝ) : ℂ) *
        ∫ v in (-slitRootPlus γ lam1)..(-slitRootMinus γ lam1),
          ((γ * v / slitCutSqrt γ lam1 v : ℝ) : ℂ) *
            (((ψ (slitCutSqrt γ lam1 v) + ψ (-slitCutSqrt γ lam1 v)) * deriv (deriv χ) v +
              (deriv (deriv ψ) (slitCutSqrt γ lam1 v) +
                deriv (deriv ψ) (-slitCutSqrt γ lam1 v)) * χ v : ℝ) : ℂ) := by
  let ψC : ℝ → ℂ := fun r ↦ (ψ r : ℂ)
  let χC : ℝ → ℂ := fun v ↦ (χ v : ℂ)
  let d2ψ : ℝ → ℝ := deriv (deriv ψ)
  let d2ψC : ℝ → ℂ := fun r ↦ (d2ψ r : ℂ)
  have hψC_cd4 : ContDiff ℝ 4 ψC := Complex.ofRealCLM.contDiff.comp hψ_cont
  have hψC_cd2 : ContDiff ℝ 2 ψC := hψC_cd4.of_le (by norm_num)
  have hψC_supp : HasCompactSupport ψC := HasCompactSupport.comp_left hψ_supp Complex.ofReal_zero
  have hd2ψ_cd2 : ContDiff ℝ 2 d2ψ := by
    have h1 := ((contDiff_succ_iff_deriv (n := (3 : ℕ))).mp hψ_cont).2.2
    exact ((contDiff_succ_iff_deriv (n := (2 : ℕ))).mp h1).2.2
  have hd2ψ_supp : HasCompactSupport d2ψ := hψ_supp.deriv.deriv
  have hd2ψC_cd2 : ContDiff ℝ 2 d2ψC := Complex.ofRealCLM.contDiff.comp hd2ψ_cd2
  have hd2ψC_supp : HasCompactSupport d2ψC :=
    HasCompactSupport.comp_left hd2ψ_supp Complex.ofReal_zero
  have hχ'_cont : ContDiff ℝ 1 (deriv χ) :=
    ((contDiff_succ_iff_deriv (n := (1 : ℕ))).mp hχ_cont).2.2
  have hχ''_cont : Continuous (deriv (deriv χ)) := hχ'_cont.continuous_deriv (by norm_num)
  have hχC_cd2 : ContDiff ℝ 2 χC := Complex.ofRealCLM.contDiff.comp hχ_cont
  have hχC_supp : HasCompactSupport χC := HasCompactSupport.comp_left hχ_supp Complex.ofReal_zero
  have hχC_pos : tsupport χC ⊆ Set.Ioi 0 :=
    (tsupport_comp_subset Complex.ofReal_zero χ).trans hχ_pos
  have hlim : ∀ k : ℝ,
      (Filter.limUnder (nhdsWithin (0 : ℝ) (Set.Ioi 0)) fun ε : ℝ ↦
        ∫ v in Set.Ioi (0 : ℝ),
          (phiKernel γ lam1 k ((-v : ℂ) - (ε : ℂ) * Complex.I) -
            phiKernel γ lam1 k ((-v : ℂ) + (ε : ℂ) * Complex.I)) * χC v) =
      -Complex.I * ((Real.pi * γ : ℝ) : ℂ) *
        ∫ v in (-slitRootPlus γ lam1)..(-slitRootMinus γ lam1),
          ((v * Real.cos (k * slitCutSqrt γ lam1 v) / slitCutSqrt γ lam1 v : ℝ) : ℂ) *
            (deriv (deriv χC) v - ((k ^ 2 : ℝ) : ℂ) * χC v) :=
    fun k ↦ (tendsto_integral_phiKernel_slit_jump γ lam1 hγ hlam1 k hχC_cd2 hχC_supp
      hχC_pos).limUnder_eq
  have hdχ_eq : ∀ v : ℝ, deriv (deriv χC) v = ((deriv (deriv χ) v : ℝ) : ℂ) := fun v ↦ by
    have h1 : deriv χC = fun w ↦ ((deriv χ w : ℝ) : ℂ) := funext fun w ↦
      ((hχ_cont.differentiable (by norm_num) w).hasDerivAt.ofReal_comp).deriv
    rw [h1]
    exact ((hχ'_cont.differentiable one_ne_zero v).hasDerivAt.ofReal_comp).deriv
  have hdψ_eq : ∀ r : ℝ, deriv (deriv ψC) r = (d2ψ r : ℂ) := fun r ↦ by
    have hψ_cd2 : ContDiff ℝ 2 ψ := hψ_cont.of_le (by norm_num)
    have hψ'_cd1 : ContDiff ℝ 1 (deriv ψ) :=
      ((contDiff_succ_iff_deriv (n := (1 : ℕ))).mp hψ_cd2).2.2
    have h1 : deriv ψC = fun w ↦ ((deriv ψ w : ℝ) : ℂ) := funext fun w ↦
      ((hψ_cd2.differentiable (by norm_num) w).hasDerivAt.ofReal_comp).deriv
    rw [h1]
    exact ((hψ'_cd1.differentiable one_ne_zero r).hasDerivAt.ofReal_comp).deriv
  let fψ : ℝ → ℂ := fun k ↦ ∫ r : ℝ, Complex.exp (-((k * r : ℝ) : ℂ) * Complex.I) * ψC r
  let fψ2 : ℝ → ℂ := fun k ↦ ∫ r : ℝ, Complex.exp (-((k * r : ℝ) : ℂ) * Complex.I) * d2ψC r
  have hIBP_ψ : ∀ k : ℝ, -((k ^ 2 : ℝ) : ℂ) * fψ k = fψ2 k := fun k ↦ by
    have heq := fourier_exp_second_deriv_eq hψC_cd2 hψC_supp k
    rw [show deriv (deriv ψC) = d2ψC from funext hdψ_eq] at heq
    exact heq.symm
  obtain ⟨hfψ_int, _⟩ := integrable_fourier_exp_of_contDiff_two hψC_cd2 hψC_supp
  obtain ⟨hfψ2_int, _⟩ := integrable_fourier_exp_of_contDiff_two hd2ψC_cd2 hd2ψC_supp
  let v_m : ℝ := -slitRootPlus γ lam1
  let v_p : ℝ := -slitRootMinus γ lam1
  have hlt_v : v_m < v_p := by
    dsimp [v_m, v_p]; linarith [(slitRootMinus_lt_slitRootPlus hγ hlam1).1]
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hk_pull :
      ((1 / (2 * Real.pi ^ 2 * Complex.I) : ℂ) * ((1 / (2 * Real.pi) : ℝ) : ℂ)) *
        ∫ k : ℝ, (-(Filter.limUnder (nhdsWithin (0 : ℝ) (Set.Ioi 0)) fun ε : ℝ ↦
          ∫ v in Set.Ioi (0 : ℝ),
            (phiKernel γ lam1 k ((-v : ℂ) - (ε : ℂ) * Complex.I) -
              phiKernel γ lam1 k ((-v : ℂ) + (ε : ℂ) * Complex.I)) * χC v)) * fψ k =
      ((γ / (4 * Real.pi ^ 2) : ℝ) : ℂ) *
        ∫ k : ℝ, ∫ v in v_m..v_p,
          ((v * Real.cos (k * slitCutSqrt γ lam1 v) / slitCutSqrt γ lam1 v : ℝ) : ℂ) *
            (((deriv (deriv χ) v : ℝ) : ℂ) * fψ k + (χ v : ℂ) * fψ2 k) := by
    have hrew : (fun k : ℝ ↦
        (-(Filter.limUnder (nhdsWithin (0 : ℝ) (Set.Ioi 0)) fun ε : ℝ ↦
          ∫ v in Set.Ioi (0 : ℝ),
            (phiKernel γ lam1 k ((-v : ℂ) - (ε : ℂ) * Complex.I) -
              phiKernel γ lam1 k ((-v : ℂ) + (ε : ℂ) * Complex.I)) * χC v)) * fψ k) =
        fun k : ℝ ↦ (Complex.I * ((Real.pi * γ : ℝ) : ℂ)) *
          ∫ v in v_m..v_p,
            ((v * Real.cos (k * slitCutSqrt γ lam1 v) / slitCutSqrt γ lam1 v : ℝ) : ℂ) *
              (((deriv (deriv χ) v : ℝ) : ℂ) * fψ k + (χ v : ℂ) * fψ2 k) := by
      ext k
      rw [hlim k]
      rw [show -(-Complex.I * ((Real.pi * γ : ℝ) : ℂ) *
          ∫ v in -slitRootPlus γ lam1..-slitRootMinus γ lam1,
            ((v * Real.cos (k * slitCutSqrt γ lam1 v) / slitCutSqrt γ lam1 v : ℝ) : ℂ) *
              (deriv (deriv χC) v - ((k ^ 2 : ℝ) : ℂ) * χC v)) * fψ k =
          (Complex.I * ((Real.pi * γ : ℝ) : ℂ)) *
            ((∫ v in v_m..v_p,
              ((v * Real.cos (k * slitCutSqrt γ lam1 v) / slitCutSqrt γ lam1 v : ℝ) : ℂ) *
                (deriv (deriv χC) v - ((k ^ 2 : ℝ) : ℂ) * χC v)) * fψ k) by
        dsimp only [v_m, v_p]; ring,
        ← intervalIntegral.integral_mul_const]
      congr 1
      refine intervalIntegral.integral_congr fun v _ ↦ ?_
      rw [hdχ_eq v]
      have hk2 := hIBP_ψ k
      calc ((v * Real.cos (k * slitCutSqrt γ lam1 v) / slitCutSqrt γ lam1 v : ℝ) : ℂ) *
            (((deriv (deriv χ) v : ℝ) : ℂ) - ((k ^ 2 : ℝ) : ℂ) * (χ v : ℂ)) * fψ k
          = ((v * Real.cos (k * slitCutSqrt γ lam1 v) / slitCutSqrt γ lam1 v : ℝ) : ℂ) *
              (((deriv (deriv χ) v : ℝ) : ℂ) * fψ k +
                (χ v : ℂ) * (-((k ^ 2 : ℝ) : ℂ) * fψ k)) := by
            ring
        _ = _ := by rw [hk2]
    rw [hrew, MeasureTheory.integral_const_mul, ← mul_assoc]
    congr 1
    push_cast
    field_simp [hpi_ne, Complex.I_ne_zero]
    ring
  rw [hk_pull]
  have hs_cont : Continuous (slitCutSqrt γ lam1) := by
    rw [show slitCutSqrt γ lam1 = fun w ↦ Real.sqrt (2 * γ * lam1 * w - w ^ 2 - γ ^ 2) from
      funext (slitCutSqrt_def γ lam1)]
    fun_prop
  let wv : ℝ → ℝ := fun v ↦ v / slitCutSqrt γ lam1 v
  have hwv_int : IntervalIntegrable wv MeasureTheory.volume v_m v_p := by
    set d : ℝ := v_p - v_m
    have hd_pos : 0 < d := sub_pos.mpr hlt_v
    have h1 := intervalIntegrable_abs_sub_rpow_inv (by norm_num : (-1 : ℝ) < -1 / 2) v_m v_m v_p
    have h2 := intervalIntegrable_abs_sub_rpow_inv (by norm_num : (-1 : ℝ) < -1 / 2) v_p v_m v_p
    have hdom : IntervalIntegrable
        (fun v : ℝ ↦ (v_p * (Real.sqrt (d / 2))⁻¹) *
          (|v - v_m| ^ (-1 / 2 : ℝ) + |v - v_p| ^ (-1 / 2 : ℝ)))
        MeasureTheory.volume v_m v_p := (h1.add h2).const_mul _
    have hmeas : MeasureTheory.AEStronglyMeasurable wv
        (MeasureTheory.volume.restrict (Set.uIoc v_m v_p)) := by
      have hm : Measurable wv := measurable_id.div hs_cont.measurable
      exact hm.aestronglyMeasurable
    refine hdom.mono_fun hmeas ?_
    rw [Filter.EventuallyLE, MeasureTheory.ae_restrict_iff' measurableSet_uIoc,
      Set.uIoc_of_le hlt_v.le]
    refine Filter.Eventually.of_forall fun v hv ↦ ?_
    rcases eq_or_ne v v_p with rfl | hvp
    · have hs0 : slitCutSqrt γ lam1 v_p = 0 := by
        rw [slitCutSqrt_def]
        have hfac : 2 * γ * lam1 * v_p - v_p ^ 2 - γ ^ 2 = -((v_p - v_m) * (v_p - v_p)) := by
          have h := slitRoot_factorization_real γ lam1 hlam1.le (-v_p)
          dsimp [v_m, v_p]; nlinarith
        rw [hfac, sub_self, mul_zero, neg_zero, Real.sqrt_zero]
      simp only [wv, hs0, div_zero, Real.norm_eq_abs, abs_zero]
      positivity
    · have hv_mem : v ∈ Set.Ioo v_m v_p := ⟨hv.1, lt_of_le_of_ne hv.2 hvp⟩
      have hq_pos : 0 < 2 * γ * lam1 * v - v ^ 2 - γ ^ 2 :=
        (slitCut_quad_pos_iff_mem_Ioo hγ hlam1.le).mpr hv_mem
      have hm_pos : 0 < v_m := by
        dsimp [v_m]; linarith [(slitRootMinus_lt_slitRootPlus hγ hlam1).2]
      have hv_pos : 0 < v := hm_pos.trans hv.1
      have hv_p_pos : 0 < v_p := hm_pos.trans hlt_v
      have hs_sq : slitCutSqrt γ lam1 v = Real.sqrt (|v - v_m| * |v - v_p|) := by
        rw [slitCutSqrt_def]
        have hfac : 2 * γ * lam1 * v - v ^ 2 - γ ^ 2 = (v - v_m) * (v_p - v) := by
          have h := slitRoot_factorization_real γ lam1 hlam1.le (-v)
          dsimp [v_m, v_p]; nlinarith
        rw [hfac, abs_of_pos (sub_pos.mpr hv_mem.1), ← abs_of_pos (sub_pos.mpr hv_mem.2),
          abs_sub_comm v_p v]
      dsimp only [wv]
      rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity), abs_div, abs_of_pos hv_pos,
        hs_sq, abs_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_mul (abs_nonneg _), div_eq_mul_inv,
        mul_inv]
      have hs_inv : (Real.sqrt |v - v_m|)⁻¹ * (Real.sqrt |v - v_p|)⁻¹ ≤
          (Real.sqrt (d / 2))⁻¹ * (|v - v_m| ^ (-1 / 2 : ℝ) + |v - v_p| ^ (-1 / 2 : ℝ)) := by
        have hrpow_m : (Real.sqrt |v - v_m|)⁻¹ = |v - v_m| ^ (-1 / 2 : ℝ) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (abs_nonneg _)]; congr 1; norm_num
        have hrpow_p : (Real.sqrt |v - v_p|)⁻¹ = |v - v_p| ^ (-1 / 2 : ℝ) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (abs_nonneg _)]; congr 1; norm_num
        have htri : d ≤ |v - v_m| + |v - v_p| := by
          dsimp [d]; rw [abs_of_pos (sub_pos.mpr hv_mem.1), abs_sub_comm v v_p,
            abs_of_pos (sub_pos.mpr hv_mem.2)]
          linarith
        rcases le_total (d / 2) |v - v_p| with hbig | hbig
        · calc (Real.sqrt |v - v_m|)⁻¹ * (Real.sqrt |v - v_p|)⁻¹
              ≤ (Real.sqrt |v - v_m|)⁻¹ * (Real.sqrt (d / 2))⁻¹ :=
                mul_le_mul_of_nonneg_left (inv_anti₀ (Real.sqrt_pos.mpr (by positivity))
                  (Real.sqrt_le_sqrt hbig)) (inv_nonneg.mpr (Real.sqrt_nonneg _))
            _ = (Real.sqrt (d / 2))⁻¹ * |v - v_m| ^ (-1 / 2 : ℝ) := by rw [hrpow_m, mul_comm]
            _ ≤ (Real.sqrt (d / 2))⁻¹ *
                  (|v - v_m| ^ (-1 / 2 : ℝ) + |v - v_p| ^ (-1 / 2 : ℝ)) :=
                mul_le_mul_of_nonneg_left
                  (le_add_of_nonneg_right (Real.rpow_nonneg (abs_nonneg _) _)) (by positivity)
        · calc (Real.sqrt |v - v_m|)⁻¹ * (Real.sqrt |v - v_p|)⁻¹
              ≤ (Real.sqrt (d / 2))⁻¹ * (Real.sqrt |v - v_p|)⁻¹ :=
                mul_le_mul_of_nonneg_right (inv_anti₀ (Real.sqrt_pos.mpr (by positivity))
                  (Real.sqrt_le_sqrt (by linarith))) (inv_nonneg.mpr (Real.sqrt_nonneg _))
            _ = (Real.sqrt (d / 2))⁻¹ * |v - v_p| ^ (-1 / 2 : ℝ) := by rw [hrpow_p]
            _ ≤ (Real.sqrt (d / 2))⁻¹ *
                  (|v - v_m| ^ (-1 / 2 : ℝ) + |v - v_p| ^ (-1 / 2 : ℝ)) :=
                mul_le_mul_of_nonneg_left
                  (le_add_of_nonneg_left (Real.rpow_nonneg (abs_nonneg _) _)) (by positivity)
      exact (mul_le_mul hv.2 hs_inv (by positivity) (by positivity)).trans_eq (by ring)
  have hwv_pos_int : MeasureTheory.Integrable (fun v : ℝ ↦ |wv v|)
      (MeasureTheory.volume.restrict (Set.uIoc v_m v_p)) := by
    rw [Set.uIoc_of_le hlt_v.le]
    exact hwv_int.1.norm
  obtain ⟨Cχ0, hCχ0⟩ := hχ_cont.continuous.bounded_above_of_compact_support hχ_supp
  obtain ⟨Cχ2, hCχ2⟩ := hχ''_cont.bounded_above_of_compact_support hχ_supp.deriv.deriv
  set Mχ0 : ℝ := max Cχ0 0
  set Mχ2 : ℝ := max Cχ2 0
  have hfψ_cont : Continuous fψ := by
    have heq : fψ = fun k ↦ 𝓕 ψC (k / (2 * Real.pi)) := by
      ext k; dsimp [fψ]; rw [Real.fourier_real_eq_integral_exp_smul]
      refine MeasureTheory.integral_congr_ae (.of_forall fun r ↦ ?_)
      dsimp only; rw [smul_eq_mul]; congr 2; push_cast
      field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]
    rw [heq]
    have hcf : Continuous (𝓕 ψC) := VectorFourier.fourierIntegral_continuous
      Real.continuous_fourierChar (by fun_prop)
      (hψC_cd2.continuous.integrable_of_hasCompactSupport hψC_supp)
    exact hcf.comp (continuous_id.div_const (2 * Real.pi))
  have hfψ2_cont : Continuous fψ2 := by
    have heq : fψ2 = fun k ↦ 𝓕 d2ψC (k / (2 * Real.pi)) := by
      ext k; dsimp [fψ2]; rw [Real.fourier_real_eq_integral_exp_smul]
      refine MeasureTheory.integral_congr_ae (.of_forall fun r ↦ ?_)
      dsimp only; rw [smul_eq_mul]; congr 2; push_cast
      field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]
    rw [heq]
    have hcf : Continuous (𝓕 d2ψC) := VectorFourier.fourierIntegral_continuous
      Real.continuous_fourierChar (by fun_prop)
      (hd2ψC_cd2.continuous.integrable_of_hasCompactSupport hd2ψC_supp)
    exact hcf.comp (continuous_id.div_const (2 * Real.pi))
  let Fkv : ℝ → ℝ → ℂ := fun k v ↦
    ((v * Real.cos (k * slitCutSqrt γ lam1 v) / slitCutSqrt γ lam1 v : ℝ) : ℂ) *
      (((deriv (deriv χ) v : ℝ) : ℂ) * fψ k + (χ v : ℂ) * fψ2 k)
  have hFkv_int : MeasureTheory.Integrable (Function.uncurry Fkv)
      (MeasureTheory.volume.prod (MeasureTheory.volume.restrict (Set.uIoc v_m v_p))) := by
    let boundProd : ℝ × ℝ → ℝ := fun p ↦
      |wv p.2| * (Mχ2 * ‖fψ p.1‖ + Mχ0 * ‖fψ2 p.1‖)
    have hprod_int : MeasureTheory.Integrable boundProd
        (MeasureTheory.volume.prod (MeasureTheory.volume.restrict (Set.uIoc v_m v_p))) := by
      have hfk : MeasureTheory.Integrable
          (fun k : ℝ ↦ Mχ2 * ‖fψ k‖ + Mχ0 * ‖fψ2 k‖) :=
        (hfψ_int.norm.const_mul Mχ2).add (hfψ2_int.norm.const_mul Mχ0)
      exact (hfk.mul_prod hwv_pos_int).congr (.of_forall fun p ↦ by dsimp [boundProd]; ring)
    have hF_meas : MeasureTheory.AEStronglyMeasurable (Function.uncurry Fkv)
        (MeasureTheory.volume.prod (MeasureTheory.volume.restrict (Set.uIoc v_m v_p))) := by
      have hm_s : Measurable (fun p : ℝ × ℝ ↦ slitCutSqrt γ lam1 p.2) :=
        (hs_cont.comp continuous_snd).measurable
      have hm_cos : Measurable (fun p : ℝ × ℝ ↦ Real.cos (p.1 * slitCutSqrt γ lam1 p.2)) :=
        (Real.continuous_cos.measurable.comp (measurable_fst.mul hm_s))
      have hm_ker : Measurable (fun p : ℝ × ℝ ↦
          ((p.2 * Real.cos (p.1 * slitCutSqrt γ lam1 p.2) /
            slitCutSqrt γ lam1 p.2 : ℝ) : ℂ)) :=
        Complex.continuous_ofReal.measurable.comp ((measurable_snd.mul hm_cos).div hm_s)
      have hm_rhs : Measurable (fun p : ℝ × ℝ ↦
          ((deriv (deriv χ) p.2 : ℝ) : ℂ) * fψ p.1 + (χ p.2 : ℂ) * fψ2 p.1) :=
        ((Complex.continuous_ofReal.comp hχ''_cont).comp continuous_snd).measurable.mul
            (hfψ_cont.comp continuous_fst).measurable |>.add
          (((Complex.continuous_ofReal.comp hχ_cont.continuous).comp continuous_snd).measurable.mul
            (hfψ2_cont.comp continuous_fst).measurable)
      exact (hm_ker.mul hm_rhs).aestronglyMeasurable
    refine hprod_int.mono' hF_meas (.of_forall fun p ↦ ?_)
    dsimp only [Function.uncurry, Fkv, boundProd, wv]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      show p.2 * Real.cos (p.1 * slitCutSqrt γ lam1 p.2) / slitCutSqrt γ lam1 p.2 =
        (p.2 / slitCutSqrt γ lam1 p.2) * Real.cos (p.1 * slitCutSqrt γ lam1 p.2) by ring,
      abs_mul]
    have hcos_bd : |Real.cos (p.1 * slitCutSqrt γ lam1 p.2)| ≤ 1 := Real.abs_cos_le_one _
    have hnorm_sum : ‖((deriv (deriv χ) p.2 : ℝ) : ℂ) * fψ p.1 + (χ p.2 : ℂ) * fψ2 p.1‖ ≤
        Mχ2 * ‖fψ p.1‖ + Mχ0 * ‖fψ2 p.1‖ := by
      calc ‖((deriv (deriv χ) p.2 : ℝ) : ℂ) * fψ p.1 + (χ p.2 : ℂ) * fψ2 p.1‖
          ≤ ‖((deriv (deriv χ) p.2 : ℝ) : ℂ) * fψ p.1‖ + ‖(χ p.2 : ℂ) * fψ2 p.1‖ :=
            norm_add_le _ _
        _ = ‖deriv (deriv χ) p.2‖ * ‖fψ p.1‖ + ‖χ p.2‖ * ‖fψ2 p.1‖ := by
            rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real]
        _ ≤ Mχ2 * ‖fψ p.1‖ + Mχ0 * ‖fψ2 p.1‖ :=
            add_le_add
              (mul_le_mul_of_nonneg_right ((hCχ2 p.2).trans (le_max_left _ _)) (norm_nonneg _))
              (mul_le_mul_of_nonneg_right ((hCχ0 p.2).trans (le_max_left _ _)) (norm_nonneg _))
    calc |p.2 / slitCutSqrt γ lam1 p.2| * |Real.cos (p.1 * slitCutSqrt γ lam1 p.2)| *
          ‖((deriv (deriv χ) p.2 : ℝ) : ℂ) * fψ p.1 + (χ p.2 : ℂ) * fψ2 p.1‖
        ≤ (|p.2 / slitCutSqrt γ lam1 p.2| * 1) * (Mχ2 * ‖fψ p.1‖ + Mχ0 * ‖fψ2 p.1‖) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hcos_bd (abs_nonneg _)) hnorm_sum
            (norm_nonneg _) (by positivity)
      _ = |p.2 / slitCutSqrt γ lam1 p.2| * (Mχ2 * ‖fψ p.1‖ + Mχ0 * ‖fψ2 p.1‖) := by ring
  have hswap : (∫ k : ℝ, ∫ v in v_m..v_p, Fkv k v) =
      ∫ v in v_m..v_p, ∫ k : ℝ, Fkv k v := by
    simp_rw [intervalIntegral.integral_of_le hlt_v.le, ← Set.uIoc_of_le hlt_v.le]
    exact MeasureTheory.integral_integral_swap hFkv_int
  have hinner : ∀ v : ℝ, (∫ k : ℝ, Fkv k v) =
      ((v / slitCutSqrt γ lam1 v : ℝ) : ℂ) * ((Real.pi : ℂ) *
        (((ψ (slitCutSqrt γ lam1 v) + ψ (-slitCutSqrt γ lam1 v)) * deriv (deriv χ) v +
          (d2ψ (slitCutSqrt γ lam1 v) + d2ψ (-slitCutSqrt γ lam1 v)) * χ v : ℝ) : ℂ)) := by
    intro v
    set s : ℝ := slitCutSqrt γ lam1 v
    have hsplit : (fun k : ℝ ↦ Fkv k v) = fun k ↦
        ((v / s : ℝ) : ℂ) *
          ((((deriv (deriv χ) v : ℝ) : ℂ) * ((Real.cos (k * s) : ℂ) * fψ k)) +
            ((χ v : ℂ) * ((Real.cos (k * s) : ℂ) * fψ2 k))) := by
      ext k; dsimp [Fkv, s]; push_cast; ring
    have hint_k1 : MeasureTheory.Integrable (fun k : ℝ ↦ (Real.cos (k * s) : ℂ) * fψ k) :=
      hfψ_int.mono ((Complex.continuous_ofReal.comp (Real.continuous_cos.comp
        (continuous_id.mul continuous_const))).mul hfψ_cont).aestronglyMeasurable
        (.of_forall fun k ↦ by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          exact mul_le_of_le_one_left (norm_nonneg _) (Real.abs_cos_le_one _))
    have hint_k2 : MeasureTheory.Integrable (fun k : ℝ ↦ (Real.cos (k * s) : ℂ) * fψ2 k) :=
      hfψ2_int.mono ((Complex.continuous_ofReal.comp (Real.continuous_cos.comp
        (continuous_id.mul continuous_const))).mul hfψ2_cont).aestronglyMeasurable
        (.of_forall fun k ↦ by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          exact mul_le_of_le_one_left (norm_nonneg _) (Real.abs_cos_le_one _))
    rw [hsplit, MeasureTheory.integral_const_mul,
      MeasureTheory.integral_add (hint_k1.const_mul _) (hint_k2.const_mul _),
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
    have hcos1 := fourier_inversion_cos_real (hψ_cont.of_le (by norm_num)) hψ_supp s
    have hcos2 := fourier_inversion_cos_real hd2ψ_cd2 hd2ψ_supp s
    have he1 : (∫ k : ℝ, (Real.cos (k * s) : ℂ) * fψ k) =
        (Real.pi : ℂ) * ((ψ s : ℂ) + (ψ (-s) : ℂ)) := by
      have hm := congrArg (fun z : ℂ ↦ ((2 * Real.pi : ℝ) : ℂ) * z) hcos1
      dsimp only [fψ, ψC] at hm ⊢
      rw [← mul_assoc, ← Complex.ofReal_mul,
        mul_one_div_cancel (by positivity : (2 * Real.pi : ℝ) ≠ 0), Complex.ofReal_one,
        one_mul] at hm
      rw [hm]; push_cast; ring
    have he2 : (∫ k : ℝ, (Real.cos (k * s) : ℂ) * fψ2 k) =
        (Real.pi : ℂ) * ((d2ψ s : ℂ) + (d2ψ (-s) : ℂ)) := by
      have hm := congrArg (fun z : ℂ ↦ ((2 * Real.pi : ℝ) : ℂ) * z) hcos2
      dsimp only [fψ2, d2ψC] at hm ⊢
      rw [← mul_assoc, ← Complex.ofReal_mul,
        mul_one_div_cancel (by positivity : (2 * Real.pi : ℝ) ≠ 0), Complex.ofReal_one,
        one_mul] at hm
      rw [hm]; push_cast; ring
    rw [he1, he2]
    push_cast; ring
  change ((γ / (4 * Real.pi ^ 2) : ℝ) : ℂ) * ∫ k : ℝ, ∫ v in v_m..v_p, Fkv k v = _
  rw [hswap]
  simp_rw [hinner]
  dsimp only [v_m, v_p, d2ψ]
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun v _ ↦ ?_
  push_cast
  field_simp [hpi_ne]

end

end Papers.arxiv_2308_05682
