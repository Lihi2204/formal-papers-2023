module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bartosz Bieganowski, Tomasz Cieślak, Jakub
   Siemianowski, "Time-zero limits of Kaden's spirals and 2D Euler", arXiv:2305.15356,
   https://arxiv.org/abs/2305.15356. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_15356.SlitEulerLemma

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Counterexample for the Slit Momentum Flux Formula

Explicit steady vortex-sheet counterexample demonstrating that the slit boundary integral printed
in Lemma 2.1 (`\label{lemat}`, `\eqref{zlematu}`) of Bieganowski–Cieślak–Siemianowski
(`arXiv:2305.15356`) disagrees with the convective weak pairing
$\int_{\mathbb{R}^2} \sum_{i,j=1}^2 v_i v_j \partial_i \phi_j\,dx$ for a smooth compactly
supported divergence-free test vector field $\phi = \nabla^\perp \chi$.

## Source correspondence

* Section 2, Lemma 2.1 (`\label{lemat}`, `\eqref{zlematu}`):
  `slit_convectiveWeakPairing_paper_sign_counterexample`.

## Formalization notes

Using the holomorphic square-root vortex sheet $v(z) = 1 - i \overline{(-z)^{1/2}}$ on
$\mathbb{C} \setminus [0, \infty)$ with traces $v^\pm(s) = (1 \pm \sqrt{s}, 0)$ and a radial bump
test field $\phi = \nabla^\perp \chi$ supported in $B((2, 0), 1/2)$, the printed formula in
`\eqref{zlematu}` evaluates to $0$ (since $\phi_1(s, 0) = 0$ and $v^+_2(s) = 0$), whereas the
true convective weak pairing equals $-\int_1^3 s^{-1/2} \chi(s, 0)\,ds < 0$
(see `README.md` `## Formalization Notes`).
-/

public section

noncomputable section

namespace Papers.arxiv_2305_15356

open Complex Filter MeasureTheory Metric Set TopologicalSpace Topology
open scoped ContDiff Distributions Gradient InnerProductSpace Interval Real ENNReal

/-- Explicit steady slit vortex sheet `(v, vPlus, vMinus)` satisfying
`SlitVortexSheet v vPlus vMinus` and divergence-free test vector field
$\phi \in \mathcal{D}(\mathbb{R}^2, \mathbb{R}^2)$ for which the convective weak pairing
$\int_{\mathbb{R}^2} \sum_{i,j=1}^2 v_i v_j \partial_i \phi_j\,dx$ disagrees with the limit as
$r \to 0^+$ of the slit-flux expression using $+\phi_1$ instead of $+\phi_2$ in the Bernoulli jump
term and $+\langle \phi, v^+ - v^- \rangle v_2^+$ instead of
$-\langle \phi, v^+ - v^- \rangle v_2^+$. -/
theorem slit_convectiveWeakPairing_paper_sign_counterexample :
    ∃ (v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (vPlus vMinus : ℝ → EuclideanSpace ℝ (Fin 2))
      (φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin 2))), EuclideanSpace ℝ (Fin 2))),
      SlitVortexSheet v vPlus vMinus ∧
      (∀ x, TauCeti.PDE.pointwiseDiv
        (φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) x = 0) ∧
      ∀ L : ℝ,
        Tendsto (fun r : ℝ ↦
            circleMomentumFlux v (φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) r +
              ∫ s in Ioi r,
                ((1 / 2) * (‖vPlus s‖ ^ 2 - ‖vMinus s‖ ^ 2) *
                    (φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) !₂[s, 0] 0 +
                  ⟪(φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) !₂[s, 0],
                    vPlus s - vMinus s⟫_ℝ * vPlus s 1))
          (𝓝[>] 0) (𝓝 L) →
        convectiveWeakPairing v φ ≠ L := by
  let center : EuclideanSpace ℝ (Fin 2) := !₂[(2 : ℝ), 0]
  let χ1 : ContDiffBump (2 : ℝ) := ⟨1 / 4, 1 / 3, by norm_num, by norm_num⟩
  let χ2 : ContDiffBump (0 : ℝ) := ⟨1 / 4, 1 / 3, by norm_num, by norm_num⟩
  have hχ_supp : Function.support (fun x : EuclideanSpace ℝ (Fin 2) ↦ χ1 (x 0) * χ2 (x 1)) ⊆
      Metric.closedBall center (2 / 3) := by
    intro x hx
    rw [Function.mem_support, mul_ne_zero_iff] at hx
    have hx0 : x 0 ∈ Function.support (χ1 : ℝ → ℝ) := hx.1
    have hx1 : x 1 ∈ Function.support (χ2 : ℝ → ℝ) := hx.2
    rw [χ1.support_eq, Metric.mem_ball, Real.dist_eq] at hx0
    rw [χ2.support_eq, Metric.mem_ball, Real.dist_eq, sub_zero] at hx1
    dsimp [χ1, χ2] at hx0 hx1
    rw [Metric.mem_closedBall, dist_eq_norm]
    calc ‖x - center‖ ≤ |(x - center) 0| + |(x - center) 1| := by
          rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), EuclideanSpace.real_norm_sq_eq,
            Fin.sum_univ_two]
          nlinarith [sq_abs ((x - center) 0), sq_abs ((x - center) 1),
            abs_nonneg ((x - center) 0), abs_nonneg ((x - center) 1)]
      _ = |x 0 - 2| + |x 1| := by simp [center]
      _ ≤ 2 / 3 := by linarith
  let χ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin 2))), ℝ) :=
    ⟨fun x ↦ χ1 (x 0) * χ2 (x 1),
      (χ1.contDiff.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff).mul
        (χ2.contDiff.comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff),
      HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall center (2 / 3))
        hχ_supp,
      fun _ _ ↦ trivial⟩
  let φ := perpGrad2DTestField χ
  have hφ_div : ∀ x, TauCeti.PDE.pointwiseDiv
      (φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) x = 0 :=
    pointwiseDiv_perpGrad2DTestField_eq_zero χ
  have hφ_supp_sub : Function.support
      (φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) ⊆
      Metric.closedBall center (2 / 3) := by
    intro x hx
    have hx' : x ∈ Function.support
        (TauCeti.PDE.perpGrad2D (χ : EuclideanSpace ℝ (Fin 2) → ℝ)) := by
      simpa [φ, perpGrad2DTestField_apply] using hx
    have hts := support_perpGrad2D_subset (χ : EuclideanSpace ℝ (Fin 2) → ℝ) hx'
    exact closure_minimal hχ_supp Metric.isClosed_closedBall hts
  -- Construct the explicit square-root slit vortex sheet
  let g : ℂ → ℂ := fun z ↦ 1 + Complex.I * Complex.exp ((1 / 2 : ℂ) * Complex.log (-z))
  let v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun x ↦ ofComplex (star (g (toComplex x)))
  let vPlus : ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦ !₂[1 + Real.sqrt s, 0]
  let vMinus : ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦ !₂[1 - Real.sqrt s, 0]
  have hneg_mem_slitPlane : ∀ {z : ℂ}, z ∈ halfLineSlitCᶜ → -z ∈ Complex.slitPlane := by
    intro z hz
    rw [Complex.mem_slitPlane_iff]
    by_cases him : z.im = 0
    · left
      have hre : ¬(0 ≤ z.re) := fun hle ↦ hz (mem_halfLineSlitC_iff.mpr ⟨hle, him⟩)
      simp [lt_of_not_ge hre]
    · right
      simp [him]
  have hg_cd : ContDiffOn ℝ ⊤ g halfLineSlitCᶜ := by
    have hdiff_log_on : DifferentiableOn ℂ Complex.log Complex.slitPlane :=
      fun z hz ↦ (Complex.differentiableAt_log hz).differentiableWithinAt
    have hlog_cd : ContDiffOn ℝ ⊤ Complex.log Complex.slitPlane :=
      ContDiffOn.restrict_scalars ℝ
        ((hdiff_log_on.analyticOnNhd Complex.isOpen_slitPlane).contDiffOn
          Complex.isOpen_slitPlane.uniqueDiffOn)
    have hneg_cd : ContDiffOn ℝ ⊤ (fun z : ℂ ↦ -z) halfLineSlitCᶜ :=
      contDiff_neg.contDiffOn
    have hcomp : ContDiffOn ℝ ⊤ (fun z : ℂ ↦ Complex.log (-z)) halfLineSlitCᶜ :=
      hlog_cd.comp hneg_cd (fun _ hz ↦ hneg_mem_slitPlane hz)
    exact contDiffOn_const.add
      (contDiffOn_const.mul (Complex.contDiff_exp.comp_contDiffOn (contDiffOn_const.mul hcomp)))
  have hv_smooth : ContDiffOn ℝ ⊤ v halfLineSlitᶜ := by
    let toC : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).smulRight 1 +
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).smulRight Complex.I
    have htoC : ∀ x, toC x = toComplex x := fun x ↦ by
      apply Complex.ext <;> simp [toC]
    let fromC : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      Complex.reCLM.smulRight (EuclideanSpace.single 0 1) -
        Complex.imCLM.smulRight (EuclideanSpace.single 1 1)
    have hfromC : ∀ w, fromC w = ofComplex (star w) := fun w ↦ by
      apply euclideanFinTwo_ext <;> simp [fromC]
    have heq : v = fun x ↦ fromC (g (toC x)) := by
      ext x; simp [v, htoC, hfromC]
    rw [heq]
    exact fromC.contDiff.comp_contDiffOn (hg_cd.comp toC.contDiff.contDiffOn
      (fun x hx ↦ by rw [htoC]; exact mt toComplex_mem_halfLineSlitC_iff.mp hx))
  have hv_dc : ∀ x ∈ halfLineSlitᶜ, TauCeti.PDE.pointwiseDiv v x = 0 ∧ planarCurl2D v x = 0 := by
    intro x hx
    have hdiff_log : DifferentiableAt ℂ Complex.log (-toComplex x) :=
      Complex.differentiableAt_log (hneg_mem_slitPlane (mt toComplex_mem_halfLineSlitC_iff.mp hx))
    have hdiff_g : DifferentiableAt ℂ g (toComplex x) :=
      ((hdiff_log.comp (toComplex x) (differentiable_id.neg _)).const_mul _).cexp.const_mul _
        |>.const_add _
    have hg_hasDeriv : HasDerivAt g (deriv g (toComplex x)) (toComplex x) := hdiff_g.hasDerivAt
    let toC : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).smulRight 1 +
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).smulRight Complex.I
    have htoC : ∀ y, toC y = toComplex y := fun y ↦ by
      apply Complex.ext <;> simp [toC]
    let fromC : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      Complex.reCLM.smulRight (EuclideanSpace.single 0 1) -
        Complex.imCLM.smulRight (EuclideanSpace.single 1 1)
    have hfromC : ∀ w, fromC w = ofComplex (star w) := fun w ↦ by
      apply euclideanFinTwo_ext <;> simp [fromC]
    have hv_fderiv : ∀ u : EuclideanSpace ℝ (Fin 2),
        fderiv ℝ v x u = fromC (deriv g (toComplex x) * toC u) := by
      intro u
      have hv_eq : v = fromC ∘ g ∘ toC := by
        ext y; simp [v, htoC, hfromC]
      have hd1 : HasFDerivAt g (deriv g (toComplex x) • ContinuousLinearMap.id ℝ ℂ) (toC x) := by
        rw [htoC]
        convert hg_hasDeriv.hasFDerivAt.restrictScalars ℝ using 1
        ext w
        simp [mul_comm]
      have hd12 : HasFDerivAt (g ∘ ⇑toC)
          ((deriv g (toComplex x) • ContinuousLinearMap.id ℝ ℂ).comp toC) x :=
        hd1.comp x toC.hasFDerivAt
      have htot := fromC.hasFDerivAt.comp x hd12
      rw [hv_eq, htot.fderiv]
      simp [smul_eq_mul]
    have htoC0 : toC (EuclideanSpace.single 0 1) = 1 := by
      apply Complex.ext <;> simp [toC]
    have htoC1 : toC (EuclideanSpace.single 1 1) = Complex.I := by
      apply Complex.ext <;> simp [toC]
    change TauCeti.PDE.pointwiseDiv v x = 0 ∧ TauCeti.PDE.scalarCurl2D v x = 0
    rw [TauCeti.PDE.pointwiseDiv_euclideanFinTwo_eq, TauCeti.PDE.scalarCurl2D_def,
      hv_fderiv, hv_fderiv, htoC0, htoC1]
    simp only [fromC, sub_apply, ContinuousLinearMap.smulRight_apply,
      Complex.reCLM_apply, Complex.imCLM_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
      mul_one, Complex.mul_re, Complex.I_re, mul_zero, Complex.I_im, zero_sub,
      Complex.mul_im, add_zero]
    constructor <;> simp
  have hv_upper : ContinuousOn (upperSlitExt v vPlus) {x | 0 < x 0 ∧ 0 ≤ x 1} := by
    intro x hx
    by_cases hx1 : x 1 = 0
    · have hxeq : x = !₂[x 0, 0] := euclideanFinTwo_ext rfl hx1
      rw [hxeq, ContinuousWithinAt, upperSlitExt_of_zero rfl]
      have h_split : 𝓝[{y : EuclideanSpace ℝ (Fin 2) | 0 < y 0 ∧ 0 ≤ y 1}] (!₂[x 0, 0]) =
          𝓝[{y : EuclideanSpace ℝ (Fin 2) | 0 < y 0 ∧ y 1 = 0}] (!₂[x 0, 0]) ⊔
          𝓝[{y : EuclideanSpace ℝ (Fin 2) | 0 < y 0 ∧ 0 < y 1}] (!₂[x 0, 0]) := by
        have hunion : {y : EuclideanSpace ℝ (Fin 2) | 0 < y 0 ∧ 0 ≤ y 1} =
            {y | 0 < y 0 ∧ y 1 = 0} ∪ {y | 0 < y 0 ∧ 0 < y 1} := by
          ext y; simp only [mem_ofPred_eq, mem_union]; constructor
          · rintro ⟨h0, h1⟩; rcases eq_or_lt_of_le h1 with h1' | h1'
            · exact Or.inl ⟨h0, h1'.symm⟩
            · exact Or.inr ⟨h0, h1'⟩
          · rintro (⟨h0, h1⟩ | ⟨h0, h1⟩)
            · exact ⟨h0, h1.ge⟩
            · exact ⟨h0, h1.le⟩
        rw [hunion, nhdsWithin_union]
      rw [h_split, tendsto_sup]
      refine ⟨?_, ?_⟩
      · have hcont_vp : Continuous vPlus := by
          have h : vPlus = fun s ↦ (1 + Real.sqrt s) • EuclideanSpace.single 0 1 := by
            ext s i; fin_cases i <;> simp [vPlus]
          rw [h]; fun_prop
        have hlim : Tendsto (fun y : EuclideanSpace ℝ (Fin 2) ↦ vPlus (y 0))
            (𝓝[{y | 0 < y 0 ∧ y 1 = 0}] (!₂[x 0, 0])) (𝓝 (vPlus (x 0))) := by
          have h0 : (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) (!₂[x 0, 0]) = x 0 := rfl
          rw [← h0]
          exact (hcont_vp.continuousAt.tendsto.comp
            ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.tendsto
              (!₂[x 0, 0]))).mono_left nhdsWithin_le_nhds
        refine hlim.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with y hy
        exact (upperSlitExt_of_zero hy.2).symm
      · have hneg_lim : Tendsto (fun y : EuclideanSpace ℝ (Fin 2) ↦ -toComplex y)
            (𝓝[{y | 0 < y 0 ∧ 0 < y 1}] (!₂[x 0, 0]))
            (𝓝[{w : ℂ | w.im < 0}] (-(x 0 : ℂ))) := by
          rw [tendsto_nhdsWithin_iff]
          refine ⟨?_, ?_⟩
          · have hc : Continuous (fun y : EuclideanSpace ℝ (Fin 2) ↦ -toComplex y) :=
              continuous_toComplex.neg
            have hval : -toComplex (!₂[x 0, 0]) = -(x 0 : ℂ) := by
              apply Complex.ext <;> simp
            rw [← hval]
            exact (hc.tendsto (!₂[x 0, 0])).mono_left nhdsWithin_le_nhds
          · filter_upwards [self_mem_nhdsWithin] with y hy
            simp [hy.2]
        have harg_lim := (Complex.tendsto_arg_nhdsWithin_im_neg_of_re_neg_of_im_zero
          (z := -(x 0 : ℂ)) (by simp [hx.1]) (by simp)).comp hneg_lim
        have hnorm_lim : Tendsto (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖-toComplex y‖)
            (𝓝[{y | 0 < y 0 ∧ 0 < y 1}] (!₂[x 0, 0])) (𝓝 (x 0)) := by
          have hc : Continuous (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖-toComplex y‖) := by
            simp_rw [norm_neg, norm_toComplex]; exact continuous_norm
          have hval : ‖-toComplex (!₂[x 0, 0])‖ = x 0 := by
            rw [norm_neg, norm_toComplex, norm_finTwo_fst, abs_of_pos hx.1]
          convert (hc.tendsto (!₂[x 0, 0])).mono_left nhdsWithin_le_nhds using 2
          exact hval.symm
        have hg_lim : Tendsto (fun y : EuclideanSpace ℝ (Fin 2) ↦ g (toComplex y))
            (𝓝[{y | 0 < y 0 ∧ 0 < y 1}] (!₂[x 0, 0])) (𝓝 ((1 + Real.sqrt (x 0) : ℝ) : ℂ)) := by
          have hexp_eq : ∀ y : EuclideanSpace ℝ (Fin 2), y 1 ≠ 0 →
              g (toComplex y) = 1 + Complex.I *
                (((‖-toComplex y‖ ^ (1 / 2 : ℝ) : ℝ) : ℂ) *
                  Complex.exp (((Complex.arg (-toComplex y) / 2 : ℝ) : ℂ) * Complex.I)) := by
            intro y hy1
            have hne0 : -toComplex y ≠ 0 := by
              intro h0
              have him : (-toComplex y).im = 0 := by rw [h0]; simp
              simp [hy1] at him
            have hlog : Complex.log (-toComplex y) =
                (Real.log ‖-toComplex y‖ : ℂ) + (Complex.arg (-toComplex y) : ℂ) * Complex.I := by
              apply Complex.ext <;> simp [Complex.log_re, Complex.log_im]
            rw [show g (toComplex y) = 1 + Complex.I *
              Complex.exp ((1 / 2 : ℂ) * Complex.log (-toComplex y)) from rfl,
              hlog, mul_add, Complex.exp_add]
            congr 3
            · have h1 : (1 / 2 : ℂ) * (Real.log ‖-toComplex y‖ : ℂ) =
                  (((1 / 2 : ℝ) * Real.log ‖-toComplex y‖ : ℝ) : ℂ) := by push_cast; ring
              rw [h1, ← Complex.ofReal_exp, mul_comm,
                Real.rpow_def_of_pos (norm_pos_iff.mpr hne0)]
            · congr 1; push_cast; ring
          have hlim_prod : Tendsto (fun y : EuclideanSpace ℝ (Fin 2) ↦
              1 + Complex.I * (((‖-toComplex y‖ ^ (1 / 2 : ℝ) : ℝ) : ℂ) *
                Complex.exp (((Complex.arg (-toComplex y) / 2 : ℝ) : ℂ) * Complex.I)))
              (𝓝[{y | 0 < y 0 ∧ 0 < y 1}] (!₂[x 0, 0]))
              (𝓝 (1 + Complex.I * (((x 0 ^ (1 / 2 : ℝ) : ℝ) : ℂ) *
                Complex.exp (((-Real.pi / 2 : ℝ) : ℂ) * Complex.I)))) := by
            have hrpow : Tendsto (fun y : EuclideanSpace ℝ (Fin 2) ↦
                ((‖-toComplex y‖ ^ (1 / 2 : ℝ) : ℝ) : ℂ))
                (𝓝[{y | 0 < y 0 ∧ 0 < y 1}] (!₂[x 0, 0]))
                (𝓝 ((x 0 ^ (1 / 2 : ℝ) : ℝ) : ℂ)) :=
              Complex.continuous_ofReal.continuousAt.tendsto.comp
                ((Real.continuous_rpow_const (by norm_num)).continuousAt.tendsto.comp hnorm_lim)
            have hexp_arg : Tendsto (fun y : EuclideanSpace ℝ (Fin 2) ↦
                Complex.exp (((Complex.arg (-toComplex y) / 2 : ℝ) : ℂ) * Complex.I))
                (𝓝[{y | 0 < y 0 ∧ 0 < y 1}] (!₂[x 0, 0]))
                (𝓝 (Complex.exp (((-Real.pi / 2 : ℝ) : ℂ) * Complex.I))) :=
              Complex.continuous_exp.continuousAt.tendsto.comp
                ((Complex.continuous_ofReal.continuousAt.tendsto.comp
                  (harg_lim.div_const 2)).mul_const Complex.I)
            exact tendsto_const_nhds.add (tendsto_const_nhds.mul (hrpow.mul hexp_arg))
          have hsimp_val : (1 : ℂ) + Complex.I * (((x 0 ^ (1 / 2 : ℝ) : ℝ) : ℂ) *
              Complex.exp (((-Real.pi / 2 : ℝ) : ℂ) * Complex.I)) =
              ((1 + Real.sqrt (x 0) : ℝ) : ℂ) := by
            have hpi2 : Complex.exp (((-Real.pi / 2 : ℝ) : ℂ) * Complex.I) = -Complex.I := by
              have h1 : ((-Real.pi / 2 : ℝ) : ℂ) = -((Real.pi / 2 : ℝ) : ℂ) := by push_cast; ring
              rw [h1, neg_mul, Complex.exp_neg, Complex.exp_mul_I,
                ← Complex.ofReal_cos, ← Complex.ofReal_sin]
              simp
            rw [hpi2, Real.sqrt_eq_rpow]
            push_cast
            calc (1 : ℂ) + Complex.I * (((x 0 ^ (1 / 2 : ℝ) : ℝ) : ℂ) * -Complex.I)
                = 1 + ((x 0 ^ (1 / 2 : ℝ) : ℝ) : ℂ) * -(Complex.I * Complex.I) := by ring
              _ = 1 + ((x 0 ^ (1 / 2 : ℝ) : ℝ) : ℂ) := by rw [Complex.I_mul_I]; ring
          rw [hsimp_val] at hlim_prod
          refine hlim_prod.congr' ?_
          filter_upwards [self_mem_nhdsWithin] with y hy
          exact (hexp_eq y hy.2.ne').symm
        have hv_lim : Tendsto v (𝓝[{y | 0 < y 0 ∧ 0 < y 1}] (!₂[x 0, 0]))
            (𝓝 (vPlus (x 0))) := by
          have hv_eq_vp : ofComplex (star ((1 + Real.sqrt (x 0) : ℝ) : ℂ)) = vPlus (x 0) := by
            apply euclideanFinTwo_ext <;> simp [vPlus]
          rw [← hv_eq_vp]
          exact (continuous_ofComplex.continuousAt.tendsto.comp
            (Complex.continuous_conj.continuousAt.tendsto.comp hg_lim))
        refine hv_lim.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with y hy
        exact (upperSlitExt_of_ne hy.2.ne').symm
    · have hopen : {y : EuclideanSpace ℝ (Fin 2) | 0 < y 1} ∈ 𝓝 x :=
        (isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous).mem_nhds
          (lt_of_le_of_ne hx.2 (Ne.symm hx1))
      have hev : upperSlitExt v vPlus =ᶠ[𝓝 x] v := by
        filter_upwards [hopen] with y hy
        exact upperSlitExt_of_ne hy.ne'
      exact ((hv_smooth.continuousOn.continuousAt
        (isOpen_halfLineSlit_compl.mem_nhds
          (mem_halfLineSlit_compl_of_snd_ne_zero hx1))).congr_of_eventuallyEq
        hev).continuousWithinAt
  have hv_lower : ContinuousOn (lowerSlitExt v vMinus) {x | 0 < x 0 ∧ x 1 ≤ 0} := by
    intro x hx
    by_cases hx1 : x 1 = 0
    · have hxeq : x = !₂[x 0, 0] := euclideanFinTwo_ext rfl hx1
      rw [hxeq, ContinuousWithinAt, lowerSlitExt_of_zero rfl]
      have h_split : 𝓝[{y : EuclideanSpace ℝ (Fin 2) | 0 < y 0 ∧ y 1 ≤ 0}] (!₂[x 0, 0]) =
          𝓝[{y : EuclideanSpace ℝ (Fin 2) | 0 < y 0 ∧ y 1 = 0}] (!₂[x 0, 0]) ⊔
          𝓝[{y : EuclideanSpace ℝ (Fin 2) | 0 < y 0 ∧ y 1 < 0}] (!₂[x 0, 0]) := by
        have hunion : {y : EuclideanSpace ℝ (Fin 2) | 0 < y 0 ∧ y 1 ≤ 0} =
            {y | 0 < y 0 ∧ y 1 = 0} ∪ {y | 0 < y 0 ∧ y 1 < 0} := by
          ext y; simp only [mem_ofPred_eq, mem_union]; constructor
          · rintro ⟨h0, h1⟩; rcases eq_or_lt_of_le h1 with h1' | h1'
            · exact Or.inl ⟨h0, h1'⟩
            · exact Or.inr ⟨h0, h1'⟩
          · rintro (⟨h0, h1⟩ | ⟨h0, h1⟩)
            · exact ⟨h0, h1.le⟩
            · exact ⟨h0, h1.le⟩
        rw [hunion, nhdsWithin_union]
      rw [h_split, tendsto_sup]
      refine ⟨?_, ?_⟩
      · have hcont_vm : Continuous vMinus := by
          have h : vMinus = fun s ↦ (1 - Real.sqrt s) • EuclideanSpace.single 0 1 := by
            ext s i; fin_cases i <;> simp [vMinus]
          rw [h]; fun_prop
        have hlim : Tendsto (fun y : EuclideanSpace ℝ (Fin 2) ↦ vMinus (y 0))
            (𝓝[{y | 0 < y 0 ∧ y 1 = 0}] (!₂[x 0, 0])) (𝓝 (vMinus (x 0))) := by
          have h0 : (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) (!₂[x 0, 0]) = x 0 := rfl
          rw [← h0]
          exact (hcont_vm.continuousAt.tendsto.comp
            ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.tendsto
              (!₂[x 0, 0]))).mono_left nhdsWithin_le_nhds
        refine hlim.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with y hy
        exact (lowerSlitExt_of_zero hy.2).symm
      · have hneg_lim : Tendsto (fun y : EuclideanSpace ℝ (Fin 2) ↦ -toComplex y)
            (𝓝[{y | 0 < y 0 ∧ y 1 < 0}] (!₂[x 0, 0]))
            (𝓝[{w : ℂ | 0 ≤ w.im}] (-(x 0 : ℂ))) := by
          rw [tendsto_nhdsWithin_iff]
          refine ⟨?_, ?_⟩
          · have hc : Continuous (fun y : EuclideanSpace ℝ (Fin 2) ↦ -toComplex y) :=
              continuous_toComplex.neg
            have hval : -toComplex (!₂[x 0, 0]) = -(x 0 : ℂ) := by
              apply Complex.ext <;> simp
            rw [← hval]
            exact (hc.tendsto (!₂[x 0, 0])).mono_left nhdsWithin_le_nhds
          · filter_upwards [self_mem_nhdsWithin] with y hy
            simp [hy.2.le]
        have harg_lim := (Complex.tendsto_arg_nhdsWithin_im_nonneg_of_re_neg_of_im_zero
          (z := -(x 0 : ℂ)) (by simp [hx.1]) (by simp)).comp hneg_lim
        have hnorm_lim : Tendsto (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖-toComplex y‖)
            (𝓝[{y | 0 < y 0 ∧ y 1 < 0}] (!₂[x 0, 0])) (𝓝 (x 0)) := by
          have hc : Continuous (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖-toComplex y‖) := by
            simp_rw [norm_neg, norm_toComplex]; exact continuous_norm
          have hval : ‖-toComplex (!₂[x 0, 0])‖ = x 0 := by
            rw [norm_neg, norm_toComplex, norm_finTwo_fst, abs_of_pos hx.1]
          convert (hc.tendsto (!₂[x 0, 0])).mono_left nhdsWithin_le_nhds using 2
          exact hval.symm
        have hg_lim : Tendsto (fun y : EuclideanSpace ℝ (Fin 2) ↦ g (toComplex y))
            (𝓝[{y | 0 < y 0 ∧ y 1 < 0}] (!₂[x 0, 0])) (𝓝 ((1 - Real.sqrt (x 0) : ℝ) : ℂ)) := by
          have hexp_eq : ∀ y : EuclideanSpace ℝ (Fin 2), y 1 ≠ 0 →
              g (toComplex y) = 1 + Complex.I *
                (((‖-toComplex y‖ ^ (1 / 2 : ℝ) : ℝ) : ℂ) *
                  Complex.exp (((Complex.arg (-toComplex y) / 2 : ℝ) : ℂ) * Complex.I)) := by
            intro y hy1
            have hne0 : -toComplex y ≠ 0 := by
              intro h0
              have him : (-toComplex y).im = 0 := by rw [h0]; simp
              simp [hy1] at him
            have hlog : Complex.log (-toComplex y) =
                (Real.log ‖-toComplex y‖ : ℂ) + (Complex.arg (-toComplex y) : ℂ) * Complex.I := by
              apply Complex.ext <;> simp [Complex.log_re, Complex.log_im]
            rw [show g (toComplex y) = 1 + Complex.I *
              Complex.exp ((1 / 2 : ℂ) * Complex.log (-toComplex y)) from rfl,
              hlog, mul_add, Complex.exp_add]
            congr 3
            · have h1 : (1 / 2 : ℂ) * (Real.log ‖-toComplex y‖ : ℂ) =
                  (((1 / 2 : ℝ) * Real.log ‖-toComplex y‖ : ℝ) : ℂ) := by push_cast; ring
              rw [h1, ← Complex.ofReal_exp, mul_comm,
                Real.rpow_def_of_pos (norm_pos_iff.mpr hne0)]
            · congr 1; push_cast; ring
          have hlim_prod : Tendsto (fun y : EuclideanSpace ℝ (Fin 2) ↦
              1 + Complex.I * (((‖-toComplex y‖ ^ (1 / 2 : ℝ) : ℝ) : ℂ) *
                Complex.exp (((Complex.arg (-toComplex y) / 2 : ℝ) : ℂ) * Complex.I)))
              (𝓝[{y | 0 < y 0 ∧ y 1 < 0}] (!₂[x 0, 0]))
              (𝓝 (1 + Complex.I * (((x 0 ^ (1 / 2 : ℝ) : ℝ) : ℂ) *
                Complex.exp (((Real.pi / 2 : ℝ) : ℂ) * Complex.I)))) := by
            have hrpow : Tendsto (fun y : EuclideanSpace ℝ (Fin 2) ↦
                ((‖-toComplex y‖ ^ (1 / 2 : ℝ) : ℝ) : ℂ))
                (𝓝[{y | 0 < y 0 ∧ y 1 < 0}] (!₂[x 0, 0]))
                (𝓝 ((x 0 ^ (1 / 2 : ℝ) : ℝ) : ℂ)) :=
              Complex.continuous_ofReal.continuousAt.tendsto.comp
                ((Real.continuous_rpow_const (by norm_num)).continuousAt.tendsto.comp hnorm_lim)
            have hexp_arg : Tendsto (fun y : EuclideanSpace ℝ (Fin 2) ↦
                Complex.exp (((Complex.arg (-toComplex y) / 2 : ℝ) : ℂ) * Complex.I))
                (𝓝[{y | 0 < y 0 ∧ y 1 < 0}] (!₂[x 0, 0]))
                (𝓝 (Complex.exp (((Real.pi / 2 : ℝ) : ℂ) * Complex.I))) :=
              Complex.continuous_exp.continuousAt.tendsto.comp
                ((Complex.continuous_ofReal.continuousAt.tendsto.comp
                  (harg_lim.div_const 2)).mul_const Complex.I)
            exact tendsto_const_nhds.add (tendsto_const_nhds.mul (hrpow.mul hexp_arg))
          have hsimp_val : (1 : ℂ) + Complex.I * (((x 0 ^ (1 / 2 : ℝ) : ℝ) : ℂ) *
              Complex.exp (((Real.pi / 2 : ℝ) : ℂ) * Complex.I)) =
              ((1 - Real.sqrt (x 0) : ℝ) : ℂ) := by
            have hpi2 : Complex.exp (((Real.pi / 2 : ℝ) : ℂ) * Complex.I) = Complex.I := by
              rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
              simp
            rw [hpi2, Real.sqrt_eq_rpow]
            push_cast
            calc (1 : ℂ) + Complex.I * (((x 0 ^ (1 / 2 : ℝ) : ℝ) : ℂ) * Complex.I)
                = 1 + ((x 0 ^ (1 / 2 : ℝ) : ℝ) : ℂ) * (Complex.I * Complex.I) := by ring
              _ = 1 - ((x 0 ^ (1 / 2 : ℝ) : ℝ) : ℂ) := by rw [Complex.I_mul_I]; ring
          rw [hsimp_val] at hlim_prod
          refine hlim_prod.congr' ?_
          filter_upwards [self_mem_nhdsWithin] with y hy
          exact (hexp_eq y hy.2.ne).symm
        have hv_lim : Tendsto v (𝓝[{y | 0 < y 0 ∧ y 1 < 0}] (!₂[x 0, 0]))
            (𝓝 (vMinus (x 0))) := by
          have hv_eq_vm : ofComplex (star ((1 - Real.sqrt (x 0) : ℝ) : ℂ)) = vMinus (x 0) := by
            apply euclideanFinTwo_ext <;> simp [vMinus]
          rw [← hv_eq_vm]
          exact (continuous_ofComplex.continuousAt.tendsto.comp
            (Complex.continuous_conj.continuousAt.tendsto.comp hg_lim))
        refine hv_lim.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with y hy
        exact (lowerSlitExt_of_ne hy.2.ne).symm
    · have hopen : {y : EuclideanSpace ℝ (Fin 2) | y 1 < 0} ∈ 𝓝 x :=
        (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous continuous_const).mem_nhds
          (lt_of_le_of_ne hx.2 hx1)
      have hev : lowerSlitExt v vMinus =ᶠ[𝓝 x] v := by
        filter_upwards [hopen] with y hy
        exact lowerSlitExt_of_ne hy.ne
      exact ((hv_smooth.continuousOn.continuousAt
        (isOpen_halfLineSlit_compl.mem_nhds
          (mem_halfLineSlit_compl_of_snd_ne_zero hx1))).congr_of_eventuallyEq
        hev).continuousWithinAt
  have hv_norm_bound : ∀ x : EuclideanSpace ℝ (Fin 2), ‖v x‖ ^ 2 ≤ 2 + 2 * ‖x‖ := by
    intro x
    by_cases hx0 : x = 0
    · subst hx0
      norm_num [v, g, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    · have hne0 : -toComplex x ≠ 0 := by
        intro h0
        apply hx0
        apply Function.LeftInverse.injective ofComplex_toComplex
        rw [neg_eq_zero.mp h0, toComplex_zero]
      have hexp_norm :
          ‖Complex.exp ((1 / 2 : ℂ) * Complex.log (-toComplex x))‖ ≤ Real.sqrt ‖x‖ := by
        rw [Complex.norm_exp, mul_re, Complex.log_re, norm_neg, norm_toComplex]
        have hre : (1 / 2 : ℂ).re * Real.log ‖x‖ -
            (1 / 2 : ℂ).im * (Complex.log (-toComplex x)).im = (1 / 2 : ℝ) * Real.log ‖x‖ := by simp
        rw [hre, mul_comm, ← Real.rpow_def_of_pos (norm_pos_iff.mpr hx0), Real.sqrt_eq_rpow]
      have hg_norm : ‖g (toComplex x)‖ ≤ 1 + Real.sqrt ‖x‖ := by
        calc ‖1 + Complex.I * Complex.exp ((1 / 2 : ℂ) * Complex.log (-toComplex x))‖
            ≤ ‖(1 : ℂ)‖ + ‖Complex.I * Complex.exp ((1 / 2 : ℂ) * Complex.log (-toComplex x))‖ :=
              norm_add_le _ _
          _ = 1 + ‖Complex.exp ((1 / 2 : ℂ) * Complex.log (-toComplex x))‖ := by simp
          _ ≤ 1 + Real.sqrt ‖x‖ := by linarith
      have hv_le : ‖v x‖ ≤ 1 + Real.sqrt ‖x‖ := by
        simpa [v, norm_ofComplex] using hg_norm
      have hsq : ‖v x‖ ^ 2 ≤ (1 + Real.sqrt ‖x‖) ^ 2 :=
        sq_le_sq.mpr
          (by rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (by positivity)]; exact hv_le)
      nlinarith [Real.sq_sqrt (norm_nonneg x), sq_nonneg (1 - Real.sqrt ‖x‖)]
  have hv_loc : LocallyIntegrable (fun x ↦ ‖v x‖ ^ 2) volume := by
    have hdom : LocallyIntegrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ 2 + 2 * ‖x‖) volume :=
      (continuous_const.add (continuous_const.mul continuous_norm)).locallyIntegrable
    refine hdom.mono ?_ (Eventually.of_forall fun x ↦ ?_)
    · exact ((aestronglyMeasurable_of_continuousOn_halfLineSlit_compl
        hv_smooth.continuousOn).norm).pow 2
    · rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), Real.norm_eq_abs,
        abs_of_nonneg (by positivity)]
      exact hv_norm_bound x
  have hv_ball : Tendsto (fun r : ℝ ↦ ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r,
      ‖v x‖ ^ 2) (𝓝[>] 0) (𝓝 0) := by
    let hLp : (Fin 2 → ℝ) ≃ₜ EuclideanSpace ℝ (Fin 2) :=
      { toEquiv := (WithLp.equiv 2 (Fin 2 → ℝ)).symm
        continuous_toFun := PiLp.continuous_toLp 2 _
        continuous_invFun := PiLp.continuous_ofLp 2 _ }
    let e := (MeasurableEquiv.finTwoArrow).symm.trans hLp.toMeasurableEquiv
    have hemp : MeasurePreserving e volume volume :=
      (MeasureTheory.volume_preserving_finTwoArrow ℝ).symm.trans
        (PiLp.volume_preserving_toLp (ι := Fin 2))
    have hlim_rhs : Tendsto (fun r : ℝ ↦ (2 + 2 * r) * (4 * r ^ 2)) (𝓝[>] 0) (𝓝 0) := by
      have hid : Tendsto (fun r : ℝ ↦ r) (𝓝[>] 0) (𝓝 0) :=
        tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
      simpa using ((tendsto_const_nhds.add (tendsto_const_nhds.mul hid)).mul
        (tendsto_const_nhds.mul (hid.pow 2)))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_rhs ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with r _
      exact setIntegral_nonneg measurableSet_ball fun x _ ↦ sq_nonneg _
    · filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
      have hle_on : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r, ‖v x‖ ^ 2 ≤ 2 + 2 * r := by
        intro x hx
        rw [Metric.mem_ball, dist_zero_right] at hx
        linarith [hv_norm_bound x]
      have hvol_le : volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r) ≤ 4 * r ^ 2 := by
        have hsub : Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r ⊆
            e '' (Icc (-r) r ×ˢ Icc (-r) r) := by
          intro x hx
          rw [Metric.mem_ball, dist_zero_right] at hx
          refine ⟨(x 0, x 1), ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ?_⟩
          · linarith [(abs_le.mp ((abs_coord_le_norm x 0).trans hx.le)).1]
          · linarith [(abs_le.mp ((abs_coord_le_norm x 0).trans hx.le)).2]
          · linarith [(abs_le.mp ((abs_coord_le_norm x 1).trans hx.le)).1]
          · linarith [(abs_le.mp ((abs_coord_le_norm x 1).trans hx.le)).2]
          · ext i; fin_cases i <;> rfl
        have hbox : volume (e '' (Icc (-r) r ×ˢ Icc (-r) r)) =
            ENNReal.ofReal (4 * r ^ 2) := by
          rw [← hemp.map_eq, Measure.map_apply e.measurable (e.measurableSet_image.mpr
            (measurableSet_Icc.prod measurableSet_Icc)), e.preimage_image,
            Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc,
            ← ENNReal.ofReal_mul (by linarith)]
          congr 1; ring
        have hm : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r) ≤
            volume (e '' (Icc (-r) r ×ˢ Icc (-r) r)) := measure_mono hsub
        rw [hbox] at hm
        exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hm |>.trans_eq
          (ENNReal.toReal_ofReal (by positivity))
      calc ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r, ‖v x‖ ^ 2
          ≤ ∫ _ in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r, (2 + 2 * r) :=
            setIntegral_mono_on ((hv_loc.integrableOn_isCompact (isCompact_closedBall 0 r)).mono_set
              Metric.ball_subset_closedBall)
              (integrableOn_const
                (measure_ball_lt_top (μ := volume)
                  (x := (0 : EuclideanSpace ℝ (Fin 2))) (r := r)).ne) measurableSet_ball hle_on
        _ = volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r) * (2 + 2 * r) := by
            simp [smul_eq_mul]
        _ ≤ (4 * r ^ 2) * (2 + 2 * r) :=
            mul_le_mul_of_nonneg_right hvol_le (by positivity)
        _ = (2 + 2 * r) * (4 * r ^ 2) := mul_comm _ _
  have hsheet : SlitVortexSheet v vPlus vMinus :=
    (slitVortexSheet_iff _ _ _).mpr
      ⟨hv_smooth, hv_dc, hv_upper, hv_lower, fun _ _ ↦ rfl, hv_loc, hv_ball⟩
  refine ⟨v, vPlus, vMinus, φ, hsheet, hφ_div, ?_⟩
  -- Compare true convectiveWeakPairing v φ < 0 with the paper's formula limit = 0
  have hφ_zero_ball : ∀ r ∈ Ioo (0 : ℝ) 1, ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) r,
      (φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) x = 0 := by
    intro r hr x hx
    by_contra hne
    have hmem := hφ_supp_sub hne
    rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev] at hmem
    rw [Metric.mem_closedBall, dist_zero_right] at hx
    have hdist : ‖center‖ ≤ ‖center - x‖ + ‖x‖ := by
      simpa using norm_add_le (center - x) x
    have hcenter_norm : ‖center‖ = 2 := by
      rw [norm_finTwo_fst]
      norm_num
    linarith [hr.2]
  have hφ_slit_zero_outside : ∀ s : ℝ, s ∉ Ioo (1 : ℝ) 3 →
      (φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) !₂[s, 0] = 0 := by
    intro s hs
    by_contra hne
    have hmem := hφ_supp_sub hne
    rw [Metric.mem_closedBall, dist_eq_norm] at hmem
    have h0 : |(!₂[s, 0] - center) 0| ≤ 2 / 3 := (abs_coord_le_norm _ 0).trans hmem
    simp only [PiLp.sub_apply, Matrix.cons_val_zero, center] at h0
    obtain ⟨h1, h2⟩ := abs_le.mp h0
    exact hs ⟨by linarith, by linarith⟩
  have hφ_slit_fst_zero : ∀ s : ℝ,
      (φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) !₂[s, 0] 0 = 0 := by
    intro s
    have hsym : ∀ t : ℝ,
        (χ : EuclideanSpace ℝ (Fin 2) → ℝ) (!₂[s, 0] + (-t) • EuclideanSpace.single 1 1) =
        (χ : EuclideanSpace ℝ (Fin 2) → ℝ) (!₂[s, 0] + t • EuclideanSpace.single 1 1) := by
      intro t
      have h0_neg : (!₂[s, 0] + (-t) • EuclideanSpace.single (1 : Fin 2) 1 :
          EuclideanSpace ℝ (Fin 2)) 0 = s := by
        simp
      have h1_neg : (!₂[s, 0] + (-t) • EuclideanSpace.single (1 : Fin 2) 1 :
          EuclideanSpace ℝ (Fin 2)) 1 = -t := by
        simp
      have h0_pos : (!₂[s, 0] + t • EuclideanSpace.single (1 : Fin 2) 1 :
          EuclideanSpace ℝ (Fin 2)) 0 = s := by
        simp
      have h1_pos : (!₂[s, 0] + t • EuclideanSpace.single (1 : Fin 2) 1 :
          EuclideanSpace ℝ (Fin 2)) 1 = t := by
        simp
      change χ1 _ * χ2 _ = χ1 _ * χ2 _
      rw [h0_neg, h1_neg, h0_pos, h1_pos, χ2.neg]
    have hdiff_t : HasDerivAt (fun t : ℝ ↦ (χ : EuclideanSpace ℝ (Fin 2) → ℝ)
        (!₂[s, 0] + t • EuclideanSpace.single 1 1))
        (fderiv ℝ (χ : EuclideanSpace ℝ (Fin 2) → ℝ) !₂[s, 0] (EuclideanSpace.single 1 1)) 0 := by
      have hline : HasDerivAt (fun t : ℝ ↦ !₂[s, 0] + t • EuclideanSpace.single (1 : Fin 2) 1)
          (EuclideanSpace.single 1 1) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
          (EuclideanSpace.single (1 : Fin 2) 1)).const_add !₂[s, 0]
      have hfd : HasFDerivAt (χ : EuclideanSpace ℝ (Fin 2) → ℝ)
          (fderiv ℝ (χ : EuclideanSpace ℝ (Fin 2) → ℝ) !₂[s, 0])
          (!₂[s, 0] + (0 : ℝ) • EuclideanSpace.single 1 1) := by
        simpa using (χ.contDiff.differentiable (by simp) !₂[s, 0]).hasFDerivAt
      have hcomp := hfd.comp_hasDerivAt 0 hline
      simpa [Function.comp_def] using hcomp
    have hdiff_neg : HasDerivAt (fun t : ℝ ↦ (χ : EuclideanSpace ℝ (Fin 2) → ℝ)
        (!₂[s, 0] + (-t) • EuclideanSpace.single 1 1))
        (-fderiv ℝ (χ : EuclideanSpace ℝ (Fin 2) → ℝ) !₂[s, 0] (EuclideanSpace.single 1 1)) 0 := by
      have hdiff_t0 : HasDerivAt (fun t : ℝ ↦ (χ : EuclideanSpace ℝ (Fin 2) → ℝ)
          (!₂[s, 0] + t • EuclideanSpace.single 1 1))
          (fderiv ℝ (χ : EuclideanSpace ℝ (Fin 2) → ℝ) !₂[s, 0] (EuclideanSpace.single 1 1))
          (-(0 : ℝ)) := by
        simpa using hdiff_t
      have hcomp := hdiff_t0.comp 0 (hasDerivAt_neg (0 : ℝ))
      simpa [Function.comp_def] using hcomp
    have heq_f : (fun t : ℝ ↦ (χ : EuclideanSpace ℝ (Fin 2) → ℝ)
        (!₂[s, 0] + (-t) • EuclideanSpace.single 1 1)) =
        fun t : ℝ ↦ (χ : EuclideanSpace ℝ (Fin 2) → ℝ) (!₂[s, 0] + t • EuclideanSpace.single 1 1) :=
      funext hsym
    rw [heq_f] at hdiff_neg
    have hderiv_zero : fderiv ℝ (χ : EuclideanSpace ℝ (Fin 2) → ℝ) !₂[s, 0]
        (EuclideanSpace.single 1 1) = 0 := by
      have h := hdiff_t.unique hdiff_neg
      linarith
    simp [φ, perpGrad2DTestField_apply, TauCeti.PDE.perpGrad2D_apply_zero, gradient_apply_one,
      hderiv_zero]
  have hnorm_jump : ∀ s ≥ 0,
      (1 / 2 : ℝ) * (‖vPlus s‖ ^ 2 - ‖vMinus s‖ ^ 2) = 2 * Real.sqrt s := by
    intro s _
    have hp : ‖vPlus s‖ ^ 2 = (1 + Real.sqrt s) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp [vPlus]
    have hm : ‖vMinus s‖ ^ 2 = (1 - Real.sqrt s) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp [vMinus]
    rw [hp, hm]
    ring
  have hconv_val : convectiveWeakPairing v φ =
      -∫ s in (1 : ℝ)..3, s ^ (-(1 / 2 : ℝ)) * (χ : EuclideanSpace ℝ (Fin 2) → ℝ) !₂[s, 0] := by
    have hlim_true := slit_convectiveWeakPairing_eq hsheet φ hφ_div
    have hconst : ∀ r ∈ Ioo (0 : ℝ) 1,
        circleMomentumFlux v (φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) r +
          ∫ s in Ioi r,
            ((1 / 2) * (‖vPlus s‖ ^ 2 - ‖vMinus s‖ ^ 2) *
                (φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) !₂[s, 0] 1 -
              ⟪(φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) !₂[s, 0],
                vPlus s - vMinus s⟫_ℝ * vPlus s 1) =
        ∫ s in (1 : ℝ)..3, (2 * Real.sqrt s) *
          deriv (fun t ↦ (χ : EuclideanSpace ℝ (Fin 2) → ℝ) !₂[t, 0]) s := by
      intro r hr
      have hcirc0 : circleMomentumFlux v
          (φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) r = 0 := by
        rw [circleMomentumFlux_def, intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ))
          (fun θ _ ↦ ?_), intervalIntegral.integral_zero]
        have hxmem : ofComplex (circleMap 0 r θ) ∈
            Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) r := by
          rw [Metric.mem_closedBall, dist_zero_right, norm_ofComplex,
            norm_circleMap_zero, abs_of_pos hr.1]
        simp [hφ_zero_ball r hr _ hxmem]
      rw [hcirc0, zero_add]
      have hφ1 : ∀ s : ℝ, (φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) !₂[s, 0] 1 =
          deriv (fun t ↦ (χ : EuclideanSpace ℝ (Fin 2) → ℝ) !₂[t, 0]) s := by
        intro s
        have hline : HasDerivAt (fun t : ℝ ↦ (!₂[t, 0] : EuclideanSpace ℝ (Fin 2)))
            (EuclideanSpace.single 0 1) s := by
          simp_rw [finTwo_fst_eq_smul]
          simpa using (hasDerivAt_id s).smul_const (EuclideanSpace.single (0 : Fin 2) 1)
        have hd := ((χ.contDiff.differentiable (by simp) !₂[s, 0]).hasFDerivAt.comp_hasDerivAt s
          hline)
        have hd_eq : (fderiv ℝ (χ : EuclideanSpace ℝ (Fin 2) → ℝ) !₂[s, 0])
            (EuclideanSpace.single 0 1) =
            deriv (fun t ↦ (χ : EuclideanSpace ℝ (Fin 2) → ℝ) !₂[t, 0]) s := hd.deriv.symm
        simp [φ, perpGrad2DTestField_apply, TauCeti.PDE.perpGrad2D_apply_one, gradient_apply_zero,
          hd_eq]
      have hint_eq : (∫ s in Ioi r,
          ((1 / 2) * (‖vPlus s‖ ^ 2 - ‖vMinus s‖ ^ 2) *
              (φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) !₂[s, 0] 1 -
            ⟪(φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) !₂[s, 0],
              vPlus s - vMinus s⟫_ℝ * vPlus s 1)) =
          ∫ s in Ioc 1 3, (2 * Real.sqrt s) *
            deriv (fun t ↦ (χ : EuclideanSpace ℝ (Fin 2) → ℝ) !₂[t, 0]) s := by
        have hcongr : EqOn (fun s ↦
            (1 / 2) * (‖vPlus s‖ ^ 2 - ‖vMinus s‖ ^ 2) *
              (φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) !₂[s, 0] 1 -
            ⟪(φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) !₂[s, 0],
              vPlus s - vMinus s⟫_ℝ * vPlus s 1)
            (fun s ↦ (2 * Real.sqrt s) *
              deriv (fun t ↦ (χ : EuclideanSpace ℝ (Fin 2) → ℝ) !₂[t, 0]) s) (Ioi r) := by
          intro s hs
          dsimp only
          rw [hnorm_jump s (hr.1.trans (mem_Ioi.mp hs)).le, hφ1 s]
          simp [vPlus]
        rw [setIntegral_congr_fun measurableSet_Ioi hcongr,
          ← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioc]
        congr 1
        ext s
        simp only [indicator_apply]
        split_ifs with h1 h2 h2
        · rfl
        · have hs13 : s ∉ Ioo (1 : ℝ) 3 := fun ⟨hs1, hs3⟩ ↦
            h2 (mem_Ioc.mpr ⟨hs1, hs3.le⟩)
          have h0 := hφ_slit_zero_outside s hs13
          have h1' : (φ : _ → _) !₂[s, 0] 1 = 0 := by rw [h0]; simp
          rw [hφ1 s] at h1'
          simp [h1']
        · exfalso
          rw [mem_Ioc] at h2
          exact h1 (mem_Ioi.mpr (lt_trans hr.2 h2.1))
        · rfl
      rw [hint_eq, ← intervalIntegral.integral_of_le (by norm_num)]
    have hlim_const : Tendsto (fun _ : ℝ ↦
        ∫ s in (1 : ℝ)..3, (2 * Real.sqrt s) *
          deriv (fun t ↦ (χ : EuclideanSpace ℝ (Fin 2) → ℝ) !₂[t, 0]) s)
        (𝓝[>] 0) (𝓝 (∫ s in (1 : ℝ)..3, (2 * Real.sqrt s) *
          deriv (fun t ↦ (χ : EuclideanSpace ℝ (Fin 2) → ℝ) !₂[t, 0]) s)) :=
      tendsto_const_nhds
    have heq_ibp : (∫ s in (1 : ℝ)..3, (2 * Real.sqrt s) *
        deriv (fun t ↦ (χ : EuclideanSpace ℝ (Fin 2) → ℝ) !₂[t, 0]) s) =
        -∫ s in (1 : ℝ)..3, s ^ (-(1 / 2 : ℝ)) *
          (χ : EuclideanSpace ℝ (Fin 2) → ℝ) !₂[s, 0] := by
      have hu : ∀ s ∈ uIcc (1 : ℝ) 3,
          HasDerivAt (fun t : ℝ ↦ 2 * Real.sqrt t) (s ^ (-(1 / 2 : ℝ))) s := by
        intro s hs
        rw [uIcc_of_le (by norm_num)] at hs
        have hs_pos : 0 < s := lt_of_lt_of_le zero_lt_one hs.1
        have hsqrt : (fun t : ℝ ↦ 2 * Real.sqrt t) = fun t ↦ 2 * t ^ (1 / 2 : ℝ) := by
          ext t; rw [Real.sqrt_eq_rpow]
        rw [hsqrt]
        have hd := (Real.hasDerivAt_rpow_const (p := (1 / 2 : ℝ)) (Or.inl hs_pos.ne')).const_mul 2
        convert hd using 1
        ring_nf
      have hv_d : ∀ s ∈ uIcc (1 : ℝ) 3,
          HasDerivAt (fun t : ℝ ↦ (χ : EuclideanSpace ℝ (Fin 2) → ℝ) !₂[t, 0])
            (deriv (fun t ↦ (χ : EuclideanSpace ℝ (Fin 2) → ℝ) !₂[t, 0]) s) s := by
        intro s _
        have hline : HasDerivAt (fun t : ℝ ↦ (!₂[t, 0] : EuclideanSpace ℝ (Fin 2)))
            (EuclideanSpace.single 0 1) s := by
          simp_rw [finTwo_fst_eq_smul]
          simpa using (hasDerivAt_id s).smul_const (EuclideanSpace.single (0 : Fin 2) 1)
        have hd :=
          (χ.contDiff.differentiable (by simp) !₂[s, 0]).hasFDerivAt.comp_hasDerivAt s hline
        have hderiv_eq : deriv (fun t ↦ (χ : EuclideanSpace ℝ (Fin 2) → ℝ) !₂[t, 0]) s =
            (fderiv ℝ (χ : EuclideanSpace ℝ (Fin 2) → ℝ) !₂[s, 0])
              (EuclideanSpace.single 0 1) := hd.deriv
        rw [hderiv_eq]
        exact hd
      have hu_int : IntervalIntegrable (fun s : ℝ ↦ s ^ (-(1 / 2 : ℝ))) volume 1 3 :=
        intervalIntegral.intervalIntegrable_rpow' (by norm_num)
      have hv_int : IntervalIntegrable
          (fun s ↦ deriv (fun t ↦ (χ : EuclideanSpace ℝ (Fin 2) → ℝ) !₂[t, 0]) s) volume 1 3 := by
        have hcont : Continuous
            (fun s ↦ deriv (fun t ↦ (χ : EuclideanSpace ℝ (Fin 2) → ℝ) !₂[t, 0]) s) := by
          have hline : ∀ s, deriv (fun t ↦ (χ : EuclideanSpace ℝ (Fin 2) → ℝ) !₂[t, 0]) s =
              fderiv ℝ (χ : EuclideanSpace ℝ (Fin 2) → ℝ) !₂[s, 0] (EuclideanSpace.single 0 1) := by
            intro s
            have hl : HasDerivAt (fun t : ℝ ↦ (!₂[t, 0] : EuclideanSpace ℝ (Fin 2)))
                (EuclideanSpace.single 0 1) s := by
              simp_rw [finTwo_fst_eq_smul]
              simpa using (hasDerivAt_id s).smul_const (EuclideanSpace.single (0 : Fin 2) 1)
            exact ((χ.contDiff.differentiable (by simp) !₂[s, 0]).hasFDerivAt.comp_hasDerivAt s
              hl).deriv
          simp_rw [hline, finTwo_fst_eq_smul]
          exact ((χ.contDiff.continuous_fderiv (by simp)).comp
            (continuous_id.smul continuous_const)).clm_apply continuous_const
        exact hcont.intervalIntegrable 1 3
      rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv_d hu_int hv_int]
      have hχ1 : (χ : EuclideanSpace ℝ (Fin 2) → ℝ) !₂[(1 : ℝ), 0] = 0 := by
        change χ1 1 * χ2 0 = 0
        have h0 : χ1 1 = 0 := χ1.zero_of_le_dist (by rw [Real.dist_eq]; norm_num [χ1])
        simp [h0]
      have hχ3 : (χ : EuclideanSpace ℝ (Fin 2) → ℝ) !₂[(3 : ℝ), 0] = 0 := by
        change χ1 3 * χ2 0 = 0
        have h0 : χ1 3 = 0 := χ1.zero_of_le_dist (by rw [Real.dist_eq]; norm_num [χ1])
        simp [h0]
      simp [hχ1, hχ3]
    rw [← heq_ibp]
    exact tendsto_nhds_unique (hlim_true.congr' (by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with r hr; exact hconst r hr)) hlim_const
  have hconv_neg : convectiveWeakPairing v φ < 0 := by
    rw [hconv_val, neg_lt_zero]
    refine intervalIntegral.integral_pos (by norm_num) ?_ ?_ ?_
    · have hcont_rpow : ContinuousOn (fun s : ℝ ↦ s ^ (-(1 / 2 : ℝ))) (Icc 1 3) :=
        fun s hs ↦ (Real.continuousAt_rpow_const _ _
          (Or.inl (by linarith [hs.1]))).continuousWithinAt
      have hcont_χ : Continuous (fun s : ℝ ↦ (χ : EuclideanSpace ℝ (Fin 2) → ℝ) !₂[s, 0]) := by
        simp_rw [finTwo_fst_eq_smul]
        exact χ.continuous.comp (continuous_id.smul continuous_const)
      exact hcont_rpow.mul hcont_χ.continuousOn
    · intro s hs
      change 0 ≤ s ^ (-(1 / 2 : ℝ)) * (χ1 s * χ2 0)
      exact mul_nonneg (Real.rpow_nonneg (by linarith [hs.1]) _)
        (mul_nonneg (χ1.nonneg' _) (χ2.nonneg' _))
    · refine ⟨2, ⟨by norm_num, by norm_num⟩, ?_⟩
      have hχ2 : (χ : EuclideanSpace ℝ (Fin 2) → ℝ) !₂[(2 : ℝ), 0] = 1 := by
        change χ1 2 * χ2 0 = 1
        rw [χ1.one_of_mem_closedBall
            (by simp only [mem_closedBall, dist_self]; exact χ1.rIn_pos.le),
          χ2.one_of_mem_closedBall
            (by simp only [mem_closedBall, dist_self]; exact χ2.rIn_pos.le),
          mul_one]
      rw [hχ2, mul_one]
      exact Real.rpow_pos_of_pos (by norm_num) _
  intro L hL
  have hpaper_zero : Tendsto (fun r : ℝ ↦
      circleMomentumFlux v (φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) r +
        ∫ s in Ioi r,
          ((1 / 2) * (‖vPlus s‖ ^ 2 - ‖vMinus s‖ ^ 2) *
              (φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) !₂[s, 0] 0 +
            ⟪(φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) !₂[s, 0],
              vPlus s - vMinus s⟫_ℝ * vPlus s 1))
      (𝓝[>] 0) (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with r hr
    have hcirc0 : circleMomentumFlux v
        (φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) r = 0 := by
      rw [circleMomentumFlux_def, intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ))
        (fun θ _ ↦ ?_), intervalIntegral.integral_zero]
      have hxmem : ofComplex (circleMap 0 r θ) ∈
          Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) r := by
        rw [Metric.mem_closedBall, dist_zero_right, norm_ofComplex,
          norm_circleMap_zero, abs_of_pos hr.1]
      simp [hφ_zero_ball r hr _ hxmem]
    simp [hcirc0, hφ_slit_fst_zero, vPlus]
  have hL0 : L = 0 := tendsto_nhds_unique hL hpaper_zero
  linarith

end Papers.arxiv_2305_15356
