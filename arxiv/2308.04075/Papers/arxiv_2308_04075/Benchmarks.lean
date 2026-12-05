module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Johan Ulander, "Boundary-preserving Lamperti-splitting schemes for some stochastic differential
equations", arXiv:2308.04075 (v2), https://arxiv.org/abs/2308.04075. Original paper copyright
(c) 2023 Johan Ulander, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2308_04075.DiscreteScheme
public import Papers.arxiv_2308_04075.SemiAnalyticScheme

import PaperLib.Probability.StochasticCalculus.ItoIntegral.Elementary
import TauCeti.Probability.Process.Patching

/-!
# Benchmark SDEs, Comparison Schemes, Stationary Boundaries, and Sharpness Witnesses

Section 5 and Appendix B of Johan Ulander, *Boundary-preserving Lamperti-splitting schemes for some
stochastic differential equations* (`arXiv:2308.04075v2`), plus Wiener-space counterexamples for
the two formula discrepancies recorded in `README.md#formalization-notes`:

1. **Scaled-noise Lamperti calculus & Nagumo bridge**: relates `lampertiTransform`, `lampertiInvOn`,
   and `lampertiTildeH` for $\lambda g$ ($\lambda > 0$) to unscaled $\Phi_g$, proves
   `IsLampertiCoeffs` for the positive-diffusion Nagumo partner, and proves the two-way Itô
   equivalence between driving by $-B$ with $+\lambda x(1 - x)$ and by $B$ with $-\lambda x(1 - x)$.
2. **Closed-form Appendix B identifications & Allen–Cahn convergence**: identifies canonical
   `lampertiTransform`, `lampertiInvOn`, and `semiAnalyticX` updates with Appendix B formulas for
   SIS, Nagumo, and Allen–Cahn, and proves Wiener-space order-$1$ $L^p(\Omega)$ and
   order-$(1-\varepsilon)$ pathwise convergence for the closed-form recursion `allenCahnSchemeX`.
3. **Comparison schemes & positive-probability boundary exit**: defines `eulerMaruyamaX`,
   `IsSemiImplicitEMStep`, `tamedEulerDrift`, `tamedEulerDiffusion`, and `tamedEulerX`, and proves
   strictly positive first-step exit probability whenever $T, M > 0$ and $\lambda g(x_0) \ne 0$.
4. **Stationary boundary points**: proves constant Itô stationarity when $f(b) = g(b) = 0$ and
   non-stationarity of $b = 0$ for Allen–Cahn when $\lambda \ne 0$.
5. **Wiener-space sharpness counterexamples**: refutes unexponentiated $L_H$ in `\label{lem:aux}`
   for all $C > 0$ (including `bdgConst 2`) at $p = 2$, and refutes omitting $+\mu$ from
   $(H(Y_r) + \mu) H'(Y_r)$ in `\label{eq:Hito1}` / `\label{eq:Hito}` almost surely for all $s > 0$.

## Main declarations

* `Papers.arxiv_2308_04075`: `lampertiTransform_const_mul`,
  `isLampertiDiffusion_const_mul`, `isLampertiCoeffs_const_mul`, `lampertiInvOn_const_mul`,
  `lampertiTildeH_const_mul`, `isLampertiCoeffs_nagumoPos`, `isFilteredPreBrownianReal_neg`,
  `isItoProcess_neg_driver_iff`, `isItoProcess_nagumo_of_isStrongSDESolution_pos`,
  `isStrongSDESolution_nagumoPos_iff`, `lampertiTransform_sis`, `lampertiInvOn_sis`,
  `semiAnalyticX_sis_succ`, `semiAnalyticX_nagumo_succ`, `lampertiTransform_allenCahn`,
  `lampertiInvOn_allenCahn`, `semiAnalyticX_allenCahn_succ`, `allenCahnSchemeX`,
  `allenCahnSchemeX_eq_semiAnalyticX`, `allenCahnSchemeX_mem_Ioo`,
  `exists_wienerSpace_allenCahn_closedFormScheme`, `eulerMaruyamaX`, `IsSemiImplicitEMStep`,
  `tamedEulerDrift`, `tamedEulerDiffusion`, `tamedEulerX`, `prob_eulerMaruyamaX_notMem_Ioo_pos`,
  `prob_tamedEulerX_notMem_Ioo_pos`, `prob_not_exists_semiImplicitEMStep_mem_Ioo_pos`,
  `prob_sis_comparisonSchemes_exit_pos`, `prob_nagumo_comparisonSchemes_exit_pos`,
  `prob_allenCahn_comparisonSchemes_exit_pos`, `isItoProcess_const_of_stationary`,
  `isItoProcess_const_sis_boundary`, `isItoProcess_const_nagumo_boundary`,
  `isItoProcess_const_allenCahn_boundary`, `allenCahn_diffusion_zero_ne_zero`,
  `not_isItoProcess_const_zero_allenCahn`,
  `exists_wienerSpace_counterexample_aux_unexponentiated`,
  `exists_wienerSpace_counterexample_aux_bdgConst`, `wienerSpace_counterexample_ito_omitting_mu`.

## Source correspondence

* `\label{sec:num}`, `\label{eq:SDEnum}` (§5): scaled-noise lemmas, `eulerMaruyamaX`,
  `IsSemiImplicitEMStep`, `tamedEulerDrift`, `tamedEulerDiffusion`, `tamedEulerX`, and
  `prob_*_exit_pos` / `prob_*_notMem_Ioo_pos`.
* `\label{sec:app-SIS}`, `\label{eq:SISy}` (App. B.1): `lampertiTransform_sis`,
  `lampertiInvOn_sis`, `semiAnalyticX_sis_succ`, `isItoProcess_const_sis_boundary`.
* `\label{sec:app-NAG}`, `\label{eq:Nany}` (App. B.2):
  `isLampertiCoeffs_nagumoPos`, `isFilteredPreBrownianReal_neg`, `isItoProcess_neg_driver_iff`,
  `semiAnalyticX_nagumo_succ`, `isItoProcess_const_nagumo_boundary`.
* `\label{sec:app-AC}`, `\label{eq:ACy}` (App. B.3): `lampertiTransform_allenCahn`,
  `lampertiInvOn_allenCahn`, `semiAnalyticX_allenCahn_succ`, `allenCahnSchemeX`,
  `exists_wienerSpace_allenCahn_closedFormScheme`, `isItoProcess_const_allenCahn_boundary`,
  `allenCahn_diffusion_zero_ne_zero`, `not_isItoProcess_const_zero_allenCahn`.

## Formalization Notes

1. Appendix A (`\label{lem:aux}`, line 874) writes $L_H$ rather than $L_H^p$; refuted on Wiener
   space by `exists_wienerSpace_counterexample_aux_unexponentiated` and `..._bdgConst`.
2. Displays preceding `\label{eq:Hito1}` (line 369) and `\label{eq:Hito}` (line 609) write
   $H(Y_r) H'(Y_r)$ rather than $(H(Y_r) + \mu) H'(Y_r)$; refuted on Wiener space for $\mu = 1$ by
   `wienerSpace_counterexample_ito_omitting_mu`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti TauCeti.Finance TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2308_04075

/-! ### 1. Scaled-Noise Lamperti Transformation and Nagumo Sign-Flipped Bridge -/

section ScaledNoiseAndNagumoBridge

/-- Scaling the diffusion coefficient by `lam` rescales `lampertiTransform` by `lam⁻¹`. -/
theorem lampertiTransform_const_mul (lam : ℝ) (g : ℝ → ℝ) (w₀ x : ℝ) :
    lampertiTransform (fun u ↦ lam * g u) w₀ x = lam⁻¹ * lampertiTransform g w₀ x := by
  simp only [lampertiTransform_apply, mul_inv, intervalIntegral.integral_const_mul]

/-- Positive noise scaling `0 < lam` preserves `IsLampertiDiffusion l r`. -/
theorem isLampertiDiffusion_const_mul {l r : ℝ} {g : ℝ → ℝ} (hg : IsLampertiDiffusion l r g)
    {lam : ℝ} (hlam : 0 < lam) : IsLampertiDiffusion l r (fun x ↦ lam * g x) := by
  rw [isLampertiDiffusion_iff]
  refine ⟨hg.lt, contDiffOn_const.mul hg.contDiffOn,
    fun x hx ↦ mul_pos hlam (hg.pos_of_mem_Ioo hx), fun w₀ hw₀ ↦ ?_⟩
  rw [funext (lampertiTransform_const_mul lam g w₀)]
  exact ⟨Tendsto.const_mul_atBot (inv_pos.mpr hlam) (hg.tendsto_atBot hw₀),
    Tendsto.const_mul_atTop (inv_pos.mpr hlam) (hg.tendsto_atTop hw₀)⟩

/-- Positive noise scaling `0 < lam` preserves `IsLampertiCoeffs l r`. -/
theorem isLampertiCoeffs_const_mul {l r : ℝ} {f g : ℝ → ℝ} (hfg : IsLampertiCoeffs l r f g)
    {lam : ℝ} (hlam : 0 < lam) : IsLampertiCoeffs l r f (fun x ↦ lam * g x) := by
  rw [isLampertiCoeffs_iff]; obtain ⟨Ll, Lr, hLl, hLr⟩ := hfg.boundaryDecay
  have hdiv : (fun x ↦ f x / (lam * g x)) = fun x ↦ lam⁻¹ * (f x / g x) := by
    ext x; rw [div_mul_eq_div_div_swap, inv_mul_eq_div]
  exact ⟨hfg.drift, isLampertiDiffusion_const_mul hfg.diffusion hlam,
    ⟨lam⁻¹ * Ll, lam⁻¹ * Lr, hdiv ▸ hLl.const_mul lam⁻¹, hdiv ▸ hLr.const_mul lam⁻¹⟩⟩

/-- Inverse Lamperti transform under positive noise scaling: `Φ_{λ g}⁻¹(z) = Φ_g⁻¹(λ z)`. -/
theorem lampertiInvOn_const_mul {l r : ℝ} {g : ℝ → ℝ} (hg : IsLampertiDiffusion l r g)
    {w₀ : ℝ} (hw₀ : w₀ ∈ Ioo l r) {lam : ℝ} (hlam : 0 < lam) (z : ℝ) :
    lampertiInvOn l r (fun x ↦ lam * g x) w₀ z = lampertiInvOn l r g w₀ (lam * z) := by
  have hx := lampertiInvOn_mem_Ioo hg hw₀ (lam * z)
  have htr : lampertiTransform (fun x ↦ lam * g x) w₀ (lampertiInvOn l r g w₀ (lam * z)) = z := by
    rw [lampertiTransform_const_mul, lampertiTransform_lampertiInvOn hg hw₀,
      inv_mul_cancel_left₀ hlam.ne']
  exact (congrArg (lampertiInvOn l r (fun x ↦ lam * g x) w₀) htr.symm).trans
    (lampertiInvOn_lampertiTransform (isLampertiDiffusion_const_mul hg hlam) hw₀ hx)

/-- Reduced unshifted drift `lampertiTildeH` under positive noise scaling `0 < lam`. -/
theorem lampertiTildeH_const_mul {l r : ℝ} (f : ℝ → ℝ) {g : ℝ → ℝ}
    (hg : IsLampertiDiffusion l r g) {w₀ : ℝ} (hw₀ : w₀ ∈ Ioo l r)
    {lam : ℝ} (hlam : 0 < lam) (z : ℝ) :
    lampertiTildeH l r f (fun x ↦ lam * g x) w₀ z =
      lam⁻¹ * (f (lampertiInvOn l r g w₀ (lam * z)) / g (lampertiInvOn l r g w₀ (lam * z)) -
        (lam ^ 2 / 2) * deriv g (lampertiInvOn l r g w₀ (lam * z))) := by
  have hne := hg.ne_zero_of_mem_Ioo (lampertiInvOn_mem_Ioo hg hw₀ (lam * z))
  rw [lampertiTildeH_apply, lampertiInvOn_const_mul hg hw₀ hlam z, deriv_const_mul_field lam]
  field_simp [hlam.ne', hne]

/-- The positive-diffusion Nagumo partner `(-x(1 - x)², λ x(1 - x))` (`λ > 0`) satisfies
`IsLampertiCoeffs 0 1`. -/
theorem isLampertiCoeffs_nagumoPos {lam : ℝ} (hlam : 0 < lam) :
    IsLampertiCoeffs 0 1 (fun x ↦ -x * (1 - x) ^ 2) (fun x ↦ lam * x * (1 - x)) := by
  rw [show (fun x : ℝ ↦ -x * (1 - x) ^ 2) = fun x ↦ (x - 0) ^ 1 * (x - 1) ^ 2 * (-1) by ext x; ring,
    show (fun x : ℝ ↦ lam * x * (1 - x)) = fun x ↦ (x - 0) ^ 1 * (x - 1) ^ 1 * (-lam) by
      ext x; ring]
  refine isLampertiCoeffs_of_poly_factors zero_lt_one le_rfl le_rfl le_rfl (by norm_num)
    contDiffOn_const (fun _ _ ↦ neg_ne_zero.mpr hlam.ne') (fun x hx ↦ ?_) contDiffOn_const
  calc 0 < lam * x * (1 - x) := mul_pos (mul_pos hlam hx.1) (sub_pos.mpr hx.2)
    _ = (x - 0) ^ 1 * (x - 1) ^ 1 * (-lam) := by ring

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}

/-- Negating a filtered pre-Brownian motion `B` yields a filtered pre-Brownian motion `-B`. -/
theorem isFilteredPreBrownianReal_neg (hB : IsFilteredPreBrownianReal ℱ B P) :
    IsFilteredPreBrownianReal ℱ (fun t ω ↦ -B t ω) P := by
  have hadapt : Adapted ℱ (fun t ω ↦ -B t ω) := fun t ↦ (hB.adapted t).neg
  refine hadapt.isFilteredPreBrownianReal (hB.eval_zero_ae_eq_zero.mono fun _ h0 ↦ by simp [h0])
    (fun s t hst ↦ ?_) (fun s t hst ↦ ?_)
  · have hneg := gaussianReal_neg (hB.hasLaw_sub_of_le hst); rw [neg_zero] at hneg
    exact hneg.congr (.of_forall fun ω ↦ by simp [sub_eq_add_neg, add_comm])
  · rw [show ((fun ω ↦ -B t ω) - (fun ω ↦ -B s ω)) = (fun x : ℝ ↦ -x) ∘ (B t - B s) by
      ext ω; simp [sub_eq_add_neg, add_comm], ← MeasurableSpace.comap_comp]
    exact indep_of_indep_of_le_left (hB.indep_sub hst)
      (MeasurableSpace.comap_mono measurable_neg.comap_le)

private lemma itoIntegral_neg_driver_indist {H : ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredPreBrownianReal ℱ B P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ B t ω))
    (hH : BrownianIntegrable ℱ P H) :
    (isFilteredPreBrownianReal_neg hB).itoIntegral H ≡ᵐ[P] -hB.itoIntegral H := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  have hc_neg : ∀ᵐ ω ∂P, Continuous (fun t ↦ -B t ω) := hc.mono fun _ hω ↦ hω.neg
  have hI_neg : IsBrownianItoIntegral ℱ (fun t ω ↦ -B t ω) P H (-hB.itoIntegral H) := by
    rw [isBrownianItoIntegral_iff]
    refine ⟨(hB.martingale_itoIntegral hc hH).neg,
      (hB.isStronglyPredictable_itoIntegral hc hH).neg,
      (hB.ae_continuous_itoIntegral hc hH).mono fun _ hω ↦ hω.neg,
      fun t ↦ (hB.memLp_itoIntegral hc hH t).neg, fun t n τ a hτ ha ha₂ ht ↦ ?_⟩
    refine ((hB.isBrownianItoIntegral_itoIntegral hc hH).tendsto_simpleGains
      t n τ a hτ ha ha₂ ht).congr fun m ↦ ?_
    have hneg_gains : simpleGains (τ m) (n m) (a m) (fun s ω ↦ -B s ω) t - (-hB.itoIntegral H) t =
        -(simpleGains (τ m) (n m) (a m) B t - hB.itoIntegral H t) := by
      ext ω; simp only [Pi.sub_apply, Pi.neg_apply, simpleGains_def]
      rw [show (∑ j ∈ Finset.range (n m),
            a m j ω * (-B (min (τ m (j + 1)) t) ω - -B (min (τ m j) t) ω)) =
          -(∑ j ∈ Finset.range (n m),
            a m j ω * (B (min (τ m (j + 1)) t) ω - B (min (τ m j) t) ω)) by
        rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by ring]; ring
    rw [hneg_gains, eLpNorm_neg]
  exact ((isFilteredPreBrownianReal_neg hB).indist_of_isBrownianItoIntegral hc_neg hH hI_neg).symm

private lemma localItoIntegral_neg_driver_indist {σ : ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredPreBrownianReal ℱ B P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ B t ω))
    (hσ : LocallyBrownianIntegrable ℱ P σ) :
    (isFilteredPreBrownianReal_neg hB).localItoIntegral σ ≡ᵐ[P]
      hB.localItoIntegral (fun t ω ↦ -σ t ω) := by
  classical
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  let hB_neg := isFilteredPreBrownianReal_neg hB
  have hc_neg : ∀ᵐ ω ∂P, Continuous (fun t ↦ -B t ω) := hc.mono fun _ hω ↦ hω.neg
  obtain ⟨τ, hτ_loc, _, _, hτ_bi⟩ := hσ.exists_isLocalizingSequence_brownianIntegrable
  refine indist_of_ae_eq_before_lifetimes hτ_loc.tendsto_top fun n ↦ ?_
  let στ : ℝ≥0 → Ω → ℝ := fun t ω ↦ if (t : WithTop ℝ≥0) ≤ τ n ω then σ t ω else 0
  have hneg_στ : (fun (t : ℝ≥0) ω ↦ if (t : WithTop ℝ≥0) ≤ τ n ω then (-σ) t ω else 0) =
      fun t ω ↦ (-1 : ℝ) * στ t ω := by
    ext t ω; dsimp only [Pi.neg_apply, στ]
    by_cases h : (t : WithTop ℝ≥0) ≤ τ n ω <;>
      [rw [ite_eq_left h, ite_eq_left h]; rw [ite_eq_right h, ite_eq_right h]] <;> ring
  have hs1 := hB_neg.stoppedProcess_localItoIntegral_eq_itoIntegral_indist hc_neg hσ
    (hτ_loc.isStoppingTime n) (hτ_bi n)
  have hs4 := hB.stoppedProcess_localItoIntegral_eq_itoIntegral_indist hc hσ.neg
    (hτ_loc.isStoppingTime n) (by rw [hneg_στ]; exact (hτ_bi n).const_mul (-1))
  rw [hneg_στ] at hs4
  filter_upwards [hs1, itoIntegral_neg_driver_indist hB hc (hτ_bi n),
    hB.itoIntegral_const_mul_indist hc (hτ_bi n) (-1), hs4] with ω e1 e2 e3 e4 t ht
  have a1 := e1 t; have a2 := e2 t; have a3 := e3 t; have a4 := e4 t
  rw [stoppedProcess_eq_of_le ht] at a1 a4
  dsimp only [hB_neg, Pi.neg_apply, στ] at a1 a2 a3 a4
  change (isFilteredPreBrownianReal_neg hB).localItoIntegral σ t ω = hB.localItoIntegral (-σ) t ω
  linarith

private lemma isItoProcess_of_neg_driver {X μ σ : ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredPreBrownianReal ℱ B P) (hX : IsItoProcess ℱ (fun t ω ↦ -B t ω) P X μ σ) :
    IsItoProcess ℱ B P X μ (fun t ω ↦ -σ t ω) := by
  have hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ B t ω) :=
    hX.ae_continuous_W.mono fun _ hω ↦ hω.neg.congr fun t ↦ neg_neg (B t _)
  have hloc : hX.isFilteredPreBrownian.localItoIntegral σ =
      (isFilteredPreBrownianReal_neg hB).localItoIntegral σ := rfl
  rw [isItoProcess_iff]
  refine ⟨hB, hc, hX.isStronglyPredictable_X, hX.ae_continuous_X, hX.stronglyPredictable_drift,
    hX.ae_integrableOn_drift, hX.locallyBrownianIntegrable_diff.neg, ?_⟩
  filter_upwards [hX.eq_indist,
    localItoIntegral_neg_driver_indist hB hc hX.locallyBrownianIntegrable_diff] with ω heq hneg t
  rw [hloc] at heq; exact (heq t).trans (by rw [hneg t])

/-- **Sign-flipped Brownian Itô-process equivalence**: `X` satisfies `dX = μ dt + σ d(-B)` iff `X`
satisfies `dX = μ dt + (-σ) dB`. -/
theorem isItoProcess_neg_driver_iff {X μ σ : ℝ≥0 → Ω → ℝ} (hB : IsFilteredPreBrownianReal ℱ B P) :
    IsItoProcess ℱ (fun t ω ↦ -B t ω) P X μ σ ↔ IsItoProcess ℱ B P X μ (fun t ω ↦ -σ t ω) := by
  refine ⟨isItoProcess_of_neg_driver hB, fun h ↦ ?_⟩
  have hB_nn : (fun t ω ↦ - -B t ω) = B := by ext t ω; exact neg_neg _
  have hσ_nn : (fun t ω ↦ - -σ t ω) = σ := by ext t ω; exact neg_neg _
  have h' := isItoProcess_of_neg_driver (isFilteredPreBrownianReal_neg hB) (hB_nn.symm ▸ h)
  rwa [hσ_nn] at h'

/-- Any strong solution `X` of the positive-diffusion Nagumo SDE driven by `-B` solves the original
Nagumo Itô SDE `dX_t = -X_t(1 - X_t)² dt - λ X_t(1 - X_t) dB_t` driven by `B`. -/
theorem isItoProcess_nagumo_of_isStrongSDESolution_pos (hB : IsFilteredPreBrownianReal ℱ B P)
    {lam x₀ : ℝ} {X : ℝ≥0 → Ω → ℝ}
    (hX : IsStrongSDESolution ℱ (fun t ω ↦ -B t ω) P 0 1
      (fun x ↦ -x * (1 - x) ^ 2) (fun x ↦ lam * x * (1 - x)) x₀ X) :
    IsItoProcess ℱ B P X (fun t ω ↦ -X t ω * (1 - X t ω) ^ 2)
      (fun t ω ↦ -lam * X t ω * (1 - X t ω)) := by
  have hito := (isItoProcess_neg_driver_iff hB).mp hX.isItoProcess
  rwa [show (fun t ω ↦ -(lam * X t ω * (1 - X t ω))) =
    fun t ω ↦ -lam * X t ω * (1 - X t ω) by ext t ω; ring] at hito

/-- Two-way equivalence between strong solutions on `(0, 1)` of the positive-diffusion Nagumo SDE
driven by `-B` and `(0, 1)`-valued strong solutions of the original Nagumo Itô SDE driven by `B`. -/
theorem isStrongSDESolution_nagumoPos_iff (hB : IsFilteredPreBrownianReal ℱ B P)
    {lam x₀ : ℝ} {X : ℝ≥0 → Ω → ℝ} :
    IsStrongSDESolution ℱ (fun t ω ↦ -B t ω) P 0 1
        (fun x ↦ -x * (1 - x) ^ 2) (fun x ↦ lam * x * (1 - x)) x₀ X ↔
      IsItoProcess ℱ B P X (fun t ω ↦ -X t ω * (1 - X t ω) ^ 2)
          (fun t ω ↦ -lam * X t ω * (1 - X t ω)) ∧
        (X 0 =ᵐ[P] fun _ ↦ x₀) ∧ (∀ᵐ ω ∂P, ∀ t : ℝ≥0, X t ω ∈ Ioo 0 1) := by
  rw [isStrongSDESolution_iff, isItoProcess_neg_driver_iff hB,
    show (fun t ω ↦ -(lam * X t ω * (1 - X t ω))) =
      fun t ω ↦ -lam * X t ω * (1 - X t ω) by ext t ω; ring]

end ScaledNoiseAndNagumoBridge

/-! ### 2. Identification of Closed-Form Appendix B Formulas and Allen–Cahn Convergence -/

section ClosedFormIdentifications

private lemma isLampertiDiffusion_sis_unit : IsLampertiDiffusion 0 1 (fun u ↦ u * (1 - u)) := by
  simpa only [one_mul] using (isLampertiCoeffs_sis zero_lt_one).diffusion

private lemma isLampertiDiffusion_allenCahn_unit :
    IsLampertiDiffusion (-1) 1 (fun u ↦ 1 - u ^ 2) := by
  simpa only [one_mul] using (isLampertiCoeffs_allenCahn zero_lt_one).diffusion

private lemma semiAnalyticX_scaled_succ_eq {Ω : Type*} {l r : ℝ} {f g₀ g : ℝ → ℝ}
    (hfg : IsLampertiCoeffs l r f g) (hg₀ : IsLampertiDiffusion l r g₀)
    {lam c : ℝ} (hlam : 0 < lam) (hc_sq : c * c = 1) (hg_eq : g = fun x ↦ lam * g₀ x)
    {w₀ : ℝ} (hw₀ : w₀ ∈ Ioo l r) (μ x₀ : ℝ) (T : ℝ≥0) (M : ℕ) (B : ℝ≥0 → Ω → ℝ) (m : ℕ) (ω : Ω)
    {y_ode : ℝ → ℝ} (hy_init : y_ode (gridTime T M m) =
      c * lampertiTransform g₀ w₀ (semiAnalyticX l r f g w₀ μ x₀ T M B m ω))
    (hy_deriv : ∀ t, HasDerivAt y_ode
      (c * lam * lampertiH l r f g w₀ μ (c * lam⁻¹ * y_ode t)) t) :
    semiAnalyticX l r f g w₀ μ x₀ T M B (m + 1) ω =
      lampertiInvOn l r g₀ w₀ (c * y_ode (gridTime T M (m + 1)) +
        lam * μ * ((gridTime T M (m + 1) : ℝ) - (gridTime T M m : ℝ)) +
        lam * (B (gridTime T M (m + 1)) ω - B (gridTime T M m) ω)) := by
  let t_m : ℝ := gridTime T M m; let γ : ℝ → ℝ := fun s ↦ c * lam⁻¹ * y_ode (t_m + s)
  have hγ_deriv : ∀ s, HasDerivAt γ (lampertiH l r f g w₀ μ (γ s)) s := fun s ↦
    (((hy_deriv (t_m + s)).comp s ((hasDerivAt_id s).const_add t_m)).const_mul
      (c * lam⁻¹)).congr_deriv (by
      dsimp only [γ]
      calc c * lam⁻¹ * (c * lam * lampertiH l r f g w₀ μ (c * lam⁻¹ * y_ode (t_m + s)) * 1)
          = (c * c) * (lam⁻¹ * lam) * lampertiH l r f g w₀ μ (c * lam⁻¹ * y_ode (t_m + s)) := by
              ring
        _ = lampertiH l r f g w₀ μ (c * lam⁻¹ * y_ode (t_m + s)) := by
              rw [hc_sq, inv_mul_cancel₀ hlam.ne', one_mul, one_mul])
  have hγ_zero : γ 0 = semiAnalyticY l r f g w₀ μ x₀ T M B m ω := by
    dsimp only [γ, t_m]; rw [add_zero, hy_init,
      show c * lam⁻¹ * (c * lampertiTransform g₀ w₀ _) =
        (c * c) * (lam⁻¹ * lampertiTransform g₀ w₀ _) by ring,
      hc_sq, one_mul, ← lampertiTransform_const_mul lam g₀ w₀, ← hg_eq]
    exact lampertiTransform_semiAnalyticX f hfg.diffusion hw₀ μ x₀ T M B m ω
  have hflow := congrFun
    (ODE.eq_globalSolution (lampertiH l r f g w₀ μ) (lipschitzWith_lampertiH hfg hw₀ μ) hγ_deriv)
    (gridStep T M : ℝ)
  rw [hγ_zero] at hflow
  have ht_add : t_m + (gridStep T M : ℝ) = (gridTime T M (m + 1) : ℝ) := by
    dsimp only [t_m]; linarith [gridTime_succ_sub_coe T M m]
  rw [semiAnalyticX_apply, semiAnalyticY_succ hfg hw₀, ← hflow, hg_eq,
    lampertiInvOn_const_mul hg₀ hw₀ hlam]
  congr 1; dsimp only [γ]; rw [ht_add, ← gridTime_succ_sub_coe T M m]; field_simp [hlam.ne']

/-- Exact identification of `lampertiTransform` on `(0, 1)` for `g(u) = u(1 - u)` with `sisPhi`. -/
theorem lampertiTransform_sis {w₀ x : ℝ} (hw₀ : w₀ ∈ Ioo 0 1) (hx : x ∈ Ioo 0 1) :
    lampertiTransform (fun u ↦ u * (1 - u)) w₀ x = sisPhi w₀ x := by
  have hsub : uIcc w₀ x ⊆ Ioo 0 1 := fun _ hu ↦
    ⟨lt_of_lt_of_le (lt_min hw₀.1 hx.1) hu.1, lt_of_le_of_lt hu.2 (max_lt hw₀.2 hx.2)⟩
  let F : ℝ → ℝ := fun u ↦ Real.log u - Real.log (1 - u)
  have hderiv : ∀ u ∈ uIcc w₀ x, HasDerivAt F ((u * (1 - u))⁻¹) u := fun u hu ↦ by
    have hu0 : 0 < u := (hsub hu).1; have hu1 : 0 < 1 - u := sub_pos.mpr (hsub hu).2
    have hd : HasDerivAt F (u⁻¹ - (0 - 1) / (1 - u)) u := (Real.hasDerivAt_log hu0.ne').sub
      (((hasDerivAt_const u 1).sub (hasDerivAt_id u)).log hu1.ne')
    exact hd.congr_deriv (by field_simp [hu0.ne', hu1.ne']; ring)
  have hint : IntervalIntegrable (fun u ↦ (u * (1 - u))⁻¹) volume w₀ x :=
    ((continuousOn_id.mul (continuousOn_const.sub continuousOn_id)).inv₀
      fun u hu ↦ mul_ne_zero (hsub hu).1.ne' (sub_pos.mpr (hsub hu).2).ne').intervalIntegrable
  rw [lampertiTransform_apply, intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint,
    sisPhi_apply]; dsimp only [F]; ring

/-- Exact identification of `lampertiInvOn` for `g(u) = u(1 - u)` on `(0, 1)` with `sisPhiInv`. -/
theorem lampertiInvOn_sis {w₀ : ℝ} (hw₀ : w₀ ∈ Ioo 0 1) (y : ℝ) :
    lampertiInvOn 0 1 (fun u ↦ u * (1 - u)) w₀ y = sisPhiInv w₀ y := by
  have hx := sisPhiInv_mem_Ioo hw₀ y
  have htr : lampertiTransform (fun u ↦ u * (1 - u)) w₀ (sisPhiInv w₀ y) = y := by
    rw [lampertiTransform_sis hw₀ hx, sisPhi_sisPhiInv hw₀ y]
  exact (congrArg (lampertiInvOn 0 1 (fun u ↦ u * (1 - u)) w₀) htr.symm).trans
    (lampertiInvOn_lampertiTransform isLampertiDiffusion_sis_unit hw₀ hx)

/-- **Exact closed-form identification for the SIS SDE**: for `λ > 0` and
`w₀ ∈ (0, 1)`, `semiAnalyticX` with `μ = (1 - λ² / 2) / λ` matches Appendix B.1. -/
theorem semiAnalyticX_sis_succ {Ω : Type*} {lam w₀ : ℝ} (hlam : 0 < lam) (hw₀ : w₀ ∈ Ioo 0 1)
    (x₀ : ℝ) (T : ℝ≥0) (M : ℕ) (B : ℝ≥0 → Ω → ℝ) (m : ℕ) (ω : Ω) :
    let x_m := semiAnalyticX 0 1 (fun x ↦ x * (1 - x)) (fun x ↦ lam * x * (1 - x))
      w₀ ((1 - lam ^ 2 / 2) / lam) x₀ T M B m ω
    let t_m : ℝ := gridTime T M m; let t_next : ℝ := gridTime T M (m + 1)
    let dB : ℝ := B (gridTime T M (m + 1)) ω - B (gridTime T M m) ω
    semiAnalyticX 0 1 (fun x ↦ x * (1 - x)) (fun x ↦ lam * x * (1 - x))
        w₀ ((1 - lam ^ 2 / 2) / lam) x₀ T M B (m + 1) ω =
      (Real.exp ((1 - lam ^ 2 / 2) * (t_next - t_m)) * Real.exp (lam * dB)) /
        (Real.exp ((1 - lam ^ 2 / 2) * (t_next - t_m)) * Real.exp (lam * dB) +
          Real.lambertW ((1 - x_m) * Real.exp ((1 - x_m) / x_m) /
            (x_m * Real.exp (lam ^ 2 * (t_next - t_m))))) := by
  intro x_m t_m t_next dB
  let f : ℝ → ℝ := fun x ↦ x * (1 - x); let g : ℝ → ℝ := fun x ↦ lam * x * (1 - x)
  let μ : ℝ := (1 - lam ^ 2 / 2) / lam
  have hg_eq : g = fun x ↦ lam * f x := by ext x; dsimp only [g, f]; ring
  have hfg := isLampertiCoeffs_sis hlam
  have hx_m : x_m ∈ Ioo 0 1 := semiAnalyticX_mem_Ioo f hfg.diffusion hw₀ μ x₀ T M B m ω
  have hH_eq : ∀ z : ℝ, lampertiH 0 1 f g w₀ μ z = lam * sisPhiInv w₀ (lam * z) := fun z ↦ by
    rw [lampertiH_apply, hg_eq, lampertiTildeH_const_mul f isLampertiDiffusion_sis_unit hw₀ hlam z,
      lampertiInvOn_sis hw₀ (lam * z), sisDrift_identity lam (sisPhiInv_mem_Ioo hw₀ (lam * z))]
    dsimp only [μ]; field_simp [hlam.ne']; ring
  rw [semiAnalyticX_scaled_succ_eq hfg isLampertiDiffusion_sis_unit hlam (mul_one 1) hg_eq hw₀ μ x₀
      T M B m ω (y_ode := sisODE w₀ lam x_m t_m)
      (by rw [one_mul, sisODE_init hw₀ hx_m, lampertiTransform_sis hw₀ hx_m])
      (fun t ↦ (hasDerivAt_sisODE hw₀ hx_m lam t_m t).congr_deriv (by
        rw [one_mul, one_mul, hH_eq, mul_inv_cancel_left₀ hlam.ne']; ring)),
    lampertiInvOn_sis hw₀, one_mul,
    show lam * μ = 1 - lam ^ 2 / 2 by dsimp only [μ]; field_simp [hlam.ne']]
  exact sisPhiInv_oneStep_eq hw₀ hx_m lam t_m t_next dB

/-- **Exact closed-form identification for the Nagumo SDE**: for `λ > 0`
and `w₀ ∈ (0, 1)`, `semiAnalyticX` for the positive-diffusion Nagumo partner driven by `-B` with
`μ = -(1 + λ² / 2) / λ` matches Appendix B.2. -/
theorem semiAnalyticX_nagumo_succ {Ω : Type*} {lam w₀ : ℝ} (hlam : 0 < lam) (hw₀ : w₀ ∈ Ioo 0 1)
    (x₀ : ℝ) (T : ℝ≥0) (M : ℕ) (B : ℝ≥0 → Ω → ℝ) (m : ℕ) (ω : Ω) :
    let B_neg : ℝ≥0 → Ω → ℝ := fun t ω' ↦ -B t ω'
    let x_m := semiAnalyticX 0 1 (fun x ↦ -x * (1 - x) ^ 2) (fun x ↦ lam * x * (1 - x))
      w₀ (-(1 + lam ^ 2 / 2) / lam) x₀ T M B_neg m ω
    let t_m : ℝ := gridTime T M m; let t_next : ℝ := gridTime T M (m + 1)
    let dB : ℝ := B (gridTime T M (m + 1)) ω - B (gridTime T M m) ω
    semiAnalyticX 0 1 (fun x ↦ -x * (1 - x) ^ 2) (fun x ↦ lam * x * (1 - x))
        w₀ (-(1 + lam ^ 2 / 2) / lam) x₀ T M B_neg (m + 1) ω =
      (Real.lambertW ((1 - x_m) * Real.exp ((1 - x_m) / x_m) /
          (x_m * Real.exp ((1 + lam ^ 2) * (t_next - t_m)))) *
        Real.exp ((1 + lam ^ 2 / 2) * (t_next - t_m) + lam * dB) + 1)⁻¹ := by
  intro B_neg x_m t_m t_next dB
  let f : ℝ → ℝ := fun x ↦ -x * (1 - x) ^ 2; let g₀ : ℝ → ℝ := fun x ↦ x * (1 - x)
  let g : ℝ → ℝ := fun x ↦ lam * x * (1 - x); let μ : ℝ := -(1 + lam ^ 2 / 2) / lam
  have hg_eq : g = fun x ↦ lam * g₀ x := by ext x; dsimp only [g, g₀]; ring
  have hfg := isLampertiCoeffs_nagumoPos hlam
  have hx_m : x_m ∈ Ioo 0 1 := semiAnalyticX_mem_Ioo f hfg.diffusion hw₀ μ x₀ T M B_neg m ω
  have hnag_inv : ∀ u : ℝ, sisPhiInv w₀ (-u) = nagumoPhiInv w₀ u := fun u ↦ by
    rw [sisPhiInv_apply, nagumoPhiInv_apply, Real.exp_neg]
    calc w₀ * (Real.exp u)⁻¹ / (w₀ * (Real.exp u)⁻¹ + (1 - w₀))
        = (w₀ * (Real.exp u)⁻¹ * Real.exp u) / ((w₀ * (Real.exp u)⁻¹ + (1 - w₀)) * Real.exp u) :=
          (mul_div_mul_right _ _ (Real.exp_pos u).ne').symm
      _ = w₀ / ((1 - w₀) * Real.exp u + w₀) := by
          rw [mul_assoc, inv_mul_cancel₀ (Real.exp_pos u).ne', mul_one, add_mul, mul_assoc,
            inv_mul_cancel₀ (Real.exp_pos u).ne', mul_one, add_comm]
  have hH_eq : ∀ z : ℝ,
      lampertiH 0 1 f g w₀ μ z = ((1 + lam ^ 2) / lam) * nagumoPhiInv w₀ (-(lam * z)) := fun z ↦ by
    set x := sisPhiInv w₀ (lam * z); have hx := sisPhiInv_mem_Ioo hw₀ (lam * z)
    have hx0 : x ≠ 0 := hx.1.ne'; have hx1 : 1 - x ≠ 0 := (sub_pos.mpr hx.2).ne'
    have hd_g₀ : deriv g₀ x = 1 - 2 * x :=
      (((hasDerivAt_id x).mul ((hasDerivAt_const x 1).sub (hasDerivAt_id x))).congr_deriv
        (by dsimp only [Pi.sub_apply, id_eq]; ring)).deriv
    rw [lampertiH_apply, hg_eq, lampertiTildeH_const_mul f isLampertiDiffusion_sis_unit hw₀ hlam z,
      lampertiInvOn_sis hw₀ (lam * z), ← hnag_inv (-(lam * z)), neg_neg]
    change lam⁻¹ * (f x / g₀ x - lam ^ 2 / 2 * deriv g₀ x) - μ = ((1 + lam ^ 2) / lam) * x
    rw [hd_g₀]; dsimp only [f, g₀, μ]; field_simp [hlam.ne', hx0, hx1]; ring
  rw [semiAnalyticX_scaled_succ_eq hfg isLampertiDiffusion_sis_unit hlam (by norm_num : (-1 : ℝ) *
        -1 = 1) hg_eq hw₀ μ x₀ T M B_neg m ω (y_ode := nagumoODE w₀ lam x_m t_m)
      (by rw [nagumoODE_init hw₀ hx_m, lampertiTransform_sis hw₀ hx_m, nagumoPhi_apply,
            sisPhi_apply]; ring)
      (fun t ↦ (hasDerivAt_nagumoODE hw₀ hx_m lam t_m t).congr_deriv (by
        rw [hH_eq, show -(lam * (-1 * lam⁻¹ * nagumoODE w₀ lam x_m t_m t)) =
          nagumoODE w₀ lam x_m t_m t by field_simp [hlam.ne']]; field_simp [hlam.ne'])),
    lampertiInvOn_sis hw₀,
    show -1 * nagumoODE w₀ lam x_m t_m t_next + lam * μ * (t_next - t_m) +
        lam * (B_neg (gridTime T M (m + 1)) ω - B_neg (gridTime T M m) ω) =
      -(nagumoODE w₀ lam x_m t_m t_next + (1 + lam ^ 2 / 2) * (t_next - t_m) + lam * dB) by
      dsimp only [μ, B_neg, dB]; field_simp [hlam.ne']; ring,
    hnag_inv]
  exact nagumoPhiInv_oneStep_eq hw₀ hx_m lam t_m t_next dB

/-- Exact identification of `lampertiTransform` on `(-1, 1)` anchored at `0` for `g(u) = 1 - u²`
with `allenCahnPhi`. -/
theorem lampertiTransform_allenCahn {x : ℝ} (hx : x ∈ Ioo (-1) 1) :
    lampertiTransform (fun u ↦ 1 - u ^ 2) 0 x = allenCahnPhi x := by
  have h0 : (0 : ℝ) ∈ Ioo (-1) 1 := ⟨by norm_num, by norm_num⟩
  have hsub : uIcc 0 x ⊆ Ioo (-1) 1 := fun _ hu ↦
    ⟨lt_of_lt_of_le (lt_min h0.1 hx.1) hu.1, lt_of_le_of_lt hu.2 (max_lt h0.2 hx.2)⟩
  have hderiv : ∀ u ∈ uIcc 0 x, HasDerivAt allenCahnPhi ((1 - u ^ 2)⁻¹) u := fun u hu ↦ by
    have hu1 : 0 < 1 + u := by linarith [(hsub hu).1]
    have hu2 : 0 < 1 - u := by linarith [(hsub hu).2]
    have hd : HasDerivAt (fun y ↦ (1 / 2) * (Real.log (1 + y) - Real.log (1 - y)))
        ((1 / 2) * ((0 + 1) / (1 + u) - (0 - 1) / (1 - u))) u :=
      ((((hasDerivAt_const u 1).add (hasDerivAt_id u)).log hu1.ne').sub
        (((hasDerivAt_const u 1).sub (hasDerivAt_id u)).log hu2.ne')).const_mul (1 / 2)
    rw [allenCahnPhi_def]
    exact hd.congr_deriv (by
      rw [show 1 - u ^ 2 = (1 + u) * (1 - u) by ring]; field_simp [hu1.ne', hu2.ne']; ring)
  have hint : IntervalIntegrable (fun u ↦ (1 - u ^ 2)⁻¹) volume 0 x :=
    ((continuousOn_const.sub (continuousOn_id.pow 2)).inv₀ fun u hu ↦ by
      dsimp only [Pi.sub_apply, Pi.pow_apply, id_eq]; nlinarith [(hsub hu).1, (hsub hu).2]
      ).intervalIntegrable
  rw [lampertiTransform_apply, intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint,
    show allenCahnPhi 0 = 0 by simp [allenCahnPhi_apply], sub_zero]

/-- Exact identification of `lampertiInvOn` on `(-1, 1)` anchored at `0` for `g(u) = 1 - u²` with
`allenCahnPhiInv`. -/
theorem lampertiInvOn_allenCahn (y : ℝ) :
    lampertiInvOn (-1) 1 (fun u ↦ 1 - u ^ 2) 0 y = allenCahnPhiInv y := by
  have h0 : (0 : ℝ) ∈ Ioo (-1) 1 := ⟨by norm_num, by norm_num⟩
  have hx := allenCahnPhiInv_mem_Ioo y
  have htr : lampertiTransform (fun u ↦ 1 - u ^ 2) 0 (allenCahnPhiInv y) = y := by
    rw [lampertiTransform_allenCahn hx, allenCahnPhi_allenCahnPhiInv y]
  exact (congrArg (lampertiInvOn (-1) 1 (fun u ↦ 1 - u ^ 2) 0) htr.symm).trans
    (lampertiInvOn_lampertiTransform isLampertiDiffusion_allenCahn_unit h0 hx)

/-- **Exact closed-form identification for the Allen–Cahn SDE**: for `λ > 0`,
`semiAnalyticX` anchored at `w₀ = 0` with `μ = 0` matches Appendix B.3. -/
theorem semiAnalyticX_allenCahn_succ {Ω : Type*} {lam : ℝ} (hlam : 0 < lam)
    (x₀ : ℝ) (T : ℝ≥0) (M : ℕ) (B : ℝ≥0 → Ω → ℝ) (m : ℕ) (ω : Ω) :
    let x_m := semiAnalyticX (-1) 1 (fun x ↦ x - x ^ 3) (fun x ↦ lam * (1 - x ^ 2)) 0 0 x₀ T M B m ω
    let t_m : ℝ := gridTime T M m; let t_next : ℝ := gridTime T M (m + 1)
    let dB : ℝ := B (gridTime T M (m + 1)) ω - B (gridTime T M m) ω
    semiAnalyticX (-1) 1 (fun x ↦ x - x ^ 3) (fun x ↦ lam * (1 - x ^ 2)) 0 0 x₀ T M B (m + 1) ω =
      (allenCahnV lam x_m t_m t_next * Real.exp (2 * lam * dB) - (1 - x_m) * (1 + x_m)) /
        (allenCahnV lam x_m t_m t_next * Real.exp (2 * lam * dB) + (1 - x_m) * (1 + x_m)) := by
  intro x_m t_m t_next dB
  let f : ℝ → ℝ := fun x ↦ x - x ^ 3; let g : ℝ → ℝ := fun x ↦ lam * (1 - x ^ 2)
  have hw₀ : (0 : ℝ) ∈ Ioo (-1) 1 := ⟨by norm_num, by norm_num⟩
  have hfg := isLampertiCoeffs_allenCahn hlam
  have hx_m : x_m ∈ Ioo (-1) 1 := semiAnalyticX_mem_Ioo f hfg.diffusion hw₀ 0 x₀ T M B m ω
  have hH_eq : ∀ z : ℝ,
      lampertiH (-1) 1 f g 0 0 z = ((1 + lam ^ 2) / lam) * allenCahnPhiInv (lam * z) := fun z ↦ by
    rw [lampertiH_apply, sub_zero,
      lampertiTildeH_const_mul f isLampertiDiffusion_allenCahn_unit hw₀ hlam z,
      lampertiInvOn_allenCahn (lam * z),
      allenCahnDrift_identity lam (allenCahnPhiInv_mem_Ioo (lam * z))]
    field_simp [hlam.ne']
  rw [semiAnalyticX_scaled_succ_eq hfg isLampertiDiffusion_allenCahn_unit hlam (mul_one 1) rfl hw₀
      0 x₀ T M B m ω (y_ode := allenCahnODE lam (allenCahnPhi x_m) t_m)
      (by rw [one_mul, allenCahnODE_init, lampertiTransform_allenCahn hx_m])
      (fun t ↦ (hasDerivAt_allenCahnODE lam (allenCahnPhi x_m) t_m t).congr_deriv (by
        rw [one_mul, one_mul, hH_eq, mul_inv_cancel_left₀ hlam.ne']; field_simp [hlam.ne'])),
    lampertiInvOn_allenCahn, one_mul, mul_zero, zero_mul, add_zero]
  exact allenCahnPhiInv_oneStep_eq hx_m lam t_m t_next dB

/-- Explicit closed-form Lamperti-splitting iterates for the Allen–Cahn SDE from Appendix B.3. -/
def allenCahnSchemeX {Ω : Type*} (lam x₀ : ℝ) (T : ℝ≥0) (M : ℕ) (B : ℝ≥0 → Ω → ℝ) : ℕ → Ω → ℝ
  | 0, _ => x₀
  | m + 1, ω =>
      let x_m := allenCahnSchemeX lam x₀ T M B m ω
      let V := allenCahnV lam x_m (gridTime T M m) (gridTime T M (m + 1))
      let dB := B (gridTime T M (m + 1)) ω - B (gridTime T M m) ω
      (V * Real.exp (2 * lam * dB) - (1 - x_m) * (1 + x_m)) /
        (V * Real.exp (2 * lam * dB) + (1 - x_m) * (1 + x_m))

@[simp, grind =]
theorem allenCahnSchemeX_zero {Ω : Type*} (lam x₀ : ℝ) (T : ℝ≥0) (M : ℕ)
    (B : ℝ≥0 → Ω → ℝ) (ω : Ω) : allenCahnSchemeX lam x₀ T M B 0 ω = x₀ := rfl

@[simp, grind =]
theorem allenCahnSchemeX_succ {Ω : Type*} (lam x₀ : ℝ) (T : ℝ≥0) (M : ℕ)
    (B : ℝ≥0 → Ω → ℝ) (m : ℕ) (ω : Ω) :
    allenCahnSchemeX lam x₀ T M B (m + 1) ω =
      (allenCahnV lam (allenCahnSchemeX lam x₀ T M B m ω) (gridTime T M m) (gridTime T M (m + 1)) *
          Real.exp (2 * lam * (B (gridTime T M (m + 1)) ω - B (gridTime T M m) ω)) -
        (1 - allenCahnSchemeX lam x₀ T M B m ω) * (1 + allenCahnSchemeX lam x₀ T M B m ω)) /
      (allenCahnV lam (allenCahnSchemeX lam x₀ T M B m ω) (gridTime T M m) (gridTime T M (m + 1)) *
          Real.exp (2 * lam * (B (gridTime T M (m + 1)) ω - B (gridTime T M m) ω)) +
        (1 - allenCahnSchemeX lam x₀ T M B m ω) * (1 + allenCahnSchemeX lam x₀ T M B m ω)) := rfl

/-- For `λ > 0` and `x₀ ∈ (-1, 1)`, `allenCahnSchemeX` equals `semiAnalyticX` at every step `m`. -/
theorem allenCahnSchemeX_eq_semiAnalyticX {Ω : Type*} {lam x₀ : ℝ} (hlam : 0 < lam)
    (hx₀ : x₀ ∈ Ioo (-1) 1) (T : ℝ≥0) (M : ℕ) (B : ℝ≥0 → Ω → ℝ) (m : ℕ) (ω : Ω) :
    allenCahnSchemeX lam x₀ T M B m ω =
      semiAnalyticX (-1) 1 (fun x ↦ x - x ^ 3) (fun x ↦ lam * (1 - x ^ 2)) 0 0 x₀ T M B m ω := by
  have hw₀ : (0 : ℝ) ∈ Ioo (-1) 1 := ⟨by norm_num, by norm_num⟩
  induction m with
  | zero =>
    rw [allenCahnSchemeX_zero,
      semiAnalyticX_zero _ (isLampertiCoeffs_allenCahn hlam).diffusion hw₀ hx₀]
  | succ m ih =>
    rw [allenCahnSchemeX_succ, ih]; exact (semiAnalyticX_allenCahn_succ hlam x₀ T M B m ω).symm

/-- Deterministic boundary preservation `allenCahnSchemeX lam x₀ T M B m ω ∈ (-1, 1)`. -/
theorem allenCahnSchemeX_mem_Ioo {Ω : Type*} {lam x₀ : ℝ} (hlam : 0 < lam)
    (hx₀ : x₀ ∈ Ioo (-1) 1) (T : ℝ≥0) (M : ℕ) (B : ℝ≥0 → Ω → ℝ) (m : ℕ) (ω : Ω) :
    allenCahnSchemeX lam x₀ T M B m ω ∈ Ioo (-1) 1 := by
  rw [allenCahnSchemeX_eq_semiAnalyticX hlam hx₀]
  exact semiAnalyticX_mem_Ioo _ (isLampertiCoeffs_allenCahn hlam).diffusion
    ⟨by norm_num, by norm_num⟩ 0 x₀ T M B m ω

/-- **Concrete Wiener-space strong `L^p(Ω)` order-1 and pathwise order-`(1 - ε)` convergence** for
the closed-form Allen–Cahn scheme `allenCahnSchemeX` across all `p ≥ 1`, `ε > 0`, and `M > 0`. -/
theorem exists_wienerSpace_allenCahn_closedFormScheme {lam x₀ : ℝ} (hlam : 0 < lam)
    (hx₀ : x₀ ∈ Ioo (-1) 1) {T : ℝ≥0} (hT : 0 < T) :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ)
      (_ : @IsProbabilityMeasure Ω mΩ P) (ℱ : Filtration ℝ≥0 mΩ) (B X : ℝ≥0 → Ω → ℝ),
      Nontrivial Ω ∧
      IsStrongSDESolution ℱ B P (-1) 1 (fun x ↦ x - x ^ 3) (fun x ↦ lam * (1 - x ^ 2)) x₀ X ∧
      (∀ M m ω, allenCahnSchemeX lam x₀ T M B m ω ∈ Ioo (-1) 1) ∧
      (∀ p : ℝ, 1 ≤ p → ∃ C ≥ 0, ∀ M : ℕ, 0 < M →
        (∫ ω, ((Finset.range (M + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos M)⟩
          (fun m ↦ |allenCahnSchemeX lam x₀ T M B m ω - X (gridTime T M m) ω|)) ^ p ∂P) ^
            (1 / p) ≤ C * (gridStep T M : ℝ)) ∧
      (∀ ε : ℝ, 0 < ε → ∃ ζ : Ω → ℝ, (∀ ω, 0 ≤ ζ ω) ∧
        (∀ p : ℝ, 1 ≤ p → Integrable (fun ω ↦ |ζ ω| ^ p) P) ∧
        ∀ᵐ ω ∂P, ∀ M : ℕ, 0 < M →
          (Finset.range (M + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos M)⟩
            (fun m ↦ |allenCahnSchemeX lam x₀ T M B m ω - X (gridTime T M m) ω|) ≤
            ζ ω * (gridStep T M : ℝ) ^ (1 - ε)) := by
  have hm : ∀ t, StronglyMeasurable (gluedWienerProcess t) :=
    fun t ↦ (measurable_gluedWienerProcess t).stronglyMeasurable
  let ℱ := Filtration.natural gluedWienerProcess hm
  have hB := isPreBrownianReal_gluedWienerProcess.isFilteredPreBrownianReal_natural hm
  let f : ℝ → ℝ := fun x ↦ x - x ^ 3; let g : ℝ → ℝ := fun x ↦ lam * (1 - x ^ 2)
  have hfg := isLampertiCoeffs_allenCahn hlam
  have hw₀ : (0 : ℝ) ∈ Ioo (-1) 1 := ⟨by norm_num, by norm_num⟩
  have hX := isStrongSDESolution_exactSolution hfg hw₀ hx₀ hB continuous_gluedWienerProcess
  refine ⟨ℕ → C(unitInterval, ℝ), inferInstance, stdWienerInfinitePi, inferInstance, ℱ,
    gluedWienerProcess, exactSolution (-1) 1 f g 0 x₀ gluedWienerProcess,
    ⟨0, fun _ ↦ ContinuousMap.const unitInterval 1,
      fun h ↦ zero_ne_one (congrArg (fun φ : ℕ → C(unitInterval, ℝ) ↦ φ 0 0) h)⟩,
    hX, fun M m ω ↦ allenCahnSchemeX_mem_Ioo hlam hx₀ T M gluedWienerProcess m ω,
    fun p hp ↦ ⟨semiAnalyticErrorConst p (-1) 1 f g 0 T 0,
      semiAnalyticErrorConst_nonneg p (-1) 1 f g 0 T 0, fun M hM ↦ ?_⟩, fun ε hε ↦ ?_⟩
  · simp_rw [allenCahnSchemeX_eq_semiAnalyticX hlam hx₀]
    exact semiAnalyticScheme_lp_error_le hM T hfg hw₀ 0 hX hp
  · obtain ⟨ζ, hζ_nn, hζ_int, hζ_ae⟩ := semiAnalyticScheme_ae_conv hT hfg hw₀ 0 hX hε
    refine ⟨ζ, hζ_nn, hζ_int, hζ_ae.mono fun ω hω M hM ↦ ?_⟩
    simp_rw [allenCahnSchemeX_eq_semiAnalyticX hlam hx₀]; exact hω M hM

end ClosedFormIdentifications

/-! ### 3. Comparison Integrators and Positive-Probability Boundary Exit -/

section ComparisonSchemes

/-- Explicit Euler–Maruyama iterates `X^{\mathrm{EM}}_m(ω)` for `dX = f(X) dt + λ g(X) dB`. -/
def eulerMaruyamaX {Ω : Type*} (f g : ℝ → ℝ) (lam x₀ : ℝ) (T : ℝ≥0) (M : ℕ)
    (B : ℝ≥0 → Ω → ℝ) : ℕ → Ω → ℝ
  | 0, _ => x₀
  | m + 1, ω =>
      let x_m := eulerMaruyamaX f g lam x₀ T M B m ω
      x_m + f x_m * (gridStep T M : ℝ) +
        lam * g x_m * (B (gridTime T M (m + 1)) ω - B (gridTime T M m) ω)

@[simp, grind =]
theorem eulerMaruyamaX_zero {Ω : Type*} (f g : ℝ → ℝ) (lam x₀ : ℝ) (T : ℝ≥0) (M : ℕ)
    (B : ℝ≥0 → Ω → ℝ) (ω : Ω) : eulerMaruyamaX f g lam x₀ T M B 0 ω = x₀ := rfl

@[simp, grind =]
theorem eulerMaruyamaX_succ {Ω : Type*} (f g : ℝ → ℝ) (lam x₀ : ℝ) (T : ℝ≥0) (M : ℕ)
    (B : ℝ≥0 → Ω → ℝ) (m : ℕ) (ω : Ω) :
    eulerMaruyamaX f g lam x₀ T M B (m + 1) ω =
      eulerMaruyamaX f g lam x₀ T M B m ω +
        f (eulerMaruyamaX f g lam x₀ T M B m ω) * (gridStep T M : ℝ) +
        lam * g (eulerMaruyamaX f g lam x₀ T M B m ω) *
          (B (gridTime T M (m + 1)) ω - B (gridTime T M m) ω) := rfl

/-- Implicit algebraic step relation `x_{m+1} = x_m + f(x_{m+1}) Δt + λ g(x_m) ΔB_m` (SEM). -/
def IsSemiImplicitEMStep (f g : ℝ → ℝ) (lam dt x_m dB x_next : ℝ) : Prop :=
  x_next = x_m + f x_next * dt + lam * g x_m * dB

theorem isSemiImplicitEMStep_def (f g : ℝ → ℝ) (lam dt x_m dB x_next : ℝ) :
    IsSemiImplicitEMStep f g lam dt x_m dB x_next =
      (x_next = x_m + f x_next * dt + lam * g x_m * dB) := rfl

@[simp, grind =]
theorem isSemiImplicitEMStep_iff {f g : ℝ → ℝ} {lam dt x_m dB x_next : ℝ} :
    IsSemiImplicitEMStep f g lam dt x_m dB x_next ↔
      x_next = x_m + f x_next * dt + lam * g x_m * dB := Iff.rfl

/-- Tamed drift `f_M(x) = f(x) / (1 + M^{-1/2} |f(x)| + M^{-1/2} |λ g(x)|²)`. -/
def tamedEulerDrift (f g : ℝ → ℝ) (lam : ℝ) (M : ℕ) (x : ℝ) : ℝ :=
  f x / (1 + (M : ℝ) ^ (-(1 / 2 : ℝ)) * |f x| + (M : ℝ) ^ (-(1 / 2 : ℝ)) * |lam * g x| ^ 2)

theorem tamedEulerDrift_def (f g : ℝ → ℝ) (lam : ℝ) (M : ℕ) :
    tamedEulerDrift f g lam M = fun x ↦
      f x / (1 + (M : ℝ) ^ (-(1 / 2 : ℝ)) * |f x| + (M : ℝ) ^ (-(1 / 2 : ℝ)) * |lam * g x| ^ 2) :=
  rfl

@[simp, grind =]
theorem tamedEulerDrift_apply (f g : ℝ → ℝ) (lam : ℝ) (M : ℕ) (x : ℝ) :
    tamedEulerDrift f g lam M x =
      f x / (1 + (M : ℝ) ^ (-(1 / 2 : ℝ)) * |f x| + (M : ℝ) ^ (-(1 / 2 : ℝ)) * |lam * g x| ^ 2) :=
  rfl

/-- Tamed diffusion `g_M(x) = g(x) / (1 + M^{-1/2} |f(x)| + M^{-1/2} |λ g(x)|²)`. -/
def tamedEulerDiffusion (f g : ℝ → ℝ) (lam : ℝ) (M : ℕ) (x : ℝ) : ℝ :=
  g x / (1 + (M : ℝ) ^ (-(1 / 2 : ℝ)) * |f x| + (M : ℝ) ^ (-(1 / 2 : ℝ)) * |lam * g x| ^ 2)

theorem tamedEulerDiffusion_def (f g : ℝ → ℝ) (lam : ℝ) (M : ℕ) :
    tamedEulerDiffusion f g lam M = fun x ↦
      g x / (1 + (M : ℝ) ^ (-(1 / 2 : ℝ)) * |f x| + (M : ℝ) ^ (-(1 / 2 : ℝ)) * |lam * g x| ^ 2) :=
  rfl

@[simp, grind =]
theorem tamedEulerDiffusion_apply (f g : ℝ → ℝ) (lam : ℝ) (M : ℕ) (x : ℝ) :
    tamedEulerDiffusion f g lam M x =
      g x / (1 + (M : ℝ) ^ (-(1 / 2 : ℝ)) * |f x| + (M : ℝ) ^ (-(1 / 2 : ℝ)) * |lam * g x| ^ 2) :=
  rfl

/-- Tamed Euler iterates `X^{\mathrm{TE}}_m(ω)` for `dX = f(X) dt + λ g(X) dB`. -/
def tamedEulerX {Ω : Type*} (f g : ℝ → ℝ) (lam x₀ : ℝ) (T : ℝ≥0) (M : ℕ)
    (B : ℝ≥0 → Ω → ℝ) : ℕ → Ω → ℝ
  | 0, _ => x₀
  | m + 1, ω =>
      let x_m := tamedEulerX f g lam x₀ T M B m ω
      x_m + tamedEulerDrift f g lam M x_m * (gridStep T M : ℝ) +
        lam * tamedEulerDiffusion f g lam M x_m *
          (B (gridTime T M (m + 1)) ω - B (gridTime T M m) ω)

@[simp, grind =]
theorem tamedEulerX_zero {Ω : Type*} (f g : ℝ → ℝ) (lam x₀ : ℝ) (T : ℝ≥0) (M : ℕ)
    (B : ℝ≥0 → Ω → ℝ) (ω : Ω) : tamedEulerX f g lam x₀ T M B 0 ω = x₀ := rfl

@[simp, grind =]
theorem tamedEulerX_succ {Ω : Type*} (f g : ℝ → ℝ) (lam x₀ : ℝ) (T : ℝ≥0) (M : ℕ)
    (B : ℝ≥0 → Ω → ℝ) (m : ℕ) (ω : Ω) :
    tamedEulerX f g lam x₀ T M B (m + 1) ω =
      tamedEulerX f g lam x₀ T M B m ω +
        tamedEulerDrift f g lam M (tamedEulerX f g lam x₀ T M B m ω) * (gridStep T M : ℝ) +
        lam * tamedEulerDiffusion f g lam M (tamedEulerX f g lam x₀ T M B m ω) *
          (B (gridTime T M (m + 1)) ω - B (gridTime T M m) ω) := rfl

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

private lemma prob_abs_first_increment_gt_pos (hB : IsPreBrownianReal B P)
    {T : ℝ≥0} {M : ℕ} (hT : 0 < T) (hM : 0 < M) (R : ℝ) :
    0 < P {ω | R < |B (gridTime T M 1) ω - B 0 ω|} := by
  let t₁ : ℝ≥0 := gridTime T M 1
  have ht₁_eq : t₁ = gridStep T M := by simp [t₁, gridTime_def]
  have ht₁_ne : t₁ ≠ 0 := ht₁_eq ▸ (gridStep_pos hT hM).ne'
  have hlaw : HasLaw (B t₁ - B 0) (gaussianReal 0 t₁) P := by
    simpa only [tsub_zero] using hB.hasLaw_sub_of_le (zero_le : (0 : ℝ≥0) ≤ t₁)
  let S : Set ℝ := Ioi (max R 0)
  have hS_pos : 0 < gaussianReal 0 t₁ S := by
    by_contra hnot
    have hvol := gaussianReal_absolutelyContinuous' 0 ht₁_ne (le_antisymm (not_lt.mp hnot) zero_le)
    rw [Real.volume_Ioi] at hvol; exact ENNReal.top_ne_zero hvol
  have hmap : P ((B t₁ - B 0) ⁻¹' S) = gaussianReal 0 t₁ S := by
    rw [← Measure.map_apply_of_aemeasurable hlaw.aemeasurable measurableSet_Ioi, hlaw.map_eq]
  exact hS_pos.trans_le (hmap ▸ measure_mono fun ω (hgt : max R 0 < B t₁ ω - B 0 ω) ↦
    (le_max_left R 0).trans_lt (hgt.trans_le (le_abs_self _)))

private lemma notMem_Ioo_of_abs_gt {l r a c z : ℝ} (hc : c ≠ 0)
    (hz : (|a| + max |l| |r|) / |c| < |z|) : a + c * z ∉ Ioo l r := by
  intro hmem
  have habs : |a + c * z| ≤ max |l| |r| :=
    abs_le.mpr ⟨by linarith [hmem.1, neg_abs_le l, le_max_left |l| |r|],
      by linarith [hmem.2, le_abs_self r, le_max_right |l| |r|]⟩
  have hcz : |a| + max |l| |r| < |c * z| := by
    rw [abs_mul, mul_comm]; exact (div_lt_iff₀ (abs_pos.mpr hc)).mp hz
  have htri := abs_add_le (-a) (a + c * z)
  rw [neg_add_cancel_left, abs_neg] at htri; linarith

/-- **Positive-probability first-step boundary exit of Euler–Maruyama** whenever `0 < T`, `0 < M`,
`λ g(x₀) ≠ 0`, and `B` is a pre-Brownian motion. -/
theorem prob_eulerMaruyamaX_notMem_Ioo_pos {T : ℝ≥0} {M : ℕ} (hT : 0 < T) (hM : 0 < M)
    (l r : ℝ) (f : ℝ → ℝ) {g : ℝ → ℝ} {lam x₀ : ℝ} (hlg : lam * g x₀ ≠ 0)
    (hB : IsPreBrownianReal B P) :
    0 < P {ω | eulerMaruyamaX f g lam x₀ T M B 1 ω ∉ Ioo l r} := by
  let a : ℝ := x₀ + f x₀ * (gridStep T M : ℝ)
  refine (prob_abs_first_increment_gt_pos hB hT hM ((|a| + max |l| |r|) / |lam * g x₀|)).trans_le
    (measure_mono fun ω hω ↦ ?_)
  change eulerMaruyamaX f g lam x₀ T M B 1 ω ∉ Ioo l r
  rw [eulerMaruyamaX_succ, eulerMaruyamaX_zero, gridTime_zero]; exact notMem_Ioo_of_abs_gt hlg hω

/-- **Positive-probability first-step boundary exit of Tamed Euler** whenever `0 < T`, `0 < M`,
`λ g(x₀) ≠ 0`, and `B` is a pre-Brownian motion. -/
theorem prob_tamedEulerX_notMem_Ioo_pos {T : ℝ≥0} {M : ℕ} (hT : 0 < T) (hM : 0 < M)
    (l r : ℝ) (f : ℝ → ℝ) {g : ℝ → ℝ} {lam x₀ : ℝ} (hlg : lam * g x₀ ≠ 0)
    (hB : IsPreBrownianReal B P) :
    0 < P {ω | tamedEulerX f g lam x₀ T M B 1 ω ∉ Ioo l r} := by
  let a : ℝ := x₀ + tamedEulerDrift f g lam M x₀ * (gridStep T M : ℝ)
  let c : ℝ := lam * tamedEulerDiffusion f g lam M x₀
  have hden : 0 < 1 + (M : ℝ) ^ (-(1 / 2 : ℝ)) * |f x₀| +
      (M : ℝ) ^ (-(1 / 2 : ℝ)) * |lam * g x₀| ^ 2 := by positivity
  have hc : c ≠ 0 := by
    dsimp only [c]; rw [tamedEulerDiffusion_apply, ← mul_div_assoc]; exact div_ne_zero hlg hden.ne'
  refine (prob_abs_first_increment_gt_pos hB hT hM ((|a| + max |l| |r|) / |c|)).trans_le
    (measure_mono fun ω hω ↦ ?_)
  change tamedEulerX f g lam x₀ T M B 1 ω ∉ Ioo l r
  rw [tamedEulerX_succ, tamedEulerX_zero, gridTime_zero]; exact notMem_Ioo_of_abs_gt hc hω

/-- **Positive-probability first-step boundary exit of Semi-Implicit Euler–Maruyama**: if `f` is
continuous on `[l, r]`, `0 < T`, `0 < M`, `λ g(x₀) ≠ 0`, and `B` is a pre-Brownian motion, then
with strictly positive probability no `x₁ ∈ (l, r)` satisfies `IsSemiImplicitEMStep`. -/
theorem prob_not_exists_semiImplicitEMStep_mem_Ioo_pos {T : ℝ≥0} {M : ℕ} (hT : 0 < T) (hM : 0 < M)
    {l r : ℝ} {f g : ℝ → ℝ} (hf : ContinuousOn f (Icc l r))
    {lam x₀ : ℝ} (hlg : lam * g x₀ ≠ 0) (hB : IsPreBrownianReal B P) :
    0 < P {ω | ¬ ∃ x₁ ∈ Ioo l r,
      IsSemiImplicitEMStep f g lam (gridStep T M) x₀ (B (gridTime T M 1) ω - B 0 ω) x₁} := by
  obtain ⟨Cf, hCf⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  let dt : ℝ := (gridStep T M : ℝ); let Bnd : ℝ := max |l| |r| + |x₀| + |Cf| * |dt|
  refine (prob_abs_first_increment_gt_pos hB hT hM (Bnd / |lam * g x₀|)).trans_le
    (measure_mono fun ω hω ⟨x₁, hx₁, hstep⟩ ↦ ?_)
  rw [isSemiImplicitEMStep_iff] at hstep
  have hx₁_abs : |x₁| ≤ max |l| |r| :=
    abs_le.mpr ⟨by linarith [hx₁.1, neg_abs_le l, le_max_left |l| |r|],
      by linarith [hx₁.2, le_abs_self r, le_max_right |l| |r|]⟩
  have hf_le' : |f x₁| ≤ Cf := by
    simpa only [Real.norm_eq_abs] using hCf x₁ (Ioo_subset_Icc_self hx₁)
  have hft : |f x₁ * dt| ≤ |Cf| * |dt| := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hf_le'.trans (le_abs_self Cf)) (abs_nonneg dt)
  have heq : lam * g x₀ * (B (gridTime T M 1) ω - B 0 ω) = x₁ - x₀ - f x₁ * dt := by
    dsimp only [dt]; linarith
  have hprod_le : |lam * g x₀ * (B (gridTime T M 1) ω - B 0 ω)| ≤ Bnd := by
    rw [heq]; dsimp only [Bnd]; linarith [abs_sub (x₁ - x₀) (f x₁ * dt), abs_sub x₁ x₀]
  have hprod_gt : Bnd < |lam * g x₀ * (B (gridTime T M 1) ω - B 0 ω)| := by
    rw [abs_mul, mul_comm]; exact (div_lt_iff₀ (abs_pos.mpr hlg)).mp hω
  linarith

private lemma prob_all_comparisonSchemes_exit_pos {T : ℝ≥0} {M : ℕ} (hT : 0 < T) (hM : 0 < M)
    {l r : ℝ} {f g : ℝ → ℝ} (hf : ContinuousOn f (Icc l r)) {lam x₀ : ℝ}
    (hlg : lam * g x₀ ≠ 0) (hB : IsPreBrownianReal B P) :
    0 < P {ω | eulerMaruyamaX f g lam x₀ T M B 1 ω ∉ Ioo l r} ∧
    0 < P {ω | tamedEulerX f g lam x₀ T M B 1 ω ∉ Ioo l r} ∧
    0 < P {ω | ¬ ∃ x₁ ∈ Ioo l r,
      IsSemiImplicitEMStep f g lam (gridStep T M) x₀ (B (gridTime T M 1) ω - B 0 ω) x₁} :=
  ⟨prob_eulerMaruyamaX_notMem_Ioo_pos hT hM l r f hlg hB,
    prob_tamedEulerX_notMem_Ioo_pos hT hM l r f hlg hB,
    prob_not_exists_semiImplicitEMStep_mem_Ioo_pos hT hM hf hlg hB⟩

/-- Positive-probability first-step boundary exit of EM, TE, and SEM for the **SIS SDE**. -/
theorem prob_sis_comparisonSchemes_exit_pos {T : ℝ≥0} {M : ℕ} (hT : 0 < T) (hM : 0 < M)
    {lam x₀ : ℝ} (hlam : lam ≠ 0) (hx₀ : x₀ ∈ Ioo 0 1) (hB : IsPreBrownianReal B P) :
    let fg : ℝ → ℝ := fun x ↦ x * (1 - x)
    0 < P {ω | eulerMaruyamaX fg fg lam x₀ T M B 1 ω ∉ Ioo 0 1} ∧
    0 < P {ω | tamedEulerX fg fg lam x₀ T M B 1 ω ∉ Ioo 0 1} ∧
    0 < P {ω | ¬ ∃ x₁ ∈ Ioo 0 1,
      IsSemiImplicitEMStep fg fg lam (gridStep T M) x₀ (B (gridTime T M 1) ω - B 0 ω) x₁} :=
  prob_all_comparisonSchemes_exit_pos hT hM
    (continuousOn_id.mul (continuousOn_const.sub continuousOn_id))
    (mul_ne_zero hlam (mul_ne_zero hx₀.1.ne' (sub_pos.mpr hx₀.2).ne')) hB

/-- Positive-probability first-step boundary exit of EM, TE, and SEM for the **Nagumo SDE**. -/
theorem prob_nagumo_comparisonSchemes_exit_pos {T : ℝ≥0} {M : ℕ} (hT : 0 < T) (hM : 0 < M)
    {lam x₀ : ℝ} (hlam : lam ≠ 0) (hx₀ : x₀ ∈ Ioo 0 1) (hB : IsPreBrownianReal B P) :
    let f : ℝ → ℝ := fun x ↦ -x * (1 - x) ^ 2; let g : ℝ → ℝ := fun x ↦ -x * (1 - x)
    0 < P {ω | eulerMaruyamaX f g lam x₀ T M B 1 ω ∉ Ioo 0 1} ∧
    0 < P {ω | tamedEulerX f g lam x₀ T M B 1 ω ∉ Ioo 0 1} ∧
    0 < P {ω | ¬ ∃ x₁ ∈ Ioo 0 1,
      IsSemiImplicitEMStep f g lam (gridStep T M) x₀ (B (gridTime T M 1) ω - B 0 ω) x₁} :=
  prob_all_comparisonSchemes_exit_pos hT hM
    (continuousOn_id.neg.mul ((continuousOn_const.sub continuousOn_id).pow 2))
    (mul_ne_zero hlam (mul_ne_zero (neg_ne_zero.mpr hx₀.1.ne') (sub_pos.mpr hx₀.2).ne')) hB

/-- Positive-probability first-step boundary exit of EM, TE, and SEM for the **Allen–Cahn SDE**. -/
theorem prob_allenCahn_comparisonSchemes_exit_pos {T : ℝ≥0} {M : ℕ} (hT : 0 < T) (hM : 0 < M)
    {lam x₀ : ℝ} (hlam : lam ≠ 0) (hx₀ : x₀ ∈ Ioo (-1) 1) (hB : IsPreBrownianReal B P) :
    let f : ℝ → ℝ := fun x ↦ x - x ^ 3; let g : ℝ → ℝ := fun x ↦ 1 - x ^ 2
    0 < P {ω | eulerMaruyamaX f g lam x₀ T M B 1 ω ∉ Ioo (-1) 1} ∧
    0 < P {ω | tamedEulerX f g lam x₀ T M B 1 ω ∉ Ioo (-1) 1} ∧
    0 < P {ω | ¬ ∃ x₁ ∈ Ioo (-1) 1,
      IsSemiImplicitEMStep f g lam (gridStep T M) x₀ (B (gridTime T M 1) ω - B 0 ω) x₁} :=
  prob_all_comparisonSchemes_exit_pos hT hM (continuousOn_id.sub (continuousOn_id.pow 3))
    (mul_ne_zero hlam (by nlinarith [hx₀.1, hx₀.2])) hB

end ComparisonSchemes

/-! ### 4. Stationary Boundary Points -/

section StationaryBoundaryPoints

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}

/-- Whenever `f b = 0` and `g b = 0`, `fun _ _ ↦ b` is a continuous Brownian Itô solution. -/
theorem isItoProcess_const_of_stationary (hB : IsFilteredPreBrownianReal ℱ B P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ B t ω)) {f g : ℝ → ℝ} {b : ℝ}
    (hf : f b = 0) (hg : g b = 0) :
    IsItoProcess ℱ B P (fun _ _ ↦ b) (fun _ _ ↦ f b) (fun _ _ ↦ g b) := by
  rw [show (fun (_ : ℝ≥0) (_ : Ω) ↦ f b) = 0 by ext _ _; exact hf,
    show (fun (_ : ℝ≥0) (_ : Ω) ↦ g b) = 0 by ext _ _; exact hg]
  exact IsItoProcess.const hB hc (ξ := fun _ : Ω ↦ b) stronglyMeasurable_const

/-- Stationarity of `b ∈ {0, 1}` for the SIS SDE (Appendix B.1). -/
theorem isItoProcess_const_sis_boundary (hB : IsFilteredPreBrownianReal ℱ B P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ B t ω)) (lam : ℝ) {b : ℝ} (hb : b = 0 ∨ b = 1) :
    IsItoProcess ℱ B P (fun _ _ ↦ b) (fun _ _ ↦ b * (1 - b)) (fun _ _ ↦ lam * b * (1 - b)) :=
  isItoProcess_const_of_stationary hB hc (f := fun x ↦ x * (1 - x)) (g := fun x ↦ lam * x * (1 - x))
    (by rcases hb with rfl | rfl <;> ring) (by rcases hb with rfl | rfl <;> ring)

/-- Stationarity of `b ∈ {0, 1}` for the Nagumo SDE (Appendix B.2). -/
theorem isItoProcess_const_nagumo_boundary (hB : IsFilteredPreBrownianReal ℱ B P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ B t ω)) (lam : ℝ) {b : ℝ} (hb : b = 0 ∨ b = 1) :
    IsItoProcess ℱ B P (fun _ _ ↦ b) (fun _ _ ↦ -b * (1 - b) ^ 2) (fun _ _ ↦ -lam * b * (1 - b)) :=
  isItoProcess_const_of_stationary hB hc (f := fun x ↦ -x * (1 - x) ^ 2)
    (g := fun x ↦ -lam * x * (1 - x)) (by rcases hb with rfl | rfl <;> ring)
    (by rcases hb with rfl | rfl <;> ring)

/-- Stationarity of `b ∈ {-1, 1}` for the Allen–Cahn SDE (Appendix B.3). -/
theorem isItoProcess_const_allenCahn_boundary (hB : IsFilteredPreBrownianReal ℱ B P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ B t ω)) (lam : ℝ) {b : ℝ} (hb : b = -1 ∨ b = 1) :
    IsItoProcess ℱ B P (fun _ _ ↦ b) (fun _ _ ↦ b - b ^ 3) (fun _ _ ↦ lam * (1 - b ^ 2)) :=
  isItoProcess_const_of_stationary hB hc (f := fun x ↦ x - x ^ 3) (g := fun x ↦ lam * (1 - x ^ 2))
    (by rcases hb with rfl | rfl <;> ring) (by rcases hb with rfl | rfl <;> ring)

/-- At `b = 0`, the Allen–Cahn diffusion satisfies `λ (1 - 0²) = λ ≠ 0` when `λ ≠ 0`. -/
theorem allenCahn_diffusion_zero_ne_zero {lam : ℝ} (hlam : lam ≠ 0) :
    lam * (1 - (0 : ℝ) ^ 2) = lam ∧ lam * (1 - (0 : ℝ) ^ 2) ≠ 0 := by
  have heq : lam * (1 - (0 : ℝ) ^ 2) = lam := by ring
  exact ⟨heq, by rwa [heq]⟩

/-- Non-stationarity of `b = 0` for the Allen–Cahn SDE when `λ ≠ 0`. -/
theorem not_isItoProcess_const_zero_allenCahn (hB : IsFilteredPreBrownianReal ℱ B P)
    {lam : ℝ} (hlam : lam ≠ 0) :
    ¬ IsItoProcess ℱ B P (fun _ _ ↦ (0 : ℝ)) (fun _ _ ↦ (0 : ℝ) - (0 : ℝ) ^ 3)
      (fun _ _ ↦ lam * (1 - (0 : ℝ) ^ 2)) := by
  intro hito; have := (hB.hasLaw_eval 0).isProbabilityMeasure
  have hloc_eq : hito.isFilteredPreBrownian.localItoIntegral (fun _ _ ↦ lam * (1 - (0 : ℝ) ^ 2)) =
      hB.localItoIntegral (fun _ _ ↦ lam) := by
    change hB.localItoIntegral (fun _ _ ↦ lam * (1 - (0 : ℝ) ^ 2)) =
      hB.localItoIntegral (fun _ _ ↦ lam); congr 1; ext _ _; ring
  have hae : ∀ᵐ ω ∂P, B (gridTime 1 1 1) ω - B 0 ω = 0 := by
    filter_upwards [hito.eq_indist, hB.localItoIntegral_const_indist hito.ae_continuous_W
      stronglyMeasurable_const] with ω heq hconst
    have h1 := heq (gridTime 1 1 1)
    rw [hloc_eq, hconst (gridTime 1 1 1), show (0 : ℝ) - (0 : ℝ) ^ 3 = 0 by ring,
      integral_zero, zero_add, zero_add] at h1
    exact (mul_eq_zero.mp h1.symm).resolve_left hlam
  have hsub : {ω | 0 < |B (gridTime 1 1 1) ω - B 0 ω|} ⊆
      {ω | B (gridTime 1 1 1) ω - B 0 ω = 0}ᶜ := fun ω (hgt : 0 < _) (hz : _ = 0) ↦ by
    rw [hz, abs_zero] at hgt; exact lt_irrefl 0 hgt
  exact (prob_abs_first_increment_gt_pos hB.toIsPreBrownianReal
    (T := 1) (M := 1) zero_lt_one zero_lt_one 0).ne' (measure_mono_null hsub (ae_iff.mp hae))

end StationaryBoundaryPoints

/-! ### 5. Standing-Assumption-Compliant Counterexamples for Source Discrepancies -/

section ErrataCounterexamples

private lemma isLampertiCoeffs_scaledAllenCahnDrift {k : ℝ} :
    IsLampertiCoeffs (-1) 1 (fun x ↦ -(k + 1) * (x - x ^ 3)) (fun x ↦ 1 - x ^ 2) := by
  rw [show (fun x : ℝ ↦ -(k + 1) * (x - x ^ 3)) =
        fun x ↦ (x - (-1)) ^ 1 * (x - 1) ^ 1 * ((k + 1) * x) by ext x; ring,
    show (fun x : ℝ ↦ 1 - x ^ 2) = fun x ↦ (x - (-1)) ^ 1 * (x - 1) ^ 1 * (-1) by ext x; ring]
  refine isLampertiCoeffs_of_poly_factors (by norm_num) le_rfl le_rfl le_rfl le_rfl
    contDiffOn_const (fun _ _ ↦ by norm_num) (fun x hx ↦ ?_) (contDiffOn_const.mul contDiffOn_id)
  calc 0 < (1 + x) * (1 - x) := mul_pos (by linarith [hx.1]) (by linarith [hx.2])
    _ = (x - (-1)) ^ 1 * (x - 1) ^ 1 * (-1) := by ring

private lemma lampertiTildeH_and_derivs_scaledAllenCahn (k : ℝ) :
    let f : ℝ → ℝ := fun x ↦ -(k + 1) * (x - x ^ 3); let g : ℝ → ℝ := fun x ↦ 1 - x ^ 2
    let Ψ : ℝ → ℝ := lampertiInvOn (-1) 1 g 0
    (∀ y, lampertiTildeH (-1) 1 f g 0 y = -k * Ψ y) ∧
    (∀ y, deriv (lampertiTildeH (-1) 1 f g 0) y = -k * (1 - (Ψ y) ^ 2)) ∧
    (∀ y, deriv (deriv (lampertiTildeH (-1) 1 f g 0)) y = 2 * k * Ψ y * (1 - (Ψ y) ^ 2)) := by
  intro f g Ψ
  have hw₀ : (0 : ℝ) ∈ Ioo (-1) 1 := ⟨by norm_num, by norm_num⟩
  have hg := isLampertiDiffusion_allenCahn_unit
  have hd_g : ∀ x, deriv g x = -2 * x := fun x ↦
    (((hasDerivAt_const x 1).sub ((hasDerivAt_id x).pow 2)).congr_deriv
      (by dsimp only [id_eq]; ring)).deriv
  have h0 : ∀ y, lampertiTildeH (-1) 1 f g 0 y = -k * Ψ y := fun y ↦ by
    have hx := lampertiInvOn_mem_Ioo hg hw₀ y
    rw [lampertiTildeH_apply]; change f (Ψ y) / g (Ψ y) - (1 / 2) * deriv g (Ψ y) = -k * Ψ y
    rw [hd_g (Ψ y)]; dsimp only [f, g]
    field_simp [show 1 - (Ψ y) ^ 2 ≠ 0 by nlinarith [hx.1, hx.2]]; ring
  have h1 : ∀ y, deriv (lampertiTildeH (-1) 1 f g 0) y = -k * (1 - (Ψ y) ^ 2) := fun y ↦ by
    rw [funext h0]; exact ((hasDerivAt_lampertiInvOn hg hw₀ y).const_mul (-k)).deriv
  have h2 : ∀ y, deriv (deriv (lampertiTildeH (-1) 1 f g 0)) y =
      2 * k * Ψ y * (1 - (Ψ y) ^ 2) := fun y ↦ by
    rw [funext h1]
    have hd : HasDerivAt (fun z ↦ -k * (1 - (Ψ z) ^ 2))
        (-k * (0 - (2 : ℕ) * (Ψ y) ^ (2 - 1) * (1 - (Ψ y) ^ 2))) y :=
      (((hasDerivAt_const y 1).sub ((hasDerivAt_lampertiInvOn hg hw₀ y).pow 2)).const_mul (-k))
    exact (hd.congr_deriv (by ring)).deriv
  exact ⟨h0, h1, h2⟩

private lemma lampertiHConst_scaledAllenCahn_le {k : ℝ} (hk : 0 ≤ k) :
    lampertiHConst (-1) 1 (fun x ↦ -(k + 1) * (x - x ^ 3)) (fun x ↦ 1 - x ^ 2) 0 ≤ 4 * k := by
  let f : ℝ → ℝ := fun x ↦ -(k + 1) * (x - x ^ 3); let g : ℝ → ℝ := fun x ↦ 1 - x ^ 2
  let Ψ : ℝ → ℝ := lampertiInvOn (-1) 1 g 0
  obtain ⟨h0, h1, h2⟩ := lampertiTildeH_and_derivs_scaledAllenCahn k
  have hΨ_bd : ∀ y, |Ψ y| ≤ 1 ∧ |1 - (Ψ y) ^ 2| ≤ 1 := fun y ↦ by
    have hx := lampertiInvOn_mem_Ioo isLampertiDiffusion_allenCahn_unit
      (⟨by norm_num, by norm_num⟩ : (0 : ℝ) ∈ Ioo (-1) 1) y
    exact ⟨abs_le.mpr ⟨hx.1.le, hx.2.le⟩, abs_le.mpr ⟨by nlinarith [hx.1, hx.2],
      by linarith [sq_nonneg (Ψ y)]⟩⟩
  have hs0 : sSup ((fun y ↦ |lampertiTildeH (-1) 1 f g 0 y|) '' univ) ≤ k :=
    csSup_le ⟨_, 0, mem_univ 0, rfl⟩ fun _ ⟨y, _, hy⟩ ↦ by
      rw [← hy]; dsimp only [f, g]; rw [h0 y, abs_mul, abs_neg, abs_of_nonneg hk]
      exact mul_le_of_le_one_right hk (hΨ_bd y).1
  have hs1 : sSup ((fun y ↦ |deriv (lampertiTildeH (-1) 1 f g 0) y|) '' univ) ≤ k :=
    csSup_le ⟨_, 0, mem_univ 0, rfl⟩ fun _ ⟨y, _, hy⟩ ↦ by
      rw [← hy]; dsimp only [f, g]; rw [h1 y, abs_mul, abs_neg, abs_of_nonneg hk]
      exact mul_le_of_le_one_right hk (hΨ_bd y).2
  have hs2 : sSup ((fun y ↦ |deriv (deriv (lampertiTildeH (-1) 1 f g 0)) y|) '' univ) ≤ 2 * k :=
    csSup_le ⟨_, 0, mem_univ 0, rfl⟩ fun _ ⟨y, _, hy⟩ ↦ by
      rw [← hy]; dsimp only [f, g]
      rw [h2 y, abs_mul, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
        abs_of_nonneg hk, mul_assoc (2 * k)]
      exact mul_le_of_le_one_right (by positivity)
        ((mul_le_of_le_one_right (abs_nonneg _) (hΨ_bd y).2).trans (hΨ_bd y).1)
  rw [lampertiHConst_def]; linarith

private lemma deriv_nonneg_of_isMaxOn_Icc {q : ℝ → ℝ} {t s₀ d : ℝ} (hs₀ : s₀ ∈ Icc 0 t)
    (hpos : 0 < s₀) (hmax : IsMaxOn q (Icc 0 t) s₀) (hd : HasDerivAt q d s₀) : 0 ≤ d := by
  by_contra hneg; push Not at hneg
  rw [hasDerivAt_iff_tendsto_slope] at hd
  obtain ⟨ε, _, hball⟩ := Metric.mem_nhdsWithin_iff.mp (hd.eventually (Iio_mem_nhds hneg))
  let s₁ : ℝ := max (s₀ / 2) (s₀ - ε / 2)
  have hs₁_lt : s₁ < s₀ := max_lt (half_lt_self hpos) (by linarith)
  have hm := hball ⟨by
    rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr hs₁_lt)]
    linarith [le_max_right (s₀ / 2) (s₀ - ε / 2)], hs₁_lt.ne⟩
  rw [Set.mem_ofPred_eq, slope_def_field] at hm
  have hsub_neg : s₁ - s₀ < 0 := sub_neg.mpr hs₁_lt
  have hmul := mul_pos_of_neg_of_neg hm hsub_neg
  rw [div_mul_cancel₀ _ hsub_neg.ne] at hmul
  have hq_le : q s₁ ≤ q s₀ := hmax
    ⟨(lt_of_lt_of_le (half_pos hpos) (le_max_left _ _)).le, hs₁_lt.le.trans hs₀.2⟩
  linarith

private lemma abs_transformedProcess_scaledAllenCahn_le {Ω : Type*} {k : ℝ} (hk : 0 < k)
    {B : ℝ≥0 → Ω → ℝ} {ω : Ω} (hc : Continuous (fun t ↦ B t ω)) {t : ℝ≥0} (ht : t ≤ 1) :
    |transformedProcess (-1) 1 (fun x ↦ -(k + 1) * (x - x ^ 3)) (fun x ↦ 1 - x ^ 2) 0 0 B t ω| ≤
      2 * incrementRunningMaxAbs B 0 1 ω := by
  let f : ℝ → ℝ := fun x ↦ -(k + 1) * (x - x ^ 3); let g : ℝ → ℝ := fun x ↦ 1 - x ^ 2
  let Ψ : ℝ → ℝ := lampertiInvOn (-1) 1 g 0
  have hw₀ : (0 : ℝ) ∈ Ioo (-1) 1 := ⟨by norm_num, by norm_num⟩
  have hfg : IsLampertiCoeffs (-1) 1 f g := isLampertiCoeffs_scaledAllenCahnDrift
  obtain ⟨hH0, _, _⟩ := lampertiTildeH_and_derivs_scaledAllenCahn k
  let y : ℝ≥0 → ℝ := fun s ↦ transformedProcess (-1) 1 f g 0 0 B s ω
  have hsol := solvesPathwiseAdditiveSDE_transformedProcess_of_continuous hfg hw₀ 0 hc
  let φ : ℝ → ℝ := fun u ↦ -k * Ψ (y u.toNNReal)
  have hφ_cont : Continuous φ := continuous_const.mul ((continuous_lampertiInvOn hfg.diffusion hw₀)
    |>.comp (hsol.continuous.comp continuous_real_toNNReal))
  let z : ℝ → ℝ := fun s ↦ ∫ u in (0 : ℝ)..s, φ u
  have hz_deriv : ∀ s, HasDerivAt z (φ s) s := fun s ↦
    intervalIntegral.integral_hasDerivAt_right (hφ_cont.intervalIntegrable 0 s)
      (hφ_cont.stronglyMeasurableAtFilter volume (𝓝 s)) hφ_cont.continuousAt
  have hy_eq : ∀ s : ℝ≥0, y s = z (s : ℝ) + (B s ω - B 0 ω) := fun s ↦ by
    have hs := hsol.eq_at s; rw [lampertiTransform_self, zero_add] at hs
    exact hs.trans (by rw [intervalIntegral.integral_congr fun u _ ↦ hH0 (y u.toNNReal)])
  let M_b : ℝ := incrementRunningMaxAbs B 0 1 ω
  have hMb_nn : 0 ≤ M_b := incrementRunningMaxAbs_nonneg hc zero_le_one
  have hb_le : ∀ s ∈ Icc (0 : ℝ≥0) 1, |B s ω - B 0 ω| ≤ M_b :=
    fun _ hs ↦ le_incrementRunningMaxAbs_of_mem_Icc hc hs
  have hz_le : |z (t : ℝ)| ≤ M_b := by
    by_contra hgt; push Not at hgt
    have hzc : Continuous z := continuous_iff_continuousAt.mpr fun s ↦ (hz_deriv s).continuousAt
    obtain ⟨s₀, hs₀_mem, hs₀_max⟩ := isCompact_Icc.exists_isMaxOn
      (f := fun s ↦ z s * z s) ⟨0, left_mem_Icc.mpr t.coe_nonneg⟩ (hzc.mul hzc).continuousOn
    have hzs₀_gt : M_b < |z s₀| := by
      by_contra hle; push Not at hle
      have hsq_le : z (t : ℝ) * z (t : ℝ) ≤ z s₀ * z s₀ := hs₀_max ⟨t.coe_nonneg, le_rfl⟩
      nlinarith [sq_abs (z s₀), abs_nonneg (z s₀), sq_abs (z (t : ℝ))]
    have hs₀_pos : 0 < s₀ := lt_of_le_of_ne hs₀_mem.1 fun h0 ↦ by
      rw [← h0] at hzs₀_gt; dsimp only [z] at hzs₀_gt
      rw [intervalIntegral.integral_same, abs_zero] at hzs₀_gt; linarith
    have hb_s₀ : |B s₀.toNNReal ω - B 0 ω| ≤ M_b := hb_le s₀.toNNReal
      ⟨zero_le, Real.toNNReal_le_iff_le_coe.mpr (hs₀_mem.2.trans (NNReal.coe_le_coe.mpr ht))⟩
    have hy_s₀ : y s₀.toNNReal = z s₀ + (B s₀.toNNReal ω - B 0 ω) := by
      simpa only [Real.coe_toNNReal _ hs₀_mem.1] using hy_eq s₀.toNNReal
    have hΨ0 : Ψ 0 = 0 := by
      rw [show Ψ 0 = allenCahnPhiInv 0 from lampertiInvOn_allenCahn 0, allenCahnPhiInv_apply]
      norm_num
    have hΨ_mono := strictMono_lampertiInvOn hfg.diffusion hw₀
    have hd_nonneg := deriv_nonneg_of_isMaxOn_Icc hs₀_mem hs₀_pos hs₀_max
      (((hz_deriv s₀).mul (hz_deriv s₀)).congr_deriv (show φ s₀ * z s₀ + z s₀ * φ s₀ =
        2 * z s₀ * φ s₀ by ring))
    dsimp only [φ] at hd_nonneg
    rcases lt_or_gt_of_ne (abs_pos.mp (hMb_nn.trans_lt hzs₀_gt)) with hneg | hpos
    · have hlt_mb : z s₀ < -M_b := by rw [abs_of_neg hneg] at hzs₀_gt; linarith
      have hΨ_neg : Ψ (y s₀.toNNReal) < 0 := hΨ0 ▸ hΨ_mono (by linarith [(abs_le.mp hb_s₀).2])
      nlinarith [mul_pos hk (neg_pos.mpr hΨ_neg)]
    · have hgt_mb : M_b < z s₀ := by rwa [abs_of_pos hpos] at hzs₀_gt
      have hΨ_pos : 0 < Ψ (y s₀.toNNReal) := hΨ0 ▸ hΨ_mono (by linarith [(abs_le.mp hb_s₀).1])
      nlinarith [mul_pos hk hΨ_pos]
  rw [show transformedProcess (-1) 1 f g 0 0 B t ω = y t from rfl, hy_eq t]
  exact (abs_add_le _ _).trans (by linarith [hb_le t ⟨zero_le, ht⟩])

/-- **Standing-assumption-compliant Wiener-space counterexample to unexponentiated `L_H`**:
on standard Wiener space, for every `C > 0` there exist polynomial `(f, g)` on `(-1, 1)` satisfying
`IsLampertiCoeffs (-1) 1 f g` such that at `w₀ = x₀ = 0`, `T = 1`, `M = 1`, `μ = 0`, `p = 2`,
the unexponentiated bound `C * L_H * T^(p/2) * Δt^p` is strictly exceeded. -/
theorem exists_wienerSpace_counterexample_aux_unexponentiated {C : ℝ} (hC : 0 < C) :
    let hm : ∀ t, StronglyMeasurable (gluedWienerProcess t) :=
      fun t ↦ (measurable_gluedWienerProcess t).stronglyMeasurable
    let ℱ := Filtration.natural gluedWienerProcess hm
    let hB := isPreBrownianReal_gluedWienerProcess.isFilteredPreBrownianReal_natural hm
    ∃ f g : ℝ → ℝ,
      let X := exactSolution (-1) 1 f g 0 0 gluedWienerProcess
      let I := hB.itoIntegral (fun τ ω' ↦ deriv (lampertiH (-1) 1 f g 0 0)
        (lampertiTransform g 0 (X τ ω')))
      IsLampertiCoeffs (-1) 1 f g ∧
      IsStrongSDESolution ℱ gluedWienerProcess stdWienerInfinitePi (-1) 1 f g 0 X ∧
      C * lampertiHConst (-1) 1 f g 0 * ((1 : ℝ≥0) : ℝ) ^ ((2 : ℝ) / 2) *
          (gridStep 1 1 : ℝ) ^ (2 : ℝ) <
        ∫ ω, |∫ s in Ioc 0 1, (I s ω - I (gridFloor 1 1 s) ω) ∂nnvolume| ^ (2 : ℝ)
          ∂stdWienerInfinitePi := by
  intro hm ℱ hB
  let B := gluedWienerProcess
  have hBc : ∀ ω, Continuous (fun t ↦ B t ω) := continuous_gluedWienerProcess
  have hw₀ : (0 : ℝ) ∈ Ioo (-1) 1 := ⟨by norm_num, by norm_num⟩
  let g : ℝ → ℝ := fun x ↦ 1 - x ^ 2; let Ψ : ℝ → ℝ := lampertiInvOn (-1) 1 g 0
  let δ : ℝ := 1 - (allenCahnPhiInv 6) ^ 2
  have hδ_pos : 0 < δ := by
    have h6 := allenCahnPhiInv_mem_Ioo 6; dsimp only [δ]; nlinarith [h6.1, h6.2]
  let k : ℝ := 64 * C / δ ^ 2 + 1; have hk_pos : 0 < k := by positivity
  let f : ℝ → ℝ := fun x ↦ -(k + 1) * (x - x ^ 3)
  have hfg : IsLampertiCoeffs (-1) 1 f g := isLampertiCoeffs_scaledAllenCahnDrift
  let X := exactSolution (-1) 1 f g 0 0 B
  refine ⟨f, g, hfg, isStrongSDESolution_exactSolution hfg hw₀ hw₀ hB hBc, ?_⟩
  let H'Y : ℝ≥0 → (ℕ → C(unitInterval, ℝ)) → ℝ :=
    fun τ ω' ↦ deriv (lampertiH (-1) 1 f g 0 0) (lampertiTransform g 0 (X τ ω'))
  have hH'Y_eq : H'Y = fun τ ω' ↦
      deriv (lampertiH (-1) 1 f g 0 0) (transformedProcess (-1) 1 f g 0 0 B τ ω') := by
    ext τ ω'; exact congrArg (deriv (lampertiH (-1) 1 f g 0 0))
      (lampertiTransform_exactSolution f hfg.diffusion hw₀ 0 B τ ω')
  have hbi : BrownianIntegrable ℱ stdWienerInfinitePi H'Y :=
    hH'Y_eq ▸ brownianIntegrable_deriv_lampertiH_transformedProcess hfg hw₀ 0 hB hBc 0
  let G : ℝ≥0 → (ℕ → C(unitInterval, ℝ)) → ℝ := fun r ω ↦ gridTailWeight 1 1 r * H'Y r ω
  have hG_bi : BrownianIntegrable ℱ stdWienerInfinitePi G := by
    have hgw_meas : Measurable (gridTailWeight 1 1) := by
      rw [show gridTailWeight 1 1 = (Ioc 0 1).indicator (fun s : ℝ≥0 ↦ (1 : ℝ) - (s : ℝ)) by
        ext r; rw [gridTailWeight_def, Finset.sum_range_one, zero_add, gridTime_zero,
          gridTime_eq_T zero_lt_one, NNReal.coe_one]
        by_cases hr : r ∈ Ioc 0 1 <;> simp [hr]]
      exact (continuous_const.sub NNReal.continuous_coe).measurable.indicator measurableSet_Ioc
    have hpred := ((hgw_meas.comp ℱ.measurable_fst_predictable).stronglyMeasurable).mul
      hbi.isStronglyPredictable
    refine ⟨hpred, fun S ↦ ((hbi.memLp S).const_mul (gridStep 1 1 : ℝ)).mono
      (hpred.mono ℱ.predictable_le_prod).aestronglyMeasurable (.of_forall fun p ↦ ?_)⟩
    change |gridTailWeight 1 1 p.1 * H'Y p.1 p.2| ≤ |(gridStep 1 1 : ℝ) * H'Y p.1 p.2|
    rw [abs_mul, abs_mul, abs_of_nonneg (gridStep 1 1).coe_nonneg]
    exact mul_le_mul_of_nonneg_right (abs_gridTailWeight_le_gridStep 1 1 p.1) (abs_nonneg _)
  have hae_ito : (fun ω ↦ ∫ s in Ioc 0 1,
        (hB.itoIntegral H'Y s ω - hB.itoIntegral H'Y (gridFloor 1 1 s) ω) ∂nnvolume) =ᵐ[
          stdWienerInfinitePi] hB.itoIntegral G 1 := by
    have h2 := sum_integral_Ioc_itoIntegral_sub_ae_eq hB (.of_forall hBc) hbi 1 (le_rfl : 1 ≤ 1)
    rw [gridTime_eq_T zero_lt_one] at h2
    exact (integral_Ioc_itoIntegral_sub_gridFloor_ae_eq hB (.of_forall hBc) hbi 1 zero_lt_one).trans
      h2
  have hint_eq : (∫ ω, |∫ s in Ioc 0 1,
        (hB.itoIntegral H'Y s ω - hB.itoIntegral H'Y (gridFloor 1 1 s) ω) ∂nnvolume| ^ (2 : ℝ)
        ∂stdWienerInfinitePi) =
      ∫ p, (G p.1 p.2) ^ 2 ∂((timeMeasure 1).prod stdWienerInfinitePi) :=
    (integral_congr_ae (hae_ito.mono fun ω hω ↦ by
      dsimp only at hω; rw [hω, Real.rpow_two, sq_abs])).trans
      (hB.integral_sq_itoIntegral (.of_forall hBc) hG_bi 1)
  change C * _ * _ * _ < ∫ ω, |∫ s in Ioc 0 1,
    (hB.itoIntegral H'Y s ω - hB.itoIntegral H'Y (gridFloor 1 1 s) ω) ∂nnvolume| ^ (2 : ℝ)
      ∂stdWienerInfinitePi
  rw [hint_eq]
  let E₃ : Set (ℕ → C(unitInterval, ℝ)) := {ω | incrementRunningMaxAbs B 0 1 ω ≤ 3}
  have hE₃_meas : MeasurableSet E₃ := measurableSet_le
    (measurable_incrementRunningMaxAbs measurable_gluedWienerProcess hBc 0 1) measurable_const
  have hP_E₃ : (1 / 2 : ℝ) ≤ stdWienerInfinitePi.real E₃ := by
    have htail := isPreBrownianReal_gluedWienerProcess.measureReal_lt_incrementRunningMaxAbs_le
      hm hBc (zero_lt_one : (0 : ℝ≥0) < 1) (by norm_num : (0 : ℝ) ≤ 3)
    have hexp_ge : (8 : ℝ) < Real.exp (9 / 2) := by
      have hcube := pow_le_pow_left₀ (by norm_num)
        (by linarith [Real.add_one_le_exp (3 / 2)] : (5 / 2 : ℝ) ≤ Real.exp (3 / 2)) 3
      rw [← Real.exp_nat_mul, show (3 : ℕ) * (3 / 2 : ℝ) = 9 / 2 by norm_num] at hcube; linarith
    rw [show -3 ^ 2 / (2 * (((1 : ℝ≥0) : ℝ) - ((0 : ℝ≥0) : ℝ))) = -(9 / 2) by norm_num,
      Real.exp_neg, ← div_eq_mul_inv] at htail
    have htail_lt : stdWienerInfinitePi.real E₃ᶜ < 1 / 2 := by
      rw [show E₃ᶜ = {ω | 3 < incrementRunningMaxAbs B 0 1 ω} by ext ω; simp [E₃]]
      exact htail.trans_lt ((div_lt_iff₀ (Real.exp_pos _)).mpr (by linarith))
    have huniv : stdWienerInfinitePi.real E₃ + stdWienerInfinitePi.real E₃ᶜ = 1 := by
      rw [← measureReal_union disjoint_compl_right hE₃_meas.compl, union_compl_self, probReal_univ]
    linarith
  let Rect : Set (ℝ≥0 × (ℕ → C(unitInterval, ℝ))) := Ioc 0 (1 / 2) ×ˢ E₃
  have hRect_meas : MeasurableSet Rect := measurableSet_Ioc.prod hE₃_meas
  let c₀ : ℝ := (1 / 4) * k ^ 2 * δ ^ 2
  obtain ⟨_, hH1, _⟩ := lampertiTildeH_and_derivs_scaledAllenCahn k
  have hΨ_mono := strictMono_lampertiInvOn hfg.diffusion hw₀
  have hΨ_neg6 : allenCahnPhiInv (-6) = -allenCahnPhiInv 6 := by
    rw [allenCahnPhiInv_apply, allenCahnPhiInv_apply, show 2 * (-6 : ℝ) = -(2 * 6) by ring,
      Real.exp_neg]
    field_simp [(Real.exp_pos (2 * 6)).ne']; ring
  have hpt_ge : ∀ p : ℝ≥0 × (ℕ → C(unitInterval, ℝ)),
      Rect.indicator (fun _ ↦ c₀) p ≤ (G p.1 p.2) ^ 2 := fun ⟨r, ω⟩ ↦ by
    by_cases hp : (r, ω) ∈ Rect
    · rw [indicator_of_mem hp]; rcases hp with ⟨hr, hω⟩
      have hr_le1 : r ≤ 1 := hr.2.trans (by norm_num)
      have hgw_ge : (1 / 2 : ℝ) ≤ gridTailWeight 1 1 r := by
        rw [gridTailWeight_def, Finset.sum_range_one, zero_add, gridTime_zero,
          gridTime_eq_T zero_lt_one, ite_eq_left ⟨hr.1, hr_le1⟩, NNReal.coe_one]
        have hr_coe : (r : ℝ) ≤ 1 / 2 := by exact_mod_cast hr.2
        linarith
      set y := transformedProcess (-1) 1 f g 0 0 B r ω
      have hy_bd : |y| ≤ 6 := by
        have h2 := abs_transformedProcess_scaledAllenCahn_le hk_pos (hBc ω) hr_le1
        have hω' : incrementRunningMaxAbs B 0 1 ω ≤ 3 := hω
        linarith
      have hΨ_abs : |Ψ y| ≤ allenCahnPhiInv 6 := by
        rw [← lampertiInvOn_allenCahn 6]
        have hlo : Ψ (-6) ≤ Ψ y := hΨ_mono.monotone (abs_le.mp hy_bd).1
        rw [show Ψ (-6) = -Ψ 6 by
          dsimp only [Ψ]; rw [lampertiInvOn_allenCahn, lampertiInvOn_allenCahn, hΨ_neg6]] at hlo
        exact abs_le.mpr ⟨hlo, hΨ_mono.monotone (abs_le.mp hy_bd).2⟩
      have h1sub_ge : δ ≤ 1 - (Ψ y) ^ 2 := by
        dsimp only [δ]
        have hsq_le : (Ψ y) ^ 2 ≤ (allenCahnPhiInv 6) ^ 2 := by
          rw [← sq_abs (Ψ y)]; exact pow_le_pow_left₀ (abs_nonneg _) hΨ_abs 2
        linarith
      have hH'_sq : k ^ 2 * δ ^ 2 ≤ (H'Y r ω) ^ 2 := by
        rw [show H'Y r ω = -k * (1 - (Ψ y) ^ 2) by
            rw [hH'Y_eq]; dsimp only [y, f, g]; rw [deriv_lampertiH_eq_deriv_lampertiTildeH, hH1 y],
          show (-k * (1 - (Ψ y) ^ 2)) ^ 2 = k ^ 2 * (1 - (Ψ y) ^ 2) ^ 2 by ring]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hδ_pos.le h1sub_ge 2) (sq_nonneg k)
      dsimp only [G, c₀]; rw [mul_pow, mul_assoc]
      exact mul_le_mul (by nlinarith) hH'_sq (by positivity) (by positivity)
    · rw [indicator_of_notMem hp]; exact sq_nonneg _
  have hRect_meas_ge : (1 / 4 : ℝ) ≤ ((timeMeasure 1).prod stdWienerInfinitePi).real Rect := by
    have hprod : ((timeMeasure 1).prod stdWienerInfinitePi).real Rect =
        (timeMeasure 1).real (Ioc 0 (1 / 2)) * stdWienerInfinitePi.real E₃ := by
      simp only [Measure.real, Rect, Measure.prod_prod, ENNReal.toReal_mul]
    have ht_half : (timeMeasure 1).real (Ioc 0 (1 / 2)) = 1 / 2 := by
      rw [Measure.real, timeMeasure_Ioc, min_eq_left (by norm_num : (1 / 2 : ℝ≥0) ≤ 1)]; norm_num
    rw [hprod, ht_half]; linarith
  have hlow : (1 / 16 : ℝ) * δ ^ 2 * k ^ 2 ≤
      ∫ p, (G p.1 p.2) ^ 2 ∂((timeMeasure 1).prod stdWienerInfinitePi) := by
    have hmono := integral_mono ((integrable_const c₀).indicator hRect_meas)
      (hG_bi.memLp_timeMeasure 1).integrable_sq hpt_ge
    rw [integral_indicator_const _ hRect_meas, smul_eq_mul] at hmono
    exact (by dsimp only [c₀]; ring : (1 / 16 : ℝ) * δ ^ 2 * k ^ 2 = (1 / 4) * c₀).trans_le
      ((mul_le_mul_of_nonneg_right hRect_meas_ge (by dsimp only [c₀]; positivity)).trans hmono)
  have hupp_lhs : C * lampertiHConst (-1) 1 f g 0 * ((1 : ℝ≥0) : ℝ) ^ ((2 : ℝ) / 2) *
      (gridStep 1 1 : ℝ) ^ (2 : ℝ) ≤ 4 * C * k := by
    rw [show ((1 : ℝ≥0) : ℝ) ^ ((2 : ℝ) / 2) = 1 by norm_num,
      show (gridStep 1 1 : ℝ) ^ (2 : ℝ) = 1 by simp [gridStep_def], mul_one, mul_one]
    nlinarith [lampertiHConst_scaledAllenCahn_le hk_pos.le]
  have h1 : 64 * C < δ ^ 2 * k := by
    have hk_gt : 64 * C / δ ^ 2 < k := by dsimp only [k]; linarith
    linarith [(div_lt_iff₀ (sq_pos_of_pos hδ_pos)).mp hk_gt]
  nlinarith

/-- Specialization of `exists_wienerSpace_counterexample_aux_unexponentiated` to `C = bdgConst 2`.
-/
theorem exists_wienerSpace_counterexample_aux_bdgConst :
    let hm : ∀ t, StronglyMeasurable (gluedWienerProcess t) :=
      fun t ↦ (measurable_gluedWienerProcess t).stronglyMeasurable
    let ℱ := Filtration.natural gluedWienerProcess hm
    let hB := isPreBrownianReal_gluedWienerProcess.isFilteredPreBrownianReal_natural hm
    ∃ f g : ℝ → ℝ,
      let X := exactSolution (-1) 1 f g 0 0 gluedWienerProcess
      let I := hB.itoIntegral (fun τ ω' ↦ deriv (lampertiH (-1) 1 f g 0 0)
        (lampertiTransform g 0 (X τ ω')))
      IsLampertiCoeffs (-1) 1 f g ∧
      IsStrongSDESolution ℱ gluedWienerProcess stdWienerInfinitePi (-1) 1 f g 0 X ∧
      bdgConst 2 * lampertiHConst (-1) 1 f g 0 * ((1 : ℝ≥0) : ℝ) ^ ((2 : ℝ) / 2) *
          (gridStep 1 1 : ℝ) ^ (2 : ℝ) <
        ∫ ω, |∫ s in Ioc 0 1, (I s ω - I (gridFloor 1 1 s) ω) ∂nnvolume| ^ (2 : ℝ)
          ∂stdWienerInfinitePi :=
  exists_wienerSpace_counterexample_aux_unexponentiated (bdgConst_pos 2)

/-- **Standing-assumption-compliant Wiener-space counterexample to omitting `+ μ` in the Itô
drift integrand**: on standard Wiener space, for the Allen–Cahn SDE on `(-1, 1)` with `w₀ = x₀ = 0`
and nonzero shift `μ = 1`, almost surely for **every** `s > 0`, the unshifted formula writing
`H(Y_r) H'(Y_r)` instead of `(H(Y_r) + μ) H'(Y_r)` fails strictly. -/
theorem wienerSpace_counterexample_ito_omitting_mu :
    let hm : ∀ t, StronglyMeasurable (gluedWienerProcess t) :=
      fun t ↦ (measurable_gluedWienerProcess t).stronglyMeasurable
    let ℱ := Filtration.natural gluedWienerProcess hm
    let hB := isPreBrownianReal_gluedWienerProcess.isFilteredPreBrownianReal_natural hm
    let f : ℝ → ℝ := fun x ↦ x - x ^ 3; let g : ℝ → ℝ := fun x ↦ 1 - x ^ 2
    let X := exactSolution (-1) 1 f g 0 0 gluedWienerProcess
    let Y : ℝ≥0 → (ℕ → C(unitInterval, ℝ)) → ℝ := fun t ω ↦ lampertiTransform g 0 (X t ω)
    let H : ℝ → ℝ := lampertiH (-1) 1 f g 0 1
    IsLampertiCoeffs (-1) 1 f g ∧
    IsStrongSDESolution ℱ gluedWienerProcess stdWienerInfinitePi (-1) 1 f g 0 X ∧
    ∀ᵐ ω ∂stdWienerInfinitePi, ∀ s : ℝ≥0, 0 < s →
      H (Y s ω) ≠ H (Y 0 ω) +
        (∫ r in Ioc 0 s, (H (Y r ω) * deriv H (Y r ω) + (1 / 2) * deriv (deriv H) (Y r ω))
          ∂nnvolume) + hB.itoIntegral (fun r ω' ↦ deriv H (Y r ω')) s ω := by
  intro hm ℱ hB f g X Y H
  have hw₀ : (0 : ℝ) ∈ Ioo (-1) 1 := ⟨by norm_num, by norm_num⟩
  have hBc : ∀ ω, Continuous (fun t ↦ gluedWienerProcess t ω) := continuous_gluedWienerProcess
  have hfg : IsLampertiCoeffs (-1) 1 f g := by
    simpa only [one_mul] using isLampertiCoeffs_allenCahn zero_lt_one
  have hY_eq : Y = transformedProcess (-1) 1 f g 0 0 gluedWienerProcess :=
    funext fun t ↦ funext fun ω ↦
      lampertiTransform_exactSolution f hfg.diffusion hw₀ 0 gluedWienerProcess t ω
  have hH_val : ∀ y, H y = 2 * lampertiInvOn (-1) 1 g 0 y - 1 := fun y ↦ by
    have hdrift := allenCahnDrift_identity 1 (lampertiInvOn_mem_Ioo hfg.diffusion hw₀ y)
    dsimp only [H]; rw [lampertiH_apply, lampertiTildeH_apply]; dsimp only [f, g]; linarith
  have hH'_pos : ∀ y, 0 < deriv H y := fun y ↦ by
    have hd : HasDerivAt H (2 * g (lampertiInvOn (-1) 1 g 0 y)) y := by
      rw [funext hH_val]
      exact ((hasDerivAt_lampertiInvOn hfg.diffusion hw₀ y).const_mul 2).sub_const 1
    rw [hd.deriv]; exact mul_pos zero_lt_two
      (hfg.diffusion.pos_of_mem_Ioo (lampertiInvOn_mem_Ioo hfg.diffusion hw₀ y))
  have hbi := brownianIntegrable_deriv_lampertiH_transformedProcess hfg hw₀ 0 hB hBc 1
  refine ⟨hfg, isStrongSDESolution_exactSolution hfg hw₀ hw₀ hB hBc, ?_⟩; rw [hY_eq]
  filter_upwards [ito_lampertiH_sub_ae hfg hw₀ 0 hB hBc 1,
    hB.itoIntegral_zero_ae_eq (.of_forall hBc) hbi] with ω hito hI0 s hs hfalse
  let yPath : ℝ≥0 → ℝ := fun r ↦ transformedProcess (-1) 1 f g 0 0 gluedWienerProcess r ω
  have hy_cont := continuous_transformedProcess_of_continuous hfg hw₀ 0 (hBc ω)
  have hint_on {φ : ℝ≥0 → ℝ} (hφ : Continuous φ) : IntegrableOn φ (Ioc 0 s) nnvolume :=
    (hφ.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hH_c2 : ContDiff ℝ 2 H := contDiff_lampertiH hfg hw₀ 1
  have hH_cont : Continuous H := (lipschitzWith_lampertiH hfg hw₀ 1).continuous
  have hH'_cont : Continuous (deriv H) := (lipschitzWith_deriv_lampertiH hfg hw₀ 1).continuous
  have hH''_cont : Continuous (deriv (deriv H)) := (hH_c2.deriv' (n := 1)).continuous_deriv_one
  have hHt_cont : Continuous (lampertiTildeH (-1) 1 f g 0) := by
    rw [show lampertiTildeH (-1) 1 f g 0 = lampertiH (-1) 1 f g 0 0 by ext z; simp]
    exact (lipschitzWith_lampertiH hfg hw₀ 0).continuous
  let D_true : ℝ≥0 → ℝ := fun r ↦
    deriv H (yPath r) * lampertiTildeH (-1) 1 f g 0 (yPath r) + (1 / 2) * deriv (deriv H) (yPath r)
  let D_wrong : ℝ≥0 → ℝ := fun r ↦
    H (yPath r) * deriv H (yPath r) + (1 / 2) * deriv (deriv H) (yPath r)
  have hi_true : IntegrableOn D_true (Ioc 0 s) nnvolume :=
    hint_on (((hH'_cont.comp hy_cont).mul (hHt_cont.comp hy_cont)).add
      (continuous_const.mul (hH''_cont.comp hy_cont)))
  have hi_wrong : IntegrableOn D_wrong (Ioc 0 s) nnvolume :=
    hint_on (((hH_cont.comp hy_cont).mul (hH'_cont.comp hy_cont)).add
      (continuous_const.mul (hH''_cont.comp hy_cont)))
  have htrue_s := hito 0 s zero_le
  have hI0' : hB.itoIntegral (fun r ω' ↦ deriv H
      (transformedProcess (-1) 1 f g 0 0 gluedWienerProcess r ω')) 0 ω = 0 := hI0
  rw [hI0', sub_zero] at htrue_s
  have hdiff_zero : ∫ r in Ioc 0 s, (D_true r - D_wrong r) ∂nnvolume = 0 := by
    rw [integral_sub hi_true hi_wrong]; dsimp only [D_true, D_wrong, yPath, H] at htrue_s hfalse ⊢
    linarith
  simp_rw [show ∀ r, D_true r - D_wrong r = deriv H (yPath r) from fun r ↦ by
    dsimp only [D_true, D_wrong, H]; rw [lampertiH_apply]; ring] at hdiff_zero
  obtain ⟨r₀, _, hr₀_min⟩ := isCompact_Icc.exists_isMinOn ⟨0, left_mem_Icc.mpr zero_le⟩
    (hH'_cont.comp hy_cont).continuousOn
  have hint_ge : (s : ℝ) * deriv H (yPath r₀) ≤ ∫ r in Ioc 0 s, deriv H (yPath r) ∂nnvolume := by
    rw [← show ∫ _ in Ioc (0 : ℝ≥0) s, deriv H (yPath r₀) ∂nnvolume = (s : ℝ) * deriv H (yPath r₀)
      by rw [setIntegral_const, Measure.real_def, nnvolume_Ioc, tsub_zero, ENNReal.coe_toReal,
        smul_eq_mul]]
    exact setIntegral_mono_on (hint_on (φ := fun _ ↦ deriv H (yPath r₀)) continuous_const)
      (hint_on (hH'_cont.comp hy_cont)) measurableSet_Ioc fun _ hr ↦
        hr₀_min (Ioc_subset_Icc_self hr)
  linarith [mul_pos (NNReal.coe_pos.mpr hs) (hH'_pos (yPath r₀))]

end ErrataCounterexamples

end Papers.arxiv_2308_04075

end
end
