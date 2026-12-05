module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muhammad Al-Zafar Khan, Mervlyn Moodley,
   Francesco Petruccione, "Soliton Solutions and Conservation Laws for a Self-interacting Scalar
   Field in \(\phi^{4}\) Theory", arXiv:2305.09338 (v1), https://arxiv.org/abs/2305.09338v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.RCLike.Sqrt
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2305_09338.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Sine-Cosine Method Soliton Solutions, Errata, and Sharp Repairs

Formalizes the sine-cosine ansatz, the resulting ODE expansion, algebraic balancing,
counterexamples to the printed sign-erroneous secant formulas and positivity claim, and the sharp
repaired real `sec`, global smooth real `sech`, and complex `sec` soliton families for the
$(1+1)$-dimensional $\Phi^{4}$ equation.

## Main declarations

* `Papers.arxiv_2305_09338.phi4Residual1DR_travelingWave`,
  `Papers.arxiv_2305_09338.phi4Residual1DC_travelingWave`: traveling-wave reduction from the
  $(1+1)$-dimensional real and complex $\Phi^{4}$ PDEs to the corresponding ODEs.
* `Papers.arxiv_2305_09338.cosAnsatzR`, `Papers.arxiv_2305_09338.sinAnsatzR`,
  `Papers.arxiv_2305_09338.secAnsatzR`, `Papers.arxiv_2305_09338.secAnsatzC`:
  real power-cosine, power-sine, and real/complex secant ansätze, together with their exact
  $\Phi^{4}$ ODE residual identities.
* `Papers.arxiv_2305_09338.printedSecSolR`, `Papers.arxiv_2305_09338.printedSecSolC`,
  `Papers.arxiv_2305_09338.printedEq15_1`: counterexamples refuting the printed balancing sign,
  the printed real and complex secant solutions, the $\Xi$-omitted ODE form, and the everywhere
  positivity claim for secant.
* `Papers.arxiv_2305_09338.repairedSecSolR`, `Papers.arxiv_2305_09338.repairedSechSolR`,
  `Papers.arxiv_2305_09338.repairedSecSolC`: sharp repaired real `sec` ($c < 0, w^{2} > 1$),
  smooth global real `sech` ($c < 0, w^{2} < 1$), and complex `sec` ($c > 0, w \neq \pm 1$)
  $\Phi^{4}$ soliton solutions.

## Source correspondence

Read against `arXiv:2305.09338v1`: `\label{11}`, `\label{13.1}`--`\label{13.3}`, Section
`\label{DISCUSSION}` (line 702), and
Appendix `\label{B.4}`--`\label{B.5}`.

## Formalization Notes

* `\label{13.2}` drops the minus sign when moving $c\lambda^{3}$ to the right-hand side, which
  forces `\label{14}` and `\label{15.2}` to fail the $\Phi^{4}$ equation for both real ($c > 0$,
  $w^{2} > 1$) and complex ($c = 1, m = 2, w = 1/2$) parameter regimes.
* `\label{15.1}` omits the traveling-wave variable $\Xi$ inside $\sec(\cdot)$.
* Section `\label{DISCUSSION}` (line 702) incorrectly asserts that $\sec$ is positive for all
  arguments when explaining why the four sign choices merge into two solutions (the true mechanism
  is evenness $\cos(-\theta) = \cos(\theta)$).
-/

public section

namespace Papers.arxiv_2305_09338

open Real
open scoped Topology

/-! ### Traveling-Wave PDE-to-ODE Reduction -/

private noncomputable def travelingWaveCLM (w : ℝ) : ℝ × ℝ →L[ℝ] ℝ :=
  ContinuousLinearMap.fst ℝ ℝ ℝ - w • ContinuousLinearMap.snd ℝ ℝ ℝ

@[simp]
private theorem travelingWaveCLM_apply (w : ℝ) (p : ℝ × ℝ) :
    travelingWaveCLM w p = p.1 - w * p.2 := by
  simp [travelingWaveCLM, smul_eq_mul]

private noncomputable def travelingWaveCLMC (w : ℝ) : ℝ × ℝ →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp (travelingWaveCLM w)

@[simp]
private theorem travelingWaveCLMC_apply (w : ℝ) (p : ℝ × ℝ) :
    travelingWaveCLMC w p = ((p.1 - w * p.2 : ℝ) : ℂ) := by
  simp [travelingWaveCLMC]

/-- Reduction of the $(1+1)$-dimensional real $\Phi^{4}$ PDE residual on a traveling-wave
profile `fun q ↦ U (q.1 - w * q.2)` to the traveling-wave ODE residual `phi4ODEResidual`. -/
theorem phi4Residual1DR_travelingWave {w m c : ℝ} {U : ℝ → ℝ} {p : ℝ × ℝ}
    (hU : ∀ᶠ ξ in 𝓝 (p.1 - w * p.2), DifferentiableAt ℝ U ξ)
    (hU' : DifferentiableAt ℝ (deriv U) (p.1 - w * p.2)) :
    phi4Residual1DR m c (fun q ↦ U (q.1 - w * q.2)) p =
      phi4ODEResidual w m c U (p.1 - w * p.2) := by
  let L := travelingWaveCLM w
  have hev : ∀ᶠ q in 𝓝 p, DifferentiableAt ℝ U (L q) := by
    simpa [L] using L.continuous.continuousAt.eventually hU
  have hfirst (v : ℝ × ℝ) :
      partialDir (fun q ↦ U (L q)) v =ᶠ[𝓝 p] fun q ↦ L v * deriv U (L q) := by
    filter_upwards [hev] with q hq
    simpa [smul_eq_mul] using partialDir_comp_linear_real (U := U) L (v := v) (p := q) hq
  have hsecond (v : ℝ × ℝ) :
      partialDir (partialDir (fun q ↦ U (L q)) v) v p = L v ^ 2 * deriv (deriv U) (L p) := by
    rw [partialDir_def, (hfirst v).fderiv_eq, ← partialDir_def]
    have hdp : DifferentiableAt ℝ (deriv U) (L p) := by simpa [L] using hU'
    have hcomp : DifferentiableAt ℝ (fun q ↦ deriv U (L q)) p := hdp.comp p L.differentiableAt
    rw [partialDir_const_mul (L v) (fun q ↦ deriv U (L q)) v p hcomp]
    have hlin := partialDir_comp_linear_real (U := deriv U) L (v := v) (p := p) hdp
    rw [hlin, smul_eq_mul]
    ring
  rw [phi4Residual1DR_def, phi4ODEResidual_def]
  have ht := hsecond (0, 1)
  have hx := hsecond (1, 0)
  have hLt : L (0, 1) = -w := by simp [L]
  have hLx : L (1, 0) = 1 := by simp [L]
  have hLp : L p = p.1 - w * p.2 := by simp [L]
  change partialDir (partialDir (fun q ↦ U (L q)) (0, 1)) (0, 1) p -
      partialDir (partialDir (fun q ↦ U (L q)) (1, 0)) (1, 0) p +
      m ^ 2 * U (L p) + c * U (L p) ^ 3 = _
  rw [ht, hx, hLt, hLx, hLp]
  ring

/-- Reduction of the $(1+1)$-dimensional complex $\Phi^{4}$ PDE residual on a traveling-wave
profile `fun q ↦ U ((q.1 - w * q.2 : ℝ) : ℂ)` to `phi4ODEResidualC`. -/
theorem phi4Residual1DC_travelingWave {w : ℝ} {m c : ℂ} {U : ℂ → ℂ} {p : ℝ × ℝ}
    (hU : ∀ᶠ z in 𝓝 ((p.1 - w * p.2 : ℝ) : ℂ), DifferentiableAt ℂ U z)
    (hU' : DifferentiableAt ℂ (deriv U) ((p.1 - w * p.2 : ℝ) : ℂ)) :
    phi4Residual1DC m c (fun q ↦ U ((q.1 - w * q.2 : ℝ) : ℂ)) p =
      phi4ODEResidualC (w : ℂ) m c U ((p.1 - w * p.2 : ℝ) : ℂ) := by
  let L := travelingWaveCLMC w
  have hev : ∀ᶠ q in 𝓝 p, DifferentiableAt ℂ U (L q) := by
    simpa [L] using L.continuous.continuousAt.eventually hU
  have hcomp_deriv {g : ℂ → ℂ} {v q : ℝ × ℝ} (hg : DifferentiableAt ℂ g (L q)) :
      partialDir (fun y ↦ g (L y)) v q = L v * deriv g (L q) := by
    have hgdR : HasFDerivAt (𝕜 := ℝ) g
        ((ContinuousLinearMap.toSpanSingleton ℂ (deriv g (L q))).restrictScalars ℝ) (L q) :=
      hg.hasDerivAt.hasFDerivAt.restrictScalars ℝ
    have hc := hgdR.comp q L.hasFDerivAt
    change partialDir (g ∘ L) v q = _
    rw [partialDir_def, hc.fderiv, ContinuousLinearMap.comp_apply]
    simp [smul_eq_mul]
  have hfirst (v : ℝ × ℝ) :
      partialDir (fun q ↦ U (L q)) v =ᶠ[𝓝 p] fun q ↦ L v * deriv U (L q) := by
    filter_upwards [hev] with q hq
    exact hcomp_deriv hq
  have hsecond (v : ℝ × ℝ) :
      partialDir (partialDir (fun q ↦ U (L q)) v) v p = L v ^ 2 * deriv (deriv U) (L p) := by
    rw [partialDir_def, (hfirst v).fderiv_eq, ← partialDir_def]
    have hdp : DifferentiableAt ℂ (deriv U) (L p) := by simpa [L] using hU'
    have hdpR : DifferentiableAt ℝ (fun q ↦ deriv U (L q)) p :=
      (hdp.restrictScalars ℝ).comp p L.differentiableAt
    rw [partialDir_const_mul (L v) (fun q ↦ deriv U (L q)) v p hdpR, hcomp_deriv hdp]
    ring
  rw [phi4Residual1DC_def, phi4ODEResidualC_def]
  have ht := hsecond (0, 1)
  have hx := hsecond (1, 0)
  have hLt : L (0, 1) = (-w : ℂ) := by simp [L]
  have hLx : L (1, 0) = (1 : ℂ) := by simp [L]
  have hLp : L p = ((p.1 - w * p.2 : ℝ) : ℂ) := by simp [L]
  change partialDir (partialDir (fun q ↦ U (L q)) (0, 1)) (0, 1) p -
      partialDir (partialDir (fun q ↦ U (L q)) (1, 0)) (1, 0) p +
      m ^ 2 * U (L p) + c * U (L p) ^ 3 = _
  rw [ht, hx, hLt, hLx, hLp]
  ring

/-! ### Sine-Cosine Ansätze and Exact ODE Residual Identities -/

/-- Real power-cosine traveling-wave ansatz `lam * (Real.cos (chi * ξ)) ^ beta`. -/
noncomputable def cosAnsatzR (lam beta chi ξ : ℝ) : ℝ :=
  lam * (Real.cos (chi * ξ)) ^ beta

theorem cosAnsatzR_def (lam beta chi : ℝ) :
    cosAnsatzR lam beta chi = fun ξ ↦ lam * (Real.cos (chi * ξ)) ^ beta := by rfl

@[simp]
theorem cosAnsatzR_apply (lam beta chi ξ : ℝ) :
    cosAnsatzR lam beta chi ξ = lam * (Real.cos (chi * ξ)) ^ beta := by rfl

/-- Real power-sine traveling-wave ansatz `lam * (Real.sin (chi * ξ)) ^ beta`. -/
noncomputable def sinAnsatzR (lam beta chi ξ : ℝ) : ℝ :=
  lam * (Real.sin (chi * ξ)) ^ beta

theorem sinAnsatzR_def (lam beta chi : ℝ) :
    sinAnsatzR lam beta chi = fun ξ ↦ lam * (Real.sin (chi * ξ)) ^ beta := by rfl

@[simp]
theorem sinAnsatzR_apply (lam beta chi ξ : ℝ) :
    sinAnsatzR lam beta chi ξ = lam * (Real.sin (chi * ξ)) ^ beta := by rfl

/-- Real secant traveling-wave ansatz `lam * (Real.cos (chi * ξ))⁻¹`. -/
noncomputable def secAnsatzR (lam chi ξ : ℝ) : ℝ :=
  lam * (Real.cos (chi * ξ))⁻¹

theorem secAnsatzR_def (lam chi : ℝ) :
    secAnsatzR lam chi = fun ξ ↦ lam * (Real.cos (chi * ξ))⁻¹ := by rfl

@[simp]
theorem secAnsatzR_apply (lam chi ξ : ℝ) :
    secAnsatzR lam chi ξ = lam * (Real.cos (chi * ξ))⁻¹ := by rfl

/-- Complex secant traveling-wave ansatz `lam * (Complex.cos (chi * ξ))⁻¹`. -/
noncomputable def secAnsatzC (lam chi ξ : ℂ) : ℂ :=
  lam * (Complex.cos (chi * ξ))⁻¹

theorem secAnsatzC_def (lam chi : ℂ) :
    secAnsatzC lam chi = fun ξ ↦ lam * (Complex.cos (chi * ξ))⁻¹ := by rfl

@[simp]
theorem secAnsatzC_apply (lam chi ξ : ℂ) :
    secAnsatzC lam chi ξ = lam * (Complex.cos (chi * ξ))⁻¹ := by rfl

/-- Exact ODE residual of the power-cosine ansatz whenever `0 < Real.cos (chi * ξ)`. -/
theorem phi4ODEResidual_cosAnsatzR {w m c lam beta chi ξ : ℝ}
    (hcos : 0 < Real.cos (chi * ξ)) :
    phi4ODEResidual w m c (cosAnsatzR lam beta chi) ξ =
      (beta * lam * chi ^ 2 - w ^ 2 * beta * lam * chi ^ 2 -
        beta ^ 2 * lam * chi ^ 2 + w ^ 2 * beta ^ 2 * lam * chi ^ 2) *
          (Real.cos (chi * ξ)) ^ (beta - 2) +
        (m ^ 2 * lam + beta ^ 2 * lam * chi ^ 2 - w ^ 2 * beta ^ 2 * lam * chi ^ 2) *
          (Real.cos (chi * ξ)) ^ beta +
        c * lam ^ 3 * (Real.cos (chi * ξ)) ^ (3 * beta) := by
  let g : ℝ → ℝ := fun x ↦
    -lam * beta * chi * Real.sin (chi * x) * (Real.cos (chi * x)) ^ (beta - 1)
  have hev_pos : ∀ᶠ x in 𝓝 ξ, 0 < Real.cos (chi * x) :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).continuousAt.eventually
      (isOpen_Ioi.mem_nhds hcos)
  have hev_deriv : deriv (cosAnsatzR lam beta chi) =ᶠ[𝓝 ξ] g := by
    filter_upwards [hev_pos] with x hx
    have h1 : HasDerivAt (fun t ↦ chi * t) chi x := by
      simpa using (hasDerivAt_id x).const_mul chi
    have h2 := (Real.hasDerivAt_cos (chi * x)).comp x h1
    have h3 : HasDerivAt (cosAnsatzR lam beta chi) _ x :=
      (h2.rpow_const (Or.inl (ne_of_gt hx))).const_mul lam
    rw [h3.deriv]
    dsimp [g]
    ring
  have h1 : HasDerivAt (fun t ↦ chi * t) chi ξ := by
    simpa using (hasDerivAt_id ξ).const_mul chi
  have ha := ((Real.hasDerivAt_sin (chi * ξ)).comp ξ h1).const_mul (-lam * beta * chi)
  have hb := ((Real.hasDerivAt_cos (chi * ξ)).comp ξ h1).rpow_const (p := beta - 1)
    (Or.inl (ne_of_gt hcos))
  have hg : HasDerivAt g _ ξ := ha.mul hb
  have hd2 : deriv (deriv (cosAnsatzR lam beta chi)) ξ = deriv g ξ :=
    Filter.EventuallyEq.deriv_eq hev_deriv
  rw [phi4ODEResidual_def, hd2, hg.deriv, cosAnsatzR_apply]
  have hr1 : (Real.cos (chi * ξ)) ^ (beta - 1) * Real.cos (chi * ξ) =
      (Real.cos (chi * ξ)) ^ beta := by
    conv_lhs => rhs; rw [← Real.rpow_one (Real.cos (chi * ξ))]
    rw [← Real.rpow_add hcos]
    ring_nf
  have hr2 : (Real.cos (chi * ξ)) ^ (beta - 1 - 1) * Real.sin (chi * ξ) ^ 2 =
      (Real.cos (chi * ξ)) ^ (beta - 2) - (Real.cos (chi * ξ)) ^ beta := by
    have hsub : beta - 1 - 1 = beta - 2 := by ring
    have hsq : Real.cos (chi * ξ) ^ 2 = (Real.cos (chi * ξ)) ^ (2 : ℝ) := by
      rw [← Real.rpow_natCast (Real.cos (chi * ξ)) 2]
      norm_num
    rw [Real.sin_sq (chi * ξ), hsub, mul_sub, mul_one, hsq, ← Real.rpow_add hcos]
    ring_nf
  have hr3 : ((Real.cos (chi * ξ)) ^ beta) ^ 3 = (Real.cos (chi * ξ)) ^ (3 * beta) := by
    rw [← Real.rpow_natCast ((Real.cos (chi * ξ)) ^ beta) 3, ← Real.rpow_mul (le_of_lt hcos)]
    ring_nf
  dsimp only [Function.comp_apply]
  linear_combination (w ^ 2 - 1) * (-lam * beta * chi ^ 2) * hr1 +
    (w ^ 2 - 1) * (lam * beta * (beta - 1) * chi ^ 2) * hr2 + (c * lam ^ 3) * hr3

/-- Exact ODE residual of the power-sine ansatz whenever `0 < Real.sin (chi * ξ)`. -/
theorem phi4ODEResidual_sinAnsatzR {w m c lam beta chi ξ : ℝ}
    (hsin : 0 < Real.sin (chi * ξ)) :
    phi4ODEResidual w m c (sinAnsatzR lam beta chi) ξ =
      (beta * lam * chi ^ 2 - w ^ 2 * beta * lam * chi ^ 2 -
        beta ^ 2 * lam * chi ^ 2 + w ^ 2 * beta ^ 2 * lam * chi ^ 2) *
          (Real.sin (chi * ξ)) ^ (beta - 2) +
        (m ^ 2 * lam + beta ^ 2 * lam * chi ^ 2 - w ^ 2 * beta ^ 2 * lam * chi ^ 2) *
          (Real.sin (chi * ξ)) ^ beta +
        c * lam ^ 3 * (Real.sin (chi * ξ)) ^ (3 * beta) := by
  let g : ℝ → ℝ := fun x ↦
    lam * beta * chi * Real.cos (chi * x) * (Real.sin (chi * x)) ^ (beta - 1)
  have hev_pos : ∀ᶠ x in 𝓝 ξ, 0 < Real.sin (chi * x) :=
    (Real.continuous_sin.comp (continuous_const.mul continuous_id)).continuousAt.eventually
      (isOpen_Ioi.mem_nhds hsin)
  have hev_deriv : deriv (sinAnsatzR lam beta chi) =ᶠ[𝓝 ξ] g := by
    filter_upwards [hev_pos] with x hx
    have h1 : HasDerivAt (fun t ↦ chi * t) chi x := by
      simpa using (hasDerivAt_id x).const_mul chi
    have h2 := (Real.hasDerivAt_sin (chi * x)).comp x h1
    have h3 : HasDerivAt (sinAnsatzR lam beta chi) _ x :=
      (h2.rpow_const (Or.inl (ne_of_gt hx))).const_mul lam
    rw [h3.deriv]
    dsimp [g]
    ring
  have h1 : HasDerivAt (fun t ↦ chi * t) chi ξ := by
    simpa using (hasDerivAt_id ξ).const_mul chi
  have ha := ((Real.hasDerivAt_cos (chi * ξ)).comp ξ h1).const_mul (lam * beta * chi)
  have hb := ((Real.hasDerivAt_sin (chi * ξ)).comp ξ h1).rpow_const (p := beta - 1)
    (Or.inl (ne_of_gt hsin))
  have hg : HasDerivAt g _ ξ := ha.mul hb
  have hd2 : deriv (deriv (sinAnsatzR lam beta chi)) ξ = deriv g ξ :=
    Filter.EventuallyEq.deriv_eq hev_deriv
  rw [phi4ODEResidual_def, hd2, hg.deriv, sinAnsatzR_apply]
  have hr1 : (Real.sin (chi * ξ)) ^ (beta - 1) * Real.sin (chi * ξ) =
      (Real.sin (chi * ξ)) ^ beta := by
    conv_lhs => rhs; rw [← Real.rpow_one (Real.sin (chi * ξ))]
    rw [← Real.rpow_add hsin]
    ring_nf
  have hr2 : (Real.sin (chi * ξ)) ^ (beta - 1 - 1) * Real.cos (chi * ξ) ^ 2 =
      (Real.sin (chi * ξ)) ^ (beta - 2) - (Real.sin (chi * ξ)) ^ beta := by
    have hsub : beta - 1 - 1 = beta - 2 := by ring
    have hsq : Real.sin (chi * ξ) ^ 2 = (Real.sin (chi * ξ)) ^ (2 : ℝ) := by
      rw [← Real.rpow_natCast (Real.sin (chi * ξ)) 2]
      norm_num
    have hcsq : Real.cos (chi * ξ) ^ 2 = 1 - Real.sin (chi * ξ) ^ 2 := by
      linarith [Real.sin_sq_add_cos_sq (chi * ξ)]
    rw [hcsq, hsub, mul_sub, mul_one, hsq, ← Real.rpow_add hsin]
    ring_nf
  have hr3 : ((Real.sin (chi * ξ)) ^ beta) ^ 3 = (Real.sin (chi * ξ)) ^ (3 * beta) := by
    rw [← Real.rpow_natCast ((Real.sin (chi * ξ)) ^ beta) 3, ← Real.rpow_mul (le_of_lt hsin)]
    ring_nf
  dsimp only [Function.comp_apply]
  linear_combination (w ^ 2 - 1) * (-lam * beta * chi ^ 2) * hr1 +
    (w ^ 2 - 1) * (lam * beta * (beta - 1) * chi ^ 2) * hr2 + (c * lam ^ 3) * hr3

private theorem deriv_secAnsatzR_eq {lam chi ξ : ℝ} (hcos : Real.cos (chi * ξ) ≠ 0) :
    deriv (secAnsatzR lam chi) ξ =
      lam * chi * Real.sin (chi * ξ) * (Real.cos (chi * ξ))⁻¹ ^ 2 := by
  have h1 : HasDerivAt (fun t ↦ chi * t) chi ξ := by
    simpa using (hasDerivAt_id ξ).const_mul chi
  have h3 : HasDerivAt (secAnsatzR lam chi) _ ξ :=
    (((Real.hasDerivAt_cos (chi * ξ)).comp ξ h1).inv hcos).const_mul lam
  rw [h3.deriv]
  dsimp only [Function.comp_apply]
  ring

private theorem deriv_secAnsatzC_eq {lam chi ξ : ℂ} (hcos : Complex.cos (chi * ξ) ≠ 0) :
    deriv (secAnsatzC lam chi) ξ =
      lam * chi * Complex.sin (chi * ξ) * (Complex.cos (chi * ξ))⁻¹ ^ 2 := by
  have h1 : HasDerivAt (fun t ↦ chi * t) chi ξ := by
    simpa using (hasDerivAt_id ξ).const_mul chi
  have h3 : HasDerivAt (secAnsatzC lam chi) _ ξ :=
    (((Complex.hasDerivAt_cos (chi * ξ)).comp ξ h1).inv hcos).const_mul lam
  rw [h3.deriv]
  dsimp only [Function.comp_apply]
  ring

/-- Exact ODE residual of the real secant ansatz `secAnsatzR lam chi` wherever
`Real.cos (chi * ξ) ≠ 0` (covering both signs of `cos`). -/
theorem phi4ODEResidual_secAnsatzR {w m c lam chi ξ : ℝ} (hcos : Real.cos (chi * ξ) ≠ 0) :
    phi4ODEResidual w m c (secAnsatzR lam chi) ξ =
      (2 * (w ^ 2 - 1) * lam * chi ^ 2 + c * lam ^ 3) * (Real.cos (chi * ξ))⁻¹ ^ 3 +
        (m ^ 2 + chi ^ 2 - w ^ 2 * chi ^ 2) * lam * (Real.cos (chi * ξ))⁻¹ := by
  let g : ℝ → ℝ := fun x ↦ lam * chi * Real.sin (chi * x) * (Real.cos (chi * x))⁻¹ ^ 2
  have hev_ne : ∀ᶠ x in 𝓝 ξ, Real.cos (chi * x) ≠ 0 :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).continuousAt.eventually_ne
      hcos
  have hev_deriv : deriv (secAnsatzR lam chi) =ᶠ[𝓝 ξ] g := by
    filter_upwards [hev_ne] with x hx
    exact deriv_secAnsatzR_eq hx
  have h1 : HasDerivAt (fun t ↦ chi * t) chi ξ := by
    simpa using (hasDerivAt_id ξ).const_mul chi
  have ha := ((Real.hasDerivAt_sin (chi * ξ)).comp ξ h1).const_mul (lam * chi)
  have hb := (((Real.hasDerivAt_cos (chi * ξ)).comp ξ h1).inv hcos).pow 2
  have hg : HasDerivAt g _ ξ := ha.mul hb
  have hd2 : deriv (deriv (secAnsatzR lam chi)) ξ = deriv g ξ :=
    Filter.EventuallyEq.deriv_eq hev_deriv
  rw [phi4ODEResidual_def, hd2, hg.deriv, secAnsatzR_apply]
  have hI : Real.cos (chi * ξ) * (Real.cos (chi * ξ))⁻¹ = 1 := mul_inv_cancel₀ hcos
  have hI2 : Real.cos (chi * ξ) ^ 2 * (Real.cos (chi * ξ))⁻¹ ^ 2 = 1 := by
    rw [← mul_pow, hI, one_pow]
  simp only [Function.comp_apply, Pi.inv_apply, div_eq_mul_inv, ← inv_pow]
  have hsin : Real.sin (chi * ξ) ^ 2 = 1 - Real.cos (chi * ξ) ^ 2 := Real.sin_sq (chi * ξ)
  linear_combination
    2 * (w ^ 2 - 1) * lam * chi ^ 2 * (Real.cos (chi * ξ))⁻¹ ^ 3 * hsin +
      (w ^ 2 - 1) * lam * chi ^ 2 * (Real.cos (chi * ξ))⁻¹ * hI -
      2 * (w ^ 2 - 1) * lam * chi ^ 2 * (Real.cos (chi * ξ))⁻¹ * hI2

/-- Exact ODE residual of the complex secant ansatz `secAnsatzC lam chi` wherever
`Complex.cos (chi * ξ) ≠ 0`. -/
theorem phi4ODEResidualC_secAnsatzC {w m c lam chi ξ : ℂ}
    (hcos : Complex.cos (chi * ξ) ≠ 0) :
    phi4ODEResidualC w m c (secAnsatzC lam chi) ξ =
      (2 * (w ^ 2 - 1) * lam * chi ^ 2 + c * lam ^ 3) * (Complex.cos (chi * ξ))⁻¹ ^ 3 +
        (m ^ 2 + chi ^ 2 - w ^ 2 * chi ^ 2) * lam * (Complex.cos (chi * ξ))⁻¹ := by
  let g : ℂ → ℂ := fun x ↦ lam * chi * Complex.sin (chi * x) * (Complex.cos (chi * x))⁻¹ ^ 2
  have hev_ne : ∀ᶠ x in 𝓝 ξ, Complex.cos (chi * x) ≠ 0 :=
    (Complex.continuous_cos.comp (continuous_const.mul continuous_id)).continuousAt.eventually_ne
      hcos
  have hev_deriv : deriv (secAnsatzC lam chi) =ᶠ[𝓝 ξ] g := by
    filter_upwards [hev_ne] with x hx
    exact deriv_secAnsatzC_eq hx
  have h1 : HasDerivAt (fun t ↦ chi * t) chi ξ := by
    simpa using (hasDerivAt_id ξ).const_mul chi
  have ha := ((Complex.hasDerivAt_sin (chi * ξ)).comp ξ h1).const_mul (lam * chi)
  have hb := (((Complex.hasDerivAt_cos (chi * ξ)).comp ξ h1).inv hcos).pow 2
  have hg : HasDerivAt g _ ξ := ha.mul hb
  have hd2 : deriv (deriv (secAnsatzC lam chi)) ξ = deriv g ξ :=
    Filter.EventuallyEq.deriv_eq hev_deriv
  rw [phi4ODEResidualC_def, hd2, hg.deriv, secAnsatzC_apply]
  have hI : Complex.cos (chi * ξ) * (Complex.cos (chi * ξ))⁻¹ = 1 := mul_inv_cancel₀ hcos
  have hI2 : Complex.cos (chi * ξ) ^ 2 * (Complex.cos (chi * ξ))⁻¹ ^ 2 = 1 := by
    rw [← mul_pow, hI, one_pow]
  simp only [Function.comp_apply, Pi.inv_apply, div_eq_mul_inv, ← inv_pow]
  have hsin : Complex.sin (chi * ξ) ^ 2 = 1 - Complex.cos (chi * ξ) ^ 2 := Complex.sin_sq (chi * ξ)
  linear_combination
    2 * (w ^ 2 - 1) * lam * chi ^ 2 * (Complex.cos (chi * ξ))⁻¹ ^ 3 * hsin +
      (w ^ 2 - 1) * lam * chi ^ 2 * (Complex.cos (chi * ξ))⁻¹ * hI -
      2 * (w ^ 2 - 1) * lam * chi ^ 2 * (Complex.cos (chi * ξ))⁻¹ * hI2

/-- Exact ODE residual of the real hyperbolic secant ansatz
`fun x ↦ lam * (Real.cosh (chi * x))⁻¹` for all `ξ : ℝ`. -/
theorem phi4ODEResidual_sech_eq (w m c lam chi ξ : ℝ) :
    phi4ODEResidual w m c (fun x ↦ lam * (Real.cosh (chi * x))⁻¹) ξ =
      (-2 * (w ^ 2 - 1) * lam * chi ^ 2 + c * lam ^ 3) * (Real.cosh (chi * ξ))⁻¹ ^ 3 +
        (m ^ 2 + (w ^ 2 - 1) * chi ^ 2) * lam * (Real.cosh (chi * ξ))⁻¹ := by
  let U : ℝ → ℝ := fun x ↦ lam * (Real.cosh (chi * x))⁻¹
  let g : ℝ → ℝ := fun x ↦ -lam * chi * Real.sinh (chi * x) * (Real.cosh (chi * x))⁻¹ ^ 2
  have hderiv : deriv U = g := by
    ext x
    have h1 : HasDerivAt (fun t ↦ chi * t) chi x := by
      simpa using (hasDerivAt_id x).const_mul chi
    have h3 : HasDerivAt U _ x :=
      (((Real.hasDerivAt_cosh (chi * x)).comp x h1).inv
        (ne_of_gt (Real.cosh_pos (chi * x)))).const_mul lam
    rw [h3.deriv]
    dsimp [g, Function.comp_apply]
    ring
  have h1 : HasDerivAt (fun t ↦ chi * t) chi ξ := by
    simpa using (hasDerivAt_id ξ).const_mul chi
  have ha := ((Real.hasDerivAt_sinh (chi * ξ)).comp ξ h1).const_mul (-lam * chi)
  have hb := (((Real.hasDerivAt_cosh (chi * ξ)).comp ξ h1).inv
    (ne_of_gt (Real.cosh_pos (chi * ξ)))).pow 2
  have hg : HasDerivAt g _ ξ := ha.mul hb
  change phi4ODEResidual w m c U ξ = _
  rw [phi4ODEResidual_def, hderiv, hg.deriv]
  have hcosh_ne : Real.cosh (chi * ξ) ≠ 0 := ne_of_gt (Real.cosh_pos (chi * ξ))
  have hI : Real.cosh (chi * ξ) * (Real.cosh (chi * ξ))⁻¹ = 1 := mul_inv_cancel₀ hcosh_ne
  have hI2 : Real.cosh (chi * ξ) ^ 2 * (Real.cosh (chi * ξ))⁻¹ ^ 2 = 1 := by
    rw [← mul_pow, hI, one_pow]
  have hsinh : Real.sinh (chi * ξ) ^ 2 = Real.cosh (chi * ξ) ^ 2 - 1 := by
    linarith [Real.cosh_sq_sub_sinh_sq (chi * ξ)]
  dsimp [U]
  simp only [pow_one, div_eq_mul_inv, ← inv_pow]
  linear_combination
    2 * (w ^ 2 - 1) * lam * chi ^ 2 * (Real.cosh (chi * ξ))⁻¹ ^ 3 * hsinh -
      (w ^ 2 - 1) * lam * chi ^ 2 * (Real.cosh (chi * ξ))⁻¹ * hI +
      2 * (w ^ 2 - 1) * lam * chi ^ 2 * (Real.cosh (chi * ξ))⁻¹ * hI2

/-! ### Shared Traveling-Wave Secant Reduction Helpers -/

private theorem phi4Residual1DR_sec_eq {w m c lam chi : ℝ} {p : ℝ × ℝ}
    (hcos : Real.cos (chi * (p.1 - w * p.2)) ≠ 0) :
    phi4Residual1DR m c (fun q ↦ secAnsatzR lam chi (q.1 - w * q.2)) p =
      phi4ODEResidual w m c (secAnsatzR lam chi) (p.1 - w * p.2) := by
  have hev_ne : ∀ᶠ ξ in 𝓝 (p.1 - w * p.2), Real.cos (chi * ξ) ≠ 0 :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).continuousAt.eventually_ne
      hcos
  have hU : ∀ᶠ ξ in 𝓝 (p.1 - w * p.2), DifferentiableAt ℝ (secAnsatzR lam chi) ξ := by
    filter_upwards [hev_ne] with ξ hξ
    have h1 : DifferentiableAt ℝ (fun t ↦ Real.cos (chi * t)) ξ :=
      Real.differentiable_cos.differentiableAt.comp ξ
        ((differentiableAt_const chi).mul differentiableAt_id)
    exact (differentiableAt_const lam).mul (h1.inv hξ)
  have hev_deriv : deriv (secAnsatzR lam chi) =ᶠ[𝓝 (p.1 - w * p.2)]
      fun x ↦ lam * chi * Real.sin (chi * x) * (Real.cos (chi * x))⁻¹ ^ 2 := by
    filter_upwards [hev_ne] with x hx
    exact deriv_secAnsatzR_eq hx
  have hU' : DifferentiableAt ℝ (deriv (secAnsatzR lam chi)) (p.1 - w * p.2) := by
    rw [hev_deriv.differentiableAt_iff]
    have hsin : DifferentiableAt ℝ (fun t ↦ Real.sin (chi * t)) (p.1 - w * p.2) :=
      Real.differentiable_sin.differentiableAt.comp _
        ((differentiableAt_const chi).mul differentiableAt_id)
    have hcos_d : DifferentiableAt ℝ (fun t ↦ Real.cos (chi * t)) (p.1 - w * p.2) :=
      Real.differentiable_cos.differentiableAt.comp _
        ((differentiableAt_const chi).mul differentiableAt_id)
    exact ((differentiableAt_const (lam * chi)).mul hsin).mul ((hcos_d.inv hcos).pow 2)
  exact phi4Residual1DR_travelingWave hU hU'

private theorem phi4Residual1DC_sec_eq {w : ℝ} {m c lam chi : ℂ} {p : ℝ × ℝ}
    (hcos : Complex.cos (chi * ((p.1 - w * p.2 : ℝ) : ℂ)) ≠ 0) :
    phi4Residual1DC m c (fun q ↦ secAnsatzC lam chi ((q.1 - w * q.2 : ℝ) : ℂ)) p =
      phi4ODEResidualC (w : ℂ) m c (secAnsatzC lam chi) ((p.1 - w * p.2 : ℝ) : ℂ) := by
  have hev_ne : ∀ᶠ z in 𝓝 ((p.1 - w * p.2 : ℝ) : ℂ), Complex.cos (chi * z) ≠ 0 :=
    (Complex.continuous_cos.comp (continuous_const.mul continuous_id)).continuousAt.eventually_ne
      hcos
  have hU : ∀ᶠ z in 𝓝 ((p.1 - w * p.2 : ℝ) : ℂ),
      DifferentiableAt ℂ (secAnsatzC lam chi) z := by
    filter_upwards [hev_ne] with z hz
    have h1 : DifferentiableAt ℂ (fun t ↦ Complex.cos (chi * t)) z :=
      Complex.differentiable_cos.differentiableAt.comp z
        ((differentiableAt_const chi).mul differentiableAt_id)
    exact (differentiableAt_const lam).mul (h1.inv hz)
  have hev_deriv : deriv (secAnsatzC lam chi) =ᶠ[𝓝 ((p.1 - w * p.2 : ℝ) : ℂ)]
      fun x ↦ lam * chi * Complex.sin (chi * x) * (Complex.cos (chi * x))⁻¹ ^ 2 := by
    filter_upwards [hev_ne] with x hx
    exact deriv_secAnsatzC_eq hx
  have hU' : DifferentiableAt ℂ (deriv (secAnsatzC lam chi)) ((p.1 - w * p.2 : ℝ) : ℂ) := by
    rw [hev_deriv.differentiableAt_iff]
    have hsin : DifferentiableAt ℂ (fun t ↦ Complex.sin (chi * t))
        ((p.1 - w * p.2 : ℝ) : ℂ) :=
      Complex.differentiable_sin.differentiableAt.comp _
        ((differentiableAt_const chi).mul differentiableAt_id)
    have hcos_d : DifferentiableAt ℂ (fun t ↦ Complex.cos (chi * t))
        ((p.1 - w * p.2 : ℝ) : ℂ) :=
      Complex.differentiable_cos.differentiableAt.comp _
        ((differentiableAt_const chi).mul differentiableAt_id)
    exact ((differentiableAt_const (lam * chi)).mul hsin).mul ((hcos_d.inv hcos).pow 2)
  exact phi4Residual1DC_travelingWave hU hU'

/-! ### Algebraic Balancing and Counterexamples to the Printed Formulas -/

/-- Exponent-balancing equivalence forcing `beta = -1`. -/
theorem eq13_1_balance (beta : ℝ) : beta - 2 = 3 * beta ↔ beta = -1 := by
  constructor <;> intro h <;> linarith

/-- Dispersion-balancing equivalence at `beta = -1` when `lam ≠ 0`. -/
theorem eq13_3_balance {m chi w lam : ℝ} (hlam : lam ≠ 0) :
    m ^ 2 * lam + chi ^ 2 * lam - w ^ 2 * chi ^ 2 * lam = 0 ↔ (w ^ 2 - 1) * chi ^ 2 = m ^ 2 := by
  have hfac : m ^ 2 * lam + chi ^ 2 * lam - w ^ 2 * chi ^ 2 * lam =
      lam * (m ^ 2 - (w ^ 2 - 1) * chi ^ 2) := by ring
  rw [hfac, mul_eq_zero, or_iff_right_of_imp (fun h ↦ False.elim (hlam h))]
  constructor <;> intro h <;> linarith

/-- True nonlinear coefficient-balancing identity at `beta = -1`. -/
theorem true_balance_eq13_2 (w lam chi c : ℝ) :
    ((-1 : ℝ) * lam * chi ^ 2 - w ^ 2 * (-1 : ℝ) * lam * chi ^ 2 -
      (-1 : ℝ) ^ 2 * lam * chi ^ 2 + w ^ 2 * (-1 : ℝ) ^ 2 * lam * chi ^ 2) + c * lam ^ 3 = 0 ↔
      2 * (w ^ 2 - 1) * lam * chi ^ 2 = -c * lam ^ 3 := by
  have h : (-1 : ℝ) * lam * chi ^ 2 - w ^ 2 * (-1 : ℝ) * lam * chi ^ 2 -
      (-1 : ℝ) ^ 2 * lam * chi ^ 2 + w ^ 2 * (-1 : ℝ) ^ 2 * lam * chi ^ 2 =
      2 * (w ^ 2 - 1) * lam * chi ^ 2 := by ring
  rw [h]
  constructor <;> intro h' <;> linarith

/-- Conflict between the printed sign-erroneous balancing relation and the $\Phi^{4}$ ODE:
satisfying the printed balancing relation with `lam ≠ 0`, `c ≠ 0` produces a nonzero residual
`2 * c * lam ^ 3 * (Real.cos (chi * ξ))⁻¹ ^ 3`. -/
theorem printed_eq13_2_residual {w m c lam chi ξ : ℝ}
    (h13_2 : (-1 : ℝ) * lam * chi ^ 2 - w ^ 2 * (-1 : ℝ) * lam * chi ^ 2 -
      (-1 : ℝ) ^ 2 * lam * chi ^ 2 + w ^ 2 * (-1 : ℝ) ^ 2 * lam * chi ^ 2 = c * lam ^ 3)
    (h13_3 : m ^ 2 * lam + chi ^ 2 * lam - w ^ 2 * chi ^ 2 * lam = 0)
    (hcos : Real.cos (chi * ξ) ≠ 0) :
    phi4ODEResidual w m c (secAnsatzR lam chi) ξ =
      2 * c * lam ^ 3 * (Real.cos (chi * ξ))⁻¹ ^ 3 := by
  rw [phi4ODEResidual_secAnsatzR hcos]
  have h1 : 2 * (w ^ 2 - 1) * lam * chi ^ 2 = c * lam ^ 3 := by linarith
  have h2 : (m ^ 2 + chi ^ 2 - w ^ 2 * chi ^ 2) * lam = 0 := by linarith
  rw [h1, h2]
  ring

/-- Counterexample showing that the printed balancing relation cannot yield a nontrivial
solution when `c ≠ 0` and `lam ≠ 0`. -/
theorem printed_eq13_2_ne_zero {w m c lam chi ξ : ℝ} (hc : c ≠ 0) (hlam : lam ≠ 0)
    (h13_2 : (-1 : ℝ) * lam * chi ^ 2 - w ^ 2 * (-1 : ℝ) * lam * chi ^ 2 -
      (-1 : ℝ) ^ 2 * lam * chi ^ 2 + w ^ 2 * (-1 : ℝ) ^ 2 * lam * chi ^ 2 = c * lam ^ 3)
    (h13_3 : m ^ 2 * lam + chi ^ 2 * lam - w ^ 2 * chi ^ 2 * lam = 0)
    (hcos : Real.cos (chi * ξ) ≠ 0) :
    phi4ODEResidual w m c (secAnsatzR lam chi) ξ ≠ 0 := by
  rw [printed_eq13_2_residual h13_2 h13_3 hcos]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hc) (pow_ne_zero 3 hlam))
    (pow_ne_zero 3 (inv_ne_zero hcos))

/-- Printed real secant formula with the erroneous positive sign inside `Real.sqrt (2 / c)`. -/
noncomputable def printedSecSolR (s m c w : ℝ) (p : ℝ × ℝ) : ℝ :=
  s * Real.sqrt (2 / c) * m * (Real.cos ((m / Real.sqrt (w ^ 2 - 1)) * (p.1 - w * p.2)))⁻¹

theorem printedSecSolR_def (s m c w : ℝ) :
    printedSecSolR s m c w = fun p ↦
      s * Real.sqrt (2 / c) * m *
        (Real.cos ((m / Real.sqrt (w ^ 2 - 1)) * (p.1 - w * p.2)))⁻¹ := by rfl

@[simp]
theorem printedSecSolR_apply (s m c w : ℝ) (p : ℝ × ℝ) :
    printedSecSolR s m c w p =
      s * Real.sqrt (2 / c) * m *
        (Real.cos ((m / Real.sqrt (w ^ 2 - 1)) * (p.1 - w * p.2)))⁻¹ := by rfl

private theorem sq_complex_sqrt_ofReal (x : ℝ) : Complex.sqrt (x : ℂ) ^ 2 = (x : ℂ) := by
  rcases le_total 0 x with hx | hx
  · rw [Complex.sqrt_of_nonneg (by exact_mod_cast hx), Complex.ofReal_re, ← Complex.ofReal_pow,
      Real.sq_sqrt hx]
  · have hx' : 0 ≤ -x := neg_nonneg.mpr hx
    have hneg : (x : ℂ) = -((-x : ℝ) : ℂ) := by push_cast; ring
    rw [hneg, Complex.sqrt_neg_of_nonneg (by exact_mod_cast hx'),
      Complex.sqrt_of_nonneg (by exact_mod_cast hx'), Complex.ofReal_re]
    calc (Complex.I * (Real.sqrt (-x) : ℂ)) ^ 2
        = Complex.I ^ 2 * ((Real.sqrt (-x) ^ 2 : ℝ) : ℂ) := by push_cast; ring
      _ = (-1) * ((-x : ℝ) : ℂ) := by rw [Complex.I_sq, Real.sq_sqrt hx']
      _ = -((-x : ℝ) : ℂ) := by ring

private theorem complex_sqrt_ofReal_ne_zero {x : ℝ} (hx : x ≠ 0) :
    Complex.sqrt (x : ℂ) ≠ 0 := by
  intro h
  have h2 := sq_complex_sqrt_ofReal x
  rw [h, zero_pow two_ne_zero] at h2
  exact hx (Complex.ofReal_injective h2.symm)

/-- Printed complexified secant formula using principal complex square roots. -/
noncomputable def printedSecSolC (s m c w : ℝ) (p : ℝ × ℝ) : ℂ :=
  (s : ℂ) * Complex.sqrt (2 / (c : ℂ)) * (m : ℂ) *
    (Complex.cos (((m : ℂ) / Complex.sqrt ((w : ℂ) ^ 2 - 1)) *
      ((p.1 - w * p.2 : ℝ) : ℂ)))⁻¹

theorem printedSecSolC_def (s m c w : ℝ) :
    printedSecSolC s m c w = fun p ↦
      (s : ℂ) * Complex.sqrt (2 / (c : ℂ)) * (m : ℂ) *
        (Complex.cos (((m : ℂ) / Complex.sqrt ((w : ℂ) ^ 2 - 1)) *
          ((p.1 - w * p.2 : ℝ) : ℂ)))⁻¹ := by rfl

@[simp]
theorem printedSecSolC_apply (s m c w : ℝ) (p : ℝ × ℝ) :
    printedSecSolC s m c w p =
      (s : ℂ) * Complex.sqrt (2 / (c : ℂ)) * (m : ℂ) *
        (Complex.cos (((m : ℂ) / Complex.sqrt ((w : ℂ) ^ 2 - 1)) *
          ((p.1 - w * p.2 : ℝ) : ℂ)))⁻¹ := by rfl

/-- Exact residual formula showing that `printedSecSolR` fails the $(1+1)$-dimensional real
$\Phi^{4}$ PDE whenever `c > 0`, `m ≠ 0`, `w ^ 2 > 1`, `s ∈ {-1, 1}`, and `cos ≠ 0`. -/
theorem phi4Residual1DR_printedSecSolR {s m c w : ℝ} (hs : s ∈ ({-1, 1} : Set ℝ))
    (hc : 0 < c) (hw : 1 < w ^ 2) {p : ℝ × ℝ}
    (hcos : Real.cos ((m / Real.sqrt (w ^ 2 - 1)) * (p.1 - w * p.2)) ≠ 0) :
    phi4Residual1DR m c (printedSecSolR s m c w) p =
      4 * s * Real.sqrt (2 / c) * m ^ 3 *
        (Real.cos ((m / Real.sqrt (w ^ 2 - 1)) * (p.1 - w * p.2)))⁻¹ ^ 3 := by
  let lam : ℝ := s * Real.sqrt (2 / c) * m
  let chi : ℝ := m / Real.sqrt (w ^ 2 - 1)
  have hfun : (fun q ↦ secAnsatzR lam chi (q.1 - w * q.2)) = printedSecSolR s m c w := by
    ext q; simp [secAnsatzR_apply, printedSecSolR_apply, lam, chi]
  have hred := phi4Residual1DR_sec_eq (w := w) (m := m) (c := c) (lam := lam) (chi := chi) hcos
  rw [hfun] at hred
  rw [hred, phi4ODEResidual_secAnsatzR hcos]
  have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hsqrt_c : Real.sqrt (2 / c) ^ 2 = 2 / c := Real.sq_sqrt (div_nonneg zero_le_two hc.le)
  have hsqrt_w : Real.sqrt (w ^ 2 - 1) ^ 2 = w ^ 2 - 1 := Real.sq_sqrt (sub_nonneg.mpr hw.le)
  have hw1 : w ^ 2 - 1 ≠ 0 := ne_of_gt (sub_pos.mpr hw)
  have hchi2 : (w ^ 2 - 1) * chi ^ 2 = m ^ 2 := by
    dsimp [chi]; rw [div_pow, hsqrt_w]; field_simp [hw1]
  have hlam3 : c * lam ^ 3 = 2 * s * Real.sqrt (2 / c) * m ^ 3 := by
    have hc_ne : c ≠ 0 := ne_of_gt hc
    calc c * (s * Real.sqrt (2 / c) * m) ^ 3
        = c * (s ^ 2 * s) * (Real.sqrt (2 / c) ^ 2 * Real.sqrt (2 / c)) * m ^ 3 := by ring
      _ = c * (1 * s) * ((2 / c) * Real.sqrt (2 / c)) * m ^ 3 := by rw [hs2, hsqrt_c]
      _ = 2 * s * Real.sqrt (2 / c) * m ^ 3 := by field_simp [hc_ne]
  have hcoef1 : 2 * (w ^ 2 - 1) * lam * chi ^ 2 + c * lam ^ 3 =
      4 * s * Real.sqrt (2 / c) * m ^ 3 := by
    calc 2 * (w ^ 2 - 1) * lam * chi ^ 2 + c * lam ^ 3
        = 2 * ((w ^ 2 - 1) * chi ^ 2) * lam + c * lam ^ 3 := by ring
      _ = 2 * m ^ 2 * (s * Real.sqrt (2 / c) * m) + 2 * s * Real.sqrt (2 / c) * m ^ 3 := by
        rw [hchi2, hlam3]
      _ = 4 * s * Real.sqrt (2 / c) * m ^ 3 := by ring
  have hcoef2 : m ^ 2 + chi ^ 2 - w ^ 2 * chi ^ 2 = 0 := by linarith
  rw [hcoef1, hcoef2]
  ring

/-- Counterexample proving `printedSecSolR` is not a solution to the real $\Phi^{4}$ PDE
whenever `c > 0`, `m ≠ 0`, `w ^ 2 > 1`, `s ∈ {-1, 1}`, and `cos ≠ 0`. -/
theorem printedSecSolR_ne_zero {s m c w : ℝ} (hs : s ∈ ({-1, 1} : Set ℝ)) (hc : 0 < c)
    (hm : m ≠ 0) (hw : 1 < w ^ 2) {p : ℝ × ℝ}
    (hcos : Real.cos ((m / Real.sqrt (w ^ 2 - 1)) * (p.1 - w * p.2)) ≠ 0) :
    phi4Residual1DR m c (printedSecSolR s m c w) p ≠ 0 := by
  rw [phi4Residual1DR_printedSecSolR hs hc hw hcos]
  have hs_ne : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
  have hsq_ne : Real.sqrt (2 / c) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (div_pos two_pos hc))
  exact mul_ne_zero
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hs_ne) hsq_ne) (pow_ne_zero 3 hm))
    (pow_ne_zero 3 (inv_ne_zero hcos))

/-- Concrete counterexample for `printedSecSolR` at `c = 1, m = 2, w = 2, p = (0, 0)`. -/
theorem printedSecSolR_counterexample_concrete :
    phi4Residual1DR 2 1 (printedSecSolR 1 2 1 2) (0, 0) ≠ 0 := by
  apply printedSecSolR_ne_zero (by simp) zero_lt_one (by norm_num) (by norm_num)
  norm_num

/-- General complex counterexample proving `printedSecSolC` fails `phi4Residual1DC` whenever
`c ≠ 0`, `m ≠ 0`, `w ≠ ±1`, `s ∈ {-1, 1}`, and `Complex.cos ≠ 0`. -/
theorem printedSecSolC_ne_zero {s m c w : ℝ} (hs : s ∈ ({-1, 1} : Set ℝ)) (hc : c ≠ 0)
    (hm : m ≠ 0) (hw : w ≠ 1 ∧ w ≠ -1) {p : ℝ × ℝ}
    (hcos : Complex.cos (((m : ℂ) / Complex.sqrt ((w : ℂ) ^ 2 - 1)) *
      ((p.1 - w * p.2 : ℝ) : ℂ)) ≠ 0) :
    phi4Residual1DC (m : ℂ) (c : ℂ) (printedSecSolC s m c w) p ≠ 0 := by
  let lam : ℂ := (s : ℂ) * Complex.sqrt (2 / (c : ℂ)) * (m : ℂ)
  let chi : ℂ := (m : ℂ) / Complex.sqrt ((w : ℂ) ^ 2 - 1)
  have hfun : (fun q ↦ secAnsatzC lam chi ((q.1 - w * q.2 : ℝ) : ℂ)) =
      printedSecSolC s m c w := by
    ext q; simp [secAnsatzC_apply, printedSecSolC_apply, lam, chi]
  have hred := phi4Residual1DC_sec_eq (w := w) (m := (m : ℂ)) (c := (c : ℂ)) (lam := lam)
    (chi := chi) hcos
  rw [hfun] at hred
  rw [hred, phi4ODEResidualC_secAnsatzC hcos]
  have hw_real : w ^ 2 - 1 ≠ 0 := by
    intro h
    rcases sq_eq_one_iff.mp (sub_eq_zero.mp h) with rfl | rfl
    · exact hw.1 rfl
    · exact hw.2 rfl
  have hcast_c : (2 : ℂ) / (c : ℂ) = ((2 / c : ℝ) : ℂ) := by push_cast; rfl
  have hcast_w : (w : ℂ) ^ 2 - 1 = ((w ^ 2 - 1 : ℝ) : ℂ) := by push_cast; rfl
  have hsqrt_c : Complex.sqrt (2 / (c : ℂ)) ^ 2 = 2 / (c : ℂ) := by
    rw [hcast_c, sq_complex_sqrt_ofReal]
  have hsqrt_w : Complex.sqrt ((w : ℂ) ^ 2 - 1) ^ 2 = (w : ℂ) ^ 2 - 1 := by
    rw [hcast_w, sq_complex_sqrt_ofReal]
  have hwC : (w : ℂ) ^ 2 - 1 ≠ 0 := by exact_mod_cast hw_real
  have hchi2 : ((w : ℂ) ^ 2 - 1) * chi ^ 2 = (m : ℂ) ^ 2 := by
    dsimp [chi]; rw [div_pow, hsqrt_w]; field_simp [hwC]
  have hs2 : (s : ℂ) ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hcC : (c : ℂ) ≠ 0 := by exact_mod_cast hc
  have hmC : (m : ℂ) ≠ 0 := by exact_mod_cast hm
  have hsC : (s : ℂ) ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
  have hlam2 : (c : ℂ) * lam ^ 2 = 2 * (m : ℂ) ^ 2 := by
    calc (c : ℂ) * ((s : ℂ) * Complex.sqrt (2 / (c : ℂ)) * (m : ℂ)) ^ 2
        = (c : ℂ) * (s : ℂ) ^ 2 * Complex.sqrt (2 / (c : ℂ)) ^ 2 * (m : ℂ) ^ 2 := by ring
      _ = (c : ℂ) * 1 * (2 / (c : ℂ)) * (m : ℂ) ^ 2 := by rw [hs2, hsqrt_c]
      _ = 2 * (m : ℂ) ^ 2 := by field_simp [hcC]
  have hcoef1 : 2 * ((w : ℂ) ^ 2 - 1) * lam * chi ^ 2 + (c : ℂ) * lam ^ 3 =
      4 * (m : ℂ) ^ 2 * lam := by
    calc 2 * ((w : ℂ) ^ 2 - 1) * lam * chi ^ 2 + (c : ℂ) * lam ^ 3
        = 2 * (((w : ℂ) ^ 2 - 1) * chi ^ 2) * lam + ((c : ℂ) * lam ^ 2) * lam := by ring
      _ = 2 * (m : ℂ) ^ 2 * lam + 2 * (m : ℂ) ^ 2 * lam := by rw [hchi2, hlam2]
      _ = 4 * (m : ℂ) ^ 2 * lam := by ring
  have hcoef2 : (m : ℂ) ^ 2 + chi ^ 2 - (w : ℂ) ^ 2 * chi ^ 2 = 0 := by
    linear_combination -hchi2
  rw [hcoef1, hcoef2]
  have hsq2c_ne : Complex.sqrt (2 / (c : ℂ)) ≠ 0 := by
    rw [hcast_c]
    exact complex_sqrt_ofReal_ne_zero (div_ne_zero two_ne_zero hc)
  have hlam_ne : lam ≠ 0 := mul_ne_zero (mul_ne_zero hsC hsq2c_ne) hmC
  have hres : 4 * (m : ℂ) ^ 2 * lam * (Complex.cos (chi * ((p.1 - w * p.2 : ℝ) : ℂ)))⁻¹ ^ 3 +
      0 * lam * (Complex.cos (chi * ((p.1 - w * p.2 : ℝ) : ℂ)))⁻¹ =
      4 * (m : ℂ) ^ 2 * lam * (Complex.cos (chi * ((p.1 - w * p.2 : ℝ) : ℂ)))⁻¹ ^ 3 := by ring
  rw [hres]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hmC)) hlam_ne)
    (pow_ne_zero 3 (inv_ne_zero hcos))

/-- Complex counterexample at `c = 1, m = 2, w = 1/2, p = (0, 0)`. -/
theorem printedSecSolC_figure2_counterexample :
    phi4Residual1DC 2 1 (printedSecSolC 1 2 1 (1 / 2 : ℝ)) (0, 0) ≠ 0 := by
  have h := printedSecSolC_ne_zero (s := 1) (m := 2) (c := 1) (w := (1 / 2 : ℝ))
    (by simp) one_ne_zero (by norm_num) (by norm_num) (p := (0, 0)) (by norm_num)
  simpa using h

/-- Printed ODE form missing the traveling-wave variable `ξ`. -/
noncomputable def printedEq15_1 (s m c w _ξ : ℝ) : ℝ :=
  s * Real.sqrt (2 / c) * m * (Real.cos (m / Real.sqrt (w ^ 2 - 1)))⁻¹

theorem printedEq15_1_def (s m c w : ℝ) :
    printedEq15_1 s m c w =
      fun _ ↦ s * Real.sqrt (2 / c) * m * (Real.cos (m / Real.sqrt (w ^ 2 - 1)))⁻¹ := by rfl

@[simp]
theorem printedEq15_1_apply (s m c w ξ : ℝ) :
    printedEq15_1 s m c w ξ =
      s * Real.sqrt (2 / c) * m * (Real.cos (m / Real.sqrt (w ^ 2 - 1)))⁻¹ := by rfl

/-- The printed ODE expression is constant in `ξ`. -/
theorem printedEq15_1_const (s m c w ξ₁ ξ₂ : ℝ) :
    printedEq15_1 s m c w ξ₁ = printedEq15_1 s m c w ξ₂ := by rfl

/-- The constant printed ODE expression fails the $\Phi^{4}$ ODE for `c > 0`, `m ≠ 0`,
`s ∈ {-1, 1}`, whenever the secant factor is well-defined. -/
theorem printedEq15_1_not_sol {s m c w : ℝ} (hs : s ∈ ({-1, 1} : Set ℝ)) (hc : 0 < c)
    (hm : m ≠ 0) (hcos : Real.cos (m / Real.sqrt (w ^ 2 - 1)) ≠ 0) (ξ : ℝ) :
    phi4ODEResidual w m c (printedEq15_1 s m c w) ξ ≠ 0 := by
  rw [phi4ODEResidual_def, printedEq15_1_def]
  have hd : deriv (deriv (fun _ : ℝ ↦
      s * Real.sqrt (2 / c) * m * (Real.cos (m / Real.sqrt (w ^ 2 - 1)))⁻¹)) ξ = 0 := by simp
  rw [hd]
  set K : ℝ := s * Real.sqrt (2 / c) * m * (Real.cos (m / Real.sqrt (w ^ 2 - 1)))⁻¹
  have hs_ne : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
  have hsq_ne : Real.sqrt (2 / c) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (div_pos two_pos hc))
  have hK_ne : K ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero hs_ne hsq_ne) hm) (inv_ne_zero hcos)
  have hpos : 0 < m ^ 2 + c * K ^ 2 := by positivity
  have hfac : (w ^ 2 - 1) * 0 + m ^ 2 * K + c * K ^ 3 = (m ^ 2 + c * K ^ 2) * K := by ring
  rw [hfac]
  exact mul_ne_zero (ne_of_gt hpos) hK_ne

/-- Refutation of the claim that secant is positive for all real arguments (`(cos π)⁻¹ = -1`). -/
theorem not_forall_sec_pos : ¬ ∀ θ : ℝ, 0 < (Real.cos θ)⁻¹ := by
  intro h
  have hpi := h Real.pi
  rw [Real.cos_pi, inv_neg, inv_one] at hpi
  linarith

/-! ### Sharp Repaired Real `sec`, Global Real `sech`, and Complex `sec` Solitons -/

/-- Repaired real secant ODE profile for `c < 0`, `1 < w ^ 2`. -/
noncomputable def repairedSecProfileR (s₁ s₂ m c w ξ : ℝ) : ℝ :=
  s₁ * Real.sqrt (-2 / c) * m * (Real.cos (s₂ * (m / Real.sqrt (w ^ 2 - 1)) * ξ))⁻¹

theorem repairedSecProfileR_def (s₁ s₂ m c w : ℝ) :
    repairedSecProfileR s₁ s₂ m c w = fun ξ ↦
      s₁ * Real.sqrt (-2 / c) * m * (Real.cos (s₂ * (m / Real.sqrt (w ^ 2 - 1)) * ξ))⁻¹ := by
  rfl

@[simp]
theorem repairedSecProfileR_apply (s₁ s₂ m c w ξ : ℝ) :
    repairedSecProfileR s₁ s₂ m c w ξ =
      s₁ * Real.sqrt (-2 / c) * m * (Real.cos (s₂ * (m / Real.sqrt (w ^ 2 - 1)) * ξ))⁻¹ := by
  rfl

/-- Repaired real secant traveling-wave soliton for `c < 0`, `1 < w ^ 2`. -/
noncomputable def repairedSecSolR (s₁ s₂ m c w : ℝ) (p : ℝ × ℝ) : ℝ :=
  s₁ * Real.sqrt (-2 / c) * m *
    (Real.cos (s₂ * (m / Real.sqrt (w ^ 2 - 1)) * (p.1 - w * p.2)))⁻¹

theorem repairedSecSolR_def (s₁ s₂ m c w : ℝ) :
    repairedSecSolR s₁ s₂ m c w = fun p ↦
      s₁ * Real.sqrt (-2 / c) * m *
        (Real.cos (s₂ * (m / Real.sqrt (w ^ 2 - 1)) * (p.1 - w * p.2)))⁻¹ := by rfl

@[simp]
theorem repairedSecSolR_apply (s₁ s₂ m c w : ℝ) (p : ℝ × ℝ) :
    repairedSecSolR s₁ s₂ m c w p =
      s₁ * Real.sqrt (-2 / c) * m *
        (Real.cos (s₂ * (m / Real.sqrt (w ^ 2 - 1)) * (p.1 - w * p.2)))⁻¹ := by rfl

/-- Merging of the inner sign choice `s₂ ∈ {-1, 1}` via `Real.cos (-θ) = Real.cos θ`, reducing
the four sign pairs `(s₁, s₂)` to two solutions. -/
theorem repairedSecSolR_sign_merge {s₁ s₂ m c w : ℝ} (hs₂ : s₂ ∈ ({-1, 1} : Set ℝ)) :
    repairedSecSolR s₁ s₂ m c w = repairedSecSolR s₁ 1 m c w := by
  ext p
  rcases hs₂ with rfl | rfl
  · simp [neg_mul, Real.cos_neg]
  · rfl

/-- The repaired real secant profile solves the $\Phi^{4}$ ODE for `c < 0`, `1 < w ^ 2`,
`s₁, s₂ ∈ {-1, 1}`, wherever `Real.cos (...) ≠ 0`. -/
theorem phi4ODEResidual_repairedSecProfileR {s₁ s₂ m c w ξ : ℝ}
    (hs₁ : s₁ ∈ ({-1, 1} : Set ℝ)) (hs₂ : s₂ ∈ ({-1, 1} : Set ℝ)) (hc : c < 0) (hw : 1 < w ^ 2)
    (hcos : Real.cos (s₂ * (m / Real.sqrt (w ^ 2 - 1)) * ξ) ≠ 0) :
    phi4ODEResidual w m c (repairedSecProfileR s₁ s₂ m c w) ξ = 0 := by
  let lam : ℝ := s₁ * Real.sqrt (-2 / c) * m
  let chi : ℝ := s₂ * (m / Real.sqrt (w ^ 2 - 1))
  have hfun : repairedSecProfileR s₁ s₂ m c w = secAnsatzR lam chi := by
    ext x; simp [repairedSecProfileR_apply, secAnsatzR_apply, lam, chi]
  rw [hfun, phi4ODEResidual_secAnsatzR hcos]
  have hs₁2 : s₁ ^ 2 = 1 := by rcases hs₁ with rfl | rfl <;> norm_num
  have hs₂2 : s₂ ^ 2 = 1 := by rcases hs₂ with rfl | rfl <;> norm_num
  have hsqrt_c : Real.sqrt (-2 / c) ^ 2 = -2 / c :=
    Real.sq_sqrt (div_pos_of_neg_of_neg (by norm_num) hc).le
  have hsqrt_w : Real.sqrt (w ^ 2 - 1) ^ 2 = w ^ 2 - 1 := Real.sq_sqrt (sub_nonneg.mpr hw.le)
  have hchi2 : (w ^ 2 - 1) * chi ^ 2 = m ^ 2 := by
    dsimp [chi]; rw [mul_pow, div_pow, hs₂2, hsqrt_w]
    field_simp [ne_of_gt (sub_pos.mpr hw)]
  have hlam2 : c * lam ^ 2 = -2 * m ^ 2 := by
    have hc_ne : c ≠ 0 := ne_of_lt hc
    calc c * (s₁ * Real.sqrt (-2 / c) * m) ^ 2
        = c * s₁ ^ 2 * Real.sqrt (-2 / c) ^ 2 * m ^ 2 := by ring
      _ = c * 1 * (-2 / c) * m ^ 2 := by rw [hs₁2, hsqrt_c]
      _ = -2 * m ^ 2 := by field_simp [hc_ne]
  have h1 : 2 * (w ^ 2 - 1) * lam * chi ^ 2 + c * lam ^ 3 = 0 := by
    calc 2 * (w ^ 2 - 1) * lam * chi ^ 2 + c * lam ^ 3
        = 2 * ((w ^ 2 - 1) * chi ^ 2) * lam + (c * lam ^ 2) * lam := by ring
      _ = 2 * m ^ 2 * lam + (-2 * m ^ 2) * lam := by rw [hchi2, hlam2]
      _ = 0 := by ring
  have h2 : m ^ 2 + chi ^ 2 - w ^ 2 * chi ^ 2 = 0 := by linarith
  rw [h1, h2]
  ring

/-- The repaired real secant wave solves the $(1+1)$-dimensional real $\Phi^{4}$ PDE for
`c < 0`, `1 < w ^ 2`, `s₁, s₂ ∈ {-1, 1}`, wherever `Real.cos (...) ≠ 0`. -/
theorem phi4Residual1DR_repairedSecSolR {s₁ s₂ m c w : ℝ}
    (hs₁ : s₁ ∈ ({-1, 1} : Set ℝ)) (hs₂ : s₂ ∈ ({-1, 1} : Set ℝ)) (hc : c < 0) (hw : 1 < w ^ 2)
    {p : ℝ × ℝ}
    (hcos : Real.cos (s₂ * (m / Real.sqrt (w ^ 2 - 1)) * (p.1 - w * p.2)) ≠ 0) :
    phi4Residual1DR m c (repairedSecSolR s₁ s₂ m c w) p = 0 := by
  let lam : ℝ := s₁ * Real.sqrt (-2 / c) * m
  let chi : ℝ := s₂ * (m / Real.sqrt (w ^ 2 - 1))
  have hfun : (fun q ↦ secAnsatzR lam chi (q.1 - w * q.2)) = repairedSecSolR s₁ s₂ m c w := by
    ext q; simp [secAnsatzR_apply, repairedSecSolR_apply, lam, chi]
  have hprof : secAnsatzR lam chi = repairedSecProfileR s₁ s₂ m c w := by
    ext ξ; simp [secAnsatzR_apply, repairedSecProfileR_apply, lam, chi]
  have hred := phi4Residual1DR_sec_eq (w := w) (m := m) (c := c) (lam := lam) (chi := chi) hcos
  rw [hfun] at hred
  rw [hred, hprof]
  exact phi4ODEResidual_repairedSecProfileR hs₁ hs₂ hc hw hcos

/-- Repaired real hyperbolic secant (`sech`) ODE profile for `c < 0`, `w ^ 2 < 1`. -/
noncomputable def repairedSechProfileR (s m c w ξ : ℝ) : ℝ :=
  s * Real.sqrt (-2 / c) * m * (Real.cosh ((m / Real.sqrt (1 - w ^ 2)) * ξ))⁻¹

theorem repairedSechProfileR_def (s m c w : ℝ) :
    repairedSechProfileR s m c w = fun ξ ↦
      s * Real.sqrt (-2 / c) * m * (Real.cosh ((m / Real.sqrt (1 - w ^ 2)) * ξ))⁻¹ := by rfl

@[simp]
theorem repairedSechProfileR_apply (s m c w ξ : ℝ) :
    repairedSechProfileR s m c w ξ =
      s * Real.sqrt (-2 / c) * m * (Real.cosh ((m / Real.sqrt (1 - w ^ 2)) * ξ))⁻¹ := by rfl

/-- Repaired smooth global real `sech` traveling-wave soliton for `c < 0`, `w ^ 2 < 1`. -/
noncomputable def repairedSechSolR (s m c w : ℝ) (p : ℝ × ℝ) : ℝ :=
  s * Real.sqrt (-2 / c) * m *
    (Real.cosh ((m / Real.sqrt (1 - w ^ 2)) * (p.1 - w * p.2)))⁻¹

theorem repairedSechSolR_def (s m c w : ℝ) :
    repairedSechSolR s m c w = fun p ↦
      s * Real.sqrt (-2 / c) * m *
        (Real.cosh ((m / Real.sqrt (1 - w ^ 2)) * (p.1 - w * p.2)))⁻¹ := by rfl

@[simp]
theorem repairedSechSolR_apply (s m c w : ℝ) (p : ℝ × ℝ) :
    repairedSechSolR s m c w p =
      s * Real.sqrt (-2 / c) * m *
        (Real.cosh ((m / Real.sqrt (1 - w ^ 2)) * (p.1 - w * p.2)))⁻¹ := by rfl

/-- Global `C²` regularity of the repaired real `sech` soliton on `ℝ × ℝ`. -/
theorem contDiff_repairedSechSolR (s m c w : ℝ) :
    ContDiff ℝ 2 (repairedSechSolR s m c w) := by
  have hlin : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ (m / Real.sqrt (1 - w ^ 2)) * (p.1 - w * p.2)) :=
    contDiff_const.mul (contDiff_fst.sub (contDiff_const.mul contDiff_snd))
  have hcosh : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦
      Real.cosh ((m / Real.sqrt (1 - w ^ 2)) * (p.1 - w * p.2))) :=
    Real.contDiff_cosh.comp hlin
  simpa [repairedSechSolR_def] using
    contDiff_const.mul (hcosh.inv (fun p ↦ ne_of_gt (Real.cosh_pos _)))

/-- The repaired real `sech` profile solves the $\Phi^{4}$ ODE globally on `ℝ` for `c < 0`,
`w ^ 2 < 1`, `s ∈ {-1, 1}`. -/
theorem phi4ODEResidual_repairedSechProfileR {s m c w : ℝ} (hs : s ∈ ({-1, 1} : Set ℝ))
    (hc : c < 0) (hw : w ^ 2 < 1) (ξ : ℝ) :
    phi4ODEResidual w m c (repairedSechProfileR s m c w) ξ = 0 := by
  rw [repairedSechProfileR_def, phi4ODEResidual_sech_eq]
  set lam : ℝ := s * Real.sqrt (-2 / c) * m
  set chi : ℝ := m / Real.sqrt (1 - w ^ 2)
  have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hsqrt_c : Real.sqrt (-2 / c) ^ 2 = -2 / c :=
    Real.sq_sqrt (div_pos_of_neg_of_neg (by norm_num) hc).le
  have hsqrt_w : Real.sqrt (1 - w ^ 2) ^ 2 = 1 - w ^ 2 := Real.sq_sqrt (sub_nonneg.mpr hw.le)
  have hchi2 : (w ^ 2 - 1) * chi ^ 2 = -m ^ 2 := by
    dsimp [chi]; rw [div_pow, hsqrt_w]; field_simp [ne_of_gt (sub_pos.mpr hw)]; ring
  have hlam2 : c * lam ^ 2 = -2 * m ^ 2 := by
    have hc_ne : c ≠ 0 := ne_of_lt hc
    calc c * (s * Real.sqrt (-2 / c) * m) ^ 2
        = c * s ^ 2 * Real.sqrt (-2 / c) ^ 2 * m ^ 2 := by ring
      _ = c * 1 * (-2 / c) * m ^ 2 := by rw [hs2, hsqrt_c]
      _ = -2 * m ^ 2 := by field_simp [hc_ne]
  have h1 : -2 * (w ^ 2 - 1) * lam * chi ^ 2 + c * lam ^ 3 = 0 := by
    calc -2 * (w ^ 2 - 1) * lam * chi ^ 2 + c * lam ^ 3
        = -2 * ((w ^ 2 - 1) * chi ^ 2) * lam + (c * lam ^ 2) * lam := by ring
      _ = -2 * (-m ^ 2) * lam + (-2 * m ^ 2) * lam := by rw [hchi2, hlam2]
      _ = 0 := by ring
  have h2 : m ^ 2 + (w ^ 2 - 1) * chi ^ 2 = 0 := by linarith
  rw [h1, h2]
  ring

/-- The repaired real `sech` soliton solves the $(1+1)$-dimensional real $\Phi^{4}$ PDE
everywhere on `ℝ × ℝ` for `c < 0`, `w ^ 2 < 1`, `s ∈ {-1, 1}`. -/
theorem phi4Residual1DR_repairedSechSolR {s m c w : ℝ} (hs : s ∈ ({-1, 1} : Set ℝ))
    (hc : c < 0) (hw : w ^ 2 < 1) (p : ℝ × ℝ) :
    phi4Residual1DR m c (repairedSechSolR s m c w) p = 0 := by
  let lam : ℝ := s * Real.sqrt (-2 / c) * m
  let chi : ℝ := m / Real.sqrt (1 - w ^ 2)
  let U : ℝ → ℝ := fun x ↦ lam * (Real.cosh (chi * x))⁻¹
  have hU : ∀ ξ : ℝ, DifferentiableAt ℝ U ξ := fun ξ ↦
    (differentiableAt_const lam).mul
      ((Real.differentiable_cosh.differentiableAt.comp ξ
        ((differentiableAt_const chi).mul differentiableAt_id)).inv
          (ne_of_gt (Real.cosh_pos _)))
  have hderiv : deriv U =
      fun x ↦ -lam * chi * Real.sinh (chi * x) * (Real.cosh (chi * x))⁻¹ ^ 2 := by
    ext x
    have h1 : HasDerivAt (fun t ↦ chi * t) chi x := by
      simpa using (hasDerivAt_id x).const_mul chi
    have h3 : HasDerivAt U _ x :=
      (((Real.hasDerivAt_cosh (chi * x)).comp x h1).inv
        (ne_of_gt (Real.cosh_pos _))).const_mul lam
    rw [h3.deriv]
    dsimp only [Function.comp_apply]
    ring
  have hU' : DifferentiableAt ℝ (deriv U) (p.1 - w * p.2) := by
    rw [hderiv]
    have hsinh : DifferentiableAt ℝ (fun t ↦ Real.sinh (chi * t)) (p.1 - w * p.2) :=
      Real.differentiable_sinh.differentiableAt.comp _
        ((differentiableAt_const chi).mul differentiableAt_id)
    have hcosh : DifferentiableAt ℝ (fun t ↦ Real.cosh (chi * t)) (p.1 - w * p.2) :=
      Real.differentiable_cosh.differentiableAt.comp _
        ((differentiableAt_const chi).mul differentiableAt_id)
    exact ((differentiableAt_const (-lam * chi)).mul hsinh).mul
      ((hcosh.inv (ne_of_gt (Real.cosh_pos _))).pow 2)
  have hred := phi4Residual1DR_travelingWave (w := w) (m := m) (c := c) (U := U) (p := p)
    (Filter.Eventually.of_forall hU) hU'
  have hfun : (fun q ↦ U (q.1 - w * q.2)) = repairedSechSolR s m c w := by
    ext q; simp [U, repairedSechSolR_apply, lam, chi]
  have hprof : U = repairedSechProfileR s m c w := by
    ext ξ; simp [U, repairedSechProfileR_apply, lam, chi]
  rw [hfun] at hred
  rw [hred, hprof]
  exact phi4ODEResidual_repairedSechProfileR hs hc hw (p.1 - w * p.2)

/-- The repaired real `sech` soliton gives a global solution to `IsPhi4Sol 1` on
`MinkowskiSpace 1`. -/
theorem isPhi4Sol_repairedSechSolR {s m c w : ℝ} (hs : s ∈ ({-1, 1} : Set ℝ))
    (hc : c < 0) (hw : w ^ 2 < 1) (q : MinkowskiSpace 1) :
    IsPhi4Sol 1 m c (fun q' ↦ repairedSechSolR s m c w (minkowski1Equiv.symm q')) q := by
  rw [isPhi4Sol_iff]
  have hcomp := phi4Residual_one_comp_minkowski1Equiv (m := m) (c := c)
    (φ := repairedSechSolR s m c w) (p := minkowski1Equiv.symm q)
    (contDiff_repairedSechSolR s m c w).contDiffAt
  rw [minkowski1Equiv.apply_symm_apply] at hcomp
  rw [hcomp]
  exact phi4Residual1DR_repairedSechSolR hs hc hw (minkowski1Equiv.symm q)

/-- Analytic continuation relating the subluminal complex secant factor to the real `sech`
profile via `cos (i θ) = cosh θ` and `√(w^2 - 1) = i √(1 - w^2)`. -/
theorem complex_sec_eq_sech_of_sq_lt_one {w : ℝ} (hw : w ^ 2 < 1) (m ξ : ℝ) :
    Complex.sqrt ((w : ℂ) ^ 2 - 1) = Complex.I * (Real.sqrt (1 - w ^ 2) : ℂ) ∧
      (Complex.cos (((m : ℂ) / Complex.sqrt ((w : ℂ) ^ 2 - 1)) * (ξ : ℂ)))⁻¹ =
        ((Real.cosh ((m / Real.sqrt (1 - w ^ 2)) * ξ) : ℝ) : ℂ)⁻¹ := by
  have hpos : 0 ≤ 1 - w ^ 2 := sub_nonneg.mpr hw.le
  have hneg : (w : ℂ) ^ 2 - 1 = -((1 - w ^ 2 : ℝ) : ℂ) := by push_cast; ring
  have hsqrt : Complex.sqrt ((w : ℂ) ^ 2 - 1) = Complex.I * (Real.sqrt (1 - w ^ 2) : ℂ) := by
    rw [hneg, Complex.sqrt_neg_of_nonneg (by exact_mod_cast hpos),
      Complex.sqrt_of_nonneg (by exact_mod_cast hpos), Complex.ofReal_re]
  refine ⟨hsqrt, ?_⟩
  rw [hsqrt]
  have harg : ((m : ℂ) / (Complex.I * (Real.sqrt (1 - w ^ 2) : ℂ))) * (ξ : ℂ) =
      (-((m / Real.sqrt (1 - w ^ 2) * ξ : ℝ) : ℂ)) * Complex.I := by
    push_cast
    field_simp [Complex.I_ne_zero]
    rw [Complex.I_sq]
    ring
  rw [harg, Complex.cos_mul_I, Complex.cosh_neg, Complex.ofReal_cosh]

/-- Repaired complex secant ODE profile for `c > 0`, `w ≠ ±1`, with
`chi ^ 2 = m ^ 2 / (w ^ 2 - 1)`. -/
noncomputable def repairedSecProfileC (s₁ m c : ℝ) (chi ξ : ℂ) : ℂ :=
  (s₁ : ℂ) * Complex.I * (Real.sqrt (2 / c) : ℂ) * (m : ℂ) * (Complex.cos (chi * ξ))⁻¹

theorem repairedSecProfileC_def (s₁ m c : ℝ) (chi : ℂ) :
    repairedSecProfileC s₁ m c chi = fun ξ ↦
      (s₁ : ℂ) * Complex.I * (Real.sqrt (2 / c) : ℂ) * (m : ℂ) *
        (Complex.cos (chi * ξ))⁻¹ := by rfl

@[simp]
theorem repairedSecProfileC_apply (s₁ m c : ℝ) (chi ξ : ℂ) :
    repairedSecProfileC s₁ m c chi ξ =
      (s₁ : ℂ) * Complex.I * (Real.sqrt (2 / c) : ℂ) * (m : ℂ) *
        (Complex.cos (chi * ξ))⁻¹ := by rfl

/-- Repaired complex secant traveling-wave soliton for `c > 0`, `w ≠ ±1`. -/
noncomputable def repairedSecSolC (s₁ m c w : ℝ) (chi : ℂ) (p : ℝ × ℝ) : ℂ :=
  (s₁ : ℂ) * Complex.I * (Real.sqrt (2 / c) : ℂ) * (m : ℂ) *
    (Complex.cos (chi * ((p.1 - w * p.2 : ℝ) : ℂ)))⁻¹

theorem repairedSecSolC_def (s₁ m c w : ℝ) (chi : ℂ) :
    repairedSecSolC s₁ m c w chi = fun p ↦
      (s₁ : ℂ) * Complex.I * (Real.sqrt (2 / c) : ℂ) * (m : ℂ) *
        (Complex.cos (chi * ((p.1 - w * p.2 : ℝ) : ℂ)))⁻¹ := by rfl

@[simp]
theorem repairedSecSolC_apply (s₁ m c w : ℝ) (chi : ℂ) (p : ℝ × ℝ) :
    repairedSecSolC s₁ m c w chi p =
      (s₁ : ℂ) * Complex.I * (Real.sqrt (2 / c) : ℂ) * (m : ℂ) *
        (Complex.cos (chi * ((p.1 - w * p.2 : ℝ) : ℂ)))⁻¹ := by rfl

/-- The repaired complex secant profile solves the complex $\Phi^{4}$ ODE for `c > 0`, `w ≠ ±1`,
`s₁ ∈ {-1, 1}`, and `chi ^ 2 = m ^ 2 / (w ^ 2 - 1)`, wherever `Complex.cos (chi * ξ) ≠ 0`. -/
theorem phi4ODEResidualC_repairedSecProfileC {s₁ m c w : ℝ} {chi ξ : ℂ}
    (hs₁ : s₁ ∈ ({-1, 1} : Set ℝ)) (hc : 0 < c) (hw : w ≠ 1 ∧ w ≠ -1)
    (hchi : chi ^ 2 = (m : ℂ) ^ 2 / ((w : ℂ) ^ 2 - 1)) (hcos : Complex.cos (chi * ξ) ≠ 0) :
    phi4ODEResidualC (w : ℂ) (m : ℂ) (c : ℂ) (repairedSecProfileC s₁ m c chi) ξ = 0 := by
  let lam : ℂ := (s₁ : ℂ) * Complex.I * (Real.sqrt (2 / c) : ℂ) * (m : ℂ)
  have hfun : repairedSecProfileC s₁ m c chi = secAnsatzC lam chi := by
    ext z; simp [repairedSecProfileC_apply, secAnsatzC_apply, lam]
  rw [hfun, phi4ODEResidualC_secAnsatzC hcos]
  have hw_real : w ^ 2 - 1 ≠ 0 := by
    intro h
    rcases sq_eq_one_iff.mp (sub_eq_zero.mp h) with rfl | rfl
    · exact hw.1 rfl
    · exact hw.2 rfl
  have hwC : (w : ℂ) ^ 2 - 1 ≠ 0 := by exact_mod_cast hw_real
  have hchi2 : ((w : ℂ) ^ 2 - 1) * chi ^ 2 = (m : ℂ) ^ 2 := by
    rw [hchi]; field_simp [hwC]
  have hs2 : (s₁ : ℂ) ^ 2 = 1 := by rcases hs₁ with rfl | rfl <;> norm_num
  have hsqrt_c : (Real.sqrt (2 / c) : ℂ) ^ 2 = 2 / (c : ℂ) := by
    have h : Real.sqrt (2 / c) ^ 2 = 2 / c := Real.sq_sqrt (div_nonneg zero_le_two hc.le)
    exact_mod_cast h
  have hcC : (c : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hc
  have hlam2 : (c : ℂ) * lam ^ 2 = -2 * (m : ℂ) ^ 2 := by
    calc (c : ℂ) * ((s₁ : ℂ) * Complex.I * (Real.sqrt (2 / c) : ℂ) * (m : ℂ)) ^ 2
        = (c : ℂ) * (s₁ : ℂ) ^ 2 * Complex.I ^ 2 *
            (Real.sqrt (2 / c) : ℂ) ^ 2 * (m : ℂ) ^ 2 := by ring
      _ = (c : ℂ) * 1 * (-1) * (2 / (c : ℂ)) * (m : ℂ) ^ 2 := by rw [hs2, Complex.I_sq, hsqrt_c]
      _ = -2 * (m : ℂ) ^ 2 := by field_simp [hcC]
  have h1 : 2 * ((w : ℂ) ^ 2 - 1) * lam * chi ^ 2 + (c : ℂ) * lam ^ 3 = 0 := by
    calc 2 * ((w : ℂ) ^ 2 - 1) * lam * chi ^ 2 + (c : ℂ) * lam ^ 3
        = 2 * (((w : ℂ) ^ 2 - 1) * chi ^ 2) * lam + ((c : ℂ) * lam ^ 2) * lam := by ring
      _ = 2 * (m : ℂ) ^ 2 * lam + (-2 * (m : ℂ) ^ 2) * lam := by rw [hchi2, hlam2]
      _ = 0 := by ring
  have h2 : (m : ℂ) ^ 2 + chi ^ 2 - (w : ℂ) ^ 2 * chi ^ 2 = 0 := by linear_combination -hchi2
  rw [h1, h2]
  ring

/-- The repaired complex secant soliton solves the $(1+1)$-dimensional complex $\Phi^{4}$ PDE
for `c > 0`, `w ≠ ±1`, `s₁ ∈ {-1, 1}`, and `chi ^ 2 = m ^ 2 / (w ^ 2 - 1)`, wherever
`Complex.cos (chi * ((p.1 - w * p.2 : ℝ) : ℂ)) ≠ 0`. -/
theorem phi4Residual1DC_repairedSecSolC {s₁ m c w : ℝ} {chi : ℂ}
    (hs₁ : s₁ ∈ ({-1, 1} : Set ℝ)) (hc : 0 < c) (hw : w ≠ 1 ∧ w ≠ -1)
    (hchi : chi ^ 2 = (m : ℂ) ^ 2 / ((w : ℂ) ^ 2 - 1)) {p : ℝ × ℝ}
    (hcos : Complex.cos (chi * ((p.1 - w * p.2 : ℝ) : ℂ)) ≠ 0) :
    phi4Residual1DC (m : ℂ) (c : ℂ) (repairedSecSolC s₁ m c w chi) p = 0 := by
  let lam : ℂ := (s₁ : ℂ) * Complex.I * (Real.sqrt (2 / c) : ℂ) * (m : ℂ)
  have hfun : (fun q ↦ secAnsatzC lam chi ((q.1 - w * q.2 : ℝ) : ℂ)) =
      repairedSecSolC s₁ m c w chi := by
    ext q; simp [secAnsatzC_apply, repairedSecSolC_apply, lam]
  have hprof : secAnsatzC lam chi = repairedSecProfileC s₁ m c chi := by
    ext ξ; simp [secAnsatzC_apply, repairedSecProfileC_apply, lam]
  have hred := phi4Residual1DC_sec_eq (w := w) (m := (m : ℂ)) (c := (c : ℂ)) (lam := lam)
    (chi := chi) hcos
  rw [hfun] at hred
  rw [hred, hprof]
  exact phi4ODEResidualC_repairedSecProfileC hs₁ hc hw hchi hcos

/-- Global nontriviality witnesses for the repaired real `sec`, real `sech`, and complex `sec`
solitons. -/
theorem repairedSolitons_nontrivial :
    (phi4Residual1DR 1 (-1) (repairedSecSolR 1 1 1 (-1) 2) (0, 0) = 0 ∧
      repairedSecSolR 1 1 1 (-1) 2 (0, 0) ≠ 0) ∧
    (∀ p : ℝ × ℝ, phi4Residual1DR 1 (-1) (repairedSechSolR 1 1 (-1) (1 / 2)) p = 0 ∧
      repairedSechSolR 1 1 (-1) (1 / 2) p ≠ 0) ∧
    (∀ p : ℝ × ℝ,
      phi4Residual1DC 2 1 (repairedSecSolC 1 2 1 (1 / 2)
        ((2 : ℂ) / Complex.sqrt ((1 / 2 : ℂ) ^ 2 - 1))) p = 0 ∧
      repairedSecSolC 1 2 1 (1 / 2)
        ((2 : ℂ) / Complex.sqrt ((1 / 2 : ℂ) ^ 2 - 1)) p ≠ 0) := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · exact phi4Residual1DR_repairedSecSolR (by simp) (by simp) (by norm_num) (by norm_num)
      (by norm_num)
  · simp [repairedSecSolR_apply]
  · intro p
    refine ⟨phi4Residual1DR_repairedSechSolR (by simp) (by norm_num) (by norm_num) p, ?_⟩
    rw [repairedSechSolR_apply]
    have hcosh : (Real.cosh ((1 / Real.sqrt (1 - (1 / 2 : ℝ) ^ 2)) *
        (p.1 - (1 / 2 : ℝ) * p.2)))⁻¹ ≠ 0 :=
      inv_ne_zero (ne_of_gt (Real.cosh_pos _))
    have hsqrt : Real.sqrt (-2 / (-1 : ℝ)) ≠ 0 := by norm_num
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero one_ne_zero hsqrt) one_ne_zero) hcosh
  · intro p
    let chi : ℂ := (2 : ℂ) / Complex.sqrt ((1 / 2 : ℂ) ^ 2 - 1)
    have hcast : (1 / 2 : ℂ) ^ 2 - 1 = (((1 / 2 : ℝ) ^ 2 - 1 : ℝ) : ℂ) := by push_cast; rfl
    have hsq : Complex.sqrt ((1 / 2 : ℂ) ^ 2 - 1) ^ 2 = (1 / 2 : ℂ) ^ 2 - 1 := by
      rw [hcast, sq_complex_sqrt_ofReal]
    have hchi : chi ^ 2 = (2 : ℂ) ^ 2 / ((1 / 2 : ℂ) ^ 2 - 1) := by
      dsimp [chi]; rw [div_pow, hsq]
    have hcont := (complex_sec_eq_sech_of_sq_lt_one (w := (1 / 2 : ℝ)) (by norm_num) 2
      (p.1 - (1 / 2 : ℝ) * p.2)).2
    have hcos_ne : Complex.cos (chi * ((p.1 - (1 / 2 : ℝ) * p.2 : ℝ) : ℂ)) ≠ 0 := by
      intro h0
      have h0' : (Complex.cos (((2 : ℂ) / Complex.sqrt ((1 / 2 : ℂ) ^ 2 - 1)) *
          ((p.1 - (1 / 2 : ℝ) * p.2 : ℝ) : ℂ)))⁻¹ = 0 := by
        simpa [chi] using congrArg Inv.inv h0
      have hchi_eq : (2 : ℂ) / Complex.sqrt ((1 / 2 : ℂ) ^ 2 - 1) =
          ((2 : ℝ) : ℂ) / Complex.sqrt (((1 / 2 : ℝ) : ℂ) ^ 2 - 1) := by
        push_cast; rfl
      rw [hchi_eq, hcont] at h0'
      have hcosh : ((Real.cosh ((2 / Real.sqrt (1 - (1 / 2 : ℝ) ^ 2)) *
          (p.1 - (1 / 2 : ℝ) * p.2)) : ℝ) : ℂ) ≠ 0 := by
        exact_mod_cast ne_of_gt (Real.cosh_pos _)
      exact inv_ne_zero hcosh h0'
    refine ⟨?_, ?_⟩
    · simpa [chi] using phi4Residual1DC_repairedSecSolC (s₁ := 1) (m := 2) (c := 1)
        (w := (1 / 2 : ℝ)) (chi := chi) (by simp) zero_lt_one (by norm_num)
        (by simpa using hchi) hcos_ne
    · rw [repairedSecSolC_apply]
      have hsqrt_ne : (Real.sqrt (2 / 1) : ℂ) ≠ 0 := by
        exact_mod_cast ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
      exact mul_ne_zero
        (mul_ne_zero (mul_ne_zero (mul_ne_zero one_ne_zero Complex.I_ne_zero) hsqrt_ne)
          two_ne_zero)
        (inv_ne_zero hcos_ne)

end Papers.arxiv_2305_09338

end
