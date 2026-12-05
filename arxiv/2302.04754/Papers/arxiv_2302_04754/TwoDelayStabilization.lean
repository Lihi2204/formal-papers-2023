module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bhargav R. Karamched, Christopher E. Miles,
   "Stochastic switching of delayed feedback suppresses oscillations in genetic regulatory
   systems", arXiv:2302.04754 (v2), https://arxiv.org/abs/2302.04754v2, DOI:
   https://doi.org/10.1098/rsif.2023.0059. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_04754.SingleDelay

/-!
# Two-Delay Linearization, Hopf Conditions, and Stabilization

This module formalizes Subsection 4.1 (`main.tex:317-342`) and the analytical stabilization
conclusion in Section 5 (`main.tex:354`) of Bhargav R. Karamched and Christopher E. Miles,
*"Stochastic switching of delayed feedback suppresses oscillations in genetic regulatory
systems"* (`arXiv:2302.04754v2`), verified under standard Lean axioms.

## Main definitions

- `Papers.arxiv_2302_04754.linearizedTwoDelayDrift`: linearized effective two-delay drift around
  an equilibrium $y^*$ (`main.tex:317-320`).
- `Papers.arxiv_2302_04754.IsComplexLinearizedTwoDelaySolution`,
  `Papers.arxiv_2302_04754.IsTwoDelayEigenvalue`: complexified linearized two-delay equation
  (`main.tex:317-320, 328-331`) and two-delay characteristic equation (`main.tex:329-331`).
- `Papers.arxiv_2302_04754.IsTwoDelayHopf`, `Papers.arxiv_2302_04754.IsTwoDelayHopfPrinted`:
  two-delay Hopf bifurcation conditions (`\eqref{hopf2}`, `main.tex:333-339`) and the printed
  $\alpha \leftrightarrow \beta$-transposed form.
- `Papers.arxiv_2302_04754.twoDelayTripleRayThreshold`: stabilization delay threshold
  $\tau_{\mathrm{stab}}$ along the ray $\tau_2 = 3 \tau_1$ (`main.tex:321-326, 340-342`).

## Main results

- `Papers.arxiv_2302_04754.isComplexLinearizedTwoDelaySolution_exp_iff`,
  `Papers.arxiv_2302_04754.isTwoDelayEigenvalue_same_delay_iff`: exponential-ansatz
  equivalence (`main.tex:328-331`) and collapse to the single-delay characteristic equation when
  $\tau_1 = \tau_2$.
- `Papers.arxiv_2302_04754.isTwoDelayEigenvalue_I_mul_iff_isTwoDelayHopf`,
  `Papers.arxiv_2302_04754.IsTwoDelayHopf.neg_div_eq_ratio`,
  `Papers.arxiv_2302_04754.isTwoDelayHopf_iff_printed_of_symm`,
  `Papers.arxiv_2302_04754.exists_isTwoDelayEigenvalue_I_not_printed`: Hopf conditions,
  ratio identity, symmetric coincidence, and asymmetric $\alpha \leftrightarrow \beta$
  counterexample (`\eqref{hopf2}`, `main.tex:333-339`).
- `Papers.arxiv_2302_04754.IsTwoDelayHopf.sq_add_sq_mul_eq`,
  `Papers.arxiv_2302_04754.IsTwoDelayHopf.sq_add_sq_eq_of_symm`,
  `Papers.arxiv_2302_04754.IsTwoDelayHopf.le_singleDelayHopfFreq`,
  `Papers.arxiv_2302_04754.singleDelayHopfDelay_lt_twoDelayTripleRayThreshold`,
  `Papers.arxiv_2302_04754.not_isTwoDelayHopf_triple_delay_of_le_threshold`: phase-interference
  identities, frequency bound, and absence of Hopf roots on $\tau_2 = 3 \tau_1$ up to
  $\tau_{\mathrm{stab}}$ (`main.tex:321-326, 333-342`).
- `Papers.arxiv_2302_04754.twoDelayEigenvalue_re_add_le_of_double_delay`,
  `Papers.arxiv_2302_04754.twoDelayEigenvalue_re_neg_of_double_delay`,
  `Papers.arxiv_2302_04754.exists_supercritical_delays_singleDelay_unstable_twoDelay_stable`:
  full complex-plane left-half-plane stability on $\tau_2 = 2 \tau_1$ and stabilization for
  supercritical delays (`main.tex:340-342, 354`).

## Source correspondence

- `main.tex:317-320, 328-331` ↔ `linearizedTwoDelayDrift`,
  `IsComplexLinearizedTwoDelaySolution`, `IsTwoDelayEigenvalue`,
  `isComplexLinearizedTwoDelaySolution_exp_iff`, `isTwoDelayEigenvalue_same_delay_iff`
- `\eqref{hopf2}` (`main.tex:332-339`) ↔ `IsTwoDelayHopf`,
  `isTwoDelayEigenvalue_I_mul_iff_isTwoDelayHopf`, `IsTwoDelayHopf.neg_div_eq_ratio`,
  `IsTwoDelayHopfPrinted`, `isTwoDelayHopfPrinted_iff_swap`, `isTwoDelayHopf_iff_printed_of_symm`,
  `exists_isTwoDelayEigenvalue_I_not_printed`
- `main.tex:321-326, 333-342, 354` ↔ `IsTwoDelayHopf.sq_add_sq_mul_eq`,
  `IsTwoDelayHopf.sq_add_sq_eq_of_symm`, `IsTwoDelayHopf.le_singleDelayHopfFreq`,
  `cubic_triple_angle_bound`, `IsTwoDelayHopf.cos_le_neg_sqrt_of_triple_delay`,
  `twoDelayTripleRayThreshold`, `singleDelayHopfDelay_lt_twoDelayTripleRayThreshold`,
  `not_isTwoDelayHopf_triple_delay_of_le_threshold`, `double_delay_cos_sum_ge`,
  `twoDelayEigenvalue_re_add_le_of_double_delay`, `twoDelayEigenvalue_re_neg_of_double_delay`,
  `exists_supercritical_delays_singleDelay_unstable_twoDelay_stable`

## References

- Bhargav R. Karamched and Christopher E. Miles, *Stochastic switching of delayed feedback
  suppresses oscillations in genetic regulatory systems*, `arXiv:2302.04754v2`, *Journal of the
  Royal Society Interface*, 20:20230059, 2023, `https://doi.org/10.1098/rsif.2023.0059`.
-/

public section

namespace Papers.arxiv_2302_04754

/-! ### Subsection 4.1: Stabilization via Stochastic Switching (`\eqref{hopf2}`) -/

/-- Linearized two-delay drift
$-\gamma u - \frac{w \beta}{\alpha + \beta} f'(y^*) u_{\tau_1}
- \frac{w \alpha}{\alpha + \beta} f'(y^*) u_{\tau_2}$ around the equilibrium $y^*$
(`main.tex:317-320`). -/
noncomputable def linearizedTwoDelayDrift (γ w α β fp : ℝ) (uNow uDel1 uDel2 : ℝ) : ℝ :=
  -γ * uNow - (w * β / (α + β)) * fp * uDel1 - (w * α / (α + β)) * fp * uDel2

theorem linearizedTwoDelayDrift_def (γ w α β fp : ℝ) (uNow uDel1 uDel2 : ℝ) :
    linearizedTwoDelayDrift γ w α β fp uNow uDel1 uDel2 =
      -γ * uNow - (w * β / (α + β)) * fp * uDel1 - (w * α / (α + β)) * fp * uDel2 := by
  rfl

@[simp]
theorem linearizedTwoDelayDrift_apply (γ w α β fp : ℝ) (uNow uDel1 uDel2 : ℝ) :
    linearizedTwoDelayDrift γ w α β fp uNow uDel1 uDel2 =
      -γ * uNow - (w * β / (α + β)) * fp * uDel1 - (w * α / (α + β)) * fp * uDel2 := by
  rw [linearizedTwoDelayDrift_def]

/-- Complexified linearized two-delay differential equation
$\frac{\mathrm{d}u}{\mathrm{d}t} = -\gamma u(t)
- \frac{w \beta}{\alpha + \beta} f'(y^*) u(t - \tau_1)
- \frac{w \alpha}{\alpha + \beta} f'(y^*) u(t - \tau_2)$ (`main.tex:317-320, 328-331`). -/
def IsComplexLinearizedTwoDelaySolution (γ w α β fp τ₁ τ₂ : ℝ) (u : ℝ → ℂ) : Prop :=
  ∀ t : ℝ, HasDerivAt u
    (-(γ : ℂ) * u t -
      (((w * β / (α + β)) * fp : ℝ) : ℂ) * u (t - τ₁) -
      (((w * α / (α + β)) * fp : ℝ) : ℂ) * u (t - τ₂)) t

theorem isComplexLinearizedTwoDelaySolution_def (γ w α β fp τ₁ τ₂ : ℝ) (u : ℝ → ℂ) :
    IsComplexLinearizedTwoDelaySolution γ w α β fp τ₁ τ₂ u =
      (∀ t : ℝ, HasDerivAt u
        (-(γ : ℂ) * u t -
          (((w * β / (α + β)) * fp : ℝ) : ℂ) * u (t - τ₁) -
          (((w * α / (α + β)) * fp : ℝ) : ℂ) * u (t - τ₂)) t) := by
  rfl

@[simp]
theorem isComplexLinearizedTwoDelaySolution_iff {γ w α β fp τ₁ τ₂ : ℝ} {u : ℝ → ℂ} :
    IsComplexLinearizedTwoDelaySolution γ w α β fp τ₁ τ₂ u ↔
      ∀ t : ℝ, HasDerivAt u
        (-(γ : ℂ) * u t -
          (((w * β / (α + β)) * fp : ℝ) : ℂ) * u (t - τ₁) -
          (((w * α / (α + β)) * fp : ℝ) : ℂ) * u (t - τ₂)) t := by
  rw [isComplexLinearizedTwoDelaySolution_def]

/-- Two-delay auxiliary / characteristic equation
$\lambda = -\gamma - \frac{a \beta}{\alpha + \beta} e^{-\lambda \tau_1}
- \frac{a \alpha}{\alpha + \beta} e^{-\lambda \tau_2}$ (with $a = w f'(y^*)$) from
`main.tex:329-331`. -/
def IsTwoDelayEigenvalue (γ a α β τ₁ τ₂ : ℝ) (lam : ℂ) : Prop :=
  lam = -(γ : ℂ) -
    ((a * β / (α + β) : ℝ) : ℂ) * Complex.exp (-lam * (τ₁ : ℂ)) -
    ((a * α / (α + β) : ℝ) : ℂ) * Complex.exp (-lam * (τ₂ : ℂ))

theorem isTwoDelayEigenvalue_def (γ a α β τ₁ τ₂ : ℝ) (lam : ℂ) :
    IsTwoDelayEigenvalue γ a α β τ₁ τ₂ lam =
      (lam = -(γ : ℂ) -
        ((a * β / (α + β) : ℝ) : ℂ) * Complex.exp (-lam * (τ₁ : ℂ)) -
        ((a * α / (α + β) : ℝ) : ℂ) * Complex.exp (-lam * (τ₂ : ℂ))) := by
  rfl

@[simp]
theorem isTwoDelayEigenvalue_iff {γ a α β τ₁ τ₂ : ℝ} {lam : ℂ} :
    IsTwoDelayEigenvalue γ a α β τ₁ τ₂ lam ↔
      lam = -(γ : ℂ) -
        ((a * β / (α + β) : ℝ) : ℂ) * Complex.exp (-lam * (τ₁ : ℂ)) -
        ((a * α / (α + β) : ℝ) : ℂ) * Complex.exp (-lam * (τ₂ : ℂ)) := by
  rw [isTwoDelayEigenvalue_def]

/-- The exponential ansatz $u(t) = A e^{\lambda t}$ ($A \neq 0$) solves the linearized two-delay
equation if and only if $\lambda$ satisfies the two-delay auxiliary equation
(`main.tex:328-331`). -/
theorem isComplexLinearizedTwoDelaySolution_exp_iff
    {γ w α β fp τ₁ τ₂ : ℝ} {A lam : ℂ} (hA : A ≠ 0) :
    IsComplexLinearizedTwoDelaySolution γ w α β fp τ₁ τ₂
      (fun t : ℝ ↦ A * Complex.exp (lam * (t : ℂ))) ↔
      IsTwoDelayEigenvalue γ (w * fp) α β τ₁ τ₂ lam := by
  have hderiv : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ A * Complex.exp (lam * (s : ℂ)))
      (A * (Complex.exp (lam * (t : ℂ)) * lam)) t := by
    intro t
    have hlin : HasDerivAt (fun s : ℝ ↦ lam * (s : ℂ)) lam t := by
      simpa using ((hasDerivAt_id t).ofReal_comp).const_mul lam
    exact (hlin.cexp).const_mul A
  have hexp_sub : ∀ (τ t : ℝ),
      Complex.exp (lam * ((t - τ : ℝ) : ℂ)) =
        Complex.exp (lam * (t : ℂ)) * Complex.exp (-lam * (τ : ℂ)) := by
    intro τ t
    rw [← Complex.exp_add]
    push_cast
    ring_nf
  have hcoeff1 : (((w * β / (α + β)) * fp : ℝ) : ℂ) = (((w * fp) * β / (α + β) : ℝ) : ℂ) := by
    push_cast
    ring
  have hcoeff2 : (((w * α / (α + β)) * fp : ℝ) : ℂ) = (((w * fp) * α / (α + β) : ℝ) : ℂ) := by
    push_cast
    ring
  constructor
  · intro hsol
    have h0 := (hsol 0).unique (hderiv 0)
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one, zero_sub,
      Complex.ofReal_neg] at h0
    have hneg1 : lam * -(τ₁ : ℂ) = -lam * (τ₁ : ℂ) := by ring
    have hneg2 : lam * -(τ₂ : ℂ) = -lam * (τ₂ : ℂ) := by ring
    rw [hneg1, hneg2, hcoeff1, hcoeff2] at h0
    have h0' : A * lam = A * (-(γ : ℂ) -
        (((w * fp) * β / (α + β) : ℝ) : ℂ) * Complex.exp (-lam * (τ₁ : ℂ)) -
        (((w * fp) * α / (α + β) : ℝ) : ℂ) * Complex.exp (-lam * (τ₂ : ℂ))) := by
      linear_combination -h0
    rw [isTwoDelayEigenvalue_iff]
    exact (mul_right_inj' hA).mp h0'
  · intro heig t
    rw [isTwoDelayEigenvalue_iff] at heig
    refine (hderiv t).congr_deriv ?_
    dsimp only
    rw [hexp_sub τ₁ t, hexp_sub τ₂ t, hcoeff1, hcoeff2]
    linear_combination (A * Complex.exp (lam * (t : ℂ))) * heig

/-- When $\tau_1 = \tau_2 = \tau$ and $\alpha + \beta \neq 0$, the two-delay characteristic
equation collapses to the single-delay characteristic equation `\eqref{evalue}`. -/
theorem isTwoDelayEigenvalue_same_delay_iff {γ a α β τ : ℝ} {lam : ℂ} (hαβ : α + β ≠ 0) :
    IsTwoDelayEigenvalue γ a α β τ τ lam ↔ IsSingleDelayEigenvalue γ a τ lam := by
  rw [isTwoDelayEigenvalue_iff, isSingleDelayEigenvalue_iff]
  have hsum : ((a * β / (α + β) : ℝ) : ℂ) + ((a * α / (α + β) : ℝ) : ℂ) = (a : ℂ) := by
    have hr : a * β / (α + β) + a * α / (α + β) = a := by
      rw [← add_div]
      have : a * β + a * α = a * (α + β) := by ring
      rw [this, mul_div_cancel_right₀ a hαβ]
    exact_mod_cast hr
  have hcomb : -(γ : ℂ) -
      ((a * β / (α + β) : ℝ) : ℂ) * Complex.exp (-lam * (τ : ℂ)) -
      ((a * α / (α + β) : ℝ) : ℂ) * Complex.exp (-lam * (τ : ℂ)) =
    -(γ : ℂ) - (((a * β / (α + β) : ℝ) : ℂ) + ((a * α / (α + β) : ℝ) : ℂ)) *
      Complex.exp (-lam * (τ : ℂ)) := by
    ring
  rw [hcomb, hsum]

/-- Two-delay Hopf bifurcation conditions obtained by setting $\lambda = i \omega$ in the two-delay
auxiliary equation (`main.tex:329-339`):
$\omega = a \frac{\beta}{\alpha + \beta} \sin(\omega \tau_1) +
a \frac{\alpha}{\alpha + \beta} \sin(\omega \tau_2)$ and
$-\gamma = a \frac{\beta}{\alpha + \beta} \cos(\omega \tau_1) +
a \frac{\alpha}{\alpha + \beta} \cos(\omega \tau_2)$. -/
def IsTwoDelayHopf (γ a α β τ₁ τ₂ ω : ℝ) : Prop :=
  ω = (a * β / (α + β)) * Real.sin (ω * τ₁) + (a * α / (α + β)) * Real.sin (ω * τ₂) ∧
    -γ = (a * β / (α + β)) * Real.cos (ω * τ₁) + (a * α / (α + β)) * Real.cos (ω * τ₂)

theorem isTwoDelayHopf_def (γ a α β τ₁ τ₂ ω : ℝ) :
    IsTwoDelayHopf γ a α β τ₁ τ₂ ω =
      (ω = (a * β / (α + β)) * Real.sin (ω * τ₁) + (a * α / (α + β)) * Real.sin (ω * τ₂) ∧
        -γ = (a * β / (α + β)) * Real.cos (ω * τ₁) + (a * α / (α + β)) * Real.cos (ω * τ₂)) := by
  rfl

@[simp]
theorem isTwoDelayHopf_iff {γ a α β τ₁ τ₂ ω : ℝ} :
    IsTwoDelayHopf γ a α β τ₁ τ₂ ω ↔
      ω = (a * β / (α + β)) * Real.sin (ω * τ₁) + (a * α / (α + β)) * Real.sin (ω * τ₂) ∧
        -γ = (a * β / (α + β)) * Real.cos (ω * τ₁) + (a * α / (α + β)) * Real.cos (ω * τ₂) := by
  rw [isTwoDelayHopf_def]

/-- Setting $\lambda = i \omega$ ($\omega \in \mathbb{R}$) in the two-delay auxiliary equation
(`main.tex:330`) is equivalent to `IsTwoDelayHopf γ a α β τ₁ τ₂ ω` (`main.tex:332-339`). -/
theorem isTwoDelayEigenvalue_I_mul_iff_isTwoDelayHopf (γ a α β τ₁ τ₂ ω : ℝ) :
    IsTwoDelayEigenvalue γ a α β τ₁ τ₂ (Complex.I * (ω : ℂ)) ↔
      IsTwoDelayHopf γ a α β τ₁ τ₂ ω := by
  rw [isTwoDelayEigenvalue_iff, isTwoDelayHopf_iff]
  have hexp : ∀ τ : ℝ, Complex.exp (-(Complex.I * (ω : ℂ)) * (τ : ℂ)) =
      (Real.cos (ω * τ) : ℂ) - Complex.I * (Real.sin (ω * τ) : ℂ) := by
    intro τ
    have harg : -(Complex.I * (ω : ℂ)) * (τ : ℂ) = ((-(ω * τ) : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_neg, Real.sin_neg]
    push_cast
    ring
  rw [hexp τ₁, hexp τ₂, Complex.ext_iff]
  simp only [Complex.mul_re, Complex.I_re, Complex.ofReal_re, zero_mul, Complex.I_im,
    Complex.ofReal_im, one_mul, sub_self, Complex.sub_re, Complex.neg_re, Complex.mul_im,
    add_zero, zero_add, Complex.sub_im, Complex.neg_im]
  constructor
  · rintro ⟨hre, him⟩
    constructor <;> linarith
  · rintro ⟨him, hre⟩
    constructor <;> linarith

/-- Dividing the imaginary-part Hopf equation by the real-part Hopf equation yields the third
two-delay Hopf condition
$-\frac{\omega}{\gamma} = \frac{\beta \sin(\omega \tau_1) +
\alpha \sin(\omega \tau_2)}{\beta \cos(\omega \tau_1) + \alpha \cos(\omega \tau_2)}$
(`main.tex:337`) whenever $\gamma \neq 0$ and $\alpha + \beta \neq 0$. -/
theorem IsTwoDelayHopf.neg_div_eq_ratio {γ a α β τ₁ τ₂ ω : ℝ}
    (h : IsTwoDelayHopf γ a α β τ₁ τ₂ ω) (hγ : γ ≠ 0) :
    -ω / γ =
      (β * Real.sin (ω * τ₁) + α * Real.sin (ω * τ₂)) /
        (β * Real.cos (ω * τ₁) + α * Real.cos (ω * τ₂)) := by
  rcases h with ⟨hsin, hcos⟩
  have hsin' : ω = (a / (α + β)) * (β * Real.sin (ω * τ₁) + α * Real.sin (ω * τ₂)) := by
    linear_combination hsin
  have hcos' : -γ = (a / (α + β)) * (β * Real.cos (ω * τ₁) + α * Real.cos (ω * τ₂)) := by
    linear_combination hcos
  have hc_ne : a / (α + β) ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hcos'
    exact hγ (neg_eq_zero.mp hcos')
  rw [← mul_div_mul_left (β * Real.sin (ω * τ₁) + α * Real.sin (ω * τ₂))
    (β * Real.cos (ω * τ₁) + α * Real.cos (ω * τ₂)) hc_ne, ← hsin', ← hcos']
  ring

/-- The printed formula `\eqref{hopf2}` in `main.tex:335-336`, where $\alpha$ and $\beta$ are
transposed relative to `main.tex:330`. -/
def IsTwoDelayHopfPrinted (γ a α β τ₁ τ₂ ω : ℝ) : Prop :=
  ω = (a * α / (α + β)) * Real.sin (ω * τ₁) + (a * β / (α + β)) * Real.sin (ω * τ₂) ∧
    -γ = (a * α / (α + β)) * Real.cos (ω * τ₁) + (a * β / (α + β)) * Real.cos (ω * τ₂)

theorem isTwoDelayHopfPrinted_def (γ a α β τ₁ τ₂ ω : ℝ) :
    IsTwoDelayHopfPrinted γ a α β τ₁ τ₂ ω =
      (ω = (a * α / (α + β)) * Real.sin (ω * τ₁) + (a * β / (α + β)) * Real.sin (ω * τ₂) ∧
        -γ = (a * α / (α + β)) * Real.cos (ω * τ₁) + (a * β / (α + β)) * Real.cos (ω * τ₂)) := by
  rfl

/-- `IsTwoDelayHopfPrinted` equals `IsTwoDelayHopf` with $\alpha$ and $\beta$ swapped (or
equivalently with $\tau_1$ and $\tau_2$ swapped). -/
theorem isTwoDelayHopfPrinted_iff_swap (γ a α β τ₁ τ₂ ω : ℝ) :
    IsTwoDelayHopfPrinted γ a α β τ₁ τ₂ ω ↔ IsTwoDelayHopf γ a β α τ₁ τ₂ ω := by
  rw [isTwoDelayHopfPrinted_def, isTwoDelayHopf_def, add_comm β α]

/-- For symmetric transition rates $\alpha = \beta$ (as in Figure 4, `main.tex:324`),
`IsTwoDelayHopf` and `IsTwoDelayHopfPrinted` coincide. -/
theorem isTwoDelayHopf_iff_printed_of_symm (γ a α τ₁ τ₂ ω : ℝ) :
    IsTwoDelayHopf γ a α α τ₁ τ₂ ω ↔ IsTwoDelayHopfPrinted γ a α α τ₁ τ₂ ω := by
  rw [isTwoDelayHopfPrinted_iff_swap]

/-- Counterexample showing that for asymmetric switching rates $\alpha \neq \beta$ and distinct
delays $\tau_1 \neq \tau_2$, a purely imaginary root $\lambda = i \omega$ of the two-delay
characteristic equation `main.tex:330` satisfies `IsTwoDelayHopf` but need not satisfy the
$\alpha \leftrightarrow \beta$-transposed formula `IsTwoDelayHopfPrinted` (`\eqref{hopf2}`,
`main.tex:335-336`). -/
theorem exists_isTwoDelayEigenvalue_I_not_printed :
    ∃ (γ a α β τ₁ τ₂ ω : ℝ),
      0 < γ ∧ 0 < a ∧ 0 < α ∧ 0 < β ∧ 0 < τ₁ ∧ 0 < τ₂ ∧ 0 < ω ∧
        IsTwoDelayEigenvalue γ a α β τ₁ τ₂ (Complex.I * (ω : ℂ)) ∧
        ¬ IsTwoDelayHopfPrinted γ a α β τ₁ τ₂ ω := by
  refine ⟨2, 3, 2, 1, Real.pi / 2, Real.pi, 1,
    by norm_num, by norm_num, by norm_num, by norm_num,
    by positivity, Real.pi_pos, by norm_num, ?_, ?_⟩
  · rw [isTwoDelayEigenvalue_I_mul_iff_isTwoDelayHopf, isTwoDelayHopf_iff]
    simp only [one_mul, Real.sin_pi_div_two, Real.sin_pi, Real.cos_pi_div_two, Real.cos_pi]
    constructor <;> norm_num
  · rw [isTwoDelayHopfPrinted_def]
    simp only [one_mul, Real.sin_pi_div_two, Real.sin_pi, Real.cos_pi_div_two, Real.cos_pi]
    rintro ⟨h1, _⟩
    norm_num at h1

/-! ### Phase-Interference Identities and Stabilization Beyond the Single-Delay Hopf Threshold -/

/-- Phase-interference amplitude identity for any solution of the two-delay Hopf equations
(`main.tex:333-342`):
$(\alpha + \beta)^2 (\omega^2 + \gamma^2) =
a^2 ((\alpha + \beta)^2 - 4 \alpha \beta \sin^2(\omega (\tau_2 - \tau_1) / 2))$. -/
theorem IsTwoDelayHopf.sq_add_sq_mul_eq {γ a α β τ₁ τ₂ ω : ℝ}
    (h : IsTwoDelayHopf γ a α β τ₁ τ₂ ω) (hαβ : α + β ≠ 0) :
    (α + β) ^ 2 * (ω ^ 2 + γ ^ 2) =
      a ^ 2 * ((α + β) ^ 2 - 4 * α * β * Real.sin (ω * (τ₂ - τ₁) / 2) ^ 2) := by
  rcases h with ⟨hsin, hcos⟩
  have hs : (α + β) * ω = a * (β * Real.sin (ω * τ₁) + α * Real.sin (ω * τ₂)) := by
    apply mul_right_cancel₀ hαβ
    calc
      (α + β) * ω * (α + β) = (α + β) ^ 2 *
          ((a * β / (α + β)) * Real.sin (ω * τ₁) + (a * α / (α + β)) * Real.sin (ω * τ₂)) := by
        rw [← hsin]
        ring
      _ = a * (β * Real.sin (ω * τ₁) + α * Real.sin (ω * τ₂)) * (α + β) := by
        field_simp [hαβ]
  have hc : (α + β) * (-γ) = a * (β * Real.cos (ω * τ₁) + α * Real.cos (ω * τ₂)) := by
    apply mul_right_cancel₀ hαβ
    calc
      (α + β) * (-γ) * (α + β) = (α + β) ^ 2 *
          ((a * β / (α + β)) * Real.cos (ω * τ₁) + (a * α / (α + β)) * Real.cos (ω * τ₂)) := by
        rw [← hcos]
        ring
      _ = a * (β * Real.cos (ω * τ₁) + α * Real.cos (ω * τ₂)) * (α + β) := by
        field_simp [hαβ]
  have htrig1 : Real.cos (ω * τ₁) ^ 2 + Real.sin (ω * τ₁) ^ 2 = 1 :=
    Real.cos_sq_add_sin_sq (ω * τ₁)
  have htrig2 : Real.cos (ω * τ₂) ^ 2 + Real.sin (ω * τ₂) ^ 2 = 1 :=
    Real.cos_sq_add_sin_sq (ω * τ₂)
  have hdiff : Real.cos (ω * τ₂) * Real.cos (ω * τ₁) + Real.sin (ω * τ₂) * Real.sin (ω * τ₁) =
      1 - 2 * Real.sin (ω * (τ₂ - τ₁) / 2) ^ 2 := by
    rw [← Real.cos_sub]
    have harg : ω * τ₂ - ω * τ₁ = 2 * (ω * (τ₂ - τ₁) / 2) := by ring
    rw [harg, Real.cos_two_mul, Real.cos_sq']
    ring
  calc
    (α + β) ^ 2 * (ω ^ 2 + γ ^ 2)
      = ((α + β) * ω) ^ 2 + ((α + β) * (-γ)) ^ 2 := by ring
    _ = (a * (β * Real.sin (ω * τ₁) + α * Real.sin (ω * τ₂))) ^ 2 +
          (a * (β * Real.cos (ω * τ₁) + α * Real.cos (ω * τ₂))) ^ 2 := by
        rw [hs, hc]
    _ = a ^ 2 * (β ^ 2 * (Real.cos (ω * τ₁) ^ 2 + Real.sin (ω * τ₁) ^ 2) +
          α ^ 2 * (Real.cos (ω * τ₂) ^ 2 + Real.sin (ω * τ₂) ^ 2) +
          2 * α * β *
            (Real.cos (ω * τ₂) * Real.cos (ω * τ₁) + Real.sin (ω * τ₂) * Real.sin (ω * τ₁))) := by
        ring
    _ = a ^ 2 * ((α + β) ^ 2 - 4 * α * β * Real.sin (ω * (τ₂ - τ₁) / 2) ^ 2) := by
        rw [htrig1, htrig2, hdiff]
        ring

/-- For symmetric switching rates $\alpha = \beta > 0$ (as in Figure 4, `main.tex:324`), any
two-delay Hopf solution satisfies
$\omega^2 + \gamma^2 = a^2 \cos^2(\omega (\tau_2 - \tau_1) / 2)$. -/
theorem IsTwoDelayHopf.sq_add_sq_eq_of_symm {γ a α τ₁ τ₂ ω : ℝ}
    (h : IsTwoDelayHopf γ a α α τ₁ τ₂ ω) (hα : α ≠ 0) :
    ω ^ 2 + γ ^ 2 = a ^ 2 * Real.cos (ω * (τ₂ - τ₁) / 2) ^ 2 := by
  have h2α : α + α ≠ 0 := by
    intro h0
    apply hα
    linarith
  have hmul := h.sq_add_sq_mul_eq h2α
  have hcos : 1 - Real.sin (ω * (τ₂ - τ₁) / 2) ^ 2 = Real.cos (ω * (τ₂ - τ₁) / 2) ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq (ω * (τ₂ - τ₁) / 2)]
  apply mul_left_cancel₀ (pow_ne_zero 2 h2α)
  calc
    (α + α) ^ 2 * (ω ^ 2 + γ ^ 2)
      = a ^ 2 * ((α + α) ^ 2 - 4 * α * α * Real.sin (ω * (τ₂ - τ₁) / 2) ^ 2) := hmul
    _ = (α + α) ^ 2 * (a ^ 2 * (1 - Real.sin (ω * (τ₂ - τ₁) / 2) ^ 2)) := by ring
    _ = (α + α) ^ 2 * (a ^ 2 * Real.cos (ω * (τ₂ - τ₁) / 2) ^ 2) := by rw [hcos]

/-- Every positive two-delay Hopf frequency $\omega > 0$ (with $\alpha > 0$, $\beta > 0$) is
bounded above by the single-delay Hopf frequency
$\omega_c = \sqrt{a^2 - \gamma^2}$ (`main.tex:333-342`). -/
theorem IsTwoDelayHopf.le_singleDelayHopfFreq {γ a α β τ₁ τ₂ ω : ℝ}
    (h : IsTwoDelayHopf γ a α β τ₁ τ₂ ω) (hα : 0 < α) (hβ : 0 < β) :
    ω ≤ singleDelayHopfFreq γ a := by
  have hαβ : 0 < α + β := add_pos hα hβ
  have hmul := h.sq_add_sq_mul_eq hαβ.ne'
  have hnonneg : 0 ≤ a ^ 2 * (4 * α * β * Real.sin (ω * (τ₂ - τ₁) / 2) ^ 2) := by positivity
  have hle : (α + β) ^ 2 * (ω ^ 2 + γ ^ 2) ≤ (α + β) ^ 2 * a ^ 2 := by
    linarith
  have hω_sq_add : ω ^ 2 + γ ^ 2 ≤ a ^ 2 :=
    le_of_mul_le_mul_left hle (sq_pos_of_pos hαβ)
  rw [singleDelayHopfFreq_apply]
  exact Real.le_sqrt_of_sq_le (by linarith)

/-- Algebraic upper bound used for the triple-delay ray $\tau_2 = 3 \tau_1$: for all $u \ge 0$,
$u (1 - 2 u^2) \le \frac{125}{432}$. -/
theorem cubic_triple_angle_bound {u : ℝ} (hu : 0 ≤ u) :
    u * (1 - 2 * u ^ 2) ≤ 125 / 432 := by
  have hident : 125 / 432 - u * (1 - 2 * u ^ 2) =
      (u - 5 / 12) ^ 2 * (2 * u + 5 / 3) + u / 24 := by
    ring
  have hnonneg : 0 ≤ (u - 5 / 12) ^ 2 * (2 * u + 5 / 3) + u / 24 := by positivity
  linarith

/-- On the ray $\tau_2 = 3 \tau_1$ with symmetric switching ($\alpha = \beta > 0$), if $\omega$
satisfies the two-delay Hopf conditions and $\frac{\gamma}{a} > \frac{125}{432}$, then
$u = \cos(\omega \tau_1)$ satisfies $u \le -\sqrt{\frac{1 + \gamma / a}{2}} < -\frac{\gamma}{a}$. -/
theorem IsTwoDelayHopf.cos_le_neg_sqrt_of_triple_delay {γ a α τ₁ ω : ℝ}
    (hhopf : IsTwoDelayHopf γ a α α τ₁ (3 * τ₁) ω)
    (hγ : 0 < γ) (ha : γ < a) (hratio : 125 / 432 < γ / a)
    (hα : 0 < α) :
    Real.cos (ω * τ₁) ≤ -Real.sqrt ((1 + γ / a) / 2) := by
  have ha0 : 0 < a := hγ.trans ha
  have h2α : α + α ≠ 0 := (add_pos hα hα).ne'
  rcases hhopf with ⟨hsin, hcos⟩
  have hcoeff : a * α / (α + α) = a / 2 := by
    field_simp [hα.ne', h2α]
    ring
  rw [hcoeff] at hsin hcos
  let θ : ℝ := ω * τ₁
  have h3θ : ω * (3 * τ₁) = 3 * θ := by dsimp [θ]; ring
  have hcos3 : Real.cos (3 * θ) = 4 * Real.cos θ ^ 3 - 3 * Real.cos θ := by
    have hsplit : 3 * θ = 2 * θ + θ := by ring
    rw [hsplit, Real.cos_add, Real.cos_two_mul, Real.sin_two_mul]
    linear_combination -2 * Real.cos θ * Real.sin_sq_add_cos_sq θ
  have hcubic : Real.cos θ * (1 - 2 * Real.cos θ ^ 2) = γ / a := by
    rw [h3θ, hcos3] at hcos
    rw [eq_div_iff ha0.ne']
    linarith
  have hu_neg : Real.cos θ < 0 := by
    by_contra hnonneg
    push Not at hnonneg
    have hle := cubic_triple_angle_bound hnonneg
    linarith
  have hu_ge : -1 ≤ Real.cos θ := Real.neg_one_le_cos θ
  have h2u_sq : 1 + γ / a ≤ 2 * Real.cos θ ^ 2 := by
    have h1 : (-Real.cos θ) * (2 * Real.cos θ ^ 2 - 1) = γ / a := by
      linear_combination hcubic
    have h2 : 0 < 2 * Real.cos θ ^ 2 - 1 := by
      have hpos : 0 < (-Real.cos θ) * (2 * Real.cos θ ^ 2 - 1) := by
        rw [h1]
        exact div_pos hγ ha0
      exact pos_of_mul_pos_right hpos (by linarith)
    have h3 : (-Real.cos θ) * (2 * Real.cos θ ^ 2 - 1) ≤ 1 * (2 * Real.cos θ ^ 2 - 1) :=
      mul_le_mul_of_nonneg_right (by linarith) h2.le
    linarith
  have hsq_ge : (1 + γ / a) / 2 ≤ (-Real.cos θ) ^ 2 := by
    linarith
  have hsqrt_le : Real.sqrt ((1 + γ / a) / 2) ≤ -Real.cos θ := by
    rw [← Real.sqrt_sq (by linarith : 0 ≤ -Real.cos θ)]
    exact Real.sqrt_le_sqrt hsq_ge
  linarith

/-- Stabilization delay threshold
$\tau_{\mathrm{stab}} = \frac{\arccos(-\sqrt{(1 + \gamma / a) / 2})}{\omega_c}$ along the ray
$\tau_2 = 3 \tau_1$ (`main.tex:321-326, 333-342`). -/
noncomputable def twoDelayTripleRayThreshold (γ a : ℝ) : ℝ :=
  Real.arccos (-Real.sqrt ((1 + γ / a) / 2)) / singleDelayHopfFreq γ a

theorem twoDelayTripleRayThreshold_def (γ a : ℝ) :
    twoDelayTripleRayThreshold γ a =
      Real.arccos (-Real.sqrt ((1 + γ / a) / 2)) / singleDelayHopfFreq γ a := by
  rfl

@[simp]
theorem twoDelayTripleRayThreshold_apply (γ a : ℝ) :
    twoDelayTripleRayThreshold γ a =
      Real.arccos (-Real.sqrt ((1 + γ / a) / 2)) / singleDelayHopfFreq γ a := by
  rw [twoDelayTripleRayThreshold_def]

/-- Whenever $0 < \gamma < a$, the two-delay threshold `twoDelayTripleRayThreshold γ a` on the ray
$\tau_2 = 3 \tau_1$ is strictly larger than the single-delay Hopf bifurcation delay
$\tau_c = \text{singleDelayHopfDelay }\gamma\,a$ (`main.tex:321-326, 340-341`). -/
theorem singleDelayHopfDelay_lt_twoDelayTripleRayThreshold {γ a : ℝ}
    (hγ : 0 < γ) (ha : γ < a) :
    singleDelayHopfDelay γ a < twoDelayTripleRayThreshold γ a := by
  have ha0 : 0 < a := hγ.trans ha
  have hr_pos : 0 < γ / a := div_pos hγ ha0
  have hr_lt : γ / a < 1 := (div_lt_one ha0).mpr ha
  have hsq_lt : (γ / a) ^ 2 < (1 + γ / a) / 2 := by
    have : (1 + γ / a) / 2 - (γ / a) ^ 2 = (1 - γ / a) * (1 + 2 * (γ / a)) / 2 := by ring
    have hpos : 0 < (1 - γ / a) * (1 + 2 * (γ / a)) / 2 := by
      have : 0 < 1 - γ / a := sub_pos.mpr hr_lt
      positivity
    linarith
  have hsqrt_gt : γ / a < Real.sqrt ((1 + γ / a) / 2) :=
    Real.lt_sqrt_of_sq_lt hsq_lt
  have hsqrt_le_one : Real.sqrt ((1 + γ / a) / 2) ≤ 1 := by
    rw [Real.sqrt_le_one]
    linarith
  have hneg_div : -γ / a = -(γ / a) := neg_div a γ
  have harc_lt : Real.arccos (-γ / a) < Real.arccos (-Real.sqrt ((1 + γ / a) / 2)) := by
    rw [hneg_div]
    exact Real.arccos_lt_arccos (by linarith) (by linarith) (by linarith)
  rw [singleDelayHopfDelay_apply, twoDelayTripleRayThreshold_apply]
  exact div_lt_div_of_pos_right harc_lt (singleDelayHopfFreq_pos hγ.le ha)

/-- Along the ray $\tau_2 = 3 \tau_1$ with symmetric switching ($\alpha = \beta > 0$) and
$\frac{125}{432} < \frac{\gamma}{a} < 1$, for every delay
$\tau_1 \in (0, \text{twoDelayTripleRayThreshold }\gamma\,a]$ (including all supercritical delays
$\tau_1 \in (\tau_c, \tau_{\mathrm{stab}}]$), no positive frequency $\omega > 0$ can satisfy the
two-delay Hopf conditions (`main.tex:321-326, 333-342`). -/
theorem not_isTwoDelayHopf_triple_delay_of_le_threshold {γ a α τ₁ ω : ℝ}
    (hγ : 0 < γ) (ha : γ < a) (hratio : 125 / 432 < γ / a)
    (hα : 0 < α) (hτ₁_pos : 0 < τ₁)
    (hτ₁_le : τ₁ ≤ twoDelayTripleRayThreshold γ a) (hω : 0 < ω) :
    ¬ IsTwoDelayHopf γ a α α τ₁ (3 * τ₁) ω := by
  intro hhopf
  have ha0 : 0 < a := hγ.trans ha
  have hr_lt : γ / a < 1 := (div_lt_one ha0).mpr ha
  have hcos_le := hhopf.cos_le_neg_sqrt_of_triple_delay hγ ha hratio hα
  have hsqrt_pos : 0 < Real.sqrt ((1 + γ / a) / 2) := by
    refine Real.sqrt_pos.mpr ?_
    have : 0 < γ / a := div_pos hγ ha0
    linarith
  have hsqrt_le_one : Real.sqrt ((1 + γ / a) / 2) ≤ 1 := by
    rw [Real.sqrt_le_one]
    linarith
  have hθ_ge : Real.arccos (-Real.sqrt ((1 + γ / a) / 2)) ≤ ω * τ₁ :=
    arccos_le_of_cos_le (mul_pos hω hτ₁_pos).le (by linarith) (by linarith) hcos_le
  have hω_lt : ω < singleDelayHopfFreq γ a := by
    have hω_le := hhopf.le_singleDelayHopfFreq hα hα
    refine lt_of_le_of_ne hω_le ?_
    intro hω_eq
    have hsymm := hhopf.sq_add_sq_eq_of_symm hα.ne'
    have h3 : ω * (3 * τ₁ - τ₁) / 2 = ω * τ₁ := by ring
    rw [h3, hω_eq, singleDelayHopfFreq_sq hγ.le ha] at hsymm
    have hcos_sq_one : Real.cos (singleDelayHopfFreq γ a * τ₁) ^ 2 = 1 := by
      apply mul_left_cancel₀ (pow_ne_zero 2 ha0.ne')
      linarith
    have hsin_eq : Real.sin (singleDelayHopfFreq γ a * τ₁) = 0 := by
      have := Real.sin_sq_add_cos_sq (singleDelayHopfFreq γ a * τ₁)
      nlinarith
    have hsin3_eq : Real.sin (singleDelayHopfFreq γ a * (3 * τ₁)) = 0 := by
      have harg : singleDelayHopfFreq γ a * (3 * τ₁) =
          2 * (singleDelayHopfFreq γ a * τ₁) + singleDelayHopfFreq γ a * τ₁ := by ring
      rw [harg, Real.sin_add, Real.sin_two_mul, hsin_eq]
      ring
    have hsin_hopf := hhopf.1
    rw [hω_eq, hsin_eq, hsin3_eq] at hsin_hopf
    have hwc_pos := singleDelayHopfFreq_pos hγ.le ha
    linarith
  have hwc_pos := singleDelayHopfFreq_pos hγ.le ha
  have hprod_lt : ω * τ₁ < Real.arccos (-Real.sqrt ((1 + γ / a) / 2)) := by
    have h1 : ω * τ₁ < singleDelayHopfFreq γ a * τ₁ :=
      mul_lt_mul_of_pos_right hω_lt hτ₁_pos
    have h2 : singleDelayHopfFreq γ a * τ₁ ≤ Real.arccos (-Real.sqrt ((1 + γ / a) / 2)) := by
      rw [twoDelayTripleRayThreshold_apply, le_div_iff₀ hwc_pos, mul_comm] at hτ₁_le
      exact hτ₁_le
    exact h1.trans_le h2
  linarith

/-- Universal lower bound for the two-delay exponential real part on the ray $\tau_2 = 2 \tau_1$:
for all $r \in [-1, 1]$ and $\theta \in \mathbb{R}$,
$r \cos \theta + r^2 \cos(2 \theta) \ge -9 / 8$. -/
theorem double_delay_cos_sum_ge {r : ℝ} (hr : r ^ 2 ≤ 1) (θ : ℝ) :
    -9 / 8 ≤ r * Real.cos θ + r ^ 2 * Real.cos (2 * θ) := by
  rw [Real.cos_two_mul]
  have hident : r * Real.cos θ + r ^ 2 * (2 * Real.cos θ ^ 2 - 1) - (-9 / 8) =
      2 * (r * Real.cos θ + 1 / 4) ^ 2 + (1 - r ^ 2) := by
    ring
  have h1 : 0 ≤ 2 * (r * Real.cos θ + 1 / 4) ^ 2 := by positivity
  have h2 : 0 ≤ 1 - r ^ 2 := sub_nonneg.mpr hr
  linarith

/-- Full complex-plane spectral bound on the ray $\tau_2 = 2 \tau_1$ with symmetric switching
($\alpha = \beta > 0$): for any $a > 0$, $\tau_1 \ge 0$, and any complex characteristic root
$\lambda \in \mathbb{C}$ satisfying `IsTwoDelayEigenvalue γ a α α τ₁ (2 * τ₁) lam`, if
$\mathrm{Re}(\lambda) \ge 0$, then $\mathrm{Re}(\lambda) + \gamma \le \frac{9}{16} a$. -/
theorem twoDelayEigenvalue_re_add_le_of_double_delay {γ a α τ₁ : ℝ} {lam : ℂ}
    (ha : 0 < a) (hα : 0 < α) (hτ₁ : 0 ≤ τ₁)
    (heig : IsTwoDelayEigenvalue γ a α α τ₁ (2 * τ₁) lam) (hre : 0 ≤ lam.re) :
    lam.re + γ ≤ 9 / 16 * a := by
  rw [isTwoDelayEigenvalue_iff] at heig
  have h2α : α + α ≠ 0 := (add_pos hα hα).ne'
  have hcoeff : a * α / (α + α) = a / 2 := by
    field_simp [hα.ne', h2α]
    ring
  have hexp_re : ∀ τ : ℝ, (Complex.exp (-lam * (τ : ℂ))).re =
      Real.exp (-lam.re * τ) * Real.cos (lam.im * τ) := by
    intro τ
    rw [Complex.exp_re]
    have hre_arg : (-lam * (τ : ℂ)).re = -lam.re * τ := by simp
    have him_arg : (-lam * (τ : ℂ)).im = -(lam.im * τ) := by simp
    rw [hre_arg, him_arg, Real.cos_neg]
  have hre_eq := congrArg Complex.re heig
  simp only [Complex.sub_re, Complex.neg_re, Complex.ofReal_re, Complex.mul_re,
    Complex.ofReal_im, zero_mul, sub_zero] at hre_eq
  rw [hcoeff, hexp_re τ₁, hexp_re (2 * τ₁)] at hre_eq
  let r : ℝ := Real.exp (-lam.re * τ₁)
  have hr_pos : 0 < r := Real.exp_pos _
  have hr_le : r ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hr_sq : Real.exp (-lam.re * (2 * τ₁)) = r ^ 2 := by
    dsimp [r]
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  have h2θ : lam.im * (2 * τ₁) = 2 * (lam.im * τ₁) := by ring
  rw [hr_sq, h2θ] at hre_eq
  have hr_sq_le : r ^ 2 ≤ 1 := by nlinarith
  have hbound := double_delay_cos_sum_ge hr_sq_le (lam.im * τ₁)
  nlinarith

/-- Full complex-plane right-half-plane root-exclusion theorem
(`main.tex:74, 92, 141, 340-342, 354`): when $0 < a < \frac{16}{9} \gamma$ and
$\alpha > 0$, for **every** delay $\tau_1 \ge 0$ (including all supercritical delays
$\tau_1 > \tau_c$ where both $\tau_1 > \tau_c$ and $\tau_2 = 2 \tau_1 > \tau_c$), every complex
root $\lambda \in \mathbb{C}$ of the effective two-delay characteristic equation
`IsTwoDelayEigenvalue γ a α α τ₁ (2 * τ₁) lam` lies strictly in the open left half-plane
$\mathrm{Re}(\lambda) < 0$. -/
theorem twoDelayEigenvalue_re_neg_of_double_delay {γ a α τ₁ : ℝ} {lam : ℂ}
    (ha_lt : a < 16 / 9 * γ) (ha_pos : 0 < a) (hα : 0 < α) (hτ₁ : 0 ≤ τ₁)
    (heig : IsTwoDelayEigenvalue γ a α α τ₁ (2 * τ₁) lam) :
    lam.re < 0 := by
  by_contra hnonneg
  push Not at hnonneg
  have hle := twoDelayEigenvalue_re_add_le_of_double_delay ha_pos hα hτ₁ heig hnonneg
  linarith

/-- Headline stabilization theorem (`main.tex:74, 92, 141, 340-342, 354`): in the supercritical
regime $\gamma < a < \frac{16}{9} \gamma$ with symmetric fast switching ($\alpha > 0$), there exist
supercritical delays $\tau_1 > \tau_c$ and $\tau_2 = 2 \tau_1 > \tau_c$ such that:
1. Both individual delays exceed the single-delay Hopf threshold $\tau_c$;
2. **Both** single-delay subsystems (at delay $\tau_1$ and at delay $\tau_2$) admit exponentially
   growing unstable characteristic roots $\lambda_1, \lambda_2 \in \mathbb{C}$ with
   $\mathrm{Re}(\lambda_1) > 0$ and $\mathrm{Re}(\lambda_2) > 0$;
3. Every complex characteristic root $\lambda \in \mathbb{C}$ of the fast-switching effective
   two-delay system with delays $(\tau_1, \tau_2)$ has strictly negative real part
   $\mathrm{Re}(\lambda) < 0$ (and in particular no positive Hopf frequency exists). -/
theorem exists_supercritical_delays_singleDelay_unstable_twoDelay_stable {γ a α : ℝ}
    (hγ : 0 < γ) (ha_gt : γ < a) (ha_lt : a < 16 / 9 * γ) (hα : 0 < α) :
    ∃ τ₁ > singleDelayHopfDelay γ a, ∃ τ₂ > singleDelayHopfDelay γ a,
      (∃ lam₁ : ℂ, IsSingleDelayEigenvalue γ a τ₁ lam₁ ∧ 0 < lam₁.re) ∧
      (∃ lam₂ : ℂ, IsSingleDelayEigenvalue γ a τ₂ lam₂ ∧ 0 < lam₂.re) ∧
      (∀ lam : ℂ, IsTwoDelayEigenvalue γ a α α τ₁ τ₂ lam → lam.re < 0) ∧
      (∀ ω > 0, ¬ IsTwoDelayHopf γ a α α τ₁ τ₂ ω) := by
  have htc_pos := singleDelayHopfDelay_pos hγ ha_gt
  let τ₁ : ℝ := singleDelayHopfDelay γ a + 1
  have hτ₁_gt : singleDelayHopfDelay γ a < τ₁ := by dsimp [τ₁]; linarith
  have hτ₁_pos : 0 < τ₁ := htc_pos.trans hτ₁_gt
  have hτ₂_gt : singleDelayHopfDelay γ a < 2 * τ₁ := by linarith
  obtain ⟨lam₁, hlam₁_eig, hlam₁_re⟩ :=
    exists_isSingleDelayEigenvalue_re_pos_of_gt_hopfDelay hγ ha_gt hτ₁_gt
  obtain ⟨lam₂, hlam₂_eig, hlam₂_re⟩ :=
    exists_isSingleDelayEigenvalue_re_pos_of_gt_hopfDelay hγ ha_gt hτ₂_gt
  refine ⟨τ₁, hτ₁_gt, 2 * τ₁, hτ₂_gt,
    ⟨lam₁, hlam₁_eig, hlam₁_re⟩, ⟨lam₂, hlam₂_eig, hlam₂_re⟩, ?_, ?_⟩
  · intro lam hlam
    exact twoDelayEigenvalue_re_neg_of_double_delay ha_lt (hγ.trans ha_gt) hα hτ₁_pos.le hlam
  · intro ω _ hhopf
    have heig := (isTwoDelayEigenvalue_I_mul_iff_isTwoDelayHopf γ a α α τ₁ (2 * τ₁) ω).mpr hhopf
    have hre_neg :=
      twoDelayEigenvalue_re_neg_of_double_delay ha_lt (hγ.trans ha_gt) hα hτ₁_pos.le heig
    simp at hre_neg

end Papers.arxiv_2302_04754

end
