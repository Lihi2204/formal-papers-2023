module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florian Kogelbauer, Ilya Karlin, "Spectral
   Analysis and Hydrodynamic Manifolds for the Linearized Shakhov Model", arXiv:2305.06612 (v1),
   https://arxiv.org/abs/2305.06612. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_06612.DesingularizedSpectral

import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.LHopital

/-!
# Low-Wavenumber Hydrodynamic Branches and Small-$k$ Spectral Expansions

This module proves conjugate symmetry and parity identities for the desingularized spectral factors,
constructs the six $C^\infty$ low-wavenumber hydrodynamic and secondary eigenvalue branches
($\mathrm{Modes}_1$) via the implicit function theorem, establishes their exact first- and
second-order small-$k$ expansions including $\lambda_{2,\mathrm{fast}}$, and realizes them as six
pairwise distinct eigenvalues of `shakhovModeOp τ r k` for small $\tau |\mathbf{k}| > 0$ under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2305_06612.smoothLaplaceMoment_conj`,
  `Papers.arxiv_2305_06612.smoothSigmaShearPos_conj`,
  `Papers.arxiv_2305_06612.smoothSigmaDiffAcPos_conj`,
  `Papers.arxiv_2305_06612.smoothSlowDiffAcPos_conj`,
  `Papers.arxiv_2305_06612.smoothSigmaShearPos_neg_t`,
  `Papers.arxiv_2305_06612.smoothSigmaDiffAcPos_neg_t`,
  `Papers.arxiv_2305_06612.smoothSlowDiffAcPos_neg_t_neg`:
  conjugate symmetry and parity of the desingularized spectral factors.
- `Papers.arxiv_2305_06612.hasDerivAt_of_implicit_zero`,
  `Papers.arxiv_2305_06612.lambda2Fast`,
  `Papers.arxiv_2305_06612.lambda2ShearFast`:
  implicit differentiation formula and sign trichotomy of the fast-branch coefficients.
- `Papers.arxiv_2305_06612.primaryShearW`,
  `Papers.arxiv_2305_06612.secondaryShearW`,
  `Papers.arxiv_2305_06612.primaryDiffMu`,
  `Papers.arxiv_2305_06612.primaryAcousticMu`,
  `Papers.arxiv_2305_06612.primaryAcousticConjMu`,
  `Papers.arxiv_2305_06612.secondaryDiffW`,
  `Papers.arxiv_2305_06612.exists_six_distinct_hydrodynamic_eigenvalues`:
  the six $C^\infty$ low-wavenumber branches, their Taylor coefficients, and their realization as
  six pairwise distinct eigenvalues of `shakhovModeOp`.

## Source correspondence

Formalizes Subsections 4.3 and 4.5 of
Florian Kogelbauer and Ilya Karlin, *Spectral Analysis and Hydrodynamic Manifolds for the
Linearized Shakhov Model*, `arXiv:2305.06612v1`.

## Formalization Notes

See `Papers/arxiv_2305_06612/BranchNonAnalyticity.lean` for the Section 4.5 non-analyticity and
$k = 0$ multiplicity witnesses.
-/

public section

noncomputable section

namespace Papers.arxiv_2305_06612

open Complex Filter MeasureTheory Real Set
open scoped ContDiff Topology

/-! ### 1. Conjugate Symmetry and Parity of Desingularized Factors -/

/-- Conjugate anti-symmetry of the desingularized Laplace moments:
$M_n(t, \bar{w}) = -\overline{M_n(t, w)}$ (the minus sign comes from the outer factor $\mathrm{i}$).
-/
theorem smoothLaplaceMoment_conj (n : ℕ) (t : ℝ) (w : ℂ) :
    smoothLaplaceMoment n t (starRingEnd ℂ w) = -starRingEnd ℂ (smoothLaplaceMoment n t w) := by
  rw [smoothLaplaceMoment_def, smoothLaplaceMoment_def, map_mul, Complex.conj_I, neg_mul, neg_neg,
    ← integral_conj]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
  rw [map_mul, map_pow, Complex.conj_ofReal, ← Complex.exp_conj]
  simp only [map_sub, map_div₀, map_neg, map_mul, map_pow, Complex.conj_ofReal, map_ofNat]

/-- Conjugate anti-symmetry of `smoothLaplaceRem4`. -/
theorem smoothLaplaceRem4_conj (t : ℝ) (w : ℂ) :
    smoothLaplaceRem4 t (starRingEnd ℂ w) = -starRingEnd ℂ (smoothLaplaceRem4 t w) := by
  simp only [smoothLaplaceRem4_def, map_add, map_div₀, map_mul, map_pow, map_ofNat,
    smoothLaplaceMoment_conj]; ring
/-- Conjugate anti-symmetry of `smoothLaplaceRem6`. -/
theorem smoothLaplaceRem6_conj (t : ℝ) (w : ℂ) :
    smoothLaplaceRem6 t (starRingEnd ℂ w) = -starRingEnd ℂ (smoothLaplaceRem6 t w) := by
  simp only [smoothLaplaceRem6_def, map_add, map_div₀, map_mul, map_pow, map_ofNat,
    smoothLaplaceMoment_conj]; ring
private lemma smoothSigmaShearWithRem_conj (r t : ℝ) (w R4 : ℂ) :
    smoothSigmaShearWithRem r t (starRingEnd ℂ w) (-starRingEnd ℂ R4) =
      starRingEnd ℂ (smoothSigmaShearWithRem r t w R4) := by
  simp only [smoothSigmaShearWithRem_def, shearAsympPoly_def, scaledSigmaPoly1_def,
    scaledSigmaPoly1Real_def, asympPoly4_def, asympPoly4Real_def, map_add, map_sub, map_div₀,
    map_mul, map_neg, map_pow, map_one, map_ofNat, Complex.conj_I, Complex.conj_ofReal]; ring
private lemma smoothSigmaDiffAcWithRem_conj (r t : ℝ) (w R6 : ℂ) :
    smoothSigmaDiffAcWithRem r t (starRingEnd ℂ w) (-starRingEnd ℂ R6) =
      starRingEnd ℂ (smoothSigmaDiffAcWithRem r t w R6) := by
  simp only [smoothSigmaDiffAcWithRem_def, diffAcAsympPoly_def, diffAcAsympTailDivT3_def,
    scaledSigmaPoly4_def, scaledSigmaPoly4Real_def, scaledSigmaPoly5_def, asympPoly6_def,
    asympPoly6Real_def, asympPoly4Real_def, map_add, map_sub, map_div₀, map_mul, map_neg, map_pow,
    map_one, map_ofNat, Complex.conj_I, Complex.conj_ofReal]; ring
/-- Conjugate symmetry of the upper-sheet desingularized shear spectral factor. -/
theorem smoothSigmaShearPos_conj (r t : ℝ) (w : ℂ) :
    smoothSigmaShearPos r t (starRingEnd ℂ w) = starRingEnd ℂ (smoothSigmaShearPos r t w) := by
  rw [smoothSigmaShearPos_def, smoothSigmaShearPos_def, smoothLaplaceRem4_conj,
    smoothSigmaShearWithRem_conj]
/-- Conjugate symmetry of the lower-sheet desingularized shear spectral factor. -/
theorem smoothSigmaShearNeg_conj (r t : ℝ) (w : ℂ) :
    smoothSigmaShearNeg r t (starRingEnd ℂ w) = starRingEnd ℂ (smoothSigmaShearNeg r t w) := by
  rw [smoothSigmaShearNeg_def, smoothSigmaShearNeg_def, ← map_neg, smoothLaplaceRem4_conj,
    neg_neg, ← smoothSigmaShearWithRem_conj r t w (-smoothLaplaceRem4 t (-w))]; simp
/-- Conjugate symmetry of the upper-sheet desingularized diffusive-acoustic spectral factor. -/
theorem smoothSigmaDiffAcPos_conj (r t : ℝ) (w : ℂ) :
    smoothSigmaDiffAcPos r t (starRingEnd ℂ w) = starRingEnd ℂ (smoothSigmaDiffAcPos r t w) := by
  rw [smoothSigmaDiffAcPos_def, smoothSigmaDiffAcPos_def, smoothLaplaceRem6_conj,
    smoothSigmaDiffAcWithRem_conj]
/-- Conjugate symmetry of the lower-sheet desingularized diffusive-acoustic spectral factor. -/
theorem smoothSigmaDiffAcNeg_conj (r t : ℝ) (w : ℂ) :
    smoothSigmaDiffAcNeg r t (starRingEnd ℂ w) = starRingEnd ℂ (smoothSigmaDiffAcNeg r t w) := by
  rw [smoothSigmaDiffAcNeg_def, smoothSigmaDiffAcNeg_def, ← map_neg, smoothLaplaceRem6_conj,
    neg_neg, ← smoothSigmaDiffAcWithRem_conj r t w (-smoothLaplaceRem6 t (-w))]; simp
/-- Conjugate symmetry of the desingularized slow-branch diffusive-acoustic factor. -/
theorem smoothSlowDiffAcPos_conj (r t : ℝ) (μ : ℂ) :
    smoothSlowDiffAcPos r t (starRingEnd ℂ μ) = starRingEnd ℂ (smoothSlowDiffAcPos r t μ) := by
  have hw : (1 : ℂ) + (t : ℂ) * starRingEnd ℂ μ = starRingEnd ℂ (1 + (t : ℂ) * μ) := by simp
  rw [smoothSlowDiffAcPos_def, smoothSlowDiffAcPos_def, slowDiffAcPoly_def, slowDiffAcPoly_def, hw,
    smoothLaplaceRem6_conj]
  simp only [diffAcAsympTailDivT3_def, scaledSigmaPoly4_def, scaledSigmaPoly4Real_def,
    scaledSigmaPoly5_def, asympPoly6_def, asympPoly6Real_def, asympPoly4Real_def, map_add, map_sub,
    map_div₀, map_mul, map_neg, map_pow, map_one, map_ofNat, Complex.conj_I, Complex.conj_ofReal]
  ring
/-- Evenness in $t$ of the desingularized Laplace moments. -/
theorem smoothLaplaceMoment_neg_t (n : ℕ) (t : ℝ) (w : ℂ) :
    smoothLaplaceMoment n (-t) w = smoothLaplaceMoment n t w := by
  simp only [smoothLaplaceMoment_def, Complex.ofReal_neg, neg_sq]
/-- Evenness in $t$ of `smoothLaplaceRem4`. -/
theorem smoothLaplaceRem4_neg_t (t : ℝ) (w : ℂ) :
    smoothLaplaceRem4 (-t) w = smoothLaplaceRem4 t w := by
  simp only [smoothLaplaceRem4_def, smoothLaplaceMoment_neg_t]
/-- Evenness in $t$ of `smoothLaplaceRem6`. -/
theorem smoothLaplaceRem6_neg_t (t : ℝ) (w : ℂ) :
    smoothLaplaceRem6 (-t) w = smoothLaplaceRem6 t w := by
  simp only [smoothLaplaceRem6_def, smoothLaplaceMoment_neg_t]
/-- Evenness in $t$ of the upper-sheet desingularized shear spectral factor. -/
theorem smoothSigmaShearPos_neg_t (r t : ℝ) (w : ℂ) :
    smoothSigmaShearPos r (-t) w = smoothSigmaShearPos r t w := by
  simp only [smoothSigmaShearPos_def, smoothSigmaShearWithRem_def, shearAsympPoly_def,
    smoothLaplaceRem4_neg_t, scaledSigmaPoly1_def, scaledSigmaPoly1Real_def, asympPoly4_def,
    asympPoly4Real_def, Complex.ofReal_neg]; ring
/-- Evenness in $t$ of the upper-sheet desingularized diffusive-acoustic spectral factor. -/
theorem smoothSigmaDiffAcPos_neg_t (r t : ℝ) (w : ℂ) :
    smoothSigmaDiffAcPos r (-t) w = smoothSigmaDiffAcPos r t w := by
  simp only [smoothSigmaDiffAcPos_def, smoothSigmaDiffAcWithRem_def, diffAcAsympPoly_def,
    diffAcAsympTailDivT3_def, smoothLaplaceRem6_neg_t, scaledSigmaPoly4_def,
    scaledSigmaPoly4Real_def, scaledSigmaPoly5_def, asympPoly6_def, asympPoly6Real_def,
    asympPoly4Real_def, Complex.ofReal_neg]; ring
/-- Joint oddness of `smoothSlowDiffAcPos` under $(t, \mu) \mapsto (-t, -\mu)$. -/
theorem smoothSlowDiffAcPos_neg_t_neg (r t : ℝ) (μ : ℂ) :
    smoothSlowDiffAcPos r (-t) (-μ) = -smoothSlowDiffAcPos r t μ := by
  have hw : (1 : ℂ) + ((-t : ℝ) : ℂ) * (-μ) = 1 + (t : ℂ) * μ := by push_cast; ring
  rw [smoothSlowDiffAcPos_def, smoothSlowDiffAcPos_def, slowDiffAcPoly_def, slowDiffAcPoly_def, hw]
  simp only [diffAcAsympTailDivT3_def, smoothLaplaceRem6_neg_t, scaledSigmaPoly4_def,
    scaledSigmaPoly4Real_def, scaledSigmaPoly5_def, asympPoly6_def, asympPoly6Real_def,
    asympPoly4Real_def, Complex.ofReal_neg]; ring

/-! ### 2. Implicit Derivative Formula and Fast-Branch Sign Trichotomy -/

/-- General implicit differentiation formula: if $F : \mathbb{R} \times
\mathbb{C} \to \mathbb{C}$ has partial derivatives $(a, b)$ at $(k_0, \lambda_0)$ with $b \neq 0$,
and $k \mapsto \lambda(k)$ is differentiable at $k_0$ with $\lambda(k_0) = \lambda_0$ and
$F(k, \lambda(k)) = 0$ near $k_0$, then $\lambda'(k_0) = -a / b$. -/
theorem hasDerivAt_of_implicit_zero {F : ℝ × ℂ → ℂ} {lam : ℝ → ℂ} {k₀ : ℝ} {lam₀ lam' a b : ℂ}
    (hF : HasFDerivAt F
      (a • (Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℂ)) +
        b • (ContinuousLinearMap.snd ℝ ℝ ℂ)) (k₀, lam₀))
    (hb : b ≠ 0) (hlam : HasDerivAt lam lam' k₀) (hlam0 : lam k₀ = lam₀)
    (hzero : ∀ᶠ k in 𝓝 k₀, F (k, lam k) = 0) :
    lam' = -a / b := by
  subst hlam0
  have hcomp : HasDerivAt (fun k : ℝ ↦ F (k, lam k)) (a + b * lam') k₀ := by
    have h1 := (hF.comp k₀ ((hasDerivAt_id k₀).hasFDerivAt.prodMk hlam.hasFDerivAt)).hasDerivAt
    exact h1.congr_deriv (by simp)
  have h0 : HasDerivAt (fun k : ℝ ↦ F (k, lam k)) 0 k₀ :=
    (hasDerivAt_const k₀ (0 : ℂ)).congr_of_eventuallyEq hzero
  have heq : a + b * lam' = 0 := hcomp.unique h0
  field_simp [hb]
  linear_combination heq

/-- Second-order low-wavenumber expansion coefficient $\lambda_{2,\mathrm{fast}}(r) =
\frac{(81 r - 56) \tau}{15 (1 - r) r}$ of the secondary diffusion branch. -/
def lambda2Fast (τ r : ℝ) : ℝ :=
  (81 * r - 56) * τ / (15 * (1 - r) * r)

/-- Defining formula for `lambda2Fast`. -/
theorem lambda2Fast_def (τ r : ℝ) :
    lambda2Fast τ r = (81 * r - 56) * τ / (15 * (1 - r) * r) := by
  unfold lambda2Fast; rfl

/-- Second-order low-wavenumber expansion coefficient $\lambda_{2,\mathrm{shear,fast}}(r) =
-\frac{9 \tau}{5 r}$ of the secondary shear branch. -/
def lambda2ShearFast (τ r : ℝ) : ℝ :=
  -(9 * τ) / (5 * r)

/-- Defining formula for `lambda2ShearFast`. -/
theorem lambda2ShearFast_def (τ r : ℝ) :
    lambda2ShearFast τ r = -(9 * τ) / (5 * r) := by
  unfold lambda2ShearFast; rfl

/-- For $\tau > 0$ and $\frac{56}{81} < r < 1$, $\lambda_{2,\mathrm{fast}}(r) > 0$. -/
theorem lambda2Fast_pos_of_mem_Ioo {τ r : ℝ} (hτ : 0 < τ) (hr1 : 56 / 81 < r) (hr2 : r < 1) :
    0 < lambda2Fast τ r := by
  rw [lambda2Fast_def]
  exact div_pos (mul_pos (by linarith) hτ)
    (mul_pos (mul_pos (by norm_num) (by linarith)) (by linarith))

/-- For $\tau > 0$ and $0 < r < \frac{56}{81}$, $\lambda_{2,\mathrm{fast}}(r) < 0$. -/
theorem lambda2Fast_neg_of_mem_Ioo {τ r : ℝ} (hτ : 0 < τ) (hr0 : 0 < r) (hr1 : r < 56 / 81) :
    lambda2Fast τ r < 0 := by
  rw [lambda2Fast_def]
  exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by linarith) hτ)
    (mul_pos (mul_pos (by norm_num) (by linarith)) hr0)

/-- For $\tau > 0$ and $r < 0$, $\lambda_{2,\mathrm{fast}}(r) > 0$. -/
theorem lambda2Fast_pos_of_neg {τ r : ℝ} (hτ : 0 < τ) (hr : r < 0) :
    0 < lambda2Fast τ r := by
  rw [lambda2Fast_def]
  exact div_pos_of_neg_of_neg (mul_neg_of_neg_of_pos (by linarith) hτ)
    (mul_neg_of_pos_of_neg (mul_pos (by norm_num) (by linarith)) hr)

/-- At the critical value $r = 56 / 81$, $\lambda_{2,\mathrm{fast}}$ vanishes identically. -/
theorem lambda2Fast_at_critical (τ : ℝ) : lambda2Fast τ (56 / 81) = 0 := by
  rw [lambda2Fast_def]; norm_num

/-- For $\tau > 0$ and $r > 0$, $\lambda_{2,\mathrm{shear,fast}}(r) < 0$. -/
theorem lambda2ShearFast_neg_of_pos {τ r : ℝ} (hτ : 0 < τ) (hr : 0 < r) :
    lambda2ShearFast τ r < 0 := by
  rw [lambda2ShearFast_def]
  exact div_neg_of_neg_of_pos (by linarith) (by linarith)

/-- For $\tau > 0$ and $r < 0$, $\lambda_{2,\mathrm{shear,fast}}(r) > 0$. -/
theorem lambda2ShearFast_pos_of_neg {τ r : ℝ} (hτ : 0 < τ) (hr : r < 0) :
    0 < lambda2ShearFast τ r := by
  rw [lambda2ShearFast_def]
  exact div_pos_of_neg_of_neg (by linarith) (by linarith)

/-! ### 3. Implicit Function Helpers and Second-Order Expansion Machinery -/

private lemma isInvertible_inr_of_hasFDerivAt {F : ℝ × ℂ → ℂ} {w₀ a b : ℂ}
    (hD : HasFDerivAt F
      (a • (Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℂ)) +
        b • (ContinuousLinearMap.snd ℝ ℝ ℂ)) (0, w₀))
    (hb : b ≠ 0) :
    (fderiv ℝ F (0, w₀) ∘L ContinuousLinearMap.inr ℝ ℝ ℂ).IsInvertible := by
  let e : ℂ ≃L[ℝ] ℂ :=
    { toLinearEquiv :=
        { toFun := fun z ↦ b * z
          invFun := fun z ↦ b⁻¹ * z
          map_add' := fun x y ↦ mul_add b x y
          map_smul' := fun c x ↦ by simp only [Complex.real_smul, RingHom.id_apply]; ring
          left_inv := fun z ↦ by
            change b⁻¹ * (b * z) = z; rw [← mul_assoc, inv_mul_cancel₀ hb, one_mul]
          right_inv := fun z ↦ by
            change b * (b⁻¹ * z) = z; rw [← mul_assoc, mul_inv_cancel₀ hb, one_mul] }
      continuous_toFun := continuous_const.mul continuous_id
      continuous_invFun := continuous_const.mul continuous_id }
  refine ⟨e, ?_⟩
  rw [hD.fderiv]
  apply ContinuousLinearMap.ext; intro z
  simp [e]

private lemma eventually_im_zero_of_conj_symm {F : ℝ × ℂ → ℂ} {w : ℝ → ℂ} {w₀ : ℂ}
    (hconj : ∀ t w', F (t, starRingEnd ℂ w') = starRingEnd ℂ (F (t, w')))
    (hw0_im : w₀.im = 0) (hw_cont : ContinuousAt w 0) (hw_self : w 0 = w₀)
    (hF_ev : ∀ᶠ t in 𝓝 (0 : ℝ), F (t, w t) = 0)
    (huniq : ∀ᶠ v in 𝓝 ((0 : ℝ), w₀), F v = 0 ↔ w v.1 = v.2) :
    ∀ᶠ t in 𝓝 (0 : ℝ), (w t).im = 0 := by
  have hw0_conj : starRingEnd ℂ w₀ = w₀ := Complex.conj_eq_iff_im.mpr hw0_im
  have hc : Tendsto (fun t : ℝ ↦ starRingEnd ℂ (w t)) (𝓝 (0 : ℝ)) (𝓝 w₀) := by
    have h1 := (Complex.conjCLE.continuous.continuousAt.comp hw_cont).tendsto
    have h2 : (Complex.conjCLE ∘ w) 0 = w₀ := by simp [hw_self, hw0_conj]
    rw [h2] at h1
    exact h1
  filter_upwards [hF_ev, (tendsto_id.prodMk_nhds hc).eventually huniq] with t ht hiff
  dsimp only [id] at hiff
  exact Complex.conj_eq_iff_im.mp (hiff.mp (by rw [hconj, ht, map_zero])).symm

private lemma eventually_even_of_neg_t_symm {F : ℝ × ℂ → ℂ} {w : ℝ → ℂ} {w₀ : ℂ}
    (heven : ∀ t w', F (-t, w') = F (t, w'))
    (hw_cont : ContinuousAt w 0) (hw_self : w 0 = w₀)
    (hF_ev : ∀ᶠ t in 𝓝 (0 : ℝ), F (t, w t) = 0)
    (huniq : ∀ᶠ v in 𝓝 ((0 : ℝ), w₀), F v = 0 ↔ w v.1 = v.2) :
    ∀ᶠ t in 𝓝 (0 : ℝ), w (-t) = w t := by
  have htend_neg : Tendsto (fun t : ℝ ↦ -t) (𝓝 (0 : ℝ)) (𝓝 (0 : ℝ)) := by
    simpa using (continuous_neg.continuousAt (x := (0 : ℝ))).tendsto
  have hc : Tendsto (fun t : ℝ ↦ w (-t)) (𝓝 (0 : ℝ)) (𝓝 w₀) :=
    (hw_self ▸ hw_cont.tendsto).comp htend_neg
  filter_upwards [htend_neg.eventually hF_ev, (tendsto_id.prodMk_nhds hc).eventually huniq] with
    t ht hiff
  dsimp only [id] at hiff
  exact (hiff.mp (by rw [← heven, ht])).symm

private lemma tendsto_real_sub_div_sq_of_contDiffAt {f : ℝ → ℝ}
    (hf : ContDiffAt ℝ 2 f 0) (hf'0 : deriv f 0 = 0) :
    Tendsto (fun t : ℝ ↦ (f t - f 0) / t ^ 2) (𝓝[≠] (0 : ℝ)) (𝓝 (deriv (deriv f) 0 / 2)) := by
  have hdiff_nhds : ∀ᶠ x in 𝓝 (0 : ℝ), DifferentiableAt ℝ f x := by
    filter_upwards [hf.eventually (by simp)] with x hx
    exact hx.differentiableAt (by simp)
  have hderiv_at : HasDerivAt (deriv f) (deriv (deriv f) 0) 0 :=
    ((hf.derivWithin (m := 1) (by norm_num)).differentiableAt (by simp)).hasDerivAt
  have hslope : Tendsto (fun t : ℝ ↦ deriv f t / (2 * t)) (𝓝[≠] (0 : ℝ))
      (𝓝 (deriv (deriv f) 0 / 2)) := by
    have hhalf := hderiv_at.tendsto_slope_zero.const_mul (2 : ℝ)⁻¹
    have hhalf' : Tendsto (fun t : ℝ ↦ (t - 0)⁻¹ * (deriv f t - deriv f 0) * (2 : ℝ)⁻¹)
        (𝓝[≠] (0 : ℝ)) (𝓝 (deriv (deriv f) 0 / 2)) := by
      simpa [div_eq_mul_inv, mul_comm] using hhalf
    refine hhalf'.congr' ?_
    filter_upwards [eventually_mem_nhdsWithin] with t (ht : t ≠ 0)
    simp only [hf'0, sub_zero]
    field_simp [ht]
  have hf_sub : Tendsto (fun t : ℝ ↦ f t - f 0) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
    simpa only [sub_self] using
      (hf.continuousAt.tendsto.sub (tendsto_const_nhds (x := f 0))).mono_left nhdsWithin_le_nhds
  have hg_sq : Tendsto (fun t : ℝ ↦ t ^ 2) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
    have hc : ContinuousAt (fun t : ℝ ↦ t ^ 2) 0 := by fun_prop
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  refine HasDerivAt.lhopital_zero_nhdsNE
    (f := fun t : ℝ ↦ f t - f 0) (g := fun t : ℝ ↦ t ^ 2)
    (f' := deriv f) (g' := fun t : ℝ ↦ 2 * t) ?_ ?_ ?_ hf_sub hg_sq hslope
  · filter_upwards [nhdsWithin_le_nhds hdiff_nhds] with t ht
    exact ht.hasDerivAt.sub_const (f 0)
  · exact Filter.Eventually.of_forall fun t ↦ by simpa using hasDerivAt_pow 2 t
  · filter_upwards [eventually_mem_nhdsWithin] with t (ht : t ≠ 0)
    exact mul_ne_zero two_ne_zero ht

private lemma tendsto_complex_sub_div_sq_of_contDiffAt {w : ℝ → ℂ}
    (hw : ContDiffAt ℝ ∞ w 0) (hw'0 : deriv w 0 = 0) :
    Tendsto (fun t : ℝ ↦ (w t - w 0) / (t : ℂ) ^ 2) (𝓝[≠] (0 : ℝ))
      (𝓝 (deriv (deriv w) 0 / 2)) := by
  have hw2 : ContDiffAt ℝ 2 w 0 := hw.of_le (by simp)
  have hdiff_ev : ∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ w t := by
    filter_upwards [hw2.eventually (by simp)] with t ht
    exact ht.differentiableAt (by simp)
  have hre_d : ∀ᶠ t in 𝓝 (0 : ℝ), deriv (fun s : ℝ ↦ (w s).re) t = (deriv w t).re :=
    hdiff_ev.mono fun t ht ↦ (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t ht.hasDerivAt).deriv
  have him_d : ∀ᶠ t in 𝓝 (0 : ℝ), deriv (fun s : ℝ ↦ (w s).im) t = (deriv w t).im :=
    hdiff_ev.mono fun t ht ↦ (Complex.imCLM.hasFDerivAt.comp_hasDerivAt t ht.hasDerivAt).deriv
  have hdw_diff : DifferentiableAt ℝ (deriv w) 0 :=
    ((hw2.derivWithin (m := 1) (by norm_num)).differentiableAt (by simp))
  have hre_c : ContDiffAt ℝ 2 (fun s : ℝ ↦ (w s).re) 0 :=
    Complex.reCLM.contDiff.contDiffAt.comp 0 hw2
  have him_c : ContDiffAt ℝ 2 (fun s : ℝ ↦ (w s).im) 0 :=
    Complex.imCLM.contDiff.contDiffAt.comp 0 hw2
  have ht_re := tendsto_real_sub_div_sq_of_contDiffAt hre_c (by rw [hre_d.self_of_nhds, hw'0]; rfl)
  have ht_im := tendsto_real_sub_div_sq_of_contDiffAt him_c (by rw [him_d.self_of_nhds, hw'0]; rfl)
  have hre0 : deriv (deriv fun s : ℝ ↦ (w s).re) 0 = (deriv (deriv w) 0).re := by
    rw [Filter.EventuallyEq.deriv_eq hre_d]
    exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 hdw_diff.hasDerivAt).deriv
  have him0 : deriv (deriv fun s : ℝ ↦ (w s).im) 0 = (deriv (deriv w) 0).im := by
    rw [Filter.EventuallyEq.deriv_eq him_d]
    exact (Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 hdw_diff.hasDerivAt).deriv
  rw [hre0] at ht_re
  rw [him0] at ht_im
  have hcomb := (Complex.continuous_ofReal.continuousAt.tendsto.comp ht_re).add
    ((Complex.continuous_ofReal.continuousAt.tendsto.comp ht_im).mul_const Complex.I)
  have hlim : (((deriv (deriv w) 0).re / 2 : ℝ) : ℂ) +
      (((deriv (deriv w) 0).im / 2 : ℝ) : ℂ) * Complex.I = deriv (deriv w) 0 / 2 := by
    apply Complex.ext <;> simp
  rw [hlim] at hcomb
  refine hcomb.congr fun t ↦ ?_
  simp only [Function.comp_apply, Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_pow]
  rw [← mul_div_right_comm, ← add_div]
  congr 1
  apply Complex.ext <;> simp

private lemma second_order_of_even_decomp {w : ℝ → ℂ} {g₀ g₂ : ℂ → ℂ} {rem : ℝ × ℂ → ℂ}
    {w₀ b : ℂ} (hw : ContDiffAt ℝ ∞ w 0) (hw0 : w 0 = w₀) (hw'0 : deriv w 0 = 0)
    (hg₀0 : g₀ w₀ = 0) (hg₀' : HasDerivAt g₀ b w₀) (hb : b ≠ 0)
    (hg₂ : ContinuousAt g₂ w₀) (hrem : ContinuousAt rem (0, w₀))
    (hzero : ∀ᶠ t in 𝓝 (0 : ℝ),
      g₀ (w t) + (t : ℂ) ^ 2 * g₂ (w t) + (t : ℂ) ^ 4 * rem (t, w t) = 0) :
    Tendsto (fun t : ℝ ↦ (w t - w₀) / (t : ℂ) ^ 2) (𝓝[≠] (0 : ℝ)) (𝓝 (-g₂ w₀ / b)) ∧
      deriv (deriv w) 0 = -2 * g₂ w₀ / b := by
  have htend_q : Tendsto (fun t : ℝ ↦ (w t - w₀) / (t : ℂ) ^ 2) (𝓝[≠] (0 : ℝ))
      (𝓝 (deriv (deriv w) 0 / 2)) := by
    simpa [hw0] using tendsto_complex_sub_div_sq_of_contDiffAt hw hw'0
  set L : ℂ := deriv (deriv w) 0 / 2
  have hw_tend : Tendsto w (𝓝[≠] (0 : ℝ)) (𝓝 w₀) :=
    (hw0 ▸ hw.continuousAt.tendsto).mono_left nhdsWithin_le_nhds
  have hO_w : (fun t : ℝ ↦ w t - w₀) =O[𝓝[≠] (0 : ℝ)] (fun t : ℝ ↦ (t : ℂ) ^ 2) := by
    refine Asymptotics.IsBigO.of_bound (‖L‖ + 1) ?_
    filter_upwards [htend_q.norm.eventually (gt_mem_nhds (lt_add_one ‖L‖)),
      eventually_mem_nhdsWithin] with t ht (ht0 : t ≠ 0)
    have ht2 : 0 < ‖(t : ℂ) ^ 2‖ := by
      rw [norm_pow, Complex.norm_real, Real.norm_eq_abs]; positivity
    rw [norm_div] at ht
    exact (div_le_iff₀ ht2).mp ht.le
  have ho_g₀ : (fun t : ℝ ↦ g₀ (w t) - b * (w t - w₀)) =o[𝓝[≠] (0 : ℝ)]
      (fun t : ℝ ↦ (t : ℂ) ^ 2) := by
    have h1 : (fun t : ℝ ↦ g₀ (w t) - g₀ w₀ - (w t - w₀) • b) =o[𝓝[≠] (0 : ℝ)]
        (fun t : ℝ ↦ w t - w₀) := hg₀'.isLittleO.comp_tendsto hw_tend
    have h2 : (fun t : ℝ ↦ g₀ (w t) - g₀ w₀ - (w t - w₀) • b) =
        fun t : ℝ ↦ g₀ (w t) - b * (w t - w₀) := by
      ext t; simp [hg₀0, mul_comm]
    rw [h2] at h1
    exact h1.trans_isBigO hO_w
  have htend_g₀ : Tendsto (fun t : ℝ ↦ g₀ (w t) / (t : ℂ) ^ 2) (𝓝[≠] (0 : ℝ)) (𝓝 (b * L)) := by
    have hadd := ho_g₀.tendsto_div_nhds_zero.add (htend_q.const_mul b)
    rw [zero_add] at hadd
    exact hadd.congr fun t ↦ by ring
  have htend_rem : Tendsto (fun t : ℝ ↦ (t : ℂ) ^ 2 * rem (t, w t)) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
    have ht2 : Tendsto (fun t : ℝ ↦ (t : ℂ) ^ 2) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
      have hc : ContinuousAt (fun t : ℝ ↦ (t : ℂ) ^ 2) 0 := by fun_prop
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    simpa using ht2.mul (hrem.tendsto.comp
      ((tendsto_id.mono_left nhdsWithin_le_nhds).prodMk_nhds hw_tend))
  have htend_sum := (htend_g₀.add (hg₂.tendsto.comp hw_tend)).add htend_rem
  have hev_zero : ∀ᶠ t in 𝓝[≠] (0 : ℝ),
      g₀ (w t) / (t : ℂ) ^ 2 + g₂ (w t) + (t : ℂ) ^ 2 * rem (t, w t) = 0 := by
    filter_upwards [nhdsWithin_le_nhds hzero, eventually_mem_nhdsWithin] with t ht (ht0 : t ≠ 0)
    have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht0
    have hdiv := congrArg (· / (t : ℂ) ^ 2) ht
    simp only [zero_div] at hdiv
    rw [← hdiv]; field_simp [htC]
  have hlim_zero : b * L + g₂ w₀ + 0 = 0 :=
    tendsto_nhds_unique htend_sum (tendsto_const_nhds.congr' (hev_zero.mono fun _ h ↦ h.symm))
  have hL : L = -g₂ w₀ / b := by field_simp [hb]; linear_combination hlim_zero
  refine ⟨hL ▸ htend_q, ?_⟩
  change deriv (deriv w) 0 / 2 = -g₂ w₀ / b at hL
  field_simp [hb] at hL ⊢; linear_combination hL

/-! ### 4. Smooth ($C^\infty$) Low-Wavenumber Hydrodynamic & Secondary Branches (`Modes_1`) -/

private lemma isOpen_re_pos_local : IsOpen {p : ℝ × ℂ | 0 < p.2.re} :=
  isOpen_lt continuous_const (Complex.continuous_re.comp continuous_snd)

private def shearRem4 (r : ℝ) (p : ℝ × ℂ) : ℂ :=
  (3 * (r : ℂ) * p.2 + 41 * (r : ℂ) - 30 * p.2) / (10 * p.2 ^ 6) +
  (p.1 : ℂ) ^ 2 * 3 * (45 * (r : ℂ) * p.2 - 96 * (r : ℂ) + 50 * p.2) / (10 * p.2 ^ 8) +
  (p.1 : ℂ) ^ 4 * 156 * (r : ℂ) / (5 * p.2 ^ 10) -
  (p.1 : ℂ) ^ 6 * 72 * (r : ℂ) / p.2 ^ 12 +
  (p.1 : ℂ) ^ 8 * 180 * (r : ℂ) / p.2 ^ 14 +
  smoothLaplaceRem4 p.1 p.2 * (scaledSigmaPoly1 r p.1 p.2 + (-8 * (r : ℂ)) *
    (2 * asympPoly4 p.1 p.2 * (p.1 : ℂ) ^ 4 + (p.1 : ℂ) ^ 12 * smoothLaplaceRem4 p.1 p.2)) / 10

private def diffAcRem4 (r : ℝ) (p : ℝ × ℂ) : ℂ :=
  -(765 * (r : ℂ) * p.2 ^ 3 - 2919 * (r : ℂ) * p.2 ^ 2 + 3333 * (r : ℂ) * p.2 - 1179 * (r : ℂ) +
      495 * p.2 ^ 3 - 955 * p.2 ^ 2 + 435 * p.2) / (15 * p.2 ^ 8) -
  (p.1 : ℂ) ^ 2 * (861 * (r : ℂ) * p.2 ^ 3 - 1787 * (r : ℂ) * p.2 ^ 2 + 1253 * (r : ℂ) * p.2 -
      327 * (r : ℂ) - 510 * p.2 ^ 3 + 1010 * p.2 ^ 2 - 472 * p.2) / (2 * p.2 ^ 10) -
  (p.1 : ℂ) ^ 4 * (2457 * (r : ℂ) * p.2 ^ 3 - 6565 * (r : ℂ) * p.2 ^ 2 + 6304 * (r : ℂ) * p.2 -
      2196 * (r : ℂ) + 1645 * p.2 ^ 3 - 3252 * p.2 ^ 2 + 1345 * p.2) / (2 * p.2 ^ 12) -
  (p.1 : ℂ) ^ 6 * (10716 * (r : ℂ) * p.2 ^ 2 - 17772 * (r : ℂ) * p.2 + 7056 * (r : ℂ) -
      3465 * p.2 ^ 3 + 6580 * p.2 ^ 2 - 3660 * p.2) / (2 * p.2 ^ 14) +
  (p.1 : ℂ) ^ 8 * 30 * (721 * (r : ℂ) * p.2 ^ 2 - 1246 * (r : ℂ) * p.2 + 525 * (r : ℂ) +
      257 * p.2 ^ 2 - 196 * p.2) / p.2 ^ 16 -
  (p.1 : ℂ) ^ 10 * 210 * (503 * (r : ℂ) * p.2 ^ 2 - 881 * (r : ℂ) * p.2 + 378 * (r : ℂ) +
      153 * p.2 ^ 2 - 125 * p.2) / p.2 ^ 18 +
  (p.1 : ℂ) ^ 12 * 210 * (2331 * (r : ℂ) * p.2 ^ 2 - 4032 * (r : ℂ) * p.2 + 1701 * (r : ℂ) +
      755 * p.2 ^ 2 - 630 * p.2) / p.2 ^ 20 -
  (p.1 : ℂ) ^ 14 * 66150 * (9 * (r : ℂ) * p.2 - 9 * (r : ℂ) + 11 * p.2 - 9) / p.2 ^ 21 +
  (p.1 : ℂ) ^ 16 * 595350 / p.2 ^ 22 +
  (p.1 : ℂ) ^ 2 * smoothLaplaceRem6 p.1 p.2 * (scaledSigmaPoly4 r p.1 p.2 +
    scaledSigmaPoly5 r p.1 p.2 * (2 * asympPoly6 p.1 p.2 * (p.1 : ℂ) ^ 2 +
      (p.1 : ℂ) ^ 14 * smoothLaplaceRem6 p.1 p.2)) / 30

private lemma smoothSigmaShearPos_eq_decomp (r t : ℝ) (w : ℂ) :
    smoothSigmaShearPos r t w =
      (-((r : ℂ) - w) * (w - 1) / w ^ 2) +
        (t : ℂ) ^ 2 * ((9 * (r : ℂ) * w - 14 * (r : ℂ) + 5 * w) / (5 * w ^ 4)) +
        (t : ℂ) ^ 4 * shearRem4 r (t, w) := by
  rw [smoothSigmaShearPos_def, smoothSigmaShearWithRem_def, shearAsympPoly_def]
  dsimp only [shearRem4]; ring

private lemma smoothSigmaDiffAcPos_eq_decomp (r t : ℝ) (w : ℂ) :
    smoothSigmaDiffAcPos r t w =
      (-((r : ℂ) - w) * (w - 1) ^ 3 / w ^ 4) +
        (t : ℂ) ^ 2 * ((w - 1) * (81 * (r : ℂ) * w ^ 2 - 232 * (r : ℂ) * w + 126 * (r : ℂ) +
          95 * w ^ 2 - 70 * w) / (15 * w ^ 6)) +
        (t : ℂ) ^ 4 * diffAcRem4 r (t, w) := by
  rw [smoothSigmaDiffAcPos_def, smoothSigmaDiffAcWithRem_def, diffAcAsympPoly_def,
    diffAcAsympTailDivT3_def]
  dsimp only [diffAcRem4]; ring

private lemma continuousAt_shearRem4 (r : ℝ) {w₀ : ℂ} (hw₀ : 0 < w₀.re) :
    ContinuousAt (shearRem4 r) (0, w₀) := by
  have hwne : w₀ ≠ 0 := fun h ↦ hw₀.ne' (by simp [h])
  have hrem4 : ContinuousAt (fun p : ℝ × ℂ ↦ smoothLaplaceRem4 p.1 p.2) (0, w₀) :=
    (contDiffOn_smoothLaplaceRem4.contDiffAt (isOpen_re_pos_local.mem_nhds hw₀)).continuousAt
  change ContinuousAt (fun p : ℝ × ℂ ↦ shearRem4 r p) (0, w₀)
  simp only [shearRem4, scaledSigmaPoly1_def, scaledSigmaPoly1Real_def, asympPoly4_def,
    asympPoly4Real_def, div_eq_mul_inv, ← Complex.ofRealCLM_apply]
  fun_prop (disch := simp [hwne])

private lemma continuousAt_diffAcRem4 (r : ℝ) {w₀ : ℂ} (hw₀ : 0 < w₀.re) :
    ContinuousAt (diffAcRem4 r) (0, w₀) := by
  have hwne : w₀ ≠ 0 := fun h ↦ hw₀.ne' (by simp [h])
  have hrem6 : ContinuousAt (fun p : ℝ × ℂ ↦ smoothLaplaceRem6 p.1 p.2) (0, w₀) :=
    (contDiffOn_smoothLaplaceRem6.contDiffAt (isOpen_re_pos_local.mem_nhds hw₀)).continuousAt
  change ContinuousAt (fun p : ℝ × ℂ ↦ diffAcRem4 r p) (0, w₀)
  simp only [diffAcRem4, scaledSigmaPoly4_def, scaledSigmaPoly4Real_def, scaledSigmaPoly5_def,
    asympPoly6_def, asympPoly6Real_def, asympPoly4Real_def, div_eq_mul_inv,
    ← Complex.ofRealCLM_apply]
  fun_prop (disch := simp [hwne])

private lemma shear_g0_hasDerivAt (r : ℝ) {w₀ : ℂ} (hw₀ : w₀ ≠ 0) :
    HasDerivAt (fun w : ℂ ↦ -((r : ℂ) - w) * (w - 1) / w ^ 2)
      (((r : ℂ) * w₀ - 2 * (r : ℂ) + w₀) / w₀ ^ 3) w₀ := by
  have hnum : HasDerivAt (fun w : ℂ ↦ -((r : ℂ) - w) * (w - 1))
      (1 * (w₀ - 1) + -((r : ℂ) - w₀) * 1) w₀ :=
    (((hasDerivAt_id' w₀).const_sub (r : ℂ)).fun_neg.fun_mul
      ((hasDerivAt_id' w₀).sub_const 1)).congr_deriv (by ring)
  have hden : HasDerivAt (fun w : ℂ ↦ w ^ 2) (2 * w₀) w₀ := by
    simpa using (hasDerivAt_id' w₀).fun_pow 2
  refine (hnum.fun_div hden (pow_ne_zero 2 hw₀)).congr_deriv ?_
  field_simp [hw₀]; ring

private lemma diffAc_g0_hasDerivAt (r : ℝ) {w₀ : ℂ} (hw₀ : w₀ ≠ 0) :
    HasDerivAt (fun w : ℂ ↦ -((r : ℂ) - w) * (w - 1) ^ 3 / w ^ 4)
      ((w₀ - 1) ^ 2 * ((r : ℂ) * w₀ - 4 * (r : ℂ) + 3 * w₀) / w₀ ^ 5) w₀ := by
  have hsub3 : HasDerivAt (fun w : ℂ ↦ (w - 1) ^ 3) (3 * (w₀ - 1) ^ 2) w₀ := by
    simpa using ((hasDerivAt_id' w₀).sub_const 1).fun_pow 3
  have hnum : HasDerivAt (fun w : ℂ ↦ -((r : ℂ) - w) * (w - 1) ^ 3)
      (1 * (w₀ - 1) ^ 3 + -((r : ℂ) - w₀) * (3 * (w₀ - 1) ^ 2)) w₀ :=
    (((hasDerivAt_id' w₀).const_sub (r : ℂ)).fun_neg.fun_mul hsub3).congr_deriv (by ring)
  have hden : HasDerivAt (fun w : ℂ ↦ w ^ 4) (4 * w₀ ^ 3) w₀ := by
    simpa using (hasDerivAt_id' w₀).fun_pow 4
  refine (hnum.fun_div hden (pow_ne_zero 4 hw₀)).congr_deriv ?_
  field_simp [hw₀]; ring

/-! #### 4.1 Primary Shear Branch (`shear_1`) -/

private lemma primaryShear_cd (r : ℝ) :
    ContDiffAt ℝ ∞ (fun p : ℝ × ℂ ↦ smoothSigmaShearPos r p.1 p.2) (0, (1 : ℂ)) :=
  (contDiffOn_smoothSigmaShearPos r).contDiffAt (isOpen_re_pos_local.mem_nhds (by simp))

private lemma primaryShear_hasFDerivAt (r : ℝ) :
    HasFDerivAt (fun p : ℝ × ℂ ↦ smoothSigmaShearPos r p.1 p.2)
      ((0 : ℂ) • (Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℂ)) +
        (1 - (r : ℂ)) • (ContinuousLinearMap.snd ℝ ℝ ℂ)) (0, (1 : ℂ)) := by
  convert hasFDerivAt_smoothSigmaShearPos_zero r (w₀ := (1 : ℂ)) (by simp) using 1
  apply ContinuousLinearMap.ext; rintro ⟨x, y⟩
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.coe_comp, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    Function.comp_apply, Complex.ofRealCLM_apply, smul_eq_mul, zero_mul, zero_add]
  ring

private lemma primaryShear_inv {r : ℝ} (hr : r ≠ 1) :
    (fderiv ℝ (fun p : ℝ × ℂ ↦ smoothSigmaShearPos r p.1 p.2) (0, (1 : ℂ)) ∘L
      ContinuousLinearMap.inr ℝ ℝ ℂ).IsInvertible :=
  isInvertible_inr_of_hasFDerivAt (primaryShear_hasFDerivAt r)
    (sub_ne_zero.mpr (Ne.symm (by exact_mod_cast hr)))

/-- Smooth primary shear branch $t \mapsto w_{\mathrm{shear},1}(r, t)$ with $w_{\mathrm{shear},1}(r,
0) = 1$, defined via the implicit function theorem for $r \neq 1$. -/
def primaryShearW (r : ℝ) : ℝ → ℂ :=
  if hr : r ≠ 1 then (primaryShear_cd r).implicitFunction (by simp) (primaryShear_inv hr)
  else fun _ ↦ 1

/-- Value at $t = 0$ of the primary shear branch: $w_{\mathrm{shear},1}(r, 0) = 1$. -/
@[simp]
theorem primaryShearW_zero (r : ℝ) : primaryShearW r 0 = 1 := by
  unfold primaryShearW
  split_ifs with hr
  · exact (primaryShear_cd r).implicitFunction_apply_self (by simp) (primaryShear_inv hr)
  · rfl

/-- The primary shear branch is $C^\infty$ at $t = 0$ for $r \neq 1$. -/
theorem contDiffAt_primaryShearW_zero {r : ℝ} (hr : r ≠ 1) :
    ContDiffAt ℝ ∞ (primaryShearW r) 0 := by
  unfold primaryShearW; rw [dite_eq_left_of_eq_true (eq_true hr)]
  exact (primaryShear_cd r).contDiffAt_implicitFunction (by simp) (primaryShear_inv hr)

/-- The primary shear branch solves `smoothSigmaShearPos r t (primaryShearW r t) = 0` near $0$. -/
theorem eventually_smoothSigmaShearPos_primaryShearW {r : ℝ} (hr : r ≠ 1) :
    ∀ᶠ t in 𝓝 (0 : ℝ), smoothSigmaShearPos r t (primaryShearW r t) = 0 := by
  unfold primaryShearW; rw [dite_eq_left_of_eq_true (eq_true hr)]
  have h0 : smoothSigmaShearPos r 0 1 = 0 := by
    rw [smoothSigmaShearPos_def, smoothSigmaShearWithRem_at_zero]; simp
  simpa [h0] using (primaryShear_cd r).eventually_apply_implicitFunction (by simp)
    (primaryShear_inv hr)

/-- The primary shear branch is real-valued near $t = 0$. -/
theorem eventually_im_primaryShearW_zero {r : ℝ} (hr : r ≠ 1) :
    ∀ᶠ t in 𝓝 (0 : ℝ), (primaryShearW r t).im = 0 := by
  have h0 : smoothSigmaShearPos r 0 1 = 0 := by
    rw [smoothSigmaShearPos_def, smoothSigmaShearWithRem_at_zero]; simp
  have huniq : ∀ᶠ v in 𝓝 ((0 : ℝ), (1 : ℂ)),
      smoothSigmaShearPos r v.1 v.2 = 0 ↔ primaryShearW r v.1 = v.2 := by
    unfold primaryShearW; rw [dite_eq_left_of_eq_true (eq_true hr)]
    simpa [h0] using (primaryShear_cd r).eventually_apply_eq_iff_implicitFunction (by simp)
      (primaryShear_inv hr)
  exact eventually_im_zero_of_conj_symm (smoothSigmaShearPos_conj r) Complex.one_im
    (contDiffAt_primaryShearW_zero hr).continuousAt (primaryShearW_zero r)
    (eventually_smoothSigmaShearPos_primaryShearW hr) huniq

/-- The primary shear branch is even in $t$ near $t = 0$. -/
theorem eventually_primaryShearW_even {r : ℝ} (hr : r ≠ 1) :
    ∀ᶠ t in 𝓝 (0 : ℝ), primaryShearW r (-t) = primaryShearW r t := by
  have h0 : smoothSigmaShearPos r 0 1 = 0 := by
    rw [smoothSigmaShearPos_def, smoothSigmaShearWithRem_at_zero]; simp
  have huniq : ∀ᶠ v in 𝓝 ((0 : ℝ), (1 : ℂ)),
      smoothSigmaShearPos r v.1 v.2 = 0 ↔ primaryShearW r v.1 = v.2 := by
    unfold primaryShearW; rw [dite_eq_left_of_eq_true (eq_true hr)]
    simpa [h0] using (primaryShear_cd r).eventually_apply_eq_iff_implicitFunction (by simp)
      (primaryShear_inv hr)
  exact eventually_even_of_neg_t_symm (smoothSigmaShearPos_neg_t r)
    (contDiffAt_primaryShearW_zero hr).continuousAt (primaryShearW_zero r)
    (eventually_smoothSigmaShearPos_primaryShearW hr) huniq

/-- First derivative of the primary shear branch vanishes at $t = 0$. -/
theorem hasDerivAt_primaryShearW_zero {r : ℝ} (hr : r ≠ 1) :
    HasDerivAt (primaryShearW r) 0 0 := by
  have hd := ((contDiffAt_primaryShearW_zero hr).differentiableAt (by simp)).hasDerivAt
  have hb : (1 : ℂ) - (r : ℂ) ≠ 0 := sub_ne_zero.mpr (Ne.symm (by exact_mod_cast hr))
  have hval := hasDerivAt_of_implicit_zero (primaryShear_hasFDerivAt r) hb hd
    (primaryShearW_zero r) (eventually_smoothSigmaShearPos_primaryShearW hr)
  simpa [hval] using hd

/-- Exact second-order expansion $w_{\mathrm{shear},1}(r, t) = 1 - t^2 + o(t^2)$ and second
derivative $w_{\mathrm{shear},1}''(r, 0) = -2$. -/
theorem primaryShearW_second_order {r : ℝ} (hr : r ≠ 1) :
    Tendsto (fun t : ℝ ↦ (primaryShearW r t - 1) / (t : ℂ) ^ 2) (𝓝[≠] (0 : ℝ)) (𝓝 (-1 : ℂ)) ∧
      deriv (deriv (primaryShearW r)) 0 = -2 := by
  have hb : (1 : ℂ) - (r : ℂ) ≠ 0 := sub_ne_zero.mpr (Ne.symm (by exact_mod_cast hr))
  have hg₀' : HasDerivAt (fun w : ℂ ↦ -((r : ℂ) - w) * (w - 1) / w ^ 2) (1 - (r : ℂ)) 1 := by
    convert shear_g0_hasDerivAt r one_ne_zero using 1; ring
  have hg₂ : ContinuousAt
      (fun w : ℂ ↦ (9 * (r : ℂ) * w - 14 * (r : ℂ) + 5 * w) / (5 * w ^ 4)) 1 := by
    fun_prop (disch := norm_num)
  have hres := second_order_of_even_decomp (contDiffAt_primaryShearW_zero hr)
    (primaryShearW_zero r) (hasDerivAt_primaryShearW_zero hr).deriv (by simp) hg₀' hb hg₂
    (continuousAt_shearRem4 r (by simp))
    ((eventually_smoothSigmaShearPos_primaryShearW hr).mono fun t ht ↦ by
      rw [← smoothSigmaShearPos_eq_decomp]; exact ht)
  have h1 : -((9 * (r : ℂ) * 1 - 14 * (r : ℂ) + 5 * 1) / (5 * 1 ^ 4)) / (1 - (r : ℂ)) = -1 := by
    field_simp [hb]; ring
  have h2 : -2 * ((9 * (r : ℂ) * 1 - 14 * (r : ℂ) + 5 * 1) / (5 * 1 ^ 4)) / (1 - (r : ℂ)) = -2 := by
    field_simp [hb]; ring
  exact ⟨h1 ▸ hres.1, h2 ▸ hres.2⟩

/-! #### 4.2 Secondary Shear Branch (`shear_2`) -/

private lemma secondaryShear_cd {r : ℝ} (hr0 : 0 < r) :
    ContDiffAt ℝ ∞ (fun p : ℝ × ℂ ↦ smoothSigmaShearPos r p.1 p.2) (0, (r : ℂ)) :=
  (contDiffOn_smoothSigmaShearPos r).contDiffAt
    (isOpen_re_pos_local.mem_nhds (by simpa using hr0))

private lemma secondaryShear_hasFDerivAt {r : ℝ} (hr0 : 0 < r) :
    HasFDerivAt (fun p : ℝ × ℂ ↦ smoothSigmaShearPos r p.1 p.2)
      ((0 : ℂ) • (Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℂ)) +
        (((r : ℂ) - 1) / (r : ℂ) ^ 2) • (ContinuousLinearMap.snd ℝ ℝ ℂ)) (0, (r : ℂ)) := by
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr0.ne'
  convert hasFDerivAt_smoothSigmaShearPos_zero r (w₀ := (r : ℂ)) (by simpa using hr0) using 1
  apply ContinuousLinearMap.ext; rintro ⟨x, y⟩
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.coe_comp, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    Function.comp_apply, Complex.ofRealCLM_apply, smul_eq_mul, zero_mul, zero_add]
  field_simp [hrC]; ring

private lemma secondaryShear_inv {r : ℝ} (hr0 : 0 < r) (hr1 : r ≠ 1) :
    (fderiv ℝ (fun p : ℝ × ℂ ↦ smoothSigmaShearPos r p.1 p.2) (0, (r : ℂ)) ∘L
      ContinuousLinearMap.inr ℝ ℝ ℂ).IsInvertible :=
  isInvertible_inr_of_hasFDerivAt (secondaryShear_hasFDerivAt hr0)
    (div_ne_zero (sub_ne_zero.mpr (by exact_mod_cast hr1))
      (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hr0.ne')))

/-- Smooth secondary shear branch $t \mapsto w_{\mathrm{shear},2}(r, t)$ with
$w_{\mathrm{shear},2}(r, 0) = r$, defined for $0 < r$ and $r \neq 1$. -/
def secondaryShearW (r : ℝ) : ℝ → ℂ :=
  if h : 0 < r ∧ r ≠ 1 then
    (secondaryShear_cd h.1).implicitFunction (by simp) (secondaryShear_inv h.1 h.2)
  else fun _ ↦ (r : ℂ)

/-- Value at $t = 0$ of the secondary shear branch: $w_{\mathrm{shear},2}(r, 0) = r$. -/
@[simp]
theorem secondaryShearW_zero (r : ℝ) : secondaryShearW r 0 = (r : ℂ) := by
  unfold secondaryShearW
  split_ifs with h
  · exact (secondaryShear_cd h.1).implicitFunction_apply_self (by simp) (secondaryShear_inv h.1 h.2)
  · rfl

/-- The secondary shear branch is $C^\infty$ at $t = 0$ for $0 < r$ and $r \neq 1$. -/
theorem contDiffAt_secondaryShearW_zero {r : ℝ} (hr0 : 0 < r) (hr1 : r ≠ 1) :
    ContDiffAt ℝ ∞ (secondaryShearW r) 0 := by
  unfold secondaryShearW; rw [dite_eq_left_of_eq_true (eq_true ⟨hr0, hr1⟩)]
  exact (secondaryShear_cd hr0).contDiffAt_implicitFunction (by simp) (secondaryShear_inv hr0 hr1)

/-- The secondary shear branch solves `smoothSigmaShearPos r t (secondaryShearW r t) = 0` near $0$.
-/
theorem eventually_smoothSigmaShearPos_secondaryShearW {r : ℝ} (hr0 : 0 < r) (hr1 : r ≠ 1) :
    ∀ᶠ t in 𝓝 (0 : ℝ), smoothSigmaShearPos r t (secondaryShearW r t) = 0 := by
  unfold secondaryShearW; rw [dite_eq_left_of_eq_true (eq_true ⟨hr0, hr1⟩)]
  have h0 : smoothSigmaShearPos r 0 (r : ℂ) = 0 := by
    rw [smoothSigmaShearPos_def, smoothSigmaShearWithRem_at_zero]; simp
  simpa [h0] using (secondaryShear_cd hr0).eventually_apply_implicitFunction (by simp)
    (secondaryShear_inv hr0 hr1)

/-- The secondary shear branch is real-valued near $t = 0$. -/
theorem eventually_im_secondaryShearW_zero {r : ℝ} (hr0 : 0 < r) (hr1 : r ≠ 1) :
    ∀ᶠ t in 𝓝 (0 : ℝ), (secondaryShearW r t).im = 0 := by
  have h0 : smoothSigmaShearPos r 0 (r : ℂ) = 0 := by
    rw [smoothSigmaShearPos_def, smoothSigmaShearWithRem_at_zero]; simp
  have huniq : ∀ᶠ v in 𝓝 ((0 : ℝ), (r : ℂ)),
      smoothSigmaShearPos r v.1 v.2 = 0 ↔ secondaryShearW r v.1 = v.2 := by
    unfold secondaryShearW; rw [dite_eq_left_of_eq_true (eq_true ⟨hr0, hr1⟩)]
    simpa [h0] using (secondaryShear_cd hr0).eventually_apply_eq_iff_implicitFunction (by simp)
      (secondaryShear_inv hr0 hr1)
  exact eventually_im_zero_of_conj_symm (smoothSigmaShearPos_conj r) (Complex.ofReal_im r)
    (contDiffAt_secondaryShearW_zero hr0 hr1).continuousAt (secondaryShearW_zero r)
    (eventually_smoothSigmaShearPos_secondaryShearW hr0 hr1) huniq

/-- The secondary shear branch is even in $t$ near $t = 0$. -/
theorem eventually_secondaryShearW_even {r : ℝ} (hr0 : 0 < r) (hr1 : r ≠ 1) :
    ∀ᶠ t in 𝓝 (0 : ℝ), secondaryShearW r (-t) = secondaryShearW r t := by
  have h0 : smoothSigmaShearPos r 0 (r : ℂ) = 0 := by
    rw [smoothSigmaShearPos_def, smoothSigmaShearWithRem_at_zero]; simp
  have huniq : ∀ᶠ v in 𝓝 ((0 : ℝ), (r : ℂ)),
      smoothSigmaShearPos r v.1 v.2 = 0 ↔ secondaryShearW r v.1 = v.2 := by
    unfold secondaryShearW; rw [dite_eq_left_of_eq_true (eq_true ⟨hr0, hr1⟩)]
    simpa [h0] using (secondaryShear_cd hr0).eventually_apply_eq_iff_implicitFunction (by simp)
      (secondaryShear_inv hr0 hr1)
  exact eventually_even_of_neg_t_symm (smoothSigmaShearPos_neg_t r)
    (contDiffAt_secondaryShearW_zero hr0 hr1).continuousAt (secondaryShearW_zero r)
    (eventually_smoothSigmaShearPos_secondaryShearW hr0 hr1) huniq

/-- First derivative of the secondary shear branch vanishes at $t = 0$. -/
theorem hasDerivAt_secondaryShearW_zero {r : ℝ} (hr0 : 0 < r) (hr1 : r ≠ 1) :
    HasDerivAt (secondaryShearW r) 0 0 := by
  have hd := ((contDiffAt_secondaryShearW_zero hr0 hr1).differentiableAt (by simp)).hasDerivAt
  have hb : ((r : ℂ) - 1) / (r : ℂ) ^ 2 ≠ 0 :=
    div_ne_zero (sub_ne_zero.mpr (by exact_mod_cast hr1))
      (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hr0.ne'))
  have hval := hasDerivAt_of_implicit_zero (secondaryShear_hasFDerivAt hr0) hb hd
    (secondaryShearW_zero r) (eventually_smoothSigmaShearPos_secondaryShearW hr0 hr1)
  simpa [hval] using hd

/-- Exact second-order expansion $w_{\mathrm{shear},2}(r, t) = r - \frac{9}{5 r} t^2 + o(t^2)$
and second derivative $-\frac{18}{5 r}$. -/
theorem secondaryShearW_second_order {r : ℝ} (hr0 : 0 < r) (hr1 : r ≠ 1) :
    Tendsto (fun t : ℝ ↦ (secondaryShearW r t - (r : ℂ)) / (t : ℂ) ^ 2) (𝓝[≠] (0 : ℝ))
        (𝓝 (-(9 : ℂ) / (5 * (r : ℂ)))) ∧
      deriv (deriv (secondaryShearW r)) 0 = -(18 : ℂ) / (5 * (r : ℂ)) := by
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr0.ne'
  have hr1C : (r : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hr1)
  have hg₀' : HasDerivAt (fun w : ℂ ↦ -((r : ℂ) - w) * (w - 1) / w ^ 2)
      (((r : ℂ) - 1) / (r : ℂ) ^ 2) (r : ℂ) := by
    convert shear_g0_hasDerivAt r hrC using 1; field_simp [hrC]; ring
  have hg₂ : ContinuousAt
      (fun w : ℂ ↦ (9 * (r : ℂ) * w - 14 * (r : ℂ) + 5 * w) / (5 * w ^ 4)) (r : ℂ) := by
    fun_prop (disch := simp [hrC])
  have hres := second_order_of_even_decomp (contDiffAt_secondaryShearW_zero hr0 hr1)
    (secondaryShearW_zero r) (hasDerivAt_secondaryShearW_zero hr0 hr1).deriv (by simp) hg₀'
    (div_ne_zero hr1C (pow_ne_zero 2 hrC)) hg₂ (continuousAt_shearRem4 r (by simpa using hr0))
    ((eventually_smoothSigmaShearPos_secondaryShearW hr0 hr1).mono fun t ht ↦ by
      rw [← smoothSigmaShearPos_eq_decomp]; exact ht)
  have h1 : -((9 * (r : ℂ) * (r : ℂ) - 14 * (r : ℂ) + 5 * (r : ℂ)) / (5 * (r : ℂ) ^ 4)) /
      (((r : ℂ) - 1) / (r : ℂ) ^ 2) = -(9 : ℂ) / (5 * (r : ℂ)) := by
    field_simp [hrC, hr1C]; ring
  have h2 : -2 * ((9 * (r : ℂ) * (r : ℂ) - 14 * (r : ℂ) + 5 * (r : ℂ)) / (5 * (r : ℂ) ^ 4)) /
      (((r : ℂ) - 1) / (r : ℂ) ^ 2) = -(18 : ℂ) / (5 * (r : ℂ)) := by
    field_simp [hrC, hr1C]; ring
  exact ⟨h1 ▸ hres.1, h2 ▸ hres.2⟩

/-! #### 4.3 Primary Diffusion Branch (`diff_1`) and Primary Acoustic Pair (`ac_1`, `ac_1*`) -/

private lemma slowDiffAc_cd (r : ℝ) (μ₀ : ℂ) :
    ContDiffAt ℝ ∞ (fun p : ℝ × ℂ ↦ smoothSlowDiffAcPos r p.1 p.2) (0, μ₀) := by
  have hopen : IsOpen {p : ℝ × ℂ | 0 < (1 + (p.1 : ℂ) * p.2).re} :=
    isOpen_lt continuous_const
      (Complex.continuous_re.comp
        (continuous_const.add ((Complex.continuous_ofReal.comp continuous_fst).mul continuous_snd)))
  exact (contDiffOn_smoothSlowDiffAcPos r).contDiffAt (hopen.mem_nhds (by simp))

private lemma primaryDiff_inv {r : ℝ} (hr : r ≠ 1) :
    (fderiv ℝ (fun p : ℝ × ℂ ↦ smoothSlowDiffAcPos r p.1 p.2) (0, (0 : ℂ)) ∘L
      ContinuousLinearMap.inr ℝ ℝ ℂ).IsInvertible := by
  have hr1 : (r : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hr)
  have hb : -(9 * (0 : ℂ) ^ 2 + 5) * ((r : ℂ) - 1) / 3 ≠ 0 := by
    rw [show -(9 * (0 : ℂ) ^ 2 + 5) * ((r : ℂ) - 1) / 3 = -(5 / 3 : ℂ) * ((r : ℂ) - 1) by ring]
    exact mul_ne_zero (by norm_num) hr1
  exact isInvertible_inr_of_hasFDerivAt (hasFDerivAt_smoothSlowDiffAcPos_zero r 0) hb

/-- Smooth primary diffusion slope branch $t \mapsto \mu_{\mathrm{diff},1}(r, t)$ with
$\mu_{\mathrm{diff},1}(r, 0) = 0$. -/
def primaryDiffMu (r : ℝ) : ℝ → ℂ :=
  if hr : r ≠ 1 then (slowDiffAc_cd r 0).implicitFunction (by simp) (primaryDiff_inv hr)
  else fun _ ↦ 0

/-- Value at $t = 0$ of the primary diffusion slope branch: $\mu_{\mathrm{diff},1}(r, 0) = 0$. -/
@[simp]
theorem primaryDiffMu_zero (r : ℝ) : primaryDiffMu r 0 = 0 := by
  unfold primaryDiffMu
  split_ifs with hr
  · exact (slowDiffAc_cd r 0).implicitFunction_apply_self (by simp) (primaryDiff_inv hr)
  · rfl

/-- The primary diffusion slope branch is $C^\infty$ at $t = 0$ for $r \neq 1$. -/
theorem contDiffAt_primaryDiffMu_zero {r : ℝ} (hr : r ≠ 1) :
    ContDiffAt ℝ ∞ (primaryDiffMu r) 0 := by
  unfold primaryDiffMu; rw [dite_eq_left_of_eq_true (eq_true hr)]
  exact (slowDiffAc_cd r 0).contDiffAt_implicitFunction (by simp) (primaryDiff_inv hr)

/-- The primary diffusion slope branch solves `smoothSlowDiffAcPos` near $t = 0$. -/
theorem eventually_smoothSlowDiffAcPos_primaryDiffMu {r : ℝ} (hr : r ≠ 1) :
    ∀ᶠ t in 𝓝 (0 : ℝ), smoothSlowDiffAcPos r t (primaryDiffMu r t) = 0 := by
  unfold primaryDiffMu; rw [dite_eq_left_of_eq_true (eq_true hr)]
  have h0 : smoothSlowDiffAcPos r 0 0 = 0 := by rw [smoothSlowDiffAcPos_at_zero]; simp
  simpa [h0] using (slowDiffAc_cd r 0).eventually_apply_implicitFunction (by simp)
    (primaryDiff_inv hr)

/-- The primary diffusion slope branch is real-valued near $t = 0$. -/
theorem eventually_im_primaryDiffMu_zero {r : ℝ} (hr : r ≠ 1) :
    ∀ᶠ t in 𝓝 (0 : ℝ), (primaryDiffMu r t).im = 0 := by
  have h0 : smoothSlowDiffAcPos r 0 0 = 0 := by rw [smoothSlowDiffAcPos_at_zero]; simp
  have huniq : ∀ᶠ v in 𝓝 ((0 : ℝ), (0 : ℂ)),
      smoothSlowDiffAcPos r v.1 v.2 = 0 ↔ primaryDiffMu r v.1 = v.2 := by
    unfold primaryDiffMu; rw [dite_eq_left_of_eq_true (eq_true hr)]
    simpa [h0] using (slowDiffAc_cd r 0).eventually_apply_eq_iff_implicitFunction (by simp)
      (primaryDiff_inv hr)
  exact eventually_im_zero_of_conj_symm (smoothSlowDiffAcPos_conj r) Complex.zero_im
    (contDiffAt_primaryDiffMu_zero hr).continuousAt (primaryDiffMu_zero r)
    (eventually_smoothSlowDiffAcPos_primaryDiffMu hr) huniq

/-- Exact derivative $\mu'_{\mathrm{diff},1}(r, 0) = -\frac{1}{1 - r}$. -/
theorem hasDerivAt_primaryDiffMu_zero {r : ℝ} (hr : r ≠ 1) :
    HasDerivAt (primaryDiffMu r) (-(1 : ℂ) / (1 - (r : ℂ))) 0 := by
  have hr1 : (r : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hr)
  have h1r : (1 : ℂ) - (r : ℂ) ≠ 0 := sub_ne_zero.mpr (Ne.symm (by exact_mod_cast hr))
  have hd := ((contDiffAt_primaryDiffMu_zero hr).differentiableAt (by simp)).hasDerivAt
  have hb : -(9 * (0 : ℂ) ^ 2 + 5) * ((r : ℂ) - 1) / 3 ≠ 0 := by
    rw [show -(9 * (0 : ℂ) ^ 2 + 5) * ((r : ℂ) - 1) / 3 = -(5 / 3 : ℂ) * ((r : ℂ) - 1) by ring]
    exact mul_ne_zero (by norm_num) hr1
  have hval := hasDerivAt_of_implicit_zero (hasFDerivAt_smoothSlowDiffAcPos_zero r 0) hb hd
    (primaryDiffMu_zero r) (eventually_smoothSlowDiffAcPos_primaryDiffMu hr)
  have hsimp : -((12 * (0 : ℂ) ^ 4 * (r : ℂ) - 9 * (0 : ℂ) ^ 4 + 16 * (0 : ℂ) ^ 2 * (r : ℂ) -
      6 * (0 : ℂ) ^ 2 + 5) / 3) / (-(9 * (0 : ℂ) ^ 2 + 5) * ((r : ℂ) - 1) / 3) =
      -(1 : ℂ) / (1 - (r : ℂ)) := by field_simp [hr1, h1r]; ring
  rw [hsimp] at hval; exact hval ▸ hd

/-- Acoustic speed root $\mu_{\mathrm{ac},0} = \mathrm{i}\sqrt{5/3}$. -/
def acousticMu0 : ℂ :=
  Complex.I * ((Real.sqrt (5 / 3) : ℝ) : ℂ)

/-- Defining formula for `acousticMu0`. -/
theorem acousticMu0_def : acousticMu0 = Complex.I * ((Real.sqrt (5 / 3) : ℝ) : ℂ) := by
  unfold acousticMu0; rfl

private lemma acousticMu0_sq : acousticMu0 ^ 2 = -(5 / 3 : ℂ) := by
  rw [acousticMu0_def, mul_pow, Complex.I_sq, ← Complex.ofReal_pow,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5 / 3)]
  push_cast; ring

private lemma primaryAcoustic_inv {r : ℝ} (hr : r ≠ 1) :
    (fderiv ℝ (fun p : ℝ × ℂ ↦ smoothSlowDiffAcPos r p.1 p.2) (0, acousticMu0) ∘L
      ContinuousLinearMap.inr ℝ ℝ ℂ).IsInvertible := by
  have hr1 : (r : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hr)
  have hb : -(9 * acousticMu0 ^ 2 + 5) * ((r : ℂ) - 1) / 3 ≠ 0 := by
    rw [acousticMu0_sq,
      show -(9 * (-(5 / 3 : ℂ)) + 5) * ((r : ℂ) - 1) / 3 = (10 / 3 : ℂ) * ((r : ℂ) - 1) by ring]
    exact mul_ne_zero (by norm_num) hr1
  exact isInvertible_inr_of_hasFDerivAt (hasFDerivAt_smoothSlowDiffAcPos_zero r acousticMu0) hb

/-- Smooth primary acoustic slope branch $t \mapsto \mu_{\mathrm{ac},1}(r, t)$ with
$\mu_{\mathrm{ac},1}(r, 0) = \mathrm{i}\sqrt{5/3}$. -/
def primaryAcousticMu (r : ℝ) : ℝ → ℂ :=
  if hr : r ≠ 1 then
    (slowDiffAc_cd r acousticMu0).implicitFunction (by simp) (primaryAcoustic_inv hr)
  else fun _ ↦ acousticMu0

/-- Value at $t = 0$ of `primaryAcousticMu`: $\mathrm{i}\sqrt{5/3}$. -/
@[simp]
theorem primaryAcousticMu_zero (r : ℝ) : primaryAcousticMu r 0 = acousticMu0 := by
  unfold primaryAcousticMu
  split_ifs with hr
  · exact (slowDiffAc_cd r acousticMu0).implicitFunction_apply_self (by simp)
      (primaryAcoustic_inv hr)
  · rfl

/-- The primary acoustic slope branch is $C^\infty$ at $t = 0$ for $r \neq 1$. -/
theorem contDiffAt_primaryAcousticMu_zero {r : ℝ} (hr : r ≠ 1) :
    ContDiffAt ℝ ∞ (primaryAcousticMu r) 0 := by
  unfold primaryAcousticMu; rw [dite_eq_left_of_eq_true (eq_true hr)]
  exact (slowDiffAc_cd r acousticMu0).contDiffAt_implicitFunction (by simp) (primaryAcoustic_inv hr)

/-- The primary acoustic slope branch solves `smoothSlowDiffAcPos` near $t = 0$. -/
theorem eventually_smoothSlowDiffAcPos_primaryAcousticMu {r : ℝ} (hr : r ≠ 1) :
    ∀ᶠ t in 𝓝 (0 : ℝ), smoothSlowDiffAcPos r t (primaryAcousticMu r t) = 0 := by
  unfold primaryAcousticMu; rw [dite_eq_left_of_eq_true (eq_true hr)]
  have h0 : smoothSlowDiffAcPos r 0 acousticMu0 = 0 := by
    rw [smoothSlowDiffAcPos_at_zero, acousticMu0_sq]; ring
  simpa [h0] using (slowDiffAc_cd r acousticMu0).eventually_apply_implicitFunction (by simp)
    (primaryAcoustic_inv hr)

/-- Exact derivative $\mu'_{\mathrm{ac},1}(r, 0) = -\frac{3 - 2 r}{3 (1 - r)}$. -/
theorem hasDerivAt_primaryAcousticMu_zero {r : ℝ} (hr : r ≠ 1) :
    HasDerivAt (primaryAcousticMu r) (-(3 - 2 * (r : ℂ)) / (3 * (1 - (r : ℂ)))) 0 := by
  have hr1 : (r : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hr)
  have h1r : (1 : ℂ) - (r : ℂ) ≠ 0 := sub_ne_zero.mpr (Ne.symm (by exact_mod_cast hr))
  have hd := ((contDiffAt_primaryAcousticMu_zero hr).differentiableAt (by simp)).hasDerivAt
  have hb : -(9 * acousticMu0 ^ 2 + 5) * ((r : ℂ) - 1) / 3 ≠ 0 := by
    rw [acousticMu0_sq,
      show -(9 * (-(5 / 3 : ℂ)) + 5) * ((r : ℂ) - 1) / 3 = -(10 / 3 : ℂ) * (1 - (r : ℂ)) by ring]
    exact mul_ne_zero (by norm_num) h1r
  have hval := hasDerivAt_of_implicit_zero (hasFDerivAt_smoothSlowDiffAcPos_zero r acousticMu0) hb
    hd (primaryAcousticMu_zero r) (eventually_smoothSlowDiffAcPos_primaryAcousticMu hr)
  have h4 : acousticMu0 ^ 4 = (25 / 9 : ℂ) := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, acousticMu0_sq]; norm_num
  rw [h4, acousticMu0_sq] at hval
  have hsimp : -((12 * (25 / 9 : ℂ) * (r : ℂ) - 9 * (25 / 9 : ℂ) +
        16 * (-(5 / 3 : ℂ)) * (r : ℂ) - 6 * (-(5 / 3 : ℂ)) + 5) / 3) /
      (-(9 * (-(5 / 3 : ℂ)) + 5) * ((r : ℂ) - 1) / 3) =
      -(3 - 2 * (r : ℂ)) / (3 * (1 - (r : ℂ))) := by field_simp [hr1, h1r]; ring
  rw [hsimp] at hval; exact hval ▸ hd

/-- Conjugate primary acoustic slope branch $\mu_{\mathrm{ac},1*}(r, t) =
\overline{\mu_{\mathrm{ac},1}(r, t)}$. -/
def primaryAcousticConjMu (r : ℝ) (t : ℝ) : ℂ :=
  starRingEnd ℂ (primaryAcousticMu r t)

/-- Defining formula for `primaryAcousticConjMu`. -/
theorem primaryAcousticConjMu_def (r : ℝ) (t : ℝ) :
    primaryAcousticConjMu r t = starRingEnd ℂ (primaryAcousticMu r t) := by
  unfold primaryAcousticConjMu; rfl

/-- Value at $t = 0$ of `primaryAcousticConjMu`: $-\mathrm{i}\sqrt{5/3}$. -/
@[simp]
theorem primaryAcousticConjMu_zero (r : ℝ) : primaryAcousticConjMu r 0 = -acousticMu0 := by
  rw [primaryAcousticConjMu_def, primaryAcousticMu_zero, acousticMu0_def, map_mul, Complex.conj_I,
    Complex.conj_ofReal]; ring

/-- The conjugate primary acoustic branch is $C^\infty$ at $t = 0$ for $r \neq 1$. -/
theorem contDiffAt_primaryAcousticConjMu_zero {r : ℝ} (hr : r ≠ 1) :
    ContDiffAt ℝ ∞ (primaryAcousticConjMu r) 0 := by
  have heq : primaryAcousticConjMu r = fun t ↦ Complex.conjCLE (primaryAcousticMu r t) := by
    ext t; exact primaryAcousticConjMu_def r t
  rw [heq]
  exact Complex.conjCLE.contDiff.contDiffAt.comp 0 (contDiffAt_primaryAcousticMu_zero hr)

/-- The conjugate primary acoustic branch solves `smoothSlowDiffAcPos` near $t = 0$. -/
theorem eventually_smoothSlowDiffAcPos_primaryAcousticConjMu {r : ℝ} (hr : r ≠ 1) :
    ∀ᶠ t in 𝓝 (0 : ℝ), smoothSlowDiffAcPos r t (primaryAcousticConjMu r t) = 0 := by
  filter_upwards [eventually_smoothSlowDiffAcPos_primaryAcousticMu hr] with t ht
  rw [primaryAcousticConjMu_def, smoothSlowDiffAcPos_conj, ht, map_zero]

/-- Exact derivative $\mu'_{\mathrm{ac},1*}(r, 0) = -\frac{3 - 2 r}{3 (1 - r)}$. -/
theorem hasDerivAt_primaryAcousticConjMu_zero {r : ℝ} (hr : r ≠ 1) :
    HasDerivAt (primaryAcousticConjMu r) (-(3 - 2 * (r : ℂ)) / (3 * (1 - (r : ℂ)))) 0 := by
  have hd : HasDerivAt (fun t : ℝ ↦ Complex.conjCLE (primaryAcousticMu r t))
      (Complex.conjCLE (-(3 - 2 * (r : ℂ)) / (3 * (1 - (r : ℂ))))) 0 :=
    Complex.conjCLE.hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_primaryAcousticMu_zero hr)
  have heq : primaryAcousticConjMu r = fun t ↦ Complex.conjCLE (primaryAcousticMu r t) := by
    ext t; exact primaryAcousticConjMu_def r t
  have hval : Complex.conjCLE (-(3 - 2 * (r : ℂ)) / (3 * (1 - (r : ℂ)))) =
      -(3 - 2 * (r : ℂ)) / (3 * (1 - (r : ℂ))) := by
    simp only [Complex.conjCLE_apply, map_div₀, map_neg, map_sub, map_mul, map_one, map_ofNat,
      Complex.conj_ofReal]
  rw [heq, ← hval]; exact hd

/-! #### 4.4 Secondary Diffusion Branch (`diff_2`) -/

private lemma secondaryDiff_cd {r : ℝ} (hr0 : 0 < r) :
    ContDiffAt ℝ ∞ (fun p : ℝ × ℂ ↦ smoothSigmaDiffAcPos r p.1 p.2) (0, (r : ℂ)) :=
  (contDiffOn_smoothSigmaDiffAcPos r).contDiffAt
    (isOpen_re_pos_local.mem_nhds (by simpa using hr0))

private lemma secondaryDiff_hasFDerivAt {r : ℝ} (hr0 : 0 < r) :
    HasFDerivAt (fun p : ℝ × ℂ ↦ smoothSigmaDiffAcPos r p.1 p.2)
      ((0 : ℂ) • (Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℂ)) +
        (((r : ℂ) - 1) ^ 3 / (r : ℂ) ^ 4) • (ContinuousLinearMap.snd ℝ ℝ ℂ)) (0, (r : ℂ)) := by
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr0.ne'
  convert hasFDerivAt_smoothSigmaDiffAcPos_zero r (w₀ := (r : ℂ)) (by simpa using hr0) using 1
  apply ContinuousLinearMap.ext; rintro ⟨x, y⟩
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.coe_comp, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    Function.comp_apply, Complex.ofRealCLM_apply, smul_eq_mul, zero_mul, zero_add]
  field_simp [hrC]; ring

private lemma secondaryDiff_inv {r : ℝ} (hr0 : 0 < r) (hr1 : r ≠ 1) :
    (fderiv ℝ (fun p : ℝ × ℂ ↦ smoothSigmaDiffAcPos r p.1 p.2) (0, (r : ℂ)) ∘L
      ContinuousLinearMap.inr ℝ ℝ ℂ).IsInvertible :=
  isInvertible_inr_of_hasFDerivAt (secondaryDiff_hasFDerivAt hr0)
    (div_ne_zero (pow_ne_zero 3 (sub_ne_zero.mpr (by exact_mod_cast hr1)))
      (pow_ne_zero 4 (Complex.ofReal_ne_zero.mpr hr0.ne')))

/-- Smooth secondary diffusion branch $t \mapsto w_{\mathrm{diff},2}(r, t)$ with
$w_{\mathrm{diff},2}(r, 0) = r$, defined for $0 < r$ and $r \neq 1$. -/
def secondaryDiffW (r : ℝ) : ℝ → ℂ :=
  if h : 0 < r ∧ r ≠ 1 then
    (secondaryDiff_cd h.1).implicitFunction (by simp) (secondaryDiff_inv h.1 h.2)
  else fun _ ↦ (r : ℂ)

/-- Value at $t = 0$ of the secondary diffusion branch: $w_{\mathrm{diff},2}(r, 0) = r$. -/
@[simp]
theorem secondaryDiffW_zero (r : ℝ) : secondaryDiffW r 0 = (r : ℂ) := by
  unfold secondaryDiffW
  split_ifs with h
  · exact (secondaryDiff_cd h.1).implicitFunction_apply_self (by simp) (secondaryDiff_inv h.1 h.2)
  · rfl

/-- The secondary diffusion branch is $C^\infty$ at $t = 0$ for $0 < r$ and $r \neq 1$. -/
theorem contDiffAt_secondaryDiffW_zero {r : ℝ} (hr0 : 0 < r) (hr1 : r ≠ 1) :
    ContDiffAt ℝ ∞ (secondaryDiffW r) 0 := by
  unfold secondaryDiffW; rw [dite_eq_left_of_eq_true (eq_true ⟨hr0, hr1⟩)]
  exact (secondaryDiff_cd hr0).contDiffAt_implicitFunction (by simp) (secondaryDiff_inv hr0 hr1)

/-- The secondary diffusion branch solves `smoothSigmaDiffAcPos` near $t = 0$. -/
theorem eventually_smoothSigmaDiffAcPos_secondaryDiffW {r : ℝ} (hr0 : 0 < r) (hr1 : r ≠ 1) :
    ∀ᶠ t in 𝓝 (0 : ℝ), smoothSigmaDiffAcPos r t (secondaryDiffW r t) = 0 := by
  unfold secondaryDiffW; rw [dite_eq_left_of_eq_true (eq_true ⟨hr0, hr1⟩)]
  have h0 : smoothSigmaDiffAcPos r 0 (r : ℂ) = 0 := by
    rw [smoothSigmaDiffAcPos_def, smoothSigmaDiffAcWithRem_at_zero]; simp
  simpa [h0] using (secondaryDiff_cd hr0).eventually_apply_implicitFunction (by simp)
    (secondaryDiff_inv hr0 hr1)

/-- The secondary diffusion branch is real-valued near $t = 0$. -/
theorem eventually_im_secondaryDiffW_zero {r : ℝ} (hr0 : 0 < r) (hr1 : r ≠ 1) :
    ∀ᶠ t in 𝓝 (0 : ℝ), (secondaryDiffW r t).im = 0 := by
  have h0 : smoothSigmaDiffAcPos r 0 (r : ℂ) = 0 := by
    rw [smoothSigmaDiffAcPos_def, smoothSigmaDiffAcWithRem_at_zero]; simp
  have huniq : ∀ᶠ v in 𝓝 ((0 : ℝ), (r : ℂ)),
      smoothSigmaDiffAcPos r v.1 v.2 = 0 ↔ secondaryDiffW r v.1 = v.2 := by
    unfold secondaryDiffW; rw [dite_eq_left_of_eq_true (eq_true ⟨hr0, hr1⟩)]
    simpa [h0] using (secondaryDiff_cd hr0).eventually_apply_eq_iff_implicitFunction (by simp)
      (secondaryDiff_inv hr0 hr1)
  exact eventually_im_zero_of_conj_symm (smoothSigmaDiffAcPos_conj r) (Complex.ofReal_im r)
    (contDiffAt_secondaryDiffW_zero hr0 hr1).continuousAt (secondaryDiffW_zero r)
    (eventually_smoothSigmaDiffAcPos_secondaryDiffW hr0 hr1) huniq

/-- The secondary diffusion branch is even in $t$ near $t = 0$. -/
theorem eventually_secondaryDiffW_even {r : ℝ} (hr0 : 0 < r) (hr1 : r ≠ 1) :
    ∀ᶠ t in 𝓝 (0 : ℝ), secondaryDiffW r (-t) = secondaryDiffW r t := by
  have h0 : smoothSigmaDiffAcPos r 0 (r : ℂ) = 0 := by
    rw [smoothSigmaDiffAcPos_def, smoothSigmaDiffAcWithRem_at_zero]; simp
  have huniq : ∀ᶠ v in 𝓝 ((0 : ℝ), (r : ℂ)),
      smoothSigmaDiffAcPos r v.1 v.2 = 0 ↔ secondaryDiffW r v.1 = v.2 := by
    unfold secondaryDiffW; rw [dite_eq_left_of_eq_true (eq_true ⟨hr0, hr1⟩)]
    simpa [h0] using (secondaryDiff_cd hr0).eventually_apply_eq_iff_implicitFunction (by simp)
      (secondaryDiff_inv hr0 hr1)
  exact eventually_even_of_neg_t_symm (smoothSigmaDiffAcPos_neg_t r)
    (contDiffAt_secondaryDiffW_zero hr0 hr1).continuousAt (secondaryDiffW_zero r)
    (eventually_smoothSigmaDiffAcPos_secondaryDiffW hr0 hr1) huniq

/-- First derivative of the secondary diffusion branch vanishes at $t = 0$
($\lambda_{1,\mathrm{fast}} = 0$). -/
theorem hasDerivAt_secondaryDiffW_zero {r : ℝ} (hr0 : 0 < r) (hr1 : r ≠ 1) :
    HasDerivAt (secondaryDiffW r) 0 0 := by
  have hd := ((contDiffAt_secondaryDiffW_zero hr0 hr1).differentiableAt (by simp)).hasDerivAt
  have hb : ((r : ℂ) - 1) ^ 3 / (r : ℂ) ^ 4 ≠ 0 :=
    div_ne_zero (pow_ne_zero 3 (sub_ne_zero.mpr (by exact_mod_cast hr1)))
      (pow_ne_zero 4 (Complex.ofReal_ne_zero.mpr hr0.ne'))
  have hval := hasDerivAt_of_implicit_zero (secondaryDiff_hasFDerivAt hr0) hb hd
    (secondaryDiffW_zero r) (eventually_smoothSigmaDiffAcPos_secondaryDiffW hr0 hr1)
  simpa [hval] using hd

/-- Exact second-order expansion:
$w_{\mathrm{diff},2}(r, t) = r + \frac{81 r - 56}{15 (1 - r) r} t^2 + o(t^2)$ and second
derivative $\frac{2 (81 r - 56)}{15 (1 - r) r}$. -/
theorem secondaryDiffW_second_order {r : ℝ} (hr0 : 0 < r) (hr1 : r ≠ 1) :
    Tendsto (fun t : ℝ ↦ (secondaryDiffW r t - (r : ℂ)) / (t : ℂ) ^ 2) (𝓝[≠] (0 : ℝ))
        (𝓝 ((81 * (r : ℂ) - 56) / (15 * (1 - (r : ℂ)) * (r : ℂ)))) ∧
      deriv (deriv (secondaryDiffW r)) 0 =
        2 * (81 * (r : ℂ) - 56) / (15 * (1 - (r : ℂ)) * (r : ℂ)) := by
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr0.ne'
  have hr1C : (r : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hr1)
  have h1rC : (1 : ℂ) - (r : ℂ) ≠ 0 := sub_ne_zero.mpr (Ne.symm (by exact_mod_cast hr1))
  have hg₀' : HasDerivAt (fun w : ℂ ↦ -((r : ℂ) - w) * (w - 1) ^ 3 / w ^ 4)
      (((r : ℂ) - 1) ^ 3 / (r : ℂ) ^ 4) (r : ℂ) := by
    convert diffAc_g0_hasDerivAt r hrC using 1; field_simp [hrC]; ring
  have hg₂ : ContinuousAt
      (fun w : ℂ ↦ (w - 1) * (81 * (r : ℂ) * w ^ 2 - 232 * (r : ℂ) * w + 126 * (r : ℂ) +
        95 * w ^ 2 - 70 * w) / (15 * w ^ 6)) (r : ℂ) := by
    fun_prop (disch := simp [hrC])
  have hres := second_order_of_even_decomp (contDiffAt_secondaryDiffW_zero hr0 hr1)
    (secondaryDiffW_zero r) (hasDerivAt_secondaryDiffW_zero hr0 hr1).deriv (by simp) hg₀'
    (div_ne_zero (pow_ne_zero 3 hr1C) (pow_ne_zero 4 hrC)) hg₂
    (continuousAt_diffAcRem4 r (by simpa using hr0))
    ((eventually_smoothSigmaDiffAcPos_secondaryDiffW hr0 hr1).mono fun t ht ↦ by
      rw [← smoothSigmaDiffAcPos_eq_decomp]; exact ht)
  have h1 : -(((r : ℂ) - 1) * (81 * (r : ℂ) * (r : ℂ) ^ 2 - 232 * (r : ℂ) * (r : ℂ) +
        126 * (r : ℂ) + 95 * (r : ℂ) ^ 2 - 70 * (r : ℂ)) / (15 * (r : ℂ) ^ 6)) /
      (((r : ℂ) - 1) ^ 3 / (r : ℂ) ^ 4) =
      (81 * (r : ℂ) - 56) / (15 * (1 - (r : ℂ)) * (r : ℂ)) := by field_simp [hrC, hr1C, h1rC]; ring
  have h2 : -2 * (((r : ℂ) - 1) * (81 * (r : ℂ) * (r : ℂ) ^ 2 - 232 * (r : ℂ) * (r : ℂ) +
        126 * (r : ℂ) + 95 * (r : ℂ) ^ 2 - 70 * (r : ℂ)) / (15 * (r : ℂ) ^ 6)) /
      (((r : ℂ) - 1) ^ 3 / (r : ℂ) ^ 4) =
      2 * (81 * (r : ℂ) - 56) / (15 * (1 - (r : ℂ)) * (r : ℂ)) := by
    field_simp [hrC, hr1C, h1rC]; ring
  exact ⟨h1 ▸ hres.1, h2 ▸ hres.2⟩

/-- In the spectral variable $\lambda_{\mathrm{diff},2}(k) = (w_{\mathrm{diff},2}(r, \tau k) - 1) /
\tau$, the second-order coefficient at $k = 0$ is `lambda2Fast τ r`. -/
theorem tendsto_secondaryDiffLam_sub_div_sq {τ r : ℝ} (hτ : 0 < τ) (hr0 : 0 < r) (hr1 : r ≠ 1) :
    Tendsto
      (fun k : ℝ ↦
        (((secondaryDiffW r (τ * k) - 1) / (τ : ℂ)) - (((r - 1) / τ : ℝ) : ℂ)) / (k : ℂ) ^ 2)
      (𝓝[≠] (0 : ℝ)) (𝓝 ((lambda2Fast τ r : ℝ) : ℂ)) := by
  have hτC : (τ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hτ.ne'
  have hmul : Tendsto (fun k : ℝ ↦ τ * k) (𝓝[≠] (0 : ℝ)) (𝓝[≠] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,
      eventually_mem_nhdsWithin.mono fun k (hk : k ≠ 0) ↦ mul_ne_zero hτ.ne' hk⟩
    have hc : ContinuousAt (fun k : ℝ ↦ τ * k) 0 := by fun_prop
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  have ht := ((secondaryDiffW_second_order hr0 hr1).1.comp hmul).const_mul (τ : ℂ)
  have hlim : (τ : ℂ) * ((81 * (r : ℂ) - 56) / (15 * (1 - (r : ℂ)) * (r : ℂ))) =
      ((lambda2Fast τ r : ℝ) : ℂ) := by rw [lambda2Fast_def]; push_cast; ring
  rw [hlim] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_mem_nhdsWithin] with k (hk : k ≠ 0)
  have hkC : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk
  simp only [Function.comp_apply, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_sub,
    Complex.ofReal_one]
  field_simp [hτC, hkC]; ring

/-! #### 4.5 Realization as Six Pairwise Distinct Eigenvalues of `shakhovModeOp τ r k` -/

private lemma eventually_Ioo_of_nhdsGT {P : ℝ → Prop} (h : ∀ᶠ t in 𝓝[>] (0 : ℝ), P t) :
    ∃ δ > 0, ∀ t, 0 < t → t < δ → P t := by
  rw [nhdsWithin, Filter.eventually_inf_principal, Metric.eventually_nhds_iff] at h
  obtain ⟨δ, hδ, hP⟩ := h
  refine ⟨δ, hδ, fun t ht0 htδ ↦ hP ?_ ht0⟩
  rwa [Real.dist_eq, sub_zero, abs_of_pos ht0]

private lemma secondary_branches_eventually_ne {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    ∀ᶠ t in 𝓝[≠] (0 : ℝ), secondaryShearW r t ≠ secondaryDiffW r t := by
  by_cases hr29 : r = 29 / 54
  · subst hr29
    have hr0' : (0 : ℝ) < 29 / 54 := by norm_num
    have hr1' : (29 / 54 : ℝ) ≠ 1 := by norm_num
    have hrC : ((29 / 54 : ℝ) : ℂ) ≠ 0 := by norm_num
    let c : ℂ := ((29 / 54 : ℂ) - 1) ^ 2 / (29 / 54 : ℂ) ^ 2
    let P₀ : ℂ → ℂ := fun w ↦
      -(w - 1) * (2 * (29 / 54 : ℂ) * ((29 / 54 : ℂ) - 1) +
        (2 * (29 / 54 : ℂ) - 1) * (w - (29 / 54 : ℂ))) / ((29 / 54 : ℂ) ^ 2 * w ^ 4)
    let Q₂ : ℂ → ℂ := fun w ↦ (-98041 * w ^ 2 + 213382 * w - 105966) / (15 * 841 * w ^ 6)
    have hrem4_0 : smoothLaplaceRem4 0 ((29 / 54 : ℝ) : ℂ) =
        105 * Complex.I / ((29 / 54 : ℝ) : ℂ) ^ 9 := by
      rw [smoothLaplaceRem4_def,
        smoothLaplaceMoment_zero_at_zero (by norm_num) 1,
        smoothLaplaceMoment_zero_at_zero (by norm_num) 2,
        smoothLaplaceMoment_zero_at_zero (by norm_num) 3,
        smoothLaplaceMoment_zero_at_zero (by norm_num) 4]
      norm_num [Nat.factorial]
      ring
    have hPhi_alg : ∀ t : ℝ, t ≠ 0 → ∀ w : ℂ, w ≠ 0 →
        (c * smoothSigmaShearPos (29 / 54) t w - smoothSigmaDiffAcPos (29 / 54) t w) /
            (t : ℂ) ^ 4 =
          ((w - (29 / 54 : ℂ)) / (t : ℂ) ^ 2) ^ 2 * P₀ w +
          ((w - (29 / 54 : ℂ)) / (t : ℂ) ^ 2) * Q₂ w +
          (c * shearRem4 (29 / 54) (t, w) - diffAcRem4 (29 / 54) (t, w)) := by
      intro t ht w hw
      have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
      rw [smoothSigmaShearPos_eq_decomp, smoothSigmaDiffAcPos_eq_decomp]
      dsimp only [c, P₀, Q₂]
      norm_num
      field_simp [htC, hw]
      ring
    have hw_tend : Tendsto (secondaryShearW (29 / 54)) (𝓝[≠] (0 : ℝ)) (𝓝 (29 / 54 : ℂ)) := by
      rw [show (29 / 54 : ℂ) = ((29 / 54 : ℝ) : ℂ) by norm_num, ← secondaryShearW_zero (29 / 54)]
      exact (contDiffAt_secondaryShearW_zero hr0' hr1').continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds
    have hd_tend : Tendsto (fun t : ℝ ↦ (secondaryShearW (29 / 54) t - (29 / 54 : ℂ)) / (t : ℂ) ^ 2)
        (𝓝[≠] (0 : ℝ)) (𝓝 (-(9 : ℂ) / (5 * (29 / 54 : ℂ)))) := by
      simpa using (secondaryShearW_second_order hr0' hr1').1
    have hP₀_cont : ContinuousAt P₀ (29 / 54 : ℂ) := by
      dsimp only [P₀]; fun_prop (disch := norm_num)
    have hQ₂_cont : ContinuousAt Q₂ (29 / 54 : ℂ) := by
      dsimp only [Q₂]; fun_prop (disch := norm_num)
    have hpair : Tendsto (fun t : ℝ ↦ (t, secondaryShearW (29 / 54) t)) (𝓝[≠] (0 : ℝ))
        (𝓝 ((0 : ℝ), (29 / 54 : ℂ))) :=
      (tendsto_id.mono_left nhdsWithin_le_nhds).prodMk_nhds hw_tend
    have hlim_tend : Tendsto (fun t : ℝ ↦
        ((secondaryShearW (29 / 54) t - (29 / 54 : ℂ)) / (t : ℂ) ^ 2) ^ 2 *
            P₀ (secondaryShearW (29 / 54) t) +
          ((secondaryShearW (29 / 54) t - (29 / 54 : ℂ)) / (t : ℂ) ^ 2) *
            Q₂ (secondaryShearW (29 / 54) t) +
          (c * shearRem4 (29 / 54) (t, secondaryShearW (29 / 54) t) -
            diffAcRem4 (29 / 54) (t, secondaryShearW (29 / 54) t)))
        (𝓝[≠] (0 : ℝ))
        (𝓝 ((-(9 : ℂ) / (5 * (29 / 54 : ℂ))) ^ 2 * P₀ (29 / 54 : ℂ) +
          (-(9 : ℂ) / (5 * (29 / 54 : ℂ))) * Q₂ (29 / 54 : ℂ) +
          (c * shearRem4 (29 / 54) (0, (29 / 54 : ℂ)) -
            diffAcRem4 (29 / 54) (0, (29 / 54 : ℂ))))) := by
      exact (((hd_tend.pow 2).mul (hP₀_cont.tendsto.comp hw_tend)).add
        (hd_tend.mul (hQ₂_cont.tendsto.comp hw_tend))).add
        (((continuousAt_shearRem4 (29 / 54) (by norm_num)).tendsto.comp hpair).const_mul c |>.sub
          ((continuousAt_diffAcRem4 (29 / 54) (by norm_num)).tendsto.comp hpair))
    have hlim_ne : (-(9 : ℂ) / (5 * (29 / 54 : ℂ))) ^ 2 * P₀ (29 / 54 : ℂ) +
        (-(9 : ℂ) / (5 * (29 / 54 : ℂ))) * Q₂ (29 / 54 : ℂ) +
        (c * shearRem4 (29 / 54) (0, (29 / 54 : ℂ)) -
          diffAcRem4 (29 / 54) (0, (29 / 54 : ℂ))) ≠ 0 := by
      have hS0 : shearRem4 (29 / 54) (0, (29 / 54 : ℂ)) =
          (3 * (29 / 54 : ℂ) * (29 / 54 : ℂ) + 41 * (29 / 54 : ℂ) - 30 * (29 / 54 : ℂ)) /
            (10 * (29 / 54 : ℂ) ^ 6) -
          105 * ((29 / 54 : ℂ) * (29 / 54 : ℂ) ^ 4 - (29 / 54 : ℂ) * (29 / 54 : ℂ) ^ 3) /
            (10 * (29 / 54 : ℂ) ^ 9) := by
        dsimp only [shearRem4]
        have hrem' : smoothLaplaceRem4 0 (29 / 54 : ℂ) = 105 * Complex.I / (29 / 54 : ℂ) ^ 9 := by
          simpa using hrem4_0
        rw [hrem', scaledSigmaPoly1_def, scaledSigmaPoly1Real_def]
        ring_nf
        rw [Complex.I_sq]
        norm_num
      have hD0 : diffAcRem4 (29 / 54) (0, (29 / 54 : ℂ)) =
          -(765 * (29 / 54 : ℂ) ^ 4 - 2919 * (29 / 54 : ℂ) ^ 3 + 3333 * (29 / 54 : ℂ) ^ 2 -
            1179 * (29 / 54 : ℂ) + 495 * (29 / 54 : ℂ) ^ 3 - 955 * (29 / 54 : ℂ) ^ 2 +
            435 * (29 / 54 : ℂ)) / (15 * (29 / 54 : ℂ) ^ 8) := by
        dsimp only [diffAcRem4]; norm_num
      rw [hS0, hD0]
      dsimp only [c, P₀, Q₂]
      norm_num
    have hw_ne0 : ∀ᶠ t in 𝓝[≠] (0 : ℝ), secondaryShearW (29 / 54) t ≠ 0 :=
      hw_tend.eventually_ne (by norm_num)
    filter_upwards [hlim_tend.eventually_ne hlim_ne, hw_ne0,
      nhdsWithin_le_nhds (eventually_smoothSigmaShearPos_secondaryShearW hr0' hr1'),
      nhdsWithin_le_nhds (eventually_smoothSigmaDiffAcPos_secondaryDiffW hr0' hr1'),
      eventually_mem_nhdsWithin] with t hne hw0 hSz hDz (ht0 : t ≠ 0) heq
    rw [← hPhi_alg t ht0 (secondaryShearW (29 / 54) t) hw0, hSz, mul_zero, zero_sub, heq, hDz,
      neg_zero, zero_div] at hne
    exact hne rfl
  · have hr1ne : r ≠ 1 := hr1.ne
    have hdiff := (secondaryDiffW_second_order hr0 hr1ne).1.sub
      (secondaryShearW_second_order hr0 hr1ne).1
    have hne : (81 * (r : ℂ) - 56) / (15 * (1 - (r : ℂ)) * (r : ℂ)) -
        (-(9 : ℂ) / (5 * (r : ℂ))) ≠ 0 := by
      have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr0.ne'
      have h1rC : (1 : ℂ) - (r : ℂ) ≠ 0 := sub_ne_zero.mpr (Ne.symm (by exact_mod_cast hr1ne))
      have h54 : (54 : ℂ) * (r : ℂ) - 29 ≠ 0 := by
        intro h; apply hr29
        have hre := congrArg Complex.re h
        simp only [Complex.sub_re, Complex.mul_re, Complex.re_ofNat, Complex.ofReal_re,
          Complex.im_ofNat, Complex.ofReal_im, mul_zero, sub_zero, Complex.zero_re] at hre
        linarith
      rw [show (81 * (r : ℂ) - 56) / (15 * (1 - (r : ℂ)) * (r : ℂ)) -
          (-(9 : ℂ) / (5 * (r : ℂ))) =
          (54 * (r : ℂ) - 29) / (15 * (1 - (r : ℂ)) * (r : ℂ)) by field_simp [hrC, h1rC]; ring]
      exact div_ne_zero h54 (mul_ne_zero (mul_ne_zero (by norm_num) h1rC) hrC)
    filter_upwards [hdiff.eventually_ne hne, eventually_mem_nhdsWithin] with t ht _ heq
    apply ht; rw [heq]; ring

private lemma pointSpectrum_of_smoothSigmaShearPos_zero {τ r : ℝ} (hτ : 0 < τ) {k : WaveVec}
    (hk : k ≠ 0) {w : ℂ} (hw : 0 < w.re)
    (hzero : smoothSigmaShearPos r (τ * waveNumber k) w = 0) :
    (w - 1) / (τ : ℂ) ∈ (shakhovModeOp τ r k).pointSpectrum := by
  set lam : ℂ := (w - 1) / (τ : ℂ)
  have hτC : (τ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hτ.ne'
  have htw : (τ : ℂ) * lam + 1 = w := by dsimp only [lam]; field_simp [hτC]; ring
  have hre_pos : 0 < τ * lam.re + 1 := by
    have : ((τ : ℂ) * lam + 1).re = τ * lam.re + 1 := by simp
    rw [← this, htw]; exact hw
  have hre_ne : lam.re ≠ -(1 / τ) := by
    intro h; have : τ * lam.re + 1 = 0 := by rw [h]; field_simp [hτ.ne']; ring
    linarith
  rw [mem_pointSpectrum_shakhovModeOp_iff_spectralFunction hτ.ne' r k hre_ne, spectralFunction_def,
    det_diagDr_mul_greenIntegralMatrix_sub_one_eq_pos hk hτ r hre_pos, spectralFunctionPos_def,
    sigmaShearLamPos_def, spectralZeta_def, htw,
    ← smoothSigmaShearPos_eq_sigmaShearPos r (mul_pos hτ ((waveNumber_pos_iff k).mpr hk)) hw, hzero]
  simp

private lemma pointSpectrum_of_smoothSigmaDiffAcPos_zero {τ r : ℝ} (hτ : 0 < τ) {k : WaveVec}
    (hk : k ≠ 0) {w : ℂ} (hw : 0 < w.re)
    (hzero : smoothSigmaDiffAcPos r (τ * waveNumber k) w = 0) :
    (w - 1) / (τ : ℂ) ∈ (shakhovModeOp τ r k).pointSpectrum := by
  set lam : ℂ := (w - 1) / (τ : ℂ)
  have hτC : (τ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hτ.ne'
  have htw : (τ : ℂ) * lam + 1 = w := by dsimp only [lam]; field_simp [hτC]; ring
  have hre_pos : 0 < τ * lam.re + 1 := by
    have : ((τ : ℂ) * lam + 1).re = τ * lam.re + 1 := by simp
    rw [← this, htw]; exact hw
  have hre_ne : lam.re ≠ -(1 / τ) := by
    intro h; have : τ * lam.re + 1 = 0 := by rw [h]; field_simp [hτ.ne']; ring
    linarith
  rw [mem_pointSpectrum_shakhovModeOp_iff_spectralFunction hτ.ne' r k hre_ne, spectralFunction_def,
    det_diagDr_mul_greenIntegralMatrix_sub_one_eq_pos hk hτ r hre_pos, spectralFunctionPos_def,
    sigmaDiffAcLamPos_def, spectralZeta_def, htw,
    ← smoothSigmaDiffAcPos_eq_sigmaDiffAcPos r (mul_pos hτ ((waveNumber_pos_iff k).mpr hk)) hw,
    hzero]
  simp

/-- For $0 < r < 1$ and $\tau > 0$, there exists $\kappa_0 > 0$ such that for every nonzero wave
vector $\mathbf{k} \in \mathbb{Z}^3$ with $\tau |\mathbf{k}| < \kappa_0$, the six low-wavenumber
branches (`shear_1`, `shear_2`, `diff_1`, `diff_2`, `ac_1`, `ac_1*`) evaluate to six pairwise
distinct eigenvalues of `shakhovModeOp τ r k` above $\mathrm{Re}\,\lambda = -1/\tau$. -/
theorem exists_six_distinct_hydrodynamic_eigenvalues {τ r : ℝ} (hτ : 0 < τ) (hr0 : 0 < r)
    (hr1 : r < 1) :
    ∃ κ₀ > 0, ∀ k : WaveVec, k ≠ 0 → τ * waveNumber k < κ₀ →
      let t : ℝ := τ * waveNumber k
      let lamS1 : ℂ := (primaryShearW r t - 1) / (τ : ℂ)
      let lamS2 : ℂ := (secondaryShearW r t - 1) / (τ : ℂ)
      let lamD1 : ℂ := (waveNumber k : ℂ) * primaryDiffMu r t
      let lamD2 : ℂ := (secondaryDiffW r t - 1) / (τ : ℂ)
      let lamA1 : ℂ := (waveNumber k : ℂ) * primaryAcousticMu r t
      let lamA1c : ℂ := (waveNumber k : ℂ) * primaryAcousticConjMu r t
      (∀ lam ∈ [lamS1, lamS2, lamD1, lamD2, lamA1, lamA1c],
          lam ∈ (shakhovModeOp τ r k).pointSpectrum ∧ -(1 / τ) < lam.re) ∧
        lamS1.im = 0 ∧ lamS2.im = 0 ∧ lamD1.im = 0 ∧ lamD2.im = 0 ∧
        0 < lamA1.im ∧ lamA1c = starRingEnd ℂ lamA1 ∧
        ([lamS1, lamS2, lamD1, lamD2, lamA1, lamA1c] : List ℂ).Nodup := by
  have hr1ne : r ≠ 1 := hr1.ne
  have hτC : (τ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hτ.ne'
  have hS1_D1_ne : ∀ᶠ t in 𝓝[≠] (0 : ℝ),
      primaryShearW r t ≠ 1 + (t : ℂ) * primaryDiffMu r t := by
    have h2 : Tendsto (fun t : ℝ ↦ primaryDiffMu r t / (t : ℂ)) (𝓝[≠] (0 : ℝ))
        (𝓝 (-(1 : ℂ) / (1 - (r : ℂ)))) := by
      refine (hasDerivAt_primaryDiffMu_zero hr1ne).tendsto_slope_zero.congr' ?_
      filter_upwards [eventually_mem_nhdsWithin] with t (ht : t ≠ 0)
      simp only [zero_add, primaryDiffMu_zero, sub_zero, Complex.real_smul, Complex.ofReal_inv]
      ring
    have hlim_ne : (-1 : ℂ) - -(1 : ℂ) / (1 - (r : ℂ)) ≠ 0 := by
      have h1rC : (1 : ℂ) - (r : ℂ) ≠ 0 := sub_ne_zero.mpr (Ne.symm (by exact_mod_cast hr1ne))
      have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr0.ne'
      rw [show (-1 : ℂ) - -(1 : ℂ) / (1 - (r : ℂ)) = (r : ℂ) / (1 - (r : ℂ)) by
        field_simp [h1rC]; ring]
      exact div_ne_zero hrC h1rC
    filter_upwards [((primaryShearW_second_order hr1ne).1.sub h2).eventually_ne hlim_ne,
      eventually_mem_nhdsWithin] with t ht (ht0 : t ≠ 0) heq
    have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht0
    apply ht; rw [heq]; field_simp [htC]; ring
  have hmid : r < (1 + r) / 2 ∧ (1 + r) / 2 < 1 := ⟨by linarith, by linarith⟩
  have hS1_gt : ∀ᶠ t in 𝓝 (0 : ℝ), (1 + r) / 2 < (primaryShearW r t).re :=
    (Complex.continuous_re.continuousAt.comp
      (contDiffAt_primaryShearW_zero hr1ne).continuousAt).tendsto.eventually
      (lt_mem_nhds (by simpa using hmid.2))
  have hD1_gt : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), (1 + r) / 2 < (1 + (t : ℂ) * primaryDiffMu r t).re := by
    have hc : ContinuousAt (fun t : ℝ ↦ (1 + (t : ℂ) * primaryDiffMu r t).re) 0 :=
      Complex.continuous_re.continuousAt.comp (continuousAt_const.add
        ((Complex.continuous_ofReal.continuousAt (x := (0 : ℝ))).mul
          (contDiffAt_primaryDiffMu_zero hr1ne).continuousAt))
    exact hc.tendsto.eventually (lt_mem_nhds (by simpa using hmid.2))
  have hS2_pos : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < (secondaryShearW r t).re ∧
      (secondaryShearW r t).re < (1 + r) / 2 := by
    have hc := Complex.continuous_re.continuousAt.comp
      (contDiffAt_secondaryShearW_zero hr0 hr1ne).continuousAt
    exact (hc.tendsto.eventually (lt_mem_nhds (by simpa using hr0))).and
      (hc.tendsto.eventually (gt_mem_nhds (by simpa using hmid.1)))
  have hD2_pos : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < (secondaryDiffW r t).re ∧
      (secondaryDiffW r t).re < (1 + r) / 2 := by
    have hc := Complex.continuous_re.continuousAt.comp
      (contDiffAt_secondaryDiffW_zero hr0 hr1ne).continuousAt
    exact (hc.tendsto.eventually (lt_mem_nhds (by simpa using hr0))).and
      (hc.tendsto.eventually (gt_mem_nhds (by simpa using hmid.1)))
  have hA1_re : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), 0 < (1 + (t : ℂ) * primaryAcousticMu r t).re := by
    have hc : ContinuousAt (fun t : ℝ ↦ (1 + (t : ℂ) * primaryAcousticMu r t).re) 0 :=
      Complex.continuous_re.continuousAt.comp (continuousAt_const.add
        ((Complex.continuous_ofReal.continuousAt (x := (0 : ℝ))).mul
          (contDiffAt_primaryAcousticMu_zero hr1ne).continuousAt))
    exact hc.tendsto.eventually (lt_mem_nhds (by simp))
  have hA1_im : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < (primaryAcousticMu r t).im := by
    have hc := Complex.continuous_im.continuousAt.comp
      (contDiffAt_primaryAcousticMu_zero hr1ne).continuousAt
    have h0 : 0 < (primaryAcousticMu r 0).im := by
      rw [primaryAcousticMu_zero, acousticMu0_def]; simp
    exact hc.tendsto.eventually (lt_mem_nhds h0)
  have hle : (𝓝[>] (0 : ℝ)) ≤ 𝓝 (0 : ℝ) := nhdsWithin_le_nhds
  have hle_ne : (𝓝[>] (0 : ℝ)) ≤ 𝓝[≠] (0 : ℝ) :=
    nhdsWithin_mono 0 fun x (hx : 0 < x) ↦ hx.ne'
  have hall : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      smoothSigmaShearPos r t (primaryShearW r t) = 0 ∧
      smoothSigmaShearPos r t (secondaryShearW r t) = 0 ∧
      smoothSlowDiffAcPos r t (primaryDiffMu r t) = 0 ∧
      smoothSigmaDiffAcPos r t (secondaryDiffW r t) = 0 ∧
      smoothSlowDiffAcPos r t (primaryAcousticMu r t) = 0 ∧
      smoothSlowDiffAcPos r t (primaryAcousticConjMu r t) = 0 ∧
      (primaryShearW r t).im = 0 ∧ (secondaryShearW r t).im = 0 ∧
      (primaryDiffMu r t).im = 0 ∧ (secondaryDiffW r t).im = 0 ∧
      0 < (primaryAcousticMu r t).im ∧
      (1 + r) / 2 < (primaryShearW r t).re ∧
      (1 + r) / 2 < (1 + (t : ℂ) * primaryDiffMu r t).re ∧
      (0 < (secondaryShearW r t).re ∧ (secondaryShearW r t).re < (1 + r) / 2) ∧
      (0 < (secondaryDiffW r t).re ∧ (secondaryDiffW r t).re < (1 + r) / 2) ∧
      0 < (1 + (t : ℂ) * primaryAcousticMu r t).re ∧
      primaryShearW r t ≠ 1 + (t : ℂ) * primaryDiffMu r t ∧
      secondaryShearW r t ≠ secondaryDiffW r t := by
    filter_upwards
      [hle (eventually_smoothSigmaShearPos_primaryShearW hr1ne),
       hle (eventually_smoothSigmaShearPos_secondaryShearW hr0 hr1ne),
       hle (eventually_smoothSlowDiffAcPos_primaryDiffMu hr1ne),
       hle (eventually_smoothSigmaDiffAcPos_secondaryDiffW hr0 hr1ne),
       hle (eventually_smoothSlowDiffAcPos_primaryAcousticMu hr1ne),
       hle (eventually_smoothSlowDiffAcPos_primaryAcousticConjMu hr1ne),
       hle (eventually_im_primaryShearW_zero hr1ne),
       hle (eventually_im_secondaryShearW_zero hr0 hr1ne),
       hle (eventually_im_primaryDiffMu_zero hr1ne),
       hle (eventually_im_secondaryDiffW_zero hr0 hr1ne),
       hle hA1_im, hle hS1_gt, hle hD1_gt, hle hS2_pos, hle hD2_pos, hle hA1_re,
       hle_ne hS1_D1_ne, hle_ne (secondary_branches_eventually_ne hr0 hr1)] with
      t h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18⟩
  obtain ⟨κ₀, hκ₀, hprop⟩ := eventually_Ioo_of_nhdsGT hall
  refine ⟨κ₀, hκ₀, fun k hk hkt ↦ ?_⟩
  intro t lamS1 lamS2 lamD1 lamD2 lamA1 lamA1c
  have hkn : 0 < waveNumber k := (waveNumber_pos_iff k).mpr hk
  obtain ⟨hS1z, hS2z, hD1z, hD2z, hA1z, hA1cz, hS1im, hS2im, hD1im, hD2im, hA1im, hS1gt, hD1gt,
    ⟨hS2pos, hS2lt⟩, ⟨hD2pos, hD2lt⟩, hA1re, hS1neD1, hS2neD2⟩ := hprop _ (mul_pos hτ hkn) hkt
  have hS1pos : 0 < (primaryShearW r t).re := by linarith
  have hD1pos : 0 < (1 + (t : ℂ) * primaryDiffMu r t).re := by linarith
  have hA1cre : 0 < (1 + (t : ℂ) * primaryAcousticConjMu r t).re := by
    rw [primaryAcousticConjMu_def]; simpa using hA1re
  have hlamD1_eq : lamD1 = ((1 + (t : ℂ) * primaryDiffMu r t) - 1) / (τ : ℂ) := by
    dsimp only [lamD1, t]; push_cast; field_simp [hτC]; ring
  have hlamA1_eq : lamA1 = ((1 + (t : ℂ) * primaryAcousticMu r t) - 1) / (τ : ℂ) := by
    dsimp only [lamA1, t]; push_cast; field_simp [hτC]; ring
  have hlamA1c_eq : lamA1c = ((1 + (t : ℂ) * primaryAcousticConjMu r t) - 1) / (τ : ℂ) := by
    dsimp only [lamA1c, t]; push_cast; field_simp [hτC]; ring
  have hre_of_w : ∀ w : ℂ, 0 < w.re → -(1 / τ) < ((w - 1) / (τ : ℂ)).re := fun w hw ↦ by
    rw [Complex.div_ofReal_re, Complex.sub_re, Complex.one_re, lt_div_iff₀ hτ]
    have : -(1 / τ) * τ = -1 := by field_simp [hτ.ne']
    linarith
  have hS1_im : lamS1.im = 0 := by
    dsimp only [lamS1]
    rw [Complex.div_ofReal_im, Complex.sub_im, Complex.one_im, hS1im, sub_zero, zero_div]
  have hS2_im : lamS2.im = 0 := by
    dsimp only [lamS2]
    rw [Complex.div_ofReal_im, Complex.sub_im, Complex.one_im, hS2im, sub_zero, zero_div]
  have hD1_im : lamD1.im = 0 := by
    dsimp only [lamD1]; rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, hD1im]; ring
  have hD2_im : lamD2.im = 0 := by
    dsimp only [lamD2]
    rw [Complex.div_ofReal_im, Complex.sub_im, Complex.one_im, hD2im, sub_zero, zero_div]
  have hA1_im_pos : 0 < lamA1.im := by
    dsimp only [lamA1]; rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]; nlinarith
  have hA1c_conj : lamA1c = starRingEnd ℂ lamA1 := by
    dsimp only [lamA1c, lamA1]; rw [primaryAcousticConjMu_def, map_mul, Complex.conj_ofReal]
  have hA1c_im_neg : lamA1c.im < 0 := by rw [hA1c_conj, Complex.conj_im]; linarith
  have hinj_w : ∀ w₁ w₂ : ℂ, (w₁ - 1) / (τ : ℂ) = (w₂ - 1) / (τ : ℂ) → w₁ = w₂ := by
    intro w₁ w₂ h
    have := congrArg (· * (τ : ℂ)) h
    rw [div_mul_cancel₀ _ hτC, div_mul_cancel₀ _ hτC] at this
    linear_combination this
  refine ⟨?_, hS1_im, hS2_im, hD1_im, hD2_im, hA1_im_pos, hA1c_conj, ?_⟩
  · intro lam hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨pointSpectrum_of_smoothSigmaShearPos_zero hτ hk hS1pos hS1z, hre_of_w _ hS1pos⟩
    · exact ⟨pointSpectrum_of_smoothSigmaShearPos_zero hτ hk hS2pos hS2z, hre_of_w _ hS2pos⟩
    · rw [hlamD1_eq]
      exact ⟨pointSpectrum_of_smoothSigmaDiffAcPos_zero hτ hk hD1pos
        (by rw [smoothSigmaDiffAcPos_eq_pow_three_mul_smoothSlowDiffAcPos, hD1z, mul_zero]),
        hre_of_w _ hD1pos⟩
    · exact ⟨pointSpectrum_of_smoothSigmaDiffAcPos_zero hτ hk hD2pos hD2z, hre_of_w _ hD2pos⟩
    · rw [hlamA1_eq]
      exact ⟨pointSpectrum_of_smoothSigmaDiffAcPos_zero hτ hk hA1re
        (by rw [smoothSigmaDiffAcPos_eq_pow_three_mul_smoothSlowDiffAcPos, hA1z, mul_zero]),
        hre_of_w _ hA1re⟩
    · rw [hlamA1c_eq]
      exact ⟨pointSpectrum_of_smoothSigmaDiffAcPos_zero hτ hk hA1cre
        (by rw [smoothSigmaDiffAcPos_eq_pow_three_mul_smoothSlowDiffAcPos, hA1cz, mul_zero]),
        hre_of_w _ hA1cre⟩
  · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
      not_false_eq_true, and_true, not_or]
    refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
    · intro h; linarith [congrArg Complex.re (hinj_w _ _ h)]
    · intro h; rw [hlamD1_eq] at h; exact hS1neD1 (hinj_w _ _ h)
    · intro h; linarith [congrArg Complex.re (hinj_w _ _ h)]
    · intro h; linarith [congrArg Complex.im h]
    · intro h; linarith [congrArg Complex.im h]
    · intro h; rw [hlamD1_eq] at h; linarith [congrArg Complex.re (hinj_w _ _ h)]
    · intro h; exact hS2neD2 (hinj_w _ _ h)
    · intro h; linarith [congrArg Complex.im h]
    · intro h; linarith [congrArg Complex.im h]
    · intro h; rw [hlamD1_eq] at h; linarith [congrArg Complex.re (hinj_w _ _ h)]
    · intro h; linarith [congrArg Complex.im h]
    · intro h; linarith [congrArg Complex.im h]
    · intro h; linarith [congrArg Complex.im h]
    · intro h; linarith [congrArg Complex.im h]
    · intro h; linarith [congrArg Complex.im h]

end Papers.arxiv_2305_06612

end
