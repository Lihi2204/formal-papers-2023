module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
John Cao, Muhammad Umar B. Niazi, Matthieu Barreau, and Karl Henrik Johansson, "Sensor Fault
Detection and Isolation in Autonomous Nonlinear Systems Using Neural Network-Based Observers",
arXiv:2304.08837 (v2), https://arxiv.org/abs/2304.08837. Original paper copyright (c) 2023 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2304_08837.Defs
public import Papers.arxiv_2304_08837.ExpDecay

/-!
# Sensor Residual Upper Bounds for NN-KKL Observers

Contraction-based sensor residual bounds, latent observer error exponential decay estimates, and
general sensor residual upper bounds for neural network-based Kazantzis-Kravaris/Luenberger
(NN-KKL) observers in autonomous nonlinear systems.

## Main declarations

1. **Contraction-based residual bounds**:
   `Papers.arxiv_2304_08837.sensorResidual_le_of_isFaultFreeAt`,
   `Papers.arxiv_2304_08837.norm_state_sub_estimate_le`,
   `Papers.arxiv_2304_08837.norm_latent_sub_estimate_le`,
   `Papers.arxiv_2304_08837.norm_state_sub_estimate_contraction_le`,
   `Papers.arxiv_2304_08837.sensorResidual_contraction_le_pointwise`,
   `Papers.arxiv_2304_08837.sensorResidual_contraction_ae_le`, and
   `Papers.arxiv_2304_08837.sensorResidual_contraction_ae_le_of_isEssBounded`.
2. **Observer error forcing and exponential-steady-state bound**:
   `Papers.arxiv_2304_08837.HasBoundedNoiseEffect.apply_nonneg`,
   `Papers.arxiv_2304_08837.norm_sigma_le`, `Papers.arxiv_2304_08837.ae_norm_sigma_le`,
   `Papers.arxiv_2304_08837.hasDerivAt_observer_error_of_isFaultFreeAt`,
   `Papers.arxiv_2304_08837.observer_error_isLinearCaratheodorySolFrom`, and
   `Papers.arxiv_2304_08837.norm_observer_error_le`.
3. **General residual bounds (exact-state and noisy-KKL reference forms)**:
   `Papers.arxiv_2304_08837.sensorResidual_le_of_invApproxErrorNorm`,
   `Papers.arxiv_2304_08837.sensorResidual_le_of_noisy_invApproxErrorNorm`,
   `Papers.arxiv_2304_08837.sensorResidual_general_le_pointwise`,
   `Papers.arxiv_2304_08837.sensorResidual_general_ae_le`,
   `Papers.arxiv_2304_08837.sensorResidual_general_le_of_lipschitz_le_one`,
   `Papers.arxiv_2304_08837.sensorResidual_general_noisy_le_pointwise`, and
   `Papers.arxiv_2304_08837.sensorResidual_general_noisy_ae_le`.

## Source correspondence

- Paper: John Cao, M. Umar B. Niazi, Matthieu Barreau, and Karl Henrik Johansson,
  "Sensor Fault Detection and Isolation in Autonomous Nonlinear Systems Using Neural Network-Based
  Observers", `arXiv:2304.08837v2`.
- `\label{eq:prop_proof1}`, `\label{eq:res_contraction}`:
  `sensorResidual_le_of_isFaultFreeAt`, `norm_state_sub_estimate_le`,
  `norm_latent_sub_estimate_le`, `norm_state_sub_estimate_contraction_le`,
  `sensorResidual_contraction_le_pointwise`, `sensorResidual_contraction_ae_le`,
  `sensorResidual_contraction_ae_le_of_isEssBounded`.
- `\label{eq:ineq_max}`, `\label{lemma:zeta_bound}`:
  `norm_sigma_le`, `ae_norm_sigma_le`, `hasDerivAt_observer_error_of_isFaultFreeAt`,
  `observer_error_isLinearCaratheodorySolFrom`, `norm_observer_error_le`.
- `\label{prop:res_general}`, `\label{eq:res_general}`:
  `sensorResidual_le_of_invApproxErrorNorm`, `sensorResidual_le_of_noisy_invApproxErrorNorm`,
  `sensorResidual_general_le_pointwise`, `sensorResidual_general_ae_le`,
  `sensorResidual_general_le_of_lipschitz_le_one`,
  `sensorResidual_general_noisy_le_pointwise`, `sensorResidual_general_noisy_ae_le`.

## Formalization Notes

1. **Omitted Lipschitz factor $\ell_\eta$ in `\label{eq:res_general}`**:
   Substituting `\label{lemma:zeta_bound}` into
   $r_i(t) \le \bar{v} + \ell_{h_i}[\|\xi^*(z)\| + \ell_\eta \|z - \hat{z}\|]$ multiplies both terms
   of $\|z - \hat{z}\|$ by $\ell_\eta$, whereas `\label{eq:res_general}` omits $\ell_\eta$ on the
   steady-state noise term. When $\ell_\eta \le 1$, the unscaled bound is recovered in
   `sensorResidual_general_le_of_lipschitz_le_one`.
2. **Noise-free reference trajectory $\bar{x}(t) = \mathcal{T}^*(z(t))$ under nonzero process
   noise**: Because $z(t)$ in `\label{lemma:zeta_bound}` satisfies
   $\dot{z}(t) = A z(t) + B h(\bar{x}(t))$ driven by the noise-free state $\bar{x}(t)$, a KKL left
   inverse satisfies $\mathcal{T}^*(z(t)) = \bar{x}(t)$ rather than $x(t)$ when $w \not\equiv 0$,
   contributing an additional $\psi(\bar{w})$ state-deviation term inside $\ell_{h_i}[\cdots]$
   (`sensorResidual_general_noisy_le_pointwise`).
-/

public section

namespace Papers.arxiv_2304_08837

open MeasureTheory Set
open scoped Matrix Matrix.Norms.L2Operator

/-! ## 1. Contraction-Based Residual Bounds -/

section ContractionBounds

variable {nx ny nz : ℕ}
  {X : Set (EuclideanSpace ℝ (Fin nx))} {Z : Set (EuclideanSpace ℝ (Fin nz))}
  {h : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin ny)}
  {T THat : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nz)}
  {TStar TStarHat : EuclideanSpace ℝ (Fin nz) → EuclideanSpace ℝ (Fin nx)}
  {φ : ℝ → Fin ny → ℝ} {ζ yHat : ℝ → EuclideanSpace ℝ (Fin ny)}
  {i : Fin ny} {t lθ lη lhi vBar : ℝ}

/-- Under fault-free sensor operation at time `t`, if $\hat{y}(t) = h(\hat{x}(t))$ and coordinate
$h_i$ is $\ell_{h_i}$-Lipschitz on $\mathcal{X}$, then
$r_i(t) \le \ell_{h_i} \|x(t) - \hat{x}(t)\| + |v_i(t)|$. -/
theorem sensorResidual_le_of_isFaultFreeAt
    {x xHat : ℝ → EuclideanSpace ℝ (Fin nx)} (v : ℝ → EuclideanSpace ℝ (Fin ny))
    (hff : IsFaultFreeAt φ ζ t) (hyHat : yHat t = h (xHat t))
    (hx : x t ∈ X) (hxHat : xHat t ∈ X)
    (hlip : ∀ a ∈ X, ∀ b ∈ X, |h a i - h b i| ≤ lhi * ‖a - b‖) :
    sensorResidual (measuredOutput h φ x v ζ) yHat i t ≤ lhi * ‖x t - xHat t‖ + |v t i| := by
  rw [sensorResidual_eq_of_isFaultFreeAt h φ x v ζ yHat i hff, hyHat]
  have hsplit : h (x t) i + v t i - h (xHat t) i = (h (x t) i - h (xHat t) i) + v t i := by ring
  rw [hsplit]
  linarith [abs_add_le (h (x t) i - h (xHat t) i) (v t i), hlip (x t) hx (xHat t) hxHat]

/-- If $x = \mathcal{T}^*(z)$ and $\hat{x} = \hat{\mathcal{T}}^*_\eta(\hat{z})$ with
$z, \hat{z} \in \mathcal{Z}$ and $\hat{\mathcal{T}}^*_\eta$ $\ell_\eta$-Lipschitz on
$\mathcal{Z}$, then $\|x - \hat{x}\| \le \|\xi^*(z)\| + \ell_\eta \|z - \hat{z}\|$. -/
theorem norm_state_sub_estimate_le
    {x xHat : EuclideanSpace ℝ (Fin nx)} {z zHat : EuclideanSpace ℝ (Fin nz)}
    (hx : x = TStar z) (hxHat : xHat = TStarHat zHat)
    (hz : z ∈ Z) (hzHat : zHat ∈ Z)
    (hlip : ∀ a ∈ Z, ∀ b ∈ Z, ‖TStarHat a - TStarHat b‖ ≤ lη * ‖a - b‖) :
    ‖x - xHat‖ ≤ invApproxErrorNorm TStar TStarHat z + lη * ‖z - zHat‖ := by
  rw [hx, hxHat, invApproxErrorNorm_def]
  have hsplit : TStar z - TStarHat zHat =
      (TStar z - TStarHat z) + (TStarHat z - TStarHat zHat) := by abel
  rw [hsplit]
  linarith [norm_add_le (TStar z - TStarHat z) (TStarHat z - TStarHat zHat),
    hlip z hz zHat hzHat]

/-- If $z = \mathcal{T}(x)$ and $\hat{z} = \hat{\mathcal{T}}_\theta(\hat{x})$ with
$x, \hat{x} \in \mathcal{X}$ and $\hat{\mathcal{T}}_\theta$ $\ell_\theta$-Lipschitz on
$\mathcal{X}$, then $\|z - \hat{z}\| \le \|\xi(x)\| + \ell_\theta \|x - \hat{x}\|$. -/
theorem norm_latent_sub_estimate_le
    {x xHat : EuclideanSpace ℝ (Fin nx)} {z zHat : EuclideanSpace ℝ (Fin nz)}
    (hz : z = T x) (hzHat : zHat = THat xHat)
    (hx : x ∈ X) (hxHat : xHat ∈ X)
    (hlip : ∀ a ∈ X, ∀ b ∈ X, ‖THat a - THat b‖ ≤ lθ * ‖a - b‖) :
    ‖z - zHat‖ ≤ approxErrorNorm T THat x + lθ * ‖x - xHat‖ := by
  rw [hz, hzHat, approxErrorNorm_def]
  have hsplit : T x - THat xHat = (T x - THat x) + (THat x - THat xHat) := by abel
  rw [hsplit]
  linarith [norm_add_le (T x - THat x) (THat x - THat xHat), hlip x hx xHat hxHat]

/-- When both $\hat{\mathcal{T}}_\theta$ and $\hat{\mathcal{T}}^*_\eta$ are contractions with
$\ell_\theta, \ell_\eta \in [0, 1)$,
$\|x - \hat{x}\| \le (\ell_\eta \|\xi(x)\| + \|\xi^*(z)\|) / (1 - \ell_\theta \ell_\eta)$. -/
theorem norm_state_sub_estimate_contraction_le
    {x xHat : EuclideanSpace ℝ (Fin nx)} {z zHat : EuclideanSpace ℝ (Fin nz)}
    (hlθ : lθ ∈ Ico (0 : ℝ) 1) (hlη : lη ∈ Ico (0 : ℝ) 1)
    (hz : z = T x) (hx : x = TStar z) (hzHat : zHat = THat xHat) (hxHat : xHat = TStarHat zHat)
    (hxX : x ∈ X) (hxHatX : xHat ∈ X) (hzZ : z ∈ Z) (hzHatZ : zHat ∈ Z)
    (hlipTHat : ∀ a ∈ X, ∀ b ∈ X, ‖THat a - THat b‖ ≤ lθ * ‖a - b‖)
    (hlipTStarHat : ∀ a ∈ Z, ∀ b ∈ Z, ‖TStarHat a - TStarHat b‖ ≤ lη * ‖a - b‖) :
    ‖x - xHat‖ ≤
      (lη * approxErrorNorm T THat x + invApproxErrorNorm TStar TStarHat z) / (1 - lθ * lη) := by
  have h1 := norm_state_sub_estimate_le hx hxHat hzZ hzHatZ hlipTStarHat
  have h2 := norm_latent_sub_estimate_le hz hzHat hxX hxHatX hlipTHat
  have hden : 0 < 1 - lθ * lη := by nlinarith [hlθ.1, hlθ.2, hlη.1, hlη.2]
  exact (le_div_iff₀ hden).mpr (by linarith [mul_le_mul_of_nonneg_left h2 hlη.1])

/-- **Contraction-based sensor residual upper bound (pointwise form).** -/
theorem sensorResidual_contraction_le_pointwise
    {x xHat : ℝ → EuclideanSpace ℝ (Fin nx)} {v : ℝ → EuclideanSpace ℝ (Fin ny)}
    {z zHat : ℝ → EuclideanSpace ℝ (Fin nz)}
    (hlθ : lθ ∈ Ico (0 : ℝ) 1) (hlη : lη ∈ Ico (0 : ℝ) 1) (hlhi0 : 0 ≤ lhi)
    (hff : IsFaultFreeAt φ ζ t)
    (hz : z t = T (x t)) (hx : x t = TStar (z t))
    (hzHat : zHat t = THat (xHat t)) (hxHat : xHat t = TStarHat (zHat t))
    (hyHat : yHat t = h (xHat t))
    (hxX : x t ∈ X) (hxHatX : xHat t ∈ X) (hzZ : z t ∈ Z) (hzHatZ : zHat t ∈ Z)
    (hlipH : ∀ a ∈ X, ∀ b ∈ X, |h a i - h b i| ≤ lhi * ‖a - b‖)
    (hlipTHat : ∀ a ∈ X, ∀ b ∈ X, ‖THat a - THat b‖ ≤ lθ * ‖a - b‖)
    (hlipTStarHat : ∀ a ∈ Z, ∀ b ∈ Z, ‖TStarHat a - TStarHat b‖ ≤ lη * ‖a - b‖)
    (hv : |v t i| ≤ vBar) :
    sensorResidual (measuredOutput h φ x v ζ) yHat i t ≤
      lhi * ((lη * approxErrorNorm T THat (x t) +
        invApproxErrorNorm TStar TStarHat (z t)) / (1 - lθ * lη)) + vBar := by
  have hres := sensorResidual_le_of_isFaultFreeAt v hff hyHat hxX hxHatX hlipH
  have hst := norm_state_sub_estimate_contraction_le hlθ hlη hz hx hzHat hxHat hxX hxHatX
    hzZ hzHatZ hlipTHat hlipTStarHat
  exact hres.trans (add_le_add (mul_le_mul_of_nonneg_left hst hlhi0) hv)

/-- **Contraction-based sensor residual upper bound (a.e. form under `IsCoordEssBounded`).** -/
theorem sensorResidual_contraction_ae_le
    {x xHat : ℝ → EuclideanSpace ℝ (Fin nx)} {v : ℝ → EuclideanSpace ℝ (Fin ny)}
    {z zHat : ℝ → EuclideanSpace ℝ (Fin nz)}
    (hlθ : lθ ∈ Ico (0 : ℝ) 1) (hlη : lη ∈ Ico (0 : ℝ) 1) (hlhi0 : 0 ≤ lhi)
    (hff : IsFaultFree φ ζ)
    (hz : ∀ s, 0 ≤ s → z s = T (x s)) (hx : ∀ s, 0 ≤ s → x s = TStar (z s))
    (hzHat : ∀ s, 0 ≤ s → zHat s = THat (xHat s))
    (hxHat : ∀ s, 0 ≤ s → xHat s = TStarHat (zHat s))
    (hyHat : ∀ s, 0 ≤ s → yHat s = h (xHat s))
    (hxX : ∀ s, 0 ≤ s → x s ∈ X) (hxHatX : ∀ s, 0 ≤ s → xHat s ∈ X)
    (hzZ : ∀ s, 0 ≤ s → z s ∈ Z) (hzHatZ : ∀ s, 0 ≤ s → zHat s ∈ Z)
    (hlipH : ∀ a ∈ X, ∀ b ∈ X, |h a i - h b i| ≤ lhi * ‖a - b‖)
    (hlipTHat : ∀ a ∈ X, ∀ b ∈ X, ‖THat a - THat b‖ ≤ lθ * ‖a - b‖)
    (hlipTStarHat : ∀ a ∈ Z, ∀ b ∈ Z, ‖TStarHat a - TStarHat b‖ ≤ lη * ‖a - b‖)
    (hvBar : 0 ≤ vBar) (hv : IsCoordEssBounded v vBar) :
    ∀ᵐ s ∂volume.restrict (Ici 0),
      sensorResidual (measuredOutput h φ x v ζ) yHat i s ≤
        lhi * ((lη * approxErrorNorm T THat (x s) +
          invApproxErrorNorm TStar TStarHat (z s)) / (1 - lθ * lη)) + vBar := by
  rw [ae_restrict_iff' measurableSet_Ici]
  filter_upwards [hv.ae_abs_apply_le hvBar i] with s hvs hs
  exact sensorResidual_contraction_le_pointwise hlθ hlη hlhi0
    (isFaultFreeAt_iff.mpr (isFaultFree_iff.mp hff s)) (hz s hs) (hx s hs) (hzHat s hs)
    (hxHat s hs) (hyHat s hs) (hxX s hs) (hxHatX s hs) (hzZ s hs) (hzHatZ s hs)
    hlipH hlipTHat hlipTStarHat hvs

/-- **Contraction-based sensor residual upper bound (a.e. form under `IsEssBounded`).** -/
theorem sensorResidual_contraction_ae_le_of_isEssBounded
    {x xHat : ℝ → EuclideanSpace ℝ (Fin nx)} {v : ℝ → EuclideanSpace ℝ (Fin ny)}
    {z zHat : ℝ → EuclideanSpace ℝ (Fin nz)}
    (hlθ : lθ ∈ Ico (0 : ℝ) 1) (hlη : lη ∈ Ico (0 : ℝ) 1) (hlhi0 : 0 ≤ lhi)
    (hff : IsFaultFree φ ζ)
    (hz : ∀ s, 0 ≤ s → z s = T (x s)) (hx : ∀ s, 0 ≤ s → x s = TStar (z s))
    (hzHat : ∀ s, 0 ≤ s → zHat s = THat (xHat s))
    (hxHat : ∀ s, 0 ≤ s → xHat s = TStarHat (zHat s))
    (hyHat : ∀ s, 0 ≤ s → yHat s = h (xHat s))
    (hxX : ∀ s, 0 ≤ s → x s ∈ X) (hxHatX : ∀ s, 0 ≤ s → xHat s ∈ X)
    (hzZ : ∀ s, 0 ≤ s → z s ∈ Z) (hzHatZ : ∀ s, 0 ≤ s → zHat s ∈ Z)
    (hlipH : ∀ a ∈ X, ∀ b ∈ X, |h a i - h b i| ≤ lhi * ‖a - b‖)
    (hlipTHat : ∀ a ∈ X, ∀ b ∈ X, ‖THat a - THat b‖ ≤ lθ * ‖a - b‖)
    (hlipTStarHat : ∀ a ∈ Z, ∀ b ∈ Z, ‖TStarHat a - TStarHat b‖ ≤ lη * ‖a - b‖)
    (hvBar : 0 ≤ vBar) (hv : IsEssBounded v vBar) :
    ∀ᵐ s ∂volume.restrict (Ici 0),
      sensorResidual (measuredOutput h φ x v ζ) yHat i s ≤
        lhi * ((lη * approxErrorNorm T THat (x s) +
          invApproxErrorNorm TStar TStarHat (z s)) / (1 - lθ * lη)) + vBar :=
  sensorResidual_contraction_ae_le hlθ hlη hlhi0 hff hz hx hzHat hxHat hyHat hxX hxHatX
    hzZ hzHatZ hlipH hlipTHat hlipTStarHat hvBar hv.isCoordEssBounded

end ContractionBounds

/-! ## 2. Observer Error Forcing and Exponential-Steady-State Bound -/

section ObserverErrorBound

variable {nx ny nz : ℕ} {X : Set (EuclideanSpace ℝ (Fin nx))}
  {A : Matrix (Fin nz) (Fin nz) ℝ} {B : Matrix (Fin nz) (Fin ny) ℝ}
  {h : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin ny)}
  {φ : ℝ → Fin ny → ℝ} {x xBar : ℝ → EuclideanSpace ℝ (Fin nx)}
  {v ζ : ℝ → EuclideanSpace ℝ (Fin ny)} {z zHat : ℝ → EuclideanSpace ℝ (Fin nz)}
  {ψ : ℝ → ℝ} {wBar vBar lh t : ℝ}

/-- Under `HasBoundedNoiseEffect x xBar ψ wBar`, the bound value $\psi(\bar{w})$ is nonnegative. -/
theorem HasBoundedNoiseEffect.apply_nonneg (h : HasBoundedNoiseEffect x xBar ψ wBar) :
    0 ≤ ψ wBar :=
  (norm_nonneg (x 0 - xBar 0)).trans (h.norm_sub_le le_rfl)

/-- Pointwise bound on $\sigma(t) = h(\bar{x}(t)) - h(x(t)) - v(t)$:
$\|\sigma(t)\| \le \ell_h \psi(\bar{w}) + \sqrt{n_y}\bar{v}$. -/
theorem norm_sigma_le (ht : 0 ≤ t) (hbne : HasBoundedNoiseEffect x xBar ψ wBar)
    (hx : x t ∈ X) (hxBar : xBar t ∈ X)
    (hlh0 : 0 ≤ lh) (hlh : ∀ a ∈ X, ∀ b ∈ X, ‖h a - h b‖ ≤ lh * ‖a - b‖)
    (hvBar : 0 ≤ vBar) (hv : ∀ i, |v t i| ≤ vBar) :
    ‖h (xBar t) - h (x t) - v t‖ ≤ lh * ψ wBar + Real.sqrt (ny : ℝ) * vBar := by
  have hh : ‖h (xBar t) - h (x t)‖ ≤ lh * ψ wBar := by
    calc
      ‖h (xBar t) - h (x t)‖ ≤ lh * ‖xBar t - x t‖ := hlh (xBar t) hxBar (x t) hx
      _ = lh * ‖x t - xBar t‖ := by rw [norm_sub_rev]
      _ ≤ lh * ψ wBar := mul_le_mul_of_nonneg_left (hbne.norm_sub_le ht) hlh0
  exact (norm_sub_le _ _).trans (add_le_add hh (norm_le_sqrt_mul_of_forall_abs_le hvBar hv))

/-- Almost-everywhere bound on $\sigma(s) = h(\bar{x}(s)) - h(x(s)) - v(s)$ over $[0, \infty)$. -/
theorem ae_norm_sigma_le (hbne : HasBoundedNoiseEffect x xBar ψ wBar)
    (hx : ∀ s, 0 ≤ s → x s ∈ X) (hxBar : ∀ s, 0 ≤ s → xBar s ∈ X)
    (hlh0 : 0 ≤ lh) (hlh : ∀ a ∈ X, ∀ b ∈ X, ‖h a - h b‖ ≤ lh * ‖a - b‖)
    (hvBar : 0 ≤ vBar) (hv : IsCoordEssBounded v vBar) :
    ∀ᵐ s ∂volume.restrict (Ici 0),
      ‖h (xBar s) - h (x s) - v s‖ ≤ lh * ψ wBar + Real.sqrt (ny : ℝ) * vBar := by
  rw [ae_restrict_iff' measurableSet_Ici]
  filter_upwards [ae_all_iff.mpr (hv.ae_abs_apply_le hvBar)] with s hvs hs
  exact norm_sigma_le hs hbne (hx s hs) (hxBar s hs) hlh0 hlh hvBar hvs

/-- Differential equation for the latent observer error $\tilde{z}(t) = z(t) - \hat{z}(t)$ at a
fault-free time $t \ge 0$. -/
theorem hasDerivAt_observer_error_of_isFaultFreeAt (ht : 0 ≤ t)
    (hz : IsObserverTrajectory A B (fun s ↦ h (xBar s)) z)
    (hzHat : IsObserverTrajectory A B (measuredOutput h φ x v ζ) zHat)
    (hff : IsFaultFreeAt φ ζ t) :
    HasDerivAt (fun s ↦ z s - zHat s)
      (A.toEuclideanLin (z t - zHat t) +
        B.toEuclideanLin (h (xBar t) - h (x t) - v t)) t := by
  have hd := (isObserverTrajectory_iff.mp hz t ht).sub (isObserverTrajectory_iff.mp hzHat t ht)
  rw [measuredOutput_of_isFaultFreeAt h φ x v ζ hff] at hd
  refine hd.congr_deriv ?_
  simp only [map_sub, map_add]
  abel

/-- Under fault-free sensor operation and an a.e. norm bound on $\sigma$ over $[0, \infty)$,
$\tilde{z}(s) = z(s) - \hat{z}(s)$ is a Carathéodory linear solution on $[0, \infty)$. -/
theorem observer_error_isLinearCaratheodorySolFrom {M : ℝ}
    (hz : IsObserverTrajectory A B (fun s ↦ h (xBar s)) z)
    (hzHat : IsObserverTrajectory A B (measuredOutput h φ x v ζ) zHat)
    (hff : IsFaultFree φ ζ)
    (hσ : ∀ᵐ s ∂volume.restrict (Ici 0), ‖h (xBar s) - h (x s) - v s‖ ≤ M) :
    ODE.IsLinearCaratheodorySolFrom (Matrix.toEuclideanCLM (𝕜 := ℝ) A)
      (fun s ↦ B.toEuclideanLin (h (xBar s) - h (x s) - v s)) 0
      (fun s ↦ z s - zHat s) := by
  let Aop := Matrix.toEuclideanCLM (𝕜 := ℝ) A
  let Bop := B.toEuclideanLin.toContinuousLinearMap
  let zTilde : ℝ → EuclideanSpace ℝ (Fin nz) := fun s ↦ z s - zHat s
  let g : ℝ → EuclideanSpace ℝ (Fin nz) :=
    fun s ↦ B.toEuclideanLin (h (xBar s) - h (x s) - v s)
  have hderiv : ∀ s ≥ (0 : ℝ), HasDerivAt zTilde (Aop (zTilde s) + g s) s := fun s hs ↦ by
    have hff_s : IsFaultFreeAt φ ζ s := isFaultFreeAt_iff.mpr (isFaultFree_iff.mp hff s)
    simpa only [Aop, zTilde, g, Matrix.toEuclideanCLM_apply] using
      hasDerivAt_observer_error_of_isFaultFreeAt hs hz hzHat hff_s
  refine ODE.IsLinearCaratheodorySolFrom.of_hasDerivAt hderiv fun T hT ↦ ?_
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hT.le]
  have hcont : ContinuousOn zTilde (Icc 0 T) :=
    fun s hs ↦ (hderiv s hs.1).continuousAt.continuousWithinAt
  have hA_meas : AEStronglyMeasurable (fun s ↦ Aop (zTilde s)) (volume.restrict (Icc 0 T)) :=
    (Aop.continuous.comp_continuousOn hcont).aestronglyMeasurable measurableSet_Icc
  have hg_meas : AEStronglyMeasurable g (volume.restrict (Icc 0 T)) := by
    refine ((aestronglyMeasurable_deriv zTilde _).sub hA_meas).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    simp only [Pi.sub_apply, (hderiv s hs.1).deriv, add_sub_cancel_left]
  refine Integrable.of_bound hg_meas (‖Bop‖ * max M 0) ?_
  filter_upwards [ae_restrict_of_ae_restrict_of_subset Icc_subset_Ici_self hσ] with s hs
  exact (Bop.le_opNorm _).trans
    (mul_le_mul_of_nonneg_left (hs.trans (le_max_left M 0)) (norm_nonneg _))

/-- **Latent observer error upper bound.**
For diagonalizable Hurwitz $A = V \Lambda V^{-1}$ (`IsUnit V.det`) and fault-free sensors,
$\|z(t) - \hat{z}(t)\| \le \|z(0) - \hat{z}(0)\| \kappa(V) e^{-c t} +
\frac{\kappa(V)}{c} \|B\| (1 - e^{-c t}) (\ell_h \psi(\bar{w}) + \sqrt{n_y}\bar{v})$
for all $t \ge 0$. -/
theorem norm_observer_error_le [NeZero nz] {V : Matrix (Fin nz) (Fin nz) ℂ} {lam : Fin nz → ℂ}
    (hA : A.IsHurwitzStable) (hV : IsUnit V.det)
    (hdiag : A.map (algebraMap ℝ ℂ) = V * Matrix.diagonal lam * V⁻¹)
    (hz : IsObserverTrajectory A B (fun s ↦ h (xBar s)) z)
    (hzHat : IsObserverTrajectory A B (measuredOutput h φ x v ζ) zHat)
    (hff : IsFaultFree φ ζ) (hbne : HasBoundedNoiseEffect x xBar ψ wBar)
    (hx : ∀ s, 0 ≤ s → x s ∈ X) (hxBar : ∀ s, 0 ≤ s → xBar s ∈ X)
    (hlh0 : 0 ≤ lh) (hlh : ∀ a ∈ X, ∀ b ∈ X, ‖h a - h b‖ ≤ lh * ‖a - b‖)
    (hvBar : 0 ≤ vBar) (hv : IsCoordEssBounded v vBar) (ht : 0 ≤ t) :
    ‖z t - zHat t‖ ≤
      ‖z 0 - zHat 0‖ * V.l2CondNumber * Real.exp (-spectralAbscissaGap lam * t) +
        (V.l2CondNumber / spectralAbscissaGap lam) * ‖B‖ *
          (1 - Real.exp (-spectralAbscissaGap lam * t)) *
          (lh * ψ wBar + Real.sqrt (ny : ℝ) * vBar) := by
  have hσ := ae_norm_sigma_le hbne hx hxBar hlh0 hlh hvBar hv
  have hsol := observer_error_isLinearCaratheodorySolFrom hz hzHat hff hσ
  have hψ : 0 ≤ ψ wBar := hbne.apply_nonneg
  have hM : 0 ≤ lh * ψ wBar + Real.sqrt (ny : ℝ) * vBar := by positivity
  exact norm_sol_le_of_diag_of_ae_bound hA hV hdiag hsol ht hM
    (ae_restrict_of_ae_restrict_of_subset Icc_subset_Ici_self hσ)

end ObserverErrorBound

/-! ## 3. General Sensor Residual Bounds -/

section IntermediateGeneral

variable {nx ny nz : ℕ}
  {X : Set (EuclideanSpace ℝ (Fin nx))} {Z : Set (EuclideanSpace ℝ (Fin nz))}
  {h : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin ny)}
  {TStar TStarHat : EuclideanSpace ℝ (Fin nz) → EuclideanSpace ℝ (Fin nx)}
  {φ : ℝ → Fin ny → ℝ} {x xBar xHat : ℝ → EuclideanSpace ℝ (Fin nx)}
  {ζ yHat : ℝ → EuclideanSpace ℝ (Fin ny)} {z zHat : ℝ → EuclideanSpace ℝ (Fin nz)}
  {ψ : ℝ → ℝ} {i : Fin ny} {t wBar lhi lη : ℝ}

/-- Intermediate residual inequality when $x(t) = \mathcal{T}^*(z(t))$:
$r_i(t) \le |v_i(t)| + \ell_{h_i}(\|\xi^*(z(t))\| + \ell_\eta \|z(t) - \hat{z}(t)\|)$. -/
theorem sensorResidual_le_of_invApproxErrorNorm (v : ℝ → EuclideanSpace ℝ (Fin ny))
    (hff : IsFaultFreeAt φ ζ t)
    (hx : x t = TStar (z t)) (hxHat : xHat t = TStarHat (zHat t)) (hyHat : yHat t = h (xHat t))
    (hxX : x t ∈ X) (hxHatX : xHat t ∈ X) (hzZ : z t ∈ Z) (hzHatZ : zHat t ∈ Z)
    (hlhi0 : 0 ≤ lhi) (hlipH : ∀ a ∈ X, ∀ b ∈ X, |h a i - h b i| ≤ lhi * ‖a - b‖)
    (hlipTStarHat : ∀ a ∈ Z, ∀ b ∈ Z, ‖TStarHat a - TStarHat b‖ ≤ lη * ‖a - b‖) :
    sensorResidual (measuredOutput h φ x v ζ) yHat i t ≤
      |v t i| + lhi * (invApproxErrorNorm TStar TStarHat (z t) + lη * ‖z t - zHat t‖) := by
  have h1 := sensorResidual_le_of_isFaultFreeAt v hff hyHat hxX hxHatX hlipH
  have h2 := norm_state_sub_estimate_le hx hxHat hzZ hzHatZ hlipTStarHat
  linarith [mul_le_mul_of_nonneg_left h2 hlhi0]

/-- Intermediate residual inequality for noisy KKL trajectories where
$\bar{x}(t) = \mathcal{T}^*(z(t))$ and $\|x(t) - \bar{x}(t)\| \le \psi(\bar{w})$. -/
theorem sensorResidual_le_of_noisy_invApproxErrorNorm (v : ℝ → EuclideanSpace ℝ (Fin ny))
    (ht : 0 ≤ t) (hff : IsFaultFreeAt φ ζ t) (hbne : HasBoundedNoiseEffect x xBar ψ wBar)
    (hxBar : xBar t = TStar (z t)) (hxHat : xHat t = TStarHat (zHat t))
    (hyHat : yHat t = h (xHat t))
    (hxX : x t ∈ X) (hxHatX : xHat t ∈ X) (hzZ : z t ∈ Z) (hzHatZ : zHat t ∈ Z)
    (hlhi0 : 0 ≤ lhi) (hlipH : ∀ a ∈ X, ∀ b ∈ X, |h a i - h b i| ≤ lhi * ‖a - b‖)
    (hlipTStarHat : ∀ a ∈ Z, ∀ b ∈ Z, ‖TStarHat a - TStarHat b‖ ≤ lη * ‖a - b‖) :
    sensorResidual (measuredOutput h φ x v ζ) yHat i t ≤
      |v t i| + lhi * (ψ wBar + invApproxErrorNorm TStar TStarHat (z t) +
        lη * ‖z t - zHat t‖) := by
  have h1 := sensorResidual_le_of_isFaultFreeAt v hff hyHat hxX hxHatX hlipH
  have h2 := norm_state_sub_estimate_le hxBar hxHat hzZ hzHatZ hlipTStarHat
  have hst : ‖x t - xHat t‖ ≤
      ψ wBar + invApproxErrorNorm TStar TStarHat (z t) + lη * ‖z t - zHat t‖ := by
    have hsplit : x t - xHat t = (x t - xBar t) + (xBar t - xHat t) := by abel
    rw [hsplit]
    linarith [norm_add_le (x t - xBar t) (xBar t - xHat t), hbne.norm_sub_le ht, h2]
  linarith [mul_le_mul_of_nonneg_left hst hlhi0]

end IntermediateGeneral

section GeneralResidualBounds

variable {nx ny nz : ℕ} [NeZero nz]
  {X : Set (EuclideanSpace ℝ (Fin nx))} {Z : Set (EuclideanSpace ℝ (Fin nz))}
  {A : Matrix (Fin nz) (Fin nz) ℝ} {V : Matrix (Fin nz) (Fin nz) ℂ}
  {lam : Fin nz → ℂ} {B : Matrix (Fin nz) (Fin ny) ℝ}
  {h : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin ny)}
  {TStar TStarHat : EuclideanSpace ℝ (Fin nz) → EuclideanSpace ℝ (Fin nx)}
  {φ : ℝ → Fin ny → ℝ} {x xBar xHat : ℝ → EuclideanSpace ℝ (Fin nx)}
  {v ζ yHat : ℝ → EuclideanSpace ℝ (Fin ny)} {z zHat : ℝ → EuclideanSpace ℝ (Fin nz)}
  {ψ : ℝ → ℝ} {i : Fin ny} {wBar vBar lh lhi lη t : ℝ}

/-- **General sensor residual upper bound (repaired pointwise form for
$x(t) = \mathcal{T}^*(z(t))$).** -/
theorem sensorResidual_general_le_pointwise
    (hA : A.IsHurwitzStable) (hV : IsUnit V.det)
    (hdiag : A.map (algebraMap ℝ ℂ) = V * Matrix.diagonal lam * V⁻¹)
    (hz : IsObserverTrajectory A B (fun s ↦ h (xBar s)) z)
    (hzHat : IsObserverTrajectory A B (measuredOutput h φ x v ζ) zHat)
    (hff : IsFaultFree φ ζ) (hbne : HasBoundedNoiseEffect x xBar ψ wBar)
    (hxX : ∀ s, 0 ≤ s → x s ∈ X) (hxBarX : ∀ s, 0 ≤ s → xBar s ∈ X)
    (hlh0 : 0 ≤ lh) (hlh : ∀ a ∈ X, ∀ b ∈ X, ‖h a - h b‖ ≤ lh * ‖a - b‖)
    (hvBar : 0 ≤ vBar) (hv : IsCoordEssBounded v vBar) (ht : 0 ≤ t)
    (hx : x t = TStar (z t)) (hxHat : xHat t = TStarHat (zHat t)) (hyHat : yHat t = h (xHat t))
    (hxHatX : xHat t ∈ X) (hzZ : z t ∈ Z) (hzHatZ : zHat t ∈ Z)
    (hlhi0 : 0 ≤ lhi) (hlipH : ∀ a ∈ X, ∀ b ∈ X, |h a i - h b i| ≤ lhi * ‖a - b‖)
    (hlη0 : 0 ≤ lη) (hlipTStarHat : ∀ a ∈ Z, ∀ b ∈ Z, ‖TStarHat a - TStarHat b‖ ≤ lη * ‖a - b‖)
    (hvt : |v t i| ≤ vBar) :
    sensorResidual (measuredOutput h φ x v ζ) yHat i t ≤
      vBar + lhi * (invApproxErrorNorm TStar TStarHat (z t) +
        lη * (‖z 0 - zHat 0‖ * V.l2CondNumber * Real.exp (-spectralAbscissaGap lam * t) +
          (V.l2CondNumber / spectralAbscissaGap lam) * ‖B‖ *
            (1 - Real.exp (-spectralAbscissaGap lam * t)) *
            (lh * ψ wBar + Real.sqrt (ny : ℝ) * vBar))) := by
  have hff_t : IsFaultFreeAt φ ζ t := isFaultFreeAt_iff.mpr (isFaultFree_iff.mp hff t)
  have hres := sensorResidual_le_of_invApproxErrorNorm v hff_t hx hxHat hyHat (hxX t ht) hxHatX
    hzZ hzHatZ hlhi0 hlipH hlipTStarHat
  have hzerr := norm_observer_error_le hA hV hdiag hz hzHat hff hbne hxX hxBarX hlh0 hlh
    hvBar hv ht
  have hstep : invApproxErrorNorm TStar TStarHat (z t) + lη * ‖z t - zHat t‖ ≤
      invApproxErrorNorm TStar TStarHat (z t) +
        lη * (‖z 0 - zHat 0‖ * V.l2CondNumber * Real.exp (-spectralAbscissaGap lam * t) +
          (V.l2CondNumber / spectralAbscissaGap lam) * ‖B‖ *
            (1 - Real.exp (-spectralAbscissaGap lam * t)) *
            (lh * ψ wBar + Real.sqrt (ny : ℝ) * vBar)) := by
    linarith [mul_le_mul_of_nonneg_left hzerr hlη0]
  linarith [mul_le_mul_of_nonneg_left hstep hlhi0]

/-- **General sensor residual upper bound (a.e. form on $[0, \infty)$).** -/
theorem sensorResidual_general_ae_le
    (hA : A.IsHurwitzStable) (hV : IsUnit V.det)
    (hdiag : A.map (algebraMap ℝ ℂ) = V * Matrix.diagonal lam * V⁻¹)
    (hz : IsObserverTrajectory A B (fun s ↦ h (xBar s)) z)
    (hzHat : IsObserverTrajectory A B (measuredOutput h φ x v ζ) zHat)
    (hff : IsFaultFree φ ζ) (hbne : HasBoundedNoiseEffect x xBar ψ wBar)
    (hxX : ∀ s, 0 ≤ s → x s ∈ X) (hxBarX : ∀ s, 0 ≤ s → xBar s ∈ X)
    (hlh0 : 0 ≤ lh) (hlh : ∀ a ∈ X, ∀ b ∈ X, ‖h a - h b‖ ≤ lh * ‖a - b‖)
    (hvBar : 0 ≤ vBar) (hv : IsCoordEssBounded v vBar)
    (hx : ∀ s, 0 ≤ s → x s = TStar (z s)) (hxHat : ∀ s, 0 ≤ s → xHat s = TStarHat (zHat s))
    (hyHat : ∀ s, 0 ≤ s → yHat s = h (xHat s)) (hxHatX : ∀ s, 0 ≤ s → xHat s ∈ X)
    (hzZ : ∀ s, 0 ≤ s → z s ∈ Z) (hzHatZ : ∀ s, 0 ≤ s → zHat s ∈ Z)
    (hlhi0 : 0 ≤ lhi) (hlipH : ∀ a ∈ X, ∀ b ∈ X, |h a i - h b i| ≤ lhi * ‖a - b‖)
    (hlη0 : 0 ≤ lη) (hlipTStarHat : ∀ a ∈ Z, ∀ b ∈ Z, ‖TStarHat a - TStarHat b‖ ≤ lη * ‖a - b‖) :
    ∀ᵐ s ∂volume.restrict (Ici 0),
      sensorResidual (measuredOutput h φ x v ζ) yHat i s ≤
        vBar + lhi * (invApproxErrorNorm TStar TStarHat (z s) +
          lη * (‖z 0 - zHat 0‖ * V.l2CondNumber * Real.exp (-spectralAbscissaGap lam * s) +
            (V.l2CondNumber / spectralAbscissaGap lam) * ‖B‖ *
              (1 - Real.exp (-spectralAbscissaGap lam * s)) *
              (lh * ψ wBar + Real.sqrt (ny : ℝ) * vBar))) := by
  rw [ae_restrict_iff' measurableSet_Ici]
  filter_upwards [hv.ae_abs_apply_le hvBar i] with s hvs hs
  exact sensorResidual_general_le_pointwise hA hV hdiag hz hzHat hff hbne hxX hxBarX hlh0 hlh
    hvBar hv hs (hx s hs) (hxHat s hs) (hyHat s hs) (hxHatX s hs) (hzZ s hs) (hzHatZ s hs)
    hlhi0 hlipH hlη0 hlipTStarHat hvs

/-- **Unscaled specialization when $\ell_\eta \le 1$.** -/
theorem sensorResidual_general_le_of_lipschitz_le_one
    (hA : A.IsHurwitzStable) (hV : IsUnit V.det)
    (hdiag : A.map (algebraMap ℝ ℂ) = V * Matrix.diagonal lam * V⁻¹)
    (hz : IsObserverTrajectory A B (fun s ↦ h (xBar s)) z)
    (hzHat : IsObserverTrajectory A B (measuredOutput h φ x v ζ) zHat)
    (hff : IsFaultFree φ ζ) (hbne : HasBoundedNoiseEffect x xBar ψ wBar)
    (hxX : ∀ s, 0 ≤ s → x s ∈ X) (hxBarX : ∀ s, 0 ≤ s → xBar s ∈ X)
    (hlh0 : 0 ≤ lh) (hlh : ∀ a ∈ X, ∀ b ∈ X, ‖h a - h b‖ ≤ lh * ‖a - b‖)
    (hvBar : 0 ≤ vBar) (hv : IsCoordEssBounded v vBar) (ht : 0 ≤ t)
    (hx : x t = TStar (z t)) (hxHat : xHat t = TStarHat (zHat t)) (hyHat : yHat t = h (xHat t))
    (hxHatX : xHat t ∈ X) (hzZ : z t ∈ Z) (hzHatZ : zHat t ∈ Z)
    (hlhi0 : 0 ≤ lhi) (hlipH : ∀ a ∈ X, ∀ b ∈ X, |h a i - h b i| ≤ lhi * ‖a - b‖)
    (hlη0 : 0 ≤ lη) (hlη1 : lη ≤ 1)
    (hlipTStarHat : ∀ a ∈ Z, ∀ b ∈ Z, ‖TStarHat a - TStarHat b‖ ≤ lη * ‖a - b‖)
    (hvt : |v t i| ≤ vBar) :
    sensorResidual (measuredOutput h φ x v ζ) yHat i t ≤
      vBar + lhi * (invApproxErrorNorm TStar TStarHat (z t) +
        lη * V.l2CondNumber * Real.exp (-spectralAbscissaGap lam * t) * ‖z 0 - zHat 0‖ +
          (V.l2CondNumber / spectralAbscissaGap lam) * ‖B‖ *
            (1 - Real.exp (-spectralAbscissaGap lam * t)) *
            (lh * ψ wBar + Real.sqrt (ny : ℝ) * vBar)) := by
  have hgen := sensorResidual_general_le_pointwise hA hV hdiag hz hzHat hff hbne hxX hxBarX
    hlh0 hlh hvBar hv ht hx hxHat hyHat hxHatX hzZ hzHatZ hlhi0 hlipH hlη0 hlipTStarHat hvt
  have hc := spectralAbscissaGap_pos_of_isHurwitzStable hA hV hdiag
  have h1m : 0 ≤ 1 - Real.exp (-spectralAbscissaGap lam * t) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith))
  have hψ := hbne.apply_nonneg
  have hκ := Matrix.l2CondNumber_nonneg V
  have hterm : 0 ≤ (V.l2CondNumber / spectralAbscissaGap lam) * ‖B‖ *
      (1 - Real.exp (-spectralAbscissaGap lam * t)) *
      (lh * ψ wBar + Real.sqrt (ny : ℝ) * vBar) := by positivity
  have hscale := mul_le_of_le_one_left hterm hlη1
  have hinner : invApproxErrorNorm TStar TStarHat (z t) +
      lη * (‖z 0 - zHat 0‖ * V.l2CondNumber * Real.exp (-spectralAbscissaGap lam * t) +
        (V.l2CondNumber / spectralAbscissaGap lam) * ‖B‖ *
          (1 - Real.exp (-spectralAbscissaGap lam * t)) *
          (lh * ψ wBar + Real.sqrt (ny : ℝ) * vBar)) ≤
      invApproxErrorNorm TStar TStarHat (z t) +
        lη * V.l2CondNumber * Real.exp (-spectralAbscissaGap lam * t) * ‖z 0 - zHat 0‖ +
          (V.l2CondNumber / spectralAbscissaGap lam) * ‖B‖ *
            (1 - Real.exp (-spectralAbscissaGap lam * t)) *
            (lh * ψ wBar + Real.sqrt (ny : ℝ) * vBar) := by linarith
  linarith [mul_le_mul_of_nonneg_left hinner hlhi0]

/-- **General sensor residual upper bound for noisy KKL systems (pointwise form).** -/
theorem sensorResidual_general_noisy_le_pointwise
    (hA : A.IsHurwitzStable) (hV : IsUnit V.det)
    (hdiag : A.map (algebraMap ℝ ℂ) = V * Matrix.diagonal lam * V⁻¹)
    (hz : IsObserverTrajectory A B (fun s ↦ h (xBar s)) z)
    (hzHat : IsObserverTrajectory A B (measuredOutput h φ x v ζ) zHat)
    (hff : IsFaultFree φ ζ) (hbne : HasBoundedNoiseEffect x xBar ψ wBar)
    (hxX : ∀ s, 0 ≤ s → x s ∈ X) (hxBarX : ∀ s, 0 ≤ s → xBar s ∈ X)
    (hlh0 : 0 ≤ lh) (hlh : ∀ a ∈ X, ∀ b ∈ X, ‖h a - h b‖ ≤ lh * ‖a - b‖)
    (hvBar : 0 ≤ vBar) (hv : IsCoordEssBounded v vBar) (ht : 0 ≤ t)
    (hxBar : xBar t = TStar (z t)) (hxHat : xHat t = TStarHat (zHat t))
    (hyHat : yHat t = h (xHat t))
    (hxHatX : xHat t ∈ X) (hzZ : z t ∈ Z) (hzHatZ : zHat t ∈ Z)
    (hlhi0 : 0 ≤ lhi) (hlipH : ∀ a ∈ X, ∀ b ∈ X, |h a i - h b i| ≤ lhi * ‖a - b‖)
    (hlη0 : 0 ≤ lη) (hlipTStarHat : ∀ a ∈ Z, ∀ b ∈ Z, ‖TStarHat a - TStarHat b‖ ≤ lη * ‖a - b‖)
    (hvt : |v t i| ≤ vBar) :
    sensorResidual (measuredOutput h φ x v ζ) yHat i t ≤
      vBar + lhi * (ψ wBar + invApproxErrorNorm TStar TStarHat (z t) +
        lη * (‖z 0 - zHat 0‖ * V.l2CondNumber * Real.exp (-spectralAbscissaGap lam * t) +
          (V.l2CondNumber / spectralAbscissaGap lam) * ‖B‖ *
            (1 - Real.exp (-spectralAbscissaGap lam * t)) *
            (lh * ψ wBar + Real.sqrt (ny : ℝ) * vBar))) := by
  have hff_t : IsFaultFreeAt φ ζ t := isFaultFreeAt_iff.mpr (isFaultFree_iff.mp hff t)
  have hres := sensorResidual_le_of_noisy_invApproxErrorNorm v ht hff_t hbne hxBar hxHat hyHat
    (hxX t ht) hxHatX hzZ hzHatZ hlhi0 hlipH hlipTStarHat
  have hzerr := norm_observer_error_le hA hV hdiag hz hzHat hff hbne hxX hxBarX hlh0 hlh
    hvBar hv ht
  have hstep : ψ wBar + invApproxErrorNorm TStar TStarHat (z t) + lη * ‖z t - zHat t‖ ≤
      ψ wBar + invApproxErrorNorm TStar TStarHat (z t) +
        lη * (‖z 0 - zHat 0‖ * V.l2CondNumber * Real.exp (-spectralAbscissaGap lam * t) +
          (V.l2CondNumber / spectralAbscissaGap lam) * ‖B‖ *
            (1 - Real.exp (-spectralAbscissaGap lam * t)) *
            (lh * ψ wBar + Real.sqrt (ny : ℝ) * vBar)) := by
    linarith [mul_le_mul_of_nonneg_left hzerr hlη0]
  linarith [mul_le_mul_of_nonneg_left hstep hlhi0]

/-- **General sensor residual upper bound for noisy KKL systems (a.e. form on $[0, \infty)$).** -/
theorem sensorResidual_general_noisy_ae_le
    (hA : A.IsHurwitzStable) (hV : IsUnit V.det)
    (hdiag : A.map (algebraMap ℝ ℂ) = V * Matrix.diagonal lam * V⁻¹)
    (hz : IsObserverTrajectory A B (fun s ↦ h (xBar s)) z)
    (hzHat : IsObserverTrajectory A B (measuredOutput h φ x v ζ) zHat)
    (hff : IsFaultFree φ ζ) (hbne : HasBoundedNoiseEffect x xBar ψ wBar)
    (hxX : ∀ s, 0 ≤ s → x s ∈ X) (hxBarX : ∀ s, 0 ≤ s → xBar s ∈ X)
    (hlh0 : 0 ≤ lh) (hlh : ∀ a ∈ X, ∀ b ∈ X, ‖h a - h b‖ ≤ lh * ‖a - b‖)
    (hvBar : 0 ≤ vBar) (hv : IsCoordEssBounded v vBar)
    (hxBar : ∀ s, 0 ≤ s → xBar s = TStar (z s))
    (hxHat : ∀ s, 0 ≤ s → xHat s = TStarHat (zHat s))
    (hyHat : ∀ s, 0 ≤ s → yHat s = h (xHat s)) (hxHatX : ∀ s, 0 ≤ s → xHat s ∈ X)
    (hzZ : ∀ s, 0 ≤ s → z s ∈ Z) (hzHatZ : ∀ s, 0 ≤ s → zHat s ∈ Z)
    (hlhi0 : 0 ≤ lhi) (hlipH : ∀ a ∈ X, ∀ b ∈ X, |h a i - h b i| ≤ lhi * ‖a - b‖)
    (hlη0 : 0 ≤ lη) (hlipTStarHat : ∀ a ∈ Z, ∀ b ∈ Z, ‖TStarHat a - TStarHat b‖ ≤ lη * ‖a - b‖) :
    ∀ᵐ s ∂volume.restrict (Ici 0),
      sensorResidual (measuredOutput h φ x v ζ) yHat i s ≤
        vBar + lhi * (ψ wBar + invApproxErrorNorm TStar TStarHat (z s) +
          lη * (‖z 0 - zHat 0‖ * V.l2CondNumber * Real.exp (-spectralAbscissaGap lam * s) +
            (V.l2CondNumber / spectralAbscissaGap lam) * ‖B‖ *
              (1 - Real.exp (-spectralAbscissaGap lam * s)) *
              (lh * ψ wBar + Real.sqrt (ny : ℝ) * vBar))) := by
  rw [ae_restrict_iff' measurableSet_Ici]
  filter_upwards [hv.ae_abs_apply_le hvBar i] with s hvs hs
  exact sensorResidual_general_noisy_le_pointwise hA hV hdiag hz hzHat hff hbne hxX hxBarX hlh0
    hlh hvBar hv hs (hxBar s hs) (hxHat s hs) (hyHat s hs) (hxHatX s hs) (hzZ s hs) (hzHatZ s hs)
    hlhi0 hlipH hlη0 hlipTStarHat hvs

end GeneralResidualBounds

end Papers.arxiv_2304_08837
