module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daan Huybrechs, Lloyd N. Trefethen,
   "Sigmoid functions and multiscale resolution of singularities", arXiv:2303.01967,
   https://arxiv.org/abs/2303.01967v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_01967.SigmoidRational
public import Mathlib.Analysis.Complex.Conformal
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Complex.Harmonic.Analytic
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.Analysis.InnerProductSpace.Harmonic.Isometry
import TauCeti.Analysis.InnerProductSpace.Harmonic.Subharmonic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Scale Separation and Conformal Strip Potential Theory

This module formalizes Section 4 ("The physics of $s = \log(x)$: separation of scales") of Daan
Huybrechs and Lloyd N. Trefethen, *Sigmoid functions and multiscale resolution of singularities*
(`arXiv:2303.01967`), under standard Lean axioms.

1. **Scale Activity & Exponential Decoupling**: Under $x = e^s$, $s_k = \log \varepsilon_k$,
   `scaleActivity` $= \frac{1}{4}\mathrm{sech}^2((s - s_k)/2)$ peaks uniquely at $s = s_k$ with
   value $1/4$ and decays as $e^{-|s - s_k|}$, with exponential cross-scale inactivity for
   `poleTerm` and multi-pole decoupling bound `sum_scaleActivity_ne_le`.
2. **Conformal Map & Strip Geometry**: `Complex.log` maps `upperHalfPlane` conformally and
   bijectively onto `openStripZeroPi`, sending $\varepsilon_k > 0$ to $s_k$ on $\mathrm{Im}\,s = 0$
   and $-\varepsilon_k < 0$ to the pole $s_k + \pi i$ on $\mathrm{Im}\,s = \pi$.
3. **Potential Theory / St. Venant Decay**: `stripPoleHarmonicKernel` is harmonic on
   `openStripZeroPi`, vanishes on the boundary away from $s_k + \pi i$, and decays as
   $O(e^{-|\mathrm{Re}\,s - s_k|})$. Bounded harmonic functions on `semiStripOpen a` or
   `stripExteriorOpen sₖ R` vanishing on both horizontal edges decay exponentially along the
   strip (`abs_harmonic_semiStrip_le_exp_decay`, `abs_harmonic_strip_exterior_le_exp_decay`,
   sharp on `stripEigenmode`).
4. **Conformal Invariance & Helmholtz Corner Shut-Off**: Holomorphic pullback satisfies
   $\Delta(u \circ \varphi)(s) = \lVert\varphi'(s)\rVert^2 (\Delta u)(\varphi(s))$; under
   $x = e^s$, $\Delta u + k^2 u = 0$ becomes
   $\Delta(u \circ \exp)(s) + k^2 e^{2\mathrm{Re}\,s}(u \circ \exp)(s) = 0$.

## Main declarations

* `Papers.arxiv_2303_01967.scaleActivity`, `Papers.arxiv_2303_01967.mul_abs_deriv_poleTerm_eq`,
  `Papers.arxiv_2303_01967.scaleActivity_le_exp_neg_abs`,
  `Papers.arxiv_2303_01967.one_sub_poleTerm_exp_bounds`,
  `Papers.arxiv_2303_01967.poleTerm_exp_le_exp_neg_sub`,
  `Papers.arxiv_2303_01967.sum_scaleActivity_ne_le`: scale activity and exponential
  cross-scale decoupling of separated poles.
* `Papers.arxiv_2303_01967.upperHalfPlane`, `Papers.arxiv_2303_01967.openStripZeroPi`,
  `Papers.arxiv_2303_01967.bijOn_log_upperHalfPlane_openStripZeroPi`,
  `Papers.arxiv_2303_01967.conformalAt_log_of_mem_upperHalfPlane`,
  `Papers.arxiv_2303_01967.log_neg_ofReal_eq`,
  `Papers.arxiv_2303_01967.complexFermiLogistic`: conformal map from the upper half-plane to the
  strip $0 < \mathrm{Im}\,s < \pi$.
* `Papers.arxiv_2303_01967.stripPoleHarmonicKernel`,
  `Papers.arxiv_2303_01967.harmonicOnNhd_stripPoleHarmonicKernel`,
  `Papers.arxiv_2303_01967.stripPoleHarmonicKernel_le_of_two_le_abs`,
  `Papers.arxiv_2303_01967.stripExteriorOpen`, `Papers.arxiv_2303_01967.stripExteriorClosed`,
  `Papers.arxiv_2303_01967.abs_harmonic_semiStrip_le_exp_decay`,
  `Papers.arxiv_2303_01967.abs_harmonic_strip_exterior_le_exp_decay`,
  `Papers.arxiv_2303_01967.abs_harmonic_semiStrip_le_sharp_sin_exp`,
  `Papers.arxiv_2303_01967.stripEigenmode`: St. Venant exponential decay along the strip.
* `Papers.arxiv_2303_01967.laplacian_comp_holomorphic`,
  `Papers.arxiv_2303_01967.laplacian_comp_exp`,
  `Papers.arxiv_2303_01967.harmonicOnNhd_comp_exp_openStripZeroPi_iff`,
  `Papers.arxiv_2303_01967.SolvesHelmholtzOn`,
  `Papers.arxiv_2303_01967.solvesHelmholtzOn_upperHalfPlane_iff_strip`,
  `Papers.arxiv_2303_01967.tendsto_helmholtzStripCoeff_atBot`,
  `Papers.arxiv_2303_01967.abs_laplacian_comp_exp_le_of_solvesHelmholtzOn`: conformal
  invariance of Laplace's equation and corner shut-off for the Helmholtz equation.

## Source correspondence

From Section 4 (`p.tex:274-327`) of `arXiv:2303.01967`:
* Scale activity & decoupling (`p.tex:279-288`): `hasDerivAt_fermiLogistic`,
  `hasDerivAt_poleTerm`, `mul_abs_deriv_poleTerm_eq`, `scaleActivity`, `scaleActivity_eq`,
  `scaleActivity_eq_inv_four_mul_cosh_sq`, `scaleActivity_le_one_fourth`,
  `scaleActivity_eq_one_fourth_iff`, `scaleActivity_le_exp_neg_abs`,
  `one_sub_poleTerm_exp_bounds`, `poleTerm_exp_le_exp_neg_sub`, `sum_scaleActivity_ne_le`.
* Conformal strip map (`p.tex:289-315`): `upperHalfPlane`, `openStripZeroPi`,
  `bijOn_log_upperHalfPlane_openStripZeroPi`, `bijOn_exp_openStripZeroPi_upperHalfPlane`,
  `conformalAt_log_of_mem_upperHalfPlane`, `conformalAt_exp`, `log_ofReal_eq_of_pos`,
  `exp_ofReal_log`, `log_neg_ofReal_eq`, `exp_ofReal_log_add_pi_I`, `complexFermiLogistic`,
  `differentiableOn_complexFermiLogistic`, `one_add_exp_sub_pole_eq_zero`.
* Strip potential theory / St. Venant decay (`p.tex:300-303, 315-319`):
  `stripPoleHarmonicKernel`, `stripPoleHarmonicKernel_eq`,
  `harmonicOnNhd_stripPoleHarmonicKernel`, `stripPoleHarmonicKernel_midline_le`,
  `stripPoleHarmonicKernel_le_of_two_le_abs`, `semiStripOpen`, `semiStripClosed`,
  `stripExteriorOpen`, `stripExteriorClosed`, `abs_harmonic_semiStrip_le_exp_decay`,
  `abs_harmonic_strip_exterior_le_exp_decay`, `abs_harmonic_semiStrip_le_sharp_sin_exp`,
  `stripEigenmode`.
* Conformal Laplacian & Helmholtz shut-off (`p.tex:320-327`): `laplacian_comp_holomorphic`,
  `laplacian_comp_exp`, `harmonicOnNhd_comp_exp_openStripZeroPi_iff`, `SolvesHelmholtzOn`,
  `solvesHelmholtzOn_upperHalfPlane_iff_strip`, `helmholtzStripCoeff`,
  `tendsto_helmholtzStripCoeff_atBot`, `abs_laplacian_comp_exp_le_of_solvesHelmholtzOn`,
  `helmholtzPlaneWave`.

## Formalization Notes

None.
-/

public section

open Filter Set
open scoped Topology Real

namespace Papers.arxiv_2303_01967

/-! ### 1. Scale Activity and Exponential Decoupling of Separated Poles -/

section ScaleSeparation

/-- Exact derivative of the Fermi--Dirac / logistic function `fermiLogistic s₀` at `s`. -/
theorem hasDerivAt_fermiLogistic (s₀ s : ℝ) :
    HasDerivAt (fermiLogistic s₀) (-Real.exp (s - s₀) / (1 + Real.exp (s - s₀)) ^ 2) s := by
  have hfun : fermiLogistic s₀ = (fun t ↦ 1 + Real.exp (t - s₀))⁻¹ :=
    funext fun t ↦ by rw [fermiLogistic_def, one_div]; rfl
  rw [hfun]
  have hexp : HasDerivAt (fun t : ℝ ↦ 1 + Real.exp (t - s₀)) (Real.exp (s - s₀)) s := by
    simpa [one_mul] using (((hasDerivAt_id s).sub_const s₀).exp).const_add 1
  simpa [neg_div] using hexp.inv (by positivity : 1 + Real.exp (s - s₀) ≠ 0)

/-- Exact derivative of the rational pole term `poleTerm ε` at `x ≥ 0` for `ε > 0`. -/
theorem hasDerivAt_poleTerm {ε x : ℝ} (hε : 0 < ε) (hx : 0 ≤ x) :
    HasDerivAt (poleTerm ε) (-(1 / ε) / (1 + x / ε) ^ 2) x := by
  have hfun : poleTerm ε = (fun t ↦ 1 + t / ε)⁻¹ :=
    funext fun t ↦ by rw [poleTerm_def, one_div]; rfl
  rw [hfun]
  have hlin : HasDerivAt (fun t : ℝ ↦ 1 + t / ε) (1 / ε) x := by
    simpa using ((hasDerivAt_id x).div_const ε).const_add 1
  simpa [neg_div] using hlin.inv (add_pos_of_pos_of_nonneg one_pos (div_nonneg hx hε.le)).ne'

/-- Logarithmic-scale Jacobian identity relating `poleTerm ε` at `x > 0` to
`fermiLogistic (Real.log ε)` at `Real.log x`. -/
theorem mul_abs_deriv_poleTerm_eq {ε x : ℝ} (hε : 0 < ε) (hx : 0 < x) :
    x * |deriv (poleTerm ε) x| = |deriv (fermiLogistic (Real.log ε)) (Real.log x)| := by
  rw [(hasDerivAt_poleTerm hε hx.le).deriv,
    (hasDerivAt_fermiLogistic (Real.log ε) (Real.log x)).deriv,
    show Real.exp (Real.log x - Real.log ε) = x / ε by
      rw [Real.exp_sub, Real.exp_log hx, Real.exp_log hε]]
  simp only [abs_div, abs_neg, abs_one, abs_of_pos hε,
    abs_of_pos (div_pos hx hε), abs_of_pos (sq_pos_of_pos (by positivity : 0 < 1 + x / ε))]
  ring

/-- Scale activity $\lvert \frac{d}{ds}\frac{1}{1 + e^{s - s_0}} \rvert$ at center $s_0$. -/
noncomputable def scaleActivity (s₀ s : ℝ) : ℝ := |deriv (fermiLogistic s₀) s|

theorem scaleActivity_def (s₀ s : ℝ) :
    scaleActivity s₀ s = |deriv (fermiLogistic s₀) s| := by rfl

/-- Explicit rational-exponential formula for `scaleActivity s₀ s`. -/
theorem scaleActivity_eq (s₀ s : ℝ) :
    scaleActivity s₀ s = Real.exp (s - s₀) / (1 + Real.exp (s - s₀)) ^ 2 := by
  rw [scaleActivity_def, (hasDerivAt_fermiLogistic s₀ s).deriv, neg_div, abs_neg,
    abs_of_pos (by positivity)]

/-- Hyperbolic-secant representation `scaleActivity s₀ s = 1 / (4 * cosh ((s - s₀) / 2) ^ 2)`. -/
theorem scaleActivity_eq_inv_four_mul_cosh_sq (s₀ s : ℝ) :
    scaleActivity s₀ s = 1 / (4 * Real.cosh ((s - s₀) / 2) ^ 2) := by
  rw [scaleActivity_eq, Real.cosh_eq, Real.exp_neg]
  have he : 0 < Real.exp ((s - s₀) / 2) := Real.exp_pos _
  have hsq : Real.exp ((s - s₀) / 2) ^ 2 = Real.exp (s - s₀) := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  field_simp [he.ne', (by positivity : 1 + Real.exp (s - s₀) ≠ 0),
    (by positivity : Real.exp ((s - s₀) / 2) + (Real.exp ((s - s₀) / 2))⁻¹ ≠ 0)]
  rw [← hsq]; ring

/-- `scaleActivity s₀ s` is everywhere strictly positive. -/
theorem scaleActivity_pos (s₀ s : ℝ) : 0 < scaleActivity s₀ s := by
  rw [scaleActivity_eq]; positivity

/-- At its center `s = s₀`, `scaleActivity` attains the peak value `1 / 4`. -/
theorem scaleActivity_self (s₀ : ℝ) : scaleActivity s₀ s₀ = 1 / 4 := by
  rw [scaleActivity_eq, sub_self, Real.exp_zero]; norm_num

/-- Global upper bound `scaleActivity s₀ s ≤ 1 / 4`. -/
theorem scaleActivity_le_one_fourth (s₀ s : ℝ) : scaleActivity s₀ s ≤ 1 / 4 := by
  rw [scaleActivity_eq, div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith [sq_nonneg (1 - Real.exp (s - s₀))]

/-- Strict uniqueness of the peak: `scaleActivity s₀ s = 1 / 4` if and only if `s = s₀`. -/
theorem scaleActivity_eq_one_fourth_iff (s₀ s : ℝ) : scaleActivity s₀ s = 1 / 4 ↔ s = s₀ := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]; exact scaleActivity_self s₀⟩
  rw [scaleActivity_eq, div_eq_div_iff (by positivity) (by norm_num)] at h
  have hexp : Real.exp (s - s₀) = 1 := by
    linarith [sq_eq_zero_iff.mp (by linarith : (1 - Real.exp (s - s₀)) ^ 2 = 0)]
  exact sub_eq_zero.mp (Real.exp_injective (hexp.trans Real.exp_zero.symm))

/-- Exponential decoupling bound `scaleActivity sₖ sⱼ ≤ exp (-|sⱼ - sₖ|)`. -/
theorem scaleActivity_le_exp_neg_abs (sₖ sⱼ : ℝ) :
    scaleActivity sₖ sⱼ ≤ Real.exp (-|sⱼ - sₖ|) := by
  rw [scaleActivity_eq]
  rcases le_total 0 (sⱼ - sₖ) with h | h
  · rw [abs_of_nonneg h, Real.exp_neg]
    have hexp : 0 < Real.exp (sⱼ - sₖ) := Real.exp_pos _
    have hden : Real.exp (sⱼ - sₖ) ^ 2 ≤ (1 + Real.exp (sⱼ - sₖ)) ^ 2 := by gcongr; linarith
    calc Real.exp (sⱼ - sₖ) / (1 + Real.exp (sⱼ - sₖ)) ^ 2
        ≤ Real.exp (sⱼ - sₖ) / Real.exp (sⱼ - sₖ) ^ 2 :=
          div_le_div_of_nonneg_left hexp.le (sq_pos_of_pos hexp) hden
      _ = (Real.exp (sⱼ - sₖ))⁻¹ := by rw [sq, div_mul_cancel_left₀ hexp.ne']
  · rw [abs_of_nonpos h, neg_neg]
    exact div_le_self (Real.exp_pos _).le (by nlinarith [Real.exp_pos (sⱼ - sₖ)])

/-- Near-origin cross-scale inactivity for `x_j = exp sⱼ` and `ε_k = exp sₖ`. -/
theorem one_sub_poleTerm_exp_bounds (sₖ sⱼ : ℝ) :
    0 ≤ 1 - poleTerm (Real.exp sₖ) (Real.exp sⱼ) ∧
      1 - poleTerm (Real.exp sₖ) (Real.exp sⱼ) ≤ Real.exp (sⱼ - sₖ) := by
  have hb := one_sub_poleTerm_bounds (Real.exp_pos sₖ) (Real.exp_pos sⱼ).le
  rwa [← Real.exp_sub] at hb

/-- Large-`x` cross-scale inactivity for `x_j = exp sⱼ` and `ε_k = exp sₖ`. -/
theorem poleTerm_exp_le_exp_neg_sub (sₖ sⱼ : ℝ) :
    poleTerm (Real.exp sₖ) (Real.exp sⱼ) ≤ Real.exp (-(sⱼ - sₖ)) := by
  have h := poleTerm_le_div (Real.exp_pos sₖ) (Real.exp_pos sⱼ)
  rwa [← Real.exp_sub, show sₖ - sⱼ = -(sⱼ - sₖ) by ring] at h

private lemma mul_le_sub_of_sep {n : ℕ} {Δ : ℝ} (s₀ : Fin n → ℝ)
    (hsep : ∀ i j : Fin n, i < j → Δ ≤ s₀ j - s₀ i) (i : Fin n) :
    ∀ (m : ℕ) (hi : i.1 + m < n), (m : ℝ) * Δ ≤ s₀ ⟨i.1 + m, hi⟩ - s₀ i
  | 0, hi => by
      rw [show (⟨i.1 + 0, hi⟩ : Fin n) = i from Fin.ext (add_zero _)]
      simp
  | m + 1, hi => by
      have hi' : i.1 + m < n := by omega
      have h1 := mul_le_sub_of_sep s₀ hsep i m hi'
      have hlt : (⟨i.1 + m, hi'⟩ : Fin n) < ⟨i.1 + (m + 1), hi⟩ :=
        Fin.mk_lt_mk.mpr (Nat.lt_succ_self _)
      have h2 := hsep ⟨i.1 + m, hi'⟩ ⟨i.1 + (m + 1), hi⟩ hlt
      push_cast
      linarith

private lemma sum_range_pow_succ_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (N : ℕ) :
    ∑ m ∈ Finset.range N, r ^ (m + 1) ≤ r / (1 - r) := by
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  have hsum : ∑ m ∈ Finset.range N, r ^ (m + 1) = r * ∑ m ∈ Finset.range N, r ^ m := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    ring
  rw [hsum, geom_sum_eq hr1.ne N]
  have hgeom : (r ^ N - 1) / (r - 1) ≤ 1 / (1 - r) := by
    rw [show (r ^ N - 1) / (r - 1) = (1 - r ^ N) / (1 - r) by
      have hne : r - 1 ≠ 0 := sub_ne_zero.mpr hr1.ne
      field_simp; ring]
    exact div_le_div_of_nonneg_right (sub_le_self 1 (pow_nonneg hr0 N)) h1r.le
  calc r * ((r ^ N - 1) / (r - 1))
      ≤ r * (1 / (1 - r)) := mul_le_mul_of_nonneg_left hgeom hr0
    _ = r / (1 - r) := mul_one_div r (1 - r)

/-- Multi-pole exponential decoupling bound: if centers $s_0 < s_1 < \dots < s_{n-1}$ are
separated by at least $\Delta > 0$, then the total scale activity of all poles $k \ne j$ at
$s_j$ is bounded by $2 e^{-\Delta} / (1 - e^{-\Delta})$. -/
theorem sum_scaleActivity_ne_le {n : ℕ} {Δ : ℝ} (hΔ : 0 < Δ) (s₀ : Fin n → ℝ)
    (hsep : ∀ i j : Fin n, i < j → Δ ≤ s₀ j - s₀ i) (j : Fin n) :
    ∑ k ∈ Finset.univ.erase j, scaleActivity (s₀ k) (s₀ j) ≤
      2 * Real.exp (-Δ) / (1 - Real.exp (-Δ)) := by
  set r : ℝ := Real.exp (-Δ)
  have hr0 : 0 ≤ r := (Real.exp_pos (-Δ)).le
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hΔ)
  let L : Finset (Fin n) := Finset.univ.filter (· < j)
  let R : Finset (Fin n) := Finset.univ.filter (j < ·)
  have herase : Finset.univ.erase j = L ∪ R := by
    ext k
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
      Finset.mem_filter, true_and, L, R]
    exact ne_iff_lt_or_gt
  have hdisj : Disjoint L R :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ lt_asymm h1 h2
  let φ₁ : Fin n → ℕ := fun k ↦ j.1 - 1 - k.1
  have hφ₁_inj : Set.InjOn φ₁ (L : Set (Fin n)) := by
    intro k₁ hk₁ k₂ hk₂ heq
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, L] at hk₁ hk₂
    dsimp only [φ₁] at heq
    exact Fin.ext (by omega)
  have hφ₁_pt : ∀ k ∈ L, scaleActivity (s₀ k) (s₀ j) ≤ r ^ (φ₁ k + 1) := by
    intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, L] at hk
    have hlt1 : k.1 + (φ₁ k + 1) < n := by dsimp only [φ₁]; omega
    have hsub := mul_le_sub_of_sep s₀ hsep k (φ₁ k + 1) hlt1
    rw [show (⟨k.1 + (φ₁ k + 1), hlt1⟩ : Fin n) = j from
      Fin.ext (by dsimp only [φ₁]; omega)] at hsub
    have hnn : 0 ≤ s₀ j - s₀ k := le_trans (by positivity) hsub
    refine (scaleActivity_le_exp_neg_abs (s₀ k) (s₀ j)).trans ?_
    rw [abs_of_nonneg hnn, ← Real.exp_nat_mul (-Δ) (φ₁ k + 1)]
    exact Real.exp_le_exp.mpr (by linarith)
  have hL : ∑ k ∈ L, scaleActivity (s₀ k) (s₀ j) ≤ r / (1 - r) := by
    calc ∑ k ∈ L, scaleActivity (s₀ k) (s₀ j)
        ≤ ∑ k ∈ L, r ^ (φ₁ k + 1) := Finset.sum_le_sum hφ₁_pt
      _ = ∑ m ∈ L.image φ₁, r ^ (m + 1) :=
          (Finset.sum_image (f := fun m ↦ r ^ (m + 1)) hφ₁_inj).symm
      _ ≤ ∑ m ∈ Finset.range j.1, r ^ (m + 1) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.image_subset_iff.mpr fun k hk ↦ ?_)
            fun m _ _ ↦ pow_nonneg hr0 (m + 1)
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, L] at hk
          exact Finset.mem_range.mpr (by dsimp only [φ₁]; omega)
      _ ≤ r / (1 - r) := sum_range_pow_succ_le hr0 hr1 j.1
  let φ₂ : Fin n → ℕ := fun k ↦ k.1 - j.1 - 1
  have hφ₂_inj : Set.InjOn φ₂ (R : Set (Fin n)) := by
    intro k₁ hk₁ k₂ hk₂ heq
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, R] at hk₁ hk₂
    dsimp only [φ₂] at heq
    exact Fin.ext (by omega)
  have hφ₂_pt : ∀ k ∈ R, scaleActivity (s₀ k) (s₀ j) ≤ r ^ (φ₂ k + 1) := by
    intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, R] at hk
    have hlt2 : j.1 + (φ₂ k + 1) < n := by dsimp only [φ₂]; omega
    have hsub := mul_le_sub_of_sep s₀ hsep j (φ₂ k + 1) hlt2
    rw [show (⟨j.1 + (φ₂ k + 1), hlt2⟩ : Fin n) = k from
      Fin.ext (by dsimp only [φ₂]; omega)] at hsub
    have hnn : 0 ≤ s₀ k - s₀ j := le_trans (by positivity) hsub
    refine (scaleActivity_le_exp_neg_abs (s₀ k) (s₀ j)).trans ?_
    rw [abs_sub_comm, abs_of_nonneg hnn, ← Real.exp_nat_mul (-Δ) (φ₂ k + 1)]
    exact Real.exp_le_exp.mpr (by linarith)
  have hR : ∑ k ∈ R, scaleActivity (s₀ k) (s₀ j) ≤ r / (1 - r) := by
    calc ∑ k ∈ R, scaleActivity (s₀ k) (s₀ j)
        ≤ ∑ k ∈ R, r ^ (φ₂ k + 1) := Finset.sum_le_sum hφ₂_pt
      _ = ∑ m ∈ R.image φ₂, r ^ (m + 1) :=
          (Finset.sum_image (f := fun m ↦ r ^ (m + 1)) hφ₂_inj).symm
      _ ≤ ∑ m ∈ Finset.range n, r ^ (m + 1) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.image_subset_iff.mpr fun k hk ↦ ?_)
            fun m _ _ ↦ pow_nonneg hr0 (m + 1)
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, R] at hk
          exact Finset.mem_range.mpr (by dsimp only [φ₂]; omega)
      _ ≤ r / (1 - r) := sum_range_pow_succ_le hr0 hr1 n
  rw [herase, Finset.sum_union hdisj]
  calc (∑ k ∈ L, scaleActivity (s₀ k) (s₀ j)) + ∑ k ∈ R, scaleActivity (s₀ k) (s₀ j)
      ≤ r / (1 - r) + r / (1 - r) := add_le_add hL hR
    _ = 2 * r / (1 - r) := by ring

end ScaleSeparation

/-! ### 2. Conformal Map from the Upper Half-Plane to the Strip $(0, \pi)$ -/

section ConformalStripMap

/-- Open upper half-plane $\{z \in \mathbb{C} : 0 < \mathrm{Im}\,z\}$. -/
def upperHalfPlane : Set ℂ := {z : ℂ | 0 < z.im}

theorem upperHalfPlane_def : upperHalfPlane = {z : ℂ | 0 < z.im} := by rfl

@[simp, grind =]
theorem mem_upperHalfPlane_iff {z : ℂ} : z ∈ upperHalfPlane ↔ 0 < z.im := by rfl

/-- Openness of `upperHalfPlane`. -/
theorem isOpen_upperHalfPlane : IsOpen upperHalfPlane :=
  isOpen_lt continuous_const Complex.continuous_im

/-- `upperHalfPlane` is contained in the complex slit plane $\mathbb{C} \setminus (-\infty, 0]$. -/
theorem upperHalfPlane_subset_slitPlane : upperHalfPlane ⊆ Complex.slitPlane := fun _ hz ↦
  Complex.mem_slitPlane_iff.mpr (Or.inr (mem_upperHalfPlane_iff.mp hz).ne')

/-- Open horizontal strip $\{s \in \mathbb{C} : 0 < \mathrm{Im}\,s < \pi\}$. -/
def openStripZeroPi : Set ℂ := {s : ℂ | 0 < s.im ∧ s.im < Real.pi}

theorem openStripZeroPi_def : openStripZeroPi = {s : ℂ | 0 < s.im ∧ s.im < Real.pi} := by rfl

@[simp, grind =]
theorem mem_openStripZeroPi_iff {s : ℂ} : s ∈ openStripZeroPi ↔ 0 < s.im ∧ s.im < Real.pi := by
  rfl

/-- Openness of `openStripZeroPi`. -/
theorem isOpen_openStripZeroPi : IsOpen openStripZeroPi :=
  (isOpen_lt continuous_const Complex.continuous_im).inter
    (isOpen_lt Complex.continuous_im continuous_const)

/-- `Complex.exp (Complex.log z) = z` for all `z ∈ upperHalfPlane`. -/
theorem exp_log_of_mem_upperHalfPlane {z : ℂ} (hz : z ∈ upperHalfPlane) :
    Complex.exp (Complex.log z) = z :=
  Complex.exp_log (Complex.slitPlane_ne_zero (upperHalfPlane_subset_slitPlane hz))

/-- `Complex.log (Complex.exp s) = s` for all `s ∈ openStripZeroPi`. -/
theorem log_exp_of_mem_openStripZeroPi {s : ℂ} (hs : s ∈ openStripZeroPi) :
    Complex.log (Complex.exp s) = s := by
  rw [mem_openStripZeroPi_iff] at hs
  exact Complex.log_exp (by linarith [Real.pi_pos]) hs.2.le

/-- `Complex.log` maps `upperHalfPlane` into `openStripZeroPi`. -/
theorem mapsTo_log_upperHalfPlane_openStripZeroPi :
    Set.MapsTo Complex.log upperHalfPlane openStripZeroPi := fun z hz ↦ by
  rw [mem_upperHalfPlane_iff] at hz; rw [mem_openStripZeroPi_iff, Complex.log_im]
  exact ⟨lt_of_le_of_ne (Complex.arg_nonneg_iff.mpr hz.le)
      (Ne.symm fun h ↦ hz.ne' (Complex.arg_eq_zero_iff.mp h).2),
    Complex.arg_lt_pi_iff.mpr (Or.inr hz.ne')⟩

/-- `Complex.exp` maps `openStripZeroPi` into `upperHalfPlane`. -/
theorem mapsTo_exp_openStripZeroPi_upperHalfPlane :
    Set.MapsTo Complex.exp openStripZeroPi upperHalfPlane := fun s hs ↦ by
  rw [mem_openStripZeroPi_iff] at hs; rw [mem_upperHalfPlane_iff, Complex.exp_im]
  exact mul_pos (Real.exp_pos s.re) (Real.sin_pos_of_pos_of_lt_pi hs.1 hs.2)

/-- `Complex.log` is a bijection from `upperHalfPlane` onto `openStripZeroPi`. -/
theorem bijOn_log_upperHalfPlane_openStripZeroPi :
    Set.BijOn Complex.log upperHalfPlane openStripZeroPi :=
  Set.BijOn.mk mapsTo_log_upperHalfPlane_openStripZeroPi
    (fun _ hx _ hy hxy ↦ by
      rw [← exp_log_of_mem_upperHalfPlane hx, ← exp_log_of_mem_upperHalfPlane hy, hxy])
    (fun s hs ↦ ⟨Complex.exp s, mapsTo_exp_openStripZeroPi_upperHalfPlane hs,
      log_exp_of_mem_openStripZeroPi hs⟩)

/-- `Complex.exp` is a bijection from `openStripZeroPi` onto `upperHalfPlane`. -/
theorem bijOn_exp_openStripZeroPi_upperHalfPlane :
    Set.BijOn Complex.exp openStripZeroPi upperHalfPlane :=
  Set.BijOn.mk mapsTo_exp_openStripZeroPi_upperHalfPlane
    (fun _ hx _ hy hxy ↦ by
      rw [← log_exp_of_mem_openStripZeroPi hx, ← log_exp_of_mem_openStripZeroPi hy, hxy])
    (fun z hz ↦ ⟨Complex.log z, mapsTo_log_upperHalfPlane_openStripZeroPi hz,
      exp_log_of_mem_upperHalfPlane hz⟩)

/-- Holomorphicity of `Complex.log` on `upperHalfPlane`. -/
theorem differentiableOn_log_upperHalfPlane : DifferentiableOn ℂ Complex.log upperHalfPlane :=
  fun _ hz ↦
    (Complex.differentiableAt_log (upperHalfPlane_subset_slitPlane hz)).differentiableWithinAt

/-- Holomorphicity of `Complex.exp` on `openStripZeroPi`. -/
theorem differentiableOn_exp_openStripZeroPi : DifferentiableOn ℂ Complex.exp openStripZeroPi :=
  Complex.differentiable_exp.differentiableOn

/-- Conformality of `Complex.log` at every point `z ∈ upperHalfPlane`. -/
theorem conformalAt_log_of_mem_upperHalfPlane {z : ℂ} (hz : z ∈ upperHalfPlane) :
    ConformalAt Complex.log z := by
  have hslit := upperHalfPlane_subset_slitPlane hz
  refine (Complex.differentiableAt_log hslit).conformalAt ?_
  rw [Complex.deriv_log hslit]; exact inv_ne_zero (Complex.slitPlane_ne_zero hslit)

/-- Global conformality of `Complex.exp` at every `s : ℂ`. -/
theorem conformalAt_exp (s : ℂ) : ConformalAt Complex.exp s :=
  Complex.differentiableAt_exp.conformalAt (by rw [Complex.deriv_exp]; exact Complex.exp_ne_zero s)

/-- Boundary mapping of `ε > 0` to `Real.log ε` on $\mathrm{Im}\,s = 0$. -/
theorem log_ofReal_eq_of_pos {ε : ℝ} (hε : 0 < ε) : Complex.log (ε : ℂ) = (Real.log ε : ℂ) :=
  (Complex.ofReal_log hε.le).symm

/-- Inverse boundary mapping of `Real.log ε` back to `ε > 0`. -/
theorem exp_ofReal_log {ε : ℝ} (hε : 0 < ε) : Complex.exp (Real.log ε : ℂ) = (ε : ℂ) := by
  rw [← Complex.ofReal_exp, Real.exp_log hε]

/-- Boundary mapping of `-ε < 0` (`ε > 0`) to `Real.log ε + π i` on $\mathrm{Im}\,s = \pi$. -/
theorem log_neg_ofReal_eq {ε : ℝ} (hε : 0 < ε) :
    Complex.log (-(ε : ℂ)) = (Real.log ε : ℂ) + Real.pi * Complex.I := by
  rw [Complex.log, norm_neg, Complex.norm_of_nonneg hε.le, ← Complex.ofReal_neg,
    Complex.arg_ofReal_of_neg (neg_lt_zero.mpr hε)]

/-- Inverse boundary mapping of `Real.log ε + π i` back to `-ε`. -/
theorem exp_ofReal_log_add_pi_I {ε : ℝ} (hε : 0 < ε) :
    Complex.exp ((Real.log ε : ℂ) + Real.pi * Complex.I) = -(ε : ℂ) := by
  rw [Complex.exp_add, exp_ofReal_log hε, Complex.exp_pi_mul_I, mul_neg_one]

/-- Complexified Fermi--Dirac / pole kernel `s ↦ 1 / (1 + exp (s - sₖ))` on `ℂ`. -/
noncomputable def complexFermiLogistic (sₖ : ℝ) (s : ℂ) : ℂ :=
  1 / (1 + Complex.exp (s - (sₖ : ℂ)))

theorem complexFermiLogistic_def (sₖ : ℝ) (s : ℂ) :
    complexFermiLogistic sₖ s = 1 / (1 + Complex.exp (s - (sₖ : ℂ))) := by rfl

/-- Restriction of `complexFermiLogistic sₖ` to the real axis recovers `fermiLogistic sₖ`. -/
theorem complexFermiLogistic_ofReal (sₖ s : ℝ) :
    complexFermiLogistic sₖ (s : ℂ) = (fermiLogistic sₖ s : ℂ) := by
  rw [complexFermiLogistic_def, fermiLogistic_def, ← Complex.ofReal_sub, ← Complex.ofReal_exp]
  push_cast; rfl

/-- Pullback identity `1 / (1 + exp s / exp sₖ) = complexFermiLogistic sₖ s`. -/
theorem one_div_one_add_exp_div_exp_eq_complexFermiLogistic (sₖ : ℝ) (s : ℂ) :
    1 / (1 + Complex.exp s / (Real.exp sₖ : ℂ)) = complexFermiLogistic sₖ s := by
  rw [complexFermiLogistic_def, Complex.exp_sub, Complex.ofReal_exp]

/-- The denominator `1 + Complex.exp (s - sₖ)` never vanishes on `openStripZeroPi`. -/
theorem one_add_exp_sub_ne_zero_of_mem_openStripZeroPi {s : ℂ} (hs : s ∈ openStripZeroPi)
    (sₖ : ℝ) : 1 + Complex.exp (s - (sₖ : ℂ)) ≠ 0 := fun h0 ↦ by
  rw [mem_openStripZeroPi_iff] at hs
  have him := congrArg Complex.im (eq_neg_of_add_eq_zero_right h0)
  rw [Complex.exp_im, Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im,
    sub_zero, Complex.neg_im, Complex.one_im, neg_zero] at him
  linarith [mul_pos (Real.exp_pos (s.re - sₖ)) (Real.sin_pos_of_pos_of_lt_pi hs.1 hs.2)]

/-- Holomorphicity of `complexFermiLogistic sₖ` on `openStripZeroPi`. -/
theorem differentiableOn_complexFermiLogistic (sₖ : ℝ) :
    DifferentiableOn ℂ (complexFermiLogistic sₖ) openStripZeroPi := by
  have hfun : complexFermiLogistic sₖ = fun s ↦ 1 / (1 + Complex.exp (s - (sₖ : ℂ))) :=
    funext (complexFermiLogistic_def sₖ)
  rw [hfun]
  refine (differentiableOn_const (1 : ℂ)).div ?_ fun s hs ↦
    one_add_exp_sub_ne_zero_of_mem_openStripZeroPi hs sₖ
  exact (differentiableOn_const (1 : ℂ)).add
    (Complex.differentiable_exp.comp (differentiable_id.sub_const (sₖ : ℂ))).differentiableOn

/-- Vanishing of `1 + Complex.exp (s - sₖ)` at the upper-edge pole `sₖ + π i`. -/
theorem one_add_exp_sub_pole_eq_zero (sₖ : ℝ) :
    1 + Complex.exp (((sₖ : ℂ) + Real.pi * Complex.I) - (sₖ : ℂ)) = 0 := by
  rw [add_sub_cancel_left, Complex.exp_pi_mul_I, add_neg_cancel]

end ConformalStripMap

/-! ### 3. Potential Theory and St. Venant Exponential Decay on the Strip -/

section StripPotentialTheory

/-- Strip harmonic influence kernel `-(1 / π) * Im (complexFermiLogistic sₖ s)`. -/
noncomputable def stripPoleHarmonicKernel (sₖ : ℝ) (s : ℂ) : ℝ :=
  -(1 / Real.pi) * (complexFermiLogistic sₖ s).im

theorem stripPoleHarmonicKernel_def (sₖ : ℝ) (s : ℂ) :
    stripPoleHarmonicKernel sₖ s = -(1 / Real.pi) * (complexFermiLogistic sₖ s).im := by rfl

/-- Closed-form strip Poisson kernel formula
$\sin(\mathrm{Im}\,s) / (2\pi (\cosh(\mathrm{Re}\,s - s_k) + \cos(\mathrm{Im}\,s)))$ on
$\mathbb{C}$. -/
theorem stripPoleHarmonicKernel_eq (sₖ : ℝ) (s : ℂ) :
    stripPoleHarmonicKernel sₖ s =
      Real.sin s.im / (2 * Real.pi * (Real.cosh (s.re - sₖ) + Real.cos s.im)) := by
  rw [stripPoleHarmonicKernel_def, complexFermiLogistic_def]
  set u : ℝ := s.re - sₖ; set v : ℝ := s.im; set z : ℂ := 1 + Complex.exp (s - (sₖ : ℂ))
  have hz_re : z.re = 1 + Real.exp u * Real.cos v := by simp [z, Complex.exp_re, u, v]
  have hz_im : z.im = Real.exp u * Real.sin v := by simp [z, Complex.exp_im, u, v]
  have h1div_im : (1 / z).im = -z.im / (z.re ^ 2 + z.im ^ 2) := by
    rw [one_div, Complex.inv_im, Complex.normSq_apply, ← sq, ← sq, neg_div]
  have hnormsq : z.re ^ 2 + z.im ^ 2 = 1 + 2 * Real.exp u * Real.cos v + Real.exp u ^ 2 := by
    rw [hz_re, hz_im]; nlinarith [Real.sin_sq_add_cos_sq v]
  have he : 0 < Real.exp u := Real.exp_pos u
  have hden_eq : 2 * (Real.cosh u + Real.cos v) * Real.exp u =
      1 + 2 * Real.exp u * Real.cos v + Real.exp u ^ 2 := by
    rw [Real.cosh_eq, Real.exp_neg]; field_simp [he.ne']; ring
  rw [h1div_im, hnormsq, hz_im]
  by_cases hzero : 1 + 2 * Real.exp u * Real.cos v + Real.exp u ^ 2 = 0
  · have hden0 : Real.cosh u + Real.cos v = 0 :=
      (mul_eq_zero.mp ((mul_eq_zero.mp (hden_eq.trans hzero)).resolve_right he.ne')).resolve_left
        two_ne_zero
    rw [hzero, hden0, mul_zero, div_zero, mul_zero, div_zero]
  · have hden_ne : Real.cosh u + Real.cos v ≠ 0 := fun hcc ↦ hzero <| by
      rw [← hden_eq, hcc, mul_zero, zero_mul]
    have hden_eq' : 1 + Real.exp u * 2 * Real.cos v + Real.exp u ^ 2 =
        2 * (Real.cosh u + Real.cos v) * Real.exp u := by linear_combination -hden_eq
    field_simp [Real.pi_ne_zero, hzero, hden_ne]
    rw [hden_eq']; field_simp [he.ne', hden_ne]

/-- Harmonicity of `stripPoleHarmonicKernel sₖ` on `openStripZeroPi`. -/
theorem harmonicOnNhd_stripPoleHarmonicKernel (sₖ : ℝ) :
    InnerProductSpace.HarmonicOnNhd (stripPoleHarmonicKernel sₖ) openStripZeroPi := by
  intro s hs
  have han : AnalyticAt ℂ (complexFermiLogistic sₖ) s :=
    (differentiableOn_complexFermiLogistic sₖ).analyticAt (isOpen_openStripZeroPi.mem_nhds hs)
  have hfn : stripPoleHarmonicKernel sₖ =
      (-(1 / Real.pi) : ℝ) • (fun w ↦ (complexFermiLogistic sₖ w).im) :=
    funext fun w ↦ by rw [stripPoleHarmonicKernel_def]; rfl
  rw [hfn]; exact han.harmonicAt_im.const_smul

/-- Lower-edge boundary vanishing `stripPoleHarmonicKernel sₖ σ = 0` on $\mathrm{Im}\,s = 0$. -/
theorem stripPoleHarmonicKernel_ofReal (sₖ σ : ℝ) :
    stripPoleHarmonicKernel sₖ (σ : ℂ) = 0 := by
  rw [stripPoleHarmonicKernel_eq, Complex.ofReal_im, Real.sin_zero, zero_div]

/-- Upper-edge boundary vanishing `stripPoleHarmonicKernel sₖ (σ + π i) = 0` for `σ ≠ sₖ`. -/
theorem stripPoleHarmonicKernel_add_pi_mul_I {sₖ σ : ℝ} (hσ : σ ≠ sₖ) :
    stripPoleHarmonicKernel sₖ ((σ : ℂ) + Real.pi * Complex.I) = 0 := by
  rw [stripPoleHarmonicKernel_def, complexFermiLogistic_def]
  have hexp : Complex.exp (((σ : ℂ) + Real.pi * Complex.I) - (sₖ : ℂ)) =
      -((Real.exp (σ - sₖ) : ℝ) : ℂ) := by
    rw [show ((σ : ℂ) + Real.pi * Complex.I) - (sₖ : ℂ) = ((σ - sₖ : ℝ) : ℂ) + Real.pi * Complex.I
        by push_cast; ring, Complex.exp_add, Complex.exp_pi_mul_I, Complex.ofReal_exp, mul_neg_one]
  have hne : (1 - Real.exp (σ - sₖ) : ℝ) ≠ 0 := sub_ne_zero.mpr <| Ne.symm fun h ↦
    sub_ne_zero.mpr hσ (Real.exp_injective (h.trans Real.exp_zero.symm))
  have hreal : (1 : ℂ) / (1 + Complex.exp (((σ : ℂ) + Real.pi * Complex.I) - (sₖ : ℂ))) =
      ((1 / (1 - Real.exp (σ - sₖ)) : ℝ) : ℂ) := by rw [hexp]; push_cast; rfl
  rw [hreal, Complex.ofReal_im, mul_zero]

/-- Strict positivity of `stripPoleHarmonicKernel sₖ` throughout `openStripZeroPi`. -/
theorem stripPoleHarmonicKernel_pos {sₖ : ℝ} {s : ℂ} (hs : s ∈ openStripZeroPi) :
    0 < stripPoleHarmonicKernel sₖ s := by
  rw [mem_openStripZeroPi_iff] at hs; rw [stripPoleHarmonicKernel_eq]
  have hsin : 0 < Real.sin s.im := Real.sin_pos_of_pos_of_lt_pi hs.1 hs.2
  have hcos : -1 < Real.cos s.im := lt_of_le_of_ne (Real.neg_one_le_cos s.im) fun h ↦
    hsin.ne' (sq_eq_zero_iff.mp (by nlinarith [Real.sin_sq_add_cos_sq s.im, h]))
  exact div_pos hsin
    (mul_pos (mul_pos two_pos Real.pi_pos) (by linarith [Real.one_le_cosh (s.re - sₖ)]))

/-- Exact value of `stripPoleHarmonicKernel sₖ` along the midline $\mathrm{Im}\,s = \pi / 2$. -/
theorem stripPoleHarmonicKernel_midline (sₖ sⱼ : ℝ) :
    stripPoleHarmonicKernel sₖ ((sⱼ : ℂ) + (Real.pi / 2 : ℝ) * Complex.I) =
      1 / (2 * Real.pi * Real.cosh (sⱼ - sₖ)) := by
  rw [stripPoleHarmonicKernel_eq]
  have hre : ((sⱼ : ℂ) + (Real.pi / 2 : ℝ) * Complex.I).re = sⱼ := by simp
  have him : ((sⱼ : ℂ) + (Real.pi / 2 : ℝ) * Complex.I).im = Real.pi / 2 := by simp
  rw [hre, him, Real.sin_pi_div_two, Real.cos_pi_div_two, add_zero]

/-- Peak value `1 / (2π)` on the midline directly beneath the pole `sₖ + π i`. -/
theorem stripPoleHarmonicKernel_midline_peak (sₖ : ℝ) :
    stripPoleHarmonicKernel sₖ ((sₖ : ℂ) + (Real.pi / 2 : ℝ) * Complex.I) = 1 / (2 * Real.pi) := by
  rw [stripPoleHarmonicKernel_midline, sub_self, Real.cosh_zero, mul_one]

/-- Exponential decay of `stripPoleHarmonicKernel sₖ` along the strip midline. -/
theorem stripPoleHarmonicKernel_midline_le (sₖ sⱼ : ℝ) :
    stripPoleHarmonicKernel sₖ ((sⱼ : ℂ) + (Real.pi / 2 : ℝ) * Complex.I) ≤
      (1 / Real.pi) * Real.exp (-|sⱼ - sₖ|) := by
  rw [stripPoleHarmonicKernel_midline]
  have hexp_pos : 0 < Real.exp |sⱼ - sₖ| := Real.exp_pos _
  have hcosh_ge : Real.exp |sⱼ - sₖ| / 2 ≤ Real.cosh (sⱼ - sₖ) := by
    rw [← Real.cosh_abs, Real.cosh_eq]; linarith [Real.exp_pos (-|sⱼ - sₖ|)]
  refine (div_le_div_of_nonneg_left zero_le_one (by positivity)
    (mul_le_mul_of_nonneg_left hcosh_ge (by positivity))).trans_eq ?_
  rw [Real.exp_neg]; field_simp [Real.pi_ne_zero, hexp_pos.ne']

/-- Unconditional exponential decay of `stripPoleHarmonicKernel sₖ` across `openStripZeroPi`
whenever `|s.re - sₖ| ≥ 2`. -/
theorem stripPoleHarmonicKernel_le_of_two_le_abs {sₖ : ℝ} {s : ℂ} (hs : s ∈ openStripZeroPi)
    (hdist : 2 ≤ |s.re - sₖ|) :
    stripPoleHarmonicKernel sₖ s ≤ (2 * Real.sin s.im / Real.pi) * Real.exp (-|s.re - sₖ|) := by
  rw [mem_openStripZeroPi_iff] at hs; rw [stripPoleHarmonicKernel_eq]
  have hexp1 : (5 / 2 : ℝ) ≤ Real.exp 1 := by
    linarith [Real.quadratic_le_exp_of_nonneg (zero_le_one : (0 : ℝ) ≤ 1)]
  have hexp2 : (4 : ℝ) ≤ Real.exp 2 := by
    have h2 : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
    rw [h2]; nlinarith
  have hexp_ge : (4 : ℝ) ≤ Real.exp |s.re - sₖ| := hexp2.trans (Real.exp_le_exp.mpr hdist)
  have hcosh_ge : Real.exp |s.re - sₖ| / 2 ≤ Real.cosh (s.re - sₖ) := by
    rw [← Real.cosh_abs, Real.cosh_eq]; linarith [Real.exp_pos (-|s.re - sₖ|)]
  have hcc_ge : Real.exp |s.re - sₖ| / 4 ≤ Real.cosh (s.re - sₖ) + Real.cos s.im := by
    linarith [Real.neg_one_le_cos s.im, hexp_ge]
  have hsin_nn : 0 ≤ Real.sin s.im := (Real.sin_pos_of_pos_of_lt_pi hs.1 hs.2).le
  have hexp_pos : 0 < Real.exp |s.re - sₖ| := Real.exp_pos _
  refine (div_le_div_of_nonneg_left hsin_nn (by positivity)
    (mul_le_mul_of_nonneg_left hcc_ge (by positivity))).trans_eq ?_
  rw [Real.exp_neg]; field_simp [Real.pi_ne_zero, hexp_pos.ne']; ring

/-- Open right half-strip $\{s \in \mathbb{C} : a < \mathrm{Re}\,s,\,
0 < \mathrm{Im}\,s < \pi\}$. -/
def semiStripOpen (a : ℝ) : Set ℂ := {s : ℂ | a < s.re ∧ 0 < s.im ∧ s.im < Real.pi}

theorem semiStripOpen_def (a : ℝ) :
    semiStripOpen a = {s : ℂ | a < s.re ∧ 0 < s.im ∧ s.im < Real.pi} := by rfl

@[simp, grind =]
theorem mem_semiStripOpen_iff {a : ℝ} {s : ℂ} :
    s ∈ semiStripOpen a ↔ a < s.re ∧ 0 < s.im ∧ s.im < Real.pi := by rfl

/-- Closed right half-strip $\{s \in \mathbb{C} : a \le \mathrm{Re}\,s,\,
0 \le \mathrm{Im}\,s \le \pi\}$. -/
def semiStripClosed (a : ℝ) : Set ℂ := {s : ℂ | a ≤ s.re ∧ 0 ≤ s.im ∧ s.im ≤ Real.pi}

theorem semiStripClosed_def (a : ℝ) :
    semiStripClosed a = {s : ℂ | a ≤ s.re ∧ 0 ≤ s.im ∧ s.im ≤ Real.pi} := by rfl

@[simp, grind =]
theorem mem_semiStripClosed_iff {a : ℝ} {s : ℂ} :
    s ∈ semiStripClosed a ↔ a ≤ s.re ∧ 0 ≤ s.im ∧ s.im ≤ Real.pi := by rfl

private def rectOpen (a R : ℝ) : Set ℂ :=
  {s : ℂ | a < s.re ∧ s.re < R ∧ 0 < s.im ∧ s.im < Real.pi}

private def rectClosed (a R : ℝ) : Set ℂ :=
  {s : ℂ | a ≤ s.re ∧ s.re ≤ R ∧ 0 ≤ s.im ∧ s.im ≤ Real.pi}

private lemma isOpen_rectOpen (a R : ℝ) : IsOpen (rectOpen a R) := by
  simp only [rectOpen, Set.ofPred_and]
  exact (isOpen_lt continuous_const Complex.continuous_re).inter
    ((isOpen_lt Complex.continuous_re continuous_const).inter
      ((isOpen_lt continuous_const Complex.continuous_im).inter
        (isOpen_lt Complex.continuous_im continuous_const)))

private lemma isClosed_rectClosed (a R : ℝ) : IsClosed (rectClosed a R) := by
  simp only [rectClosed, Set.ofPred_and]
  exact (isClosed_le continuous_const Complex.continuous_re).inter
    ((isClosed_le Complex.continuous_re continuous_const).inter
      ((isClosed_le continuous_const Complex.continuous_im).inter
        (isClosed_le Complex.continuous_im continuous_const)))

private lemma isBounded_rectOpen (a R : ℝ) : Bornology.IsBounded (rectOpen a R) := by
  refine isBounded_iff_forall_norm_le.2 ⟨max |a| |R| + Real.pi, fun s hs ↦ ?_⟩
  exact (Complex.norm_le_abs_re_add_abs_im s).trans (add_le_add
    (abs_le.mpr ⟨by linarith [neg_abs_le a, le_max_left |a| |R|, hs.1],
      by linarith [le_abs_self R, le_max_right |a| |R|, hs.2.1]⟩)
    (abs_le.mpr ⟨by linarith [Real.pi_pos, hs.2.2.1], hs.2.2.2.le⟩))

private lemma closure_rectOpen_subset {a R : ℝ} : closure (rectOpen a R) ⊆ rectClosed a R :=
  closure_minimal (fun _ hs ↦ ⟨hs.1.le, hs.2.1.le, hs.2.2.1.le, hs.2.2.2.le⟩)
    (isClosed_rectClosed a R)

private lemma mem_closure_rectOpen_of_mem_rectClosed {a R : ℝ} (haR : a < R) {s : ℂ}
    (hs : s ∈ rectClosed a R) : s ∈ closure (rectOpen a R) := by
  let mid : ℂ := (((a + R) / 2 : ℝ) : ℂ) + (Real.pi / 2 : ℝ) * Complex.I
  let seq : ℕ → ℂ := fun n ↦ ((1 - ((n : ℝ) + 2)⁻¹ : ℝ) • s) + (((n : ℝ) + 2)⁻¹ • mid)
  refine mem_closure_of_tendsto (f := seq) (b := Filter.atTop) ?_ (Eventually.of_forall fun n ↦ ?_)
  · have ht : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 2)⁻¹) Filter.atTop (𝓝 (0 : ℝ)) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have h1 : Tendsto (fun n : ℕ ↦ (1 - ((n : ℝ) + 2)⁻¹ : ℝ) • s) Filter.atTop
        (𝓝 ((1 - 0 : ℝ) • s)) :=
      ((tendsto_const_nhds (x := (1 : ℝ))).sub ht).smul tendsto_const_nhds
    have h2 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 2)⁻¹ • mid) Filter.atTop (𝓝 ((0 : ℝ) • mid)) :=
      ht.smul tendsto_const_nhds
    simpa [seq] using h1.add h2
  · have ht_pos : (0 : ℝ) < ((n : ℝ) + 2)⁻¹ := by positivity
    have h1t_pos : (0 : ℝ) < 1 - ((n : ℝ) + 2)⁻¹ := by
      have hinv : ((n : ℝ) + 2)⁻¹ ≤ (2 : ℝ)⁻¹ :=
        inv_anti₀ (by norm_num : (0 : ℝ) < 2) (by linarith [Nat.cast_nonneg (α := ℝ) n])
      linarith
    have hmid_re : mid.re = (a + R) / 2 := by simp [mid]
    have hmid_im : mid.im = Real.pi / 2 := by simp [mid]
    have hsre : (seq n).re = (1 - ((n : ℝ) + 2)⁻¹) * s.re + ((n : ℝ) + 2)⁻¹ * mid.re := by
      dsimp only [seq]
      rw [Complex.add_re, Complex.smul_re, Complex.smul_re, smul_eq_mul, smul_eq_mul]
    have hsim : (seq n).im = (1 - ((n : ℝ) + 2)⁻¹) * s.im + ((n : ℝ) + 2)⁻¹ * mid.im := by
      dsimp only [seq]
      rw [Complex.add_im, Complex.smul_im, Complex.smul_im, smul_eq_mul, smul_eq_mul]
    exact ⟨by rw [hsre, hmid_re]; nlinarith [hs.1, hs.2.1],
      by rw [hsre, hmid_re]; nlinarith [hs.1, hs.2.1],
      by rw [hsim, hmid_im]; nlinarith [hs.2.2.1, Real.pi_pos],
      by rw [hsim, hmid_im]; nlinarith [hs.2.2.2, Real.pi_pos]⟩

private lemma cos_mul_sub_pi_div_two_ge {lam τ : ℝ} (hlam : lam ∈ Set.Ioo (0 : ℝ) 1)
    (hτ0 : 0 ≤ τ) (hτpi : τ ≤ Real.pi) :
    Real.cos (lam * Real.pi / 2) ≤ Real.cos (lam * (τ - Real.pi / 2)) := by
  have habs : |lam * (τ - Real.pi / 2)| ≤ lam * Real.pi / 2 :=
    abs_le.mpr ⟨by nlinarith [hlam.1, hτ0], by nlinarith [hlam.1, hτpi]⟩
  have hpi : lam * Real.pi / 2 ≤ Real.pi := by nlinarith [hlam.2, Real.pi_pos]
  rw [← Real.cos_abs (lam * (τ - Real.pi / 2))]
  exact Real.strictAntiOn_cos.antitoneOn ⟨abs_nonneg _, habs.trans hpi⟩
    ⟨by nlinarith [hlam.1, Real.pi_pos], hpi⟩ habs

private lemma tendsto_exp_neg_mul_sub_atTop {lam a : ℝ} (hlam : 0 < lam) :
    Tendsto (fun R : ℝ ↦ Real.exp (-lam * (R - a))) Filter.atTop (𝓝 0) := by
  have hadd : Tendsto (fun R : ℝ ↦ R - a) Filter.atTop Filter.atTop := by
    simpa [sub_eq_add_neg] using
      (tendsto_id : Tendsto id Filter.atTop Filter.atTop).atTop_add tendsto_const_nhds
  simpa [Function.comp_def, neg_mul] using Real.tendsto_exp_atBot.comp
    (tendsto_neg_atTop_atBot.comp (hadd.const_mul_atTop hlam))

private lemma analyticAt_cexp_linear (c z₀ w : ℂ) :
    AnalyticAt ℂ (fun z : ℂ ↦ Complex.exp (c * (z - z₀))) w :=
  (Complex.differentiable_exp.comp
    (differentiable_const c |>.mul (differentiable_id.sub_const z₀))).differentiableOn.analyticOnNhd
    isOpen_univ w (Set.mem_univ w)

private lemma harmonicOnNhd_exp_mul_re (c z₀ : ℂ) :
    InnerProductSpace.HarmonicOnNhd (fun w : ℂ ↦ (Complex.exp (c * (w - z₀))).re) Set.univ :=
  fun w _ ↦ (analyticAt_cexp_linear c z₀ w).harmonicAt_re

private lemma harmonic_le_barrier_on_rect {u h : ℂ → ℝ} {a R : ℝ} (haR : a < R)
    (hu_harm : InnerProductSpace.HarmonicOnNhd u (semiStripOpen a))
    (hu_cont : ContinuousOn u (semiStripClosed a))
    (hh_harm : InnerProductSpace.HarmonicOnNhd h Set.univ) (hh_cont : Continuous h)
    (hle_fr : ∀ w ∈ rectClosed a R,
      w.re = a ∨ w.re = R ∨ w.im = 0 ∨ w.im = Real.pi → |u w| ≤ h w)
    {s : ℂ} (hs : s ∈ rectClosed a R) : |u s| ≤ h s := by
  have hro : rectOpen a R ⊆ semiStripOpen a := fun _ hw ↦ ⟨hw.1, hw.2.2⟩
  have hrc : closure (rectOpen a R) ⊆ semiStripClosed a :=
    closure_rectOpen_subset.trans fun _ hw ↦ ⟨hw.1, hw.2.2⟩
  have hfr : ∀ w ∈ frontier (rectOpen a R),
      w ∈ rectClosed a R ∧ (w.re = a ∨ w.re = R ∨ w.im = 0 ∨ w.im = Real.pi) := by
    intro w hw; rw [(isOpen_rectOpen a R).frontier_eq] at hw
    have hcl := closure_rectOpen_subset hw.1; refine ⟨hcl, ?_⟩; by_contra! hn
    exact hw.2 ⟨lt_of_le_of_ne hcl.1 (Ne.symm hn.1), lt_of_le_of_ne hcl.2.1 hn.2.1,
      lt_of_le_of_ne hcl.2.2.1 (Ne.symm hn.2.2.1), lt_of_le_of_ne hcl.2.2.2 hn.2.2.2⟩
  have hpos := TauCeti.SubharmonicOn.le_of_le_frontier (isOpen_rectOpen a R)
    (isBounded_rectOpen a R) (hu_harm.mono hro).subharmonicOn (hu_cont.mono hrc)
    (hh_harm.mono (Set.subset_univ _)) hh_cont.continuousOn
    (fun w hw ↦ (le_abs_self (u w)).trans (hle_fr w (hfr w hw).1 (hfr w hw).2))
    s (mem_closure_rectOpen_of_mem_rectClosed haR hs)
  have hneg := TauCeti.SubharmonicOn.le_of_le_frontier (isOpen_rectOpen a R)
    (isBounded_rectOpen a R) (hu_harm.mono hro).neg.subharmonicOn (hu_cont.mono hrc).neg
    (hh_harm.mono (Set.subset_univ _)) hh_cont.continuousOn
    (fun w hw ↦ (neg_le_abs (u w)).trans (hle_fr w (hfr w hw).1 (hfr w hw).2))
    s (mem_closure_rectOpen_of_mem_rectClosed haR hs)
  rw [Pi.neg_apply] at hneg; exact abs_le.mpr ⟨by linarith, hpos⟩

private lemma abs_harmonic_semiStrip_le_harmonic_bound {u ψ : ℂ → ℝ} {a M : ℝ}
    (hu_harm : InnerProductSpace.HarmonicOnNhd u (semiStripOpen a))
    (hu_cont : ContinuousOn u (semiStripClosed a))
    (hu_bdd : ∀ s ∈ semiStripClosed a, |u s| ≤ M)
    (hu_bdry : ∀ σ ≥ a, u (σ : ℂ) = 0 ∧ u ((σ : ℂ) + Real.pi * Complex.I) = 0)
    (hψ_harm : InnerProductSpace.HarmonicOnNhd ψ Set.univ) (hψ_cont : Continuous ψ)
    (hψ_nonneg : ∀ s ∈ semiStripClosed a, 0 ≤ ψ s)
    (hψ_left : ∀ τ ∈ Set.Icc (0 : ℝ) Real.pi,
      |u ((a : ℂ) + (τ : ℂ) * Complex.I)| ≤ ψ ((a : ℂ) + (τ : ℂ) * Complex.I))
    {s : ℂ} (hs : s ∈ semiStripClosed a) : |u s| ≤ ψ s := by
  have hM : 0 ≤ M := (abs_nonneg _).trans
    (hu_bdd (a : ℂ) (by simp [mem_semiStripClosed_iff, Real.pi_pos.le]))
  let lam : ℝ := 1 / 2; have hlam : lam ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  let z₀ : ℂ := (a : ℂ) + (Real.pi / 2 : ℝ) * Complex.I
  let ϕ : ℂ → ℝ := fun w ↦ (Complex.exp ((lam : ℂ) * (w - z₀))).re
  have hϕ_re : ∀ w : ℂ,
      ϕ w = Real.exp (lam * (w.re - a)) * Real.cos (lam * (w.im - Real.pi / 2)) := fun w ↦ by
    dsimp only [ϕ]; rw [Complex.exp_re]; simp [z₀]
  have hcos_pos : 0 < Real.cos (lam * Real.pi / 2) := Real.cos_pos_of_mem_Ioo
    ⟨by nlinarith [hlam.1, Real.pi_pos], by nlinarith [hlam.2, Real.pi_pos]⟩
  have hϕ_nonneg : ∀ w ∈ semiStripClosed a, 0 ≤ ϕ w := fun w hw ↦ by
    rw [hϕ_re]; exact mul_nonneg (Real.exp_pos _).le
      (hcos_pos.le.trans (cos_mul_sub_pi_div_two_ge hlam hw.2.1 hw.2.2))
  have hrect_bound : ∀ R : ℝ, max a s.re < R →
      |u s| ≤ ψ s + (M / Real.cos (lam * Real.pi / 2) * Real.exp (-lam * (R - a))) * ϕ s := by
    intro R hR
    let ε : ℝ := M / Real.cos (lam * Real.pi / 2) * Real.exp (-lam * (R - a))
    have hε : 0 ≤ ε := mul_nonneg (div_nonneg hM hcos_pos.le) (Real.exp_pos _).le
    refine harmonic_le_barrier_on_rect ((le_max_left a s.re).trans_lt hR) hu_harm hu_cont
      (fun w hw ↦ (hψ_harm w hw).add ((harmonicOnNhd_exp_mul_re (lam : ℂ) z₀ w hw).const_smul
        (c := ε)))
      (hψ_cont.add (continuous_const.mul (by fun_prop))) (fun w hw hside ↦ ?_)
      ⟨hs.1, (le_max_right a s.re).trans hR.le, hs.2.1, hs.2.2⟩
    have hw_semi : w ∈ semiStripClosed a := ⟨hw.1, hw.2.2⟩
    rcases hside with hleft | hright | him0 | himpi
    · have hw_eq : w = (a : ℂ) + (w.im : ℂ) * Complex.I :=
        Complex.ext (by simp [hleft]) (by simp)
      rw [hw_eq]; exact (hψ_left w.im hw.2.2).trans
        (le_add_of_nonneg_right (mul_nonneg hε (hϕ_nonneg _ (hw_eq ▸ hw_semi))))
    · have hge := cos_mul_sub_pi_div_two_ge hlam hw.2.2.1 hw.2.2.2
      have h1 : M ≤ ε * ϕ w := by
        rw [hϕ_re, hright]; dsimp only [ε]
        have hexp_cancel : Real.exp (-lam * (R - a)) * Real.exp (lam * (R - a)) = 1 := by
          rw [← Real.exp_add]; simp
        calc M = (M / Real.cos (lam * Real.pi / 2)) * Real.cos (lam * Real.pi / 2) :=
              (div_mul_cancel₀ M hcos_pos.ne').symm
          _ ≤ (M / Real.cos (lam * Real.pi / 2)) * Real.cos (lam * (w.im - Real.pi / 2)) :=
              mul_le_mul_of_nonneg_left hge (div_nonneg hM hcos_pos.le)
          _ = _ := by
              calc _ = M / Real.cos (lam * Real.pi / 2) *
                    (Real.exp (-lam * (R - a)) * Real.exp (lam * (R - a))) *
                    Real.cos (lam * (w.im - Real.pi / 2)) := by rw [hexp_cancel, mul_one]
                _ = _ := by ring
      exact (hu_bdd w hw_semi).trans (h1.trans (le_add_of_nonneg_left (hψ_nonneg w hw_semi)))
    · have hw_eq : w = (w.re : ℂ) := Complex.ext rfl him0
      rw [hw_eq, (hu_bdry w.re hw.1).1, abs_zero]
      exact add_nonneg (hψ_nonneg _ (hw_eq ▸ hw_semi))
        (mul_nonneg hε (hϕ_nonneg _ (hw_eq ▸ hw_semi)))
    · have hw_eq : w = (w.re : ℂ) + Real.pi * Complex.I :=
        Complex.ext (by simp) (by simp [himpi])
      rw [hw_eq, (hu_bdry w.re hw.1).2, abs_zero]
      exact add_nonneg (hψ_nonneg _ (hw_eq ▸ hw_semi))
        (mul_nonneg hε (hϕ_nonneg _ (hw_eq ▸ hw_semi)))
  have hlim_zero : Tendsto (fun R : ℝ ↦
      (M / Real.cos (lam * Real.pi / 2) * Real.exp (-lam * (R - a))) * ϕ s)
      Filter.atTop (𝓝 0) := by
    simpa [mul_zero] using (tendsto_const_nhds.mul
      (tendsto_exp_neg_mul_sub_atTop hlam.1)).mul tendsto_const_nhds
  have hlim_rhs : Tendsto (fun R : ℝ ↦
      ψ s + (M / Real.cos (lam * Real.pi / 2) * Real.exp (-lam * (R - a))) * ϕ s)
      Filter.atTop (𝓝 (ψ s)) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := ψ s)).add hlim_zero
  exact ge_of_tendsto hlim_rhs (eventually_atTop.2 ⟨max a s.re + 1, fun R hR ↦
    hrect_bound R (by linarith)⟩)

/-- **St. Venant / Phragmén--Lindelöf strip decay theorem**: any bounded function harmonic on
`semiStripOpen a`, continuous on `semiStripClosed a`, and vanishing on both horizontal edges
decays exponentially at rate `lam` for every `lam ∈ (0, 1)`. -/
theorem abs_harmonic_semiStrip_le_exp_decay {u : ℂ → ℝ} {a M : ℝ}
    (hu_harm : InnerProductSpace.HarmonicOnNhd u (semiStripOpen a))
    (hu_cont : ContinuousOn u (semiStripClosed a))
    (hu_bdd : ∀ s ∈ semiStripClosed a, |u s| ≤ M)
    (hu_bdry : ∀ σ ≥ a, u (σ : ℂ) = 0 ∧ u ((σ : ℂ) + Real.pi * Complex.I) = 0)
    {lam : ℝ} (hlam : lam ∈ Set.Ioo (0 : ℝ) 1) {s : ℂ} (hs : s ∈ semiStripClosed a) :
    |u s| ≤ (M / Real.cos (lam * Real.pi / 2)) * Real.exp (-lam * (s.re - a)) := by
  have hM : 0 ≤ M := (abs_nonneg _).trans
    (hu_bdd (a : ℂ) (by simp [mem_semiStripClosed_iff, Real.pi_pos.le]))
  have hcos_pos : 0 < Real.cos (lam * Real.pi / 2) := Real.cos_pos_of_mem_Ioo
    ⟨by nlinarith [hlam.1, Real.pi_pos], by nlinarith [hlam.2, Real.pi_pos]⟩
  let C₀ : ℝ := M / Real.cos (lam * Real.pi / 2); have hC₀ : 0 ≤ C₀ := div_nonneg hM hcos_pos.le
  let z₀ : ℂ := (a : ℂ) + (Real.pi / 2 : ℝ) * Complex.I
  let ψ : ℂ → ℝ := fun w ↦ C₀ * (Complex.exp (-(lam : ℂ) * (w - z₀))).re
  have hψ_re : ∀ w : ℂ,
      ψ w = C₀ * (Real.exp (-lam * (w.re - a)) * Real.cos (lam * (w.im - Real.pi / 2))) :=
    fun w ↦ by dsimp only [ψ]; rw [Complex.exp_re]; simp [z₀, neg_mul, Real.cos_neg]
  have hψ_harm : InnerProductSpace.HarmonicOnNhd ψ Set.univ := fun w hw ↦ by
    change InnerProductSpace.HarmonicAt (C₀ • fun z ↦ (Complex.exp (-(lam : ℂ) * (z - z₀))).re) w
    exact (harmonicOnNhd_exp_mul_re (-(lam : ℂ)) z₀ w hw).const_smul
  have hψ_left : ∀ τ ∈ Set.Icc (0 : ℝ) Real.pi,
      |u ((a : ℂ) + (τ : ℂ) * Complex.I)| ≤ ψ ((a : ℂ) + (τ : ℂ) * Complex.I) := fun τ hτ ↦ by
    refine (hu_bdd _ (by simp [mem_semiStripClosed_iff, hτ.1, hτ.2])).trans ?_
    rw [hψ_re]
    have hre0 : ((a : ℂ) + (τ : ℂ) * Complex.I).re = a := by simp
    have him0 : ((a : ℂ) + (τ : ℂ) * Complex.I).im = τ := by simp
    rw [hre0, him0, sub_self, mul_zero, Real.exp_zero, one_mul]
    calc M = C₀ * Real.cos (lam * Real.pi / 2) := (div_mul_cancel₀ M hcos_pos.ne').symm
      _ ≤ C₀ * Real.cos (lam * (τ - Real.pi / 2)) :=
          mul_le_mul_of_nonneg_left (cos_mul_sub_pi_div_two_ge hlam hτ.1 hτ.2) hC₀
  have hle := abs_harmonic_semiStrip_le_harmonic_bound hu_harm hu_cont hu_bdd hu_bdry
    hψ_harm (by dsimp [ψ]; fun_prop)
    (fun w hw ↦ by
      rw [hψ_re]; exact mul_nonneg hC₀ (mul_nonneg (Real.exp_pos _).le
        (hcos_pos.le.trans (cos_mul_sub_pi_div_two_ge hlam hw.2.1 hw.2.2))))
    hψ_left hs
  rw [hψ_re] at hle
  exact hle.trans (mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_right (Real.exp_pos _).le (Real.cos_le_one _)) hC₀)

/-- **Sharp fundamental-mode St. Venant strip decay**: if in addition
`|u (a + τ i)| ≤ C * sin τ` along `τ ∈ [0, π]`, then
`|u s| ≤ C * exp (-(s.re - a)) * sin s.im` throughout `semiStripClosed a`. -/
theorem abs_harmonic_semiStrip_le_sharp_sin_exp {u : ℂ → ℝ} {a M C : ℝ}
    (hu_harm : InnerProductSpace.HarmonicOnNhd u (semiStripOpen a))
    (hu_cont : ContinuousOn u (semiStripClosed a))
    (hu_bdd : ∀ s ∈ semiStripClosed a, |u s| ≤ M)
    (hu_bdry : ∀ σ ≥ a, u (σ : ℂ) = 0 ∧ u ((σ : ℂ) + Real.pi * Complex.I) = 0)
    (hu_left : ∀ τ ∈ Set.Icc (0 : ℝ) Real.pi, |u ((a : ℂ) + (τ : ℂ) * Complex.I)| ≤ C * Real.sin τ)
    {s : ℂ} (hs : s ∈ semiStripClosed a) :
    |u s| ≤ C * Real.exp (-(s.re - a)) * Real.sin s.im := by
  have hC : 0 ≤ C := by
    have hmid := hu_left (Real.pi / 2) ⟨by positivity, by linarith [Real.pi_pos]⟩
    rw [Real.sin_pi_div_two, mul_one] at hmid; exact (abs_nonneg _).trans hmid
  let ψ : ℂ → ℝ := fun w ↦ C * (Real.exp (-(w.re - a)) * Real.sin w.im)
  have hψ_eq : ψ = C • fun w ↦ -(Complex.exp ((-1 : ℂ) * (w - (a : ℂ)))).im := by
    ext w; rw [Pi.smul_apply, smul_eq_mul, Complex.exp_im]; simp [ψ, Real.sin_neg]
  have hψ_harm : InnerProductSpace.HarmonicOnNhd ψ Set.univ := fun w _ ↦ by
    rw [hψ_eq]; exact ((analyticAt_cexp_linear (-1 : ℂ) (a : ℂ) w).neg.harmonicAt_im).const_smul
  simpa [ψ, mul_assoc] using abs_harmonic_semiStrip_le_harmonic_bound hu_harm hu_cont hu_bdd
    hu_bdry hψ_harm (by dsimp [ψ]; fun_prop)
    (fun w hw ↦ mul_nonneg hC (mul_nonneg (Real.exp_pos _).le (Real.sin_nonneg_of_mem_Icc hw.2)))
    (fun τ hτ ↦ by simpa [ψ] using hu_left τ hτ) hs

/-- Fundamental strip eigenmode $s \mapsto e^{-(\mathrm{Re}\,s - a)} \sin(\mathrm{Im}\,s)$. -/
noncomputable def stripEigenmode (a : ℝ) (s : ℂ) : ℝ :=
  Real.exp (-(s.re - a)) * Real.sin s.im

theorem stripEigenmode_def (a : ℝ) (s : ℂ) :
    stripEigenmode a s = Real.exp (-(s.re - a)) * Real.sin s.im := by rfl

/-- `stripEigenmode a` is globally harmonic on `ℂ`. -/
theorem harmonicOnNhd_stripEigenmode (a : ℝ) :
    InnerProductSpace.HarmonicOnNhd (stripEigenmode a) Set.univ := fun s _ ↦ by
  have heq : stripEigenmode a = fun w ↦ -(Complex.exp ((-1 : ℂ) * (w - (a : ℂ)))).im := by
    ext w; rw [stripEigenmode_def, Complex.exp_im]; simp [Real.sin_neg]
  rw [heq]; exact (analyticAt_cexp_linear (-1 : ℂ) (a : ℂ) s).neg.harmonicAt_im

/-- `stripEigenmode a` satisfies all boundary, boundedness, and sharpness conditions on
`semiStripClosed a` while attaining `exp (-(σ - a)) > 0` on the midline. -/
theorem stripEigenmode_properties (a : ℝ) :
    ContinuousOn (stripEigenmode a) (semiStripClosed a) ∧
      (∀ s ∈ semiStripClosed a, |stripEigenmode a s| ≤ 1) ∧
      (∀ σ ≥ a, stripEigenmode a (σ : ℂ) = 0 ∧
        stripEigenmode a ((σ : ℂ) + Real.pi * Complex.I) = 0) ∧
      (∀ τ ∈ Set.Icc (0 : ℝ) Real.pi,
        |stripEigenmode a ((a : ℂ) + (τ : ℂ) * Complex.I)| ≤ 1 * Real.sin τ) ∧
      (∀ σ : ℝ, stripEigenmode a ((σ : ℂ) + (Real.pi / 2 : ℝ) * Complex.I) =
        Real.exp (-(σ - a)) ∧ 0 < Real.exp (-(σ - a))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have hfn : stripEigenmode a = fun s ↦ Real.exp (-(s.re - a)) * Real.sin s.im :=
      funext (stripEigenmode_def a)
    exact (hfn ▸ (by fun_prop :
      Continuous fun s : ℂ ↦ Real.exp (-(s.re - a)) * Real.sin s.im)).continuousOn
  · intro s hs; rw [mem_semiStripClosed_iff] at hs
    rw [stripEigenmode_def, abs_mul, abs_of_pos (Real.exp_pos _),
      abs_of_nonneg (Real.sin_nonneg_of_mem_Icc hs.2)]
    have hexp : Real.exp (-(s.re - a)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hs.1])
    nlinarith [Real.exp_pos (-(s.re - a)), Real.sin_le_one s.im]
  · intro σ _; refine ⟨?_, ?_⟩ <;> simp [stripEigenmode_def]
  · intro τ hτ; rw [stripEigenmode_def]; simp [abs_of_nonneg (Real.sin_nonneg_of_mem_Icc hτ)]
  · intro σ; exact ⟨by simp [stripEigenmode_def], Real.exp_pos _⟩

/-- Open two-sided strip exterior
$\{s \in \mathbb{C} : R < |\mathrm{Re}\,s - s_k|,\, 0 < \mathrm{Im}\,s < \pi\}$. -/
def stripExteriorOpen (sₖ R : ℝ) : Set ℂ :=
  {s : ℂ | R < |s.re - sₖ| ∧ 0 < s.im ∧ s.im < Real.pi}

theorem stripExteriorOpen_def (sₖ R : ℝ) :
    stripExteriorOpen sₖ R = {s : ℂ | R < |s.re - sₖ| ∧ 0 < s.im ∧ s.im < Real.pi} := by rfl

@[simp, grind =]
theorem mem_stripExteriorOpen_iff {sₖ R : ℝ} {s : ℂ} :
    s ∈ stripExteriorOpen sₖ R ↔ R < |s.re - sₖ| ∧ 0 < s.im ∧ s.im < Real.pi := by rfl

/-- Closed two-sided strip exterior
$\{s \in \mathbb{C} : R \le |\mathrm{Re}\,s - s_k|,\, 0 \le \mathrm{Im}\,s \le \pi\}$. -/
def stripExteriorClosed (sₖ R : ℝ) : Set ℂ :=
  {s : ℂ | R ≤ |s.re - sₖ| ∧ 0 ≤ s.im ∧ s.im ≤ Real.pi}

theorem stripExteriorClosed_def (sₖ R : ℝ) :
    stripExteriorClosed sₖ R = {s : ℂ | R ≤ |s.re - sₖ| ∧ 0 ≤ s.im ∧ s.im ≤ Real.pi} := by rfl

@[simp, grind =]
theorem mem_stripExteriorClosed_iff {sₖ R : ℝ} {s : ℂ} :
    s ∈ stripExteriorClosed sₖ R ↔ R ≤ |s.re - sₖ| ∧ 0 ≤ s.im ∧ s.im ≤ Real.pi := by rfl

private lemma abs_harmonic_comp_aie_le_exp_decay {u : ℂ → ℝ} {sₖ R M : ℝ}
    (e : ℂ ≃ᵃⁱ[ℝ] ℂ)
    (hu_harm : InnerProductSpace.HarmonicOnNhd u (stripExteriorOpen sₖ R))
    (hu_cont : ContinuousOn u (stripExteriorClosed sₖ R))
    (hu_bdd : ∀ z ∈ stripExteriorClosed sₖ R, |u z| ≤ M)
    (hu_bdry : ∀ σ : ℝ, R ≤ |σ - sₖ| →
      u (σ : ℂ) = 0 ∧ u ((σ : ℂ) + Real.pi * Complex.I) = 0)
    (hopen : ∀ w ∈ semiStripOpen 0, e w ∈ stripExteriorOpen sₖ R)
    (hclosed : ∀ w ∈ semiStripClosed 0, e w ∈ stripExteriorClosed sₖ R)
    (hray : ∀ σ : ℝ, 0 ≤ σ →
      ∃ σ' : ℝ, R ≤ |σ' - sₖ| ∧
        e (σ : ℂ) = (σ' : ℂ) ∧
        e ((σ : ℂ) + Real.pi * Complex.I) = (σ' : ℂ) + Real.pi * Complex.I)
    {lam : ℝ} (hlam : lam ∈ Set.Ioo (0 : ℝ) 1) {w : ℂ} (hw : w ∈ semiStripClosed 0) :
    |u (e w)| ≤ (M / Real.cos (lam * Real.pi / 2)) * Real.exp (-lam * w.re) := by
  have hv_harm : InnerProductSpace.HarmonicOnNhd (u ∘ e) (semiStripOpen 0) :=
    ((TauCeti.harmonicOnNhd_comp_affineIsometryEquiv_right_iff e).mpr hu_harm).mono hopen
  have hv_cont : ContinuousOn (u ∘ e) (semiStripClosed 0) :=
    hu_cont.comp e.continuous.continuousOn hclosed
  have hv_bdd : ∀ z ∈ semiStripClosed 0, |(u ∘ e) z| ≤ M :=
    fun z hz ↦ hu_bdd (e z) (hclosed z hz)
  have hv_bdry : ∀ σ ≥ (0 : ℝ),
      (u ∘ e) (σ : ℂ) = 0 ∧ (u ∘ e) ((σ : ℂ) + Real.pi * Complex.I) = 0 := by
    intro σ hσ
    rcases hray σ hσ with ⟨σ', hσ', h0, hpi⟩
    simp only [Function.comp_apply, h0, hpi]
    exact hu_bdry σ' hσ'
  simpa using abs_harmonic_semiStrip_le_exp_decay hv_harm hv_cont hv_bdd hv_bdry hlam hw

/-- **Two-sided St. Venant / Phragmén--Lindelöf strip decay theorem**: any bounded function
harmonic on `stripExteriorOpen sₖ R`, continuous on `stripExteriorClosed sₖ R`, and vanishing on
both horizontal boundary rays $|\sigma - s_k| \ge R$ decays exponentially with distance
$|\mathrm{Re}\,s - s_k| - R$ at rate $\lambda \in (0, 1)$. -/
theorem abs_harmonic_strip_exterior_le_exp_decay {u : ℂ → ℝ} {sₖ R M : ℝ} (hR : 0 ≤ R)
    (hu_harm : InnerProductSpace.HarmonicOnNhd u (stripExteriorOpen sₖ R))
    (hu_cont : ContinuousOn u (stripExteriorClosed sₖ R))
    (hu_bdd : ∀ s ∈ stripExteriorClosed sₖ R, |u s| ≤ M)
    (hu_bdry : ∀ σ : ℝ, R ≤ |σ - sₖ| →
      u (σ : ℂ) = 0 ∧ u ((σ : ℂ) + Real.pi * Complex.I) = 0)
    {lam : ℝ} (hlam : lam ∈ Set.Ioo (0 : ℝ) 1) {s : ℂ} (hs : s ∈ stripExteriorClosed sₖ R) :
    |u s| ≤ (M / Real.cos (lam * Real.pi / 2)) * Real.exp (-lam * (|s.re - sₖ| - R)) := by
  rw [mem_stripExteriorClosed_iff] at hs
  rcases le_abs.mp hs.1 with hright | hleft
  · let e₁ : ℂ ≃ᵃⁱ[ℝ] ℂ := AffineIsometryEquiv.vaddConst ℝ ((sₖ + R : ℝ) : ℂ)
    have he₁_apply : ∀ z : ℂ, e₁ z = z + ((sₖ + R : ℝ) : ℂ) := fun z ↦ vadd_eq_add z _
    have hopen₁ : ∀ w ∈ semiStripOpen 0, e₁ w ∈ stripExteriorOpen sₖ R := fun w hw ↦ by
      rw [mem_semiStripOpen_iff] at hw
      rw [mem_stripExteriorOpen_iff, he₁_apply]
      have hre : (w + ((sₖ + R : ℝ) : ℂ)).re - sₖ = w.re + R := by simp; ring
      have him : (w + ((sₖ + R : ℝ) : ℂ)).im = w.im := by simp
      rw [hre, him, abs_of_pos (by linarith)]
      exact ⟨by linarith, hw.2.1, hw.2.2⟩
    have hclosed₁ : ∀ w ∈ semiStripClosed 0, e₁ w ∈ stripExteriorClosed sₖ R := fun w hw ↦ by
      rw [mem_semiStripClosed_iff] at hw
      rw [mem_stripExteriorClosed_iff, he₁_apply]
      have hre : (w + ((sₖ + R : ℝ) : ℂ)).re - sₖ = w.re + R := by simp; ring
      have him : (w + ((sₖ + R : ℝ) : ℂ)).im = w.im := by simp
      rw [hre, him, abs_of_nonneg (by linarith)]
      exact ⟨by linarith, hw.2.1, hw.2.2⟩
    have hray₁ : ∀ σ : ℝ, 0 ≤ σ → ∃ σ' : ℝ, R ≤ |σ' - sₖ| ∧
        e₁ (σ : ℂ) = (σ' : ℂ) ∧
        e₁ ((σ : ℂ) + Real.pi * Complex.I) = (σ' : ℂ) + Real.pi * Complex.I := fun σ hσ ↦ by
      refine ⟨σ + (sₖ + R), ?_, ?_, ?_⟩
      · rw [show σ + (sₖ + R) - sₖ = σ + R by ring, abs_of_nonneg (by linarith)]
        linarith
      · rw [he₁_apply]; push_cast; ring
      · rw [he₁_apply]; push_cast; ring
    let w : ℂ := s - ((sₖ + R : ℝ) : ℂ)
    have hw : w ∈ semiStripClosed 0 := by
      rw [mem_semiStripClosed_iff]
      have hre : w.re = s.re - (sₖ + R) := by simp [w]
      have him : w.im = s.im := by simp [w]
      exact ⟨by linarith, him ▸ hs.2.1, him ▸ hs.2.2⟩
    have he₁w : e₁ w = s := by rw [he₁_apply, sub_add_cancel]
    have hwre : w.re = |s.re - sₖ| - R := by
      have hre : w.re = s.re - (sₖ + R) := by simp [w]
      rw [hre, abs_of_nonneg (by linarith)]
      ring
    have hbound := abs_harmonic_comp_aie_le_exp_decay e₁ hu_harm hu_cont hu_bdd hu_bdry
      hopen₁ hclosed₁ hray₁ hlam hw
    rwa [he₁w, hwre] at hbound
  · let e₂ : ℂ ≃ᵃⁱ[ℝ] ℂ :=
      (Complex.conjLIE.trans (LinearIsometryEquiv.neg ℝ)).toAffineIsometryEquiv.trans
        (AffineIsometryEquiv.vaddConst ℝ ((sₖ - R : ℝ) : ℂ))
    have he₂_apply : ∀ z : ℂ, e₂ z = ((sₖ - R : ℝ) : ℂ) - starRingEnd ℂ z := fun z ↦ by
      change (Complex.conjLIE.trans (LinearIsometryEquiv.neg ℝ)) z +ᵥ ((sₖ - R : ℝ) : ℂ) = _
      rw [vadd_eq_add, LinearIsometryEquiv.trans_apply]
      simp [Complex.conjLIE_apply, add_comm, sub_eq_add_neg]
    have he₂_re : ∀ z : ℂ, (e₂ z).re = (sₖ - R) - z.re := fun z ↦ by
      rw [he₂_apply]; simp
    have he₂_im : ∀ z : ℂ, (e₂ z).im = z.im := fun z ↦ by
      rw [he₂_apply]; simp
    have hopen₂ : ∀ w ∈ semiStripOpen 0, e₂ w ∈ stripExteriorOpen sₖ R := fun w hw ↦ by
      rw [mem_semiStripOpen_iff] at hw
      rw [mem_stripExteriorOpen_iff, he₂_re, he₂_im]
      rw [show (sₖ - R) - w.re - sₖ = -(w.re + R) by ring, abs_neg, abs_of_pos (by linarith)]
      exact ⟨by linarith, hw.2.1, hw.2.2⟩
    have hclosed₂ : ∀ w ∈ semiStripClosed 0, e₂ w ∈ stripExteriorClosed sₖ R := fun w hw ↦ by
      rw [mem_semiStripClosed_iff] at hw
      rw [mem_stripExteriorClosed_iff, he₂_re, he₂_im]
      rw [show (sₖ - R) - w.re - sₖ = -(w.re + R) by ring, abs_neg, abs_of_nonneg (by linarith)]
      exact ⟨by linarith, hw.2.1, hw.2.2⟩
    have hray₂ : ∀ σ : ℝ, 0 ≤ σ → ∃ σ' : ℝ, R ≤ |σ' - sₖ| ∧
        e₂ (σ : ℂ) = (σ' : ℂ) ∧
        e₂ ((σ : ℂ) + Real.pi * Complex.I) = (σ' : ℂ) + Real.pi * Complex.I := fun σ hσ ↦ by
      refine ⟨sₖ - R - σ, ?_, ?_, ?_⟩
      · rw [show sₖ - R - σ - sₖ = -(σ + R) by ring, abs_neg, abs_of_nonneg (by linarith)]
        linarith
      · apply Complex.ext <;> simp [he₂_re, he₂_im]
      · apply Complex.ext <;> simp [he₂_re, he₂_im]
    let w : ℂ := ((sₖ - R - s.re : ℝ) : ℂ) + (s.im : ℂ) * Complex.I
    have hw : w ∈ semiStripClosed 0 := by
      rw [mem_semiStripClosed_iff]
      have hre : w.re = sₖ - R - s.re := by simp [w]
      have him : w.im = s.im := by simp [w]
      exact ⟨by linarith, him ▸ hs.2.1, him ▸ hs.2.2⟩
    have he₂w : e₂ w = s := by
      apply Complex.ext
      · rw [he₂_re]; simp [w]
      · rw [he₂_im]; simp [w]
    have hwre : w.re = |s.re - sₖ| - R := by
      have hre : w.re = sₖ - R - s.re := by simp [w]
      rw [hre, abs_of_nonpos (by linarith)]
      ring
    have hbound := abs_harmonic_comp_aie_le_exp_decay e₂ hu_harm hu_cont hu_bdd hu_bdry
      hopen₂ hclosed₂ hray₂ hlam hw
    rwa [he₂w, hwre] at hbound

end StripPotentialTheory

/-! ### 4. Conformal Invariance of Laplace's Equation and Helmholtz Shut-Off -/

section ConformalLaplacianAndHelmholtz

private lemma complex_fderiv_real_apply {φ : ℂ → ℂ} {y : ℂ} (hφ : DifferentiableAt ℂ φ y)
    (v : ℂ) : fderiv ℝ φ y v = deriv φ y * v := by
  rw [(hφ.hasDerivAt.hasFDerivAt.restrictScalars ℝ).fderiv]; simp [smul_eq_mul, mul_comm]

private lemma analyticAt_cexp (s : ℂ) : AnalyticAt ℂ Complex.exp s :=
  Complex.differentiable_exp.differentiableOn.analyticOnNhd isOpen_univ s (Set.mem_univ s)

/-- **Holomorphic pullback formula for the Laplacian**: if `φ : ℂ → ℂ` is complex-analytic at
`s` and `u : ℂ → ℝ` is `C²` at `φ s`, then
`Δ (u ∘ φ) s = ‖deriv φ s‖ ^ 2 * Δ u (φ s)`. -/
theorem laplacian_comp_holomorphic {φ : ℂ → ℂ} {u : ℂ → ℝ} {s : ℂ}
    (hφ : AnalyticAt ℂ φ s) (hu : ContDiffAt ℝ 2 u (φ s)) :
    Laplacian.laplacian (u ∘ φ) s = ‖deriv φ s‖ ^ 2 * Laplacian.laplacian u (φ s) := by
  have hφ_c2 : ContDiffAt ℝ 2 φ s := hφ.contDiffAt.restrict_scalars ℝ
  have hcomp_d1 : DifferentiableAt ℝ (fderiv ℝ (u ∘ φ)) s :=
    ((hu.comp s hφ_c2).fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hu_d1 : DifferentiableAt ℝ (fderiv ℝ u) (φ s) :=
    (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hφ_d1 : DifferentiableAt ℝ (fderiv ℝ φ) s :=
    (hφ_c2.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hfderiv_ev : ∀ v : ℂ, (fun w ↦ fderiv ℝ (u ∘ φ) w v) =ᶠ[𝓝 s]
      fun w ↦ fderiv ℝ u (φ w) (fderiv ℝ φ w v) := fun v ↦ by
    filter_upwards [hφ.eventually_analyticAt, hφ.continuousAt.eventually
      ((hu.eventually (by norm_num)).mono fun _ hz ↦ hz.differentiableAt (by norm_num))]
      with w hφw huw
    rw [fderiv_comp w huw (hφw.differentiableAt.restrictScalars ℝ)]; rfl
  have hA_has : HasFDerivAt (fun w ↦ fderiv ℝ u (φ w))
      ((fderiv ℝ (fderiv ℝ u) (φ s)).comp (fderiv ℝ φ s)) s :=
    hu_d1.hasFDerivAt.comp s (hφ.differentiableAt.restrictScalars ℝ).hasFDerivAt
  have hterm : ∀ v : ℂ, fderiv ℝ (fun w ↦ fderiv ℝ (u ∘ φ) w v) s v =
      fderiv ℝ (fderiv ℝ u) (φ s) (fderiv ℝ φ s v) (fderiv ℝ φ s v) +
        fderiv ℝ u (φ s) (fderiv ℝ (fun w ↦ fderiv ℝ φ w v) s v) := fun v ↦ by
    have hB_has : HasFDerivAt (fun w ↦ fderiv ℝ φ w v)
        (fderiv ℝ (fun w ↦ fderiv ℝ φ w v) s) s :=
      (hφ_d1.clm_apply (differentiableAt_const v)).hasFDerivAt
    rw [(hfderiv_ev v).fderiv_eq, (hA_has.clm_apply hB_has).fderiv]
    simp only [add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.flip_apply, add_comm]
  rw [TauCeti.laplacian_eq_fderiv_fderiv_apply_one_add_fderiv_fderiv_apply_I hcomp_d1,
    hterm 1, hterm Complex.I]
  have hharm_phi : Laplacian.laplacian φ s = 0 := hφ.harmonicAt.2.eq_of_nhds
  rw [TauCeti.laplacian_eq_fderiv_fderiv_apply_one_add_fderiv_fderiv_apply_I hφ_d1] at hharm_phi
  have hlin_zero : fderiv ℝ u (φ s) (fderiv ℝ (fun w ↦ fderiv ℝ φ w 1) s 1) +
      fderiv ℝ u (φ s) (fderiv ℝ (fun w ↦ fderiv ℝ φ w Complex.I) s Complex.I) = 0 := by
    rw [← map_add, hharm_phi, map_zero]
  have hfu_v : ∀ v : ℂ, fderiv ℝ (fun w ↦ fderiv ℝ u w v) (φ s) v =
      fderiv ℝ (fderiv ℝ u) (φ s) v v := fun v ↦ by
    rw [fderiv_clm_apply hu_d1 (differentiableAt_const v)]; simp
  have hlap_u : Laplacian.laplacian u (φ s) =
      fderiv ℝ (fderiv ℝ u) (φ s) 1 1 + fderiv ℝ (fderiv ℝ u) (φ s) Complex.I Complex.I := by
    rw [TauCeti.laplacian_eq_fderiv_fderiv_apply_one_add_fderiv_fderiv_apply_I hu_d1,
      hfu_v 1, hfu_v Complex.I]
  have hsymm : fderiv ℝ (fderiv ℝ u) (φ s) 1 Complex.I =
      fderiv ℝ (fderiv ℝ u) (φ s) Complex.I 1 := (hu.isSymmSndFDerivAt (by norm_num)).eq 1 Complex.I
  set d : ℂ := deriv φ s; set α : ℝ := d.re; set β : ℝ := d.im
  have hf1 : fderiv ℝ φ s 1 = α • (1 : ℂ) + β • Complex.I := by
    rw [complex_fderiv_real_apply hφ.differentiableAt 1, mul_one]
    apply Complex.ext <;> simp [α, β, d]
  have hfI : fderiv ℝ φ s Complex.I = (-β) • (1 : ℂ) + α • Complex.I := by
    rw [complex_fderiv_real_apply hφ.differentiableAt Complex.I]
    apply Complex.ext <;> simp [α, β, d]
  set H : ℂ →L[ℝ] ℂ →L[ℝ] ℝ := fderiv ℝ (fderiv ℝ u) (φ s)
  have hbilin : H (fderiv ℝ φ s 1) (fderiv ℝ φ s 1) +
      H (fderiv ℝ φ s Complex.I) (fderiv ℝ φ s Complex.I) =
      (α ^ 2 + β ^ 2) * (H 1 1 + H Complex.I Complex.I) := by
    rw [hf1, hfI]; simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hsymm]; ring
  have hnorm_sq : ‖d‖ ^ 2 = α ^ 2 + β ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, ← sq, ← sq]
  change (H (fderiv ℝ φ s 1) (fderiv ℝ φ s 1) +
      fderiv ℝ u (φ s) (fderiv ℝ (fun w ↦ fderiv ℝ φ w 1) s 1)) +
    (H (fderiv ℝ φ s Complex.I) (fderiv ℝ φ s Complex.I) +
      fderiv ℝ u (φ s) (fderiv ℝ (fun w ↦ fderiv ℝ φ w Complex.I) s Complex.I)) =
    ‖d‖ ^ 2 * Laplacian.laplacian u (φ s)
  rw [hlap_u, hnorm_sq, ← hbilin]; linarith [hlin_zero]

/-- Specialization of the holomorphic pullback formula to `φ = Complex.exp`. -/
theorem laplacian_comp_exp {u : ℂ → ℝ} {s : ℂ} (hu : ContDiffAt ℝ 2 u (Complex.exp s)) :
    Laplacian.laplacian (u ∘ Complex.exp) s =
      Real.exp (2 * s.re) * Laplacian.laplacian u (Complex.exp s) := by
  have hexp := laplacian_comp_holomorphic (analyticAt_cexp s) hu
  rw [hexp, Complex.deriv_exp, Complex.norm_exp, ← Real.exp_nat_mul]; norm_num

/-- **Two-way conformal invariance of harmonicity** between `upperHalfPlane` and
`openStripZeroPi` under the change of variables `x = exp s`. -/
theorem harmonicOnNhd_comp_exp_openStripZeroPi_iff (u : ℂ → ℝ) :
    InnerProductSpace.HarmonicOnNhd (u ∘ Complex.exp) openStripZeroPi ↔
      InnerProductSpace.HarmonicOnNhd u upperHalfPlane := by
  constructor
  · intro h z hz
    have hs_mem := mapsTo_log_upperHalfPlane_openStripZeroPi hz
    have hlog_an :=
      differentiableOn_log_upperHalfPlane.analyticAt (isOpen_upperHalfPlane.mem_nhds hz)
    have heq_nhds : u =ᶠ[𝓝 z] (u ∘ Complex.exp) ∘ Complex.log := by
      filter_upwards [isOpen_upperHalfPlane.mem_nhds hz] with w hw
      simp [exp_log_of_mem_upperHalfPlane hw]
    rw [InnerProductSpace.harmonicAt_congr_nhds heq_nhds]
    refine ⟨(h (Complex.log z) hs_mem).1.comp z (hlog_an.contDiffAt.restrict_scalars ℝ), ?_⟩
    filter_upwards [hlog_an.eventually_analyticAt,
      hlog_an.continuousAt.eventually ((h (Complex.log z) hs_mem).1.eventually (by norm_num)),
      hlog_an.continuousAt.eventually (h (Complex.log z) hs_mem).2] with w hw_an hw_c2 hw_lap
    rw [laplacian_comp_holomorphic hw_an hw_c2, hw_lap, Pi.zero_apply, mul_zero]; rfl
  · intro h s hs
    have hz_mem := mapsTo_exp_openStripZeroPi_upperHalfPlane hs
    refine ⟨(h (Complex.exp s) hz_mem).1.comp s
        ((analyticAt_cexp s).contDiffAt.restrict_scalars ℝ), ?_⟩
    filter_upwards [Complex.continuous_exp.continuousAt.eventually
        ((h (Complex.exp s) hz_mem).1.eventually (by norm_num)),
      Complex.continuous_exp.continuousAt.eventually (h (Complex.exp s) hz_mem).2]
      with w hw_c2 hw_lap
    rw [laplacian_comp_exp hw_c2, hw_lap, Pi.zero_apply, mul_zero]; rfl

/-- Predicate asserting that `u : ℂ → ℝ` is a classical `C²` solution of `Δ u + k ^ 2 * u = 0`
on `Ω ⊆ ℂ`. -/
def SolvesHelmholtzOn (k : ℝ) (u : ℂ → ℝ) (Ω : Set ℂ) : Prop :=
  ContDiffOn ℝ 2 u Ω ∧ ∀ x ∈ Ω, Laplacian.laplacian u x + k ^ 2 * u x = 0

theorem solvesHelmholtzOn_def (k : ℝ) (u : ℂ → ℝ) (Ω : Set ℂ) :
    SolvesHelmholtzOn k u Ω =
      (ContDiffOn ℝ 2 u Ω ∧ ∀ x ∈ Ω, Laplacian.laplacian u x + k ^ 2 * u x = 0) := by rfl

@[simp, grind =]
theorem solvesHelmholtzOn_iff {k : ℝ} {u : ℂ → ℝ} {Ω : Set ℂ} :
    SolvesHelmholtzOn k u Ω ↔
      ContDiffOn ℝ 2 u Ω ∧ ∀ x ∈ Ω, Laplacian.laplacian u x + k ^ 2 * u x = 0 := by rfl

/-- Exact transplant of `Δ u + k ^ 2 * u = 0` from `upperHalfPlane` to `openStripZeroPi`. -/
theorem solvesHelmholtzOn_upperHalfPlane_iff_strip (k : ℝ) (u : ℂ → ℝ) :
    SolvesHelmholtzOn k u upperHalfPlane ↔
      (ContDiffOn ℝ 2 (u ∘ Complex.exp) openStripZeroPi ∧
        ∀ s ∈ openStripZeroPi,
          Laplacian.laplacian (u ∘ Complex.exp) s +
            (k ^ 2 * Real.exp (2 * s.re)) * (u ∘ Complex.exp) s = 0) := by
  have hc2_iff : ContDiffOn ℝ 2 u upperHalfPlane ↔
      ContDiffOn ℝ 2 (u ∘ Complex.exp) openStripZeroPi := by
    constructor
    · intro hu s hs
      have hu_at := hu.contDiffAt (isOpen_upperHalfPlane.mem_nhds
        (mapsTo_exp_openStripZeroPi_upperHalfPlane hs))
      exact (hu_at.comp s ((analyticAt_cexp s).contDiffAt.restrict_scalars ℝ)).contDiffWithinAt
    · intro hcomp z hz
      have hlog_an := differentiableOn_log_upperHalfPlane.analyticAt
        (isOpen_upperHalfPlane.mem_nhds hz)
      have hc2_at := hcomp.contDiffAt (isOpen_openStripZeroPi.mem_nhds
        (mapsTo_log_upperHalfPlane_openStripZeroPi hz))
      have heq_nhds : u =ᶠ[𝓝 z] (u ∘ Complex.exp) ∘ Complex.log := by
        filter_upwards [isOpen_upperHalfPlane.mem_nhds hz] with w hw
        simp [exp_log_of_mem_upperHalfPlane hw]
      exact ((hc2_at.comp z (hlog_an.contDiffAt.restrict_scalars ℝ)).congr_of_eventuallyEq
        heq_nhds).contDiffWithinAt
  rw [solvesHelmholtzOn_iff]
  constructor
  · rintro ⟨hu_c2, hu_pde⟩; refine ⟨hc2_iff.mp hu_c2, fun s hs ↦ ?_⟩
    have hz_mem := mapsTo_exp_openStripZeroPi_upperHalfPlane hs
    rw [laplacian_comp_exp (hu_c2.contDiffAt (isOpen_upperHalfPlane.mem_nhds hz_mem)),
      Function.comp_apply]
    linear_combination Real.exp (2 * s.re) * hu_pde _ hz_mem
  · rintro ⟨hcomp_c2, hcomp_pde⟩; have hu_c2 := hc2_iff.mpr hcomp_c2; refine ⟨hu_c2, fun z hz ↦ ?_⟩
    have hs_mem := mapsTo_log_upperHalfPlane_openStripZeroPi hz
    have hpde := hcomp_pde (Complex.log z) hs_mem
    rw [laplacian_comp_exp (hu_c2.contDiffAt (isOpen_upperHalfPlane.mem_nhds
        (mapsTo_exp_openStripZeroPi_upperHalfPlane hs_mem))),
      Function.comp_apply, exp_log_of_mem_upperHalfPlane hz] at hpde
    have hmul : Real.exp (2 * (Complex.log z).re) * (Laplacian.laplacian u z + k ^ 2 * u z) = 0 :=
      by linarith [hpde]
    exact (mul_eq_zero.mp hmul).resolve_left (Real.exp_pos _).ne'

/-- Transformed Helmholtz potential coefficient `k ^ 2 * exp (2 * σ)` in strip coordinates. -/
noncomputable def helmholtzStripCoeff (k σ : ℝ) : ℝ := k ^ 2 * Real.exp (2 * σ)

theorem helmholtzStripCoeff_def (k σ : ℝ) :
    helmholtzStripCoeff k σ = k ^ 2 * Real.exp (2 * σ) := by rfl

/-- Exponential shut-off of the transformed Helmholtz coefficient as `σ = Re s → -∞`. -/
theorem tendsto_helmholtzStripCoeff_atBot (k : ℝ) :
    Tendsto (helmholtzStripCoeff k) Filter.atBot (nhds 0) := by
  rw [show helmholtzStripCoeff k = fun σ ↦ k ^ 2 * Real.exp (2 * σ) from rfl]
  simpa [mul_zero] using tendsto_const_nhds.mul (Real.tendsto_exp_atBot.comp
    (Tendsto.const_mul_atBot (by norm_num : (0 : ℝ) < 2) tendsto_id))

/-- Exponential shut-off of `|Δ (u ∘ exp) s| ≤ k ^ 2 * M * exp (2 * s.re)` for `Re s ≤ 0`. -/
theorem abs_laplacian_comp_exp_le_of_solvesHelmholtzOn {k M : ℝ} {u : ℂ → ℝ}
    (hu : SolvesHelmholtzOn k u upperHalfPlane)
    (hbdd : ∀ z ∈ upperHalfPlane, ‖z‖ ≤ 1 → |u z| ≤ M)
    {s : ℂ} (hs : s ∈ openStripZeroPi) (hs_re : s.re ≤ 0) :
    |Laplacian.laplacian (u ∘ Complex.exp) s| ≤ k ^ 2 * M * Real.exp (2 * s.re) := by
  have hz_mem := mapsTo_exp_openStripZeroPi_upperHalfPlane hs
  have hz_norm : ‖Complex.exp s‖ ≤ 1 := by
    rw [Complex.norm_exp]; exact Real.exp_le_one_iff.mpr hs_re
  have hpde := ((solvesHelmholtzOn_upperHalfPlane_iff_strip k u).mp hu).2 s hs
  have hlap_eq : Laplacian.laplacian (u ∘ Complex.exp) s =
      -(k ^ 2 * Real.exp (2 * s.re) * u (Complex.exp s)) := by
    rw [Function.comp_apply] at hpde; linarith
  rw [hlap_eq, abs_neg, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg k),
    abs_of_pos (Real.exp_pos _)]
  calc k ^ 2 * Real.exp (2 * s.re) * |u (Complex.exp s)|
      ≤ k ^ 2 * Real.exp (2 * s.re) * M :=
        mul_le_mul_of_nonneg_left (hbdd _ hz_mem hz_norm)
          (mul_nonneg (sq_nonneg k) (Real.exp_pos _).le)
    _ = k ^ 2 * M * Real.exp (2 * s.re) := by ring

/-- Concrete bounded Helmholtz plane wave `z ↦ cos (k * z.re)` on `ℂ`. -/
noncomputable def helmholtzPlaneWave (k : ℝ) (z : ℂ) : ℝ := Real.cos (k * z.re)

theorem helmholtzPlaneWave_def (k : ℝ) (z : ℂ) :
    helmholtzPlaneWave k z = Real.cos (k * z.re) := by rfl

/-- Non-vacuity witness: `helmholtzPlaneWave k` solves `Δ u + k ^ 2 * u = 0` on
`upperHalfPlane` and is bounded by `1`. -/
theorem solvesHelmholtzOn_helmholtzPlaneWave (k : ℝ) :
    SolvesHelmholtzOn k (helmholtzPlaneWave k) upperHalfPlane ∧
      ∀ z : ℂ, |helmholtzPlaneWave k z| ≤ 1 := by
  have hfun : helmholtzPlaneWave k = fun z : ℂ ↦ Real.cos (k * z.re) := rfl
  have hc2 : ContDiff ℝ 2 (helmholtzPlaneWave k) :=
    hfun ▸ Real.contDiff_cos.comp (contDiff_const.mul Complex.reCLM.contDiff)
  have hfderiv : ∀ w : ℂ, fderiv ℝ (helmholtzPlaneWave k) w =
      (-k * Real.sin (k * w.re)) • Complex.reCLM := fun w ↦ by
    have hcos : HasDerivAt (fun t : ℝ ↦ Real.cos (k * t)) (-k * Real.sin (k * w.re)) w.re := by
      simpa [mul_comm, neg_mul] using ((hasDerivAt_id w.re).const_mul k).cos
    rw [hfun]; exact (hcos.comp_hasFDerivAt w Complex.reCLM.hasFDerivAt).fderiv
  have hf1_d := (hc2.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  refine ⟨⟨hc2.contDiffOn, fun z _ ↦ ?_⟩, fun z ↦ by
    rw [helmholtzPlaneWave_def]; exact Real.abs_cos_le_one _⟩
  rw [TauCeti.laplacian_eq_fderiv_fderiv_apply_one_add_fderiv_fderiv_apply_I (hf1_d z)]
  have hg1 : (fun w : ℂ ↦ fderiv ℝ (helmholtzPlaneWave k) w 1) =
      fun w ↦ -k * Real.sin (k * w.re) := funext fun w ↦ by rw [hfderiv w]; simp
  have hgI : (fun w : ℂ ↦ fderiv ℝ (helmholtzPlaneWave k) w Complex.I) = fun _ ↦ 0 :=
    funext fun w ↦ by rw [hfderiv w]; simp
  have hsin : HasDerivAt (fun t : ℝ ↦ -k * Real.sin (k * t))
      (-k ^ 2 * Real.cos (k * z.re)) z.re := by
    simpa [pow_two, mul_assoc, mul_comm, neg_mul] using
      (((hasDerivAt_id z.re).const_mul k).sin).const_mul (-k)
  have hd1 : HasFDerivAt (fun w : ℂ ↦ -k * Real.sin (k * w.re))
      ((-k ^ 2 * Real.cos (k * z.re)) • Complex.reCLM) z :=
    hsin.comp_hasFDerivAt z Complex.reCLM.hasFDerivAt
  have hf1_val : fderiv ℝ (fun w : ℂ ↦ fderiv ℝ (helmholtzPlaneWave k) w 1) z 1 =
      -k ^ 2 * Real.cos (k * z.re) := by rw [hg1, hd1.fderiv]; simp
  have hfI_val : fderiv ℝ (fun w : ℂ ↦ fderiv ℝ (helmholtzPlaneWave k) w Complex.I) z Complex.I =
      0 := by rw [hgI, (hasFDerivAt_const (0 : ℝ) z).fderiv]; simp
  rw [hf1_val, hfI_val, add_zero, helmholtzPlaneWave_def]; ring

end ConformalLaplacianAndHelmholtz

end Papers.arxiv_2303_01967
