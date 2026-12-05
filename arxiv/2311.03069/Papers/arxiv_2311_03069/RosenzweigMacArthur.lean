module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Niklas L. P. Lundström, Gunnar J.
   Söderbacka, "Analytical approximations of Lotka-Volterra integrals", arXiv:2311.03069,
   https://arxiv.org/abs/2311.03069. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2311_03069/README.md.
-/

public import Papers.arxiv_2311_03069.GeneralPredatorPrey

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Rosenzweig-MacArthur nondimensionalization and predator minimum bounds

This module formalizes the Holling type II Rosenzweig-MacArthur predator-prey nondimensionalization
and the repaired predator minimum estimates from Section 3 of Niklas L. P. Lundström and Gunnar J.
Söderbacka, "Analytical approximations of Lotka-Volterra integrals" (arXiv:2311.03069, CC0 1.0).

## Main declarations

* `Papers.arxiv_2311_03069.rmPreyResponse`: nondimensional prey response $h(s) = (1 - s)(s + a)$.
* `Papers.arxiv_2311_03069.rosenzweigMacArthur_nondim`: nonlinear time-rescaled
  nondimensionalization to $s' = (h(s) - x) s$, $x' = m (s - \lambda) x$.
* `Papers.arxiv_2311_03069.rmPreyResponse_bounds_Ioo_iff`: exact parameter equivalence
  $(\forall s \in (0, \lambda),\; a < h(s) < h(\lambda)) \iff 2 \lambda + a \le 1$.
* `Papers.arxiv_2311_03069.rosenzweigMacArthur_shrunk_intersection_bounds`,
  `Papers.arxiv_2311_03069.rosenzweigMacArthur_predator_min_bounds`: repaired predator minimum
  estimates and shrunk-interval variant for $0 < \lambda^* \le \lambda$.

## Source correspondence

* `LV_2024_05.tex` lines 814–820, 987–1035:
  `Papers.arxiv_2311_03069.rmPreyResponse`,
  `Papers.arxiv_2311_03069.rosenzweigMacArthur_nondim`,
  `Papers.arxiv_2311_03069.rmPreyResponse_bounds_Ioo_iff`,
  `Papers.arxiv_2311_03069.rosenzweigMacArthur_shrunk_intersection_bounds`,
  `Papers.arxiv_2311_03069.rosenzweigMacArthur_predator_min_bounds`.

## Formalization Notes

* In `LV_2024_05.tex` (arXiv:2311.03069), lines 1010–1025, the derivation
  asserts $a < h(s) < h(\lambda)$ on $(0, \lambda)$ under $m > 0$ and $\lambda \in (0, 1)$
  ($a > 0$), omitting $2 \lambda + a \le 1$. By `rmPreyResponse_bounds_Ioo_iff`, this holds on
  $(0, \lambda)$ if and only if $2 \lambda + a \le 1$.
-/

public section

namespace Papers.arxiv_2311_03069

open Filter Set Topology

/-! ### Rosenzweig-MacArthur nondimensionalization and repaired predator minimum bounds -/

/-- Nondimensional Rosenzweig-MacArthur prey per-capita response function
$h(s) = (1 - s)(s + a)$. -/
noncomputable def rmPreyResponse (a s : ℝ) : ℝ := (1 - s) * (s + a)

/-- Definitional unfolding of `rmPreyResponse`. -/
theorem rmPreyResponse_def : rmPreyResponse = fun a s ↦ (1 - s) * (s + a) := by rfl

@[simp, grind =]
theorem rmPreyResponse_apply (a s : ℝ) : rmPreyResponse a s = (1 - s) * (s + a) := by rfl

/-- Nondimensionalization of the standard Holling type II Rosenzweig-MacArthur predator-prey system
$S' = r S(1 - S / K) - q \frac{S}{S + A} X$, $X' = p \frac{S}{S + A} X - d X$ ($r, K, q, A, d > 0$,
$d < p$) under the state-dependent time change $t'(\tau) = \frac{A + S(t(\tau))}{r K}$, yielding
$s'(\tau) = (h(s(\tau)) - x(\tau)) s(\tau)$ and $x'(\tau) = m (s(\tau) - \lambda) x(\tau)$ with
$s = S / K$, $x = \frac{q X}{r K}$, $a = A / K$, $m = (p - d) / r$, and
$\lambda = \frac{d A}{(p - d) K}$. -/
theorem rosenzweigMacArthur_nondim {r K p q d A τ : ℝ} {t S X : ℝ → ℝ}
    (hr : 0 < r) (hK : 0 < K) (hq : 0 < q) (hA : 0 < A) (hd : 0 < d) (hdp : d < p)
    (hSA : S (t τ) + A ≠ 0)
    (ht : HasDerivAt t ((A + S (t τ)) / (r * K)) τ)
    (hS : HasDerivAt S
      (r * S (t τ) * (1 - S (t τ) / K) - q * (S (t τ) / (S (t τ) + A)) * X (t τ)) (t τ))
    (hX : HasDerivAt X
      (p * (S (t τ) / (S (t τ) + A)) * X (t τ) - d * X (t τ)) (t τ)) :
    let s : ℝ → ℝ := fun u ↦ S (t u) / K
    let x : ℝ → ℝ := fun u ↦ (q / (r * K)) * X (t u)
    let a : ℝ := A / K
    let m : ℝ := (p - d) / r
    let lam : ℝ := d * A / ((p - d) * K)
    HasDerivAt s ((rmPreyResponse a (s τ) - x τ) * s τ) τ ∧
    HasDerivAt x (m * (s τ - lam) * x τ) τ ∧
    0 < a ∧ 0 < m ∧ 0 < lam ∧
    (0 < s τ ↔ 0 < S (t τ)) ∧ (0 < x τ ↔ 0 < X (t τ)) := by
  intro s x a m lam
  have hpd : 0 < p - d := sub_pos.mpr hdp
  have hrK : 0 < r * K := mul_pos hr hK
  refine ⟨((hS.comp τ ht).div_const K).congr_deriv ?_,
    ((hX.comp τ ht).const_mul (q / (r * K))).congr_deriv ?_,
    div_pos hA hK, div_pos hpd hr, div_pos (mul_pos hd hA) (mul_pos hpd hK),
    div_pos_iff_of_pos_right hK, mul_pos_iff_of_pos_left (div_pos hq hrK)⟩
  · dsimp only [s, x, a]; rw [rmPreyResponse_apply]
    field_simp [hr.ne', hK.ne', hSA]; ring
  · dsimp only [s, x, m, lam]
    field_simp [hr.ne', hK.ne', hpd.ne', hSA]; ring

/-- Necessary and sufficient parameter condition for $a < h(s) < h(\lambda)$ across $(0, \lambda)$:
for $\lambda > 0$, $(1 - s)(s + a)$ stays strictly between $a$ and $h(\lambda)$ on $(0, \lambda)$
if and only if $2 \lambda + a \le 1$. -/
theorem rmPreyResponse_bounds_Ioo_iff {a lam : ℝ} (hlam : 0 < lam) :
    (∀ s ∈ Set.Ioo 0 lam, a < rmPreyResponse a s ∧ rmPreyResponse a s < rmPreyResponse a lam) ↔
      2 * lam + a ≤ 1 := by
  have hid1 : ∀ s, rmPreyResponse a s - a = s * (1 - a - s) := fun s ↦ by
    rw [rmPreyResponse_apply]; ring
  have hid2 : ∀ s, rmPreyResponse a lam - rmPreyResponse a s =
      (lam - s) * (1 - a - lam - s) := fun s ↦ by
    rw [rmPreyResponse_apply, rmPreyResponse_apply]; ring
  refine ⟨fun hall ↦ ?_, fun hle s hs ↦ ?_⟩
  · by_contra hgt; push Not at hgt
    let s : ℝ := max (lam / 2) (1 - a - lam)
    have hs_mem : s ∈ Set.Ioo 0 lam := ⟨lt_of_lt_of_le (half_pos hlam) (le_max_left _ _),
      max_lt (half_lt_self hlam) (by linarith)⟩
    have hlt := (hall s hs_mem).2
    have hnonpos : (lam - s) * (1 - a - lam - s) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hs_mem.2.le)
        (sub_nonpos.mpr (le_max_right _ _))
    linarith [hid2 s]
  · refine ⟨?_, ?_⟩
    · have hpos : 0 < s * (1 - a - s) := mul_pos hs.1 (by linarith [hs.2])
      linarith [hid1 s]
    · have hpos : 0 < (lam - s) * (1 - a - lam - s) :=
        mul_pos (sub_pos.mpr hs.2) (by linarith [hs.2])
      linarith [hid2 s]

/-- Shrunk-interval return estimate for the nondimensional Rosenzweig-MacArthur system
$s' = (h(s) - x) s$, $x' = m(s - \lambda) x$: for $0 < \lambda^* \le \lambda$ satisfying
$2 \lambda^* + a \le 1$ with $a, m > 0$, a positive trajectory starting at $s(\tau_0) = \lambda^*$
with $x(\tau_0) > h(\lambda^*)$ and staying in $s(\tau) < \lambda^*$ on $(\tau_0, \tau_1)$ until
returning to $s(\tau_1) = \lambda^*$ satisfies the two-sided Lambert-$W$, integral-factor, and
first-order Padé bounds with barriers $F_{\mathrm{lo}} = a$ and
$F_{\mathrm{hi}} = h(\lambda^*)$. -/
theorem rosenzweigMacArthur_shrunk_intersection_bounds {a m lam lam_star τ₀ τ₁ : ℝ}
    {x s : ℝ → ℝ}
    (hτ : τ₀ < τ₁) (ha : 0 < a) (hm : 0 < m)
    (hlam_star : 0 < lam_star) (hlam_le : lam_star ≤ lam) (hpar : 2 * lam_star + a ≤ 1)
    (hx₀ : rmPreyResponse a lam_star < x τ₀)
    (hpos : ∀ τ ∈ Set.Icc τ₀ τ₁, 0 < s τ ∧ 0 < x τ)
    (hs_ode : ∀ τ ∈ Set.Icc τ₀ τ₁, HasDerivAt s ((rmPreyResponse a (s τ) - x τ) * s τ) τ)
    (hx_ode : ∀ τ ∈ Set.Icc τ₀ τ₁, HasDerivAt x (m * (s τ - lam) * x τ) τ)
    (hs₀ : s τ₀ = lam_star) (hs₁ : s τ₁ = lam_star)
    (hs_lt : ∀ τ ∈ Set.Ioo τ₀ τ₁, s τ < lam_star) :
    let x₀ := x τ₀; let x₁ := x τ₁
    let h_star := rmPreyResponse a lam_star
    let Y_lo := (x₀ / a) * Real.exp (-x₀ / a)
    let Y_hi := (x₀ / h_star) * Real.exp (-x₀ / h_star)
    let z₁ := padeLowerBound Y_lo
    let z₂ := padeUpperBound Y_hi
    let z₀ := padeLinearBound Y_hi
    (∀ τ ∈ Set.Icc τ₀ τ₁, x₁ ≤ x τ ∧ x τ ≤ x₀) ∧
    (-a * Real.lambertW (-(x₀ / a) * Real.exp (-x₀ / a)) < x₁ ∧
      x₁ < -h_star * Real.lambertW (-(x₀ / h_star) * Real.exp (-x₀ / h_star))) ∧
    (invIntegralFactor (x₀ / a) * x₀ * Real.exp (-x₀ / a) < x₁ ∧
      x₁ < invIntegralFactor (x₀ / h_star) * x₀ * Real.exp (-x₀ / h_star)) ∧
    Real.exp (-x₀ / a) < z₁ * Real.exp (-x₀ / a) ∧
    z₁ * Real.exp (-x₀ / a) < x₁ / x₀ ∧
    x₁ / x₀ < z₂ * Real.exp (-x₀ / h_star) ∧
    z₂ * Real.exp (-x₀ / h_star) < z₀ * Real.exp (-x₀ / h_star) ∧
    z₀ * Real.exp (-x₀ / h_star) < Real.exp (1 - x₀ / h_star) ∧
    z₂ * Real.exp (-x₀ / h_star) < z₀ * Real.exp (x₀ / h_star) ∧
    z₀ * Real.exp (x₀ / h_star) < Real.exp (1 + x₀ / h_star) := by
  have hlam_pos : 0 < lam := hlam_star.trans_le hlam_le
  have hx_anti : AntitoneOn x (Set.Icc τ₀ τ₁) :=
    antiOn_Icc_hd hx_ode fun τ hmem ↦ mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos hm.le (sub_nonpos.mpr ((hs_lt τ hmem).le.trans hlam_le)))
      (hpos τ ⟨hmem.1.le, hmem.2.le⟩).2.le
  have hextr : ∀ τ ∈ Set.Icc τ₀ τ₁, x τ₁ ≤ x τ ∧ x τ ≤ x τ₀ := fun τ hmem ↦
    ⟨hx_anti hmem ⟨hτ.le, le_rfl⟩ hmem.2, hx_anti ⟨le_rfl, hτ.le⟩ hmem hmem.1⟩
  have hresp := (rmPreyResponse_bounds_Ioo_iff hlam_star).mpr hpar
  have hgen := general_predator_intersection_bounds
    (H := fun u ↦ rmPreyResponse a u * u) (φ := id) (X := x) (S := s)
    (p := m) (d := m * lam) (F_lo := a) (F_hi := rmPreyResponse a lam_star)
    hτ hm (mul_pos hm hlam_pos) ha hx₀ continuousOn_id
    (fun τ hmem ↦ ⟨(hpos τ hmem).1, (hpos τ hmem).2, (hpos τ hmem).1⟩)
    (fun τ hmem ↦ (hs_ode τ hmem).congr_deriv (by simp only [id_eq]; ring))
    (fun τ hmem ↦ (hx_ode τ hmem).congr_deriv (by simp only [id_eq]; ring))
    (hs₁.trans hs₀.symm)
    fun τ hmem ↦ by
      have hs_pos : 0 < s τ := (hpos τ ⟨hmem.1.le, hmem.2.le⟩).1
      have hs_mem : s τ ∈ Set.Ioo 0 lam_star := ⟨hs_pos, hs_lt τ hmem⟩
      have hd_div : m * lam / m = lam := mul_div_cancel_left₀ lam hm.ne'
      have hH_div : rmPreyResponse a (s τ) * s τ / s τ = rmPreyResponse a (s τ) :=
        mul_div_cancel_right₀ _ hs_pos.ne'
      simp only [id_eq, hd_div, hH_div]
      exact ⟨(hs_lt τ hmem).trans_le hlam_le, (hresp (s τ) hs_mem).1, (hresp (s τ) hs_mem).2⟩
  exact ⟨hextr, hgen⟩

/-- Repaired predator minimum bounds for the nondimensional Rosenzweig-MacArthur system
$s' = (h(s) - x) s$, $x' = m(s - \lambda) x$ under $2 \lambda + a \le 1$ with $a, m, \lambda > 0$:
along a positive trajectory starting on the predator isocline $s(\tau_0) = \lambda$ with
$x(\tau_0) > h(\lambda)$ and remaining in $s(\tau) < \lambda$ on $(\tau_0, \tau_1)$ until returning
to $s(\tau_1) = \lambda$, $x(\tau_0)$ and $x(\tau_1)$ are the maximum and minimum predator
biomasses on $[\tau_0, \tau_1]$ and satisfy both the negative-exponent and positive-exponent
first-order Padé bounds as well as the Lambert-$W$ and integral-factor estimates. -/
theorem rosenzweigMacArthur_predator_min_bounds {a m lam τ₀ τ₁ : ℝ} {x s : ℝ → ℝ}
    (hτ : τ₀ < τ₁) (ha : 0 < a) (hm : 0 < m) (hlam : 0 < lam) (hpar : 2 * lam + a ≤ 1)
    (hx₀ : rmPreyResponse a lam < x τ₀)
    (hpos : ∀ τ ∈ Set.Icc τ₀ τ₁, 0 < s τ ∧ 0 < x τ)
    (hs_ode : ∀ τ ∈ Set.Icc τ₀ τ₁, HasDerivAt s ((rmPreyResponse a (s τ) - x τ) * s τ) τ)
    (hx_ode : ∀ τ ∈ Set.Icc τ₀ τ₁, HasDerivAt x (m * (s τ - lam) * x τ) τ)
    (hs₀ : s τ₀ = lam) (hs₁ : s τ₁ = lam)
    (hs_lt : ∀ τ ∈ Set.Ioo τ₀ τ₁, s τ < lam) :
    let x₀ := x τ₀; let x₁ := x τ₁; let h_lam := rmPreyResponse a lam
    let Y_lo := (x₀ / a) * Real.exp (-x₀ / a); let Y_hi := (x₀ / h_lam) * Real.exp (-x₀ / h_lam)
    let z₁ := padeLowerBound Y_lo; let z₂ := padeUpperBound Y_hi; let z₀ := padeLinearBound Y_hi
    lam < 1 ∧ (∀ τ ∈ Set.Icc τ₀ τ₁, x₁ ≤ x τ ∧ x τ ≤ x₀) ∧
    (-a * Real.lambertW (-(x₀ / a) * Real.exp (-x₀ / a)) < x₁ ∧
      x₁ < -h_lam * Real.lambertW (-(x₀ / h_lam) * Real.exp (-x₀ / h_lam))) ∧
    (invIntegralFactor (x₀ / a) * x₀ * Real.exp (-x₀ / a) < x₁ ∧
      x₁ < invIntegralFactor (x₀ / h_lam) * x₀ * Real.exp (-x₀ / h_lam)) ∧
    Real.exp (-x₀ / a) < z₁ * Real.exp (-x₀ / a) ∧ z₁ * Real.exp (-x₀ / a) < x₁ / x₀ ∧
    x₁ / x₀ < z₂ * Real.exp (-x₀ / h_lam) ∧
    z₂ * Real.exp (-x₀ / h_lam) < z₀ * Real.exp (-x₀ / h_lam) ∧
    z₀ * Real.exp (-x₀ / h_lam) < Real.exp (1 - x₀ / h_lam) ∧
    z₂ * Real.exp (-x₀ / h_lam) < z₀ * Real.exp (x₀ / h_lam) ∧
    z₀ * Real.exp (x₀ / h_lam) < Real.exp (1 + x₀ / h_lam) :=
  ⟨by linarith, rosenzweigMacArthur_shrunk_intersection_bounds hτ ha hm hlam le_rfl hpar hx₀
    hpos hs_ode hx_ode hs₀ hs₁ hs_lt⟩


end Papers.arxiv_2311_03069

end
