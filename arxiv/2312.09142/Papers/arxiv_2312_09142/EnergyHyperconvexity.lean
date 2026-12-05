module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omar Benslimane, Nazih Abderrazzak Gadhi,
   "Comments on "Necessary optimality conditions of an optimization problem governed by a double
   phase PDE"", arXiv:2312.09142, https://arxiv.org/abs/2312.09142. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2312_09142.EnergyFunctional
public import Papers.arxiv_2312_09142.Hyperconvexity
public import TauCeti.Analysis.Sobolev.W1p.Zero

import Mathlib.Tactic

/-!
# Auxiliary Integrand Bounds and `p`-Hyperconvexity of the Double-Phase Energy Functional

This module formalizes the corrected auxiliary integrand bound `[1, Lemma 7]` and the
`p`-hyperconvexity of the double-phase energy functional `\mathcal{J}` from `arXiv:2312.09142`
(Section 1, lines 171--172, and Section 2, lines 201--215, 299--317):

1. **Auxiliary integrand `\mathcal{X}_i(x)` in `[1, Lemma 7]`**: for `0 < q \le p`, replacing
   the prefactor `1/p` by `1/q` bounds the sum of the `p`- and `q`-energy integrands from above,
   whereas `1/p` fails strictly whenever `q < p`, `\mu(x) > 0`, and
   `\partial_{x_i}(u+v)(x) \ne 0`.
2. **`p`-Hyperconvexity of `\mathcal{J}`**: for `2 \le p`, `1 \le q \le p`,
   `0 \le \mu(x) \le \mu_1`, and integrable source pairing, `\mathcal{J}` satisfies the
   `p`-hyperconvexity inequality with modulus `(1 / 2) ^ (p - 1) / p > 0` in
   `sobolevW1p0GradNorm`, and for `2 \le q \le p` satisfies the two-exponent inequality from
   which the `q`-term is dropped as in the corrected `[1, Lemma 5]`.

## Main declarations

- `Papers.arxiv_2312_09142.lemma7AuxIntegrand`,
  `Papers.arxiv_2312_09142.lemma7AuxIntegrand_def`,
  `Papers.arxiv_2312_09142.lemma7AuxIntegrand_ge`,
  `Papers.arxiv_2312_09142.lemma7AuxIntegrand_old_factor_fails`
- `Papers.arxiv_2312_09142.doublePhaseEnergy_two_exponent_hyperconvex_ineq`,
  `Papers.arxiv_2312_09142.doublePhaseEnergy_hyperconvex_ineq`

## Source correspondence

- `main.tex`:
  - Lines 171--172, 299--317: `doublePhaseEnergy_hyperconvex_ineq`,
    `doublePhaseEnergy_two_exponent_hyperconvex_ineq`.
  - Lines 201--215: `lemma7AuxIntegrand`, `lemma7AuxIntegrand_ge`,
    `lemma7AuxIntegrand_old_factor_fails`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2312_09142

open Bornology MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal NNReal

/-! ### Auxiliary Integrand `\mathcal{X}_i(x)` in `[1, Lemma 7]` (`main.tex` lines 201--215) -/

section Lemma7Bound

variable {n : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin n))}

/-- The corrected auxiliary integrand `\mathcal{X}_i(x)` in the proof of `[1, Lemma 7]`
(`main.tex` lines 211--215):
`\mathcal{X}_i(x) = \frac{1}{q}(|\partial_{x_i} u + \partial_{x_i} v|^p +`
`\mu(x)|\partial_{x_i} u + \partial_{x_i} v|^q)`. -/
def lemma7AuxIntegrand {p : ENNReal} [Fact (1 ≤ p)] (q : ℝ)
    (μ : EuclideanSpace ℝ (Fin n) → ℝ) (u v : TauCeti.W1p0 volume Omega p) (i : Fin n)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (1 / q) * (|weakPartialDeriv u i x + weakPartialDeriv v i x| ^ p.toReal +
    μ x * |weakPartialDeriv u i x + weakPartialDeriv v i x| ^ q)

theorem lemma7AuxIntegrand_def {p : ENNReal} [Fact (1 ≤ p)] (q : ℝ)
    (μ : EuclideanSpace ℝ (Fin n) → ℝ) (u v : TauCeti.W1p0 volume Omega p) (i : Fin n)
    (x : EuclideanSpace ℝ (Fin n)) :
    lemma7AuxIntegrand q μ u v i x =
      (1 / q) * (|weakPartialDeriv u i x + weakPartialDeriv v i x| ^ p.toReal +
        μ x * |weakPartialDeriv u i x + weakPartialDeriv v i x| ^ q) := by
  unfold lemma7AuxIntegrand
  rfl

/-- Corrected upper bound for `[1, Lemma 7]` (`main.tex` lines 201--215): when `0 < q \le p`,
replacing the prefactor `1/p` by `1/q` bounds the sum of the `p`- and `q`-energy terms from
above. -/
theorem lemma7AuxIntegrand_ge {p q : ℝ} (hq : 0 < q) (hqp : q ≤ p) [Fact (1 ≤ ENNReal.ofReal p)]
    {μ : EuclideanSpace ℝ (Fin n) → ℝ} (u v : TauCeti.W1p0 volume Omega (ENNReal.ofReal p))
    (i : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    (1 / p) * |weakPartialDeriv u i x + weakPartialDeriv v i x| ^ p +
      (1 / q) * μ x * |weakPartialDeriv u i x + weakPartialDeriv v i x| ^ q ≤
      lemma7AuxIntegrand q μ u v i x := by
  have hp0 : 0 < p := by linarith
  have hinv : 1 / p ≤ 1 / q := one_div_le_one_div_of_le hq hqp
  have ha : 0 ≤ |weakPartialDeriv u i x + weakPartialDeriv v i x| ^ p :=
    Real.rpow_nonneg (abs_nonneg _) p
  rw [lemma7AuxIntegrand_def, ENNReal.toReal_ofReal hp0.le]
  nlinarith

/-- Sharpness of the `1/q` prefactor: when `0 < q < p`, `\mu(x) > 0`, and
`\partial_{x_i} u(x) + \partial_{x_i} v(x) \ne 0`, the original prefactor `1/p` strictly
underestimates the energy integrand. -/
theorem lemma7AuxIntegrand_old_factor_fails {p q : ℝ} (hq : 0 < q) (hqp : q < p)
    [Fact (1 ≤ ENNReal.ofReal p)] {μ : EuclideanSpace ℝ (Fin n) → ℝ}
    (u v : TauCeti.W1p0 volume Omega (ENNReal.ofReal p)) (i : Fin n)
    {x : EuclideanSpace ℝ (Fin n)} (hμx : 0 < μ x)
    (hgrad : weakPartialDeriv u i x + weakPartialDeriv v i x ≠ 0) :
    (1 / p) * (|weakPartialDeriv u i x + weakPartialDeriv v i x| ^ p +
      μ x * |weakPartialDeriv u i x + weakPartialDeriv v i x| ^ q) <
      (1 / p) * |weakPartialDeriv u i x + weakPartialDeriv v i x| ^ p +
        (1 / q) * μ x * |weakPartialDeriv u i x + weakPartialDeriv v i x| ^ q := by
  have hinv : 1 / p < 1 / q := one_div_lt_one_div_of_lt hq hqp
  have hpos_q : 0 < μ x * |weakPartialDeriv u i x + weakPartialDeriv v i x| ^ q :=
    mul_pos hμx (Real.rpow_pos_of_pos (abs_pos.mpr hgrad) q)
  nlinarith

end Lemma7Bound

/-! ### `p`-Hyperconvexity of `\mathcal{J}` on `\mathcal{W}_0^{1,p}(\Omega)` -/

section EnergyHyperconvexity

variable {n : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin n))}

private lemma coord_rpow_hyperconvex {p : ℝ} (hp2 : 2 ≤ p) [Fact (1 ≤ ENNReal.ofReal p)]
    (u v : TauCeti.W1p0 volume Omega (ENNReal.ofReal p)) {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1)
    (i : Fin n) :
    (∫ x in Omega, |weakPartialDeriv (θ • u + (1 - θ) • v) i x| ^ p) +
      (1 / 2 : ℝ) ^ (p - 1) * min θ (1 - θ) *
        (∫ x in Omega, |weakPartialDeriv (u - v) i x| ^ p) ≤
      θ * (∫ x in Omega, |weakPartialDeriv u i x| ^ p) +
        (1 - θ) * (∫ x in Omega, |weakPartialDeriv v i x| ^ p) := by
  have hp1 : 1 ≤ p := by linarith
  have hcomb_eq : (∫ x in Omega, |weakPartialDeriv (θ • u + (1 - θ) • v) i x| ^ p) =
      ∫ x in Omega, (1 : ℝ) * |θ * weakPartialDeriv u i x +
        (1 - θ) * weakPartialDeriv v i x| ^ p := by
    refine integral_congr_ae ?_
    filter_upwards [weakPartialDeriv_comb_ae u v θ i] with x hx
    rw [hx, one_mul]
  have hdiff_eq : (∫ x in Omega, |weakPartialDeriv (u - v) i x| ^ p) =
      ∫ x in Omega, (1 : ℝ) * |weakPartialDeriv u i x - weakPartialDeriv v i x| ^ p := by
    refine integral_congr_ae ?_
    filter_upwards [weakPartialDeriv_sub_ae u v i] with x hx
    rw [hx, one_mul]
  have hint_u : Integrable (fun x ↦ (1 : ℝ) * |weakPartialDeriv u i x| ^ p)
      (volume.restrict Omega) := by
    simpa only [one_mul] using integrable_abs_weakPartialDeriv_rpow hp1 u i
  have hint_v : Integrable (fun x ↦ (1 : ℝ) * |weakPartialDeriv v i x| ^ p)
      (volume.restrict Omega) := by
    simpa only [one_mul] using integrable_abs_weakPartialDeriv_rpow hp1 v i
  have hint_diff : Integrable
      (fun x ↦ (1 : ℝ) * |weakPartialDeriv u i x - weakPartialDeriv v i x| ^ p)
      (volume.restrict Omega) := by
    refine (integrable_abs_weakPartialDeriv_rpow hp1 (u - v) i).congr ?_
    filter_upwards [weakPartialDeriv_sub_ae u v i] with x hx
    rw [hx, one_mul]
  have hint_comb : Integrable
      (fun x ↦ (1 : ℝ) * |θ * weakPartialDeriv u i x + (1 - θ) * weakPartialDeriv v i x| ^ p)
      (volume.restrict Omega) := by
    refine (integrable_abs_weakPartialDeriv_rpow hp1 (θ • u + (1 - θ) • v) i).congr ?_
    filter_upwards [weakPartialDeriv_comb_ae u v θ i] with x hx
    rw [hx, one_mul]
  have hineq := integral_weighted_abs_rpow_ineq hp2 (fun _ ↦ zero_le_one)
    hint_u hint_v hint_diff hθ hint_comb
  simp only [one_mul] at hcomb_eq hdiff_eq hineq
  rw [hcomb_eq, hdiff_eq]
  exact hineq

private lemma coord_weighted_rpow_hyperconvex
    (hOmega : IsBounded (Omega : Set (EuclideanSpace ℝ (Fin n))))
    {p q μ₁ : ℝ} (hq2 : 2 ≤ q) (hqp : q ≤ p) [Fact (1 ≤ ENNReal.ofReal p)]
    {μ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hμ_meas : AEStronglyMeasurable μ (volume.restrict Omega))
    (hμ : DoublePhaseWeightBound (Omega : Set (EuclideanSpace ℝ (Fin n))) μ μ₁)
    (u v : TauCeti.W1p0 volume Omega (ENNReal.ofReal p)) {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1)
    (i : Fin n) :
    (∫ x in Omega, μ x * |weakPartialDeriv (θ • u + (1 - θ) • v) i x| ^ q) +
      (1 / 2 : ℝ) ^ (q - 1) * min θ (1 - θ) *
        (∫ x in Omega, μ x * |weakPartialDeriv (u - v) i x| ^ q) ≤
      θ * (∫ x in Omega, μ x * |weakPartialDeriv u i x| ^ q) +
        (1 - θ) * (∫ x in Omega, μ x * |weakPartialDeriv v i x| ^ q) := by
  have hq1 : 1 ≤ q := by linarith
  let μplus : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ max (μ x) 0
  have hμ_ae_eq : μ =ᵐ[volume.restrict Omega] μplus := by
    rw [Filter.EventuallyEq, ae_restrict_iff' Omega.isOpen.measurableSet]
    refine ae_of_all _ fun x hx ↦ ?_
    exact (max_eq_left (hμ.nonneg hx)).symm
  have h_ae_u : (fun x ↦ μ x * |weakPartialDeriv u i x| ^ q) =ᵐ[volume.restrict Omega]
      fun x ↦ μplus x * |weakPartialDeriv u i x| ^ q := by
    filter_upwards [hμ_ae_eq] with x hx; rw [hx]
  have h_ae_v : (fun x ↦ μ x * |weakPartialDeriv v i x| ^ q) =ᵐ[volume.restrict Omega]
      fun x ↦ μplus x * |weakPartialDeriv v i x| ^ q := by
    filter_upwards [hμ_ae_eq] with x hx; rw [hx]
  have h_ae_diff : (fun x ↦ μ x * |weakPartialDeriv (u - v) i x| ^ q) =ᵐ[volume.restrict Omega]
      fun x ↦ μplus x * |weakPartialDeriv u i x - weakPartialDeriv v i x| ^ q := by
    filter_upwards [hμ_ae_eq, weakPartialDeriv_sub_ae u v i] with x hx hsub
    rw [hx, hsub]
  have h_ae_comb :
      (fun x ↦ μ x * |weakPartialDeriv (θ • u + (1 - θ) • v) i x| ^ q) =ᵐ[volume.restrict Omega]
      fun x ↦ μplus x * |θ * weakPartialDeriv u i x + (1 - θ) * weakPartialDeriv v i x| ^ q := by
    filter_upwards [hμ_ae_eq, weakPartialDeriv_comb_ae u v θ i] with x hx hcomb
    rw [hx, hcomb]
  have hint_u :=
    (integrable_weighted_weakPartialDeriv_rpow_of_le hOmega hq1 hqp hμ_meas hμ u i).congr h_ae_u
  have hint_v :=
    (integrable_weighted_weakPartialDeriv_rpow_of_le hOmega hq1 hqp hμ_meas hμ v i).congr h_ae_v
  have hint_diff :=
    (integrable_weighted_weakPartialDeriv_rpow_of_le hOmega hq1 hqp hμ_meas hμ (u - v) i).congr
      h_ae_diff
  have hint_comb :=
    (integrable_weighted_weakPartialDeriv_rpow_of_le hOmega hq1 hqp hμ_meas hμ
      (θ • u + (1 - θ) • v) i).congr h_ae_comb
  have hineq := integral_weighted_abs_rpow_ineq hq2 (fun x ↦ le_max_right (μ x) 0)
    hint_u hint_v hint_diff hθ hint_comb
  rw [integral_congr_ae h_ae_comb, integral_congr_ae h_ae_diff,
    integral_congr_ae h_ae_u, integral_congr_ae h_ae_v]
  exact hineq

private lemma coord_weighted_rpow_convex
    (hOmega : IsBounded (Omega : Set (EuclideanSpace ℝ (Fin n))))
    {p q μ₁ : ℝ} (hq1 : 1 ≤ q) (hqp : q ≤ p) [Fact (1 ≤ ENNReal.ofReal p)]
    {μ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hμ_meas : AEStronglyMeasurable μ (volume.restrict Omega))
    (hμ : DoublePhaseWeightBound (Omega : Set (EuclideanSpace ℝ (Fin n))) μ μ₁)
    (u v : TauCeti.W1p0 volume Omega (ENNReal.ofReal p)) {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1)
    (i : Fin n) :
    ∫ x in Omega, μ x * |weakPartialDeriv (θ • u + (1 - θ) • v) i x| ^ q ≤
      θ * (∫ x in Omega, μ x * |weakPartialDeriv u i x| ^ q) +
        (1 - θ) * (∫ x in Omega, μ x * |weakPartialDeriv v i x| ^ q) := by
  have hq0 : 0 < q := by linarith
  have hint_u := integrable_weighted_weakPartialDeriv_rpow_of_le hOmega hq1 hqp hμ_meas hμ u i
  have hint_v := integrable_weighted_weakPartialDeriv_rpow_of_le hOmega hq1 hqp hμ_meas hμ v i
  have hint_comb := integrable_weighted_weakPartialDeriv_rpow_of_le hOmega hq1 hqp hμ_meas hμ
    (θ • u + (1 - θ) • v) i
  have hpt : ∀ᵐ x ∂volume.restrict Omega,
      μ x * |weakPartialDeriv (θ • u + (1 - θ) • v) i x| ^ q ≤
        θ * (μ x * |weakPartialDeriv u i x| ^ q) +
          (1 - θ) * (μ x * |weakPartialDeriv v i x| ^ q) := by
    have hμ_nn : ∀ᵐ x ∂volume.restrict Omega, 0 ≤ μ x := by
      rw [ae_restrict_iff' Omega.isOpen.measurableSet]
      exact ae_of_all _ fun x hx ↦ hμ.nonneg hx
    filter_upwards [hμ_nn, weakPartialDeriv_comb_ae u v θ i] with x hμx hcomb
    rw [hcomb]
    have htri : |θ * weakPartialDeriv u i x + (1 - θ) * weakPartialDeriv v i x| ≤
        θ * |weakPartialDeriv u i x| + (1 - θ) * |weakPartialDeriv v i x| :=
      (abs_add_le _ _).trans_eq (by
        rw [abs_mul, abs_mul, abs_of_nonneg hθ.1, abs_of_nonneg (sub_nonneg.mpr hθ.2)])
    have hmono : |θ * weakPartialDeriv u i x + (1 - θ) * weakPartialDeriv v i x| ^ q ≤
        (θ * |weakPartialDeriv u i x| + (1 - θ) * |weakPartialDeriv v i x|) ^ q :=
      Real.rpow_le_rpow (abs_nonneg _) htri hq0.le
    have hconv := (convexOn_rpow hq1).2 (mem_Ici.mpr (abs_nonneg (weakPartialDeriv u i x)))
      (mem_Ici.mpr (abs_nonneg (weakPartialDeriv v i x)))
      hθ.1 (sub_nonneg.mpr hθ.2) (add_sub_cancel θ 1)
    simp only [smul_eq_mul] at hconv
    have hmul := mul_le_mul_of_nonneg_left (hmono.trans hconv) hμx
    linarith
  have hint :=
    integral_mono_ae hint_comb ((hint_u.const_mul θ).add (hint_v.const_mul (1 - θ))) hpt
  have h_rhs :
      ∫ x in Omega,
        ((fun y ↦ θ * (μ y * |weakPartialDeriv u i y| ^ q)) +
          fun y ↦ (1 - θ) * (μ y * |weakPartialDeriv v i y| ^ q)) x =
      θ * (∫ x in Omega, μ x * |weakPartialDeriv u i x| ^ q) +
        (1 - θ) * (∫ x in Omega, μ x * |weakPartialDeriv v i x| ^ q) := by
    dsimp only [Pi.add_apply]
    rw [integral_add (hint_u.const_mul θ) (hint_v.const_mul (1 - θ)),
      integral_const_mul, integral_const_mul]
  exact hint.trans_eq h_rhs

private lemma source_pairing_comb_eq {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (u v : TauCeti.W1p0 volume Omega (ENNReal.ofReal p))
    (hfu : Integrable
      (fun x ↦ f x * TauCeti.W1p.value (u : TauCeti.W1p volume Omega (ENNReal.ofReal p)) x)
      (volume.restrict Omega))
    (hfv : Integrable
      (fun x ↦ f x * TauCeti.W1p.value (v : TauCeti.W1p volume Omega (ENNReal.ofReal p)) x)
      (volume.restrict Omega))
    (θ : ℝ) :
    (∫ x in Omega, f x *
      TauCeti.W1p.value ((θ • u + (1 - θ) • v : TauCeti.W1p0 volume Omega (ENNReal.ofReal p)) :
        TauCeti.W1p volume Omega (ENNReal.ofReal p)) x) =
      θ * (∫ x in Omega, f x *
        TauCeti.W1p.value (u : TauCeti.W1p volume Omega (ENNReal.ofReal p)) x) +
      (1 - θ) * (∫ x in Omega, f x *
        TauCeti.W1p.value (v : TauCeti.W1p volume Omega (ENNReal.ofReal p)) x) := by
  have hval_comb : TauCeti.W1p.value
      (((θ • u + (1 - θ) • v : TauCeti.W1p0 volume Omega (ENNReal.ofReal p)) :
        TauCeti.W1p volume Omega (ENNReal.ofReal p))) =
      θ • TauCeti.W1p.value (u : TauCeti.W1p volume Omega (ENNReal.ofReal p)) +
        (1 - θ) • TauCeti.W1p.value (v : TauCeti.W1p volume Omega (ENNReal.ofReal p)) := by
    simp only [← TauCeti.W1p.valueL_apply, Submodule.coe_add, Submodule.coe_smul, map_add,
      map_smul]
  have hcoe_add := Lp.coeFn_add
    (θ • TauCeti.W1p.value (u : TauCeti.W1p volume Omega (ENNReal.ofReal p)))
    ((1 - θ) • TauCeti.W1p.value (v : TauCeti.W1p volume Omega (ENNReal.ofReal p)))
  have hcoe_s1 := Lp.coeFn_smul θ
    (TauCeti.W1p.value (u : TauCeti.W1p volume Omega (ENNReal.ofReal p)))
  have hcoe_s2 := Lp.coeFn_smul (1 - θ)
    (TauCeti.W1p.value (v : TauCeti.W1p volume Omega (ENNReal.ofReal p)))
  have hae : (fun x ↦ f x *
      TauCeti.W1p.value ((θ • u + (1 - θ) • v : TauCeti.W1p0 volume Omega (ENNReal.ofReal p)) :
        TauCeti.W1p volume Omega (ENNReal.ofReal p)) x) =ᵐ[volume.restrict Omega]
      fun x ↦ θ * (f x *
        TauCeti.W1p.value (u : TauCeti.W1p volume Omega (ENNReal.ofReal p)) x) +
        (1 - θ) * (f x *
          TauCeti.W1p.value (v : TauCeti.W1p volume Omega (ENNReal.ofReal p)) x) := by
    filter_upwards [hcoe_add, hcoe_s1, hcoe_s2] with x hx1 hx2 hx3
    rw [hval_comb, hx1]
    simp only [Pi.add_apply, hx2, hx3, Pi.smul_apply, smul_eq_mul]
    ring
  rw [integral_congr_ae hae, integral_add (hfu.const_mul θ) (hfv.const_mul (1 - θ)),
    integral_const_mul, integral_const_mul]

private lemma sum_coord_rpow_hyperconvex {p : ℝ} (hp2 : 2 ≤ p) [Fact (1 ≤ ENNReal.ofReal p)]
    (u v : TauCeti.W1p0 volume Omega (ENNReal.ofReal p)) {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) :
    (∑ i : Fin n, ∫ x in Omega, |weakPartialDeriv (θ • u + (1 - θ) • v) i x| ^ p) +
      (1 / 2 : ℝ) ^ (p - 1) * min θ (1 - θ) *
        (∑ i : Fin n, ∫ x in Omega, |weakPartialDeriv (u - v) i x| ^ p) ≤
      θ * (∑ i : Fin n, ∫ x in Omega, |weakPartialDeriv u i x| ^ p) +
        (1 - θ) * (∑ i : Fin n, ∫ x in Omega, |weakPartialDeriv v i x| ^ p) := by
  have h := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦
    coord_rpow_hyperconvex hp2 u v hθ i
  simpa only [Finset.sum_add_distrib, ← Finset.mul_sum] using h

private lemma sum_coord_weighted_rpow_hyperconvex
    (hOmega : IsBounded (Omega : Set (EuclideanSpace ℝ (Fin n))))
    {p q μ₁ : ℝ} (hq2 : 2 ≤ q) (hqp : q ≤ p) [Fact (1 ≤ ENNReal.ofReal p)]
    {μ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hμ_meas : AEStronglyMeasurable μ (volume.restrict Omega))
    (hμ : DoublePhaseWeightBound (Omega : Set (EuclideanSpace ℝ (Fin n))) μ μ₁)
    (u v : TauCeti.W1p0 volume Omega (ENNReal.ofReal p)) {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) :
    (∑ i : Fin n, ∫ x in Omega, μ x * |weakPartialDeriv (θ • u + (1 - θ) • v) i x| ^ q) +
      (1 / 2 : ℝ) ^ (q - 1) * min θ (1 - θ) *
        (∑ i : Fin n, ∫ x in Omega, μ x * |weakPartialDeriv (u - v) i x| ^ q) ≤
      θ * (∑ i : Fin n, ∫ x in Omega, μ x * |weakPartialDeriv u i x| ^ q) +
        (1 - θ) * (∑ i : Fin n, ∫ x in Omega, μ x * |weakPartialDeriv v i x| ^ q) := by
  have h := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦
    coord_weighted_rpow_hyperconvex hOmega hq2 hqp hμ_meas hμ u v hθ i
  simpa only [Finset.sum_add_distrib, ← Finset.mul_sum] using h

private lemma sum_coord_weighted_rpow_convex
    (hOmega : IsBounded (Omega : Set (EuclideanSpace ℝ (Fin n))))
    {p q μ₁ : ℝ} (hq1 : 1 ≤ q) (hqp : q ≤ p) [Fact (1 ≤ ENNReal.ofReal p)]
    {μ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hμ_meas : AEStronglyMeasurable μ (volume.restrict Omega))
    (hμ : DoublePhaseWeightBound (Omega : Set (EuclideanSpace ℝ (Fin n))) μ μ₁)
    (u v : TauCeti.W1p0 volume Omega (ENNReal.ofReal p)) {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) :
    (∑ i : Fin n, ∫ x in Omega, μ x * |weakPartialDeriv (θ • u + (1 - θ) • v) i x| ^ q) ≤
      θ * (∑ i : Fin n, ∫ x in Omega, μ x * |weakPartialDeriv u i x| ^ q) +
        (1 - θ) * (∑ i : Fin n, ∫ x in Omega, μ x * |weakPartialDeriv v i x| ^ q) := by
  have h := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦
    coord_weighted_rpow_convex hOmega hq1 hqp hμ_meas hμ u v hθ i
  simpa only [Finset.sum_add_distrib, ← Finset.mul_sum] using h

private lemma hyperconvex_combine_algebra
    (A_c A_d A_u A_v B_c B_d B_u B_v L_c L_u L_v p q θ : ℝ)
    (hA : A_c + (1 / 2) ^ (p - 1) * min θ (1 - θ) * A_d ≤ θ * A_u + (1 - θ) * A_v)
    (hB : B_c + (1 / 2) ^ (q - 1) * min θ (1 - θ) * B_d ≤ θ * B_u + (1 - θ) * B_v)
    (hL : L_c = θ * L_u + (1 - θ) * L_v)
    (hp : 0 ≤ 1 / p) (hq : 0 ≤ 1 / q) :
    ((1 / p) * A_c + (1 / q) * B_c - L_c) ≤
      θ * ((1 / p) * A_u + (1 / q) * B_u - L_u) +
        (1 - θ) * ((1 / p) * A_v + (1 / q) * B_v - L_v) -
        min θ (1 - θ) *
          (((1 / 2) ^ (p - 1) / p) * A_d + ((1 / 2) ^ (q - 1) / q) * B_d) := by
  have h1 := mul_le_mul_of_nonneg_left hA hp
  have h2 := mul_le_mul_of_nonneg_left hB hq
  ring_nf at h1 h2 ⊢
  linarith

private lemma hyperconvex_combine_convex_algebra
    (A_c A_d A_u A_v B_c B_u B_v L_c L_u L_v p q θ : ℝ)
    (hA : A_c + (1 / 2) ^ (p - 1) * min θ (1 - θ) * A_d ≤ θ * A_u + (1 - θ) * A_v)
    (hB : B_c ≤ θ * B_u + (1 - θ) * B_v)
    (hL : L_c = θ * L_u + (1 - θ) * L_v)
    (hp : 0 ≤ 1 / p) (hq : 0 ≤ 1 / q) :
    ((1 / p) * A_c + (1 / q) * B_c - L_c) +
      ((1 / 2) ^ (p - 1) / p) * min θ (1 - θ) * A_d ≤
      θ * ((1 / p) * A_u + (1 / q) * B_u - L_u) +
        (1 - θ) * ((1 / p) * A_v + (1 / q) * B_v - L_v) := by
  have h1 := mul_le_mul_of_nonneg_left hA hp
  have h2 := mul_le_mul_of_nonneg_left hB hq
  ring_nf at h1 h2 ⊢
  linarith

private lemma combine_two_exp_goal
    {Jc Ju Jv Np Nq rhs_c rhs_u rhs_v rhs_np θ a b : ℝ}
    (hJc : Jc = rhs_c) (hJu : Ju = rhs_u) (hJv : Jv = rhs_v) (hNp : Np = rhs_np)
    (hineq : rhs_c ≤ θ * rhs_u + (1 - θ) * rhs_v - min θ (1 - θ) * (a * rhs_np + b * Nq)) :
    Jc ≤ θ * Ju + (1 - θ) * Jv - min θ (1 - θ) * (a * Np + b * Nq) := by
  subst hJc hJu hJv hNp
  exact hineq

private lemma combine_one_exp_goal
    {Jc Ju Jv Np rhs_c rhs_u rhs_v rhs_np θ a : ℝ}
    (hJc : Jc = rhs_c) (hJu : Ju = rhs_u) (hJv : Jv = rhs_v) (hNp : Np = rhs_np)
    (hineq : rhs_c + a * min θ (1 - θ) * rhs_np ≤ θ * rhs_u + (1 - θ) * rhs_v) :
    Jc + a * min θ (1 - θ) * Np ≤ θ * Ju + (1 - θ) * Jv := by
  subst hJc hJu hJv hNp
  exact hineq

/-- Two-exponent hyperconvexity inequality for `\mathcal{J}` when `2 \le q \le p` (`main.tex`
lines 299--307): for `u, v \in \mathcal{W}_0^{1,p}(\Omega)` and `\theta \in [0, 1]`,
`\mathcal{J}(\theta u + (1 - \theta) v)` is bounded above by the convex combination of
`\mathcal{J}(u)` and `\mathcal{J}(v)` minus both the `p`-gradient modulus and the nonnegative
weighted `q`-gradient modulus. -/
theorem doublePhaseEnergy_two_exponent_hyperconvex_ineq
    (hOmega : IsBounded (Omega : Set (EuclideanSpace ℝ (Fin n))))
    {p q μ₁ : ℝ} (hq2 : 2 ≤ q) (hqp : q ≤ p) [Fact (1 ≤ ENNReal.ofReal p)]
    {μ f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hμ_meas : AEStronglyMeasurable μ (volume.restrict Omega))
    (hμ : DoublePhaseWeightBound (Omega : Set (EuclideanSpace ℝ (Fin n))) μ μ₁)
    (u v : TauCeti.W1p0 volume Omega (ENNReal.ofReal p))
    (hfu : Integrable
      (fun x ↦ f x * TauCeti.W1p.value (u : TauCeti.W1p volume Omega (ENNReal.ofReal p)) x)
      (volume.restrict Omega))
    (hfv : Integrable
      (fun x ↦ f x * TauCeti.W1p.value (v : TauCeti.W1p volume Omega (ENNReal.ofReal p)) x)
      (volume.restrict Omega))
    {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) :
    doublePhaseEnergy p q μ f (θ • u + (1 - θ) • v) ≤
      θ * doublePhaseEnergy p q μ f u + (1 - θ) * doublePhaseEnergy p q μ f v -
        min θ (1 - θ) *
          (((1 / 2 : ℝ) ^ (p - 1) / p) * sobolevW1p0GradNorm Omega p (u - v) ^ p +
            ((1 / 2 : ℝ) ^ (q - 1) / q) *
              ∑ i : Fin n, ∫ x in Omega, μ x * |weakPartialDeriv (u - v) i x| ^ q) := by
  have hp2 : 2 ≤ p := hq2.trans hqp
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := by linarith
  refine combine_two_exp_goal
    (@doublePhaseEnergy_def _ _ p q _ μ f (θ • u + (1 - θ) • v))
    (@doublePhaseEnergy_def _ _ p q _ μ f u)
    (@doublePhaseEnergy_def _ _ p q _ μ f v)
    (sobolevW1p0GradNorm_rpow hp0 (u - v)) ?_
  exact hyperconvex_combine_algebra
    (∑ i : Fin n, ∫ x in Omega, |weakPartialDeriv (θ • u + (1 - θ) • v) i x| ^ p)
    (∑ i : Fin n, ∫ x in Omega, |weakPartialDeriv (u - v) i x| ^ p)
    (∑ i : Fin n, ∫ x in Omega, |weakPartialDeriv u i x| ^ p)
    (∑ i : Fin n, ∫ x in Omega, |weakPartialDeriv v i x| ^ p)
    (∑ i : Fin n, ∫ x in Omega, μ x * |weakPartialDeriv (θ • u + (1 - θ) • v) i x| ^ q)
    (∑ i : Fin n, ∫ x in Omega, μ x * |weakPartialDeriv (u - v) i x| ^ q)
    (∑ i : Fin n, ∫ x in Omega, μ x * |weakPartialDeriv u i x| ^ q)
    (∑ i : Fin n, ∫ x in Omega, μ x * |weakPartialDeriv v i x| ^ q)
    (∫ x in Omega, f x * TauCeti.W1p.value
      ((θ • u + (1 - θ) • v : TauCeti.W1p0 volume Omega (ENNReal.ofReal p)) :
        TauCeti.W1p volume Omega (ENNReal.ofReal p)) x)
    (∫ x in Omega, f x * TauCeti.W1p.value (u : TauCeti.W1p volume Omega (ENNReal.ofReal p)) x)
    (∫ x in Omega, f x * TauCeti.W1p.value (v : TauCeti.W1p volume Omega (ENNReal.ofReal p)) x)
    p q θ
    (sum_coord_rpow_hyperconvex hp2 u v hθ)
    (sum_coord_weighted_rpow_hyperconvex hOmega hq2 hqp hμ_meas hμ u v hθ)
    (source_pairing_comb_eq u v hfu hfv θ) (by positivity) (by positivity)

/-- `p`-Hyperconvexity inequality for the double-phase energy functional `\mathcal{J}` in the
homogeneous `\mathcal{W}_0^{1,p}(\Omega)` gradient norm (`main.tex` lines 171--172, 299--317):
for `2 \le p`, `1 \le q \le p`, and `0 \le \mu(x) \le \mu_1` on bounded `\Omega`, the `p`-energy
is `p`-hyperconvex with modulus `(1 / 2) ^ (p - 1) / p > 0`, while the weighted `q`-energy and
linear source term are convex, so `\mathcal{J}` satisfies the `p`-hyperconvexity inequality with
modulus `(1 / 2) ^ (p - 1) / p > 0` (covering both `2 \le q \le p` via `[1, Lemma 5]` and
`1 \le q < 2`). -/
theorem doublePhaseEnergy_hyperconvex_ineq
    (hOmega : IsBounded (Omega : Set (EuclideanSpace ℝ (Fin n))))
    {p q μ₁ : ℝ} (hp2 : 2 ≤ p) (hq1 : 1 ≤ q) (hqp : q ≤ p) [Fact (1 ≤ ENNReal.ofReal p)]
    {μ f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hμ_meas : AEStronglyMeasurable μ (volume.restrict Omega))
    (hμ : DoublePhaseWeightBound (Omega : Set (EuclideanSpace ℝ (Fin n))) μ μ₁)
    (u v : TauCeti.W1p0 volume Omega (ENNReal.ofReal p))
    (hfu : Integrable
      (fun x ↦ f x * TauCeti.W1p.value (u : TauCeti.W1p volume Omega (ENNReal.ofReal p)) x)
      (volume.restrict Omega))
    (hfv : Integrable
      (fun x ↦ f x * TauCeti.W1p.value (v : TauCeti.W1p volume Omega (ENNReal.ofReal p)) x)
      (volume.restrict Omega))
    {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) :
    doublePhaseEnergy p q μ f (θ • u + (1 - θ) • v) +
      ((1 / 2 : ℝ) ^ (p - 1) / p) * min θ (1 - θ) * sobolevW1p0GradNorm Omega p (u - v) ^ p ≤
      θ * doublePhaseEnergy p q μ f u + (1 - θ) * doublePhaseEnergy p q μ f v := by
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := by linarith
  refine combine_one_exp_goal
    (@doublePhaseEnergy_def _ _ p q _ μ f (θ • u + (1 - θ) • v))
    (@doublePhaseEnergy_def _ _ p q _ μ f u)
    (@doublePhaseEnergy_def _ _ p q _ μ f v)
    (sobolevW1p0GradNorm_rpow hp0 (u - v)) ?_
  exact hyperconvex_combine_convex_algebra
    (∑ i : Fin n, ∫ x in Omega, |weakPartialDeriv (θ • u + (1 - θ) • v) i x| ^ p)
    (∑ i : Fin n, ∫ x in Omega, |weakPartialDeriv (u - v) i x| ^ p)
    (∑ i : Fin n, ∫ x in Omega, |weakPartialDeriv u i x| ^ p)
    (∑ i : Fin n, ∫ x in Omega, |weakPartialDeriv v i x| ^ p)
    (∑ i : Fin n, ∫ x in Omega, μ x * |weakPartialDeriv (θ • u + (1 - θ) • v) i x| ^ q)
    (∑ i : Fin n, ∫ x in Omega, μ x * |weakPartialDeriv u i x| ^ q)
    (∑ i : Fin n, ∫ x in Omega, μ x * |weakPartialDeriv v i x| ^ q)
    (∫ x in Omega, f x * TauCeti.W1p.value
      ((θ • u + (1 - θ) • v : TauCeti.W1p0 volume Omega (ENNReal.ofReal p)) :
        TauCeti.W1p volume Omega (ENNReal.ofReal p)) x)
    (∫ x in Omega, f x * TauCeti.W1p.value (u : TauCeti.W1p volume Omega (ENNReal.ofReal p)) x)
    (∫ x in Omega, f x * TauCeti.W1p.value (v : TauCeti.W1p volume Omega (ENNReal.ofReal p)) x)
    p q θ
    (sum_coord_rpow_hyperconvex hp2 u v hθ)
    (sum_coord_weighted_rpow_convex hOmega hq1 hqp hμ_meas hμ u v hθ)
    (source_pairing_comb_eq u v hfu hfv θ) (by positivity) (by positivity)

end EnergyHyperconvexity

end Papers.arxiv_2312_09142
