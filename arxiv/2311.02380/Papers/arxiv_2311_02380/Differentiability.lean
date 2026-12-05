module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Herbert Egger and Michael Mandlmayr,
"On implicit interpolation models for nonlinear anisotropic magnetic material behavior",
arXiv:2311.02380 (v1), https://arxiv.org/abs/2311.02380v1.
Original paper copyright (c) 2023 Herbert Egger and Michael Mandlmayr, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See Papers/arxiv_2311_02380/README.md.
-/

public import Papers.arxiv_2311_02380.WellPosedness

import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Calculus.Gradient

/-!
# Implicit Coenergy Differentiability, Explicit Material Tensors, and Singularity Analysis

Formalization of the regularity theory, derivative-free material evaluation laws, principal-axis
collinearity reproduction, boundary-exponent counterexamples, and axis second-derivative blow-up
for the implicit anisotropic magnetic coenergy model in Egger and Mandlmayr
(`arXiv:2311.02380v1`).

## Main declarations

* **Implicit differentiation discriminant and first-derivative profile**:
  * `MagneticAnisotropy.coenergyDiscriminant`,
    `MagneticAnisotropy.coenergyDiscriminant_eq_inv_apply`,
    `MagneticAnisotropy.coenergyDiscriminant_pos`.
  * `MagneticAnisotropy.coenergyPartialRHS`,
    `MagneticAnisotropy.coenergyPartialRHS_eq_sq_rpow`.
* **$C^1$ regularity, explicit constitutive flux law, and $n = 1$ counterexample**:
  * `MagneticAnisotropy.hasGradientAt_implicitCoenergy_zero`,
    `MagneticAnisotropy.fluxFromCoenergy_implicitCoenergy_zero`,
    `MagneticAnisotropy.hasGradientAt_implicitCoenergy_of_ne_zero`,
    `MagneticAnisotropy.fluxFromCoenergy_implicitCoenergy_of_ne_zero`,
    `MagneticAnisotropy.coenergyDiscriminant_mul_fluxFromCoenergy_zero`,
    `MagneticAnisotropy.coenergyDiscriminant_mul_fluxFromCoenergy_one`,
    `MagneticAnisotropy.contDiff_one_implicitCoenergy`,
    `MagneticAnisotropy.isAxisCollinear_fluxFromCoenergy_implicitCoenergy`.
  * `MagneticAnisotropy.not_differentiableAt_implicitCoenergy_one`,
    `MagneticAnisotropy.not_contDiff_one_implicitCoenergy_one`,
    `MagneticAnisotropy.not_contDiff_one_implicitCoenergy_linearBHCurve_one`.
* **$C^2$ / quadrant regularity, explicit permeability tensor, and $1 < n < 2$ axis blow-up**:
  * `MagneticAnisotropy.contDiffAt_two_implicitCoenergy`,
    `MagneticAnisotropy.contDiffOn_two_implicitCoenergy`,
    `MagneticAnisotropy.contDiffAt_top_implicitCoenergy_of_axes_ne_zero`.
  * `MagneticAnisotropy.coenergyDiscriminantDerivW`,
    `MagneticAnisotropy.hasDerivAt_coenergyDiscriminant_right`,
    `MagneticAnisotropy.explicitPermeabilityEntry`,
    `MagneticAnisotropy.explicitPermeabilityEntry_symm`,
    `MagneticAnisotropy.permeabilityMatrix_implicitCoenergy_apply`,
    `MagneticAnisotropy.permeabilityMatrix_implicitCoenergy_apply_of_axes_ne_zero`.
  * `MagneticAnisotropy.tendsto_permeabilityMatrix_one_one_nhdsNE_axis`,
    `MagneticAnisotropy.tendsto_permeabilityMatrix_zero_zero_nhdsNE_axis`.

## Source correspondence

* Section 1 & Section 4 (`\label{eq:1}`, `\label{eq:2}`, `\label{eq:3}`, `\label{ass:1}`,
  `anisotropic.tex:44–52, 62–68, 94–106, 288–301`): constitutive gradient/Hessian material laws
  and exact reproduction of principal-axis B--H curves.
* Section 2.4 (`\label{lem:3}`, `anisotropic.tex:131–160`): implicit differentiation discriminant,
  first- and second-derivative evaluation formulas avoiding numerical differentiation, global $C^1$
  regularity for $n > 1$, $C^2$ regularity away from the origin for $n \ge 2$, smoothness off the
  principal axes for $0 < n < 2$, and second-derivative blow-up approaching the principal axes for
  $1 < n < 2$ (see also Section 2.6, `anisotropic.tex:207–211`).

## Formalization notes

* Section 2.4 (`\label{lem:3}`, `anisotropic.tex:136–137`, `arXiv:2311.02380v1`) states that for
  constant exponent $n \ge 1$, the implicit coenergy $w_*(h_1, h_2)$ defined by `\label{eq:3}` is
  continuously differentiable on $\mathbb{R}^2$. At the boundary value $n = 1$, $|h_2|$ has a
  derivative jump across $h_2 = 0$, so `implicitCoenergy b₁ b₂ 1` fails to be differentiable at
  `(1, 0)` (hence fails to be $C^1$ on $\mathbb{R}^2$) for every pair of principal B--H curves
  (`not_differentiableAt_implicitCoenergy_one`, `not_contDiff_one_implicitCoenergy_one`, and linear
  witness `not_contDiff_one_implicitCoenergy_linearBHCurve_one`). Global $C^1$ regularity holds for
  all $n > 1$ (`contDiff_one_implicitCoenergy`), while differentiability at the origin holds for
  all $n > 0$ (`hasGradientAt_implicitCoenergy_zero`).
-/

@[expose] public section

open Filter Set TopologicalSpace
open scoped ContDiff Gradient InnerProductSpace RealInnerProductSpace Topology

namespace Papers.arxiv_2311_02380

namespace MagneticAnisotropy

/-! ### 1. Implicit Differentiation Discriminant and First-Derivative Profile -/

section DiscriminantAndRHS

private lemma abs_mul_sign_self (t : ℝ) : |t| * Real.sign t = t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · rw [abs_of_neg ht, Real.sign_of_neg ht]; ring
  · simp
  · rw [abs_of_pos ht, Real.sign_of_pos ht, mul_one]

private lemma rpow_neg_sub_one {x : ℝ} (n : ℝ) (hx : 0 < x) :
    x ^ (-n - 1) = (x ^ n)⁻¹ * x⁻¹ := by
  rw [sub_eq_add_neg, Real.rpow_add hx, Real.rpow_neg hx.le, Real.rpow_neg_one]

private lemma fin2_ne_zero_iff' {h : EuclideanSpace ℝ (Fin 2)} :
    h ≠ 0 ↔ h 0 ≠ 0 ∨ h 1 ≠ 0 := by
  conv_lhs => rw [← planarVec_eta h]
  exact planarVec_ne_zero_iff

/-- Implicit differentiation discriminant
`D(h₁, h₂, w_*) = 2 ∑ᵢ (|hᵢ| / ĥᵢ(w_*))^n (ĥᵢ'(w_*) / ĥᵢ(w_*))` associated with the
constant-exponent coenergy contour equation. -/
noncomputable def coenergyDiscriminant (b₁ b₂ : ℝ → ℝ) (n : ℝ)
    (h : EuclideanSpace ℝ (Fin 2)) (w : ℝ) : ℝ :=
  2 * ((|h 0| / invAxisCoenergy b₁ w) ^ n *
      (deriv (invAxisCoenergy b₁) w / invAxisCoenergy b₁ w) +
    (|h 1| / invAxisCoenergy b₂ w) ^ n *
      (deriv (invAxisCoenergy b₂) w / invAxisCoenergy b₂ w))

theorem coenergyDiscriminant_def (b₁ b₂ : ℝ → ℝ) (n : ℝ)
    (h : EuclideanSpace ℝ (Fin 2)) (w : ℝ) :
    coenergyDiscriminant b₁ b₂ n h w =
      2 * ((|h 0| / invAxisCoenergy b₁ w) ^ n *
          (deriv (invAxisCoenergy b₁) w / invAxisCoenergy b₁ w) +
        (|h 1| / invAxisCoenergy b₂ w) ^ n *
          (deriv (invAxisCoenergy b₂) w / invAxisCoenergy b₂ w)) := rfl

@[simp, grind =]
theorem coenergyDiscriminant_apply (b₁ b₂ : ℝ → ℝ) (n : ℝ)
    (h : EuclideanSpace ℝ (Fin 2)) (w : ℝ) :
    coenergyDiscriminant b₁ b₂ n h w =
      2 * ((|h 0| / invAxisCoenergy b₁ w) ^ n *
          (deriv (invAxisCoenergy b₁) w / invAxisCoenergy b₁ w) +
        (|h 1| / invAxisCoenergy b₂ w) ^ n *
          (deriv (invAxisCoenergy b₂) w / invAxisCoenergy b₂ w)) := rfl

/-- Derivative-free algebraic representation of `coenergyDiscriminant` at `w > 0` in terms of
`invAxisCoenergy` and the principal B--H curves `b₁, b₂`. -/
theorem coenergyDiscriminant_eq_inv_apply {b₁ b₂ : ℝ → ℝ}
    (hb₁ : IsPrincipalBHCurve b₁) (hb₂ : IsPrincipalBHCurve b₂) (n : ℝ)
    (h : EuclideanSpace ℝ (Fin 2)) {w : ℝ} (hw : 0 < w) :
    coenergyDiscriminant b₁ b₂ n h w =
      2 * ((|h 0| / invAxisCoenergy b₁ w) ^ n /
          (invAxisCoenergy b₁ w * b₁ (invAxisCoenergy b₁ w)) +
        (|h 1| / invAxisCoenergy b₂ w) ^ n /
          (invAxisCoenergy b₂ w * b₂ (invAxisCoenergy b₂ w))) := by
  rw [coenergyDiscriminant_apply, deriv_invAxisCoenergy hb₁ hw, deriv_invAxisCoenergy hb₂ hw]
  ring

/-- For principal B--H curves, any real exponent `n`, nonzero field `h ≠ 0`, and `w > 0`, the
implicit differentiation discriminant `coenergyDiscriminant b₁ b₂ n h w` is strictly positive. -/
theorem coenergyDiscriminant_pos {b₁ b₂ : ℝ → ℝ}
    (hb₁ : IsPrincipalBHCurve b₁) (hb₂ : IsPrincipalBHCurve b₂) (n : ℝ)
    {h : EuclideanSpace ℝ (Fin 2)} (hh : h ≠ 0) {w : ℝ} (hw : 0 < w) :
    0 < coenergyDiscriminant b₁ b₂ n h w := by
  rw [coenergyDiscriminant_eq_inv_apply hb₁ hb₂ n h hw]
  have hu₁ : 0 < invAxisCoenergy b₁ w := (invAxisCoenergy_pos_iff hb₁).2 hw
  have hu₂ : 0 < invAxisCoenergy b₂ w := (invAxisCoenergy_pos_iff hb₂).2 hw
  have hd₁ : 0 < invAxisCoenergy b₁ w * b₁ (invAxisCoenergy b₁ w) :=
    mul_pos hu₁ (hb₁.apply_pos_iff.2 hu₁)
  have hd₂ : 0 < invAxisCoenergy b₂ w * b₂ (invAxisCoenergy b₂ w) :=
    mul_pos hu₂ (hb₂.apply_pos_iff.2 hu₂)
  have hnn₁ : 0 ≤ (|h 0| / invAxisCoenergy b₁ w) ^ n /
      (invAxisCoenergy b₁ w * b₁ (invAxisCoenergy b₁ w)) :=
    div_nonneg (Real.rpow_nonneg (div_nonneg (abs_nonneg _) hu₁.le) n) hd₁.le
  have hnn₂ : 0 ≤ (|h 1| / invAxisCoenergy b₂ w) ^ n /
      (invAxisCoenergy b₂ w * b₂ (invAxisCoenergy b₂ w)) :=
    div_nonneg (Real.rpow_nonneg (div_nonneg (abs_nonneg _) hu₂.le) n) hd₂.le
  rcases fin2_ne_zero_iff'.1 hh with h0 | h1
  · have hp₁ : 0 < (|h 0| / invAxisCoenergy b₁ w) ^ n /
        (invAxisCoenergy b₁ w * b₁ (invAxisCoenergy b₁ w)) :=
      div_pos (Real.rpow_pos_of_pos (div_pos (abs_pos.2 h0) hu₁) n) hd₁
    exact mul_pos zero_lt_two (add_pos_of_pos_of_nonneg hp₁ hnn₂)
  · have hp₂ : 0 < (|h 1| / invAxisCoenergy b₂ w) ^ n /
        (invAxisCoenergy b₂ w * b₂ (invAxisCoenergy b₂ w)) :=
      div_pos (Real.rpow_pos_of_pos (div_pos (abs_pos.2 h1) hu₂) n) hd₂
    exact mul_pos zero_lt_two (add_pos_of_nonneg_of_pos hnn₁ hp₂)

/-- Coordinate right-hand side `2 |hᵢ|^(n - 1) sign(hᵢ) / ĥᵢ(w_*)^n` appearing in the implicit
first-derivative identity `D(h₁, h₂, w_*) ∂ᵢ w_* = coenergyPartialRHS bᵢ n hᵢ w_*`. -/
noncomputable def coenergyPartialRHS (b : ℝ → ℝ) (n h_i w : ℝ) : ℝ :=
  2 * |h_i| ^ (n - 1) * Real.sign h_i / (invAxisCoenergy b w) ^ n

theorem coenergyPartialRHS_def (b : ℝ → ℝ) (n h_i w : ℝ) :
    coenergyPartialRHS b n h_i w =
      2 * |h_i| ^ (n - 1) * Real.sign h_i / (invAxisCoenergy b w) ^ n := rfl

@[simp, grind =]
theorem coenergyPartialRHS_apply (b : ℝ → ℝ) (n h_i w : ℝ) :
    coenergyPartialRHS b n h_i w =
      2 * |h_i| ^ (n - 1) * Real.sign h_i / (invAxisCoenergy b w) ^ n := rfl

private lemma coenergyPartialRHS_eq_sq_rpow_of_ne_zero {b : ℝ → ℝ} (hb : IsPrincipalBHCurve b)
    {n h_i w : ℝ} (hw : 0 < w) (hne : h_i ≠ 0) :
    coenergyPartialRHS b n h_i w =
      (h_i ^ 2 / (invAxisCoenergy b w) ^ 2) ^ (n / 2 - 1) *
        (2 * h_i / (invAxisCoenergy b w) ^ 2) := by
  set u := invAxisCoenergy b w
  have hu : 0 < u := (invAxisCoenergy_pos_iff hb).2 hw
  have ha : 0 < |h_i| := abs_pos.2 hne
  have hsq : h_i ^ 2 / u ^ 2 = (|h_i| / u) ^ (2 : ℝ) := by
    rw [← sq_abs h_i, ← div_pow, Real.rpow_two]
  have hrpow : (h_i ^ 2 / u ^ 2) ^ (n / 2 - 1) = |h_i| ^ (n - 2) / u ^ (n - 2) := by
    rw [hsq, ← Real.rpow_mul (div_nonneg ha.le hu.le),
      show (2 : ℝ) * (n / 2 - 1) = n - 2 by ring, Real.div_rpow ha.le hu.le]
  have hnum : |h_i| ^ (n - 1) * Real.sign h_i = |h_i| ^ (n - 2) * h_i := by
    conv_lhs => rw [show n - 1 = (n - 2) + 1 by ring]
    rw [Real.rpow_add ha, Real.rpow_one, mul_assoc, abs_mul_sign_self]
  have hden : u ^ n = u ^ (n - 2) * u ^ 2 := by
    conv_lhs => rw [show n = (n - 2) + 2 by ring]
    rw [Real.rpow_add hu, Real.rpow_two]
  rw [coenergyPartialRHS_apply, hrpow, mul_assoc 2, hnum, hden]
  ring

/-- Equivalence between `coenergyPartialRHS` and the squared-quotient form
`(hᵢ² / ĥᵢ(w_*)²)^(n / 2 - 1) * (2 hᵢ / ĥᵢ(w_*)²)` whenever `w > 0` and either `hᵢ ≠ 0` or
`2 ≤ n`. -/
theorem coenergyPartialRHS_eq_sq_rpow {b : ℝ → ℝ} (hb : IsPrincipalBHCurve b)
    {n h_i w : ℝ} (hw : 0 < w) (h_or : h_i ≠ 0 ∨ 2 ≤ n) :
    coenergyPartialRHS b n h_i w =
      (h_i ^ 2 / (invAxisCoenergy b w) ^ 2) ^ (n / 2 - 1) *
        (2 * h_i / (invAxisCoenergy b w) ^ 2) := by
  rcases h_or with hne | hn2
  · exact coenergyPartialRHS_eq_sq_rpow_of_ne_zero hb hw hne
  · rcases ne_or_eq h_i 0 with hne | rfl
    · exact coenergyPartialRHS_eq_sq_rpow_of_ne_zero hb hw hne
    · have hn1 : (n - 1) ≠ 0 := by linarith
      simp [coenergyPartialRHS_apply, Real.zero_rpow hn1]

end DiscriminantAndRHS

/-! ### 2. $C^1$ Regularity, Explicit Gradient Law, Collinearity, and $n = 1$ Counterexample -/

section FirstOrderRegularity

private noncomputable def planarCoordCLM (i : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 2) (φ := fun _ ↦ ℝ) i).comp
    (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).toContinuousLinearEquiv.toContinuousLinearMap

private lemma planarCoordCLM_apply (i : Fin 2) (v : EuclideanSpace ℝ (Fin 2)) :
    planarCoordCLM i v = v i := rfl

private lemma hasDerivAt_absPow_of_ne_zero (n : ℝ) {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt (absPow n) (absPowDeriv n t) t := by
  rcases ht.lt_or_gt with ht_neg | ht_pos
  · have hev : absPow n =ᶠ[nhds t] fun x ↦ (-x) ^ n :=
      eventually_of_mem (Iio_mem_nhds ht_neg) fun x hx ↦ by simp [abs_of_neg hx]
    have hcomp : HasDerivAt (fun x ↦ (-x) ^ n) (n * (-t) ^ (n - 1) * (-1)) t :=
      (Real.hasDerivAt_rpow_const (Or.inl (neg_pos.2 ht_neg).ne')).comp t (hasDerivAt_neg t)
    refine (hcomp.congr_of_eventuallyEq hev).congr_deriv ?_
    simp [abs_of_neg ht_neg, Real.sign_of_neg ht_neg]
  · have hev : absPow n =ᶠ[nhds t] fun x ↦ x ^ n :=
      eventually_of_mem (Ioi_mem_nhds ht_pos) fun x hx ↦ by simp [abs_of_pos hx]
    have hid : HasDerivAt (fun x ↦ x ^ n) (n * t ^ (n - 1)) t :=
      Real.hasDerivAt_rpow_const (Or.inl ht_pos.ne')
    refine (hid.congr_of_eventuallyEq hev).congr_deriv ?_
    simp [abs_of_pos ht_pos, Real.sign_of_pos ht_pos]

private noncomputable def contourResidual (b₁ b₂ : ℝ → ℝ) (n : ℝ)
    (p : EuclideanSpace ℝ (Fin 2) × ℝ) : ℝ :=
  absPow n (p.1 0) * (invAxisCoenergy b₁ p.2) ^ (-n) +
    absPow n (p.1 1) * (invAxisCoenergy b₂ p.2) ^ (-n) - 1

private lemma contourResidual_eq_coenergyContourLHS_sub_one {b₁ b₂ : ℝ → ℝ}
    (hb₁ : IsPrincipalBHCurve b₁) (hb₂ : IsPrincipalBHCurve b₂) (n : ℝ)
    {p : EuclideanSpace ℝ (Fin 2) × ℝ} (hp : 0 < p.2) :
    contourResidual b₁ b₂ n p = coenergyContourLHS b₁ b₂ n p.1 p.2 - 1 := by
  have hu₁ : 0 < invAxisCoenergy b₁ p.2 := (invAxisCoenergy_pos_iff hb₁).2 hp
  have hu₂ : 0 < invAxisCoenergy b₂ p.2 := (invAxisCoenergy_pos_iff hb₂).2 hp
  simp only [contourResidual, coenergyContourLHS_apply, absPow_apply]
  rw [Real.div_rpow (abs_nonneg _) hu₁.le, Real.div_rpow (abs_nonneg _) hu₂.le,
    Real.rpow_neg hu₁.le, Real.rpow_neg hu₂.le, div_eq_mul_inv, div_eq_mul_inv]

private lemma contDiffAt_invAxisCoenergy_rpow_neg {b : ℝ → ℝ} (hb : IsPrincipalBHCurve b)
    (n : ℝ) {w : ℝ} (hw : 0 < w) :
    ContDiffAt ℝ ∞ (fun s ↦ (invAxisCoenergy b s) ^ (-n)) w :=
  (Real.contDiffAt_rpow_const_of_ne ((invAxisCoenergy_pos_iff hb).2 hw).ne').comp w
    (contDiffAt_invAxisCoenergy hb hw)

private lemma contDiffAt_contourResidual {b₁ b₂ : ℝ → ℝ}
    (hb₁ : IsPrincipalBHCurve b₁) (hb₂ : IsPrincipalBHCurve b₂) {n : ℝ} {m : ℕ∞ω}
    (hm_le : m ≤ ∞) {p : EuclideanSpace ℝ (Fin 2) × ℝ} (hp : 0 < p.2)
    (hc0 : ContDiffAt ℝ m (absPow n) (p.1 0))
    (hc1 : ContDiffAt ℝ m (absPow n) (p.1 1)) :
    ContDiffAt ℝ m (contourResidual b₁ b₂ n) p := by
  have hp0 : ContDiffAt ℝ m (fun q : EuclideanSpace ℝ (Fin 2) × ℝ ↦ absPow n (q.1 0)) p :=
    hc0.comp p (((planarCoordCLM 0).contDiff.of_le le_top).contDiffAt.comp p contDiffAt_fst)
  have hp1 : ContDiffAt ℝ m (fun q : EuclideanSpace ℝ (Fin 2) × ℝ ↦ absPow n (q.1 1)) p :=
    hc1.comp p (((planarCoordCLM 1).contDiff.of_le le_top).contDiffAt.comp p contDiffAt_fst)
  have hw1 : ContDiffAt ℝ m
      (fun q : EuclideanSpace ℝ (Fin 2) × ℝ ↦ (invAxisCoenergy b₁ q.2) ^ (-n)) p :=
    ((contDiffAt_invAxisCoenergy_rpow_neg hb₁ n hp).of_le hm_le).comp p contDiffAt_snd
  have hw2 : ContDiffAt ℝ m
      (fun q : EuclideanSpace ℝ (Fin 2) × ℝ ↦ (invAxisCoenergy b₂ q.2) ^ (-n)) p :=
    ((contDiffAt_invAxisCoenergy_rpow_neg hb₂ n hp).of_le hm_le).comp p contDiffAt_snd
  exact ((hp0.mul hw1).add (hp1.mul hw2)).sub contDiffAt_const

private noncomputable def contourResidualDerivCLM (b₁ b₂ : ℝ → ℝ) (n : ℝ)
    (h₀ : EuclideanSpace ℝ (Fin 2)) (w₀ : ℝ) :
    EuclideanSpace ℝ (Fin 2) × ℝ →L[ℝ] ℝ :=
  let g₀ := planarVec (coenergyPartialRHS b₁ n (h₀ 0) w₀) (coenergyPartialRHS b₂ n (h₀ 1) w₀)
  let D₀ := coenergyDiscriminant b₁ b₂ n h₀ w₀
  ((n / 2) • InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) g₀).comp
    (.fst ℝ (EuclideanSpace ℝ (Fin 2)) ℝ) -
    ((n / 2 * D₀) • ContinuousLinearMap.id ℝ ℝ).comp (.snd ℝ (EuclideanSpace ℝ (Fin 2)) ℝ)

private lemma hasFDerivAt_contourResidual {b₁ b₂ : ℝ → ℝ}
    (hb₁ : IsPrincipalBHCurve b₁) (hb₂ : IsPrincipalBHCurve b₂) {n : ℝ}
    {h₀ : EuclideanSpace ℝ (Fin 2)} {w₀ : ℝ} (hw₀ : 0 < w₀)
    (hd0 : HasDerivAt (absPow n) (absPowDeriv n (h₀ 0)) (h₀ 0))
    (hd1 : HasDerivAt (absPow n) (absPowDeriv n (h₀ 1)) (h₀ 1)) :
    HasFDerivAt (contourResidual b₁ b₂ n)
      (contourResidualDerivCLM b₁ b₂ n h₀ w₀) (h₀, w₀) := by
  have hu₁ : 0 < invAxisCoenergy b₁ w₀ := (invAxisCoenergy_pos_iff hb₁).2 hw₀
  have hu₂ : 0 < invAxisCoenergy b₂ w₀ := (invAxisCoenergy_pos_iff hb₂).2 hw₀
  have hfst0 : HasFDerivAt ((absPow n) ∘ (planarCoordCLM 0) ∘ Prod.fst)
      (absPowDeriv n (h₀ 0) • ((planarCoordCLM 0).comp (.fst ℝ _ _))) (h₀, w₀) :=
    HasDerivAt.comp_hasFDerivAt (h₀, w₀) hd0
      ((planarCoordCLM 0).hasFDerivAt.comp (h₀, w₀) hasFDerivAt_fst)
  have hfst1 : HasFDerivAt ((absPow n) ∘ (planarCoordCLM 1) ∘ Prod.fst)
      (absPowDeriv n (h₀ 1) • ((planarCoordCLM 1).comp (.fst ℝ _ _))) (h₀, w₀) :=
    HasDerivAt.comp_hasFDerivAt (h₀, w₀) hd1
      ((planarCoordCLM 1).hasFDerivAt.comp (h₀, w₀) hasFDerivAt_fst)
  have hinv1 : HasDerivAt (fun w ↦ (invAxisCoenergy b₁ w) ^ (-n))
      ((-n) * (invAxisCoenergy b₁ w₀) ^ (-n - 1) * deriv (invAxisCoenergy b₁) w₀) w₀ :=
    HasDerivAt.comp w₀ (Real.hasDerivAt_rpow_const (p := -n) (Or.inl hu₁.ne'))
      (hasDerivAt_invAxisCoenergy hb₁ hw₀).differentiableAt.hasDerivAt
  have hinv2 : HasDerivAt (fun w ↦ (invAxisCoenergy b₂ w) ^ (-n))
      ((-n) * (invAxisCoenergy b₂ w₀) ^ (-n - 1) * deriv (invAxisCoenergy b₂) w₀) w₀ :=
    HasDerivAt.comp w₀ (Real.hasDerivAt_rpow_const (p := -n) (Or.inl hu₂.ne'))
      (hasDerivAt_invAxisCoenergy hb₂ hw₀).differentiableAt.hasDerivAt
  have hsnd1 := HasDerivAt.comp_hasFDerivAt (h₀, w₀) hinv1
    (hasFDerivAt_snd (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin 2)) (F := ℝ))
  have hsnd2 := HasDerivAt.comp_hasFDerivAt (h₀, w₀) hinv2
    (hasFDerivAt_snd (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin 2)) (F := ℝ))
  refine (((hfst0.mul hsnd1).add (hfst1.mul hsnd2)).sub_const 1).congr_fderiv
    (ContinuousLinearMap.ext fun ⟨v, τ⟩ ↦ ?_)
  have hr1 : (invAxisCoenergy b₁ w₀) ^ (-n - 1) =
      ((invAxisCoenergy b₁ w₀) ^ n)⁻¹ * (invAxisCoenergy b₁ w₀)⁻¹ := rpow_neg_sub_one n hu₁
  have hr2 : (invAxisCoenergy b₂ w₀) ^ (-n - 1) =
      ((invAxisCoenergy b₂ w₀) ^ n)⁻¹ * (invAxisCoenergy b₂ w₀)⁻¹ := rpow_neg_sub_one n hu₂
  conv_rhs => rw [← planarVec_eta v]
  simp only [contourResidualDerivCLM, add_apply, sub_apply, smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    ContinuousLinearMap.id_apply, Function.comp_apply,
    InnerProductSpace.toDual_apply_apply, planarCoordCLM_apply, smul_eq_mul, inner_planarVec,
    coenergyDiscriminant_apply, coenergyPartialRHS_apply, absPow_apply, absPowDeriv_apply,
    hr1, hr2, Real.rpow_neg hu₁.le, Real.rpow_neg hu₂.le,
    Real.div_rpow (abs_nonneg _) hu₁.le, Real.div_rpow (abs_nonneg _) hu₂.le]
  ring

private lemma contDiffAt_and_hasGradientAt_implicitCoenergy_aux {b₁ b₂ : ℝ → ℝ}
    (hb₁ : IsPrincipalBHCurve b₁) (hb₂ : IsPrincipalBHCurve b₂) {n : ℝ} (hn : 0 < n)
    {m : ℕ∞ω} (hm : m ≠ 0) (hm_le : m ≤ ∞) {h₀ : EuclideanSpace ℝ (Fin 2)} (hh₀ : h₀ ≠ 0)
    (hc0 : ContDiffAt ℝ m (absPow n) (h₀ 0))
    (hc1 : ContDiffAt ℝ m (absPow n) (h₀ 1))
    (hd0 : HasDerivAt (absPow n) (absPowDeriv n (h₀ 0)) (h₀ 0))
    (hd1 : HasDerivAt (absPow n) (absPowDeriv n (h₀ 1)) (h₀ 1)) :
    ContDiffAt ℝ m (implicitCoenergy b₁ b₂ n) h₀ ∧
      HasGradientAt (implicitCoenergy b₁ b₂ n)
        (planarVec
          (coenergyPartialRHS b₁ n (h₀ 0) (implicitCoenergy b₁ b₂ n h₀) /
            coenergyDiscriminant b₁ b₂ n h₀ (implicitCoenergy b₁ b₂ n h₀))
          (coenergyPartialRHS b₂ n (h₀ 1) (implicitCoenergy b₁ b₂ n h₀) /
            coenergyDiscriminant b₁ b₂ n h₀ (implicitCoenergy b₁ b₂ n h₀))) h₀ := by
  set wStar := implicitCoenergy b₁ b₂ n
  set w₀ := wStar h₀
  have hw₀ : 0 < w₀ := implicitCoenergy_pos hb₁ hb₂ hn hh₀
  have hD₀ : 0 < coenergyDiscriminant b₁ b₂ n h₀ w₀ :=
    coenergyDiscriminant_pos hb₁ hb₂ n hh₀ hw₀
  have hcdf : ContDiffAt ℝ m (contourResidual b₁ b₂ n) (h₀, w₀) :=
    contDiffAt_contourResidual hb₁ hb₂ hm_le hw₀ hc0 hc1
  have hfderiv : HasFDerivAt (contourResidual b₁ b₂ n)
      (contourResidualDerivCLM b₁ b₂ n h₀ w₀) (h₀, w₀) :=
    hasFDerivAt_contourResidual hb₁ hb₂ hw₀ hd0 hd1
  have hc_ne : -(n / 2 * coenergyDiscriminant b₁ b₂ n h₀ w₀) ≠ 0 :=
    neg_ne_zero.2 (mul_pos (div_pos hn zero_lt_two) hD₀).ne'
  have hinv : (fderiv ℝ (contourResidual b₁ b₂ n) (h₀, w₀) ∘L
      ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin 2)) ℝ).IsInvertible := by
    rw [hfderiv.fderiv]
    exact ⟨ContinuousLinearEquiv.unitsEquivAut ℝ (.mk0 _ hc_ne),
      ContinuousLinearMap.ext fun τ ↦ by simp [contourResidualDerivCLM]; ring⟩
  set ψ := hcdf.implicitFunction hm hinv
  have hψ_smooth : ContDiffAt ℝ m ψ h₀ := hcdf.contDiffAt_implicitFunction hm hinv
  have hG₀ : contourResidual b₁ b₂ n (h₀, w₀) = 0 := by
    rw [contourResidual_eq_coenergyContourLHS_sub_one hb₁ hb₂ n hw₀,
      coenergyContourLHS_implicitCoenergy hb₁ hb₂ hn hh₀, sub_self]
  have hgraph_cont : ContinuousAt (fun h ↦ (h, wStar h)) h₀ :=
    continuousAt_id.prodMk (continuous_implicitCoenergy hb₁ hb₂ hn).continuousAt
  have hev_eq : wStar =ᶠ[nhds h₀] ψ := by
    have hiff := hgraph_cont.eventually (hcdf.eventually_apply_eq_iff_implicitFunction hm hinv)
    filter_upwards [hiff, isOpen_compl_singleton.mem_nhds hh₀] with h hh_iff hh_ne
    have hGh : contourResidual b₁ b₂ n (h, wStar h) = 0 := by
      rw [contourResidual_eq_coenergyContourLHS_sub_one hb₁ hb₂ n
        (implicitCoenergy_pos hb₁ hb₂ hn hh_ne),
        coenergyContourLHS_implicitCoenergy hb₁ hb₂ hn hh_ne, sub_self]
    exact (hh_iff.1 (hGh.trans hG₀.symm)).symm
  have hw_smooth : ContDiffAt ℝ m wStar h₀ := hψ_smooth.congr_of_eventuallyEq hev_eq
  refine ⟨hw_smooth, ?_⟩
  have hw_diff : DifferentiableAt ℝ wStar h₀ := hw_smooth.differentiableAt hm
  have hzero_ev : (fun h ↦ contourResidual b₁ b₂ n (h, wStar h)) =ᶠ[nhds h₀] fun _ ↦ 0 := by
    filter_upwards [isOpen_compl_singleton.mem_nhds hh₀] with h hh_ne
    rw [contourResidual_eq_coenergyContourLHS_sub_one hb₁ hb₂ n
      (implicitCoenergy_pos hb₁ hb₂ hn hh_ne),
      coenergyContourLHS_implicitCoenergy hb₁ hb₂ hn hh_ne, sub_self]
  have hcomp_deriv := HasFDerivAt.comp (g := contourResidual b₁ b₂ n)
    (f := fun h ↦ (h, wStar h)) h₀ hfderiv ((hasFDerivAt_id h₀).prodMk hw_diff.hasFDerivAt)
  have hcomp_zero : HasFDerivAt ((contourResidual b₁ b₂ n) ∘ fun h ↦ (h, wStar h)) 0 h₀ :=
    (hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) h₀).congr_of_eventuallyEq hzero_ev
  have hclm_eq := hcomp_deriv.unique hcomp_zero
  rw [hasGradientAt_iff_hasFDerivAt]
  refine hw_diff.hasFDerivAt.congr_fderiv ?_
  ext v
  have hv_zero : ((contourResidualDerivCLM b₁ b₂ n h₀ w₀).comp
      ((ContinuousLinearMap.id ℝ _).prod (fderiv ℝ wStar h₀))) v = 0 := by
    rw [hclm_eq]; rfl
  simp only [contourResidualDerivCLM, ContinuousLinearMap.comp_apply, sub_apply, smul_apply,
    ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', InnerProductSpace.toDual_apply_apply, smul_eq_mul] at hv_zero ⊢
  set g₀ := planarVec (coenergyPartialRHS b₁ n (h₀ 0) w₀) (coenergyPartialRHS b₂ n (h₀ 1) w₀)
  set D₀ := coenergyDiscriminant b₁ b₂ n h₀ w₀
  have hgv : planarVec (coenergyPartialRHS b₁ n (h₀ 0) w₀ / D₀)
      (coenergyPartialRHS b₂ n (h₀ 1) w₀ / D₀) = D₀⁻¹ • g₀ := by
    rw [planarVec_smul]; simp [div_eq_inv_mul]
  rw [hgv, inner_smul_left, RCLike.conj_to_real]
  have hn2_ne : n / 2 ≠ 0 := (div_pos hn zero_lt_two).ne'
  have hlin : D₀ * fderiv ℝ wStar h₀ v = ⟪g₀, v⟫_ℝ := by
    have h1 : n / 2 * (⟪g₀, v⟫_ℝ - D₀ * fderiv ℝ wStar h₀ v) = 0 := by linarith
    exact (sub_eq_zero.1 ((mul_eq_zero.1 h1).resolve_left hn2_ne)).symm
  rw [show fderiv ℝ wStar h₀ v = D₀⁻¹ * (D₀ * fderiv ℝ wStar h₀ v) by
    rw [← mul_assoc, inv_mul_cancel₀ hD₀.ne', one_mul], hlin]

/-- For any positive exponent `n > 0`, `implicitCoenergy b₁ b₂ n` is Fréchet-differentiable at the
origin with zero gradient. -/
theorem hasGradientAt_implicitCoenergy_zero {b₁ b₂ : ℝ → ℝ}
    (hb₁ : IsPrincipalBHCurve b₁) (hb₂ : IsPrincipalBHCurve b₂) {n : ℝ} (hn : 0 < n) :
    HasGradientAt (implicitCoenergy b₁ b₂ n) 0 0 := by
  rw [hasGradientAt_iff_hasFDerivAt, map_zero]
  obtain ⟨_, c₂, _, _, hbounds⟩ := exists_norm_sq_bounds_implicitCoenergy hb₁ hb₂ hn
  rw [hasFDerivAt_iff_tendsto]
  have hlim : Tendsto (fun x : EuclideanSpace ℝ (Fin 2) ↦ c₂ * ‖x‖) (nhds 0) (nhds 0) := by
    simpa using (tendsto_const_nhds.mul continuous_norm.continuousAt.tendsto :
      Tendsto (fun x : EuclideanSpace ℝ (Fin 2) ↦ c₂ * ‖x‖) (nhds 0) (nhds (c₂ * ‖(0 :
        EuclideanSpace ℝ (Fin 2))‖)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun x ↦ mul_nonneg (inv_nonneg.2 (norm_nonneg _)) (norm_nonneg _)) fun x ↦ ?_
  simp only [sub_zero, implicitCoenergy_zero, zero_apply, Real.norm_eq_abs,
    abs_of_nonneg (implicitCoenergy_nonneg hb₁ hb₂ hn x)]
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · have hnx : 0 < ‖x‖ := norm_pos_iff.2 hx
    calc
      ‖x‖⁻¹ * implicitCoenergy b₁ b₂ n x ≤ ‖x‖⁻¹ * (c₂ * ‖x‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (hbounds x).2 (inv_nonneg.2 hnx.le)
      _ = c₂ * ‖x‖ := by field_simp [hnx.ne']

/-- For any positive exponent `n > 0`, the constitutive flux `fluxFromCoenergy` of
`implicitCoenergy b₁ b₂ n` vanishes at `0`. -/
theorem fluxFromCoenergy_implicitCoenergy_zero {b₁ b₂ : ℝ → ℝ}
    (hb₁ : IsPrincipalBHCurve b₁) (hb₂ : IsPrincipalBHCurve b₂) {n : ℝ} (hn : 0 < n) :
    fluxFromCoenergy (implicitCoenergy b₁ b₂ n) 0 = 0 :=
  (hasGradientAt_implicitCoenergy_zero hb₁ hb₂ hn).gradient

/-- For `1 < n` and `h ≠ 0`, `implicitCoenergy b₁ b₂ n` has gradient given coordinatewise by
`coenergyPartialRHS / coenergyDiscriminant` evaluated at `w = implicitCoenergy b₁ b₂ n h`. -/
theorem hasGradientAt_implicitCoenergy_of_ne_zero {b₁ b₂ : ℝ → ℝ}
    (hb₁ : IsPrincipalBHCurve b₁) (hb₂ : IsPrincipalBHCurve b₂) {n : ℝ} (hn : 1 < n)
    {h : EuclideanSpace ℝ (Fin 2)} (hh : h ≠ 0) :
    HasGradientAt (implicitCoenergy b₁ b₂ n)
      (planarVec
        (coenergyPartialRHS b₁ n (h 0) (implicitCoenergy b₁ b₂ n h) /
          coenergyDiscriminant b₁ b₂ n h (implicitCoenergy b₁ b₂ n h))
        (coenergyPartialRHS b₂ n (h 1) (implicitCoenergy b₁ b₂ n h) /
          coenergyDiscriminant b₁ b₂ n h (implicitCoenergy b₁ b₂ n h)))
      h :=
  (contDiffAt_and_hasGradientAt_implicitCoenergy_aux hb₁ hb₂ (zero_lt_one.trans hn) one_ne_zero
    (by simp) hh (contDiff_one_absPow hn).contDiffAt (contDiff_one_absPow hn).contDiffAt
    (hasDerivAt_absPow hn _) (hasDerivAt_absPow hn _)).2

/-- Explicit derivative-free evaluation formula for the magnetic flux
`fluxFromCoenergy (implicitCoenergy b₁ b₂ n) h` at any nonzero field `h ≠ 0` when `1 < n`. -/
theorem fluxFromCoenergy_implicitCoenergy_of_ne_zero {b₁ b₂ : ℝ → ℝ}
    (hb₁ : IsPrincipalBHCurve b₁) (hb₂ : IsPrincipalBHCurve b₂) {n : ℝ} (hn : 1 < n)
    {h : EuclideanSpace ℝ (Fin 2)} (hh : h ≠ 0) :
    fluxFromCoenergy (implicitCoenergy b₁ b₂ n) h =
      planarVec
        (coenergyPartialRHS b₁ n (h 0) (implicitCoenergy b₁ b₂ n h) /
          coenergyDiscriminant b₁ b₂ n h (implicitCoenergy b₁ b₂ n h))
        (coenergyPartialRHS b₂ n (h 1) (implicitCoenergy b₁ b₂ n h) /
          coenergyDiscriminant b₁ b₂ n h (implicitCoenergy b₁ b₂ n h)) :=
  (hasGradientAt_implicitCoenergy_of_ne_zero hb₁ hb₂ hn hh).gradient

/-- Implicit first-derivative identity for the first partial derivative `∂₀ w_*(h)` when `1 < n`
and `h ≠ 0`. -/
theorem coenergyDiscriminant_mul_fluxFromCoenergy_zero {b₁ b₂ : ℝ → ℝ}
    (hb₁ : IsPrincipalBHCurve b₁) (hb₂ : IsPrincipalBHCurve b₂) {n : ℝ} (hn : 1 < n)
    {h : EuclideanSpace ℝ (Fin 2)} (hh : h ≠ 0) :
    coenergyDiscriminant b₁ b₂ n h (implicitCoenergy b₁ b₂ n h) *
        fluxFromCoenergy (implicitCoenergy b₁ b₂ n) h 0 =
      coenergyPartialRHS b₁ n (h 0) (implicitCoenergy b₁ b₂ n h) := by
  have hD : coenergyDiscriminant b₁ b₂ n h (implicitCoenergy b₁ b₂ n h) ≠ 0 :=
    (coenergyDiscriminant_pos hb₁ hb₂ n hh
      (implicitCoenergy_pos hb₁ hb₂ (zero_lt_one.trans hn) hh)).ne'
  rw [fluxFromCoenergy_implicitCoenergy_of_ne_zero hb₁ hb₂ hn hh, planarVec_apply_zero,
    mul_div_cancel₀ _ hD]

/-- Implicit first-derivative identity for the second partial derivative `∂₁ w_*(h)` when `1 < n`
and `h ≠ 0`. -/
theorem coenergyDiscriminant_mul_fluxFromCoenergy_one {b₁ b₂ : ℝ → ℝ}
    (hb₁ : IsPrincipalBHCurve b₁) (hb₂ : IsPrincipalBHCurve b₂) {n : ℝ} (hn : 1 < n)
    {h : EuclideanSpace ℝ (Fin 2)} (hh : h ≠ 0) :
    coenergyDiscriminant b₁ b₂ n h (implicitCoenergy b₁ b₂ n h) *
        fluxFromCoenergy (implicitCoenergy b₁ b₂ n) h 1 =
      coenergyPartialRHS b₂ n (h 1) (implicitCoenergy b₁ b₂ n h) := by
  have hD : coenergyDiscriminant b₁ b₂ n h (implicitCoenergy b₁ b₂ n h) ≠ 0 :=
    (coenergyDiscriminant_pos hb₁ hb₂ n hh
      (implicitCoenergy_pos hb₁ hb₂ (zero_lt_one.trans hn) hh)).ne'
  rw [fluxFromCoenergy_implicitCoenergy_of_ne_zero hb₁ hb₂ hn hh, planarVec_apply_one,
    mul_div_cancel₀ _ hD]

private lemma norm_fluxFromCoenergy_le_mul_sqrt_implicitCoenergy {b₁ b₂ : ℝ → ℝ}
    (hb₁ : IsPrincipalBHCurve b₁) (hb₂ : IsPrincipalBHCurve b₂) {n : ℝ} (hn : 1 < n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ h : EuclideanSpace ℝ (Fin 2),
      ‖fluxFromCoenergy (implicitCoenergy b₁ b₂ n) h‖ ≤
        C * Real.sqrt (implicitCoenergy b₁ b₂ n h) := by
  have hn0 : 0 < n := zero_lt_one.trans hn
  obtain ⟨α₁, α₂, hα₁, hα⟩ := hb₁.deriv_bounds
  obtain ⟨γ₁, γ₂, hγ₁, hγ⟩ := hb₂.deriv_bounds
  set β₁ := min α₁ γ₁
  set β₂ := max α₂ γ₂
  have hβ₁ : 0 < β₁ := lt_min hα₁ hγ₁
  have hβ₂ : 0 < β₂ := (hα₁.trans_le ((hα 0).1.trans (hα 0).2)).trans_le (le_max_left _ _)
  have hd₁ : ∀ s : ℝ, β₁ ≤ deriv b₁ s ∧ deriv b₁ s ≤ β₂ :=
    fun s ↦ ⟨(min_le_left _ _).trans (hα s).1, (hα s).2.trans (le_max_left _ _)⟩
  have hd₂ : ∀ s : ℝ, β₁ ≤ deriv b₂ s ∧ deriv b₂ s ≤ β₂ :=
    fun s ↦ ⟨(min_le_right _ _).trans (hγ s).1, (hγ s).2.trans (le_max_right _ _)⟩
  set K := Real.sqrt (2 * β₂) * β₂ / β₁
  have hK : 0 ≤ K := div_nonneg (mul_nonneg (Real.sqrt_nonneg _) hβ₂.le) hβ₁.le
  refine ⟨Real.sqrt 2 * K, mul_nonneg (Real.sqrt_nonneg _) hK, fun h ↦ ?_⟩
  rcases eq_or_ne h 0 with rfl | hh
  · rw [fluxFromCoenergy_implicitCoenergy_zero hb₁ hb₂ hn0]; simp
  · set w := implicitCoenergy b₁ b₂ n h
    have hw : 0 < w := implicitCoenergy_pos hb₁ hb₂ hn0 hh
    have hcontour := coenergyContourLHS_implicitCoenergy hb₁ hb₂ hn0 hh
    rw [coenergyContourLHS_apply] at hcontour
    set u₁ := invAxisCoenergy b₁ w
    set u₂ := invAxisCoenergy b₂ w
    have hu₁ : 0 < u₁ := (invAxisCoenergy_pos_iff hb₁).2 hw
    have hu₂ : 0 < u₂ := (invAxisCoenergy_pos_iff hb₂).2 hw
    have hub_le (b : ℝ → ℝ) (hb : IsPrincipalBHCurve b)
        (hd : ∀ s : ℝ, β₁ ≤ deriv b s ∧ deriv b s ≤ β₂) :
        invAxisCoenergy b w * b (invAxisCoenergy b w) ≤ 2 * β₂ / β₁ * w := by
      set u := invAxisCoenergy b w
      have hu_nn : 0 ≤ u := invAxisCoenergy_nonneg hb w
      have hbu : b u ≤ β₂ * u := hb.apply_le_mul (fun s ↦ (hd s).2) hu_nn
      have hu_sq : u ^ 2 ≤ 2 * w / β₁ := by
        have hle := invAxisCoenergy_le_sqrt hb hβ₁ (fun s ↦ (hd s).1) hw.le
        have hsq := pow_le_pow_left₀ hu_nn hle 2
        rwa [Real.sq_sqrt (div_nonneg (by linarith) hβ₁.le)] at hsq
      calc
        u * b u ≤ u * (β₂ * u) := mul_le_mul_of_nonneg_left hbu hu_nn
        _ = β₂ * u ^ 2 := by ring
        _ ≤ β₂ * (2 * w / β₁) := mul_le_mul_of_nonneg_left hu_sq hβ₂.le
        _ = 2 * β₂ / β₁ * w := by ring
    have hD_ge : β₁ / β₂ / w ≤ coenergyDiscriminant b₁ b₂ n h w := by
      rw [coenergyDiscriminant_eq_inv_apply hb₁ hb₂ n h hw]
      have h1 := div_le_div_of_nonneg_left
        (Real.rpow_nonneg (div_nonneg (abs_nonneg (h 0)) hu₁.le) n)
        (mul_pos hu₁ (hb₁.apply_pos_iff.2 hu₁)) (hub_le b₁ hb₁ hd₁)
      have h2 := div_le_div_of_nonneg_left
        (Real.rpow_nonneg (div_nonneg (abs_nonneg (h 1)) hu₂.le) n)
        (mul_pos hu₂ (hb₂.apply_pos_iff.2 hu₂)) (hub_le b₂ hb₂ hd₂)
      have hsum := add_le_add h1 h2
      rw [← add_div, hcontour] at hsum
      calc
        β₁ / β₂ / w = 2 * (1 / (2 * β₂ / β₁ * w)) := by field_simp [hβ₁.ne', hβ₂.ne', hw.ne']
        _ ≤ 2 * ((|h 0| / u₁) ^ n / (u₁ * b₁ u₁) + (|h 1| / u₂) ^ n / (u₂ * b₂ u₂)) :=
          mul_le_mul_of_nonneg_left hsum zero_le_two
    have hRHS_bound (b : ℝ → ℝ) (hb : IsPrincipalBHCurve b)
        (hd : ∀ s : ℝ, β₁ ≤ deriv b s ∧ deriv b s ≤ β₂) (s : ℝ)
        (hterm : (|s| / invAxisCoenergy b w) ^ n ≤ 1) :
        |coenergyPartialRHS b n s w| ≤ Real.sqrt (2 * β₂) / Real.sqrt w := by
      set u := invAxisCoenergy b w
      have hu : 0 < u := (invAxisCoenergy_pos_iff hb).2 hw
      have hq_le : |s| / u ≤ 1 := by
        by_contra hgt; rw [not_le] at hgt
        exact not_lt_of_ge hterm (Real.one_lt_rpow hgt hn0)
      have hqn1 : (|s| / u) ^ (n - 1) ≤ 1 :=
        Real.rpow_le_one (div_nonneg (abs_nonneg s) hu.le) hq_le (sub_pos.2 hn).le
      have hsign : |Real.sign s| ≤ 1 := by
        rcases Real.sign_apply_eq s with hs | hs | hs <;> simp [hs]
      have hu_lb : Real.sqrt (2 * w / β₂) ≤ u :=
        sqrt_le_invAxisCoenergy hb (fun t ↦ (hd t).2) hw.le
      have hsqrt_pos : 0 < Real.sqrt (2 * w / β₂) :=
        Real.sqrt_pos.2 (div_pos (by linarith) hβ₂)
      have hun : u ^ n = u ^ (n - 1) * u := by
        conv_lhs => rw [show n = (n - 1) + 1 by ring]
        rw [Real.rpow_add hu, Real.rpow_one]
      rw [coenergyPartialRHS_apply, abs_div, abs_mul, abs_mul, abs_of_pos zero_lt_two,
        abs_of_nonneg (Real.rpow_nonneg (abs_nonneg s) _), abs_of_pos (Real.rpow_pos_of_pos hu n)]
      have hrew : 2 * |s| ^ (n - 1) * |Real.sign s| / u ^ n ≤ 2 / u := by
        have hstep1 : 2 * |s| ^ (n - 1) * |Real.sign s| ≤ 2 * |s| ^ (n - 1) := by
          nlinarith [Real.rpow_nonneg (abs_nonneg s) (n - 1)]
        calc
          2 * |s| ^ (n - 1) * |Real.sign s| / u ^ n ≤ 2 * |s| ^ (n - 1) / u ^ n :=
            div_le_div_of_nonneg_right hstep1 (Real.rpow_pos_of_pos hu n).le
          _ = 2 * (|s| / u) ^ (n - 1) / u := by
            rw [Real.div_rpow (abs_nonneg s) hu.le, hun]; ring
          _ ≤ 2 * 1 / u := div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hqn1 zero_le_two) hu.le
          _ = 2 / u := by ring
      calc
        2 * |s| ^ (n - 1) * |Real.sign s| / u ^ n ≤ 2 / u := hrew
        _ ≤ 2 / Real.sqrt (2 * w / β₂) := div_le_div_of_nonneg_left zero_le_two hsqrt_pos hu_lb
        _ = Real.sqrt (2 * β₂) / Real.sqrt w := by
          rw [Real.sqrt_div (by positivity : 0 ≤ 2 * w), div_div_eq_mul_div,
            Real.sqrt_mul zero_le_two, Real.sqrt_mul zero_le_two]
          calc
            2 * Real.sqrt β₂ / (Real.sqrt 2 * Real.sqrt w) =
                Real.sqrt 2 * (Real.sqrt 2 * Real.sqrt β₂) / (Real.sqrt 2 * Real.sqrt w) := by
              rw [← mul_assoc, Real.mul_self_sqrt zero_le_two]
            _ = Real.sqrt 2 * Real.sqrt β₂ / Real.sqrt w :=
              mul_div_mul_left _ _ (Real.sqrt_pos.2 zero_lt_two).ne'
    have ht0 : (|h 0| / u₁) ^ n ≤ 1 := by
      linarith [Real.rpow_nonneg (div_nonneg (abs_nonneg (h 1)) hu₂.le) n]
    have ht1 : (|h 1| / u₂) ^ n ≤ 1 := by
      linarith [Real.rpow_nonneg (div_nonneg (abs_nonneg (h 0)) hu₁.le) n]
    have hD_pos : 0 < coenergyDiscriminant b₁ b₂ n h w :=
      coenergyDiscriminant_pos hb₁ hb₂ n hh hw
    have hlow_pos : 0 < β₁ / β₂ / w := div_pos (div_pos hβ₁ hβ₂) hw
    have hcoord_le (r : ℝ) (hr : |r| ≤ Real.sqrt (2 * β₂) / Real.sqrt w) :
        |r / coenergyDiscriminant b₁ b₂ n h w| ≤ K * Real.sqrt w := by
      rw [abs_div, abs_of_pos hD_pos]
      calc
        |r| / coenergyDiscriminant b₁ b₂ n h w ≤
            (Real.sqrt (2 * β₂) / Real.sqrt w) / coenergyDiscriminant b₁ b₂ n h w :=
          div_le_div_of_nonneg_right hr hD_pos.le
        _ ≤ (Real.sqrt (2 * β₂) / Real.sqrt w) / (β₁ / β₂ / w) :=
          div_le_div_of_nonneg_left
            (div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) hlow_pos hD_ge
        _ = K * (w / Real.sqrt w) := by dsimp [K]; field_simp [hβ₁.ne', hβ₂.ne', hw.ne']
        _ = K * Real.sqrt w := by rw [Real.div_sqrt]
    have hc0 := hcoord_le _ (hRHS_bound b₁ hb₁ hd₁ (h 0) ht0)
    have hc1 := hcoord_le _ (hRHS_bound b₂ hb₂ hd₂ (h 1) ht1)
    rw [fluxFromCoenergy_implicitCoenergy_of_ne_zero hb₁ hb₂ hn hh, norm_planarVec]
    have hsq0 : (coenergyPartialRHS b₁ n (h 0) w / coenergyDiscriminant b₁ b₂ n h w) ^ 2 ≤
        (K * Real.sqrt w) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hc0 2
    have hsq1 : (coenergyPartialRHS b₂ n (h 1) w / coenergyDiscriminant b₁ b₂ n h w) ^ 2 ≤
        (K * Real.sqrt w) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hc1 2
    calc
      Real.sqrt ((coenergyPartialRHS b₁ n (h 0) w / coenergyDiscriminant b₁ b₂ n h w) ^ 2 +
          (coenergyPartialRHS b₂ n (h 1) w / coenergyDiscriminant b₁ b₂ n h w) ^ 2) ≤
          Real.sqrt (2 * (K * Real.sqrt w) ^ 2) :=
        Real.sqrt_le_sqrt (by linarith)
      _ = Real.sqrt 2 * K * Real.sqrt w := by
        rw [Real.sqrt_mul zero_le_two,
          Real.sqrt_sq (mul_nonneg hK (Real.sqrt_nonneg _)), mul_assoc]

/-- For principal B--H curves `b₁, b₂` and constant exponent `1 < n`, the implicit coenergy
functional `implicitCoenergy b₁ b₂ n` is globally continuously differentiable (`C¹`) on `ℝ²`. -/
theorem contDiff_one_implicitCoenergy {b₁ b₂ : ℝ → ℝ}
    (hb₁ : IsPrincipalBHCurve b₁) (hb₂ : IsPrincipalBHCurve b₂) {n : ℝ} (hn : 1 < n) :
    ContDiff ℝ 1 (implicitCoenergy b₁ b₂ n) := by
  have hn0 : 0 < n := zero_lt_one.trans hn
  set wStar := implicitCoenergy b₁ b₂ n
  have hdiff : Differentiable ℝ wStar := fun h ↦ by
    rcases eq_or_ne h 0 with rfl | hh
    · exact (hasGradientAt_implicitCoenergy_zero hb₁ hb₂ hn0).differentiableAt
    · exact (hasGradientAt_implicitCoenergy_of_ne_zero hb₁ hb₂ hn hh).differentiableAt
  rw [contDiff_one_iff_fderiv]
  refine ⟨hdiff, continuous_iff_continuousAt.2 fun h ↦ ?_⟩
  rcases eq_or_ne h 0 with rfl | hh
  · obtain ⟨C, _, hbound⟩ := norm_fluxFromCoenergy_le_mul_sqrt_implicitCoenergy hb₁ hb₂ hn
    rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
    have hf0 : fderiv ℝ wStar 0 = 0 := by
      rw [← TauCeti.gradient_eq_zero_iff]
      exact fluxFromCoenergy_implicitCoenergy_zero hb₁ hb₂ hn0
    have hlim : Tendsto (fun x ↦ C * Real.sqrt (wStar x)) (nhds 0) (nhds 0) := by
      have hsq : Tendsto (fun x ↦ Real.sqrt (wStar x)) (nhds 0) (nhds (Real.sqrt 0)) :=
        Real.continuous_sqrt.continuousAt.tendsto.comp (tendsto_implicitCoenergy_zero hb₁ hb₂ hn0)
      simpa using tendsto_const_nhds.mul hsq
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun x ↦ norm_nonneg _) fun x ↦ ?_
    rw [hf0, sub_zero, ← TauCeti.norm_gradient_eq_norm_fderiv]
    exact hbound x
  · have hC1 : ContDiffAt ℝ 1 wStar h :=
      (contDiffAt_and_hasGradientAt_implicitCoenergy_aux hb₁ hb₂ hn0 one_ne_zero (by simp) hh
        (contDiff_one_absPow hn).contDiffAt (contDiff_one_absPow hn).contDiffAt
        (hasDerivAt_absPow hn _) (hasDerivAt_absPow hn _)).1
    exact (hC1.fderiv_right (m := 0) (by simp)).continuousAt

private lemma sign_mul_apply_abs {b : ℝ → ℝ} (hb : IsPrincipalBHCurve b) (s : ℝ) :
    Real.sign s * b |s| = b s := by
  rcases lt_trichotomy s 0 with hs | rfl | hs
  · rw [Real.sign_of_neg hs, abs_of_neg hs, hb.apply_neg]; ring
  · simp [hb.apply_zero]
  · rw [Real.sign_of_pos hs, abs_of_pos hs, one_mul]

private lemma axis_quotient_eval {b : ℝ → ℝ} (hb : IsPrincipalBHCurve b) {n s : ℝ}
    (hs : s ≠ 0) :
    coenergyPartialRHS b n s (axisCoenergy b s) /
        (2 / (|s| * b |s|)) = b s := by
  have ha : 0 < |s| := abs_pos.2 hs
  have hb_pos : 0 < b |s| := hb.apply_pos_iff.2 ha
  have han : |s| ^ n = |s| ^ (n - 1) * |s| := by
    conv_lhs => rw [show n = (n - 1) + 1 by ring]
    rw [Real.rpow_add ha, Real.rpow_one]
  have hp_ne : |s| ^ (n - 1) ≠ 0 := (Real.rpow_pos_of_pos ha _).ne'
  rw [coenergyPartialRHS_apply, invAxisCoenergy_axisCoenergy_abs hb s, han]
  calc
    2 * |s| ^ (n - 1) * Real.sign s / (|s| ^ (n - 1) * |s|) / (2 / (|s| * b |s|)) =
        Real.sign s * b |s| := by field_simp [hp_ne, ha.ne', hb_pos.ne']
    _ = b s := sign_mul_apply_abs hb s

/-- For `1 < n`, the constitutive flux `fluxFromCoenergy (implicitCoenergy b₁ b₂ n)` exactly
reproduces the principal B--H curves `b₁, b₂` along the two coordinate axes. -/
theorem isAxisCollinear_fluxFromCoenergy_implicitCoenergy {b₁ b₂ : ℝ → ℝ}
    (hb₁ : IsPrincipalBHCurve b₁) (hb₂ : IsPrincipalBHCurve b₂) {n : ℝ} (hn : 1 < n) :
    IsAxisCollinear (fluxFromCoenergy (implicitCoenergy b₁ b₂ n)) b₁ b₂ := by
  have hn0 : 0 < n := zero_lt_one.trans hn
  refine ⟨fun h₁ ↦ ?_, fun h₂ ↦ ?_⟩
  · rcases eq_or_ne h₁ 0 with rfl | hh₁
    · rw [planarVec_zero_zero, fluxFromCoenergy_implicitCoenergy_zero hb₁ hb₂ hn0,
        hb₁.apply_zero, planarVec_zero_zero]
    · have hh : planarVec h₁ 0 ≠ 0 := planarVec_ne_zero_iff.2 (Or.inl hh₁)
      rw [fluxFromCoenergy_implicitCoenergy_of_ne_zero hb₁ hb₂ hn hh, planarVec_apply_zero,
        planarVec_apply_one, implicitCoenergy_planarVec_zero hb₁ hb₂ hn0 h₁]
      have hD : coenergyDiscriminant b₁ b₂ n (planarVec h₁ 0) (axisCoenergy b₁ h₁) =
          2 / (|h₁| * b₁ |h₁|) := by
        rw [coenergyDiscriminant_eq_inv_apply hb₁ hb₂ n _ ((axisCoenergy_pos_iff hb₁).2 hh₁),
          planarVec_apply_zero, planarVec_apply_one, invAxisCoenergy_axisCoenergy_abs hb₁ h₁,
          div_self (abs_pos.2 hh₁).ne', Real.one_rpow, abs_zero, zero_div, Real.zero_rpow hn0.ne',
          zero_div, add_zero]
        ring
      rw [hD, show coenergyPartialRHS b₂ n 0 (axisCoenergy b₁ h₁) = 0 by
          simp [coenergyPartialRHS_apply], zero_div, axis_quotient_eval hb₁ hh₁]
  · rcases eq_or_ne h₂ 0 with rfl | hh₂
    · rw [planarVec_zero_zero, fluxFromCoenergy_implicitCoenergy_zero hb₁ hb₂ hn0,
        hb₂.apply_zero, planarVec_zero_zero]
    · have hh : planarVec 0 h₂ ≠ 0 := planarVec_ne_zero_iff.2 (Or.inr hh₂)
      rw [fluxFromCoenergy_implicitCoenergy_of_ne_zero hb₁ hb₂ hn hh, planarVec_apply_zero,
        planarVec_apply_one, implicitCoenergy_zero_planarVec hb₁ hb₂ hn0 h₂]
      have hD : coenergyDiscriminant b₁ b₂ n (planarVec 0 h₂) (axisCoenergy b₂ h₂) =
          2 / (|h₂| * b₂ |h₂|) := by
        rw [coenergyDiscriminant_eq_inv_apply hb₁ hb₂ n _ ((axisCoenergy_pos_iff hb₂).2 hh₂),
          planarVec_apply_zero, planarVec_apply_one, invAxisCoenergy_axisCoenergy_abs hb₂ h₂,
          div_self (abs_pos.2 hh₂).ne', Real.one_rpow, abs_zero, zero_div, Real.zero_rpow hn0.ne',
          zero_div, zero_add]
        ring
      rw [hD, show coenergyPartialRHS b₁ n 0 (axisCoenergy b₂ h₂) = 0 by
          simp [coenergyPartialRHS_apply], zero_div, axis_quotient_eval hb₂ hh₂]

/-- At the boundary exponent `n = 1`, `implicitCoenergy b₁ b₂ 1` is not differentiable at the
principal-axis point `planarVec 1 0` for any principal B--H curves `b₁, b₂`. -/
theorem not_differentiableAt_implicitCoenergy_one {b₁ b₂ : ℝ → ℝ}
    (hb₁ : IsPrincipalBHCurve b₁) (hb₂ : IsPrincipalBHCurve b₂) :
    ¬ DifferentiableAt ℝ (implicitCoenergy b₁ b₂ 1) (planarVec 1 0) := by
  intro hdiff
  set w : ℝ → ℝ := fun t ↦ implicitCoenergy b₁ b₂ 1 (planarVec 1 t)
  have hw_diff : DifferentiableAt ℝ w 0 :=
    hdiff.comp 0 ((contDiff_planarVec_right 1).differentiable (by simp) 0)
  have hw0 : w 0 = axisCoenergy b₁ 1 :=
    implicitCoenergy_planarVec_zero hb₁ hb₂ zero_lt_one 1
  have hw0_pos : 0 < w 0 := hw0 ▸ (axisCoenergy_pos_iff hb₁).2 one_ne_zero
  have hu₁_pos : 0 < invAxisCoenergy b₁ (w 0) := (invAxisCoenergy_pos_iff hb₁).2 hw0_pos
  have hu₁_diff : DifferentiableAt ℝ (fun t ↦ invAxisCoenergy b₁ (w t)) 0 :=
    (hasDerivAt_invAxisCoenergy hb₁ hw0_pos).differentiableAt.comp 0 hw_diff
  have hu₂_diff : DifferentiableAt ℝ (fun t ↦ invAxisCoenergy b₂ (w t)) 0 :=
    (hasDerivAt_invAxisCoenergy hb₂ hw0_pos).differentiableAt.comp 0 hw_diff
  have hrhs_diff : DifferentiableAt ℝ
      (fun t ↦ invAxisCoenergy b₂ (w t) * (1 - (invAxisCoenergy b₁ (w t))⁻¹)) 0 :=
    hu₂_diff.mul ((differentiableAt_const 1).sub (hu₁_diff.inv hu₁_pos.ne'))
  have habs_eq : absPow 1 = fun t ↦
      invAxisCoenergy b₂ (w t) * (1 - (invAxisCoenergy b₁ (w t))⁻¹) := by
    ext t
    have hne : planarVec 1 t ≠ 0 := planarVec_ne_zero_iff.2 (Or.inl one_ne_zero)
    have hwt_pos : 0 < w t := implicitCoenergy_pos hb₁ hb₂ zero_lt_one hne
    have hu₂_t : 0 < invAxisCoenergy b₂ (w t) := (invAxisCoenergy_pos_iff hb₂).2 hwt_pos
    have hc := coenergyContourLHS_implicitCoenergy hb₁ hb₂ zero_lt_one hne
    simp only [coenergyContourLHS_apply, planarVec_apply_zero, planarVec_apply_one,
      abs_one, Real.rpow_one, one_div] at hc
    rw [absPow_apply, Real.rpow_one]
    have hsub : |t| / invAxisCoenergy b₂ (w t) = 1 - (invAxisCoenergy b₁ (w t))⁻¹ := by
      linarith
    exact (div_eq_iff hu₂_t.ne').1 hsub |>.trans (mul_comm _ _)
  exact not_differentiableAt_absPow_one (habs_eq ▸ hrhs_diff)

/-- At `n = 1`, `implicitCoenergy b₁ b₂ 1` is not `C¹` on `ℝ²` for any principal B--H curves
`b₁, b₂`. -/
theorem not_contDiff_one_implicitCoenergy_one {b₁ b₂ : ℝ → ℝ}
    (hb₁ : IsPrincipalBHCurve b₁) (hb₂ : IsPrincipalBHCurve b₂) :
    ¬ ContDiff ℝ 1 (implicitCoenergy b₁ b₂ 1) := fun hc ↦
  not_differentiableAt_implicitCoenergy_one hb₁ hb₂ (hc.differentiable one_ne_zero (planarVec 1 0))

/-- Concrete linear-axis counterexample witnessing that `linearBHCurve 1` satisfies
`IsPrincipalBHCurve`, yet `implicitCoenergy (linearBHCurve 1) (linearBHCurve 1) 1` fails to be
differentiable at `planarVec 1 0` and fails to be `C¹` on `ℝ²`. -/
theorem not_contDiff_one_implicitCoenergy_linearBHCurve_one :
    IsPrincipalBHCurve (linearBHCurve 1) ∧
      ¬ DifferentiableAt ℝ
        (implicitCoenergy (linearBHCurve 1) (linearBHCurve 1) 1) (planarVec 1 0) ∧
      ¬ ContDiff ℝ 1 (implicitCoenergy (linearBHCurve 1) (linearBHCurve 1) 1) := by
  have hb := isPrincipalBHCurve_linearBHCurve one_ne_zero
  exact ⟨hb, not_differentiableAt_implicitCoenergy_one hb hb,
    not_contDiff_one_implicitCoenergy_one hb hb⟩

end FirstOrderRegularity

/-! ### 3. $C^2$ Regularity, Explicit Permeability Tensor, and $1 < n < 2$ Axis Singularity -/

section SecondOrderAndBlowUp

/-- For principal B--H curves `b₁, b₂`, constant exponent `2 ≤ n`, and any nonzero field `h ≠ 0`,
`implicitCoenergy b₁ b₂ n` is twice continuously differentiable (`C²`) at `h`. -/
theorem contDiffAt_two_implicitCoenergy {b₁ b₂ : ℝ → ℝ}
    (hb₁ : IsPrincipalBHCurve b₁) (hb₂ : IsPrincipalBHCurve b₂) {n : ℝ} (hn : 2 ≤ n)
    {h : EuclideanSpace ℝ (Fin 2)} (hh : h ≠ 0) :
    ContDiffAt ℝ 2 (implicitCoenergy b₁ b₂ n) h := by
  have hn1 : 1 < n := lt_of_lt_of_le one_lt_two hn
  exact (contDiffAt_and_hasGradientAt_implicitCoenergy_aux hb₁ hb₂ (zero_lt_one.trans hn1)
    (by decide) (by simp) hh (contDiff_two_absPow hn).contDiffAt
    (contDiff_two_absPow hn).contDiffAt (hasDerivAt_absPow hn1 _) (hasDerivAt_absPow hn1 _)).1

/-- For principal B--H curves `b₁, b₂` and constant exponent `2 ≤ n`, `implicitCoenergy b₁ b₂ n`
is twice continuously differentiable (`C²`) on `ℝ² \ {0}`. -/
theorem contDiffOn_two_implicitCoenergy {b₁ b₂ : ℝ → ℝ}
    (hb₁ : IsPrincipalBHCurve b₁) (hb₂ : IsPrincipalBHCurve b₂) {n : ℝ} (hn : 2 ≤ n) :
    ContDiffOn ℝ 2 (implicitCoenergy b₁ b₂ n) {0}ᶜ :=
  fun _ hh ↦ (contDiffAt_two_implicitCoenergy hb₁ hb₂ hn hh).contDiffWithinAt

/-- Away from both principal axes (`h 0 ≠ 0` and `h 1 ≠ 0`), `implicitCoenergy b₁ b₂ n` is
smooth (`C^∞`) for every positive exponent `0 < n`. -/
theorem contDiffAt_top_implicitCoenergy_of_axes_ne_zero {b₁ b₂ : ℝ → ℝ}
    (hb₁ : IsPrincipalBHCurve b₁) (hb₂ : IsPrincipalBHCurve b₂) {n : ℝ} (hn : 0 < n)
    {h : EuclideanSpace ℝ (Fin 2)} (hh0 : h 0 ≠ 0) (hh1 : h 1 ≠ 0) :
    ContDiffAt ℝ ∞ (implicitCoenergy b₁ b₂ n) h :=
  (contDiffAt_and_hasGradientAt_implicitCoenergy_aux hb₁ hb₂ hn (by simp) le_rfl
    (fin2_ne_zero_iff'.2 (Or.inl hh0))
    ((contDiffAt_top_absPow_of_ne_zero n hh0).of_le (by simp))
    ((contDiffAt_top_absPow_of_ne_zero n hh1).of_le (by simp))
    (hasDerivAt_absPow_of_ne_zero n hh0) (hasDerivAt_absPow_of_ne_zero n hh1)).1

private lemma fluxFromCoenergy_implicitCoenergy_of_axes_ne_zero {b₁ b₂ : ℝ → ℝ}
    (hb₁ : IsPrincipalBHCurve b₁) (hb₂ : IsPrincipalBHCurve b₂) {n : ℝ} (hn : 0 < n)
    {h : EuclideanSpace ℝ (Fin 2)} (hh0 : h 0 ≠ 0) (hh1 : h 1 ≠ 0) :
    fluxFromCoenergy (implicitCoenergy b₁ b₂ n) h =
      planarVec
        (coenergyPartialRHS b₁ n (h 0) (implicitCoenergy b₁ b₂ n h) /
          coenergyDiscriminant b₁ b₂ n h (implicitCoenergy b₁ b₂ n h))
        (coenergyPartialRHS b₂ n (h 1) (implicitCoenergy b₁ b₂ n h) /
          coenergyDiscriminant b₁ b₂ n h (implicitCoenergy b₁ b₂ n h)) :=
  (contDiffAt_and_hasGradientAt_implicitCoenergy_aux hb₁ hb₂ hn (by simp) le_rfl
    (fin2_ne_zero_iff'.2 (Or.inl hh0))
    ((contDiffAt_top_absPow_of_ne_zero n hh0).of_le (by simp))
    ((contDiffAt_top_absPow_of_ne_zero n hh1).of_le (by simp))
    (hasDerivAt_absPow_of_ne_zero n hh0) (hasDerivAt_absPow_of_ne_zero n hh1)).2.gradient

/-- Partial derivative `∂_w D(h₁, h₂, w)` of `coenergyDiscriminant` with respect to `w > 0` for
fixed field `h`, expressed directly in terms of `invAxisCoenergy`, `b₁, b₂`, and `deriv b₁,
deriv b₂`. -/
noncomputable def coenergyDiscriminantDerivW (b₁ b₂ : ℝ → ℝ) (n : ℝ)
    (h : EuclideanSpace ℝ (Fin 2)) (w : ℝ) : ℝ :=
  -2 * ((|h 0| / invAxisCoenergy b₁ w) ^ n * ((n + 1) * b₁ (invAxisCoenergy b₁ w) +
        invAxisCoenergy b₁ w * deriv b₁ (invAxisCoenergy b₁ w)) /
      ((invAxisCoenergy b₁ w) ^ 2 * (b₁ (invAxisCoenergy b₁ w)) ^ 3) +
    (|h 1| / invAxisCoenergy b₂ w) ^ n * ((n + 1) * b₂ (invAxisCoenergy b₂ w) +
        invAxisCoenergy b₂ w * deriv b₂ (invAxisCoenergy b₂ w)) /
      ((invAxisCoenergy b₂ w) ^ 2 * (b₂ (invAxisCoenergy b₂ w)) ^ 3))

theorem coenergyDiscriminantDerivW_def (b₁ b₂ : ℝ → ℝ) (n : ℝ)
    (h : EuclideanSpace ℝ (Fin 2)) (w : ℝ) :
    coenergyDiscriminantDerivW b₁ b₂ n h w =
      -2 * ((|h 0| / invAxisCoenergy b₁ w) ^ n * ((n + 1) * b₁ (invAxisCoenergy b₁ w) +
            invAxisCoenergy b₁ w * deriv b₁ (invAxisCoenergy b₁ w)) /
          ((invAxisCoenergy b₁ w) ^ 2 * (b₁ (invAxisCoenergy b₁ w)) ^ 3) +
        (|h 1| / invAxisCoenergy b₂ w) ^ n * ((n + 1) * b₂ (invAxisCoenergy b₂ w) +
            invAxisCoenergy b₂ w * deriv b₂ (invAxisCoenergy b₂ w)) /
          ((invAxisCoenergy b₂ w) ^ 2 * (b₂ (invAxisCoenergy b₂ w)) ^ 3)) := rfl

@[simp, grind =]
theorem coenergyDiscriminantDerivW_apply (b₁ b₂ : ℝ → ℝ) (n : ℝ)
    (h : EuclideanSpace ℝ (Fin 2)) (w : ℝ) :
    coenergyDiscriminantDerivW b₁ b₂ n h w =
      -2 * ((|h 0| / invAxisCoenergy b₁ w) ^ n * ((n + 1) * b₁ (invAxisCoenergy b₁ w) +
            invAxisCoenergy b₁ w * deriv b₁ (invAxisCoenergy b₁ w)) /
          ((invAxisCoenergy b₁ w) ^ 2 * (b₁ (invAxisCoenergy b₁ w)) ^ 3) +
        (|h 1| / invAxisCoenergy b₂ w) ^ n * ((n + 1) * b₂ (invAxisCoenergy b₂ w) +
            invAxisCoenergy b₂ w * deriv b₂ (invAxisCoenergy b₂ w)) /
          ((invAxisCoenergy b₂ w) ^ 2 * (b₂ (invAxisCoenergy b₂ w)) ^ 3)) := rfl

private lemma hasDerivAt_discriminant_term {b : ℝ → ℝ} (hb : IsPrincipalBHCurve b)
    (n a : ℝ) (ha : 0 ≤ a) {w : ℝ} (hw : 0 < w) :
    HasDerivAt
      (fun s ↦ (a / invAxisCoenergy b s) ^ n /
        (invAxisCoenergy b s * b (invAxisCoenergy b s)))
      (-((a / invAxisCoenergy b w) ^ n *
        ((n + 1) * b (invAxisCoenergy b w) +
          invAxisCoenergy b w * deriv b (invAxisCoenergy b w)) /
        ((invAxisCoenergy b w) ^ 2 * (b (invAxisCoenergy b w)) ^ 3))) w := by
  set u := invAxisCoenergy b w
  have hu : 0 < u := (invAxisCoenergy_pos_iff hb).2 hw
  have hbu : 0 < b u := hb.apply_pos_iff.2 hu
  have hev : (fun s ↦ (a / invAxisCoenergy b s) ^ n /
        (invAxisCoenergy b s * b (invAxisCoenergy b s))) =ᶠ[nhds w]
      fun s ↦ a ^ n * ((invAxisCoenergy b s) ^ (-n - 1) * (b (invAxisCoenergy b s))⁻¹) := by
    filter_upwards [Ioi_mem_nhds hw] with s (hs : 0 < s)
    have hus : 0 < invAxisCoenergy b s := (invAxisCoenergy_pos_iff hb).2 hs
    rw [Real.div_rpow ha hus.le, sub_eq_add_neg, Real.rpow_add hus, Real.rpow_neg hus.le,
      Real.rpow_neg_one]
    ring
  have hdu : HasDerivAt (invAxisCoenergy b) (b u)⁻¹ w := hasDerivAt_invAxisCoenergy hb hw
  have hd_pow : HasDerivAt (fun s ↦ (invAxisCoenergy b s) ^ (-n - 1))
      ((-n - 1) * u ^ (-n - 1 - 1) * (b u)⁻¹) w :=
    HasDerivAt.comp w (Real.hasDerivAt_rpow_const (p := -n - 1) (Or.inl hu.ne')) hdu
  have hd_bu : HasDerivAt (fun s ↦ b (invAxisCoenergy b s)) (deriv b u * (b u)⁻¹) w :=
    HasDerivAt.comp w (hb.differentiable u).hasDerivAt hdu
  have hd_inv : HasDerivAt (fun s ↦ (b (invAxisCoenergy b s))⁻¹)
      (-(deriv b u * (b u)⁻¹) / (b u) ^ 2) w := hd_bu.inv hbu.ne'
  have hd_prod := (hd_pow.mul hd_inv).const_mul (a ^ n)
  refine (hd_prod.congr_of_eventuallyEq hev).congr_deriv ?_
  change a ^ n * ((-n - 1) * u ^ (-n - 1 - 1) * (b u)⁻¹ * (b u)⁻¹ +
      u ^ (-n - 1) * (-(deriv b u * (b u)⁻¹) / b u ^ 2)) =
    -((a / u) ^ n * ((n + 1) * b u + u * deriv b u) / (u ^ 2 * b u ^ 3))
  have hr1 : u ^ (-n - 1) = (u ^ n)⁻¹ * u⁻¹ := rpow_neg_sub_one n hu
  have hr2 : u ^ (-n - 1 - 1) = (u ^ n)⁻¹ * (u ^ 2)⁻¹ := by
    rw [show -n - 1 - 1 = -n + -(2 : ℝ) by ring, Real.rpow_add hu, Real.rpow_neg hu.le,
      Real.rpow_neg hu.le, Real.rpow_two]
  rw [hr1, hr2, Real.div_rpow ha hu.le]
  field_simp [hu.ne', hbu.ne']
  ring

/-- For `w > 0`, `coenergyDiscriminant b₁ b₂ n h` is differentiable in `w` with derivative
`coenergyDiscriminantDerivW b₁ b₂ n h w`. -/
theorem hasDerivAt_coenergyDiscriminant_right {b₁ b₂ : ℝ → ℝ}
    (hb₁ : IsPrincipalBHCurve b₁) (hb₂ : IsPrincipalBHCurve b₂) (n : ℝ)
    (h : EuclideanSpace ℝ (Fin 2)) {w : ℝ} (hw : 0 < w) :
    HasDerivAt (coenergyDiscriminant b₁ b₂ n h)
      (coenergyDiscriminantDerivW b₁ b₂ n h w) w := by
  have hev : coenergyDiscriminant b₁ b₂ n h =ᶠ[nhds w] fun s ↦
      2 * ((|h 0| / invAxisCoenergy b₁ s) ^ n /
          (invAxisCoenergy b₁ s * b₁ (invAxisCoenergy b₁ s)) +
        (|h 1| / invAxisCoenergy b₂ s) ^ n /
          (invAxisCoenergy b₂ s * b₂ (invAxisCoenergy b₂ s))) := by
    filter_upwards [Ioi_mem_nhds hw] with s hs
    exact coenergyDiscriminant_eq_inv_apply hb₁ hb₂ n h hs
  have hd := ((hasDerivAt_discriminant_term hb₁ n |h 0| (abs_nonneg _) hw).add
    (hasDerivAt_discriminant_term hb₂ n |h 1| (abs_nonneg _) hw)).const_mul 2
  refine (hd.congr_of_eventuallyEq hev).congr_deriv ?_
  rw [coenergyDiscriminantDerivW_apply]; ring

/-- Closed-form algebraic expression for the `(i, j)` entry of the differential permeability tensor
`permeabilityMatrix (implicitCoenergy b₁ b₂ n) h`, obtained by differentiating the implicit quotient
law `coenergyPartialRHS / coenergyDiscriminant` at `w = implicitCoenergy b₁ b₂ n h`. -/
noncomputable def explicitPermeabilityEntry (b₁ b₂ : ℝ → ℝ) (n : ℝ)
    (h : EuclideanSpace ℝ (Fin 2)) (i j : Fin 2) : ℝ :=
  let w := implicitCoenergy b₁ b₂ n h
  let D := coenergyDiscriminant b₁ b₂ n h w
  let bi := if i = 0 then b₁ else b₂
  let bj := if j = 0 then b₁ else b₂
  let ui := invAxisCoenergy bi w
  let uj := invAxisCoenergy bj w
  let Bi := coenergyPartialRHS bi n (h i) w / D
  let Bj := coenergyPartialRHS bj n (h j) w / D
  (if i = j then 2 * (n - 1) * |h i| ^ (n - 2) / (D * ui ^ n) else 0) -
    (n / (ui * bi ui) + n / (uj * bj uj) +
      coenergyDiscriminantDerivW b₁ b₂ n h w / D) * Bi * Bj

theorem explicitPermeabilityEntry_def (b₁ b₂ : ℝ → ℝ) (n : ℝ)
    (h : EuclideanSpace ℝ (Fin 2)) (i j : Fin 2) :
    explicitPermeabilityEntry b₁ b₂ n h i j =
      let w := implicitCoenergy b₁ b₂ n h; let D := coenergyDiscriminant b₁ b₂ n h w
      let bi := if i = 0 then b₁ else b₂; let bj := if j = 0 then b₁ else b₂
      let ui := invAxisCoenergy bi w; let uj := invAxisCoenergy bj w
      let Bi := coenergyPartialRHS bi n (h i) w / D; let Bj := coenergyPartialRHS bj n (h j) w / D
      (if i = j then 2 * (n - 1) * |h i| ^ (n - 2) / (D * ui ^ n) else 0) -
        (n / (ui * bi ui) + n / (uj * bj uj) +
          coenergyDiscriminantDerivW b₁ b₂ n h w / D) * Bi * Bj := rfl

@[simp, grind =]
theorem explicitPermeabilityEntry_apply (b₁ b₂ : ℝ → ℝ) (n : ℝ)
    (h : EuclideanSpace ℝ (Fin 2)) (i j : Fin 2) :
    explicitPermeabilityEntry b₁ b₂ n h i j =
      (if i = j then 2 * (n - 1) * |h i| ^ (n - 2) /
          (coenergyDiscriminant b₁ b₂ n h (implicitCoenergy b₁ b₂ n h) *
            (invAxisCoenergy (if i = 0 then b₁ else b₂) (implicitCoenergy b₁ b₂ n h)) ^ n)
      else 0) -
        (n / (invAxisCoenergy (if i = 0 then b₁ else b₂) (implicitCoenergy b₁ b₂ n h) *
            (if i = 0 then b₁ else b₂)
              (invAxisCoenergy (if i = 0 then b₁ else b₂) (implicitCoenergy b₁ b₂ n h))) +
          n / (invAxisCoenergy (if j = 0 then b₁ else b₂) (implicitCoenergy b₁ b₂ n h) *
            (if j = 0 then b₁ else b₂)
              (invAxisCoenergy (if j = 0 then b₁ else b₂) (implicitCoenergy b₁ b₂ n h))) +
          coenergyDiscriminantDerivW b₁ b₂ n h (implicitCoenergy b₁ b₂ n h) /
            coenergyDiscriminant b₁ b₂ n h (implicitCoenergy b₁ b₂ n h)) *
          (coenergyPartialRHS (if i = 0 then b₁ else b₂) n (h i) (implicitCoenergy b₁ b₂ n h) /
            coenergyDiscriminant b₁ b₂ n h (implicitCoenergy b₁ b₂ n h)) *
          (coenergyPartialRHS (if j = 0 then b₁ else b₂) n (h j) (implicitCoenergy b₁ b₂ n h) /
            coenergyDiscriminant b₁ b₂ n h (implicitCoenergy b₁ b₂ n h)) := rfl

/-- Symmetry of `explicitPermeabilityEntry` in `(i, j)`. -/
theorem explicitPermeabilityEntry_symm (b₁ b₂ : ℝ → ℝ) (n : ℝ)
    (h : EuclideanSpace ℝ (Fin 2)) (i j : Fin 2) :
    explicitPermeabilityEntry b₁ b₂ n h i j = explicitPermeabilityEntry b₁ b₂ n h j i := by
  fin_cases i <;> fin_cases j <;> simp [explicitPermeabilityEntry_apply] <;> ring

private noncomputable def coordSlice (h : EuclideanSpace ℝ (Fin 2)) (j : Fin 2) (t : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  h + (t - h j) • EuclideanSpace.single j 1

private lemma coordSlice_self (h : EuclideanSpace ℝ (Fin 2)) (j : Fin 2) :
    coordSlice h j (h j) = h := by simp [coordSlice]

private lemma coordSlice_apply (h : EuclideanSpace ℝ (Fin 2)) (j i : Fin 2) (t : ℝ) :
    coordSlice h j t i = if i = j then t else h i := by
  fin_cases j <;> fin_cases i <;> simp [coordSlice, EuclideanSpace.single]

private lemma hasDerivAt_coordSlice (h : EuclideanSpace ℝ (Fin 2)) (j : Fin 2) (t : ℝ) :
    HasDerivAt (coordSlice h j) (EuclideanSpace.single j 1) t :=
  ((((hasDerivAt_id t).sub_const (h j)).smul_const (EuclideanSpace.single j 1)).const_add
    h).congr_deriv (one_smul ℝ _)

private lemma eventually_pos_implicitCoenergy_coordSlice {b₁ b₂ : ℝ → ℝ}
    (hb₁ : IsPrincipalBHCurve b₁) (hb₂ : IsPrincipalBHCurve b₂) {n : ℝ} (hn : 0 < n)
    {h : EuclideanSpace ℝ (Fin 2)} (hh : h ≠ 0) (j : Fin 2) :
    ∀ᶠ t in nhds (h j), 0 < implicitCoenergy b₁ b₂ n (coordSlice h j t) := by
  filter_upwards [(hasDerivAt_coordSlice h j (h j)).continuousAt.eventually
    ((coordSlice_self h j).symm ▸ isOpen_compl_singleton.mem_nhds hh)] with t ht
  exact implicitCoenergy_pos hb₁ hb₂ hn ht

private lemma hasDerivAt_coenergyPartialRHS_coordSlice {b₁ b₂ : ℝ → ℝ}
    (hb₁ : IsPrincipalBHCurve b₁) (hb₂ : IsPrincipalBHCurve b₂) {n : ℝ} (hn : 0 < n)
    {h : EuclideanSpace ℝ (Fin 2)} (hh : h ≠ 0) (i j : Fin 2) {w' : ℝ}
    (hw_slice : HasDerivAt (fun t ↦ implicitCoenergy b₁ b₂ n (coordSlice h j t)) w' (h j))
    (hd_deriv : HasDerivAt (absPowDeriv n) (n * (n - 1) * |h j| ^ (n - 2)) (h j)) :
    HasDerivAt
      (fun t ↦ coenergyPartialRHS (if i = 0 then b₁ else b₂) n (coordSlice h j t i)
        (implicitCoenergy b₁ b₂ n (coordSlice h j t)))
      ((if i = j then 2 * (n - 1) * |h i| ^ (n - 2) /
          (invAxisCoenergy (if i = 0 then b₁ else b₂) (implicitCoenergy b₁ b₂ n h)) ^ n else 0) -
        n / (invAxisCoenergy (if i = 0 then b₁ else b₂) (implicitCoenergy b₁ b₂ n h) *
            (if i = 0 then b₁ else b₂)
              (invAxisCoenergy (if i = 0 then b₁ else b₂) (implicitCoenergy b₁ b₂ n h))) *
          coenergyPartialRHS (if i = 0 then b₁ else b₂) n (h i) (implicitCoenergy b₁ b₂ n h) *
          w')
      (h j) := by
  set wStar := implicitCoenergy b₁ b₂ n
  set w := wStar h
  have hw : 0 < w := implicitCoenergy_pos hb₁ hb₂ hn hh
  set bi := if i = 0 then b₁ else b₂
  have hbi : IsPrincipalBHCurve bi := by fin_cases i <;> [exact hb₁; exact hb₂]
  set ui := invAxisCoenergy bi w
  have hui : 0 < ui := (invAxisCoenergy_pos_iff hbi).2 hw
  have hbui : 0 < bi ui := hbi.apply_pos_iff.2 hui
  have hw_at : wStar (coordSlice h j (h j)) = w := by rw [coordSlice_self]
  have hui_slice : HasDerivAt (fun t ↦ (invAxisCoenergy bi (wStar (coordSlice h j t))) ^ (-n))
      ((-n) * ui ^ (-n - 1) * (bi ui)⁻¹ * w') (h j) := by
    have houter : HasDerivAt (fun s ↦ (invAxisCoenergy bi s) ^ (-n))
        ((-n) * ui ^ (-n - 1) * (bi ui)⁻¹) (wStar (coordSlice h j (h j))) := by
      rw [hw_at]
      exact HasDerivAt.comp (h₂ := fun x : ℝ ↦ x ^ (-n)) (h := invAxisCoenergy bi) w
        (Real.hasDerivAt_rpow_const (p := -n) (Or.inl hui.ne')) (hasDerivAt_invAxisCoenergy hbi hw)
    exact (HasDerivAt.comp (h₂ := fun s ↦ (invAxisCoenergy bi s) ^ (-n))
      (h := fun t ↦ wStar (coordSlice h j t)) (h j) houter hw_slice).congr_deriv (by ring)
  have hxi_deriv : HasDerivAt (fun t ↦ (2 / n) * absPowDeriv n (coordSlice h j t i))
      (if i = j then 2 * (n - 1) * |h i| ^ (n - 2) else 0) (h j) := by
    by_cases hij : i = j
    · subst hij
      rw [show (fun t ↦ (2 / n) * absPowDeriv n (coordSlice h i t i)) =
          fun t ↦ (2 / n) * absPowDeriv n t from funext fun t ↦ by simp [coordSlice_apply],
        ite_eq_left_iff.2 fun hne ↦ (hne rfl).elim]
      exact (hd_deriv.const_mul (2 / n)).congr_deriv (by field_simp [hn.ne'])
    · rw [show (fun t ↦ (2 / n) * absPowDeriv n (coordSlice h j t i)) =
          fun _ ↦ (2 / n) * absPowDeriv n (h i) from
          funext fun t ↦ by simp [coordSlice_apply, hij]]
      simp only [hij, ↓reduceIte]; exact hasDerivAt_const (h j) _
  have hR_eq : ∀ᶠ t in nhds (h j),
      coenergyPartialRHS bi n (coordSlice h j t i) (wStar (coordSlice h j t)) =
        ((2 / n) * absPowDeriv n (coordSlice h j t i)) *
          (invAxisCoenergy bi (wStar (coordSlice h j t))) ^ (-n) := by
    filter_upwards [eventually_pos_implicitCoenergy_coordSlice hb₁ hb₂ hn hh j] with t ht
    rw [coenergyPartialRHS_apply, absPowDeriv_apply,
      Real.rpow_neg ((invAxisCoenergy_pos_iff hbi).2 ht).le]
    dsimp only [wStar]; field_simp [hn.ne']
  refine ((hxi_deriv.mul hui_slice).congr_of_eventuallyEq hR_eq).congr_deriv ?_
  rw [coordSlice_self]
  change (if i = j then 2 * (n - 1) * |h i| ^ (n - 2) else 0) * ui ^ (-n) +
      (2 / n) * absPowDeriv n (h i) * ((-n) * ui ^ (-n - 1) * (bi ui)⁻¹ * w') =
    (if i = j then 2 * (n - 1) * |h i| ^ (n - 2) / ui ^ n else 0) -
      n / (ui * bi ui) * coenergyPartialRHS bi n (h i) w * w'
  rw [absPowDeriv_apply, coenergyPartialRHS_apply, show invAxisCoenergy bi w = ui from rfl,
    Real.rpow_neg hui.le, rpow_neg_sub_one n hui]
  by_cases hij : i = j <;>
    simp only [hij, ↓reduceIte] <;> field_simp [hn.ne', hui.ne', hbui.ne'] <;> ring

private lemma hasDerivAt_coenergyDiscriminant_coordSlice {b₁ b₂ : ℝ → ℝ}
    (hb₁ : IsPrincipalBHCurve b₁) (hb₂ : IsPrincipalBHCurve b₂) {n : ℝ} (hn : 0 < n)
    {h : EuclideanSpace ℝ (Fin 2)} (hh : h ≠ 0) (j : Fin 2) {w' : ℝ}
    (hw_slice : HasDerivAt (fun t ↦ implicitCoenergy b₁ b₂ n (coordSlice h j t)) w' (h j))
    (hd_pow : HasDerivAt (absPow n) (absPowDeriv n (h j)) (h j)) :
    HasDerivAt
      (fun t ↦ coenergyDiscriminant b₁ b₂ n (coordSlice h j t)
        (implicitCoenergy b₁ b₂ n (coordSlice h j t)))
      (coenergyDiscriminantDerivW b₁ b₂ n h (implicitCoenergy b₁ b₂ n h) * w' +
        n / (invAxisCoenergy (if j = 0 then b₁ else b₂) (implicitCoenergy b₁ b₂ n h) *
            (if j = 0 then b₁ else b₂)
              (invAxisCoenergy (if j = 0 then b₁ else b₂) (implicitCoenergy b₁ b₂ n h))) *
          coenergyPartialRHS (if j = 0 then b₁ else b₂) n (h j) (implicitCoenergy b₁ b₂ n h))
      (h j) := by
  set wStar := implicitCoenergy b₁ b₂ n
  set w := wStar h
  have hw : 0 < w := implicitCoenergy_pos hb₁ hb₂ hn hh
  set bj := if j = 0 then b₁ else b₂
  have hbj : IsPrincipalBHCurve bj := by fin_cases j <;> [exact hb₁; exact hb₂]
  set uj := invAxisCoenergy bj w
  have huj : 0 < uj := (invAxisCoenergy_pos_iff hbj).2 hw
  have hbuj : 0 < bj uj := hbj.apply_pos_iff.2 huj
  have hw_at : wStar (coordSlice h j (h j)) = w := by rw [coordSlice_self]
  have hD_eq : ∀ᶠ t in nhds (h j),
      coenergyDiscriminant b₁ b₂ n (coordSlice h j t) (wStar (coordSlice h j t)) =
        coenergyDiscriminant b₁ b₂ n h (wStar (coordSlice h j t)) +
          2 * (absPow n t - absPow n (h j)) *
            ((invAxisCoenergy bj (wStar (coordSlice h j t))) ^ (-n - 1) *
              (bj (invAxisCoenergy bj (wStar (coordSlice h j t))))⁻¹) := by
    filter_upwards [eventually_pos_implicitCoenergy_coordSlice hb₁ hb₂ hn hh j] with t ht
    rw [coenergyDiscriminant_eq_inv_apply hb₁ hb₂ n _ ht,
      coenergyDiscriminant_eq_inv_apply hb₁ hb₂ n _ ht]
    dsimp only [wStar]
    set wt := implicitCoenergy b₁ b₂ n (coordSlice h j t)
    have hu₁t : 0 < invAxisCoenergy b₁ wt := (invAxisCoenergy_pos_iff hb₁).2 ht
    have hu₂t : 0 < invAxisCoenergy b₂ wt := (invAxisCoenergy_pos_iff hb₂).2 ht
    fin_cases j
    · simp only [Fin.zero_eta, coordSlice_apply, Fin.isValue, one_ne_zero, ↓reduceIte,
        absPow_apply, Real.div_rpow (abs_nonneg t) hu₁t.le,
        Real.div_rpow (abs_nonneg (h 0)) hu₁t.le, rpow_neg_sub_one n hu₁t, bj]
      ring
    · simp only [Fin.mk_one, coordSlice_apply, Fin.isValue, zero_ne_one, one_ne_zero, ↓reduceIte,
        absPow_apply, Real.div_rpow (abs_nonneg t) hu₂t.le,
        Real.div_rpow (abs_nonneg (h 1)) hu₂t.le, rpow_neg_sub_one n hu₂t, bj]
      ring
  have hψj_diff : DifferentiableAt ℝ
      (fun t ↦ (invAxisCoenergy bj (wStar (coordSlice h j t))) ^ (-n - 1) *
        (bj (invAxisCoenergy bj (wStar (coordSlice h j t))))⁻¹) (h j) := by
    have hdu : DifferentiableAt ℝ (fun t ↦ invAxisCoenergy bj (wStar (coordSlice h j t))) (h j) :=
      (HasDerivAt.comp (h₂ := invAxisCoenergy bj) (h := fun t ↦ wStar (coordSlice h j t)) (h j)
        (hw_at.symm ▸ hasDerivAt_invAxisCoenergy hbj hw) hw_slice).differentiableAt
    have h1 := DifferentiableAt.comp (h j)
      (Real.differentiableAt_rpow_const_of_ne (-n - 1) (by rw [hw_at]; exact huj.ne')) hdu
    have h2 := (DifferentiableAt.comp (h j) (hbj.differentiable _) hdu).inv
      (by dsimp only [Function.comp_apply]; rw [hw_at]; exact hbuj.ne')
    exact h1.mul h2
  have hD_part1 : HasDerivAt (fun t ↦ coenergyDiscriminant b₁ b₂ n h (wStar (coordSlice h j t)))
      (coenergyDiscriminantDerivW b₁ b₂ n h w * w') (h j) :=
    HasDerivAt.comp (h₂ := coenergyDiscriminant b₁ b₂ n h)
      (h := fun t ↦ wStar (coordSlice h j t)) (h j)
      (hw_at.symm ▸ hasDerivAt_coenergyDiscriminant_right hb₁ hb₂ n h hw) hw_slice
  have hD_part2 : HasDerivAt
      (fun t ↦ 2 * (absPow n t - absPow n (h j)) *
        ((invAxisCoenergy bj (wStar (coordSlice h j t))) ^ (-n - 1) *
          (bj (invAxisCoenergy bj (wStar (coordSlice h j t))))⁻¹))
      (n / (uj * bj uj) * coenergyPartialRHS bj n (h j) w) (h j) := by
    refine (((hd_pow.sub_const _).const_mul 2).mul hψj_diff.hasDerivAt).congr_deriv ?_
    simp only [sub_self, mul_zero, zero_mul, add_zero, coordSlice_self]
    change 2 * absPowDeriv n (h j) * (uj ^ (-n - 1) * (bj uj)⁻¹) =
      n / (uj * bj uj) * coenergyPartialRHS bj n (h j) w
    rw [rpow_neg_sub_one n huj, absPowDeriv_apply, coenergyPartialRHS_apply,
      show invAxisCoenergy bj w = uj from rfl]
    field_simp [huj.ne', hbuj.ne']
  exact (hD_part1.add hD_part2).congr_of_eventuallyEq hD_eq

private lemma permeabilityMatrix_implicitCoenergy_apply_aux {b₁ b₂ : ℝ → ℝ}
    (hb₁ : IsPrincipalBHCurve b₁) (hb₂ : IsPrincipalBHCurve b₂) {n : ℝ} (hn : 0 < n)
    {h : EuclideanSpace ℝ (Fin 2)} (hh : h ≠ 0)
    (hC2 : ContDiffAt ℝ 2 (implicitCoenergy b₁ b₂ n) h)
    (hflux_ev : ∀ᶠ x in nhds h, fluxFromCoenergy (implicitCoenergy b₁ b₂ n) x =
      planarVec
        (coenergyPartialRHS b₁ n (x 0) (implicitCoenergy b₁ b₂ n x) /
          coenergyDiscriminant b₁ b₂ n x (implicitCoenergy b₁ b₂ n x))
        (coenergyPartialRHS b₂ n (x 1) (implicitCoenergy b₁ b₂ n x) /
          coenergyDiscriminant b₁ b₂ n x (implicitCoenergy b₁ b₂ n x)))
    (i j : Fin 2)
    (hd_pow : HasDerivAt (absPow n) (absPowDeriv n (h j)) (h j))
    (hd_deriv : HasDerivAt (absPowDeriv n) (n * (n - 1) * |h j| ^ (n - 2)) (h j)) :
    permeabilityMatrix (implicitCoenergy b₁ b₂ n) h i j =
      explicitPermeabilityEntry b₁ b₂ n h i j := by
  set wStar := implicitCoenergy b₁ b₂ n
  set w := wStar h
  have hw : 0 < w := implicitCoenergy_pos hb₁ hb₂ hn hh
  have hD : 0 < coenergyDiscriminant b₁ b₂ n h w := coenergyDiscriminant_pos hb₁ hb₂ n hh hw
  have hslice0 : coordSlice h j (h j) = h := coordSlice_self h j
  have hslice_lhs : HasDerivAt (fun t ↦ fluxFromCoenergy wStar (coordSlice h j t) i)
      (permeabilityMatrix wStar h i j) (h j) := by
    rw [permeabilityMatrix_apply, permeabilityOp_apply]
    have h1 : HasFDerivAt (fun x ↦ fluxFromCoenergy wStar x i)
        ((planarCoordCLM i).comp (fderiv ℝ (fluxFromCoenergy wStar) h))
        (coordSlice h j (h j)) :=
      hslice0.symm ▸ HasFDerivAt.comp h (planarCoordCLM i).hasFDerivAt
        ((hC2.gradient_right (m := 1) le_rfl).differentiableAt one_ne_zero).hasFDerivAt
    exact (HasFDerivAt.comp_hasDerivAt (h j) h1 (hasDerivAt_coordSlice h j (h j))).congr_deriv rfl
  set bi := if i = 0 then b₁ else b₂
  set bj := if j = 0 then b₁ else b₂
  have hbi : IsPrincipalBHCurve bi := by fin_cases i <;> [exact hb₁; exact hb₂]
  have hbj : IsPrincipalBHCurve bj := by fin_cases j <;> [exact hb₁; exact hb₂]
  set ui := invAxisCoenergy bi w
  set uj := invAxisCoenergy bj w
  have hui : 0 < ui := (invAxisCoenergy_pos_iff hbi).2 hw
  have huj : 0 < uj := (invAxisCoenergy_pos_iff hbj).2 hw
  have hbui : 0 < bi ui := hbi.apply_pos_iff.2 hui
  have hbuj : 0 < bj uj := hbj.apply_pos_iff.2 huj
  set D := coenergyDiscriminant b₁ b₂ n h w
  set Bi := coenergyPartialRHS bi n (h i) w / D
  set Bj := coenergyPartialRHS bj n (h j) w / D
  have hflux_j : fluxFromCoenergy wStar h j = Bj := by
    rw [hflux_ev.self_of_nhds]; dsimp only [Bj, bj, D, w, wStar]; fin_cases j <;> simp
  have hw_slice : HasDerivAt (fun t ↦ wStar (coordSlice h j t)) Bj (h j) := by
    have h1 : HasFDerivAt wStar (InnerProductSpace.toDual ℝ _ (gradient wStar h))
        (coordSlice h j (h j)) :=
      hslice0.symm ▸ (hC2.differentiableAt (by decide)).hasGradientAt.hasFDerivAt
    refine (HasFDerivAt.comp_hasDerivAt (h j) h1 (hasDerivAt_coordSlice h j (h j))).congr_deriv ?_
    change (InnerProductSpace.toDual ℝ _ (gradient wStar h)) (EuclideanSpace.single j 1) = Bj
    rw [InnerProductSpace.toDual_apply_apply, ← hflux_j, fluxFromCoenergy_apply, PiLp.inner_apply,
      Fin.sum_univ_two]
    fin_cases j <;> simp [EuclideanSpace.single]
  have hR_deriv := hasDerivAt_coenergyPartialRHS_coordSlice hb₁ hb₂ hn hh i j hw_slice hd_deriv
  have hD_deriv := hasDerivAt_coenergyDiscriminant_coordSlice hb₁ hb₂ hn hh j hw_slice hd_pow
  have hquot_ev : (fun t ↦ fluxFromCoenergy wStar (coordSlice h j t) i) =ᶠ[nhds (h j)]
      fun t ↦ coenergyPartialRHS bi n (coordSlice h j t i) (wStar (coordSlice h j t)) /
        coenergyDiscriminant b₁ b₂ n (coordSlice h j t) (wStar (coordSlice h j t)) := by
    filter_upwards [(hasDerivAt_coordSlice h j (h j)).continuousAt.eventually
      (hslice0.symm ▸ hflux_ev)] with t ht
    rw [ht]; fin_cases i <;> simp [bi]
  have hquot_deriv :=
    (hR_deriv.fun_div hD_deriv (by rw [hslice0]; exact hD.ne')).congr_of_eventuallyEq hquot_ev
  rw [hslice_lhs.unique hquot_deriv, explicitPermeabilityEntry_apply, hslice0]
  change (((if i = j then 2 * (n - 1) * |h i| ^ (n - 2) / ui ^ n else 0) -
        n / (ui * bi ui) * coenergyPartialRHS bi n (h i) w * Bj) * D -
      coenergyPartialRHS bi n (h i) w *
        (coenergyDiscriminantDerivW b₁ b₂ n h w * Bj +
          n / (uj * bj uj) * coenergyPartialRHS bj n (h j) w)) / D ^ 2 =
    (if i = j then 2 * (n - 1) * |h i| ^ (n - 2) / (D * ui ^ n) else 0) -
      (n / (ui * bi ui) + n / (uj * bj uj) +
        coenergyDiscriminantDerivW b₁ b₂ n h w / D) * Bi * Bj
  dsimp only [Bi, Bj]
  by_cases hij : i = j <;>
    simp only [hij, ↓reduceIte] <;>
    field_simp [hD.ne', hui.ne', huj.ne', hbui.ne', hbuj.ne'] <;> ring

/-- For `2 ≤ n` and any nonzero field `h ≠ 0`, every entry of `permeabilityMatrix` for
`implicitCoenergy b₁ b₂ n` equals the derivative-free closed form `explicitPermeabilityEntry`. -/
theorem permeabilityMatrix_implicitCoenergy_apply {b₁ b₂ : ℝ → ℝ}
    (hb₁ : IsPrincipalBHCurve b₁) (hb₂ : IsPrincipalBHCurve b₂) {n : ℝ} (hn : 2 ≤ n)
    {h : EuclideanSpace ℝ (Fin 2)} (hh : h ≠ 0) (i j : Fin 2) :
    permeabilityMatrix (implicitCoenergy b₁ b₂ n) h i j =
      explicitPermeabilityEntry b₁ b₂ n h i j := by
  have hn1 : 1 < n := lt_of_lt_of_le one_lt_two hn
  have hflux_ev : ∀ᶠ x in nhds h, fluxFromCoenergy (implicitCoenergy b₁ b₂ n) x =
      planarVec
        (coenergyPartialRHS b₁ n (x 0) (implicitCoenergy b₁ b₂ n x) /
          coenergyDiscriminant b₁ b₂ n x (implicitCoenergy b₁ b₂ n x))
        (coenergyPartialRHS b₂ n (x 1) (implicitCoenergy b₁ b₂ n x) /
          coenergyDiscriminant b₁ b₂ n x (implicitCoenergy b₁ b₂ n x)) := by
    filter_upwards [isOpen_compl_singleton.mem_nhds hh] with x hx
    exact fluxFromCoenergy_implicitCoenergy_of_ne_zero hb₁ hb₂ hn1 hx
  exact permeabilityMatrix_implicitCoenergy_apply_aux hb₁ hb₂ (zero_lt_one.trans hn1) hh
    (contDiffAt_two_implicitCoenergy hb₁ hb₂ hn hh) hflux_ev i j
    (hasDerivAt_absPow hn1 _) (hasDerivAt_absPowDeriv hn _)

/-- Away from both principal axes (`h 0 ≠ 0` and `h 1 ≠ 0`), every entry of `permeabilityMatrix`
for `implicitCoenergy b₁ b₂ n` equals `explicitPermeabilityEntry` for all positive exponents
`0 < n`. -/
theorem permeabilityMatrix_implicitCoenergy_apply_of_axes_ne_zero {b₁ b₂ : ℝ → ℝ}
    (hb₁ : IsPrincipalBHCurve b₁) (hb₂ : IsPrincipalBHCurve b₂) {n : ℝ} (hn : 0 < n)
    {h : EuclideanSpace ℝ (Fin 2)} (hh0 : h 0 ≠ 0) (hh1 : h 1 ≠ 0) (i j : Fin 2) :
    permeabilityMatrix (implicitCoenergy b₁ b₂ n) h i j =
      explicitPermeabilityEntry b₁ b₂ n h i j := by
  have hh : h ≠ 0 := fin2_ne_zero_iff'.2 (Or.inl hh0)
  have hopen : IsOpen {x : EuclideanSpace ℝ (Fin 2) | x 0 ≠ 0 ∧ x 1 ≠ 0} :=
    (isOpen_compl_singleton.preimage (planarCoordCLM 0).continuous).inter
      (isOpen_compl_singleton.preimage (planarCoordCLM 1).continuous)
  have hflux_ev : ∀ᶠ x in nhds h, fluxFromCoenergy (implicitCoenergy b₁ b₂ n) x =
      planarVec
        (coenergyPartialRHS b₁ n (x 0) (implicitCoenergy b₁ b₂ n x) /
          coenergyDiscriminant b₁ b₂ n x (implicitCoenergy b₁ b₂ n x))
        (coenergyPartialRHS b₂ n (x 1) (implicitCoenergy b₁ b₂ n x) /
          coenergyDiscriminant b₁ b₂ n x (implicitCoenergy b₁ b₂ n x)) := by
    filter_upwards [hopen.mem_nhds ⟨hh0, hh1⟩] with x hx
    exact fluxFromCoenergy_implicitCoenergy_of_axes_ne_zero hb₁ hb₂ hn hx.1 hx.2
  have hhj : h j ≠ 0 := by fin_cases j <;> [exact hh0; exact hh1]
  exact permeabilityMatrix_implicitCoenergy_apply_aux hb₁ hb₂ hn hh
    ((contDiffAt_top_implicitCoenergy_of_axes_ne_zero hb₁ hb₂ hn hh0 hh1).of_le (by simp))
    hflux_ev i j (hasDerivAt_absPow_of_ne_zero n hhj) (hasDerivAt_absPowDeriv_of_ne_zero n hhj)

private lemma continuousAt_coenergyDiscriminant_pair {b₁ b₂ : ℝ → ℝ}
    (hb₁ : IsPrincipalBHCurve b₁) (hb₂ : IsPrincipalBHCurve b₂) {n : ℝ} (hn : 0 < n)
    {p₀ : EuclideanSpace ℝ (Fin 2) × ℝ} (hp₀ : 0 < p₀.2) :
    ContinuousAt (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦
      coenergyDiscriminant b₁ b₂ n p.1 p.2) p₀ := by
  have hev : (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ coenergyDiscriminant b₁ b₂ n p.1 p.2) =ᶠ[
      nhds p₀] fun p ↦ 2 * ((|p.1 0| / invAxisCoenergy b₁ p.2) ^ n /
          (invAxisCoenergy b₁ p.2 * b₁ (invAxisCoenergy b₁ p.2)) +
        (|p.1 1| / invAxisCoenergy b₂ p.2) ^ n /
          (invAxisCoenergy b₂ p.2 * b₂ (invAxisCoenergy b₂ p.2))) := by
    filter_upwards [continuousAt_snd.eventually (Ioi_mem_nhds hp₀)] with p hp
    exact coenergyDiscriminant_eq_inv_apply hb₁ hb₂ n p.1 hp
  rw [continuousAt_congr hev]
  have hu₁ : 0 < invAxisCoenergy b₁ p₀.2 := (invAxisCoenergy_pos_iff hb₁).2 hp₀
  have hu₂ : 0 < invAxisCoenergy b₂ p₀.2 := (invAxisCoenergy_pos_iff hb₂).2 hp₀
  have hcu₁ : ContinuousAt (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ invAxisCoenergy b₁ p.2) p₀ :=
    (continuous_invAxisCoenergy hb₁).continuousAt.comp continuousAt_snd
  have hcu₂ : ContinuousAt (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ invAxisCoenergy b₂ p.2) p₀ :=
    (continuous_invAxisCoenergy hb₂).continuousAt.comp continuousAt_snd
  have hterm (i : Fin 2) (b : ℝ → ℝ) (hb : IsPrincipalBHCurve b)
      (hcu : ContinuousAt (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ invAxisCoenergy b p.2) p₀)
      (hu : 0 < invAxisCoenergy b p₀.2) :
      ContinuousAt (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ (|p.1 i| / invAxisCoenergy b p.2) ^ n /
        (invAxisCoenergy b p.2 * b (invAxisCoenergy b p.2))) p₀ :=
    (((((planarCoordCLM i).continuous.continuousAt.comp continuousAt_fst).abs).div hcu
      hu.ne').rpow_const (Or.inr hn.le)).div
      (hcu.mul (hb.continuous.continuousAt.comp hcu)) (mul_pos hu (hb.apply_pos_iff.2 hu)).ne'
  exact continuousAt_const.mul ((hterm 0 b₁ hb₁ hcu₁ hu₁).add (hterm 1 b₂ hb₂ hcu₂ hu₂))

private lemma continuousAt_coenergyDiscriminantDerivW_pair {b₁ b₂ : ℝ → ℝ}
    (hb₁ : IsPrincipalBHCurve b₁) (hb₂ : IsPrincipalBHCurve b₂) {n : ℝ} (hn : 0 < n)
    {p₀ : EuclideanSpace ℝ (Fin 2) × ℝ} (hp₀ : 0 < p₀.2) :
    ContinuousAt (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦
      coenergyDiscriminantDerivW b₁ b₂ n p.1 p.2) p₀ := by
  have hu₁ : 0 < invAxisCoenergy b₁ p₀.2 := (invAxisCoenergy_pos_iff hb₁).2 hp₀
  have hu₂ : 0 < invAxisCoenergy b₂ p₀.2 := (invAxisCoenergy_pos_iff hb₂).2 hp₀
  have hcu₁ : ContinuousAt (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ invAxisCoenergy b₁ p.2) p₀ :=
    (continuous_invAxisCoenergy hb₁).continuousAt.comp continuousAt_snd
  have hcu₂ : ContinuousAt (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ invAxisCoenergy b₂ p.2) p₀ :=
    (continuous_invAxisCoenergy hb₂).continuousAt.comp continuousAt_snd
  have hdb₁ : Continuous (deriv b₁) := (contDiff_one_iff_deriv.1 (hb₁.smooth.of_le (by simp))).2
  have hdb₂ : Continuous (deriv b₂) := (contDiff_one_iff_deriv.1 (hb₂.smooth.of_le (by simp))).2
  have hterm (i : Fin 2) (b : ℝ → ℝ) (hb : IsPrincipalBHCurve b) (hdb : Continuous (deriv b))
      (hcu : ContinuousAt (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ invAxisCoenergy b p.2) p₀)
      (hu : 0 < invAxisCoenergy b p₀.2) :
      ContinuousAt (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦
        (|p.1 i| / invAxisCoenergy b p.2) ^ n * ((n + 1) * b (invAxisCoenergy b p.2) +
            invAxisCoenergy b p.2 * deriv b (invAxisCoenergy b p.2)) /
          ((invAxisCoenergy b p.2) ^ 2 * (b (invAxisCoenergy b p.2)) ^ 3)) p₀ := by
    have hp_pow := ((((planarCoordCLM i).continuous.continuousAt.comp continuousAt_fst).abs).div
      hcu hu.ne').rpow_const (Or.inr hn.le)
    have hp_mid := (continuousAt_const (y := n + 1).mul (hb.continuous.continuousAt.comp hcu)).add
      (hcu.mul (hdb.continuousAt.comp hcu))
    have hp_den := (hcu.pow 2).mul ((hb.continuous.continuousAt.comp hcu).pow 3)
    exact (hp_pow.mul hp_mid).div hp_den
      (mul_pos (sq_pos_of_pos hu) (pow_pos (hb.apply_pos_iff.2 hu) 3)).ne'
  exact continuousAt_const.mul ((hterm 0 b₁ hb₁ hdb₁ hcu₁ hu₁).add (hterm 1 b₂ hb₂ hdb₂ hcu₂ hu₂))

private lemma tendsto_atTop_of_deriv_absPowDeriv_mul_sub {n : ℝ} (hn1 : 1 < n) (hn2 : n < 2)
    {f c r : ℝ → ℝ} {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hc : Tendsto c (nhds 0) (nhds c₀)) (hr : Tendsto r (nhds 0) (nhds 0))
    (hf : ∀ t : ℝ, t ≠ 0 → f t = deriv (absPowDeriv n) t * c t - r t) :
    Tendsto f (nhdsWithin 0 {0}ᶜ) atTop := by
  have hmain := (tendsto_deriv_absPowDeriv_nhdsNE_zero hn1 hn2).atTop_mul_pos hc₀
    (hc.mono_left nhdsWithin_le_nhds)
  have hsub1 := tendsto_atTop_add_const_right _ (-1) hmain
  have hr_neg : Tendsto (fun t ↦ -r t) (nhdsWithin 0 {0}ᶜ) (nhds 0) := by
    simpa using hr.neg.mono_left nhdsWithin_le_nhds
  have hr_bd : ∀ᶠ t in nhdsWithin 0 {0}ᶜ, -1 ≤ -r t :=
    (hr_neg.eventually (Ioi_mem_nhds (by norm_num : (-1 : ℝ) < 0))).mono fun _ ht ↦ ht.le
  refine (tendsto_atTop_mono' _ (f₂ := fun t ↦ deriv (absPowDeriv n) t * c t - r t)
    (by filter_upwards [hr_bd] with t ht; linarith) hsub1).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht; exact (hf t ht).symm

/-- For `1 < n < 2` and any nonzero first-axis excitation `h₁ ≠ 0`, the transverse differential
permeability entry `permeabilityMatrix (implicitCoenergy b₁ b₂ n) (planarVec h₁ h₂) 1 1` blows up to
`+∞` as `h₂ → 0` (`h₂ ≠ 0`). -/
theorem tendsto_permeabilityMatrix_one_one_nhdsNE_axis {b₁ b₂ : ℝ → ℝ}
    (hb₁ : IsPrincipalBHCurve b₁) (hb₂ : IsPrincipalBHCurve b₂)
    {n : ℝ} (hn1 : 1 < n) (hn2 : n < 2) {h₁ : ℝ} (hh₁ : h₁ ≠ 0) :
    Tendsto (fun h₂ : ℝ ↦
        permeabilityMatrix (implicitCoenergy b₁ b₂ n) (planarVec h₁ h₂) 1 1)
      (nhdsWithin 0 {0}ᶜ) atTop := by
  have hn0 : 0 < n := zero_lt_one.trans hn1
  set γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun h₂ ↦ planarVec h₁ h₂
  set w : ℝ → ℝ := fun h₂ ↦ implicitCoenergy b₁ b₂ n (γ h₂)
  have hγ_cont : Continuous γ := (contDiff_planarVec_right h₁).continuous
  have hw_cont : Continuous w := (continuous_implicitCoenergy hb₁ hb₂ hn0).comp hγ_cont
  have hw0 : 0 < w 0 := by
    change 0 < implicitCoenergy b₁ b₂ n (planarVec h₁ 0)
    rw [implicitCoenergy_planarVec_zero hb₁ hb₂ hn0 h₁]; exact (axisCoenergy_pos_iff hb₁).2 hh₁
  have hpair_cont : ContinuousAt (fun h₂ ↦ (γ h₂, w h₂)) 0 :=
    hγ_cont.continuousAt.prodMk hw_cont.continuousAt
  set D : ℝ → ℝ := fun h₂ ↦ coenergyDiscriminant b₁ b₂ n (γ h₂) (w h₂)
  set Dw : ℝ → ℝ := fun h₂ ↦ coenergyDiscriminantDerivW b₁ b₂ n (γ h₂) (w h₂)
  set u₂ : ℝ → ℝ := fun h₂ ↦ invAxisCoenergy b₂ (w h₂)
  set B₁ : ℝ → ℝ := fun h₂ ↦ coenergyPartialRHS b₂ n h₂ (w h₂) / D h₂
  have hD0 : 0 < D 0 :=
    coenergyDiscriminant_pos hb₁ hb₂ n (planarVec_ne_zero_iff.2 (Or.inl hh₁)) hw0
  have hu₂0 : 0 < u₂ 0 := (invAxisCoenergy_pos_iff hb₂).2 hw0
  have hD_cont : ContinuousAt D 0 :=
    ContinuousAt.comp (g := fun p ↦ coenergyDiscriminant b₁ b₂ n p.1 p.2)
      (f := fun h₂ ↦ (γ h₂, w h₂))
      (continuousAt_coenergyDiscriminant_pair hb₁ hb₂ hn0 (p₀ := (γ 0, w 0)) hw0) hpair_cont
  have hDw_cont : ContinuousAt Dw 0 :=
    ContinuousAt.comp (g := fun p ↦ coenergyDiscriminantDerivW b₁ b₂ n p.1 p.2)
      (f := fun h₂ ↦ (γ h₂, w h₂))
      (continuousAt_coenergyDiscriminantDerivW_pair hb₁ hb₂ hn0 (p₀ := (γ 0, w 0)) hw0) hpair_cont
  have hu₂_cont : ContinuousAt u₂ 0 := ((continuous_invAxisCoenergy hb₂).comp hw_cont).continuousAt
  have hR_lim : Tendsto (fun h₂ ↦ coenergyPartialRHS b₂ n h₂ (w h₂)) (nhds 0) (nhds 0) := by
    have h0 : Tendsto (absPowDeriv n) (nhds 0) (nhds 0) := by
      simpa [absPowDeriv_zero] using ((continuous_absPowDeriv hn1).continuousAt (x := 0)).tendsto
    have hnum : Tendsto (fun h₂ : ℝ ↦ (2 / n) * absPowDeriv n h₂) (nhds 0) (nhds 0) := by
      simpa only [mul_zero] using (tendsto_const_nhds (x := 2 / n)).mul h0
    have hq := hnum.div (hu₂_cont.rpow_const (Or.inr hn0.le)).tendsto
      (Real.rpow_pos_of_pos hu₂0 n).ne'
    rw [zero_div] at hq
    refine hq.congr fun h₂ ↦ ?_
    dsimp only [Pi.div_apply]
    rw [coenergyPartialRHS_apply, absPowDeriv_apply,
      show invAxisCoenergy b₂ (w h₂) = u₂ h₂ from rfl]
    field_simp [hn0.ne']
  have hB₁_lim : Tendsto B₁ (nhds 0) (nhds 0) := by
    have h := hR_lim.div hD_cont.tendsto hD0.ne'; rwa [zero_div] at h
  set c : ℝ → ℝ := fun h₂ ↦ (2 / n) / (D h₂ * (u₂ h₂) ^ n)
  set r : ℝ → ℝ := fun h₂ ↦
    (n / (u₂ h₂ * b₂ (u₂ h₂)) + n / (u₂ h₂ * b₂ (u₂ h₂)) + Dw h₂ / D h₂) * B₁ h₂ * B₁ h₂
  have hc0_pos : 0 < c 0 :=
    div_pos (div_pos zero_lt_two hn0) (mul_pos hD0 (Real.rpow_pos_of_pos hu₂0 n))
  have hc_cont : ContinuousAt c 0 :=
    continuousAt_const.div (hD_cont.mul (hu₂_cont.rpow_const (Or.inr hn0.le)))
      (mul_pos hD0 (Real.rpow_pos_of_pos hu₂0 n)).ne'
  have hr_tendsto : Tendsto r (nhds 0) (nhds 0) := by
    have hbu_cont : ContinuousAt (fun h₂ ↦ u₂ h₂ * b₂ (u₂ h₂)) 0 :=
      hu₂_cont.mul (hb₂.continuous.continuousAt.comp hu₂_cont)
    have hbu0 : (u₂ 0 * b₂ (u₂ 0)) ≠ 0 := (mul_pos hu₂0 (hb₂.apply_pos_iff.2 hu₂0)).ne'
    have hbr : ContinuousAt
        (fun h₂ ↦ n / (u₂ h₂ * b₂ (u₂ h₂)) + n / (u₂ h₂ * b₂ (u₂ h₂)) + Dw h₂ / D h₂) 0 :=
      ((continuousAt_const.div hbu_cont hbu0).add (continuousAt_const.div hbu_cont hbu0)).add
        (hDw_cont.div hD_cont hD0.ne')
    simpa only [mul_zero] using (hbr.tendsto.mul hB₁_lim).mul hB₁_lim
  refine tendsto_atTop_of_deriv_absPowDeriv_mul_sub hn1 hn2 hc0_pos hc_cont.tendsto
    hr_tendsto fun h₂ hh₂ ↦ ?_
  rw [permeabilityMatrix_implicitCoenergy_apply_of_axes_ne_zero hb₁ hb₂ hn0
      (by simpa using hh₁) (by simpa using hh₂) 1 1, explicitPermeabilityEntry_apply,
    (hasDerivAt_absPowDeriv_of_ne_zero n hh₂).deriv,
    show implicitCoenergy b₁ b₂ n (planarVec h₁ h₂) = w h₂ from rfl,
    show coenergyDiscriminant b₁ b₂ n (planarVec h₁ h₂) (w h₂) = D h₂ from rfl,
    show coenergyDiscriminantDerivW b₁ b₂ n (planarVec h₁ h₂) (w h₂) = Dw h₂ from rfl,
    ite_eq_left_iff.2 fun hne ↦ (hne rfl).elim]
  simp only [Fin.isValue, one_ne_zero, ↓reduceIte, planarVec_apply_one]
  dsimp only [c, r, B₁, u₂]; congr 1; field_simp [hn0.ne']

private lemma implicitCoenergy_swap {b₁ b₂ : ℝ → ℝ}
    (hb₁ : IsPrincipalBHCurve b₁) (hb₂ : IsPrincipalBHCurve b₂) {n : ℝ} (hn : 0 < n)
    (h₁ h₂ : ℝ) :
    implicitCoenergy b₁ b₂ n (planarVec h₁ h₂) = implicitCoenergy b₂ b₁ n (planarVec h₂ h₁) := by
  by_cases hz : h₁ = 0 ∧ h₂ = 0
  · rw [hz.1, hz.2, planarVec_zero_zero, implicitCoenergy_zero, implicitCoenergy_zero]
  · have hne1 : planarVec h₁ h₂ ≠ 0 := by rwa [planarVec_ne_zero_iff, ← not_and_or]
    have hne2 : planarVec h₂ h₁ ≠ 0 := by
      rw [planarVec_ne_zero_iff, or_comm, ← not_and_or]; exact hz
    refine (implicitCoenergy_eq_iff hb₁ hb₂ hn hne1).2 ⟨implicitCoenergy_pos hb₂ hb₁ hn hne2, ?_⟩
    simpa only [coenergyContourLHS_apply, planarVec_apply_zero, planarVec_apply_one, add_comm]
      using coenergyContourLHS_implicitCoenergy hb₂ hb₁ hn hne2

/-- For `1 < n < 2` and any nonzero second-axis excitation `h₂ ≠ 0`, the longitudinal differential
permeability entry `permeabilityMatrix (implicitCoenergy b₁ b₂ n) (planarVec h₁ h₂) 0 0` blows up to
`+∞` as `h₁ → 0` (`h₁ ≠ 0`). -/
theorem tendsto_permeabilityMatrix_zero_zero_nhdsNE_axis {b₁ b₂ : ℝ → ℝ}
    (hb₁ : IsPrincipalBHCurve b₁) (hb₂ : IsPrincipalBHCurve b₂)
    {n : ℝ} (hn1 : 1 < n) (hn2 : n < 2) {h₂ : ℝ} (hh₂ : h₂ ≠ 0) :
    Tendsto (fun h₁ : ℝ ↦
        permeabilityMatrix (implicitCoenergy b₁ b₂ n) (planarVec h₁ h₂) 0 0)
      (nhdsWithin 0 {0}ᶜ) atTop := by
  have hn0 : 0 < n := zero_lt_one.trans hn1
  refine (tendsto_permeabilityMatrix_one_one_nhdsNE_axis hb₂ hb₁ hn1 hn2 hh₂).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h₁ (hh₁ : h₁ ≠ 0)
  rw [permeabilityMatrix_implicitCoenergy_apply_of_axes_ne_zero hb₂ hb₁ hn0
      (by simpa using hh₂) (by simpa using hh₁) 1 1,
    permeabilityMatrix_implicitCoenergy_apply_of_axes_ne_zero hb₁ hb₂ hn0
      (by simpa using hh₁) (by simpa using hh₂) 0 0,
    explicitPermeabilityEntry_apply, explicitPermeabilityEntry_apply,
    ← implicitCoenergy_swap hb₁ hb₂ hn0 h₁ h₂]
  generalize implicitCoenergy b₁ b₂ n (planarVec h₁ h₂) = w_val
  have hD_swap : coenergyDiscriminant b₂ b₁ n (planarVec h₂ h₁) w_val =
      coenergyDiscriminant b₁ b₂ n (planarVec h₁ h₂) w_val := by
    simp only [coenergyDiscriminant_apply, planarVec_apply_zero, planarVec_apply_one]; ring
  have hDw_swap : coenergyDiscriminantDerivW b₂ b₁ n (planarVec h₂ h₁) w_val =
      coenergyDiscriminantDerivW b₁ b₂ n (planarVec h₁ h₂) w_val := by
    simp only [coenergyDiscriminantDerivW_apply, planarVec_apply_zero, planarVec_apply_one]; ring
  rw [ite_eq_left_iff.2 fun hne ↦ (hne rfl).elim, ite_eq_left_iff.2 fun hne ↦ (hne rfl).elim]
  simp only [Fin.isValue, one_ne_zero, ↓reduceIte, planarVec_apply_zero, planarVec_apply_one,
    hD_swap, hDw_swap]

end SecondOrderAndBlowUp

end MagneticAnisotropy

end Papers.arxiv_2311_02380
