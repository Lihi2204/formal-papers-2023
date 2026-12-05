module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph Cho, Katrin Leschke, Yuta Ogata,
   "Periodic discrete Darboux transforms", arXiv:2307.02649 (arXiv:2307.02649v1),
   https://arxiv.org/abs/2307.02649v1, DOI: https://doi.org/10.1016/j.difgeo.2023.102065.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_02649.SmoothMonodromy
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.ODE.Gronwall

/-!
# Arc-Length Polarisations and Smooth Bicycle Correspondences

Smooth arc-length polarisations, the ODE for $\|\hat{x} - x\|^2$ along a Darboux pair,
characterization of trivial Euclidean hyperplane reflections, the smooth bicycle correspondence
criterion, and the arc-length unit circle in $\mathbb{C} \subseteq \mathbb{H}$ under standard Lean
axioms, formalizing the first part of §2.3 of Cho, Leschke, and Ogata, *Periodic discrete Darboux
transforms* (`arXiv:2307.02649v1`, lines 645–715).

## Main declarations

- `IsSmoothArcLengthPolarisedOn`, `IsSmoothArcLengthPolarisedOn.weight_pos`,
  `dualCurveDeriv_of_isSmoothArcLengthPolarisedOn`, `isSmoothArcLengthPolarisedOn_smoothJkCircle`.
- `hasDerivWithinAt_norm_sub_sq_of_arcLength`,
  `hasDerivWithinAt_norm_sub_sq_of_arcLength_ne_zero`,
  `isHyperplaneReflection_of_norm_sub_sq_eq_neg_inv`,
  `neg_param_of_isHyperplaneReflection_smooth`,
  `exists_trivial_smooth_arcLength_darboux_in_pureQuat`,
  `norm_sub_sq_eq_inv_of_smooth_bicycle`, `smooth_bicycle_iff`.
- `smoothComplexCircle`, `hasDerivAt_smoothComplexCircle`, `norm_smoothComplexCircle`,
  `periodic_smoothComplexCircle`, `isSmoothArcLengthPolarisedOn_smoothComplexCircle`.

## Source correspondence

Corresponds to `discreteDarboux.tex` (`arXiv:2307.02649v1`), §2.3:
`\label{subsect:twothree}`, and
`\label{fig:smoothC}` (lines 645–715).

## Formalization Notes

None.
-/

public section
noncomputable section
namespace Papers.arxiv_2307_02649

open Complex Filter MulOpposite Set Topology
open Quaternion (quatI quatJ quatK norm_quatI star_quatI)
open scoped LinearAlgebra.Projectivization OnePoint Quaternion RealInnerProductSpace RightActions

/-! ### 1. Smooth arc-length polarised curves -/

section ArcLengthDefs
variable (I : Set ℝ) (m : ℝ → ℝ) (x : ℝ → ℍ[ℝ])
/-- Smooth arc-length polarised curve $x : (I, m^{-1}\,\mathrm{d}t^2) \to \mathbb{H}$ satisfying
$\|x'(t)\|^2 = m(t)^{-1}$ on $I$ ($q = |\mathrm{d}x|^2$). -/
def IsSmoothArcLengthPolarisedOn : Prop :=
  IsSmoothPolarisedCurveOn I m x ∧ ∀ t ∈ I, ‖derivWithin x I t‖ ^ 2 = (m t)⁻¹
theorem isSmoothArcLengthPolarisedOn_def : IsSmoothArcLengthPolarisedOn I m x ↔
    IsSmoothPolarisedCurveOn I m x ∧ ∀ t ∈ I, ‖derivWithin x I t‖ ^ 2 = (m t)⁻¹ := by rfl
@[simp, grind =] theorem isSmoothArcLengthPolarisedOn_iff : IsSmoothArcLengthPolarisedOn I m x ↔
    IsSmoothPolarisedCurveOn I m x ∧ ∀ t ∈ I, ‖derivWithin x I t‖ ^ 2 = (m t)⁻¹ := by rfl
end ArcLengthDefs

/-- For a smooth arc-length polarised curve on $I$, the weight $m$ is strictly positive on $I$. -/
theorem IsSmoothArcLengthPolarisedOn.weight_pos {I : Set ℝ} {m : ℝ → ℝ} {x : ℝ → ℍ[ℝ]}
    (hx : IsSmoothArcLengthPolarisedOn I m x) {t : ℝ} (ht : t ∈ I) : 0 < m t := by
  obtain ⟨hx_pol, hnorm⟩ := (isSmoothArcLengthPolarisedOn_iff I m x).1 hx
  obtain ⟨-, -, hx'⟩ := (isSmoothPolarisedCurveOn_iff I m x).1 hx_pol
  exact inv_pos.1 ((hnorm t ht) ▸ sq_pos_of_pos (norm_pos_iff.2 (hx' t ht)))

/-- Along an arc-length polarised curve, $(x^d)'(t) = \overline{x'(t)}$ for all $t \in I$. -/
theorem dualCurveDeriv_of_isSmoothArcLengthPolarisedOn {I : Set ℝ} {m : ℝ → ℝ} {x : ℝ → ℍ[ℝ]}
    (hx : IsSmoothArcLengthPolarisedOn I m x) {t : ℝ} (ht : t ∈ I) :
    dualCurveDeriv I m x t = star (derivWithin x I t) := by
  obtain ⟨hx_pol, hnorm⟩ := (isSmoothArcLengthPolarisedOn_iff I m x).1 hx
  obtain ⟨-, hm_ne, -⟩ := (isSmoothPolarisedCurveOn_iff I m x).1 hx_pol
  rw [dualCurveDeriv_def, inv_eq_norm_sq_inv_smul_star, hnorm t ht, smul_smul,
    mul_inv_cancel₀ (inv_ne_zero (hm_ne t ht)), one_smul]

/-- `smoothJkCircle` with $m \equiv 1$ is smooth arc-length polarised on $\mathbb{R}$. -/
theorem isSmoothArcLengthPolarisedOn_smoothJkCircle :
    IsSmoothArcLengthPolarisedOn univ (fun _ ↦ 1) smoothJkCircle := by
  refine (isSmoothArcLengthPolarisedOn_iff _ _ _).2 ⟨isSmoothPolarisedCurveOn_smoothJkCircle,
    fun t _ ↦ ?_⟩
  rw [derivWithin_univ, (hasDerivAt_smoothJkCircle t).deriv, norm_quatOfComplexPair_sq, norm_zero,
    norm_mul, Complex.norm_I, one_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
  norm_num

/-! ### 2. ODE for $\|\hat{x} - x\|^2$, hyperplane reflections, and smooth bicycle theorem -/

/-- Along a smooth Darboux pair $(x, \hat{x})$ with arc-length polarised $x$, $T = \hat{x} - x$
satisfies $(\|T\|^2)' = 2 \langle T, x' \rangle (\mu \|T\|^2 - 1)$. -/
theorem hasDerivWithinAt_norm_sub_sq_of_arcLength {I : Set ℝ} {m : ℝ → ℝ} {μ : ℝ}
    {x xHat : ℝ → ℍ[ℝ]} (hpair : IsSmoothDarbouxPairOn I m μ x xHat)
    (hx_arc : IsSmoothArcLengthPolarisedOn I m x) {t : ℝ} (ht : t ∈ I) :
    HasDerivWithinAt (fun s ↦ ‖xHat s - x s‖ ^ 2)
      (2 * ⟪xHat t - x t, derivWithin x I t⟫ * (μ * ‖xHat t - x t‖ ^ 2 - 1)) I t := by
  obtain ⟨hx_pol, hric, -⟩ := (isSmoothDarbouxPairOn_iff I m μ x xHat).1 hpair
  obtain ⟨hx_diff, -, -⟩ := (isSmoothPolarisedCurveOn_iff I m x).1 hx_pol
  obtain ⟨hxHat_diff, hxHat_eq⟩ := (isSmoothRiccatiOn_iff I m μ x xHat).1 hric
  set T : ℝ → ℍ[ℝ] := fun s ↦ xHat s - x s
  set v : ℍ[ℝ] := derivWithin x I t
  have hT_deriv : HasDerivWithinAt T (μ • (T t * star v * T t) - v) I t := by
    have hsub := (hxHat_diff t ht).hasDerivWithinAt.sub (hx_diff t ht).hasDerivWithinAt
    rwa [hxHat_eq t ht, dualCurveDeriv_of_isSmoothArcLengthPolarisedOn hx_arc ht] at hsub
  have hsq_eq (s : ℝ) : ‖T s‖ ^ 2 = ⟪T s, T s⟫ := (real_inner_self_eq_norm_sq (T s)).symm
  refine ((hT_deriv.inner ℝ hT_deriv).congr (fun s _ ↦ hsq_eq s) (hsq_eq t)).congr_deriv ?_
  set u : ℍ[ℝ] := xHat t - x t
  change ⟪u, μ • (u * star v * u) - v⟫ + ⟪μ • (u * star v * u) - v, u⟫ =
    2 * ⟪u, v⟫ * (μ * ‖u‖ ^ 2 - 1)
  rw [real_inner_comm u (μ • (u * star v * u) - v), ← two_mul, mul_star_mul_self u v,
    inner_sub_right, real_inner_smul_right, inner_sub_right, real_inner_smul_right,
    real_inner_smul_right, real_inner_self_eq_norm_sq]
  ring

/-- Factored ODE $(\|T\|^2)' = 2 \mu \langle T, x' \rangle (\|T\|^2 - \mu^{-1})$ for
$\mu \neq 0$. -/
theorem hasDerivWithinAt_norm_sub_sq_of_arcLength_ne_zero {I : Set ℝ} {m : ℝ → ℝ} {μ : ℝ}
    {x xHat : ℝ → ℍ[ℝ]} (hpair : IsSmoothDarbouxPairOn I m μ x xHat)
    (hx_arc : IsSmoothArcLengthPolarisedOn I m x) (hμ : μ ≠ 0) {t : ℝ} (ht : t ∈ I) :
    HasDerivWithinAt (fun s ↦ ‖xHat s - x s‖ ^ 2)
      (2 * μ * ⟪xHat t - x t, derivWithin x I t⟫ * (‖xHat t - x t‖ ^ 2 - μ⁻¹)) I t := by
  refine (hasDerivWithinAt_norm_sub_sq_of_arcLength hpair hx_arc ht).congr_deriv ?_
  calc 2 * ⟪xHat t - x t, derivWithin x I t⟫ * (μ * ‖xHat t - x t‖ ^ 2 - 1)
      = 2 * ⟪xHat t - x t, derivWithin x I t⟫ * (μ * ‖xHat t - x t‖ ^ 2 - μ * μ⁻¹) := by
          rw [mul_inv_cancel₀ hμ]
    _ = 2 * μ * ⟪xHat t - x t, derivWithin x I t⟫ * (‖xHat t - x t‖ ^ 2 - μ⁻¹) := by ring

private lemma norm_derivWithin_sq_of_arcLength {I : Set ℝ} {m : ℝ → ℝ} {μ : ℝ}
    {x xHat : ℝ → ℍ[ℝ]} (hpair : IsSmoothDarbouxPairOn I m μ x xHat)
    (hx_arc : IsSmoothArcLengthPolarisedOn I m x) {t : ℝ} (ht : t ∈ I) :
    ‖derivWithin xHat I t‖ ^ 2 = μ ^ 2 * ‖xHat t - x t‖ ^ 4 * (m t)⁻¹ := by
  obtain ⟨-, hric, -⟩ := (isSmoothDarbouxPairOn_iff I m μ x xHat).1 hpair
  obtain ⟨-, hxHat_eq⟩ := (isSmoothRiccatiOn_iff I m μ x xHat).1 hric
  obtain ⟨-, hx_norm⟩ := (isSmoothArcLengthPolarisedOn_iff I m x).1 hx_arc
  rw [hxHat_eq t ht, dualCurveDeriv_of_isSmoothArcLengthPolarisedOn hx_arc ht, norm_smul,
    Real.norm_eq_abs, norm_mul, norm_mul, norm_star, mul_pow, mul_pow, mul_pow, sq_abs,
    hx_norm t ht]; ring

private lemma nonempty_of_not_isHyperplaneReflection {I : Set ℝ} {x xHat : ℝ → ℍ[ℝ]}
    (h_nontriv : ¬ IsHyperplaneReflection x xHat I) : I.Nonempty := by
  rcases I.eq_empty_or_nonempty with rfl | hne
  · exact False.elim (h_nontriv (isHyperplaneReflection_iff.2 ⟨1, 0, norm_one, by simp⟩))
  · exact hne

/-- If a smooth Darboux pair $(x, \hat{x})$ on convex $I$ with arc-length polarised $x$ and
$\mu \neq 0$ satisfies $\|\hat{x} - x\|^2 = -\mu^{-1}$ on $I$, then $\hat{x} - x \perp x',
\hat{x}'$, $\hat{x}' = x'$, and $(x, \hat{x})$ is an affine hyperplane reflection on $I$. -/
theorem isHyperplaneReflection_of_norm_sub_sq_eq_neg_inv {I : Set ℝ} {m : ℝ → ℝ} {μ : ℝ}
    {x xHat : ℝ → ℍ[ℝ]} (hs : Convex ℝ I) (hu : UniqueDiffOn ℝ I)
    (hpair : IsSmoothDarbouxPairOn I m μ x xHat) (hx_arc : IsSmoothArcLengthPolarisedOn I m x)
    (hμ : μ ≠ 0) (hnorm : ∀ t ∈ I, ‖xHat t - x t‖ ^ 2 = -μ⁻¹) :
    (∀ t ∈ I, ⟪xHat t - x t, derivWithin x I t⟫ = 0) ∧
      (∀ t ∈ I, ⟪xHat t - x t, derivWithin xHat I t⟫ = 0) ∧
      (∀ t ∈ I, derivWithin xHat I t = derivWithin x I t) ∧
      IsHyperplaneReflection x xHat I := by
  obtain ⟨hx_pol, hric, -⟩ := (isSmoothDarbouxPairOn_iff I m μ x xHat).1 hpair
  obtain ⟨hx_diff, -, -⟩ := (isSmoothPolarisedCurveOn_iff I m x).1 hx_pol
  obtain ⟨hxHat_diff, hxHat_eq⟩ := (isSmoothRiccatiOn_iff I m μ x xHat).1 hric
  have horth_x (t : ℝ) (ht : t ∈ I) : ⟪xHat t - x t, derivWithin x I t⟫ = 0 := by
    have hd0 : HasDerivWithinAt (fun s ↦ ‖xHat s - x s‖ ^ 2) 0 I t :=
      (hasDerivWithinAt_const t I (-μ⁻¹)).congr (fun s hsI ↦ hnorm s hsI) (hnorm t ht)
    have heq : 2 * ⟪xHat t - x t, derivWithin x I t⟫ * (μ * ‖xHat t - x t‖ ^ 2 - 1) = 0 :=
      ((hasDerivWithinAt_norm_sub_sq_of_arcLength hpair hx_arc ht).derivWithin
        (hu t ht)).symm.trans (hd0.derivWithin (hu t ht))
    rw [hnorm t ht, mul_neg, mul_inv_cancel₀ hμ] at heq; linarith
  have hderiv_eq (t : ℝ) (ht : t ∈ I) : derivWithin xHat I t = derivWithin x I t := by
    rw [hxHat_eq t ht, dualCurveDeriv_of_isSmoothArcLengthPolarisedOn hx_arc ht,
      mul_star_mul_self (xHat t - x t) (derivWithin x I t), horth_x t ht, hnorm t ht]
    simp [smul_smul, mul_inv_cancel₀ hμ]
  refine ⟨horth_x, fun t ht ↦ hderiv_eq t ht ▸ horth_x t ht, hderiv_eq, ?_⟩
  rcases I.eq_empty_or_nonempty with rfl | ⟨t₀, ht₀⟩
  · exact isHyperplaneReflection_iff.2 ⟨1, 0, norm_one, by simp⟩
  · set T : ℝ → ℍ[ℝ] := fun s ↦ xHat s - x s
    have hT_d (t : ℝ) (ht : t ∈ I) : HasDerivWithinAt T 0 I t :=
      ((hxHat_diff t ht).hasDerivWithinAt.sub (hx_diff t ht).hasDerivWithinAt).congr_deriv
        (sub_eq_zero.2 (hderiv_eq t ht))
    have hT_const (t : ℝ) (ht : t ∈ I) : T t = T t₀ :=
      Convex.is_const_of_fderivWithin_eq_zero hs (fun s hsI ↦ (hT_d s hsI).differentiableWithinAt)
        (fun s hsI ↦ ((hT_d s hsI).hasFDerivWithinAt.fderivWithin (hu s hsI)).trans
          (ContinuousLinearMap.ext fun _ ↦ by simp)) ht ht₀
    have hT₀_pos : 0 < ‖T t₀‖ := norm_pos_iff.2 (sub_ne_zero.2 (hpair.ne ht₀))
    set u : ℍ[ℝ] := ‖T t₀‖⁻¹ • T t₀
    have hu_norm : ‖u‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hT₀_pos), inv_mul_cancel₀ hT₀_pos.ne']
    have hg_d (t : ℝ) (ht : t ∈ I) : HasDerivWithinAt (fun s ↦ ⟪x s, u⟫) 0 I t := by
      refine ((hx_diff t ht).hasDerivWithinAt.inner ℝ (hasDerivWithinAt_const t I u)).congr_deriv ?_
      rw [inner_zero_right, zero_add, show u = ‖T t₀‖⁻¹ • T t by rw [hT_const t ht],
        real_inner_smul_right, real_inner_comm (T t), horth_x t ht, mul_zero]
    have hg_const (t : ℝ) (ht : t ∈ I) : ⟪x t, u⟫ = ⟪x t₀, u⟫ :=
      Convex.is_const_of_fderivWithin_eq_zero hs (fun s hsI ↦ (hg_d s hsI).differentiableWithinAt)
        (fun s hsI ↦ ((hg_d s hsI).hasFDerivWithinAt.fderivWithin (hu s hsI)).trans
          (ContinuousLinearMap.ext fun _ ↦ by simp)) ht ht₀
    refine isHyperplaneReflection_iff.2 ⟨u, ⟪x t₀, u⟫ + ‖T t₀‖ / 2, hu_norm, fun t ht ↦ ?_⟩
    rw [show 2 * (⟪x t, u⟫ - (⟪x t₀, u⟫ + ‖T t₀‖ / 2)) = -‖T t₀‖ by rw [hg_const t ht]; ring,
      neg_smul, sub_neg_eq_add, smul_smul, mul_inv_cancel₀ hT₀_pos.ne', one_smul,
      ← hT_const t ht, add_sub_cancel]

/-- Conversely, any smooth Darboux pair $(x, \hat{x})$ on a nonempty set $I$ with `UniqueDiffOn`
and arc-length polarised $x$ that is an affine hyperplane reflection satisfies $\mu < 0$,
$\|\hat{x} - x\|^2 = -\mu^{-1}$ on $I$, and `IsSmoothArcLengthPolarisedOn I m xHat`. -/
theorem neg_param_of_isHyperplaneReflection_smooth {I : Set ℝ} {m : ℝ → ℝ} {μ : ℝ}
    {x xHat : ℝ → ℍ[ℝ]} (hu : UniqueDiffOn ℝ I) {t₀ : ℝ} (ht₀ : t₀ ∈ I)
    (hpair : IsSmoothDarbouxPairOn I m μ x xHat) (hx_arc : IsSmoothArcLengthPolarisedOn I m x)
    (hrefl : IsHyperplaneReflection x xHat I) :
    μ < 0 ∧ (∀ t ∈ I, ‖xHat t - x t‖ ^ 2 = -μ⁻¹) ∧ IsSmoothArcLengthPolarisedOn I m xHat := by
  obtain ⟨u, h, hu_norm, hS⟩ := isHyperplaneReflection_iff.1 hrefl
  obtain ⟨hx_pol, hric, -⟩ := (isSmoothDarbouxPairOn_iff I m μ x xHat).1 hpair
  obtain ⟨hx_diff, hm_ne, -⟩ := (isSmoothPolarisedCurveOn_iff I m x).1 hx_pol
  obtain ⟨hxHat_diff, hxHat_eq⟩ := (isSmoothRiccatiOn_iff I m μ x xHat).1 hric
  obtain ⟨-, hx_norm⟩ := (isSmoothArcLengthPolarisedOn_iff I m x).1 hx_arc
  have hxHat_deriv (t : ℝ) (ht : t ∈ I) :
      derivWithin xHat I t = derivWithin x I t - (2 * ⟪derivWithin x I t, u⟫) • u := by
    have hin : HasDerivWithinAt (fun s ↦ ⟪x s, u⟫ - h) ⟪derivWithin x I t, u⟫ I t := by
      simpa using ((hx_diff t ht).hasDerivWithinAt.inner ℝ
        (hasDerivWithinAt_const t I u)).sub_const h
    exact (((hx_diff t ht).hasDerivWithinAt.sub ((hin.const_mul 2).smul_const u)).congr
      (fun s hsI ↦ hS s hsI) (hS t ht)).derivWithin (hu t ht)
  have hxHat_norm_sq (t : ℝ) (ht : t ∈ I) : ‖derivWithin xHat I t‖ ^ 2 = (m t)⁻¹ := by
    rw [hxHat_deriv t ht, norm_sub_sq_real, real_inner_smul_right, norm_smul, hu_norm,
      Real.norm_eq_abs, mul_one, sq_abs, ← hx_norm t ht]; ring
  have hxHat_arc : IsSmoothArcLengthPolarisedOn I m xHat :=
    (isSmoothArcLengthPolarisedOn_iff I m xHat).2
      ⟨(isSmoothPolarisedCurveOn_iff I m xHat).2 ⟨hxHat_diff, hm_ne, fun t ht h0 ↦ by
          have h1 := hxHat_norm_sq t ht; rw [h0, norm_zero, zero_pow two_ne_zero] at h1
          exact inv_ne_zero (hm_ne t ht) h1.symm⟩, hxHat_norm_sq⟩
  have hprod (t : ℝ) (ht : t ∈ I) : μ * ‖xHat t - x t‖ ^ 2 = -1 := by
    set c : ℝ := ⟪x t, u⟫ - h; set v : ℍ[ℝ] := derivWithin x I t
    have hT : xHat t - x t = (-(2 * c)) • u := by rw [hS t ht]; module
    have hT_sq : ‖xHat t - x t‖ ^ 2 = 4 * c ^ 2 := by
      rw [hT, norm_smul, Real.norm_eq_abs, abs_neg, hu_norm, mul_one, sq_abs]; ring
    have huvu : u * star v * u = -derivWithin xHat I t := by
      rw [mul_star_mul_self u v, hu_norm, one_pow, one_smul, real_inner_comm v u, hxHat_deriv t ht,
        neg_sub]
    have hric_t := hxHat_eq t ht
    rw [dualCurveDeriv_of_isSmoothArcLengthPolarisedOn hx_arc ht, hT, Algebra.mul_smul_comm,
      Algebra.smul_mul_assoc, Algebra.smul_mul_assoc, smul_smul, smul_smul,
      show μ * -(2 * c) * -(2 * c) = μ * (4 * c ^ 2) by ring, ← hT_sq, huvu, smul_neg,
      ← neg_smul] at hric_t
    have hw_ne : derivWithin xHat I t ≠ 0 :=
      ((isSmoothPolarisedCurveOn_iff I m xHat).1 hxHat_arc.1).2.2 t ht
    linarith [smul_left_injective ℝ hw_ne ((one_smul ℝ (derivWithin xHat I t)).trans hric_t)]
  have hT₀_sq_pos : 0 < ‖xHat t₀ - x t₀‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.2 (sub_ne_zero.2 (hpair.ne ht₀)))
  have hμ_neg : μ < 0 := by nlinarith [hprod t₀ ht₀]
  exact ⟨hμ_neg, fun t ht ↦ mul_left_cancel₀ hμ_neg.ne
    (by rw [hprod t ht, mul_neg, mul_inv_cancel₀ hμ_neg.ne]), hxHat_arc⟩

/-- Concrete $3$-space witness: `smoothJkCircle` and its translate
`smoothJkCircle · + quatI` in $\mathrm{Im}\,\mathbb{H}$ are both arc-length polarised ($m \equiv
1$), form a smooth Darboux pair with $\mu = -1$, and are related by a hyperplane reflection, while
$\|\hat{x} - x\|^2 = 1 \neq \mu^{-1} = -1$. -/
theorem exists_trivial_smooth_arcLength_darboux_in_pureQuat :
    let x := smoothJkCircle
    let xHat := fun t ↦ smoothJkCircle t + quatI
    (∀ t : ℝ, x t ∈ pureQuat) ∧ (∀ t : ℝ, xHat t ∈ pureQuat) ∧
      IsSmoothArcLengthPolarisedOn univ (fun _ ↦ 1) x ∧
      IsSmoothArcLengthPolarisedOn univ (fun _ ↦ 1) xHat ∧
      IsSmoothDarbouxPairOn univ (fun _ ↦ 1) (-1) x xHat ∧
      IsHyperplaneReflection x xHat univ ∧
      ∀ t : ℝ, ‖xHat t - x t‖ ^ 2 ≠ (-1 : ℝ)⁻¹ := by
  dsimp only
  set x := smoothJkCircle
  set xHat : ℝ → ℍ[ℝ] := fun t ↦ smoothJkCircle t + quatI
  have hx_pure (t : ℝ) : x t ∈ pureQuat := jkPlane_le_pureQuat (smoothJkCircle_mem_jkPlane t)
  have hrefl : IsHyperplaneReflection x xHat univ := by
    refine isHyperplaneReflection_iff.2 ⟨quatI, 1 / 2, norm_quatI, fun t _ ↦ ?_⟩
    obtain ⟨hre, himI⟩ := (mem_jkPlane_iff (x t)).1 (smoothJkCircle_mem_jkPlane t)
    have hin : ⟪x t, quatI⟫ = 0 := by rw [inner_eq_re_mul_star, star_quatI]; simp [hre, himI]
    rw [hin]; dsimp only [xHat, x]; norm_num [sub_neg_eq_add]
  have hxHat_d (t : ℝ) : HasDerivAt xHat (deriv x t) t := by
    simpa [xHat, x, (hasDerivAt_smoothJkCircle t).deriv] using
      (hasDerivAt_smoothJkCircle t).add_const quatI
  have hpair : IsSmoothDarbouxPairOn univ (fun _ ↦ 1) (-1) x xHat := by
    refine (isSmoothDarbouxPairOn_iff _ _ _ _ _).2 ⟨isSmoothPolarisedCurveOn_smoothJkCircle,
      (isSmoothRiccatiOn_iff _ _ _ _ _).2
        ⟨differentiableOn_univ.2 fun t ↦ (hxHat_d t).differentiableAt, fun t _ ↦ ?_⟩,
      fun t _ ↦ by simp [xHat, x, quatI_ne_zero]⟩
    rw [dualCurveDeriv_of_isSmoothArcLengthPolarisedOn isSmoothArcLengthPolarisedOn_smoothJkCircle
      (mem_univ t), derivWithin_univ, derivWithin_univ, (hxHat_d t).deriv]
    have hv_orth : ⟪quatI, deriv x t⟫ = 0 := by
      rw [show x = smoothJkCircle from rfl, (hasDerivAt_smoothJkCircle t).deriv,
        inner_eq_re_mul_star]; simp
    simp only [xHat, x, add_sub_cancel_left]
    rw [mul_star_mul_self quatI (deriv smoothJkCircle t), hv_orth, norm_quatI]; simp
  obtain ⟨-, -, hxHat_arc⟩ := neg_param_of_isHyperplaneReflection_smooth uniqueDiffOn_univ
    (mem_univ 0) hpair isSmoothArcLengthPolarisedOn_smoothJkCircle hrefl
  exact ⟨hx_pure, fun t ↦ Submodule.add_mem pureQuat (hx_pure t) quatI_mem_pureQuat,
    isSmoothArcLengthPolarisedOn_smoothJkCircle, hxHat_arc, hpair, hrefl,
    fun t ↦ by dsimp only [xHat, x]; rw [add_sub_cancel_left, norm_quatI]; norm_num⟩

/-- Forward implication of the smooth bicycle lemma: if $(x, \hat{x})$ is a non-trivial smooth
Darboux pair on convex $I$ and both $x$ and $\hat{x}$ are arc-length polarised, then $\mu > 0$ and
$\|\hat{x} - x\|^2 = \mu^{-1}$ identically on $I$. -/
theorem norm_sub_sq_eq_inv_of_smooth_bicycle {I : Set ℝ} {m : ℝ → ℝ} {μ : ℝ}
    {x xHat : ℝ → ℍ[ℝ]} (hs : Convex ℝ I) (hu : UniqueDiffOn ℝ I)
    (hpair : IsSmoothDarbouxPairOn I m μ x xHat) (hx_arc : IsSmoothArcLengthPolarisedOn I m x)
    (h_nontriv : ¬ IsHyperplaneReflection x xHat I)
    (hxHat_arc : IsSmoothArcLengthPolarisedOn I m xHat) :
    0 < μ ∧ ∀ t ∈ I, ‖xHat t - x t‖ ^ 2 = μ⁻¹ := by
  obtain ⟨t₁, ht₁⟩ := nonempty_of_not_isHyperplaneReflection h_nontriv
  obtain ⟨hx_pol, -⟩ := (isSmoothArcLengthPolarisedOn_iff I m x).1 hx_arc
  obtain ⟨-, hm_ne, -⟩ := (isSmoothPolarisedCurveOn_iff I m x).1 hx_pol
  obtain ⟨-, hxHat_norm⟩ := (isSmoothArcLengthPolarisedOn_iff I m xHat).1 hxHat_arc
  have hsq_one (t : ℝ) (ht : t ∈ I) : (μ * ‖xHat t - x t‖ ^ 2) ^ 2 = 1 := by
    have h1 := (hxHat_norm t ht).symm.trans (norm_derivWithin_sq_of_arcLength hpair hx_arc ht)
    have h2 : 1 = μ ^ 2 * ‖xHat t - x t‖ ^ 4 :=
      mul_right_cancel₀ (inv_ne_zero (hm_ne t ht)) (by rw [one_mul]; exact h1)
    linear_combination -h2
  have hμ_ne : μ ≠ 0 := fun h0 ↦ by
    have h := hsq_one t₁ ht₁; simp [h0] at h
  have hμ_pos : 0 < μ := by
    by_contra hle
    have hμ_neg : μ < 0 := lt_of_le_of_ne (not_lt.1 hle) hμ_ne
    have hneg_inv (t : ℝ) (ht : t ∈ I) : ‖xHat t - x t‖ ^ 2 = -μ⁻¹ := by
      have hpos : 0 < ‖xHat t - x t‖ ^ 2 :=
        sq_pos_of_pos (norm_pos_iff.2 (sub_ne_zero.2 (hpair.ne ht)))
      rcases sq_eq_one_iff.1 (hsq_one t ht) with h1 | h1
      · exfalso; nlinarith
      · exact mul_left_cancel₀ hμ_ne (by rw [h1, mul_neg, mul_inv_cancel₀ hμ_ne])
    exact h_nontriv
      (isHyperplaneReflection_of_norm_sub_sq_eq_neg_inv hs hu hpair hx_arc hμ_ne hneg_inv).2.2.2
  refine ⟨hμ_pos, fun t ht ↦ ?_⟩
  have hpos : 0 < ‖xHat t - x t‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.2 (sub_ne_zero.2 (hpair.ne ht)))
  rcases sq_eq_one_iff.1 (hsq_one t ht) with h1 | h1
  · exact mul_left_cancel₀ hμ_ne (by rw [h1, mul_inv_cancel₀ hμ_ne])
  · exfalso; nlinarith

/-- Smooth bicycle correspondence characterization: for a non-trivial
smooth Darboux pair $(x, \hat{x})$ on convex $I$ with continuous $m$ and arc-length polarised $x$,
$\hat{x}$ is arc-length polarised iff $\|\hat{x}(t_0) - x(t_0)\|^2 = \mu^{-1} > 0$ for some
$t_0 \in I$. -/
theorem smooth_bicycle_iff {I : Set ℝ} {m : ℝ → ℝ} {μ : ℝ} {x xHat : ℝ → ℍ[ℝ]}
    (hs : Convex ℝ I) (hu : UniqueDiffOn ℝ I) (hm_cont : ContinuousOn m I)
    (hpair : IsSmoothDarbouxPairOn I m μ x xHat) (hx_arc : IsSmoothArcLengthPolarisedOn I m x)
    (h_nontriv : ¬ IsHyperplaneReflection x xHat I) :
    IsSmoothArcLengthPolarisedOn I m xHat ↔
      ∃ t₀ ∈ I, ‖xHat t₀ - x t₀‖ ^ 2 = μ⁻¹ ∧ 0 < μ⁻¹ := by
  refine ⟨fun hxHat_arc ↦ ?_, fun ⟨t₀, ht₀, hT₀, hμ_inv_pos⟩ ↦ ?_⟩
  · obtain ⟨t₀, ht₀⟩ := nonempty_of_not_isHyperplaneReflection h_nontriv
    obtain ⟨hμ_pos, hnorm⟩ :=
      norm_sub_sq_eq_inv_of_smooth_bicycle hs hu hpair hx_arc h_nontriv hxHat_arc
    exact ⟨t₀, ht₀, hnorm t₀ ht₀, inv_pos.2 hμ_pos⟩
  · have hμ_pos : 0 < μ := inv_pos.1 hμ_inv_pos
    have hμ_ne : μ ≠ 0 := hμ_pos.ne'
    obtain ⟨hx_pol, hric, -⟩ := (isSmoothDarbouxPairOn_iff I m μ x xHat).1 hpair
    obtain ⟨hx_diff, hm_ne, -⟩ := (isSmoothPolarisedCurveOn_iff I m x).1 hx_pol
    obtain ⟨hxHat_diff, -⟩ := (isSmoothRiccatiOn_iff I m μ x xHat).1 hric
    obtain ⟨-, hx_norm⟩ := (isSmoothArcLengthPolarisedOn_iff I m x).1 hx_arc
    have hconst (t : ℝ) (ht : t ∈ I) : ‖xHat t - x t‖ ^ 2 = μ⁻¹ := by
      set a : ℝ := min t₀ t; set b : ℝ := max t₀ t
      have hsub : Icc a b ⊆ I :=
        hs.ordConnected.out (min_rec' (· ∈ I) ht₀ ht) (max_rec' (· ∈ I) ht₀ ht)
      set f : ℝ → ℝ := fun s ↦ μ * ‖xHat s - x s‖ ^ 2 - 1
      set f' : ℝ → ℝ := fun s ↦ 2 * μ * ⟪xHat s - x s, derivWithin x I s⟫ * f s
      set g : ℝ → ℝ := fun s ↦ |2 * μ| * ‖xHat s - x s‖ * Real.sqrt (m s)⁻¹
      have hg_cont : ContinuousOn g I :=
        ((continuousOn_const.mul (hxHat_diff.continuousOn.sub hx_diff.continuousOn).norm).mul
          (Real.continuous_sqrt.comp_continuousOn (hm_cont.inv₀ hm_ne)))
      obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn (hg_cont.mono hsub)
      have hf_d (u : ℝ) (hu_ab : u ∈ Icc a b) : HasDerivWithinAt f (f' u) (Icc a b) u :=
        ((((hasDerivWithinAt_norm_sub_sq_of_arcLength hpair hx_arc
          (hsub hu_ab)).const_mul μ).sub_const 1).mono hsub).congr_deriv
          (by dsimp only [f, f']; ring)
      have hf_bd (u : ℝ) (hu_ab : u ∈ Icc a b) : ‖f' u‖ ≤ K * ‖f u‖ := by
        have h_v : ‖derivWithin x I u‖ = Real.sqrt (m u)⁻¹ := by
          rw [← hx_norm u (hsub hu_ab), Real.sqrt_sq (norm_nonneg _)]
        have hcs : |⟪xHat u - x u, derivWithin x I u⟫| ≤ ‖xHat u - x u‖ * Real.sqrt (m u)⁻¹ :=
          h_v ▸ abs_real_inner_le_norm _ _
        have hg_le : g u ≤ K := (Real.le_norm_self (g u)).trans (hK u hu_ab)
        calc ‖f' u‖ = (|2 * μ| * |⟪xHat u - x u, derivWithin x I u⟫|) * ‖f u‖ := by
              simp only [f', Real.norm_eq_abs, abs_mul, mul_assoc]
          _ ≤ g u * ‖f u‖ := mul_le_mul_of_nonneg_right
              (by
                dsimp only [g]; rw [mul_assoc]
                exact mul_le_mul_of_nonneg_left hcs (abs_nonneg _))
              (norm_nonneg _)
          _ ≤ K * ‖f u‖ := mul_le_mul_of_nonneg_right hg_le (norm_nonneg _)
      have hft : f t = 0 := TauCeti.eq_zero_of_norm_deriv_le_mul_norm_self_of_mem_Icc hf_d hf_bd
        ⟨min_le_left t₀ t, le_max_left t₀ t⟩ (by simp [f, hT₀, mul_inv_cancel₀ hμ_ne]) t
        ⟨min_le_right t₀ t, le_max_right t₀ t⟩
      exact mul_left_cancel₀ hμ_ne (by rw [sub_eq_zero.1 hft, mul_inv_cancel₀ hμ_ne])
    refine (isSmoothArcLengthPolarisedOn_iff I m xHat).2
      ⟨((isSmoothDarbouxPairOn_iff I m μ xHat x).1 (hpair.symm hμ_ne)).1, fun t ht ↦ ?_⟩
    have h4 : ‖xHat t - x t‖ ^ 4 = (μ⁻¹) ^ 2 := by
      rw [show ‖xHat t - x t‖ ^ 4 = (‖xHat t - x t‖ ^ 2) ^ 2 by ring, hconst t ht]
    rw [norm_derivWithin_sq_of_arcLength hpair hx_arc ht, h4]; field_simp [hμ_ne]

/-! ### 3. Smooth circletons, initial-value parametrisation, and $\ell$-fold resonance spectrum -/

/-- Arc-length parametrised unit circle $x(t) = e^{\mathbf{i} t}$ in $\mathbb{C} \subseteq
\mathbb{H}$. -/
def smoothComplexCircle (t : ℝ) : ℍ[ℝ] := complexToQuat (Complex.exp (Complex.I * (t : ℂ)))
theorem smoothComplexCircle_def (t : ℝ) :
    smoothComplexCircle t = complexToQuat (Complex.exp (Complex.I * (t : ℂ))) := by rfl

/-- `smoothComplexCircle` has derivative $\mathbf{i} e^{\mathbf{i} t}$ everywhere on
$\mathbb{R}$. -/
theorem hasDerivAt_smoothComplexCircle (t : ℝ) :
    HasDerivAt smoothComplexCircle
      (complexToQuat (Complex.I * Complex.exp (Complex.I * (t : ℂ)))) t :=
  hasDerivAt_complexToQuat (hasDerivAt_cexp_const_mul Complex.I t)

/-- `smoothComplexCircle` has unit Euclidean norm everywhere. -/
@[simp] theorem norm_smoothComplexCircle (t : ℝ) : ‖smoothComplexCircle t‖ = 1 := by
  rw [smoothComplexCircle_def, norm_complexToQuat, mul_comm]; exact Complex.norm_exp_ofReal_mul_I t

/-- `smoothComplexCircle` is $2\pi$-periodic. -/
theorem periodic_smoothComplexCircle : Function.Periodic smoothComplexCircle (2 * Real.pi) :=
  fun t ↦ by
    simp only [smoothComplexCircle_def, Complex.ofReal_add, Complex.ofReal_mul,
      Complex.ofReal_ofNat]
    rw [show Complex.I * ((t : ℂ) + 2 * ↑Real.pi) = Complex.I * (t : ℂ) + 2 * ↑Real.pi * Complex.I
      by ring, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

/-- `smoothComplexCircle` with $m \equiv 1$ is smooth arc-length polarised on $\mathbb{R}$. -/
theorem isSmoothArcLengthPolarisedOn_smoothComplexCircle :
    IsSmoothArcLengthPolarisedOn univ (fun _ ↦ 1) smoothComplexCircle := by
  have hnorm_d (t : ℝ) : ‖derivWithin smoothComplexCircle univ t‖ = 1 := by
    rw [derivWithin_univ, (hasDerivAt_smoothComplexCircle t).deriv, norm_complexToQuat, norm_mul,
      Complex.norm_I, one_mul, mul_comm]; exact Complex.norm_exp_ofReal_mul_I t
  exact (isSmoothArcLengthPolarisedOn_iff _ _ _).2 ⟨(isSmoothPolarisedCurveOn_iff _ _ _).2
    ⟨differentiableOn_univ.2 fun t ↦ (hasDerivAt_smoothComplexCircle t).differentiableAt,
      fun _ _ ↦ one_ne_zero, fun t _ ↦ norm_ne_zero_iff.1 (by rw [hnorm_d t]; exact one_ne_zero)⟩,
    fun t _ ↦ by rw [hnorm_d t]; norm_num⟩

end Papers.arxiv_2307_02649
