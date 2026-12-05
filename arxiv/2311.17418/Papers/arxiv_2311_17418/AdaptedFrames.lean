module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zehra İşbilir, Bahar Doğan Yazıcı, Mehmet
   Güner, "Hyperbolic Spinor Representations of Non-Null Framed Curves", arXiv:2311.17418 (v1),
   https://arxiv.org/abs/2311.17418. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_17418.FramedCurves
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Adapted Frames and Classical Curvature/Torsion for Non-Null Framed Curves

Formalization of Subsections 3.1 and 3.2 of Zehra İşbilir, Bahar Doğan Yazıcı, and Mehmet Güner,
*Hyperbolic Spinor Representations of Non-Null Framed Curves* (`arXiv:2311.17418v1`), under standard
Lean axioms.

## Main declarations

- **Spacelike adapted frames (Section 3.1)**: `spacelikeAdaptedNu1`, `spacelikeAdaptedNu2`,
  `spacelikeAdapted_nu1_inv`, `spacelikeAdapted_nu2_inv`, `spacelikeMu_spacelikeAdapted`,
  `spacelikeAlpha_spacelikeAdapted`, `spacelikeDelta_spacelikeAdaptedNu1`,
  `isSpacelikeFramedCurveOn_spacelikeAdapted`, `spacelikeBishopL2`, `spacelikeBishopL3`,
  `hasSpacelikeFrenetOn_spacelikeAdapted`, `hasSpacelikeFrenetOn_spacelikeBishop`,
  `hasSpacelikeFrenetOn_spacelikeAdapted_frenet`, `abs_p_eq_signedNorm_deriv_spacelikeMu`,
  `spacelikeP_eq_signedNorm_deriv_spacelikeMu`, jet identities (`spacelikeFramed_deriv_deriv_eq`,
  `spacelikeFramed_deriv_deriv_deriv_eq`, `spacelikeFramed_cross_deriv_deriv_deriv_eq`,
  `spacelikeFramed_det_jets_eq`), `lorentzCurvature_spacelike_adapted`,
  `lorentzTorsion_spacelike_adapted`, and `prop1_printed_kappa_counterexample`.
- **Timelike adapted frames (Section 3.2)**: `timelikeAdaptedNu1`, `timelikeAdaptedNu2`,
  `timelikeAdapted_nu1_inv`, `timelikeAdapted_nu2_inv`, `timelikeMu_timelikeAdapted`,
  `timelikeAlpha_timelikeAdapted`, `isTimelikeFramedCurveOn_timelikeAdapted`,
  `timelikeBishopL2`, `timelikeBishopL3`, `hasTimelikeFrenetOn_timelikeAdapted`,
  `hasTimelikeFrenetOn_timelikeBishop`, `hasTimelikeFrenetOn_timelikeAdapted_frenet`,
  `abs_p_eq_signedNorm_deriv_timelikeMu`, `timelikeP_eq_signedNorm_deriv_timelikeMu`,
  jet identities (`timelikeFramed_deriv_deriv_eq`, `timelikeFramed_deriv_deriv_deriv_eq`,
  `timelikeFramed_cross_deriv_deriv_deriv_eq`, `timelikeFramed_det_jets_eq`),
  `lorentzCurvature_timelike_adapted`, `lorentzTorsion_timelike_adapted`, and
  `prop2_printed_torsion_counterexample`.

## Source correspondence

- `sn-article.tex` (`arXiv:2311.17418v1`):
  - Section 3.1 (lines 388–515): `spacelikeAdaptedNu1`, `spacelikeAdaptedNu2`,
    `spacelikeBishopL2`, `spacelikeBishopL3`, Eqs. (14)–(20), and Proposition 1.
  - Section 3.2 (lines 517–632): `timelikeAdaptedNu1`, `timelikeAdaptedNu2`,
    `timelikeBishopL2`, `timelikeBishopL3`, Eqs. (21)–(23), and Proposition 2.

## Mathematical notes

1. Section 3.1, Proposition 1 (lines 491, 504, 509): `κ(s) = δ(s) p(s) / α(s)` (and
   `δ(s) p(s) / |α(s)|` in the proof) omits absolute values and carries a spurious `δ(s)` factor,
   while line 504 has `γ'(s) × γ''(s) = -δ(s) α(s)^2 p(s) ν̆₂(s)` instead of
   `α(s)^2 p(s) ν̆₂(s)` since `μ × ν̆₁ = -δ ν̆₂`; the sharp curvature is `|p(s)| / |α(s)|`
   (`prop1_printed_kappa_counterexample`).
2. Section 3.2, Proposition 2 (lines 608, 621–622, 626, 630): `μ × ν̆₁ = -ν̆₂` yields
   `γ'(s) × γ''(s) = -(α(s)^2 p(s)) ν̆₂(s)` and `det(γ', γ'', γ''') = -(α(s)^3 p(s)^2 q(s))`,
   so the sharp curvature and torsion are `|p(s)| / |α(s)|` and `-q(s) / α(s)` rather than
   `p(s) / α(s)` and `q(s) / α(s)` (`prop2_printed_torsion_counterexample`).
-/

@[expose] public section

open PseudoEuclidean

namespace Papers.arxiv_2311_17418

/-! ### 1. Adapted Frames for Spacelike Framed Curves and Regular Curvature/Torsion -/

section SpacelikeAdapted

/-- Hyperbolically rotated first normal vector `ν̆₁(s) = cosh(Θ s) • ν₁(s) - sinh(Θ s) • ν₂(s)`. -/
noncomputable def spacelikeAdaptedNu1 (ν₁ ν₂ : ℝ → Fin 3 → ℝ) (Θ : ℝ → ℝ) (s : ℝ) : Fin 3 → ℝ :=
  Real.cosh (Θ s) • ν₁ s - Real.sinh (Θ s) • ν₂ s

lemma spacelikeAdaptedNu1_def (ν₁ ν₂ : ℝ → Fin 3 → ℝ) (Θ : ℝ → ℝ) (s : ℝ) :
    spacelikeAdaptedNu1 ν₁ ν₂ Θ s = Real.cosh (Θ s) • ν₁ s - Real.sinh (Θ s) • ν₂ s := rfl

@[simp, grind =]
lemma spacelikeAdaptedNu1_apply (ν₁ ν₂ : ℝ → Fin 3 → ℝ) (Θ : ℝ → ℝ) (s : ℝ) :
    spacelikeAdaptedNu1 ν₁ ν₂ Θ s = Real.cosh (Θ s) • ν₁ s - Real.sinh (Θ s) • ν₂ s := rfl

/-- Hyperbolically rotated second normal vector
`ν̆₂(s) = -sinh(Θ s) • ν₁(s) + cosh(Θ s) • ν₂(s)`. -/
noncomputable def spacelikeAdaptedNu2 (ν₁ ν₂ : ℝ → Fin 3 → ℝ) (Θ : ℝ → ℝ) (s : ℝ) : Fin 3 → ℝ :=
  -Real.sinh (Θ s) • ν₁ s + Real.cosh (Θ s) • ν₂ s

lemma spacelikeAdaptedNu2_def (ν₁ ν₂ : ℝ → Fin 3 → ℝ) (Θ : ℝ → ℝ) (s : ℝ) :
    spacelikeAdaptedNu2 ν₁ ν₂ Θ s = -Real.sinh (Θ s) • ν₁ s + Real.cosh (Θ s) • ν₂ s := rfl

@[simp, grind =]
lemma spacelikeAdaptedNu2_apply (ν₁ ν₂ : ℝ → Fin 3 → ℝ) (Θ : ℝ → ℝ) (s : ℝ) :
    spacelikeAdaptedNu2 ν₁ ν₂ Θ s = -Real.sinh (Θ s) • ν₁ s + Real.cosh (Θ s) • ν₂ s := rfl

/-- Inverse hyperbolic rotation recovering `ν₁(s)` from `(ν̆₁(s), ν̆₂(s))`. -/
theorem spacelikeAdapted_nu1_inv (ν₁ ν₂ : ℝ → Fin 3 → ℝ) (Θ : ℝ → ℝ) (s : ℝ) :
    Real.cosh (Θ s) • spacelikeAdaptedNu1 ν₁ ν₂ Θ s +
      Real.sinh (Θ s) • spacelikeAdaptedNu2 ν₁ ν₂ Θ s = ν₁ s := by
  ext i
  simp only [spacelikeAdaptedNu1_apply, spacelikeAdaptedNu2_apply, Pi.add_apply, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul]
  linear_combination ν₁ s i * Real.cosh_sq_sub_sinh_sq (Θ s)

/-- Inverse hyperbolic rotation recovering `ν₂(s)` from `(ν̆₁(s), ν̆₂(s))`. -/
theorem spacelikeAdapted_nu2_inv (ν₁ ν₂ : ℝ → Fin 3 → ℝ) (Θ : ℝ → ℝ) (s : ℝ) :
    Real.sinh (Θ s) • spacelikeAdaptedNu1 ν₁ ν₂ Θ s +
      Real.cosh (Θ s) • spacelikeAdaptedNu2 ν₁ ν₂ Θ s = ν₂ s := by
  ext i
  simp only [spacelikeAdaptedNu1_apply, spacelikeAdaptedNu2_apply, Pi.add_apply, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul]
  linear_combination ν₂ s i * Real.cosh_sq_sub_sinh_sq (Θ s)

/-- Hyperbolic rotation preserves the generalized tangent vector `μ(s)`. -/
theorem spacelikeMu_spacelikeAdapted (ν₁ ν₂ : ℝ → Fin 3 → ℝ) (Θ : ℝ → ℝ) (s : ℝ) :
    spacelikeMu (spacelikeAdaptedNu1 ν₁ ν₂ Θ) (spacelikeAdaptedNu2 ν₁ ν₂ Θ) s =
      spacelikeMu ν₁ ν₂ s := by
  rw [spacelikeMu_apply, spacelikeAdaptedNu1_apply, spacelikeAdaptedNu2_apply, sub_eq_add_neg,
    ← neg_smul, lorentzCross_rot2]
  have h : Real.cosh (Θ s) * Real.cosh (Θ s) - -Real.sinh (Θ s) * -Real.sinh (Θ s) = 1 := by
    linear_combination Real.cosh_sq_sub_sinh_sq (Θ s)
  rw [h, one_smul]; rfl

/-- Hyperbolic rotation preserves `spacelikeAlpha`. -/
theorem spacelikeAlpha_spacelikeAdapted (γ ν₁ ν₂ : ℝ → Fin 3 → ℝ) (Θ : ℝ → ℝ) (s : ℝ) :
    spacelikeAlpha γ (spacelikeAdaptedNu1 ν₁ ν₂ Θ) (spacelikeAdaptedNu2 ν₁ ν₂ Θ) s =
      spacelikeAlpha γ ν₁ ν₂ s := by
  simp only [spacelikeAlpha_apply, spacelikeMu_spacelikeAdapted]

/-- Hyperbolic rotation preserves `spacelikeDelta` along a spacelike framed curve. -/
theorem spacelikeDelta_spacelikeAdaptedNu1 {I : Set ℝ} {γ ν₁ ν₂ : ℝ → Fin 3 → ℝ}
    (hγ : IsSpacelikeFramedCurveOn I γ ν₁ ν₂) (Θ : ℝ → ℝ) {s : ℝ} (hs : s ∈ I) :
    spacelikeDelta (spacelikeAdaptedNu1 ν₁ ν₂ Θ) s = spacelikeDelta ν₁ s := by
  rw [spacelikeDelta_apply, spacelikeAdaptedNu1_apply, sub_eq_add_neg, ← neg_smul,
    signedInner_linComb2 _ _ (hγ.signedInner_nu1_nu2 hs), hγ.signedInner_nu2_self hs,
    ← spacelikeDelta_apply]
  linear_combination spacelikeDelta ν₁ s * Real.cosh_sq_sub_sinh_sq (Θ s)

/-- Hyperbolic rotation by a differentiable angle `Θ` yields a spacelike framed curve on `I`. -/
theorem isSpacelikeFramedCurveOn_spacelikeAdapted {I : Set ℝ} {γ ν₁ ν₂ : ℝ → Fin 3 → ℝ}
    (hγ : IsSpacelikeFramedCurveOn I γ ν₁ ν₂) {Θ : ℝ → ℝ}
    (hΘ : ∀ s ∈ I, DifferentiableAt ℝ Θ s) :
    IsSpacelikeFramedCurveOn I γ (spacelikeAdaptedNu1 ν₁ ν₂ Θ)
      (spacelikeAdaptedNu2 ν₁ ν₂ Θ) := by
  intro s hs
  have hc : HasDerivAt (fun r ↦ Real.cosh (Θ r)) (Real.sinh (Θ s) * deriv Θ s) s :=
    (Real.hasDerivAt_cosh (Θ s)).comp s (hΘ s hs).hasDerivAt
  have hs' : HasDerivAt (fun r ↦ Real.sinh (Θ r)) (Real.cosh (Θ s) * deriv Θ s) s :=
    (Real.hasDerivAt_sinh (Θ s)).comp s (hΘ s hs).hasDerivAt
  have hd1 := (hasDerivAt_smul_vec hc (hγ.differentiableAt_nu1 hs).hasDerivAt).sub
    (hasDerivAt_smul_vec hs' (hγ.differentiableAt_nu2 hs).hasDerivAt)
  have hd2 := (hasDerivAt_smul_vec hs'.fun_neg (hγ.differentiableAt_nu1 hs).hasDerivAt).add
    (hasDerivAt_smul_vec hc (hγ.differentiableAt_nu2 hs).hasDerivAt)
  have h11 := spacelikeDelta_spacelikeAdaptedNu1 hγ Θ hs
  have h22 : signedInner (singleTimelikeSign 0) (spacelikeAdaptedNu2 ν₁ ν₂ Θ s)
      (spacelikeAdaptedNu2 ν₁ ν₂ Θ s) = -spacelikeDelta ν₁ s := by
    rw [spacelikeAdaptedNu2_apply, signedInner_linComb2 _ _ (hγ.signedInner_nu1_nu2 hs),
      hγ.signedInner_nu2_self hs, ← spacelikeDelta_apply]
    linear_combination -spacelikeDelta ν₁ s * Real.cosh_sq_sub_sinh_sq (Θ s)
  have h12 : signedInner (singleTimelikeSign 0) (spacelikeAdaptedNu1 ν₁ ν₂ Θ s)
      (spacelikeAdaptedNu2 ν₁ ν₂ Θ s) = 0 := by
    rw [spacelikeAdaptedNu1_apply, spacelikeAdaptedNu2_apply, sub_eq_add_neg, ← neg_smul,
      signedInner_linComb2 _ _ (hγ.signedInner_nu1_nu2 hs), hγ.signedInner_nu2_self hs,
      ← spacelikeDelta_apply]
    ring
  refine ⟨hγ.differentiableAt_curve hs, hd1.differentiableAt, hd2.differentiableAt, ?_, h12, ?_, ?_⟩
  · rw [spacelikeDelta_apply] at h11
    rcases hγ.spacelikeDelta_eq_one_or_neg_one hs with hδ | hδ
    · exact Or.inl ⟨by rw [h11, hδ], by rw [h22, hδ]⟩
    · exact Or.inr ⟨by rw [h11, hδ], by rw [h22, hδ, neg_neg]⟩
  · simp only [spacelikeAdaptedNu1_apply, signedInner_sub_right, signedInner_smul_right,
      hγ.signedInner_deriv_nu1 hs, hγ.signedInner_deriv_nu2 hs, mul_zero, sub_zero]
  · simp only [spacelikeAdaptedNu2_apply, signedInner_add_right, signedInner_smul_right,
      hγ.signedInner_deriv_nu1 hs, hγ.signedInner_deriv_nu2 hs, mul_zero, add_zero]

/-- Bishop-type second curvature `l̆₂(s) = cosh(Θ s) l₂(s) - sinh(Θ s) l₃(s)`. -/
noncomputable def spacelikeBishopL2 (l₂ l₃ Θ : ℝ → ℝ) (s : ℝ) : ℝ :=
  Real.cosh (Θ s) * l₂ s - Real.sinh (Θ s) * l₃ s

lemma spacelikeBishopL2_def (l₂ l₃ Θ : ℝ → ℝ) (s : ℝ) :
    spacelikeBishopL2 l₂ l₃ Θ s = Real.cosh (Θ s) * l₂ s - Real.sinh (Θ s) * l₃ s := rfl

@[simp, grind =]
lemma spacelikeBishopL2_apply (l₂ l₃ Θ : ℝ → ℝ) (s : ℝ) :
    spacelikeBishopL2 l₂ l₃ Θ s = Real.cosh (Θ s) * l₂ s - Real.sinh (Θ s) * l₃ s := rfl

/-- Bishop-type third curvature `l̆₃(s) = -sinh(Θ s) l₂(s) + cosh(Θ s) l₃(s)`. -/
noncomputable def spacelikeBishopL3 (l₂ l₃ Θ : ℝ → ℝ) (s : ℝ) : ℝ :=
  -Real.sinh (Θ s) * l₂ s + Real.cosh (Θ s) * l₃ s

lemma spacelikeBishopL3_def (l₂ l₃ Θ : ℝ → ℝ) (s : ℝ) :
    spacelikeBishopL3 l₂ l₃ Θ s = -Real.sinh (Θ s) * l₂ s + Real.cosh (Θ s) * l₃ s := rfl

@[simp, grind =]
lemma spacelikeBishopL3_apply (l₂ l₃ Θ : ℝ → ℝ) (s : ℝ) :
    spacelikeBishopL3 l₂ l₃ Θ s = -Real.sinh (Θ s) * l₂ s + Real.cosh (Θ s) * l₃ s := rfl

/-- Inverse formula recovering `l₂(s)` from `spacelikeBishopL2` and `spacelikeBishopL3`. -/
theorem spacelikeBishopL2_inv (l₂ l₃ Θ : ℝ → ℝ) (s : ℝ) :
    Real.cosh (Θ s) * spacelikeBishopL2 l₂ l₃ Θ s +
      Real.sinh (Θ s) * spacelikeBishopL3 l₂ l₃ Θ s = l₂ s := by
  simp only [spacelikeBishopL2_apply, spacelikeBishopL3_apply]
  linear_combination l₂ s * Real.cosh_sq_sub_sinh_sq (Θ s)

/-- Inverse formula recovering `l₃(s)` from `spacelikeBishopL2` and `spacelikeBishopL3`. -/
theorem spacelikeBishopL3_inv (l₂ l₃ Θ : ℝ → ℝ) (s : ℝ) :
    Real.sinh (Θ s) * spacelikeBishopL2 l₂ l₃ Θ s +
      Real.cosh (Θ s) * spacelikeBishopL3 l₂ l₃ Θ s = l₃ s := by
  simp only [spacelikeBishopL2_apply, spacelikeBishopL3_apply]
  linear_combination l₃ s * Real.cosh_sq_sub_sinh_sq (Θ s)

/-- Derivative formula for `spacelikeAdaptedNu1` expressed in the original frame `(ν₁, ν₂, μ)`. -/
theorem hasDerivAt_spacelikeAdaptedNu1 {ν₁ ν₂ : ℝ → Fin 3 → ℝ} {l₁ l₂ l₃ Θ : ℝ → ℝ}
    {Θ' s : ℝ} (hΘ : HasDerivAt Θ Θ' s)
    (h1 : HasDerivAt ν₁ (l₂ s • spacelikeMu ν₁ ν₂ s + l₁ s • ν₂ s) s)
    (h2 : HasDerivAt ν₂ (l₃ s • spacelikeMu ν₁ ν₂ s + l₁ s • ν₁ s) s) :
    HasDerivAt (spacelikeAdaptedNu1 ν₁ ν₂ Θ)
      (((Θ' - l₁ s) * Real.sinh (Θ s)) • ν₁ s + ((-Θ' + l₁ s) * Real.cosh (Θ s)) • ν₂ s +
        spacelikeBishopL2 l₂ l₃ Θ s • spacelikeMu ν₁ ν₂ s) s := by
  have hc : HasDerivAt (fun r ↦ Real.cosh (Θ r)) (Real.sinh (Θ s) * Θ') s :=
    (Real.hasDerivAt_cosh (Θ s)).comp s hΘ
  have hs' : HasDerivAt (fun r ↦ Real.sinh (Θ r)) (Real.cosh (Θ s) * Θ') s :=
    (Real.hasDerivAt_sinh (Θ s)).comp s hΘ
  refine ((hasDerivAt_smul_vec hc h1).sub (hasDerivAt_smul_vec hs' h2)).congr_deriv ?_
  simp only [spacelikeBishopL2_apply]; module

/-- Derivative formula for `spacelikeAdaptedNu2` expressed in the original frame `(ν₁, ν₂, μ)`. -/
theorem hasDerivAt_spacelikeAdaptedNu2 {ν₁ ν₂ : ℝ → Fin 3 → ℝ} {l₁ l₂ l₃ Θ : ℝ → ℝ}
    {Θ' s : ℝ} (hΘ : HasDerivAt Θ Θ' s)
    (h1 : HasDerivAt ν₁ (l₂ s • spacelikeMu ν₁ ν₂ s + l₁ s • ν₂ s) s)
    (h2 : HasDerivAt ν₂ (l₃ s • spacelikeMu ν₁ ν₂ s + l₁ s • ν₁ s) s) :
    HasDerivAt (spacelikeAdaptedNu2 ν₁ ν₂ Θ)
      (((-Θ' + l₁ s) * Real.cosh (Θ s)) • ν₁ s + ((Θ' - l₁ s) * Real.sinh (Θ s)) • ν₂ s +
        spacelikeBishopL3 l₂ l₃ Θ s • spacelikeMu ν₁ ν₂ s) s := by
  have hc : HasDerivAt (fun r ↦ Real.cosh (Θ r)) (Real.sinh (Θ s) * Θ') s :=
    (Real.hasDerivAt_cosh (Θ s)).comp s hΘ
  have hs' : HasDerivAt (fun r ↦ Real.sinh (Θ r)) (Real.cosh (Θ s) * Θ') s :=
    (Real.hasDerivAt_sinh (Θ s)).comp s hΘ
  refine ((hasDerivAt_smul_vec hs'.fun_neg h1).add (hasDerivAt_smul_vec hc h2)).congr_deriv ?_
  simp only [spacelikeBishopL3_apply]; module

/-- General Frenet-type equations for the hyperbolically rotated spacelike frame `(ν̆₁, ν̆₂)`. -/
theorem hasSpacelikeFrenetOn_spacelikeAdapted {I : Set ℝ} {γ ν₁ ν₂ : ℝ → Fin 3 → ℝ}
    {l₁ l₂ l₃ Θ : ℝ → ℝ} (hγ : IsSpacelikeFramedCurveOn I γ ν₁ ν₂)
    (hf : HasSpacelikeFrenetOn I ν₁ ν₂ l₁ l₂ l₃) (hΘ : ∀ s ∈ I, DifferentiableAt ℝ Θ s) :
    HasSpacelikeFrenetOn I (spacelikeAdaptedNu1 ν₁ ν₂ Θ) (spacelikeAdaptedNu2 ν₁ ν₂ Θ)
      (fun s ↦ -deriv Θ s + l₁ s) (spacelikeBishopL2 l₂ l₃ Θ) (spacelikeBishopL3 l₂ l₃ Θ) := by
  intro s hs
  obtain ⟨hm, h1, h2⟩ := hf s hs
  have hd1 := hasDerivAt_spacelikeAdaptedNu1 (hΘ s hs).hasDerivAt h1 h2
  have hd2 := hasDerivAt_spacelikeAdaptedNu2 (hΘ s hs).hasDerivAt h1 h2
  have hmu_eq : spacelikeMu (spacelikeAdaptedNu1 ν₁ ν₂ Θ) (spacelikeAdaptedNu2 ν₁ ν₂ Θ) =
      spacelikeMu ν₁ ν₂ := funext (spacelikeMu_spacelikeAdapted ν₁ ν₂ Θ)
  have hδ := spacelikeDelta_spacelikeAdaptedNu1 hγ Θ hs
  refine ⟨?_, ?_, ?_⟩
  · rw [hmu_eq, hδ]; refine hm.congr_deriv ?_
    ext i; simp only [spacelikeAdaptedNu1_apply, spacelikeAdaptedNu2_apply,
      spacelikeBishopL2_apply, spacelikeBishopL3_apply, Pi.add_apply, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul]
    linear_combination (spacelikeDelta ν₁ s * l₂ s * ν₁ s i -
      spacelikeDelta ν₁ s * l₃ s * ν₂ s i) * Real.cosh_sq_sub_sinh_sq (Θ s)
  · rw [hmu_eq]; refine hd1.congr_deriv ?_; simp only [spacelikeAdaptedNu2_apply]; module
  · rw [hmu_eq]; refine hd2.congr_deriv ?_; simp only [spacelikeAdaptedNu1_apply]; module

/-- Bishop-type adapted frame equations along a spacelike framed curve when `Θ'(s) = l₁(s)`. -/
theorem hasSpacelikeFrenetOn_spacelikeBishop {I : Set ℝ} {γ ν₁ ν₂ : ℝ → Fin 3 → ℝ}
    {l₁ l₂ l₃ Θ : ℝ → ℝ} (hγ : IsSpacelikeFramedCurveOn I γ ν₁ ν₂)
    (hf : HasSpacelikeFrenetOn I ν₁ ν₂ l₁ l₂ l₃) (hΘ : ∀ s ∈ I, HasDerivAt Θ (l₁ s) s) :
    HasSpacelikeFrenetOn I (spacelikeAdaptedNu1 ν₁ ν₂ Θ) (spacelikeAdaptedNu2 ν₁ ν₂ Θ)
      0 (spacelikeBishopL2 l₂ l₃ Θ) (spacelikeBishopL3 l₂ l₃ Θ) := by
  have hgen := hasSpacelikeFrenetOn_spacelikeAdapted hγ hf (fun s hs ↦ (hΘ s hs).differentiableAt)
  intro s hs
  have hzero : -deriv Θ s + l₁ s = 0 := by rw [(hΘ s hs).deriv]; ring
  simpa only [Pi.zero_apply, hzero] using hgen s hs

/-- Frenet--Serret-type adapted frame equations along a spacelike framed curve when
`l₂(s) = p(s) cosh(Θ s)` and `l₃(s) = p(s) sinh(Θ s)`. -/
theorem hasSpacelikeFrenetOn_spacelikeAdapted_frenet {I : Set ℝ} {γ ν₁ ν₂ : ℝ → Fin 3 → ℝ}
    {l₁ l₂ l₃ Θ p q : ℝ → ℝ} (hγ : IsSpacelikeFramedCurveOn I γ ν₁ ν₂)
    (hf : HasSpacelikeFrenetOn I ν₁ ν₂ l₁ l₂ l₃) (hΘ : ∀ s ∈ I, DifferentiableAt ℝ Θ s)
    (hl2 : ∀ s ∈ I, l₂ s = p s * Real.cosh (Θ s))
    (hl3 : ∀ s ∈ I, l₃ s = p s * Real.sinh (Θ s))
    (hq : ∀ s ∈ I, q s = -deriv Θ s + l₁ s) :
    HasSpacelikeFrenetOn I (spacelikeAdaptedNu1 ν₁ ν₂ Θ) (spacelikeAdaptedNu2 ν₁ ν₂ Θ) q p 0 := by
  have hgen := hasSpacelikeFrenetOn_spacelikeAdapted hγ hf hΘ
  intro s hs
  have hbl2 : spacelikeBishopL2 l₂ l₃ Θ s = p s := by
    rw [spacelikeBishopL2_apply, hl2 s hs, hl3 s hs]
    linear_combination p s * Real.cosh_sq_sub_sinh_sq (Θ s)
  have hbl3 : spacelikeBishopL3 l₂ l₃ Θ s = 0 := by
    rw [spacelikeBishopL3_apply, hl2 s hs, hl3 s hs]; ring
  simpa only [Pi.zero_apply, ← hq s hs, hbl2, hbl3] using hgen s hs

/-- Magnitude identity `|p(s)| = ‖μ'(s)‖` for the Frenet--Serret-type adapted spacelike frame. -/
theorem abs_p_eq_signedNorm_deriv_spacelikeMu {I : Set ℝ} {γ ν₁ ν₂ : ℝ → Fin 3 → ℝ}
    {q p : ℝ → ℝ} {s : ℝ} (hγ : IsSpacelikeFramedCurveOn I γ ν₁ ν₂)
    (hf : HasSpacelikeFrenetOn I ν₁ ν₂ q p 0) (hs : s ∈ I) :
    |p s| = signedNorm (singleTimelikeSign 0) (deriv (spacelikeMu ν₁ ν₂) s) := by
  have hm := (hf s hs).1.deriv
  simp only [Pi.zero_apply, mul_zero, zero_smul, add_zero] at hm
  rw [hm, signedNorm_smul, hγ.signedNorm_nu1 hs, mul_one, abs_neg, abs_mul]
  rcases hγ.spacelikeDelta_eq_one_or_neg_one hs with h1 | h1 <;> rw [h1] <;> simp

/-- Positivity specialization `p(s) = ‖μ'(s)‖` when `0 ≤ p(s)`. -/
theorem spacelikeP_eq_signedNorm_deriv_spacelikeMu {I : Set ℝ} {γ ν₁ ν₂ : ℝ → Fin 3 → ℝ}
    {q p : ℝ → ℝ} {s : ℝ} (hγ : IsSpacelikeFramedCurveOn I γ ν₁ ν₂)
    (hf : HasSpacelikeFrenetOn I ν₁ ν₂ q p 0) (hs : s ∈ I) (hp : 0 ≤ p s) :
    p s = signedNorm (singleTimelikeSign 0) (deriv (spacelikeMu ν₁ ν₂) s) := by
  rw [← abs_of_nonneg hp, abs_p_eq_signedNorm_deriv_spacelikeMu hγ hf hs]

/-- Second-derivative jet `γ''(s) = α'(s) μ(s) - δ(s) α(s) p(s) ν₁(s)` for a spacelike framed
curve in Frenet--Serret adapted form. -/
theorem spacelikeFramed_deriv_deriv_eq {I : Set ℝ} {γ ν₁ ν₂ : ℝ → Fin 3 → ℝ} {q p : ℝ → ℝ}
    {s : ℝ} (hI : I ∈ nhds s) (hγ : IsSpacelikeFramedCurveOn I γ ν₁ ν₂)
    (hf : HasSpacelikeFrenetOn I ν₁ ν₂ q p 0)
    (hα : DifferentiableAt ℝ (spacelikeAlpha γ ν₁ ν₂) s) :
    deriv (deriv γ) s =
      deriv (spacelikeAlpha γ ν₁ ν₂) s • spacelikeMu ν₁ ν₂ s -
        (spacelikeDelta ν₁ s * spacelikeAlpha γ ν₁ ν₂ s * p s) • ν₁ s := by
  have hs := mem_of_mem_nhds hI
  have hm := (hf s hs).1
  simp only [Pi.zero_apply, mul_zero, zero_smul, add_zero] at hm
  have heq := framed_deriv_deriv_eq (c := fun r ↦ -spacelikeDelta ν₁ r) hI
    (fun r hr ↦ hγ.deriv_curve_eq hr) (by simpa only [neg_mul, neg_smul] using hm) hα
  rw [heq]; module

/-- Third-derivative jet `γ'''(s)` for a spacelike framed curve in Frenet--Serret adapted form. -/
theorem spacelikeFramed_deriv_deriv_deriv_eq {I : Set ℝ} {γ ν₁ ν₂ : ℝ → Fin 3 → ℝ}
    {q p : ℝ → ℝ} {s : ℝ} (hI : I ∈ nhds s) (hγ : IsSpacelikeFramedCurveOn I γ ν₁ ν₂)
    (hf : HasSpacelikeFrenetOn I ν₁ ν₂ q p 0)
    (hα_all : ∀ r ∈ I, DifferentiableAt ℝ (spacelikeAlpha γ ν₁ ν₂) r)
    (hα' : DifferentiableAt ℝ (deriv (spacelikeAlpha γ ν₁ ν₂)) s)
    (hp : DifferentiableAt ℝ p s) :
    deriv (deriv (deriv γ)) s =
      (deriv (deriv (spacelikeAlpha γ ν₁ ν₂)) s -
          spacelikeDelta ν₁ s * spacelikeAlpha γ ν₁ ν₂ s * p s ^ 2) • spacelikeMu ν₁ ν₂ s -
        (spacelikeDelta ν₁ s *
          (2 * deriv (spacelikeAlpha γ ν₁ ν₂) s * p s +
            spacelikeAlpha γ ν₁ ν₂ s * deriv p s)) • ν₁ s -
        (spacelikeDelta ν₁ s * spacelikeAlpha γ ν₁ ν₂ s * p s * q s) • ν₂ s := by
  have hs := mem_of_mem_nhds hI
  have hδ_cont : ContinuousAt (spacelikeDelta ν₁) s := by
    have hd1 := (hγ.differentiableAt_nu1 hs).hasDerivAt
    exact (hasDerivAt_signedInner (singleTimelikeSign 0) hd1 hd1).continuousAt
  have hδ_ev : ∀ᶠ r in nhds s, -spacelikeDelta ν₁ r = -spacelikeDelta ν₁ s := by
    have hmem := eventuallyEq_sign_of_continuousAt hs hδ_cont
      (fun r hr ↦ hγ.spacelikeDelta_eq_one_or_neg_one hr)
    rw [nhdsWithin_eq_nhds.mpr hI] at hmem
    exact hmem.mono fun r hr ↦ by rw [hr]
  have heq := framed_deriv_deriv_deriv_eq (c := fun r ↦ -spacelikeDelta ν₁ r) hI
    (fun r hr ↦ hγ.deriv_curve_eq hr) (fun r hr ↦ by
      have hm := (hf r hr).1
      simp only [Pi.zero_apply, mul_zero, zero_smul, add_zero] at hm
      simpa only [neg_mul, neg_smul] using hm)
    (hf s hs).2.1 hδ_ev hα_all hα' hp
  rw [heq]; module

/-- Speed norm `‖γ'(s)‖ = |α(s)|` for a spacelike framed curve. -/
theorem spacelikeFramed_signedNorm_deriv_eq {I : Set ℝ} {γ ν₁ ν₂ : ℝ → Fin 3 → ℝ} {s : ℝ}
    (hγ : IsSpacelikeFramedCurveOn I γ ν₁ ν₂) (hs : s ∈ I) :
    signedNorm (singleTimelikeSign 0) (deriv γ s) = |spacelikeAlpha γ ν₁ ν₂ s| := by
  rw [hγ.deriv_curve_eq hs, signedNorm_smul, hγ.signedNorm_mu hs, mul_one]

/-- Cross product jet `γ'(s) ×ₗ γ''(s) = (α(s)^2 p(s)) • ν₂(s)` for a spacelike framed curve in
Frenet--Serret adapted form. -/
theorem spacelikeFramed_cross_deriv_deriv_deriv_eq {I : Set ℝ} {γ ν₁ ν₂ : ℝ → Fin 3 → ℝ}
    {q p : ℝ → ℝ} {s : ℝ} (hI : I ∈ nhds s) (hγ : IsSpacelikeFramedCurveOn I γ ν₁ ν₂)
    (hf : HasSpacelikeFrenetOn I ν₁ ν₂ q p 0)
    (hα : DifferentiableAt ℝ (spacelikeAlpha γ ν₁ ν₂) s) :
    -signedCross3 (singleTimelikeSign 0) (deriv γ s) (deriv (deriv γ) s) =
      (spacelikeAlpha γ ν₁ ν₂ s ^ 2 * p s) • ν₂ s := by
  have hs := mem_of_mem_nhds hI
  rw [hγ.deriv_curve_eq hs, spacelikeFramed_deriv_deriv_eq hI hγ hf hα, lorentzCross_sub_right,
    lorentzCross_smul_left, lorentzCross_smul_left, lorentzCross_smul_right,
    lorentzCross_smul_right, signedCross3_self, neg_zero, smul_zero, smul_zero, zero_sub,
    hγ.cross_mu_nu1 hs, smul_smul, smul_smul]
  ext i; simp only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
  linear_combination (spacelikeAlpha γ ν₁ ν₂ s ^ 2 * p s * ν₂ s i) * hγ.spacelikeDelta_sq hs

/-- Determinant jet `det(γ'(s), γ''(s), γ'''(s)) = α(s)^3 p(s)^2 q(s)` for a spacelike framed
curve in Frenet--Serret adapted form. -/
theorem spacelikeFramed_det_jets_eq {I : Set ℝ} {γ ν₁ ν₂ : ℝ → Fin 3 → ℝ} {q p : ℝ → ℝ} {s : ℝ}
    (hI : I ∈ nhds s) (hγ : IsSpacelikeFramedCurveOn I γ ν₁ ν₂)
    (hf : HasSpacelikeFrenetOn I ν₁ ν₂ q p 0)
    (hα_all : ∀ r ∈ I, DifferentiableAt ℝ (spacelikeAlpha γ ν₁ ν₂) r)
    (hα' : DifferentiableAt ℝ (deriv (spacelikeAlpha γ ν₁ ν₂)) s)
    (hp : DifferentiableAt ℝ p s) :
    Matrix.det ![deriv γ s, deriv (deriv γ) s, deriv (deriv (deriv γ)) s] =
      spacelikeAlpha γ ν₁ ν₂ s ^ 3 * p s ^ 2 * q s := by
  have hs := mem_of_mem_nhds hI
  rw [← lorentzInner_lorentzCross_eq_det,
    spacelikeFramed_cross_deriv_deriv_deriv_eq hI hγ hf (hα_all s hs),
    spacelikeFramed_deriv_deriv_deriv_eq hI hγ hf hα_all hα' hp,
    signedInner_smul_left, signedInner_sub_right, signedInner_sub_right, signedInner_smul_right,
    signedInner_smul_right, signedInner_smul_right,
    signedInner_comm (singleTimelikeSign 0) (ν₂ s) (spacelikeMu ν₁ ν₂ s),
    signedInner_spacelikeMu_nu2, signedInner_comm (singleTimelikeSign 0) (ν₂ s) (ν₁ s),
    hγ.signedInner_nu1_nu2 hs, hγ.signedInner_nu2_self hs]
  linear_combination (spacelikeAlpha γ ν₁ ν₂ s ^ 3 * p s ^ 2 * q s) * hγ.spacelikeDelta_sq hs

/-- Sharp curvature formula `lorentzCurvature γ s = |p(s)| / |α(s)|` for a spacelike framed
curve in Frenet--Serret adapted form. -/
theorem lorentzCurvature_spacelike_adapted {I : Set ℝ} {γ ν₁ ν₂ : ℝ → Fin 3 → ℝ} {q p : ℝ → ℝ}
    {s : ℝ} (hI : I ∈ nhds s) (hγ : IsSpacelikeFramedCurveOn I γ ν₁ ν₂)
    (hf : HasSpacelikeFrenetOn I ν₁ ν₂ q p 0)
    (hα : DifferentiableAt ℝ (spacelikeAlpha γ ν₁ ν₂) s) :
    lorentzCurvature γ s = |p s| / |spacelikeAlpha γ ν₁ ν₂ s| := by
  have hs := mem_of_mem_nhds hI
  rw [lorentzCurvature_def, spacelikeFramed_cross_deriv_deriv_deriv_eq hI hγ hf hα,
    spacelikeFramed_signedNorm_deriv_eq hγ hs, signedNorm_smul, hγ.signedNorm_nu2 hs, mul_one,
    abs_mul, abs_sq]
  by_cases h0 : spacelikeAlpha γ ν₁ ν₂ s = 0
  · simp only [h0, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, abs_zero,
      div_zero]
  · have ha : |spacelikeAlpha γ ν₁ ν₂ s| ≠ 0 := abs_ne_zero.mpr h0
    rw [show |spacelikeAlpha γ ν₁ ν₂ s| ^ 3 =
        |spacelikeAlpha γ ν₁ ν₂ s| ^ 2 * |spacelikeAlpha γ ν₁ ν₂ s| by ring,
      show spacelikeAlpha γ ν₁ ν₂ s ^ 2 = |spacelikeAlpha γ ν₁ ν₂ s| ^ 2 by rw [sq_abs],
      mul_div_mul_left _ _ (pow_ne_zero 2 ha)]

/-- Specialization of `lorentzCurvature_spacelike_adapted` when `0 ≤ p(s)`. -/
theorem lorentzCurvature_spacelike_adapted_of_nonneg {I : Set ℝ} {γ ν₁ ν₂ : ℝ → Fin 3 → ℝ}
    {q p : ℝ → ℝ} {s : ℝ} (hI : I ∈ nhds s) (hγ : IsSpacelikeFramedCurveOn I γ ν₁ ν₂)
    (hf : HasSpacelikeFrenetOn I ν₁ ν₂ q p 0)
    (hα : DifferentiableAt ℝ (spacelikeAlpha γ ν₁ ν₂) s) (hp : 0 ≤ p s) :
    lorentzCurvature γ s = p s / |spacelikeAlpha γ ν₁ ν₂ s| := by
  rw [lorentzCurvature_spacelike_adapted hI hγ hf hα, abs_of_nonneg hp]

/-- Specialization of `lorentzCurvature_spacelike_adapted` when `0 ≤ p(s)` and `0 < α(s)`. -/
theorem lorentzCurvature_spacelike_adapted_of_pos {I : Set ℝ} {γ ν₁ ν₂ : ℝ → Fin 3 → ℝ}
    {q p : ℝ → ℝ} {s : ℝ} (hI : I ∈ nhds s) (hγ : IsSpacelikeFramedCurveOn I γ ν₁ ν₂)
    (hf : HasSpacelikeFrenetOn I ν₁ ν₂ q p 0)
    (hα : DifferentiableAt ℝ (spacelikeAlpha γ ν₁ ν₂) s) (hp : 0 ≤ p s)
    (hαpos : 0 < spacelikeAlpha γ ν₁ ν₂ s) :
    lorentzCurvature γ s = p s / spacelikeAlpha γ ν₁ ν₂ s := by
  rw [lorentzCurvature_spacelike_adapted_of_nonneg hI hγ hf hα hp, abs_of_pos hαpos]

/-- Sharp torsion formula `lorentzTorsion γ s = q(s) / α(s)` for a regular spacelike framed
curve (`α(s) ≠ 0`, `p(s) ≠ 0`) in Frenet--Serret adapted form. -/
theorem lorentzTorsion_spacelike_adapted {I : Set ℝ} {γ ν₁ ν₂ : ℝ → Fin 3 → ℝ} {q p : ℝ → ℝ}
    {s : ℝ} (hI : I ∈ nhds s) (hγ : IsSpacelikeFramedCurveOn I γ ν₁ ν₂)
    (hf : HasSpacelikeFrenetOn I ν₁ ν₂ q p 0)
    (hα_all : ∀ r ∈ I, DifferentiableAt ℝ (spacelikeAlpha γ ν₁ ν₂) r)
    (hα' : DifferentiableAt ℝ (deriv (spacelikeAlpha γ ν₁ ν₂)) s)
    (hp : DifferentiableAt ℝ p s) (hα_ne : spacelikeAlpha γ ν₁ ν₂ s ≠ 0)
    (hp_ne : p s ≠ 0) :
    lorentzTorsion γ s = q s / spacelikeAlpha γ ν₁ ν₂ s := by
  have hs := mem_of_mem_nhds hI
  rw [lorentzTorsion_def, spacelikeFramed_det_jets_eq hI hγ hf hα_all hα' hp,
    spacelikeFramed_cross_deriv_deriv_deriv_eq hI hγ hf (hα_all s hs), signedNorm_smul,
    hγ.signedNorm_nu2 hs, mul_one, sq_abs]
  field_simp [hα_ne, hp_ne]

/-- Counterexample refuting `κ(s) = δ(s) p(s) / α(s)` on regular spacelike framed curves with
`p(s) = ‖μ'(s)‖ > 0`, both when `δ = -1, α > 0` and when `δ = 1, α < 0`. -/
theorem prop1_printed_kappa_counterexample :
    (∃ (γ ν₁ ν₂ : ℝ → Fin 3 → ℝ) (q p : ℝ → ℝ),
      IsSpacelikeFramedCurveOn Set.univ γ ν₁ ν₂ ∧ HasSpacelikeFrenetOn Set.univ ν₁ ν₂ q p 0 ∧
      spacelikeDelta ν₁ 0 = -1 ∧ 0 < spacelikeAlpha γ ν₁ ν₂ 0 ∧
      p 0 = signedNorm (singleTimelikeSign 0) (deriv (spacelikeMu ν₁ ν₂) 0) ∧ 0 < p 0 ∧
      lorentzCurvature γ 0 ≠ spacelikeDelta ν₁ 0 * p 0 / spacelikeAlpha γ ν₁ ν₂ 0) ∧
    (∃ (γ ν₁ ν₂ : ℝ → Fin 3 → ℝ) (q p : ℝ → ℝ),
      IsSpacelikeFramedCurveOn Set.univ γ ν₁ ν₂ ∧ HasSpacelikeFrenetOn Set.univ ν₁ ν₂ q p 0 ∧
      spacelikeDelta ν₁ 0 = 1 ∧ spacelikeAlpha γ ν₁ ν₂ 0 < 0 ∧
      p 0 = signedNorm (singleTimelikeSign 0) (deriv (spacelikeMu ν₁ ν₂) 0) ∧ 0 < p 0 ∧
      lorentzCurvature γ 0 ≠ spacelikeDelta ν₁ 0 * p 0 / spacelikeAlpha γ ν₁ ν₂ 0) := by
  refine ⟨?_, ?_⟩
  · let γ : ℝ → Fin 3 → ℝ := fun s ↦ ![Real.cosh s, Real.sinh s, 0]
    let ν₁ : ℝ → Fin 3 → ℝ := fun s ↦ ![Real.cosh s, Real.sinh s, 0]
    let ν₂ : ℝ → Fin 3 → ℝ := fun _ ↦ ![0, 0, -1]
    have hdγ : ∀ s, HasDerivAt γ ![Real.sinh s, Real.cosh s, 0] s := fun s ↦
      hasDerivAt_vec3 (Real.hasDerivAt_cosh s) (Real.hasDerivAt_sinh s) (hasDerivAt_const s 0)
    have hmu : ∀ s, spacelikeMu ν₁ ν₂ s = ![Real.sinh s, Real.cosh s, 0] := fun s ↦ by
      rw [spacelikeMu_apply, lorentzCross_vec3]; ext i; fin_cases i <;> simp
    have hframed : IsSpacelikeFramedCurveOn Set.univ γ ν₁ ν₂ := fun s _ ↦ by
      refine ⟨(hdγ s).differentiableAt, (hdγ s).differentiableAt,
        (hasDerivAt_const s (ν₂ s)).differentiableAt, Or.inr ⟨?_, ?_⟩, ?_, ?_, ?_⟩
      · rw [lorentzInner_vec3]; linear_combination -Real.cosh_sq_sub_sinh_sq s
      · rw [lorentzInner_vec3]; norm_num
      · rw [lorentzInner_vec3]; ring
      · rw [(hdγ s).deriv, lorentzInner_vec3]; ring
      · rw [(hdγ s).deriv, lorentzInner_vec3]; ring
    have hfrenet : HasSpacelikeFrenetOn Set.univ ν₁ ν₂ 0 (fun _ ↦ 1) 0 := fun s _ ↦ by
      have hm : HasDerivAt (spacelikeMu ν₁ ν₂) (ν₁ s) s := by
        rw [show spacelikeMu ν₁ ν₂ = fun r ↦ ![Real.sinh r, Real.cosh r, 0] from funext hmu]
        exact hasDerivAt_vec3 (Real.hasDerivAt_sinh s) (Real.hasDerivAt_cosh s)
          (hasDerivAt_const s 0)
      have hδ : spacelikeDelta ν₁ s = -1 := by
        rw [spacelikeDelta_apply, lorentzInner_vec3]; linear_combination -Real.cosh_sq_sub_sinh_sq s
      refine ⟨hm.congr_deriv ?_, (hdγ s).congr_deriv ?_, ?_⟩
      · rw [hδ]; simp
      · rw [hmu s]; simp
      · simpa using hasDerivAt_const s (ν₂ s)
    have hα : ∀ s, spacelikeAlpha γ ν₁ ν₂ s = 1 := fun s ↦ by
      rw [spacelikeAlpha_apply, (hdγ s).deriv, hmu s, lorentzInner_vec3]
      linear_combination Real.cosh_sq_sub_sinh_sq s
    have hκ := lorentzCurvature_spacelike_adapted_of_pos (s := 0) Filter.univ_mem hframed hfrenet
      (by rw [show spacelikeAlpha γ ν₁ ν₂ = fun _ ↦ (1 : ℝ) from funext hα]
          exact differentiableAt_const 1) (by norm_num) (by rw [hα]; norm_num)
    refine ⟨γ, ν₁, ν₂, 0, fun _ ↦ 1, hframed, hfrenet, ?_, by rw [hα]; norm_num,
      spacelikeP_eq_signedNorm_deriv_spacelikeMu hframed hfrenet (Set.mem_univ 0) (by norm_num),
      by norm_num, ?_⟩
    · rw [spacelikeDelta_apply, lorentzInner_vec3]; norm_num
    · rw [hκ, hα, spacelikeDelta_apply, lorentzInner_vec3]; norm_num
  · let γ : ℝ → Fin 3 → ℝ := fun s ↦ ![0, Real.cos s, -Real.sin s]
    let ν₁ : ℝ → Fin 3 → ℝ := fun s ↦ ![0, -Real.cos s, Real.sin s]
    let ν₂ : ℝ → Fin 3 → ℝ := fun _ ↦ ![1, 0, 0]
    have hdγ : ∀ s, HasDerivAt γ ![0, -Real.sin s, -Real.cos s] s := fun s ↦
      hasDerivAt_vec3 (hasDerivAt_const s 0) (Real.hasDerivAt_cos s) (Real.hasDerivAt_sin s).fun_neg
    have hd1 : ∀ s, HasDerivAt ν₁ ![0, Real.sin s, Real.cos s] s := fun s ↦
      hasDerivAt_vec3 (hasDerivAt_const s 0) (by simpa using (Real.hasDerivAt_cos s).fun_neg)
        (Real.hasDerivAt_sin s)
    have hmu : ∀ s, spacelikeMu ν₁ ν₂ s = ![0, Real.sin s, Real.cos s] := fun s ↦ by
      rw [spacelikeMu_apply, lorentzCross_vec3]; ext i; fin_cases i <;> simp
    have hframed : IsSpacelikeFramedCurveOn Set.univ γ ν₁ ν₂ := fun s _ ↦ by
      refine ⟨(hdγ s).differentiableAt, (hd1 s).differentiableAt,
        (hasDerivAt_const s (ν₂ s)).differentiableAt, Or.inl ⟨?_, ?_⟩, ?_, ?_, ?_⟩
      · rw [lorentzInner_vec3]; linear_combination Real.cos_sq_add_sin_sq s
      · rw [lorentzInner_vec3]; norm_num
      · rw [lorentzInner_vec3]; ring
      · rw [(hdγ s).deriv, lorentzInner_vec3]; ring
      · rw [(hdγ s).deriv, lorentzInner_vec3]; ring
    have hfrenet : HasSpacelikeFrenetOn Set.univ ν₁ ν₂ 0 (fun _ ↦ 1) 0 := fun s _ ↦ by
      have hm : HasDerivAt (spacelikeMu ν₁ ν₂) (-ν₁ s) s := by
        rw [show spacelikeMu ν₁ ν₂ = fun r ↦ ![0, Real.sin r, Real.cos r] from funext hmu]
        refine (hasDerivAt_vec3 (hasDerivAt_const s 0) (Real.hasDerivAt_sin s)
          (Real.hasDerivAt_cos s)).congr_deriv ?_
        ext i; fin_cases i <;> simp [ν₁]
      have hδ : spacelikeDelta ν₁ s = 1 := by
        rw [spacelikeDelta_apply, lorentzInner_vec3]; linear_combination Real.cos_sq_add_sin_sq s
      refine ⟨hm.congr_deriv ?_, (hd1 s).congr_deriv ?_, ?_⟩
      · rw [hδ]; simp
      · rw [hmu s]; simp
      · simpa using hasDerivAt_const s (ν₂ s)
    have hα : ∀ s, spacelikeAlpha γ ν₁ ν₂ s = -1 := fun s ↦ by
      rw [spacelikeAlpha_apply, (hdγ s).deriv, hmu s, lorentzInner_vec3]
      linear_combination -Real.cos_sq_add_sin_sq s
    have hκ := lorentzCurvature_spacelike_adapted_of_nonneg (s := 0) Filter.univ_mem hframed hfrenet
      (by rw [show spacelikeAlpha γ ν₁ ν₂ = fun _ ↦ (-1 : ℝ) from funext hα]
          exact differentiableAt_const (-1)) (by norm_num)
    refine ⟨γ, ν₁, ν₂, 0, fun _ ↦ 1, hframed, hfrenet, ?_, by rw [hα]; norm_num,
      spacelikeP_eq_signedNorm_deriv_spacelikeMu hframed hfrenet (Set.mem_univ 0) (by norm_num),
      by norm_num, ?_⟩
    · rw [spacelikeDelta_apply, lorentzInner_vec3]; norm_num
    · rw [hκ, hα, spacelikeDelta_apply, lorentzInner_vec3]; norm_num

end SpacelikeAdapted

/-! ### 2. Adapted Frames for Timelike Framed Curves and Regular Curvature/Torsion -/

section TimelikeAdapted

/-- Elliptically rotated first normal vector `ν̆₁(s) = cos(Θ s) • ν₁(s) - sin(Θ s) • ν₂(s)`. -/
noncomputable def timelikeAdaptedNu1 (ν₁ ν₂ : ℝ → Fin 3 → ℝ) (Θ : ℝ → ℝ) (s : ℝ) : Fin 3 → ℝ :=
  Real.cos (Θ s) • ν₁ s - Real.sin (Θ s) • ν₂ s

lemma timelikeAdaptedNu1_def (ν₁ ν₂ : ℝ → Fin 3 → ℝ) (Θ : ℝ → ℝ) (s : ℝ) :
    timelikeAdaptedNu1 ν₁ ν₂ Θ s = Real.cos (Θ s) • ν₁ s - Real.sin (Θ s) • ν₂ s := rfl

@[simp, grind =]
lemma timelikeAdaptedNu1_apply (ν₁ ν₂ : ℝ → Fin 3 → ℝ) (Θ : ℝ → ℝ) (s : ℝ) :
    timelikeAdaptedNu1 ν₁ ν₂ Θ s = Real.cos (Θ s) • ν₁ s - Real.sin (Θ s) • ν₂ s := rfl

/-- Elliptically rotated second normal vector `ν̆₂(s) = sin(Θ s) • ν₁(s) + cos(Θ s) • ν₂(s)`. -/
noncomputable def timelikeAdaptedNu2 (ν₁ ν₂ : ℝ → Fin 3 → ℝ) (Θ : ℝ → ℝ) (s : ℝ) : Fin 3 → ℝ :=
  Real.sin (Θ s) • ν₁ s + Real.cos (Θ s) • ν₂ s

lemma timelikeAdaptedNu2_def (ν₁ ν₂ : ℝ → Fin 3 → ℝ) (Θ : ℝ → ℝ) (s : ℝ) :
    timelikeAdaptedNu2 ν₁ ν₂ Θ s = Real.sin (Θ s) • ν₁ s + Real.cos (Θ s) • ν₂ s := rfl

@[simp, grind =]
lemma timelikeAdaptedNu2_apply (ν₁ ν₂ : ℝ → Fin 3 → ℝ) (Θ : ℝ → ℝ) (s : ℝ) :
    timelikeAdaptedNu2 ν₁ ν₂ Θ s = Real.sin (Θ s) • ν₁ s + Real.cos (Θ s) • ν₂ s := rfl

/-- Inverse elliptic rotation recovering `ν₁(s)` from `(ν̆₁(s), ν̆₂(s))`. -/
theorem timelikeAdapted_nu1_inv (ν₁ ν₂ : ℝ → Fin 3 → ℝ) (Θ : ℝ → ℝ) (s : ℝ) :
    Real.cos (Θ s) • timelikeAdaptedNu1 ν₁ ν₂ Θ s +
      Real.sin (Θ s) • timelikeAdaptedNu2 ν₁ ν₂ Θ s = ν₁ s := by
  ext i
  simp only [timelikeAdaptedNu1_apply, timelikeAdaptedNu2_apply, Pi.add_apply, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul]
  linear_combination ν₁ s i * Real.cos_sq_add_sin_sq (Θ s)

/-- Inverse elliptic rotation recovering `ν₂(s)` from `(ν̆₁(s), ν̆₂(s))`. -/
theorem timelikeAdapted_nu2_inv (ν₁ ν₂ : ℝ → Fin 3 → ℝ) (Θ : ℝ → ℝ) (s : ℝ) :
    -Real.sin (Θ s) • timelikeAdaptedNu1 ν₁ ν₂ Θ s +
      Real.cos (Θ s) • timelikeAdaptedNu2 ν₁ ν₂ Θ s = ν₂ s := by
  ext i
  simp only [timelikeAdaptedNu1_apply, timelikeAdaptedNu2_apply, Pi.add_apply, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul]
  linear_combination ν₂ s i * Real.cos_sq_add_sin_sq (Θ s)

/-- Elliptic rotation preserves the generalized tangent vector `μ(s)`. -/
theorem timelikeMu_timelikeAdapted (ν₁ ν₂ : ℝ → Fin 3 → ℝ) (Θ : ℝ → ℝ) (s : ℝ) :
    timelikeMu (timelikeAdaptedNu1 ν₁ ν₂ Θ) (timelikeAdaptedNu2 ν₁ ν₂ Θ) s =
      timelikeMu ν₁ ν₂ s := by
  rw [timelikeMu_apply, timelikeAdaptedNu1_apply, timelikeAdaptedNu2_apply, sub_eq_add_neg,
    ← neg_smul, lorentzCross_rot2]
  have h : Real.cos (Θ s) * Real.cos (Θ s) - -Real.sin (Θ s) * Real.sin (Θ s) = 1 := by
    linear_combination Real.cos_sq_add_sin_sq (Θ s)
  rw [h, one_smul]; rfl

/-- Elliptic rotation preserves `timelikeAlpha`. -/
theorem timelikeAlpha_timelikeAdapted (γ ν₁ ν₂ : ℝ → Fin 3 → ℝ) (Θ : ℝ → ℝ) (s : ℝ) :
    timelikeAlpha γ (timelikeAdaptedNu1 ν₁ ν₂ Θ) (timelikeAdaptedNu2 ν₁ ν₂ Θ) s =
      timelikeAlpha γ ν₁ ν₂ s := by
  simp only [timelikeAlpha_apply, timelikeMu_timelikeAdapted]

/-- Elliptic rotation by a differentiable angle `Θ` yields a timelike framed curve on `I`. -/
theorem isTimelikeFramedCurveOn_timelikeAdapted {I : Set ℝ} {γ ν₁ ν₂ : ℝ → Fin 3 → ℝ}
    (hγ : IsTimelikeFramedCurveOn I γ ν₁ ν₂) {Θ : ℝ → ℝ}
    (hΘ : ∀ s ∈ I, DifferentiableAt ℝ Θ s) :
    IsTimelikeFramedCurveOn I γ (timelikeAdaptedNu1 ν₁ ν₂ Θ)
      (timelikeAdaptedNu2 ν₁ ν₂ Θ) := by
  intro s hs
  have hc : HasDerivAt (fun r ↦ Real.cos (Θ r)) (-Real.sin (Θ s) * deriv Θ s) s :=
    (Real.hasDerivAt_cos (Θ s)).comp s (hΘ s hs).hasDerivAt
  have hs' : HasDerivAt (fun r ↦ Real.sin (Θ r)) (Real.cos (Θ s) * deriv Θ s) s :=
    (Real.hasDerivAt_sin (Θ s)).comp s (hΘ s hs).hasDerivAt
  have hd1 := (hasDerivAt_smul_vec hc (hγ.differentiableAt_nu1 hs).hasDerivAt).sub
    (hasDerivAt_smul_vec hs' (hγ.differentiableAt_nu2 hs).hasDerivAt)
  have hd2 := (hasDerivAt_smul_vec hs' (hγ.differentiableAt_nu1 hs).hasDerivAt).add
    (hasDerivAt_smul_vec hc (hγ.differentiableAt_nu2 hs).hasDerivAt)
  have h11 : signedInner (singleTimelikeSign 0) (timelikeAdaptedNu1 ν₁ ν₂ Θ s)
      (timelikeAdaptedNu1 ν₁ ν₂ Θ s) = 1 := by
    rw [timelikeAdaptedNu1_apply, sub_eq_add_neg, ← neg_smul,
      signedInner_linComb2 _ _ (hγ.signedInner_nu1_nu2 hs), hγ.signedInner_nu1_self hs,
      hγ.signedInner_nu2_self hs]
    linear_combination Real.cos_sq_add_sin_sq (Θ s)
  have h22 : signedInner (singleTimelikeSign 0) (timelikeAdaptedNu2 ν₁ ν₂ Θ s)
      (timelikeAdaptedNu2 ν₁ ν₂ Θ s) = 1 := by
    rw [timelikeAdaptedNu2_apply, signedInner_linComb2 _ _ (hγ.signedInner_nu1_nu2 hs),
      hγ.signedInner_nu1_self hs, hγ.signedInner_nu2_self hs]
    linear_combination Real.cos_sq_add_sin_sq (Θ s)
  have h12 : signedInner (singleTimelikeSign 0) (timelikeAdaptedNu1 ν₁ ν₂ Θ s)
      (timelikeAdaptedNu2 ν₁ ν₂ Θ s) = 0 := by
    rw [timelikeAdaptedNu1_apply, timelikeAdaptedNu2_apply, sub_eq_add_neg, ← neg_smul,
      signedInner_linComb2 _ _ (hγ.signedInner_nu1_nu2 hs), hγ.signedInner_nu1_self hs,
      hγ.signedInner_nu2_self hs]
    ring
  refine ⟨hγ.differentiableAt_curve hs, hd1.differentiableAt, hd2.differentiableAt, h11, h22, h12,
    ?_, ?_⟩
  · simp only [timelikeAdaptedNu1_apply, signedInner_sub_right, signedInner_smul_right,
      hγ.signedInner_deriv_nu1 hs, hγ.signedInner_deriv_nu2 hs, mul_zero, sub_zero]
  · simp only [timelikeAdaptedNu2_apply, signedInner_add_right, signedInner_smul_right,
      hγ.signedInner_deriv_nu1 hs, hγ.signedInner_deriv_nu2 hs, mul_zero, add_zero]

/-- Bishop-type second curvature `l̆₂(s) = cos(Θ s) l₂(s) - sin(Θ s) l₃(s)`. -/
noncomputable def timelikeBishopL2 (l₂ l₃ Θ : ℝ → ℝ) (s : ℝ) : ℝ :=
  Real.cos (Θ s) * l₂ s - Real.sin (Θ s) * l₃ s

lemma timelikeBishopL2_def (l₂ l₃ Θ : ℝ → ℝ) (s : ℝ) :
    timelikeBishopL2 l₂ l₃ Θ s = Real.cos (Θ s) * l₂ s - Real.sin (Θ s) * l₃ s := rfl

@[simp, grind =]
lemma timelikeBishopL2_apply (l₂ l₃ Θ : ℝ → ℝ) (s : ℝ) :
    timelikeBishopL2 l₂ l₃ Θ s = Real.cos (Θ s) * l₂ s - Real.sin (Θ s) * l₃ s := rfl

/-- Bishop-type third curvature `l̆₃(s) = sin(Θ s) l₂(s) + cos(Θ s) l₃(s)`. -/
noncomputable def timelikeBishopL3 (l₂ l₃ Θ : ℝ → ℝ) (s : ℝ) : ℝ :=
  Real.sin (Θ s) * l₂ s + Real.cos (Θ s) * l₃ s

lemma timelikeBishopL3_def (l₂ l₃ Θ : ℝ → ℝ) (s : ℝ) :
    timelikeBishopL3 l₂ l₃ Θ s = Real.sin (Θ s) * l₂ s + Real.cos (Θ s) * l₃ s := rfl

@[simp, grind =]
lemma timelikeBishopL3_apply (l₂ l₃ Θ : ℝ → ℝ) (s : ℝ) :
    timelikeBishopL3 l₂ l₃ Θ s = Real.sin (Θ s) * l₂ s + Real.cos (Θ s) * l₃ s := rfl

/-- Inverse formula recovering `l₂(s)` from `timelikeBishopL2` and `timelikeBishopL3`. -/
theorem timelikeBishopL2_inv (l₂ l₃ Θ : ℝ → ℝ) (s : ℝ) :
    Real.cos (Θ s) * timelikeBishopL2 l₂ l₃ Θ s +
      Real.sin (Θ s) * timelikeBishopL3 l₂ l₃ Θ s = l₂ s := by
  simp only [timelikeBishopL2_apply, timelikeBishopL3_apply]
  linear_combination l₂ s * Real.cos_sq_add_sin_sq (Θ s)

/-- Inverse formula recovering `l₃(s)` from `timelikeBishopL2` and `timelikeBishopL3`. -/
theorem timelikeBishopL3_inv (l₂ l₃ Θ : ℝ → ℝ) (s : ℝ) :
    -Real.sin (Θ s) * timelikeBishopL2 l₂ l₃ Θ s +
      Real.cos (Θ s) * timelikeBishopL3 l₂ l₃ Θ s = l₃ s := by
  simp only [timelikeBishopL2_apply, timelikeBishopL3_apply]
  linear_combination l₃ s * Real.cos_sq_add_sin_sq (Θ s)

/-- Derivative formula for `timelikeAdaptedNu1` expressed in the original frame `(ν₁, ν₂, μ)`. -/
theorem hasDerivAt_timelikeAdaptedNu1 {ν₁ ν₂ : ℝ → Fin 3 → ℝ} {l₁ l₂ l₃ Θ : ℝ → ℝ}
    {Θ' s : ℝ} (hΘ : HasDerivAt Θ Θ' s)
    (h1 : HasDerivAt ν₁ (l₂ s • timelikeMu ν₁ ν₂ s + l₁ s • ν₂ s) s)
    (h2 : HasDerivAt ν₂ (l₃ s • timelikeMu ν₁ ν₂ s - l₁ s • ν₁ s) s) :
    HasDerivAt (timelikeAdaptedNu1 ν₁ ν₂ Θ)
      (((-Θ' + l₁ s) * Real.sin (Θ s)) • ν₁ s + ((-Θ' + l₁ s) * Real.cos (Θ s)) • ν₂ s +
        timelikeBishopL2 l₂ l₃ Θ s • timelikeMu ν₁ ν₂ s) s := by
  have hc : HasDerivAt (fun r ↦ Real.cos (Θ r)) (-Real.sin (Θ s) * Θ') s :=
    (Real.hasDerivAt_cos (Θ s)).comp s hΘ
  have hs' : HasDerivAt (fun r ↦ Real.sin (Θ r)) (Real.cos (Θ s) * Θ') s :=
    (Real.hasDerivAt_sin (Θ s)).comp s hΘ
  refine ((hasDerivAt_smul_vec hc h1).sub (hasDerivAt_smul_vec hs' h2)).congr_deriv ?_
  simp only [timelikeBishopL2_apply]; module

/-- Derivative formula for `timelikeAdaptedNu2` expressed in the original frame `(ν₁, ν₂, μ)`. -/
theorem hasDerivAt_timelikeAdaptedNu2 {ν₁ ν₂ : ℝ → Fin 3 → ℝ} {l₁ l₂ l₃ Θ : ℝ → ℝ}
    {Θ' s : ℝ} (hΘ : HasDerivAt Θ Θ' s)
    (h1 : HasDerivAt ν₁ (l₂ s • timelikeMu ν₁ ν₂ s + l₁ s • ν₂ s) s)
    (h2 : HasDerivAt ν₂ (l₃ s • timelikeMu ν₁ ν₂ s - l₁ s • ν₁ s) s) :
    HasDerivAt (timelikeAdaptedNu2 ν₁ ν₂ Θ)
      (((Θ' - l₁ s) * Real.cos (Θ s)) • ν₁ s + ((-Θ' + l₁ s) * Real.sin (Θ s)) • ν₂ s +
        timelikeBishopL3 l₂ l₃ Θ s • timelikeMu ν₁ ν₂ s) s := by
  have hc : HasDerivAt (fun r ↦ Real.cos (Θ r)) (-Real.sin (Θ s) * Θ') s :=
    (Real.hasDerivAt_cos (Θ s)).comp s hΘ
  have hs' : HasDerivAt (fun r ↦ Real.sin (Θ r)) (Real.cos (Θ s) * Θ') s :=
    (Real.hasDerivAt_sin (Θ s)).comp s hΘ
  refine ((hasDerivAt_smul_vec hs' h1).add (hasDerivAt_smul_vec hc h2)).congr_deriv ?_
  simp only [timelikeBishopL3_apply]; module

/-- General Frenet-type equations for the elliptically rotated timelike frame `(ν̆₁, ν̆₂)`. -/
theorem hasTimelikeFrenetOn_timelikeAdapted {I : Set ℝ} {ν₁ ν₂ : ℝ → Fin 3 → ℝ}
    {l₁ l₂ l₃ Θ : ℝ → ℝ} (hf : HasTimelikeFrenetOn I ν₁ ν₂ l₁ l₂ l₃)
    (hΘ : ∀ s ∈ I, DifferentiableAt ℝ Θ s) :
    HasTimelikeFrenetOn I (timelikeAdaptedNu1 ν₁ ν₂ Θ) (timelikeAdaptedNu2 ν₁ ν₂ Θ)
      (fun s ↦ -deriv Θ s + l₁ s) (timelikeBishopL2 l₂ l₃ Θ) (timelikeBishopL3 l₂ l₃ Θ) := by
  intro s hs
  obtain ⟨hm, h1, h2⟩ := hf s hs
  have hd1 := hasDerivAt_timelikeAdaptedNu1 (hΘ s hs).hasDerivAt h1 h2
  have hd2 := hasDerivAt_timelikeAdaptedNu2 (hΘ s hs).hasDerivAt h1 h2
  have hmu_eq : timelikeMu (timelikeAdaptedNu1 ν₁ ν₂ Θ) (timelikeAdaptedNu2 ν₁ ν₂ Θ) =
      timelikeMu ν₁ ν₂ := funext (timelikeMu_timelikeAdapted ν₁ ν₂ Θ)
  refine ⟨?_, ?_, ?_⟩
  · rw [hmu_eq]; refine hm.congr_deriv ?_
    ext i; simp only [timelikeAdaptedNu1_apply, timelikeAdaptedNu2_apply, timelikeBishopL2_apply,
      timelikeBishopL3_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination -(l₂ s * ν₁ s i + l₃ s * ν₂ s i) * Real.cos_sq_add_sin_sq (Θ s)
  · rw [hmu_eq]; refine hd1.congr_deriv ?_; simp only [timelikeAdaptedNu2_apply]; module
  · rw [hmu_eq]; refine hd2.congr_deriv ?_; simp only [timelikeAdaptedNu1_apply]; module

/-- Bishop-type adapted frame equations along a timelike framed curve when `Θ'(s) = l₁(s)`. -/
theorem hasTimelikeFrenetOn_timelikeBishop {I : Set ℝ} {ν₁ ν₂ : ℝ → Fin 3 → ℝ}
    {l₁ l₂ l₃ Θ : ℝ → ℝ} (hf : HasTimelikeFrenetOn I ν₁ ν₂ l₁ l₂ l₃)
    (hΘ : ∀ s ∈ I, HasDerivAt Θ (l₁ s) s) :
    HasTimelikeFrenetOn I (timelikeAdaptedNu1 ν₁ ν₂ Θ) (timelikeAdaptedNu2 ν₁ ν₂ Θ)
      0 (timelikeBishopL2 l₂ l₃ Θ) (timelikeBishopL3 l₂ l₃ Θ) := by
  have hgen := hasTimelikeFrenetOn_timelikeAdapted hf (fun s hs ↦ (hΘ s hs).differentiableAt)
  intro s hs
  have hzero : -deriv Θ s + l₁ s = 0 := by rw [(hΘ s hs).deriv]; ring
  simpa only [Pi.zero_apply, hzero] using hgen s hs

/-- Frenet--Serret-type adapted frame equations along a timelike framed curve when
`l₂(s) = p(s) cos(Θ s)` and `l₃(s) = -p(s) sin(Θ s)`. -/
theorem hasTimelikeFrenetOn_timelikeAdapted_frenet {I : Set ℝ} {ν₁ ν₂ : ℝ → Fin 3 → ℝ}
    {l₁ l₂ l₃ Θ p q : ℝ → ℝ} (hf : HasTimelikeFrenetOn I ν₁ ν₂ l₁ l₂ l₃)
    (hΘ : ∀ s ∈ I, DifferentiableAt ℝ Θ s) (hl2 : ∀ s ∈ I, l₂ s = p s * Real.cos (Θ s))
    (hl3 : ∀ s ∈ I, l₃ s = -(p s * Real.sin (Θ s))) (hq : ∀ s ∈ I, q s = -deriv Θ s + l₁ s) :
    HasTimelikeFrenetOn I (timelikeAdaptedNu1 ν₁ ν₂ Θ) (timelikeAdaptedNu2 ν₁ ν₂ Θ) q p 0 := by
  have hgen := hasTimelikeFrenetOn_timelikeAdapted hf hΘ
  intro s hs
  have hbl2 : timelikeBishopL2 l₂ l₃ Θ s = p s := by
    rw [timelikeBishopL2_apply, hl2 s hs, hl3 s hs]
    linear_combination p s * Real.cos_sq_add_sin_sq (Θ s)
  have hbl3 : timelikeBishopL3 l₂ l₃ Θ s = 0 := by
    rw [timelikeBishopL3_apply, hl2 s hs, hl3 s hs]; ring
  simpa only [Pi.zero_apply, ← hq s hs, hbl2, hbl3] using hgen s hs

/-- Magnitude identity `|p(s)| = ‖μ'(s)‖` for the Frenet--Serret-type adapted timelike frame. -/
theorem abs_p_eq_signedNorm_deriv_timelikeMu {I : Set ℝ} {γ ν₁ ν₂ : ℝ → Fin 3 → ℝ}
    {q p : ℝ → ℝ} {s : ℝ} (hγ : IsTimelikeFramedCurveOn I γ ν₁ ν₂)
    (hf : HasTimelikeFrenetOn I ν₁ ν₂ q p 0) (hs : s ∈ I) :
    |p s| = signedNorm (singleTimelikeSign 0) (deriv (timelikeMu ν₁ ν₂) s) := by
  have hm := (hf s hs).1.deriv
  simp only [Pi.zero_apply, zero_smul, add_zero] at hm
  rw [hm, signedNorm_smul, hγ.signedNorm_nu1 hs, mul_one]

/-- Positivity specialization `p(s) = ‖μ'(s)‖` when `0 ≤ p(s)`. -/
theorem timelikeP_eq_signedNorm_deriv_timelikeMu {I : Set ℝ} {γ ν₁ ν₂ : ℝ → Fin 3 → ℝ}
    {q p : ℝ → ℝ} {s : ℝ} (hγ : IsTimelikeFramedCurveOn I γ ν₁ ν₂)
    (hf : HasTimelikeFrenetOn I ν₁ ν₂ q p 0) (hs : s ∈ I) (hp : 0 ≤ p s) :
    p s = signedNorm (singleTimelikeSign 0) (deriv (timelikeMu ν₁ ν₂) s) := by
  rw [← abs_of_nonneg hp, abs_p_eq_signedNorm_deriv_timelikeMu hγ hf hs]

/-- Second-derivative jet `γ''(s) = α'(s) μ(s) + α(s) p(s) ν₁(s)` for a timelike framed
curve in Frenet--Serret adapted form. -/
theorem timelikeFramed_deriv_deriv_eq {I : Set ℝ} {γ ν₁ ν₂ : ℝ → Fin 3 → ℝ} {q p : ℝ → ℝ}
    {s : ℝ} (hI : I ∈ nhds s) (hγ : IsTimelikeFramedCurveOn I γ ν₁ ν₂)
    (hf : HasTimelikeFrenetOn I ν₁ ν₂ q p 0)
    (hα : DifferentiableAt ℝ (timelikeAlpha γ ν₁ ν₂) s) :
    deriv (deriv γ) s =
      deriv (timelikeAlpha γ ν₁ ν₂) s • timelikeMu ν₁ ν₂ s +
        (timelikeAlpha γ ν₁ ν₂ s * p s) • ν₁ s := by
  have hs := mem_of_mem_nhds hI
  have hm := (hf s hs).1
  simp only [Pi.zero_apply, zero_smul, add_zero] at hm
  have heq := framed_deriv_deriv_eq (c := fun _ ↦ (1 : ℝ)) hI
    (fun r hr ↦ hγ.deriv_curve_eq hr) (by simpa only [one_mul] using hm) hα
  simpa only [one_mul] using heq

/-- Third-derivative jet `γ'''(s)` for a timelike framed curve in Frenet--Serret adapted form. -/
theorem timelikeFramed_deriv_deriv_deriv_eq {I : Set ℝ} {γ ν₁ ν₂ : ℝ → Fin 3 → ℝ}
    {q p : ℝ → ℝ} {s : ℝ} (hI : I ∈ nhds s) (hγ : IsTimelikeFramedCurveOn I γ ν₁ ν₂)
    (hf : HasTimelikeFrenetOn I ν₁ ν₂ q p 0)
    (hα_all : ∀ r ∈ I, DifferentiableAt ℝ (timelikeAlpha γ ν₁ ν₂) r)
    (hα' : DifferentiableAt ℝ (deriv (timelikeAlpha γ ν₁ ν₂)) s)
    (hp : DifferentiableAt ℝ p s) :
    deriv (deriv (deriv γ)) s =
      (deriv (deriv (timelikeAlpha γ ν₁ ν₂)) s +
          timelikeAlpha γ ν₁ ν₂ s * p s ^ 2) • timelikeMu ν₁ ν₂ s +
        (2 * deriv (timelikeAlpha γ ν₁ ν₂) s * p s +
          timelikeAlpha γ ν₁ ν₂ s * deriv p s) • ν₁ s +
        (timelikeAlpha γ ν₁ ν₂ s * p s * q s) • ν₂ s := by
  have hs := mem_of_mem_nhds hI
  have heq := framed_deriv_deriv_deriv_eq (c := fun _ ↦ (1 : ℝ)) hI
    (fun r hr ↦ hγ.deriv_curve_eq hr) (fun r hr ↦ by
      have hm := (hf r hr).1
      simp only [Pi.zero_apply, zero_smul, add_zero] at hm
      simpa only [one_mul] using hm)
    (hf s hs).2.1 (Filter.Eventually.of_forall fun _ ↦ rfl) hα_all hα' hp
  simpa only [one_mul] using heq

/-- Speed norm `‖γ'(s)‖ = |α(s)|` for a timelike framed curve. -/
theorem timelikeFramed_signedNorm_deriv_eq {I : Set ℝ} {γ ν₁ ν₂ : ℝ → Fin 3 → ℝ} {s : ℝ}
    (hγ : IsTimelikeFramedCurveOn I γ ν₁ ν₂) (hs : s ∈ I) :
    signedNorm (singleTimelikeSign 0) (deriv γ s) = |timelikeAlpha γ ν₁ ν₂ s| := by
  rw [hγ.deriv_curve_eq hs, signedNorm_smul, hγ.signedNorm_mu hs, mul_one]

/-- Cross product jet `γ'(s) ×ₗ γ''(s) = -(α(s)^2 p(s)) • ν₂(s)` for a timelike framed curve in
Frenet--Serret adapted form. -/
theorem timelikeFramed_cross_deriv_deriv_deriv_eq {I : Set ℝ} {γ ν₁ ν₂ : ℝ → Fin 3 → ℝ}
    {q p : ℝ → ℝ} {s : ℝ} (hI : I ∈ nhds s) (hγ : IsTimelikeFramedCurveOn I γ ν₁ ν₂)
    (hf : HasTimelikeFrenetOn I ν₁ ν₂ q p 0)
    (hα : DifferentiableAt ℝ (timelikeAlpha γ ν₁ ν₂) s) :
    -signedCross3 (singleTimelikeSign 0) (deriv γ s) (deriv (deriv γ) s) =
      -(timelikeAlpha γ ν₁ ν₂ s ^ 2 * p s) • ν₂ s := by
  have hs := mem_of_mem_nhds hI
  rw [hγ.deriv_curve_eq hs, timelikeFramed_deriv_deriv_eq hI hγ hf hα, lorentzCross_add_right,
    lorentzCross_smul_left, lorentzCross_smul_left, lorentzCross_smul_right,
    lorentzCross_smul_right, signedCross3_self, neg_zero, smul_zero, smul_zero, zero_add,
    hγ.cross_mu_nu1 hs]
  module

/-- Determinant jet `det(γ'(s), γ''(s), γ'''(s)) = -(α(s)^3 p(s)^2 q(s))` for a timelike framed
curve in Frenet--Serret adapted form. -/
theorem timelikeFramed_det_jets_eq {I : Set ℝ} {γ ν₁ ν₂ : ℝ → Fin 3 → ℝ} {q p : ℝ → ℝ} {s : ℝ}
    (hI : I ∈ nhds s) (hγ : IsTimelikeFramedCurveOn I γ ν₁ ν₂)
    (hf : HasTimelikeFrenetOn I ν₁ ν₂ q p 0)
    (hα_all : ∀ r ∈ I, DifferentiableAt ℝ (timelikeAlpha γ ν₁ ν₂) r)
    (hα' : DifferentiableAt ℝ (deriv (timelikeAlpha γ ν₁ ν₂)) s)
    (hp : DifferentiableAt ℝ p s) :
    Matrix.det ![deriv γ s, deriv (deriv γ) s, deriv (deriv (deriv γ)) s] =
      -(timelikeAlpha γ ν₁ ν₂ s ^ 3 * p s ^ 2 * q s) := by
  have hs := mem_of_mem_nhds hI
  rw [← lorentzInner_lorentzCross_eq_det,
    timelikeFramed_cross_deriv_deriv_deriv_eq hI hγ hf (hα_all s hs),
    timelikeFramed_deriv_deriv_deriv_eq hI hγ hf hα_all hα' hp,
    signedInner_smul_left, signedInner_add_right, signedInner_add_right, signedInner_smul_right,
    signedInner_smul_right, signedInner_smul_right,
    signedInner_comm (singleTimelikeSign 0) (ν₂ s) (timelikeMu ν₁ ν₂ s),
    signedInner_timelikeMu_nu2, signedInner_comm (singleTimelikeSign 0) (ν₂ s) (ν₁ s),
    hγ.signedInner_nu1_nu2 hs, hγ.signedInner_nu2_self hs]
  ring

/-- Sharp curvature formula `lorentzCurvature γ s = |p(s)| / |α(s)|` for a timelike framed
curve in Frenet--Serret adapted form. -/
theorem lorentzCurvature_timelike_adapted {I : Set ℝ} {γ ν₁ ν₂ : ℝ → Fin 3 → ℝ} {q p : ℝ → ℝ}
    {s : ℝ} (hI : I ∈ nhds s) (hγ : IsTimelikeFramedCurveOn I γ ν₁ ν₂)
    (hf : HasTimelikeFrenetOn I ν₁ ν₂ q p 0)
    (hα : DifferentiableAt ℝ (timelikeAlpha γ ν₁ ν₂) s) :
    lorentzCurvature γ s = |p s| / |timelikeAlpha γ ν₁ ν₂ s| := by
  have hs := mem_of_mem_nhds hI
  rw [lorentzCurvature_def, timelikeFramed_cross_deriv_deriv_deriv_eq hI hγ hf hα,
    timelikeFramed_signedNorm_deriv_eq hγ hs, signedNorm_smul, hγ.signedNorm_nu2 hs, mul_one,
    abs_neg, abs_mul, abs_sq]
  by_cases h0 : timelikeAlpha γ ν₁ ν₂ s = 0
  · simp only [h0, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, abs_zero,
      div_zero]
  · have ha : |timelikeAlpha γ ν₁ ν₂ s| ≠ 0 := abs_ne_zero.mpr h0
    rw [show |timelikeAlpha γ ν₁ ν₂ s| ^ 3 =
        |timelikeAlpha γ ν₁ ν₂ s| ^ 2 * |timelikeAlpha γ ν₁ ν₂ s| by ring,
      show timelikeAlpha γ ν₁ ν₂ s ^ 2 = |timelikeAlpha γ ν₁ ν₂ s| ^ 2 by rw [sq_abs],
      mul_div_mul_left _ _ (pow_ne_zero 2 ha)]

/-- Specialization of `lorentzCurvature_timelike_adapted` when `0 ≤ p(s)`. -/
theorem lorentzCurvature_timelike_adapted_of_nonneg {I : Set ℝ} {γ ν₁ ν₂ : ℝ → Fin 3 → ℝ}
    {q p : ℝ → ℝ} {s : ℝ} (hI : I ∈ nhds s) (hγ : IsTimelikeFramedCurveOn I γ ν₁ ν₂)
    (hf : HasTimelikeFrenetOn I ν₁ ν₂ q p 0)
    (hα : DifferentiableAt ℝ (timelikeAlpha γ ν₁ ν₂) s) (hp : 0 ≤ p s) :
    lorentzCurvature γ s = p s / |timelikeAlpha γ ν₁ ν₂ s| := by
  rw [lorentzCurvature_timelike_adapted hI hγ hf hα, abs_of_nonneg hp]

/-- Specialization of `lorentzCurvature_timelike_adapted` when `0 ≤ p(s)` and `0 < α(s)`. -/
theorem lorentzCurvature_timelike_adapted_of_pos {I : Set ℝ} {γ ν₁ ν₂ : ℝ → Fin 3 → ℝ}
    {q p : ℝ → ℝ} {s : ℝ} (hI : I ∈ nhds s) (hγ : IsTimelikeFramedCurveOn I γ ν₁ ν₂)
    (hf : HasTimelikeFrenetOn I ν₁ ν₂ q p 0)
    (hα : DifferentiableAt ℝ (timelikeAlpha γ ν₁ ν₂) s) (hp : 0 ≤ p s)
    (hαpos : 0 < timelikeAlpha γ ν₁ ν₂ s) :
    lorentzCurvature γ s = p s / timelikeAlpha γ ν₁ ν₂ s := by
  rw [lorentzCurvature_timelike_adapted_of_nonneg hI hγ hf hα hp, abs_of_pos hαpos]

/-- Sharp torsion formula `lorentzTorsion γ s = -(q(s) / α(s))` for a regular timelike framed
curve (`α(s) ≠ 0`, `p(s) ≠ 0`) in Frenet--Serret adapted form. -/
theorem lorentzTorsion_timelike_adapted {I : Set ℝ} {γ ν₁ ν₂ : ℝ → Fin 3 → ℝ} {q p : ℝ → ℝ}
    {s : ℝ} (hI : I ∈ nhds s) (hγ : IsTimelikeFramedCurveOn I γ ν₁ ν₂)
    (hf : HasTimelikeFrenetOn I ν₁ ν₂ q p 0)
    (hα_all : ∀ r ∈ I, DifferentiableAt ℝ (timelikeAlpha γ ν₁ ν₂) r)
    (hα' : DifferentiableAt ℝ (deriv (timelikeAlpha γ ν₁ ν₂)) s)
    (hp : DifferentiableAt ℝ p s) (hα_ne : timelikeAlpha γ ν₁ ν₂ s ≠ 0)
    (hp_ne : p s ≠ 0) :
    lorentzTorsion γ s = -(q s / timelikeAlpha γ ν₁ ν₂ s) := by
  have hs := mem_of_mem_nhds hI
  rw [lorentzTorsion_def, timelikeFramed_det_jets_eq hI hγ hf hα_all hα' hp,
    timelikeFramed_cross_deriv_deriv_deriv_eq hI hγ hf (hα_all s hs), signedNorm_smul,
    hγ.signedNorm_nu2 hs, mul_one, sq_abs]
  field_simp [hα_ne, hp_ne]

/-- Counterexample refuting `τ(s) = q(s) / α(s)` on a regular unit-speed timelike helix with
`α(s) = 1`, `p(s) = 5 / 3 > 0`, and `q(s) = 4 / 3 ≠ 0`, where `lorentzTorsion γ 0 = -4 / 3`. -/
theorem prop2_printed_torsion_counterexample :
    ∃ (γ ν₁ ν₂ : ℝ → Fin 3 → ℝ) (q p : ℝ → ℝ),
      IsTimelikeFramedCurveOn Set.univ γ ν₁ ν₂ ∧ HasTimelikeFrenetOn Set.univ ν₁ ν₂ q p 0 ∧
      0 < timelikeAlpha γ ν₁ ν₂ 0 ∧ 0 < p 0 ∧
      lorentzTorsion γ 0 = -(q 0 / timelikeAlpha γ ν₁ ν₂ 0) ∧
      lorentzTorsion γ 0 ≠ q 0 / timelikeAlpha γ ν₁ ν₂ 0 := by
  let γ : ℝ → Fin 3 → ℝ :=
    fun s ↦ ![(5 / 3 : ℝ) * Real.sinh s, (5 / 3 : ℝ) * Real.cosh s, (4 / 3 : ℝ) * s]
  let ν₁ : ℝ → Fin 3 → ℝ := fun s ↦ ![Real.sinh s, Real.cosh s, 0]
  let ν₂ : ℝ → Fin 3 → ℝ :=
    fun s ↦ ![-(4 / 3 : ℝ) * Real.cosh s, -(4 / 3 : ℝ) * Real.sinh s, -(5 / 3 : ℝ)]
  have hdγ : ∀ s, HasDerivAt γ
      ![(5 / 3 : ℝ) * Real.cosh s, (5 / 3 : ℝ) * Real.sinh s, (4 / 3 : ℝ)] s := fun s ↦
    hasDerivAt_vec3 ((Real.hasDerivAt_sinh s).const_mul (5 / 3))
      ((Real.hasDerivAt_cosh s).const_mul (5 / 3))
      (by simpa using (hasDerivAt_id s).const_mul (4 / 3 : ℝ))
  have hd1 : ∀ s, HasDerivAt ν₁ ![Real.cosh s, Real.sinh s, 0] s := fun s ↦
    hasDerivAt_vec3 (Real.hasDerivAt_sinh s) (Real.hasDerivAt_cosh s) (hasDerivAt_const s 0)
  have hd2 : ∀ s, HasDerivAt ν₂
      ![-(4 / 3 : ℝ) * Real.sinh s, -(4 / 3 : ℝ) * Real.cosh s, 0] s := fun s ↦
    hasDerivAt_vec3 ((Real.hasDerivAt_cosh s).const_mul (-(4 / 3)))
      ((Real.hasDerivAt_sinh s).const_mul (-(4 / 3))) (hasDerivAt_const s (-(5 / 3 : ℝ)))
  have hmu : ∀ s, timelikeMu ν₁ ν₂ s =
      ![(5 / 3 : ℝ) * Real.cosh s, (5 / 3 : ℝ) * Real.sinh s, (4 / 3 : ℝ)] := fun s ↦ by
    rw [timelikeMu_apply, lorentzCross_vec3]; ext i; fin_cases i
    · simp; ring
    · simp; ring
    · change Real.sinh s * (-(4 / 3 : ℝ) * Real.sinh s) -
          Real.cosh s * (-(4 / 3 : ℝ) * Real.cosh s) = (4 / 3 : ℝ)
      linear_combination (4 / 3 : ℝ) * Real.cosh_sq_sub_sinh_sq s
  have hframed : IsTimelikeFramedCurveOn Set.univ γ ν₁ ν₂ := fun s _ ↦ by
    refine ⟨(hdγ s).differentiableAt, (hd1 s).differentiableAt, (hd2 s).differentiableAt,
      ?_, ?_, ?_, ?_, ?_⟩
    · rw [lorentzInner_vec3]; linear_combination Real.cosh_sq_sub_sinh_sq s
    · rw [lorentzInner_vec3]; linear_combination -(16 / 9 : ℝ) * Real.cosh_sq_sub_sinh_sq s
    · rw [lorentzInner_vec3]; ring
    · rw [(hdγ s).deriv, lorentzInner_vec3]; ring
    · rw [(hdγ s).deriv, lorentzInner_vec3]
      linear_combination (20 / 9 : ℝ) * Real.cosh_sq_sub_sinh_sq s
  have hfrenet : HasTimelikeFrenetOn Set.univ ν₁ ν₂ (fun _ ↦ 4 / 3) (fun _ ↦ 5 / 3) 0 :=
    fun s _ ↦ by
      refine ⟨?_, ?_, ?_⟩
      · rw [show timelikeMu ν₁ ν₂ = fun r ↦ ![(5 / 3 : ℝ) * Real.cosh r,
          (5 / 3 : ℝ) * Real.sinh r, (4 / 3 : ℝ)] from funext hmu]
        refine (hasDerivAt_vec3 ((Real.hasDerivAt_cosh s).const_mul (5 / 3))
          ((Real.hasDerivAt_sinh s).const_mul (5 / 3))
          (hasDerivAt_const s (4 / 3 : ℝ))).congr_deriv ?_
        ext i; fin_cases i <;> simp [ν₁]
      · refine (hd1 s).congr_deriv ?_; rw [hmu s]; ext i; fin_cases i <;> simp [ν₂] <;> ring
      · refine (hd2 s).congr_deriv ?_; ext i; fin_cases i <;> simp [ν₁]
  have hα : ∀ s, timelikeAlpha γ ν₁ ν₂ s = 1 := fun s ↦ by
    rw [timelikeAlpha_apply, (hdγ s).deriv, hmu s, lorentzInner_vec3]
    linear_combination (25 / 9 : ℝ) * Real.cosh_sq_sub_sinh_sq s
  have hα' : DifferentiableAt ℝ (deriv (timelikeAlpha γ ν₁ ν₂)) 0 := by
    have hconst : deriv (timelikeAlpha γ ν₁ ν₂) = fun _ ↦ (0 : ℝ) := by
      ext s; rw [show timelikeAlpha γ ν₁ ν₂ = fun _ ↦ (1 : ℝ) from funext hα]; simp
    rw [hconst]; exact differentiableAt_const 0
  have hτ := lorentzTorsion_timelike_adapted Filter.univ_mem hframed hfrenet
    (fun _ _ ↦ by
      rw [show timelikeAlpha γ ν₁ ν₂ = fun _ ↦ (1 : ℝ) from funext hα]
      exact differentiableAt_const 1)
    hα' (differentiableAt_const (5 / 3)) (by rw [hα]; norm_num) (by norm_num)
  refine ⟨γ, ν₁, ν₂, fun _ ↦ 4 / 3, fun _ ↦ 5 / 3, hframed, hfrenet,
    by rw [hα]; norm_num, by norm_num, hτ, ?_⟩
  rw [hτ, hα]; norm_num

end TimelikeAdapted

end Papers.arxiv_2311_17418
