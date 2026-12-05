module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Biswajit Rath, K. Sanjay Kumar, D. Vamshee
   Krishna, "The sharp bound of the third order Hankel determinant for inverse of Ozaki
   close-to-convex functions", arXiv:2310.02666, https://arxiv.org/abs/2310.02666. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_02666.CaratheodoryCoeff
public import Papers.arxiv_2310_02666.CuboidMaximization
public import Papers.arxiv_2310_02666.UnivalenceAndExtremal

import Mathlib.Order.ConditionallyCompletePartialOrder.Basic

/-!
# Sharp Third-Order Hankel Determinant Bound for Inverses of Ozaki Close-to-Convex Functions

Combines the fourth-order Libera–Złotkiewicz Carathéodory coefficient parameterization, the
rotational Schur upper bound `(1 / 5120) * vartheta c x y`, the global cuboid inequality
`vartheta c x y ≤ 320` on `[0, 2] × [0, 1] × [0, 1]`, Ozaki–Kaplan global univalence
`IsOzakiCloseToConvex.isSchlicht`, and the extremal witness `extremalOzakiFun`
($f_0(z) = z / \sqrt{1 - z^2}$) to prove the sharp bound `|H_{3, 1}(f⁻¹)| ≤ 1 / 16` for all
`f ∈ IsOzakiCloseToConvex` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2310_02666.norm_thirdHankelDet_inv_le_one_sixteenth`: sharp bound
  `‖thirdHankelDet (Function.invFunOn f (Metric.ball 0 1))‖ ≤ 1 / 16` for every
  `f ∈ IsOzakiCloseToConvex`.
- `Papers.arxiv_2310_02666.norm_thirdHankelDet_localInvZero_le_one_sixteenth`,
  `norm_thirdHankelDet_localInv_le_one_sixteenth`: local holomorphic inverse formulations at `0`.
- `Papers.arxiv_2310_02666.exists_isOzakiCloseToConvex_norm_thirdHankelDet_inv_eq`,
  `sSup_norm_thirdHankelDet_inv`: attainment of `1 / 16` by `extremalOzakiFun` and exact supremum
  `sSup = 1 / 16` over `IsOzakiCloseToConvex`.
- `Papers.arxiv_2310_02666.isOzakiCloseToConvex_id`, `not_isOzakiCloseToConvex_sq`: domain
  sanity and non-tautology checks.

## Source correspondence

In `main.tex` (`arXiv:2310.02666`):
- Section 2, Theorem 2.1 and Eq. (2.15) (`main.tex` lines 326–332, 692–697):
  `norm_thirdHankelDet_inv_le_one_sixteenth`,
  `norm_thirdHankelDet_localInvZero_le_one_sixteenth`,
  `norm_thirdHankelDet_localInv_le_one_sixteenth`,
  `exists_isOzakiCloseToConvex_norm_thirdHankelDet_inv_eq`,
  `sSup_norm_thirdHankelDet_inv`.

## Formalization Notes

None.
-/

public section

open Filter Function Metric Set Topology

namespace Papers.arxiv_2310_02666

noncomputable section

/-- For every Ozaki close-to-convex function `f ∈ IsOzakiCloseToConvex`, the third-order Hankel
determinant of its canonical local holomorphic inverse `Complex.localInvZero f` satisfies
`‖H_{3, 1}(f⁻¹)‖ ≤ 1 / 16`. -/
theorem norm_thirdHankelDet_localInvZero_le_one_sixteenth {f : ℂ → ℂ}
    (hf : IsOzakiCloseToConvex f) :
    ‖thirdHankelDet (Complex.localInvZero f)‖ ≤ 1 / 16 := by
  obtain ⟨c, hc, x, hx, y, hy, hbound⟩ :=
    exists_mem_cuboid_norm_thirdHankelDet_localInvZero_le hf
  have hmax : vartheta c x y ≤ 320 := vartheta_le_320 hc hx hy
  linarith

/-- For every Ozaki close-to-convex function `f ∈ IsOzakiCloseToConvex` and any local holomorphic
right inverse `finv` of `f` at `0` (`Complex.IsLocalInverseAtZero f finv`),
`‖thirdHankelDet finv‖ ≤ 1 / 16`. -/
theorem norm_thirdHankelDet_localInv_le_one_sixteenth {f finv : ℂ → ℂ}
    (hf : IsOzakiCloseToConvex f) (hinv : Complex.IsLocalInverseAtZero f finv) :
    ‖thirdHankelDet finv‖ ≤ 1 / 16 := by
  have heq : finv =ᶠ[𝓝 (0 : ℂ)] Complex.localInvZero f :=
    hf.isNormalizedAnalytic.eq_eventuallyEq_of_isLocalInverseAtZero hinv
      hf.isNormalizedAnalytic.localInvZero_spec
  rw [thirdHankelDet_congr_nhds heq]
  exact norm_thirdHankelDet_localInvZero_le_one_sixteenth hf

/-- Sharp bound on the third-order Hankel determinant of the inverse of an Ozaki close-to-convex
function: for every `f ∈ IsOzakiCloseToConvex`,
`‖thirdHankelDet (Function.invFunOn f (Metric.ball 0 1))‖ ≤ 1 / 16`. -/
theorem norm_thirdHankelDet_inv_le_one_sixteenth {f : ℂ → ℂ}
    (hf : IsOzakiCloseToConvex f) :
    ‖thirdHankelDet (Function.invFunOn f (Metric.ball 0 1))‖ ≤ 1 / 16 := by
  rw [thirdHankelDet_invFunOn_eq_localInvZero hf]
  exact norm_thirdHankelDet_localInvZero_le_one_sixteenth hf

/-- Sharpness witness: `extremalOzakiFun` ($f_0(z) = z / \sqrt{1 - z^2}$) belongs to
`IsOzakiCloseToConvex` and attains `‖thirdHankelDet (Function.invFunOn f₀ (Metric.ball 0 1))‖ =
1 / 16`. -/
theorem exists_isOzakiCloseToConvex_norm_thirdHankelDet_inv_eq :
    ∃ f : ℂ → ℂ, IsOzakiCloseToConvex f ∧
      ‖thirdHankelDet (Function.invFunOn f (Metric.ball 0 1))‖ = 1 / 16 :=
  ⟨extremalOzakiFun, isOzakiCloseToConvex_extremalOzakiFun,
    norm_thirdHankelDet_inv_extremalOzakiFun⟩

/-- Exact sharpness of the `1 / 16` bound across the Ozaki close-to-convex class:
`sup_{f ∈ ℱ} ‖H_{3, 1}(f⁻¹)‖ = 1 / 16`. -/
theorem sSup_norm_thirdHankelDet_inv :
    sSup ((fun f : ℂ → ℂ ↦ ‖thirdHankelDet (Function.invFunOn f (Metric.ball 0 1))‖) ''
      {f | IsOzakiCloseToConvex f}) = 1 / 16 := by
  let S : Set ℝ :=
    (fun f : ℂ → ℂ ↦ ‖thirdHankelDet (Function.invFunOn f (Metric.ball 0 1))‖) ''
      {f | IsOzakiCloseToConvex f}
  have hmem : (1 / 16 : ℝ) ∈ S :=
    ⟨extremalOzakiFun, isOzakiCloseToConvex_extremalOzakiFun,
      norm_thirdHankelDet_inv_extremalOzakiFun⟩
  have hub : ∀ r ∈ S, r ≤ (1 / 16 : ℝ) := by
    rintro _ ⟨f, hf, rfl⟩
    exact norm_thirdHankelDet_inv_le_one_sixteenth hf
  exact le_antisymm (csSup_le ⟨1 / 16, hmem⟩ hub) (le_csSup ⟨1 / 16, hub⟩ hmem)

/-- The identity map on `ℂ` belongs to `IsOzakiCloseToConvex`. -/
theorem isOzakiCloseToConvex_id : IsOzakiCloseToConvex id := by
  rw [isOzakiCloseToConvex_iff_isConvexOfOrder]
  exact Complex.isConvexOfOrder_id (by norm_num)

/-- Negative witness: `fun z ↦ z ^ 2` does not belong to `IsOzakiCloseToConvex`. -/
theorem not_isOzakiCloseToConvex_sq : ¬ IsOzakiCloseToConvex (fun z : ℂ ↦ z ^ 2) := fun hf ↦
  Complex.not_isCloseToConvex_sq hf.isCloseToConvex

end

end Papers.arxiv_2310_02666
