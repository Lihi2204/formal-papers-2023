module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Cao Labora, Francisco Javier
   Fernández, Fernando Adrián F. Tojo, Carlos Villanueva, "Necessary and sufficient conditions
   for distances on the real line", arXiv:2305.13251 (v1), https://arxiv.org/abs/2305.13251.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_13251.Defs

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Section 3.1: First-Order Necessary Conditions for Distances on `ℝ`

Formalization of the Section 3 preamble and Section 3.1 first-order necessary conditions of
`arXiv:2305.13251v1` (`DR.tex` lines 1296–1369), together with the counterexample `cubicDist` and
sharp interval repairs for the false claims in Corollary `cor1` and Remark L1368.

## Main declarations

- Section 3 preamble (`DR.tex` lines 1298–1302): `differentiableOn_lowerHalfPlane_of_symm`,
  `contDiffOn_lowerHalfPlane_of_symm`, `differentiableAt_of_ne`, `contDiffAt_of_ne`,
  `hasRightDirDerivAt_of_differentiableOn_upperHalfPlane`,
  `partial1Pos_eq_partial2Pos_swap`, `partial1Neg_eq_partial2Neg_swap`,
  `partial1_eq_partial2_swap`.
- Theorem `thmn1` and Remark L1349: `abs_partial2_le_diag`, `abs_partial1_le_diag`
  (generalized by omitting the redundant `Continuous d` hypothesis, which follows from
  `IsDistance d` and `DifferentiableOn ℝ d upperHalfPlane`).
- Diagonal derivative identities and nonnegativity: `partial1Pos_diag_eq_partial2Pos`,
  `partial1Neg_diag_eq_partial2Neg`, `partial1Neg_diag_eq_partial2Pos`,
  `partial2Pos_diag_nonneg`, `partial1Pos_diag_nonneg`, `partial1Neg_diag_nonneg`,
  `partial2Neg_diag_nonneg`, `fderiv_diag_eq_zero`,
  `partial1Pos_diag_eq_zero_of_differentiableAt`.
- Metric constructor helper: `isDistance_abs_sub_of_injective`.
- Counterexample to `cor1` and Remark L1368: `cubicDist`, `cubicDist_def`, `cubicDist_apply`,
  `isDistance_cubicDist`, `continuous_cubicDist`, `contDiffOn_upperHalfPlane_cubicDist`,
  `differentiableOn_upperHalfPlane_cubicDist`, `hasFDerivAt_cubicDist_zero`,
  `differentiableAt_cubicDist_zero`, `partial1Pos_cubicDist_zero`, `partial2Pos_cubicDist_zero`,
  `partial1Neg_cubicDist_zero`, `partial2Neg_cubicDist_zero`,
  `not_forall_not_differentiableAt_diag`, `not_forall_pos_partial_diag`.
- Sharp repairs of `cor1` and Remark L1368: `not_forall_differentiableAt_diag_on_Ioo`,
  `exists_pos_partial1Pos_diag_on_Ioo`, `exists_pos_partial_diag_on_Ioo`.

## Formalization Notes

- Corollary `cor1` (`DR.tex` lines 1353–1366) and Remark L1368 (`DR.tex` lines 1368–1369) fail
  at `(0, 0)` for `cubicDist (x, y) = |x ^ 3 - y ^ 3|`. The valid conclusion is that `d`
  cannot be differentiable along any open interval `(a, b)` of the diagonal, so points where
  all four one-sided diagonal partial derivatives are strictly positive and `d` is
  non-differentiable are dense on the diagonal.
-/

public section

namespace Papers.arxiv_2305_13251

open Filter Set Topology

/-! ### Section 3 Preamble: symmetry, differentiability, and directional derivatives -/

private def swapCLM : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).prod (ContinuousLinearMap.fst ℝ ℝ ℝ)

private lemma IsDistance.isSymmetricDist {d : ℝ × ℝ → ℝ} (hd : IsDistance d) :
    IsSymmetricDist d :=
  (isSymmetricDist_iff d).2 hd.symm

/-- If `d` is symmetric and differentiable on `X`, then `d` is differentiable on `Y`. -/
theorem differentiableOn_lowerHalfPlane_of_symm {d : ℝ × ℝ → ℝ}
    (hsymm : IsSymmetricDist d) (hd : DifferentiableOn ℝ d upperHalfPlane) :
    DifferentiableOn ℝ d lowerHalfPlane := by
  intro p hp
  have hswap : DifferentiableAt ℝ (Prod.swap : ℝ × ℝ → ℝ × ℝ) p :=
    differentiableAt_snd.prodMk differentiableAt_fst
  have hcomp : DifferentiableWithinAt ℝ (d ∘ Prod.swap) lowerHalfPlane p :=
    (hd (Prod.swap p) (swap_mem_upperHalfPlane_iff.2 hp)).comp p
      hswap.differentiableWithinAt (fun _ hq ↦ swap_mem_upperHalfPlane_iff.2 hq)
  refine hcomp.congr (fun q _ ↦ ?_) ?_
  · exact (isSymmetricDist_iff d).1 hsymm q.1 q.2
  · exact (isSymmetricDist_iff d).1 hsymm p.1 p.2

/-- If `d` is symmetric and `C^n` on `X`, then `d` is `C^n` on `Y`. -/
theorem contDiffOn_lowerHalfPlane_of_symm {d : ℝ × ℝ → ℝ} {n : WithTop ℕ∞}
    (hsymm : IsSymmetricDist d) (hd : ContDiffOn ℝ n d upperHalfPlane) :
    ContDiffOn ℝ n d lowerHalfPlane := by
  have hswap : ContDiff ℝ n (Prod.swap : ℝ × ℝ → ℝ × ℝ) := swapCLM.contDiff
  have hcomp : ContDiffOn ℝ n (d ∘ Prod.swap) lowerHalfPlane :=
    hd.comp hswap.contDiffOn (fun _ hq ↦ swap_mem_upperHalfPlane_iff.2 hq)
  refine hcomp.congr fun q _ ↦ ?_
  exact (isSymmetricDist_iff d).1 hsymm q.1 q.2

/-- If `d` is symmetric and differentiable on `X`, then `d` is differentiable at every
off-diagonal point `(x, y)` with `x ≠ y`. -/
theorem differentiableAt_of_ne {d : ℝ × ℝ → ℝ}
    (hsymm : IsSymmetricDist d) (hd : DifferentiableOn ℝ d upperHalfPlane)
    {x y : ℝ} (hxy : x ≠ y) : DifferentiableAt ℝ d (x, y) := by
  rcases lt_or_gt_of_ne hxy with hlt | hgt
  · exact hd.differentiableAt
      (mem_interior_iff_mem_nhds.1 (mem_interior_upperHalfPlane_of_lt hlt))
  · exact (differentiableOn_lowerHalfPlane_of_symm hsymm hd).differentiableAt
      (mem_interior_iff_mem_nhds.1 (mem_interior_lowerHalfPlane_of_gt hgt))

/-- If `d` is symmetric and `C^n` on `X`, then `d` is `C^n` at every off-diagonal point `(x, y)`
with `x ≠ y`. -/
theorem contDiffAt_of_ne {d : ℝ × ℝ → ℝ} {n : WithTop ℕ∞}
    (hsymm : IsSymmetricDist d) (hd : ContDiffOn ℝ n d upperHalfPlane)
    {x y : ℝ} (hxy : x ≠ y) : ContDiffAt ℝ n d (x, y) := by
  rcases lt_or_gt_of_ne hxy with hlt | hgt
  · exact hd.contDiffAt (mem_interior_iff_mem_nhds.1 (mem_interior_upperHalfPlane_of_lt hlt))
  · exact (contDiffOn_lowerHalfPlane_of_symm hsymm hd).contDiffAt
      (mem_interior_iff_mem_nhds.1 (mem_interior_lowerHalfPlane_of_gt hgt))

/-- If `d` is symmetric and differentiable on `X`, then `d` admits a right directional
derivative at every point `p` in every direction `v`. -/
theorem hasRightDirDerivAt_of_differentiableOn_upperHalfPlane {d : ℝ × ℝ → ℝ}
    (hsymm : IsSymmetricDist d) (hd : DifferentiableOn ℝ d upperHalfPlane)
    (p v : ℝ × ℝ) : ∃ L : ℝ, HasRightDirDerivAt d p v L := by
  by_cases hp : p.1 = p.2
  · rcases le_total v.1 v.2 with hv | hv
    · have hpX : p ∈ upperHalfPlane := mem_upperHalfPlane.2 (le_of_eq hp)
      refine ⟨fderivWithin ℝ d upperHalfPlane p v, ?_⟩
      refine hasRightDirDerivAt_of_hasFDerivWithinAt (hd p hpX).hasFDerivWithinAt ?_
      filter_upwards [self_mem_nhdsWithin] with h hh
      have hhpos : 0 < h := hh
      rw [mem_upperHalfPlane]
      have hle : h * v.1 ≤ h * v.2 := mul_le_mul_of_nonneg_left hv (le_of_lt hhpos)
      dsimp; linarith
    · have hpY : p ∈ lowerHalfPlane := mem_lowerHalfPlane.2 (le_of_eq hp.symm)
      have hdY := differentiableOn_lowerHalfPlane_of_symm hsymm hd
      refine ⟨fderivWithin ℝ d lowerHalfPlane p v, ?_⟩
      refine hasRightDirDerivAt_of_hasFDerivWithinAt (hdY p hpY).hasFDerivWithinAt ?_
      filter_upwards [self_mem_nhdsWithin] with h hh
      have hhpos : 0 < h := hh
      rw [mem_lowerHalfPlane]
      have hle : h * v.2 ≤ h * v.1 := mul_le_mul_of_nonneg_left hv (le_of_lt hhpos)
      dsimp; linarith
  · have hdiff := differentiableAt_of_ne hsymm hd hp
    exact ⟨fderiv ℝ d p v, hasRightDirDerivAt_of_hasFDerivAt hdiff.hasFDerivAt⟩

/-- For a symmetric function `d`, `∂₁⁺ d(x, y) = ∂₂⁺ d(y, x)`. -/
theorem partial1Pos_eq_partial2Pos_swap {d : ℝ × ℝ → ℝ}
    (hsymm : IsSymmetricDist d) (x y : ℝ) :
    partial1Pos d (x, y) = partial2Pos d (y, x) := by
  rw [partial1Pos_apply, partial2Pos_apply, rightDirDeriv_def, rightDirDeriv_def]
  congr 1
  ext h
  simpa [Prod.smul_mk, smul_eq_mul] using (isSymmetricDist_iff d).1 hsymm (x + h) y

/-- For a symmetric function `d`, `∂₁⁻ d(x, y) = ∂₂⁻ d(y, x)`. -/
theorem partial1Neg_eq_partial2Neg_swap {d : ℝ × ℝ → ℝ}
    (hsymm : IsSymmetricDist d) (x y : ℝ) :
    partial1Neg d (x, y) = partial2Neg d (y, x) := by
  rw [partial1Neg_apply, partial2Neg_apply, rightDirDeriv_def, rightDirDeriv_def]
  congr 1
  ext h
  simpa [Prod.smul_mk, smul_eq_mul] using (isSymmetricDist_iff d).1 hsymm (x + -h) y

/-- For a symmetric function `d`, `∂₁ d(x, y) = ∂₂ d(y, x)`. -/
theorem partial1_eq_partial2_swap {d : ℝ × ℝ → ℝ}
    (hsymm : IsSymmetricDist d) (x y : ℝ) :
    partial1 d (x, y) = partial2 d (y, x) := by
  rw [partial1_def, partial2_def]
  have hfun : (fun s : ℝ ↦ d (s, y)) = fun s : ℝ ↦ d (y, s) := by
    ext s; exact (isSymmetricDist_iff d).1 hsymm s y
  rw [hfun]

private lemma partial1Pos_eq_fderiv_of_differentiableAt {d : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hd : DifferentiableAt ℝ d p) : partial1Pos d p = fderiv ℝ d p (1, 0) := by
  rw [partial1Pos_apply]
  exact (hasRightDirDerivAt_of_hasFDerivAt hd.hasFDerivAt).rightDirDeriv_eq

private lemma partial2Pos_eq_fderiv_of_differentiableAt {d : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hd : DifferentiableAt ℝ d p) : partial2Pos d p = fderiv ℝ d p (0, 1) := by
  rw [partial2Pos_apply]
  exact (hasRightDirDerivAt_of_hasFDerivAt hd.hasFDerivAt).rightDirDeriv_eq

private lemma partial1Neg_eq_neg_fderiv_of_differentiableAt {d : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hd : DifferentiableAt ℝ d p) : partial1Neg d p = -fderiv ℝ d p (1, 0) := by
  rw [partial1Neg_apply, (hasRightDirDerivAt_of_hasFDerivAt hd.hasFDerivAt).rightDirDeriv_eq]
  have hneg : ((-1 : ℝ), (0 : ℝ)) = -((1 : ℝ), (0 : ℝ)) := by simp
  rw [hneg, map_neg]

private lemma partial2Neg_eq_neg_fderiv_of_differentiableAt {d : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hd : DifferentiableAt ℝ d p) : partial2Neg d p = -fderiv ℝ d p (0, 1) := by
  rw [partial2Neg_apply, (hasRightDirDerivAt_of_hasFDerivAt hd.hasFDerivAt).rightDirDeriv_eq]
  have hneg : ((0 : ℝ), (-1 : ℝ)) = -((0 : ℝ), (1 : ℝ)) := by simp
  rw [hneg, map_neg]

/-! ### Section 3.1: First-order necessary conditions (`thmn1`, Remark L1349, `cor1` repair) -/

/-- Theorem `thmn1` (`DR.tex` lines 1330–1337), generalized by omitting the redundant `Continuous`
hypothesis: if `d` is a distance on `ℝ` such that `d|_X` is differentiable, then
`|∂₂⁻ d(x, y)| ≤ |∂₂⁻ d(y, y)|` and `|∂₂⁺ d(x, y)| ≤ |∂₂⁺ d(y, y)|` for all `x, y : ℝ`. -/
theorem abs_partial2_le_diag {d : ℝ × ℝ → ℝ}
    (hd : IsDistance d) (hdiff : DifferentiableOn ℝ d upperHalfPlane) (x y : ℝ) :
    |partial2Neg d (x, y)| ≤ |partial2Neg d (y, y)| ∧
      |partial2Pos d (x, y)| ≤ |partial2Pos d (y, y)| := by
  have hsymm := hd.isSymmetricDist
  obtain ⟨LxyNeg, hxyNeg⟩ :=
    hasRightDirDerivAt_of_differentiableOn_upperHalfPlane hsymm hdiff (x, y) (0, -1)
  obtain ⟨LyyNeg, hyyNeg⟩ :=
    hasRightDirDerivAt_of_differentiableOn_upperHalfPlane hsymm hdiff (y, y) (0, -1)
  obtain ⟨LxyPos, hxyPos⟩ :=
    hasRightDirDerivAt_of_differentiableOn_upperHalfPlane hsymm hdiff (x, y) (0, 1)
  obtain ⟨LyyPos, hyyPos⟩ :=
    hasRightDirDerivAt_of_differentiableOn_upperHalfPlane hsymm hdiff (y, y) (0, 1)
  rw [partial2Neg_apply, hxyNeg.rightDirDeriv_eq, partial2Neg_apply, hyyNeg.rightDirDeriv_eq,
    partial2Pos_apply, hxyPos.rightDirDeriv_eq, partial2Pos_apply, hyyPos.rightDirDeriv_eq]
  constructor
  · have ht1 := (continuous_abs.tendsto LxyNeg).comp ((hasRightDirDerivAt_iff _ _ _ _).1 hxyNeg)
    have ht2 := (continuous_abs.tendsto LyyNeg).comp ((hasRightDirDerivAt_iff _ _ _ _).1 hyyNeg)
    refine le_of_tendsto_of_tendsto ht1 ht2 ?_
    filter_upwards [self_mem_nhdsWithin] with h hh
    have hhpos : 0 < h := hh
    have h1 : x + h * 0 = x := by ring
    have h2 : y + h * -1 = y - h := by ring
    have h3 : y + h * 0 = y := by ring
    dsimp; rw [h1, h2, h3, hd.self y, sub_zero, abs_div, abs_div, abs_of_pos hhpos,
      abs_of_nonneg (hd.nonneg y (y - h))]
    exact div_le_div_of_nonneg_right (hd.abs_sub_le x y (y - h)) (le_of_lt hhpos)
  · have ht1 := (continuous_abs.tendsto LxyPos).comp ((hasRightDirDerivAt_iff _ _ _ _).1 hxyPos)
    have ht2 := (continuous_abs.tendsto LyyPos).comp ((hasRightDirDerivAt_iff _ _ _ _).1 hyyPos)
    refine le_of_tendsto_of_tendsto ht1 ht2 ?_
    filter_upwards [self_mem_nhdsWithin] with h hh
    have hhpos : 0 < h := hh
    have h1 : x + h * 0 = x := by ring
    have h2 : y + h * 1 = y + h := by ring
    have h3 : y + h * 0 = y := by ring
    dsimp; rw [h1, h2, h3, hd.self y, sub_zero, abs_div, abs_div, abs_of_pos hhpos,
      abs_of_nonneg (hd.nonneg y (y + h))]
    exact div_le_div_of_nonneg_right (hd.abs_sub_le x y (y + h)) (le_of_lt hhpos)

/-- Remark L1349 (`DR.tex` lines 1349–1351): by symmetry of `d`,
`|∂₁⁻ d(y, x)| ≤ |∂₁⁻ d(y, y)|` and `|∂₁⁺ d(y, x)| ≤ |∂₁⁺ d(y, y)|` for all `x, y : ℝ`. -/
theorem abs_partial1_le_diag {d : ℝ × ℝ → ℝ}
    (hd : IsDistance d) (hdiff : DifferentiableOn ℝ d upperHalfPlane) (x y : ℝ) :
    |partial1Neg d (y, x)| ≤ |partial1Neg d (y, y)| ∧
      |partial1Pos d (y, x)| ≤ |partial1Pos d (y, y)| := by
  have hsymm := hd.isSymmetricDist
  rw [partial1Neg_eq_partial2Neg_swap hsymm y x, partial1Neg_eq_partial2Neg_swap hsymm y y,
    partial1Pos_eq_partial2Pos_swap hsymm y x, partial1Pos_eq_partial2Pos_swap hsymm y y]
  exact abs_partial2_le_diag hd hdiff x y

/-- On the diagonal, symmetry gives `∂₁⁺ d(x, x) = ∂₂⁺ d(x, x)`. -/
theorem partial1Pos_diag_eq_partial2Pos {d : ℝ × ℝ → ℝ}
    (hsymm : IsSymmetricDist d) (x : ℝ) :
    partial1Pos d (x, x) = partial2Pos d (x, x) :=
  partial1Pos_eq_partial2Pos_swap hsymm x x

/-- On the diagonal, symmetry gives `∂₁⁻ d(x, x) = ∂₂⁻ d(x, x)`. -/
theorem partial1Neg_diag_eq_partial2Neg {d : ℝ × ℝ → ℝ}
    (hsymm : IsSymmetricDist d) (x : ℝ) :
    partial1Neg d (x, x) = partial2Neg d (x, x) :=
  partial1Neg_eq_partial2Neg_swap hsymm x x

/-- For a distance `d` differentiable on `X`, `∂₁⁻ d(x, x) = ∂₂⁺ d(x, x)` for all `x : ℝ`. -/
theorem partial1Neg_diag_eq_partial2Pos {d : ℝ × ℝ → ℝ}
    (hd : IsDistance d) (hdiff : DifferentiableOn ℝ d upperHalfPlane) (x : ℝ) :
    partial1Neg d (x, x) = partial2Pos d (x, x) := by
  have hxX : (x, x) ∈ upperHalfPlane := mem_upperHalfPlane.2 le_rfl
  have hfd := (hdiff (x, x) hxX).hasFDerivWithinAt
  set L := fderivWithin ℝ d upperHalfPlane (x, x)
  have h11 : HasRightDirDerivAt d (x, x) (1, 1) (L (1, 1)) := by
    refine hasRightDirDerivAt_of_hasFDerivWithinAt hfd ?_
    filter_upwards [self_mem_nhdsWithin] with h _
    rw [mem_upperHalfPlane]; dsimp; linarith
  have h11_zero : HasRightDirDerivAt d (x, x) (1, 1) 0 := by
    rw [hasRightDirDerivAt_iff]
    refine Tendsto.congr' ?_ tendsto_const_nhds
    filter_upwards [self_mem_nhdsWithin] with h _
    have hpt : (x, x) + h • (1, 1) = (x + h, x + h) := by ext <;> simp
    rw [hpt, hd.self (x + h), hd.self x, sub_zero, zero_div]
  have h01 : HasRightDirDerivAt d (x, x) (0, 1) (L (0, 1)) := by
    refine hasRightDirDerivAt_of_hasFDerivWithinAt hfd ?_
    filter_upwards [self_mem_nhdsWithin] with h hh
    have hhpos : 0 < h := hh
    rw [mem_upperHalfPlane]; dsimp; linarith
  have hm10 : HasRightDirDerivAt d (x, x) (-1, 0) (L (-1, 0)) := by
    refine hasRightDirDerivAt_of_hasFDerivWithinAt hfd ?_
    filter_upwards [self_mem_nhdsWithin] with h hh
    have hhpos : 0 < h := hh
    rw [mem_upperHalfPlane]; dsimp; linarith
  rw [partial1Neg_apply, hm10.rightDirDeriv_eq, partial2Pos_apply, h01.rightDirDeriv_eq]
  have hsplit : ((1 : ℝ), (1 : ℝ)) = (1, 0) + (0, 1) := by ext <;> simp
  have hL11 : L (1, 0) + L (0, 1) = 0 := by
    rw [← map_add, ← hsplit]; exact h11.unique h11_zero
  have hneg1 : ((-1 : ℝ), (0 : ℝ)) = -((1 : ℝ), (0 : ℝ)) := by simp
  rw [hneg1, map_neg]
  linarith

/-- For a distance `d` differentiable on `X`, `0 ≤ ∂₂⁺ d(x, x)` for all `x : ℝ`. -/
theorem partial2Pos_diag_nonneg {d : ℝ × ℝ → ℝ}
    (hd : IsDistance d) (hdiff : DifferentiableOn ℝ d upperHalfPlane) (x : ℝ) :
    0 ≤ partial2Pos d (x, x) := by
  obtain ⟨L, hL⟩ :=
    hasRightDirDerivAt_of_differentiableOn_upperHalfPlane hd.isSymmetricDist hdiff (x, x) (0, 1)
  rw [partial2Pos_apply, hL.rightDirDeriv_eq]
  refine ge_of_tendsto ((hasRightDirDerivAt_iff _ _ _ _).1 hL) ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  have hhpos : 0 < h := hh
  have hpt : (x, x) + h • (0, 1) = (x, x + h) := by ext <;> simp
  rw [hpt, hd.self x, sub_zero]
  exact div_nonneg (hd.nonneg x (x + h)) (le_of_lt hhpos)

/-- For a distance `d` differentiable on `X`, `0 ≤ ∂₁⁺ d(x, x)` for all `x : ℝ`. -/
theorem partial1Pos_diag_nonneg {d : ℝ × ℝ → ℝ}
    (hd : IsDistance d) (hdiff : DifferentiableOn ℝ d upperHalfPlane) (x : ℝ) :
    0 ≤ partial1Pos d (x, x) := by
  rw [partial1Pos_diag_eq_partial2Pos hd.isSymmetricDist x]
  exact partial2Pos_diag_nonneg hd hdiff x

/-- For a distance `d` differentiable on `X`, `0 ≤ ∂₁⁻ d(x, x)` for all `x : ℝ`. -/
theorem partial1Neg_diag_nonneg {d : ℝ × ℝ → ℝ}
    (hd : IsDistance d) (hdiff : DifferentiableOn ℝ d upperHalfPlane) (x : ℝ) :
    0 ≤ partial1Neg d (x, x) := by
  rw [partial1Neg_diag_eq_partial2Pos hd hdiff x]
  exact partial2Pos_diag_nonneg hd hdiff x

/-- For a distance `d` differentiable on `X`, `0 ≤ ∂₂⁻ d(x, x)` for all `x : ℝ`. -/
theorem partial2Neg_diag_nonneg {d : ℝ × ℝ → ℝ}
    (hd : IsDistance d) (hdiff : DifferentiableOn ℝ d upperHalfPlane) (x : ℝ) :
    0 ≤ partial2Neg d (x, x) := by
  rw [← partial1Neg_diag_eq_partial2Neg hd.isSymmetricDist x]
  exact partial1Neg_diag_nonneg hd hdiff x

/-- For any distance `d`, `fderiv ℝ d (x, x) = 0` because `(x, x)` minimizes `d` globally. -/
theorem fderiv_diag_eq_zero {d : ℝ × ℝ → ℝ} (hd : IsDistance d) (x : ℝ) :
    fderiv ℝ d (x, x) = 0 := by
  have hmin : IsLocalMin d (x, x) :=
    Filter.Eventually.of_forall fun p ↦ by rw [hd.self x]; exact hd.nonneg p.1 p.2
  exact hmin.fderiv_eq_zero

/-- If a distance `d` is differentiable at `(x, x)`, then `∂₁⁺ d(x, x) = 0`. -/
theorem partial1Pos_diag_eq_zero_of_differentiableAt {d : ℝ × ℝ → ℝ}
    (hd : IsDistance d) {x : ℝ} (hdiff : DifferentiableAt ℝ d (x, x)) :
    partial1Pos d (x, x) = 0 := by
  rw [partial1Pos_eq_fderiv_of_differentiableAt hdiff, fderiv_diag_eq_zero hd x]
  simp

/-- For any injective `f : ℝ → ℝ`, `(x, y) ↦ |f x - f y|` is a distance on `ℝ`. -/
theorem isDistance_abs_sub_of_injective {f : ℝ → ℝ} (hf : Function.Injective f) :
    IsDistance (fun p : ℝ × ℝ ↦ |f p.1 - f p.2|) := by
  refine (isDistance_iff _).2 ⟨fun x y ↦ abs_nonneg _, fun x y ↦ ?_,
    fun x y ↦ abs_sub_comm _ _, fun x y z ↦ abs_sub_le _ _ _⟩
  rw [abs_eq_zero, sub_eq_zero]
  exact hf.eq_iff

/-! ### Counterexample to Corollary `cor1` and Remark L1368: `d(x, y) = |x³ - y³|` -/

/-- The cubic distance `d(x, y) = |x ^ 3 - y ^ 3|` on `ℝ`. -/
def cubicDist (p : ℝ × ℝ) : ℝ := |p.1 ^ 3 - p.2 ^ 3|

/-- Unapplied formula for `cubicDist`. -/
theorem cubicDist_def : cubicDist = fun p : ℝ × ℝ ↦ |p.1 ^ 3 - p.2 ^ 3| := by rfl

/-- Evaluation formula for `cubicDist`. -/
@[simp]
theorem cubicDist_apply (p : ℝ × ℝ) : cubicDist p = |p.1 ^ 3 - p.2 ^ 3| := by rfl

/-- `cubicDist` is a metric on `ℝ`. -/
theorem isDistance_cubicDist : IsDistance cubicDist := by
  have hinj : Function.Injective (fun x : ℝ ↦ x ^ 3) :=
    ((by decide : Odd 3).strictMono_pow).injective
  simpa [cubicDist_def] using isDistance_abs_sub_of_injective hinj

/-- `cubicDist` is continuous on `ℝ × ℝ`. -/
theorem continuous_cubicDist : Continuous cubicDist := by
  rw [cubicDist_def]
  exact continuous_abs.comp ((continuous_fst.pow 3).sub (continuous_snd.pow 3))

/-- `cubicDist` is `C²` on `upperHalfPlane`, where it agrees with `(x, y) ↦ y ^ 3 - x ^ 3`. -/
theorem contDiffOn_upperHalfPlane_cubicDist : ContDiffOn ℝ 2 cubicDist upperHalfPlane := by
  have hsmooth : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ p.2 ^ 3 - p.1 ^ 3) :=
    (contDiff_snd.pow 3).sub (contDiff_fst.pow 3)
  refine hsmooth.contDiffOn.congr fun p hp ↦ ?_
  rw [mem_upperHalfPlane] at hp
  have hpow : p.1 ^ 3 ≤ p.2 ^ 3 := ((by decide : Odd 3).strictMono_pow).monotone hp
  rw [cubicDist_apply, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hpow)]

/-- `cubicDist` is differentiable on `upperHalfPlane`. -/
theorem differentiableOn_upperHalfPlane_cubicDist :
    DifferentiableOn ℝ cubicDist upperHalfPlane :=
  contDiffOn_upperHalfPlane_cubicDist.differentiableOn (by decide)

/-- `cubicDist` has Fréchet derivative `0` at `(0, 0)`. -/
theorem hasFDerivAt_cubicDist_zero : HasFDerivAt cubicDist (0 : (ℝ × ℝ) →L[ℝ] ℝ) (0, 0) := by
  rw [hasFDerivAt_iff_tendsto]
  have hbound : ∀ p : ℝ × ℝ,
      ‖p - (0, 0)‖⁻¹ * ‖cubicDist p - cubicDist (0, 0) - (0 : ℝ × ℝ →L[ℝ] ℝ) (p - (0, 0))‖ ≤
        2 * ‖p‖ ^ 2 := by
    intro p
    have h0 : cubicDist (0, 0) = 0 := by simp
    have hp00 : p - ((0 : ℝ), (0 : ℝ)) = p := by ext <;> simp
    rw [hp00, zero_apply, h0, sub_zero, sub_zero, cubicDist_apply,
      Real.norm_of_nonneg (abs_nonneg _)]
    have hp1 : |p.1| ≤ ‖p‖ := by simpa [Real.norm_eq_abs] using norm_fst_le p
    have hp2 : |p.2| ≤ ‖p‖ := by simpa [Real.norm_eq_abs] using norm_snd_le p
    have hnum : |p.1 ^ 3 - p.2 ^ 3| ≤ 2 * ‖p‖ ^ 3 := by
      calc
        |p.1 ^ 3 - p.2 ^ 3| ≤ |p.1 ^ 3| + |p.2 ^ 3| := abs_sub _ _
        _ = |p.1| ^ 3 + |p.2| ^ 3 := by rw [abs_pow, abs_pow]
        _ ≤ ‖p‖ ^ 3 + ‖p‖ ^ 3 := add_le_add (pow_le_pow_left₀ (abs_nonneg _) hp1 3)
            (pow_le_pow_left₀ (abs_nonneg _) hp2 3)
        _ = 2 * ‖p‖ ^ 3 := by ring
    by_cases hp0 : ‖p‖ = 0
    · simp [hp0]
    · have hppos : 0 < ‖p‖ := lt_of_le_of_ne (norm_nonneg p) (Ne.symm hp0)
      calc
        ‖p‖⁻¹ * |p.1 ^ 3 - p.2 ^ 3| ≤ ‖p‖⁻¹ * (2 * ‖p‖ ^ 3) :=
          mul_le_mul_of_nonneg_left hnum (inv_nonneg.2 (norm_nonneg p))
        _ = 2 * ‖p‖ ^ 2 := by field_simp [hppos.ne']
  refine squeeze_zero (fun p ↦ mul_nonneg (inv_nonneg.2 (norm_nonneg _)) (norm_nonneg _))
    hbound ?_
  have hlim : Tendsto (fun p : ℝ × ℝ ↦ 2 * ‖p‖ ^ 2) (𝓝 (0, 0))
      (𝓝 (2 * ‖((0 : ℝ), (0 : ℝ))‖ ^ 2)) :=
    tendsto_const_nhds.mul ((continuous_norm.tendsto _).pow 2)
  simpa using hlim

/-- `cubicDist` is differentiable at `(0, 0) ∈ Δ`, contradicting Corollary `cor1`. -/
theorem differentiableAt_cubicDist_zero : DifferentiableAt ℝ cubicDist (0, 0) :=
  hasFDerivAt_cubicDist_zero.differentiableAt

/-- `∂₁⁺ cubicDist(0, 0) = 0`. -/
theorem partial1Pos_cubicDist_zero : partial1Pos cubicDist (0, 0) = 0 := by
  rw [partial1Pos_apply,
    (hasRightDirDerivAt_of_hasFDerivAt hasFDerivAt_cubicDist_zero).rightDirDeriv_eq]
  simp

/-- `∂₂⁺ cubicDist(0, 0) = 0`. -/
theorem partial2Pos_cubicDist_zero : partial2Pos cubicDist (0, 0) = 0 := by
  rw [partial2Pos_apply,
    (hasRightDirDerivAt_of_hasFDerivAt hasFDerivAt_cubicDist_zero).rightDirDeriv_eq]
  simp

/-- `∂₁⁻ cubicDist(0, 0) = 0`. -/
theorem partial1Neg_cubicDist_zero : partial1Neg cubicDist (0, 0) = 0 := by
  rw [partial1Neg_apply,
    (hasRightDirDerivAt_of_hasFDerivAt hasFDerivAt_cubicDist_zero).rightDirDeriv_eq]
  simp

/-- `∂₂⁻ cubicDist(0, 0) = 0`. -/
theorem partial2Neg_cubicDist_zero : partial2Neg cubicDist (0, 0) = 0 := by
  rw [partial2Neg_apply,
    (hasRightDirDerivAt_of_hasFDerivAt hasFDerivAt_cubicDist_zero).rightDirDeriv_eq]
  simp

/-- Disproof of Corollary `cor1` (`DR.tex` lines 1353–1355): a continuous distance `d` with
`d|_X` differentiable can still be differentiable at an isolated point of `Δ`. -/
theorem not_forall_not_differentiableAt_diag :
    ¬ ∀ d : ℝ × ℝ → ℝ, IsDistance d → Continuous d → DifferentiableOn ℝ d upperHalfPlane →
      ∀ p ∈ diagSet, ¬ DifferentiableAt ℝ d p := by
  intro h
  exact h cubicDist isDistance_cubicDist continuous_cubicDist
    differentiableOn_upperHalfPlane_cubicDist (0, 0) (mem_diagSet.2 rfl)
    differentiableAt_cubicDist_zero

/-- Disproof of Remark L1368 (`DR.tex` lines 1368–1369): the one-sided diagonal derivatives
can vanish at a point of `Δ` (e.g. `cubicDist` at `(0, 0)`). -/
theorem not_forall_pos_partial_diag :
    ¬ ∀ d : ℝ × ℝ → ℝ, IsDistance d → Continuous d → DifferentiableOn ℝ d upperHalfPlane →
      ∀ x : ℝ, 0 < partial1Pos d (x, x) ∧ 0 < partial2Pos d (x, x) ∧
        0 < partial1Neg d (x, x) ∧ 0 < partial2Neg d (x, x) := by
  intro h
  have h0 := (h cubicDist isDistance_cubicDist continuous_cubicDist
    differentiableOn_upperHalfPlane_cubicDist 0).1
  rw [partial1Pos_cubicDist_zero] at h0
  exact lt_irrefl 0 h0

/-! ### Sharp repairs of Corollary `cor1` and Remark L1368 -/

private lemma eq_zero_of_partial2_diag_zero_on_Ioo {d : ℝ × ℝ → ℝ}
    (hd : IsDistance d) (hdiff : DifferentiableOn ℝ d upperHalfPlane)
    {a b : ℝ} (hab : a < b)
    (hzero : ∀ z ∈ Ioo a b, partial2Pos d (z, z) = 0 ∧ partial2Neg d (z, z) = 0) : False := by
  have hsymm := hd.isSymmetricDist
  have hdiffY := differentiableOn_lowerHalfPlane_of_symm hsymm hdiff
  set y : ℝ := a + (b - a) / 3
  set x : ℝ := a + 2 * (b - a) / 3
  have hay : a < y := by dsimp [y]; linarith
  have hyx : y < x := by dsimp [y, x]; linarith
  have hxb : x < b := by dsimp [x]; linarith
  let g : ℝ → ℝ := fun z ↦ d (x, z)
  have hg_cont : ContinuousOn g (Icc y x) := by
    refine hdiffY.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn ?_
    intro z hz
    exact mem_lowerHalfPlane.2 hz.2
  have hg_deriv : ∀ z ∈ Ioo y x, HasDerivAt g 0 z := by
    intro z hz
    have hd_at : DifferentiableAt ℝ d (x, z) := differentiableAt_of_ne hsymm hdiff hz.2.ne'
    have hline : HasDerivAt (fun t : ℝ ↦ (x, t)) (0, 1) z :=
      (hasDerivAt_const z x).prodMk (hasDerivAt_id z)
    have hcomp : HasDerivAt g (fderiv ℝ d (x, z) (0, 1)) z :=
      hd_at.hasFDerivAt.comp_hasDerivAt z hline
    have hz_ab : z ∈ Ioo a b := ⟨lt_trans hay hz.1, lt_trans hz.2 hxb⟩
    have h2pos := (abs_partial2_le_diag hd hdiff x z).2
    rw [(hzero z hz_ab).1, abs_zero, abs_nonpos_iff,
      partial2Pos_eq_fderiv_of_differentiableAt hd_at] at h2pos
    simpa [h2pos] using hcomp
  obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope g 0 hyx hg_cont hg_deriv
  have hgx_eq : g x = g y := by
    have hne : x - y ≠ 0 := sub_ne_zero.2 hyx.ne'
    have hnum : 0 = g x - g y := by
      have hmul := congr_arg (· * (x - y)) hc
      simpa [div_mul_cancel₀ (g x - g y) hne] using hmul
    linarith
  have hdxy : d (x, y) = 0 := by
    change d (x, x) = d (x, y) at hgx_eq
    rw [hd.self x] at hgx_eq
    exact hgx_eq.symm
  exact hyx.ne ((hd.eq_zero_iff x y).1 hdxy).symm

/-- Sharp repair of Corollary `cor1`: if `d` is a distance on `ℝ` with `d|_X` differentiable,
then `d` cannot be differentiable at every point of any open interval `(a, b)` on the diagonal. -/
theorem not_forall_differentiableAt_diag_on_Ioo {d : ℝ × ℝ → ℝ}
    (hd : IsDistance d) (hdiff : DifferentiableOn ℝ d upperHalfPlane)
    {a b : ℝ} (hab : a < b) :
    ¬ ∀ z ∈ Ioo a b, DifferentiableAt ℝ d (z, z) := by
  intro hall
  refine eq_zero_of_partial2_diag_zero_on_Ioo hd hdiff hab fun z hz ↦ ?_
  have hfd_zero := fderiv_diag_eq_zero hd z
  constructor
  · rw [partial2Pos_eq_fderiv_of_differentiableAt (hall z hz), hfd_zero]; simp
  · rw [partial2Neg_eq_neg_fderiv_of_differentiableAt (hall z hz), hfd_zero]; simp

/-- Sharp repair of Remark L1368: on every nonempty open interval `(a, b)`, there exists
`z ∈ (a, b)` with `0 < ∂₁⁺ d(z, z)` and `¬ DifferentiableAt ℝ d (z, z)`. -/
theorem exists_pos_partial1Pos_diag_on_Ioo {d : ℝ × ℝ → ℝ}
    (hd : IsDistance d) (hdiff : DifferentiableOn ℝ d upperHalfPlane)
    {a b : ℝ} (hab : a < b) :
    ∃ z ∈ Ioo a b, 0 < partial1Pos d (z, z) ∧ ¬ DifferentiableAt ℝ d (z, z) := by
  by_contra hnone
  push Not at hnone
  have hsymm := hd.isSymmetricDist
  refine eq_zero_of_partial2_diag_zero_on_Ioo hd hdiff hab fun z hz ↦ ?_
  have h1le : partial1Pos d (z, z) ≤ 0 := by
    by_contra hlt
    push Not at hlt
    have h0 := partial1Pos_diag_eq_zero_of_differentiableAt hd (hnone z hz hlt)
    linarith
  have h1zero : partial1Pos d (z, z) = 0 :=
    le_antisymm h1le (partial1Pos_diag_nonneg hd hdiff z)
  have h2pos : partial2Pos d (z, z) = 0 := by
    rw [← partial1Pos_diag_eq_partial2Pos hsymm z]
    exact h1zero
  have h2neg : partial2Neg d (z, z) = 0 := by
    rw [← partial1Neg_diag_eq_partial2Neg hsymm z, partial1Neg_diag_eq_partial2Pos hd hdiff z]
    exact h2pos
  exact ⟨h2pos, h2neg⟩

/-- Simultaneous repair of all four directional derivative inequalities in Remark L1368: on every
nonempty open interval `(a, b)`, there exists `z ∈ (a, b)` where all four one-sided diagonal
partial derivatives are strictly positive and `d` is non-differentiable. -/
theorem exists_pos_partial_diag_on_Ioo {d : ℝ × ℝ → ℝ}
    (hd : IsDistance d) (hdiff : DifferentiableOn ℝ d upperHalfPlane)
    {a b : ℝ} (hab : a < b) :
    ∃ z ∈ Ioo a b,
      0 < partial1Pos d (z, z) ∧ 0 < partial2Pos d (z, z) ∧
      0 < partial1Neg d (z, z) ∧ 0 < partial2Neg d (z, z) ∧
      ¬ DifferentiableAt ℝ d (z, z) := by
  obtain ⟨z, hz, h1pos, hndiff⟩ := exists_pos_partial1Pos_diag_on_Ioo hd hdiff hab
  have hsymm := hd.isSymmetricDist
  have h2pos : 0 < partial2Pos d (z, z) := by
    rwa [← partial1Pos_diag_eq_partial2Pos hsymm z]
  have h1neg : 0 < partial1Neg d (z, z) := by
    rwa [partial1Neg_diag_eq_partial2Pos hd hdiff z]
  have h2neg : 0 < partial2Neg d (z, z) := by
    rwa [← partial1Neg_diag_eq_partial2Neg hsymm z]
  exact ⟨z, hz, h1pos, h2pos, h1neg, h2neg, hndiff⟩

end Papers.arxiv_2305_13251
