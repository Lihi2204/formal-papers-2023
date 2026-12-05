/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Mielke, "Non-equilibrium steady
   states as saddle points and EDP-convergence for slow-fast gradient systems",
   arXiv:2303.07175, https://arxiv.org/abs/2303.07175, DOI: https://doi.org/10.1063/5.0149910.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Membrane Coordinate Diffeomorphisms and Harmonic Mean Matrix Helpers

Concrete building blocks for Section 5.1 (diffusive membrane limit `\label{su:DiffMembrPDE}`) of
`NESS_saddle20231005.ltx`:

1. The piecewise-affine coordinate rescaling maps `psiEps` and `phiEps` between `(-2, 2)` and
   `(-1 - ε, 1 + ε)`, mapping `[-1, 1]` onto `[-ε, ε]`, together with their mutual inverse
   identities, strict monotonicity, global continuity, open/closed interval bijections, and
   piecewise derivatives.
2. Positive-definiteness and continuity helpers for matrix-valued maps and the harmonic mean matrix
   `harmonicMeanMatrix` (`\bbH_K = (∫_{-1}^1 K(x)^{-1} dx)^{-1}`).

## Main declarations

* `psiEps`, `phiEps`, `psiEps_def`, `phiEps_def`, `phiEps_psiEps`, `psiEps_phiEps`,
  `strictMono_psiEps`, `strictMono_phiEps`, `continuous_psiEps`, `continuous_phiEps`,
  `bijOn_psiEps_Ioo`, `bijOn_phiEps_Ioo`, `bijOn_psiEps_Icc`, `bijOn_phiEps_Icc`,
  `hasDerivAt_psiEps_of_mem_Ioo`, `hasDerivAt_psiEps_of_one_lt`, `hasDerivAt_psiEps_of_lt_neg_one`,
  `hasDerivAt_phiEps_of_mem_Ioo`, `hasDerivAt_phiEps_of_lt`, `hasDerivAt_phiEps_of_lt_neg`.
* `matrixPosDef_of_isSymm_of_uniform_lower`, `continuousOn_matrix_inv_of_posDef`,
  `harmonicMeanMatrix`, `harmonicMeanMatrix_def`, `harmonicMeanMatrix_posDef`,
  `harmonicMeanMatrix_posDef_of_continuousOn`, `harmonicMeanMatrix_posDef_of_uniform`.

## Source correspondence

Anchored to `NESS_saddle20231005.ltx`:
* Subsection `\label{su:DiffMembrPDE}`, `\eqref{eq:psieps.phieps}` (lines 1962–1971):
  `psiEps` and `phiEps`.
* Lines 1992–1994 and `\eqref{eq:DiffMembEff}` (lines 2168–2170):
  `matrixPosDef_of_isSymm_of_uniform_lower` and `harmonicMeanMatrix`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2303_07175

noncomputable section

/-! ### Membrane Coordinate Maps -/

section MembraneMaps

/-- Rescaling diffeomorphism `ψ_ε : (-2, 2) → (-1 - ε, 1 + ε)` mapping the membrane `[-1, 1]`
to `[-ε, ε]`. -/
def psiEps (ε x : ℝ) : ℝ :=
  if 1 ≤ x then x + ε - 1 else if x ≤ -1 then x - ε + 1 else ε * x

/-- Inverse rescaling diffeomorphism `φ_ε : (-1 - ε, 1 + ε) → (-2, 2)` mapping `[-ε, ε]`
to `[-1, 1]`. -/
def phiEps (ε y : ℝ) : ℝ :=
  if ε ≤ y then y - ε + 1 else if y ≤ -ε then y + ε - 1 else y / ε

theorem psiEps_def (ε x : ℝ) :
    psiEps ε x = if 1 ≤ x then x + ε - 1 else if x ≤ -1 then x - ε + 1 else ε * x := rfl

theorem phiEps_def (ε y : ℝ) :
    phiEps ε y = if ε ≤ y then y - ε + 1 else if y ≤ -ε then y + ε - 1 else y / ε := rfl

theorem psiEps_of_one_le {ε x : ℝ} (hx : 1 ≤ x) : psiEps ε x = x + ε - 1 := by
  simp [psiEps_def, hx]

theorem psiEps_of_le_neg_one {ε x : ℝ} (hx : x ≤ -1) : psiEps ε x = x - ε + 1 := by
  have hnot : ¬ (1 : ℝ) ≤ x := by linarith
  simp [psiEps_def, hnot, hx]

theorem psiEps_of_mem_Icc {ε x : ℝ} (hx₁ : -1 ≤ x) (hx₂ : x ≤ 1) : psiEps ε x = ε * x := by
  rcases hx₂.eq_or_lt with rfl | hx₂lt
  · simp [psiEps_def]
  · rcases hx₁.eq_or_lt with rfl | hx₁lt
    · simp only [psiEps_def]; norm_num; ring
    · simp [psiEps_def, not_le.mpr hx₂lt, not_le.mpr hx₁lt]

@[simp] theorem psiEps_zero (ε : ℝ) : psiEps ε 0 = 0 := by
  rw [psiEps_of_mem_Icc (by norm_num) (by norm_num), mul_zero]

@[simp] theorem psiEps_one (ε : ℝ) : psiEps ε 1 = ε := by rw [psiEps_of_one_le le_rfl]; ring

@[simp] theorem psiEps_neg_one (ε : ℝ) : psiEps ε (-1) = -ε := by
  rw [psiEps_of_le_neg_one le_rfl]; ring

@[simp] theorem psiEps_two (ε : ℝ) : psiEps ε 2 = 1 + ε := by
  rw [psiEps_of_one_le (by norm_num)]; ring

@[simp] theorem psiEps_neg_two (ε : ℝ) : psiEps ε (-2) = -1 - ε := by
  rw [psiEps_of_le_neg_one (by norm_num)]; ring

theorem psiEps_neg (ε x : ℝ) : psiEps ε (-x) = -psiEps ε x := by
  rcases le_total 1 x with hx1 | hx1
  · rw [psiEps_of_one_le hx1, psiEps_of_le_neg_one (by linarith)]; ring
  · rcases le_total x (-1) with hxm | hxm
    · rw [psiEps_of_le_neg_one hxm, psiEps_of_one_le (by linarith)]; ring
    · rw [psiEps_of_mem_Icc hxm hx1, psiEps_of_mem_Icc (by linarith) (by linarith)]; ring

theorem phiEps_of_le {ε y : ℝ} (hy : ε ≤ y) : phiEps ε y = y - ε + 1 := by
  simp [phiEps_def, hy]

theorem phiEps_of_le_neg {ε y : ℝ} (hε : 0 < ε) (hy : y ≤ -ε) : phiEps ε y = y + ε - 1 := by
  have hnot : ¬ ε ≤ y := by linarith
  simp [phiEps_def, hnot, hy]

theorem phiEps_of_mem_Icc {ε y : ℝ} (hε : 0 < ε) (hy₁ : -ε ≤ y) (hy₂ : y ≤ ε) :
    phiEps ε y = y / ε := by
  rcases hy₂.eq_or_lt with rfl | hy₂lt
  · simp [phiEps_def, div_self hε.ne']
  · rcases hy₁.eq_or_lt with rfl | hy₁lt
    · rw [phiEps_of_le_neg hε le_rfl, neg_div, div_self hε.ne']; ring
    · simp [phiEps_def, not_le.mpr hy₂lt, not_le.mpr hy₁lt]

@[simp] theorem phiEps_zero {ε : ℝ} (hε : 0 < ε) : phiEps ε 0 = 0 := by
  rw [phiEps_of_mem_Icc hε (by linarith) (by linarith), zero_div]

@[simp] theorem phiEps_psiEps {ε : ℝ} (hε : 0 < ε) (x : ℝ) : phiEps ε (psiEps ε x) = x := by
  rcases le_total 1 x with hx1 | hx1
  · rw [psiEps_of_one_le hx1, phiEps_of_le (by linarith)]; ring
  · rcases le_total x (-1) with hxm | hxm
    · rw [psiEps_of_le_neg_one hxm, phiEps_of_le_neg hε (by linarith)]; ring
    · rw [psiEps_of_mem_Icc hxm hx1,
        phiEps_of_mem_Icc hε (by nlinarith) (by nlinarith), mul_div_cancel_left₀ x hε.ne']

@[simp] theorem psiEps_phiEps {ε : ℝ} (hε : 0 < ε) (y : ℝ) : psiEps ε (phiEps ε y) = y := by
  rcases le_total ε y with hy1 | hy1
  · rw [phiEps_of_le hy1, psiEps_of_one_le (by linarith)]; ring
  · rcases le_total y (-ε) with hym | hym
    · rw [phiEps_of_le_neg hε hym, psiEps_of_le_neg_one (by linarith)]; ring
    · rw [phiEps_of_mem_Icc hε hym hy1,
        psiEps_of_mem_Icc (by rwa [le_div_iff₀ hε, neg_one_mul]) (by rwa [div_le_one hε]),
        mul_div_cancel₀ y hε.ne']

/-- Strict monotonicity of `psiEps ε` on `ℝ` for `0 < ε`. -/
theorem strictMono_psiEps {ε : ℝ} (hε : 0 < ε) : StrictMono (psiEps ε) := by
  intro x₁ x₂ hx
  rcases le_total 1 x₁ with h1 | h1 <;> rcases le_total 1 x₂ with h2 | h2
  · rw [psiEps_of_one_le h1, psiEps_of_one_le h2]; linarith
  · exfalso; linarith
  · rcases le_total x₁ (-1) with h1m | h1m
    · rw [psiEps_of_le_neg_one h1m, psiEps_of_one_le h2]; linarith
    · rw [psiEps_of_mem_Icc h1m h1, psiEps_of_one_le h2]
      rcases h1.eq_or_lt with rfl | h1lt
      · linarith
      · have hmul : ε * x₁ < ε * 1 := mul_lt_mul_of_pos_left h1lt hε; linarith
  · rcases le_total x₁ (-1) with h1m | h1m <;> rcases le_total x₂ (-1) with h2m | h2m
    · rw [psiEps_of_le_neg_one h1m, psiEps_of_le_neg_one h2m]; linarith
    · rw [psiEps_of_le_neg_one h1m, psiEps_of_mem_Icc h2m h2]
      rcases h2m.eq_or_lt with rfl | h2mlt
      · linarith
      · have hmul : ε * (-1) < ε * x₂ := mul_lt_mul_of_pos_left h2mlt hε; linarith
    · exfalso; linarith
    · rw [psiEps_of_mem_Icc h1m h1, psiEps_of_mem_Icc h2m h2]
      exact mul_lt_mul_of_pos_left hx hε

/-- Strict monotonicity of `phiEps ε` on `ℝ` for `0 < ε`. -/
theorem strictMono_phiEps {ε : ℝ} (hε : 0 < ε) : StrictMono (phiEps ε) := by
  intro y₁ y₂ hy
  by_contra hle
  push Not at hle
  have hmono := (strictMono_psiEps hε).monotone hle
  rw [psiEps_phiEps hε, psiEps_phiEps hε] at hmono
  linarith

/-- Global continuity of `psiEps ε` for every `ε : ℝ`. -/
theorem continuous_psiEps (ε : ℝ) : Continuous (psiEps ε) := by
  have h1 : ContinuousOn (psiEps ε) (Set.Iic (-1)) :=
    (continuous_id.sub continuous_const |>.add continuous_const).continuousOn.congr
      fun x hx ↦ psiEps_of_le_neg_one hx
  have h2 : ContinuousOn (psiEps ε) (Set.Icc (-1) 1) :=
    (continuous_const.mul continuous_id).continuousOn.congr fun x hx ↦ psiEps_of_mem_Icc hx.1 hx.2
  have h3 : ContinuousOn (psiEps ε) (Set.Ici 1) :=
    (continuous_id.add continuous_const |>.sub continuous_const).continuousOn.congr
      fun x hx ↦ psiEps_of_one_le hx
  have h123 : ContinuousOn (psiEps ε) ((Set.Iic (-1) ∪ Set.Icc (-1) 1) ∪ Set.Ici 1) :=
    (h1.union_of_isClosed h2 isClosed_Iic isClosed_Icc).union_of_isClosed h3
      (isClosed_Iic.union isClosed_Icc) isClosed_Ici
  have huniv : (Set.Iic (-1 : ℝ) ∪ Set.Icc (-1 : ℝ) 1) ∪ Set.Ici (1 : ℝ) = Set.univ := by
    ext x
    simp only [Set.mem_union, Set.mem_Iic, Set.mem_Icc, Set.mem_Ici, Set.mem_univ, iff_true]
    rcases le_total x (-1 : ℝ) with hx1 | hx1
    · exact Or.inl (Or.inl hx1)
    · rcases le_total x (1 : ℝ) with hx2 | hx2
      · exact Or.inl (Or.inr ⟨hx1, hx2⟩)
      · exact Or.inr hx2
  rw [huniv] at h123
  exact continuousOn_univ.mp h123

/-- Global continuity of `phiEps ε` for `0 < ε`. -/
theorem continuous_phiEps {ε : ℝ} (hε : 0 < ε) : Continuous (phiEps ε) := by
  have h1 : ContinuousOn (phiEps ε) (Set.Iic (-ε)) :=
    (continuous_id.add continuous_const |>.sub continuous_const).continuousOn.congr
      fun y hy ↦ phiEps_of_le_neg hε hy
  have h2 : ContinuousOn (phiEps ε) (Set.Icc (-ε) ε) :=
    (continuous_id.div_const ε).continuousOn.congr fun y hy ↦ phiEps_of_mem_Icc hε hy.1 hy.2
  have h3 : ContinuousOn (phiEps ε) (Set.Ici ε) :=
    (continuous_id.sub continuous_const |>.add continuous_const).continuousOn.congr
      fun y hy ↦ phiEps_of_le hy
  have h123 : ContinuousOn (phiEps ε) ((Set.Iic (-ε) ∪ Set.Icc (-ε) ε) ∪ Set.Ici ε) :=
    (h1.union_of_isClosed h2 isClosed_Iic isClosed_Icc).union_of_isClosed h3
      (isClosed_Iic.union isClosed_Icc) isClosed_Ici
  have huniv : (Set.Iic (-ε) ∪ Set.Icc (-ε) ε) ∪ Set.Ici ε = Set.univ := by
    ext y
    simp only [Set.mem_union, Set.mem_Iic, Set.mem_Icc, Set.mem_Ici, Set.mem_univ, iff_true]
    rcases le_total y (-ε) with hy1 | hy1
    · exact Or.inl (Or.inl hy1)
    · rcases le_total y ε with hy2 | hy2
      · exact Or.inl (Or.inr ⟨hy1, hy2⟩)
      · exact Or.inr hy2
  rw [huniv] at h123
  exact continuousOn_univ.mp h123

/-- Bijection of `psiEps ε` from `(-2, 2)` onto `(-1 - ε, 1 + ε)` for `0 < ε`. -/
theorem bijOn_psiEps_Ioo {ε : ℝ} (hε : 0 < ε) :
    Set.BijOn (psiEps ε) (Set.Ioo (-2) 2) (Set.Ioo (-1 - ε) (1 + ε)) := by
  refine ⟨fun x hx ↦ ⟨?_, ?_⟩, (strictMono_psiEps hε).injective.injOn, fun y hy ↦ ?_⟩
  · rw [← psiEps_neg_two ε]; exact strictMono_psiEps hε hx.1
  · rw [← psiEps_two ε]; exact strictMono_psiEps hε hx.2
  · refine ⟨phiEps ε y, ⟨?_, ?_⟩, psiEps_phiEps hε y⟩
    · rw [← phiEps_psiEps hε (-2), psiEps_neg_two]; exact strictMono_phiEps hε hy.1
    · rw [← phiEps_psiEps hε 2, psiEps_two]; exact strictMono_phiEps hε hy.2

/-- Bijection of `phiEps ε` from `(-1 - ε, 1 + ε)` onto `(-2, 2)` for `0 < ε`. -/
theorem bijOn_phiEps_Ioo {ε : ℝ} (hε : 0 < ε) :
    Set.BijOn (phiEps ε) (Set.Ioo (-1 - ε) (1 + ε)) (Set.Ioo (-2) 2) := by
  refine ⟨fun y hy ↦ ⟨?_, ?_⟩, (strictMono_phiEps hε).injective.injOn, fun x hx ↦ ?_⟩
  · rw [← phiEps_psiEps hε (-2), psiEps_neg_two]; exact strictMono_phiEps hε hy.1
  · rw [← phiEps_psiEps hε 2, psiEps_two]; exact strictMono_phiEps hε hy.2
  · refine ⟨psiEps ε x, ⟨?_, ?_⟩, phiEps_psiEps hε x⟩
    · rw [← psiEps_neg_two ε]; exact strictMono_psiEps hε hx.1
    · rw [← psiEps_two ε]; exact strictMono_psiEps hε hx.2

/-- Bijection of `psiEps ε` from `[-2, 2]` onto `[-1 - ε, 1 + ε]` for `0 < ε`. -/
theorem bijOn_psiEps_Icc {ε : ℝ} (hε : 0 < ε) :
    Set.BijOn (psiEps ε) (Set.Icc (-2) 2) (Set.Icc (-1 - ε) (1 + ε)) := by
  refine ⟨fun x hx ↦ ⟨?_, ?_⟩, (strictMono_psiEps hε).injective.injOn, fun y hy ↦ ?_⟩
  · rw [← psiEps_neg_two ε]; exact (strictMono_psiEps hε).monotone hx.1
  · rw [← psiEps_two ε]; exact (strictMono_psiEps hε).monotone hx.2
  · refine ⟨phiEps ε y, ⟨?_, ?_⟩, psiEps_phiEps hε y⟩
    · rw [← phiEps_psiEps hε (-2), psiEps_neg_two]; exact (strictMono_phiEps hε).monotone hy.1
    · rw [← phiEps_psiEps hε 2, psiEps_two]; exact (strictMono_phiEps hε).monotone hy.2

/-- Bijection of `phiEps ε` from `[-1 - ε, 1 + ε]` onto `[-2, 2]` for `0 < ε`. -/
theorem bijOn_phiEps_Icc {ε : ℝ} (hε : 0 < ε) :
    Set.BijOn (phiEps ε) (Set.Icc (-1 - ε) (1 + ε)) (Set.Icc (-2) 2) := by
  refine ⟨fun y hy ↦ ⟨?_, ?_⟩, (strictMono_phiEps hε).injective.injOn, fun x hx ↦ ?_⟩
  · rw [← phiEps_psiEps hε (-2), psiEps_neg_two]; exact (strictMono_phiEps hε).monotone hy.1
  · rw [← phiEps_psiEps hε 2, psiEps_two]; exact (strictMono_phiEps hε).monotone hy.2
  · refine ⟨psiEps ε x, ⟨?_, ?_⟩, phiEps_psiEps hε x⟩
    · rw [← psiEps_neg_two ε]; exact (strictMono_psiEps hε).monotone hx.1
    · rw [← psiEps_two ε]; exact (strictMono_psiEps hε).monotone hx.2

/-- Piecewise derivative of `psiEps ε` on `(-1, 1)` equals `ε`. -/
theorem hasDerivAt_psiEps_of_mem_Ioo {ε x : ℝ} (hx : x ∈ Set.Ioo (-1) 1) :
    HasDerivAt (psiEps ε) ε x := by
  have h : HasDerivAt (fun t : ℝ ↦ ε * t) ε x := by simpa using (hasDerivAt_id x).const_mul ε
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds hx] with t ht using psiEps_of_mem_Icc ht.1.le ht.2.le

/-- Piecewise derivative of `psiEps ε` on `(1, ∞)` equals `1`. -/
theorem hasDerivAt_psiEps_of_one_lt {ε x : ℝ} (hx : 1 < x) :
    HasDerivAt (psiEps ε) 1 x := by
  have h : HasDerivAt (fun t : ℝ ↦ t + ε - 1) 1 x := by
    simpa using ((hasDerivAt_id x).add_const ε).sub_const 1
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioi.mem_nhds hx] with t ht using psiEps_of_one_le (le_of_lt ht)

/-- Piecewise derivative of `psiEps ε` on `(-∞, -1)` equals `1`. -/
theorem hasDerivAt_psiEps_of_lt_neg_one {ε x : ℝ} (hx : x < -1) :
    HasDerivAt (psiEps ε) 1 x := by
  have h : HasDerivAt (fun t : ℝ ↦ t - ε + 1) 1 x := by
    simpa using ((hasDerivAt_id x).sub_const ε).add_const 1
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Iio.mem_nhds hx] with t ht using psiEps_of_le_neg_one (le_of_lt ht)

/-- Piecewise derivative of `phiEps ε` on `(-ε, ε)` equals `ε⁻¹` when `0 < ε`. -/
theorem hasDerivAt_phiEps_of_mem_Ioo {ε y : ℝ} (hε : 0 < ε) (hy : y ∈ Set.Ioo (-ε) ε) :
    HasDerivAt (phiEps ε) ε⁻¹ y := by
  have h : HasDerivAt (fun t : ℝ ↦ t / ε) ε⁻¹ y := by simpa using (hasDerivAt_id y).div_const ε
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds hy] with t ht using phiEps_of_mem_Icc hε ht.1.le ht.2.le

/-- Piecewise derivative of `phiEps ε` on `(ε, ∞)` equals `1`. -/
theorem hasDerivAt_phiEps_of_lt {ε y : ℝ} (hy : ε < y) :
    HasDerivAt (phiEps ε) 1 y := by
  have h : HasDerivAt (fun t : ℝ ↦ t - ε + 1) 1 y := by
    simpa using ((hasDerivAt_id y).sub_const ε).add_const 1
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioi.mem_nhds hy] with t ht using phiEps_of_le (le_of_lt ht)

/-- Piecewise derivative of `phiEps ε` on `(-∞, -ε)` equals `1` when `0 < ε`. -/
theorem hasDerivAt_phiEps_of_lt_neg {ε y : ℝ} (hε : 0 < ε) (hy : y < -ε) :
    HasDerivAt (phiEps ε) 1 y := by
  have h : HasDerivAt (fun t : ℝ ↦ t + ε - 1) 1 y := by
    simpa using ((hasDerivAt_id y).add_const ε).sub_const 1
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Iio.mem_nhds hy] with t ht using phiEps_of_le_neg hε (le_of_lt ht)

end MembraneMaps

/-! ### Harmonic Mean Matrix Helpers -/

section HarmonicMeanMatrix

open scoped Matrix

/-- A real symmetric matrix satisfying a uniform quadratic lower bound
`κ * (v ⬝ᵥ v) ≤ v ⬝ᵥ (M *ᵥ v)` with `κ > 0` is positive definite (`Matrix.PosDef`). -/
theorem matrixPosDef_of_isSymm_of_uniform_lower {n : ℕ} {κ : ℝ} (hκ : 0 < κ)
    {M : Matrix (Fin n) (Fin n) ℝ} (hMs : M.IsSymm)
    (hMlb : ∀ v : Fin n → ℝ, κ * (v ⬝ᵥ v) ≤ v ⬝ᵥ (M *ᵥ v)) : M.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (Matrix.isHermitian_iff_isSymm.mpr hMs) ?_
  intro v hv
  have hvv_nn : 0 ≤ v ⬝ᵥ v := Fintype.sum_nonneg fun i ↦ mul_self_nonneg (v i)
  have hvv : 0 < v ⬝ᵥ v := lt_of_le_of_ne hvv_nn (Ne.symm (mt dotProduct_self_eq_zero.mp hv))
  simpa using (mul_pos hκ hvv).trans_le (hMlb v)

/-- Pointwise inversion preserves `ContinuousOn` for matrix-valued maps taking positive-definite
values. -/
theorem continuousOn_matrix_inv_of_posDef {n : ℕ} {s : Set ℝ}
    {K : ℝ → Matrix (Fin n) (Fin n) ℝ} (hKc : ContinuousOn K s)
    (hKpos : ∀ x ∈ s, (K x).PosDef) : ContinuousOn (fun x ↦ (K x)⁻¹) s := by
  rw [continuousOn_iff_continuous_domRestrict] at hKc ⊢
  have hdet : Continuous (fun x : s ↦ (K x.1).det) := hKc.matrix_det
  have hadj : Continuous (fun x : s ↦ (K x.1).adjugate) := hKc.matrix_adjugate
  have hinv_det : Continuous (fun x : s ↦ (K x.1).det⁻¹) :=
    hdet.inv₀ fun x ↦ ((hKpos x.1 x.2).det_pos).ne'
  have hfun : s.domRestrict (fun x ↦ (K x)⁻¹) = fun x : s ↦ (K x.1).det⁻¹ • (K x.1).adjugate := by
    ext x i j
    change (K x.1)⁻¹ i j = ((K x.1).det⁻¹ • (K x.1).adjugate) i j
    rw [Matrix.inv_def, Ring.inverse_eq_inv']
  rw [hfun]
  exact hinv_det.smul hadj

/-- Harmonic mean matrix `\bbH_K = (∫_{-1}^1 K(x)^{-1} dx)^{-1}` defined entrywise. -/
def harmonicMeanMatrix {n : ℕ} (K : ℝ → Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (Matrix.of fun i j ↦ ∫ x in (-1 : ℝ)..1, (K x)⁻¹ i j)⁻¹

theorem harmonicMeanMatrix_def {n : ℕ} (K : ℝ → Matrix (Fin n) (Fin n) ℝ) :
    harmonicMeanMatrix K = (Matrix.of fun i j ↦ ∫ x in (-1 : ℝ)..1, (K x)⁻¹ i j)⁻¹ := rfl

/-- If `K` takes positive-definite values on `[-1, 1]` and every entry of `x ↦ (K x)⁻¹` is
interval integrable on `(-1)..1`, then `harmonicMeanMatrix K` is positive definite and
symmetric. -/
theorem harmonicMeanMatrix_posDef {n : ℕ} {K : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hKpos : ∀ x ∈ Set.Icc (-1 : ℝ) 1, (K x).PosDef)
    (hKint : ∀ i j : Fin n,
      IntervalIntegrable (fun x ↦ (K x)⁻¹ i j) MeasureTheory.volume (-1) 1) :
    (harmonicMeanMatrix K).PosDef ∧ (harmonicMeanMatrix K).IsSymm := by
  let I : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦ ∫ x in (-1 : ℝ)..1, (K x)⁻¹ i j
  have hI_symm : I.IsSymm := by
    ext i j
    change (∫ x in (-1 : ℝ)..1, (K x)⁻¹ j i) = ∫ x in (-1 : ℝ)..1, (K x)⁻¹ i j
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    have hx' : x ∈ Set.Icc (-1 : ℝ) 1 := by
      rwa [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hx
    exact (Matrix.isHermitian_iff_isSymm.mp (hKpos x hx').inv.isHermitian).apply i j
  have hI_pos : I.PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos
      (Matrix.isHermitian_iff_isSymm.mpr hI_symm) ?_
    intro v hv
    have hint_row (i : Fin n) : IntervalIntegrable (fun x ↦ ∑ j : Fin n, (K x)⁻¹ i j * v j)
        MeasureTheory.volume (-1) 1 := by
      convert IntervalIntegrable.sum Finset.univ fun j _ ↦ (hKint i j).mul_const (v j)
      simp only [Finset.sum_apply]
    have hint_tot : IntervalIntegrable (fun x ↦ v ⬝ᵥ ((K x)⁻¹ *ᵥ v))
        MeasureTheory.volume (-1) 1 := by
      convert IntervalIntegrable.sum Finset.univ fun i _ ↦ (hint_row i).const_mul (v i)
      simp only [dotProduct, Matrix.mulVec, Finset.sum_apply]
    have hquad : star v ⬝ᵥ (I *ᵥ v) = ∫ x in (-1 : ℝ)..1, v ⬝ᵥ ((K x)⁻¹ *ᵥ v) := by
      simp only [star_trivial, dotProduct, Matrix.mulVec, I, Matrix.of_apply]
      calc
        ∑ i : Fin n, v i * ∑ j : Fin n, (∫ x in (-1 : ℝ)..1, (K x)⁻¹ i j) * v j
            = ∑ i : Fin n, v i * ∑ j : Fin n, ∫ x in (-1 : ℝ)..1, (K x)⁻¹ i j * v j := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              congr 1
              exact Finset.sum_congr rfl fun j _ ↦
                (intervalIntegral.integral_mul_const (v j) (fun x ↦ (K x)⁻¹ i j)).symm
        _ = ∑ i : Fin n, v i * ∫ x in (-1 : ℝ)..1, ∑ j : Fin n, (K x)⁻¹ i j * v j := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [← intervalIntegral.integral_finsetSum fun j _ ↦ (hKint i j).mul_const (v j)]
        _ = ∑ i : Fin n, ∫ x in (-1 : ℝ)..1, v i * ∑ j : Fin n, (K x)⁻¹ i j * v j := by
              refine Finset.sum_congr rfl fun i _ ↦
                (intervalIntegral.integral_const_mul (v i) _).symm
        _ = ∫ x in (-1 : ℝ)..1, ∑ i : Fin n, v i * ∑ j : Fin n, (K x)⁻¹ i j * v j :=
              (intervalIntegral.integral_finsetSum fun i _ ↦ (hint_row i).const_mul (v i)).symm
    rw [hquad]
    refine intervalIntegral.intervalIntegral_pos_of_pos_on hint_tot ?_ (by norm_num)
    intro x hx
    simpa only [star_trivial] using
      (hKpos x (Set.Ioo_subset_Icc_self hx)).inv.dotProduct_mulVec_pos hv
  have hH_pos : (harmonicMeanMatrix K).PosDef := hI_pos.inv
  exact ⟨hH_pos, Matrix.isHermitian_iff_isSymm.mp hH_pos.isHermitian⟩

/-- If `K` is continuous and pointwise positive definite on `[-1, 1]`, then `harmonicMeanMatrix K`
is positive definite and symmetric. -/
theorem harmonicMeanMatrix_posDef_of_continuousOn {n : ℕ}
    {K : ℝ → Matrix (Fin n) (Fin n) ℝ} (hKc : ContinuousOn K (Set.Icc (-1 : ℝ) 1))
    (hKpos : ∀ x ∈ Set.Icc (-1 : ℝ) 1, (K x).PosDef) :
    (harmonicMeanMatrix K).PosDef ∧ (harmonicMeanMatrix K).IsSymm := by
  have hinv := continuousOn_matrix_inv_of_posDef hKc hKpos
  refine harmonicMeanMatrix_posDef hKpos fun i j ↦ ?_
  have hij : ContinuousOn (fun x ↦ (K x)⁻¹ i j) (Set.Icc (-1 : ℝ) 1) :=
    ((continuous_apply_apply i j :
      Continuous fun M : Matrix (Fin n) (Fin n) ℝ ↦ M i j).comp_continuousOn hinv)
  exact hij.intervalIntegrable_of_Icc (by norm_num)

/-- If `K` is continuous, symmetric, and uniformly positive definite on `[-1, 1]`
(`κ * (v ⬝ᵥ v) ≤ v ⬝ᵥ (K x *ᵥ v)` with `0 < κ`), then `harmonicMeanMatrix K` is positive
definite and symmetric. -/
theorem harmonicMeanMatrix_posDef_of_uniform {n : ℕ} {κ : ℝ} (hκ : 0 < κ)
    {K : ℝ → Matrix (Fin n) (Fin n) ℝ} (hKc : ContinuousOn K (Set.Icc (-1 : ℝ) 1))
    (hKunif : ∀ x ∈ Set.Icc (-1 : ℝ) 1,
      (K x).IsSymm ∧ ∀ v : Fin n → ℝ, κ * (v ⬝ᵥ v) ≤ v ⬝ᵥ ((K x) *ᵥ v)) :
    (harmonicMeanMatrix K).PosDef ∧ (harmonicMeanMatrix K).IsSymm :=
  harmonicMeanMatrix_posDef_of_continuousOn hKc fun x hx ↦
    matrixPosDef_of_isSymm_of_uniform_lower hκ (hKunif x hx).1 (hKunif x hx).2

end HarmonicMeanMatrix

section RDSCoeffScaling

/-- Piecewise derivative `φ'_ε` of `phiEps ε` on `(-1 - ε, 1 + ε) \ {-ε, ε}`. -/
def rdsPhiEpsDeriv (ε y : ℝ) : ℝ := if ε ≤ y then 1 else if y ≤ -ε then 1 else ε⁻¹

/-- Definitional equality for `rdsPhiEpsDeriv`. -/
theorem rdsPhiEpsDeriv_def (ε y : ℝ) :
    rdsPhiEpsDeriv ε y = if ε ≤ y then 1 else if y ≤ -ε then 1 else ε⁻¹ := by rfl

/-- Pointwise evaluation formula for `rdsPhiEpsDeriv`. -/
@[simp, grind =]
theorem rdsPhiEpsDeriv_apply (ε y : ℝ) :
    rdsPhiEpsDeriv ε y = if ε ≤ y then 1 else if y ≤ -ε then 1 else ε⁻¹ := by rfl

/-- Pointwise derivative `HasDerivAt (phiEps ε) (rdsPhiEpsDeriv ε y) y` away from `±ε`. -/
theorem hasDerivAt_phiEps_rds {ε y : ℝ} (hε : 0 < ε) (hym : y ≠ -ε) (hyp : y ≠ ε) :
    HasDerivAt (phiEps ε) (rdsPhiEpsDeriv ε y) y := by
  rcases lt_trichotomy ε y with hgt | heq | hlt
  · simpa [rdsPhiEpsDeriv, hgt.le] using hasDerivAt_phiEps_of_lt hgt
  · exact absurd heq.symm hyp
  · rcases lt_trichotomy y (-ε) with hltm | heqm | hgtm
    · simpa [rdsPhiEpsDeriv, not_le.mpr hlt, hltm.le] using hasDerivAt_phiEps_of_lt_neg hε hltm
    · exact absurd heqm hym
    · simpa [rdsPhiEpsDeriv, not_le.mpr hlt, not_le.mpr hgtm] using
        hasDerivAt_phiEps_of_mem_Ioo hε ⟨hgtm, hlt⟩

/-- Erratum counterexample for the coefficient scaling laws: `(phiEps (1/2) y)⁻¹ * K_bar` is
negative at `y = -1/4` and vanishes at `y = 0`, and `psiEps (1/2) 1 = 1/2 ∈ (-1, 1)` maps an outer
point into the membrane instead of `(1, 2)`, whereas `A_bar (phiEps ε y)` and
`(rdsPhiEpsDeriv ε y)⁻¹ * K_bar (phiEps ε y)` are strictly positive on `(-1 - ε, 1 + ε)`. -/
theorem rds_coeff_scaling_counterexample :
    let K_bar : ℝ → ℝ := fun _ ↦ 1
    let A_bar : ℝ → ℝ := fun x ↦ if -1 ≤ x ∧ x ≤ 1 then 1 else 2
    let ε : ℝ := 1 / 2
    (-1 / 4 : ℝ) ∈ Set.Ioo (-1 - ε) (1 + ε) ∧ (0 : ℝ) ∈ Set.Ioo (-1 - ε) (1 + ε) ∧
      (1 : ℝ) ∈ Set.Ioo ε (1 + ε) ∧ phiEps ε (-1 / 4) = -1 / 2 ∧
      (phiEps ε (-1 / 4))⁻¹ * K_bar (phiEps ε (-1 / 4)) < 0 ∧
      phiEps ε 0 = 0 ∧ (phiEps ε 0)⁻¹ * K_bar (phiEps ε 0) = 0 ∧
      psiEps ε 1 ∈ Set.Ioo (-1 : ℝ) 1 ∧ phiEps ε 1 ∈ Set.Ioo (1 : ℝ) 2 ∧
      A_bar (psiEps ε 1) ≠ A_bar (phiEps ε 1) ∧
      ∀ {ε' : ℝ}, 0 < ε' → ∀ {y : ℝ}, y ∈ Set.Ioo (-1 - ε') (1 + ε') →
        ∀ {A₀ K₀ : ℝ → ℝ}, (∀ x ∈ Set.Ioo (-2 : ℝ) 2, 0 < A₀ x ∧ 0 < K₀ x) →
          0 < A₀ (phiEps ε' y) ∧ 0 < (rdsPhiEpsDeriv ε' y)⁻¹ * K₀ (phiEps ε' y) ∧
            (y ≠ -ε' → y ≠ ε' → HasDerivAt (phiEps ε') (rdsPhiEpsDeriv ε' y) y) := by
  intro K_bar A_bar ε; have hε : (0 : ℝ) < ε := by norm_num [ε]
  have hphi_neg : phiEps ε (-1 / 4) = -1 / 2 :=
    by rw [phiEps_of_mem_Icc hε (by norm_num [ε]) (by norm_num [ε])]; norm_num [ε]
  have hpsi_one : psiEps ε 1 = 1 / 2 := by simp [ε]
  have hphi_one : phiEps ε 1 = 3 / 2 := by rw [phiEps_of_le (by norm_num [ε])]; norm_num [ε]
  refine ⟨by norm_num [ε], by norm_num [ε], by norm_num [ε], hphi_neg,
    by rw [hphi_neg]; norm_num [K_bar], phiEps_zero hε, by rw [phiEps_zero hε]; norm_num [K_bar],
    by rw [hpsi_one]; norm_num, by rw [hphi_one]; norm_num,
    by rw [hpsi_one, hphi_one]; simp [A_bar]; norm_num, fun {ε'} hε' {y} hy {A₀ K₀} hAK ↦ ?_⟩
  have hphi_mem := (bijOn_phiEps_Ioo hε').mapsTo hy
  have hderiv_pos : 0 < rdsPhiEpsDeriv ε' y := by dsimp [rdsPhiEpsDeriv]; split_ifs <;> positivity
  exact ⟨(hAK _ hphi_mem).1, mul_pos (inv_pos.2 hderiv_pos) (hAK _ hphi_mem).2,
    fun hym hyp ↦ hasDerivAt_phiEps_rds hε' hym hyp⟩

end RDSCoeffScaling

end

end Papers.arxiv_2303_07175
