/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jinbing Chen, Dmitry E. Pelinovsky, "Bright
   and dark breathers of the Benjamin-Ono equation on the traveling periodic background",
   arXiv:2312.10268 (v1), https://arxiv.org/abs/2312.10268v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_10268.TwoPeriodic

/-!
# Single Bright and Dark Breathers of the Benjamin–Ono Equation

This module formalizes the single bright and dark breather coupling parameter $\beta$ (Eq. (5)),
disjoint bright and dark breather speed regions (Eq. (6)), closed-form single breather profile
$\hat{u}(x, t)$ (Eq. (4)), denominator positivity and global boundedness, and complexified Hirota
functions with half-plane zero-freeness from Jinbing Chen and Dmitry E. Pelinovsky, *Bright and
dark breathers of the Benjamin–Ono equation on the traveling periodic background*
(`arXiv:2312.10268v1`), under standard Lean axioms. The Hirota bilinear PDE proof and zero-locus
analysis live in `SingleBreatherPDE.lean` and `SingleBreatherZeros.lean`.

## Main declarations

- `Papers.arxiv_2312_10268.breatherBeta`,
  `Papers.arxiv_2312_10268.IsBrightBreatherSpeed`,
  `Papers.arxiv_2312_10268.IsDarkBreatherSpeed`: breather coupling parameter
  $\beta = \frac{2 c k}{(c - c_0)^2 - k^2} > 0$ (Eq. (5)) and disjoint bright/dark breather
  speed regions (Eq. (6)).
- `Papers.arxiv_2312_10268.singleBreatherDen`,
  `Papers.arxiv_2312_10268.singleBreatherNum`,
  `Papers.arxiv_2312_10268.singleBreather`: closed-form single breather profile $\hat{u}(x, t)$
  (Eq. (4)), strict denominator positivity `singleBreatherDen_pos`, and global boundedness
  `singleBreather_bounded`.
- `Papers.arxiv_2312_10268.singleBreatherFC`,
  `Papers.arxiv_2312_10268.singleBreatherF'C`,
  `Papers.arxiv_2312_10268.singleBreatherF`,
  `Papers.arxiv_2312_10268.singleBreatherF'`: complexified and real-axis Hirota breather
  functions and half-plane zero-freeness (`singleBreatherF'C_ne_zero_of_im_ge`,
  `singleBreatherFC_ne_zero_of_im_le`).

## Source correspondence

- `BObreathersRev.tex`, lines 123–142 (Section 1, Eqs. (4)–(6))
  and lines 287–296 (Section 2).

## Formalization Notes

None in this module (the zero-locus formula on line 306 is treated in `SingleBreatherZeros.lean`).
-/

public section

namespace Papers.arxiv_2312_10268

open Filter Set Topology Complex Real
open scoped ComplexConjugate

/-! ### 1. Breather Coupling Parameter and Admissible Speed Regions -/

/-- Breather coupling parameter `β = 2 c k / ((c - c₀)^2 - k^2)`. -/
@[expose] noncomputable def breatherBeta (c₀ c k : ℝ) : ℝ :=
  2 * c * k / ((c - c₀) ^ 2 - k ^ 2)

theorem breatherBeta_def (c₀ c k : ℝ) :
    breatherBeta c₀ c k = 2 * c * k / ((c - c₀) ^ 2 - k ^ 2) :=
  rfl

theorem breatherBeta_pos {c₀ c k : ℝ} (hc : 0 < c) (hk : 0 < k) (hreg : k < |c - c₀|) :
    0 < breatherBeta c₀ c k := by
  rw [breatherBeta_def]
  have hsq : k ^ 2 < (c - c₀) ^ 2 := by
    have h1 : k ^ 2 < |c - c₀| ^ 2 := sq_lt_sq.mpr (by rwa [abs_of_pos hk, abs_abs])
    rwa [sq_abs] at h1
  exact div_pos (by positivity) (sub_pos.mpr hsq)

/-- Bright breather speed region `(BB)`: `k > 0`, `φ > 0`, and `c > c₀ + k`. -/
def IsBrightBreatherSpeed (k φ c : ℝ) : Prop :=
  0 < k ∧ 0 < φ ∧ c > c0 k φ + k

@[simp]
theorem isBrightBreatherSpeed_iff (k φ c : ℝ) :
    IsBrightBreatherSpeed k φ c ↔ 0 < k ∧ 0 < φ ∧ c > c0 k φ + k :=
  Iff.rfl

/-- Dark breather speed region `(DB)`: `k > 0`, `φ > 0`, and `0 < c < c₀ - k`. -/
def IsDarkBreatherSpeed (k φ c : ℝ) : Prop :=
  0 < k ∧ 0 < φ ∧ 0 < c ∧ c < c0 k φ - k

@[simp]
theorem isDarkBreatherSpeed_iff (k φ c : ℝ) :
    IsDarkBreatherSpeed k φ c ↔ 0 < k ∧ 0 < φ ∧ 0 < c ∧ c < c0 k φ - k :=
  Iff.rfl

theorem IsBrightBreatherSpeed.c_pos {k φ c : ℝ} (h : IsBrightBreatherSpeed k φ c) : 0 < c := by
  rcases h with ⟨hk, hφ, hc⟩
  linarith [c0_pos hk hφ]

theorem IsBrightBreatherSpeed.abs_sub_c0_gt {k φ c : ℝ} (h : IsBrightBreatherSpeed k φ c) :
    k < |c - c0 k φ| := by
  rcases h with ⟨hk, _, hc⟩
  exact lt_abs.mpr (Or.inl (by linarith))

theorem IsDarkBreatherSpeed.abs_sub_c0_gt {k φ c : ℝ} (h : IsDarkBreatherSpeed k φ c) :
    k < |c - c0 k φ| := by
  rcases h with ⟨_, _, _, hc⟩
  exact lt_abs.mpr (Or.inr (by linarith))

/-- Disjointness of the bright and dark breather speed regions. -/
theorem isBrightBreatherSpeed_disjoint_dark {k φ c : ℝ} :
    ¬ (IsBrightBreatherSpeed k φ c ∧ IsDarkBreatherSpeed k φ c) := by
  rintro ⟨⟨_, _, hbb⟩, ⟨_, _, _, hdb⟩⟩
  linarith

/-- Characterization of admissible positive breather speeds `|c - c₀| > k` as the disjoint union
of the bright breather region `c > c₀ + k` and the dark breather region `0 < c < c₀ - k`. -/
theorem abs_sub_c0_gt_iff {k φ c : ℝ} (hk : 0 < k) (hφ : 0 < φ) (hc : 0 < c) :
    k < |c - c0 k φ| ↔ IsBrightBreatherSpeed k φ c ∨ IsDarkBreatherSpeed k φ c := by
  simp only [isBrightBreatherSpeed_iff, isDarkBreatherSpeed_iff, lt_abs]
  constructor
  · rintro (h1 | h2)
    · exact Or.inl ⟨hk, hφ, by linarith⟩
    · exact Or.inr ⟨hk, hφ, hc, by linarith⟩
  · rintro (⟨_, _, h1⟩ | ⟨_, _, _, h2⟩)
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)

theorem exists_brightBreatherSpeed {k φ : ℝ} (hk : 0 < k) (hφ : 0 < φ) :
    ∃ c : ℝ, IsBrightBreatherSpeed k φ c :=
  ⟨c0 k φ + 2 * k, hk, hφ, by linarith⟩

theorem exists_darkBreatherSpeed {k φ : ℝ} (hk : 0 < k) (hφ : 0 < φ) :
    ∃ c : ℝ, IsDarkBreatherSpeed k φ c := by
  refine ⟨(c0 k φ - k) / 2, hk, hφ, ?_, ?_⟩
  · linarith [c0_gt hk hφ]
  · linarith [c0_gt hk hφ]

/-! ### 2. Single Breather Profile, Positivity, and Boundedness -/

/-- Denominator of the single breather profile `singleBreather k φ ξ₀ c η₀ x t`. -/
@[expose] noncomputable def singleBreatherDen (k φ ξ₀ c η₀ x t : ℝ) : ℝ :=
  let ξ := twCoord (c0 k φ) ξ₀ x t
  let η := twCoord c η₀ x t
  let β := breatherBeta (c0 k φ) c k
  (1 + β ^ 2 + c ^ 2 * η ^ 2) * Real.cosh φ + 2 * β * Real.sinh φ +
    (1 - β ^ 2 + c ^ 2 * η ^ 2) * Real.cos (k * ξ) + 2 * β * c * η * Real.sin (k * ξ)

theorem singleBreatherDen_def (k φ ξ₀ c η₀ x t : ℝ) :
    singleBreatherDen k φ ξ₀ c η₀ x t =
      (1 + breatherBeta (c0 k φ) c k ^ 2 + c ^ 2 * twCoord c η₀ x t ^ 2) * Real.cosh φ +
        2 * breatherBeta (c0 k φ) c k * Real.sinh φ +
        (1 - breatherBeta (c0 k φ) c k ^ 2 + c ^ 2 * twCoord c η₀ x t ^ 2) *
          Real.cos (k * twCoord (c0 k φ) ξ₀ x t) +
        2 * breatherBeta (c0 k φ) c k * c * twCoord c η₀ x t *
          Real.sin (k * twCoord (c0 k φ) ξ₀ x t) :=
  rfl

/-- Numerator of the single breather profile `singleBreather k φ ξ₀ c η₀ x t`. -/
@[expose] noncomputable def singleBreatherNum (k φ ξ₀ c η₀ x t : ℝ) : ℝ :=
  let ξ := twCoord (c0 k φ) ξ₀ x t
  let η := twCoord c η₀ x t
  let β := breatherBeta (c0 k φ) c k
  2 * (c + k * β) * Real.cosh φ +
    (k * (1 + β ^ 2 + c ^ 2 * η ^ 2) + 2 * β * c) * Real.sinh φ +
    2 * c * Real.cos (k * ξ)

theorem singleBreatherNum_def (k φ ξ₀ c η₀ x t : ℝ) :
    singleBreatherNum k φ ξ₀ c η₀ x t =
      2 * (c + k * breatherBeta (c0 k φ) c k) * Real.cosh φ +
        (k * (1 + breatherBeta (c0 k φ) c k ^ 2 + c ^ 2 * twCoord c η₀ x t ^ 2) +
          2 * breatherBeta (c0 k φ) c k * c) * Real.sinh φ +
        2 * c * Real.cos (k * twCoord (c0 k φ) ξ₀ x t) :=
  rfl

/-- Closed-form single bright/dark breather solution `û(x, t)` on the traveling periodic
background. -/
@[expose] noncomputable def singleBreather (k φ ξ₀ c η₀ x t : ℝ) : ℝ :=
  singleBreatherNum k φ ξ₀ c η₀ x t / singleBreatherDen k φ ξ₀ c η₀ x t

theorem singleBreather_def (k φ ξ₀ c η₀ x t : ℝ) :
    singleBreather k φ ξ₀ c η₀ x t =
      singleBreatherNum k φ ξ₀ c η₀ x t / singleBreatherDen k φ ξ₀ c η₀ x t :=
  rfl

/-- Exact sum-of-squares decomposition of `singleBreatherDen`. -/
theorem singleBreatherDen_eq_sum_sq (k φ ξ₀ c η₀ x t : ℝ) :
    singleBreatherDen k φ ξ₀ c η₀ x t =
      (1 + breatherBeta (c0 k φ) c k ^ 2 + c ^ 2 * twCoord c η₀ x t ^ 2) * (Real.cosh φ - 1) +
        2 * breatherBeta (c0 k φ) c k * Real.sinh φ +
        2 * Real.cos (k * twCoord (c0 k φ) ξ₀ x t / 2) ^ 2 +
        2 * (c * twCoord c η₀ x t * Real.cos (k * twCoord (c0 k φ) ξ₀ x t / 2) +
          breatherBeta (c0 k φ) c k * Real.sin (k * twCoord (c0 k φ) ξ₀ x t / 2)) ^ 2 := by
  rw [singleBreatherDen_def]
  have hcos : Real.cos (k * twCoord (c0 k φ) ξ₀ x t) =
      2 * Real.cos (k * twCoord (c0 k φ) ξ₀ x t / 2) ^ 2 - 1 := by
    rw [← Real.cos_two_mul]; congr 1; ring
  have hsin : Real.sin (k * twCoord (c0 k φ) ξ₀ x t) =
      2 * Real.sin (k * twCoord (c0 k φ) ξ₀ x t / 2) *
        Real.cos (k * twCoord (c0 k φ) ξ₀ x t / 2) := by
    rw [← Real.sin_two_mul]; congr 1; ring
  rw [hcos, hsin]
  have hsc := Real.sin_sq_add_cos_sq (k * twCoord (c0 k φ) ξ₀ x t / 2)
  linear_combination (-2 * breatherBeta (c0 k φ) c k ^ 2) * hsc

theorem singleBreatherDen_ge {k φ ξ₀ c η₀ : ℝ} (hk : 0 < k) (hφ : 0 < φ) (hc : 0 < c)
    (hreg : k < |c - c0 k φ|) (x t : ℝ) :
    (1 + c ^ 2 * twCoord c η₀ x t ^ 2) * (Real.cosh φ - 1) ≤
      singleBreatherDen k φ ξ₀ c η₀ x t := by
  rw [singleBreatherDen_eq_sum_sq]
  have hβ : 0 < breatherBeta (c0 k φ) c k := breatherBeta_pos hc hk hreg
  have hsh : 0 < Real.sinh φ := Real.sinh_pos_iff.mpr hφ
  have hch : 0 < Real.cosh φ - 1 := sub_pos.mpr (Real.one_lt_cosh.mpr hφ.ne')
  have hsq1 : 0 ≤ Real.cos (k * twCoord (c0 k φ) ξ₀ x t / 2) ^ 2 := sq_nonneg _
  have hsq2 : 0 ≤ (c * twCoord c η₀ x t * Real.cos (k * twCoord (c0 k φ) ξ₀ x t / 2) +
      breatherBeta (c0 k φ) c k * Real.sin (k * twCoord (c0 k φ) ξ₀ x t / 2)) ^ 2 :=
    sq_nonneg _
  nlinarith [sq_nonneg (breatherBeta (c0 k φ) c k)]

/-- Global strict positivity of `singleBreatherDen` on `ℝ × ℝ` for every admissible bright or dark
breather speed triple. -/
theorem singleBreatherDen_pos {k φ ξ₀ c η₀ : ℝ} (hk : 0 < k) (hφ : 0 < φ) (hc : 0 < c)
    (hreg : k < |c - c0 k φ|) (x t : ℝ) :
    0 < singleBreatherDen k φ ξ₀ c η₀ x t :=
  (mul_pos (by positivity) (sub_pos.mpr (Real.one_lt_cosh.mpr hφ.ne'))).trans_le
    (singleBreatherDen_ge hk hφ hc hreg x t)

/-- Global uniform boundedness of `singleBreather` on `ℝ × ℝ` for every admissible parameter
triple `k > 0`, `φ > 0`, `c > 0`, `|c - c₀| > k`. -/
theorem singleBreather_bounded {k φ ξ₀ c η₀ : ℝ}
    (hk : 0 < k) (hφ : 0 < φ) (hc : 0 < c) (hreg : k < |c - c0 k φ|) :
    ∃ B : ℝ, ∀ x t : ℝ, |singleBreather k φ ξ₀ c η₀ x t| ≤ B := by
  let β : ℝ := breatherBeta (c0 k φ) c k
  have hβ : 0 < β := breatherBeta_pos hc hk hreg
  have hsh : 0 < Real.sinh φ := Real.sinh_pos_iff.mpr hφ
  have hch : 0 < Real.cosh φ - 1 := sub_pos.mpr (Real.one_lt_cosh.mpr hφ.ne')
  let C₀ : ℝ := 2 * (c + k * β) * Real.cosh φ +
    (k * (1 + β ^ 2) + 2 * β * c) * Real.sinh φ + 2 * c
  let C₁ : ℝ := max C₀ (k * Real.sinh φ)
  refine ⟨C₁ / (Real.cosh φ - 1), fun x t ↦ ?_⟩
  have hden_ge := singleBreatherDen_ge (ξ₀ := ξ₀) (η₀ := η₀) hk hφ hc hreg x t
  have hden_pos := singleBreatherDen_pos (ξ₀ := ξ₀) (η₀ := η₀) hk hφ hc hreg x t
  let q : ℝ := 1 + c ^ 2 * twCoord c η₀ x t ^ 2
  have hq_pos : 0 < q := by dsimp only [q]; positivity
  have hnum_le : |singleBreatherNum k φ ξ₀ c η₀ x t| ≤ C₁ * q := by
    rw [singleBreatherNum_def]
    have htri := abs_add_le
      (2 * (c + k * β) * Real.cosh φ +
        (k * (1 + β ^ 2 + c ^ 2 * twCoord c η₀ x t ^ 2) + 2 * β * c) * Real.sinh φ)
      (2 * c * Real.cos (k * twCoord (c0 k φ) ξ₀ x t))
    have hpos1 : 0 ≤ 2 * (c + k * β) * Real.cosh φ +
        (k * (1 + β ^ 2 + c ^ 2 * twCoord c η₀ x t ^ 2) + 2 * β * c) * Real.sinh φ := by
      have := Real.cosh_pos φ; positivity
    have habs2 : |2 * c * Real.cos (k * twCoord (c0 k φ) ξ₀ x t)| ≤ 2 * c := by
      rw [abs_mul, abs_of_pos (by positivity)]
      exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)
    rw [abs_of_nonneg hpos1] at htri
    have hsq_nn : 0 ≤ c ^ 2 * twCoord c η₀ x t ^ 2 := by positivity
    calc |2 * (c + k * β) * Real.cosh φ +
          (k * (1 + β ^ 2 + c ^ 2 * twCoord c η₀ x t ^ 2) + 2 * β * c) * Real.sinh φ +
          2 * c * Real.cos (k * twCoord (c0 k φ) ξ₀ x t)|
        ≤ C₀ + k * Real.sinh φ * (c ^ 2 * twCoord c η₀ x t ^ 2) := by
          dsimp only [C₀, β]; linarith
      _ ≤ C₁ + C₁ * (c ^ 2 * twCoord c η₀ x t ^ 2) :=
          add_le_add (le_max_left _ _) (mul_le_mul_of_nonneg_right (le_max_right _ _) hsq_nn)
      _ = C₁ * q := by dsimp only [q]; ring
  rw [singleBreather_def, abs_div, abs_of_pos hden_pos]
  calc |singleBreatherNum k φ ξ₀ c η₀ x t| / singleBreatherDen k φ ξ₀ c η₀ x t
      ≤ (C₁ * q) / (q * (Real.cosh φ - 1)) :=
        div_le_div₀ (by positivity) hnum_le (mul_pos hq_pos hch) hden_ge
    _ = C₁ / (Real.cosh φ - 1) := by field_simp [hq_pos.ne', hch.ne']

/-! ### 3. Complexified Breather Hirota Functions and Half-Plane Zero-Freeness -/

/-- Complexified Hirota `f(z, t)` for the single breather at leading `O(ψ)` order. -/
@[expose] noncomputable def singleBreatherFC (k φ ξ₀ c η₀ : ℝ) (z : ℂ) (t : ℝ) : ℂ :=
  (breatherBeta (c0 k φ) c k : ℂ) *
      (1 - Complex.exp (I * (k : ℂ) * twCoordC (c0 k φ) ξ₀ z t + (φ : ℂ))) -
    (1 + I * (c : ℂ) * twCoordC c η₀ z t) *
      (1 + Complex.exp (I * (k : ℂ) * twCoordC (c0 k φ) ξ₀ z t + (φ : ℂ)))

theorem singleBreatherFC_def (k φ ξ₀ c η₀ : ℝ) (z : ℂ) (t : ℝ) :
    singleBreatherFC k φ ξ₀ c η₀ z t =
      (breatherBeta (c0 k φ) c k : ℂ) *
          (1 - Complex.exp (I * (k : ℂ) * twCoordC (c0 k φ) ξ₀ z t + (φ : ℂ))) -
        (1 + I * (c : ℂ) * twCoordC c η₀ z t) *
          (1 + Complex.exp (I * (k : ℂ) * twCoordC (c0 k φ) ξ₀ z t + (φ : ℂ))) :=
  rfl

/-- Real-axis Hirota `f(x, t)` for the single breather. -/
@[expose] noncomputable def singleBreatherF (k φ ξ₀ c η₀ x t : ℝ) : ℂ :=
  singleBreatherFC k φ ξ₀ c η₀ (x : ℂ) t

theorem singleBreatherF_def (k φ ξ₀ c η₀ x t : ℝ) :
    singleBreatherF k φ ξ₀ c η₀ x t = singleBreatherFC k φ ξ₀ c η₀ (x : ℂ) t :=
  rfl

/-- Complexified Hirota `f'(z, t)` for the single breather at leading `O(ψ)` order. -/
@[expose] noncomputable def singleBreatherF'C (k φ ξ₀ c η₀ : ℝ) (z : ℂ) (t : ℝ) : ℂ :=
  (breatherBeta (c0 k φ) c k : ℂ) *
      (1 - Complex.exp (I * (k : ℂ) * twCoordC (c0 k φ) ξ₀ z t - (φ : ℂ))) +
    (1 - I * (c : ℂ) * twCoordC c η₀ z t) *
      (1 + Complex.exp (I * (k : ℂ) * twCoordC (c0 k φ) ξ₀ z t - (φ : ℂ)))

theorem singleBreatherF'C_def (k φ ξ₀ c η₀ : ℝ) (z : ℂ) (t : ℝ) :
    singleBreatherF'C k φ ξ₀ c η₀ z t =
      (breatherBeta (c0 k φ) c k : ℂ) *
          (1 - Complex.exp (I * (k : ℂ) * twCoordC (c0 k φ) ξ₀ z t - (φ : ℂ))) +
        (1 - I * (c : ℂ) * twCoordC c η₀ z t) *
          (1 + Complex.exp (I * (k : ℂ) * twCoordC (c0 k φ) ξ₀ z t - (φ : ℂ))) :=
  rfl

/-- Real-axis Hirota `f'(x, t)` for the single breather. -/
@[expose] noncomputable def singleBreatherF' (k φ ξ₀ c η₀ x t : ℝ) : ℂ :=
  singleBreatherF'C k φ ξ₀ c η₀ (x : ℂ) t

theorem singleBreatherF'_def (k φ ξ₀ c η₀ x t : ℝ) :
    singleBreatherF' k φ ξ₀ c η₀ x t = singleBreatherF'C k φ ξ₀ c η₀ (x : ℂ) t :=
  rfl

/-- Schwarz reflection identity linking `singleBreatherFC` on the lower half-plane to
`singleBreatherF'C` on the upper half-plane:
`f(z, t) = -exp(i k ξ(z, t) + φ) * conj (f'(conj z, t))`. -/
theorem singleBreatherFC_eq_conj_singleBreatherF'C (k φ ξ₀ c η₀ : ℝ) (z : ℂ) (t : ℝ) :
    singleBreatherFC k φ ξ₀ c η₀ z t =
      -Complex.exp (I * (k : ℂ) * twCoordC (c0 k φ) ξ₀ z t + (φ : ℂ)) *
        conj (singleBreatherF'C k φ ξ₀ c η₀ (conj z) t) := by
  rw [singleBreatherFC_def, singleBreatherF'C_def]
  have htw1 : conj (twCoordC (c0 k φ) ξ₀ (conj z) t) = twCoordC (c0 k φ) ξ₀ z t := by
    rw [twCoordC_def, twCoordC_def]
    simp [map_sub, map_mul, Complex.conj_ofReal]
  have htw2 : conj (twCoordC c η₀ (conj z) t) = twCoordC c η₀ z t := by
    rw [twCoordC_def, twCoordC_def]
    simp [map_sub, map_mul, Complex.conj_ofReal]
  have hexp_conj :
      conj (Complex.exp (I * (k : ℂ) * twCoordC (c0 k φ) ξ₀ (conj z) t - (φ : ℂ))) =
        Complex.exp (-I * (k : ℂ) * twCoordC (c0 k φ) ξ₀ z t - (φ : ℂ)) := by
    rw [← Complex.exp_conj]
    congr 1
    simp [htw1, map_sub, map_mul, Complex.conj_I, Complex.conj_ofReal]
  simp only [map_add, map_sub, map_mul, map_one, Complex.conj_ofReal, Complex.conj_I,
    htw2, hexp_conj]
  let E := Complex.exp (I * (k : ℂ) * twCoordC (c0 k φ) ξ₀ z t + (φ : ℂ))
  let E_inv := Complex.exp (-I * (k : ℂ) * twCoordC (c0 k φ) ξ₀ z t - (φ : ℂ))
  have hEE : E * E_inv = 1 := by
    dsimp only [E, E_inv]
    rw [← Complex.exp_add]
    have h0 : I * (k : ℂ) * twCoordC (c0 k φ) ξ₀ z t + (φ : ℂ) +
        (-I * (k : ℂ) * twCoordC (c0 k φ) ξ₀ z t - (φ : ℂ)) = 0 := by ring
    rw [h0, Complex.exp_zero]
  change (breatherBeta (c0 k φ) c k : ℂ) * (1 - E) -
      (1 + I * (c : ℂ) * twCoordC c η₀ z t) * (1 + E) =
    -E * ((breatherBeta (c0 k φ) c k : ℂ) * (1 - E_inv) +
      (1 - -I * (c : ℂ) * twCoordC c η₀ z t) * (1 + E_inv))
  linear_combination
    -((breatherBeta (c0 k φ) c k : ℂ) - 1 - I * (c : ℂ) * twCoordC c η₀ z t) * hEE

theorem singleBreatherF'_eq_conj (k φ ξ₀ c η₀ x t : ℝ) :
    singleBreatherF' k φ ξ₀ c η₀ x t =
      -Complex.exp (-(φ : ℂ) - I * (k : ℂ) * ((c0 k φ * t + ξ₀ : ℝ) : ℂ)) *
        Complex.exp (I * (k : ℂ) * (x : ℂ)) *
        conj (singleBreatherF k φ ξ₀ c η₀ x t) := by
  have h1 := congrArg conj (singleBreatherFC_eq_conj_singleBreatherF'C k φ ξ₀ c η₀ (x : ℂ) t)
  simp only [Complex.conj_ofReal, map_mul, map_neg, starRingEnd_self_apply] at h1
  rw [singleBreatherF_def, singleBreatherF'_def, h1]
  have hexp : conj (Complex.exp (I * (k : ℂ) * twCoordC (c0 k φ) ξ₀ (x : ℂ) t + (φ : ℂ))) =
      Complex.exp (-I * (k : ℂ) * (twCoord (c0 k φ) ξ₀ x t : ℂ) + (φ : ℂ)) := by
    rw [← Complex.exp_conj]
    congr 1
    simp [twCoordC_ofReal, map_add, map_mul, Complex.conj_I, Complex.conj_ofReal]
  rw [hexp]
  have hprod : Complex.exp (-(φ : ℂ) - I * (k : ℂ) * ((c0 k φ * t + ξ₀ : ℝ) : ℂ)) *
      Complex.exp (I * (k : ℂ) * (x : ℂ)) *
      Complex.exp (-I * (k : ℂ) * (twCoord (c0 k φ) ξ₀ x t : ℂ) + (φ : ℂ)) = 1 := by
    rw [← Complex.exp_add, ← Complex.exp_add]
    have h0 : -(φ : ℂ) - I * (k : ℂ) * ((c0 k φ * t + ξ₀ : ℝ) : ℂ) + I * (k : ℂ) * (x : ℂ) +
        (-I * (k : ℂ) * (twCoord (c0 k φ) ξ₀ x t : ℂ) + (φ : ℂ)) = 0 := by
      rw [twCoord_def]; push_cast; ring
    rw [h0, Complex.exp_zero]
  linear_combination -singleBreatherF'C k φ ξ₀ c η₀ (x : ℂ) t * hprod

theorem singleBreatherF'C_norm_ge {k φ ξ₀ c η₀ : ℝ}
    (hk : 0 < k) (_hφ : 0 < φ) (hc : 0 < c) (hreg : k < |c - c0 k φ|)
    {z : ℂ} (hz : 0 ≤ z.im) (t : ℝ) :
    let B' : ℂ := (breatherBeta (c0 k φ) c k : ℂ) + (1 - I * (c : ℂ) * twCoordC c η₀ z t)
    let A' : ℂ := (breatherBeta (c0 k φ) c k : ℂ) - (1 - I * (c : ℂ) * twCoordC c η₀ z t)
    1 + c * z.im ≤ ‖B'‖ ∧ ‖A'‖ ≤ ‖B'‖ ∧
      (1 - Real.exp (-φ)) * ‖B'‖ ≤ ‖singleBreatherF'C k φ ξ₀ c η₀ z t‖ := by
  have hβ : 0 < breatherBeta (c0 k φ) c k := breatherBeta_pos hc hk hreg
  let β := breatherBeta (c0 k φ) c k
  let B' : ℂ := (β : ℂ) + (1 - I * (c : ℂ) * twCoordC c η₀ z t)
  let A' : ℂ := (β : ℂ) - (1 - I * (c : ℂ) * twCoordC c η₀ z t)
  let w : ℂ := Complex.exp (I * (k : ℂ) * twCoordC (c0 k φ) ξ₀ z t - (φ : ℂ))
  have hB'_re : B'.re = β + 1 + c * z.im := by
    simp [B', twCoordC_def, mul_re, sub_re]; ring
  have hB'_im : B'.im = -c * (z.re - c * t - η₀) := by
    simp [B', twCoordC_def, mul_im, sub_im]
  have hA'_re : A'.re = β - 1 - c * z.im := by
    simp [A', twCoordC_def, mul_re, sub_re]; ring
  have hA'_im : A'.im = c * (z.re - c * t - η₀) := by
    simp [A', twCoordC_def, mul_im, sub_im]
  have h1cy_pos : 0 < 1 + c * z.im := by nlinarith
  have hB'_ge : 1 + c * z.im ≤ ‖B'‖ := by
    have habs := Complex.abs_re_le_norm B'
    rw [hB'_re, abs_of_pos (by linarith)] at habs
    linarith
  have hA'_le_B' : ‖A'‖ ≤ ‖B'‖ := by
    have hsqA : ‖A'‖ ^ 2 = A'.re ^ 2 + A'.im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    have hsqB : ‖B'‖ ^ 2 = B'.re ^ 2 + B'.im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    have hdiff : ‖B'‖ ^ 2 - ‖A'‖ ^ 2 = 4 * β * (1 + c * z.im) := by
      rw [hsqB, hsqA, hB'_re, hB'_im, hA'_re, hA'_im]; ring
    nlinarith [norm_nonneg A', norm_nonneg B']
  have hw_le : ‖w‖ ≤ Real.exp (-φ) := by
    dsimp only [w]
    rw [Complex.norm_exp]
    have hre : (I * (k : ℂ) * twCoordC (c0 k φ) ξ₀ z t - (φ : ℂ)).re = -(φ + k * z.im) := by
      simp [twCoordC_def, mul_re, sub_re]; ring
    rw [hre, Real.exp_le_exp]
    nlinarith
  have hf'_eq : singleBreatherF'C k φ ξ₀ c η₀ z t = B' - A' * w := by
    rw [singleBreatherF'C_def]
    dsimp only [B', A', w, β]
    ring
  refine ⟨hB'_ge, hA'_le_B', ?_⟩
  rw [hf'_eq]
  have htri := norm_sub_norm_le B' (A' * w)
  have hAw : ‖A' * w‖ ≤ ‖B'‖ * Real.exp (-φ) := by
    rw [norm_mul]
    exact mul_le_mul hA'_le_B' hw_le (norm_nonneg _) (norm_nonneg _)
  nlinarith

/-- `singleBreatherF'C` has no zeros in the closed upper half-plane `0 ≤ Im z`. -/
theorem singleBreatherF'C_ne_zero_of_im_ge {k φ ξ₀ c η₀ : ℝ}
    (hk : 0 < k) (hφ : 0 < φ) (hc : 0 < c) (hreg : k < |c - c0 k φ|)
    {z : ℂ} (hz : 0 ≤ z.im) (t : ℝ) :
    singleBreatherF'C k φ ξ₀ c η₀ z t ≠ 0 := by
  obtain ⟨hB, _, hF⟩ := singleBreatherF'C_norm_ge (ξ₀ := ξ₀) (η₀ := η₀) hk hφ hc hreg hz t
  have hexp : 0 < 1 - Real.exp (-φ) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hφ))
  have h1cy : 0 < 1 + c * z.im := by nlinarith
  have hpos : 0 < ‖singleBreatherF'C k φ ξ₀ c η₀ z t‖ := by nlinarith
  exact norm_pos_iff.mp hpos

/-- `singleBreatherFC` has no zeros in the closed lower half-plane `Im z ≤ 0`. -/
theorem singleBreatherFC_ne_zero_of_im_le {k φ ξ₀ c η₀ : ℝ}
    (hk : 0 < k) (hφ : 0 < φ) (hc : 0 < c) (hreg : k < |c - c0 k φ|)
    {z : ℂ} (hz : z.im ≤ 0) (t : ℝ) :
    singleBreatherFC k φ ξ₀ c η₀ z t ≠ 0 := by
  rw [singleBreatherFC_eq_conj_singleBreatherF'C]
  have hz_conj : 0 ≤ (conj z).im := by rw [Complex.conj_im]; linarith
  have hf' := singleBreatherF'C_ne_zero_of_im_ge (ξ₀ := ξ₀) (η₀ := η₀) hk hφ hc hreg hz_conj t
  exact mul_ne_zero (neg_ne_zero.mpr (Complex.exp_ne_zero _)) (star_ne_zero.mpr hf')

theorem singleBreatherF_ne_zero {k φ ξ₀ c η₀ : ℝ}
    (hk : 0 < k) (hφ : 0 < φ) (hc : 0 < c) (hreg : k < |c - c0 k φ|) (x t : ℝ) :
    singleBreatherF k φ ξ₀ c η₀ x t ≠ 0 :=
  singleBreatherFC_ne_zero_of_im_le hk hφ hc hreg (by simp) t

theorem singleBreatherF'_ne_zero {k φ ξ₀ c η₀ : ℝ}
    (hk : 0 < k) (hφ : 0 < φ) (hc : 0 < c) (hreg : k < |c - c0 k φ|) (x t : ℝ) :
    singleBreatherF' k φ ξ₀ c η₀ x t ≠ 0 :=
  singleBreatherF'C_ne_zero_of_im_ge hk hφ hc hreg (by simp) t

end Papers.arxiv_2312_10268

end
