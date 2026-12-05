module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sándor Kisfaludi-Bak, Geert van Wordragen,
   "A Quadtree, a Steiner Spanner, and Approximate Nearest Neighbours in Hyperbolic Space",
   arXiv:2305.01356, https://arxiv.org/abs/2305.01356, DOI:
   https://doi.org/10.20382/jocg.v16i2a5. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_01356.Shifting

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Order.Int.LeastGreatest

/-!
# Covering Hyperbolic Space with Shifted Infinite Quadtrees

This module formalizes the infinite hyperbolic quadtree `Q^d_∞`, the 2-adic shifted family
`Q_{ij}` of at most `3d + 3` infinite hyperbolic quadtrees, and Theorem `thm:locsens` from
Section 3.2 (`sec:covering`) of `main.tex` (`arXiv:2305.01356`).

It also proves `similarity_shifted_stdInfQuadtree_obstruction`, establishing that any finite family
of fixed similarity-shifted copies `T_{σ_k, τ_k}^{-1}(Q^d_∞)` leaves pairs at arbitrarily small
hyperbolic distance uncovered due to the permanent `x₁ = 0` boundary of `Q^d_∞`; the 2-adic shifted
family `Q_{ij}` removes this obstruction while preserving exact cell geometry and
`Q_{0, 0} = Q^d_∞`.

## Main definitions

* `evenDim`: `2 ⌊d / 2⌋` (`main.tex:622`).
* `shiftedXExp`, `shiftedBaseZ`, `shiftedCell`, `stdInfQuadtreeCell`: cells of the 2-adic shifted
  infinite hyperbolic quadtrees `Q_{ij}` and of `Q^d_∞ = Q_{0, 0}`.

## Main results

* `shiftedCell_diam_le_two_mul_pow`, `shiftedCell_partition`, `shiftedCell_parent_isChildCell`:
  exact diameter bound `diam(C) ≤ 2 · 2^ℓ`, level-wise partition of `ℍ^d`, and exact parent-child
  horobox subdivision for every `Q_{ij}`.
* `similarity_shifted_stdInfQuadtree_obstruction`: formalization-note obstruction showing fixed
  similarity shifts of `Q^d_∞` cannot cover all close pairs in `ℍ^d`.
* `shiftedQuadtrees_cover_pair`, `exists_locality_sensitive_quadtrees`: Theorem `thm:locsens`
  (`main.tex:118-121`), with `3 * (evenDim d + 1) ≤ 3d + 3` trees and factor `64 d √d`.
-/

public section

open Metric Set
open scoped BigOperators

noncomputable section

namespace Papers.arxiv_2305_01356

/-! ### Infinite hyperbolic quadtrees `Q^d_∞` and 2-adic shifted family `Q_{ij}` -/

section InfiniteQuadtrees

variable {d : ℕ}

/-- Even dimension `D(d) = 2 ⌊d / 2⌋` used for the `3 * (D(d) + 1) ≤ 3d + 3` shifted quadtrees
(`main.tex:622`). -/
def evenDim (d : ℕ) : ℕ := 2 * (d / 2)

theorem evenDim_le (d : ℕ) : evenDim d ≤ d := by simp only [evenDim]; omega

theorem sub_one_le_evenDim (d : ℕ) : d - 1 ≤ evenDim d := by simp only [evenDim]; omega

theorem numShiftedQuadtrees_le (d : ℕ) : 3 * (evenDim d + 1) ≤ 3 * d + 3 := by
  simp only [evenDim]; omega

theorem odd_evenDim_add_one (d : ℕ) : Odd (evenDim d + 1) :=
  ⟨d / 2, rfl⟩

/-- Integer exponent `M` giving the scaled horizontal grid spacing `2^{-i/3} * 2^M / √(d - 1)` of
level-`ℓ`, `z`-index-`b` cells in the shifted infinite hyperbolic quadtree `Q_{ij}`. -/
def shiftedXExp (i : Fin 3) (ℓ b : ℤ) : ℤ :=
  if 0 ≤ ℓ then (shiftLift 3 i.val ℓ.toNat : ℤ) + (b + 1) * (2 ^ ℓ.toNat : ℤ) - 1
  else b / (2 ^ (-ℓ).toNat : ℤ) + ℓ

theorem shiftedXExp_of_nonneg (i : Fin 3) {ℓ : ℤ} (hℓ : 0 ≤ ℓ) (b : ℤ) :
    shiftedXExp i ℓ b = (shiftLift 3 i.val ℓ.toNat : ℤ) + (b + 1) * (2 ^ ℓ.toNat : ℤ) - 1 := by
  simp [shiftedXExp, hℓ]

theorem shiftedXExp_of_neg (i : Fin 3) {ℓ : ℤ} (hℓ : ℓ < 0) (b : ℤ) :
    shiftedXExp i ℓ b = b / (2 ^ (-ℓ).toNat : ℤ) + ℓ := by
  simp [shiftedXExp, not_le.mpr hℓ]

theorem shiftedXExp_zero_level (i : Fin 3) (b : ℤ) : shiftedXExp i 0 b = b := by
  simp [shiftedXExp, shiftLift_zero_step]

/-- Base vertical coordinate `z₀ = 2^{β_i(ℓ) + b · 2^ℓ}` of a level-`ℓ`, `z`-index-`b` cell in
`Q_{ij}`. -/
def shiftedBaseZ (i : Fin 3) (ℓ b : ℤ) : ℝ :=
  (2 : ℝ) ^ (dyadicShift 3 i.val ℓ + (b : ℝ) * (2 : ℝ) ^ ℓ)

theorem shiftedBaseZ_pos (i : Fin 3) (ℓ b : ℤ) : 0 < shiftedBaseZ i ℓ b :=
  Real.rpow_pos_of_pos (by norm_num) _

/-- The horobox cell at level `ℓ ∈ ℤ`, `z`-index `b ∈ ℤ`, and horizontal grid index
`a : Fin (d - 1) → ℤ` in the 2-adic shifted infinite hyperbolic quadtree `Q_{ij}`
(`i : Fin 3`, `j : Fin (evenDim d + 1)`). -/
def shiftedCell (d : ℕ) (i : Fin 3) (j : Fin (evenDim d + 1)) (ℓ b : ℤ)
    (a : Fin (d - 1) → ℤ) : Horobox d :=
  let M : ℤ := shiftedXExp i ℓ b
  let z0 : ℝ := shiftedBaseZ i ℓ b
  let s : ℝ := (2 : ℝ) ^ (-((i.val : ℝ) / 3))
  let xSide : ℝ := s * (2 : ℝ) ^ M / √((d : ℝ) - 1)
  { baseX := WithLp.toLp 2 (fun k ↦
      s * ((a k : ℝ) * (2 : ℝ) ^ M + dyadicShift (evenDim d + 1) j.val M) / √((d : ℝ) - 1))
    baseZ := z0
    baseZ_pos := shiftedBaseZ_pos i ℓ b
    width := xSide / z0
    width_nonneg := div_nonneg (div_nonneg (mul_nonneg (Real.rpow_pos_of_pos (by norm_num) _).le
      (zpow_pos (by norm_num) _).le) (Real.sqrt_nonneg _)) (shiftedBaseZ_pos i ℓ b).le
    height := (2 : ℝ) ^ ℓ
    height_nonneg := (zpow_pos (by norm_num) ℓ).le }

/-- The standard infinite hyperbolic quadtree `Q^d_∞` (`main.tex:537-540`), equal to `Q_{0, 0}`. -/
def stdInfQuadtreeCell (d : ℕ) (ℓ b : ℤ) (a : Fin (d - 1) → ℤ) : Horobox d :=
  shiftedCell d ⟨0, by decide⟩ ⟨0, Nat.succ_pos _⟩ ℓ b a

/-- The width of a level-`ℓ ≥ 0` cell in `Q_{ij}` equals `2^{2^ℓ - 1} / √(d - 1)`. -/
theorem shiftedCell_width_of_nonneg (i : Fin 3) (j : Fin (evenDim d + 1))
    {ℓ : ℤ} (hℓ : 0 ≤ ℓ) (b : ℤ) (a : Fin (d - 1) → ℤ) :
    (shiftedCell d i j ℓ b a).width = (2 : ℝ) ^ ((2 : ℝ) ^ ℓ - 1) / √((d : ℝ) - 1) := by
  simp only [shiftedCell, shiftedBaseZ, shiftedXExp_of_nonneg i hℓ,
    dyadicShift_of_nonneg 3 i.val hℓ]
  rw [div_right_comm]
  congr 1
  rw [← Real.rpow_intCast, ← Real.rpow_add (by norm_num), ← Real.rpow_sub (by norm_num)]
  congr 1
  have h2l : (2 : ℝ) ^ ℓ.toNat = (2 : ℝ) ^ ℓ := by
    conv_rhs => rw [← Int.toNat_of_nonneg hℓ]
    rw [zpow_natCast]
  push_cast
  rw [h2l]
  ring

/-- The width of a level-`ℓ < 0` cell in `Q_{ij}` equals `α * 2^ℓ / √(d - 1)` with
`α = 2^{⌊b / 2^{-ℓ}⌋ - b * 2^ℓ} ∈ [2^{2^ℓ - 1}, 1] ⊂ (1/2, 1]`. -/
theorem shiftedCell_width_of_neg (i : Fin 3) (j : Fin (evenDim d + 1))
    {ℓ : ℤ} (hℓ : ℓ < 0) (b : ℤ) (a : Fin (d - 1) → ℤ) :
    ∃ α : ℝ, (2 : ℝ) ^ ((2 : ℝ) ^ ℓ - 1) ≤ α ∧ α ≤ 1 ∧
      (shiftedCell d i j ℓ b a).width = α * (2 : ℝ) ^ ℓ / √((d : ℝ) - 1) := by
  set k : ℕ := (-ℓ).toNat
  set q : ℤ := b / (2 ^ k : ℤ)
  set rem : ℤ := b % (2 ^ k : ℤ)
  set α : ℝ := (2 : ℝ) ^ ((q : ℝ) - (b : ℝ) * (2 : ℝ) ^ ℓ)
  have hℓ_eq : ℓ = -(k : ℤ) := by omega
  have h2k_pos : (0 : ℤ) < (2 ^ k : ℤ) := by positivity
  have h2l_eq : (2 : ℝ) ^ ℓ = ((2 ^ k : ℤ) : ℝ)⁻¹ := by
    rw [hℓ_eq, zpow_neg, zpow_natCast]; push_cast; rfl
  have hrem_ge : 0 ≤ rem := Int.emod_nonneg b h2k_pos.ne'
  have hrem_lt : rem < (2 ^ k : ℤ) := Int.emod_lt_of_pos b h2k_pos
  have hdm : b = (2 ^ k : ℤ) * q + rem := (Int.mul_ediv_add_emod b (2 ^ k : ℤ)).symm
  have hdm_r : (b : ℝ) = ((2 ^ k : ℤ) : ℝ) * (q : ℝ) + (rem : ℝ) := by exact_mod_cast hdm
  have hdiff : (q : ℝ) - (b : ℝ) * (2 : ℝ) ^ ℓ = -((rem : ℝ) * (2 : ℝ) ^ ℓ) := by
    rw [hdm_r, h2l_eq]
    have h2k_ne : ((2 ^ k : ℤ) : ℝ) ≠ 0 := by exact_mod_cast h2k_pos.ne'
    field_simp [h2k_ne]
    ring
  refine ⟨α, ?_, ?_, ?_⟩
  · apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    rw [hdiff]
    have hrem_le : (rem : ℝ) ≤ ((2 ^ k : ℤ) : ℝ) - 1 := by
      exact_mod_cast (by omega : rem ≤ (2 ^ k : ℤ) - 1)
    have hmul := mul_le_mul_of_nonneg_right hrem_le (zpow_pos (by norm_num : (0 : ℝ) < 2) ℓ).le
    have h2k_mul : ((2 ^ k : ℤ) : ℝ) * (2 : ℝ) ^ ℓ = 1 := by
      rw [h2l_eq]; exact mul_inv_cancel₀ (by exact_mod_cast h2k_pos.ne')
    linarith
  · apply Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
    rw [hdiff]
    have hnn : (0 : ℝ) ≤ (rem : ℝ) := by exact_mod_cast hrem_ge
    linarith [mul_nonneg hnn (zpow_pos (by norm_num : (0 : ℝ) < 2) ℓ).le]
  · simp only [shiftedCell, shiftedBaseZ, shiftedXExp_of_neg i hℓ,
      dyadicShift_of_neg 3 i.val hℓ]
    rw [div_right_comm]
    congr 1
    simp only [α, q, k]
    rw [← Real.rpow_intCast, ← Real.rpow_intCast 2 ℓ, ← Real.rpow_add (by norm_num),
      ← Real.rpow_sub (by norm_num), ← Real.rpow_add (by norm_num)]
    congr 1
    push_cast
    ring

/-- Every cell of `Q_{ij}` at level `ℓ ∈ ℤ` has hyperbolic diameter `≤ 2 * 2^ℓ`. -/
theorem shiftedCell_diam_le_two_mul_pow (hd : 2 ≤ d) (i : Fin 3) (j : Fin (evenDim d + 1))
    (ℓ b : ℤ) (a : Fin (d - 1) → ℤ) :
    Metric.diam (shiftedCell d i j ℓ b a).toSet ≤ 2 * (2 : ℝ) ^ ℓ := by
  have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hsd : 0 < √((d : ℝ) - 1) := Real.sqrt_pos.mpr hd1
  have hh_eq : (shiftedCell d i j ℓ b a).height = (2 : ℝ) ^ ℓ := rfl
  have hh_pos : 0 < (shiftedCell d i j ℓ b a).height := zpow_pos (by norm_num) ℓ
  by_cases hℓ : 0 ≤ ℓ
  · have hw := shiftedCell_width_of_nonneg (d := d) i j hℓ b a
    have hw_pos : 0 < (shiftedCell d i j ℓ b a).width := by
      rw [hw]; exact div_pos (Real.rpow_pos_of_pos (by norm_num) _) hsd
    rw [Horobox.diam_toSet_eq hd _ hw_pos hh_pos, hw, hh_eq, horoboxDiamFormula_nonneg_level hd hℓ]
    have hu : (1 : ℝ) ≤ (2 : ℝ) ^ ℓ := one_le_zpow₀ (by norm_num) hℓ
    have hx : (1 / 2 : ℝ) ≤ (2 : ℝ) ^ ((2 : ℝ) ^ ℓ - 2) := by
      calc (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℝ) := by
            rw [Real.rpow_neg (by norm_num), Real.rpow_one, one_div]
        _ ≤ (2 : ℝ) ^ ((2 : ℝ) ^ ℓ - 2) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have hars : Real.arsinh ((2 : ℝ) ^ ((2 : ℝ) ^ ℓ - 2)) ≤
        Real.log (4 * (2 : ℝ) ^ ((2 : ℝ) ^ ℓ - 2)) := by
      rw [Real.arsinh]
      apply Real.log_le_log (by positivity)
      have hsq : √(1 + ((2 : ℝ) ^ ((2 : ℝ) ^ ℓ - 2)) ^ 2) ≤
          3 * (2 : ℝ) ^ ((2 : ℝ) ^ ℓ - 2) := by
        rw [Real.sqrt_le_left (by linarith)]; nlinarith
      linarith
    have h4x : 4 * (2 : ℝ) ^ ((2 : ℝ) ^ ℓ - 2) = (2 : ℝ) ^ ((2 : ℝ) ^ ℓ) := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_add (by norm_num)]
      ring_nf
    rw [h4x, Real.log_rpow (by norm_num)] at hars
    have hln2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
    nlinarith
  · obtain ⟨α, hα_lo, hα_hi, hw⟩ := shiftedCell_width_of_neg (d := d) i j (not_le.mp hℓ) b a
    have hα_pos : 0 < α := (Real.rpow_pos_of_pos (by norm_num) _).trans_le hα_lo
    have hw_pos : 0 < (shiftedCell d i j ℓ b a).width := by
      rw [hw]; exact div_pos (mul_pos hα_pos (zpow_pos (by norm_num) ℓ)) hsd
    rw [Horobox.diam_toSet_eq hd _ hw_pos hh_pos, hw, hh_eq,
      horoboxDiamFormula_neg_level hd (not_le.mp hℓ) hα_pos.le hα_hi]
    set u : ℝ := (2 : ℝ) ^ ℓ
    have hu_pos : 0 < u := zpow_pos (by norm_num) ℓ
    have hu_le : u ≤ 1 / 2 := by
      calc (2 : ℝ) ^ ℓ ≤ (2 : ℝ) ^ (-1 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
        _ = 1 / 2 := by norm_num
    have h4l : (4 : ℝ) ^ ℓ = u ^ 2 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, ← zpow_natCast, ← zpow_mul,
        mul_comm, zpow_mul, zpow_natCast]
    rw [h4l]
    have h2u_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ u := Real.one_le_rpow (by norm_num) hu_pos.le
    have h2u_sub : (2 : ℝ) ^ u - 1 ≤ u := by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
      have hln2 : Real.log 2 ≤ 0.7 := by linarith [Real.log_two_lt_d9]
      have ht_nonneg : 0 ≤ Real.log 2 * u :=
        mul_nonneg (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le hu_pos.le
      have ht_le1 : Real.log 2 * u ≤ 1 := by nlinarith
      have hexp := Real.exp_bound (x := Real.log 2 * u) (by rwa [abs_of_nonneg ht_nonneg])
        (n := 2) (by norm_num)
      have hsum : ∑ m ∈ Finset.range 2, (Real.log 2 * u) ^ m / (m.factorial : ℝ) =
          1 + Real.log 2 * u := by simp [Finset.sum_range_succ, Nat.factorial]
      have herr : |Real.log 2 * u| ^ 2 * ((2 : ℕ).succ / ((2 : ℕ).factorial * (2 : ℕ)) : ℝ) =
          (Real.log 2 * u) ^ 2 * (3 / 4) := by
        rw [abs_of_nonneg ht_nonneg]; norm_num [Nat.factorial]
      rw [hsum, herr] at hexp
      have hup := (abs_le.mp hexp).2
      nlinarith
    have hrad : √((α ^ 2 * u ^ 2 + ((2 : ℝ) ^ u - 1) ^ 2) / (2 : ℝ) ^ u) ≤ 2 * u := by
      rw [Real.sqrt_le_left (by linarith)]
      have hnum : α ^ 2 * u ^ 2 + ((2 : ℝ) ^ u - 1) ^ 2 ≤ 2 * u ^ 2 := by
        have h1 : α ^ 2 ≤ 1 := by nlinarith
        have h2 : ((2 : ℝ) ^ u - 1) ^ 2 ≤ u ^ 2 := by nlinarith
        nlinarith
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    have hars : Real.arsinh
        ((1 / 2 : ℝ) * √((α ^ 2 * u ^ 2 + ((2 : ℝ) ^ u - 1) ^ 2) / (2 : ℝ) ^ u)) ≤
        (1 / 2 : ℝ) * √((α ^ 2 * u ^ 2 + ((2 : ℝ) ^ u - 1) ^ 2) / (2 : ℝ) ^ u) := by
      have hnonneg :
          0 ≤ (1 / 2 : ℝ) * √((α ^ 2 * u ^ 2 + ((2 : ℝ) ^ u - 1) ^ 2) / (2 : ℝ) ^ u) := by
        positivity
      have hsinh : ∀ t : ℝ, 0 ≤ t → t ≤ Real.sinh t := by
        intro t ht
        have hmono : MonotoneOn (fun s ↦ Real.sinh s - s) (Ici 0) := by
          apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
          · exact (Real.continuous_sinh.sub continuous_id).continuousOn
          · exact (Real.differentiable_sinh.sub differentiable_id).differentiableOn
          · intro s _
            have hd_at : HasDerivAt (fun x : ℝ ↦ Real.sinh x - x) (Real.cosh s - 1) s :=
              (Real.hasDerivAt_sinh s).sub (hasDerivAt_id s)
            rw [hd_at.deriv]
            linarith [Real.one_le_cosh s]
        have hle := hmono (show (0 : ℝ) ∈ Ici 0 from le_rfl) ht ht
        simp only [Real.sinh_zero, sub_zero, sub_nonneg] at hle
        exact hle
      have := Real.arsinh_strictMono.monotone (hsinh _ hnonneg)
      rwa [Real.arsinh_sinh] at this
    linarith

/-- Membership characterization for a cell of `Q_{ij}` in terms of floor indices. -/
theorem mem_shiftedCell_iff (hd : 2 ≤ d) (i : Fin 3) (j : Fin (evenDim d + 1))
    (ℓ b : ℤ) (a : Fin (d - 1) → ℤ) (p : HypSpace d) :
    p ∈ (shiftedCell d i j ℓ b a).toSet ↔
      ⌊(Real.logb 2 p.height - dyadicShift 3 i.val ℓ) / (2 : ℝ) ^ ℓ⌋ = b ∧
      ∀ k : Fin (d - 1),
        ⌊((2 : ℝ) ^ ((i.val : ℝ) / 3) * √((d : ℝ) - 1) * p.coord k -
          dyadicShift (evenDim d + 1) j.val (shiftedXExp i ℓ b)) /
          (2 : ℝ) ^ (shiftedXExp i ℓ b)⌋ = a k := by
  have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hsd : 0 < √((d : ℝ) - 1) := Real.sqrt_pos.mpr hd1
  have h2l : (0 : ℝ) < (2 : ℝ) ^ ℓ := zpow_pos (by norm_num) ℓ
  set M : ℤ := shiftedXExp i ℓ b
  have h2M : (0 : ℝ) < (2 : ℝ) ^ M := zpow_pos (by norm_num) M
  set s : ℝ := (2 : ℝ) ^ (-((i.val : ℝ) / 3))
  have hs_pos : 0 < s := Real.rpow_pos_of_pos (by norm_num) _
  have hs_inv : s⁻¹ = (2 : ℝ) ^ ((i.val : ℝ) / 3) := by
    simp only [s, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), inv_inv]
  rw [Horobox.mem_toSet_iff]
  have hz_iff : (shiftedCell d i j ℓ b a).baseZ ≤ p.height ∧
      p.height < (shiftedCell d i j ℓ b a).baseZ * (2 : ℝ) ^ (shiftedCell d i j ℓ b a).height ↔
      ⌊(Real.logb 2 p.height - dyadicShift 3 i.val ℓ) / (2 : ℝ) ^ ℓ⌋ = b := by
    simp only [shiftedCell, shiftedBaseZ]
    rw [← Real.rpow_add (by norm_num), Int.floor_eq_iff, le_div_iff₀ h2l, div_lt_iff₀ h2l]
    have hlog_p : p.height = (2 : ℝ) ^ Real.logb 2 p.height :=
      (Real.rpow_logb (by norm_num) (by norm_num) p.height_pos).symm
    constructor
    · rintro ⟨hlo, hhi⟩
      rw [hlog_p] at hlo hhi
      have h1 := (Real.rpow_le_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).mp hlo
      have h2 := (Real.rpow_lt_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).mp hhi
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨hlo, hhi⟩
      rw [hlog_p]
      exact ⟨(Real.rpow_le_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).mpr (by linarith),
        (Real.rpow_lt_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).mpr (by linarith)⟩
  have hx_iff : (∀ k : Fin (d - 1),
      (shiftedCell d i j ℓ b a).baseX.ofLp k ≤ p.coord k ∧
      p.coord k < (shiftedCell d i j ℓ b a).baseX.ofLp k +
        (shiftedCell d i j ℓ b a).baseZ * (shiftedCell d i j ℓ b a).width) ↔
      ∀ k : Fin (d - 1),
        ⌊((2 : ℝ) ^ ((i.val : ℝ) / 3) * √((d : ℝ) - 1) * p.coord k -
          dyadicShift (evenDim d + 1) j.val M) / (2 : ℝ) ^ M⌋ = a k := by
    apply forall_congr'
    intro k
    simp only [shiftedCell, mul_div_cancel₀ _ (shiftedBaseZ_pos i ℓ b).ne']
    rw [Int.floor_eq_iff, le_div_iff₀ h2M, div_lt_iff₀ h2M]
    have hscale : ∀ y : ℝ, s * y / √((d : ℝ) - 1) ≤ p.coord k ↔
        y ≤ (2 : ℝ) ^ ((i.val : ℝ) / 3) * √((d : ℝ) - 1) * p.coord k := by
      intro y
      rw [div_le_iff₀ hsd, ← le_div_iff₀' hs_pos, div_eq_inv_mul, hs_inv, mul_assoc,
        mul_comm (p.coord k)]
    have hscale_lt : ∀ y : ℝ, p.coord k < s * y / √((d : ℝ) - 1) ↔
        (2 : ℝ) ^ ((i.val : ℝ) / 3) * √((d : ℝ) - 1) * p.coord k < y := by
      intro y
      rw [lt_div_iff₀ hsd, ← div_lt_iff₀' hs_pos, div_eq_inv_mul, hs_inv, mul_assoc,
        mul_comm (p.coord k)]
    have hadd : s * ((a k : ℝ) * (2 : ℝ) ^ M + dyadicShift (evenDim d + 1) j.val M) /
        √((d : ℝ) - 1) + s * (2 : ℝ) ^ M / √((d : ℝ) - 1) =
        s * (((a k : ℝ) + 1) * (2 : ℝ) ^ M + dyadicShift (evenDim d + 1) j.val M) /
        √((d : ℝ) - 1) := by ring
    rw [hadd, hscale, hscale_lt]
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
  rw [hz_iff, hx_iff, and_comm]

/-- For every level `ℓ ∈ ℤ`, the cells of `Q_{ij}` partition `HypSpace d`: each point `p` lies in a
unique level-`ℓ` cell `(b, a)`. -/
theorem shiftedCell_partition (hd : 2 ≤ d) (i : Fin 3) (j : Fin (evenDim d + 1)) (ℓ : ℤ)
    (p : HypSpace d) :
    ∃! ba : ℤ × (Fin (d - 1) → ℤ), p ∈ (shiftedCell d i j ℓ ba.1 ba.2).toSet := by
  set b : ℤ := ⌊(Real.logb 2 p.height - dyadicShift 3 i.val ℓ) / (2 : ℝ) ^ ℓ⌋
  set a : Fin (d - 1) → ℤ := fun k ↦
    ⌊((2 : ℝ) ^ ((i.val : ℝ) / 3) * √((d : ℝ) - 1) * p.coord k -
      dyadicShift (evenDim d + 1) j.val (shiftedXExp i ℓ b)) /
      (2 : ℝ) ^ (shiftedXExp i ℓ b)⌋
  refine ⟨(b, a), (mem_shiftedCell_iff hd i j ℓ b a p).mpr ⟨rfl, fun _ ↦ rfl⟩, ?_⟩
  rintro ⟨b', a'⟩ hmem
  rw [mem_shiftedCell_iff hd i j ℓ b' a' p] at hmem
  obtain ⟨hb', ha'⟩ := hmem
  have hb_eq : b' = b := hb'.symm
  subst hb_eq
  exact Prod.ext rfl (funext fun k ↦ (ha' k).symm)

/-- Parent-child exactness: every level-`(ℓ - 1)` cell in `Q_{ij}` is an `IsChildCell` of a
level-`ℓ` cell in `Q_{ij}`. -/
theorem shiftedCell_parent_isChildCell (hd : 2 ≤ d) (i : Fin 3) (j : Fin (evenDim d + 1))
    (ℓ b' : ℤ) (a' : Fin (d - 1) → ℤ) :
    ∃ (b : ℤ) (a : Fin (d - 1) → ℤ),
      IsChildCell d ℓ (shiftedCell d i j ℓ b a) (shiftedCell d i j (ℓ - 1) b' a') := by
  have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hsd : 0 < √((d : ℝ) - 1) := Real.sqrt_pos.mpr hd1
  have h2l_half : (2 : ℝ) ^ ℓ / 2 = (2 : ℝ) ^ (ℓ - 1) := by rw [zpow_sub₀ two_ne_zero, zpow_one]
  by_cases hle : ℓ ≤ 0
  · set b : ℤ := b' / 2
    have hM' : shiftedXExp i (ℓ - 1) b' = shiftedXExp i ℓ b - 1 := by
      have hneg1 : ℓ - 1 < 0 := by omega
      rw [shiftedXExp_of_neg i hneg1]
      rcases eq_or_lt_of_le hle with rfl | hlt
      · rw [shiftedXExp_zero_level, show (-(0 - 1 : ℤ)).toNat = 1 by rfl]
        simp only [pow_one, b]; ring
      · rw [shiftedXExp_of_neg i hlt]
        have htoNat : (-(ℓ - 1)).toNat = (-ℓ).toNat + 1 := by omega
        rw [htoNat, pow_succ', show (2 : ℤ) * 2 ^ (-ℓ).toNat = 2 * (2 ^ (-ℓ).toNat : ℤ) by ring,
          ← Int.ediv_ediv_of_nonneg (by norm_num : (0 : ℤ) ≤ 2)]
        simp only [b]; ring
    set M : ℤ := shiftedXExp i ℓ b
    have hM'_eq : shiftedXExp i (ℓ - 1) b' = M - 1 := hM'
    obtain ⟨cx, _, hcx_eq⟩ := dyadicShift_multi_step (evenDim d + 1) j.val (M - 1) 1
    rw [Nat.cast_one, sub_add_cancel] at hcx_eq
    set a : Fin (d - 1) → ℤ := fun k ↦ (a' k - (cx : ℤ)) / 2
    refine ⟨b, a, ?_⟩
    rw [isChildCell_of_nonpos hle]
    let side : Fin (d - 1) → Fin 2 := fun k ↦
      ⟨((a' k - (cx : ℤ)) % 2).toNat, by
        have := Int.emod_nonneg (a' k - (cx : ℤ)) two_ne_zero
        have := Int.emod_lt_of_pos (a' k - (cx : ℤ)) two_pos
        omega⟩
    let isTop : Bool := decide (b' % 2 = 1)
    refine ⟨side, isTop, ?_, h2l_half.symm, ?_⟩
    · ext k
      simp only [shiftedCell, hM'_eq, mul_div_cancel₀ _ (shiftedBaseZ_pos i ℓ b).ne']
      have h2M_half : (2 : ℝ) ^ M / 2 = (2 : ℝ) ^ (M - 1) := by rw [zpow_sub₀ two_ne_zero, zpow_one]
      set rem : ℤ := (a' k - (cx : ℤ)) % 2
      have hrem : ((side k : ℕ) : ℝ) = (rem : ℝ) := by
        simp only [side]
        have hnn : 0 ≤ rem := Int.emod_nonneg (a' k - (cx : ℤ)) two_ne_zero
        exact_mod_cast Int.toNat_of_nonneg hnn
      have hdm_int : a' k = 2 * a k + (cx : ℤ) + rem := by
        have h := (Int.mul_ediv_add_emod (a' k - (cx : ℤ)) 2).symm
        change a' k - (cx : ℤ) = 2 * a k + rem at h
        linarith
      have hdm : (a' k : ℝ) = 2 * (a k : ℝ) + (cx : ℝ) + (rem : ℝ) := by exact_mod_cast hdm_int
      rw [hrem, hdm]
      have hsh : dyadicShift (evenDim d + 1) j.val M =
          dyadicShift (evenDim d + 1) j.val (M - 1) + (cx : ℝ) * (2 : ℝ) ^ (M - 1) := by linarith
      rw [hsh]
      have h2M_eq : (2 : ℝ) ^ M = 2 * (2 : ℝ) ^ (M - 1) := by rw [← h2M_half]; ring
      rw [h2M_eq]
      ring
    · have hβ_eq : dyadicShift 3 i.val (ℓ - 1) = dyadicShift 3 i.val ℓ := by
        rcases eq_or_lt_of_le hle with rfl | hlt
        · rw [dyadicShift_of_neg 3 i.val (by omega), dyadicShift_of_nonneg 3 i.val le_rfl]
          simp [shiftLift_zero_step]
        · rw [dyadicShift_of_neg 3 i.val (by omega), dyadicShift_of_neg 3 i.val hlt]
      have hmod2 : b' % 2 = 0 ∨ b' % 2 = 1 := by omega
      rcases hmod2 with h0 | h1
      · have htop_false : isTop = false := by simp [isTop, h0]
        rw [htop_false]; simp only [Bool.false_eq_true, ↓reduceIte]
        have hb'_eq : b' = 2 * b := by omega
        have hz_eq : shiftedBaseZ i (ℓ - 1) b' = shiftedBaseZ i ℓ b := by
          simp only [shiftedBaseZ, hβ_eq, hb'_eq, Int.cast_mul, Int.cast_ofNat]
          congr 1
          have : (2 : ℝ) ^ ℓ = 2 * (2 : ℝ) ^ (ℓ - 1) := by rw [← h2l_half]; ring
          rw [this]; ring
        refine ⟨hz_eq, ?_⟩
        simp only [shiftedCell, hM'_eq, hz_eq]
        have h2M_eq : (2 : ℝ) ^ M = 2 * (2 : ℝ) ^ (M - 1) := by
          rw [← zpow_one_add₀ two_ne_zero]; congr 1; omega
        rw [h2M_eq]; ring
      · have htop_true : isTop = true := by simp [isTop, h1]
        rw [htop_true]; simp only [↓reduceIte]
        have hb'_eq : b' = 2 * b + 1 := by omega
        have hz_eq : shiftedBaseZ i (ℓ - 1) b' =
            shiftedBaseZ i ℓ b * (2 : ℝ) ^ ((2 : ℝ) ^ ℓ / 2) := by
          simp only [shiftedBaseZ, hβ_eq, hb'_eq, Int.cast_add, Int.cast_mul, Int.cast_ofNat,
            Int.cast_one, h2l_half]
          rw [← Real.rpow_add (by norm_num)]
          congr 1
          have : (2 : ℝ) ^ ℓ = 2 * (2 : ℝ) ^ (ℓ - 1) := by rw [← h2l_half]; ring
          rw [this]; ring
        refine ⟨hz_eq, ?_⟩
        simp only [shiftedCell, hM'_eq, hz_eq]
        have h2M_eq : (2 : ℝ) ^ M = 2 * (2 : ℝ) ^ (M - 1) := by
          rw [← zpow_one_add₀ two_ne_zero]; congr 1; omega
        rw [h2M_eq]; ring
  · have hℓ_pos : 0 < ℓ := not_le.mp hle
    set k : ℕ := (ℓ - 1).toNat
    have htoNat : ℓ.toNat = k + 1 := by omega
    set cz : ℕ := shiftLift 3 i.val (k + 1) - shiftLift 3 i.val k
    have hcz_cases : cz = 0 ∨ cz = 2 ^ k := by
      rcases shiftLift_step 3 i.val k with h | h <;> simp [cz, h]
    have hlift_eq : (shiftLift 3 i.val (k + 1) : ℤ) = (shiftLift 3 i.val k : ℤ) + (cz : ℤ) := by
      rcases shiftLift_step 3 i.val k with h | h <;> simp [cz, h]
    have hcz_div : ∃ c : ℤ, (c = 0 ∨ c = 1) ∧ (cz : ℤ) = c * (2 ^ k : ℤ) := by
      rcases hcz_cases with h | h
      · exact ⟨0, Or.inl rfl, by simp [h]⟩
      · exact ⟨1, Or.inr rfl, by simp [h]⟩
    obtain ⟨c, _, hcz_eq⟩ := hcz_div
    set b : ℤ := (b' - c) / 2
    have hrem_cases : (b' - c) % 2 = 0 ∨ (b' - c) % 2 = 1 := by omega
    have h2l1_eq : (2 : ℝ) ^ (ℓ - 1) = ((2 ^ k : ℤ) : ℝ) := by
      conv_lhs => rw [← Int.toNat_of_nonneg (by omega : 0 ≤ ℓ - 1)]
      rw [zpow_natCast]; simp [k]
    have hβ_rel : dyadicShift 3 i.val ℓ =
        dyadicShift 3 i.val (ℓ - 1) + (c : ℝ) * (2 : ℝ) ^ (ℓ - 1) := by
      rw [dyadicShift_of_nonneg 3 i.val (by omega), dyadicShift_of_nonneg 3 i.val (by omega),
        htoNat, h2l1_eq]
      have h1 : (shiftLift 3 i.val (k + 1) : ℝ) =
          (shiftLift 3 i.val k : ℝ) + (c : ℝ) * ((2 ^ k : ℤ) : ℝ) := by
        exact_mod_cast (by linarith : (shiftLift 3 i.val (k + 1) : ℤ) =
          (shiftLift 3 i.val k : ℤ) + c * (2 ^ k : ℤ))
      change (shiftLift 3 i.val (k + 1) : ℝ) - (i.val : ℝ) / 3 =
        (shiftLift 3 i.val k : ℝ) - (i.val : ℝ) / 3 + (c : ℝ) * ((2 ^ k : ℤ) : ℝ)
      linarith
    rcases hrem_cases with hbot | htop
    · have hb'_eq : b' = 2 * b + c := by omega
      set M : ℤ := shiftedXExp i ℓ b
      have hM'_eq : shiftedXExp i (ℓ - 1) b' = M - (2 ^ k : ℤ) := by
        simp only [M, shiftedXExp_of_nonneg i (by omega : 0 ≤ ℓ - 1),
          shiftedXExp_of_nonneg i (by omega : 0 ≤ ℓ), htoNat, hlift_eq, hcz_eq, hb'_eq]
        change (shiftLift 3 i.val k : ℤ) + (2 * b + c + 1) * (2 ^ k : ℤ) - 1 =
          ((shiftLift 3 i.val k : ℤ) + c * (2 ^ k : ℤ)) +
            (b + 1) * (2 ^ (k + 1) : ℤ) - 1 - (2 ^ k : ℤ)
        rw [pow_succ]; ring
      obtain ⟨cx, _, hcx_eq⟩ :=
        dyadicShift_multi_step (evenDim d + 1) j.val (M - (2 ^ k : ℤ)) (2 ^ k)
      have hM_add : M - (2 ^ k : ℤ) + ((2 ^ k : ℕ) : ℤ) = M := by push_cast; ring
      rw [hM_add] at hcx_eq
      set m : ℕ := 2 ^ k
      set a : Fin (d - 1) → ℤ := fun t ↦ (a' t - (cx : ℤ)) / (2 ^ m : ℤ)
      refine ⟨b, a, ?_⟩
      rw [isChildCell_of_pos hℓ_pos]
      have hz_eq : shiftedBaseZ i (ℓ - 1) b' = shiftedBaseZ i ℓ b := by
        simp only [shiftedBaseZ, hβ_rel, hb'_eq, Int.cast_add, Int.cast_mul, Int.cast_ofNat]
        congr 1
        have : (2 : ℝ) ^ ℓ = 2 * (2 : ℝ) ^ (ℓ - 1) := by rw [← h2l_half]; ring
        rw [this]; ring
      have hw_eq : (shiftedCell d i j (ℓ - 1) b' a').width =
          (shiftedCell d i j ℓ b a).width / (2 : ℝ) ^ ((shiftedCell d i j ℓ b a).height / 2) := by
        simp only [shiftedCell, hM'_eq, hz_eq, h2l_half, h2l1_eq]
        rw [zpow_sub₀ two_ne_zero]
        have hpow : (2 : ℝ) ^ ((2 ^ k : ℤ) : ℝ) = (2 : ℝ) ^ (2 ^ k : ℤ) := Real.rpow_intCast 2 _
        rw [hpow]; ring
      refine ⟨h2l_half.symm, hw_eq, Or.inr ?_⟩
      let grid : Fin (d - 1) → Fin (2 ^ (2 ^ (ℓ - 1).toNat)) := fun t ↦
        ⟨((a' t - (cx : ℤ)) % (2 ^ m : ℤ)).toNat, by
          have hpos : (0 : ℤ) < (2 ^ m : ℤ) := by positivity
          have hnn := Int.emod_nonneg (a' t - (cx : ℤ)) hpos.ne'
          have hlt := Int.emod_lt_of_pos (a' t - (cx : ℤ)) hpos
          have hcast_lt : ((a' t - (cx : ℤ)) % (2 ^ m : ℤ)).toNat < 2 ^ m := by
            have h1 : (((a' t - (cx : ℤ)) % (2 ^ m : ℤ)).toNat : ℤ) =
                (a' t - (cx : ℤ)) % (2 ^ m : ℤ) := Int.toNat_of_nonneg hnn
            have h2 : (((a' t - (cx : ℤ)) % (2 ^ m : ℤ)).toNat : ℤ) < ((2 ^ m : ℕ) : ℤ) := by
              rw [h1]; exact_mod_cast hlt
            exact_mod_cast h2
          exact hcast_lt⟩
      refine ⟨grid, ?_, hz_eq⟩
      ext t
      simp only [shiftedCell, hM'_eq, mul_div_cancel₀ _ (shiftedBaseZ_pos i ℓ b).ne', h2l_half,
        h2l1_eq]
      have hpos : (0 : ℤ) < (2 ^ m : ℤ) := by positivity
      set rem : ℤ := (a' t - (cx : ℤ)) % (2 ^ m : ℤ)
      have hrem : ((grid t : ℕ) : ℝ) = (rem : ℝ) := by
        simp only [grid]
        exact_mod_cast Int.toNat_of_nonneg (Int.emod_nonneg _ hpos.ne')
      have hdm_int : a' t = (2 ^ m : ℤ) * a t + (cx : ℤ) + rem := by
        have h := (Int.mul_ediv_add_emod (a' t - (cx : ℤ)) (2 ^ m : ℤ)).symm
        change a' t - (cx : ℤ) = (2 ^ m : ℤ) * a t + rem at h
        linarith
      have hdm : (a' t : ℝ) = ((2 ^ m : ℤ) : ℝ) * (a t : ℝ) + (cx : ℝ) + (rem : ℝ) := by
        exact_mod_cast hdm_int
      rw [hrem, hdm]
      have hsh : dyadicShift (evenDim d + 1) j.val M =
          dyadicShift (evenDim d + 1) j.val (M - (2 ^ k : ℤ)) +
            (cx : ℝ) * (2 : ℝ) ^ (M - (2 ^ k : ℤ)) := by linarith
      rw [hsh]
      have hpow : (2 : ℝ) ^ ((2 ^ k : ℤ) : ℝ) = (2 : ℝ) ^ (2 ^ k : ℤ) := Real.rpow_intCast 2 _
      have h2m_eq : ((2 ^ m : ℤ) : ℝ) = (2 : ℝ) ^ (2 ^ k : ℤ) := by
        simp only [m, Int.cast_pow, Int.cast_ofNat]
        rw [show (2 ^ k : ℤ) = ((2 ^ k : ℕ) : ℤ) by norm_cast, zpow_natCast]
      have h2M_eq : (2 : ℝ) ^ M = (2 : ℝ) ^ (2 ^ k : ℤ) * (2 : ℝ) ^ (M - (2 ^ k : ℤ)) := by
        rw [← zpow_add₀ two_ne_zero]; congr 1; ring
      rw [hpow, h2m_eq, h2M_eq]
      have hne : (2 : ℝ) ^ (2 ^ k : ℤ) ≠ 0 := (zpow_pos (by norm_num) _).ne'
      field_simp [hne, hsd.ne']
      ring
    · have hb'_eq : b' = 2 * b + c + 1 := by omega
      have hM'_eq : shiftedXExp i (ℓ - 1) b' = shiftedXExp i ℓ b := by
        simp only [shiftedXExp_of_nonneg i (by omega : 0 ≤ ℓ - 1),
          shiftedXExp_of_nonneg i (by omega : 0 ≤ ℓ), htoNat, hlift_eq, hcz_eq, hb'_eq]
        change (shiftLift 3 i.val k : ℤ) + (2 * b + c + 1 + 1) * (2 ^ k : ℤ) - 1 =
          ((shiftLift 3 i.val k : ℤ) + c * (2 ^ k : ℤ)) + (b + 1) * (2 ^ (k + 1) : ℤ) - 1
        rw [pow_succ]; ring
      refine ⟨b, a', ?_⟩
      rw [isChildCell_of_pos hℓ_pos]
      have hz_eq : shiftedBaseZ i (ℓ - 1) b' =
          shiftedBaseZ i ℓ b * (2 : ℝ) ^ ((2 : ℝ) ^ ℓ / 2) := by
        simp only [shiftedBaseZ, hβ_rel, hb'_eq, Int.cast_add, Int.cast_mul, Int.cast_ofNat,
          Int.cast_one, h2l_half]
        rw [← Real.rpow_add (by norm_num)]
        congr 1
        have : (2 : ℝ) ^ ℓ = 2 * (2 : ℝ) ^ (ℓ - 1) := by rw [← h2l_half]; ring
        rw [this]; ring
      have hw_eq : (shiftedCell d i j (ℓ - 1) b' a').width =
          (shiftedCell d i j ℓ b a').width / (2 : ℝ) ^ ((shiftedCell d i j ℓ b a').height / 2) := by
        simp only [shiftedCell, hM'_eq, hz_eq]
        ring
      refine ⟨h2l_half.symm, hw_eq, Or.inl ⟨?_, hz_eq⟩⟩
      simp only [shiftedCell, hM'_eq]

/-- **Formalization Note Obstruction (`main.tex:538, 621-624`)**: The standard infinite quadtree
`Q^d_∞` has `x₀ = 0` as a permanent boundary at every level `ℓ ∈ ℤ`, so NO finite family of
similarity-shifted copies `T_{σ_k, τ_k}^{-1}(Q^d_∞)` can cover all pairs `(p, q)` with
`dist(p, q) ≤ Δ` in `ℍ^d` for any `Δ > 0`. -/
theorem similarity_shifted_stdInfQuadtree_obstruction (hd : 2 ≤ d) {Δ : ℝ} (hΔ : 0 < Δ)
    {ι : Type*} [Finite ι] (σ : ι → ℝ) (hσ : ∀ t, 0 < σ t)
    (τ : ι → EuclideanSpace ℝ (Fin (d - 1))) :
    ∃ p q : HypSpace d, p ≠ q ∧ dist p q ≤ Δ ∧
      ∀ (t : ι) (ℓ b : ℤ) (a : Fin (d - 1) → ℤ),
        ¬ (p ∈ (HypSpace.similarityTransform (σ t) (hσ t) (τ t)).symm ''
              (stdInfQuadtreeCell d ℓ b a).toSet ∧
           q ∈ (HypSpace.similarityTransform (σ t) (hσ t) (τ t)).symm ''
              (stdInfQuadtreeCell d ℓ b a).toSet) := by
  let : Fintype ι := Fintype.ofFinite ι
  have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hsd : 0 < √((d : ℝ) - 1) := Real.sqrt_pos.mpr hd1
  let k0 : Fin (d - 1) := ⟨0, by omega⟩
  set M : ℝ := 1 + ∑ t : ι, |(τ t).ofLp k0| / σ t
  have hM_pos : 0 < M := by
    have hsum_nn : 0 ≤ ∑ t : ι, |(τ t).ofLp k0| / σ t :=
      Finset.sum_nonneg fun t _ ↦ div_nonneg (abs_nonneg _) (hσ t).le
    linarith
  have hsinh_pos : 0 < Real.sinh (Δ / 2) := Real.sinh_pos_iff.mpr (by linarith)
  set z : ℝ := M / Real.sinh (Δ / 2) + 1
  have hz_pos : 0 < z := by positivity
  let xp : EuclideanSpace ℝ (Fin (d - 1)) :=
    WithLp.toLp 2 (fun k ↦ if k = k0 then -M else 0)
  let xq : EuclideanSpace ℝ (Fin (d - 1)) :=
    WithLp.toLp 2 (fun k ↦ if k = k0 then M else 0)
  let p : HypSpace d := HypSpace.mk xp z hz_pos
  let q : HypSpace d := HypSpace.mk xq z hz_pos
  have hpq : p ≠ q := by
    intro h
    have hc := congrArg (fun r : HypSpace d ↦ r.coord k0) h
    simp only [p, q, xp, xq, HypSpace.coord_mk, ↓reduceIte] at hc
    linarith
  have hdist : dist p q ≤ Δ := by
    rw [HypSpace.dist_eq]
    have hnorm : ‖xp - xq‖ ^ 2 = (2 * M) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      have hterm : ∀ k : Fin (d - 1),
          ‖(xp - xq).ofLp k‖ ^ 2 = if k = k0 then (2 * M) ^ 2 else 0 := by
        intro k
        by_cases hk : k = k0
        · subst hk
          simp only [xp, xq, PiLp.sub_apply, ↓reduceIte]
          rw [show -M - M = -(2 * M) by ring, norm_neg, Real.norm_eq_abs, sq_abs]
        · simp [xp, xq, hk]
      simp_rw [hterm]
      simp
    simp only [p, q, hnorm, sub_self, zero_pow two_ne_zero, add_zero]
    have hrad : √((2 * M) ^ 2 / (z * z)) = 2 * M / z := by
      rw [show (2 * M) ^ 2 / (z * z) = (2 * M / z) ^ 2 by rw [div_pow, sq z],
        Real.sqrt_sq (by positivity)]
    rw [hrad]
    have hlt : (1 / 2 : ℝ) * (2 * M / z) ≤ Real.sinh (Δ / 2) := by
      rw [show (1 / 2 : ℝ) * (2 * M / z) = M / z by ring, div_le_iff₀ hz_pos]
      have h1 : M = Real.sinh (Δ / 2) * (M / Real.sinh (Δ / 2)) := by
        field_simp [hsinh_pos.ne']
      nlinarith
    have hars := Real.arsinh_strictMono.monotone hlt
    rw [Real.arsinh_sinh] at hars
    linarith
  refine ⟨p, q, hpq, hdist, fun t ℓ b a ⟨hp_mem, hq_mem⟩ ↦ ?_⟩
  have hp' : HypSpace.similarityTransform (σ t) (hσ t) (τ t) p ∈
      (stdInfQuadtreeCell d ℓ b a).toSet := by
    rcases hp_mem with ⟨u, hu, heq⟩
    rw [← heq]; simpa using hu
  have hq' : HypSpace.similarityTransform (σ t) (hσ t) (τ t) q ∈
      (stdInfQuadtreeCell d ℓ b a).toSet := by
    rcases hq_mem with ⟨u, hu, heq⟩
    rw [← heq]; simpa using hu
  have hle_M : |(τ t).ofLp k0| / σ t < M := by
    have hle : |(τ t).ofLp k0| / σ t ≤ ∑ s : ι, |(τ s).ofLp k0| / σ s :=
      Finset.single_le_sum (f := fun s : ι ↦ |(τ s).ofLp k0| / σ s)
        (fun s _ ↦ div_nonneg (abs_nonneg _) (hσ s).le) (Finset.mem_univ t)
    linarith
  have hτ_lt : |(τ t).ofLp k0| < σ t * M := by linarith [(div_lt_iff₀ (hσ t)).mp hle_M]
  have hp_neg : (HypSpace.similarityTransform (σ t) (hσ t) (τ t) p).coord k0 < 0 := by
    simp only [HypSpace.coord_similarityTransform, p, xp, HypSpace.coord_mk, ↓reduceIte]
    linarith [(abs_lt.mp hτ_lt).2]
  have hq_pos : 0 < (HypSpace.similarityTransform (σ t) (hσ t) (τ t) q).coord k0 := by
    simp only [HypSpace.coord_similarityTransform, q, xq, HypSpace.coord_mk, ↓reduceIte]
    linarith [(abs_lt.mp hτ_lt).1]
  rw [Horobox.mem_toSet_iff] at hp' hq'
  have hp_k0 := hp'.1 k0
  have hq_k0 := hq'.1 k0
  simp only [stdInfQuadtreeCell, shiftedCell, dyadicShift_zero, add_zero,
    mul_div_cancel₀ _ (shiftedBaseZ_pos _ ℓ b).ne'] at hp_k0 hq_k0
  have h2M_pos : (0 : ℝ) < (2 : ℝ) ^ (shiftedXExp ⟨0, by decide⟩ ℓ b) := zpow_pos (by norm_num) _
  have hs0 : (2 : ℝ) ^ (-(((⟨0, by decide⟩ : Fin 3).val : ℝ) / 3)) = 1 := by norm_num
  rw [hs0, one_mul, one_mul] at hp_k0 hq_k0
  rcases le_or_gt (0 : ℤ) (a k0) with ha_nn | ha_neg
  · have hbase_nn :
        0 ≤ (a k0 : ℝ) * (2 : ℝ) ^ (shiftedXExp ⟨0, by decide⟩ ℓ b) / √((d : ℝ) - 1) :=
      div_nonneg (mul_nonneg (by exact_mod_cast ha_nn) h2M_pos.le) hsd.le
    linarith
  · have ha1_le : (a k0 : ℝ) + 1 ≤ 0 := by exact_mod_cast (by omega : a k0 + 1 ≤ 0)
    have hhi_le : ((a k0 : ℝ) * (2 : ℝ) ^ (shiftedXExp ⟨0, by decide⟩ ℓ b)) / √((d : ℝ) - 1) +
        (2 : ℝ) ^ (shiftedXExp ⟨0, by decide⟩ ℓ b) / √((d : ℝ) - 1) ≤ 0 := by
      have heq : ((a k0 : ℝ) * (2 : ℝ) ^ (shiftedXExp ⟨0, by decide⟩ ℓ b)) / √((d : ℝ) - 1) +
          (2 : ℝ) ^ (shiftedXExp ⟨0, by decide⟩ ℓ b) / √((d : ℝ) - 1) =
          ((a k0 : ℝ) + 1) * ((2 : ℝ) ^ (shiftedXExp ⟨0, by decide⟩ ℓ b) / √((d : ℝ) - 1)) := by
        ring
      rw [heq]
      exact mul_nonpos_of_nonpos_of_nonneg ha1_le (div_nonneg h2M_pos.le hsd.le)
    linarith

end InfiniteQuadtrees

/-! ### Theorem `thm:locsens`: Locality-sensitive covering with `≤ 3d + 3` quadtrees -/

section LocalitySensitiveCover

variable {d : ℕ}

private def minLevelWidth (d : ℕ) (ℓ : ℤ) : ℝ :=
  if 0 ≤ ℓ then (2 : ℝ) ^ ((2 : ℝ) ^ ℓ - 1) / √((d : ℝ) - 1)
  else (1 / 2 : ℝ) * (2 : ℝ) ^ ℓ / √((d : ℝ) - 1)

private def zThresh (ℓ : ℤ) : ℝ := (2 / 3 : ℝ) * (2 : ℝ) ^ ℓ * Real.log 2

private def xThresh (d : ℕ) (ℓ : ℤ) : ℝ :=
  Real.arsinh (minLevelWidth d ℓ /
    ((2 * (evenDim d : ℝ) + 2) * (2 : ℝ) ^ ((2 : ℝ) ^ ℓ / 3)))

private lemma linear_le_two_rpow_two_thirds {u : ℝ} (hu : 0 ≤ u) :
    u ≤ (2 : ℝ) ^ ((2 / 3 : ℝ) * u) := by
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hln2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have ht_nn : 0 ≤ Real.log 2 * ((2 / 3 : ℝ) * u) := by positivity
  have hexp := Real.sum_le_exp_of_nonneg ht_nn 3
  have hsum : ∑ m ∈ Finset.range 3, (Real.log 2 * ((2 / 3 : ℝ) * u)) ^ m / (m.factorial : ℝ) =
      1 + Real.log 2 * ((2 / 3 : ℝ) * u) + (Real.log 2 * ((2 / 3 : ℝ) * u)) ^ 2 / 2 := by
    simp [Finset.sum_range_succ, Nat.factorial]
  rw [hsum] at hexp
  have hln2 : (0.693 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have h1 : 0.462 * u ≤ Real.log 2 * ((2 / 3 : ℝ) * u) := by nlinarith
  have h2 : (0.462 * u) ^ 2 ≤ (Real.log 2 * ((2 / 3 : ℝ) * u)) ^ 2 :=
    pow_le_pow_left₀ (by linarith) h1 2
  nlinarith [sq_nonneg (u - 2.5)]

private lemma five_sixths_mul_le_arsinh {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (5 / 6 : ℝ) * t ≤ Real.arsinh t := by
  have hmono : MonotoneOn (fun s ↦ Real.arsinh s - (s - s ^ 3 / 6)) (Icc 0 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
    · exact (Real.continuous_arsinh.sub
        (continuous_id.sub ((continuous_id.pow 3).div_const 6))).continuousOn
    · exact (Real.differentiable_arsinh.sub
        (differentiable_id.sub ((differentiable_id.pow 3).div_const 6))).differentiableOn
    · intro s hs
      rw [interior_Icc] at hs
      have hderiv : HasDerivAt (fun r ↦ Real.arsinh r - (r - r ^ 3 / 6))
          ((√(1 + s ^ 2))⁻¹ - (1 - s ^ 2 / 2)) s := by
        have h1 := Real.hasDerivAt_arsinh s
        have h2 : HasDerivAt (fun r : ℝ ↦ r - r ^ 3 / 6) (1 - s ^ 2 / 2) s := by
          have hsub := (hasDerivAt_id s).sub ((hasDerivAt_pow 3 s).div_const 6)
          have hval : (1 : ℝ) - (3 : ℕ) * s ^ (3 - 1) / 6 = 1 - s ^ 2 / 2 := by norm_num; ring
          rw [hval] at hsub; exact hsub
        exact h1.sub h2
      rw [hderiv.deriv]
      have hsqrt_pos : 0 < √(1 + s ^ 2) := Real.sqrt_pos.mpr (by positivity)
      rw [sub_nonneg, inv_eq_one_div, le_div_iff₀ hsqrt_pos]
      have hsq : ((1 - s ^ 2 / 2) * √(1 + s ^ 2)) ^ 2 ≤ 1 ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]
        have hfac : 1 - (1 - s ^ 2 / 2) ^ 2 * (1 + s ^ 2) = s ^ 4 * (3 - s ^ 2) / 4 := by ring
        have hpos : 0 ≤ s ^ 4 * (3 - s ^ 2) / 4 := by
          have : 0 ≤ 3 - s ^ 2 := by nlinarith [hs.1, hs.2]
          positivity
        linarith
      nlinarith [hs.1, hs.2]
  have hle := hmono (show (0 : ℝ) ∈ Icc 0 1 by norm_num) ⟨ht0, ht1⟩ ht0
  simp only [Real.arsinh_zero, zero_pow (by norm_num : 3 ≠ 0), zero_div, sub_zero,
    sub_nonneg] at hle
  have ht3 : t ^ 3 ≤ t := by
    have : t ^ 2 ≤ 1 := by nlinarith
    nlinarith
  linarith

private lemma exists_covering_level (hd : 2 ≤ d) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ℓ : ℤ,
      (δ ≤ zThresh ℓ ∧ δ < xThresh d ℓ) ∧
      ∀ m : ℤ, δ ≤ zThresh m ∧ δ < xThresh d m → ℓ ≤ m := by
  have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hsd : 0 < √((d : ℝ) - 1) := Real.sqrt_pos.mpr hd1
  set K : ℝ := (2 * (evenDim d : ℝ) + 2) * √((d : ℝ) - 1)
  have hK_pos : 0 < K := by positivity
  have hex_fit : ∃ ℓ : ℤ, δ ≤ zThresh ℓ ∧ δ < xThresh d ℓ := by
    obtain ⟨n, hn⟩ := exists_nat_gt (max (3 * δ) (2 * K * Real.sinh δ + 2))
    refine ⟨(n : ℤ), ?_, ?_⟩
    · simp only [zThresh, zpow_natCast]
      have h2n : (n : ℝ) < (2 : ℝ) ^ n := by exact_mod_cast Nat.lt_two_pow_self (n := n)
      have hln2 : (0.69 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
      have h3δ : 3 * δ < (n : ℝ) := (le_max_left _ _).trans_lt hn
      nlinarith
    · simp only [xThresh, minLevelWidth, Nat.cast_nonneg, ↓reduceIte]
      rw [← Real.sinh_lt_sinh, Real.sinh_arsinh]
      set u : ℝ := (2 : ℝ) ^ (n : ℤ)
      have hu_ge : (n : ℝ) < u := by
        simp only [u, zpow_natCast]; exact_mod_cast Nat.lt_two_pow_self (n := n)
      have hu_nn : 0 ≤ u := by positivity
      have hdiv : (2 : ℝ) ^ (u - 1) / √((d : ℝ) - 1) /
          ((2 * (evenDim d : ℝ) + 2) * (2 : ℝ) ^ (u / 3)) =
          (2 : ℝ) ^ ((2 / 3 : ℝ) * u) / (2 * K) := by
        have h1 : (2 : ℝ) ^ (u - 1) / (2 : ℝ) ^ (u / 3) = (2 : ℝ) ^ ((2 / 3 : ℝ) * u) / 2 := by
          rw [← Real.rpow_sub (by norm_num),
            show u - 1 - u / 3 = (2 / 3 : ℝ) * u - 1 by ring,
            Real.rpow_sub (by norm_num), Real.rpow_one]
        have h2d_ne : (2 * (evenDim d : ℝ) + 2) ≠ 0 := by positivity
        have h2u3_ne : (2 : ℝ) ^ (u / 3) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
        calc (2 : ℝ) ^ (u - 1) / √((d : ℝ) - 1) /
              ((2 * (evenDim d : ℝ) + 2) * (2 : ℝ) ^ (u / 3))
            = ((2 : ℝ) ^ (u - 1) / (2 : ℝ) ^ (u / 3)) / K := by
                simp only [K]; field_simp [hsd.ne', h2d_ne, h2u3_ne]
          _ = (2 : ℝ) ^ ((2 / 3 : ℝ) * u) / (2 * K) := by
                rw [h1]; field_simp [hK_pos.ne']
      rw [hdiv, lt_div_iff₀ (by positivity)]
      have hlin := linear_le_two_rpow_two_thirds hu_nn
      have hbig : 2 * K * Real.sinh δ + 2 < (n : ℝ) := (le_max_right _ _).trans_lt hn
      linarith
  have hex_bdd : ∃ ℓ₀ : ℤ, ∀ ℓ : ℤ, δ ≤ zThresh ℓ ∧ δ < xThresh d ℓ → ℓ₀ ≤ ℓ := by
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ + 1)
    refine ⟨-(N : ℤ), fun ℓ ⟨hz, _⟩ ↦ ?_⟩
    by_contra hlt; push Not at hlt
    have h1 : (2 : ℝ) ^ ℓ ≤ (2 : ℝ) ^ (-(N : ℤ)) := zpow_le_zpow_right₀ (by norm_num) hlt.le
    have h2 : (2 : ℝ) ^ (-(N : ℤ)) < δ := by
      rw [zpow_neg, zpow_natCast, inv_eq_one_div]
      have hpow : (N : ℝ) < (2 : ℝ) ^ N := by exact_mod_cast Nat.lt_two_pow_self (n := N)
      have h1' : 1 / δ < (2 : ℝ) ^ N := by linarith
      have hmul := (div_lt_iff₀ hδ).mp h1'
      exact (div_lt_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ N)).mpr (by linarith)
    have hln2 : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
    have h2l_pos : (0 : ℝ) < (2 : ℝ) ^ ℓ := zpow_pos (by norm_num) ℓ
    simp only [zThresh] at hz
    nlinarith
  exact Int.exists_least_of_bdd hex_bdd hex_fit

private lemma diam_bound_of_covering_level (hd : 2 ≤ d) {ℓ : ℤ} {δ : ℝ} (hδ_pos : 0 < δ)
    (hnot : ¬ (δ ≤ zThresh (ℓ - 1) ∧ δ < xThresh d (ℓ - 1))) :
    2 * (2 : ℝ) ^ ℓ ≤ 64 * (d : ℝ) * √(d : ℝ) * δ := by
  have hd_r : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  have hsd1 : 0 < √((d : ℝ) - 1) := Real.sqrt_pos.mpr hd1
  have hsd : 0 < √(d : ℝ) := Real.sqrt_pos.mpr (by linarith)
  have hsd1_le : √((d : ℝ) - 1) ≤ √(d : ℝ) := Real.sqrt_le_sqrt (by linarith)
  have h2l_eq : (2 : ℝ) ^ ℓ = 2 * (2 : ℝ) ^ (ℓ - 1) := by
    rw [← zpow_one_add₀ two_ne_zero]; congr 1; omega
  set u0 : ℝ := (2 : ℝ) ^ (ℓ - 1)
  have hu0_pos : 0 < u0 := zpow_pos (by norm_num) (ℓ - 1)
  rw [h2l_eq]
  rw [not_and_or, not_le, not_lt] at hnot
  rcases hnot with hz_lt | hx_le
  · simp only [zThresh] at hz_lt
    have hln2 : (0.69 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hsd_ge1 : (1 : ℝ) ≤ √(d : ℝ) := by rw [Real.one_le_sqrt]; linarith
    have hd_sd : (2 : ℝ) ≤ (d : ℝ) * √(d : ℝ) := by nlinarith
    have h1 : 4 * u0 ≤ 9 * δ := by nlinarith
    nlinarith
  · set K : ℝ := (2 * (evenDim d : ℝ) + 2) * √((d : ℝ) - 1)
    have hK_pos : 0 < K := by positivity
    have hD_le : (evenDim d : ℝ) ≤ (d : ℝ) := by exact_mod_cast evenDim_le d
    have hD_ge2 : (2 : ℝ) ≤ (evenDim d : ℝ) := by
      exact_mod_cast (by simp only [evenDim]; omega : 2 ≤ evenDim d)
    have hsd1_ge1 : (1 : ℝ) ≤ √((d : ℝ) - 1) := by rw [Real.one_le_sqrt]; linarith
    have hK_ge6 : 6 ≤ K := by simp only [K]; nlinarith
    have hK_le : K ≤ 3 * (d : ℝ) * √(d : ℝ) := by
      have h1 : 2 * (evenDim d : ℝ) + 2 ≤ 3 * (d : ℝ) := by linarith
      have h2 := mul_le_mul h1 hsd1_le hsd1.le (by positivity)
      simpa [K] using h2
    have hgoal_from_K : ∀ c : ℝ, c ≤ 21 → 4 * u0 ≤ c * K * δ →
        2 * (2 * u0) ≤ 64 * (d : ℝ) * √(d : ℝ) * δ := by
      intro c hc hle
      have h1 : c * K ≤ 64 * (d : ℝ) * √(d : ℝ) := by nlinarith
      have h2 := mul_le_mul_of_nonneg_right h1 hδ_pos.le
      linarith
    by_cases hneg : ℓ - 1 < 0
    · have hu0_le : u0 ≤ 1 / 2 := by
        calc (2 : ℝ) ^ (ℓ - 1) ≤ (2 : ℝ) ^ (-1 : ℤ) :=
              zpow_le_zpow_right₀ (by norm_num) (by omega)
          _ = 1 / 2 := by norm_num
      simp only [xThresh, minLevelWidth, not_le.mpr hneg, ↓reduceIte] at hx_le
      set arg : ℝ := (1 / 2 : ℝ) * u0 / √((d : ℝ) - 1) /
          ((2 * (evenDim d : ℝ) + 2) * (2 : ℝ) ^ (u0 / 3))
      have harg_eq : arg = u0 / (2 * K * (2 : ℝ) ^ (u0 / 3)) := by
        simp only [arg, K]
        have h2d_ne : (2 * (evenDim d : ℝ) + 2) ≠ 0 := by positivity
        have h2u3_ne : (2 : ℝ) ^ (u0 / 3) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
        field_simp [hsd1.ne', h2d_ne, h2u3_ne]
      have h2u3_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (u0 / 3) :=
        Real.one_le_rpow (by norm_num) (by linarith)
      have h2u3_le2 : (2 : ℝ) ^ (u0 / 3) ≤ 2 := by
        calc (2 : ℝ) ^ (u0 / 3) ≤ (2 : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
          _ = 2 := Real.rpow_one 2
      have harg_pos : 0 < arg := by rw [harg_eq]; positivity
      have harg_le1 : arg ≤ 1 := by
        rw [harg_eq, div_le_one (by positivity)]; nlinarith
      have hars_ge : (5 / 6 : ℝ) * arg ≤ δ :=
        (five_sixths_mul_le_arsinh harg_pos.le harg_le1).trans hx_le
      have harg_ge : u0 / (4 * K) ≤ arg := by
        rw [harg_eq]
        exact div_le_div_of_nonneg_left hu0_pos.le (by positivity) (by nlinarith)
      have h1 : 4 * u0 ≤ (96 / 5 : ℝ) * K * δ := by
        have h2 : u0 / (4 * K) ≤ (6 / 5 : ℝ) * δ := by linarith
        have h3 := (div_le_iff₀ (by positivity : 0 < 4 * K)).mp h2
        linarith
      exact hgoal_from_K (96 / 5) (by norm_num) h1
    · have hge0 : 0 ≤ ℓ - 1 := not_lt.mp hneg
      simp only [xThresh, minLevelWidth, hge0, ↓reduceIte] at hx_le
      set arg : ℝ := (2 : ℝ) ^ (u0 - 1) / √((d : ℝ) - 1) /
          ((2 * (evenDim d : ℝ) + 2) * (2 : ℝ) ^ (u0 / 3))
      have harg_eq : arg = (2 : ℝ) ^ ((2 / 3 : ℝ) * u0) / (2 * K) := by
        have h1 : (2 : ℝ) ^ (u0 - 1) / (2 : ℝ) ^ (u0 / 3) = (2 : ℝ) ^ ((2 / 3 : ℝ) * u0) / 2 := by
          rw [← Real.rpow_sub (by norm_num),
            show u0 - 1 - u0 / 3 = (2 / 3 : ℝ) * u0 - 1 by ring,
            Real.rpow_sub (by norm_num), Real.rpow_one]
        have h2d_ne : (2 * (evenDim d : ℝ) + 2) ≠ 0 := by positivity
        have h2u3_ne : (2 : ℝ) ^ (u0 / 3) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
        calc arg = ((2 : ℝ) ^ (u0 - 1) / (2 : ℝ) ^ (u0 / 3)) / K := by
              simp only [arg, K]; field_simp [hsd1.ne', h2d_ne, h2u3_ne]
          _ = (2 : ℝ) ^ ((2 / 3 : ℝ) * u0) / (2 * K) := by rw [h1]; field_simp [hK_pos.ne']
      have harg_pos : 0 < arg := by rw [harg_eq]; positivity
      by_cases harg1 : arg ≤ 1
      · have hars_ge : (5 / 6 : ℝ) * arg ≤ δ :=
          (five_sixths_mul_le_arsinh harg_pos.le harg1).trans hx_le
        have hu_le_pow := linear_le_two_rpow_two_thirds hu0_pos.le
        have h1 : u0 / (2 * K) ≤ arg := by
          rw [harg_eq]; exact div_le_div_of_nonneg_right hu_le_pow (by positivity)
        have h2 : 4 * u0 ≤ (48 / 5 : ℝ) * K * δ := by
          have h3 : u0 / (2 * K) ≤ (6 / 5 : ℝ) * δ := by linarith
          have h4 := (div_le_iff₀ (by positivity : 0 < 2 * K)).mp h3
          linarith
        exact hgoal_from_K (48 / 5) (by norm_num) h2
      · push Not at harg1
        have hlog_lt : Real.log (2 * arg) < Real.arsinh arg := by
          rw [Real.arsinh]
          apply Real.log_lt_log (by positivity)
          have : arg < √(1 + arg ^ 2) := by rw [Real.lt_sqrt harg_pos.le]; nlinarith
          linarith
        have h2arg : 2 * arg = (2 : ℝ) ^ ((2 / 3 : ℝ) * u0) / K := by
          rw [harg_eq]; field_simp [hK_pos.ne']
        have hlog_eq : Real.log (2 * arg) = (2 / 3 : ℝ) * u0 * Real.log 2 - Real.log K := by
          rw [h2arg, Real.log_div (Real.rpow_pos_of_pos (by norm_num) _).ne' hK_pos.ne',
            Real.log_rpow (by norm_num)]
        have hln2_lo : (0.69 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
        have hδ_gt_ln2 : Real.log 2 < δ := by
          have h1 : Real.log 2 < Real.log (2 * arg) := Real.log_lt_log (by norm_num) (by linarith)
          linarith
        have hlogK_le : Real.log K ≤ K := (Real.log_le_sub_one_of_pos hK_pos).trans (by linarith)
        have hu_bound : (2 / 3 : ℝ) * u0 * (0.69 : ℝ) ≤ δ + K := by
          have : (2 / 3 : ℝ) * u0 * Real.log 2 ≤ δ + K := by linarith
          have hmul := mul_le_mul_of_nonneg_left hln2_lo.le (by positivity : 0 ≤ (2 / 3 : ℝ) * u0)
          linarith
        have hK_le_div : K ≤ (K / 0.69) * δ := by
          have hdiv : 1 ≤ δ / 0.69 :=
            (one_le_div (by norm_num : (0 : ℝ) < 0.69)).mpr (by linarith)
          have hmul := mul_le_mul_of_nonneg_left hdiv hK_pos.le
          linarith [show K * (δ / 0.69) = (K / 0.69) * δ by ring]
        have h1 : (0.46 : ℝ) * u0 ≤ (1 + K / 0.69) * δ := by linarith
        have h2 : (1 + K / 0.69) * δ ≤ (1.62 * K) * δ := by
          have hK_lin : 1 + K / (0.69 : ℝ) ≤ 1.62 * K := by
            have hdiv_eq : K / (0.69 : ℝ) = (100 / 69 : ℝ) * K := by ring
            linarith
          exact mul_le_mul_of_nonneg_right hK_lin hδ_pos.le
        have h3 : 4 * u0 ≤ 15 * K * δ := by linarith
        exact hgoal_from_K 15 (by norm_num) h3

/-- **Theorem `thm:locsens` (unconditional all-pairs form, `main.tex:118-121`)**: For every
`d ≥ 2`, the `3 * (evenDim d + 1) ≤ 3d + 3` infinite hyperbolic quadtrees `Q_{ij}` cover every pair
of distinct points `p, q ∈ HypSpace d` in a cell of diameter at most `64 * d * √d * dist p q`. -/
theorem shiftedQuadtrees_cover_pair (hd : 2 ≤ d) {p q : HypSpace d} (hpq : p ≠ q) :
    ∃ (i : Fin 3) (j : Fin (evenDim d + 1)) (ℓ b : ℤ) (a : Fin (d - 1) → ℤ),
      p ∈ (shiftedCell d i j ℓ b a).toSet ∧
      q ∈ (shiftedCell d i j ℓ b a).toSet ∧
      Metric.diam (shiftedCell d i j ℓ b a).toSet ≤ 64 * (d : ℝ) * √(d : ℝ) * dist p q := by
  suffices hsym : ∀ p q : HypSpace d, p ≠ q → p.height ≤ q.height →
      ∃ (i : Fin 3) (j : Fin (evenDim d + 1)) (ℓ b : ℤ) (a : Fin (d - 1) → ℤ),
        p ∈ (shiftedCell d i j ℓ b a).toSet ∧
        q ∈ (shiftedCell d i j ℓ b a).toSet ∧
        Metric.diam (shiftedCell d i j ℓ b a).toSet ≤ 64 * (d : ℝ) * √(d : ℝ) * dist p q by
    rcases le_total p.height q.height with hle | hle
    · exact hsym p q hpq hle
    · obtain ⟨i, j, ℓ, b, a, hq, hp, hdiam⟩ := hsym q p hpq.symm hle
      rw [dist_comm] at hdiam
      exact ⟨i, j, ℓ, b, a, hp, hq, hdiam⟩
  intro p q hpq hpq_h
  set δ : ℝ := dist p q
  have hδ_pos : 0 < δ := dist_pos.mpr hpq
  have hd_r : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  have hsd1 : 0 < √((d : ℝ) - 1) := Real.sqrt_pos.mpr hd1
  have hsd : 0 < √(d : ℝ) := Real.sqrt_pos.mpr (by linarith)
  have hsd1_le : √((d : ℝ) - 1) ≤ √(d : ℝ) := Real.sqrt_le_sqrt (by linarith)
  obtain ⟨ℓ, ⟨hδ_z, hδ_x⟩, hℓ_min⟩ := exists_covering_level hd hδ_pos
  have h2l_pos : (0 : ℝ) < (2 : ℝ) ^ ℓ := zpow_pos (by norm_num) ℓ
  obtain ⟨φ3, hφ3_inj, hφ3_eq⟩ := dyadicShift_equidistributed (by norm_num : 0 < 3) (by decide) ℓ
  have hφ3_surj : Function.Surjective φ3 := Finite.injective_iff_surjective.mp hφ3_inj
  set zp : ℝ := Real.logb 2 p.height
  set zq : ℝ := Real.logb 2 q.height
  have hzp_le : zp ≤ zq :=
    Real.logb_le_logb_of_le (by norm_num) p.height_pos hpq_h
  have hzq_sub : zq - zp ≤ (2 / 3 : ℝ) * (2 : ℝ) ^ ℓ := by
    have hln2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
    have hdiff : zq - zp = Real.log (q.height / p.height) / Real.log 2 := by
      simp only [zp, zq, Real.logb]
      rw [← sub_div, ← Real.log_div q.height_pos.ne' p.height_pos.ne']
    have hlog_nn : 0 ≤ Real.log (q.height / p.height) :=
      Real.log_nonneg ((one_le_div p.height_pos).mpr hpq_h)
    have hlog_le : Real.log (q.height / p.height) ≤ δ := by
      rw [← abs_of_nonneg hlog_nn]
      exact (HypSpace.abs_log_div_le_dist q p).trans_eq (dist_comm q p)
    rw [hdiff, div_le_iff₀ hln2_pos]
    exact hlog_le.trans hδ_z
  set r0 : ℝ := realMod zp ((2 : ℝ) ^ ℓ)
  have hr0_nn : 0 ≤ r0 := realMod_nonneg h2l_pos
  have hr0_lt : r0 < (2 : ℝ) ^ ℓ := realMod_lt h2l_pos
  have hex_t3 : ∃ t : Fin 3,
      realMod (zp + ((t : ℝ) / 3) * (2 : ℝ) ^ ℓ) ((2 : ℝ) ^ ℓ) < (1 / 3 : ℝ) * (2 : ℝ) ^ ℓ := by
    have hadd_mod : ∀ t : Fin 3,
        realMod (zp + ((t : ℝ) / 3) * (2 : ℝ) ^ ℓ) ((2 : ℝ) ^ ℓ) =
        realMod (r0 + ((t : ℝ) / 3) * (2 : ℝ) ^ ℓ) ((2 : ℝ) ^ ℓ) := by
      intro t
      have h1 : zp + ((t : ℝ) / 3) * (2 : ℝ) ^ ℓ =
          (r0 + ((t : ℝ) / 3) * (2 : ℝ) ^ ℓ) + (⌊zp / (2 : ℝ) ^ ℓ⌋ : ℝ) * (2 : ℝ) ^ ℓ := by
        simp only [r0, realMod_eq]; ring
      rw [h1, realMod_add_int_mul _ h2l_pos]
    by_cases h1 : r0 < (1 / 3 : ℝ) * (2 : ℝ) ^ ℓ
    · refine ⟨⟨0, by decide⟩, ?_⟩
      rw [hadd_mod]; simp only [Nat.cast_zero, zero_div, zero_mul, add_zero]
      rwa [realMod_eq_self_of_mem_Ico h2l_pos hr0_nn hr0_lt]
    · by_cases h2 : r0 < (2 / 3 : ℝ) * (2 : ℝ) ^ ℓ
      · refine ⟨⟨2, by decide⟩, ?_⟩
        rw [hadd_mod]; simp only [Nat.cast_ofNat]
        have hshift : r0 + ((2 : ℝ) / 3) * (2 : ℝ) ^ ℓ =
            (r0 - (1 / 3 : ℝ) * (2 : ℝ) ^ ℓ) + (1 : ℤ) * (2 : ℝ) ^ ℓ := by ring
        rw [hshift, realMod_add_int_mul _ h2l_pos 1,
          realMod_eq_self_of_mem_Ico h2l_pos (by linarith) (by linarith)]
        linarith
      · refine ⟨⟨1, by decide⟩, ?_⟩
        rw [hadd_mod]; simp only [Nat.cast_one]
        have hshift : r0 + ((1 : ℝ) / 3) * (2 : ℝ) ^ ℓ =
            (r0 - (2 / 3 : ℝ) * (2 : ℝ) ^ ℓ) + (1 : ℤ) * (2 : ℝ) ^ ℓ := by ring
        rw [hshift, realMod_add_int_mul _ h2l_pos 1,
          realMod_eq_self_of_mem_Ico h2l_pos (by linarith) (by linarith)]
        linarith
  obtain ⟨t3, ht3⟩ := hex_t3
  obtain ⟨i, hi_eq⟩ := hφ3_surj t3
  obtain ⟨K3, hK3⟩ := hφ3_eq i
  have hzp_mod :
      realMod (zp - dyadicShift 3 i.val ℓ) ((2 : ℝ) ^ ℓ) < (1 / 3 : ℝ) * (2 : ℝ) ^ ℓ := by
    have h1 : zp - dyadicShift 3 i.val ℓ =
        (zp + ((t3 : ℝ) / 3) * (2 : ℝ) ^ ℓ) - (K3 : ℝ) * (2 : ℝ) ^ ℓ := by
      rw [hK3, hi_eq]; ring
    rw [h1, realMod_sub_int_mul _ h2l_pos K3]
    exact ht3
  set b : ℤ := ⌊(zp - dyadicShift 3 i.val ℓ) / (2 : ℝ) ^ ℓ⌋
  have hzp_rem : (zp - dyadicShift 3 i.val ℓ) - (b : ℝ) * (2 : ℝ) ^ ℓ =
      realMod (zp - dyadicShift 3 i.val ℓ) ((2 : ℝ) ^ ℓ) := by
    rw [realMod_eq]; ring
  have hzp_lo : dyadicShift 3 i.val ℓ + (b : ℝ) * (2 : ℝ) ^ ℓ ≤ zp := by
    linarith [realMod_nonneg (x := zp - dyadicShift 3 i.val ℓ) h2l_pos]
  have hzp_third : zp < dyadicShift 3 i.val ℓ + (b : ℝ) * (2 : ℝ) ^ ℓ + (2 : ℝ) ^ ℓ / 3 := by
    linarith
  have hzq_fl : ⌊(zq - dyadicShift 3 i.val ℓ) / (2 : ℝ) ^ ℓ⌋ = b := by
    rw [Int.floor_eq_iff, le_div_iff₀ h2l_pos, div_lt_iff₀ h2l_pos]
    exact ⟨by linarith, by linarith⟩
  set M : ℤ := shiftedXExp i ℓ b
  let u : Fin (d - 1) → ℝ := fun k ↦ (2 : ℝ) ^ ((i.val : ℝ) / 3) * √((d : ℝ) - 1) * p.coord k
  obtain ⟨j, hj_central⟩ := dyadicShift_central hd u M
  set a : Fin (d - 1) → ℤ := fun k ↦
    ⌊(u k - dyadicShift (evenDim d + 1) j.val M) / (2 : ℝ) ^ M⌋
  set C : Horobox d := shiftedCell d i j ℓ b a
  have hp_mem : p ∈ C.toSet := (mem_shiftedCell_iff hd i j ℓ b a p).mpr ⟨rfl, fun _ ↦ rfl⟩
  have hq_mem : q ∈ C.toSet := by
    rw [Horobox.mem_toSet_iff]
    have hq_z : C.baseZ ≤ q.height ∧ q.height < C.baseZ * (2 : ℝ) ^ C.height := by
      have h1 : q ∈ (shiftedCell d i j ℓ b (fun k ↦
          ⌊((2 : ℝ) ^ ((i.val : ℝ) / 3) * √((d : ℝ) - 1) * q.coord k -
            dyadicShift (evenDim d + 1) j.val M) / (2 : ℝ) ^ M⌋)).toSet :=
        (mem_shiftedCell_iff hd i j ℓ b _ q).mpr ⟨hzq_fl, fun _ ↦ rfl⟩
      rw [Horobox.mem_toSet_iff] at h1
      exact h1.2
    refine ⟨fun k ↦ ?_, hq_z⟩
    by_contra hnot
    set s : ℝ := (2 : ℝ) ^ (-((i.val : ℝ) / 3))
    have hs_pos : 0 < s := Real.rpow_pos_of_pos (by norm_num) _
    have hs_mul : s * (2 : ℝ) ^ ((i.val : ℝ) / 3) = 1 := by
      simp only [s, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
      exact inv_mul_cancel₀ (Real.rpow_pos_of_pos (by norm_num) _).ne'
    have hrem_p : u k - dyadicShift (evenDim d + 1) j.val M - (a k : ℝ) * (2 : ℝ) ^ M =
        realMod (u k - dyadicShift (evenDim d + 1) j.val M) ((2 : ℝ) ^ M) := by
      rw [realMod_eq]; ring
    have hcent : (1 / (2 * (evenDim d : ℝ) + 2)) * (2 : ℝ) ^ M ≤
        realMod (u k - dyadicShift (evenDim d + 1) j.val M) ((2 : ℝ) ^ M) ∧
        realMod (u k - dyadicShift (evenDim d + 1) j.val M) ((2 : ℝ) ^ M) ≤
        (1 - 1 / (2 * (evenDim d : ℝ) + 2)) * (2 : ℝ) ^ M := by
      simpa only [evenDim] using hj_central.coord k
    have hside_eq : C.baseZ * C.width = s * (2 : ℝ) ^ M / √((d : ℝ) - 1) := by
      simp only [C, shiftedCell, mul_div_cancel₀ _ (shiftedBaseZ_pos i ℓ b).ne']
      rfl
    have hcoord_diff : p.coord k - C.baseX.ofLp k =
        s * realMod (u k - dyadicShift (evenDim d + 1) j.val M) ((2 : ℝ) ^ M) / √((d : ℝ) - 1) := by
      simp only [C, shiftedCell, ← hrem_p, u]
      have h1 : s * ((2 : ℝ) ^ ((i.val : ℝ) / 3) * √((d : ℝ) - 1) * p.coord k) / √((d : ℝ) - 1) =
          p.coord k := by
        rw [show s * ((2 : ℝ) ^ ((i.val : ℝ) / 3) * √((d : ℝ) - 1) * p.coord k) =
            (s * (2 : ℝ) ^ ((i.val : ℝ) / 3)) * (p.coord k * √((d : ℝ) - 1)) by ring,
          hs_mul, one_mul, mul_div_cancel_right₀ _ hsd1.ne']
      linarith [show s * ((2 : ℝ) ^ ((i.val : ℝ) / 3) * √((d : ℝ) - 1) * p.coord k -
            dyadicShift (evenDim d + 1) j.val M - (a k : ℝ) * (2 : ℝ) ^ M) / √((d : ℝ) - 1) =
          s * ((2 : ℝ) ^ ((i.val : ℝ) / 3) * √((d : ℝ) - 1) * p.coord k) / √((d : ℝ) - 1) -
          s * ((a k : ℝ) * (2 : ℝ) ^ M + dyadicShift (evenDim d + 1) j.val M) / √((d : ℝ) - 1) by
            ring]
    have hfac_nn : 0 ≤ s / √((d : ℝ) - 1) := div_nonneg hs_pos.le hsd1.le
    have hp_lo_margin : (1 / (2 * (evenDim d : ℝ) + 2)) * (C.baseZ * C.width) ≤
        p.coord k - C.baseX.ofLp k := by
      rw [hcoord_diff, hside_eq]
      have := mul_le_mul_of_nonneg_left hcent.1 hfac_nn
      linarith [show s / √((d : ℝ) - 1) * ((1 / (2 * (evenDim d : ℝ) + 2)) * (2 : ℝ) ^ M) =
          1 / (2 * (evenDim d : ℝ) + 2) * (s * (2 : ℝ) ^ M / √((d : ℝ) - 1)) by ring,
        show s / √((d : ℝ) - 1) *
            realMod (u k - dyadicShift (evenDim d + 1) j.val M) ((2 : ℝ) ^ M) =
          s * realMod (u k - dyadicShift (evenDim d + 1) j.val M) ((2 : ℝ) ^ M) /
            √((d : ℝ) - 1) by ring]
    have hp_hi_margin : (1 / (2 * (evenDim d : ℝ) + 2)) * (C.baseZ * C.width) ≤
        (C.baseX.ofLp k + C.baseZ * C.width) - p.coord k := by
      have h1 : p.coord k - C.baseX.ofLp k ≤
          (1 - 1 / (2 * (evenDim d : ℝ) + 2)) * (C.baseZ * C.width) := by
        rw [hcoord_diff, hside_eq]
        have := mul_le_mul_of_nonneg_left hcent.2 hfac_nn
        linarith [show s / √((d : ℝ) - 1) * ((1 - 1 / (2 * (evenDim d : ℝ) + 2)) * (2 : ℝ) ^ M) =
            (1 - 1 / (2 * (evenDim d : ℝ) + 2)) * (s * (2 : ℝ) ^ M / √((d : ℝ) - 1)) by ring,
          show s / √((d : ℝ) - 1) *
              realMod (u k - dyadicShift (evenDim d + 1) j.val M) ((2 : ℝ) ^ M) =
            s * realMod (u k - dyadicShift (evenDim d + 1) j.val M) ((2 : ℝ) ^ M) /
              √((d : ℝ) - 1) by ring]
      linarith
    have hsep :
        (1 / (2 * (evenDim d : ℝ) + 2)) * (C.baseZ * C.width) ≤ |p.coord k - q.coord k| := by
      rw [not_and_or, not_le, not_lt] at hnot
      rcases hnot with hlt | hge
      · exact (hp_lo_margin.trans (by linarith)).trans (le_abs_self _)
      · exact (hp_hi_margin.trans (by linarith)).trans (neg_le_abs _)
    have hp_height_lt : p.height < C.baseZ * (2 : ℝ) ^ ((2 : ℝ) ^ ℓ / 3) := by
      have hlog_p : p.height = (2 : ℝ) ^ zp :=
        (Real.rpow_logb (by norm_num) (by norm_num) p.height_pos).symm
      simp only [C, shiftedCell, shiftedBaseZ]
      rw [hlog_p, ← Real.rpow_add (by norm_num)]
      exact (Real.rpow_lt_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).mpr hzp_third
    have hwidth_ge : minLevelWidth d ℓ ≤ C.width := by
      by_cases hℓ0 : 0 ≤ ℓ
      · simp only [minLevelWidth, hℓ0, ↓reduceIte]
        rw [shiftedCell_width_of_nonneg (d := d) i j hℓ0 b a]
      · simp only [minLevelWidth, hℓ0, ↓reduceIte]
        obtain ⟨α, hα_lo, _, hw_eq⟩ := shiftedCell_width_of_neg (d := d) i j (not_le.mp hℓ0) b a
        rw [hw_eq]
        have hhalf_lt : (1 / 2 : ℝ) < α := by
          have h1 : (2 : ℝ) ^ (-1 : ℝ) < (2 : ℝ) ^ ((2 : ℝ) ^ ℓ - 1) :=
            Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) (by linarith)
          have h2 : (2 : ℝ) ^ (-1 : ℝ) = 1 / 2 := by
            rw [Real.rpow_neg (by norm_num), Real.rpow_one, one_div]
          exact (h2 ▸ h1).trans_le hα_lo
        gcongr
    have hwidth_pos : 0 < C.width := by
      have hmw_pos : 0 < minLevelWidth d ℓ := by
        unfold minLevelWidth
        split_ifs
        · exact div_pos (Real.rpow_pos_of_pos (by norm_num) _) hsd1
        · exact div_pos (mul_pos (by norm_num) h2l_pos) hsd1
      exact hmw_pos.trans_le hwidth_ge
    have harg_lt : minLevelWidth d ℓ /
        ((2 * (evenDim d : ℝ) + 2) * (2 : ℝ) ^ ((2 : ℝ) ^ ℓ / 3)) <
        ((1 / (2 * (evenDim d : ℝ) + 2)) * (C.baseZ * C.width)) / p.height := by
      have hden1 : 0 < (2 * (evenDim d : ℝ) + 2) * (2 : ℝ) ^ ((2 : ℝ) ^ ℓ / 3) := by positivity
      have hnum_pos : 0 < (1 / (2 * (evenDim d : ℝ) + 2)) * (C.baseZ * C.width) := by
        have := C.baseZ_pos; positivity
      calc minLevelWidth d ℓ / ((2 * (evenDim d : ℝ) + 2) * (2 : ℝ) ^ ((2 : ℝ) ^ ℓ / 3))
          ≤ C.width / ((2 * (evenDim d : ℝ) + 2) * (2 : ℝ) ^ ((2 : ℝ) ^ ℓ / 3)) :=
            div_le_div_of_nonneg_right hwidth_ge hden1.le
        _ = ((1 / (2 * (evenDim d : ℝ) + 2)) * (C.baseZ * C.width)) /
              (C.baseZ * (2 : ℝ) ^ ((2 : ℝ) ^ ℓ / 3)) := by
            field_simp [C.baseZ_pos.ne']
        _ < ((1 / (2 * (evenDim d : ℝ) + 2)) * (C.baseZ * C.width)) / p.height :=
            div_lt_div_of_pos_left hnum_pos p.height_pos hp_height_lt
    have hdist_gt : xThresh d ℓ < dist p q := by
      calc xThresh d ℓ
          < Real.arsinh (((1 / (2 * (evenDim d : ℝ) + 2)) * (C.baseZ * C.width)) / p.height) :=
            Real.arsinh_strictMono harg_lt
        _ ≤ dist p q :=
            HypSpace.arsinh_le_dist_of_coord_sub (by have := C.baseZ_pos; positivity) hsep
    linarith
  have hdiam_le : Metric.diam C.toSet ≤ 64 * (d : ℝ) * √(d : ℝ) * δ := by
    have hcell_diam := shiftedCell_diam_le_two_mul_pow hd i j ℓ b a
    have hnot : ¬ (δ ≤ zThresh (ℓ - 1) ∧ δ < xThresh d (ℓ - 1)) := by
      intro h; have := hℓ_min (ℓ - 1) h; omega
    exact hcell_diam.trans (diam_bound_of_covering_level hd hδ_pos hnot)
  exact ⟨i, j, ℓ, b, a, hp_mem, hq_mem, hdiam_le⟩

/-- **Theorem `thm:locsens` (`main.tex:118-121`)**: For any `d ≥ 2` and any `Δ > 0`, there is a
collection of at most `3d + 3` infinite hyperbolic quadtrees (`Q_{ij}`) such that any two points
`p, q ∈ ℍ^d` with `p ≠ q` and `dist(p, q) ≤ Δ` are contained in a single cell of diameter at most
`64 * d * √d * dist(p, q)` in one of the quadtrees. -/
theorem exists_locality_sensitive_quadtrees (hd : 2 ≤ d) (Δ : ℝ) :
    0 < Δ →
    ∃ (m : ℕ) (trees : Fin m → ℤ → ℤ → (Fin (d - 1) → ℤ) → Horobox d),
      m ≤ 3 * d + 3 ∧
      (∀ (t : Fin m) (ℓ b' : ℤ) (a' : Fin (d - 1) → ℤ),
        ∃ (b : ℤ) (a : Fin (d - 1) → ℤ),
          IsChildCell d ℓ (trees t ℓ b a) (trees t (ℓ - 1) b' a')) ∧
      (∀ (t : Fin m) (ℓ : ℤ) (p : HypSpace d),
        ∃! ba : ℤ × (Fin (d - 1) → ℤ), p ∈ (trees t ℓ ba.1 ba.2).toSet) ∧
      (∀ p q : HypSpace d, p ≠ q → dist p q ≤ Δ →
        ∃ (t : Fin m) (ℓ b : ℤ) (a : Fin (d - 1) → ℤ),
          p ∈ (trees t ℓ b a).toSet ∧
          q ∈ (trees t ℓ b a).toSet ∧
          Metric.diam (trees t ℓ b a).toSet ≤ 64 * (d : ℝ) * √(d : ℝ) * dist p q) := by
  intro _
  let e : Fin 3 × Fin (evenDim d + 1) ≃ Fin (3 * (evenDim d + 1)) := finProdFinEquiv
  refine ⟨3 * (evenDim d + 1), fun t ↦ shiftedCell d (e.symm t).1 (e.symm t).2,
    numShiftedQuadtrees_le d, ?_, ?_, ?_⟩
  · intro t ℓ b' a'
    exact shiftedCell_parent_isChildCell hd (e.symm t).1 (e.symm t).2 ℓ b' a'
  · intro t ℓ p
    exact shiftedCell_partition hd (e.symm t).1 (e.symm t).2 ℓ p
  · intro p q hpq _
    obtain ⟨i, j, ℓ, b, a, hp, hq, hdiam⟩ := shiftedQuadtrees_cover_pair hd hpq
    refine ⟨e (i, j), ℓ, b, a, ?_, ?_, ?_⟩ <;> simpa using ‹_›

end LocalitySensitiveCover

end Papers.arxiv_2305_01356
