module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Scott Pesme, Nicolas Flammarion,
   "Saddle-to-Saddle Dynamics in Diagonal Linear Networks", arXiv:2304.00488 (v2),
   https://arxiv.org/abs/2304.00488. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_00488.Setup
public import Papers.arxiv_2304_00488.ConstrainedMin
public import PaperLib.Statistics.HighDimensional.RestrictedIsometry

import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Topology.Order.LocalExtr

/-!
# Restricted Isometry Setting, Candès Uniqueness, and Subspace Error Bounds

This module formalizes the $2r$-Restricted Isometry Property (RIP) and separation gap setting
from Section 2 (`Sections/intuition.tex`) and Appendix D.2 (`Appendix/appendix.tex`) of Scott Pesme
and Nicolas Flammarion, *Saddle-to-Saddle Dynamics in Diagonal Linear Networks*
(`arXiv:2304.00488v2`).

## Main declarations

- `prefixSet`, `prefixVec`, `gapVal`, `gapVal_eq_min_pair`: coordinate prefix masks, prefix
  truncation, and the separation gap $\lambda = \min_{i < r} (|\beta^\star_i| -
  |\beta^\star_{i+1}|)$.
- `RIPSetting`, `RIPSetting.eps`, `RIPSetting.gapVal_pos`, `RIPSetting.r_pos`,
  `RIPSetting.abs_sub_abs_succ_ge_gapVal`, `RIPSetting.abs_pos_of_lt_r`: canonical $2r$-RIP and
  gap setting on `Matrix.IsScaledRestrictedIsometry`, together with Candès exact $\ell_1$ and
  $\ell_0$ uniqueness (`RIPSetting.eq_betaStar_of_l1Norm_le`,
  `RIPSetting.eq_betaStar_of_isMinOn_and_l1Norm_le`, `RIPSetting.eq_betaStar_of_l0Norm_le`).
- `linearIndependent_matrixCol_of_isRestrictedIsometry`, `exists_subspace_quadMin`,
  `rip_subspace_sol_norm_le`, `rip_subspace_sol_norm_le_two`, `rip_grad_coord_sub_le`: RIP
  column linear independence, restricted subspace minimizers, and perturbation bounds for subspace
  solutions and off-support gradients.

## Source correspondence

- `Sections/intuition.tex` (`RIPsetting`): `RIPSetting`, `gapVal`, `RIPSetting.eps`.
- `Sections/intuition.tex` and `Appendix/appendix.tex`: Candès uniqueness and RIP subspace/gradient
  perturbation bounds.

## Formalization Notes

None in the definitions and Candès uniqueness results of this module; see
`Papers/arxiv_2304_00488/RIP.lean` for the printed interval typo in `app:cor:RIP`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2304_00488

open Filter Finset Matrix Metric PaperLib.Matrix Set Topology Real
open scoped BigOperators InnerProductSpace

/-! ### 1. Prefix Supports, Separation Gap, `RIPSetting`, and Candès Uniqueness -/

/-- Finset of coordinate indices `{j : Fin d | (j : ℕ) < k}`. -/
def prefixSet (d k : ℕ) : Finset (Fin d) :=
  Finset.univ.filter fun j : Fin d ↦ (j : ℕ) < k

/-- Definitional unfolding of `prefixSet`. -/
theorem prefixSet_def (d k : ℕ) :
    prefixSet d k = Finset.univ.filter fun j : Fin d ↦ (j : ℕ) < k :=
  rfl

@[simp]
theorem mem_prefixSet_iff (d k : ℕ) (j : Fin d) :
    j ∈ prefixSet d k ↔ (j : ℕ) < k := by
  simp [prefixSet_def]

@[simp]
theorem prefixSet_zero (d : ℕ) : prefixSet d 0 = ∅ := by
  ext j; simp

theorem card_prefixSet_of_le {d k : ℕ} (hk : k ≤ d) : (prefixSet d k).card = k := by
  have heq : prefixSet d k = Finset.univ.image (Fin.castLE hk) := by
    ext j
    simp only [mem_prefixSet_iff, Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun hj ↦ ⟨⟨j, hj⟩, rfl⟩, fun ⟨a, ha⟩ ↦ ha ▸ a.2⟩
  rw [heq, Finset.card_image_of_injective _ (Fin.castLE_injective hk), Finset.card_fin]

/-- Prefix truncation keeping coordinates `(j : ℕ) < k` of `β` and zeroing the rest. -/
def prefixVec {d : ℕ} (k : ℕ) (β : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun j : Fin d ↦ if (j : ℕ) < k then β j else 0

/-- Definitional unfolding of `prefixVec`. -/
theorem prefixVec_def {d : ℕ} (k : ℕ) (β : EuclideanSpace ℝ (Fin d)) :
    prefixVec k β = WithLp.toLp 2 fun j : Fin d ↦ if (j : ℕ) < k then β j else 0 :=
  rfl

@[simp]
theorem prefixVec_apply {d : ℕ} (k : ℕ) (β : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    prefixVec k β j = if (j : ℕ) < k then β j else 0 :=
  rfl

@[simp]
theorem prefixVec_zero {d : ℕ} (β : EuclideanSpace ℝ (Fin d)) :
    prefixVec 0 β = 0 := by
  ext j; simp

theorem prefixVec_eq_self_of_le {d k : ℕ} {β : EuclideanSpace ℝ (Fin d)}
    (hβ : ∀ j : Fin d, k ≤ (j : ℕ) → β j = 0) :
    prefixVec k β = β := by
  ext j
  by_cases hj : (j : ℕ) < k
  · simp [hj]
  · simp [hj, hβ j (Nat.le_of_not_lt hj)]

/-- Separation gap `λ = min_{i < r} (|β⋆_i| - |β⋆_{i+1}|)` (taking `|β⋆_d| = 0` when `i + 1 = d`,
and returning `0` when `r = 0`). -/
def gapVal {d : ℕ} (βstar : EuclideanSpace ℝ (Fin d)) (r : ℕ) : ℝ := by
  classical
  exact if h : (prefixSet d r).Nonempty then
    (prefixSet d r).inf' h fun k ↦
      (|βstar k| - if hk : (k : ℕ) + 1 < d then |βstar ⟨(k : ℕ) + 1, hk⟩| else 0)
  else 0

/-- Definitional unfolding of `gapVal`. -/
theorem gapVal_def {d : ℕ} (βstar : EuclideanSpace ℝ (Fin d)) (r : ℕ) :
    gapVal βstar r = by
      classical
      exact if h : (prefixSet d r).Nonempty then
        (prefixSet d r).inf' h fun k ↦
          (|βstar k| - if hk : (k : ℕ) + 1 < d then |βstar ⟨(k : ℕ) + 1, hk⟩| else 0)
      else 0 :=
  rfl

/-- Equivalence between `gapVal` and the split form separating consecutive gaps `k + 1 < r` from
the tail magnitude `|β⋆_{r-1}|`. -/
theorem gapVal_eq_min_pair {d r : ℕ} (βstar : EuclideanSpace ℝ (Fin d)) (hr : 0 < r)
    (hrd : r ≤ d) (hsupp_zero : ∀ i : Fin d, r ≤ (i : ℕ) → βstar i = 0) :
    gapVal βstar r =
      if h : 1 < r then
        min ((Finset.univ : Finset (Fin (r - 1))).inf'
            ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ fun k ↦
            |βstar ⟨k.1, by omega⟩| - |βstar ⟨k.1 + 1, by omega⟩|)
          |βstar ⟨r - 1, by omega⟩|
      else |βstar ⟨r - 1, by omega⟩| := by
  classical
  have hne : (prefixSet d r).Nonempty := ⟨⟨0, by omega⟩, by simp; omega⟩
  rw [gapVal_def, dite_eq_left hne]
  let f : Fin d → ℝ := fun k ↦
    |βstar k| - if hk : (k : ℕ) + 1 < d then |βstar ⟨(k : ℕ) + 1, hk⟩| else 0
  have hlast : f ⟨r - 1, by omega⟩ = |βstar ⟨r - 1, by omega⟩| := by
    dsimp [f]
    split_ifs with hk
    · have hrk : r ≤ ((⟨r - 1 + 1, hk⟩ : Fin d) : ℕ) := by change r ≤ r - 1 + 1; omega
      simp [hsupp_zero _ hrk]
    · simp
  by_cases h1 : 1 < r
  · rw [dite_eq_left h1]
    let g : Fin (r - 1) → ℝ := fun k ↦ |βstar ⟨k.1, by omega⟩| - |βstar ⟨k.1 + 1, by omega⟩|
    refine le_antisymm ?_ ?_
    · refine le_min (Finset.le_inf' _ _ fun k _ ↦ ?_) ?_
      · have hfeq : f ⟨k.1, by omega⟩ = g k := by
          dsimp [f, g]; rw [dite_eq_left (by omega : k.1 + 1 < d)]
        have hk_mem : (⟨k.1, by omega⟩ : Fin d) ∈ prefixSet d r :=
          (mem_prefixSet_iff d r _).2 (by change k.1 < r; omega)
        exact (Finset.inf'_le f hk_mem).trans_eq hfeq
      · have hr_mem : (⟨r - 1, by omega⟩ : Fin d) ∈ prefixSet d r :=
          (mem_prefixSet_iff d r _).2 (by change r - 1 < r; omega)
        exact (Finset.inf'_le f hr_mem).trans_eq hlast
    · refine Finset.le_inf' _ _ fun k hk ↦ ?_
      rw [mem_prefixSet_iff] at hk
      rcases Nat.lt_or_eq_of_le (Nat.le_sub_one_of_lt hk) with hk_lt | hk_eq
      · have hfeq : f k = g ⟨k.1, hk_lt⟩ := by
          dsimp [f, g]; rw [dite_eq_left (by omega : (k : ℕ) + 1 < d)]
        change _ ≤ f k
        rw [hfeq]
        exact (min_le_left _ _).trans (Finset.inf'_le g (Finset.mem_univ _))
      · change _ ≤ f k
        rw [show k = ⟨r - 1, by omega⟩ from Fin.ext hk_eq, hlast]
        exact min_le_right _ _
  · rw [dite_eq_right h1]
    have hinf_eq : (prefixSet d r).inf' hne f = f ⟨r - 1, by omega⟩ := by
      refine le_antisymm
        (Finset.inf'_le f ((mem_prefixSet_iff d r _).2 (by change r - 1 < r; omega)))
        (Finset.le_inf' _ _ fun k hk ↦ ?_)
      rw [mem_prefixSet_iff] at hk
      rw [show k = ⟨r - 1, by omega⟩ from Fin.ext (show (k : ℕ) = r - 1 by omega)]
    change (prefixSet d r).inf' hne f = _
    rw [hinf_eq, hlast]

/-- Canonical $2r$-RIP and separation gap setting (`Sections/intuition.tex`). -/
@[ext]
structure RIPSetting where
  /-- Sample dimension `n`. -/
  n : ℕ
  /-- Ambient parameter dimension `d`. -/
  d : ℕ
  /-- Sparsity level `r`. -/
  r : ℕ
  /-- Positivity of sample count `n`. -/
  hn : 0 < n
  /-- Sparsity bound `r ≤ d`. -/
  hrd : r ≤ d
  /-- Feature matrix `X ∈ ℝ^{n × d}`. -/
  X : Matrix (Fin n) (Fin d) ℝ
  /-- Observation vector `y ∈ ℝ^n`. -/
  y : EuclideanSpace ℝ (Fin n)
  /-- True `r`-sparse ground-truth predictor `β⋆ ∈ ℝ^d`. -/
  βstar : EuclideanSpace ℝ (Fin d)
  /-- Noiseless linear observation relation `y_i = ⟨β⋆, x_i⟩`. -/
  hy : ∀ i : Fin n, y i = ⟪βstar, matrixRow X i⟫_ℝ
  /-- RIP distortion constant `tε`. -/
  tε : ℝ
  /-- Scaled `2r`-RIP condition on `X` with scale `n`. -/
  hrip : X.IsScaledRestrictedIsometry (n : ℝ) (2 * r) tε
  /-- Candès threshold `tε < √2 - 1`. -/
  htε_lt : tε < Real.sqrt 2 - 1
  /-- Magnitudes of `β⋆` are nonincreasing with coordinate index. -/
  hordered : ∀ i j : Fin d, i ≤ j → |βstar j| ≤ |βstar i|
  /-- Exact support condition: `r ≤ i ↔ β⋆_i = 0`. -/
  hsupp : ∀ i : Fin d, r ≤ (i : ℕ) ↔ βstar i = 0
  /-- Separation gap assumption `5 tε ‖β⋆‖ < λ / 2`. -/
  hgap : 5 * tε * ‖βstar‖ < gapVal βstar r / 2

namespace RIPSetting

/-- Scaled perturbation parameter `ε = 5 tε`. -/
def eps (S : RIPSetting) : ℝ := 5 * S.tε

/-- Definitional unfolding of `RIPSetting.eps`. -/
theorem eps_def (S : RIPSetting) : S.eps = 5 * S.tε := rfl

/-- Nonnegativity of the RIP distortion constant `S.tε`. -/
theorem tε_nonneg (S : RIPSetting) : 0 ≤ S.tε := S.hrip.delta_nonneg

/-- Nonnegativity of the scaled perturbation constant `S.eps`. -/
theorem eps_nonneg (S : RIPSetting) : 0 ≤ S.eps :=
  mul_nonneg (by norm_num) S.tε_nonneg

/-- Strict upper bound `S.tε < 1 / 2` implied by `S.tε < √2 - 1`. -/
theorem tε_lt_half (S : RIPSetting) : S.tε < 1 / 2 := by
  have hsqrt : Real.sqrt 2 < 3 / 2 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  linarith [S.htε_lt]

/-- Positivity of the separation gap `gapVal S.βstar S.r`. -/
theorem gapVal_pos (S : RIPSetting) : 0 < gapVal S.βstar S.r := by
  have hnn : 0 ≤ 5 * S.tε * ‖S.βstar‖ :=
    mul_nonneg (mul_nonneg (by norm_num) S.tε_nonneg) (norm_nonneg _)
  linarith [S.hgap]

/-- Positivity of the sparsity level `0 < S.r`. -/
theorem r_pos (S : RIPSetting) : 0 < S.r := by
  by_contra h0
  have hr0 : S.r = 0 := Nat.eq_zero_of_not_pos h0
  have hemp : ¬ (prefixSet S.d S.r).Nonempty := by
    rw [hr0, prefixSet_zero]; exact Finset.not_nonempty_empty
  have hgv : gapVal S.βstar S.r = 0 := by classical rw [gapVal_def, dite_eq_right hemp]
  linarith [S.gapVal_pos]

/-- Consecutive magnitude differences on the support are bounded below by `gapVal S.βstar S.r`. -/
theorem abs_sub_abs_succ_ge_gapVal (S : RIPSetting) {i j : Fin S.d}
    (hi : (i : ℕ) < S.r) (hij : i < j) :
    gapVal S.βstar S.r ≤ |S.βstar i| - |S.βstar j| := by
  classical
  have hne : (prefixSet S.d S.r).Nonempty := ⟨i, by simp [hi]⟩
  have hi1 : (i : ℕ) + 1 < S.d := lt_of_le_of_lt hij j.isLt
  have hle_next : |S.βstar j| ≤ |S.βstar ⟨(i : ℕ) + 1, hi1⟩| :=
    S.hordered ⟨(i : ℕ) + 1, hi1⟩ j (Fin.mk_le_mk.2 hij)
  have hinf := Finset.inf'_le (f := fun k : Fin S.d ↦
    (|S.βstar k| - if hk : (k : ℕ) + 1 < S.d then |S.βstar ⟨(k : ℕ) + 1, hk⟩| else 0))
    ((mem_prefixSet_iff S.d S.r i).2 hi)
  rw [gapVal_def, dite_eq_left hne]
  rw [dite_eq_left hi1] at hinf
  linarith

/-- Every active coordinate magnitude `|β⋆_i|` (`i < r`) is at least `gapVal S.βstar S.r`. -/
theorem abs_ge_gapVal_of_lt_r (S : RIPSetting) {i : Fin S.d} (hi : (i : ℕ) < S.r) :
    gapVal S.βstar S.r ≤ |S.βstar i| := by
  classical
  have hne : (prefixSet S.d S.r).Nonempty := ⟨i, by simp [hi]⟩
  have hinf := Finset.inf'_le (f := fun k : Fin S.d ↦
    (|S.βstar k| - if hk : (k : ℕ) + 1 < S.d then |S.βstar ⟨(k : ℕ) + 1, hk⟩| else 0))
    ((mem_prefixSet_iff S.d S.r i).2 hi)
  rw [gapVal_def, dite_eq_left hne]
  have hnn : 0 ≤ if hk : (i : ℕ) + 1 < S.d then |S.βstar ⟨(i : ℕ) + 1, hk⟩| else 0 := by
    split_ifs <;> positivity
  linarith

/-- Strict positivity of `|β⋆_i|` for all `i < r`. -/
theorem abs_pos_of_lt_r (S : RIPSetting) {i : Fin S.d} (hi : (i : ℕ) < S.r) :
    0 < |S.βstar i| :=
  lt_of_lt_of_le S.gapVal_pos (S.abs_ge_gapVal_of_lt_r hi)

/-- Nonzero property of active coordinates `S.βstar i` for `i < S.r`. -/
theorem betaStar_ne_zero_of_lt_r (S : RIPSetting) {i : Fin S.d} (hi : (i : ℕ) < S.r) :
    S.βstar i ≠ 0 :=
  abs_pos.1 (S.abs_pos_of_lt_r hi)

/-- Double perturbation bound `2 * S.eps * ‖S.βstar‖ < |S.βstar i|` for active `i < S.r`. -/
theorem two_eps_norm_lt_abs_of_lt_r (S : RIPSetting) {i : Fin S.d} (hi : (i : ℕ) < S.r) :
    2 * (S.eps * ‖S.βstar‖) < |S.βstar i| := by
  rw [eps_def]
  exact lt_of_lt_of_le (by linarith [S.hgap]) (S.abs_ge_gapVal_of_lt_r hi)

/-- Double perturbation bound `2 * S.eps * ‖S.βstar‖ < |S.βstar i| - |S.βstar j|` for `i < j`. -/
theorem two_eps_norm_lt_abs_sub_of_lt (S : RIPSetting) {i j : Fin S.d}
    (hi : (i : ℕ) < S.r) (hij : i < j) :
    2 * (S.eps * ‖S.βstar‖) < |S.βstar i| - |S.βstar j| := by
  rw [eps_def]
  exact lt_of_lt_of_le (by linarith [S.hgap]) (S.abs_sub_abs_succ_ge_gapVal hi hij)

/-- The gradient of `quadLoss S.X S.y` vanishes at `S.βstar`. -/
theorem quadGrad_betaStar (S : RIPSetting) : quadGrad S.X S.y S.βstar = 0 := by
  ext j
  simp only [quadGrad_apply, PiLp.zero_apply]
  have h0 : ∀ i : Fin S.n, ⟪S.βstar, matrixRow S.X i⟫_ℝ - S.y i = 0 := fun i ↦ by
    rw [S.hy i, sub_self]
  simp [h0]

/-- The quadratic loss `quadLoss S.X S.y` vanishes at `S.βstar`. -/
theorem quadLoss_betaStar (S : RIPSetting) : quadLoss S.X S.y S.βstar = 0 := by
  rw [quadLoss_def]
  have h0 : ∀ i : Fin S.n, (⟪S.βstar, matrixRow S.X i⟫_ℝ - S.y i) ^ 2 = 0 := fun i ↦ by
    rw [S.hy i, sub_self, zero_pow two_ne_zero]
  simp [h0]

/-- **Candès exact `ℓ₁` uniqueness** (`Sections/intuition.tex`): under `RIPSetting`, any
predictor `β'` fitting `y` with `‖β'‖₁ ≤ ‖β⋆‖₁` equals `β⋆`. -/
theorem eq_betaStar_of_l1Norm_le (S : RIPSetting) {β' : EuclideanSpace ℝ (Fin S.d)}
    (hy' : ∀ i : Fin S.n, S.y i = ⟪β', matrixRow S.X i⟫_ℝ)
    (hl1 : EuclideanSpace.l1Norm β' ≤ EuclideanSpace.l1Norm S.βstar) :
    β' = S.βstar := by
  classical
  have hfit : ∀ (b : EuclideanSpace ℝ (Fin S.d)),
      (∀ i : Fin S.n, S.y i = ⟪b, matrixRow S.X i⟫_ℝ) →
      vecL2Norm (WithLp.ofLp S.y - S.X *ᵥ WithLp.ofLp b) ≤ 0 := fun b hb ↦ by
    have hz : WithLp.ofLp S.y - S.X *ᵥ WithLp.ofLp b = 0 := by
      ext i
      rw [Pi.sub_apply, Pi.zero_apply, Matrix.mulVec, dotProduct]
      change S.y i - ∑ j : Fin S.d, S.X i j * b j = 0
      rw [← inner_matrixRow_eq S.X i b, ← hb i, sub_self]
    rw [hz, vecL2Norm_zero]
  have hsp : IsSparseVec S.r (WithLp.ofLp S.βstar) :=
    ⟨prefixSet S.d S.r, (card_prefixSet_of_le S.hrd).le, fun j hj ↦
      (S.hsupp j).1 (by simpa using hj)⟩
  have hbest0 : vecL1Norm (WithLp.ofLp S.βstar -
      bestSparseApprox S.r (WithLp.ofLp S.βstar)) = 0 := by
    have hle := vecL1Norm_sub_bestSparseApprox_le_of_isSparseVec (WithLp.ofLp S.βstar) hsp
    rw [sub_self, vecL1Norm_zero] at hle
    exact le_antisymm hle (vecL1Norm_nonneg _)
  have hcandes := S.hrip.vecL2Norm_sub_le_candes (s := S.r) (η := 0) S.r_pos S.htε_lt
    (hfit S.βstar S.hy) (hfit β' hy')
    (by simpa only [EuclideanSpace.l1Norm_def, vecL1Norm_def] using hl1)
  rw [zero_div, mul_zero, zero_add, hbest0, mul_zero] at hcandes
  have hsub0 : WithLp.ofLp S.βstar - WithLp.ofLp β' = 0 :=
    vecL2Norm_eq_zero_iff.1 (le_antisymm hcandes (vecL2Norm_nonneg _))
  ext j
  exact (sub_eq_zero.1 (congrFun hsub0 j)).symm

/-- Any global minimizer `β'` of `quadLoss S.X S.y` with `‖β'‖₁ ≤ ‖β⋆‖₁` equals `β⋆`. -/
theorem eq_betaStar_of_isMinOn_and_l1Norm_le (S : RIPSetting) {β' : EuclideanSpace ℝ (Fin S.d)}
    (hmin : IsMinOn (quadLoss S.X S.y) univ β')
    (hl1 : EuclideanSpace.l1Norm β' ≤ EuclideanSpace.l1Norm S.βstar) :
    β' = S.βstar := by
  have heq0 : quadLoss S.X S.y β' = 0 :=
    le_antisymm ((hmin (Set.mem_univ S.βstar)).trans_eq S.quadLoss_betaStar)
      (quadLoss_nonneg _ _ _)
  rw [quadLoss_def] at heq0
  have hn_pos' : (0 : ℝ) < (S.n : ℝ) := Nat.cast_pos.2 S.hn
  have hn_pos : (0 : ℝ) < 2 * (S.n : ℝ) := by positivity
  have hsum0 : ∑ i : Fin S.n, (⟪β', matrixRow S.X i⟫_ℝ - S.y i) ^ 2 = 0 :=
    (mul_eq_zero.1 heq0).resolve_left (inv_ne_zero hn_pos.ne')
  refine S.eq_betaStar_of_l1Norm_le (fun i ↦ ?_) hl1
  have hi2 := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).1 hsum0 i
    (Finset.mem_univ i)
  exact (sub_eq_zero.1 (sq_eq_zero_iff.1 hi2)).symm

/-- **Candès exact `ℓ₀` uniqueness** (`Sections/intuition.tex`): under `RIPSetting`, any
predictor `β'` fitting `y` with `‖β'‖₀ ≤ r` equals `β⋆`. -/
theorem eq_betaStar_of_l0Norm_le (S : RIPSetting) {β' : EuclideanSpace ℝ (Fin S.d)}
    (hy' : ∀ i : Fin S.n, S.y i = ⟪β', matrixRow S.X i⟫_ℝ)
    (hl0 : EuclideanSpace.l0Norm β' ≤ S.r) :
    β' = S.βstar := by
  classical
  let T₁ : Finset (Fin S.d) := prefixSet S.d S.r
  let T₂ : Finset (Fin S.d) := Finset.univ.filter fun j : Fin S.d ↦ β' j ≠ 0
  let u : Fin S.d → ℝ := WithLp.ofLp (S.βstar - β')
  have hu_sp : IsSparseVec (2 * S.r) u := by
    refine ⟨T₁ ∪ T₂, (Finset.card_union_le T₁ T₂).trans ?_, fun j hj ↦ ?_⟩
    · have h1 : T₁.card ≤ S.r := (card_prefixSet_of_le S.hrd).le
      have h2 : T₂.card ≤ S.r := by simpa [EuclideanSpace.l0Norm_def, T₂] using hl0
      omega
    · have hb1 : S.βstar j = 0 := (S.hsupp j).1 (by
        simpa [T₁] using fun h ↦ hj (Finset.mem_union_left T₂ h))
      have hb2 : β' j = 0 := by simpa [T₂] using fun h ↦ hj (Finset.mem_union_right T₁ h)
      change S.βstar j - β' j = 0
      rw [hb1, hb2, sub_self]
  have hXu : S.X *ᵥ u = 0 := by
    ext i
    rw [Matrix.mulVec, dotProduct, Pi.zero_apply]
    have h2 : ⟪S.βstar - β', matrixRow S.X i⟫_ℝ = 0 := by
      rw [inner_sub_left, ← S.hy i, ← hy' i, sub_self]
    simpa [u, inner_matrixRow_eq S.X i (S.βstar - β')] using h2
  have hlow := S.hrip.lower_bound hu_sp
  rw [hXu, vecL2NormSq_zero] at hlow
  have hn_pos : (0 : ℝ) < S.n := Nat.cast_pos.2 S.hn
  have h1t : 0 < 1 - S.tε := by linarith [S.tε_lt_half]
  have hu0 : u = 0 := vecL2NormSq_eq_zero_iff.1
    (le_antisymm (by nlinarith [mul_pos hn_pos h1t, vecL2NormSq_nonneg u])
      (vecL2NormSq_nonneg u))
  ext j
  exact (sub_eq_zero.1 (congrFun hu0 j)).symm

end RIPSetting

/-! ### 2. Bridges Between `quadGrad`, `Matrix`, and Restricted Isometry -/

/-- Coordinatewise `ℓ_∞`-to-`ℓ₂` bound `|v i| ≤ ‖v‖` on `EuclideanSpace ℝ (Fin d)`. -/
theorem abs_apply_le_norm {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    |v i| ≤ ‖v‖ :=
  (EuclideanSpace.abs_apply_le_pi_norm v i).trans (EuclideanSpace.pi_norm_le_norm v)

private lemma vecL2Norm_ofLp_eq {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    vecL2Norm (WithLp.ofLp v) = ‖v‖ := by
  rw [vecL2Norm_eq_norm_toLp]

private lemma mulVec_ofLp_eq {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (β : EuclideanSpace ℝ (Fin d)) (i : Fin n) :
    (X *ᵥ WithLp.ofLp β) i = ⟪β, matrixRow X i⟫_ℝ := by
  rw [inner_matrixRow_eq, Matrix.mulVec, dotProduct]

private lemma quadGrad_eq_scaled_gram {n d : ℕ} (hn : 0 < n)
    {X : Matrix (Fin n) (Fin d) ℝ} {y : EuclideanSpace ℝ (Fin n)}
    {βstar : EuclideanSpace ℝ (Fin d)} (hy : ∀ i : Fin n, y i = ⟪βstar, matrixRow X i⟫_ℝ)
    (β : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    quadGrad X y β j =
      (((Real.sqrt (n : ℝ))⁻¹ • X)ᵀ *ᵥ
        (((Real.sqrt (n : ℝ))⁻¹ • X) *ᵥ WithLp.ofLp (β - βstar))) j := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn
  have hsq : (Real.sqrt (n : ℝ))⁻¹ * (Real.sqrt (n : ℝ))⁻¹ = (n : ℝ)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt hn_pos.le]
  rw [quadGrad_apply, Matrix.mulVec, dotProduct]
  simp only [Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
  calc (n : ℝ)⁻¹ * ∑ i : Fin n, X i j * (⟪β, matrixRow X i⟫_ℝ - y i)
      = ((Real.sqrt (n : ℝ))⁻¹ * (Real.sqrt (n : ℝ))⁻¹) *
          ∑ i : Fin n, X i j * ⟪β - βstar, matrixRow X i⟫_ℝ := by
          rw [hsq]
          exact congrArg _ (Finset.sum_congr rfl fun i _ ↦ by rw [inner_sub_left, hy i])
    _ = ∑ i : Fin n, (Real.sqrt (n : ℝ))⁻¹ * X i j *
          ∑ l : Fin d, ((Real.sqrt (n : ℝ))⁻¹ * X i l) * (β - βstar) l := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [inner_matrixRow_eq, Finset.mul_sum]
          conv_lhs => rw [Finset.mul_sum]
          conv_rhs => rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          change (Real.sqrt (n : ℝ))⁻¹ * (Real.sqrt (n : ℝ))⁻¹ *
              (X i j * (X i l * (β - βstar) l)) =
            (Real.sqrt (n : ℝ))⁻¹ * X i j * ((Real.sqrt (n : ℝ))⁻¹ * X i l * (β - βstar) l)
          ring

private lemma neg_quadGrad_eq_scaled_gram {n d : ℕ} (hn : 0 < n)
    {X : Matrix (Fin n) (Fin d) ℝ} {y : EuclideanSpace ℝ (Fin n)}
    {βstar : EuclideanSpace ℝ (Fin d)} (hy : ∀ i : Fin n, y i = ⟪βstar, matrixRow X i⟫_ℝ)
    (β : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    -quadGrad X y β j =
      (((Real.sqrt (n : ℝ))⁻¹ • X)ᵀ *ᵥ
        (((Real.sqrt (n : ℝ))⁻¹ • X) *ᵥ WithLp.ofLp (βstar - β))) j := by
  rw [quadGrad_eq_scaled_gram hn hy]
  have hsub : WithLp.ofLp (βstar - β) = -WithLp.ofLp (β - βstar) := by
    ext i; simp [PiLp.sub_apply]
  rw [hsub, Matrix.mulVec_neg, Matrix.mulVec_neg, Pi.neg_apply]

/-- Linear independence of any subset `T` of columns of `X` of size `≤ s` whenever
`(√n)⁻¹ • X` satisfies `s`-RIP with constant `δ < 1`. -/
theorem linearIndependent_matrixCol_of_isRestrictedIsometry {n d s : ℕ} {δ : ℝ}
    (_hn : 0 < n) {X : Matrix (Fin n) (Fin d) ℝ}
    (hA : ((Real.sqrt (n : ℝ))⁻¹ • X).IsRestrictedIsometry s δ) (hδ : δ < 1)
    {T : Finset (Fin d)} (hT : T.card ≤ s) :
    LinearIndependent ℝ (fun j : T ↦ matrixCol X j) := by
  classical
  rw [linearIndependent_iff']
  intro t c hc j₀ hj₀
  let u : Fin d → ℝ := fun j ↦ if h : j ∈ T then if ⟨j, h⟩ ∈ t then c ⟨j, h⟩ else 0 else 0
  have hu_sp : IsSparseVec s u := ⟨T, hT, fun j hj ↦ by simp [u, hj]⟩
  have hXu : X *ᵥ u = 0 := by
    ext i
    rw [Matrix.mulVec, dotProduct, Pi.zero_apply]
    have hci : (∑ x ∈ t, c x • matrixCol X x) i = 0 := by rw [hc]; rfl
    have hsum_apply : ∀ s : Finset T,
        (∑ x ∈ s, c x • matrixCol X x) i = ∑ x ∈ s, c x * X i x.1 := fun s ↦ by
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          matrixCol_apply, Finset.sum_insert ha, ih]
    rw [hsum_apply t] at hci
    have hsub : ∑ j : Fin d, X i j * u j = ∑ j ∈ T, X i j * u j := by
      rw [← Finset.sum_subset (Finset.subset_univ T)]
      intro j _ hj; simp [u, hj]
    rw [hsub, ← Finset.sum_coe_sort T (fun j ↦ X i j * u j),
      ← Finset.sum_subset (Finset.subset_univ t) (fun x _ hx ↦ by simp [u, x.2, hx])]
    simpa [u, mul_comm] using hci
  have hAu : ((Real.sqrt (n : ℝ))⁻¹ • X) *ᵥ u = 0 := by
    ext i
    have h0 : ∑ j : Fin d, X i j * u j = 0 := by
      have hi := congrFun hXu i
      simpa [Matrix.mulVec, dotProduct] using hi
    change ∑ j : Fin d, ((Real.sqrt (n : ℝ))⁻¹ * X i j) * u j = 0
    simp_rw [mul_assoc, ← Finset.mul_sum, h0, mul_zero]
  have hlow := hA.lower_bound hu_sp
  rw [hAu, vecL2NormSq_zero] at hlow
  have h1δ : 0 < 1 - δ := by linarith
  have hu0 : u = 0 := vecL2NormSq_eq_zero_iff.1
    (le_antisymm (by nlinarith [vecL2NormSq_nonneg u]) (vecL2NormSq_nonneg u))
  simpa [u, j₀.2, hj₀] using congrFun hu0 j₀.1

/-- Existence of an unconstrained subspace minimizer `β` supported on `J` whenever
`J.card ≤ s` and `(√n)⁻¹ • X` satisfies `s`-RIP with `δ < 1`. -/
theorem exists_subspace_quadMin {n d s : ℕ} {δ : ℝ} (hn : 0 < n)
    {X : Matrix (Fin n) (Fin d) ℝ} (y : EuclideanSpace ℝ (Fin n))
    (hA : ((Real.sqrt (n : ℝ))⁻¹ • X).IsRestrictedIsometry s δ) (hδ : δ < 1)
    {J : Finset (Fin d)} (hJ : J.card ≤ s) :
    ∃ β : EuclideanSpace ℝ (Fin d),
      (∀ j ∉ J, β j = 0) ∧ ∀ j ∈ J, quadGrad X y β j = 0 := by
  classical
  let V : Set (EuclideanSpace ℝ (Fin d)) := {β | ∀ j ∉ J, β j = 0}
  have hV_closed : IsClosed V := by
    rw [show V = ⋂ j ∈ Jᶜ, {β : EuclideanSpace ℝ (Fin d) | β j = 0} by ext β; simp [V]]
    exact isClosed_biInter fun j _ ↦
      isClosed_eq (PiLp.continuous_apply 2 (fun _ ↦ ℝ) j) continuous_const
  let c : ℝ := Real.sqrt ((n : ℝ) * (1 - δ))
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn
  have h1δ : 0 < 1 - δ := by linarith
  have hc_pos : 0 < c := Real.sqrt_pos.2 (mul_pos hn_pos h1δ)
  have hbound : ∀ β ∈ V, c * ‖β‖ ≤ ‖residualVec X y β‖ + ‖y‖ := by
    intro β hβ
    have hlow := hA.lower_bound ⟨J, hJ, fun j hj ↦ hβ j hj⟩
    have hAu_sq : vecL2NormSq (((Real.sqrt (n : ℝ))⁻¹ • X) *ᵥ WithLp.ofLp β) =
        (n : ℝ)⁻¹ * vecL2NormSq (X *ᵥ WithLp.ofLp β) := by
      simp only [vecL2NormSq_def]
      have hterm : ∀ i : Fin n,
          ((((Real.sqrt (n : ℝ))⁻¹ • X) *ᵥ WithLp.ofLp β) i) ^ 2 =
            (n : ℝ)⁻¹ * ((X *ᵥ WithLp.ofLp β) i) ^ 2 := fun i ↦ by
        have hm : (((Real.sqrt (n : ℝ))⁻¹ • X) *ᵥ WithLp.ofLp β) i =
            (Real.sqrt (n : ℝ))⁻¹ * (X *ᵥ WithLp.ofLp β) i := by
          change ∑ j : Fin d, ((Real.sqrt (n : ℝ))⁻¹ * X i j) * WithLp.ofLp β j =
            (Real.sqrt (n : ℝ))⁻¹ * ∑ j : Fin d, X i j * WithLp.ofLp β j
          simp_rw [mul_assoc, ← Finset.mul_sum]
        rw [hm, mul_pow, inv_pow, Real.sq_sqrt hn_pos.le]
      simp_rw [hterm, ← Finset.mul_sum]
    rw [hAu_sq, show vecL2NormSq (WithLp.ofLp β) = ‖β‖ ^ 2 by
      rw [← sq_vecL2Norm, vecL2Norm_ofLp_eq]] at hlow
    have hXsq : (n : ℝ) * (1 - δ) * ‖β‖ ^ 2 ≤ vecL2NormSq (X *ᵥ WithLp.ofLp β) := by
      have hm := mul_le_mul_of_nonneg_left hlow hn_pos.le
      rw [← mul_assoc (n : ℝ) (n : ℝ)⁻¹, mul_inv_cancel₀ hn_pos.ne', one_mul] at hm
      linarith
    have hXnorm : c * ‖β‖ ≤ ‖WithLp.toLp 2 (X *ᵥ WithLp.ofLp β)‖ := by
      rw [← vecL2Norm_eq_norm_toLp (X *ᵥ WithLp.ofLp β), vecL2Norm_def]
      refine Real.le_sqrt_of_sq_le ?_
      rw [mul_pow, Real.sq_sqrt (mul_pos hn_pos h1δ).le]
      exact hXsq
    have hres_eq : WithLp.toLp 2 (X *ᵥ WithLp.ofLp β) = residualVec X y β + y := by
      ext i; simp [PiLp.add_apply, residualVec_apply, mulVec_ofLp_eq]
    exact hXnorm.trans (hres_eq ▸ norm_add_le _ _)
  let R : ℝ := (‖y‖ + Real.sqrt (2 * (n : ℝ) * quadLoss X y 0)) / c
  have hcoercive : ∀ᶠ β in cocompact (EuclideanSpace ℝ (Fin d)) ⊓ 𝓟 V,
      quadLoss X y 0 ≤ quadLoss X y β := by
    rw [(hasBasis_cocompact.inf_principal V).eventually_iff]
    refine ⟨closedBall (0 : EuclideanSpace ℝ (Fin d)) R, isCompact_closedBall 0 R, ?_⟩
    rintro β ⟨hnot_ball, hβV⟩
    have hR_lt : R < ‖β‖ := by simpa [mem_closedBall_zero_iff, not_le] using hnot_ball
    have hc_mul : R * c = ‖y‖ + Real.sqrt (2 * (n : ℝ) * quadLoss X y 0) := by
      dsimp [R]; field_simp [hc_pos.ne']
    have hc_le : R * c ≤ c * ‖β‖ := by nlinarith [hR_lt, hc_pos]
    have hres_ge : Real.sqrt (2 * (n : ℝ) * quadLoss X y 0) ≤ ‖residualVec X y β‖ := by
      linarith [hbound β hβV, hc_mul, hc_le]
    have hq0_nn : 0 ≤ 2 * (n : ℝ) * quadLoss X y 0 :=
      mul_nonneg (by positivity) (quadLoss_nonneg X y 0)
    have hsq : 2 * (n : ℝ) * quadLoss X y 0 ≤ ‖residualVec X y β‖ ^ 2 := by
      calc 2 * (n : ℝ) * quadLoss X y 0
          = (Real.sqrt (2 * (n : ℝ) * quadLoss X y 0)) ^ 2 := (Real.sq_sqrt hq0_nn).symm
        _ ≤ ‖residualVec X y β‖ ^ 2 :=
          sq_le_sq' (by linarith [Real.sqrt_nonneg (2 * (n : ℝ) * quadLoss X y 0)]) hres_ge
    rw [quadLoss_eq_norm_sq X y 0, quadLoss_eq_norm_sq X y β]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hq0_eq : ‖residualVec X y 0‖ ^ 2 = 2 * (n : ℝ) * quadLoss X y 0 := by
      rw [quadLoss_eq_norm_sq X y 0]
      field_simp [hn_pos.ne']
    rw [hq0_eq]
    exact hsq
  obtain ⟨β, hβV, hmin⟩ :=
    ((analyticOnNhd_quadLoss X y).continuousOn.mono (Set.subset_univ V)).exists_isMinOn'
      hV_closed (fun _ _ ↦ rfl) hcoercive
  refine ⟨β, hβV, fun j hj ↦ ?_⟩
  let φ : ℝ → EuclideanSpace ℝ (Fin d) := fun t ↦ β + t • EuclideanSpace.single j (1 : ℝ)
  have hloc : IsLocalMin (quadLoss X y ∘ φ) 0 := Filter.Eventually.of_forall fun t ↦ by
    simpa [φ] using hmin fun i hi ↦ by
      simp [PiLp.add_apply, PiLp.smul_apply, show i ≠ j from fun h ↦ hi (h ▸ hj), hβV i hi]
  have hφ : HasDerivAt φ (EuclideanSpace.single j (1 : ℝ)) 0 := by
    simpa [φ] using
      ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single j (1 : ℝ))).const_add β
  have hgrad0 : HasFDerivAt (quadLoss X y)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) (quadGrad X y β)) (φ 0) := by
    simpa [φ] using hasGradientAt_iff_hasFDerivAt.1 (hasGradientAt_quadLoss X y β)
  have hder : HasDerivAt (quadLoss X y ∘ φ) (quadGrad X y β j) 0 := by
    have hc := hgrad0.comp_hasDerivAt 0 hφ
    rwa [InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_single_right,
      one_mul] at hc
  exact hloc.hasDerivAt_eq_zero hder

/-- Subspace solution error bound `‖β - prefixVec k β⋆‖ ≤ (tε / (1 - tε)) ‖β⋆ - prefixVec k β⋆‖`
for any minimizer on `prefixSet S.d k`. -/
theorem rip_subspace_sol_norm_le (S : RIPSetting) {k : ℕ} (hk : k ≤ S.r)
    {β : EuclideanSpace ℝ (Fin S.d)} (hsupp : ∀ j ∉ prefixSet S.d k, β j = 0)
    (hgrad : ∀ j ∈ prefixSet S.d k, quadGrad S.X S.y β j = 0) :
    ‖β - prefixVec k S.βstar‖ ≤
      (S.tε / (1 - S.tε)) * ‖S.βstar - prefixVec k S.βstar‖ := by
  classical
  let A : Matrix (Fin S.n) (Fin S.d) ℝ := (Real.sqrt (S.n : ℝ))⁻¹ • S.X
  have hA : A.IsRestrictedIsometry (2 * S.r) S.tε := S.hrip.isRestrictedIsometry_inv_sqrt
  let Jk : Finset (Fin S.d) := prefixSet S.d k
  let Jtail : Finset (Fin S.d) := prefixSet S.d S.r \ Jk
  have hJk_card : Jk.card ≤ 2 * S.r :=
    (card_prefixSet_of_le (hk.trans S.hrd)).le.trans (by omega)
  have hunion_card : (Jk ∪ Jtail).card ≤ 2 * S.r := by
    have hsub : Jk ∪ Jtail ⊆ prefixSet S.d S.r := Finset.union_subset (fun j hj ↦ by
      rw [mem_prefixSet_iff] at hj ⊢; exact hj.trans_le hk) Finset.sdiff_subset
    exact (Finset.card_le_card hsub).trans ((card_prefixSet_of_le S.hrd).le.trans (by omega))
  let e : Fin S.d → ℝ := WithLp.ofLp (β - prefixVec k S.βstar)
  let w : Fin S.d → ℝ := WithLp.ofLp (S.βstar - prefixVec k S.βstar)
  have he_supp : ∀ j ∉ Jk, e j = 0 := fun j hj ↦ by
    have hj_not : ¬ (j : ℕ) < k := by simpa [Jk] using hj
    change β j - prefixVec k S.βstar j = 0
    rw [hsupp j hj, prefixVec_apply, ite_eq_right hj_not, sub_self]
  have hw_supp : ∀ j ∉ Jtail, w j = 0 := fun j hj ↦ by
    change S.βstar j - prefixVec k S.βstar j = 0
    by_cases hj_k : (j : ℕ) < k
    · simp [hj_k]
    · have hj_r : S.r ≤ (j : ℕ) := by
        by_contra hlt; push Not at hlt
        exact hj (Finset.mem_sdiff.2 ⟨by simp [hlt], by simp [Jk, hj_k]⟩)
      rw [(S.hsupp j).1 hj_r, prefixVec_apply, ite_eq_right hj_k, sub_self]
  let z : Fin S.d → ℝ := vecRestrict Jk (Aᵀ *ᵥ (A *ᵥ e))
  have hz_eq : z = vecRestrict Jk (Aᵀ *ᵥ (A *ᵥ w)) := by
    ext j
    by_cases hj : j ∈ Jk
    · simp only [z, vecRestrict_apply, ite_eq_left hj]
      have hdiff_ew : e - w = WithLp.ofLp (β - S.βstar) := by ext i; simp [e, w]
      have hsub_zero : (Aᵀ *ᵥ (A *ᵥ (e - w))) j = 0 := by
        rw [hdiff_ew, ← quadGrad_eq_scaled_gram S.hn S.hy β j]; exact hgrad j hj
      rw [Matrix.mulVec_sub, Matrix.mulVec_sub, Pi.sub_apply, sub_eq_zero] at hsub_zero
      exact hsub_zero
    · simp [z, hj]
  have hz_sq : vecL2NormSq z = dotProduct (A *ᵥ z) (A *ᵥ w) := by
    have hvec : (A *ᵥ w) ᵥ* A = Aᵀ *ᵥ (A *ᵥ w) := by
      ext j; simp [Matrix.vecMul, Matrix.mulVec, dotProduct, mul_comm]
    calc vecL2NormSq z = z ⬝ᵥ z := vecL2NormSq_eq_dotProduct z
      _ = ∑ j : Fin S.d, z j * (Aᵀ *ᵥ (A *ᵥ w)) j := by
          rw [dotProduct]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          by_cases hj : j ∈ Jk
          · have hzj : z j = (Aᵀ *ᵥ (A *ᵥ w)) j := by
              rw [hz_eq, vecRestrict_apply, ite_eq_left hj]
            rw [← hzj]
          · have hz0 : z j = 0 := by dsimp [z]; exact ite_eq_right hj
            rw [hz0, zero_mul, zero_mul]
      _ = z ⬝ᵥ (Aᵀ *ᵥ (A *ᵥ w)) := rfl
      _ = (Aᵀ *ᵥ (A *ᵥ w)) ⬝ᵥ z := dotProduct_comm _ _
      _ = ((A *ᵥ w) ᵥ* A) ⬝ᵥ z := by rw [hvec]
      _ = (A *ᵥ w) ⬝ᵥ (A *ᵥ z) := (Matrix.dotProduct_mulVec (A *ᵥ w) A z).symm
      _ = (A *ᵥ z) ⬝ᵥ (A *ᵥ w) := dotProduct_comm _ _
  have hz_le : vecL2Norm z ≤ S.tε * vecL2Norm w := by
    have hd := hA.abs_dotProduct_mulVec_le_of_disjoint Finset.disjoint_sdiff hunion_card
      (u := z) (v := w) (fun j hj ↦ by dsimp [z]; exact ite_eq_right hj)
      hw_supp
    have hineq : vecL2Norm z ^ 2 ≤ (S.tε * vecL2Norm w) * vecL2Norm z := by
      rw [sq_vecL2Norm, hz_sq]; exact (le_abs_self _).trans (hd.trans_eq (by ring))
    rcases eq_or_lt_of_le (vecL2Norm_nonneg z) with hz0 | _
    · rw [← hz0]; exact mul_nonneg S.tε_nonneg (vecL2Norm_nonneg w)
    · nlinarith
  have hgram := hA.vecL2Norm_vecRestrict_gram_sub_le hJk_card he_supp
  have htri : vecL2Norm e - vecL2Norm z ≤ vecL2Norm (z - e) := by
    have he_eq : e = -(z - e) + z := by ext i; simp
    have h2 : vecL2Norm e ≤ vecL2Norm (z - e) + vecL2Norm z := by
      calc vecL2Norm e = vecL2Norm (-(z - e) + z) := by conv_lhs => rw [he_eq]
        _ ≤ vecL2Norm (-(z - e)) + vecL2Norm z := vecL2Norm_add_le _ _
        _ = vecL2Norm (z - e) + vecL2Norm z := by rw [vecL2Norm_neg]
    linarith
  have h1t : 0 < 1 - S.tε := by linarith [S.tε_lt_half]
  have he_le : vecL2Norm e ≤ (S.tε / (1 - S.tε)) * vecL2Norm w := by
    rw [div_mul_eq_mul_div, le_div_iff₀ h1t]
    change vecL2Norm (vecRestrict Jk (Aᵀ *ᵥ (A *ᵥ e)) - e) ≤ S.tε * vecL2Norm e at hgram
    linarith
  simpa only [vecL2Norm_ofLp_eq, e, w] using he_le

private lemma norm_sub_prefixVec_le (k : ℕ) {d : ℕ} (β : EuclideanSpace ℝ (Fin d)) :
    ‖β - prefixVec k β‖ ≤ ‖β‖ := by
  rw [← vecL2Norm_ofLp_eq, ← vecL2Norm_ofLp_eq]
  have hcompl : WithLp.ofLp (β - prefixVec k β) =
      vecRestrict (prefixSet d k)ᶜ (WithLp.ofLp β) := by
    ext j; by_cases hj : (j : ℕ) < k <;> simp [hj]
  rw [hcompl]
  exact vecL2Norm_vecRestrict_le _ _

/-- Simplified subspace solution error bound `‖β - prefixVec k β⋆‖ ≤ 2 * S.tε * ‖β⋆‖`. -/
theorem rip_subspace_sol_norm_le_two (S : RIPSetting) {k : ℕ} (hk : k ≤ S.r)
    {β : EuclideanSpace ℝ (Fin S.d)} (hsupp : ∀ j ∉ prefixSet S.d k, β j = 0)
    (hgrad : ∀ j ∈ prefixSet S.d k, quadGrad S.X S.y β j = 0) :
    ‖β - prefixVec k S.βstar‖ ≤ 2 * S.tε * ‖S.βstar‖ := by
  have h1t : 1 / 2 < 1 - S.tε := by linarith [S.tε_lt_half]
  have hfrac : S.tε / (1 - S.tε) ≤ 2 * S.tε := by
    rw [div_le_iff₀ (by linarith)]; nlinarith [S.tε_nonneg]
  have htε_nn : 0 ≤ S.tε := S.tε_nonneg
  calc ‖β - prefixVec k S.βstar‖
      ≤ (S.tε / (1 - S.tε)) * ‖S.βstar - prefixVec k S.βstar‖ :=
        rip_subspace_sol_norm_le S hk hsupp hgrad
    _ ≤ (2 * S.tε) * ‖S.βstar‖ :=
        mul_le_mul hfrac (norm_sub_prefixVec_le k S.βstar) (norm_nonneg _) (by positivity)
    _ = 2 * S.tε * ‖S.βstar‖ := by ring

/-- Off-support gradient approximation `|-∇L(β)_j - β⋆_j| ≤ 2 * S.tε * ‖β⋆‖` for `k ≤ j`. -/
theorem rip_grad_coord_sub_le (S : RIPSetting) {k : ℕ} (hk : k < S.r)
    {β : EuclideanSpace ℝ (Fin S.d)} (hsupp : ∀ j ∉ prefixSet S.d k, β j = 0)
    (hbound : ‖β - prefixVec k S.βstar‖ ≤ 2 * S.tε * ‖S.βstar‖)
    {j : Fin S.d} (hj : k ≤ (j : ℕ)) :
    |-quadGrad S.X S.y β j - S.βstar j| ≤ 2 * S.tε * ‖S.βstar‖ := by
  classical
  let A : Matrix (Fin S.n) (Fin S.d) ℝ := (Real.sqrt (S.n : ℝ))⁻¹ • S.X
  have hA : A.IsRestrictedIsometry (2 * S.r) S.tε := S.hrip.isRestrictedIsometry_inv_sqrt
  let T : Finset (Fin S.d) := insert j (prefixSet S.d S.r)
  have hT_card : T.card ≤ 2 * S.r := by
    have hr_pos : 0 < S.r := S.r_pos
    calc T.card ≤ (prefixSet S.d S.r).card + 1 := Finset.card_insert_le _ _
      _ = S.r + 1 := by rw [card_prefixSet_of_le S.hrd]
      _ ≤ 2 * S.r := by omega
  let δv : Fin S.d → ℝ := WithLp.ofLp (S.βstar - β)
  have hδ_supp : ∀ i ∉ T, δv i = 0 := fun i hi ↦ by
    have hi_r : S.r ≤ (i : ℕ) := by
      by_contra hlt; push Not at hlt
      exact hi (Finset.mem_insert_of_mem (by simp [hlt]))
    have hi_k : i ∉ prefixSet S.d k := fun h ↦ by rw [mem_prefixSet_iff] at h; omega
    change S.βstar i - β i = 0
    rw [(S.hsupp i).1 hi_r, hsupp i hi_k, sub_self]
  have hgram := hA.vecL2Norm_vecRestrict_gram_sub_le hT_card hδ_supp
  have hcoord : |-quadGrad S.X S.y β j - S.βstar j| ≤
      vecL2Norm (vecRestrict T (Aᵀ *ᵥ (A *ᵥ δv)) - δv) := by
    have hdiff_j : (vecRestrict T (Aᵀ *ᵥ (A *ᵥ δv)) - δv) j =
        -quadGrad S.X S.y β j - S.βstar j := by
      rw [Pi.sub_apply, vecRestrict_apply, ite_eq_left (Finset.mem_insert_self j _),
        neg_quadGrad_eq_scaled_gram S.hn S.hy β j]
      change (Aᵀ *ᵥ (A *ᵥ δv)) j - (S.βstar j - β j) = _
      rw [hsupp j (by simp [hj]), sub_zero]
    rw [← hdiff_j, vecL2Norm_eq_norm_toLp]
    exact abs_apply_le_norm (WithLp.toLp 2 (vecRestrict T (Aᵀ *ᵥ (A *ᵥ δv)) - δv)) j
  have hδ_norm : vecL2Norm δv ≤ 2 * ‖S.βstar‖ := by
    rw [show vecL2Norm δv = ‖S.βstar - β‖ from vecL2Norm_ofLp_eq _]
    have htri : ‖S.βstar - β‖ ≤ ‖S.βstar - prefixVec k S.βstar‖ + ‖β - prefixVec k S.βstar‖ := by
      rw [show S.βstar - β = (S.βstar - prefixVec k S.βstar) - (β - prefixVec k S.βstar) by abel]
      exact norm_sub_le _ _
    have h2t : 2 * S.tε ≤ 1 := by linarith [S.tε_lt_half]
    calc ‖S.βstar - β‖ ≤ ‖S.βstar‖ + 2 * S.tε * ‖S.βstar‖ :=
          htri.trans (add_le_add (norm_sub_prefixVec_le k S.βstar) hbound)
      _ ≤ ‖S.βstar‖ + 1 * ‖S.βstar‖ := by gcongr
      _ = 2 * ‖S.βstar‖ := by ring
  calc |-quadGrad S.X S.y β j - S.βstar j|
      ≤ vecL2Norm (vecRestrict T (Aᵀ *ᵥ (A *ᵥ δv)) - δv) := hcoord
    _ ≤ S.tε * vecL2Norm δv := hgram
    _ ≤ S.tε * (2 * ‖S.βstar‖) := mul_le_mul_of_nonneg_left hδ_norm S.tε_nonneg
    _ = 2 * S.tε * ‖S.βstar‖ := by ring

end Papers.arxiv_2304_00488
