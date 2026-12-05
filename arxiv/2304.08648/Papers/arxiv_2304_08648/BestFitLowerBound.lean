module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aniket Murhekar, David Arbour, Tung Mai,
   Anup Rao, "Dynamic Vector Bin Packing for Online Resource Allocation in the Cloud",
   arXiv:2304.08648, https://arxiv.org/abs/2304.08648. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_08648.AnyFitLowerBound

import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Unbounded Competitive Ratio of Best Fit for Dynamic Vector Bin Packing

This module formalizes the Best Fit lower bound recorded in Section 6 (`LiTangCai2016`, Theorem at
`main.tex:537-538`) of Murhekar, Arbour, Mai, and Rao, *"Dynamic Vector Bin Packing for Online
Resource Allocation in the Cloud"* (`arXiv:2304.08648`), together with joint-hypothesis
non-vacuity witnesses for the normalized problem instances.

## Main definitions

- `bfLBInstance`: normalized adversarial item sequence family forcing Best Fit to keep `m` bins
  open over `m^2 + 1` rounds (`cost ≥ m * (m^2 + 1)`) while `OPT ≤ m^2 + m + 2 + μ`.

## Main results

- `thm_lb_bestfit_unbounded_normalized`, `thm_lb_bestfit_unbounded`: for every dimension `d ≥ 1`,
  duration bound `μ ≥ 1`, load function `w` strictly monotone on uniform nonnegative vectors, and
  Best Fit algorithm `A` (`IsBestFit w A`, under any tie-breaking rule), the competitive ratio of
  `A` is unbounded.
- `thm_lb_bestfit_maxLoad_unbounded`, `thm_lb_bestfit_sumLoad_unbounded`,
  `thm_lb_bestfit_lpLoad_unbounded`: concrete corollaries for the three load functions of
  Section 2.2 (`maxLoad`, `sumLoad`, and `lpLoad p` for `p > 0`).
- `nonvacuity_normalized_instance`: concrete non-degenerate witness (`d = 2`, `μ = 3`).
-/

public section

namespace Papers.arxiv_2304_08648

open MeasureTheory Set
open scoped BigOperators

/-! ### Construction Parameters and Arithmetic Lemmas -/

/-- Total number of small items `N = (m^2 + 1) * m` in the Best Fit lower-bound instance. -/
private def bfN (m : ℕ) : ℕ := (m * m + 1) * m

/-- Uniform coordinate size `a_s = (N - s) / (4 * N^2)` of small item `s < bfN m`. -/
private noncomputable def bfSmallSize (m s : ℕ) : ℝ :=
  (((bfN m - s : ℕ) : ℝ)) / (4 * ((bfN m : ℝ)) ^ 2)

/-- Small timing drift `δ = 1 / (4 * N)` ensuring consecutive rounds overlap in each bin. -/
private def bfDelta (m : ℕ) : ℚ := 1 / (4 * (bfN m : ℚ))

/-- Arrival time `τ_s = (s / m) + (s % m + 1) / (2 * m) - (s / m) * δ` of small item `s`. -/
private def bfSmallArr (m s : ℕ) : ℚ :=
  ((s / m : ℕ) : ℚ) + (((s % m : ℕ) : ℚ) + 1) / (2 * (m : ℚ)) - ((s / m : ℕ) : ℚ) * bfDelta m

private theorem bfN_pos {m : ℕ} (hm : 2 ≤ m) : 0 < bfN m := by
  unfold bfN
  nlinarith

private theorem bfSmallSize_pos {m s : ℕ} (hm : 2 ≤ m) (hs : s < bfN m) :
    0 < bfSmallSize m s := by
  unfold bfSmallSize
  have hN : 0 < (bfN m : ℝ) := by exact_mod_cast bfN_pos hm
  have hnum : (0 : ℝ) < ((bfN m - s : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < bfN m - s)
  positivity

private theorem bfSmallSize_le_inv {m s : ℕ} (hm : 2 ≤ m) :
    bfSmallSize m s ≤ 1 / (4 * (bfN m : ℝ)) := by
  unfold bfSmallSize
  have hN : 0 < (bfN m : ℝ) := by exact_mod_cast bfN_pos hm
  have hle : ((bfN m - s : ℕ) : ℝ) ≤ (bfN m : ℝ) := by exact_mod_cast (Nat.sub_le (bfN m) s)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

private theorem bfSmallSize_lt_quarter {m s : ℕ} (hm : 2 ≤ m) :
    bfSmallSize m s < 1 / 4 := by
  have hle := bfSmallSize_le_inv (s := s) hm
  have hN : (2 : ℝ) ≤ (bfN m : ℝ) := by
    have : 2 ≤ bfN m := by unfold bfN; nlinarith
    exact_mod_cast this
  have hlt : 1 / (4 * (bfN m : ℝ)) < 1 / 4 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith
  exact lt_of_le_of_lt hle hlt

private theorem bfSmallSize_strictAnti {m s₁ s₂ : ℕ} (hm : 2 ≤ m)
    (h12 : s₁ < s₂) (h2 : s₂ < bfN m) :
    bfSmallSize m s₂ < bfSmallSize m s₁ := by
  unfold bfSmallSize
  have hN : 0 < (bfN m : ℝ) := by exact_mod_cast bfN_pos hm
  apply div_lt_div_of_pos_right _ (by positivity)
  have hsub : bfN m - s₂ < bfN m - s₁ := by omega
  exact_mod_cast hsub

private theorem bfDelta_pos {m : ℕ} (hm : 2 ≤ m) : 0 < bfDelta m := by
  unfold bfDelta
  have hN : (0 : ℚ) < (bfN m : ℚ) := by exact_mod_cast bfN_pos hm
  positivity

private theorem bfSmallArr_bounds {m s : ℕ} (hm : 2 ≤ m) (hs : s < bfN m) :
    ((s / m : ℕ) : ℚ) + 1 / (4 * (m : ℚ)) < bfSmallArr m s ∧
      bfSmallArr m s ≤ ((s / m : ℕ) : ℚ) + 1 / 2 := by
  have hmQ : (2 : ℚ) ≤ (m : ℚ) := by exact_mod_cast hm
  have hN_eq : (bfN m : ℚ) = ((m : ℚ) * (m : ℚ) + 1) * (m : ℚ) := by unfold bfN; push_cast; ring
  have hdiv_le : s / m ≤ m * m := by
    have : s < (m * m + 1) * m := hs
    have hlt := (Nat.div_lt_iff_lt_mul (by omega : 0 < m)).mpr this
    omega
  have hdiv_lt : ((s / m : ℕ) : ℚ) < (m : ℚ) * (m : ℚ) + 1 := by
    have hleQ : ((s / m : ℕ) : ℚ) ≤ ((m * m : ℕ) : ℚ) := by exact_mod_cast hdiv_le
    push_cast at hleQ
    linarith
  have hdrift_lt : ((s / m : ℕ) : ℚ) * bfDelta m < 1 / (4 * (m : ℚ)) := by
    unfold bfDelta
    rw [hN_eq, mul_one_div, div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hdrift_nn : 0 ≤ ((s / m : ℕ) : ℚ) * bfDelta m :=
    mul_nonneg (Nat.cast_nonneg _) (le_of_lt (bfDelta_pos hm))
  have hmod_ge : 1 / (2 * (m : ℚ)) ≤ (((s % m : ℕ) : ℚ) + 1) / (2 * (m : ℚ)) := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    linarith [Nat.cast_nonneg (α := ℚ) (s % m)]
  have hmod_le : (((s % m : ℕ) : ℚ) + 1) / (2 * (m : ℚ)) ≤ 1 / 2 := by
    have hmlt : s % m + 1 ≤ m := Nat.mod_lt s (by omega)
    have hmltQ : ((s % m : ℕ) : ℚ) + 1 ≤ (m : ℚ) := by exact_mod_cast hmlt
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hhalf : 1 / (4 * (m : ℚ)) + 1 / (4 * (m : ℚ)) = 1 / (2 * (m : ℚ)) := by
    have hm0 : (m : ℚ) ≠ 0 := by linarith
    field_simp
    ring
  unfold bfSmallArr
  constructor <;> linarith

private theorem bfSmallArr_pos {m s : ℕ} (hm : 2 ≤ m) (hs : s < bfN m) :
    0 < bfSmallArr m s := by
  have h := (bfSmallArr_bounds hm hs).1
  have hmQ : (0 : ℚ) < (m : ℚ) := by exact_mod_cast (by omega : 0 < m)
  have h1 : (0 : ℚ) < 1 / (4 * (m : ℚ)) := by positivity
  have h2 : (0 : ℚ) ≤ ((s / m : ℕ) : ℚ) := Nat.cast_nonneg _
  linarith

private theorem bfSmallArr_strictMono {m s₁ s₂ : ℕ} (hm : 2 ≤ m)
    (h12 : s₁ < s₂) (h2 : s₂ < bfN m) :
    bfSmallArr m s₁ < bfSmallArr m s₂ := by
  have hdiv_le : s₁ / m ≤ s₂ / m := Nat.div_le_div_right (le_of_lt h12)
  rcases eq_or_lt_of_le hdiv_le with hdeq | hdlt
  · have hmod_lt : s₁ % m < s₂ % m := by
      have h1 := Nat.div_add_mod s₁ m
      have h2 := Nat.div_add_mod s₂ m
      rw [hdeq] at h1
      omega
    unfold bfSmallArr
    rw [hdeq]
    have hmQ : (0 : ℚ) < (m : ℚ) := by exact_mod_cast (by omega : 0 < m)
    have hltQ : (((s₁ % m : ℕ) : ℚ) + 1) / (2 * (m : ℚ)) <
        (((s₂ % m : ℕ) : ℚ) + 1) / (2 * (m : ℚ)) := by
      apply div_lt_div_of_pos_right _ (by positivity)
      have : ((s₁ % m : ℕ) : ℚ) < ((s₂ % m : ℕ) : ℚ) := by exact_mod_cast hmod_lt
      linarith
    linarith
  · have hb1 := (bfSmallArr_bounds hm (lt_trans h12 h2)).2
    have hb2 := (bfSmallArr_bounds hm h2).1
    have hstep : ((s₁ / m : ℕ) : ℚ) + 1 ≤ ((s₂ / m : ℕ) : ℚ) := by
      exact_mod_cast Nat.succ_le_of_lt hdlt
    have hmQ : (0 : ℚ) < (m : ℚ) := by exact_mod_cast (by omega : 0 < m)
    have hpos : (0 : ℚ) < 1 / (4 * (m : ℚ)) := by positivity
    linarith

private theorem bfSmallArr_succ_lt_add_one {m s : ℕ} (hm : 2 ≤ m) :
    bfSmallArr m (s + 1) < bfSmallArr m s + 1 := by
  have hmQ : (2 : ℚ) ≤ (m : ℚ) := by exact_mod_cast hm
  have hδ := bfDelta_pos hm
  by_cases hmod : s % m + 1 < m
  · have hdiv : (s + 1) / m = s / m := by
      have h1 : s + 1 = m * (s / m) + (s % m + 1) := by have := Nat.div_add_mod s m; omega
      rw [h1, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hmod, add_zero]
    have hmod' : (s + 1) % m = s % m + 1 := by
      have h1 : s + 1 = m * (s / m) + (s % m + 1) := by have := Nat.div_add_mod s m; omega
      rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt hmod]
    unfold bfSmallArr
    rw [hdiv, hmod']
    have hdiff : (((s % m + 1 : ℕ) : ℚ) + 1) / (2 * (m : ℚ)) -
        (((s % m : ℕ) : ℚ) + 1) / (2 * (m : ℚ)) = 1 / (2 * (m : ℚ)) := by
      push_cast; ring
    have hle : 1 / (2 * (m : ℚ)) < 1 := by
      rw [div_lt_one (by positivity)]; linarith
    linarith
  · have hmod_eq : s % m = m - 1 := by have := Nat.mod_lt s (by omega : 0 < m); omega
    have h1 : s + 1 = (s / m + 1) * m := by
      have hdm := Nat.div_add_mod s m
      have hmul : m * (s / m) = (s / m) * m := Nat.mul_comm m (s / m)
      have hadd := Nat.add_mul (s / m) 1 m
      omega
    have hdiv : (s + 1) / m = s / m + 1 := by
      rw [h1, Nat.mul_div_cancel _ (by omega)]
    have hmod' : (s + 1) % m = 0 := by
      rw [h1, Nat.mul_mod_left]
    unfold bfSmallArr
    rw [hdiv, hmod', hmod_eq]
    have hcast_m : (((m - 1 : ℕ) : ℚ) + 1) / (2 * (m : ℚ)) = 1 / 2 := by
      have hm1 : 1 ≤ m := by omega
      rw [Nat.cast_sub hm1, Nat.cast_one]
      have hm0 : (m : ℚ) ≠ 0 := by linarith
      field_simp
      ring
    rw [hcast_m]
    have h12m : (0 + 1 : ℚ) / (2 * (m : ℚ)) ≤ 1 / 4 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    push_cast
    linarith

/-- Key sliding-window characterization: for every `s' < s < bfN m`, small item `s'` is still
active at arrival time `τ_s` if and only if `s - m ≤ s'`. -/
private theorem bfSmallArr_active_iff {m s' s : ℕ} (hm : 2 ≤ m)
    (h12 : s' < s) (hs : s < bfN m) :
    bfSmallArr m s < bfSmallArr m s' + 1 ↔ s - m ≤ s' := by
  have hmQ : (2 : ℚ) ≤ (m : ℚ) := by exact_mod_cast hm
  have hδ := bfDelta_pos hm
  have hdiv_le : s' / m ≤ s / m := Nat.div_le_div_right (le_of_lt h12)
  have hdm := Nat.div_add_mod s m
  have hdm' := Nat.div_add_mod s' m
  have hmlt : s % m < m := Nat.mod_lt s (by omega)
  have hmlt' : s' % m < m := Nat.mod_lt s' (by omega)
  -- Compare `s' / m` and `s / m`.
  rcases eq_or_lt_of_le hdiv_le with hdeq | hdlt
  · -- Same round: `s - m ≤ s'` and `bfSmallArr m s < bfSmallArr m s' + 1` both hold.
    have hge : s - m ≤ s' := by rw [hdeq] at hdm'; omega
    have hlt : bfSmallArr m s < bfSmallArr m s' + 1 := by
      have hb1 := (bfSmallArr_bounds hm hs).2
      have hb2 := (bfSmallArr_bounds hm (lt_trans h12 hs)).1
      rw [hdeq] at hb2
      have hpos : (0 : ℚ) < 1 / (4 * (m : ℚ)) := by positivity
      linarith
    exact iff_of_true hlt hge
  · by_cases hstep : s' / m + 1 = s / m
    · -- Adjacent rounds (`r' = r - 1`): depends on `s % m ≤ s' % m` vs `s' % m < s % m`.
      have hdiff_eq : bfSmallArr m s - (bfSmallArr m s' + 1) =
          (((s % m : ℕ) : ℚ) - ((s' % m : ℕ) : ℚ)) / (2 * (m : ℚ)) - bfDelta m := by
        unfold bfSmallArr
        rw [← hstep]
        push_cast
        ring
      by_cases hmod : s % m ≤ s' % m
      · have hge : s - m ≤ s' := by
          rw [← hstep] at hdm
          have := Nat.mul_add m (s' / m) 1
          omega
        have hlt : bfSmallArr m s < bfSmallArr m s' + 1 := by
          have hnonpos : (((s % m : ℕ) : ℚ) - ((s' % m : ℕ) : ℚ)) / (2 * (m : ℚ)) ≤ 0 := by
            apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
            have : ((s % m : ℕ) : ℚ) ≤ ((s' % m : ℕ) : ℚ) := by exact_mod_cast hmod
            linarith
          linarith
        exact iff_of_true hlt hge
      · have hnotge : ¬ s - m ≤ s' := by
          rw [← hstep] at hdm
          have := Nat.mul_add m (s' / m) 1
          omega
        have hnotlt : ¬ bfSmallArr m s < bfSmallArr m s' + 1 := by
          have h1 : (1 : ℚ) ≤ ((s % m : ℕ) : ℚ) - ((s' % m : ℕ) : ℚ) := by
            have : s' % m + 1 ≤ s % m := by omega
            have hQ : ((s' % m : ℕ) : ℚ) + 1 ≤ ((s % m : ℕ) : ℚ) := by exact_mod_cast this
            linarith
          have hdiv_ge : 1 / (2 * (m : ℚ)) ≤
              (((s % m : ℕ) : ℚ) - ((s' % m : ℕ) : ℚ)) / (2 * (m : ℚ)) :=
            div_le_div_of_nonneg_right h1 (by positivity)
          have hδ_lt : bfDelta m < 1 / (2 * (m : ℚ)) := by
            unfold bfDelta bfN
            rw [div_lt_div_iff₀ (by positivity) (by positivity)]
            push_cast
            nlinarith
          linarith
        exact iff_of_false hnotlt hnotge
    · -- At least 2 rounds apart (`r' + 2 ≤ r`): neither holds.
      have hr2 : s' / m + 2 ≤ s / m := by omega
      have hnotge : ¬ s - m ≤ s' := by
        have hmul : m * (s' / m + 2) ≤ m * (s / m) := Nat.mul_le_mul_left m hr2
        have := Nat.mul_add m (s' / m) 2
        omega
      have hnotlt : ¬ bfSmallArr m s < bfSmallArr m s' + 1 := by
        have hb1 := (bfSmallArr_bounds hm hs).1
        have hb2 := (bfSmallArr_bounds hm (lt_trans h12 hs)).2
        have hr2Q : ((s' / m : ℕ) : ℚ) + 2 ≤ ((s / m : ℕ) : ℚ) := by exact_mod_cast hr2
        have hpos : (0 : ℚ) < 1 / (4 * (m : ℚ)) := by positivity
        linarith
      exact iff_of_false hnotlt hnotge

/-- Consecutive items in the same bin overlap: `τ_{s + m} = τ_s + 1 - δ`. -/
private theorem bfSmallArr_add_m {m s : ℕ} (hm : 2 ≤ m) :
    bfSmallArr m (s + m) = bfSmallArr m s + 1 - bfDelta m := by
  have hm0 : 0 < m := by omega
  have hdiv : (s + m) / m = s / m + 1 := Nat.add_div_right s hm0
  have hmod : (s + m) % m = s % m := Nat.add_mod_right s m
  unfold bfSmallArr
  rw [hdiv, hmod]
  push_cast
  ring

/-! ### Adversarial Normalized Instance for Best Fit -/

/-- Adversarial normalized item sequence of length `m + bfN m + 1` for Best Fit unboundedness:
- indices `0 .. m - 1`: big items `A_j` on `[0, 1)` with uniform size `1 - a_j`,
- indices `m .. m + bfN m - 1`: small items `y_s` on `[τ_s, τ_s + 1)` with uniform size `a_s`,
- index `m + bfN m`: tail item on `[τ_{N-1} + 1, τ_{N-1} + 1 + μ)` with uniform size `1`. -/
public noncomputable def bfLBInstance (d : ℕ) (μ : ℚ) (hμ : 1 ≤ μ)
    (m : ℕ) (hm : 2 ≤ m) : List (Item d) :=
  let N := bfN m
  have hNpos : 0 < N := bfN_pos hm
  have hm_lt_N : m < N := by unfold N bfN; nlinarith
  let tEnd : ℚ := bfSmallArr m (N - 1) + 1
  have htEnd0 : 0 ≤ tEnd := by
    have := bfSmallArr_pos hm (Nat.sub_lt hNpos zero_lt_one)
    linarith
  List.ofFn fun idx : Fin (m + N + 1) ↦
    if h1 : idx.1 < m then
      have hltN : idx.1 < N := lt_trans h1 hm_lt_N
      { arrival := 0
        departure := 1
        size := fun _ ↦ 1 - bfSmallSize m idx.1
        arrival_nonneg := le_rfl
        arrival_lt_departure := by norm_num
        size_nonneg := fun _ ↦ by linarith [bfSmallSize_lt_quarter (s := idx.1) hm]
        size_le_one := fun _ ↦ by linarith [bfSmallSize_pos hm hltN] }
    else if h2 : idx.1 < m + N then
      let s := idx.1 - m
      have hs : s < N := by omega
      { arrival := bfSmallArr m s
        departure := bfSmallArr m s + 1
        size := fun _ ↦ bfSmallSize m s
        arrival_nonneg := le_of_lt (bfSmallArr_pos hm hs)
        arrival_lt_departure := by linarith
        size_nonneg := fun _ ↦ le_of_lt (bfSmallSize_pos hm hs)
        size_le_one := fun _ ↦ by linarith [bfSmallSize_lt_quarter (s := s) hm] }
    else
      { arrival := tEnd
        departure := tEnd + μ
        size := fun _ ↦ 1
        arrival_nonneg := htEnd0
        arrival_lt_departure := by linarith
        size_nonneg := fun _ ↦ zero_le_one
        size_le_one := fun _ ↦ le_rfl }

private theorem bfLBInstance_length (d : ℕ) (μ : ℚ) (hμ : 1 ≤ μ)
    (m : ℕ) (hm : 2 ≤ m) :
    (bfLBInstance d μ hμ m hm).length = m + bfN m + 1 := by
  simp [bfLBInstance]

private theorem bf_get_arr {d : ℕ} {μ : ℚ} (hμ : 1 ≤ μ)
    {m : ℕ} (hm : 2 ≤ m) (i : ℕ) (hi : i < (bfLBInstance d μ hμ m hm).length) :
    (bfLBInstance d μ hμ m hm)[i].arrival =
      if i < m then 0
      else if i < m + bfN m then bfSmallArr m (i - m)
      else bfSmallArr m (bfN m - 1) + 1 := by
  simp only [bfLBInstance, List.getElem_ofFn]
  split_ifs <;> rfl

private theorem bf_get_dep {d : ℕ} {μ : ℚ} (hμ : 1 ≤ μ)
    {m : ℕ} (hm : 2 ≤ m) (i : ℕ) (hi : i < (bfLBInstance d μ hμ m hm).length) :
    (bfLBInstance d μ hμ m hm)[i].departure =
      if i < m then 1
      else if i < m + bfN m then bfSmallArr m (i - m) + 1
      else bfSmallArr m (bfN m - 1) + 1 + μ := by
  simp only [bfLBInstance, List.getElem_ofFn]
  split_ifs <;> rfl

private theorem bf_get_size {d : ℕ} {μ : ℚ} (hμ : 1 ≤ μ)
    {m : ℕ} (hm : 2 ≤ m) (i : ℕ) (hi : i < (bfLBInstance d μ hμ m hm).length) (c : Fin d) :
    (bfLBInstance d μ hμ m hm)[i].size c =
      if i < m then 1 - bfSmallSize m i
      else if i < m + bfN m then bfSmallSize m (i - m)
      else 1 := by
  simp only [bfLBInstance, List.getElem_ofFn]
  split_ifs <;> rfl

private theorem bfLBInstance_normalized (d : ℕ) (μ : ℚ) (hμ : 1 ≤ μ)
    (m : ℕ) (hm : 2 ≤ m) :
    IsNormalizedInstance d μ (bfLBInstance d μ hμ m hm) := by
  set R := bfLBInstance d μ hμ m hm
  let N := bfN m
  have hNpos : 0 < N := bfN_pos hm
  have hlen : R.length = m + N + 1 := bfLBInstance_length d μ hμ m hm
  have hlen' : (bfLBInstance d μ hμ m hm).length = m + N + 1 := hlen
  let tEnd : ℚ := bfSmallArr m (N - 1) + 1
  have harr : ∀ (i : ℕ) (hi : i < R.length),
      R[i].arrival = if i < m then 0 else if i < m + N then bfSmallArr m (i - m) else tEnd :=
    fun i hi ↦ bf_get_arr hμ hm i hi
  have hdep : ∀ (i : ℕ) (hi : i < R.length),
      R[i].departure = if i < m then 1
        else if i < m + N then bfSmallArr m (i - m) + 1 else tEnd + μ :=
    fun i hi ↦ bf_get_dep hμ hm i hi
  have hsort : R.Pairwise (fun r₁ r₂ ↦ r₁.arrival ≤ r₂.arrival) := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    rw [harr i hi, harr j hj]
    split_ifs with h1 h2 h3 h4 h5
    · exact le_rfl
    · exact le_of_lt (bfSmallArr_pos hm (by omega))
    · have := bfSmallArr_pos hm (Nat.sub_lt hNpos zero_lt_one); linarith
    · omega
    · exact le_of_lt (bfSmallArr_strictMono hm (by omega) (by omega))
    · have hle : bfSmallArr m (i - m) ≤ bfSmallArr m (N - 1) := by
        rcases eq_or_lt_of_le (by omega : i - m ≤ N - 1) with heq | hlt
        · rw [heq]
        · exact le_of_lt (bfSmallArr_strictMono hm hlt (by omega))
      linarith
    · omega
    · omega
    · exact le_rfl
  have hdur : ∀ r ∈ R, 1 ≤ r.duration ∧ r.duration ≤ μ := by
    intro r hr
    rcases List.getElem_of_mem hr with ⟨i, hi, rfl⟩
    rw [Item.duration_eq_sub, harr i hi, hdep i hi]
    split_ifs <;> exact ⟨by linarith, by linarith⟩
  -- Connected span: `activeUnion R = [0, tEnd + μ)`.
  have hact : activeUnion R = Set.Ico (0 : ℝ) ((tEnd + μ : ℚ) : ℝ) := by
    ext t
    simp only [mem_activeUnion_iff_exists, Item.mem_activeInterval_iff, Set.mem_Ico]
    constructor
    · rintro ⟨i, hlo, hhi⟩
      have h1 : (0 : ℝ) ≤ (R[i].arrival : ℝ) := by exact_mod_cast R[i].arrival_nonneg
      have h2 : (R[i].departure : ℝ) ≤ ((tEnd + μ : ℚ) : ℝ) := by
        change ((R[i.1]'i.2).departure : ℝ) ≤ _
        rw [hdep i.1 i.2]
        split_ifs with ha hb
        · have : (1 : ℚ) ≤ tEnd + μ := by
            have := bfSmallArr_pos hm (Nat.sub_lt hNpos zero_lt_one); linarith
          exact_mod_cast this
        · have hle : bfSmallArr m (i.1 - m) ≤ bfSmallArr m (N - 1) := by
            rcases eq_or_lt_of_le (by omega : i.1 - m ≤ N - 1) with heq | hlt
            · rw [heq]
            · exact le_of_lt (bfSmallArr_strictMono hm hlt (by omega))
          have : bfSmallArr m (i.1 - m) + 1 ≤ tEnd + μ := by linarith
          exact_mod_cast this
        · exact le_rfl
      exact ⟨le_trans h1 hlo, lt_of_lt_of_le hhi h2⟩
    · rintro ⟨hlo, hhi⟩
      by_cases ht1 : t < 1
      · refine ⟨⟨0, by omega⟩, ?_, ?_⟩
        · change ((R[0]'(by omega)).arrival : ℝ) ≤ t
          rw [harr 0 (by omega)]; simp [show 0 < m by omega, hlo]
        · change t < ((R[0]'(by omega)).departure : ℝ)
          rw [hdep 0 (by omega)]; simp [show 0 < m by omega, ht1]
      · by_cases ht2 : t < (tEnd : ℝ)
        · -- Pick largest `s < N` with `bfSmallArr m s ≤ t`.
          let S := (Finset.univ : Finset (Fin N)).filter (fun s ↦ (bfSmallArr m s.1 : ℝ) ≤ t)
          have h0_mem : (⟨0, hNpos⟩ : Fin N) ∈ S := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            have hle : bfSmallArr m 0 ≤ 1 / 2 := by
              simpa using (bfSmallArr_bounds hm hNpos).2
            have hleR : (bfSmallArr m 0 : ℝ) ≤ ((1 / 2 : ℚ) : ℝ) := by exact_mod_cast hle
            norm_num at hleR
            linarith
          let sMax := S.max' ⟨⟨0, hNpos⟩, h0_mem⟩
          have hsMax_le : (bfSmallArr m sMax.1 : ℝ) ≤ t :=
            (Finset.mem_filter.mp (Finset.max'_mem S _)).2
          have hsMax_lt : t < ((bfSmallArr m sMax.1 + 1 : ℚ) : ℝ) := by
            by_cases hlast : sMax.1 + 1 < N
            · have hnot : (⟨sMax.1 + 1, hlast⟩ : Fin N) ∉ S := by
                intro hmem
                have hle := Finset.le_max' S ⟨sMax.1 + 1, hlast⟩ hmem
                have : sMax.1 + 1 ≤ sMax.1 := hle
                omega
              have hgt : t < (bfSmallArr m (sMax.1 + 1) : ℝ) := by
                by_contra hle
                exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_lt.mp hle⟩)
              have hstep : (bfSmallArr m (sMax.1 + 1) : ℝ) <
                  ((bfSmallArr m sMax.1 + 1 : ℚ) : ℝ) := by
                exact_mod_cast bfSmallArr_succ_lt_add_one (s := sMax.1) hm
              exact lt_trans hgt hstep
            · have heq : sMax.1 = N - 1 := by omega
              rw [heq]
              exact ht2
          refine ⟨⟨m + sMax.1, by omega⟩, ?_, ?_⟩
          · change ((R[m + sMax.1]'(by omega)).arrival : ℝ) ≤ t
            rw [harr (m + sMax.1) (by omega)]
            simp [show ¬ m + sMax.1 < m by omega, show m + sMax.1 < m + N by omega, hsMax_le]
          · change t < ((R[m + sMax.1]'(by omega)).departure : ℝ)
            rw [hdep (m + sMax.1) (by omega)]
            simp only [show ¬ m + sMax.1 < m by omega, ite_false,
              show m + sMax.1 < m + N by omega, ite_true, Nat.add_sub_cancel_left]
            exact hsMax_lt
        · refine ⟨⟨m + N, by omega⟩, ?_, ?_⟩
          · change ((R[m + N]'(by omega)).arrival : ℝ) ≤ t
            rw [harr (m + N) (by omega)]
            simp [show ¬ m + N < m by omega, not_lt.mp ht2]
          · change t < ((R[m + N]'(by omega)).departure : ℝ)
            rw [hdep (m + N) (by omega)]
            simp only [show ¬ m + N < m by omega, ite_false, lt_irrefl]
            exact hhi
  have hspan : span R = ((tEnd + μ : ℚ) : ℝ) := by
    rw [span_eq_volume_real, hact, Real.volume_real_Ico, sub_zero, max_eq_left]
    have := bfSmallArr_pos hm (Nat.sub_lt hNpos zero_lt_one)
    exact_mod_cast (by linarith : (0 : ℚ) ≤ tEnd + μ)
  refine ⟨⟨hsort, hdur⟩, List.ne_nil_of_length_pos (by omega), ?_, ?_, ?_⟩
  · refine ⟨R[0]'(by omega), List.getElem_mem _, ?_⟩
    rw [Item.duration_eq_sub, harr 0 (by omega), hdep 0 (by omega)]; simp [show 0 < m by omega]
  · refine ⟨R[m + N]'(by omega), List.getElem_mem _, ?_⟩
    rw [Item.duration_eq_sub, harr (m + N) (by omega), hdep (m + N) (by omega)]
    simp [show ¬ m + N < m by omega]
  · rw [hact, hspan]

private theorem bfLBInstance_opt_le (d : ℕ) (μ : ℚ) (hμ : 1 ≤ μ)
    (m : ℕ) (hm : 2 ≤ m) :
    opt (bfLBInstance d μ hμ m hm) ≤ ((m * m + m + 2 : ℕ) : ℝ) + (μ : ℝ) := by
  set R := bfLBInstance d μ hμ m hm
  let N := bfN m
  have hNpos : 0 < N := bfN_pos hm
  have hlen : R.length = m + N + 1 := bfLBInstance_length d μ hμ m hm
  have hlen' : (bfLBInstance d μ hμ m hm).length = m + N + 1 := hlen
  -- Explicit `(m + 2)`-bin packing:
  -- bins `0 .. m-1` hold big item `idx`; bin `m` holds all `N` small items; bin `m + 1` tail.
  let assign : Fin R.length → Fin (m + 2) := fun idx ↦
    if h1 : idx.1 < m then ⟨idx.1, by omega⟩
    else if idx.1 < m + N then ⟨m, by omega⟩
    else ⟨m + 1, by omega⟩
  have hfeas : ∀ (b : Fin (m + 2)) (t : ℝ) (c : Fin d),
      ∑ idx ∈ (activeIndices R t).filter (fun idx ↦ assign idx = b), R[idx].size c ≤ 1 := by
    intro b t c
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.filter_subset_filter _ (Finset.subset_univ _)) fun idx _ _ ↦ R[idx].size_nonneg c) ?_
    let S := (Finset.univ : Finset (Fin R.length)).filter (fun idx ↦ assign idx = b)
    by_cases hbm : b.1 < m
    · have hsub : S ⊆ {⟨b.1, by omega⟩} := by
        intro idx hidx
        have has := (Finset.mem_filter.mp hidx).2
        simp only [Finset.mem_singleton, Fin.ext_iff]
        by_cases h1 : idx.1 < m
        · simp only [assign, h1, dite_true] at has
          exact congrArg Fin.val has
        · simp only [assign, h1, dite_false] at has
          split_ifs at has
          · have : m = b.1 := congrArg Fin.val has; omega
          · have : m + 1 = b.1 := congrArg Fin.val has; omega
      refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub
        fun idx _ _ ↦ R[idx].size_nonneg c) ?_
      rw [Finset.sum_singleton]
      exact (R[b.1]'(by omega)).size_le_one c
    · by_cases hbeq : b.1 = m
      · -- Bin `m`: all small items, each `≤ 1 / (4 * N)`, at most `N` of them → sum `≤ 1/4 ≤ 1`.
        have hle_each : ∀ idx ∈ S, R[idx].size c ≤ 1 / (4 * (N : ℝ)) := by
          intro idx hidx
          have has := (Finset.mem_filter.mp hidx).2
          have hnot1 : ¬ idx.1 < m := by
            intro h1; simp only [assign, h1, dite_true] at has
            have : idx.1 = b.1 := congrArg Fin.val has; omega
          have h2 : idx.1 < m + N := by
            by_contra hnot2
            simp only [assign, hnot1, dite_false, hnot2, ite_false] at has
            have : m + 1 = b.1 := congrArg Fin.val has; omega
          change (R[idx.1]'idx.2).size c ≤ _
          rw [bf_get_size hμ hm idx.1 idx.2 c]
          simp only [hnot1, ite_false, show idx.1 < m + bfN m from h2, ite_true]
          exact bfSmallSize_le_inv hm
        have hcard : S.card ≤ N := by
          have hinj : S.card ≤ (Finset.range N).card := by
            refine Finset.card_le_card_of_injOn (fun idx : Fin R.length ↦ idx.1 - m) ?_ ?_
            · intro idx hidx
              dsimp only
              have has := (Finset.mem_filter.mp hidx).2
              have hnot1 : ¬ idx.1 < m := by
                intro h1; simp only [assign, h1, dite_true] at has
                have : idx.1 = b.1 := congrArg Fin.val has; omega
              have h2 : idx.1 < m + N := by
                by_contra hnot2; simp only [assign, hnot1, dite_false, hnot2, ite_false] at has
                have : m + 1 = b.1 := congrArg Fin.val has; omega
              exact Finset.mem_range.mpr (by omega)
            · intro idx₁ h₁ idx₂ h₂ heq
              dsimp only at heq
              have has1 := (Finset.mem_filter.mp h₁).2
              have has2 := (Finset.mem_filter.mp h₂).2
              have hn1 : ¬ idx₁.1 < m := by
                intro h1; simp only [assign, h1, dite_true] at has1
                have : idx₁.1 = b.1 := congrArg Fin.val has1; omega
              have hn2 : ¬ idx₂.1 < m := by
                intro h2; simp only [assign, h2, dite_true] at has2
                have : idx₂.1 = b.1 := congrArg Fin.val has2; omega
              exact Fin.ext (by omega)
          simpa using hinj
        have hNR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hNpos
        calc ∑ idx ∈ S, R[idx].size c ≤ ∑ _idx ∈ S, 1 / (4 * (N : ℝ)) :=
              Finset.sum_le_sum hle_each
          _ = (S.card : ℝ) * (1 / (4 * (N : ℝ))) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (N : ℝ) * (1 / (4 * (N : ℝ))) :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
          _ = 1 / 4 := by field_simp
          _ ≤ 1 := by norm_num
      · -- Bin `m + 1`: only the single tail item `m + N`.
        have hb1 : b.1 = m + 1 := by omega
        have hsub : S ⊆ {⟨m + N, by omega⟩} := by
          intro idx hidx
          have has := (Finset.mem_filter.mp hidx).2
          simp only [Finset.mem_singleton, Fin.ext_iff]
          have hnot1 : ¬ idx.1 < m := by
            intro h1; simp only [assign, h1, dite_true] at has
            have : idx.1 = b.1 := congrArg Fin.val has; omega
          have hnot2 : ¬ idx.1 < m + N := by
            intro h2; simp only [assign, hnot1, dite_false, h2, ite_true] at has
            have : m = b.1 := congrArg Fin.val has; omega
          have := idx.2
          omega
        refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub
          fun idx _ _ ↦ R[idx].size_nonneg c) ?_
        rw [Finset.sum_singleton]
        exact (R[m + N]'(by omega)).size_le_one c
  let P : Packing R := { numBins := m + 2, assign := assign, feasible := hfeas }
  have hcost_le : P.cost ≤ ((m * m + m + 2 : ℕ) : ℝ) + (μ : ℝ) := by
    rw [Packing.cost_eq_sum_binSpan, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    -- Bins `0 .. m-1`: each has span `≤ 1`.
    have hbig : ∑ b : Fin m, P.binSpan b.castSucc.castSucc ≤ (m : ℝ) := by
      have hle1 : ∀ b : Fin m, P.binSpan b.castSucc.castSucc ≤ 1 := by
        intro b
        have hsub : P.binActiveSet b.castSucc.castSucc ⊆ Set.Ico (0 : ℝ) 1 := by
          intro t ht
          rcases (P.mem_binActiveSet_iff _ t).mp ht with ⟨idx, hidx_bin, hidx_int⟩
          have h1 : idx.1 < m := by
            by_contra hnot1
            have hval : (assign idx).1 = b.1 := congrArg Fin.val hidx_bin
            simp only [assign, hnot1, dite_false] at hval
            split_ifs at hval
            · simp at hval; omega
            · simp at hval; omega
          have harr : (R[idx.1]'idx.2).arrival = 0 := by
            rw [bf_get_arr hμ hm idx.1 idx.2]; simp [h1]
          have hdep : (R[idx.1]'idx.2).departure = 1 := by
            rw [bf_get_dep hμ hm idx.1 idx.2]; simp [h1]
          exact ⟨by simpa [harr] using hidx_int.1, by simpa [hdep] using hidx_int.2⟩
        simpa using packing_binSpan_le_of_subset P b.castSucc.castSucc zero_le_one hsub
      calc ∑ b : Fin m, P.binSpan b.castSucc.castSucc ≤ ∑ _b : Fin m, (1 : ℝ) :=
            Finset.sum_le_sum fun b _ ↦ hle1 b
        _ = (m : ℝ) := by simp
    -- Bin `m`: small items active inside `[0, m*m + 2)`.
    have hsmall : P.binSpan (Fin.last m).castSucc ≤ ((m * m + 2 : ℕ) : ℝ) := by
      have hsub : P.binActiveSet (Fin.last m).castSucc ⊆ Set.Ico (0 : ℝ) ((m * m + 2 : ℕ) : ℝ) := by
        intro t ht
        rcases (P.mem_binActiveSet_iff _ t).mp ht with ⟨idx, hidx_bin, hidx_int⟩
        have hnot1 : ¬ idx.1 < m := by
          intro h1
          have hval : (assign idx).1 = m := congrArg Fin.val hidx_bin
          simp only [assign, h1, dite_true] at hval; omega
        have h2 : idx.1 < m + N := by
          by_contra hnot2
          have hval : (assign idx).1 = m := congrArg Fin.val hidx_bin
          simp only [assign, hnot1, dite_false, hnot2, ite_false] at hval; omega
        have h1 : (0 : ℝ) ≤ (R[idx].arrival : ℝ) := by exact_mod_cast R[idx].arrival_nonneg
        have hdep_le : ((R[idx.1]'idx.2).departure : ℝ) ≤ ((m * m + 2 : ℕ) : ℝ) := by
          have hs : idx.1 - m < N := by omega
          have hdiv_le : (idx.1 - m) / m ≤ m * m := by
            have := (Nat.div_lt_iff_lt_mul (by omega : 0 < m)).mpr hs
            omega
          have hbd := (bfSmallArr_bounds hm hs).2
          have hdep_eq : (R[idx.1]'idx.2).departure = bfSmallArr m (idx.1 - m) + 1 := by
            rw [bf_get_dep hμ hm idx.1 idx.2]
            simp [hnot1, show idx.1 < m + bfN m from h2]
          rw [hdep_eq]
          have hdivQ : (((idx.1 - m) / m : ℕ) : ℚ) ≤ ((m * m : ℕ) : ℚ) := by exact_mod_cast hdiv_le
          have hq : bfSmallArr m (idx.1 - m) + 1 ≤ ((m * m + 2 : ℕ) : ℚ) := by
            push_cast at hdivQ ⊢; linarith
          exact_mod_cast hq
        exact ⟨le_trans h1 hidx_int.1, lt_of_lt_of_le hidx_int.2 hdep_le⟩
      simpa using packing_binSpan_le_of_subset P (Fin.last m).castSucc (Nat.cast_nonneg _) hsub
    -- Bin `m + 1`: tail item active on `[tEnd, tEnd + μ)`, span `≤ μ`.
    have htail : P.binSpan (Fin.last (m + 1)) ≤ (μ : ℝ) := by
      let tEnd : ℚ := bfSmallArr m (N - 1) + 1
      have hsub : P.binActiveSet (Fin.last (m + 1)) ⊆ Set.Ico (tEnd : ℝ) ((tEnd + μ : ℚ) : ℝ) := by
        intro t ht
        rcases (P.mem_binActiveSet_iff _ t).mp ht with ⟨idx, hidx_bin, hidx_int⟩
        have hnot1 : ¬ idx.1 < m := by
          intro h1
          have hval : (assign idx).1 = m + 1 := congrArg Fin.val hidx_bin
          simp only [assign, h1, dite_true] at hval; omega
        have hnot2 : ¬ idx.1 < m + N := by
          intro h2
          have hval : (assign idx).1 = m + 1 := congrArg Fin.val hidx_bin
          simp only [assign, hnot1, dite_false, h2, ite_true] at hval; omega
        have harr : (R[idx.1]'idx.2).arrival = tEnd := by
          rw [bf_get_arr hμ hm idx.1 idx.2]
          simp [hnot1, show ¬ idx.1 < m + bfN m from hnot2, tEnd, N]
        have hdep : (R[idx.1]'idx.2).departure = tEnd + μ := by
          rw [bf_get_dep hμ hm idx.1 idx.2]
          simp [hnot1, show ¬ idx.1 < m + bfN m from hnot2, tEnd, N]
        exact ⟨by simpa [harr] using hidx_int.1, by simpa [hdep] using hidx_int.2⟩
      have hle : (tEnd : ℝ) ≤ ((tEnd + μ : ℚ) : ℝ) := by
        exact_mod_cast (by linarith : tEnd ≤ tEnd + μ)
      have hspan_le := packing_binSpan_le_of_subset P (Fin.last (m + 1)) hle hsub
      have heq : ((tEnd + μ : ℚ) : ℝ) - (tEnd : ℝ) = (μ : ℝ) := by push_cast; ring
      rwa [heq] at hspan_le
    have hcast : ((m * m + m + 2 : ℕ) : ℝ) = (m : ℝ) + ((m * m + 2 : ℕ) : ℝ) := by
      push_cast; ring
    linarith
  exact le_trans P.opt_le_cost hcost_le

private theorem bfLBInstance_cost_ge {d : ℕ} (hd : 1 ≤ d) {μ : ℚ} (hμ : 1 ≤ μ)
    {m : ℕ} (hm : 2 ≤ m) {w : (Fin d → ℝ) → ℝ}
    (hw : ∀ {a b : ℝ}, 0 ≤ a → a < b → w (fun _ ↦ a) < w (fun _ ↦ b))
    {A : AnyFitAlgorithm d} (hBF : IsBestFit w A) :
    let hsort := (bfLBInstance_normalized d μ hμ m hm).1.1
    (m : ℝ) * ((m * m + 1 : ℕ) : ℝ) ≤ (A.packing hsort).cost := by
  set R := bfLBInstance d μ hμ m hm
  let N := bfN m
  have hNpos : 0 < N := bfN_pos hm
  have hm_lt_N : m < N := by unfold N bfN; nlinarith
  have hsort := (bfLBInstance_normalized d μ hμ m hm).1.1
  have hlen : R.length = m + N + 1 := bfLBInstance_length d μ hμ m hm
  have hlen' : (bfLBInstance d μ hμ m hm).length = m + N + 1 := hlen
  let c₀ : Fin d := ⟨0, by omega⟩
  -- Phase 0 (`0 .. m - 1`): big item `k` opens bin `k` (`1 - a_j > 3/4`).
  have hphase0 : ∀ (k : ℕ) (hk : k ≤ m),
      (A.trace R k).nextBin = k ∧
      ∀ idx : ℕ, (hidx : idx < k) → A.binOf R ⟨idx, by omega⟩ = idx := by
    intro k
    induction k with
    | zero => intro _; exact ⟨by simp [A.trace_zero], fun _ h ↦ (Nat.not_lt_zero _ h).elim⟩
    | succ k ih =>
      intro hk
      obtain ⟨hnext_k, hassign_k⟩ := ih (Nat.le_of_succ_le hk)
      have hk_lt : k < R.length := by omega
      have hk_arr : R[k].arrival = 0 := by
        rw [bf_get_arr hμ hm k hk_lt]; simp [show k < m by omega]
      have hstep := anyFit_step_new_bin_of_not_fit A hsort hk_lt (fun b hopen ↦ ?_)
      · rw [hnext_k] at hstep
        refine ⟨hstep.2, fun idx hidx ↦ ?_⟩
        by_cases hlt : idx < k
        · exact hassign_k idx hlt
        · have heq : idx = k := by omega
          subst heq
          exact hstep.1
      · rw [hk_arr, isBinOpenAt_trace_iff_of_assign A (by omega : k ≤ R.length) id
          (fun i hi ↦ hassign_k i hi)] at hopen
        rcases hopen with ⟨i₀, rfl, _⟩
        refine ⟨c₀, ?_⟩
        rw [hk_arr, binLoadAt_trace_eq_of_assign A (by omega : k ≤ R.length) id
          (fun i hi ↦ hassign_k i hi)]
        simp only [id_eq]
        have hfilt : (Finset.univ : Finset (Fin k)).filter
            (fun i : Fin k ↦ i.1 = i₀.1 ∧ (0 : ℚ) < (R[i.1]'(by omega)).departure) = {i₀} := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
            Fin.ext_iff]
          have hdep : (0 : ℚ) < (R[i.1]'(by omega)).departure := by
            rw [bf_get_dep hμ hm i.1 (by omega)]; simp [show i.1 < m by omega]
          exact ⟨And.left, fun h ↦ ⟨h, hdep⟩⟩
        rw [hfilt, Finset.sum_singleton]
        have hs₀ : (R[i₀.1]'(by omega)).size c₀ = 1 - bfSmallSize m i₀.1 := by
          rw [bf_get_size hμ hm i₀.1 (by omega) c₀]; simp [show i₀.1 < m by omega]
        have hsk : R[k].size c₀ = 1 - bfSmallSize m k := by
          rw [bf_get_size hμ hm k hk_lt c₀]; simp [show k < m by omega]
        change 1 < (R[i₀.1]'(by omega)).size c₀ + R[k].size c₀
        rw [hs₀, hsk]
        have h1 := bfSmallSize_lt_quarter (s := i₀.1) hm
        have h2 := bfSmallSize_lt_quarter (s := k) hm
        linarith
  obtain ⟨hnext_p0, hassign_p0⟩ := hphase0 m le_rfl
  -- Small-item rounds (`0 .. N - 1`): item `m + s` lands in bin `s % m`, and `nextBin` stays `m`!
  let expBin : ℕ → ℕ := fun idx ↦ if idx < m then idx else (idx - m) % m
  have hsmall : ∀ (s : ℕ) (hs : s ≤ N),
      (A.trace R (m + s)).nextBin = m ∧
      ∀ idx : ℕ, (hidx : idx < m + s) → A.binOf R ⟨idx, by omega⟩ = expBin idx := by
    intro s
    induction s with
    | zero =>
      intro _
      refine ⟨hnext_p0, fun idx hidx ↦ ?_⟩
      simp only [expBin, show idx < m by omega, ite_true]
      exact hassign_p0 idx hidx
    | succ s ih =>
      intro hs
      obtain ⟨hnext_s, hassign_s⟩ := ih (Nat.le_of_succ_le hs)
      have hidx_lt : m + s < R.length := by omega
      have hs_lt : s < N := by omega
      have harr_s : R[m + s].arrival = bfSmallArr m s := by
        rw [bf_get_arr hμ hm (m + s) hidx_lt]
        simp [show ¬ m + s < m by omega, show m + s < m + bfN m by omega]
      have hsize_s : ∀ c : Fin d, R[m + s].size c = bfSmallSize m s := by
        intro c
        rw [bf_get_size hμ hm (m + s) hidx_lt c]
        simp [show ¬ m + s < m by omega, show m + s < m + bfN m by omega]
      have hstep : A.binOf R ⟨m + s, hidx_lt⟩ = s % m ∧
          (A.trace R (m + s + 1)).nextBin = m := by
        by_cases hround0 : s < m
        · -- Round 0 (`s < m`): `τ_s ≤ 1/2 < 1`, so bin `s` is the UNIQUE fitting open bin!
          have htau_lt1 : bfSmallArr m s < 1 := by
            have hbd := (bfSmallArr_bounds hm hs_lt).2
            rw [Nat.div_eq_of_lt hround0] at hbd
            push_cast at hbd
            linarith
          have hall_dep : ∀ (i : ℕ) (hi : i < m + s),
              bfSmallArr m s < (R[i]'(by omega)).departure := by
            intro i hi
            rw [bf_get_dep hμ hm i (by omega)]
            split_ifs with h1 h2
            · exact htau_lt1
            · have := bfSmallArr_pos hm (by omega : i - m < N); linarith
            · omega
          have hres := anyFit_step_unique_bin A hsort hidx_lt s ?_ ?_ ?_
          · rw [hnext_s] at hres
            rwa [Nat.mod_eq_of_lt hround0]
          · rw [harr_s, isBinOpenAt_trace_iff_of_assign A (by omega : m + s ≤ R.length) expBin
              (fun i hi ↦ hassign_s i hi)]
            exact ⟨⟨s, by omega⟩, by simp [expBin, hround0], hall_dep s (by omega)⟩
          · intro c
            rw [harr_s, hsize_s c, binLoadAt_trace_eq_of_assign A (by omega : m + s ≤ R.length)
              expBin (fun i hi ↦ hassign_s i hi)]
            have hfilt : (Finset.univ : Finset (Fin (m + s))).filter
                (fun i : Fin (m + s) ↦ expBin i.1 = s ∧
                  bfSmallArr m s < (R[i.1]'(by omega)).departure) =
                {⟨s, by omega⟩} := by
              ext i
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
                Fin.ext_iff]
              constructor
              · rintro ⟨hexp, _⟩
                by_cases h1 : i.1 < m
                · simpa [expBin, h1] using hexp
                · simp only [expBin, h1, ite_false] at hexp
                  rw [Nat.mod_eq_of_lt (by omega : i.1 - m < m)] at hexp
                  omega
              · intro h
                exact ⟨by rw [h]; simp [expBin, hround0], hall_dep i.1 i.2⟩
            rw [hfilt, Finset.sum_singleton]
            have hsz : (R[s]'(by omega)).size c = 1 - bfSmallSize m s := by
              rw [bf_get_size hμ hm s (by omega) c]; simp [hround0]
            change (R[s]'(by omega)).size c + bfSmallSize m s ≤ 1
            rw [hsz]
            linarith
          · intro b hne hopen
            rw [harr_s, isBinOpenAt_trace_iff_of_assign A (by omega : m + s ≤ R.length) expBin
              (fun i hi ↦ hassign_s i hi)] at hopen
            rcases hopen with ⟨i₀, hi₀b, _⟩
            have hblt : b < m := by
              by_cases h1 : i₀.1 < m
              · simp only [expBin, h1, ite_true] at hi₀b; omega
              · simp only [expBin, h1, ite_false] at hi₀b
                rw [← hi₀b]; exact Nat.mod_lt _ (by omega)
            refine ⟨c₀, ?_⟩
            rw [harr_s, hsize_s c₀, binLoadAt_trace_eq_of_assign A (by omega : m + s ≤ R.length)
              expBin (fun i hi ↦ hassign_s i hi)]
            by_cases hbs : b < s
            · -- Bin `b < s` holds `b` and `m + b`: load `= 1`, so adding `a_s > 0` exceeds `1`!
              let u₀ : Fin (m + s) := ⟨b, by omega⟩
              let u₁ : Fin (m + s) := ⟨m + b, by omega⟩
              have hsub : ({u₀, u₁} : Finset (Fin (m + s))) ⊆
                  (Finset.univ : Finset (Fin (m + s))).filter
                    (fun i ↦ expBin i.1 = b ∧ bfSmallArr m s < (R[i.1]'(by omega)).departure) := by
                intro i hi
                simp only [Finset.mem_insert, Finset.mem_singleton] at hi
                refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, hall_dep i.1 i.2⟩
                rcases hi with rfl | rfl
                · simp [expBin, u₀, hblt]
                · simp [expBin, u₁, show ¬ m + b < m by omega, Nat.mod_eq_of_lt hblt]
              have hge := Finset.sum_le_sum_of_subset_of_nonneg hsub
                fun i _ _ ↦ (R[i.1]'(by omega)).size_nonneg c₀
              rw [Finset.sum_pair (by intro h; have := Fin.mk.inj h; omega)] at hge
              have hs₀ : (R[b]'(by omega)).size c₀ = 1 - bfSmallSize m b := by
                rw [bf_get_size hμ hm b (by omega) c₀]; simp [hblt]
              have hs₁ : (R[m + b]'(by omega)).size c₀ = bfSmallSize m b := by
                rw [bf_get_size hμ hm (m + b) (by omega) c₀]
                simp [show ¬ m + b < m by omega, show m + b < m + bfN m by omega]
              dsimp only [u₀, u₁] at hge
              rw [hs₀, hs₁] at hge
              linarith [bfSmallSize_pos hm hs_lt]
            · -- Bin `s < b < m` holds big item `b`: `(1 - a_b) + a_s > 1` since `a_b < a_s`!
              have hsb : s < b := by omega
              let u₀ : Fin (m + s) := ⟨b, by omega⟩
              have hsub : ({u₀} : Finset (Fin (m + s))) ⊆
                  (Finset.univ : Finset (Fin (m + s))).filter
                    (fun i ↦ expBin i.1 = b ∧ bfSmallArr m s < (R[i.1]'(by omega)).departure) := by
                intro i hi
                simp only [Finset.mem_singleton] at hi; subst hi
                exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [expBin, u₀, hblt],
                  hall_dep b (by omega)⟩
              have hge := Finset.sum_le_sum_of_subset_of_nonneg hsub
                fun i _ _ ↦ (R[i.1]'(by omega)).size_nonneg c₀
              rw [Finset.sum_singleton] at hge
              have hs₀ : (R[b]'(by omega)).size c₀ = 1 - bfSmallSize m b := by
                rw [bf_get_size hμ hm b (by omega) c₀]; simp [hblt]
              dsimp only [u₀] at hge
              rw [hs₀] at hge
              linarith [bfSmallSize_strictAnti hm hsb (lt_trans hblt hm_lt_N)]
        · -- Rounds `≥ 1` (`m ≤ s < N`): bin `b < m` holds unique active item `t_b ∈ [s-m, s)`!
          have hms : m ≤ s := not_lt.mp hround0
          have htau_gt1 : 1 < bfSmallArr m s := by
            have hbd := (bfSmallArr_bounds hm hs_lt).1
            have hdiv1 : 1 ≤ s / m := (Nat.le_div_iff_mul_le (by omega : 0 < m)).mpr (by omega)
            have hdivQ : (1 : ℚ) ≤ ((s / m : ℕ) : ℚ) := by exact_mod_cast hdiv1
            have hmQ : (0 : ℚ) < (m : ℚ) := by exact_mod_cast (by omega : 0 < m)
            have hpos : (0 : ℚ) < 1 / (4 * (m : ℚ)) := by positivity
            linarith
          -- For every `b < m`, define `winIdx b ∈ [s - m, s)` with `winIdx b % m = b`.
          let winIdx : ℕ → ℕ := fun b ↦ s - m + (b + m - s % m) % m
          have hwin_props : ∀ (b : ℕ) (hb : b < m),
              s - m ≤ winIdx b ∧ winIdx b < s ∧ winIdx b % m = b := by
            intro b hb
            have hmod_lt : (b + m - s % m) % m < m := Nat.mod_lt _ (by omega)
            dsimp only [winIdx]
            refine ⟨by omega, by omega, ?_⟩
            have hsm_lt : s % m < m := Nat.mod_lt s (by omega)
            have hsm_sub : (s - m) % m = s % m := by
              have hadd : s - m + m = s := by omega
              conv_rhs => rw [← hadd]
              rw [Nat.add_mod_right]
            rw [Nat.add_mod_mod, Nat.add_mod, hsm_sub, Nat.add_mod_mod,
              show s % m + (b + m - s % m) = b + m by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt hb]
          -- Exact active load of every bin `b < m` at `τ_s` is uniform `bfSmallSize m (winIdx b)`.
          have hbin_open_and_load : ∀ (b : ℕ) (hb : b < m),
              isBinOpenAt (A.trace R (m + s)).placed (bfSmallArr m s) b ∧
              binLoadAt (A.trace R (m + s)).placed (bfSmallArr m s) b =
                fun _ ↦ bfSmallSize m (winIdx b) := by
            intro b hb
            obtain ⟨hw1, hw2, hw3⟩ := hwin_props b hb
            have hact_w : bfSmallArr m s < bfSmallArr m (winIdx b) + 1 :=
              (bfSmallArr_active_iff hm hw2 hs_lt).mpr hw1
            constructor
            · rw [isBinOpenAt_trace_iff_of_assign A (by omega : m + s ≤ R.length) expBin
                (fun i hi ↦ hassign_s i hi)]
              refine ⟨⟨m + winIdx b, by omega⟩, ?_, ?_⟩
              · simp [expBin, show ¬ m + winIdx b < m by omega, hw3]
              · rw [bf_get_dep hμ hm (m + winIdx b) (by omega)]
                simp [show ¬ m + winIdx b < m by omega, show m + winIdx b < m + bfN m by omega,
                  hact_w]
            · funext c
              rw [binLoadAt_trace_eq_of_assign A (by omega : m + s ≤ R.length) expBin
                (fun i hi ↦ hassign_s i hi)]
              have hfilt : (Finset.univ : Finset (Fin (m + s))).filter
                  (fun i : Fin (m + s) ↦ expBin i.1 = b ∧
                    bfSmallArr m s < (R[i.1]'(by omega)).departure) =
                  {⟨m + winIdx b, by omega⟩} := by
                ext i
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
                  Fin.ext_iff]
                constructor
                · rintro ⟨hexp, hdep⟩
                  have hge_m : m ≤ i.1 := by
                    by_contra hltm
                    have hltm' : i.1 < m := not_le.mp hltm
                    rw [bf_get_dep hμ hm i.1 (by omega)] at hdep
                    simp only [hltm', ite_true] at hdep
                    linarith
                  have him_lt : i.1 - m < s := by omega
                  have hdep' : bfSmallArr m s < bfSmallArr m (i.1 - m) + 1 := by
                    rw [bf_get_dep hμ hm i.1 (by omega)] at hdep
                    simp only [show ¬ i.1 < m by omega, ite_false,
                      show i.1 < m + bfN m by omega, ite_true] at hdep
                    exact hdep
                  have hge_sm : s - m ≤ i.1 - m := (bfSmallArr_active_iff hm him_lt hs_lt).mp hdep'
                  have hmod_i : (i.1 - m) % m = b := by
                    simpa [expBin, show ¬ i.1 < m by omega] using hexp
                  -- Two integers in `[s - m, s)` with the same remainder mod `m` must be equal!
                  have heq_t : i.1 - m = winIdx b := by
                    have hq_eq : (i.1 - m) / m = winIdx b / m := by
                      by_contra hne
                      have hdm1 := Nat.div_add_mod (i.1 - m) m
                      have hdm2 := Nat.div_add_mod (winIdx b) m
                      rcases lt_or_gt_of_ne hne with hlt | hgt
                      · have : m * ((i.1 - m) / m + 1) ≤ m * (winIdx b / m) :=
                          Nat.mul_le_mul_left m hlt
                        have := Nat.mul_add m ((i.1 - m) / m) 1
                        omega
                      · have : m * (winIdx b / m + 1) ≤ m * ((i.1 - m) / m) :=
                          Nat.mul_le_mul_left m hgt
                        have := Nat.mul_add m (winIdx b / m) 1
                        omega
                    rw [← Nat.div_add_mod (i.1 - m) m, ← Nat.div_add_mod (winIdx b) m,
                      hq_eq, hmod_i, hw3]
                  omega
                · intro hi
                  refine ⟨by rw [hi]; simp [expBin, show ¬ m + winIdx b < m by omega, hw3], ?_⟩
                  rw [bf_get_dep hμ hm i.1 (by omega), hi]
                  simp [show ¬ m + winIdx b < m by omega, show m + winIdx b < m + bfN m by omega,
                    hact_w]
              rw [hfilt, Finset.sum_singleton, bf_get_size hμ hm (m + winIdx b) (by omega) c]
              simp [show ¬ m + winIdx b < m by omega, show m + winIdx b < m + bfN m by omega]
          -- Target bin `bStar := s % m` has `winIdx bStar = s - m` and fits `R[m + s]`.
          let bStar := s % m
          have hbStar_lt : bStar < m := Nat.mod_lt s (by omega)
          have hwin_star : winIdx bStar = s - m := by
            simp only [winIdx, bStar, show s % m + m - s % m = m by omega, Nat.mod_self, add_zero]
          have hbStar_open := (hbin_open_and_load bStar hbStar_lt).1
          have hbStar_load := (hbin_open_and_load bStar hbStar_lt).2
          have hbStar_fit : ∀ c : Fin d,
              binLoadAt (A.trace R (m + s)).placed R[m + s].arrival bStar c +
                R[m + s].size c ≤ 1 := by
            intro c
            rw [harr_s, hsize_s c, hbStar_load, hwin_star]
            have h1 := bfSmallSize_lt_quarter (s := s - m) hm
            have h2 := bfSmallSize_lt_quarter (s := s) hm
            linarith
          -- Apply `IsBestFit w A`: `A.select` MUST return `some bStar`!
          set openL := openBinsBefore (A.trace R (m + s)) R[m + s]
          set openWithLoads := openL.map
            (fun x ↦ (x, binLoadAt (A.trace R (m + s)).placed R[m + s].arrival x))
          have hbStar_mem : bStar ∈ openL :=
            (A.openBinsBefore_mem_iff hsort hidx_lt bStar).mpr (by rwa [harr_s])
          cases hsel : A.select openWithLoads R[m + s].size with
          | none =>
            exfalso
            have hspec := A.select_spec openWithLoads R[m + s].size
            rw [hsel] at hspec
            rcases hspec (bStar, binLoadAt (A.trace R (m + s)).placed R[m + s].arrival bStar)
                (List.mem_map.mpr ⟨bStar, hbStar_mem, rfl⟩) with ⟨c, hc⟩
            linarith [hbStar_fit c]
          | some b =>
            have hbin_eq : A.binOf R ⟨m + s, hidx_lt⟩ = b :=
              A.binOf_eq_step_select_some R ⟨m + s, hidx_lt⟩ hsel
            have hnext_eq : (A.trace R (m + s + 1)).nextBin = m := by
              rw [A.trace_succ_of_lt R hidx_lt, A.step_of_select_some _ _ hsel]
              exact hnext_s
            obtain ⟨load, hmem_b, _, hmax⟩ := hBF openWithLoads R[m + s].size b hsel
            rcases List.mem_map.mp hmem_b with ⟨x, hx, hxeq⟩
            have hxb : x = b := congrArg Prod.fst hxeq
            have hload_b : binLoadAt (A.trace R (m + s)).placed R[m + s].arrival b = load := by
              rw [← hxb]; exact congrArg Prod.snd hxeq
            have hb_open : isBinOpenAt (A.trace R (m + s)).placed R[m + s].arrival b := by
              rw [← hxb]; exact (A.openBinsBefore_mem_iff hsort hidx_lt x).mp hx
            have hb_lt : b < m := by
              rw [← hnext_s]
              rcases hb_open with ⟨p, hp, hpb, _⟩
              have := A.trace_bin_lt_nextBin hsort (by omega : m + s ≤ R.length) hp
              rwa [hpb] at this
            have hw_le : w (binLoadAt (A.trace R (m + s)).placed R[m + s].arrival bStar) ≤ w load :=
              hmax (bStar, binLoadAt (A.trace R (m + s)).placed R[m + s].arrival bStar)
                (List.mem_map.mpr ⟨bStar, hbStar_mem, rfl⟩) hbStar_fit
            rw [← hload_b, harr_s, hbStar_load, hwin_star, (hbin_open_and_load b hb_lt).2] at hw_le
            have hb_eq : b = bStar := by
              by_contra hne
              obtain ⟨hw1, hw2, hw3⟩ := hwin_props b hb_lt
              have hstrict_idx : s - m < winIdx b := by
                rcases eq_or_lt_of_le hw1 with heq | hlt
                · exfalso
                  apply hne
                  rw [← hw3, ← heq]
                  have hadd : s - m + m = s := by omega
                  have : (s - m) % m = s % m := by
                    conv_rhs => rw [← hadd]
                    rw [Nat.add_mod_right]
                  exact this
                · exact hlt
              have hsz_lt := bfSmallSize_strictAnti hm hstrict_idx (lt_trans hw2 hs_lt)
              have hw_lt := hw (le_of_lt (bfSmallSize_pos hm (lt_trans hw2 hs_lt))) hsz_lt
              linarith
            exact ⟨hbin_eq.trans hb_eq, hnext_eq⟩
      refine ⟨hstep.2, fun idx hidx ↦ ?_⟩
      by_cases hlt : idx < m + s
      · exact hassign_s idx hlt
      · have heq : idx = m + s := by omega
        subst heq
        simp only [expBin, show ¬ m + s < m by omega, ite_false, Nat.add_sub_cancel_left]
        exact hstep.1
  obtain ⟨hnext_sm, hassign_sm⟩ := hsmall N le_rfl
  -- Now show every bin `b < m` has `[0, m^2 + 1) ⊆ (A.packing hsort).binActiveSet b`!
  have hnum_ge : m ≤ (A.packing hsort).numBins := by
    rw [A.packing_numBins hsort, A.run_eq_trace, hlen]
    calc m = (A.trace R (m + N)).nextBin := hnext_sm.symm
      _ ≤ (A.trace R (m + N + 1)).nextBin := A.trace_nextBin_mono R (Nat.le_succ _)
  refine packing_cost_ge_of_binSpan_ge (A.packing hsort) hnum_ge fun b hb ↦ ?_
  have hsub : Set.Ico (0 : ℝ) ((m * m + 1 : ℕ) : ℝ) ⊆ (A.packing hsort).binActiveSet b := by
    intro t ht
    by_cases ht1 : t < 1
    · refine ((A.packing hsort).mem_binActiveSet_iff b t).mpr ⟨⟨b.1, by omega⟩, ?_, ?_⟩
      · apply Fin.ext
        rw [A.packing_assign_val, hassign_sm b.1 (by omega)]
        simp [expBin, hb]
      · have harr : (R[b.1]'(by omega)).arrival = 0 := by
          rw [bf_get_arr hμ hm b.1 (by omega)]; simp [hb]
        have hdep : (R[b.1]'(by omega)).departure = 1 := by
          rw [bf_get_dep hμ hm b.1 (by omega)]; simp [hb]
        exact ⟨by change ((R[b.1]'(by omega)).arrival : ℝ) ≤ t; rw [harr]; simpa using ht.1,
          by change t < ((R[b.1]'(by omega)).departure : ℝ); rw [hdep]; simpa using ht1⟩
    · -- Pick the largest round `r ∈ {0, ..., m^2}` with `τ_{r * m + b} ≤ t`.
      let S := (Finset.univ : Finset (Fin (m * m + 1))).filter
        (fun r ↦ (bfSmallArr m (r.1 * m + b.1) : ℝ) ≤ t)
      have h0_mem : (⟨0, Nat.succ_pos _⟩ : Fin (m * m + 1)) ∈ S := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        have hb_lt_N : b.1 < N := lt_trans hb hm_lt_N
        have hbd := (bfSmallArr_bounds hm hb_lt_N).2
        rw [Nat.div_eq_of_lt hb] at hbd
        have hleQ : bfSmallArr m b.1 ≤ 1 / 2 := by simpa using hbd
        have hleR : (bfSmallArr m b.1 : ℝ) ≤ ((1 / 2 : ℚ) : ℝ) := by exact_mod_cast hleQ
        norm_num at hleR
        simp only [zero_mul, zero_add]
        linarith
      let rMax := S.max' ⟨⟨0, Nat.succ_pos _⟩, h0_mem⟩
      have hrMax_le : (bfSmallArr m (rMax.1 * m + b.1) : ℝ) ≤ t :=
        (Finset.mem_filter.mp (Finset.max'_mem S _)).2
      have hs_lt_N : rMax.1 * m + b.1 < N := by
        have h1 : (rMax.1 + 1) * m ≤ (m * m + 1) * m := Nat.mul_le_mul_right m rMax.2
        unfold N bfN; nlinarith
      have hrMax_lt : t < ((bfSmallArr m (rMax.1 * m + b.1) + 1 : ℚ) : ℝ) := by
        by_cases hlast : rMax.1 + 1 < m * m + 1
        · have hnot : (⟨rMax.1 + 1, hlast⟩ : Fin (m * m + 1)) ∉ S := by
            intro hmem
            have hle : rMax.1 + 1 ≤ rMax.1 := Finset.le_max' S ⟨rMax.1 + 1, hlast⟩ hmem
            omega
          have hgt : t < (bfSmallArr m ((rMax.1 + 1) * m + b.1) : ℝ) := by
            by_contra hle
            exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_lt.mp hle⟩)
          have haddm : (rMax.1 + 1) * m + b.1 = (rMax.1 * m + b.1) + m := by ring
          have hstep : bfSmallArr m ((rMax.1 + 1) * m + b.1) <
              bfSmallArr m (rMax.1 * m + b.1) + 1 := by
            rw [haddm, bfSmallArr_add_m hm]
            linarith [bfDelta_pos hm]
          exact lt_trans hgt (by exact_mod_cast hstep)
        · have hreq : rMax.1 = m * m := by omega
          have hbd := (bfSmallArr_bounds hm hs_lt_N).1
          have hdiv : (rMax.1 * m + b.1) / m = m * m := by
            rw [hreq, mul_comm (m * m) m, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hb, add_zero]
          rw [hdiv] at hbd
          have hmQ : (0 : ℚ) < (m : ℚ) := by exact_mod_cast (by omega : 0 < m)
          have hpos : (0 : ℚ) < 1 / (4 * (m : ℚ)) := by positivity
          have hgt_end : ((m * m + 1 : ℕ) : ℚ) < bfSmallArr m (rMax.1 * m + b.1) + 1 := by
            push_cast at hbd ⊢; linarith
          exact lt_trans ht.2 (by exact_mod_cast hgt_end)
      refine ((A.packing hsort).mem_binActiveSet_iff b t).mpr
        ⟨⟨m + (rMax.1 * m + b.1), by omega⟩, ?_, ?_⟩
      · apply Fin.ext
        rw [A.packing_assign_val, hassign_sm (m + (rMax.1 * m + b.1)) (by omega)]
        simp only [expBin, show ¬ m + (rMax.1 * m + b.1) < m by omega, ite_false,
          Nat.add_sub_cancel_left, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hb]
      · have harr : (R[m + (rMax.1 * m + b.1)]'(by omega)).arrival =
            bfSmallArr m (rMax.1 * m + b.1) := by
          rw [bf_get_arr hμ hm (m + (rMax.1 * m + b.1)) (by omega)]
          simp [show ¬ m + (rMax.1 * m + b.1) < m by omega,
            show m + (rMax.1 * m + b.1) < m + bfN m by omega]
        have hdep : (R[m + (rMax.1 * m + b.1)]'(by omega)).departure =
            bfSmallArr m (rMax.1 * m + b.1) + 1 := by
          rw [bf_get_dep hμ hm (m + (rMax.1 * m + b.1)) (by omega)]
          simp [show ¬ m + (rMax.1 * m + b.1) < m by omega,
            show m + (rMax.1 * m + b.1) < m + bfN m by omega]
        exact ⟨by change ((R[m + (rMax.1 * m + b.1)]'(by omega)).arrival : ℝ) ≤ t
                  rw [harr]; exact hrMax_le,
          by change t < ((R[m + (rMax.1 * m + b.1)]'(by omega)).departure : ℝ)
             rw [hdep]; exact hrMax_lt⟩
  simpa using packing_binSpan_ge_of_subset (A.packing hsort) b (Nat.cast_nonneg _) hsub

/-! ### Theorem 6 (`LiTangCai2016`): Best Fit Competitive Ratio is Unbounded -/

/-- Best Fit unboundedness (`LiTangCai2016`, normalized form): for any `d ≥ 1`, `μ ≥ 1`, any
load function `w` strictly monotone on uniform nonnegative vectors, and any Best Fit algorithm
`A` (`IsBestFit w A`, regardless of tie-breaking), `A` has no finite competitive ratio even on
normalized instances. -/
theorem thm_lb_bestfit_unbounded_normalized {d : ℕ} (hd : 1 ≤ d) {μ : ℚ} (hμ : 1 ≤ μ)
    {w : (Fin d → ℝ) → ℝ}
    (hw : ∀ {a b : ℝ}, 0 ≤ a → a < b → w (fun _ ↦ a) < w (fun _ ↦ b))
    {A : AnyFitAlgorithm d} (hBF : IsBestFit w A) :
    ¬ ∃ α : ℝ, IsCompetitiveNormalized A μ α := by
  rintro ⟨α, hcomp⟩
  let M : ℝ := max α 1
  have hM1 : 1 ≤ M := le_max_right _ _
  have hαM : α ≤ M := le_max_left _ _
  rcases exists_nat_gt (M * (4 + (μ : ℝ))) with ⟨m₀, hm₀⟩
  let m : ℕ := max 2 m₀
  have hm2 : 2 ≤ m := le_max_left _ _
  have hmR : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
  have hR := bfLBInstance_normalized d μ hμ m hm2
  have hcost := bfLBInstance_cost_ge hd hμ hm2 hw hBF
  have hopt := bfLBInstance_opt_le d μ hμ m hm2
  have hcr := hcomp _ hR
  have hopt_nn : 0 ≤ opt (bfLBInstance d μ hμ m hm2) :=
    le_trans (by rw [span_eq_volume_real]; exact MeasureTheory.measureReal_nonneg)
      (lem_lb_opt_span _)
  have hM_nn : 0 ≤ M := by linarith
  have hineq : (m : ℝ) * ((m * m + 1 : ℕ) : ℝ) ≤ M * (((m * m + m + 2 : ℕ) : ℝ) + (μ : ℝ)) := by
    calc (m : ℝ) * ((m * m + 1 : ℕ) : ℝ)
        ≤ (A.packing hR.1.1).cost := hcost
      _ ≤ α * opt (bfLBInstance d μ hμ m hm2) := hcr
      _ ≤ M * opt (bfLBInstance d μ hμ m hm2) := mul_le_mul_of_nonneg_right hαM hopt_nn
      _ ≤ M * (((m * m + m + 2 : ℕ) : ℝ) + (μ : ℝ)) := mul_le_mul_of_nonneg_left hopt hM_nn
  have hm_gt : M * (4 + (μ : ℝ)) < (m : ℝ) :=
    lt_of_lt_of_le hm₀ (by exact_mod_cast le_max_right 2 m₀)
  have hμR : (1 : ℝ) ≤ (μ : ℝ) := by exact_mod_cast hμ
  push_cast at hineq
  -- `m^2 + m + 2 + μ ≤ m^2 * (4 + μ)` since `m ≥ 2`, so `M * (m^2 + m + 2 + μ) < m^3`.
  have hbound : (m : ℝ) * (m : ℝ) + (m : ℝ) + 2 + (μ : ℝ) ≤
      (m : ℝ) * (m : ℝ) * (4 + (μ : ℝ)) := by nlinarith
  have hmul_lt : M * ((m : ℝ) * (m : ℝ) * (4 + (μ : ℝ))) < (m : ℝ) * ((m : ℝ) * (m : ℝ)) := by
    have : M * ((m : ℝ) * (m : ℝ) * (4 + (μ : ℝ))) =
        (M * (4 + (μ : ℝ))) * ((m : ℝ) * (m : ℝ)) := by ring
    rw [this]
    exact mul_lt_mul_of_pos_right hm_gt (by positivity)
  have h1 : M * ((m : ℝ) * (m : ℝ) + (m : ℝ) + 2 + (μ : ℝ)) ≤
      M * ((m : ℝ) * (m : ℝ) * (4 + (μ : ℝ))) := mul_le_mul_of_nonneg_left hbound hM_nn
  nlinarith

/-- Best Fit unboundedness (`LiTangCai2016`): for any `d ≥ 1`, `μ ≥ 1`, any load function `w`
strictly monotone on uniform nonnegative vectors, and any Best Fit algorithm `A`, the competitive
ratio of `A` for the MinUsageTime Dynamic Vector Bin Packing problem is unbounded. -/
theorem thm_lb_bestfit_unbounded {d : ℕ} (hd : 1 ≤ d) {μ : ℚ} (hμ : 1 ≤ μ)
    {w : (Fin d → ℝ) → ℝ}
    (hw : ∀ {a b : ℝ}, 0 ≤ a → a < b → w (fun _ ↦ a) < w (fun _ ↦ b))
    {A : AnyFitAlgorithm d} (hBF : IsBestFit w A) :
    ¬ ∃ α : ℝ, IsCompetitive A μ α :=
  fun ⟨α, h⟩ ↦ thm_lb_bestfit_unbounded_normalized hd hμ hw hBF ⟨α, h.toNormalized⟩

/-! ### Concrete Corollaries for `maxLoad` (`L_∞`), `sumLoad` (`L_1`), and `lpLoad` (`L_p`) -/

/-- Concrete Best Fit unboundedness for `maxLoad` (`L_∞` norm, Section 2.2). -/
theorem thm_lb_bestfit_maxLoad_unbounded {d : ℕ} (hd : 1 ≤ d) {μ : ℚ} (hμ : 1 ≤ μ)
    {A : AnyFitAlgorithm d} (hBF : IsBestFit maxLoad A) :
    ¬ ∃ α : ℝ, IsCompetitiveNormalized A μ α :=
  thm_lb_bestfit_unbounded_normalized hd hμ (maxLoad_strictMono_const hd) hBF

/-- Concrete Best Fit unboundedness for `sumLoad` (`L_1` norm, Section 2.2). -/
theorem thm_lb_bestfit_sumLoad_unbounded {d : ℕ} (hd : 1 ≤ d) {μ : ℚ} (hμ : 1 ≤ μ)
    {A : AnyFitAlgorithm d} (hBF : IsBestFit sumLoad A) :
    ¬ ∃ α : ℝ, IsCompetitiveNormalized A μ α :=
  thm_lb_bestfit_unbounded_normalized hd hμ (sumLoad_strictMono_const hd) hBF

/-- Concrete Best Fit unboundedness for `lpLoad p` (`L_p` norm for any `p > 0`, Section 2.2). -/
theorem thm_lb_bestfit_lpLoad_unbounded {d : ℕ} (hd : 1 ≤ d) {μ : ℚ} (hμ : 1 ≤ μ)
    {p : ℝ} (hp : 0 < p) {A : AnyFitAlgorithm d} (hBF : IsBestFit (lpLoad p) A) :
    ¬ ∃ α : ℝ, IsCompetitiveNormalized A μ α :=
  thm_lb_bestfit_unbounded_normalized hd hμ (lpLoad_strictMono_const hd hp) hBF

/-! ### Non-Degenerate Joint-Hypothesis Non-Vacuity Witness -/

/-- Non-degenerate joint-hypothesis witness on the intended multi-dimensional domain (`d = 2`,
`μ = 3`): exhibits a normalized 2D instance with strictly positive optimal cost and simultaneously
instantiates `bestFitAlg 2 maxLoad`. -/
theorem nonvacuity_normalized_instance :
    ∃ (R : List (Item 2)), IsNormalizedInstance 2 3 R ∧ 0 < opt R ∧
      IsBestFit maxLoad (bestFitAlg 2 maxLoad) := by
  let R := bfLBInstance 2 3 (by norm_num) 2 (by omega)
  have hnorm : IsNormalizedInstance 2 3 R :=
    bfLBInstance_normalized 2 3 (by norm_num) 2 (by omega)
  have hlen : R.length = 2 + bfN 2 + 1 :=
    bfLBInstance_length 2 3 (by norm_num) 2 (by omega)
  have hlen' : (bfLBInstance 2 3 (by norm_num) 2 (by omega)).length = 2 + bfN 2 + 1 := hlen
  have h0_mem : (0 : ℝ) ∈ activeUnion R := by
    refine (mem_activeUnion_iff_exists R 0).mpr ⟨⟨0, by omega⟩, ?_⟩
    have harr : (R[0]'(by omega)).arrival = 0 := by
      rw [bf_get_arr (by norm_num) (by omega) 0 (by omega)]; simp
    have hdep : (R[0]'(by omega)).departure = 1 := by
      rw [bf_get_dep (by norm_num) (by omega) 0 (by omega)]; simp
    simp [Item.mem_activeInterval_iff, harr, hdep]
  have hspan_pos : 0 < span R := by
    rw [hnorm.2.2.2.2] at h0_mem
    exact h0_mem.2
  exact ⟨R, hnorm, lt_of_lt_of_le hspan_pos (lem_lb_opt_span R), isBestFit_bestFitAlg 2 maxLoad⟩

end Papers.arxiv_2304_08648
